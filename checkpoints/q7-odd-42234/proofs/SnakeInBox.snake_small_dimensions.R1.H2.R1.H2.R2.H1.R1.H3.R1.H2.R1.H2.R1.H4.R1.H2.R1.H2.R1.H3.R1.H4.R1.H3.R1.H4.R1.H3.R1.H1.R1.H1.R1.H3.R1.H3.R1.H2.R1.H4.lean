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
private def s2462266 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2023651) (lf 155653) (lf 155653)) (node (lf 3691307043) (lf 3441021) (lf 3691307043) (lf 3691307043)) (lf 11732412989545260630046) (lf 999920078253867162)) (node (node (lf 1433745) (lf 8523849849) (lf 1433745) (lf 1433745)) (node (lf 12685025453) (lf 15301927012) (lf 12685025453) (lf 12685025453)) (lf 15369609413) (lf 14832836817)) (node (node (lf 118208171532435) (lf 3211559) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538930286643) (lf 100067638165556) (lf 33538930286643) (lf 33538930286643)) (lf 15906513101) (lf 8121098345)) (node (node (lf 6375596059) (lf 3391829) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 139654620758136) (lf 1531963) (lf 1531963)) (lf 12544200348022960848916) (lf 130307900350637))) (node (node (node (lf 1089541) (lf 8120901689) (lf 1089541) (lf 1089541)) (node (lf 89462576903014139050622984) (lf 196613) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551866527) (lf 16980353243)) (node (node (lf 1450129) (lf 3449251) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 12080783412) (lf 7449600047) (lf 7449600047)) (lf 15638143175) (lf 811075)) (node (node (lf 84628054252200188107210772) (lf 3211569) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 846777897163571364) (lf 128655075131446) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966972619) (lf 16712016041)) (node (node (lf 1318945) (lf 3342685) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 47834326425623) (lf 1957999))) (node (node (node (lf 1368199) (lf 8523833435) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034107016) (lf 15301640197) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 104466222612640) (lf 52232909938767)) (node (node (lf 12013723795) (lf 3244303) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 16107315312) (lf 11879702701) (lf 11879702701)) (lf 58829979607107) (lf 13134568226422340206628)) (node (node (lf 120409073885339) (lf 3522871) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091763) (lf 125358553464916) (lf 105015777091763) (lf 105015777091763)) (lf 1728595) (lf 130307900137643)) (node (node (lf 15235113123) (lf 3359083) (lf 15235113123) (lf 15235113123)) (lf 68723570860085) (lf 1777753) (lf 140203907735727))) (node (node (node (lf 1679505) (lf 139104060407996) (lf 1679505) (lf 1679505)) (node (lf 129205167022243) (lf 1105944) (lf 129205167022243) (lf 129205167022243)) (lf 14161633475) (lf 17114587343)) (node (node (lf 117110136283283) (lf 3522841) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405347) (lf 16107044888) (lf 3691405347) (lf 3691405347)) (lf 1053962173263995074) (lf 7047241799)) (node (node (lf 10537361557) (lf 3178821) (lf 10537361557) (lf 10537361557)) (node (lf 31339638497305) (lf 136354072559706) (lf 31339638497305) (lf 31339638497305)) (lf 14430134419) (lf 68726792478797)) (node (node (lf 125906229436579) (lf 3473779) (lf 125906229436579) (lf 125906229436579)) (lf 12685058221) (lf 52233044189259) (lf 132507192074417)))) (node (node (node (node (lf 548899) (lf 1859763) (lf 548899) (lf 548899)) (node (lf 100616656707747) (lf 3408255) (lf 100616656707747) (lf 100616656707747)) (lf 12819325103) (lf 1810525)) (node (node (lf 1695879) (lf 211114689265776) (lf 1695879) (lf 1695879)) (node (lf 15906349229) (lf 16107233392) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 122060556402896)) (node (node (lf 963857191810515078) (lf 3408169) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339638464533) (lf 119858847760436) (lf 31339638464533) (lf 31339638464533)) (lf 8707854109071898132676) (lf 62129454227497)) (node (node (lf 86441664369572614550798358) (lf 3539285) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064422427) (lf 119311307415701) (lf 132507057823949))) (node (node (node (lf 565253) (lf 136904835801273) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582280) (lf 12080021509) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12819341497) (lf 121510733455517)) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 12483436602) (lf 16040468655) (lf 16040468655)) (lf 15638143173) (lf 15772459235)) (node (node (lf 1269787) (lf 3277107) (lf 1269787) (lf 1269787)) (node (lf 846777897163456660) (lf 139650191573046) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040845519) (lf 61030211084331)) (node (node (lf 2885984291) (lf 3375461) (lf 2885984291) (lf 2885984291)) (lf 105015911276699) (lf 12617996333166656798742) (lf 7584211023))) (node (node (node (lf 9740061023700435124228) (lf 8255135803) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827831894059) (lf 16107044869) (lf 58827831894059) (lf 58827831894059)) (lf 1597507) (lf 69825364451359)) (node (node (lf 7748434236364146507923) (lf 3391763) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 16912621692) (lf 16174686383) (lf 16174686383)) (lf 113813212455107) (lf 130307766132963)) (node (node (lf 120409073868947) (lf 3440955) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651925158) (lf 138552693194836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 5704933395) (lf 129207851638955)) (node (node (lf 55528088969251) (lf 3539307) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 66526426865689) (lf 1144046262788374702))) (node (node (node (lf 1417373) (lf 8523735103) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 12080701492) (lf 3288703019) (lf 3288703019)) (lf 55530505150531) (lf 122610245099679)) (node (node (lf 954862087049461892) (lf 3440925) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 92484965266054652776169490) (lf 98967321215016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6241755211) (lf 6644359207)) (node (node (lf 12684894365) (lf 3162439) (lf 12684894365) (lf 12684894365)) (node (lf 11511308765289750265880) (lf 131956697071716) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 51133264076883) (lf 62129722662957)) (node (node (lf 125906229502117) (lf 3375481) (lf 125906229502117) (lf 125906229502117)) (lf 16980091037) (lf 67626341195803) (lf 1085498367919587536)))) (node (node (node (node (lf 1597573) (lf 16712130775) (lf 1597573) (lf 1597573)) (node (lf 819747502366670982) (lf 57349) (lf 819747502366670982) (lf 819747502366670982)) (lf 12819292319) (lf 68725718605901)) (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 16912539772) (lf 3288719399) (lf 3288719399)) (lf 13893165251) (lf 122060287901856)) (node (node (lf 31338296188951) (lf 3522857) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363446580124630417428) (lf 136351522422836) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6375989319) (lf 16175145189)) (node (node (lf 14966595743) (lf 3473751) (lf 14966595743) (lf 14966595743)) (lf 32439015923739) (lf 972894631594852500) (lf 139104127590605))) (node (node (node (lf 1613957) (lf 1121531562716496056) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 12482723845) (lf 128104447402149) (lf 128104447402149)) (lf 12819308705) (lf 16980353237)) (node (node (lf 3422740499) (lf 3178765) (lf 3422740499) (lf 3422740499)) (node (lf 12819226791) (lf 14362484822) (lf 12819226791) (lf 12819226791)) (lf 1044949476048404616) (lf 15772442787)) (node (node (lf 32437673615379) (lf 3473717) (lf 32437673615379) (lf 32437673615379)) (node (lf 34638307680279) (lf 125356808634426) (lf 34638307680279) (lf 34638307680279)) (lf 132505178595533) (lf 109412288176133265261609034)) (node (node (lf 3422904355) (lf 3506533) (lf 3422904355) (lf 3422904355)) (lf 855787295844221098) (lf 122609976631447) (lf 7449960495))) (node (node (node (lf 630801) (lf 8389500989) (lf 630801) (lf 630801)) (node (lf 102816082665643) (lf 16912449541) (lf 102816082665643) (lf 102816082665643)) (lf 5033746499) (lf 12913288357382577569822)) (node (node (lf 46731190509587) (lf 3211543) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174686377) (lf 12080021528) (lf 16174686377) (lf 16174686377)) (lf 129206375243971) (lf 130307766132901)) (node (node (lf 1286173) (lf 3195197) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 128657222615126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6107586627) (lf 1062978719843958954)) (node (node (lf 55528894308389) (lf 3285391) (lf 55528894308389) (lf 55528894308389)) (lf 12685107373) (lf 1777879) (lf 1974385))) (node (node (node (lf 253969) (lf 140204310388927) (lf 253969) (lf 253969)) (node (lf 4094009381) (lf 12483354682) (lf 4094009381) (lf 4094009381)) (lf 11953940561512599404548) (lf 140202699579551)) (node (node (lf 47830433718291) (lf 3244321) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170899) (lf 117659019165736) (lf 12148170899) (lf 12148170899)) (lf 7315497029) (lf 13208364209916231598118)) (node (node (lf 14832607389) (lf 3162443) (lf 14832607389) (lf 14832607389)) (node (lf 12416639145) (lf 131957099724906) (lf 12416639145) (lf 12416639145)) (lf 46734814781461) (lf 110016382146554406048989228)) (node (node (lf 8412526040113556504708) (lf 3473785) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564735) (lf 104576584825607806998102042) (lf 1085497268139327664)))) (node (node (node (node (lf 1335443) (lf 16577650871) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 139269) (lf 22542605918217) (lf 22542605918217)) (lf 105015911309487) (lf 12839352759550854397980)) (node (node (lf 401425) (lf 3285391) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 1187864) (lf 4228243499) (lf 4228243499)) (lf 963883583311200390) (lf 7181475939)) (node (node (lf 48929945329673) (lf 3260715) (lf 48929945329673) (lf 48929945329673)) (node (lf 103915996995733) (lf 116560447045686) (lf 103915996995733) (lf 103915996995733)) (lf 14027448519) (lf 15638241449)) (node (node (lf 12819095703) (lf 3391835) (lf 12819095703) (lf 12819095703)) (lf 94905178115550791936065562) (lf 48934106587207) (lf 8855504637150434525356))) (node (node (node (lf 319495) (lf 8389615723) (lf 319495) (lf 319495)) (node (lf 8560118009301034123428) (lf 14362001413) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12685025441) (lf 139103053717709)) (node (node (lf 10403094675) (lf 3293453) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 15302008932) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 59930162520101)) (node (node (lf 10404368998033204142098) (lf 3408183) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835947542) (lf 138550948364346) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1712333) (lf 131407546245347)) (node (node (lf 12013838499) (lf 3424615) (lf 12013838499) (lf 12013838499)) (lf 855786745484361882) (lf 9076798002144061571222) (lf 140203907735787))) (node (node (node (lf 368669) (lf 16980476124) (lf 368669) (lf 368669)) (node (lf 129205167038635) (lf 1187847) (lf 129205167038635) (lf 129205167038635)) (lf 15235326147) (lf 14967070879)) (node (node (lf 46732801155093) (lf 3408153) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 14362001432) (lf 3959857203) (lf 3959857203)) (lf 129207314800843) (lf 1062977070778040484)) (node (node (lf 4093878293) (lf 3309887) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136309) (lf 139652339056726) (lf 66524279136309) (lf 66524279136309)) (lf 14295916739) (lf 68727060930667)) (node (node (lf 95119098552483) (lf 3482023) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 16711885013) (lf 132507192107241))) (node (node (node (lf 647199) (lf 140204243271870) (lf 647199) (lf 647199)) (node (lf 11611234469) (lf 14362402902) (lf 11611234469) (lf 11611234469)) (lf 117111747289283) (lf 14967087265)) (node (node (lf 47832446984211) (lf 3178789) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824099) (lf 131952670539816) (lf 12550824099) (lf 12550824099)) (lf 14832738507) (lf 1908841)) (node (node (lf 4228128799) (lf 3293515) (lf 4228128799) (lf 4228128799)) (node (lf 16711622837) (lf 136355548954736) (lf 16711622837) (lf 16711622837)) (lf 51132995510293) (lf 132507057873101)) (node (node (lf 2751782947) (lf 3219847) (lf 2751782947) (lf 2751782947)) (lf 69823216705583) (lf 121510733373595) (lf 811091))))) (node (node (node (node (node (lf 286725) (lf 2023635) (lf 286725) (lf 286725)) (node (lf 3691372583) (lf 3473789) (lf 3691372583) (lf 3691372583)) (lf 11732696719070832476190) (lf 999920078253801626)) (node (node (lf 1695889) (lf 8523849841) (lf 1695889) (lf 1695889)) (node (lf 15906250925) (lf 15704342535) (lf 15906250925) (lf 15906250925)) (lf 15369674949) (lf 14832836769)) (node (node (lf 118209782145171) (lf 3227943) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339638579237) (lf 102266661453876) (lf 31339638579237) (lf 31339638579237)) (lf 14832738501) (lf 7584161833)) (node (node (lf 4228112407) (lf 3424597) (lf 4228112407) (lf 4228112407)) (node (lf 34638710399019) (lf 139654889193596) (lf 34638710399019) (lf 34638710399019)) (lf 12544200349672429617172) (lf 139104127639757))) (node (node (node (lf 73733) (lf 1693419987324829752) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582308) (lf 1089560) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551833775) (lf 14832853149)) (node (node (lf 1712273) (lf 3482023) (lf 1712273) (lf 1712273)) (node (lf 11879702699) (lf 12214255633) (lf 11879702699) (lf 11879702699)) (lf 14564335813) (lf 811043)) (node (node (lf 84628054252196339615170568) (lf 3244337) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 846777897163571348) (lf 131953610063926) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040714443) (lf 1117024664621449384)) (node (node (lf 1297054836638056464) (lf 3318163) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 103916399648923) (lf 12617996333166656897094) (lf 7584211051))) (node (node (node (lf 1630343) (lf 8523833403) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 15301910628) (lf 1400875) (lf 1400875)) (lf 104466222547104) (lf 69825364451415)) (node (node (lf 14161207443) (lf 3260687) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 16643981329) (lf 132503030849709) (lf 132503030849709)) (lf 12175256455500821782594) (lf 13134550210374361710628)) (node (node (lf 102815008776339) (lf 3178809) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642742935) (lf 128657088397396) (lf 105015642742935) (lf 105015642742935)) (lf 5839167571) (lf 131407411962059)) (node (node (lf 8338730055520019054755) (lf 3391851) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860077) (lf 66526426882133) (lf 140203773485263))) (node (node (node (lf 1286277) (lf 139104060407996) (lf 1286277) (lf 1286277)) (node (lf 837765199746654370) (lf 11274616839) (lf 837765199746654370) (lf 837765199746654370)) (lf 8338874188302428700867) (lf 17114587295)) (node (node (lf 117110136348821) (lf 3162395) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405331) (lf 16643981336) (lf 3691405331) (lf 3691405331)) (lf 1053962173398212802) (lf 7047241767)) (node (node (lf 12684861595) (lf 3195205) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119913) (lf 138553095848026) (lf 66524279119913) (lf 66524279119913)) (lf 14698569923) (lf 68726792478765)) (node (node (lf 99517413531813) (lf 3506547) (lf 99517413531813) (lf 99517413531813)) (lf 12685058205) (lf 51133398278171) (lf 132507191877809)))) (node (node (node (node (lf 9518817198302440767492) (lf 1728691) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059377319) (lf 3441023) (lf 100617059377319) (lf 100617059377319)) (lf 12819325087) (lf 51133398294605)) (node (node (lf 1433759) (lf 3162371) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 16643981319) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5839052867) (lf 999920078052524192)) (node (node (lf 963870385950048390) (lf 3424553) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93089501971846011145191444) (lf 125356405981236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1695823) (lf 66527500738601)) (node (node (lf 10805829787) (lf 3359063) (lf 10805829787) (lf 10805829787)) (lf 34638576115755) (lf 121510330671253) (lf 132507057823917))) (node (node (node (lf 1122437) (lf 136905708339416) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678565896) (lf 12080685108) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12819341489) (lf 139103053766861)) (node (node (lf 3422724115) (lf 3178761) (lf 3422724115) (lf 3422724115)) (node (lf 11745452199) (lf 14227767313) (lf 11745452199) (lf 11745452199)) (lf 15638143185) (lf 15369789635)) (node (node (lf 32437673631771) (lf 3375413) (lf 32437673631771) (lf 32437673631771)) (node (lf 1499191) (lf 116560715481146) (lf 1499191) (lf 1499191)) (lf 8781650092566125297862) (lf 59930565173323)) (node (node (lf 3422855203) (lf 3391845) (lf 3422855203) (lf 3422855203)) (lf 105015911211163) (lf 12617996332616565440534) (lf 7584210991))) (node (node (node (lf 756683911430455428) (lf 2072701) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 58827831861283) (lf 16107217008) (lf 58827831861283) (lf 58827831861283)) (lf 4765294659) (lf 69825364418639)) (node (node (lf 1220629) (lf 3490067) (lf 1220629) (lf 1220629)) (node (lf 11879686313) (lf 17046683665) (lf 11879686313) (lf 11879686313)) (lf 120410416455883) (lf 128108474425541)) (node (node (lf 837756402579759250) (lf 3506491) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361651925142) (lf 139652204838996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6107619411) (lf 1071986469458690250)) (node (node (lf 55528894275619) (lf 3309933) (lf 55528894275619) (lf 55528894275619)) (lf 11658617006051033448476) (lf 14564384981) (lf 1080995317913600174))) (node (node (node (lf 1679517) (lf 8523604031) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 12214255623) (lf 3020251173) (lf 3020251173)) (lf 55531042021443) (lf 140202699612367)) (node (node (lf 954862087519248516) (lf 3490079) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12282405043) (lf 100066832859176) (lf 12282405043) (lf 12282405043)) (lf 7315497035) (lf 7449665575)) (node (node (lf 14832378013) (lf 3211591) (lf 14832378013) (lf 14832378013)) (node (lf 12416639157) (lf 136354743648356) (lf 12416639157) (lf 12416639157)) (lf 48933972369477) (lf 68727060930637)) (node (node (lf 6641602578041397330052) (lf 3408249) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971885) (lf 104576584825608357357961290) (lf 1085498367919587504)))) (node (node (node (node (lf 1204359) (lf 16712130743) (lf 1204359) (lf 1204359)) (node (lf 819750800968704134) (lf 1105925) (lf 819750800968704134) (lf 819750800968704134)) (lf 17114325175) (lf 68725718605853)) (node (node (lf 1187857) (lf 3227907) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 17046683655) (lf 4228259887) (lf 4228259887)) (lf 14430036163) (lf 120960776274080)) (node (node (lf 48930482233367) (lf 3162411) (lf 48930482233367) (lf 48930482233367)) (node (lf 11363464594523139899412) (lf 138550545711156) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449731143) (lf 132506789388457)) (node (node (lf 10671579287) (lf 3490135) (lf 10671579287) (lf 10671579287)) (lf 67623924883483) (lf 990909030104334484) (lf 139104127590573))) (node (node (node (lf 1105927) (lf 1121531562716496056) (lf 1105927) (lf 1105927)) (node (lf 128104984289447) (lf 12483338298) (lf 128104984289447) (lf 128104984289447)) (lf 12819243169) (lf 14832803997)) (node (node (lf 3422773267) (lf 3195149) (lf 3422773267) (lf 3422773267)) (node (lf 16040452263) (lf 14630469649) (lf 16040452263) (lf 16040452263)) (lf 1044953874094915720) (lf 1053967672365564066)) (node (node (lf 50031738740763) (lf 3506485) (lf 50031738740763) (lf 50031738740763)) (node (lf 30239992635415) (lf 128655343566906) (lf 30239992635415) (lf 30239992635415)) (lf 1712335) (lf 109412288176133265261609002)) (node (node (lf 87650737709102135901454371) (lf 3539301) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844221082) (lf 122609976533143) (lf 8523735119))) (node (node (node (lf 237573) (lf 8389369917) (lf 237573) (lf 237573)) (node (lf 129204361732267) (lf 16912523388) (lf 129204361732267) (lf 129204361732267)) (lf 97322144410151951708749891) (lf 14967070935)) (node (node (lf 46732801122323) (lf 3227927) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855234388183685070992) (lf 12214255640) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314784459) (lf 128108474179749)) (node (node (lf 1946378261) (lf 3277117) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 131955757547606) (lf 1515577) (lf 1515577)) (lf 6107586579) (lf 1071985919098699946)) (node (node (lf 55528894341157) (lf 3342703) (lf 55528894341157) (lf 55528894341157)) (lf 12685107357) (lf 16711885015) (lf 7584210993))) (node (node (node (lf 385041) (lf 140204310257855) (lf 385041) (lf 385041)) (node (lf 7315234853) (lf 14227767303) (lf 7315234853) (lf 7315234853)) (lf 13758931139) (lf 9371950412022486253726)) (node (node (lf 30238650343447) (lf 3359011) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550856883) (lf 119858042454056) (lf 12550856883) (lf 12550856883)) (lf 7315628109) (lf 1612345847780524070)) (node (node (lf 8117414157133615939732) (lf 3195211) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711622839) (lf 136355146301546) (lf 16711622839) (lf 16711622839)) (lf 51133264076869) (lf 110016824881924623630434348)) (node (node (lf 8412526040113757855876) (lf 3506553) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 34638576148527) (lf 122610379350219) (lf 1007715)))) (node (node (node (node (lf 1597587) (lf 1144050661371592886) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 1187845) (lf 57727112241189) (lf 57727112241189)) (lf 105015911309471) (lf 12839492372788972978204)) (node (node (lf 663569) (lf 3326211) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 11274616849) (lf 7449468971) (lf 7449468971)) (lf 14027382981) (lf 6778806339)) (node (node (lf 48930482233353) (lf 3309867) (lf 48930482233353) (lf 48930482233353)) (node (lf 99517816152213) (lf 117659958689846) (lf 99517816152213) (lf 99517816152213)) (lf 14966989007) (lf 16712081641)) (node (node (lf 14966579351) (lf 3440987) (lf 14966579351) (lf 14966579351)) (lf 94905178124557991190806554) (lf 48934106488855) (lf 9298240007368015970476))) (node (node (node (lf 581639) (lf 8389615707) (lf 581639) (lf 581639)) (node (lf 8560081976655523119240) (lf 14362386518) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12416589985) (lf 139103053717661)) (node (node (lf 12013707411) (lf 3326221) (lf 12013707411) (lf 12013707411)) (node (lf 62125695688745) (lf 15704342545) (lf 62125695688745) (lf 62125695688745)) (lf 50033081294923) (lf 57731139018789)) (node (node (lf 102815008792731) (lf 3424567) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437233557518980268054) (lf 139650460008506) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16174948557) (lf 131407546245323)) (node (node (lf 15235063971) (lf 3457383) (lf 15235063971) (lf 15235063971)) (lf 1548349) (lf 9076770979996205891734) (lf 132507192090831))) (node (node (node (lf 9887797121271134814212) (lf 16980476092) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082649251) (lf 1105937) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 14967038159)) (node (node (lf 46732801187861) (lf 3424537) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 14630469656) (lf 3557187619) (lf 3557187619)) (lf 129207314768067) (lf 1044961022799544484)) (node (node (lf 6241624093) (lf 3350935) (lf 6241624093) (lf 6241624093)) (node (lf 31339772715033) (lf 125358956118106) (lf 31339772715033) (lf 31339772715033)) (lf 14295916691) (lf 68726792478821)) (node (node (lf 99517145063587) (lf 3359091) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 16711885013) (lf 132507192107217))) (node (node (node (lf 647215) (lf 140204243140798) (lf 647215) (lf 647215)) (node (lf 12684992683) (lf 14630469639) (lf 12684992683) (lf 12684992683)) (lf 125907840311491) (lf 14967054545)) (node (node (lf 47832447049751) (lf 3195173) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824083) (lf 136350717116456) (lf 12550824083) (lf 12550824083)) (lf 15906480331) (lf 7584161893)) (node (node (lf 6375612447) (lf 3342667) (lf 6375612447) (lf 6375612447)) (node (lf 136901614280873) (lf 138554572243056) (lf 136901614280873) (lf 136901614280873)) (lf 12544200349672429731908) (lf 132507057873069)) (node (node (lf 30239724216359) (lf 3375485) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705567) (lf 122610245066907) (lf 811059))))) (node (node (node (node (node (lf 548869) (lf 2023603) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 3359103) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11732696719070564040734) (lf 990912328639266970)) (node (node (lf 1302663) (lf 8523817073) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 15704580202) (lf 12684992677) (lf 12684992677)) (lf 125908377247941) (lf 14832771233)) (node (node (lf 118209782210711) (lf 3309863) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638579221) (lf 116560312827956) (lf 31339638579221) (lf 31339638579221)) (lf 15906480325) (lf 8121032745)) (node (node (lf 6375596055) (lf 3473749) (lf 6375596055) (lf 6375596055)) (lf 34638710399003) (lf 121510599237829) (lf 139104127639725))) (node (node (node (lf 172037) (lf 136905775456441) (lf 172037) (lf 172037)) (node (lf 89464347790445215167578120) (lf 11274616837) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551833759) (lf 121510733455565)) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 12215001142) (lf 11879702695) (lf 11879702695)) (lf 15638077637) (lf 7181459523)) (node (node (lf 84628054252200188107210760) (lf 3326257) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 828761849185206420) (lf 136351656640566) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966972615) (lf 1925227)) (node (node (lf 1319071) (lf 3342687) (lf 1319071) (lf 1319071)) (lf 103916399583387) (lf 12617996333166656897046) (lf 69826572574827))) (node (node (node (lf 1122313) (lf 8255266907) (lf 1122313) (lf 1122313)) (node (lf 58827026571307) (lf 15704342533) (lf 58827026571307) (lf 58827026571307)) (lf 104465954111648) (lf 52232909938719)) (node (node (lf 12013756563) (lf 3293455) (lf 12013756563) (lf 12013756563)) (node (lf 11879702697) (lf 16644186232) (lf 11879702697) (lf 11879702697)) (lf 12175328513094859710530) (lf 13134568224772871192612)) (node (node (lf 120407194820755) (lf 3359035) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322663) (lf 131955623329876) (lf 135802505322663) (lf 135802505322663)) (lf 6107603027) (lf 131407411962027)) (node (node (lf 1351717) (lf 3441003) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 48934106603545) (lf 140203773485231))) (node (node (node (lf 1417349) (lf 2089087) (lf 1417349) (lf 1417349)) (node (lf 1053937981860438178) (lf 11275395112) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1613893) (lf 122610245099727)) (node (node (lf 810733704834072708) (lf 3195163) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959840803) (lf 16912449560) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 7449944103)) (node (node (lf 14832345243) (lf 3227973) (lf 14832345243) (lf 14832345243)) (node (lf 66524279119897) (lf 139652607492186) (lf 66524279119897) (lf 66524279119897)) (lf 14698569875) (lf 68727060930661)) (node (node (lf 125905692598437) (lf 3539315) (lf 125905692598437) (lf 125905692598437)) (lf 16980091061) (lf 52232909905995) (lf 132507057660081)))) (node (node (node (node (lf 1204357) (lf 135255098540210) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 3473791) (lf 100617059360931) (lf 100617059360931)) (lf 17114325179) (lf 68725718605909)) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 16644104312) (lf 1433647) (lf 1433647)) (lf 5839118407) (lf 122060556402848)) (node (node (lf 963870386419851398) (lf 3457321) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11363464596172608782372) (lf 128654940913716) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5302214727) (lf 66528037642281)) (node (node (lf 10805829783) (lf 3408215) (lf 10805829783) (lf 10805829783)) (lf 34638576115739) (lf 990910679573217476) (lf 139104396091597))) (node (node (node (lf 1220741) (lf 136905708339384) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 12214255621) (lf 97318121824421) (lf 97318121824421)) (lf 12819341473) (lf 139103053766813)) (node (node (lf 5570207763) (lf 3211529) (lf 5570207763) (lf 5570207763)) (node (lf 12819226795) (lf 14228267092) (lf 12819226795) (lf 12819226795)) (lf 1044953874766020804) (lf 15369789603)) (node (node (lf 32437539397651) (lf 3391797) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638441930775) (lf 117660227125306) (lf 34638441930775) (lf 34638441930775)) (lf 1712209) (lf 59930565173291)) (node (node (lf 6644080675) (lf 3424613) (lf 6644080675) (lf 6644080675)) (lf 102816351084699) (lf 119311441748119) (lf 8523735147))) (node (node (node (lf 237585) (lf 8389615725) (lf 237585) (lf 237585)) (node (lf 10994520702001000833058) (lf 16643981317) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033730115) (lf 69825364418591)) (node (node (lf 29138736029715) (lf 3522835) (lf 29138736029715) (lf 29138736029715)) (node (lf 132503030833321) (lf 17046839422) (lf 132503030833321) (lf 132503030833321)) (lf 129206509478091) (lf 128108474425509)) (node (node (lf 981871590655615122) (lf 3522875) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9076626847213796245654) (lf 119861129461846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 5839151171) (lf 1071986469458690218)) (node (node (lf 29140078370853) (lf 3342701) (lf 29140078370853) (lf 29140078370853)) (lf 11658900734477227884572) (lf 14564384981) (lf 1144046262788145326))) (node (node (node (lf 1679533) (lf 14093884496544365527102) (lf 1679533) (lf 1679533)) (node (lf 4094009387) (lf 12214919222) (lf 4094009387) (lf 4094009387)) (lf 55531042086981) (lf 140202699612319)) (node (node (lf 1237015) (lf 3178785) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 102265856147496) (lf 12550840499) (lf 12550840499)) (lf 5436448837) (lf 1612349146718289990)) (node (node (lf 12684861589) (lf 3227975) (lf 12684861589) (lf 12684861589)) (node (lf 101717107974313) (lf 138553766936676) (lf 101717107974313) (lf 101717107974313)) (lf 48933972369429) (lf 68726792429645)) (node (node (lf 8412490009117514285188) (lf 3424633) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971869) (lf 104576584825608357357961242) (lf 1085498367919390896)))) (node (node (node (node (lf 1335431) (lf 17114783959) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 1089543) (lf 819750800901554310) (lf 819750800901554310)) (lf 17114325167) (lf 68725718556749)) (node (node (lf 139273) (lf 3252619) (lf 139273) (lf 139273)) (node (lf 7449485359) (lf 17046757502) (lf 7449485359) (lf 7449485359)) (lf 14430101703) (lf 1859683)) (node (node (lf 48929945346057) (lf 3195179) (lf 48929945346057) (lf 48929945346057)) (node (lf 11363464596172608667668) (lf 139650057355316) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449862223) (lf 16712016101)) (node (node (lf 12819095707) (lf 3539287) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550665770) (lf 990910679573102740) (lf 9298240007368016167116))) (node (node (node (lf 73735) (lf 136904768684216) (lf 73735) (lf 73735)) (node (lf 128105521160359) (lf 14227767301) (lf 128105521160359) (lf 128105521160359)) (lf 12685090993) (lf 16980353229)) (node (node (lf 82814444134824463330082835) (lf 3244301) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040583343) (lf 14630920282) (lf 16040583343) (lf 16040583343)) (lf 1044953874766020744) (lf 1876069)) (node (node (lf 50031738707987) (lf 3522869) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307581975) (lf 131953878499386) (lf 34638307581975) (lf 34638307581975)) (lf 16174948559) (lf 109412288167125515646877738)) (node (node (lf 11208532131) (lf 3359079) (lf 11208532131) (lf 11208532131)) (lf 855787295844155546) (lf 9076798002144061571270) (lf 8523735087))) (node (node (node (lf 368645) (lf 14020088513050138345532) (lf 368645) (lf 368645)) (node (lf 102815948431523) (lf 17046683653) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 14967070927)) (node (node (lf 29139004497941) (lf 3277079) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 12482723864) (lf 1466419) (lf 1466419)) (lf 120410416439491) (lf 130307497435301)) (node (node (lf 4093911069) (lf 3244351) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813353) (lf 136353804124246) (lf 31339772813353) (lf 31339772813353)) (lf 14430150867) (lf 1941613)) (node (node (lf 88253503491431971867082756) (lf 3441009) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091067) (lf 16711885015) (lf 7584194609))) (node (node (node (lf 647185) (lf 140203773386943) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 14228185172) (lf 7315365933) (lf 7315365933)) (lf 14295802051) (lf 14967087321)) (node (node (lf 47830836387863) (lf 3391779) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388643) (lf 125355600674856) (lf 12282388643) (lf 12282388643)) (lf 14027432139) (lf 1612349146718060582)) (node (node (lf 1302559) (lf 3244363) (lf 1302559) (lf 1302559)) (node (lf 136901614297257) (lf 138554169589866) (lf 136901614297257) (lf 136901614297257)) (lf 51133264076821) (lf 132507057873125)) (node (node (lf 1368103) (lf 3539321) (lf 1368103) (lf 1368103)) (lf 34638576148511) (lf 122610379350171) (lf 1007699)))) (node (node (node (node (lf 1597603) (lf 2039929) (lf 1597603) (lf 1597603)) (node (lf 57727649128487) (lf 1089553) (lf 57727649128487) (lf 57727649128487)) (lf 140200551866551) (lf 14832853205)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 11275477032) (lf 4228243495) (lf 4228243495)) (lf 15637995717) (lf 6778806307)) (node (node (lf 84626873552489231146975240) (lf 3326251) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101716973625493) (lf 119858981978166) (lf 101716973625493) (lf 101716973625493)) (lf 16040730831) (lf 136905372803241)) (node (node (lf 14966841503) (lf 3490139) (lf 14966841503) (lf 14966841503)) (lf 105016045559987) (lf 52232641470535) (lf 9298226494919463764140))) (node (node (node (lf 1122439) (lf 8389615675) (lf 1122439) (lf 1122439)) (node (lf 8560118005452542083208) (lf 14630469637) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 855787295642878112) (lf 9298154428528259072156)) (node (node (lf 14161191059) (lf 3162383) (lf 14161191059) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 15704662122) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 58829979623499) (lf 59930162274341)) (node (node (lf 120407194837147) (lf 3473719) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835849238) (lf 117661971955796) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16174948557) (lf 131407546245291)) (node (node (lf 11476983971) (lf 3506535) (lf 11476983971) (lf 11476983971)) (lf 33539064504365) (lf 9076798002144061472918) (lf 132507192090799))) (node (node (node (lf 1286289) (lf 16980345020) (lf 1286289) (lf 1286289)) (node (lf 129204361715875) (lf 1187975) (lf 129204361715875) (lf 129204361715875)) (lf 14161600707) (lf 17114587351)) (node (node (lf 99516339626131) (lf 3473689) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187603) (lf 15301640216) (lf 3557187603) (lf 3557187603)) (lf 981897982156300482) (lf 1062975421309026468)) (node (node (lf 85837127663781805736280084) (lf 3547567) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279136297) (lf 128657491050586) (lf 66524279136297) (lf 66524279136297)) (lf 14698602707) (lf 59930565189709)) (node (node (lf 125905424130211) (lf 3391859) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 2040025) (lf 132507192107185))) (node (node (node (lf 9961593105864873607174) (lf 140203706269886) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218155) (lf 14630838362) (lf 15906218155) (lf 15906218155)) (lf 125908377182403) (lf 14967054497)) (node (node (lf 84022336846697872777953286) (lf 3227941) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6863008549520194945170) (lf 138549740404776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14027432133) (lf 8121032805)) (node (node (lf 2080595991) (lf 3178833) (lf 2080595991) (lf 2080595991)) (node (lf 16711622825) (lf 139654083887216) (lf 16711622825) (lf 16711622825)) (lf 12544200349672429731860) (lf 139104127639781)) (node (node (lf 3154452519) (lf 3391869) (lf 3154452519) (lf 3154452519)) (lf 69823216672815) (lf 122610245001371) (lf 679987))))) (node (node (node (node (node (lf 548883) (lf 1859795) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 3383707) (lf 96218610196643) (lf 96218610196643)) (lf 12819325111) (lf 999919527894007962)) (node (node (lf 1433735) (lf 8389599345) (lf 1433735) (lf 1433735)) (node (lf 15906218149) (lf 16107044871) (lf 15906218149) (lf 15906218149)) (lf 8412670172895966150788) (lf 14564335777)) (node (node (lf 819742003734659206) (lf 3375401) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 29140480991253) (lf 117659824472116) (lf 29140480991253) (lf 29140480991253)) (lf 15906611405) (lf 66528037642341)) (node (node (lf 6375858207) (lf 3490133) (lf 6375858207) (lf 6375858207)) (lf 33539064487963) (lf 121510599237781) (lf 139104396091621))) (node (node (node (lf 303109) (lf 136905775325369) (lf 303109) (lf 303109)) (node (lf 89464347826474012186542088) (lf 11275378728) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371806279240076607646) (lf 139103053766869)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 12482723857) (lf 12819243183) (lf 12819243183)) (lf 14027366537) (lf 7181459491)) (node (node (lf 84628054252200188107194376) (lf 3195187) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 846776247694688404) (lf 138550679928886) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040714439) (lf 61030211084363)) (node (node (lf 1319069) (lf 3514795) (lf 1319069) (lf 1319069)) (lf 105015911276715) (lf 12617969311018801217558) (lf 8523751535))) (node (node (node (lf 9739988966106397196292) (lf 8255266875) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 15704563818) (lf 58827831877675) (lf 58827831877675)) (lf 103366442483872) (lf 69825364451407)) (node (node (lf 14161240211) (lf 3326223) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849705) (lf 16912449553) (lf 132503030849705) (lf 132503030849705)) (lf 12175328519692063703115) (lf 13134568226422339960868)) (node (node (lf 120409073901723) (lf 3391803) (lf 120409073901723) (lf 120409073901723)) (node (lf 7010591510958326464662) (lf 136353669906516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5704933443) (lf 131407411765419)) (node (node (lf 29139809902627) (lf 3457387) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 66526426882073) (lf 1144046262788374734))) (node (node (node (lf 1679493) (lf 8523735135) (lf 1679493) (lf 1679493)) (node (lf 1417261) (lf 12080021511) (lf 1417261) (lf 1417261)) (lf 46734412128323) (lf 140202699612375)) (node (node (lf 954848892909928580) (lf 3277083) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959840787) (lf 17046683672) (lf 3959840787) (lf 3959840787)) (lf 5167996997) (lf 7047012391)) (node (node (lf 10805813397) (lf 3342661) (lf 10805813397) (lf 10805813397)) (node (lf 66524279021593) (lf 128658162139236) (lf 66524279021593) (lf 66524279021593)) (lf 1744981) (lf 62129722662989)) (node (node (lf 125906229469349) (lf 3252619) (lf 125906229469349) (lf 125906229469349)) (lf 16980091053) (lf 52232909905947) (lf 132506789224625)))) (node (node (node (node (lf 1335429) (lf 17114800375) (lf 1335429) (lf 1335429)) (node (lf 783718705347707014) (lf 3178881) (lf 783718705347707014) (lf 783718705347707014)) (lf 12819292335) (lf 51133398294557)) (node (node (lf 1695919) (lf 3195139) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 16912449543) (lf 3288719403) (lf 3288719403)) (lf 12027664488512300269574) (lf 122060556337312)) (node (node (lf 13745439023113) (lf 3506473) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363464596172608782356) (lf 131953475846196) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6375989323) (lf 136905372803301)) (node (node (lf 12819112095) (lf 3424599) (lf 12819112095) (lf 12819112095)) (lf 67624193450011) (lf 990910679573217428) (lf 139104396091565))) (node (node (node (lf 1351813) (lf 136905708208312) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 12214902838) (lf 101716168335525) (lf 101716168335525)) (lf 12819308721) (lf 14832804045)) (node (node (lf 1812127763) (lf 3227913) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 14362001425) (lf 16040452267) (lf 16040452267)) (lf 972891882010476680) (lf 15772442819)) (node (node (lf 50031738724379) (lf 3424565) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772698647) (lf 119859250413626) (lf 31339772698647) (lf 31339772698647)) (lf 1513254010252525584) (lf 58830516477995)) (node (node (lf 2886000675) (lf 3457381) (lf 2886000675) (lf 2886000675)) (lf 7010609527555859234970) (lf 122610110881943) (lf 7449960527))) (node (node (node (lf 368657) (lf 8389501021) (lf 368657) (lf 368657)) (node (lf 10994736874783114616866) (lf 16644087928) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570601027) (lf 12913148743045081579550)) (node (node (lf 46730922074131) (lf 3162391) (lf 46730922074131) (lf 46730922074131)) (node (lf 16174686381) (lf 11274616856) (lf 16174686381) (lf 16174686381)) (lf 120410282221763) (lf 130307766132933)) (node (node (lf 981886983952621714) (lf 3178813) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653869361651826838) (lf 125358687682646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5839151123) (lf 1071986469458493610)) (node (node (lf 55528357437477) (lf 3244399) (lf 55528357437477) (lf 55528357437477)) (lf 12685107381) (lf 136903762043093) (lf 1144045712696787118))) (node (node (node (lf 918828892453732484) (lf 140204310388959) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094042157) (lf 12482723847) (lf 4094042157) (lf 4094042157)) (lf 11953868503918561476612) (lf 140202699579599)) (node (node (lf 30238247673875) (lf 3211553) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170915) (lf 116559507521576) (lf 12148170915) (lf 12148170915)) (lf 6241755205) (lf 1612349146718289958)) (node (node (lf 14832345237) (lf 3342663) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297269) (lf 139653278580836) (lf 136901614297269) (lf 136901614297269)) (lf 51132995625029) (lf 68726792429613)) (node (node (lf 8412526037914533249156) (lf 3449251) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298010295745849426076) (lf 104576584816600607743361050) (lf 1085498367650955440)))) (node (node (node (node (lf 1597575) (lf 17114783927) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 1106053) (lf 1384489) (lf 1384489)) (lf 17114325151) (lf 68725718556701)) (node (node (lf 270353) (lf 3260675) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 196625) (lf 3154468903) (lf 3154468903)) (lf 118211393151171) (lf 827491)) (node (node (lf 48932092846103) (lf 3244331) (lf 48932092846103) (lf 48932092846103)) (node (lf 103916265447603) (lf 102266795671606) (lf 103916265447603) (lf 103916265447603)) (lf 14027448523) (lf 136904835899561)) (node (node (lf 14966579355) (lf 3359067) (lf 14966579355) (lf 14966579355)) (lf 94905178124558541550665754) (lf 1761367) (lf 9298240007368016167084))) (node (node (node (lf 188423) (lf 8523849851) (lf 188423) (lf 188423)) (node (lf 6789194545579406164104) (lf 14228168788) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12685090977) (lf 16980353181)) (node (node (lf 10134659219) (lf 3260685) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 15301640209) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044953874766004360) (lf 59930162520133)) (node (node (lf 10404224882845128286226) (lf 3359031) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835947558) (lf 136351925076026) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16174948559) (lf 109412288176132714901618730)) (node (node (lf 11476967587) (lf 3408231) (lf 11476967587) (lf 11476967587)) (lf 846779546229620890) (lf 8191327264458147414166) (lf 110621361578709332567638062))) (node (node (node (lf 630789) (lf 139104127525053) (lf 630789) (lf 630789)) (node (lf 129204227498147) (lf 17046741118) (lf 129204227498147) (lf 129204227498147)) (lf 13624713411) (lf 17114587355)) (node (node (lf 46731190542357) (lf 3375385) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 14227767320) (lf 3691421747) (lf 3691421747)) (lf 129206509461699) (lf 1062977070778040516)) (node (node (lf 6241394717) (lf 3277119) (lf 6241394717) (lf 6241394717)) (node (lf 31339772813337) (lf 138552827412566) (lf 31339772813337) (lf 31339772813337)) (lf 14698586323) (lf 62129722712165)) (node (node (lf 88255274378863047984037892) (lf 3457393) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665325) (lf 1777877) (lf 111225344864161882050265136))) (node (node (node (lf 385055) (lf 140204243271902) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 14362001415) (lf 11879686315) (lf 11879686315)) (lf 15369543875) (lf 14967087313)) (node (node (lf 47832447000599) (lf 3522851) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388627) (lf 128654135607336) (lf 12282388627) (lf 12282388627)) (lf 13758980293) (lf 1612349146315407398)) (node (node (lf 2214846487) (lf 3260747) (lf 2214846487) (lf 2214846487)) (node (lf 12416622761) (lf 139653681234026) (lf 12416622761) (lf 12416622761)) (lf 48933972254741) (lf 139104396091627)) (node (node (lf 30239321546787) (lf 3187075) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705591) (lf 121510733439179) (lf 1007667)))) (node (node (node (node (lf 873787397950718084) (lf 8121032793) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727112241161) (lf 1187973) (lf 57727112241161) (lf 57727112241161)) (lf 140200551866543) (lf 14832853197)) (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 12080021521) (lf 7449468967) (lf 7449468967)) (lf 15638077639) (lf 876643)) (node (node (lf 84628054144109948558278664) (lf 3178801) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103915996881045) (lf 125356540198966) (lf 103915996881045) (lf 103915996881045)) (lf 13893198023) (lf 16175145129)) (node (node (lf 8191210140627843104918) (lf 3277149) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 52232641470487) (lf 9298240007367613317292))) (node (node (node (lf 1237127) (lf 8523833451) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123400) (lf 14630821978) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 104466222612656) (lf 1826911)) (node (node (lf 10403111059) (lf 3211535) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 16107044881) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 58829979639883) (lf 13134568226422340206660)) (node (node (lf 102814874558611) (lf 3506487) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579116744491030) (lf 119860995244116) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1974481) (lf 130307900334251)) (node (node (lf 12013854883) (lf 3539303) (lf 12013854883) (lf 12013854883)) (lf 33539064504349) (lf 9076798001593970114710) (lf 140203907735759))) (node (node (node (lf 1417361) (lf 139104060407996) (lf 1417361) (lf 1417361)) (node (lf 129205167055019) (lf 196615) (lf 129205167055019) (lf 129205167055019)) (lf 15235342531) (lf 14967038111)) (node (node (lf 117108525670547) (lf 3490073) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 15704342552) (lf 3959873587) (lf 3959873587)) (lf 1053955576194228418) (lf 1062977070777794724)) (node (node (lf 10805813403) (lf 3490115) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136281) (lf 131956025983066) (lf 66524279136281) (lf 66524279136281)) (lf 14430134467) (lf 59930565189677)) (node (node (lf 99517413499043) (lf 3424627) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 1794139) (lf 132507192074449))) (node (node (node (lf 1302673) (lf 1148553160883421374) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 15301640199) (lf 11879686309) (lf 11879686309)) (lf 14295867589) (lf 14966988961)) (node (node (lf 84023517546408279781031942) (lf 3326245) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 139649252048936) (lf 1482805) (lf 1482805)) (lf 14832771277) (lf 7047258153)) (node (node (lf 4228112411) (lf 3375445) (lf 4228112411) (lf 4228112411)) (node (lf 1116994424628740264) (lf 138555109113976) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 12544182333624451366932) (lf 130307900350669)) (node (node (lf 3691323431) (lf 3416479) (lf 3691323431) (lf 3691323431)) (lf 69823216672799) (lf 999920078253867210) (lf 1666398938913718322))))))
set_option maxRecDepth 524288 in
private def p2462266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x315662a8a39043a327c62e4ca585a208fa651c37d105932864218837108229245208a3114a228f43c386d90dae0794240806f0c5a0f7c4304c9f9936289264ec7870fe1326e37c81a119331c0437e8a4918bf29041688c5e992f0f9c0374c5f9436284c01085d10a7e1fbc34886930fe2196c32f87890f16024403782b502e2110a62ac17d00a628640008a1118be233e07f8c55119d32560138025104627ac649c9ff125a0c42648c2eb06da0d3262fca39043a2894089811102fa03b4199833518be2934647c72118d13236452898699171b0c644c57f190f26bc4ec8984990b261c641c9a7126532064ff898098ff0dec4184c7d97b224c2634c5d3102220aa62fca39144a00a4013802518be1fcc3fa882318de27ac520889f125a2604188857f145228d463481e718f6200440a86d914aa20dc41f8a510efa291263dc5550b9616e432e865314aa210451e4c5f947228940fa8027004a317c40a8a5518ee29044428a4905a21c4c41189eb113e24b41888a2918eb0ddc0f3823898e7281c5024c5f944a009c0128c5f146231a44118c7713d6290444f892d062228a41bb83cf18e9317e5128027004a317c639882313d227ac454889f128a24b41ca8311077628a41bb8c7718f331d45204c778d2e31ba63aca130042079c190880905e20bbc36d8477003d31ce6348a2498bf28e40298a1914220a5c62f807d18aa22f2638cc1713d131be01480270d8631b65f6882298bf316c62f4c6b8cce16fa62fc29700a6286462a8c5e98d300a4013882313d6227c4d587191482319e34b86c298bf015402980030002238c4898139049e1ebc34f89b513b61bb42448c31181a28d210ec21d0df2317c07b8a2d0e0a31845264bf790ba0edc42d86370a0e2fda630c81318c13196509802105ee0bd400f4c6393ce240a62fc21d18be28e2630c3731059317e3828c5d949a2044629c6f9188d312e4168c1d86f224661888a28843b08740fa8113022205f407680270046314c07b8a2d123229344098c1d0456242444f892d189628c417983730699312e6118c51145130ee16c8310983b28b40fa80531432000450882911876307403e88bf1122239461ec137109204e261dc1f5145a312c1488c231452014c50c80011422307403e88bf1122239409b82d9187630f41ca8c5991522512625c8131895307628588131436284c1b9834f0822103c048491982260444013802312320a446298113022205f450c8a1118b201f460e88bc98b3316462dc8a913d2208a62cc17d00a62864000898b187e04e462bc8e318ab223447681a298a705f40008a1103fe30d2628c2d9189f009c0128310989b0dcc4174c4b87e20dcc1a74c3b857206841dd8373088d24661158393921a228c1c4c9f110450c2e3be885a843b07d4089811102fa03b40138025052e24641c88389072608740ff8a2d18761be437187050dce29344098c2314520c2c49588a91316276c6238a391896167c3ff4c4b8b46150c51a8c498bb620aa623c5d5105530ee516817d12320e241c88113022203b40138025004608ac484890d113e228c49689f11875311624685a30a2a1bb2621c98f186f27bc5054c2586f220b24b6c9e712d908760be829712320e4c1c4839103ea044c08880ed00aa014c50c80030002284410e8c25027207fc5168c371472152c61e88a91316276c61f807d117e224448a824f18831a7c3ff4c3f8a96190424685a2987b009c012892b13d230ee1858a291846208c5264c3986d6309a61bc0011422165c61ac0ff183a233a619c5450afd30c62aa85cd0b7530be2e8865d0d2130b64118c2b97d624b2614c5451469309e1f28446984b238c60ec88d1839308e175881306de0d32610c3e514a1307e1f2885a983b23b40298a190345246602a80530006000409b824d11ce274448c4c1b85b20f041864c1985ae0d540ff83110de624ac60bca0713693056281806e98271a5c3604c1181c2163a607c3e100dd303642285450ffd2fc627c8bf0981715542e785b8851f0a3c1264c09889a139c261847112e227dc4b04c078db61b64282878b00dd2fee2938bfa980b09843a94c038d321d5c3994c01930226ac2bf86c3019607141934bff8d321d6c3984bfd940e27025fdc2b501212fe634c873697ef09f40374bf584b60ee25f9c80310f52fc627d885897df1efc43b4bed93562fae4ff89ea97d303ec07c8b9697cf0cdc3778be5927a2f8e4ec89ba97c3032c2be4bdf876606743004bdd829218025edc46b0d7d2f6645189ae97af03dc19c4bd583fe0cda5e9c0d917a316942be8bc99792262a5e7c3b3100a21e25e6c66d0cd602425e5c89f125a0c3a5e4c8a912fd2f1e37c882a974f002c0e98ba6978b18ac0374bc387be2e725e0c2f905f6007a5dfc74d0ea60a2427d806e977b2e7442d4bbb901e21ea5dcc7c50f8602425dbc8bf176b016c44888b297671e8c3774bb19116002a5d7c6af09b61d425d6c6af0d62007a5d5c0db1753002c5d3c05b111627dc4584ba5940e24da5d1c7070d812e864078876973f203c43c4b9d8f0a1e0c0374b9b89b219ac2ff4b9985da0f3c1d94b978402080c5cac00b00fa223c4fc88be972722fc03e4b91914228025c7c9db140e27a25c6c45908ae1d2a5c5c55f0ac2007a5c4c701161d2e1e3808b44970b2e145b586fb16f12e1637e870116d1) (q (ReplayFast.packedGroup 6 0x241a674c9a711bd302e4088c0a99cf32dc52a4ce58e3620aa66fc7ad0ded33760378cd98c5e246623f858c822720442e08113105524064fb88e282271c840ff8a24822320542e48c571469001646c889f125a009c012882f03fe28941bd8918800705f409480ed0222044c001800501ee28b44808bcd979a104c2038a55108628c25e6ca1b14263364528883b107a20dc51e8a3114aa0bcc1dc881710f60d441558bcc99b3286c5098ca71462210c423884914aa291451e881710f221ec3e28bcc994f0bcc1ea83b2987b014c0008c3c993b334c41785db14692f1e3b286fb1825240651681a100a6286400081a311da223447181370272152c480841314aa190c5e38a4d193a29440138cd919a2306c5144c9d9026009c0128ce314520b6466e4bc7882629545e3841314aa286c509840f082202440d08cdf068a1b945128885194e292437c86fd05a214dc64e8a4099bf009c0128cdf19c7284c20783e505d60dac2238321069a06d4116820e920328b40138025120229341b98cc5088228a41dd8cd9062933864408a54920324045164c5d87ca0dac220490198ba29543728a25110a0dc44804cdf94520b64188892b125a22a444f898b13b627ac2d187ff0dc2208a66eccd90621336e179834a99b3204c0138023125a24cc44f88a51212261c6698a350bb220bc41583750df2335e1138a2499ab2f8c3794cd3805200946634bf7943600845fb4cd190260dbc667c5dd105d33362ee869099971efc664c5370fd9331e2a1857e998b204c175836f0695330e49882271983228c4864cbf8ffe24ac50389da98bb205c50d8a1310f621e4330866301220acc3e0835114921b9438082d518ba289265ec665197713643034bb99436284c40a840d082a105c5188091108e19bc5228bb910ed32e641b884114a228f42ae86210ca6180265bc8151963197443d4c9588f21632481ca1b0042217442d86390c7617a63c9806e8b3f205462b4005800a0fc451c8113022205f40768053004e00940008a110b3e20442f48a2d01fe0dcc63788d1069628a444882d51016319418888e5126604e44528987186628d42e784930b7517a60be80ed00a628640008cb114aa0fdc2f4459f800a28e452683f10006044c08881a101da1b94512859f145a20641b88c6f069628a416a89028b3f04440898003149a1b9451280ed02fa0cc42cf4bc7910229422cfca4d03422f1c514859f192932b631c8858978f0ddc5e34c5393d627f64ff89fc978f0fc40d081291436284c0298a19000228440d188ed111a22f4471813707ee0fcc52a807d0cba142c0cf8445058a0242002ca39000a29340018113022205f40768053000228446298a2d01fe234444888e5026e32b45128811004e009401185d3196a28a416c8311125a227c4848bc7044d32d61b7882e9963068440885d30cba1a442de849f105530ce0148025186532b61ba8cab902232a62e9882e98a7323c512881118a620440148027004a008c1138907121222a444f8937136a260419b87fb0ffa1bcc2bf8489146a173c2aa85ba9943009c01282d706220cdc5d2892a993710345cc4c99913e26da63fc72118fd30d6390882a800b28e40018113022205f40008a11000a30d2637c2eb06d60d2a62bc5550b96315632e85b892ef17442dc4903992a1c04480ca4911330b442224005800a2894372c705004e008c1c9c393044d1b8e38282268bd3315c09b459f8df23262002c00505aa1fec16b82df145228c41bb83cf0b3e29040f383208b3f1bf4637421d87b6216a002c337126e22a44f4800480f70b4422340059936208a001c113022205f4076821d144a315407b8a2d195a1be4002800300f629341ba8813105901ee37c8a2d144a286c010807b1002205c52a87010dfa328203dc7f70fea28b451281f50052009c0128c9114520c444958933115222944c589870afe28d403d86e70b4501ee094863f0bd228f402bc557195100165168a2503ea00141f8880506e20d1a002c3f106e20d3a001c0ed02fa0444089821d18aa03dc5168a2503ea06840018a4d06ea204c611834d14520b541798a311962240a001c0ed02fa0444089821d18aa03dc65686f9145a28940fa800305aa1c0437e8a4919562902001c0ed02fa0444089821d18aa03dc65686f9145a28940fa81a10006201438086fd149229041b882d1068e31d42038a291462240c1dd8446800728b451281f501da009c0128c9114520c4449588a91382276c502817d1436284c02b8053000a000c0008a110dc61b9438087ff1492152c2cf8a3d027221b447288e714aa224444c890112ee081403d828d052e130c5e6873710ee1ee45224cad945a28940fa81a10252286c5098cad149a0dd44098c23069a0d3c51482d510160bcc63283f1146232c44818843108e212452a8a45147a108c5e68cb389b6181a658ca1b00420eec1e08a5110b621742238507059632be31b806e9207014c50c8027004a000c0008a11062a24ac454894513160e5414b82051202240c448889511ca230409c8c3f00f932b65168a2503ea329e62e87fb18de290416a8ca7102e29544428a490e2632ae1b882d1068e31d42038a2905b228c2654c61d0c01329e16a8371069924d6453893498bb286c0108c9518ee28a452082eb06da32440f383251002205c1908a5502da22145248713180d) (ReplayFast.packedGroup 6 0x24444288811492294429f82c90c621a4c2c681a708fe1274037878f0fe10cbe4538910865b28e408b85c1102233d451483af145a0b5c196833519ae242444f892d18390cb62e080ed022e044c67540ff93de242a002c92b0621000e0768129065a000c07b8bcd1459000e0be832d187a239444888d10fea000c09480ed005200940118001142228e407f832f000a29341af812711b2227c4c0857f146a32e463d881514a90016197817d065a30f4472889111a2284400080ff14721fdc0018129004e009401186e3024e001446c83f1071e227c518892d117d1b8e408835714520e1e2ea8cf4800b20443fa8029004a008c09388d9113e26042bf8a350b9e1fdc46b88a9126e001419b432f94720cb409480ed065e29340888cb914a90cb6001817d01da0cb407b8a2d112a0e1c3718a4c984300a40138c668dc7286c01086e306a60d9c1b28a2514520bac610881714aa22144408a4914a20b441f2885b0646111c3c6878f02ce01ba610c2eb1436284c0108c6f1922103c209841114aa024444288811492294416883e519c614dc19081a70462078c03788e38f1a1fc246ec7890fe11b8e09480250046049c46c88dd113e228c496890d184228943718a2918a2312c51883bb11c630ec67046e38dc6205c52a8705110a31dc4408a49148229441f2878710b51b8e1b582eb004e008c1a681f50dc530860118025024e237c45289f311b2227c4968027184228a46288c4b062228c41dd82d519ff101c1d94c2186e2286c0108c21102e295444288811492294416883e5088e33f642d81a719db1e346764c2186e231bc411841314aa2204610838c99f7205c2098c6e99f32e444974387865a03dc5168003112a03b4654838699cf2e444c14cdd8f4e336e34b86ec99871a5c3794ca986a6204c63c8a2906c22894649c721105931e640982eb1846331465a840f105a1c845098021041e00640da8321064a0f8c2ed80e6989b1a5c3d386fb0ddd0e1e0118025024e2374451890d189a28a462588d9113e24b4409802706e631945188387062131962038cda989b204c611836f03ea33e44164c3b85e610741d9489581ee28b42e085c7149a0e164098c4c866333cc484432d800605f407680530002284451c832d065603fc468889111ca04dc19883851032286c5098021112a0d4c1b38365144a28a4648820904160bac6378b8b0826104452a8091110222145288a4907ca196c29b82d1064216fc11885270fdd225640c80250046049c46c889f125a31445148c6f082629544408a511032286c509802105d631bc1b583e5069a103c2088321012206d432d8b8b092a16fa1c6c6f90dfa31e21c2c3310002014c0be8a11065a0cac07f88d11122239409b88d3112a230451c881901da286c5098a19004e008c2e081170b92044451a8a550aaa30c42dc85250926197c6328091051a01f43d98c3b07e20e341c2834b06a20dac1b881f5145228941868705198530ee50d8a130b8220642e48a350aaa16e461885250cbe024431f811114aa009c012886d140a22a4495840f18de30ec5144c4b804e00940118127062a32ac46c43af86e6312a198ca4d00a605f40008a11065a0cac07f88d11122239409b8a3900060cc41d783530ba6312e40c882e97830ac404843af90320094011812711b2227c4968c511452174c65a4331949a0cbe1968a3910321704626432d9472000c0be812901da00940118a2d065e0fc419683350662312c52683af024e236444f892d19ce0fc41fb8a31004e009445fc311173228a21d7c3f10252286c0298a190042000450885c10b92044451a8a550aaa0ff41fb8a31026e239444888bf00fa0ebc40283b307a60f4466e43af8a1615542e08a1b1426009c0128c310b721224249865f01221ecc1d78a29062224ac45489b5103e1bd21d7ca1300422f041e783af04b6007c07080c89897009c01280231022324c09388d911ba227c451892d121a312c37c8227144a0df46544c939022009c01285c119ea28a466b8c931211238e02a8053000204dc471888d129f253c1e64cd78b822044013802318d220bc37c837d19ad33e601380230df21c8466b4cf586f220ba677c811004e0094618882b105e122437c87210e2a0de45128a4114521a5c60c4cab93fe24b2197c00301da00a4012802319560cbc1998113024e236446f889f114a24b44c089f319de295440a865d18ae28d42bf854112ed312e0138025189533be67a8a4d03fe28940fa8027004a2214411831114921be437e8a2905a233ba619c57f1866150451e8cf78ca616e267ac5d3102230760138025183a20ba089ccf514aa04440898a4c99eb170450d8021022629342e48a350aaa22044428a51149218c429f86930b1a21740d3847f192d33c629f871f05a21fba677cc75148132ae001812919de33c41a9835f19562932679c9ff135533c601480250046049c46b88d91152227c49b8981066e1ff416b82df0afe28a45188a35079e33c45268cf319362952679c023004a049c46b88a9126e0cdc16f8a3105aa22045fb8a5099e3173c6754cef81da170408b8ceb149a172451a8cef02222952677c5550b8233ac5268a1b004222044428a5114923284318853f14521a4c2c683e5034e11fc4318ced8f1e01ba675c02700462044417882b06f20df437c8a29144a0b5c1138337174a))) (q (q (ReplayFast.packedGroup 6 0x8ec25882410f4207d424483530de226d445489e910462b141ba85d51a4b085400e84989a470b645544d218eaa304a68fc8b100b5342e05180a10df21c1c6854d1d8c7e1a3a68dc63f10d9346637e882299ef20fc4238cf71599345e20684429a2b150c06c857c9a27322435f4d118b4615fc244846509612ec64468bb09a1f22045664d0d9a062a92683cd0713e5342e3f88ac09a131c1c5604d07991a15f2682caa5159a340e20984449a03028404f885511020eec1e08acd088633de2068aa899df03641874ceb90460d4c2234cbd8aba32f2671c247049617b42f5812f026a130425e8ba892e327dc4b84ce188ae13dc2434cd78aae1802656ccb9192e1e346564cb990ba216c31d8cec91bb14f446e4cb18182041a64bc3e9192d32a628084fd0dad32861b88348993b327464fc6350f22216264ec5e918f131ee0d386370d1931e642c885b0c6e325a63bc87710f6105c5fd4c6f8a0e01bc31b879c98bf140c2434c5780be0184051879d0fe1312e61d87910f26312a628cc3b0f1e1e34625cbc500de30f61f4885c9877216442d83e7178930ce0c6819908852f163168bc49843148c28b87ee938321544fd88a91382276c39885e50ffd30763df85350fdd2fae209887a97930f941914bb997d6208a5c5c65b0d11286623b86da9423170c66949518fe20aa43f44911948a1d6c520490d850a01ba485c85d10b60c8c0b78b9c920726a43d388d19152281443648cf86a620ba42fc6f90e2a0442118ca07135108864f7898e822f2f242d14053940e262a001cc17135100060768117149a000407b8a2d00a60d945148cfb00062952088cc211481014e00080f7145a045c5268111004e00940298805102e29541108a29110a22045248a51046228d46698985130e228c45289af12660c4418a8c510ff60eec48546e580fa1004196c8c313a2255a110c117000203dc0298a2d102e29545268003910a2204524800314a1015640081e70e261b62029c00101ee28b408b8a4d01ea04440768a1b1426014c52a841300aa208c43d88790cc6198404887c10e02292202ac41318de28a40138025004627ac4f889f3113e228c452892d121a237c1888315024e0b541dd81a106960d441b881f5144a088415c844280a701540298a19004e00940118885110229245288003145208c451a8cd31302261c44f88a511b224cc093831518a2068c1e688ef13f22542118ca51000628a40148027004a18c442e885907761d543c38777062a290452289310d320cb2001ca1b0042000c31a863700de05de3c783eb10b5000e50d802110ba21641f683eb1839000651c8001022e29340bb8815000629520bbca39000629545dc8cb08007210c41b8841107e22145188a51147a291452483d50eee188442f400181da044408b8a4d1472000c1188a2d06ca014c50c80250046000450886e5113e23640938177119d1b9640c8027004a24b4628831114620b54632840706e20d4451281f50dc908c608b8a4d06ca0444013802500460b5c188892b125a22a444f893711b227ac09388230222045c526823114aa32dc1f8833703fe327a118c1a1110a292437c89110dfa317c5124003822e29340018a2d01da28a451c881918de104c52a8a1b14261044207809105d60dac1a6802111a20d9c5128209171622144408a4914a214dc16883e50cb60c842df823117f61fba468c117149a000c51680ed145228e440c8c6f082629540888025004622046198a51024e0684671438d8a8216fa001c111022e2934514835f1472286c01280230042000c402881514aa24446198a25024e0ddc0d0838d14a20f9442d885d088e0c8c28382cb02de01ba1c6c11711022932001c0ed0222045c5268a2906be000c61d8a55187a29441f2885d0c120f940148025071a208c63b89eb1482227c481898111a130f61af8a39004a008c61e8c4b024d22661bb8898989706844438a490a7e30ba61ec029004a235c46c88a9113e25144c08cb707e2103462b8a31146a0b7c1cb88530b0530ee0888117149a28a41af8a39004a008c6198127034222144408a4914a20f9403d8911144901ee1bb807a986700a401288d9113e26044428881149229441f28c33146a160c304885c9867286c01085550b9618c42c7886301c633b260ec78d00dd0e364888a2506ee0e325fbc2ed079e0c82488c1ff0dc910f61bb82d10879231e4d2889d80fa2274463411781da045c07b8a2d195224425e6c3c1072d244608880ed022e03dc516891114520dcc4098c6514620b640138025062224cc45289871939244608b80f7145a03b41b98c78921728c450d8029004e00845fb885b10ba05943aa850700de1b143c98a4091cb24d418a48d18b0628d244ac8090e990ebe2ae8cf6822f28e408b85d306a6204441741179472174c08b432d914626bc36241179472204408880ed004e009467a83af145228b416b832d146a0c4449988a5130e045a196c3af19de28b208bc029004a30ca088c8950221044e0a483b8822328e42e080ed065a29342e48111146a29540898117103228b41fb8a311102294445fc631071f0f5442e43358f1201ba08bca390aaa03b419a411381da044452a85c9146a045c2e0838f103228b40898ca11452220452888a78c621b8e1f2885c822703b4089438f8aaa0cd650d8a13004230c42dc85250cbe) (ReplayFast.packedGroup 6 0x228a6cdcd99113e020c03f861d0ce5366644f865d159a363c564888111062b1456085d9102233926a0c6971a81365e17683b29b2b028c04e86f90e1612dc2418ab89b27101c5544d91865e08aa6c7c631113d3636050809f1a05362e3d1869f0dd9362617983b09b0f0eec3aa885a9b0b0fc443c4d5b8912356a6c1c0cb1afd360607083269aff11942c848a383a2304a118c231126d227e451865d113d35f63a283b89af7028c05087ee9af31f343a54d778eaa1afa6bac0d9062130360ff86ee913f2b344518aad0cea194c55a85451082227c5628811105e20ac67a8aa10e2a30341be8a9c981b303455c86970df21e9c1b98aa505ae32660ff87ff0dde32644ee4d699416341e4f7893a981b1c6c5604a05941626e64f789b8913f2ab46b48acd1146194c55a85451082227c550863f140930063ff89db115224ac4d483110aee1b0a502c6090146028404f89b51532172406c89ab0afa1be44bf88a9140a221456087f10fde215c3d0844307e221b24d5c5c901b2341c411489f9146194c55a8aad1ad2182456688410a8a18fc050809f010201fc61c8aa5184e221456083e500f6216c2218a9d0eaa1e1c3bb842715722af41768a990d321c2c2e4882313d227ac454889f132e276c4c089ab180217ac606857d1a7e1b0422682e1039e34e2613c0a1013e0d4c6134c398142027c61c4d699146018402e86530c79359e1a98d2a9a47264c4d3893e97a7006400d86b297a326344ff89dc914719d445148a58fe21e1c37e8ab891472ab455888a3158a170c5e9863f0c12028404f806100ba2a646868d690cae26bc31e88231ace2a8406c8bd11aa603dc4c38aa5114a104c499844307760f54691830e9acf1be405180a1013e0f94223844306ee21d454e87ef1acd35a6041807f159a19cc3108c669a1b170c2a180a1013e27a44f588a9113e262c4c08d651aa62a9406c8aa106d633ec2238acd07ca319e4408ac8935f028404f835306be3432451caad11462a644178ab10b8a150c31f86090142027c040807f100a204c4078aa51aca262c454897f1aa603646b48aa1088a0f3c21348a395622ab431f860911462a6208bc1171aa5228e1bc8aa10a86171406c8d5312fe261445488a3131626bc6b28aa510260dd454e882b18ce168a6b9c1d10629319e37c84890146027438a84af157211940e88c669ae31bcc2328d6f891212ba5e9caad0c1218fc6b78aa101da2ac42a18a990b8a2f4a6b7c07f14ba35bc5628cb5021935be0768ab10a86170c2d2898b115225fc2bd84651ade006c051809d0106297424c84ae9adf01fc52e8108996b204c65a4bd18a862f426b6c8230b4a35ae02989e89ad3032c06c83231541359e3868ac09acb03dc2d24d6392fe03dc454898b0b4935666ac830e9ac3028c05087b90eee1fb26afc6570d1d35762a1857a9ab71e843764d5980a624aa688c565029522862a180a3013a281450588a9114225fc4c78d109aaf12242584d558f4221da6a9c5430af935464f588229a9f2fb43604d4d8dfa2e3e3ff8b8f1045352e310885c9a931be42584d4789be181a635c81518d5351637e86c09a7b1acc4064d358f5a1bb2644cc890d89339e67388549a170b7c5ea4d0581ee0b7c19c46f18de22e462ee8ac491672e444d6489186de0bac19046f18b821bc444f89b713d6071455e889111662a7434c8d0506a63462682c0a1013e027411b824103ea1be4411844707ca2a846958acd19d71eb437748b38142027c0e8870b15420f9467548b186d6111a448c1c5157a1a6435a806100be2b243ce88b1153a342c05180a1013a208c1a98887046e2b040fa88910fd922c6050809f0e16208c1a9835d11023412448c7a10ddd22362a68bb08de3175c2ee8ac51a861bc454e870b03a22a840e481cf13ba26ac4c081c5157a1a6455685431a6a22341908a9906ce2242446cabd130227743788a9d039e07240e88aa10bba350c4d58ac50e162ab469f86990a8634d40e285c114b2286c049808300c2017450f8a991a7a182445983271802039c235801b014a02f405c800b09be222c44688b100b6183c3028ab49a7b34fc69e857d08d634e2459cabd130226ac3788a9d039e07240e88aa10bba2b143858d4306a6224644883e5159122462e0882313e6229446f89e91152262c5568d3f0a861a6452c8a1b01261d6c35f846b153234e42be861700b622c4459888d1122222c477800b01e21694090817b0345350e2e88ab09a8307fc3794d3f8d321d7423686be9a7b1a6435f85830af61d742a38d389a77049449b8a0711ad34e652c8a1b0126033c06b8ba89a6f211c16f87fe9a6b0b5417687ff108e2aa2699c377154134c634c87570e0e1afa447c9f9111d2ede5db807c9a4b03dc19d46f193ba26ac0e28abd0d321ad4030805f0de22b043cc87570df61afc6928ac5110e2b2442d885907ca0f54318862115422aa45568ab505b23032692c4650146028404e8083010229742ea87210476090425883751a49349e16b833889d71cdc39984eb09851bc64c080a30142349c3788d2f8eaa34b638f87f09a57028404f83591a1934a606a830e9a4f07142e080a1013a1be437e86bb04822b141bd85db0baa2a845568ab11532331e06c8cc68de326ac0e28abd0d321afc23286f0936b0d9454c46f18b82028c050809d0106020452e871f0fde)) (q (ReplayFast.packedGroup 6 0xdf45a38ad706ee2c140bc8b4b155a28dc1968b4505a21c7c4408b491c660f5467688df834e110a375c69716810cb610b8233163224b41a9837d168e2b5c1bb8b0502f222145a5417985ae0e045558a3514e621943758e2f0b8e03dc41189f113d227cc4ec8a07134e26ec49b898b11be0cec19c829d1c7e3874246848b1c3205e41964e19824a048402480cd115a223e447800a8dd71e8443c887d102a18fc59e85c701ee208c4f48a07126e262c19d86eb0b51225644a83b092cb279c4b2492d84662c6470c8aad146e2b5c07b8e51168e171c1af882313d627a44f989ff140e269c496893711be38b416882cb168a221c5a483d51c8732bc42e496393f2258a716c233163210fc22283bb079e06845828e4305ae0c34716833a9ca31c84727c5dd106939361ea885a9c5b07147164e4b836e07c20dfc1bf037a0ec2724c8090d521ab413283b09c8f03dc56b4e45838a07d411c4e43808a2b5c07b835f0249390613c83b09c7f080435186ee9c7b0ebc2dc8561029938ee3d487ab065b01f419684029c7309841d84e37900616da71ac4770dad38ae0f38bf69c3338ac5a38e2f1c3138ce29f87f09c63124c2da4e2f996e2cf2716c1f5046d38ae59e8833902220ca119c3710466204c40b8b471c3338645a54e178a7e069c70b4e1f834a051c0cf4e1d9c3a1bb2119c3711c3e2d1c1198b451c531c744164e238e2e20b2119c3711c3e2d1c4168aad14ea0dc463282f30692082c7118b4b046610fc1ea8e2791062d22419c7210baa20ca712c4d708c5387e1b882f30692082c6328a75155a387c5a58e2390f221ec294819b012138862a58b3e9c3f0dc470c4e1d8ff2169a70dc53f0fdd38664428881168a2d2416883d5087d385e19a87f09c2b120436b4e1383ea03b41a3479787720ec40b18bbe866b1e2c19a47958f2a01b43cb496993ee25a2708c2df07ee0e5a707c06b00d21e62706c5570c4e217466b834f8bfe0a240b18bf100dd0d1e1a78805068d382e15782649c1318ec31c806e995f18d46574e07901e20aa702c325064205b40734e0380621b6a700c9ff0a8a37fe4ee87fe9bfb07fc6fdc69f17cd37e60ff8be6978301045e04df78f82107c43c42c7858e1f043f74df5805a00c42c84df3902217546724df1884a21ea6f7c65d1af537b616c82d7162d37ae338887a9bd307446f188a29bcf2a340484de5901e20545aa4d378c02180c23084de97a334dc5e88d64917b27dc45e4de398fa0c326f0c45709bd377e37680030d7d3776016816d19d9376e3ff8bd10b45376601680310b25235603e80fd1186274446a4dd785b20c326eac57b1ba7321c3614dd1883a0d426e7cbe5066d373650088549b971bec35f4ccd8e5e028c04f8ccc9b930eec42a4dc78bee20324c1c9ef13053716179880c935b27bc4d648db93de236a6e0cdc115610706040805f143e29740e04dc38d3e1eb4606494192ba25026e0c72f0146027c6dfc5d10d212eb600d80bf1a8d07060e08bad04c936f6062814a9b770bac4064db98c4222826dbc5a30dda36d65f18990986f30dc4ef48a191421cbc6d9c0a3013e1a426d8c6a91019366e05180a11b35275e4ec89d69b5b02040418dac9b5f20542da4c838aaa16d2450c8a11a85261e4c38c83061d36b635487ca9b3b0f945504d7b902a21da5dcc787110a2b024c0cbb9130122864508b909a571d5c6334d0d9a460ce24c7cba512fd228655a805d00c218244508643159a175c4c7863c9a0b1c443f84c678d321b0261cc33917d20cda613c3531a56309c55048c1918201f24c7caad0a962a642e08c3915821c046d380a1013e263a61ccda70b82028404f88a5131f26ac4118aa113d20f945038443126e0fc4209840d154a341455448a1956a152c6ce8acd1082319c2cb85c100fe2974304888511022b045648631155a2a6445086f9104626ac6868aa118720432450c0a30142027c3f88d7b10ae1e8422183f110da282c45089ef01b2263c5508d6518722a92633cd9d159a319c6d4ca991b4f0d7c1b28aa518722a826cec05d00c236a46ce8da71b5722943808ac09b5326bc54c4d9d956a01740308d9d1b4f175c31e4d9d8a96170441189e9140e262c2d280ed0c1218c45568d0d1531229605180a10df222926cdc7870fd9316e62d89369b33006c0a48d469b2b202c26d8baf075a181a6c7c8150b7134062a58d649153107443c489f957a1ee43f6472f9b1e2b246cd8d991562227c31f86090142027c02f805d1b3a2b144438ac10c3a19d455a854b10761cbc68088a91316265c2f681291b2a2a942098a990886171c2d280ed1b420dac1f74da1902e020402f82f310f20ee43dc8351037a09926cac83b0a9636846d34d01814602844f489fb1b2a2a8468087550fe21fb43dc8abd0eb61c4455c4d9586a60ddc54c8a9d0b8e36544114da7932e276c2f687ff02520b5c16f8aa11b4b326c5544da19b42368e3dc869f1579368605180a10fde2516388869715711cbe41d863f0146028404f8445088e0fc443a840d08260eec3f68aa9154a1d5416f885513f622a44a2899713b60e542f587ff04861cbc25c86950ea62af26cecd9b113e203c6ce8d9f8bb220ba6cecd9b101e363c564889f0bb220ac6cc8ab11b3a0dcc5524d9d8df20d4c1be8cf5153a2a8454c82d701ee1c6c5608715157207fc3b2833b0462) (ReplayFast.packedGroup 6 0x1abc4064e6583360422725c47f095d38a623a84ae9bff1c243868b6a9bd30c8c19482ef03d933763ac876516cd329e5278ac500dd2a56006800f05f92a4658f8a6116012a3656d80f716392a262c8816f0b192a16081834a950320ec41e8b2e94fb0a3c1418a7984ee1d3253ac45708f22992538c06b029529b6017802d065129a64ae86f30b43168419d4a658e96296c3cf4a53836e294a530c1d1183529761928323050a07b2418c5db0e2a20c252dc74b04fa1d4a529c27903d5285e5c686a9090a13743a54a13839e304a503c6ff1bd127fe37d8cdc803f292c00f49ef947627ba4f3ca3713cd279651789e493c7294c4f149e1949e27824efca5713bd276e52389da93a328ac4e849a79446269a4d1ca4313452676513899c933328cc4cc4997947e265a4fcc407194d024650f80909327287c4c94979943a25e201ec02b007900ce50a803292b700844ad49f7805e38a2025c02b0095011e04a8046809302540244047806a011a024c0350091024650b8090802f005c0484015802a0242009c0130121007e544801e93df29e400f49e794ea007a4f2ca6d003d278e548801e93c32a3400f49df952a007a4edca85003d2746534801e934f298400f49a39502007a4ceca65003d2666538801e932f29f400f499394ba007a4bcca5b003d021e043801e810b021400f40438086007a020c041003d00f601e801e806700cc00f495b9426007a044c089003d00fe01f801e80b7256c02d400b92b6002a492c95b124924764ad891c91ff256c47f407d934601f24b9c9a312f122de4e888b69137274444d489793a2225a449c9e7112523f64f388fc91a7279c46948af93ce22ba465c9f91195257e4fc8972922b27e448a48fb93f223ea489c9f7122523ae4f788ea92bb27fc6ff41b393fe06ca05ac9ff016925364ff8998928f27fc4a348e9940e23a2462ca07118924a650389969193257446448c392ba230a493c95d129923864ae88e088a7269c2294189934e062245dc9a7117523de4d3899c91eb269c4c947ff93ca1ffa479c9e30ffd23ae4ef87fe91d3276c3ff48cd93c21ffa229c95f08a50ba649482e89197249c17441b391ea06ca464c8f70365231647981b2831323ac0c4415d91d2057205ac8c90169230e46680b49177232c05a407d918a01f245bc8c300f9016e45d805a916b22d402d489b916e016a005c89b0015225e44b800a9127224c0054e3b8e022b0452586f90e0a2be40f384830db6201c3558a890d5a007c070859310120c9c0b886df0512141c0374c058d6230124e0c8391381338e4238ce29c571e9c71d4ddf8d2e377a5f4c03717d12e5e01c8b9699fb027c67e4bad8aca2eb26d0c41d1b4126ae1b289aa9b3315946cc4c77808631da445c0271115315e0508c5699bf1a7c66f4ca38e2e328a451c6ff11450afe04c82be8347025c0d142bd81320af20eac02703a9075e01381d681fb00dc07e420580720812247c03b091d11c60148470981300a4604446f805211ba297c09b0a5d011e01180468093008c0244bff90722ffa714c2791c9537861bc8bf699630ddc7154beb902e2faa62fc03118bd126601f8cb085a7010c24c40e5805a0392074c02d01d1039e01680e6851f0284169404b807a012a134c269051d2fee0218bfa820f00fc0834109807e0422086c03f0219042e01f810a8427010410940eb805a03aa0f9c02f03e508460208210842b010410a420f8082083a243c031090d07c601781f083db00bc0f641ef805e07ba0f5c02f03d5338627b8de0988300c46704c378e2e20c2445c6970d421a8c00581d7111627dc47c490b8b8e35920bccaad146e05e42068b4b121630dc5a483d510ba216c31b8cec986f22045a3893b86fa1c74727490b927605e42038b19081a2d2c1f88aad146e2d144428883168e2d241be881107aa3934485885d1c5232bc59e8b050c421e143d382d7167e2d0c2a58643188230dc4364e6389b217fa72ec4d90ea138a641b884116922cfc4f6c3d51a95242e1ea8e2b1216216c42e8bf71c1e141c0f1806e92170bb4485493b82f2101c58c840d169629d45568409081602441f88e5d05a238a41a9837d08620ddc5a38ad7160a220416b8b490a6e398c4f7893b13da0ce407b8b3d0cb61a3c34886370b8239944114e6391022d247318aad146e282c6968ced0eee18dc5a1868f107e346a4eec9ff13ba3102731c7a10f5a1fb43bb8b429c5339741688179081a2d2c5568a371c52398c5a3888116920f54676885a9ccf196c3484e65955a28dc37c86fd1cbe0cd45a04e6387a6069c2234e2986fa38a2730c5290a361fba72fc7eb0a3a1fc272ec179081a2d2c5568a37168a22144418b4716920df41ea8e4d105e217465786830506111a72dc4d90a55385e022823e970f0d5c5eb41799c2e0b440bc8b871cba2d1a70bc1790df22ab451b8e5b1cba2d1c5c3853f1c2e1fc422183d3066939760bc86f913b1396e0bc86f916821bf45a389d986fa393a4e3c9d9138d24be4f7892e9cb3190c59f49c393fe270a72bc15f0881395624086de9ca7065c1d94e518a962cf2717c7790ef601ba716c259076122f645e807c9c3b09f41324e198c7e21f24ddc2a1053e0cda4c5c0d507920c3a49bc7fd067522e602d89a3117124b6321854b0b450cb63fc86be846706442224179842e08cc58c892d06a6)))) (q (q (ReplayFast.packedGroup 6 0x209e401882715ce3fb44088b5910262ca407b82d706a63fc44958ba5067607fc1be8afe9fe3204c59482d7104a20041a98311038a1b6c5b7837d03a22bfa7f7c3b304f60ee27f6c0cb01b216445a54e2b85ae1bec34b88a303fe26a460b8ba50dde0cec19b81831c553fae14b81af04993fa66cb83b7055a38727f3c1e70db134ae34c8f8d1a553f964d6892f1fc71b047f0c7fb06193e76318885910ba0a247ce806f0a0210dc3494f9d82d205b47ce4fdf883a0ec27eec4e708dd3f6e7c686be974f072c5d34fd98d3a0b6c4ae4fd786de0d227eacc770b693f4e1e0860d190b0c3c642857c9fa3064c083429d86720a7419d4fcf819a0b741874c0f9d2e303a5d9c69f17653f3636886d30a113f2e00a8017007d3f260e28c1a9f8f00b40188594971714dc5c54fc58bb20e127e1c69714853f06232858c9f7f0c4463e899e9f7b18c431a8621114228dc64b4d9b810602043e78d9a9f77190c5a7400591d200127dcc53d0d253ede5118c969f6b0b3c2214fb38a8a17b27d8c0b701c93ebe16787ec9f5b30ac1874fab8b863bda7d4c1a904d6093a7d3c70715e93e9647089948aeb06bc11140af815e3bda07ec54301a615d407e4fa38c2e185475f4fa18afe3e7e64688f29f3b18c42ca858f0d26200c252882a9f37150c5774f998aae18742c74f9782ae068a7cac9a907062ff460148c78e1234aa327c8c70c9d3e4e31b885c9a5707446954ccd9ee21df466688589f2317746d98715105620047018c9d0c6e30f27bbceaf0c6e3dda7c7c65f0cb63bba7c6cbd911993e2e01a803914fe07441134dc1813e028c6e0868e8bd31e442f44f899e06074455b4f859ee22d745238c4a9ee33dc4354877d005e00c436e4db39f0a36ca7c3c02d006228dc31885949f0b027c051872f0d253e0e3188f818aaa163a7bfc69911d13dde7578bbd07ce32ba51fcc7b001a28fc310855d1eee18040d2814a9efb00ec01b85a69ef722f47bcc8ab008d0a46115822705220afa7bbc6210ca61a327bac5f10bd604d4097860b17513c7616c83bf1e393dce23687671dd53dc618583e919393dbe3ab86be9edb325c42e4f6b834a110a7b4c60b0af53d9e2e886310aaa3c927b2c0d90afd3d8e37687f90b453cfe17a8f3e9ec3120c36b40fd81fa16927afc6a303f21bba457c8af11693d7606585929eb715542e6858c85270a4c114496592ca11ba7acc4f70c093d5e38a86d899df0d846774f55890616427a9c54d0b453d462a185a29e9f39dc3024f4d8bb63c927a5c51f09bd3d067a085fe9e931dd436b4f4796e61a645b54f4585ea3d0e358880c9e83065c3024f3f841a0d2279ec1610172039279dc1610b253b1e7638b1c9e730efc1874f378efa218279ac1c7062134a616c83bf1a513cce1fd83f917253cc63b78a129d8b0b7c762417d8e221b6209ccaa10026005c00a89d0815f05f40578138933f1a5c37f86c28c33186444d899e9e5f00544ce4f2d802a2782053c0a70a9e1692795c70f18c13ca63d68b729e4f120c36f4f2589061632791c1c717513c862a780af0b493c7e23e858c9e3b036c1894f1b8a92034c2be4f19989a3c5e5f188cc88cf22f42338b929dd3189c42c885d0aae3ba41a74f158d322c32789c3bb10b93c4642e885b0f262f12233cd1f08ce223a787c95f17253c3677f8b9d18753c2e2a18b589e13261c6a94f0791d226a43604f0597b21b02781c095013208aa14ac295053e088a233c54708ce15ea780c71510553bfe3168c3c9dfb03645114efb8a8e1a944754ef98d62095c3a64ef78a86169277ac54311d53bce16c83bf01b60c3a778c19108853bbe00b801300813bb635487810db93bae0e886c69dd30fa464b8bf10a0a18147748592869f217442c834f0c013b9e2908ce09c1b189c42e88590512155c6ec8e0d1dce05b40378bf10c0a3ba605c8e769dcf155c3138ee58bb6163a771c3631d9b0b647664ee1862215c63fc85710d853b7e2a3854917613b762a988928ee71dcc02d89cc8367092c0d94edb83a2360e6798cab0d86360c1884ed99032320a76bc6a51dab15444ae4ed383fa07e45ca4ed18db61b5c14381ea9d9f1e1c3f44ecd877a07341864ecb9292266c67183949d931c3c36c4ec787ee2f52762c3f706713b0e34f8b669d831eb45b34ebf87f60fe45db4ebd90120d2a75dca4f158a31e45b94eb9826a2ea275bca57159a2ddc63cceaf0c7618e45ce8c78956b2ad400b8013002a265a238c4710016259a75ac941066d3ace16c895c9d6324a45fe8ce30e653abe42c885d07d22e72756c2f5041d3aae5f884630a0a140c42c4ea988da15ea753c9eb1d4b1a5c4ae4ea38a961692750c84310822cba74fc2df066d3a76129874e9d37146c29284b49d3309843cb4e9781c60f8c1914e9581ee16a2749ce9315d60d9c5694e9386be0d745674e9196421d6c58f4e8f96de1c2c57f4e8d866a01bc24286dc9d170abc15981c29d130984717874c9d0f38bc3a54e85811e14843a98a5b04c53a0e41e883916653a06021803f0b7539fe29282d29cfb20ec41c8b5c99d71a7c6754e759cea39ee5bb875b16dd39e63d187309cef065c0a54e7596ee39c45b74e738d2e1d6c35f4e718d321afa66eccdd16e21d6c5b44e03805e380a6a0cb6f15fe35045944e6f805e00b41924e6d8d620bbc4064e6b907a20dc59d4e698ab2) (q (ReplayFast.packedGroup 6 0x3c006887710f218fc0ce83f1068210545178091134e19bc81d8a3a862f0044007800d073a278481f880b062e376451b90410022003c006839d13c208cc16a86e310b221744e887550f0e1ddc80a8a43148e0dc44ce870b20a50c5e8208011001e00341ce89e11f6e08cc1a982d50c1222044f186310c4228dc4cb8545208a291c18b878714861a646a643178022003c006839d13c22024018802f0dba0c5a822c2330022003c006839d13c2287c3bb8f71062f216c5218317202a27441b889a7133a1c2c4d550418022003c006883f106e210c4ed89e313321ddc7264fb78022003c006839d13c2202c018802d0b8216448208a368d6f32044ae86b70af508ce008800f001a0e744f08fb714ae40fc0078011001a08cc4f39037806200b440586310b253ede81b8805206a41248268031005a202c0068011001e08cc4f385931bea20143df867510ed08ce81b88051f6e295c8228a9510f221ec3e087bf0fba08cc0484a95881a104c54a50459f6e295c822885b202a104c81a5045a0aa2024018802f0dba290c7db8a57208e003c0068011206e27441ce89e100ca018c822836306b2289c4f282d105e6104c1f7843ea08b4114008800f001a0e744f082d5104627ac655830d03a2414451350559f6e295c007800d002240dc4e888050776216c4f183c1133210346fb887910f611043df819101213ede8228011001e00341ce89e1206e274450f80671102278c828899d20aa216c42c86090c42265c2a289ab1f6d4156008800f001a0e744f082d50eaa1ddc523883f20a61e1c521505386c6074434c86c1135226cc5ec88e9126a27c4188856d1045414638f9043805600bc82150458022003c006839d13c22024015802f0df2380c521870b2089413e0ce8197076941360488df708462a52825c66117dd40d64029034a09310842128a94a08f0044007800d073a2784820c5c9144540de81b8a570022003c006839d13c241045365045944e410e1688240a0830f9481fc88113c540de81b865d100a40fa81bc805206e40fe43d88770f821efc20b8090a06f28ec81b82eb145e18fc81d8a22a07b1f043df8090a0770044007800d073a278416a880b006200b407b835f067224fc47a890b1f5640e62a589e7132e18742c9503785d628bc1768a33100a0fc41fb8a57206b21e443d902d8f821efc80bc66301210e761ce8a2b05d640b453682ed202d40b61ce83791455404e0e88fbe9dfb2384093439d873a201477e8c469e33174c1c24efd801a003c0088f1913c60e7440285d50e2a1c844178a43133a074477e89b311461d5442d837320293bf61a9839d202628dc16a8efc9e330e748098a3705aa0044007800d205a1be478c87150e421c6c521899d003e07443b28c1313663bf649a8efd06213f56402880b0cba3f52816cc69073b20148168a43073a292c815c71b201d0e76402839d201f1774415439d801a003c008839d13c61d9480789d11e320b5481a800d0022003c1ce89e3201e27441e0899905e628bc1dd87651e32287450a88831c56295c513902b081a0df43318661087e0b1404850358022003c0068721140e2672819c805105d403e1bc900e9e33201478c8a2b2063177467a4f1994460034007801106ae0d844f28a270e4231821cec805073a333a6acc5430b8a03646ac8d64873b0d4c007800d00220e7442e831713a20b541dd902d14860df44ce88590eaa281a1ceca3b100a0044007800d0c1218c43108a37132e150c807902d1486177441586f90e361c8400f899d0d2e3c641ce846b206240ca1cec39d206317145114f19806200ac0088677187339fc257439d8d2e150c008800f001a30e41ce82f31466269c4249030873b1a5c16a8a2f03fe0e7452b88411e310e765178353100a0b5443d839d07e240445114c3986a6201416a8a1d142a0084320864314ae21ec1ce83f1068228cc5178849200230e2819c57b130a2f6435f8dd50eaa074442d8317145540b64048031005e40b2818c54305aa0044007800d12ba23cc4c68c8d1aca34544f282eb145540be0ff899c873b201443d8ba1056a2024032803100ce00bc210839d0122216c3df87c30f3240b638a86daa0572014814c40d10f5409e37980f51da5409631f887aa0471d9400f50219106007a80fcf1b03a6072c80ec0db203711b42358ba8a03314843025017952a0c5c8075015801e00341f283d505f9404e40585cf1be9404650f8011001e003407b8339127e23d46b28ef70a96279c7068996a01f20146674f818b963e02633c1d318cd40363c0877f00dd402e0ff86a1067603e4449500980d601a43ce4db58b4e36d437950078e3612da28cc45d0a320b4a802c48b091a2e52801c3eb07da01ba60ac85b10b20fac1f68c14921b216c42c86d902e22432800c9410ffd3dee706862710ba21641ee83df0a0a01ba7b2c5430b8a3d92413cf7b16de209c232881316520b5c4088b5906a6120c5a5854306fa2b9c57f80f70b8a03640ff833b131e15fa7ffc7750fd13ff62a185c501b2261c2bf4f7b904e1194409881116b20d4c1be8f7a9ff714fc25a4ff988aa0b4a7fbc53f0d253fd62a588ea9ef71a5c35a8b2905ae2b2c5498aff03fe074437f899f135226cc60b8ba5065e3504377833b044e12344dd80fb01ee3dea7f9c9b70ddd3fc62e28d149fdb0ce45e5cbcb1271) (ReplayFast.packedGroup 6 0x44007800d046e274416b887d07e234ac5d088771af6278451d9047062e380c41189e9174a0ce407b8a22a02b0d5c5114fd3910e007a1cec54507393ef6218868c9a57200c43b4237846600b40178325064e10a443e4067945e08cc0168011001e00340178067082e34ac4f08237145632dc3318a3b10f6200c18b9047064a0c9c7018377079e26744d38a3303fe03dc16f882313d237ae5d2833a8797226c4a983ca846f0044007800d00ce105c11b89ef102a37aa6faca2705a208ea18bc801062d08de03382370022003c0068d2b13c2105c3d0866310f6200440183171c063ef44f385d71be93ef65178359104627c45f18e3f13d2014c5d289f3034a165c16b8175143a2854008800f004200344d3810b01ee03640cf829d0b4e04a445d90049c0700c40168011001e00342e085c3206934ae20b880f14db198c43d4a1f8e1234aa1cec0d91fa508f6119802d005e40da11bc067047a08dc184c41710f508f62a08031005a0044007800d102a28ec2a19038846f0044007800d0cda19c480a4067945e08dc04787c1055e10543e282a9056608f4184801100ce137c1ce8a1f05a61e6e40a887a873b1504018802d0022003c006839d13ce37d433a85928613291c3cd8e0300220034007801f005600bc1848a6d0d9208ec4ce8be78e06418a536c79b1c060044006800f003e00c40178a6d0dbd2a5647489e894db1be48318a9486130044006800f148e1e6c701801f006200bc36d86f90e32419a11eca2f046e1f041578415056600443e28067148e003c359830900ca1e643cd8e0304791e6e1198011001e003441c884713c641844cc423d94860044006800f003e28bc7de823d149d0c26008800d001e007c1198541061220321cec011001e00342a2854320990c26008800f001a203c4378a6d13c108de5178065001e02443df85290a4e148c28e87c3042a09941848a1f0022003c006801f17ce291c3d0823300ca019c70182370f364184519884707392f9e018802b1a910e7634f87a1006200bc5f3887b10021b6c38c839c97cf1e84008800f001a0fc44388be7144e328c4f090470ffe25744a089b713d60ce4376882301da166c2e085bd13dd2f9e0ff904917cd4186206905587aa0ec2829c233005a00bc1f28326a08f08cc1a98359208d0e76008800d001e00c4015899d03fe1bbc4df8be3128227c4824833707e221ec407839d13c14126119835306aa411e7378a2a846f1a7c018802b0022003c006802f0dbe1be482389e30dba216c40083d507ca21ec51989d107e210ac2148237133a07fc1aa86ef17ca3a7a823c6f90022003c0068839110e293c4078ca320cd40de1bc83249c070044007800d05be380c2068998943f08cc03280630062019c006802f143e052c206887b076220041ea879b0db9287e2a08011001e003450f8607102a40564cb854b14750c2604887c3148e003c10a8011001a1efc00f85230a4e14a4517806314860c24527880f202a21ec50f840d02954056407887b081a28cc16f8847047b1bec015802f20c6289c1be872104790c2604887c30022003c00687bf003e290c03380650f3214a41848a6d1f7b1bec008800f001a221c4f1885b10b20f947de860913a226ac4d34e0384660044007800d05be0b5c4cc8a2b1a9b0f3c1d84a6d8a8200c40168011001e003443d88151476150c2a589e7132e164c3139046861302443e187bf00ce01943cc8011001e1acc5218a47042a003400f8a2f081a21c451982df108e0c248234a1f8a820044007800d0c0e265c2a589ef020e16fa184c6fb06110e7625783418b82208a184c233005600bc406885b0a8210ac2149063046e289a119c0650022003c033800d073a2784119801f110a295c50f830920aa0d048328799082a105c3e180908613287c5218011001e00341ce89e10466007c81b8a37110a295c8248d4d05aa019403382eb05e62fac4e890611466197433086570cc61a5c51d8091132e380c2e187c5109223cc4748a470f3232344d489e90eae216482f8c130612208a50fd0491012287c018802f0db63dc45238a6d0d3e414c54ac719144d29b6008800f001a0e744f08233003e40dc51b888514ae41246a682d5145e405442e8621132e15144229065152a29b41bb9067a0c62672832c3412092003c008800d073a2784119801f202a21744428a57100a21ec33086630cf20244154844286830044007800d073a2784119801f110a295c402834110f1418e3d1869f1931414e008800f001a0e744f08233003e40dc51b888514ae412416a82f317d628cc32e88471476380c2e1895d13d60044007800d073a27846a69063145e414c4115063801e0044006839d13c2353417589d106c6208a830c805152a21e281bd0372091417e008800f001a1824310899720bb15142be505b8b86354a82cc15b02b2354a82bc54513554156824901510b5414e19590490022003c006839d13c20d4c1ac8a2b202a29b21a0d049152a40541a08a6ca09b27bc3338996a0930044007800d0466007c1ce89e1208f221c4f15045900a1034820c65710f540ee105840f068d40d62c889e69f6f097c3a64e03901600c40168011001e00342a58543132e279c31385929a9b0044007800d073a278440483178df2380c37e8a42846708cc18b8a5706821f043df8091082e40d21a0c8050022))) (q (q (ReplayFast.packedGroup 6 0x265a010c00f001a00440318a4f13c2414c4e8802f14861bf45118363104627ac67988a303a2267c2788cab190200b450e80210bae28dc4d380d908d60c4418a8a1520b209d468f4a4f9cde019a4a9c06712a6293c737c5dd0709254e033881720d6292c5f5841312a5289e832834a92a740b443c4063801a003c00889e300ce018c52b88811106293c525823386e601962ee8fec80c7019c008800f001a019400f906b149e0dcc737806280cb019c2098817001a003c00889e3144600bc521904913a2254c4f0806306a60dc44ce870b03a2208c4f58cab183626646fb8fad10f5018e0338413102e00b42cb823300ca018c006834b20de0fbc220818d0211254e016859700ce08cc1b98f870692419c1a5402d8022003c00689ef001e00340088067005a007c8358f19149d00b6033802d144e02461b89050805b0044006800f042e02444f0895314ae1744016495380ce1974209904d207a21f2016c011001a003c4d38367005e290c3858a23005a22044f1882320a63e0c4f589d1146e33cc6408cab03a2036418883150ff61ff416c86c104ea254a7e3c71d1069288e51185c100ce3f1c51b85c9070a293a7e3c0671f8e3f145274fc7801a003c0088fc713c6019c2e3888113de405452b4fc78b8218c47e3507b8326042283cc7db0d1d3bde0e98314806303d43228ef6805700bc018802b095e12cc29f8722a0ef0b64503504d80ce2064119800f0116041482650758792035418a5073854a1112838c54b20e1419e007800d20cd285650a802105ba0b6c5d850718c861692837c0670466107443c834910f60acc7d6506d8f8621da737c2331cdd417e2a185a6a08717fc294874aa02b104c65b402f8022003c006901513c241b44f188871496410c033888114ae104c40b8031005e417c36e86db0fb221e2836c011001e003480a89e1006200bc8358a4b0f0e1c4436f506b80ce08cc006888514ae205c5f584131f5a198c32e8879056641a60848350a0cf083c0458108a0cb0ac4107505f9002019c119800f10f221ec81e87c1033641361078350a093019c119802d005e0dac1925047834a1a2a821c06706e21c4c821503f85c615244ae4d1d8342347281cc3db064d405e30486889f8720e44ee4fad8cc2405a791c5c51ac93ad62a2860d0af9376612f83b8999b22d451fc8fd03ad28be3ff81ff1d6928ae12f841f077107360e68f22930f3eb4411423d81b217144c38d1481231c6c6ec4067945e08cc008800f001a00bc0338a57012228ac5278de113a20b5c51f89e307aa2174304823d1a96265c4d388410a8a40dc4f785d3199a3f0c47583f113360ecc094886b1f6540de2a285c51a2a190c6b14a3f801e00340088a2b149e019c52b8a3f13ce00c401685d90b22200c4158011001e0034817c71b204128fe5158a4f147e40545214ff383fe3fca80ac031005e1c542ee86db100220aa51fca3f14453fb638d8834947f28bc007800d002200bc0488a2b149e37844e8806714ae220c5258a3f144e0df47c3c71d208528fe34b80d906ae0b5c0e881ff0dfe0c44498892b17c62e943778869066d28ae0338a570022003c0068a3f1456414c81f4f7f815204da51fc06714ae220451f4df587fe03cc19c4dd9806200ac29f85d1096d28fe51782d70122019c52b8011001e00344f183d5134e22145258a3b1a9628dc06c85c90022003c0068997108228fa523c8f30ffe2574646893513d615fc18886bb104528fe51b800d0022003c4cb854510ba216c82f87770f0e25fc5238f7f148528ee318885c9467155c2c9495381b2172450e8021135615fc0ad84ef079b0f3444d8952812328bc0338a33012228fc5118011001e00344f089e314ae0fdc16f835f1bea279c7c386310b96376451d85410aae03dc4cb83390c8624fc47a890a9beb295c006800f0022278c4f0835f20a627441fb82df006200bc2e480d91fda0cdc80a8df514861e1c36f8713205d4056008800f001a278452b9011910a007a7f6c939190232ac18783bb20be21726fac02b005e07d47f68311195627ac41186f90e1637d27f6c1f5005600bc0e88a2705a21c7c11d4a3f801a003c008809113c6019c52b8a2f001e0034008905313a228cc42183f705be405411e8a3f1f86174c7f68a3b134e265c07b80d91a960ce41dd8bca9f87003c006801120a6274480a89a7199a257449c8339066e03dc4f78811105e0df48174ccd801e0034008869f13b633347e14fed94660fdc16f8011001e00342e085d31476269c3219010947f08f4008800f001a150c2a289ef132e174c3298a3e847b0044007800d13ce17647c340919466019c517809114563fb411e8a4e9fdb019c4408a568123295c008800f001a024411bc88113c1024680a83c114ae0fdc16f8011001e003404885d30bb228ec51b89a701ee03647f6409194ae0fdc008800f001a02448108011001e00341be89a70e360044007800d133a405417f82df006231a44158a3b100203dc7688339148624e46558a60812320d438d8a570022003c006902080cf08dc04880669c070c9421483269b9b23ac6e64317889a130a033c00d001e00445178067046e2e7c4f0904710f2200c40a83171476380c41189e900a618fc008800f001a195c4cb854b1aca288a81ac9410675343607b8d0d1ac9024620a84170cc2024211bc067145e) (ReplayFast.packedGroup 6 0x2b240e087870adb36e442c41c19b4a2b246dc88590eaa21741dd8d6117a6070455c8abd114a202434a80a3013a020403f8083184e1b8c83081391552211c16c8a07153a15b435f86c108ca1bc438f84b68adb201c34a89a913662f64474893513e20c3c186882301961bc42b6858f155936966d28ac1110e42526d2d097159a3cd45628dc11b4a2a626e0cab10cba37026d2c9af1b662004050809f010201fc04185d7155a150c6d28aa50826111443d836b06e2195c09c8a9d156a426e382860d135536966d985d7155a150c40086951b4a21ec43b83f1081a1ee45548e8321330b7c715c95d12722f5a6d2c5d7155a150c2e08695010201fc041863f0cae359455a898d10761834640894d12ba38ac7d982df154204a46d25097910242565628f358bba36ca6c9c2d705b2364c552489785b63cd2174c89705d1424e36187fb0621424625a8ff9096d423e3bf847b0e96149c231508d86d60c8a845c2d10fd542261ed82ed0761421e3ab87308b431ff42d04a27944e0d32842c01b01cd420e1308750a0fb0c94190816d20f94206176832107b30f5c1ec806ea0ff0bbc356832506421b6436d816d0a0a41f6144806ea0df0be417d89e4a0d720043a65067900a0ecc1dc817104f601ba813cc1700a63d8c2d185a90f661fe42a6854f204d3d8e60b80531ec541961bd804a82e70f4c0a08172a0a3155482850538d5a1b72828c5cf0b194136283817100dd3b762a88edca093057c0a6503da03e18dc6578ced205b0f7442d501f90ba21641ef8ceca0332e741f6885ca01b14fc2eb8688a007172c6414fe1859e10fa758c8451d613f2e55280150026005c4f2438790220e1a4e4c92713911b1e01480270d8d28865108a971171273602d89cd0ee11ae635c8fe09f5b0384071814c9f3b155c80c8cd68187030c7324f8f9532005400b8013134d146625b851909653e1e0b680e49ef71e8c5864d0b9a162cb27bbc84912b93d4e19280bd1a9134264528d08982b112c7a9400d801a3052789c00d1ef5303e0068c0e9e2300348014f0d801a3e3a777c00d1f9517a600685e89dd300348064bbd801a2ef263cc00d18f12436006890c9d5f00347ce434f801a0d3a74cc00d1e213a360068f0c9877003461d4e89801a3bba743c00d1dd13a060068e8c9c5f00347574e09801a3a22702c00d1d31021e00680869b1b00347434085801a021201fc00d007d02260068088808300340204d67801a3a02021c00d008533f60068cfc9abf00347044335801a0cd2657c00d195d1e5e0068796989700346254d57801a38ba6a4c00d1c0932e60068cb898df00346374ced801a33b2656c00d195932760068c9c992f003464b4c51801a31425e2c00d1789301e0068c0680df00340374bbf801a2efa5cec00d17392f0e0068bc2994f27cc67489e900a627ac64085430b86359c051809f013a020403f80831532036468a857f0c121194386868f12a62ad431f80f10b463c4c6ab470d8146027c6af405d80c2017c02e8ca71eee020c03f8081156a152c397863f1ace1704051809d153203646a485a31aca169455280f11e2612c4232857f190227ac411870d153a0dc46c64f1381b2152c6b386f9104626ac4f5860b0c1e3204655857f08963c4c52c809314360c3c18a82db098e11c26a4c0a3013a263447a8c8113e615fc41184651a913dde041807f01022ad42a5863f1ace170424485a311ea27cc38088229c5717042eb8aad1532183468a499382e205941da479186aa38aa18cd01f1aa500be2eb800d005e18c452789930f2233b45ce831910b900be7bb802f0bb227827bbc00d149e264c2f487918c62202c2c7816d10b900be3188a4f0f221e1c01743198512202c3cc8e0f08fe164c18c80e49edb13dc26e4d1d82c6052a52bc4850b25293e3188858944709e41314997801a34741f28087132e288c1bb828f0506216a511c00d132e34741f2808713261b8c42d8a4f0506141c147806f0f3205bc0f38328932f0f9442e800d07ca265c4c98f6d177a347442d85e90a0e1e6414383290c62039a4cbc00d07ca264c7b68bbd13b6288c68e801f06a60de41bb836b13c226744d389e50e1a216c2f48a571346277c34c840d13320b7c4238d4b0c62265c4f385450b922e3a7b6c00d132601a465786e29447347400f83e5087e110c1bc89e11eda05ac5114f6d801a34741f280870112264c5de901113be1b8c33c87cb10f934761f28d1d0f1e216a68ec3e51a3a2172721c167088534760068993195d2e9e0b2814c94af00344c9863719da4042527c00d13262e741f687851c85292e191832706f607b2521c00d1eed131e236846b174d114e622848b098e114a51bc85913c5288e44386e313c528762d385110b49019e6098a1300cd0a560fe82950ddd285607a85a502f604824a9c5a51a3a0482048c1cf00cf07245d440638a8615fc0e8802b08d60c4418a87fb05ba4164360889304ea22d2017c01f001a264c4438f6d13c500b60068041007e0b5416b82d913ca266440b8dd08057072c16d83108043104c008c371068d003e07b8120801b0034007801100ce293c4f0906b14960244007800d0022018c4a98a57149e278482989d120d6292c29f802f14861bf434b802d0b2e288c4ce8363104627c44f48be300a6008401584891cfe1bb434488670c6218842d18a370a8a)) (q (ReplayFast.packedGroup 6 0xb3c29e8caf192e218a85cc101010942de0cc80c8a16b0fdc16f833ea1671f143de9096a163220c58750af80ba19fc0d38d570fd942b61058ca0a15702cc09b50a984861cca853c5d30b6942961fb90a392ba282443650a1850a0ec284fc3730691227e02e85dd11062c3c38d853f1fda0df4025889ea13b01742ee8883161e1c6c7f68e1b06fa0b240258e9b0271425e5878883162942566798c810d7e213c2bd508f80ba1c6c29f85dd1fda1a241be804b200e12d422a8c5ea10f2c0c16f8b00a10713e426f507b966a2cc45768aa7162e29bc3c85063966207445764a9195222baa81dc6070bfe05940a55035817e052a76bc05d10f63b5c43b4eef80ba004c77750058d2e40127bdcf7b161d401637686ff0df62be27f1c8451fbf3c5c6c54fdd84160d227e8c4231ee93e0e337906c9eeb1f1443c4f73856a1f2a79ac2d70a8603dc06c85c506ae2f5c49c893f190233a447a857d0c12254a5e5cbcb17ad3cc602e8015002e004c4f14ed783322fea769c1c5178d3ab61598d449d1304142dc4d4580ba3512742c8491d09132635784c88de315543784d5985ae3562633c75f18cd2a1617b8a848f9301740b0806e8f8f1f1c04787c89d0b15147ba40fd81b203f2048c0270121131e01384c69c2300ec8024dc980723b4a264c4c9211d0e7616c839c9ab30d5c6ac408188b202026e0c699210d00c62e280309b731c247b94a138dfe284a6d9c8451dad36b62948e849a6b1a7c69a4dab8dfe3cc2542c819150936a64218e109b4f1ac48414da5901e367a6d1c371207536862e58f829b3b11347ee4d9b85e63f7a413c80f104d288e0db8a229b2702fc7e84d61817e41ea5e0c05d1781351600a8e8891c323844c44d438e2a318269cc1c508ca1b7a699c9eb1956375a68bc4830b25345616f833a9a1f0dac2098348994f0fdc74f4c6b803207846a44c57819a0c42604c01901c92e461758d491a1200645134b8781b20d5c1874acd84e209bc11145a18b423592564d035137d2b161aa81d11dd631f46eb4ac1836e07b255ec3db10c12ae6130874c955b1574635432d990233cc1964aa984120d22552ccf319563f8a3c8c7650f212a7600c81b51a910cb6196857a953300742434a7585ae0cea52cc4131941286e495830c935f0b5c5c3494580360392450c385020d227e8038ff909691ce634b86ee8e1b0bac7eb40938aba024a051c1c5064102860da81ec813f090411f81b503e102763bb8858812720646e24083853e2e4a040c47d14e9017602e8aad0bae36ca03fc1830b4901861a58ead068d017654c805d15923cd45628881159a26bc4438ac100c21714040807f0106024c37c8711128a1c7c4118ab9153a27ac44f8cf31902304c35f8a13039211ac2368d391d6a354c55a86090e19024e54c805d15923cd45628881159a26bc4438ac100c2150c2e280a30142027c04e8e1b0fe21e843dc8da30eaa2af462b88390d6a024c34786091142177c5f58aa501ee1ce450d8939131a27ac2d3882309121c1437384b1153a0cec36a82d71a66090250dcc81138615ec398850f18111ce641c8d6517a2263455489fd1b921ce2049c05d15923cd456288871582220456680a100c2386c3dc8abd1072028c3f887551b461e842a18a990b8a296404f8093010201fc50d80830c7e195c5c88875156a110c1dd8855140227ec11089291d6235942d28fb315522a9407681291b4126962b1880c8ca322744d2865097bb03d432685a4977315945ee4ab183c20c9a550c4650dad01865588aa100c22b12550c05d1592370468746f1901615842b6c0e7064d017e26d85fe80bb3cd45628da91b66017402f8d4280bb3cd4562805d159a2ee42b6405f9b7221746ce8f35158a2ae46dc885d0ada36cc378805f0bae2ab2378c3bb0b8224ac4f488230e0e2b041ea877715521bc46eb405f9e6a2b146d985c11a32150c051809f1b721a3c31f8db30b82014c2d2885d077627cc67489eb195632042a185c114b2024c50d8a9901e2036468a857f062a00ac23584c703a2223c0ab88ad0092049a02ecdb910ba15b46e08db90e1a3cd4051809f0d1e36cc02f8ab90f0e2b042eb8aad00ba367202fcdb30bae2ab434b8f35158a1ad46d58dc100fe02040418db90e1a2ad42a580a3013e1a3c2b687550c7e36cc2e0805f013a2a646d3882313d627a46538cf300a62a8435f8c131aca168c23281c50de22a942448d61102e0bac2588723101a0db47a94d09864a02dc6a4445f88be0b4a67bc351046a0d2a613c149076d2f4e3ad86c09723020403f80830c1a195c55a49b588b2121a452c1490c09227e05180a10eaa1d6c44f47398142027c68b472f86aa281a02fcdb300be2e420e0c2d906c2281a030c5d31b65017e6d28ac900be2b344428ac100c21aa46cd406180be2b344428ac11b663694564808100fe020c55c8db910ba216437183bb07aa1d543bb813915521bc403086951a8901864d98935136a375a02fcda51592200434a808100fe017c04180610382309c6d98dc10b821cbc55c8db91a12217442c86e30e1a208c1ea87990e7204e455a89e9155221e46c9854b109223a2397c1c1158237046d28ac91002028404e808100fe020c6d686a90d5a21dc43c8abd1b561cbc32b8cf70826217442c86e3156a2a9410a84290d9204e42a582d7047e418c54e41c19b4a) (ReplayFast.packedGroup 6 0x46de5968543165546d6301814b02be12a4252868aa36719ac30151b1906e20fc5ba51af885e1fb28d6cb731ce62daa8d5cb6d151e2b1c57e8b27162609be16b826ea3532b2c5498aff16de2c543c88b28a34f084c0e14ec38d2e3b0a8d2c83710722dda8d1c6552331465e28b9196a34319542ff519f96f62e0c4428b7ea33b2d2c5a28885168d466e4638aeea33312948cbc4a90d11465632c818f0d15464e1f48f24a3230d4c1ac834d1f95463e5cb8336a31b141c3a5518b8332064c1dc518980d601b41f751878e223d828c2c5c30ca62d628c1c353104646062e48ae680bf158c02f517f87e60fd45c9517d83ce0ddc1944f9385de0be458a83c1167532767c98c9ca2f707f43d886eea2f3197c32d9157802a455a8bbc4fd0a061a4a7efc69f1fbd45d61629173881e111281cc2ed207116864c689390b413e762ab8f9d19c218128b8c6270aae3a6442c877d0bd2058c0b68f9d0c0a33842c9516f9aba15ec2a28b4ca2db022c04687ca98e331c4411516b95a6171c58d516985ce23a28b3c809064925660f18328880b01f44ac84049d7304bc75c51658f8221e28b1c5cd219545863308876a2bf04142088350a2bb325c431515b910e2df28acc2a70fd9455e009801713bd4556294819d056a00528a9c41117820bac1b5840f1dde0d328a8c8fd1169453e00b8013002a27ba8a6c8ab0091452e0b782870a0e01ba8a4c04b09693f76175836d1fb9451e03784850b1935266a480e700d207b28a2c27f051d450e192832314ba3f3489a514183d241f436e513f892a16f2096c659025944f637e8359104544ee2a18ddaa273141c89c844302d601bc13e83b50762062c17d8621029944e6283828300de05944c983b305460be4147877704c938de1be843f08820b2c0b5806e8b7b38dc2de51378c1a17ba89ac3e307c201ba899c6010bfe0504269806ea263211c4228b2ea25f176c38d8e06a25b231c895cc7d14c144a61bc8da4a24f0f94402832110b61b8c14385070f3107760ee86daa24b18cc6ab512383b60c82890c85d10b21e347884d0b9636342c578510d83c21b721f4c55507d244345ac43e98aaa0fa45ab855b0ab227bc4438b532217200c88f87c10f7e0054536c41714d922fe02584ae84bb097400a43e998f215545a8910b0aaa44345ac8557169a22fc59688490ab615644f7880b10061504403863110b22174371875507d2325c58385e90a020b645a786990e0e447c890887b0a52198c00a8e8b038a3c1a890c42d10ea1a3a88fc8031a5621e40ce8661082a005245fc555223e2d4c44388bf16ad447e2aa910d16b2156c2ac89ef100637dc206887910f61efc3318014a23b0edc0ca814ca2370f4c1e8806ea233218488bc3df222b0f740375113897a2eda888cfad064d286e4748a1aa21f101c1a4510d8aaa22044428b57221732b45a9510984aa0ec2883c87910f60abc2948012a20b1eec3de8012a2071bf43828af4a09b2db43858afc80bb0174826506580ba4192833c05d20cd41f602e907ca1030174840503d80ba40f280fc05d203d41fe02e907e94870174521400d80ba0032789c05d1e25303e02e8c0e9e2301747884f0d80ba3c322f4c05d0bd13e1602e8f849dd301747744bbd80ba2ef263cc05d18f13dc602e8f709fab01747ea490d80ba2432757c05d1d5d0d3e02e834e9d33017474c4e0d80ba3832746c05d1d1930ee02e8c3a9d0f01747434e8180ba3a02717c05d1c5d382602e8e089c0b01747024d8d80ba363200ac05d0029004e02e8012802f017400b4d5f80ba357a19ac05d066932be02e8cae8f2f01743cb4c4b80ba312a6abc05d1aad377602e8ddc9973017465c4c6f80ba31ba676c05d19d932b602e8cac993b017464e4c7780ba31da64bc05d192d314602e8c50978b01745e24c0780ba301a025c05d00952fee02e8bfa80df01740374bbf80ba2efa5cec05d17392f0e02e8bc2974f0edc1d88195174d440634b86fd0d7d18a602e86290c4a01ba5e9c69917a543fe14281f0a1fb0174788885b21f70a1c1934f2d80ba005c7964de780ba19ac3368de6a1f321e475683509fcf01740f38fe70db6141483e50f79002200c86850f59b162f9419c50f39b5e16f4878c561020d0f6602e83d8a1df0a2414383289e5f017400b8f2ea1db148c2ae8607155a17fc875c165206943a672985b90aaa15840734e53816e041a4a7c19d1ca509be1aa81ff0dfe1a5c0e886c3135226cc60b8ba5065e24d439c86f3066e0cec14a8223061a0c44289818304de056445e894e98ab174c62a50e78bae163a872c05d0c5e18cc03750e3a1c62e0c41d8b64a1c720dc4208b62a1c32dec41b8b7ca1bf1d443a582af04c5436602e80150026005c4cc43eb80ba406486c83eb195d436e3a590db0e9d437640088710e95436e35882ad04c5436602e90190c6e2ef280cc05d2032216286bc05d1102290c58950d580ba1e1c70a890ca1a71c8441a50d180ba120c79286d70db62a24283828700dd433e407882e9f8f0df47e348c3803a135c132412d80ba134c0378623027a1802068cbb5111e034409688c2a19b006c0845035832640d2865c4950b6943262b586c2a18f0d7c58050c585be212470050c383fe08040ea4f7f8bde17ac0c08f7ea1831a645c750bf882e105409c50bd859e111a54ac2df152942ee02e87eb0fd2))))) (q (q (q (ReplayFast.packedGroup 6 0x4f43658f591e6e0f741ef839f00de13dc3a84f599eb204f436586d31eae46d27acc40d14e1398e1ec8326827b29c47318557027a21841ee83df07423d64037413da44e398c8f58a712332483c91a813d08ea277c4f1902f2409489e32b9198a41f102453851a9a3522df28cec4a50d11398e53886b3027a31048ec88a51cc6483c91388750a52005c91d919d0ea20e7c430523b81124814914c71b0f99489e3a5874f100e0eac302520f856a2e340434e638bfe180c40383ab0ea129c63598a710d96475c09e8e63033a36b400b80130e2a1c4400f920f10b23cc2907c19d0026221c7964e638d6629c436591d7027a017c38a8711241e398c42c8cd69cc715947318012a41f065404285650c01335e4f18fd313c129c642c813d0d6629c48f591cb19ae04f43598a7123d6483c2138fc52409483e09e86b314e247ac32b91cb8aae472c3004cd7827a1acc53891eb0aae0ad415682a7232e2e342698087095212942c791cf01c2037c66b806f0cae483c39081ef24020a2a907c85923db0a9c15a87ed233d436e5c091ed16fd29c662091d9232e29c490485ff1b5a14a44da806d21b529c66208a71002e1814243880700da437a8cbc2b51d3a436a359c8590d661c5409e86b30da6465c9149227081a48145dc920f246d48e69029237977248842ff5229811e0ab415391f319c2229430280870742050423d9228a46b004c29088a58aca22928cbc859232d48ce89a8d8185e23602607c2eb06d6303c19052319f5e01ba917cb75164e370c57e51f596762ddc5a58b7d15fe2c545ac8b2905b247d28fbcb0f16062c045868b0523ee2ba28f0cd930b7d46d6388919ea32f1acc38a9197233e1c4435951978d6604f491386cb236a478443985ff232e3382916d135064d46d62b292210cae46d28f0c65723c148ae59b8b1105b20e5a914c28b00dd489e0468ce123b1478640686010bfe031491046b3827a0fc423286f90d66155c8f591e11f3a05241d08861244217fc31f8409081a3d3c32a9157002e3cc44ed89a31ce626a4468c7ad11a148963d6886ca447195c2ff522199c2115c044521f85d60c9290ed0631605486e2e59214a4332dd45938b1316ae2b943d689af1ad221b290ac8190b72320c7778103092e010a8e5d1cf239546b644091aca4271eb45ba51e18d663e740ca91cf0aae472a359c8590d65476e0f7828a8d6747848ed8c4123b204f42069213242a486435992070702119437c848700da1c840f68de1232a46ac32a88831b8b004c00f46b3881a484c90c8c4123b2481c3598dc50aca485a6e2c8131b8948666208bb90bfe158c90bc9e32042277a90ac13d23b6478438d9213881a31048ec9211a42219548ab80131e622204796521198822ee42ff920f8ac608de4f1823713bd48360ff8bb2a3c310248edc13d23c2476a905c2eb1791476e62091d923b6109c9058a7124124682905c4a518821814401880b0ac6159401f8041095247bc1a651db9882482c53891daa41719ac2ff92098ac615940444a71802e004c5388486a40f195400b52058caa005c0099203a2ae08dc7985201885a1a4a8f0c85923c147fe8ff8843107e2cca8ffcb3b108e2dda8fecb6f16ee2df46988b80a3c3022c620813d23e618148e784a90bfe0ad425284650df247848fc8657081e467c39091e90d26194c21681a70296006c062848700da292c84e8b3916da2dd45a48b7b164e2bf45ab8b1305be47ee2a18a1ea13b220c8e4909ca39f02e48e751f99d062ce44238b74a3ef0b7c8fac54317cd47ce2b18565010d47c641791ef88621a4a7b7cb6d16ea3dbc5bd519fa33e456e8ad8b8123db220c5bc51e1856a0a9c25287eca3bf39d45c151a389fa1fb209ed1e1234604f48f591dea3c3468c09e91eb23c200528adc88122b547ae0ce819519ad47a62079194a3cb069c03751e399ba478c5b651e1a3c21ac48eb51e1811604f42ab80191f3a473c8e5413da34604f48f086ad0da647948f48015028e06743018ce104c21d3438887cca3d30be415891e784b6070a8f2c41f084200528f0c13d2346007424384fd0952478434451e396ea1d5c5bd51e1833a477e2048014a33b201c43083a10c09465657f8b8316ee2df45948e7503fe26a460b8bb29e9f46948ef413d803a006409e88070d96121c620806b1e9e17fa09ed1a3094a12a48ce86d3027a33848eb91950029477673588431671475e15a82ad0e9904f68eb813d033a00545e082ad0386202c302815f0d2504f6301813d002a2f0415681c3101617fa8ced1a3094a12a400e8465090e31048ec806b23ae01b400c801502960ad4301874b23ba1814401855d233a1c8467a81f2a33b216476182a7056a07141f886f923c21fb4207919ca3c339ac8efd1b117054676391919d03b6477c5b68b6f11022daa8efc63f0d8626a463991df10da3dec6f688e92382150c4428b54a3bf2e0c8ad8b80a30b46145a551dd8032052c8edc6570c05475e8eb91d9833a065430151d7803200545e0814b055a181440581c2a3ab2cec8e9c8831669474617a91bb01c6077c03751cf82c2052a8e6c5230fd9472e254858e979b0b645e651c996e22cd45b48b7b15f22c8c3ad8ac587822b128e3c80d0386205c10951c58aba20642da51c38d3e1bba8e0cb450a862d4a8dfc69f168546f62ae8daea37744d48dcc36b0641) (q (ReplayFast.packedGroup 6 0x1a22955cd451dde0d1a954c325086a0c9a953c55d094a127425486530d1616f4952c1a7206a1802951c0bf007d4a860cd81930c053c2e7858b4aa53f19fc2215227814e1c44913529d8cb2180c0c5868ea0871364821529b84a64a66160828aa52f00fc0208010a52b0bac1b68320a34313648d050478cb2411a913d227233d4a4e5f38acea52348ec5aa8b470b8a2b8a91dd23b167a171c56b424f87320e5c14c824ea3cb20f48f2528d8cae4a342ff528f8f7221f272bc1631cad47ce4058e8b23e5390e0b68e42a51b3384882866b10f945468a881d4a5170b7c5925289816e00fa938d2852476208a053d267014d2e3606c8062814f2e3405388070aae159462f8487094a3104035806d09521d2c3a890df04bb097432c9270a3970ddc192425d829609742948602814f029c8e5919ea50f1d2c1578750a50b0d641b28ad2a39740b432b85ff0c0212a42528c410d16062c8e5502180263cc400a902122ad42ce8598b12a5072c8c5878359061d4a065ab8b491626331c5724b8d814e2e342ab856518be121c2528c4100d612a4938927f8cae467a5c6c0a7171a467a93ec1e3064149464418b22a447150c7ed4b8da05a488c2548b8ca447317c6209222a20b148c6704b8d971a3e742c7866d239d029e053910524b60272882d02d220a12a4901c1a51fed47961e08398a20b375405391e50f7a44143dd80152405479605384a50952494423f8ff71f5e479293dc5bb016e359a93cc6b104ba1d32928c487188201b43a5874f0d62494413152778d62095c3a852758bfe477c30250879bda421a939c34b069200fc1068eeea4e3180c0a5818b0d1549be1fb8b18814f029c933d25b10b1477e0cb91ce814f375437c92670952129438f80a680072dac5b98afb16fe2c940018e72814f3b0c329902d0c7e47fc23291df0d2606840538a4d15162b0c59b8b6b16e62bec5bf8b55235a1d6c3d689a91bbe31cc60b8bfd091612344368f5f0e663ccc1c5888f0a9e3f6a053cec311022ce45b68a51151e2b1c5ba8afd16ae2b943d683670b8e208c4f589f113d227cc6798be318e6014c8138ce90d861ce4436848b091a08641fd8dc9014e049a8efcb8116b2477c57f8bd913e22b9c1b3926d8b8e208a935ca0510d949a659c83f7164d499e8169198a4cb2ce45bf8b2716ae2b9416f83f71d26316c5eb526397022ca48ef8ae717b20d7c1c45261963e2c847488e70a4bf200c820525d83a22c4a92dc62718bd375625484a51ba949663e0925185921fb272ec0130295375632b902d0d112e362ff91cb011a338222ac7a70f5a2dc209ec379064503ae075813d171a158c6ea845908aa115c72e84a50e3649443e38409002e494e32a852aa4a3158c929880f24a104f672e813d247f1b2c3698f56827b04f4816c5030c3a121a7acc2ed247d2e3622c84570ac61d448eb8b8d0756181c0ce8f589cbb04f4075902d01d63974206919ea4a7107c3358016a4a3181c1d4880ca3db09643a84e5d9cba03ac09e902da05a2f1272ec0eb1cba115c22a84a524a612a422c856323da494430340038006370a92ace9324ae22045a4925516ad495e5a58b5924ab48ec9075251875220342039251103547b60758e5d08ae11542529253033a19548f68016a4a7107c21080170cd61efc2954e5d827a187472e4dd5833a3752928cd930b7948fe17c81eea3d72d5c5898b27135e2b92731c2ed1cc5397609e8c5f0e22397491f50dda3ae09643a6875109b21f3274cc1991ddd397620680ea8d672f141ee8e9881d71acc36586d31eae04f407586b31b7b1c4491f4cbb8be61d2c29487cc81d703ac35986cb0da604f46de8f57197536f62f988750e9532ee07586b30da61b2c09e8503237a3cdc311861d0c4201bc25484a50e2232ec2b285f70ea2095c66b4cbb80de36f420991eb23ae0fc472e8cbb101a437426c90bf1f96453c0098f8f1e6a279a6ded135247a0c8419482f101cd32ee17e8dbd1976004a79bc5630036136c79b51bd895212748de524f95fe2c546778ae6a49b188c03740eb81d604f435986d30d963d5c3888657247d492e5a4854316ad492640282ef05e2359a923c88116b22c5457f8b4b06c6483a922c16f02e20c9a7b7c08d1edd490e1b6921ea4832cb407b8ad481d704f430e86b30da61b2c09e86f909523d5c24e84a50e2203ac91fc621233d48f62188690a3770bac8dd523b8b92170c56c40eb8c4203aa91ac847232d483e4c08d5c81d73d5c311920f01d6159407340eb9baa473c3038ce10a461a4443b8431085a201419080eaa41f46f4304841307e21a44218842d065245648f48b4916ae2c9c903cb131e6a2b928f4c887168a2b848e089ab161d465e16f8be6a2b32d1c5aa8b2516223cd45714f598a52005a359c6b3027a3d642f99197033a18742818c5f136a00746d680169eb304f430e8f589cbb095c00a86b11cb91ace09e861d0d6540be15a91589edf023c2134dd5811a065467086068d6704f431086b29207150c6ea46b3827a317c2528c4108ca1acc817819d240e18fc8fc83f10df247b438d872123d23b0c9078b7b12063dba907cec323c647e4441840f0ca62cd45b491c116460b7c7ed51eb831e1a42817c13d1eb3317c2b18c4100363cde1cf860694e31a44218882e8d67006c1cf85630cae181a1cfc165032a052a09ec6b314e2) (ReplayFast.packedGroup 6 0x9bc0f988590bfa3b9c7a088a5070208dc07584650df23d3c5e782f90d961f1c32a8653002a096c1d8911b0e2a478c7618207095211fc8bb8439056e08348d59195113e220c5b491c116460b5c7ed4207858a081a365c71b03e517f607581f3244e03ac0538d8303e61c6c4f085fd0d9538e64078df6979f1c6c90b49e181d6029c6c186cb13c2029a365c8a5242d17f62fe83b305f6485a0f9c26f014e03ac0f986cb179e411c42c927e979f218c8cf8bcf208221f42ff88050e8e0ec2365c1f304de029c07586cb1c72411e1e891329c7303ac053826f03e61b2c6c189e1114a18147a08087074a1d3c42c87b92409278627b911a8d972fd44318bcf177244cc4f089e304b2220436589de979f2fd45e788a51e82021c8234bcf97ea17f41d983b505f6097c3a38085179e48126c1cda70bfa2af25fac2f91c712af617c8abc93a31ac490b46cb8f7241ac43f41f390b2029c13791991dce18140a08f4124222fd44e882f90d960e0411b80eb0caa194c00a825b05920ec41e8806f09fa1fb4756871f0032119437c81f309523fdc23f81c3086e200493992912356498c8d6888113522dcc57d8b25182e370a103c207056d1b2e36586d313a248443899221014e09bc17c880d01d6441477386051e82360c12a83b105024ad440d91c92233146c29487ec9b07050417c806f09fa360a882c2f90bfe4464670910504aa145c1d882810fd94886053826f0cae0be42ff911919c2095404791c6a4232fd442c919ea23317fc30084f7028201ba5fac26f01d64a324e8c26f014e48dc77388a51e82021c32b88592409010601f804106a60d641a389e48bf709540e1426f814e0e0411b80eb08ca201c401880b0aae15945fa911918821c6c39085fb1b4e4a1c4e88041007e268c01989790112021400f899d06a23f2c3c8826e8bf721642fd519d85ae2c8c4638aea8bf746742b291190aae2fd438d92170f8e127462084a51016029c075922124a6408412d83b90bf646628cecbf501d6489a88cc71517e937565be8aff1652335e16b8be697eb21640538bf519ae37542ab848700da08dc38f81f3095231042529119244246728f3d25d15f946764058807255a479a88cc5570aca021c042921099af03ac92f919e97eb12a4053848122321c442b28cd71016029c075919d0caa19642fd8bf50029442612a806e957b09841dc4237814e03ac1768237157a140c2c5862907b239067208e62957b08dc91c85d91f32038407180eb244e029c55e82ed08fe1c6c1ec806f2212485a91cc4a9046e029c55e80eb20f7155c2c780e305da129423f907b07b201bc1d88d9704b2094412a81472471411e32b9204846f029c07582370a06317c1ec8d970292411a11bc4a9046d360e32a91e6846f029c0758d83094a127411b871b114a2af417692272442485c6d387c724a6408412d8d4ca3cf00548f38e8b054a1fb28e4c015041a479a11bd1c9090e01b405380eb24ce1c7c11b82ed03da06dc6a64237814e03ac6c18abd114a47242439267094a41ec11b806b05da3fdc1e791990762039c32a832908761fb415787ce846f369c11b5267814e2af4252907b233d48860a386590c05479e8f38014a40f0bb41e7856ca393029c0758d83114a411a84ecda701121f363a592870f9941ee32b8688a08f1b4c24083d91cc6365c0a080e69b070bb427b8c4107b21b4c1d88d971cc605243e4825904aa4882053d2c124ce029a12ed2a10211094e4028825258e0a1419140e5a3922c3a053c0a70e36029c12e85d91f324b048168557257e03ac23286f9094a1c8423f9207254e3f1482391990d2618fc32a81a7204201bc07282c10032084456291dd213a421c12982b70f4242cc83d8b6d15fa2c9c934869703a20d544368d83141141ee441907b16d22be45a98b2315c21a5c0e8835507ee2f5c6c18938958b2dbc59d8b8316fa2bfc58a8ac516514b2e9448a26a40f097423f80a70bb23e6407580e300de0de489a8cf5087e201413f832084bb4b3405392c10e421c6c254848700da01ac62084a518be4afc23286f9254e411c8cc8655070a4b2c967825d100220bc1a992d116922c9c934920716ad4b46843889f110641ec5a28b5315c20f047fe52cfa3ba18fc84ec7c7213a49a490c425d9af21d2c86f87510aca0972966c0a72582121c0358c41094a317c8a1c72109520de467a91991006201493a86052286006473b52cb96de2cec5c18b7d16521a5c3b28e6b05be4ad47858fdaa5931e9c37a52c7900a209419252c595d2303458052c38aae49d47ce8ce1011a473a6bcd287208635e2960c715014d4afe0759227014d4af683d8b02958b1d94562523385d60dbc90f880d03762972913c80f2081029e9138621014d46f66408d5c814f029c8de91b4a45b48cc91682ef13c14aee17889e0a37b489c2548609014e1b4c07584650df2187432b91bd094a1c6438892bb166e2bec5a38b5517d62c949488ae303fe0b7c6ae80f706b637ac4bf52bb8a06188c037861d0cae1824232869110f621f44018805102e06949488e93104627ac64091e9226a0c9c19091cf0876181c1458747220947a68f49280a44f216491352b986b62b8a95bc0f71d894ad62ae86530bfd4ace41189f117c64ac6440922e9e2f2cdc5b98afb168e2c945aa82df1b861a7c2a18f16a55f023c10752ad8caa))) (q (q (ReplayFast.packedGroup 6 0x1be489a92ff0f421f843dd87bd181a3cc459381a5116107f60fe87b50e714c0627986bea5ff14fc97d92fd8ef63eba97dc06f034e41ba97cc25900dd4bde3aa86c0a5eb1de4269861f0a114bce01d80390de54bc626985088d67155c2eb86b2a5df1be42328d77000541ee2ab85d70c3a41ec2c64ac184f22b02976c46d0eda1afa975c62122414ba628783169197257c48a88caa5cf141400152e587aa218a971c53f25c3174434452df85ae257296ecf3d1465232e465800709861cc439b875f1fd54b6e4b3846ea5b3187480652d78a7e17443298faf123e1a2296ac1d117a54b4e57a8c0d163d4b462bc8314a59f0b7470852cd99d62dc2965d153069545060369140a58f038451951b5989646d269bc08d0cb234da960caf7181a2c8295fc7871875222e445895c8b6f157432985d10b6d4ae617586dd064a200435586ad25954ac635086eca55b16fc25085b8a54f059430351e98aae038c8f4418586c22b8a0bdc18502f54a860d18126a5332c9c9348bd4a51b0f0416c8394a0171a8c805526786c60d9c568429383fa0a4a0bdc17b0249498e1b38ae6a4bf2bf459c92b1164e49a44df835d03fe250474f525d8c9a21b292dcb3715f62dcc59282df1b8607fc1fb89bf12824ae419b4e1387e2384a92bcaed06ba2c5a367c6cf0005495688d8cfea49b0f4413e83b099ff0bcc67f52478f820b2415b4bef802a0992335c66b17dd48fe3df87eca47314c43f64c2785f6309a911c56309b6118c3a585270f9947a63148592a287158c30085ff0282133c0374d8b8912362a895cb751b162dea850c14917723fbc48f506f923e12aa2fdc3d1037e17ea255c68f09561a32796c0131e593ede179906e936b1ef47db491f8c3e4932481d0a103d5231626c87bb0e951b4e204912a8d6718742c644a9917a247c15f44a58f5a36da24ec1c705b607e4462423789aa005a075cd97076e0ab413240e591022c4a053cd3516e5024e2b18017028e181a001c0e50c4203ac0019227093a1acc0728503046e121c2b1801b0952129462080a70c0e188c049449d8d660394281823700061c8438d84870ac612944da8c41093a029c07586070c46051c03791ed0f8e14ac369801680071acc11b80e50a06121c2b1801b0952129462080a70c0e188c04980eb01ca140c3598237090e158c0538003196e188c0378c410c0e26d430484650df2051c8f68ec312061c8c8f1911b02f20b2c5f5843f25220d4c1bb914316d62dfc5b98b2516aa2c4441c82d72445450e4c091e89207360c00b87c110f9000e07285030d6608dc2438563014e188c6208607003612a425280030127052c0c586908007467c04980e50a061acc11b89b51882188c03791ed0c1203ac23286f90e3e446c1679291087e0d4c0f9890306d6495400149039d86450c5a38afb16d62d5458881d11205450e92391428127039428186b3046e26d46208487014e12a424e80930b7a158c91bcd930c0d0836106820e9f6b188c3418fb500dd48865788b51163636f60ff91c2846f08dc23b92c0846f029c0758dbd177636f405380e50a0603ac23b8719046e446c311806f208a2fac1d8837f242309dc21f4dbd8e2a36f407251a38d0a110a8a1cb49241e2d5a88acaef03fe2c625e7ce6305da09e45e75105902e21ea7a0c0f715bd360e3df887c958b1a7c3794861808600fc2de467583de0b0e167911b0515029e05380eb244e039428180a70d661c6c0758675136a121c39082c28ceb48fc05342c3803a17cc33a86230caa19e4902806f0f9a1f1c1614459a2360ed2161c2c1070a110c108827b056d08361558d82814f0394310927f0ca6195c07285030c4601bc33c80a7240a196435984590c1203ac23286f905862b1438f820d10c2111489a83bb06a64a4488281f2841b039405386230cb20832562c477014d1ace30e80e488b3029c22c80e50be64a1c90241f3a4ae2e02053c0e5014e07cc359925a83e7140c30e84870e2249fa072c1f30ac6115c42c80e50bfd1b2e2ec868c81cb1b2c07592271e8244540f9845708b2081c365847508ae119437c865308ee129425487210d26069c8a1838523f22b14072908723451c36409870ca40b195432c8016a3f70bb44064f4183e6115c2b1860502823d0436580eb0caa005c39086d38da600748d681ef08e60b128e4cb4516a62c8c6ac8ae0a35b0bb41e7837922ed468e441919596ea2d2457e8b5716da47ec5894eeb9dd639c45864eeb9ce23bac57b517787620a8c21f46d38da611ec162d11b058a01ba895c2c9088539de72b8e76a22b1c6c365c1f308ae158c36585fea20b34cc59b8b7f16d62bec588912b235934ce440882316722c4c5b691e71a651b2e0f984570ac6006c36591050c0a3d0468e8862a20b49fc36581f308ae158c00d80eb0c0a3d0473b8d1d02be2182692cb191a4a2b5a823c36b0651218632a84430592005a365c1f308ae158c30281410d9611cc4305043960a07445774861a22a2182365c1f308ae158c30281411e8208368238657003a11cc93f920505920834075806f2236410c38f86caa08f195c00e86d308f601bc821d20522360b12773c0f714e9360e152828a979f0f641d849e1858a1b2e7ac83b08bfb0f44162c251253109be4d68e72841b094415791a300dd081e2b18f4120864a1c00b41f3a33207cc0759227014e) (ReplayFast.packedGroup 6 0x195432c8f2d0e3e14fc1648afb11962cdc78b840f087e0d4c1b5904691972d1c3298b550a86195431f86970df2396c22181a7252236dc2448b8d08ca000c7ed850505aa493403740a7a36a17cc5b58b7f145e2dcc3ad871f15f6377459b8ae325ae17cc29f91b516fe28bc5b58ddd166e1be438f8e41106e3c5c05384ab034e069434484a121320dac465843ea1331f8416482cf1e5a01bc265852a919714fc8da85f316fe28bc5b58ddd166e1be438f8e41106e3c5c0538689094212ac0d281a70866103c796909900de232c26590d6a1330dac175806d1a22148c3f6828720f934462ff8d110c05029e5aa871f15f62dac5b9875b0c12247c16790990d0606940258ae325224b5c167853f168e1be41b5843f081e3cb405384af0006310486bc7d90a55029e16784890a4e029c3f689b721de3204864c0cb1aa5426622388b106a6411e58883c120ed390659b8afb0a7e2dfc5b9875b0ba21a440d28ae325ae174492d92732389377638f8afb0a7e2dcc3d68b7f0eb62d1c41b86971586293437c8ddd09562ee434481a701ce17042e88ae316aa3a742a18e411622228c4d48c1700a623a405381fd1ebe2f749674e418f5a1d6c41b869705da0ec41218733138a26b44dc8bd31b8607148238b249bbb1c7c57d8b7f16e61d6c5a386f90c12188c30f891f1bba2d545718e9d2622039c7208b111fe2409e64388a29c830bb47204e9d87e2101c592835b1b8607fc07b89bf12820cf26eec91f0c461c7c57d853f16e61be42e88691034a377458888a31352305c0538dc3091247145924ddd8e3e012c1768ddd04fa49341438c2708624c726eec0031f5e12bc24a8bfb1e5a32e612883b0945f17cc5a38b7f106e46d45b5869725ea32e432986550cb22d54796854305921ef4857871f088e110c9598afb06a60fc42078b37164a0b7c5174d3392720cda65cc5f3168e2dfc41b91b516d61a5c97a92ff0fb21f843dd87bd0a6a3cb45aa81a50a86111c221835307e2396c2088ae3166e426459245f38be634cc3138cb9013a21646768ddd02c63e745194d338be622048da8b6d0d2e18745638a8f14a21be438f92d90a7e175c57e863f0ca61a4c5ab8ae506ce171c41189eb13d233cc81392ef09122e32616c1d106c60c347708931125627ac5ec88e92192208a2f9cc510be52eae6168dd6971b19f445f45f38be618fc8da88810df22db45a486530caa196434b8b571e62170c2a182c9171a3d3c5ba92131b6e1c7c29f848909162bf474e8d6f07762eac92f90d716260d8c69950d786d644d4222867d00964b9c2574bab8a86170c5638a8f14a2446c1e784e516260d8c41189eb19e63204655895d1fb2319c5d580629d3b2204207840924bd35be37c8443087e19f41a9804b10464c342574b8d8be6195444086591e620b245a4865316ae170c8da92f50f7a42bc16492b311021be438f8afd15ca49941b3840f08860eec89a8d328ceb2ff44d445f398a222042f98674919714f400185090fda40bc26587ce8be722042f992f5119519d65ba871f110219d459c91dd236a2db434b8b49158e294437c8afd1ade17042e88ae516ae0d9c2a1882313d627c44f4895d17c6014c17282e703fa34d45ee8e10919712ac97f81a50f761ef479846758e3e0e0444091b516da1a5c5a48ac7151e17cc37c85df15fa14fc2558689034e06942e085d115ca2d5c1b38543104627ac4f889e917c6014c0fe930f17ba2e4c46592f50cea4bea465c697261e270c6558c8119e6150c5638a8f14a23d3c5ba921312ba33ac6e18d3f1ebe2e34465467580da2bf45b686971aae096493c93030ce917ce31090d70be646d444086f91692194c31186550cb2187c48f8679059e2d5c79885c30e3e4acc74e925f081e110c22283bb226a0d4c6994e9d9aae1ef474e52b3a236102422150d78c42435a770ccf319563b844ae50d78e3e4acc30491b511021be45b68b490c3e247c167869721ae2dd492f8d6f0ba21a0c5ab8ae50a8626ac58991351161435e30f853f0e3e182444086f925fe1eec3de8f31034a1a4457285c10ba249945ab84110a863ed44d5913521ad4c2600c80e6a567188438f91b511024c2476186f915fa2db45a48b750c3e446c6b785c11f6a2b942038367256535be29f871f15fa1be40258ae506ce172441189eb13e233cc5f192ef1ade34d2984d1b50c421c7c29f92f50c46247c9848d5704b21eec3de82c31e623d640a3840b034a462c0cf531f8aae163294bc81906e22a165548a85252d2aa617a8aa8a60b446c9824307860e15fa166c2cd263d4c861688377226a10fa97ac53d25e94c7e1bb83e1087d4c563bd9314a63b039c19443d787ae078c1768320a6372c341e08b32a4f31ac446280150f7a49e298cc6af09b6296a85bc4d31b4d428617d90a1216e004a4dac6af09b623144da8092a62f05bc194531587ae0b3412c81e305154b5e58883c1038132f60a482fb214232f41dc866904be004a702c6b105f2381229ac53f0ca6174496b85350d221ef40d28f2c97570b745d553139b4e2fd4269911aa6230bec850530f8f6612343764e5b8812102c79645358f7614d424a8e5aa61b2fb49774f2f80263cba985c1c904554c266ab9230a60f1ef41648409215e110a982c3b30762050497c52f58ef2000c97a527386d60bac40c84950926454c5429272a607)) (q (ReplayFast.packedGroup 6 0x55c7e7812717624532616c84b0df2177c6168755173a1b040a881d30c353ace06984c68f07029c8da878316d222145b547839342029c3c18b790c423a1c4c38b550d2e1e9c31086e31622290c5b98757107e2b8c5618a8b0df2177c5a380d92522150c689846d13da2cdc16c8d6f11d63f7c4c689b7138a12345ee8c4d1b82300c18b82971e1d261e3298f168f071be444286210d2e2b843718b0f0f06261c3aa8eb31d0f0e3c7434eb396e220fc22a83650d2e2a1c55f85df168a172441189eb13e227a467989c317c6014c8808d3f0e661cc49668d3508d60a5c25c850d09864ad44bd8b5323822f7444e49878c421b8c58783650df2000c43186b307760f545a28b3501b2172416c89868f0718843718b0f06ca30b463c87830f0a3acc5a292fb166a03642e4865310860b648e08a469467189c2ab885d10b20f6c788850509f649d45194c2d8c42000c616915c9e2f18842ae834e9de31a5c2be897f130a23a45ec82dd1d3b1a5c74e4eb3973a18b45e1885c9d3b304c26386be9c833cf47ce4e318776218a713cb0306ca2b526eec149011135be4218eb29a4f132c26782d2985b14e497849a1814e467a30dc05b1342186a613c3591a4d2a5635881c293bf059c0b483228b6f17442ae84ab0d12127c95285b688a7201471892488713187c29c86888433389c5a241f396a6220c5ab40a798a2029a0ecc371080e0d1a053c71f014e2e0c0ec91b517022bfc0f98e6b16762dbc34b86f90ca6195432c853f16b2455c10c926307122b9c2e3882313d633cc97786b287132d645498a551596177c5a591851e16208c033c69713d627c44f489f319e627f44ae8be300a636ac976910105ce114c2358855078a019a0f9c0a715fe46d45c181d916de2e0437c86530caa196429f8b5922ae0b24204821903e641ec58a836311462b9c5ec85c7071107ce57f8b6f0df246140f98b1506c626d663688a284330b243aa8e7b0f7a1fb20f9d1851696195432c915708122dbc34b86f905da0f3c8bb8d6f23060dac24489f117c635020eccc5125b2086405381d916762e0c73591b50bbe1c7c0f948e580de078c8dd41f396962dbc34b8b811526295456586f915fe14fc344918115ce17441b38b591e16208c4f589f113d227cc6798c8112ba2f8c02992ed1b560b9422981f320b611ac06b83cb1a3d114e34b895d05ca0b9c67992ed0c2e347c4b88e41176239cc2294219814e2d2c0ec8b3b170639ac8da8b6f0d2e2e0437c8219162a0f0416c8c2d0e3e2bfa1e5cedf22d22ec210cc71f123e0b3c30f91350c12029c5a581d916762e0c73591b516de1a5c5c086f915fe14fc8c08219034a1a0c573804b06ce208c4f589f119e632045f192ef095e12246a086ed06d649cc3d08b590fda416c06590ee84332d2c34888b1088e174459491831e162a520ecd2d9014e2e0c8da81d911ca39ec5a589b5014e2e0c8da81d911ca39ec8d28bb907020f3c38f80a7169646d45b7869717021be457f84ab0a7e06840d3868923022b9c07385d106ce2d64785882313d627cc679909519d21b046d581c504320ca42bc836b001e2ca20ecc0a7170646d430f891f0c3a07645a58e7b079626d658a871f16de2e0437c8aff11460d8c8c08c6c8797029c5c191b50c3e247c0ec8e7b234a18745a582670c120e0438f91b5014e2dbc5c08aff2302498c10cc53f15fe0bfc34b8a5515961be441189eb13e227cc6798c8113fa2f8c67492ef25da1b0442a83cb02aa056482c8b590ba22b9c0258127095e08642448cc291cb2ee4472805f2236277c3bc90b683b30f443bd8259136a309c1618ddd13be07647ac83b69c8311ac2b7895d05ce0b945d84ddd8bf2052493b89de91cb2ee402f89df04c20be45fa83b7032a05046ab92788be70be41db40a798a2029a29ac19d1de10ab616b883f0d2e07441aa8dc31dc226da0e0c2ad0765029e8da85f316d62dfc05385350cb2195479686530c7e0eec41b86f90e3e14fc57d88e516e61d6c7208b3715c6377474e81c116213a7689a847f0d65377657187ad0eb62d5441b869715862a2c5268b472522150c6ee8db7138a2804505848d0e66215443682471f45396e16c88e89c831eb416486970df20f4488d83cf1cb6247c58888a31352305c5fe8ceb0e621ccc0fa84b904860adc3ec80030a11239638f8afb0a7e196432a8f2d05920eec97a87bd223644d43f68b3716221d5416c8185140d14d605385f3236a14d45b548cb97fa1cc229ac3bb16fe20dc34b8ac3149a1be438f92d915f62d1c29a8b730eb61eb44658b371c822d5447281a7034a2b8c9488ddd138a28045ff8855097218246884ddd8a861a5c4d68221137223ac7388c4517ba33ac173846b1b91239696c8b470e3e2bec1dd84ab20de18241f08ae316220d8416c823c91970eec1e78b1103a2228c57189b301b20d844724535a5b22d1c97a911b226a4bfc59b8b110fb21eec3de82d90a6a3cb45aa81a50a8612ac474860915c625fc7f840a7a36a17cc5b580a71196196432a8f2d0592194c5aa861d16fe1be438f853f0bae2bec3498ae3145e2dcc3ad8ddd166e4b5c92d836b081e10fa6eec7ad16fe1d6c5718afb106e1a5c37c8e9d20f610fc588837f11460bcc4d483b117fa42a2517c2c90f7a42ba465d2d9014f17cc5bf8837236a2dac37c8a2f16e61d6c3d680a70ca6) (ReplayFast.packedGroup 6 0x200440292fb226a0c840ef8279050e09fc5d7874d0ea210fc2239217056a13640d28012a4df203c5dd88770f864b9a7f9caf916464bc47f95257901e2eec43b8415082e1f0c882c013220948ce0e280cb243d303e4098c0e998b23d44794c0f86de39b41759233101a289c357928884bb303c312860304ba052c0ca8cc4a1af2cac5a18b1916822bbc582875b0e5d410600d81069fc30f847f04fa3a4de2caa760cec116dd39765a187ad16953796046806b0c3e132c68849818e36016e053805b1cba26025f4c77d10b1261e3e193329303411c4c0805b014e1be45f486cf0e32261c6f29333208221f440187c51f463cb26f2cbeb26862e6c820887d196e200c3d087c51f46453c6f28f309f4704b40d28eed1f3709fc14284429bcb20f44438a49150e2afc5a28af91646170c0ff835d05be208c4f889e914d22f8c5d286a10d461bd474f833b091a45fc07c888e97d3029c4c08beb00b61be44c38f9b149a2a2c5618b3716fe2d1c5b58b79164a20f43b29333208221f440187a10f8a3cb40ba812d04ce3794068c2df0d2e150c46687ff1fb62f8c236846b0dda1bbc71f848d04062fa40688b929f37029c02d8981130e1c8c5f593431736410443e88030f8a32dc7cd8b53110e2d5a7cdc6f91f363e8a7e9c5c316893e8e37c8f31169204b40d282cb09561114304835306ee019c57280d916253e6e41e888716d21a5c99c4b9b882a105c97380150026005c7e949878f864b5c40088769303029c02d87b91a5621dc4008b9b10fa261c29f8fa323ae199e48f925a80cf170c4c0905a80b7016c0538d1d014e435c02dd047014e016c99f8beb268a199c37c85df0e224d1c8fc8ec300ce2ccc5a88f9b1641019e7618067165a2bc451c8aaf14ee2cf458d8b4f05be4d244f589f113d233cc4ae903f17c62e947398bd3089e48848f481c9111e1ebc8bf40679d86019c5188aa715da2cac8db9257162e07fc2e1882315aa27ac4f889e901ee257481f8be3174a014c7d58db505c245ec19e81871c21019e7618f9b1d222c6458f8a2d154629ac57585430b86019c9a44f9b9f364d229a5c5c310454d26749929110453e6e16f89eb14d23e6c4ae5347a3f22ce45ab8b7522d22c9c57e869f06ba29a441153458e3e4cfe02d91f9014e411c47f8beb26824cfc9a1cb35110e2ce29a0cb71110e2dd299fc6f90d3e4ce44439169267b2c9c99dd2cf13d2208c1af8ae4a6732d4c59192f1168a170c4f5932390464a361af8ae0a4eb45b44d0405ba3f22dcc02d90470e3e2bec053866716aa1a7c5bf8b370df22d1c2a1871116d64a343d087bf24ea2c9416f8c98a51b1d6c34f8ac3149a4a3443e8b2507e20b7c0ff8fc3119a24e44db8bd9067e45ec6618c1301f603e40e48e1080b72dcc59b91f9014e177c5bc8beb164a0b7c8238b4711fe2d5402d854317ce2bea47fd3231af5016e5aa821705be2dfc3ac87a30d3e2b0c5458a4d0df22d1c2a18ef50ffe23cc7ef8fc3119a2714246848b136e2f6439887331c7e1bbc12382490e322fa45b586bf182634fc18b80d112f62e4c47f805b0016075406d812b117543ae2ff90eb0c0d4cde16f8ac8a66b03dc1ad833aa31b0b647ef4eb381b63aca2fbc8070bee46345325333882a105c7964ef59dea2d52998c1e90db94c368e08b71261a2c3a996c52309bd490e0f392429a3b1884994916d265e200c2b28d4b10f634749968f72a65f18841a7532d8a46180a995c16300dd397631084ab26521f0c3e28e5d0c061cec42c53298c4234ac1a7530189de4c02993c69716154c960f19294a64743b47b98cb6a63b149c291846301114b5e3e184d914b6247c96b412d923e04b42ff530d8d3e396a876c52721d92eb605f8bad2607181c27c86009cf31a7c73c4a5b89b2296a97fc15f1a21411e30e8057233212ac0c59046a153205c43d82b52151408e00980152046268a97ac37703b60ca2978d1c1230a2c8a8c6c4d323194b9e20a84171e614b5e299808d0a5646cc68884a102be1a2a967cb3916922d5c593854305be23a2953c81522c5411e2ab861d208d4a965a48b571fe22c4a946c817234a21e293cc7c1082a21f293ac81724ca21ec2128f2ca4cb205c211887aa4bf10849888084918b1aa4462525b8c021a3c72ec18b02be3972924c4cb00dd491e27c8606a22b2cac88a8e9f163147a66858af106ba2c6a8e2d1151a4946d641e928c973713648da92a717351cbe16f83c10e5d46d66ab88c4a34b205c21284230cd63cb272dc8471cb5461616f895c94d327a45d289f117c627ac1ae81ff05be29a28c1c36314c145a65a485c316ad441600a8017134530b620e91048ccf199c6164a138ebe284a199c6f3066623a286bc62121ad30b62ae8815185a4ab4335887b0f823a6286bd0d710060d3a86bc8770fb22162857c42310f142a62128f30a133195c311907b834e1a3a837c41f1c0a021a7e8c8171fa1411e30091cf0b25081e35784db040d3e8e3dc86570a7e21dc3f6880114f13c5e03491e89e2320141914f0f882a491a616c6671af5268620b866d10f9261e6ab877b0c4641bc0af8600814f1be42ef91b5014e1c8c10b89a110961e0c5658a5515262e045b786970c421b8c5738987162a0d945ac85c7104627ac4f98cf3190232ac67492ef0d662d2c06c8cc71fe200ac236846b185a2ddc633861b02b6)))) (q (q (q (ReplayFast.packedGroup 6 0x19345ca49a7a10e2cec5a58b1516522b9c1e085dd0a7e0d5c80b823c933b203c9378ca323f22dd45f38afc913f203c5dd866b25cd128e7e382d109461fc2367cb4b162a2ca43678ae68e871a7c47442b1a50e288c3a84145913e051402d8743170647745b686971672423c2ee8b7b106a1bec1a9837306f20df49678b1305622bf44958ecc931f016c4c0c80f201d05160a2889f9022174c02d882a828b423c02d814516d21d0c9a24145a11e016c0a2874323a91b3e16f83c106ae3ff20a2c05b18c21a5c41e908f00b6177441a835306f20df484387430d9e425c3ff8145126a20a65308af88e87177441a837d0096203c9138c77061210547de923d096614cc00b902c8d9f47044418f0a81cf02e40b080e68d931bfc5e945f785aa1ff45f08322818b1a5c37f80c48b6f1bfc15644ff8a0e13fc3f8449f87c605bc788439f96161d5c586405b80b60dbe31088591a96188477f8c9717e2140494e8d10856f3e7c2bd40c198760de477f83e50dc62f1405dc28721de0c8405d80e680b7016c38a80c084a70d541b08ad28183411c02d80c1101e0adc129836f210e03044c0805b0e420e7c5bd8b6d16922bf45ab8b130a8649bc8fc8a1f16e90e7e02d8721210e4af441e839f16d22d0457a8b1f169e150c5f3925716cd0e7e02d8721257a421c40786f9073e1d9424f8bbb10ee0fc43d087650d2e1c8437c883d0b6e150c7ed88eb11d225742ee83890052252450089a9136e4bec5e392f304ce4b141e08bcd1146215454d8aeb0c2e034409884c68b6f2c1c578872f1635127e5958b0515de1cbc58c439f8d2e203c59a883d1aaa3fca1b7cbeb01810ade2ae8d468183016c39080c08427220c5b44145a3aa220c5b78aff05fa2ca2060c0c12332084a060c05b0bba0e2497d80690182317c62080030036158c303828302890ac659c8a51151e2b1c5bd8b6d16922bf45c18b5723ce06e416c86970a8647746b787ff11d226dc5048935135207f49878f1d1b723afc68f886d0c9a22f212ec9fb10a9095e16c93450d2e220c3b28aff1e163e34451421384a6260402d86f9042616dc12b8b3916da2d2457e8b8316ae2c9c58981b90d2e150c0ff8d6f136e1ce212bd1d504ae220c2fb4257a3aa177457c8b6916462c3c34b83550e5e213c12e40c180b6030430f82130e42094c4c0805b0df2177412b88110aba429c1d784950926137c8754257a10e47e48fa8455255a46545bd42139cde016a0f7c2b1042906e65bd87a717050516144839e8183016c39080c082034a9457240c18c12094c02d814506a620944148213123e030412b81ef050e06ec0dc8dc724ed030602d898104a620a441283530df200642b282110182203434a825d214e0ebc24a849f020243ac009923d0e861d2416082b684bb421c12e8afd17062b94952898f25310976025908723aa097429984af09121b244418b1507820dba364cb4515f22da45918ae1161e03160e880d9183103062b29087018a030430383af09b21b3c12ed08723aa09745be85f796de2bfc5948b1505fb1d9439742579302095c35789d084af260412986090c46247c843805b04ae203417e85f705060a241cf860709b21b241d78c3311411b2636486cf96da2d245c18ae516ae4a9434b91dd0a863e7a364d1d504ba2c547c9836e84bb220c44f83c104b90e7e1cf8f6b029517de84392771df21364914808b253642cc08383bb075e09741b7888316922b9411e8b5686df2d2c5ac827b847a2b9a12ecb53168a08f457042579016158c2fb921723e6095c8d3421380b60dcc0a2c25300b6097448f814503de27dc143827f03760a143a69277087e148c15a9228828b188c48f805b130217744178801100620144088213028a3cdc9118283051210fa0a2c05b0c3e247c4c085dd242e051426c82d306de09ec1418289088d09ee13d82c123ae11121b7c685117d09ee9148a7d20421d340d2827b088d05163038a65028a0dbc1418289087e109e15a842686df1f343a88f6f04f64842109c2570386084c15282b305622efc21f425d80b6204c667425384ba094c367836e84bb0974390805a84bb0974129805b13021b2476b9349101e155c37c8e6d25ae1194001847f08ea1d543cf8289050e36044f789a3133a269c4cc89e50d2e1afc1ad80f705be07fc6f589a88d93094c02d89810d924d22366c4550f462dda364c9810aae016c1b7800308fe11d43cf8289050e360490b82ef1cda209483e436fa5ae016a12ec25300b60dbc60786cf0e2e1b24175836f228218a496390511e2e01bc36681e10dba13ec12e46cd85d60dbc4098a271fae0422364c6cd0d924ae2607c05b04a626046074fd785d6204c0458411041e3f5a607cc0f26931e549a3c00325af155c30e85d90b19303e2ab8721181d371600a8dc4a55b220c59a8b710d3e3fca129c05b0e2a094a635c2ef18d53b5e2ae805b1022351e2ea92ad1dae36ba668c80f2061094e4c092d70f2a000c129805b101e489c43b916d1ee62fec6f2851d0a4633441bd882f226a42640378d1105961a0c2234cd18bba22fa129d2d700b633442ee837919ea0e24401880525f644d40348253064209fc21f84471ede069407391cf0036351a668ccd100b54d164418b6ea67f01ac03684d30c3e04b468852d780b6177496b9339901e33d296bc05b130217741bc8cf50712) (ReplayFast.packedGroup 6 0x1a5c5b78e778bba1c5449d40af8106195c32a80af167639dc59c909723a502be04180af1cef188442c885d0512312c7468c51192e269c28285010caa17743499201086e20d4417872110062e3430282d3003639da78ec7211277411c415485f82d2095e2ee8ff6815f0b6404186570caa196431f82ff127602bc5ab8b830a86210c4ae8a090bba425c0dc886d070a49a2057c2ff0cb2195432b863f1276177c84b883d05b242842a188cd17c61ffc49388e9125626a447988f50782177483f86f90e2a1c8442f92f304ae2afc5be8af916d24c3c0e88dab25da1b0c1898f1d1a3e3afc2bb8901015e0e5a83fd07f106942865ac888316a541fe17f837d06e64724441907ea12f1c6c837507f9e1632fc927506f8bba14fc7e390498096424249dcb3d16962d242538883168a24ec5a58883168a1ad4824493b96823cac38784a312754126164871b0bba386c41a8fc70f7a0dcc86b5047904e20d27bac71b12a314fc4a84ddb98963a347614d39882a3dd2666cff115cd235e20a9164894f004c00b801513cd09062a6848b1bb5020e2ef805b028a2cdc16c80830d2e1a7c5b58f8516fe0f04120919f17d62c945aa8b470a862b8c9488b8701ee0d5c4958ba500a60dbe53a86e90b4d090634b8b6b0d3e2dcc34a8b470eea09044998c8d16aa2b8c5508f6484832dcc5b58775166e177c7c28b7f07820b645a38ae301b233bc187831315f60d4c0e282d10dbe090425387f0810705140418b6b189605145aa8b4716fe235c8cf8b3705b2150c41e88e912560f045f5836e91af05145a38b3705b22d542a1883d11d224ac4bf83c101062dac02d88d70eea2b8c06c8f651a720c4a46bc145168e2cdc16c8b550a8620f447589c511d224ac4bf8083158629345b988d717021eb457188e3878220f416c80d91fe233bc189884f0c2a185c399826b0496333246bc145168e2cdc16c8b550a8620f4474892b0782238c1b7cb25170e2b8a041c145166e016c1b780828263271c46640838d6a0b645aa8b470a862a2c5618a4d16fe20f41e088e90ffe23344ae89a913f625044938be3131a020c5bc90db170a1d9497687690d7e21545f586170ae62c945da8e9d188a45fc07c833f04062f340988b9281072d1c5aa854312ba26344668be311d2235c495897f0a7e2b8c94880d919de3d947f8830f06262bec23686090c2e0d4c0e286bb01060b4434780f104820684022811ea05b120403750238a7e1fa2471c817234a21ea29dc53b11c5405e06d857c8ed31da40e98c1284af20f412b4fe9a362486218cc5c306313db67778f6c90af215c7264fe38e2243527ebc703241935562a28d548d9b1f443664f83902a3e0a0bbc177195e448264fcc9d193e325a669c33901f603e48c7406399a6018a765c8451d950c66014831894d31c145344fb5829242827c9c69f1fc53db66a291909ed7205c87c4eaf8bb23aba5c6c67f17193cde31392dc895302642544f17881245da075c2ed01d517ee17c85fa9e13187c7da4eff8b86483a77cc55524293b5e2aa921a9d9b005c810485790ae44e272ec06d21f9391e1768fe89c13005c8114deb881246b20fec6ff03f90b0e03682c2979f01b45e74dc78b164b0a6c0c69f22f5355641d913688a7202c2294d478f8a41ba24ec6a3093934463c78fae9a170b648f24bcd907a2f32667c55522c5331e1b8917494b3205c52c4c559032457a620c81118a9225e1b1889698771ac47044c0f8cae4ca25e5c627263d2f1627392e894fb0dac9054a658cba45e2461c08f11850c5e27383168b63062c82440c38b62030a4f7c4571ed90176144805c810731145618a8b149a072c0e98bb51a3e2ec42458ae30de61bb42d380f5010527463d48b92869f1ec410191c2828b016c0a28621069e200c80749a789f61e624cec30f1cb624aa4c7ce471679051602d8c6900b60514462c3791c9d227e0f39294911b153c44646cf83c241fa0a2c05b18c205142ef90870d9e2ce45288ac716922d5c5898b2715ca150c2e2835701ee227c5c192691d8a27bc49c83bd077e32047f8928109de186a44fc89f133a2dea367d087118a1b3c59e8b2d16a62c6c5838ad9078203641ab830f12562e944c7888316b1263e407922719460fc468546cf918a263c4d391d5212e016c5329087078227441e086a916521b3c57384650b8a03641ab86d71e123ba430481a70bba1a32532cb4b13b3220c5a249a7931e23148ea898f1cd6231402d893b134e42c484383c113a3220c5918a7d15c1269e4ec91f4927727445a548c580b6421c4c084a3134e2cf45968b1b160e2d6456c83f7078203641ab830f12562e9449d8d0a89471aa43ba88c50dae177429f8ff9094645224d3c05b1302421c4d38a65154e2cac53791b716062c5c5998ad51f86171406c835701ee236449c898d024637d414e8a75143a22f40ff914c94fb0fdc4f74a6580b626044d389d10a8639ac8438a6516022c3456883f71f8603dc49c833906a6393a532c54300b60f045328ad31642171406c869f0ffe23a449a897f19de0c4c6638aeb038a119465188010db529961e0854300b60fdc4f78adf1f8624e42ee88351f8e0d4c5ea8ace93df03641ab8bca93a339ac8438a35155629cc5828b191f462d0c72e8ad7078226bc1ab89391a0e32ac4a38fc314163f3c60d91b50a9a21b40d482490c96)) (q (ReplayFast.packedGroup 6 0xd5c8a491a880bf102420585dd18963d2402f8655240a408202fc409081648f42998ecc801f177483f88570992003c3ca805f0caa19647668093100a042c0b98003104a3c5c88d861f0a121a4c6938b8c82e7177483f9048821714e433f911b22be43bc03740938992017c32c85dd20fe215c32a8ecd001e1e548f18385228242c416b8381105620bc37c800306a63bc4025860901260be417d8f5901d2485c8c882c5034e05ca049c655012639fc22f89a481272e34257853922364acc15183b080bf177483f88570992003c3ca87c726220e2488d805f1002201483383b1028e05044fb806f0bf617f490b82371d99017e2ee8389223641fc42b93110992003c3ca91e3070a450485882d7070220ac41786f925f60d4c778810b0c12387c34485331d9a45d44f0400f8bba41fc42b90b104320e148a0809300be18fc32a8ecd04be003c40283b1077645dc0f98d5902274524572400f8bba41fc42b84c90126017c32a8ecd04be36543aa81130c7e2fbc37c8385228242c416b8219070220bc1a9804b1de2182461c880910160be490b84db0c0a1d4c1d182a9088606840078489171a11948d591a9229207cc2e285431ac63d92007d0b1228230648d4914903e603dc2e280d90a8616ac7d2800e98332db48d58afd23ce1a5c2bc8c1898734c147c285390a0a30e26cac11326262ebc90b405f97de1be42ee838520fe215c264914121620b5c1c093110712446c9828bf5100a485c417805f1b2a0d4c30487551de3086481391a9229220dc85088830b8a08f406c8543157e2a1c5b483c91de1409e5b68afd204e04025f7c5dd20fe20ac0258803100a4c1430f853923424242264c5dd20fe1c54415804b100a13247ab86550cb2424429c867f2236110c1d882a304ee2fba7abc5dd0e2a20ac402880120fe0e2488d906707620504529806f249a3d5a264c4c92609465634f8732a32314e42678508846f14cc248823724a5372e5b68b7b02021a5c6438dca9e47150c79140938cb2024a089c2fb0225463e29b86550fde0b3c219891f0d1d45ee402880104be1e5a0f8c28703e1450e48f9142a0cf200c8338600a2f3209c58a517796962d645948b151ab22b9a8bacbb904b609448a18086a2c72cec59a88831671379e6f38b02a2bf0b04959514d8d52096477487509bab2ddc6ea8b14970f0b5c5c3514991062b82899c91f226545068328b288127024c0a39311157a0212049c08b011a024a89cc1d11dc142c658a90b1162544de03580690f3d44865228a8315762eda7daca4114fe2adc5db403f808600fc2df4cbd8baa20442ae85b50b7212542498f430aba21849448cbd08123ed287ecb13164e0b5c5898b2715ca43e61ab8d7490af215c1c750ef828207060e083b6a1d71d6c58650d7820a3bba7a1c2f91e8542de2ae85b50b7242dc24a90d69c470dd471150d79b26420e30390830c01435658f8b210eae2c8a85bc55d0b6a16e422d92369c6f38dc42b509d89b2482430244c9a13a1aa43bf84d3099248243e6509d8efe42da70ac2e31125045e2a181169af31e2470a4cbb80d207a460344c98d521dfc26992870f9a35e465d84c90c0e052484e50d38e2e0dec7f350b58dba000c36c4dd19a8a005c7778fcb1f6e3742859cfef04c9429e24592b0a13f1c3c64950978cda41ce210887aa08f00ec01b80391b69351e21090469457351c17d81491455411e0a38abd011619b4049925e9aa7185c6a9409389b6024a6a3c7c504be351c35784db0ea53e1635789a49e93177438a8834844b051432c86551f0a030432b863f1e923b3414680c106f2411c0f9906507ee0b7c10c8d690a863fcc2ee907f106a1be41124ff396da06e434b90a2844b150c16f8883150e292455f8b6915f21a5c0ff895d11d23fcc4848939131a26dc4d487b3216a3c8c3798dab01f603e445e84a91c2222ac0e48047044941969288b26a08f030410c8d6916b23c2c5b78b290d2e0b7c4ae898d1e462b9a10cc21916953e161bc8813070a0bac8a983490cfa41cc9554f49828a19546ed4e8d9aae1fb26f3c1450cae2c544218b070caa425c587888316263a342ee907f070a47da6edc71b0bba14fc41a9065212135a641e88431705261e43d898710ed1b6e0f387190db61b3c7f38477257519ae6b4866b1bce4ccc8b24d6990f619ac9994c938d523d225f4c2d5213e421a4ffc37b192524161a388d386921e0e17b810889470b7c6628d648437083c07ec1e71a11020e2ef8083015e2d1c59b86590caa195c7968b810f0603f434b869f16d62dcc7c2927f05921dd43de87ea81fb195c5c088430f060b645aa854315162b0c31f85df1ade3bd447489b71412271450089a901fa327c5b58c5116f22e143d389ff261e21b42458f3312be086c5218b728437370469f84c281fb195c5c086590caa3cb431f8b7f24fe0f042a18d6f131a0b6442188e9125628244db828d15162b0c52682c90a7e386c3f887a10f7a1d544368b7310aa1ccc1fb83fb0c2a185c123824b117222d475f890511a6123498780fd0dee0c4c10d8204815f020c32b80af1ad22cec34b869f16622ccc5f48b3923a61c3c2514be98c422fa26b4c6570caa18fc6ed87fb0fe61a5c82385dd212e41fc1098715070a20d41a990a724d206e457e886d1ad24a62853c3c111064722109c21316d941fe1be90d2a08f) (ReplayFast.packedGroup 6 0x29b486c8d45002a3f2c16f8bef1f8624e4769835306ba3292769cbd71f1d32966528f2e9d17195c5f54d4b94da453a253ca6d094d30e6057865718ea30b461c855d102a32dc6bd803f17f6148c556d237155930e663a833f109602bc32b8c3913b6103443e87bf268130e602b833f015e195c4438c39081a411443d887d2622200440187bf0a4634dc5a28b530bfe49341e886090762095413c8277263a37c421f8465170a0d4c77f4d378cae34da61cc88718ea015c8a784a71872005c00980150a86170c00f840d208a117c0a08d4b027200b41ac8fc313d6208c89e86f90e0a4414797833505a238ca6a5c3cf240e3fb41d84c0f8ec21d8c45a49db802e004c00a89da91132d0c2e18b50867f02bc32b833f0aba205465b8d7b146600fc5fd852321da2ab4303841d1b250cfe6078b750cae352c02d91f9067e2224507c7bf231e21f2444c6570d3e015c8b48b7b0e022fac99e433f981e352c59c91f9015e015c32b805b16ea1a7c5a48b570a8645a45478a51158e219479881750cda2c9c16f895d127226344db92750fa222249738a6d034a268450788030f420cfc3828afd1d070b4429f844324b601743f84d4b981e02bc32b8c751e62352c6e5c7bf081a21f26a5c0af18ea3cc432b8057081a411443d887d2622200440185230a3a17fc84c86090c3e247c88d924d0762095413c931d1be2481c23291e31b9534de48f85ff2042180263ac6570842051c84b906710064c0a607c0af0cae303c3108f8710f6107c5fd8c75155a4ad42918eee98eb107c7c380af0cae015c63a8d1d20964afc97584a7229e005c00a91051f0a04e42e1814b0dfa27a44058f6d104531d63108c0f175a407c3e54bad8cae3e1c43d8621181e148c8d983a11a95107e32b8f8710f618840ca91d917e234da057c657015e2dcc20f927916f1107e20f8b7f1072015c5a3865720762d542a1869f24ca2c943ac841510f621f44018805055e0aa41598a1b00b6020c59b8b1105be23345f38bd915f60ddc63a82391da62daa50dc69f0cae0ec488d83cf0c3e2c442ff82d7097223ac4e28e78883f195c6078f87056a21ea057c657015e016c7458657083e212c44380af1d06015c02d92652076023c59a934116462d145a991c117360b7c5d6869f0b8621f447482a9056624ac50d9323170a1c1463a8af8943734945878b8715c1107e32b80af00b6107c50d8e8b8f8221f41538e1a9437195c68e8b7a883f02bc32b92652076015c3e88d1d268247e459391690d3e1c0499d40af8cae499481d808f00ae107c43d887d1002200c4028f870f820abc05783b126820eec1e783d10d3e450c0438e8b038a41a444388391646470458782d706b2286a834cb4916f62c4c87e8701185649c281dccb7056a35ea7c3c8030cae4cba6f8c801216919b640b866d1be115b63e08ef089bf49142b6414b8026420c81d80130296137a6ccc8f50b4d28ce2ae8199032a3664556403f802600fa131c4d91002200c52d875314660064131433f85be38fc853888d1f0e2ec410183f301f20cfa7d3c7ab1f4d417e0ff8228a0a72dd45bd87012385412658d8359160d409e45a8d1f11263e1c07c829ca04305049244fed84f209927ded0a7172d3e9e10187389f4b00ec01b905f14ed3e1e45e8bb101f228727c2d14f0026005c00a90d9220a04e42a18eed13b5379e6ff8b791bce2da26ffcdff1f4e2bea7abd1cf0c01306660381e500dd2eb65b888470d3e022c047805713d627a4978930d102e306421182eb1d5a3d5c1a8856517593d5e175906891ab00dc46a49cf9126273a79bc43f088a446c89a828902d20fba789c46b0e1202445e94ef1902e42ba776c6991cb5015e02b865725b1387e49c8a749b33366430346b3953e3e2454d40578aae1acc30e86570bae015c2ff84d30d1a069470f91cf1f31387e20690452609379e3858af89bb72db44cf8afc9ba3017487d4ce199b62db2519c08d09b240ea0eec71903b9269694290c715a11ace4d28557146649fc30e85d70bfe1a242998ce10d6528ce8b88a329b33147c22d908290ff45b40ca887e829701ac2678085029536560f090529a4b2dec58783c11669247648e89669467189c519885910ba349414487989ac72dd434c8b6c9a932c3c3838b0a9a4f012c2584d258aae11fc27d8f370c09333620a87c510f932f66a38f2c9833205c60c4c4b83d23bb2120c6a1048130e66e888171f9530d65b98b6b0eb62dfa60cc42310fd2fbe009801700792f2e35490d097733c4c5e549f78aae189c519885d1e263e1c2c949ed8bb630d24f0c7151891269630e85d90cae489c7de8da4914b352452e45fd97e222922fdc67f2565132613b826488bf42cc1dc43898cf620aa11bcb0b169e2c7c4d78adc844b177425a907f009505166928b3c82172d2c6668b58818309643bd874c815f05245dc92471b3100fe00b8015007d024e58582d7163d017e02f8657028a203c814405f801e204432985d3028a0e1465e90b6801f207400780af028a379c32a83790182376c7a4822522c5003e2ee800f1fda1c6c29f837920de1954847923d1ead003e2ee907f001e0bb46f083cf06f23d241918ac101ce0eda007c9ed0bba0e1483f8381001e102c204805f1d9a19542998689247a182448f882f106a200437c80930eaa43748f14093a28242c416b8ef1204e))) (q (q (ReplayFast.packedGroup 6 0xddc7f34f1386f23d22785c52709693c2625f87af0e613b4e2ee907e9d231c2c4118bed17a50f5e1bb83d69d172acc02b8aca9d0f163442c885d0a0a325a741c5d91f3122961248394816f297405b88a49bbb3c2c02b8a0f9bba283c59e4e7b9d222c9a710ce9f24820cf26f8ce7b170537965ad8b630eb62d72546ca8d169937765078e2091c323840934dcb8cba1a226e2c20b14b1352e32a85330d11351e41f884116b934de93e806e9a6720444f64d2b96ca438c7fa4d1d86ca2b9a65ec05f16c9329642e8785195d31d659481ff14e9315e0f4806e9873071418a4c0f8e2a2dbc0e88bc6821f0b5c4d489b3174a0cbc49a8a75044e043c1884bef8896123a5d7c65b227d2eb6353895c955b3b744604a79a46615fa534c88316bd28ce3378dae945b2de45d98b72945712442574a1b910e2d12053c057014d283e2a285431699256689a895900dd07ce0f98b58930f105422248ff86ca0b7462b48278bb224ea158c1c505621a5436147678a3a14a4348466d815605645d446578e2a176c87b44a78a8a2d921d7c37b162a209c415427f85da0c8c84080e304f30a1c03742638ace017a0a5c6a91dd21b740f481e121be13e4037412da0b20c3a057c6211d0d016e126873480af015c02f8657015e04b402d8657015e0ebc02b82630296020c5888803267e20144009333199a09fc796426380b6195c4c380ae8297016c0578a2b1979016e057865700b604b604787c304f2098c43b405b8cae02bc2538ccd025a1ee494788771a561034400805b0ece247c0a5412d8cae290c47f8ccd0cda0ebc02b8b4516a62c8c0a28b9b0b86351c53681a5166a20044018805107a04b499f866b1f3609fc6f88b0f16d244f434b92f113d5268629f868e91ff2dec973928e8cdb195c40b8fd10cda21dc3dc81448ecf1dec53c87ea894f195c05783af00ae290c3e884a71d16221c5cd934316922b1c5288a8f16ae45a45938ccd10f621f4380854305be3cc44008803100a1e840ba81a5025a4cfc133827f16260d6441189eb13e227a46798cab17c62e940298ef3214e38fc813866b1f3637c45b6876708da4402335c2830512110a13fc657025a06946668057226a110c165827f04ee0a0c95491c7175e4a24073819e8ccf07a436c43af8cae157440a8cb7207600fc0cc85d1075d129e5218a2b18ea0cfe4438f3084f313643e18657180a48248998607263237720a2c0171b8902be32b8145067e02bc5bc87bf10fa09e402d918e84f3195c19f8145015e372c5bc426f9f8634ca057c33f0cae1f44057855d1af623fc2918527185a2ab2057c65717d6015c0a28b4716aa150c19f8b730fa2199c5bf875910721e8c34f80af0cae2c941378b371bca016c04182df162223ac5f39135138a2bec8ca83770486129c48f81e305960a2c11c879518d60852137c7d1028a0cfc3338b7f00ae2d1c5aa854316e61d6441c87a30cae1034822887b10fa4c4440088031a6e286c926824304aa09e48ca931d1be227142328b6b170a09ba333c657175a347220fc7591a7e3c4c738433f828a02bc32b8f2d067e28cc65b433f828a02bc7968c75166e19b459282df083e2dfc02b8b73168e195c5aa854300b6020c34f8fc3162226dc19f866b266606944d0880111321e8457d8c0d0dfe2dac29f8d7919764264037433f828a02bc93a8f2c828b195c61c8145067e43b46bd433f9872195c0a2805b067e199c50788e390964d02333cc390cae051402d8a0f0cce0cfc373c88716a5199e61c8657028a016c507865717d630e419f884b23f2015c443934323822c8c34f92f105be24e44c689eb251a015c5a285c30cae2fac591882315c203dc19d86e70b4d129e0468657094e21dc6958f571e21129e28e8523011a195c8d992ff0d1d05160578657028a157440a8cb7146600fa0a2c33f187202bc0a28b5113b619b45908417034a26843e584a706a60d7422282d115ed129e4ed8b330cda2c8416f80571686170c2538af703fe1c1441189e9174a3d0419d44a793b629b44d087cb1006069420b8b330cda2c8416f80571686195c44c931b161a2b7c11e8609029714fc92d41459872015c05786571d16016c0a2914f1636352c34f841724ea06944d088030f42052c2538af10e0a30345f189f12476208a253cbef229d052e58d904906ba226457841459872195c02d80af1d160cfc42591f900ae129c401814b24ea105c0d289a1028a199c2e1854313421e840d2841702ea195c4718a2d10461c147418aea945b2a8c5168b170d3e27ac4f889e91f862f8c029908705ce22645758705238631148538dc891c71a7c2e1854313421e840d284170cae29a44118d190e0a2fbc5768a2515360b7c29f88e911d62b3c92d869112fe24ac4e288e3123e3c241f08ae897df069420b86571d0529a62a1865713d63f0c29f908724b61a4430f91351e1105160578c3900ae195c19f8e8b00b6129c401814b109649d44d087a1034a105c8fc8b2b163246fc534923b028a0d4c1ae844505a22bba0a2c145104529a632b80570e0a3a0c577414596320b7c5398aab146a05d44f589e914d232ac4e18fc3174a014c577854d0a9e0b44222929115ae263c0a28377053a08045cb8b051c22224c4c58e95181e143c398466786a611143f182cf0ccd052e32b8017002a052a253c87710f6129c3e583f10a86) (ReplayFast.packedGroup 6 0x7c4d189811e5a0084797833f02720d8c01681d11b0d0cfe00b80150026265a11fc84513b9053e4f48ba503fe0d744f88be30e0a1bbc3fd833b066e060c35086f51ebe330407b80f91c222ec47bc8292803f008479789811e5a1c141568eef002e00546a2801306de208c11f89f117c610f47e581ff029e278c6568c79003e2ecc4ed414f80423cbc4c08f2d0e0a004c6a28015002e3bbc1b7823f087a3f2c156882313e22f8c02b8a2302720cfc3fd8043181a053c0a68fad0f42103443c86331006345a19fca230272015c55a8eef0026351400a801713023cb40108f2f0e0a0dbc11f859f229e152c4438145055a208c4f5833f1f86276c3ba87b9142d288e1568057156a260479680211e5e1c140098d45002a005c777836f104608fc2cf914f0a96221c0a2883b13d600b47e1895d13b61a543ba9186887b260479680211e5e1c1415680131a8a005400b8eef06de208c4f58057156a219467d8817082604e41a8802d005e2fac43c8f3114ca221c8a781450a961ee47e189da86df0d4c1ae908113c908fe4c08f2d002a005c00989e7193e3cc4443814500ae2ad4306883b0a8a00847978705055a3bbc41189eb13e232044a68be30af6119411f813919f63f2c19f87fb00863034094814f0f423ecc2068e18867f00847978eef19f63f2c0ff89811e5a1c14156882313d22e944f58057156a20ec00b80131f86257419b89db0d2a0fc43ba87b90dba1d3421e8a22847f005400b801313ce015c55a860d0a8a008479789811e5a1c144d58f8e8477014c5d28bd701ee1ff417182e11c22169a021c017002a004c01682df0272326c4cc403d83ce472a010c021229e26047968015002e004c021803d1dde17442de8a65202214fc38f84b4804338248ab836f002e0054009823b047e04e40168057156a152c4c08f2d1dde35140108fcb06b20ab400f8ecd104627ac4ae833f0d2e268a766c9810e023cb21b7c057156a005c00a80131076211484b433f9c12455c11d823f027226047968eef1a8a00847e58359055a00540098017003e1c0441189eb005a015c55a854b067e257441d8c9f13c50cfe4c08f2d06b20ab4380882313d2014c5d2854b1f1e03dc1b7423f802a004c00b801f13023cb44cb833e84771c7c1688d45002a005c0098043007a08fc11d83770a7e12c43f886d503e1382643289811e5a005c00a80131ace278c52187cf19e240426b3c98111023cb24c0ced3002a005c0098f2f130239bc4f24981802a004c00b8ecd003e1c0c4c091571106278c52189db132e04e46b3914f1b8607fc1aa89bf1f1e250477349819c122602652cca51c99382600a8013002e3b3400f8eef1a8a1be46688139005a420c7e587210e2a3cbc4d181ff06aa074470489e30fa633cc6558d879146361c18647d3921226dc11187d30e71382600b80150026268c766801f12f200cc704906e994b2f0c65250af91ea169284cc2d90a9604d407880cd1f9e22ec499509793c6290c4ed4d678ba6359a841c3732103104c1a34d67802a005c00980431dde16f432e80171022004c00a8d670aba2ad42a08ecd003e455c4208387070a20bc09c8fcb06fa0b5c797888313c6327c52189a3143e276a766c015002e004c021803d071128de6918a749063176c67243898bba0e22156c2ad028a004c00a80170b82121c021803d07110ab63e88831146e121c1568017002a004c4f089ed13463cbc7668f31242e382424385c1002e0054009897900664ce41b981391f9641be39787909d9b0ab42438eaf106128de1568487101e3abc76648318fa2121c15685c1002e00540098831134628dc3908f2f219e455c766882f132e2ee463c8385102204e455a89db1f96453c16b88410a96287a51bc4870b8220d2418c65710610ab600a80170026279c156914f0b8a3e3a430c57706210e2638d8ffa855b121c40880170b82004c00a882f105621841c48a650cba1c6c38a872113463b347978cf506e6290c09c8fcb055a276a243c5c1002e00540098f2d090e007c51b8861110a299251bca371e59419e51d863105122162725c5391c9528de8a785c71f1d12ce318858e890f3cb42e08015002e004c021803d0966419c4f385c3229e2184388906914ca121c62f8505002e00540098881146d419e8338f2ca0d314fc25750678b82005400b80131f1e171c8a783e910c2359c0208a648967170400a80170026010c83443898b82005400b8013008600f437c83891e5a1c0483343898df2170400a80170026010c01e906f003e1bec88284b3096a120c4f38f8f0b8a453c408838910c141be2e08015002e004c02186f920d300f47fd50679ff6051282ccf3d20970de441a4e638bae18c479240418026005c00a888113c6290c4ed87ad110a051400a8017002622044f181771cc6314455a89e70a8a04e481e899905b23a8452189db193e268c34c895d13d623ac505904b13ca20648a785c30c86346443683f10081412e0098017002a010c77783f710da18fc321914f208b17442de4e63802e005400988851102051465689e28d4b1534352895c887b2e641e7814d0b6201ac0b0843d09ba398c56087750e9530460cd810901863042813cb13110e2c3a810c1710c79407e27e85030d1d3fd667680e31b413e1e1758fe69f0b035c2be4f6d809612da7abc7fd06ca0c3a7a0c8051002)) (q (ReplayFast.packedGroup 6 0x425a86ec0e7064543665fd85bca1a7200440290d2a19f0bb417890df08ae0212863c6a90eea3b2285ac1672167110422382a7051d27fe0b78379093e27fc6f450978cc6004a4a5c8f712950bee17d80849b3336644794bcb8bb62f2a841c9ef0a461d320c8c7df0d26064434447bd8f761ef400950638bae17446ee423186aa08c2234c88f08d22ed241bc7751aae1ddc3aa87a10f7a1cf43dd87d90fba1f6c3dc8013032a063c8418411106e2db48318b13164e2db40c7819d07e2111c1a9823115fa425c1be8b7ea12f0fc45b68b2716260d4c57286fd212e309c8f580ef21662f644f888230b8248f2859c6fd151e2b1c0a891011d3a11945a485550b9a2a2284bcb6d0dfa24e449e894119e62f8c4fa910119c2208c23284890b8212b2118c2d7114608c45ea50638d2e2c9c5c18df9167201ec57e86ff181a2f8c2238379127a0dbc5bf4df985da0eda41bc7b91aae1dec3ba87bd0f76004c8418411031e06743ed87dd0f420fc441b8b6f16521a5c223835320c62cec16f909700f62bfc37f8df8a12f2cec1a98b1515ce41ec91e90e5123e17045a5839d16c9418e3de87bb1b0d20de6ab877b0eea1cec3de87bb0026420c2088837031e06740ca87dd0f421d541f8840b088e0d4c859908720c6425c50089fb125e341c6398c5910da220485a869711d6150430390cf06fa2c448638b60a19f2a445ea8ae915e6431e2f38bcca16b0d4c58f8b6b17aa0df457a5097906e1d5485a9097161542d61a988370fb61d5444090b506fa2c441e088550c1241ea85ac7a10eaa431c37f90b4a18f20dc3aa8ae9212f0f0484b50b58d2e42d496290b78782281a85ac9b7137e32ac4a08bd51521418e1a98b31162e2c0c4408b3706fa418c5768ad50dfe228c0ff810ea1671f740c7844706a6102c41b819d0fb60fc403d837911022bec592907b03fe439448f8b4716c22dac34b8545166e400616f90011d3d425e42a860920f1420e0c7819d20df017483c506d900e1d342918750a0771d343a984fb09b9157e2b0855f0109393e1b88c649bb310646ec437b8e420dec81d8b1486f71c841bd8e4ea077177449d4e239026388a808ce0f10b538de88d8e369ff70ecc926816500dd3f2e2ec8f2f0b1e3c7c06fc0df01093efe2c6858f08fe3cf488d83b29f6f0b5c87c4cb38ac632ca2f9c2610be53b563508ed49f1f105c7bcc41500253dc62ad8559010a201c0eec48303b93d4e23a84ac9e632b842e38b529e5f43948a34f2d81c63bbe319858e9dcf2b842e48b449d9b14043cc4e5d850e07b2520c80b1ea51b1e3638a4099cf3ad43068ce69c3320141904e0988160ec26c3c40b0025359e573835f165135162b28563010934de9468b22810f1e945bc4085810a021a044c3771d2e44d469b40878112021c0094d178a0a164a680d11b0816110a653cb470c1a2d825d3c64316c52ad6799925d1725292e64b844094472db43848afc84ef09dc1474a178b8e34024f3cb2d05be2c6a4f2c5d71e49278e11f89ea93c3197443e49dd8c8245fa4e7c61110a9268e076859e9333370c5f2836e8ce319c43378012932f00dc01c8a7514d5093e48a888f026a093a4bcc7191ec1256e40787c994da34e43c9c0130cc241b2336c1d10c6212cc2c680cb08ca3efa313ce4d0bd2167631b83df10b9129632184a489bf195c4f0443d8d521df41e6c8590dae140c48642ad884a004a13ac85d0c6e2ef20a2c5050b1903ae2c6858f0a0a1f22021c3db10ba03ac02181398c4e017a075c3db10b62174283803f05da00640758bbd00de391c05c8e5c81d701a40b78a4a80870f6c42d885d0a0e00fc1768ba704fa357c03784df02de06dc525404185da0f6c88e9088807f0bb41ed885b10ba0c2c2f4879302ca49140f080ea805f197481d402d8e164b5200ac311061a056413a83cc802700b400a8017002610f452189e2805b005c0098015005e26644c08f2d00423cbc38282ad087a278c4cb813906c6208c4f88be3005a455c7778d4513b6370c4f28041008500be4c08f2d00423cbc38282ad0026005c00a843d13c6265c09c8363104627a45d28c7313e22f8c4f5802d22ae3bbc6a2884306de0b644f2866d13b61a7c69a8d6f007e0fc4020888506a205140178c5113ce151455a403f8a8200b48ab87ad13023cb4436859d0c7e453c020803e8cdb31e47b889e713461a5c89c443d805a359c8ab436f86ba07fc653433f8ff60b6c16e88931b9223043da86ee8087101c7db83508067175c7fd402d80423cbc4c08f2d0e0a0ab47778017002a004c02b8ab50066208c4f5802d0a9615148a7859f13cd00ce0108f2f13023cb47778017002a3514009836e805b26047968017002a004c0108f2f0e0a0ab47778d45005a27c41b78822805b005c00a801313023cb400f89a30d2e015c55a833f1e6220ec4ae802d027233cc43280211e5e256c0198eef19822f8c02186c9133e2f1c33686970e0a0d740ff8c0d05c60b8414a8cc30a26112c4e787b68087005c00a801313023cb400f89a30d2e015c55a833f1e6220ec4ae802d027233cc0108f2f1b5627f46408705055a25e44ad8033038a072421e89e713ba005c009801505be2664016813905aa015c02183cf222127767778017002a004c336ccfb13c910f641d860d1d6a4bb42bd846b0d7a19b442a433f995633cc00b80150026) (ReplayFast.packedGroup 6 0x15f25d4c02517511e161408784817f015c05f4847908e46323e9c6fb0fa5043e1ad810e97371fec80544a58d3e1292486c83f121921fe0cb887e93331c144cc477d8d3e3c223b4c6fb0ed1156e2af927a8ab31bec7d3400f80ae003a296c555254d10961798dd885ef156478f414d8ab20bda070c2f5029902160708084827f04fc042414382860212081c103010905260a48084818f031c04240bd817a021217bc55b010902e605c8084829b0bdc04240a5814a021200dc01b0299006600c814c820f006408341098032042210dc65d05d6206410d842506960414756887c884b10945e0421b811e31ac175821b19f508ee579860d15dd03a629984950959007e00f877d1a862dfc3ba919f1f062e6c65b401f8efa1dd45bd8d4316fe1c040748b63158e2a3c5288ee90eaa2d5c2a58ae50b8e467c78081a7164e0d7c6b68b49104627ac4f889e9190232ac4eb8053121600c431f823b199a053c57e8f490e322dec380852d0a661f5c5cd801f057221ec7dd8f4107762e1c5894d6d81ee0d7c3ba877d0b8e03a45b1854b16f61c047748fa30c7e35b27d1c633034e175c346423b8f421eac43e83f104753d26347860900ba05bc8be81009e03467c768cfd1188d356632280fb1f55350e769851892b72d7c5b1888316c91dfe5a4883b167d05a60b4815f0be51b460658eb48a33350c3be80e912b61b443ba85190e2a3d242ee8c691056195c8bc877f2142220c5878ae116462d145e58b5e8eff283c5b18b27169247ac5728b57127e03dc2e28643215d14662ee87150a320fc44ad86d10efa1dd478088110efe3e8c41a917924d2220c850886b161e2b845918d251ab12f2e30690368eff2014774877f0d52446c5fa83b31da204fc8a245198e2a176c2418bcb0aaa012c28c4981901e34e443b887b0f86105c4c050d3820a018285ac6090b291e4e7e884250f253f2e2ee87151c0d3d364078bbb10f230963e290968da31dfc89a83791e9a1e047748775184a1c5c36890b506513d364028ee90efe1dd41bc907d100a277c86991351cd7111c88b8440950b206454240e98efa015c3ba80e9233d35a636780dd064515966b48e6b167103a63c0891f01d200642b28fcb00bd03a677480e900be038c74140e981d2155c02f40e980be3a0c3c0891f1e9a03a217dcabd22aa301217cc2f905f5452e2e88bae8b63452c2d88b0ea2970b6416b8b351646441e20383d5071e05ac42d45b18b62452c59182d514fa0f948834b9d87ca1b8c42d816f0bd20a1c5ce8c6ea2970b5416f82d7166a2c3c1ea8bc9220f1b8c42d914b064116c65bc82d5233e015c8b9917516460b7c16b9343161e2e641e78441076206942d8910701723c428bad19f22e60b5440b834910f20acc62342a5902e0d241528c46a2e7104c2068b2305be2cd20b5c507088210fc0b5828300dd430638590c0a2e31b8c283885aa2cb1c1457c514588ee021288bc2a7228943860768a74a1b32dec41d90e100ae2d7a5e1c2d70d2e0d5437f8eda8f0b1e148934bb782662eda5d4c5ed0bd6054c2268ba887bb43641ee8bc31abe216286cc85d0c762ef2783c54b0d32390616b81d11e0d303e3908b7d2162303c57f4e37a5ae187472049f780be04e470645fd9c6e015c7a791ff027304e402f885d222e17f44fb4e379c6e39f673e90d916e9458e4078eae9c6f25cc6a383df871e393420685071c6d02fe179841d185a21e4294916d0f963dac1578d9b07720f7c05f814c9a8f351c5bb884516c9455e5748be71619044e0898ae6a23f19bc3df8d7aa1b321145b148a18f861f1400945618ac2157c4088a6d196e174c32e911f114243628a7d29315bd451e5a28aef16862f9c58c5113897e444a757c5d91d5e20ba89fc2d911e542f6579864315fd3b0676092d29ccb0d2c1a490bd1cc90f9e34183e6a273216c899c859223b18d464b51118ba632d20d9c1f9036544165ad8545168143f6579854515dd0a0638d8280a1f72c6c2a58b1ca1f32d642a58b649f473e8c5a550ef8f7a1fb2876cec312e6257242fc08d01161f3a1e6caed05b22ba2140c28119da0f3442f885c819303240425039a2ca425c43d43cd85021e3c3bb83cd18dd3c5678a8b0aa02321e40ce88769f77105c2214e3396760b6458a4973a2622ccc4248b5c894f129c5a5490d87ee4892140c8590c6a216442d817100de0a04719450f9f762d6a1e6c70f0f0e143c1e68801105a10d442d43cd8f0e1c3c1e6450f8f0e1c3c3f8850f100220ac34088588a1f1e1c38787f119522432020c2ed07b640e41db80b902c2010203ec50f049a246c4b9807d0c922f126bcc7111af1397628382871aae0cd43ce4c1185d6104c40b83491822425c43e87bf1d5a083c0d281b5088a46ec5c887e30c5e1a3a608c817082633ec17582c924f2404479f843f0cba19fc33e81690cf2496460883351cba34222b6c56d188d437e1418cae930f0b244c350cf95ee1d6c57a4ffb8a0e01747fd43e787ce32ba85ec019041d40665748365159d0f9e1f390bca0230b248b94c47902e2fac5368c469c5f0bbc867494b8736252c2f74d2387ca218a4ffc3ed20211e161f28e2f183e2ef43c289fe988f1984009430b90221c5462342f181ee0d6c6b28d231d89052e2e98e06807f0bbc1788084801b00fc3be9019061600340b8814a81bb037404250978cc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x418c2eb91a7182326ac2c349118a7e3372426c53f24b1166e66e853f19ba0b4469740a1909620e461a88811be233743aa80a1219e0b442cd8415082e1c3666580128b370b4444c9321034a14f492c923f002502864258839186a22046f88cdd042e028473d826f86d63042050c84b107230d410b9103014222046f8884d1d8633743aa891104de0b7c897840d196e1c342cd8be313e2208c2e391a68b37303429f87a124b2463a137c1ff16ce085c881884b0142015c6f28ec304de1c342a5895d127226dc4f5833b0de6166c411426f83fe33544ae826f136e0fc460687a113c1335632e80570a8233548824911909620e461a8217220602844408df100ae37944268ec303fe24447f0895d0a8215142a585870e1a197466ac59f0b9603b46d7833b0912335449e4fe183fe085c881884b01423b0c49c89b713d60cec5ea8c0d1986208c1f887a10b3627843864911909620e461a8217220602844408df1109e0b5416f912f079e10341d88cb715821c34488858700ce032c1934911909620e461a88811be20b7c897840d196e1c3410b82d5079e0ec45608c9b0eb62aec54180a100ae244419391a71f5a171c0458d19231e1e840a7483990a23b0c66e884b235a3f142ec88391cf63f1c86780a11fc237c48d88d7b0a6146c637f82d703a20c34498892b17c62e94606886917a946b666e91a70e3646b44628530a35b161c425805f1bca1514428884d1d8633748d582331cf546ae16b8cbf170d454e6fb909710ed44be599875b1661045e3068116a1d70a9c0094c238fd6397c3e7483996ce20e466e884b1d86469c875858700be3794882860d225e14c406c8c23012623a44bf8eb50b0217042328fc70a7e012c803512f9af63372875ccdd0bb23f1c02587551be61c6c29f838902e6149c3f44fe1a25e3372611c23319b92eb616790e497230b845d64891a26a10ac91c470d96a21d6c5a7458796861d6c5a041bb881e104400940b785d64b2a050d1ab1cf606ec8d390cf06c214c41b38c3506a6478c3aa80a1016e1c32298d0eb16150286207841100260e1440982eb014106ee8d58e7b06a6478c3aa8afd15ca0d841b38b13186a0bac4098cb51fc2454c20880a1816e02844488e0323762e4421585310b0e16248e685088143204c17581ed014206ec61181090b5a203205bc81305d601b48dd81df144e3f1405b4fe195ca2bf48f1836116260d4c7f091ab1cf62bf45728367186a0d8458983530e1946ae8d58afd06b62b928d5d0cf06b6469a386c8131f8a1c340508b90a34f2b7c3ad8adca34b44d4220843f034e4646167806ea31f425c43e5179a2f2064c00c5179a546064c00d4ebd90023af27ddc1a51f75407682d857b1e3640728bbc373106945d67b890d0a2e7066408451459cda02126c8cd9113653f665ea87fb181916de7ec85b70e2a17747c88e0722893f6659a8ad51fb2017c5978b2b05022ce430685b70e2a17746f9902b1c0e2cb44098b3b162e40dc7898b02a28b2ce44418b3aa24f1c547b050818e1e20aa7ecc4df0b6d2e867c392430d9e28c635580848b6f16dc2ec8fd914622e8459c4fd98b6e2cc47ec9081224e2c5c2ec8fc715da4514581915f8e36412a8a2c35503fe17649208a75127240ac4018bc2a24f3f142db50819be63f668ea8b390b6e3e9e7578cc78c6217644018e8697f733d41bc91268b6f16dc7378b168b6f017c5fd8b3b1d422cbc56a8b3b16562cc466391d51672290c5998fa7160616dc7698aec9f4f290c1bc91272061331e195854516621a5c1408b390c1a35ec5819087198e23a42e0892b1f8e48747db4d7b86f20192663cb03210e03644748c5d92fe15f25fdca31167217745d0c80f19ea0e1483f8ce5257928c652187ca936b1fec374833a91a7072c7a08fd88f97015c5978b331e92327c59886991f4e2cd43ab87cb005e2cb437d854b11a62cdc76985dd15da33441c28b031c822c5a469cfa7166a327c59887cb0df600bc59684150116023c5998757174228c458b88171de23ab456a85c7136a19e442e843711a642024daccc718ba2bb45818e27136928c65d0863f0f9600bc59680571f4e2cd464f8ad5165e152c59886fb16661e8c34c85c7146212346db4ba1993e2cc43e5802f165a015c597854b1f4e2cd437d8beb162e2b54920835f0b8e28c44118d6b14391f2e64f8fa7166a311c84b8b170f962e8459b9145165a32dc5fd8d7aa28b3e9c59a850b193e015c8a24bfb8a16023458b805717f621c45dd8b2d228b2b54518c5c7165e152c59886fb16661e8c5188aa706be208c4f589f113d243b45f1805305c62ecc8538a170c8a2e5a5ddc5d10b6a43c42de4ba1901e2e845dd8ad51d5e31dc28e83f11656451459685d30ac228ca8a2cf3520622c0a7d3c2811f4e2cda3e5d0971f1e2eec43e8b371f4e1f2a88bc71f058d3d2688b8a4312e73d244b951179672159402b8a80a15f221459d412d8fee036c096500b882614d61b8843e80430b4429f871f19e21fc43bb87870f1e33b4637907b034e14a429a8443056a00827d3cad500ae2cbc6568b2b0a8a327c598856d162e05dc5818359210e172406c8a431d8625cc5234fa38c1221627a4c05723fd3d063fa87f90ffa3b8278fd0e50b193c262e690d0914b0b7c449888f118245fc4524dd98c5e439433c915e9adb053440648e191c2) (q (ReplayFast.packedGroup 6 0x1cbc2db856505be209c02f8b4b094e2d94695860d11d2280442a89a90776028c5e3482795ce369449c8cf312ba1afc87c846525ad1cbe2ee8cf5100a37846f583cf158204f46fc8e0901ce3eb4009861d1a9506560ca801885fb031438d82c10bba290c1c28b2916fa1c245b78aff17060bf465e40c58bba412c8bb8b1515ce012c5948aff0e5e0e045328cbd0e36209c1c48e77169612240628b6e997b2e0c17f8e77235129961408ca505811cbe3978b830502290c160472f8b6e2ca457f8cbd1cee2dbc39782fd0eaa2df47ba871b104e29948474cbd96520d540ff82ff1c6616dc6d28939195639dc5308b6e97731d343a8852309b9106e5dc805e88330ec420d84190025303e2ee8e9b13731774415881121211e5602f90e285832df45bb82c1140226b43ca8b1506f62bfc73b88c716dd1e5681882c1140226e45bb8b7d10262ca47eb837b15fd0b065bb8b7d19a217f41608b4b0bb2303c5b78699197a2e0c3ca8dd51c0e204c4088b290df63b4c57f8c0d209626dc9a38cf321f22f4c8cb8e7b838a37842db4e079baa0b0469e8b4a9bab303c65e8b8316ee2dbc5be82c11696176458a8fc516522b9c1ab8dd5105e0df457f912d235137566078cbd0f2a0b045a585d9162a24ec9a38fc50bfa204487c87211ba932f61608fa71695303e16084df1695107e07a80f117290b061608e071706159c2538b7716fa17f46078c9f16de1d5c20f4c0f8df2327c3908b7716de1a645be87570bfa2bfc7378b291c8217745fd8b1485832ddc5be85fd0eb232f442a82c10e131c542ee8e7720962c52160c56700be129c5bb8b7d0eb217f45b782c1083f1a6476985dd15fe412c41a8709162a0dcc7208b288583159c02f84a70bfa1c84160837306f23752160c3bb0ace017c253872115fe17745be8b77109617f48198ae700963a64160843f083e32d409e83211652039c5608be705be37e42db441f8bfa2c546ea83c1080e16da160c5dd20661c8457f8b7d16ee32f42b384a70df22dbc5b2884b15962a4c66885fd08660b0420f8811070e2c546ea8c0f03a20d841a48cf303ea1f4a20fc84b03e6171473d8465095e122480289b719e6320420f42c1834e069429c853300de0b040094e99888e110485982a700da01a431e868d0d2629940ce85330ce532f62b3860d1979381e02b89f7170537367a891bd131936965ac9335165129e66798c8114f21b0a6a8c54b06ae0b5c715441f9d6a033c06b841e9a7b176467a4cd188aa33440638b7c99a311543d180c716ed31065bd87a316e91b363668b7c97d30f045c34bdf97be070430086050a42004a5efc14717bd1e9641f87a51b812f96405858c973f1c1411f8d5094631ab451849d1a12e41cc009498197ca2f522adc9451812156a3d5c16d07691e4630e805e818f3f2c06344fd8f5627421efc06f21ca1a2427e858c858b0f046e6419980360be20a5c9ad11d6467416b8b20818f177483f880f19ea2e7c0cc90970f8a3b0c2fe82b30f8221d40a587a119a2015c703882f070a1be41a980c710960f7c8b18fbd0b6e2fa4466895d11d2451c6608be3127224ac3599221200e3bcc4cb82c50ac31d5489c42c5919a2f644798fdb0d823acc0e884c715e62b3c09a80f11175031e0a58b9f0332425c2ee8385101e20bc1a98e070df241fc67a87c50bfa0abc15482b30f8221d433187a119a2015c43291e30f2a031c5f48da50ac22c1a063c04b1d86031c40582d505f23d64162806b034e4aca162c01b128a0b141da853908e60eec21b8693095e164430484891bba23344748be313f6215467040c787620ee41e9801b0032031c69e456196362abc53b8b5116a62d5c578912d0f2106665cf85dd101e2604417902b10f648f42998f72831f0ad474c414b8bba19740a584950ac236ba0a5c14b0ac231020a5c14b0bba2e7c0c78199005e004a0ccd16d03323d320c7c65d0f821efc3ef80130d22063c65b4fbd80ae283c8b18b570a962d8a0e1c807038605327bcc54b1c552e7e4078b9f1ea740448b08f789b4b17f46d285dd1c0e1c6c407882f06a61be42db8cd100ae401c7a991e31d86152c47488eb119a3f6c4d48907138a2f8c01486c10d6607448f38acf15d62be457b83c11c561e8c5d9877d21320fd47de500796122c04587854b22ad3d4e7a98af29de345848088ef100253d4e5b18b5f225a2d72668c80f1ea621e43d08f531e9a33442ee880f1c0e20bc1c286f906a60df456e8093163e2bd465b8b4f1d8603dc564c1ff159230327f0c1a500253d4e20a9097082e004c2ee880f105e14cc91e4f0b84a62b441ad8b009d13349442a4e7b8eb645bc6438e709c732b6c06c8b3e9b4b17743908e069223028458f8b210bb23f1c0258aeb0dfe244459487ad0a7e0e24803848908ca377a488c5d91f8e2bac89489111b4a16dc8438b0106a642da6f8cf0b0f9d37962a5864501ea1692697c4931ea534b632d8cce99bb206432f8e8899ab149c3e7429f8de60a7c3764c11a12e30b2488c80f1c7220e684b90288b0f0b442c3459ba1ca40322c3c53f1a5914c67d790e48143212c41c8c35110237c466e89110592425c167859b2206028429880571bca213c29f91a718221a2487290570b0d304683185d7182124464258839186a166c88180a10a6222046f8884f19ba1d54665884d212e004c0d289110d22) (ReplayFast.packedGroup 6 0x16143c88803038e2d548248fc3061e20a46ee41c78152015c16c893b038e2d8249dc791100616146f7805710ca32ac1e082d9104e377487d8359061e20a60658829212e496433b867b0b1d20a643e8f8f199614dc167843321ca1a3a413c2d91f851e467a988788e1f015c2b8c57116c1161640b8ef0875f015c0548263128e32ac4fe883d07820b641c08585075e02845ae8a83148a2d9c3c888551836184430981d3116a143c87643af80ae21944a68947195620f41e082d90f720ebc25c87e110f232dc947918f0e1e200c31f866124b20d4c4f786770cf60c3c2c68ddd1c7225742f586970c1a2d023f0c3f1082a46d484b824320d621da387c7b9251e463c51789868b0b02a465583c105fe16140e28dd70e1e1e465b9836515bd16162c28417082a004c29b87bf0e2f1c443f4458590961c5c93c928f10fa1efc4ed87910b0a1dc436c4585834a407c02b87e10fbe3eec34786910b0a40823c8c6dd0ee3200443d4717909a425a387c6a90f721d3452987132115179e0548a4d1516098c4a391b5179a09240978bb68ae3071c5aa429b928e36cc396829a8a1f178c76e81a91a150ebe3a7874b048620046c2839485373ae41cc40a9818e02a20e3c54b1f8502a60e380a90bb23c7405141c78a1e071c05489fd107a0f0414d80c716de028c5b28b4b0c1a21543b28b7d0e3a0ebc41a429b8536143e0e380a900ae2dbc3c88cf300be1a5c2ab85d90b1a4bbc49d41c7838e143c2ec805e8a1f071c14dc0a9018e32045b285d90ba62d2c306810a838f071c0548297018e028a14bc37d186d071e054880f01461c5c49d40a98ae2137c0e38571015217646558297105e0df4441882916d10a5e2b885d919560f0416c81c7061e032c7cc8fc5015221944a389fd107a212c40088030b1e16448a0860907ee21548da87550142090c41341c78ae23f140548865109645041ab9148815315c42ec8263128e32ac41e83c105b20bfc7e28fc70d6e306c18781c501963e643b88a61038e2d6c76a8a7f152236a41fb80a92369071e2ec870f210220044018eef180d02a66558fc50bb23f1c35b830f0152054c0e380cb038a313c4fe81cd1126184448b88550eaa1d847d4829705360cdc6838a0b10da179c4ae86951d9217647cc8df30a1d1dc665583c105b21adc1878c1b189e098c4a389fd107a2bac5678a6315e636a41fb80cd1daa46d413581a91d722ec430888f910aa1db40eb46b785fe3c2c5758357159d15c602f8cab07820b642b886b7167e2d6c56d8be919de2c747118af28d6f15c465582d90d6e2d044ec870f1e562c646348ad7141e0d5c11f8c1b1686071486346b790ca32ac640860d0a8a220c6b786950d6e2b845f48ff116463c6485046b78782151430686b719561dc41198b1e8ee32e1c56e46b793fa0f0441e88550eaa32ac640870f0dae1b6423281c50af6375c2e08353106915c641e83c105b2220c34b895d141e1adc59f8b5f0ae243f42e98fc68ae332ac67981d10dfe15c418946b7941e32ac1e082ff0a8a2d142e98fc720862bbc6eb836115ad098e1318aab0d6e2b0c65589cb0ee2306c5108a9b03a2137c55b4a218bb63f1a4e5c6b71586208655f8883018e2b2a3b8cfc515460d5c54b46b799560f0416c877101961adc187477180a201340398075009e01c43b88fb504c62aac4fe883d07820b64410875510aa22043048e8b1f022abc2a58ea4904332ac028804d00e601d402780710ee23ed48c18a9b110e161c55f477184c62aac65589fd107a0f0416c86b718360c3c0e286b981960b0235bc365152d098e4fe883d07820b6474d885504c62b0c44088871d1615144ae86b7156e1dc455b8711157d1ade65586b710421ae23b8c263158620f416c89fd1d362204745854512ba1a541e088550eaa32ac36c86d7038a11946eb88211d31098e1318ab30a8a27f474d83c1107a2154028804d009e0b640638acb11062afc11f895d0d2e2adc3b8870f1e56272c6348aa3144240dc5574e9b8ace18345598e9b00be2b0a74dc60d11023a2a74ccc810af622042a28e8a8583120c2eb85910b2a201c30482c10db939de27884ef10a91276125849c9cb301b4034863c9c5f0bac8464e0788ea37ae4a285909a7734ec53a4dd59cd202126d2c70515fd335e0518aff06c62e02473c2eb2371226e247850d0a2217aa34ec69d05ca23a20acc89b116a239c449844d1efd05560aa8159024d2f2e00e86b1177129962878add163e3c8c5a7478583e6190c4418b6285e3129c05183790bba0e1c1c28cf500be1e14507872f0f2a08640f985b705e2190c5348b6285e3450416f80a307ee07cc17888831fe50bc657085c505e1129e789805f094d14665708b4516be2c8c5e58b52894f129c2fe8f910e2a028c4ad8c610616283c28c888321422b845a28da51645146657e8b7b16262dd466b8b26894f1c54253805f0a3229926d2cbcb161d129e354871506f21b3c28c86d90dae07a424084771c5e44d4253806e94cb1aa436c8a650dad34ae5ae860d168532f629c8481096d32d672c8b3c94cb294c24084771771209e841875085e32be45708b2305e22d4a384c2f91019129e06e813c85fb2f0c4db42c18eaa2152062c1a51a01028e57f870916de1bfc34b85dd018a1c6c5be82c105fa2c5465a8b2903fe0fac5c1876519ea0de41c3880516b2))) (q (q (ReplayFast.packedGroup 6 0x4a019c18f0152212c8cf8185015220f41e082d9110200cc57189fd038a07445b58cab19de2d1c1b086b9061d00ce054888115c600cc42582ff07022bec0e38b2506ae06a20e3c3710ed506a644080a915c632ac1e082d9061e03647e7898b151606140138263128e27f441e8b251b520fdc8da81a904d6071c42a8273116a186447e88930bc6075c34d895c84e727f41e0883d05b202a44408cab15c60c3c06c8b47038e215430480cb0c222d842ab90e6838f2bec041c7550b0d00ce05489fd107a0f0428580331102020c42a81c7014e2d820e3c0a9151606140138263128e20f41e082d90c2618440e383971a1609ac75f41c78c22184c0548a8b030a098c41e82d90bc604d40e38afb0e262dac0e9888a838f2a2c0138ed50399020e29b8033110202a4545850b011a213c0538b61038e04bc041876d0e222daa0e3c185004e098c4a68947107a0f0416c83971a1621ac1fd83f903522ab42f64083830a09cc3aa80a91516009c0d682631d7e179c5b989cd0f7a07443f682d115f500ce4408537030a07140548cab13fa20f41e0884b05b20bfc1c08ae300662d1c06c8cef17d20c3c57d8b2506a60b4411c87f10eaa276c42a8343194e452c041403381522b8c29b8185038a098c4a38cab13fa20f41e082d90702071c5928da907ee0d5c09491b5035209ac019839916d6298457d82d118421fc43f787550f7621545b986090c062292019c5251cc20b440258032838f14dc0e282ff068a2bec0e88b6b07321954294865b16c21fa45aa854b038d0e6629b849b1cbe1b7c167848521ca41ec03743458a6e212c16883710fe2398411c87ef13b60d143dd8d2d25b215c45b94185831e02a465583c110960b6417f83811bae0c4c1a983990c820614571835701b20d845928b4715f60b44389876b1cbe398429b849b8f160cd4872907a830b063c05483c11956375c320849b0152063c1e08cab1bae19045b5870f030a2bea387c18f01520b6441e83c11956375c18980cb07321904425802506a6098c4a389fd19e60bfc1c082d115c6036406a8b470e1e1dac29b8e5f0fde1d544ed87bb0d2e215436283f116e6257473b91b5179a091c2f186188ed70b440dd89db0b0d1c3e67986f9014e2d8434b895d0d8615042a5846516aa172c2c8464186ca220457344bb8a6e397c3f78e6120dd0e660c780a922b506b60c780a910961f448cf418f8152063c14d89fd107a0f0416c81ad07321c3c5b98ed109372c941ab8ae287332de402b865d049e2dcc3ac88550c12329c2e585551b5e372c24d858c849f19741cc41ad8152063c14d8b7900ae32ac4fe883d07820b6418780cb035a197412788550eb22dcc1cccccd1395093e3048f81194d06b616c80a90536015c2b8829b01522dcc7688cab1836015c054829b16c22d542a5883d05b225740d68b25031e2de45268a8b04c625344a389fd07823b541cc885504e61dac1278eb9072e27742f64399853602a402b8b6116aa152c41e82d912ba1a5c5b58cab07820c3c0658c1b038a27f41608ca68537063c02b8263129a251c65589fd107a0f0416c829b0ee2313c60d8827212e238c5f589cb144220044438a8716be2c8c5a98ed50a9625740d6869716d20e643e1887d07e21f848da8bcd0eaa09ac4e78eb887332d7c2a58a87038a20f400981a5148a21543aa82730dba093c4f7875104860e541cc917f1d72190425d85ea948b1824306868d0bae2d12510c79114da1f0c00949cb902a3e0c536801291c7063c14d88e2904f063c14d884b2682063c14d87711fa23334017863f19560f0416c830f0196306c0e2818f00ae27f441e8827110e2d7c5918b531e6247242a584a30d2e0b045b44827910e2b823b8c359110e2dc47688b228537063c443829b0a1f0d94570429b80ae063c1e089fd110e2d7c5248263128e32ac41e82d918360c3c14d88550c22184c28788b504d60e642f18fc28a1f063c02b8b5f14922a1c16c8db3128e20f4287895d0d4e224c0668ae08537063c1e0888714922a1c02b8b5f05b2098c41e8761053625742a0854b0a8a2d4c5a2867b8cba20542e58c771b5d0a6e41e86a70ec60a6a0c7c7710cf627f41e0883d031e1d5442a860910ca212c16c82ff0702209c84b84150592276c1a989ca93b710fc8c48f3693971504655830f0196418c2c748278ee227f41e0883d031e1d5442a860920191f7e93c87de8ee319ec4fe83c1107a063c3aa88550c1221946ee865d24f21dc43efc7bf1fc241e23b8c8650cf637bc6ee467b907a0b640c7895d13fa0f043aa885500ae19ec34f86971a561dd45a0860d16b519ee41e82d9031e25744fe83c10eaa2154304900d212e19ec3b885d70d251dc651781a7066a3b0a33dd097082a14043f2867b0cfe19ac0378e430b1e0ebe885814c838f15c45b9895d0eea1a5c5b5418f80ae02a416c83af038e1dc42b88fc300ae2d843df8545168e167c0c78cb68ee3071c3df87c10026105c3ef8cb70ee11f7e41383ae8ee3071c1d787bf0f82004c0d290970ee2015c4328cab13fa20f41e082d90ada43ec1ac8fc91bba15043928359061e032c83186910b1e1f7c30486d90142215249dca8b149a2e52452c9c3128e20f45458a4d16c22c946d98133026a3ae445287610ef920a60548cab16c22bcc8c18b5a838f0ebc43280a919560f0416c82ff1bde) (ReplayFast.packedGroup 6 0x161c010878d192d075e4008095103a165c40d8aa710ca3a2c424854b00ae025455182df00822a6c3088abf05a21c7c24384a3183a18fc7c7927910fa004c2c38fbb034a1f7c28381d7204118460388073009e01d40268051012a2a8c55382df0c82221c35c8ac71f6a290c68c90ed13d5128e4328e8b1092152c04a8aa300822a6c03a807300e20144026804f19e21ee454b91210d3e128a243c0951546010454d807500e601c4028804d009e1acc7f18a9f1f6a3a9c89e413f890e103409f8aca890f121c55f8887012e2b1a243c13f159620140208a9b19e2161c4378ffb0fbd106e38c90f6827f22044428ac7207a2afa08ec13f00dd025e40283d51c9a3fec42e40958c22106c08e8a9f0c82010454d8095012e2a5c243882313e633a409380cb01b22aac7b884830bae1642243c0411536106c38c83710e02121c55f8ac705a223742c387711e6d18463878611158e405434d477188261a6a308cc9f0835121e20d804115361c0455f87870b0d106e08e8a9f0c8201d4039807100a201340278fb5090e0bcc55386110dfa208c4f589e900662b1c52191210d32396c0578aaf202a106a057c54b0a862acc0578aaa8c23047440580e10b822a5c2e48aab08ea16ee5448e06890f010454d8371090e16ec308870f955e18662e38a968c23010454d881906960d245548a97020a082c78685c91dae2aaa2ddc48700822a6c20981bb1596221455f853711022b1c2dd852919e116ee2e086890e1e2a5a243c04f00a201c40398075009a3ed43208d19090e106e56589f319d2186408e8a9f0c82106c04a8097152e049c06c8cad1555121e0208a9b1b8a311a1b6c4951a1216d40ed855e823b1f84175804115360db42dd8ab703ce047468488011922082c24345bb952e1dc4175804115360db43208095012e34644f98ce9024e032c19186110b762afa3f0ca970ee20bac0208a9b06da190404a807500e601c40288097009a013c2eb87e11f6a346437e869713d627cc6798ce9024e032c19281c503b61b0c0a68d7e8fc30db438c8ba08ee3010454d85c1152e17242e38aab155e0fa4374ccdd103234b400981bb1fb91ace1f28cfd00f519063208aa306be2a5a34dc881159519061a98a9706ca2a7c2dd8abf05d6010454d841b1596104c30882a5201516ee0208a9b0ada16ec32045e78e2623722ddc2d106620f940f188b1195e069c6768d22890f311c565888511022afc0bb8ac6823b1c647c340ff81c211d45f2404181fe2b0c0208367152d010602080ff1586121c08e86188a5b0bcc8874487808203fc561841b910a2afa08ec11d02ee2a7a198c2eb07ca46e208ec0ff15861c1410b8099012a0bfc08e89eb13e227a44f98cc100a633a411486b301fe2b0c02092bf207a2acc553833108362abc54b869b019603646d08aaa8837152c49686e91add0cc607f8ac3152e171c2e48aaf1ece2aaa08ec0ff15860bfc020807100e6013c03a804d00a21c1410b88230b823144521903d1566448455382d913322a8c08e8c9f0d65047602080ff15861c1404a80971212241c487823f182e33a42a0854b0a8a34d45578aab091220646d085bb01962a5c076811c8083010455f8acb01fe2b0c382841b153e0d8c198841b153e03fc5618041157e2b2c38289f119821f842b68aa2883703fc5618041157e2b2c3828217013202541378aa306ba07fc1148cc113e20cc64118a971586171c2e48aaf155614fc2cf865d0a5a30bc93c818d090d094e40b82eb1a1d010607f8ac30bce013c028807100e601d40268acb04a6015c74586e307ca290c65786350c62216c890828704fa46ec555884500822a8c2a29197154d094e56580ff15861c1410b8a9f06c61ae419886b31576330463c824f13e22aac9a58aae81ff094c5638f910bba106c557881101fe33d454f40ff8bba094c5638f9108362abc408882f06a6013c028807100e601d40268fb505022afc38181d1148603fa20dc0c71596094c563841b156621040388073009e01d402680511f6a1a5c1408abf0e06152c1c28a43154644845fd87571c822a7a129c8211af62a7c3b882528fc3026404a835520bd094e04a80970e3637cc6308a9704a62abc55180f703fe34ea3b8ca9f00e201cc0278075009a01442e0838515460d540ff8df319ca2a5c55788030b8a03dc5558a7509be24e45e18fb48ed711d42c6470f8b9218c455540ff809e01d40288073009a01c4890809901363c0c48480ff19e627545e98ac705022afc66887570fad07ae7cd81ea8d73221c64f8ac6866301d4039807100a201340278fb51f120cc4463469b812a025c1b381268d0b1c2c41146679cae45e2320cacb0c332204563461187ca179e4438ac68bc72e0c9098ce08563164c23282b08ae31bf45b7449b8d52199a242c03f01110e667af81f91986144c247437b834a1a14877434584b20eda1a1c37717ed098e165806e831f175c4018cd8830b01bc872891881470dec05140a987ba3832019ccab07820b640c7803304c602a45c08aff23062dbc0c281c513fa20f466b830f01960bfc160924f1695098e0c7803301522e0468e818f035a00cc5be80a9170206140e28cab13fa33cc41e83c105b20c3c06585870eaa2154573860901b22d2c16085d704c62dba139c4652201098e88084650b29075e2c3805d038f175c7fb41a98cbe)) (q (ReplayFast.packedGroup 6 0x1cc5918d7b160101ce04a871b0a7e01cc24482248ee314a4339470f8c3a003a37ac3cf1c110ba600682e88d73369c27c8bca8d670d348b983488cdf205c3dc8fd10f26463a336d0e51f0119069458b368a431c7c25645198ea6148481d44a386ee128a1bac03f064100de88f803685472a640f64277854609da0d4cfd316a5029e40e88231bfe2be43428b6880ab2d5c0338b488077196c0d440399ca612641934037a4f2004a01ac03f1ad1003601d800d14ee00d402a8a7f0dfe323c5314035806a1a5c02a8a7e806b4bcc4df832f00aa00d4053803525e626fc4a0803b001a29dc419835306ea265a01ac00d14ee00ec647803b14ce4bcc4df800d14ee298c01a911114d500d601d8a5f12820cbc01c8035006e0d6c19d822705be39ea02ac03b001a0c2c53b403b95160154549803b001a29dc28c911f1f1d14660068a77102a40e221ec66f1b0500ee02a8a93001a29dc5438a5f196e1c040068a77006e00ec1f884131f1e10345358f8314de0d7c54182df21e9048e29f87111ffd01560068a7714be10f453183670246299c02a85c914e622144408a87151e18c47fa8d2280ab1c1401c80350076208c4f88cc117c608a402a8cdf19861bd415c8a87150629fc3d0877507271c443f5412394be0d9c3828039006a00dc01d851910460e4c4f889f303a22f8c6748a7f00aa337c9798123150e2a0c34a80d90eea461c539451994be0d9c0068a770b82172453983e9110a22045438a8f1ece40f453f8a6f05b219b221ec88511022a1c0108a8e84df0ddc251809d8e26079c89a87891ca9015601c803b0e024b22006c00d00aa031c549400d813a09bc53d854b006e00ec54587010dfa2a1c53f800d0f1610f47be85ab0b8618fc2cd8a72887b027454586fd14fe1c04543826f14f60154549870514c600343ba8a830d3e1e242a5898d047e0b5421e8a6705ae29ac40b8640887b079c1bb907c801b10f4547809d0dfa29fc3828a6304de29ec006851914e63d8479384831ee21a5440081e703ca299c320854b1efa17045448f2e8c8309bc53d843d151e20ec02a8a930a9600e401d898d132225740198be305ae29bc37b8a6b0f4222a228cc5970b863e94306898d1902357423286df03ce299c7f88a5e887b027437e8a7f0e0a298c3808a8700aa2a4c0068597007200ec3c388591fc61a54400809b14e6170c7d2899117c61bdc3d088771d9e21e43f590110a3643aa04dcf2703ca357a02ac09d04de29ec2a58039006e00ec32185ab13222f8c66f8a8300aa2a2c38086fd150e29fc440809b151d015601d803904de29ec2a580370c8616ac4c88be319be2a0c00685190dee1a5c02a843d14fd146601d803904de29ec2a580370c8616ac4c88be319be2a0c04e800d0f421e9c543851914fe1bfc7698a628a331aa46a1909f0fd214dc4f7874a80ab00ec01c826f14f6152c01b86430b5626445f18cdf150626544a0800d0ff61a5c53f8d4311062a1c7958a5f14d60cec1a9835706b620b4533805514c502761378a7b0a96003401c80370076027454586410b5626445f18cc30de61bd453f869f0f422a0c6a180c715261e9c8118a86813b09bc53d854b001a165c04e8a730b863e94823898d0d3e1a5c6408a8314fe146421ec43d151d14662e188870c1a2a1c3598d5c813b09bc53d854b007200dc01d85191526190c44088850b562a3c54389910c6202745f18cdf1505146628c8a8f0d7232b454346b98a322a3c3188a3b04de29ec2a5803b18f21b8c1ea8a8314ce29bc4b9918c8a3309bc53d854b110e2a1c1638a6314be171c1b385188d671194649426f84de2a2c02b8a930d662a3c4428c51150d1ace1378a8b00ae2204549426f80ae2a4c00686b3150e27dc13746b38b2e1a6e02f861d0bb214fc6a5817284df220c547400d801a2a2c137871b150d190632180c7014509be01d80390df2190453f8cc3137a23d40068a8b006e031c5498883151e27dc1374641801a1c54545426f94f6152c32185aa814f298c7c5836114bd0036137800d14ce20740538a7b0a961be401c8037007636d428c869706c629fc38c8a62801b0034137c5c714bd003640e80a714f6152c37c8039006e00ec6da85190d3e1a5c5418a7f001a2a3c4438881150e2a4c389826f14c60d745354519904635ac7be448785c2385209fd157161d045e7a48a8110922d8a057c26104b2050c09d84d100dd026e3548fe281332d7c1408b60812b220c28c4075974e2d5a039cb1b15a62c6458e80d90b8a190c08b40718c2a3aa2020c0f706760cf43fe81871ac9008e0178023115e0122017c02f158601047698a9a80a317342418f711511013e29b8e610d1101363178fb8805f04fc04a8aa3013201d4039807100a2013404d804f090e2b2c7458641157e221c35c8701158e3ed434b87910f4202bc0178d39055e2abc890854b108a1d5c3eb89d511d60b5416f9061154d02be56587910f4229b404a8aa3013201d4039807100a2013404d804f212e004c8148c770f862a9c890897305be1d5c3eb89d511d6150405790630b6a2aba320c4871596010454d82c78e3e14fc163909719e2161c16887bf002606947dd805d0d1d18668a98df70f7e2742308cf711e49128e38c81e7064220240ebca19007d04fe09f848715962054557861903ad121e0208a9b110222145638abf0043) (ReplayFast.packedGroup 6 0x1aca2f4c0e10206289a04dc9811fad014638c89b900a217a404d4a218f121e4c4b5888b091e03bc87a4a19810a163a4eec0031055108e62b91ba855b108c15649db83ea094a4eac0e314624cc403749bb900e44340a649b989063d6a4c7c7111e4d24ee0cd8498918b11fc7ad48b98d621d4241ac5cb16ad14362868e78810f3344043482583b60d0a409cadd0b8e2d3a408c3d90381021e0438b72827f0d341a581f5027d203e0fa80eb014a098454a46fb9a8a052430246b7882621f22d5c64111d1129e3b187610e390e262068096866738fc45a8cda84771fec4f48ba506ba053c45c89bb106505ce19985a6821f1a5c7154073978624e2007c4df094d001644588328007000c039880f014620444098005141e003c1408a43193e17f476982f102e6451c087914f15c105ce0078281000a3b4c40782f1148633442fe8c9f000601cc051881110260b5c0499087160e2c245748b0f0df6025c32181ff027f0fc43c2410f9d8623cc3ff813f11ea24d45328fb703a22bc485e8f22801f16ac039823b03fe085c35b8003101e028c408881300963c2c087800f216207cc08980f7146e3c8a087c5dd0e3614fc0328389021e05cc292843b0d2116ae11d82170d6e203c00190e31022001450780730146204c59e8cb5160a0b5c1aa898f0096471449c893f12ba23d434b85ab168212241c484a68477001411d8ed315dd08ee001823b1da62bca11dc6b7000a000c039880f014620447698ae915e22bf411d9037159d1ade407800504ad195e60b8ba51fb1095e1bc8ed300ca0bc2109c86b0e3902a6416871c800b195c05480050bb2457a002c00521ca02a42ec8fc7059e012c087c71b0a7e0e2470d85271371001605485d900e62044401858d08ca00145a78b071f8e2b6457881ff03a21bfc087899e800b200c2ec858f1e7a204c03980a90196084c2a581ad100a3f1c025800515a22ba407b835b03fe20944a0833b067a421c1f88fbe800b152c40986b700e60b5c025880f00060a04871825701ee2b3c56e81d10d2e001212bc257104b26542d584890711095e03982d7101e028c402893512820c3c19c8ec507760fc41d985b6842702a42ec800300e62044409880316b62c247e386b7151a2bcc0ff893a835b18fc8064139900643940a2806e8153195c054837d198e0de440790b10bb20d4c039881103e6044c07b807305ae203c05188030e1e07fc12b833a8153176441a80a90cae1be4663880f0146084c4078cc70006256c40881f30a96028c007807303fe085c8718697035a1e143d38ae106b604e23c2d26b0e7106b60398cc7101e07fc10b85d90146200c43483f70e7216dc4db872f178642c209cc811101e07cc00190e300e638ac80082d70b6e1cbc85840a9998e203c051870f0bb241fa007c1f30c861e145af4003901e028c408800f000602a42ec8139035a41fc387caf911062bf20d6c811001e1c3c00181390152203c03981ff0bb2028c40189e503e6044c07b835b035a23148588a7504af24e45e18212835b01cc4078811001e1c3c00181390152200c4f2811306b607cc07b818f03fe468496b8805268e20948cc87550f3e196403482890506004c12b843f1e2e42c41f885b714ea08c449c8b6d035a2da249dcbc31c3d000e408870f0005121e07b835b067900360068486805f00bc49d4159801a00bc0ac441f801a00bc20f49d1805e003480e44fd801a00bc27e49cf805e003488946e5801a00bc37249cd801a00bc5d4407d801a00bc03e4469805e003423449cb805e003455a41cd805e00340e6414f801a00bc0a7433f805e003419f4997801a00bc80d4015805e00524a3c02f22a11946006802f0ca124660178cd291ab00bc46a488d801a2232238c00d08e11dce0178772879700341e54911805e0034759461b805e186a487c02f001a3a72068c02f001a0342254c00d0951193e017800d0c9d1016017800d080923f6017800d22fd238e006802f1d712306006802f1d6122f60068edc80c700340178062812300340178090898f003401784c6863300bc0068318917300345cd48b7801a00bc74248b5805e3842457c00d1dbd2296006802f1e652276017800d1d7d119e006802f08cd002e006800a911f00344474893805e0034765488b801a224a435c00d176120f6006802f172520ce006802f118120b6017800d1179209e006802f11392086006802f116d1f8601788b88f2700bc45a4789805e2ed238ec02f1a3d1a6e0178dc88b3b00340178ce281d700bc5cb40039022003c401859d0b1a163c7ce80eb00064162075c811001e200c2ce858d0b1e371c7ce80eb050e378479e459d9022176400742578a0a01bc144828706f2386209cc81102721c7434d41399022003c96b870f100646847fc804b071101ce4098073164e27dc40780a3027216dc421881300e62c9c1408b23102243ec5218c9f16422c7c2ee8ed317f62bac5809087143d04e64098073164e16744098073164e010c580880f01460a0459187a710222c6c04b813907aa0fc458e90fb177a32744208643163e3b0c4368a0b1da6052a039c0730cae1e4c4098789164601cc2ec88031222355c319858f02ce095a3c9c8130f122c8c039881110021e4c893853f12221fa43dd81728f27204c3c4871b16451e2640782259106028a039c80f0146204c408805f1106)))) (q (q (q (ReplayFast.packedGroup 6 0x3daa2f0cc431e45175642187310e6612fc26084bd0492092c12385c511d225fc2ea87890c1e3e122eac843114a20f432490a28b8b210c173838b111e21b4324883c870f2ff447487310e660b941c2c4c1097a091c1094281911e2294436423180c606e62ee83850085052e44589168087000c2ee882f06a620ac3908715018e27dc52f80a3050233d45218cd100860fc442b85b7210e0fdc5918b2121aa2c0458f8aeb11463e54503404385021774063800310561c84417835319ea290c37c80a300862dc457c8b23161e370c0ff82d71b9d010e14085dd000620ac38a8721105e0d4c67a8a4319a21be40218af716422d9c586865703fe074411889070faa088a021c2810bba27dc0638a5f000620ac38a8721105e0d4c67a8a4319a23b0c37c8043014606e45128aeb15d22bd456782d70eae052c43690a30f0a282c50485510aa6080c1008d071386223c6fa877d1079052e00185dd10561c543908af50eae2bac57482d7144a0a044fb80c714be20bc1a98cd11d861be402180a30c86191c5788387135224ac6338eeb182611940e585c5208643f469f846b0296257451089c5136e3bcc3d28c03069e01f22e2c63120a10e1e5fe88e90bca1e920dcc5dd000620ac38a882f06a633d40dc809301362c7a0dcc2810bba27dc0638a5f000620ac38a882f06a633d45218cd11d861be402180a30eae06e458088c703a226a44d98c73182e2ff4494832f10da336c14a87a50efa190c32488270bca1784260896f113506e614085dd13ee031c52f800310561c84417835319ea290c66886f90146026c0ff90870f0a215c31f8409081648f4299801280c7018c03ac0032055018e5358b49018e018c02f80430a8a17545bd8795052e2db483f838715fa479c5898075070a2c9a03ac697000607fc46782d712ba1f4a031ca6b00be3b4c0638b8300ea010c5ab8b7b14d61e545a4829716da000c57e82f114462c4c57285c501b20d840dc85dd14de2c9c1b99033027e03b4838898d19e632046558db900c529be1b080f705ae29ba53dc143076529de504894d1416260c307857d02a617b2539c003105d29ae53589dd8bb61c6c4ee4a6b95ca0a5c5b680c7000617647e28d3d189220bc5938b130df20d4c1be82d715fa29ac5ab80f714df06e434b8ac894d7031c00185d9105e0df457e8c490df234f45898fc5164e0a5c5b6855503720bf634b82fd181901ce16b807317a90a5e38a8a6a801f000c6728297001d29ae001900e836b06d410742ef85de2ac248ac915107929a60b1917891f321ac47c4a6581a6036c1094a63905a129a522c34f1169256e4f589e91daa2e9448c48718e0a053c411482983960c3240ec4971c49199e318816d051201bc282858d029a1b8c60444b38ff60b6c16e86c300164b6a15cc8070b1d09d63d08cda84af05342c7423388fe01ba112d17b231d0266063804280cb298463e92d480870194112804304ae2c22021c0430b6e2074032809916c60f047698af310e22d6c5af80a30e5e08cc58e4225903a02645b180430b6e028c7698af310e22d6c0018d3d1f8a2c2458e83c10e5d019600187d112b640c4032827516ba010c2db8a5f1da62bcc4388b5b16120b644638a1f1366150449a82250bb2174c50742259da62bcc4388b5b03a2000c41783530622032c2598e3880cb000c533806516c6010c2db8ed315e621c4584882905b224e41128b5f15b6012c1b082b90e3614fc607908e8573010c2db80a31da62bcc7e28ec680cb0eec02185b71da62bcc4388b5b103a02641f28a4316122d740e888c7136624d46eb836115b5010e021895b0572446c5328667086a0192397c69706ab0d548d846678ef214f438d87f085731cbc5848ed315e621c45ad8667163a298c3aa82b907e208c215cca4514ca298c6ab81a70ef60ae2531c72f148a2994769887114d229ac531840904be2252535ca4514ca1ef420581a505730ae42214a6390e23b4c532872f148a29a406282b985721cbc5848ed315e6199c58e835505ae298c4388b5b03a2297c34b81ff044624246798ee112ba267c59f854108ca176478f40c58fda14dc29e80c5002529a603682cf04b22f2c8ed466780060dcc63284070cce33fa522c04314891cbe4388ed30e5d29960018a651612299e69e825694cb2d744388b5b00862d8c7698af314c64b544d48c170146000c6e18ceb163a07d41b9852c94c73b4c57988710dfe2d6a021ced315e621c45ad8003103a02640218eaf194a2c2459f8b5d03a2231c4d9893510ae101c58e8fb715b5297e05185fd21c632947504a4596c629a4051490394a6240a438c0c7000621c48158b5e90e3000c65187d1001d19161768d4c81a3290c42e885b0eaa191420684130c822c9459b8f8f082e10545b98b790f461a7c02b8b61108a32bc64f8a3b212e099c5b58b85168e15147ef823f119a14cc244898d138e2b8c73c84b90a5621c45dd8b47149a2d549488de501a119165b98b790f461a7c02b8b61108a141c3aa8a4d195e18dc64f8a3b196e099c13e866b16d62e145a38a0f16aa066433c87cb15c64a445f58b2501a219145e8419980ae0e2422c83b110fe06621f6c16f07da0c8a102c83318c608120b9c7fd0fee305c02981728d0f1a1c7354a3786b62f524dcc249048e273a4b3c9671b3926064b688328d67149487442f585ea) (ReplayFast.packedGroup 6 0xa6c04c8b6106822c246788af30fce27ac679803325aa2cbc5ae893710fa4c1c8c747e78eee2d8c54c829b01322d84342888116ca27843f38b4c91a304745af809916c21c2c46f47e5823a2d7c29f83bb0eee2d8c54c811d16be0a6c04c8b6106822c243f2875500ba23445ad8335034e0f4c3498b2f0b8200cc4f5888110462d9437c88570fdd234608e8b5f11a2237e6788af291a31ddc5b18a99053602645b0834116121c2c0e8888116ca27845a68aa513d6208c3f3c5c715b51f9608e8b5f0eee2d8c14d809916c21fb4164918f126d1dde3bb8787993e2d6a3bbc29b023a2d7c26687e70eee1e1c33f87e508851dde3f3811d16be0a6c04c8b6106822c243ca88630eaa1ddc6768b5d034e1a6422084430d260d4c16885c115e6230e342870b03a2353a3f3c11d16be02645b0834116120eec1ea8c97165e18d429e878d0fd21fb437c82d108722bcc349836303a217045d544cd899a325c31a853d0f1a1a3c21c87ec899b13343c38ced0fca237a3c3c53d217645743f391a2899b1e54431907b19d9047614d809916c22a045b1811d012e1e44153411d823a2d745408b63053602645b08b2f110a2d942c28c9f196e21f443c863f1d862d3458e809916c22b6c2e38bd1141e10be51d818f192d04765408a4316c502be12f8259015e004c26688c30239098e64b8a4b087e069c13142a7910a2d9214dc09916c20d045848a9301322d8414d8b65085e0a6c5b282a707e202645b08787150e2d7c3f687ef0f2a1ddc67686f916ba351c0d3907b0d2618fc2e0882311a227a2543c29b155a2d923c3c29b16ca2ab429f8b5e87cf10246c3429b854e0fc4209840d082e105484b8b2f00260a6c2998def169a104c58e83f106822c241f38631167e3cd456d43e7882a425c347842d10b90a6e58e809916c20d045848b63053624e44f58c2701da0f9c3c38ccb0fde1be441185c10d221a240d38a8d0a0e167c31e43e781322d8429b888716bd0a9e04c8b61054e10ac1f38aab082e004c29b8a8695572d941f3809916c21f8c3f387e5217610ba1f3c42b01322d841f38a8796be2a1c551c88716c52a1e42e90df10b51f8e5568b5e8f0f2a045af43e7886610ac153809916c20b4457983e7212e2d943f18b5b085e1e543c388628fc702645b0834116120744385888116c61e5443186930eaa1ddc2e08b5d0d0a1a646a7442f91022d8a1f3c2d115e610cc217809916c20d0458486910d1e0f9c5b187e3126f22045b247e387e21adc2068b1d165e37b4019893917a90d065558b5f01322d84551888116ca15b458e8a9906821e843e087b90f7e425c5ae8f8f00261a7c0d2889915e61c146068be313e2208c2e086910a7a1f8c89a8fba86832aac5af809916c22a8c4408b650ada2c7454c8937082e105455b9097157e2aec4a089f5150e0b442198af30d221c141a04a8781322d84551888116ca105484b8aab16be105c55b882f1532212c55887ed104617045438689247a2cfc319805d1cba0c8255fcaab16be02645b08aa311022d942b68abf163924de5558b5f01322d84551888116ca15b458e8a9910fa463c4f0863f05922d345588adb0b8e208c4f48ba500a624dc55fc1ff058e2bca49bcb4d163a02645b08adb151a24dc4854abb87e2103474f8b2e956f14dc29e8013226a49e420a82c9253d2ad61688377087d2ace3b6878895631be45558e1b16bd2abe0738cfe955702645b0888715472d8c52183e516ba327c5ad8aa306622aac3e886e31476307c4ff8caf167e2a1c04c8b610e0e2c7456d80bb06be0ddc4118af313e22f8c7eb4aad813222145b04aab96c605dc5af4aa395462d8a553ca43183e1b8c1438c6e95471b8c60f8287195d2a6e17580890c5e1f4c7dc8689034a2a6c2168a9f1552082440c8109068d2a7e0a68c951431095e0ed831f04ad2a6e175808905a210fc19081bb03b644640a68144953302645b0888711022d7c5b2856d163a0d7c56d4a9795e602643828b60952b2c2404c8b6115270d9456d4a9194462d92547c0f911692a2e38c86a922e92a1e04c8b611507172456d4a818132221c5b0495792ae015c64f8b6292af327c5c14821931a32046558ff110a62e1a201c4031042255a53fc55f0b7d075e1bb81d683bb1ab40ee4a6f829a16342c7847f01be01ba50cc14d143129ae422895d05ce0e1a52fc69719860a7c1024a3f947e08c4001884b2056419251fc0c71651224e42288eb1125288e40a911f1bee004c338907294432d1c2a2823e93ef30a445e4907947e1e4a467c36501b235d447f831505b621ac1e3871c8943355c3de87e91f5e128403784cd0a55075e0f381d71fcd226e3e2867090af0b243ee918e905f20143c8470d8a7e175c92c90970b361a4416781a50e1920ae38884830bae14fc30884b703ca012a308c7110906175c29f90e50c223db23eac4bd0c1617aa3e9c36b0a7a14dc0dd91a48f2b344465747858b9a464a390c1e51e4d1c6e4df85b91282438232bc88b12e902562ee80c7001e0252178c71b0a7e3b4c847804b181d02562ee80c70146159c425805f0cae01d417887151cde025238ac0c721610bc60018c7f05e1195e6f98ed31e32212c2b38657018e42c402f80990a8a1e54051914111060b5c5708b6915f2074434b8cbf1f6d195e2ee80c7000631fc6f982f085d3238c17442ad855a)) (q (ReplayFast.packedGroup 6 0x2f644190a10e1e2dc45878f0716d102060e587da80eb02041188095018e028c03a89d8810302f4040814d157a155c5fa81630032062c064855b0d95020604080bd000604f417c87090e8a0ec406f83d121c9037e0018f43027a037c05c810d0e1104f606f80bd000639a435783ad027a1d4422b816113263cea0b0c0df000639a41d686af027a1d4422b82ed0bb237aa09ec0df000639a41d183ad017a04f44c9850700de0a0c0b08e830b32006a0b0c0bd01be000c73483ad027a264c0b3413d800639a417680df027a164c0b08944827b11e423e813d0bb2163c0018190827b020406f806902761ef41ee879e81bf000c04080bd032a39a417680df0e7a0ed402e813d08f2116209ec59302da251206fc003017a02040ca8e69027a07cc06f847902d201ba0f9c003017a02040ca813d032339a40b3c2ed128904f600180bd0102065435781f302da05bc0b383b504be1d1c09e8589018e0a6c00987cd00060644624429b8a52147434541f38bb23bba0cac2f91afa1c220b4c80905f2115c8f641658a0e051209ec5d91511020605e8e050102096409e85d9068104f6040825921c9044e2a58cc50b4904362ec82b8810302f470280030102043473480b90771043604080bd05da0be44a28f3d0f55020608680810a0e13e43a74081817a04344c98e05029a31e488d83b1112a176417c8d5701021642086c0bd1c0a053477240df8bb2164205ec003017a0ea406f8d6d0d2a39a40a48099254602e41d083f11cde28fc63c83e7081a04f487181131062028c03190b1021a07ca089c5cf175d043616b854b0ffe220c4a089af15c1037e00180bd075239a41d58f430d62155c0ca806b177231e4086883701bd04360018f430aae02f40ca83a907ce05940b486b11cd20eac60285190a2e1f9205ec003017a3d0c130810d20da0f9a086c629017a17cc06482610d620f4c88d842d177e14048aa868e81bf350c89b40c984c2017435c40bd8006032405e84291b3d03261f380031cd21abc26b83a70ea60a6c28e85d914e102f67378a3f081a18a463c840b07ce053405e800305f21c241db869504b21cfc3a480df019219b408640dfa1c602641f880df251201bc089851b21ca000c284858923e1044e60589dd2162044c6a881f2817b000c1768e69079e04f42f980bd22891f962ec868a8c53000c2ab8f430aae0f9c84e84d90c4a18a4303911b04b20a6c1db880914b509fe1ec827e8fc706e4031809502f11f7e2db8b368fbb028c5c047db898212f4109434d85d60d3454e8a268f1b1ac455c476b8b9a3d52390c9b50b4d18ee16e888a871b27a45d289eb05ae309c4ae80ed0719066665683d518f210341c7885b1abe18e431d827d03310c261768db083db0f3c176832706460ddc0f64037902a00dc46b8670806f205418480368b33062c221434986d60bac1a4455b97ea2af40cb852f82c60062286c183030e3eaa20cc55b1f010d060a6876b14dd0af638c8720854f05343b58a18839b0bcc20c811d94d20ee2078c53f0e221fba04cc09916c203c45af82a7039a18fc0788b5f023a1e8404c8b6106822c2443288750cba425c5a6828d05521f145ae87010fca2b6c2e3882313d627c44f48cf31ec6123415e84430cf2217455142bd81322d844438b6312ae0f545ad9131118e0af20e6c341152a07345b280f116be047404c8b61110e2d8c3c388a10f1a04740e68b6501e202645b08b5f110e2d8c3c388a116ba327c5ad869706822c245f58b1d05ae1c043d0850d136e2f8c679895d13e234c42a088230ad6170459f8c7b20ce0f7a286c75705ae02645b087010ab2336c606852f138e143415e452f891202645b089f1119a208c2a085c10b3236bc5a642bd8eae1c045ec89d7138e1da46988e79062e139c4bd8971124a25f415e852f0fad1e364b9838920511e1e521916c8ee34be45dc41cd8fc603c608e80f10ee207345b147718fb61f743c68ced192e18dc0d384430d1e0a6e15a819d833a14a400941cd823a03c43ee809916c222045b287c10f7e425c00987df00ba3eea078c09916c2161c579870501e218243c38b630b0e02645b08341161207344f58c8119560a6c386893685372cfc04c8b6115e60d8c29f8adb009638e44d585c90b061ff450784651aea174425b81d10e222d6a0e6c78716c602645b083411612161c57983631102208c5b2870d15062cfa078c78716c602645b083411612161c579836315b61f9c078888110462d942e4870d167d03c63f3853f0f0e2d8c2c38af3023a0d0458489eb00662cbc0e680f10e1a071c80681a50ee103c656d8341161238e407841cd8f0e2d8c04c829b16c103c604c8b61167e17244f98ce913d2014c4f88be313d632ac1a08b0906c604743d08a3d169a283c853806712a6185430b80f1039a233a3f3c587152d1e1e04c8b6106822c242c38af306c61f9c43183bb07aa2b6c6568b2f167e0b642e48cef195627ac34287868fcf02645b083411612161c57983630a7e18243188caf167e0b3c3f886f90e222d6c3f38a8310451f9e1a08b0903a202645b0836313d63d044d58ada8fcb0d0454a45e785a2179a3bbcec51bea03bc075429b91022a4208ec11d16be1f9c14d87178a7e1c5a14dc09916c21ddc5b1829b023a2d7c3f287e7066a069c2218857126d1f9e5ad88d10fca04745af877716c6) (ReplayFast.packedGroup 6 0x45c450842101f2001c5b6801f0f8a010c55e814302ce064c593816902c5064e17c83510696083c11a822f0db1058e0018017013220ec5ab811721c60584450842100862af405282f907662dfc3dc90d90e0205d43d08a51036e058c57241918fe61bbc3768e3f040622d20b1c7f70fe603dc0b141678326050e0018017022e438c0b088a10842010c55e80a505f20ecc04c883b16fe1ee486c870102ea1e8452887f70fe6205440b8b57164e06dc0a180ed15ca058e2e3882313e227a45f18ba50dda38fc14e88b48287005c08b90e302c22284210804310de067a021c017022e026441d90e302c2228421080f9000e2db400f81970276062c0a1804304c21ae46d384f50d1d03e640088070d621abc0a18194800f000c35a8017013220ec871816116fe1ee486c8701022e228421081750f861e8452880f90eaa1cf489b816d07620ee402e8289032e062c03790a90a022c9c0db816305362d5c10c8191000e12340b388230b821a4a0b3c7f313d627c46798be30d821ce40e2880e82c7005c08b90e302c2228421080f90e7a05b41d883b9032e1ee435a9137051201bc39d8167033903e600b811721c60584450842101f22fd40b181b985f229ea0b1c0f9002e438c0b08167022e2284210816d076209643a381b881f3059c07c8231002e026441d90e3102a2d5c0b0886f02c60eec45081170fee446c1e78b13034a063c2558ae50efe182411e4231802e081e871816114da22820c9c01721c6058408b88a10842066c43d41638006005c87181610f721ad439181171142108404c883b036e2c9c179881719ee064c0b141b78006081c5bf41678006005c04c883b21c605845bf811711421f0c0b681670462005c8718161091205b40b38117114210843318cb7223606940c841678006005c871811702c222842108bf5013220ec5bf87b921b21c0435a87a1091233845f189f10762253c1d982590286064c09d818b00de11740db8823032217046c740f9802e438c08b8161114210840b382f901f22fd453d40f98006059c00b811705f2026441d90e302c222843e18b7f01f208c60b1819721522c9c103c359079e2c4a07cc00302ce005c08b80991076438c0b087c311422dfc3fb87f5040e08c40948197028604ec6d3877113de13d414d8b57043203e425685c11a3227ac05a8ae5019e175c5a4429b802e438c0b08117114210843cd42318462005c08b90e302c222842108abd014a086440a889b14fd08660018017013220ec871816116fe1ee486c8701114205d43d08a5104310a5e2e38ae48463000c00b811705f2026441d90e302c22dfc3dc90d90e0222840ba87a114a2462c0c9826102c6029485c820704332b945ab85c71a3227c45f185590665059e00b90e302c2045c450842102ce1d448f6816d03720e9410c819b031a21ec88d8803203e118a10cc01721c6045c0b088a1084208640cfc1a5033d086600b90e3184a0582103c017013220ec871816111421f0c59386632151058e00b80991076438c0b08117114210843e1835302c62c9c40b834b03e7066c85441638006058c5bf41b9802e438c0b08117114210841d9894f0276067403741b786a611020cec01721c6058408b88a1084211cc5f984628323000c00b809910761ad4871816116fe1ee486c87010f4233845f189f1104617048b4862f0d1905b600b90e302c222844028a6c82d3226c43d4167802e438c0b08117114210843a381670762413c402887a82cf134400b911b022d02be3a680af0e95058e1ac8c9b1625058600b90e302c2463c00b8161022e438c8bd887882c3005c08b840d21c5031e40b88a881671edc41389d2802f015c2b28017018e0be40a482610d6202cc3a9879709b20f9a059c00300ae15940598016818f015c2b28017028e031c00186af00ae467c8a187bd0181031e00180570aca005c0a085f5040e355c8cf401780ae159406381611966136c00b4161818e158c26d891f0c09031e02b856505f2031c1db85f304b2351448f8bde818f015c2b280c72236134c602861f0df5031e02b856505f2031c26c874707ce0ee2063c0570aca031c30386031a8a098445c805d0be5031e02b856505f2031c17d891f0df5031e12c8fef076e0ad41448751100e06743034017a63214a4357825923da0a241da904f056a005a059c1470f7a467a051c8410be102564f0843d0f82004a032c5c90af615f406b899680c702cc26084bd05d1017e0018a4d166e2dcc09a812f0fb5010e3548ee90ee1003e587806516e1000e06382971cde000c178804300c6025410c4003818e176c00780031062176c539837300be0de451f837d0b6e028c11880430e2a1c3c44183c10e5e2da209ec0570131032601f8453092624ec61840bd8636375203ac73313721cc202fc0030462025402f89ed02f1017e09e82ff00ea017c2ec80bd1c6e3e6205ec003046204f402f8c490df2031c0518e6f147e0bfc06480750bfa058441880a10132212c05e416189be017e1188095027a031c7378a3f05ae032403a85fd00be283c8a382f10bba003a09ec0c7014608c40018883027a40ac587413d818e000c533410d836e3fb206fc915049903266f985d30372018c04a80c9018e0862064c30b00ea018c66880c91cde28fc0018555018e312469e80a30e2a1be4387888305fa2da2064cd330fc5))) (q (q (ReplayFast.packedGroup 6 0x8ec209839f1e2a25742a58cb7160d0e7e09e8c79160a4c9c700423b93e22f8c4f589c319e61f445808a29027a025c64f840d07564c9c5858a43160625cc8438b0d073e3dec6d9895d0e662ecc6098e3f0aa6091c47c90c2812f27ac3e8823b196e025c3108b0684771f441d640fb81f608ea04bc13d196e2c1c2a5887d10f61e1c4508097161a421c11f4621960204f42a5863f02d2269456885c7121623d44f983ad193e0eac411461f8f7e1ada082c671020a040c6d784970025173616c899c86db174401d836d0025002637f8008854b0dac152410f8ffa043a2d8c5b1149d05ce3fd8172817f205c05f40c98b9a032205dc069017502be3c680ae8a37211428d461d80d245322efc5df0ce518162ef863c8033177c00c401b8bbe006a270c5df09c1138e2ef84e28133181404c45ff8bfe0262300c601013105260a4809889ab135404c46078c4a0262301c62d013117e62fc80988283050404c4147828e0262267c4cf013117f631580988beb19a404c45f18cb202622f4c6550131177632980988bb7188c04c45d98c4202622e9c61f0131173e30e809889b3136404c45b78cca0262265c4cb0131136e26d809889a7134c04c455d9a8a02622abc55d01310e662ab809882b300940ac4075908a01d2004c00907310a9617582a4821f1fdc08745b18cce28ea1aec35d10e116ae94181948b33151453b458981f62a3a2b2c3771535015602a81928ac7210c4e544a58a96129205dc2890175156e82981928a5f47a40c8437d86fa35020c2c5d7030914763898c188a3715143ea4519903217a220fc02514c90006000841e88d300a423445178052265a26fc027128d11c6014847089bb103c85644d78b2e1e12256c6af103912ae17686f489431554784449b8b9a34ba05bc36b016d11f61f2917082d701740b540e98ba203a223dc8450ef9118e1bb895888bf175c725445d8aaa1daa22bc813028510f631c88c488531e0424d441d9dce06521eecced1cb90eb68138168875735240b443a9a09206421d3ce270fbd0e968b4819287474d0c3ef43a1a68206da1bfd04d03250df674787dc86f32e240b44373a03207921acca1103990d0630180988667181c04c431b8d561ab4081400380063ca2185c00314410bf60018de681a3000c06842fb800616aa17bc0030c8100be001802e85e3000c7a342e980063c0215cc0030b610aae0018a2c8537000c61a423780061b6a11ac0031de908c60019332845f000c91642198006467a108c00321b5083e001922a841b000c8fe420780064a42101c00322b107ce0018eba83cb000c57d41cd800629320dbc00316e5067e001837e833b000c592419580062de20c9c00316fd06460018b5482db000c5a3416980062c420b3c00315c5058e001881a8287000c5b5413b80061c8a08ec0031709043e2f585ef030242aa058cea30a9602c479088f311ee17b202bc7b90f2204ec20b88731f1e05a402b91250e19015e001813b082e1ee43c888731f1e05a430482c70a6e10341f8811d1486001c4178def0cde015c4328ddd2522043c8818e931046050c0b38e5902c505a629b868920f612820b3c89107c6355a087c003164a19045aa8afb16d62b8c1ad810e82c7000c94883f122063a4c41189eb13d233cc6408ba5222a15f4065814302c2380c6f481c51a4246ba0b0cb3115ba2c7c57a82df146d050e4f48ba513d6421c752823682771ee43c888010cde4a3c8c78a2f0592261c221813b1b1a0f8c00182c706fd04ee3dc918f251e19843378057109a1de43a084dd1e1e00741638210823b1ee409140c78116023c20e82f300ae031c7b582af039903e629c84b08087010c6cd82f3083a205c07c8351037e0aac132810d1c3a393c106404385e6107440b80f906a2010c0de82ab074a117a021c81701f2393c08b82f3083a0ee440b80f906a2015c09d8043255e047209dc81710fd0476179841d1ed5045e40b861881f31074179805701f204741d840f981f210741798057022e0abc063411788be0994034917881f31074179805701f2096c60840f9a316010e1d8852f0771005e16e87da800f001c73e80571e9d001e00b90e3022e058445087c50842010c00e800705e6205c07c835106960dc410740f9802e026441d90e302c2228400387c303e5001e0218017013220ec8718161022e228421080f9000e2db400f87b90f8a050c0b182ed1b2e0ec409d818b04b201bc23d86dd03ce0a3c2214163802e026441d804321c6058408b88a1084203e40038b6d08ee005c04c883b164e438c0b081171142108407c800716da007c0b386dd002e026441d8b13008600748718161022e2284210816302da240a0b1c1c5002e026441d811702c2438c450842101f2001c5b681e502c5059e4508421102a05a20b1c003002e026441d8b7f06b2010c08b816121c6228421080f9000e2db43dc90d90e02058c41185c122d2439417b41638006005c04c883b16ae2dfc1ac90e302c2045c450842101f2001c5b6801f0f72436438081750f4229443fb89eb13e232ac5f183110322034c4bc8b488287005c0a182070086005c04c883b022e058487188a1084203e40038b6d02c611ec88d4163802e026441d90e3100a010c00e8161022e228421080f9000e2db400f86dd0dae1c644814143802e0f3c08b4043802e026441d90e302c2) (ReplayFast.packedGroup 6 0x364c66f848920890e5e2f881a5134106be29b85e90d1d067e04b813d0fba06740d783ff07fa0fc40b4809d0312327c0c98157036e07343aa83bb0792129c416850b033d0e560a385f10766202c300419f872a004c0c081a5033e11021cac13d059210fc312819e835f02740c48097193e064c1ab819d02d204f43ee8003036e18ac0b68851035d0d5e0b4862d033906be16b8c9f03261d8c0d78b8702cd06be09e87dd107e0e040e689311256271c6398ba510da0cdc31f8743029715043fc85490a8e17fc25c87371fd606bc0a54189812e02743aa829b0bb24b920a9c28d0499025e04e80970326054c313818882a7027404b903d032504be3698012812f18ac0b68545013a0e040ce81b7039a1d5405081570ec6183409787dd02a607941ab84a712020e541cb81a703fe025c4db8cdf091214fc3f88d27059e40b21cbc1b70c5602740b680a102ae1d8c097815306ae073425389010eaa06dc0ce83810a8a18343ee81e5072a07341cb81ff012e446c4db86d319be188c38b87cf0ece17042e881670322190c2d04395839a17d404b89b686af04bc0ab815301421d540a8835700de0e5438883978a7a1fc43f482c910be004c2948527203e349a1cac53d034a012c38884810e2e1fc407c82c90a4e004a1abc2cf050b14fc68241818e260b440d288dd1a01054e0418156825f055c0508755025e1e8438b412f813a055c31580a1033a06dc3aa812f05ae05a42068b99079e191407382ef179e382c38b412f8d3e05b43068545108a067418588e9136e25fc511819102da054c13781671fe205a204ec62b02da06740db81cd0eaa25cc3ef82f70c82158414d8193013a04f430685450d3e0c2c47488f3136e24ac47b812f02a609bc32a816882a705b409e854503ca07fc64c86f70df2122429f87171a4e49643df846500260adc0d28c2f040d04be3d787b10e4e18a46aa409d836e15840c987610ec60bdc3ef89730c5605b40ce81cd0fba0fdc04e860d0ca62144097409d813a1f7c0ce87dd07ee06dc2b081930ec21d8c32082f712e618ac3aa80030d3e3f0c85188e90ffe214442789b7141225fc4938da9072a060412481530b2e193c28886f703fe161c0f2415382da07340c8864b0ac61e240a982070af90276315816d0a8606442ee87f90a821f7c0ce87dd07ee15840c9829b0c820bdc4b981b7039a1d5404e82851002000c1cb85ff0c0212e409483ef06ae054425388af04960e6c4e4873686af0d5c3ef43ef89ee1b5c0b386f90e2607941ad860286af0fdc1ab81b6872f0fdc2e985db06af01bc28e81e506ae28dc0b34357927224f40198be302d217d465d42858a8606442ee8541050a0ccc30085d30bb601bc22d82cf0b7e16d4619868120824cb47d742858a8606442ee8541050a01ac2ed85ff08b64782142d03512ed02760b68543032215043ef83f7032625cc1dd828502520e5c4a48d070cb205a404e8167146e0792142c5dd0fbe0fdc0c981b7066618042e98171226a116c1f78169050a00cc49c89b706ae200428e8c070bea07921abc5bf01da059c1ab833888b7116c7a546598fbe04a45e68949125e19565f481668c8319040c446538a8a3bec47586a70e5a1cac471894a825f25245058397072a04cc097872904921c744368647105919060ab8c9f032518f61f8819f087d18e60d3863308861a341f88d1a8c5b0d5c0b3462b8eaa18ac527829a8c571d5404d8157149e064a314c12f0266298a312c7130fe2308c3f582b5055e0ed41d88141101232a428e4623833a0794310c35b02cd180e1fb8dfc853307fc99a40df8532037a2dbc6030b6d161607385848bfb0b5c3ef8043033917d637c8dc28bdf4c2417744c9880e0ec42968f17087e06fc26445b78bfa01ba2c2cdf9038204321d5c5f50b6e004a1cfc85b10b217f464b43918d32092c0e5820111910e261b0816686f30bdc85242ad8bfe477c04c426b917a1e4a054c12f015108ee245846b1b99065e0678516831306dc0ca87570285055e0db87590329043e3078516818f270c4a687fd0ff61fdc39a83910bdd026e41586110f16263a04bc94d108a2e4411f82e30fb6043a031c09b075a026c587809700c6327c0ab409b8ada025e04d8097058e2ba204bc169134a1c1404b409b86f2062404bc09b018e025a04dcb0102d228a409e82c715d2026c4f589f113d22f8c5d28053032e421c2068037160e053c3d0887d0c7e285c5684197827a015c5868ae917aa0fc40cb8b070a9608fa0cbc057161a27843d08dbc813705a404d8822812f04f45838b0114522c3c0cb8063012e001c1f8840d217e421c285895a818f32dc20b90bf0ba2452c24a90f11465026e0b4809b161e00dc0638b06836307fc99b8ac481372c040cb88150cba093c65b9029161a0fc4843809a832f2c1c3e88169075a327c1d58189018e208a0c4c9a502d1055e1d581690826205c80a8b0702ae208c1a98585188e29b4159890482af05a4063c5c715a1018e64f8063073e2c0c206838910f221ec294823b13f2031c0cb801280c708ec0318ed11619018e5f58413102e21e429487a10c7e0cac3fe87fb05aa1fdc58587d1075627ac4e1894d19e627cc4f48a29027a1d5c3998dc10d82090c0d8826b097e130403190610bda2c0c1738a6b071609244458157106606240ba80ed05590e7e09e884913d6)) (q (ReplayFast.packedGroup 6 0x31cc60b8bfd11d234d47af8731232a11ec16a84510b8a41543ef4203828605b42a2883f0f5a1c94058869f039a142c29384af08ca317c7388fdb0892006c4d48c73182e2ff40fe8dc31ebe46540ce85c513f21f7a063c16d0a8a14fc41f87250162073422183f1205e004c3b385c10ba2064410186430fbe21b485182e705ca28242cc87db018d133642c885d051217fc3008bf12655128626c85fe840706440b3853f07e2101c2068203033a1f741e7807b01ee0794838835b132a25040ff833c886b13e427044338ba604dc89a82cf0ef60dec223442d8e3e08e2215c03f2246021220dc80b224605321f7c4d30ea10ee60a083a9187605221d4c4db0d5e1d2a1cdca8b00a1096612c91ed07ce17e422c434b89b218746d3834a872b446c0dc40c18e960304269806e81cb039458a436386c6269431681688727195c18b4363934a06721a5c1370aba0b2e26c82bd8bd217fa0f0c7030e0207920eec5cf073227920dfc2ff06c60dca028c0511ee2398a0cfc19106ca2b6205ccb2700862ce2028c00700a21c640ee8f7104320e8409e85d713ca1a7c868841b1eaa182487288090d5628c406582cb057a02e41d6875504fa0a2480583b70746421c0cf819316ae2b9459389a51ef2152c2e383f1204a2f420cfc3c110aa280449788eb061e152c1d440518e320774028845d09421aac944859f043106261f383b282fb0d84691816882e3182482e85d881630184320409780da01a4302406180c205b40df806102da06248064061831202c44d080610eaa02c4431829b012e05f43ef81710826103c2198711184505c60d3856702e205a41b582eb0642108c0f08e2f210a4a2475e8d7882e306dc34f816710c6064c1e0858703ca05c40c88543069502c603080b119fa02c465782cf0bb2151404b860900c206240db84431162101c0dd81690fbe14dc0b3869101b2170434f8e5b18b904de2e985db00dd02c614d85670312025c0db87550a7e1c4438b87f1059205c40c88207016215b43e740b182ce1e843aa85870a7e1a7c0c987610ec6001c30481cd0a16187c29387dd1a4e0e4c23281510bb6357425387890c8625fc4808c7300a624a44368de501623ecc452813682e31c4429f87f10592161c02587170ada17446f8406183121d540b88061223a0a6c29f87110ba21fc421c869080c30e5404b87550ada067c2c38060833f103c2158c2280c30e5404b817110321d5403087e90fd614dc164843521a6004a030c755012e15b41ca885f12a2067c0b88189012e1d54009817d00c10e56388819e80c31f7c0b381b70d3e079440c83bb011e14dc83d868f0d1210b421b843900c21fb481a831b0b5a148c1a08545069636ec0b4434b81b20d842e6419f82e2062414d8c970a7a4b820b8c1890eaa067c29b817106961a3c14d842d0872325c29d84cd2332148c28441718eaa067c0b883930e22447414d43938a6e397c3f482d1059e149c03785031a4d067e0db869f03220e4c2a1819e872705b41c983e507c2184414d439382da0e4c0dfc631037d0e4e0b683930eaa0e548ae81be872b293c8c44393a23618bc0be41bf81360a6a0cfc0970ada025c3aa819f02d20f943e99135037e0a6a1a5c68f087234120dfc71111ba1fa416487ce833f06441dd8755033e1f7c88d83d50536179c0f2816702fa03641b086090a063fc44c48711126a30e436f419f836e1d5416c8e5b12560eec2c3816719de07920c4c0970eaa062414d913310c632bc33c86770f2a0b3c29481bb0885066e42f85de83131c443aa819b03122544009419b8a6e14a43f441898cc6217c38b417d812e1d54179840725ca0a6c0be8189072a33fc1d88141033601bc167825104aa0314009855d0a52148c2ff419b880e0bcc0c483b119fe0e54036853d03d209940098393037e17a426583510d1217fc2d68d608313010c20382f3223614f41c981890772051c0cd8d610bba155c0de85ff0552132c009419b8a7a0d2c1a88435086e0aa40cd868e82fb1d549728097053605f488d819f072720046bc419f80860bcc0cf871305a21374611419fa23614f40cf81bd055200ec97042a985920acc3f641bda23614f420382f30a5a0d4421b8fb90b5e1a3a0cfd11b033e0b2438888dc833f446c29e8043037a1a3c0d28439033d06f688d840705e6066c21a8e64833714f43f691190f9d062688d853d07a2101c17981e904ca06240de82f506a210dc084819b0d1d07a616482af0fd906261e88265007606f434784370a5905f604b875525ca0a6c0c4840705e633fc1d881e905a20b3c1648a531c9205f20f4c407088610fc0d381a506e2006452981e9100205f20f4c407088606940d3819f0726023c1798ead055e0d441da801b2545067e00987111cbd0626203836b079e2fdc21f81e903c20b241328644813b006c05c40978eaa027404b8189193e064c0ab819f079e1c4415483578ba6176c8c8839a85531c441cb853f0e2e1fc415480130bd206bc291843b0bfe1b3c2ae419f813a025c0c48c9f0326055c09e87dd000606740db875502d20b5c1ab819f0ba6176c88d806f059e0e6c37c871303ca07fc31e8dfa8737397c3f883e72345067e0ce8169012e04f43ee809d0312327c0c98003036e1d8c41f83810c5605b40e6819f02ce2e1c4988be3138e1a7c8d585410a8606442ee86010296) (ReplayFast.packedGroup 6 0x177469f8c67115e147420f80271e72052a0b8c3d514fa0cc41b585450196071415c88cd11e62f6464686c102e21d54691412d821e0014425812d14aa2d2c5be8b6f16ee2ca4383875706320d8c58a8d1905ae27ac6798cab1386083469f862718ce244418784210fea15142fa4421990208fc2be815b0c350c665948b4b07aa03fc2a28b3b05be08fc4f58d671a3104b644284551d860474087800514922d145b48b2316e220fc18c8363161e346416b89eb13e23b840968cf31956270c81f88d317c6074c2a285471a7e21ac28e841f0e3a17642ee814b077e16aa18ccb23000a2d141ea80ff0a8a2cd421089eb251a34620e1cb43160a05e48cd412d83862da207fc0ff071d043e521811d000a212c761831916962d646ee8b6f0d9a2ddc0878b15025a10f468e8d18887b2df44f589e919e6396c4638b3b15fe0dc4883412d962a2dbc5be8b770eae2954594836305ae44f44f58cf3190232ac11f895d041a34fc31387690259043e0028b4b16fa1d5c1f283d5108a10f453e833106d6032c0e291071a26304c59d89a913621a745fe88e9191a300c2fb82e7048e043a21ec84514aa2ca46b3882313d218f40298d588633001418c843d110a2da48e08b0f0a1e09e221ec319085f2a9c1984319800a0c644428d368633047441189eb19e60444442831887ab1764371431993d2014c5a28b2323822d4c5b8883f15c22f7431e4279968a2c3c5b882790c12070c15c837115c20bf44d542798d32070c15c82d906e22cd417e80a715f20f544f581d110c633cc97b421d8a8a3942096c12d0631070e41f86990cda291a07fc6371486188c10e4005993e144463c8631071e00142aa85cb103233742c6846504f203fc21e8d2d192e45743cc81bb00260a0c26e843f03860d4c05389eb19e6221410642798b9636842aa86311a460cc4071816504f1070e17e8b6916e22cd45878ae10d320b641b28af9014e3b6c4f540058a220a2463c8631071e25cc453811d1d8600142eb80ff110a3adc7198b5916de1b342a58757119a3f6c0988bd917c611941218627176616340e281f50385001663c8ec30a220a24318838f16fa29245b48b71166a2d4c2a585d701fe10bc0024511993e18c428885550b9616342328c79114e0d8c337811d0ac119be318838f210e0d8c2aa85cb0b1a11946d080cb16d2047441189eb19e632ac88085ab0eaa38c22b0c88518da0832288cc9f18f23b0c08e82890c620e3c28890af0cde15844428d668ac314444b988850ac22d62337c2df110a2ca2288cb23251a2df45918b3507ee1442144c631071e31e41cc839f193e28ec14489a7192e0ab468b413182621cca336c0d915c119a60ce82d70615199e3758f7716550e365a18b19108a0e32332c11d01260b5c16e90d5121d19862448d2687b705dc4ff83da8cb33644360463d8d3e18f20cbc0d7032d195e2a28cf31902270c4ae86270e621ccc17382e5038a091c3ed921f0c1e2f82210cb7116461a648c243db983e04f41ed82ed10ba32bc13e8dd1211237e4210851580320272059c515016519564f88be30e3a25a400488ae8ca7122c45a888b04921ec44ba84ea8c7b27ac4ae89f117c627a40b9903f17222912014c6990ebe073c36040279a7e18f2012c029004a009c8498a2886b30d6451c430799e632044ae83070d89193e2ee92e2850334fc6338ef3115e1c72110c75519da1afc0a88516827f074442285450d32208c86089eb05b60b746798c8118ce1b0c31d8516800b1bf43d688410c861294246848b000a34641a9813f01da41c4089822105ca0b9c5058280800b21044f589e913862574639869d10da0fe41fd80048c831eb437e85451082208c4f589f119e632044e1895d11a62f8c633863b0c820b7467587db12263fac5fc46418c76184431ecc670e3918ee2a2860f202d18b68c08d18899b17642ab85dd099918ae0a385f10c0118a62ab85dd0b6916b60b681910a86081c2d644f389e213cc6ae46278d322e8a18cc61b0631188e1ed82ed195e16846e84425884a004a30fc5f1002518462a2846d1ed1180e13081b88bf3270c18585f59cf2171625c85af8bba17642ab85fe8b5b2f740b345a1a612039c72345618a962e3a29dc2db0c7514b60e680b1036e1e8c03a4275891209d2291cb351dda2dc21dcc3b9028e1ef225fc5550cf50e2e4248f48800b0b9c1c58bf9098212fc002451da59a2df2288c97316d22cd45b88ae116462d4c16f86991ef113562448ac4857b135415e450b917a20ca27cca9f00dd0bd64018555029a082417a44f786ca2b920c3c399108a05343ee83e90a821a643ad818709c223a416b8b29080e13dc57f81d108a23a4227bc80b1006082465044e18fba27a441184518b8e2b9a0c3c8450d320bfc59d8e330782396c2e68fdb13f6032c23288550bae42d203fc18700fd0e162b68b76811b02343594379908a1c9405881cd0e620e14399420382da151442287250162073446688eb2146271c4cd83fb0e6601d4307859c82fb06741bc87de818f031c39280b102ce05f461e8cec82fb00840f28d2310c64b9464f817d02d20eec3ef90770285031e010804b03ca14fc41f87ad10ca1c94058869f039a18242ec8631195e44743ca863702da099c167878f10be15143f88c9f0df2050c063868304061f3c14682b5055e0a2c0e28c131352))))) (q (q (q (ReplayFast.packedGroup 6 0x70c420802516162d0459885450b920b640cc40258042070c02587d10e1600942e085c9146a2c14595904305b200a42a9855103ee26a44d9849d065e24d44fb8ee30622248c08c829083ef0b6434c86c30d8211943ae906908de12244b08d3510d626fc12581f9119100a659582d90d32210433388e9136e26a469a86c30912119483440258d321c2c420868513d627a46798c81195600a401281f7160a2c0c2a290c10d3a0b9c1108fa300c907de385868513d633cc0148cab0d32074409f86c30d822cac3ae82d91a5236cc4b2879281e715442a982df04620cdc19c81fb03ee03cc285423187ea0fcc47e84a92616223a102c6ff1c81080e7618ec08333440c7618b8e81df15140e8870b0d32300409f407d836e000c34f82028043008464f800500fa03bc0cc87dd102e0c646234199800a08c40cc80ef06e20cac0a18697023a01f40c882170512152c32191070fbe08144538168840b06dc41f80b1032a1e9c16c8d6f1fbe04c485189b7091a092c12483fb040908c663c8199800a01f40c8816d028606543d38a43016206dc41f854301de0dc41958697023a085c88387df03320f540b482d91ade211c098898d136e123412582490b5a081610282aa833301f40c8864304060b64217816881df00140a18697023a01f40c881cd032a067452180b1036e1e8c07787dd027a152c422823102d20d8c16b80d11fbe25744668fdb0ace0664246848b1272271c3ef89191b8223f44b18d9c81a300140ce823102d20b5c1b1813d108a152c0ca87a30d2e05b43348fdf119a1ffc7ed89b709162f6449a846d1c7e319c20f830f07760342118c00507ca0342077c005148606dc0a1807d032203bc41f8005032a1e8c34b82890c62152c321838f02f903be0028a43028606540db87a30d2e06dc058819d00fa06440b3820701ee08c41bb83d501de0bdc0894231833a05a41b18230822721040894231907e06440b380f705ae05b410380d90a8625743ff8e2b0262263449a807f07ee2874015830f04da037a089c643022501f6010807c807300e43ee420d838a07d421640c7818e06da0b7ccc90025052e0d28411088904ee1cf878f19da16dc61e410f87ce110a053c545104626ac4f5860f0c1632ac7db8b8704e2241a03ec0a7193e01f408e800507d60bc40a183e501a21f741ea8841010e06dc05881950b2e05b407f85450fbe174410682f702fa3f6c0988f930c8e19245f78249130101f664f8a43000a00e403e85d1021d01f600280a702da047401c87dd036e20fc17880870162050c0b48195039a0d8c0ce82d70bf224e44db8559189a38fc0b38df5099a151409888eb1fb646ac4e2846b04da11ec73c877700fa037c85140a78b96052a01cc169027a290c80a8cb7097e06dc1b1819d07e208c433482d712720ce4076914a800b0014432813d026a1b8c60f86090eaa04ec64f8aa707d60f6c3188caf07163b0c19887cb04ce00e46ee82fd040e3a4c05389eb19e632044ae86c705be0b9c1728b1f163201945694039826a0f940028c1f0dc632bc1418fbb193e2a9c1988637102a197463b86f1007216fa09dc13508fa307c1bb88a7027602ec037413b800a04d43718c1f06ee05ac20a8417002610341f2849f07da05bc404917d25ea383c6d688a110ed04d664f800500c621941b981bf026a0e3476180bf12e640543e582d902763774103895d13d6029a09dc00500c60e3409a80bf0f960b641b9804b202a25cc761813b17d6205c20988790a5206fc5278a3b0c620eec64b85050a020ae44f580a70b8242421c6c0051da204d21b9c005026a205c6239015063329b46e287831b4504d60028063027a0d8c09a8b6916460b5c08e869714862dc44228319168a10742a28b8e826b001418c81350b82081c65b88150cba105c63b90f2826b00145218ec3023a0d8c031813d10ca208c4f589f113d233cc6408be300a60dcc6ee81350c7619944ae884516ce2c845a88611187e35643b48559224104d66798135210e199a1b9c9eb1486018c09e8cb7102a19741f8840d18ee0e3484389731c010c661b1800500c6293c63c8199023a3b0c8438973147618c41dd8c970a0a0ae44f588230b8216c42ca42b99956257418785411eb90966354825909b2187213cc40720a9098e56b8365160904b617c924c81df0f941768bf70b0a2f22002c12d000a03bc0b8d181169503be09680050b822b9c2e383e901dd043e13c8819021e0dc43e381710d1218d413181bb092a14ac2da8461086909e640c83710076103c26e8da3150a098c404880b0b663aaa0b8c3710a6614e40b8420d90320f94175932509ba32bc01d8d231d9a1a220e1d26706e505c60dd8262825b00140968885083904b600285c1025a052e2aa80ee826b070c5a0412d910a3cc4002410f8bb216bc2ee86290d1213d422d40ef8c623a1a002cc9f000902d616f8545026a03bc06780b4800b290c002402796462c3c16b8ea4800b043c002812d004e2d2c5be8b6f16ee1a64366814b162a347468c89eb087a270c3fa85450b8a37020a5c7570d322d2c52a83e507aa03fc198836b108a151459d81c50c4e26a44d888e9191a0b9c2fb860f070d009e013888516d1009e442812d021e00145248b4516e220fc34c811d08aa05c4587850f1a3209e44f589f10ffa15142a38cf31956270c4698be30bb2) (q (ReplayFast.packedGroup 6 0x1c16d82dd0a2e0b5c0ce82d90fbe1ff40f2858705a2101c1b887551e6e1114183816709ca068446c80d90046049a09fc00502d2050c0c981c3027e0884102876f078e074c1868c7d1825088600280070ba214fc0c983c90c2e036c136830f0a8a24bc2ee8a0125c61a4442a81370eaa02c4167837a840b001400385d10b2e14fc34b8193039a08142a285dd25c61a440b386090342036411088d3005623644db8931024e2f649768789004625ac00442218a9222bc28b871d0b06321c976413f800a050c0b4869703261ff416d82dd02ce036409f82210a2e131c3b783c7062a31f44874221800e0f2430b82210af9098e304860d0c9d04fe09f857e838700140038697032606442a181c311d226a44bf892b04c609b4487876f040909b61e4861701b63212102c0070d2e23a44bf892b04c626a4487820510a220a2131c0d31e36214c1874205800e1a5c47489a9121e145c42782b68387001400386970326073416d82dd038611ac29d820500b21dbc1e381d3121e3f944d98a01126a4b4442a4205800e11b42358793083e08141e48617044326244c1893514020c5435e8854840b1e4c20f8d5283ef150c34b81cd05ae0b6c16e88b5005e169c52f846b11aa07446e98f648387059c2a180d91eca04fe68989850eaa2f642c386c303a20792077c00501de2d045a48b0504c603fc5a580570142070c5118b2b05b20f04503813e838703bc58286eb04c603fc5a58207000a2d2402b80a11682230c09fc2c715dd03fe0028881169103be00380ff01de04f402b809300c6151401b82c7037e081c0cc409380c6024c16c8043166103fe37e80ef00ae03fc050813d0c1a3b0c2a28063135604fc1038a23026b001c56f813515a904fe031813d0a8a18344d5805700c604f456f82c7038604fc56740ff800a03bc09e854500c61bf407f865d25c618244d58ae481ff001c00280ef03ee015c5ba853f1d8604f42a28063074a2d5c41180ff13d627a488b895d1cb6425c16b8b39185a2c9a0fbc063058e06fa077c00501de05de5b6815591022dba0a3c1411aae0ee2077c0e502ee03bc1b186fd000e04844408a5515ce2ca434b85c901b20b5c68c8a4713d615242a38f4119e632ac469888b03a64bb44c58792824300140038a5115ca2c9c2e480d90dfa1a5c89e82d713d627cc0fd8ee119e6320465588d3207e33a42a38f57115e07440e9888b115601240aa8793098e4c042c140ef800a174429f881901de2e0c57383650b92036468c89eb13e632046748eb50bba043c34880ed03420482077c881000a20642e88ae506ca172437e80ef03e618240a389aa83e7174429f92e30d2628bc01d40ef800a001c68c89f117c61a5c37e8a510bc62dd424480ef0c8218a20bbc005000e081c0bb8b8315ce377437e869706ca03644d581fb1a32185c16e89eb10a6425465584c7062905de4408005000e081c5288ae524962d5c1b280d90dfa1a5c68c81fb00ce27ac4f889e913e60b6c16e8c8117c6014c6749281261e2f74235833f0a76223c47888ad00923e5c09340e5800a03920b7c8811629056e1688371029610b43de820b02dd051e2a085450c52043c2498f45020504ee00388e9135224ac43086c4826b0f0472d825c821f17742ab85b881ff00140038b6d14a20dfc57e91e7104604fc46190c113d61d743af82db19e6320465589d10d86186c2bc815b1ae503460038fa0817f0f4c08740878c2e145a012c147072e3fbc09b4021800a2e0c5b78aff16ee07447484007800e001664f8025114e0014043802507d600840ca83d5036e079407f816d0fbe151405f9235033902fe0128a7d173a0cc2043c177004900e601c8b430b922b7a01cc0390b922b9c4cc8ad280732d2c4cc8b18800b00940bb8004804b0084012863118f20e3c4b980bf03ca05a40a181f30fbe074416c8cad032a0a244638a1f135226cc2a58c7317fa24d40c880391f02021c3d280cb18061794189838310d902fe0128cad026900965218025000a050c0b681690042079417e8195016206dc17888c7135204ec3ee8039032237740688e5b017e1f7a09dc005032a00840f281b7118e26a45fe80b1107e021c3d28c030972090c09d85430a8a16bc0c8413b8042079446389a9143e390472d82d5033a09e43ef402594860092063c37b08850096012814305e204ec09e80c6827706dc058816d02d21514422813b018f031c3ee413b804207942b6820503390096012813a81df1a6441189eb19e632ac46982811add00960108025044206fc13680ef15fe2bdc5778037207a21142a28af1079a07da136c021004a08840df8b6716822dbc4228545006e40f42b68b4f210e07da077c021004a08840df826d05ae03bc5a18b770a8a00dc81e888907160662077c2d70e1600840df88450d3203bc5a58a35006e40f46ee8b3d0f96199c3ff81ff0722326449c89b714ea1bcc3d8858884db008411081bf04e209b41c28b2084e32d2c2b68b1884db1c2c110813f0b922b4c2b68ae68443018c58a41fb8b92036452341f78b860662014c3e7002606942204025908200840e1802515ea2bdc5128ae915de2b3c34c85450b92036452382d90c81009601081c3207a00945b38b43161a2ccc56f870b0b92074416c8823185635d2012d03d0042070c420802515ae2b4456e8ad505b203ba012d03d0042) (ReplayFast.packedGroup 6 0xefc056813a82bb00145ba8b8314a22d5c0ae819f93d6063614b8d1882bb001c16c869719e632ac3528d6f1146284c6eb854f0eba0efc09dc7930366222a09ac00516ae119452885670bae12cc0258ae50892112c83485c7125a0b4c73f83990b9e1282090caf1165a2d445308c7d005902e6003800516ea27ac4f4895d1cb60b5c05c411b8076320a077c643142d036e0dc801281a34c1c01d4087834e02fa015c2c90025008e0028007004600ac0c9814302d205b40ca87650422047409e86970a8a1834043836305d201e402182c50fbd021e0038005032605b409e860d0a8a1a5c0ca876502d2021c0ce82d711e623344758fdb191a2f645008bc710aa24441e08eb50746103465b8206810f00140c9813d0c1a06543b282e900f2010c3ef83c1027e036c043402b800a008c0158a1b169100ae002802300562db4022c88716d100ae002802b027a15140318023008a0d8c1b28ed100863b0c8f180d10c1a04d2068c005008a00ac27b8062808b00140038023005604f42a28063008a1834443869701a2009c59189eb05ae346447481a913f6197440a824f2052478c74440d1800a001c03182e90086478c2918d2504b901160908007000a1a5c09e854505d2010c59c82d903f62b92015c0050432008e02280ef02d200ac022836306a6008c2e0871f0b0e33c41688207021e052c40c81f1050e1ef45548c6f009e06ea022c02301de05b40b48143008a0344074c2c703c9034602b8079016204f42a2869703a204ea022c02301de050c34b816d02d2011406886ff03ca161c07487550ad61aec09d40e9800a03bc0a186ff03ca14fc01185c10d2e05b40b481930b0e0b443aa820702ce036407481c5021e067408d85450ad2177434486910a0e017409b85db034a09f409f83c10fbe056c91e83e7081210b48a581070429056e1d88459100a126471e413f800e0c3c67c885482370014003816d02d2036434b819311d246ac4bf88530b01043e1688cf106e2052c069842c81d30c4463e86c481a7206410582091d5a00ec2af90ca81a3001c022853f01de008c2e081430d2e05b40b480d108ca15ac2bb895d11d226dc495831103a2079467882750a41034602280ef004617040a1816d02d2081c0b380d920260794003853f0d2e161c67887550f423f6c6ef85450912177429085bd0c521a243488c5f031a2064820404581de050c01180450dfe079437c816905ae067416c87df05aa17041038819008f101c2c38cf105a20dc4650816b0296013c756404582d2034400287dd008a05b42bb8193040e059c02382dd05b6304c4d98935062a41d41e38516808f0b5c0ce881908ca0b7416a81d1098e07940a8871f0b0e33c426e80e91aae1f3a022c00505b60b740e6816d08d621ac455853b124615cc2bb846505ae067416c87df05aa14fc2e081930fa21d54058876f0d7a145c1e48315126224bc6608be30b0e07940fe8291057e01140238223095e046c0fa820702ba315424a81290849034600281690ffa1a5c0b68193013e034435f89b1191a1604131820681a305a40b68697013e001416b819d0ffa05b40c9820704c616044c28bd90d8602c43aa81c503a2056c0f2402381de050c0b6816900461a5c04f8005000e015c03c813d0a8a064c7cf8eb4810f001c09e85450d2e034c7c6890e80f30b642fe402381de05b40b4814300460d4c1b18079010e15042a185450322174440c8cdd0c52043c24984950206004c2078f3e810f0d8c1a9816d02d2021c00280070d2e23a449581930dfe079404f80d10d760c4c1dd83c105a210fc20387de813f03640b34087800e1a5c47489a912ba26dc0b483530d2e059c1b081e50e3e161c67882d10eaa1e843608e450e7101e600287dd0d2e05b40c981cd0ffa0b6416d82dd06060c14180809f0dfe021c3b78c8908d614ec435895512ea22ac4a1811f00920014133813703ca1f7c19583530326101c2c38cf105a20e5c1b48f37088a1ef427d81a100f206da08fc00719cd01e63d0832b00f2236c08f80ed1c9e07644018ead0a5217fa03cc0070ede27145058bff232a0c5c5e2824500f210044364087800a1bfc0f286970326020c00380871402215430b85171911021e4d689830d8a021c2be409f800a0c1418182dd05b61ff43ee869702da064c0e68c8b08d611b429d8975013e145c3b7890f135226c460b8bfd00a632342be8eb50c120e5c131819f02ce16b4987836103ee130c0f287b517fe33c43de81b6813f00143fe8303060a064c30b857d130a2f6460987550b0e00ae1c481e48047001400380ef02861a5c0b681690326027c011876f078e074c1868931125624bc5ec88e914021b142b788548047001404f80ef028605b409f86ff03ca1f7429f869702d2064c0e6858719e21e840b380d90386174411082050a8a177497186910c1204dc0d0877b036e00ac4988933138e32346748bff0b06049c2738022805703646ba802b0d7622bc2c188ab1312012477e4205800e036447480d112561aec6ba41c3800a001c0b6816701b2064c0e681910a862574474826d11b226344bf80710f12008c47785ad2541027e00280ef028605b409f86ff03ca1be434b816903261ff416c82d70fbe06742c382d1080e0dc479b843f088a059c03683bb0342036404f804511c2049c30b88d9038632ac77b41c3800a))) (q (q (ReplayFast.packedGroup 6 0x93c81483a3110e003c57c41c3833e01cc0e181d993d634644438f308387067c00a807300c604f467981c31da2009c2a586e6804f001c4438026838700148f188a3110e2be20cfc005002a01cc01180630dfa05740cf88150cba155412785cb0b3e320c8f18c410912377c232859115123ec20cfc007000a1a5c09e8b570a9625740cf415d800a0b6416b8b39164e0486768804280e70054011806302ba0b1c02b80a10dfa070c4db89eb1a3217040398117902a1974641848919b61e8443e8ccf1f1d01ce0e189eb1a3217044db893912120ebc02b87d10dfa07645788b51024207444518d81022e26cc58d9221126a0b5c03981ff0f5e0c34566833b0446060c25441d9800e070c4f58d190d2e1bf409e854b0b8e07640f88e41159d07c608b8ad283b3070c4f58d190b8e2b5416c83c1140e2b3a0e1c0070d2e04f4679803311462bb401b811715e22bac2a592de82bb00541638005002a015c5ba802300c61bf457e815d136e27ac68c85c102a22d5c40a865d0b3e288c64180ed167212240d88ce1164e1e8435b415d800a2bf467988a30eaa1c320acd18f051e3eec4504015800a086400a802302ba05642e7802082b3056458a815d002a008c57381c302062d620e1c5c71a32001c4f4869705a2152c47482d716520dc40a5816f8f7a33c20acc88102b10576011816f015a008c0b7815911021bf45bb8b1501423b0c00a81c3136e001401185cb0b2e2ddc58a8a55014233c42c381b30f422b9c232847f0dda39d43ce89a91366099c1438bfd126a043c23d8bff1652057425e82d712d6262c3c441c38b961bf452a8cf31386304c63381c503962b9c678810f0f422ca45ff82d7097a32ac7e1898b04d5046e2e5881905e6137408d41b38a7e33c46ad852082df05644408b77162a0284761801500462d640b781b313d6114468c41b38046173c0508cf3220211940c3c0050046175c29f8cf10b0e14842ca852720122514169416f800e1bf4270805317fa305c10b854b08f623a416b82db15ce171c6f28d1914be27ac2448cf30bae06e20acc005002a008c5c1821902de040c00286970dfa29440118b5702b2054468c89f113d22f8c5d2805319c24c3c661892d10ce21a40fa83990b9e16a42d180ed0ffa153448c8b2700220b2c0dd416f800a086400a8023030e26dc5f18cf313e2283468c85c102a22d5c056816f051a33c466a81b882df270c6798567000a001c5ba8b8324261a5c67885870372217c2938ead0eaa05bc880847b0e62209c4b34187800a2dd45c1921304321bf400a80230bc612240ac85cb015a06cc0c38a0b135a06e629f85870a421d5413941b3800a172c146834f00763b6459341878dfa1ce40fa816f0912172c0c3853f0b0e14843aa8465220219d423d41878b2e1bf434b882712de0576003858702ba123c3aa89a90982232a0b7c007000a192443683f107f60ffc59c8b2705e62064650415d8b0e2fbc6bb4159800a122434b86fd00462d5c2eb853f0b0e14843aa8ae508ca171c35f8bed1a31040e0f9805ba24a161a010c5d719e2480c3de4015800a008c88180150042016c10c888115fe1a5c08189b713d634642e0845116b20fa40c687a10f7a303466e8b2882070014003888115fe074410c8cf31956253401988a31b56267c59d884f10a21db4016830d1ae61ff416d82dd02b241d4573402b8f7a1fa43f585370055016e0b78014805b0e642e7862b201a071c2f48a2f0025008600280152206008c76180a102de0864440888716ee2bfc010802d030e07444d489b3182e2e941978935230611445ac805b052a2ca463a82d703fe2f546068183061a088c56687af0951016e0038b3b182e0a545fe85c114aa2b9c83a88ff00b60c3418888e90232089c0fc80ad078e0a4445e8922815b173c327405b99ba2064696801305920bcc20382db00b6139488d92b3034e32e4037405b815a173c872826700b502b68068ff70bba069c02d8267078e0c5406582330b29016e003871d0fb6244c02d4015800a440c0118b1323ce2e0c10c8885015a040c59c8015026b07cc872862f0ef60b3c0ae837b1a021ef200ac00516ae00544f581511a3100560028b57110a040c57e8a5119e632ac451899f09e200540a88d1913d2014c09a4103800a1c9457e8103127227ac1b78d19164e17040a88b5707d206a666e87bd031b07cc892815d8a7e14c40f94151800a0a5a081c00514a233cc65588a3133e3b8c6eb84f1077e1dca056c005000e2e0c442821923ce2c4c8818023242602b459c815d0b96040c4db8a090bc648bc39c8489103207d4641803b1bb20b240de86390831040e0028007015a05742e5855516722dd45c1921315fa2944881856719e632ac4e188a3133e284c3aa875d08ca005416a82d705b62c9c203881919ba012c259853f1a5a41a4224844d00262fe414682a903d209341a8891b0b66040c3f0900d0b3605442e783d100320ed20aec00516ea2e0c9098afd22062d5c0cf800514a2159c6798cab11461d7400a815d17c627c40c6415da14e12ca056c00516ea2e0c909869715fa294488182d913322c9c0ae88190b9602b448489b713d60a542f18f5f1a321224314804b15ca41a42328ddb202626a44d981191cb624d411588bd1dc604ee49182be815b0b6434b8cf3195635bc451899f1426375c188844f0eba) (ReplayFast.packedGroup 6 0x33c43d0819300660f041fb8939141208cc5eb863f0322403405681030c1227040db405b8b0e1d5467887a105a2003c0a1869702d2064c0118371008e052c3ef87bd05b200cc1e081b71412016c30485cf02d627041f8823280b7003c0c981690046011c3ef8033141233c41b882d102961ef40db85d700b6013c03fcead0211011e17985d70b0e0b441b88407008e063c19c4021801e1f7410c812b02d2050c0c981cd00461a5c01080b1036e000c06381e503a24b544d489b318e6305c5fe8053125224d46758d351b8636047af847b0656067c60d81f50912067412184c10fbe046c0c886430a9608cc1f586e50a7601fc0bf891702ce097413488530cb2046418a411b880e172c40c8c83007637640de81c6818f003c3ee8021000606dc0588143043204ac0b4802305a2031c0c886430a96046c3ef8187033a101c1798371087e446c2eb871f031e011a08dc00f0322152c3218003036e02c40a1869702d2073416c82bf071a04c430488f70b39031e00787dd0042000c0db80b1043204ac0b480230b96031c3ef811b033a0b5c0a290e50c5e18cc168853f19e2161c38f885f07ba056c1f883e71bf6196c0fa923d0471056e13e83d10cd619e40ad41458046172c5c583e70046172c00781690236067416b855505a206dc0a18193033200ec32f83470d2609440d381cb055e05140fb42af84fa493415783b48397072c01143478a7a17ea128c5cb0236066401d869303d20aa412881c6855f006c17c425185a20eec21b842d038a378c5e9419997161a3434481a7034a14f4009911b00de09440ad411b8236101c0cc8497252d083e2e5855505a233c42c3871f25c6013c01d83e7055e071c0e5c1652235071e1da8f3d1f01061e16b869707d60e0c098827903a6072c1ff80df138e11ea063c0230b96003c0a1869702d2064c01983c1136e28240d9805b08ca182473888b302ed016e971853f19e21c7c31f803b0936243415a83da8043003c0a186970fba0864095819302d2008c01081e500b606442a581870fbe071c0ce840705e606a47fd80c6838f1a5c3978851071d06a62eb853f038e480c80681a70096177c2928d571c520f920c3c2d914c224d4138405b80b604d43ef405b8b9615540f281430d2e064c1e0835503520672010c2190046016c01040c5811e1eec062412b801e04ac0db80b10046173c0b481430326000c0c381e503a2228c4d489b3182e2ff449a8d351b860cac60d8489033a090c3ef81c7201a2e3423f911b07d9061e095800f041e008c2e782bf0fbe04b610780230b9e071c8068587030e069c2f4847508fe01bc1f3812c857f0b440078191036e05a40c98023006624e44db8ceb03ea175c38f804f02ce042495b819c841f02b4011412b8046173c056802d001e064c0b487df07820b640a1812b140e00840f2412b801e050c34b819302d21f7c01989b703224c3c48482d91106073401185670eda00840f281d114c20a54498892b17b23164136899f0a9a0afc095896308dd04ae0c981690fbe0f04452883d0256083a15fca61125631640e8876d0ede00cc4848045113a1c7449091b5111a0afc2ba40218042008a084c2d106e206ec2168347087e052c08490fe87db101c6c443eb9e0a09e2063d0e5059e0f4406343e58bae403429f81c7240639fc0d387bd0096117c91843dba52e06720ccc2f31032393c26e90d6800f001c0cc4131800e04c21eac0070cad0f36003865282fb001c31e4097800e05f2002c005012d0f2e00286048773001c2cc43b3800e3de21d6c00717210eae0038c98870f001c1c342fb800e0bea1d2c00510690e8e003869c8583001c1604055800a01521d0c0071c550e7e0028c408723001c4e6438f800e39021c6c007227d0ba600282e88717001c76a4385800e40021c1c00721450dfe0038d9886f700141d64373800a492a1b4c00522550d3e002855a8673001479b4337800a358a198c0051bb5090600382408657001c8ca429b800a0a6a15bc007056d040600281008633001c1e54313800a0e92188c005074508d60038234860f001c73c4305800a0e82181c00709d50c0600292128433001410c4211800a0842107c007041d0bf6002922e85ab00148f142c5800a3fa215cc00525010a5e003913a8523001c81f428f800e2f9a146c0071f650a260038fda850300148044279800e233213ac00711e509ce00388ea84e3001c3ff426d800e23a2135c00712b9098e0028a5084bb001c2f6424d800e17aa122c00516e908ce003886c845700145934193800a064a111c005162508860028ae4842b00145a4420b800a2dea102c005170507ee0028b5683f3001c60141f7800a1e720f8c00516d907660038732833f001c3984177800e2152049c00515f901ce0028b38808b1dbc559400f800a003c5b68045001e01cc02b8ec3012605dc0cf81c3858e440a0cfc007027a2d3c2a5895d13d6115c4114177806e01ce002800f02ed009e2c39125004100560a383b303820f9c1d584d90665003e0398023002a018c37e819f001e009c40a865d0aaa172c2cf8fd51b5e40a40768489038624e44db8cc319b607d43d0888714b221f459183f1184d070e01988871669009e0cf807303b2067c00a8073027a221c5a9854b004e3b4400280630066009c02183a2801f00140cf801500e61bf40e188150cba)) (q (ReplayFast.packedGroup 6 0x16e72d805a80c702fc0b4801706c6059c1b081e500c605a400b836302ce0d840f280c7004502fe05f80e4818f172c29f81030b0e015408785210a0a0a1c0fb40bf802e0d9468e88810441018e29f85d10b0e015408786d50a410156249849503764a5a010c13d03f609142a5869f0171005e00b80630042015405f8191033a04f42a58057036e01e411f893902ce046407440bf80aa008400b8063017e07ec115813d0a96057402b8245047e24e416380930232088205fc0550042005c0318057027a031c0858207043a04a434f80bf02560b5c5cf809f04ea2bbc06c8c8d0c1a416a095cb1915a6426c57540bf963602fc578412996862b7c84d8af682170b1c00b40bf85ae2e7a04fcacf173e2b7a02ac037002d00862b68017817e027c02a80210256031c0c9816d0c1a1f740c8864302d21c440b3820701b23fc400b897f0eea00ac4948587034a0a34094840b0e221dd455e81eb0dbe120423b8394802f064c75a897f17fa15140e681b70162000c34f811f04da067c1e383c905b6005a06ac44b19bd02fe04f8055004202fc58a812b16b2042c0c08aff0e0a152c102809b1696183406a410b96b2152c1028711013600ac5a58b770c1a1a7c573810b135625fc382826d15fe0b5c2f382d11652446c20385348257027c02a8081004103564d58ae6817f02fc06a411b8cbe06942e5804d0d1a2eb468040bf813e0154010853f0e22026c440808103f60c4c32180bf0eea161c38b80930f421c1441189eb13d232047b184891a4e119415c40bf804202040fd864301360c4c10a854504c60c0412280bf01261c145cf8823094a27c44f4848d09162f8c6398053067e143411940bf8bce161c168911b066a069c223844306e20fc4162408181b602fc02580810ba2026c388853f096a32f424a83cb00260b2404340bf8102174404d85e705a233c41e581a70ece021a04fc0bf013e01543ef819302d20f0416c80210136036c0b681910203183411e8166817f027c02a8021017e081458a8b3b1c660f04102809b01b62d2c5ac860d04f502fe05f80d481b7069429f8100817f027c02a8021017e026c44081a50a7e04040fd864305b2046c1de83bf034a14fc08081fb0626090410a826301b60884392877501b2161c049870500ce208c30589eb13d21c74655894d00a625c444b88b7187e131208dc1a50a7e04040fd8711042a036c11086a90eea2a847fe41018cbe36fa04fc09f0fbe008402a816903260f0416c87dd0e22026c0b6860d005606dc058800300fa1a7c4e0409f8042026c02a809f162a2cec5a58545040a0f0404d8b4b0e2200ac080409f8042027c30480551102088c039809b042a1514388802b048a1a7c72d897f0236207c2be80d90441046e4d58220813f027c010809b0e22015401580e501b7081c06d820516762b9c1ce8b4a81b7081c10e80bf05b2220413181fb0442085418082450c86036434f82970b9a09cc1c1848d077e0ef44cd851b113902fe4408072813f0084040c5d10a7e3fdc34481a700760cd4164828480c3176c1e981af025d015606380550fba05a404f80210102000c05f816d03ca03340c88543010206dc34f806103261ad429f871102ce081c02580d901b6236449c898d136e04640ce812b096212242d1863f023634d2095c48108ee446c92a83ed028244240a4411b880e0bcc10387110b4e1bdc07681f5043e0d440938801034235e44d0911b1ff60d5a08cc2d70531036e2a1869f1902270c7e18f651fe2067c16d82dd09de11342384055813e031c0108055162a08145a586b501022ddc05f869f15fe1c140668b591bba170c41189eb13e227a44f98c811f862f8c0298ce905b60b746c08c451bba2d641028b4b15ce042c06c8f650c2a285423886511829015606a80c7013e008404080bf01fe036c35a8207110208840fd837301260c0412280d90e0a1a7c02a882313d627c46408cab04d62f8c15c889705ba429c277847081031aa43ba814706960f9c0408abd0f7a157431585d304b204da05fc5e70e2602fc88d85db066a0d5a04fc0c70042027c58a8b3b169608141e080cd02123774080cb770d3e173406c8ae6813f031c010810102d205b43ef8193078203340848191036e150c34f809f0b99040606d80c7004222041318223042a0dcc039831305b2042418082450d3e396c13c897f125627a44e38ef310461c1404985870eaa07640cf8247020213a430d41098e2214fc3ba802b050a06942f882cf026e1a3a06dc021019b177497180cd0bb60cd206ac881044503362ee92e3050a0b3c09b40c78136008205fc2d10bce446c3128335034e06bc05f40c1835e06ec222402b8eea00aa040c147157a1d343a580c10752097c26c83d301b501760a3833309b6136417c818880b727ec0bb4021801e008402b829b05e205a40a180e900ae01e409e819303a2281c37f83eb0782152c3ef8a230321008601086f9001e1f740b481430326073401186970dfe079429f8cf10b0e1e843aa816700b6067416b80c70fbe009c0db812d10be0a04084860921ca099c04083c900ba0644321854b076609cc1ff83fd1336273c126405da1ca09f402e862f0bae126c0ad82f907ce452c6c983b6810305dc09f8a011406033406a892f138e0c340408bfe82130b4429f85d7041e1a2402785de818f05a416b85870eaa) (ReplayFast.packedGroup 6 0x2dbc37e8023169608644f48ba501ca2f5457f8b6f0d2e2cec59482df13d609ac06d8079084e33c2072cb6f0d2e2d2c4f582df04d61bf41f88079801e2dbc34b89eb19e64bb44fe85dd14aa165c03c92e30c1204dc0bb8267059a0f1432a8afe80f3003c2ee80a10ba214fc06d81f30d2201e421d843280ab003c011805503e2085437e82190fa608842e4882313d633cc0729101182611940e285d101b6043c93988be81cb07c402f800f13d615143aa836b0fa61a5c2e880db0b0e49cc02584af08ca29e202ac1550046015410c88811696295459d8ae70b92208c4f589f113d233cc6408be301ca2bfc6d580e100bd039634b82d101b2440423285d103650156007836b10320bac08e910309ba174402a80db06da00ec2de40e18b9215143068eb50746033c03240d9801e1f4c1b5814b00f31d5487780a080bf003c2ab88190ba2337493986288047008c881805f00e608140f880930d2e01e4115836f1332221449e824504162f8c60680b98f42063203cc05b0431017e0078023220615542e58f2d0b2e086444088870042295459d8b6f15fe2b9c34b805b16520b7c0ff805f1a32061413380b906fa303403c8513135226cc5d2826d065e0cec08a80f2817307fc34b89b7137e09ac1978941067604541148227039222f45ea8293027501e65948b6f0d2e012c57f85cb06fa303424487a120d206342328e7480bf2ca416f8b6f0d2e2bfc52a89eb13e227a41c5826b17c62e942a9837d181a2f54150851307ea20f4419888f001325b4004405b801e15542e58f2d19ba016c0dd840f0cb62e2c77c83df0c5e077c8dd405b801e1f4c1b588190aaa172c7968349234a01b40b283df055200ea011c00f0b9615547968047004608641bb82d100663dbc21680db1781011e00781e303b6439427c4033801e0b441bb85cb0aaa4c8455a88990a7a18bc0b28257034a2e2c3f68ead0859008e00785cb0aaa1ba2010c0ad0431005e17f800f80b60d8c00b800f032a05a40c98023004204f4768812102ae06dc03c87df0d3e1e8c1e080330322152c72d827104e609d409889fb124e2714123824b02ee0c1c02f86090c1a184c5e6816d0a5a0de42eb84830b2a060c06588ba8067016c07483628047008c02d8363001e005c108841306a6205c02381e5155205340c9816902421f7c01989b71da201e40db813d032a050c3b28697023a175c05381911766152c0fa828914b211942dd80e0814f1974072405b801e008409e8017032a05a40c980a700b606442a580d90242067416b80b9036e0a3c0f2807f020102e6007802101b204840ce813d00b606442a58169032602e4080c16d0c1a05b416b819102ce081c7f880f712fe2e94029872104d902e606c8021081a1f2440280fb014e439405c40fb87a238b206cc021027a003c053805b0322152c00b816903261f7c1e080d902ae06dc34f85cd1cb6032c4fd892b02ee306c30681c5058205b206cc00f0fbe03640b6800f0fbe00840b482d903260f0402d8191020204f206cc00f00423b440ce819302d200cc49c80a700b6064400b8167023201fc0f240b98f92200c4f2405b827a005c00781690326031c12787df02ae06dc1e0869f097e05b42a2860d00b5029e0078021027a005c0ca81690326008c0a1811d0ace1a5c3b280a70fbe0484063819d03220b5c2a5826b07d609e414489b703a6271c05c81b705561e8c09883071fd624746ce40b9802e003c0ca802102d2029c3ef8121033a1a5c09e80c70322152c16b826b136e156420688650f92059c1d980d90f4222843768175091a100a053c1930eca1a5c09e82d900660f044db80a70322152c139828904e22804232893502ee0c3c30480cb0bae1652053c8150cba093c2e58c831b1606da031c2550769008600b8218801f005c03182630446082c380821902ba04f405c81fb0a96003c0df8093004208ac05381511045029e0ff89eb13d2053c1358ba50f5203ec19d400f802e086409e8063017207ec2a5822302ba082c3808263042e00841b1822b001e1ad403f82210626085441180a713d61a8c135402180c602e40fd80170432082c380822305d20084110836524d902e600b821900c6088c0ae820b0e02205432e824f060a1a7c0748363045602e441185c10206024c1478fd703fe150438d4103802e018c105870101d20d8c10c824f060a1a7c05c8823001e08842e4807f042902e632e8815027a088c00b89f101722f8c2a28369042a122480140e9802e405410c40e59032174402a85b480c7005c10c888706f62b840318af90e0a03944f589e900662e941888121018e2c8c08c8b5281cb005c5708365001e208c798841d09ae11742cf86331f61018e00b837b110e2b841b2800f043204f403180e5062204840638b2316a60b5c07b854b00fe2d1430688211fe226ac2d3897f0dc209b2072c365073a01fc5a240d9844a0862063c40d196d02fe31582cb002501fe2eb839a80c717041cd841c808f499c1c48168802f011c00b856d06c5011e00b836306a602fc0b4816706c2079416880470bce1c4c2c383350672069c0dd84bb088d011e05f80630fba050c34b802302d2005c0b3836103ca0b440c881cd03260d8c1a9802719e2161c2eb871f008e06dc1d382d9078201fc02786090b9e05ac2a5864307e2224a03fc01706a60d8c168814b00fd)))) (q (q (q (ReplayFast.packedGroup 6 0x1de00780230ada00e41378057027a026c01b821d040e208c4f589f113d232044fe8be3174a014c06e808d013e025434f823f13ce0b7c17282e7188a379458c8aeb0c1a416c6c080d7105a119c2538076813f2b4c16f809e812b2c8457b8b5105be0a62046c9eb1902037410e810f165900e601181c30072008c0468823006e081a046c02300ae00e407c856d1d8604f44f589e919e632040468111012a0874103826d13ce043c16f8ad316322bac6d580e0821f27a40298b1716662cac6ac817c812b00dc011408d96622c7c8628b408073008c02b8ec3014204f407c91030072208c2e0856d0096023422b809522d60b7c087810708ca440414489a90a962e942974107801e0ebc796818507c21c34143853f20d2041c20a8f8f212e124491e8374820f003c1d78f2d030a0f843868283020e110a087c00f0ada45ac16f83af0b823cb40c283e104ce1c34141804b00ae1f4409e83f10886041c2329101051226a44d9854b0aa615445fe8ba5065e28e45788b5115b211ec11881ff022a3452083c53f0b1a12dc33c87d910f9025656a85c71659023600783af1e5a15b440a865d0b3e3f541ef83e1059e3eec55b809521d2041c91e8a5c807303e4881802300ae3b0c050813d13d627c44f48cf313fa270c5f18ba500a60ebc2b6810f023205848808465011a14bc2a583a304da0b7c1738ad316422bac01c85c71b0211ec6d586091bca20f42348127878a05da046c00f0ada0ebc40a865d0b96049c6d78f2d0b2202347c74119a206015c7618118824f19742e589e11ab636ba08cc00f07e2012c2b683af138633cc02b813d0a7e175c386885702ca44d47dd809502320b7c135854b15e22d3c0ff8d712201046609e886515a62c845758b1b1b0211ec2e38de50809043e2b683af162e2bb456a8c0d03fe1e843798489021e0fc47c78e210b9628ca087c13d13c221f4596863f142d03e616380228073175c7e09260804708640078039040a01cc011826f01261c1407c810f04560dbc4cc8941048a27d4411802b062500e601c821881d7003c71780cb23023ad201cc00f01d6220459d8a55004609bc57f80f9169615140878b2905be00e45ac85c306ba2e7c3d0812316ed00e657f8b2905be2d2c2a2802b16ee00e45cf410f80d6008a07cc09b004503ae10c800f11022cec011826f15fe1c140758b2905be07745a580cd16b237742e1882313d63f0c0848b7681d7028c01140dd86b228d2035c00f0fa60dac13787110096037403583e3006a469423b81bb092212c206ec00f04de012c38887d3066a108c38b828509020b242588c9319a9028e05180b3801e0dac03581a70bb646940d781ba8147003c137804b01461c443e9833508460a1438b85d309020b2407c85090a3e1f3a051c00f06d61c44367855d0d5210a46498d791b7601bc23b913501ba3c42015c71101b600aa03cc00f04de0bac40c836b18d60d342af831b101901a6007836b05d601a41f189df113e42ca024c00f0e0a1c04576826f1669008e011804900e608140f881fb0dfa01e411582210b8e316c95b4079801e01240f886fd0d2e008c0fd820500e6098c1b58079042a0dcc189882313d627c44f48c81129a270c1358be318e6014c1d182e7261e08643e980b30016222c447897b114a03ac321861104661ed43d68833098a04cc05140eb801e07ec34b930f04c6223c452800b12f6222c1898373021e10cc075410f860209142b18249060503ae34b930f04c608845ee88330f6a07f414f823301260f3431f8587048a41ec6ab40b38916429c4338f5080f3003c02481f10dfa1a5c01181fb040a01cc10c82210b8e208c4f889e917c6014c98780590a9624b483885d70746122c000856503fa024a02cc00f05d60dac74b83990b9e175c0c280f30b1e01b48e84049804622044438a5516b22cec5b786970dfa01245948ae700ab0b7c2e380f7104627ac4f889e904d62f8c5d280530a9e15345eb8d15053a0fd410080eb116a1bb474a87af01650126007888116de1bf434b8b3b00462d6410c87d300aa37745a585c3104627ac4f489fd212a0e8c024860900b21dbc03bc3c302ed016613582e7190229540328ae680931bf42e1882313d21a5c1d18a5508d60c6447688ab13d609ac173888f00a627c45f18c4519e64bb44f98ce913fa3204573807900ee042c02c8dab0ede0f0c0d1804902ee15e4093410b8e3a185c032407988d6170c000883d1f56254c0bd80d7009236ac28b4055801e08643e9836b05d622045b786fd0d2e2cec0118b5914aa2b9c2e3882313d627a44f98cf313fa014c67480550a9601e461f826b074602845bb8e7505ce304c0e288e723760c941dd862f019605dc4a98613070e1ec400081ad182901564408b6f0dfa008c5ac821915ce171c41189eb19e60e642e780551cea1194081c5d70b1903ce00785d7054d03962eb856480f3003c1b582eb1d2e1f4c6ab8079029643ba03cc2d1059e43940d44055801e0e642e782cb03760dac1758e971aae469400783990c0e134c15682b10649008e0118055043201e403981f1042a08ac34b82df020227ac07280f2820334642e4822081e708ac10289e9174a0dbc049800f06ee1774971858701d302ec09b407980aa008c4408b4b16762dbc594869705be18b44f5807901cb1514135407991022cec02a8b2905be) (ReplayFast.packedGroup 6 0x15741844095826e003c1768147011a157404c80bf09a62042046c00f028e09842f986b107b21de41f7407382c600560078557079e0bb400a4069801e0fac13681c512fe43241944047812a01a2011c04700e6008c74980e50ada221c088407380e6008c04680f9110e34da046c2c7008d01ce007804700460d4c1758cfb022a03f40078115008e15b409e802306a60414103810b04c601cc0f8821504161a5c1748305011a0b541cf83d5136d042e0078115008e04f4082821d040e0bac2b6811d04a607d46e284130622221c174918f060a29245b48b4515c20b5476187a1238618344db832d08da042a053c4131552157c0534105801e011c1758dc519f6205c011835308262aa42af85d10209045600782eb011201b401183531d2e0bd40c2411195c20d9c57c4047808e086207cc22b06be0882072c09306ce0882069c7bd1d19011e0078047004608841b3809304de07c434b86fd06be08ac168820500e6098c1a9814b0b0e33c43aa87a10f7a091414080dd042a172406981fb06e603e42528643091602ec03784e5022226344db8a0901ca41c2088c9c3047e0cac2ea82e705ca091c1dc821281f31a5c074864b0c9a03844db8cdb0e7207d421681c507d6304c17382e513522ff41e640e199e62f6c07040e98d2e36dc246848b01c226344db8a090b4a039639c8e130465038667989c304d61afc0cf82e705ca0e4a069c00f05d6174440c80d309ba0db46484047808e038200ec00f0fa6175c00e90e50c5e0f848d291bb1c5e06ec0ef858b1456021200ec00f201a03cc00e8e7f08be44d48e88e2e8197003c05982eb05920b3c027813700de26841cb84390026132c86e8340809f17a430f40478046011c07c402785a214fc678871f0bae009c06084ff009e066c34440c1801e44d4990807b1ede0ad47f040a58b9e0e6400785d70b0e03cc0b2801d0909011e007826f05a2011c011835301b2052c060888114aa2cec5ac8b6f15ce1a5c2a586fd0b8e03745a58cf10b0e1e843de8b770502029423184e5021626344db8de50dda1bbc0fa842d038a0fac36082e705ca26a445a8bfd04920762052c0cb210a4c2475a811f014a25fc1e2838681bb039400740c1801e008c1a980dd0b0e03a4007804711020b440118353029633c43de8b770f42161c13780d916b22dbc06e8b4b1bba012457385c70dfa1a5c59d8a55018203c4272850509f6042c4db81b30cfa17fa085cc811386425413581d908d60b9c172824710d6042a06ec02306a60372087c69713d627c46798be31826083437940f1816603c2023c04701c3008c440804c8077003c025805b0ba2036c939906900760014281913507960a8c98b403b801e174406d9273009641a440c92e3171600ec0dd8f3f234a11cc28c404da4c62bfa023c02301c203e2019c00f05a215542e58f2d008e00cc2168f6f03de2f0400e81a5009a121207cc8811acd038600782d100460d4c175805b016f20640a584dd01c202da078c8e5001d0386007836d2295037600782eb0112181c17a82d108fe164c070831f085a082406e808481c3003c17a82eb0112181c23f85930856037626782ac81931c4471a40b7801e206486b80b68187003c6ca86d70dba26ec62590e50b26163404289d5063a0c7c26886871f99027e309812680ab17bc0074049801e15740ed8a40807b28040bb4039859203c2011c03d009207ec011803900aa01ca046c00f04a63b4404640558442171c09e854b04161c0402a822b01ee0b7c03bc82313d627a4061826a80ab003c105870104a63b440fa839f18e20d3a024c03d044200e40398023001e082c380813d049e0e7c12284bf042a1724411804913e20b7c5f1822b13b60d3a01ec887001e008c01c809f00ee01a409e8865166a29245a2841d15c218342a28b2305be00f45a980550df21c1457c81e706ee075c34a916704da032c62e405581ee208c02a89e901872e940298720807b003c09e85450cba1744127845316e21a7c5cf826d15f225fc368803c80d3003c175836b0826094c67d8069054a086c68484231a06052c0f381b50902433404782b305a62e3443e40778072047404f80230186221c01c811d013e008c09e8b69166a2d1420e8b230d2e151441182df00ed030e007813d06d6104c76882a505aa10fc1dd8887168a1074306882318a605da04fc00f0072221c524809f1c760c44011886500fe175c0648af915c20c1434f80951646030c0ff8055127a2d4c5f188150cba13546414095801e33ec034842300da0252064c00f09061f24625880321ca2792061cb3516462b8457c82df03fe0a6468a89a316a5027e00780230072219408e809f0622221c5b48a4916461a5c2eb80c315c2208c02a8f3107d2205432e859f049e03247968c8307be03b45b8848900da06c40448af88187175c01c811d13d633cc08889f117c6008c4328b69166a2c8c570869700aa045c5a9409f801e0bac1b5841319f63a5c152843f226a0f8404ac62f0a72175c0c280c30d1102360fa839f069d012610a8049104501de13689e8809315144f140398072008c03982c701261c142b6822b0442015c122869f04c61f444328055006e07ea01cc00f0072008c02b813d04de01dc024856d013614fc01b821d040e027c10e86f90e0a2bdc5758aef15e21a7c16f860d056e03dc232866106fd)) (q (ReplayFast.packedGroup 6 0x4b40048e92802301040be40098046042c55781ae800f008c004822103e2001c10a85c900220084105812101f234644f581f11386008c088810b081a0ec412180670f4607e2033c02302fe039c206810b022209145fa806381f606fa010c0110012008c01080090442001c10a85c90046004402b804301f2208c4f480530456091409e854504c600c40be4011800e08640318009043200441028301000e08540f880f9020227ac4f88cf317c61ce417e81f5020a0b4421681c50106304a008c023001207c434b810b040a001c10a82210022018c11580f9020227c44f48be3174a014c07781fb01a200a404981ff181a330c4348489067a03b4822402983ae042c082802880c7008c0858067080e071a008c111028e0d1404a400780c6008c08580090222001c2068121018e08ac07c81fb0022091407d8bf521ca03ca003c0070431018e003813d0431008651181fa802300240f8822104c6152c2e380f71a3201dc4f889e905c205cc1718be300a6379407e4007804200240088337048a07c411082630046042c0318043081a00dc11580f9038e07ec049854b0b8e03dc0ff800706ba1a146da82e105c61ec44f488b500a63792031c02302160084004801103e2088408882050276012c048822b05fa26dc4de8cf311ea03bc0fd83e9074a05ec0c28063059e119423a8331220207143aa81190516095404240918276012c02d801d82560072010c009002204f41028301004607c41108263004207ec2e3802d012603940928685029e08aa016c10b0732173c03681b5038e052415e83e68023015c011802d00ae008c0aa81cb002206d40c681bf02c602f2012c40b004901b608881c1009e1802033c02300bb33fc1f6812b01ce2b0408b400980ba043c004802300cb0444085817f081a039c0d88ac1023101760878009008a3b0c0508023027a0444085817f081a06c4560811901c6017413b8fbb0a2901760718023081a06c4121817f008a010c749813d00ba208c03287a110fa463c331825b013901964f88be313d6270c0ec92c080bb008c20681b10b821c3430c827d02710116443802300ae0ba457c8a49081a075c0638b23231e3cc45a987a106b9002610c805d00da0114004810f00ce18342a2888115fe2dbc52a8ae7009a2ddc34280071d2227ac0d581cf190201940558eb480bb0174036c06d0012043c02580230216220457f8b6f009a2ddc3428e9113d627c40e28cf317c6062473a837d08ca12242eb906880db170402280091d86043c02580230222042c4408aff15ce171c1f48b5902f6016c29f8185165201b4167806308ca39d44d48c17181a1e843f6827d02d20a1c08c808d8b1647bc0d8406382f6061408d810b20d216442498495010a0f9c00c8062808b043c00480a1008a0174761804b00ce220457f8b6f15ce01345bb86851d2227ac4f889e913e6073c0e48cf317c6014c67486bf1b021194235808d1bba2d6462280011f5619440cb8a14811b174402f906909120df2033c0ff169501764408170808b01141cc802300123b0c050810f024a3a4c41189eb13e233cc5f182030d7e11942e78102808b17041cc80230b9e05ec80681850386013c12a84090361002610c8179001201744408207021e2d2c57f8b6f14aa2b9c0268b590c1a3bfc03386850d2e11b423580d7019e27ac4f889e9012233cc6608be300a61b0414a8031187e011441e405d80460056046855d0216075c027805c8013165c0bc810f004600544408b4b15fe2dbc52a8ae7009a151434b85c9104627ac4f88cf3190242541358be31b564bb475a80d70156145c004879282f3008c087802d826a00b2062c10b030e102c301402d8046044401681a921ca0b3c3bd80fb018a0f9a092c10b07da2b040c4410f8276043c01181110216041408ac17f01ce0452087c13b0046042c0828179021e081c0ed8881043201ec0e38ddd16de29545738b5916ee0b440d084071652359c07b862d13d227cc0be8ba500a633a4020871f024a07d470b410f804604ec0bc81050216076c05088810432071c5b78ae705a2101c2e48d67104627ac0878cf3091217440dc41db820a008c08581d7043200a603d82d10052069c6ab80c483af102412f81b08023008c082818d0216101c67f8d61002208b421f413b80460444085810502ea04ec0e9c1d30309072e2aa802302aa04440858105036a02240df81cb08f212b41f381c683ab1c048b2400f8b42003a0e9c41b001d0746219800e839710ac00740bd817a003a0e3cab5001d070e153800e837f07b400741bd8fa6003a0ddcab7001d06d6412800e8367312c00741b18c8a003a0d7ce2f001d0696177800e8347128c007419b84a6003a01ac035001d0666137800e831b0d0c007418991ce003a0c3c4ab001d060e214800e830347ec007417f9936003a042c085001d00fe01f800e82f73cb400740898112003a0bac3d7001d05ae231800e817702ec007416984fe003a00bc01709bd058611b800e82bb3c440074155a62a003a0a8cbcf001d0516117800e828344d4007413f9a12003a09dce97001d04be736800e825b32c4007407b80f6003a095c36b001d038e071800e82530bac00741278642003a08fc01703a90466193800e822f0ca400741158646003a088c2ed001d042e1e7800e820b0ddc00740fd8dfa291205fc00f011a) (ReplayFast.packedGroup 6 0x42546d592ed072215f2006c10b00b90016003800b002a000400787dd000e002400d816d0a8a050c0f286ff07021a5c29f80db0ba2012c00281b70162000c010819d1b860eac4db82e119e6270c6d58e7303b2119423584af001a125448b8153002500162e880db0a7e042c0eb80d103e6004c3488005092a069c037850320d1005600380090286002c000800f03ca1bfc1c086970fba059c00a81910a9600740ce816303fe00940db80b10006370c1d589b7137e0b8467989c3128236ac0ec847b090e0ffc06f40258a7e04440d48e6921ca18cc06282cf01a5005600380090286079437f810b02221a5c09a805b0b96046c2aa81b70162000c0ce817b1b8626dc67989c30d9239cc0ec81c508ca090c093858d21ca18bc161815b07ce10c429b8e66801f001c08581110fba00a403d81c70006069c0b383f1080e0f9c0ce800f02da00540c886430bc208ca00ac65b020a161c8a592e307ba04fa007c105021605d40e94001800e002c3ef800f002a07940128009000e1f740c8864302861bfc0b685450c1a1a5c0b38207047600b46db848d0066009c13c811317c63d7c000403387f207f45028232805b001c004801b03221f7432181430c1a08ec2a286970f661ed4013823504da044c15b899b135203d4236828d1b5602a2013c009000e190c30682e705ca00040179071026626344a6828c804b001c00a81e50016003c0b685450fbe050c34b87dd0042008e0ce83f703fe0102010c12b00750056003801b0012002c007816d0a8a18343ef81430d2e1f7408282d1002a0644321802101b2052c67882070f421ef411d81b700fa230417382e512fe27ec445807102ee027c1e18792802b001c0b687dd002a008431f8cf10b0e4b8c28380c08043001c2a281430d2e025c3d08cf0802b0b440828129016d003e00387df0016050c34b87dd02ce003c0c8854b002a079400e819d05ee0fdc1ad83a0803b012c00e40158016003c06e8026801f001c0b387df02861a5c3ee805b033a0bdc1fb800f03ca1bfc51b893d17c6370c60680b9036d003e02d81050065002e00380090036050c34b87dd004205b40118015036e02c40018025033a003c0f286ff1b8626dc5f18cf313860a4450686c91ce6067c0ec81c908d6090c00581b112f60fc45e28232801f00540858111020a0b4403d81c71e2e069c02483e7009e1c7c2c38c21001e17fc2e9816a804b00540858111025633fc26480e702b9008e003802102da050c34b87dd0fbe008c0ce82f707ee00940f281ff005a06442a180418c420e12016c00703fe050c37f83f7005a06dc00186211bf500b600381430dfe0fdc34b8167146e24f45f18c0d0f4214fc0f992fd026d009600387dd0fbe008c0ce83f705ee00840b681430d2e085c01281b70162000c0168191046a150c4e28a0b05f604c41c1819f1352091c12582490c96158c47d895f023e0c5c362402d8046177467892e30ba60302012c10503a20e5c0b740238036001c00487df004205b40a186970fba04ac01181b70162000c01281e50dfe017c0c882070a8603a4326864b01c226dc50481fd19d6429c2b1869b12be0b9c11a8289138a2f145ff40258256012402f8587004a03c427d802d1b46358404c402d8256012402785fe804b161c09580bb026d008e09581bd016607441cb80cb01a5008600381430fba02b40b381910042005401681b70162000c0f281250dfe06740ff8dc3136e26fc4e189410656121c12183f10361008600380ad0322059c2e787dd0fbe01640ce82f7004206dc0d6890d1416341c14c80a503c90086056805902c6173c1cc812f01e5007e121832a8037001c0e640098326001e00f801b000e075402b802300121be4088810b02fe10340d8809b01ce04640d28151021a382c1648e1a803f0024096802280370024003802300361c140968092803700240038023025a22046d24019804a006419a805500220d5c2ae814900d900660d3806080231aac0644009800e440c08e82c7001222042b880068013001c37e81f0800f006c020820b0442006410a85c904c6008c0088007021605fc09680210012039c0498823045606944f88be31fae0914354801f015e01143d0835d03f5011640a855f0301006e0118011027a001c088810b02fe103409681b10096010413b801901ce069408c8151008a0434705808f0116031c043844310fa006c037867f0cfa19e42718fcd212101160038023025a01140084019800e008c0968011081a06c4020827702fe042c09e8fbb0886057c00c801b029a02140a890e514ae01ba020c023002210340d8817f0216001c08880570082039c0d2811902a2382c086887d011e0b24369867f010e0cd492c40418022015c011840d036205fc09e80070082057c0c583350032006c0dd81e904ca02140a840418216044422186d3059e3924086811901c63a02008c2190022088402082150b92013407c882313d2014c4f88be3045608140038023025a0bf403380ef010207ea033c073017d01360048041800e026c10c40119102001c011812d009a086404d8171104627ac6408b4b15fe042c57380410c1a1514075857b165211940ff87110102324c0088b76808322040038023025a013410c809b02e2208c57f8ae7002a00245bb8b2903fe0334008c9e900a62e945a58a5516b2377400840218046))) (q (q (ReplayFast.packedGroup 5 0x50c00281b70f461a7c0ab800f027a002c0ce80c70fbe0bdc25f816d061615144db82fb02620fac1448e3f13f6091c236809f002d002e0828815014d00160078011001a005400c8003000e00040c886b503ca078409e800502da1f244028167040e002c085840d03ae03ec0ac400b8012006c0038003033a03dc1ad860d0a9607fc3ef800b1a2a1a8c3508939127a24fc64080b513ae23d46ae888f006230fc23884fd005e13cc27682bb0fad0066127800e802b001c008819d001a07940ff800f027a050c34b824f0322152c3e48805002a059c1ad80f70016042c0bf840d17ea039c0314015800e06740f281ff000e1f244028803027a152c0ce85d7031e05ec037816706b603dc005840d01f5003600a86a90019005600080070022003c0a1811d049e1f24009c0070012003c09e81910a962014082801302da081c30680150216045200ac003000e002434b876505ee0bec03489fb077605da009c805031e0222008c00105d1003e0008218801b001c0828160800b0004354807f0906175c06181b31dd2439407185948007000400381948003001c0008057000a15b404d800305ee042c0bf840d0362039c0d281511c1600e41324003800e00140cc81e5000215b40ce8003032204f404d8057036e0c2c49c829902cd0016003800100ae06dc34f813d000606442a5856d033a0014163816703ca03dc0ff835b00ca002e003819d0fbe0bdc68a894104e1001600380010ada04f400181910a96050c02b81b70d3e02c41d7800503ca012c37f85d70a7e1c340bd810702ca06142328475028209f41438289007e0514093808d05ed00161638000800700dc000c009000e00143ee80030322190c00681b70d3e00040cc81e5001605b430685450d6a01ac0ce81ff02ce081c791898d132232044a683ad05222f8c2bd851b01aa11c2001c00500020204001400d80060004354877502461ef406480c48007001c00587df000a00043ee80030322190c006807d00d60bda006c0070002001400580030eea1aa43ee81910c8605b42a287df0e2201ac6bc80110306067417b814100de0fdc01a835302ce081c6864003800e002400d8005001605b42a287df00021f7400681b70162000c34f807905ee0bec04b827313f619244e2809f00e9003601580008017026c0004005801a0014000810b02221c4400c4005800e1f7c002819100021f740cc81e5001606dc34f800d02da150c01180a3000100360ee8000801704240004005819a000600387dd001600040078015000a001c00481910c8605b430681430a8a079437f8697001a06740b382071e4603dc089898d05c20b8c6798c81129a) (ReplayFast.packedGroup 3 0x1e8c34f828f181a0bdc4db840d0362270c00f40118002001c007800b001a04740a18217020a004c008811102163c5c41c40118002001c0048003001a003c09e800b0322152c08e8143000a06dc3d1869f02ae1f7c17b82fb04e604c41f589fb138a092c123809f060e12f400b400d800600040048007001e04f400581910a96047400281b70f461a7c0ab804303361f7c0fa82ab136e27f44e1823f013e0b9c1728378801700040048003000e002c0f2811d028600140db87a30d3e055c007813d001a067460689b7018e33cc4fe89c30fbe1b2404f92350392154c1bc400da02a003a005c0030002001c0048217023a)) (q (ReplayFast.packedGroup 2 0x1e8c34f8157027a00440f281e1181a07fc4db89bf1282004c3fe854b061606442cf80c702ce03b43ef835b1a29004600080070012055c09681a300a20bdc1dd816d0a8a1834139803c801b00040078047001700240038001000a06dc0ab800f027a047400581910a960034009801103c9004e0018007033a) (ReplayFast.packedGroup 0 0xf000a002c00680090002000c003819d036e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462266 : (runProg 6 (evenMask 217) (s2462266,get4 s2462266 0) p2462266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h51 h58 h59 h64 h76 h96 h100 h112 h115 h122 h125
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462266 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2936 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u51 Z913 51),Z3876,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1555 u32 32),(R Z2325 u125 125)⟩,⟨⟨(R u71 Z302 71),(R u64 Z3265 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1097 70),Z3966,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1731 100),(R u112 Z2472 112)⟩,⟨⟨Z513,Z3500,Z513,Z513⟩,⟨Z1270,Z4048,Z1270,Z1270⟩,(R u70 Z1947 70),(R u51 Z2652 51)⟩,⟨⟨(R u7 Z701 7),Z3708,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1428,Z4166,Z1428,Z1428⟩,(R Z2142 u58 58),Z2786⟩⟩,⟨⟨⟨Z35,(R u64 Z3071 64),Z35,Z35⟩,⟨Z972,(R Z3903 u76 76),Z972,Z972⟩,Z1576,(R u112 Z2358 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3333,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1130 7),Z3984,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1833 100),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z550,Z3546,Z550,Z550⟩,⟨(R Z1317 u122 122),Z4072,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1999 71),(R u100 Z2693 100)⟩,⟨⟨Z739,Z3749,Z739,Z739⟩,Z1457,Z2185,Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3117 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1003,Z3925,Z1003,Z1003⟩,(R (R u96 Z1636 96) u128 128),Z2393⟩,⟨⟨(R u65 Z408 65),Z3385,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u96 Z1191 96),Z4008,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1869,(R Z2563 u58 58)⟩,⟨⟨Z616,Z3579,Z616,Z616⟩,⟨Z1349,Z4116,Z1349,Z1349⟩,Z2064,Z2736⟩,⟨⟨(R u65 Z837 65),Z3801,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1488,Z2223,Z2841⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3209 u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1048,(R Z3944 u76 76),Z1048,Z1048⟩,(R u65 Z1684 65),(R u112 Z2416 112)⟩,⟨⟨Z457,Z3439,Z457,Z457⟩,⟨(R u57 Z1231 57),(R Z4028 u76 76),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1903 u69 69),(R u51 Z2597 51)⟩,⟨⟨(R u70 Z664 70),Z3632,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1389,Z4137,Z1389,Z1389⟩,(R u121 Z2106 121),Z2761⟩,⟨⟨Z880,Z3839,Z880,Z880⟩,(R u96 Z1518 96),Z2278,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2943 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,Z3882,Z926,Z926⟩,(R u96 Z1562 96),Z2329⟩,⟨⟨(R u71 Z310 71),(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1103 70),Z3972,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R Z522 u76 76),Z3509,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1283,Z4054,Z1283,Z1283⟩,Z1952,Z2660⟩,⟨⟨Z709,Z3715,Z709,Z709⟩,Z1436,Z2158,Z2791⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3098,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z976,Z3907,Z976,Z976⟩,(R u96 Z1614 96),Z2362⟩,⟨⟨(R u1 Z373 1),Z3341,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1146 71),Z3988,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1839 100),(R u121 Z2519 121)⟩,⟨⟨Z580,Z3559,Z580,Z580⟩,⟨(R Z1321 u122 122),Z4076,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2004 71),Z2704⟩,⟨⟨(R u1 Z798 1),Z3775,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1466,(R Z2195 u59 59),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u57 Z3124 57),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1019,Z3931,Z1019,Z1019⟩,Z1640,Z2398⟩,⟨⟨Z417,Z3403,Z417,Z417⟩,⟨(R u96 Z1198 96),Z4012,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1879,Z2568⟩,⟨⟨Z625,Z3593,Z625,Z625⟩,⟨Z1370,Z4121,Z1370,Z1370⟩,(R u57 Z2074 57),Z2745⟩,⟨⟨Z849,Z3809,Z849,Z849⟩,Z1500,Z2239,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u64 Z3220 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),Z3948,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1699,Z2421⟩,⟨⟨(R Z471 u76 76),Z3454,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨Z1237,Z4032,Z1237,Z1237⟩,(R u6 Z1914 6),(R u51 Z2610 51)⟩,⟨⟨(R u70 Z673 70),Z3642,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1400 u32 32),Z4149,(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2118,Z2766⟩,⟨⟨Z889,Z3858,Z889,Z889⟩,(R u96 Z1523 96),Z2292,(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3028 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z948 u115 115),Z3895,(R Z948 u115 115),(R Z948 u115 115)⟩,(R u96 Z1566 96),Z2337⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3320,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1116 7),Z3976,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1773 100),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z533,Z3515,Z533,Z533⟩,⟨(R Z1293 u58 58),Z4060,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1976 7),(R u100 Z2685 100)⟩,⟨⟨(R u71 Z721 71),Z3721,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1445,(R Z2167 u122 122),Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3102 u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z981,Z3911,Z981,Z981⟩,(R u96 Z1619 96),(R u112 Z2367 112)⟩,⟨⟨(R u1 Z382 1),Z3372,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1153 71),Z3996,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1848 100),(R u121 Z2532 121)⟩,⟨⟨Z592,Z3568,Z592,Z592⟩,⟨Z1334,Z4083,Z1334,Z1334⟩,Z2040,Z2721⟩,⟨⟨(R u1 Z809 1),Z3782,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1476 u125 125),Z2209,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u64 Z3173 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1032,Z3935,Z1032,Z1032⟩,(R u1 Z1653 1),(R Z2406 u48 48)⟩,⟨⟨Z428,Z3424,Z428,Z428⟩,⟨(R u96 Z1207 96),(R Z4016 u76 76),(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1884,Z2580⟩,⟨⟨Z633,Z3599,Z633,Z633⟩,⟨Z1374,Z4127,Z1374,Z1374⟩,(R u57 Z2081 57),(R Z2751 u125 125)⟩,⟨⟨Z860,Z3823,Z860,Z860⟩,(R u96 Z1509 96),(R u112 (R u100 Z2254 100) 112),Z2859⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3255,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1074 6),Z3952,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1716 u36 36),Z2427⟩,⟨⟨Z478,Z3471,Z478,Z478⟩,⟨(R u121 Z1252 121),Z4038,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1924 6),(R u51 Z2617 51)⟩,⟨⟨(R u70 Z679 70),Z3661,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u96 Z1406 96),Z4158,(R u96 Z1406 96),(R u96 Z1406 96)⟩,Z2126,Z2776⟩,⟨⟨Z896,Z3862,Z896,Z896⟩,Z1534,Z2302,(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z3041 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,Z3899,Z954,Z954⟩,Z1571,(R Z2351 u48 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3324,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1124 7),(R Z3980 u76 76),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1798 u115 115),(R u57 Z2493 57)⟩,⟨⟨Z542,Z3522,Z542,Z542⟩,⟨Z1301,Z4066,Z1301,Z1301⟩,(R u71 Z1991 71),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z729 71),Z3735,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1453,Z2172,Z2802⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3110 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,Z3919,Z999,Z999⟩,(R u96 Z1627 96),Z2372⟩,⟨⟨(R u65 Z399 65),Z3378,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1163,Z4002,Z1163,Z1163⟩,Z1852,Z2548⟩,⟨⟨(R Z602 u5 5),Z3574,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1345 u59 59),Z4088,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u112 (R u100 Z2048 100) 112),Z2727⟩,⟨⟨(R u65 Z826 65),Z3787,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1480 u125 125),Z2219,Z2834⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1039,Z3940,Z1039,Z1039⟩,(R u65 Z1676 65),(R u112 Z2412 112)⟩,⟨⟨Z437,Z3433,Z437,Z437⟩,⟨(R u57 Z1223 57),(R Z4022 u76 76),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1892,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3611,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1379,Z4131,Z1379,Z1379⟩,(R u121 Z2098 121),Z2755⟩,⟨⟨Z872,Z3830,Z872,Z872⟩,Z1513,(R u112 Z2261 112),Z2886⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3259 u125 125) u128 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1089 70),Z3960,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1724,(R u112 Z2465 112)⟩,⟨⟨Z490,Z3488,Z490,Z490⟩,⟨(R u121 Z1260 121),Z4044,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1940 70),Z2647⟩,⟨⟨(R u7 Z694 7),Z3668,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 Z1414 96),Z4162,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2135,Z2782⟩,⟨⟨(R u51 Z902 51),Z3868,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1549,Z2311,(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2937 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u51 Z916 51),Z3877,(R u51 Z916 51),(R u51 Z916 51)⟩,(R Z1558 u32 32),(R Z2326 u125 125)⟩,⟨⟨(R u71 Z303 71),(R u64 Z3266 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1099 70),Z3969,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1733 100),(R u112 Z2474 112)⟩,⟨⟨Z516,Z3501,Z516,Z516⟩,⟨Z1271,Z4049,Z1271,Z1271⟩,(R u70 Z1949 70),(R u51 Z2654 51)⟩,⟨⟨(R u7 Z703 7),Z3710,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1430,Z4167,Z1430,Z1430⟩,(R Z2143 u58 58),Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3076 u58 58) u59 59),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z973,(R Z3904 u76 76),Z973,Z973⟩,Z1578,(R u112 Z2359 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3335,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1139 71),Z3985,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1836 100),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z551,Z3547,Z551,Z551⟩,⟨(R Z1318 u122 122),Z4073,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2000 71),(R Z2695 u115 115)⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3756,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1460,(R Z2191 u59 59),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3118 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1004,Z3926,Z1004,Z1004⟩,(R (R u96 Z1637 96) u128 128),Z2394⟩,⟨⟨(R u65 Z409 65),Z3386,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1193,Z4009,Z1193,Z1193⟩,(R Z1874 u5 5),(R Z2565 u58 58)⟩,⟨⟨Z618,Z3581,Z618,Z618⟩,⟨Z1365,Z4118,Z1365,Z1365⟩,(R u57 Z2067 57),Z2738⟩,⟨⟨Z840,Z3803,Z840,Z840⟩,Z1490,Z2226,Z2846⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3210 u122 122) u128 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1051 u69 69),Z3945,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1687,(R u112 Z2418 112)⟩,⟨⟨Z466,Z3441,Z466,Z466⟩,⟨(R u57 Z1232 57),(R Z4029 u76 76),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1904 u69 69),(R u51 Z2598 51)⟩,⟨⟨(R u70 Z667 70),Z3633,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1390,Z4138,Z1390,Z1390⟩,(R u121 Z2107 121),Z2762⟩,⟨⟨Z882,Z3840,Z882,Z882⟩,(R u96 Z1519 96),Z2283,Z2895⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2944 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z929,Z3883,Z929,Z929⟩,(R u96 Z1563 96),Z2334⟩,⟨⟨(R u71 Z311 71),Z3317,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z3973,Z1105,Z1105⟩,(R u51 Z1760 51),(R u112 Z2483 112)⟩,⟨⟨(R Z524 u76 76),Z3510,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1290,Z4056,Z1290,Z1290⟩,Z1958,Z2662⟩,⟨⟨(R u71 Z714 71),Z3716,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1439,Z2161,Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3099 u122 122) u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z977,Z3908,Z977,Z977⟩,(R u96 Z1615 96),Z2363⟩,⟨⟨(R u1 Z376 1),Z3351,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1148 71),Z3993,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1842 100),(R u121 Z2522 121)⟩,⟨⟨Z583,Z3563,Z583,Z583⟩,⟨Z1322,Z4079,Z1322,Z1322⟩,Z2005,Z2706⟩,⟨⟨(R u1 Z800 1),Z3776,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1468,(R Z2196 u59 59),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3158,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1022,Z3932,Z1022,Z1022⟩,(R u1 Z1644 1),Z2399⟩,⟨⟨Z421,Z3408,Z421,Z421⟩,⟨(R u96 Z1200 96),Z4013,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1880,Z2570⟩,⟨⟨(R Z627 u69 69),Z3595,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1371,Z4122,Z1371,Z1371⟩,(R u57 Z2076 57),(R Z2747 u125 125)⟩,⟨⟨Z854,Z3816,Z854,Z854⟩,(R Z1502 u32 32),(R u112 Z2250 112),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u64 Z3221 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z3949,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1701,Z2422⟩,⟨⟨(R Z473 u76 76),Z3465,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u121 Z1246 121),Z4033,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1915 6),(R u51 Z2613 51)⟩,⟨⟨(R u70 Z674 70),Z3644,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u96 Z1402 96),Z4150,(R u96 Z1402 96),(R u96 Z1402 96)⟩,Z2119,Z2767⟩,⟨⟨Z892,Z3859,Z892,Z892⟩,Z1525,Z2297,(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3029 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z949 u115 115),Z3896,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u96 Z1567 96),Z2339⟩,⟨⟨Z315,Z3321,Z315,Z315⟩,⟨(R u7 Z1118 7),Z3977,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1774 100),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z534,Z3517,Z534,Z534⟩,⟨(R Z1294 u58 58),Z4061,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1977 7),Z2686⟩,⟨⟨(R u71 Z723 71),Z3722,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1448,(R Z2168 u122 122),Z2797⟩⟩,⟨⟨⟨Z88,(R Z3103 u128 128),Z88,Z88⟩,⟨Z984,Z3912,Z984,Z984⟩,(R u96 Z1621 96),(R u112 Z2368 112)⟩,⟨⟨(R u1 Z385 1),Z3373,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1155 71),Z3997,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1849 100),(R Z2537 u115 115)⟩,⟨⟨Z596,Z3569,Z596,Z596⟩,⟨Z1336,Z4085,Z1336,Z1336⟩,(R u112 (R u100 Z2042 100) 112),Z2722⟩,⟨⟨Z814,Z3783,Z814,Z814⟩,(R Z1477 u125 125),Z2214,(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u64 Z3174 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1034,Z3936,Z1034,Z1034⟩,Z1661,(R u112 Z2409 112)⟩,⟨⟨Z431,Z3425,Z431,Z431⟩,⟨Z1212,(R Z4017 u76 76),Z1212,Z1212⟩,Z1886,Z2583⟩,⟨⟨(R u6 Z638 6),Z3602,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1375,Z4128,Z1375,Z1375⟩,(R u57 Z2083 57),(R Z2752 u125 125)⟩,⟨⟨Z863,Z3825,Z863,Z863⟩,(R u96 Z1510 96),(R u112 Z2255 112),(R u64 Z2868 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3256,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1076 6),Z3957,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1720 100),Z2434⟩,⟨⟨Z480,Z3477,Z480,Z480⟩,⟨(R u121 Z1255 121),Z4039,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1925 6),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z682,Z3663,Z682,Z682⟩,⟨(R u96 Z1408 96),Z4159,(R u96 Z1408 96),(R u96 Z1408 96)⟩,Z2128,Z2777⟩,⟨⟨Z897,Z3863,Z897,Z897⟩,Z1545,Z2304,(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3050 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z955,Z3900,Z955,Z955⟩,Z1572,(R Z2353 u48 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3327,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1126 7),Z3981,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1826 100),(R u57 Z2496 57)⟩,⟨⟨Z545,Z3524,Z545,Z545⟩,⟨Z1303,Z4067,Z1303,Z1303⟩,(R u71 Z1993 71),(R u100 Z2690 100)⟩,⟨⟨(R u71 Z730 71),Z3737,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1454,Z2179,Z2803⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3111 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1000,Z3920,Z1000,Z1000⟩,(R u96 Z1630 96),Z2374⟩,⟨⟨(R u65 Z402 65),Z3380,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1170,Z4005,Z1170,Z1170⟩,Z1854,Z2557⟩,⟨⟨Z609,Z3575,Z609,Z609⟩,⟨(R Z1346 u59 59),Z4089,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u100 Z2049 100),Z2729⟩,⟨⟨(R u65 Z828 65),Z3789,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1481,Z2220,Z2835⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1041,Z3941,Z1041,Z1041⟩,(R u65 Z1679 65),(R u112 Z2413 112)⟩,⟨⟨Z440,Z3434,Z440,Z440⟩,⟨(R u57 Z1225 57),(R Z4023 u76 76),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1895,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3613,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1383,Z4133,Z1383,Z1383⟩,(R u121 Z2100 121),Z2758⟩,⟨⟨Z873,Z3833,Z873,Z873⟩,Z1514,(R u100 Z2263 100),Z2888⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3260 u125 125) u128 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1091 70),Z3961,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1725,(R u112 Z2466 112)⟩,⟨⟨Z493,Z3489,Z493,Z493⟩,⟨(R u121 Z1261 121),Z4045,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1941 70),(R u51 Z2648 51)⟩,⟨⟨(R u7 Z695 7),Z3670,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1416,Z4163,Z1416,Z1416⟩,(R Z2138 u58 58),Z2783⟩,⟨⟨Z903,Z3873,Z903,Z903⟩,Z1550,Z2315,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2938 121),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z919,Z3880,Z919,Z919⟩,(R Z1559 u32 32),(R Z2327 u125 125)⟩,⟨⟨(R u71 Z308 71),(R u64 Z3269 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z3970,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1736,(R u112 Z2476 112)⟩,⟨⟨Z519,Z3505,Z519,Z519⟩,⟨Z1272,Z4052,Z1272,Z1272⟩,(R u70 Z1950 70),(R u51 Z2656 51)⟩,⟨⟨(R u7 Z704 7),Z3712,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1431,Z2154,Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3087,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z974,Z3905,Z974,Z974⟩,Z1579,Z2360⟩,⟨⟨Z368,Z3337,Z368,Z368⟩,⟨(R u71 Z1142 71),Z3986,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1837 100),(R u57 Z2505 57)⟩,⟨⟨Z552,Z3551,Z552,Z552⟩,⟨(R Z1319 u122 122),Z4074,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2002 71),Z2700⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z3757,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,Z1462,(R Z2193 u59 59),Z2808⟩⟩,⟨⟨⟨Z141,(R u57 Z3122 57),Z141,Z141⟩,⟨Z1008,Z3929,Z1008,Z1008⟩,(R (R u96 Z1638 96) u128 128),Z2395⟩,⟨⟨(R u65 Z411 65),Z3388,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u96 Z1194 96),Z4010,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1875 u5 5),(R Z2566 u58 58)⟩,⟨⟨Z619,Z3589,Z619,Z619⟩,⟨Z1366,Z4119,Z1366,Z1366⟩,(R u57 Z2070 57),Z2739⟩,⟨⟨Z845,Z3805,Z845,Z845⟩,Z1491,Z2227,Z2847⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3211,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1053 u69 69),Z3946,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1693,Z2419⟩,⟨⟨(R Z468 u76 76),Z3443,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1234 57),(R Z4030 u76 76),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,(R u51 Z2601 51)⟩,⟨⟨(R u70 Z668 70),Z3635,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1391,Z4139,Z1391,Z1391⟩,(R u121 Z2109 121),Z2764⟩,⟨⟨Z884,Z3841,Z884,Z884⟩,(R u96 Z1520 96),Z2287,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z3884,Z935,Z935⟩,(R u96 Z1564 96),Z2335⟩,⟨⟨(R u71 Z312 71),Z3318,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z3974,Z1110,Z1110⟩,(R u51 Z1763 51),(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R Z525 u76 76),Z3512,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R Z1291 u58 58),Z4058,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1971 7),Z2665⟩,⟨⟨(R u71 Z717 71),Z3718,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1440,(R Z2164 u122 122),Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3100 u122 122) u128 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,Z3909,Z978,Z978⟩,(R u96 Z1616 96),Z2365⟩,⟨⟨(R u1 Z377 1),Z3352,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1150 71),Z3994,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1846 100),(R u121 Z2523 121)⟩,⟨⟨Z586,Z3564,Z586,Z586⟩,⟨Z1328,Z4080,Z1328,Z1328⟩,Z2011,Z2707⟩,⟨⟨(R u1 Z802 1),Z3778,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1471,Z2200,(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u64 Z3160 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1025 u5 5),Z3933,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1647 1),Z2401⟩,⟨⟨Z424,Z3410,Z424,Z424⟩,⟨Z1202,Z4014,Z1202,Z1202⟩,Z1881,Z2571⟩,⟨⟨(R Z628 u69 69),Z3596,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1372,Z4123,Z1372,Z1372⟩,(R u57 Z2078 57),(R Z2748 u125 125)⟩,⟨⟨Z856,Z3817,Z856,Z856⟩,(R Z1505 u32 32),(R u100 Z2251 100),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3237 u59 59),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1065 6),Z3950,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1710,Z2424⟩,⟨⟨Z474,Z3469,Z474,Z474⟩,⟨(R u121 Z1249 121),Z4034,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1918 6),(R (R u51 Z2615 51) u59 59)⟩,⟨⟨(R u70 Z676 70),Z3645,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1403,Z4151,Z1403,Z1403⟩,Z2121,Z2770⟩,⟨⟨Z894,Z3860,Z894,Z894⟩,Z1526,Z2299,(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z3037 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z950 u115 115),Z3897,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u96 Z1569 96),Z2346⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3322,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1120 7),Z3978,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1777 100),Z2488⟩,⟨⟨Z536,Z3519,Z536,Z536⟩,⟨(R Z1295 u58 58),Z4062,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1978 7),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z726 71),Z3724,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1450,(R Z2169 u122 122),Z2800⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3104 u122 122) u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,Z3917,Z986,Z986⟩,(R u96 Z1624 96),(R u112 Z2369 112)⟩,⟨⟨Z391,Z3375,Z391,Z391⟩,⟨(R u71 Z1156 71),Z3998,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1850 100),Z2541⟩,⟨⟨Z599,Z3570,Z599,Z599⟩,⟨Z1339,Z4086,Z1339,Z1339⟩,(R u100 Z2043 100),Z2725⟩,⟨⟨(R u65 Z821 65),Z3784,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1478 u125 125),Z2217,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3183 u58 58),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1035,Z3937,Z1035,Z1035⟩,(R u65 Z1670 65),(R u112 Z2410 112)⟩,⟨⟨Z433,Z3427,Z433,Z433⟩,⟨Z1216,(R Z4018 u76 76),Z1216,Z1216⟩,Z1889,Z2586⟩,⟨⟨(R u6 Z647 6),Z3609,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1377,Z4129,Z1377,Z1377⟩,(R u121 Z2093 121),Z2753⟩,⟨⟨Z866,Z3828,Z866,Z866⟩,(R u96 Z1511 96),(R u100 Z2257 100),(R u64 Z2874 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3257,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z3958,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1721 100),(R u112 Z2462 112)⟩,⟨⟨Z481,Z3479,Z481,Z481⟩,⟨(R u121 Z1257 121),Z4041,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1935 70),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z686,Z3665,Z686,Z686⟩,⟨Z1410,Z4160,Z1410,Z1410⟩,Z2130,Z2780⟩,⟨⟨Z898,Z3864,Z898,Z898⟩,Z1546,Z2306,(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,Z3901,Z958,Z958⟩,Z1573,(R u112 Z2356 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3328,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),Z3982,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1828 100),(R u57 Z2497 57)⟩,⟨⟨Z548,Z3525,Z548,Z548⟩,⟨Z1309,Z4068,Z1309,Z1309⟩,(R u71 Z1994 71),Z2691⟩,⟨⟨(R u71 Z732 71),Z3739,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1455,Z2181,Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3112 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1001,Z3921,Z1001,Z1001⟩,(R u96 Z1634 96),Z2380⟩,⟨⟨(R u65 Z403 65),Z3382,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1184 u32 32),Z4006,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1860,Z2560⟩,⟨⟨Z610,Z3577,Z610,Z610⟩,⟨(R Z1347 u59 59),Z4113,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u112 Z2051 112),Z2730⟩,⟨⟨(R u65 Z830 65),Z3791,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1486,Z2221,Z2836⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1043,Z3942,Z1043,Z1043⟩,(R u65 Z1681 65),(R u112 Z2414 112)⟩,⟨⟨Z453,Z3436,Z453,Z453⟩,⟨(R u57 Z1226 57),(R Z4025 u76 76),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1900 u69 69),(R Z2592 u122 122)⟩,⟨⟨Z656,Z3620,Z656,Z656⟩,⟨Z1384,Z4135,Z1384,Z1384⟩,(R u121 Z2102 121),Z2759⟩,⟨⟨Z875,Z3835,Z875,Z875⟩,Z1516,(R u112 (R u100 Z2266 100) 112),Z2889⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3261 u125 125) u128 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1093 70),Z3962,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1727,(R u112 Z2468 112)⟩,⟨⟨Z495,Z3491,Z495,Z495⟩,⟨Z1263,Z4046,Z1263,Z1263⟩,(R u70 Z1944 70),(R u51 Z2649 51)⟩,⟨⟨(R u7 Z697 7),Z3689,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u96 Z1419 96),Z4164,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R Z2140 u58 58),Z2784⟩,⟨⟨(R u51 Z905 51),Z3874,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1552,Z2317,(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2942 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,Z3881,Z925,Z925⟩,(R u96 Z1561 96),(R Z2328 u125 125)⟩,⟨⟨(R u71 Z309 71),(R u64 Z3275 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1102 70),Z3971,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1744,(R u112 Z2479 112)⟩,⟨⟨(R Z521 u76 76),Z3508,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1277,Z4053,Z1277,Z1277⟩,(R u70 Z1951 70),Z2658⟩,⟨⟨(R u7 Z706 7),Z3713,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1434,Z2156,Z2790⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3088,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z975,Z3906,Z975,Z975⟩,Z1586,Z2361⟩,⟨⟨(R u1 Z370 1),Z3339,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1144 71),Z3987,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1838 100),(R u57 Z2506 57)⟩,⟨⟨Z553,Z3555,Z553,Z553⟩,⟨(R Z1320 u122 122),Z4075,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2003 71),Z2703⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z3763,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,Z1465,(R Z2194 u59 59),(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u57 Z3123 57),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1013,Z3930,Z1013,Z1013⟩,(R (R u96 Z1639 96) u128 128),Z2396⟩,⟨⟨(R u65 Z412 65),Z3390,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1196,Z4011,Z1196,Z1196⟩,(R Z1876 u5 5),(R Z2567 u58 58)⟩,⟨⟨Z622,Z3591,Z622,Z622⟩,⟨Z1369,Z4120,Z1369,Z1369⟩,(R u57 Z2072 57),Z2742⟩,⟨⟨Z847,Z3806,Z847,Z847⟩,Z1499,Z2233,(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u64 Z3219 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1057,Z3947,Z1057,Z1057⟩,Z1698,Z2420⟩,⟨⟨(R Z469 u76 76),Z3446,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1235 57),(R Z4031 u76 76),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1912 6),(R u51 Z2604 51)⟩,⟨⟨(R u70 Z670 70),Z3641,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1395,Z4148,Z1395,Z1395⟩,Z2117,Z2765⟩,⟨⟨Z886,Z3854,Z886,Z886⟩,(R u96 Z1522 96),Z2289,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3026 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z947 u115 115),Z3887,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u96 Z1565 96),Z2336⟩,⟨⟨(R u71 Z313 71),Z3319,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1113 7),Z3975,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1768 u36 36),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z529,Z3514,Z529,Z529⟩,⟨(R Z1292 u58 58),Z4059,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1973 7),Z2684⟩,⟨⟨(R u71 Z720 71),Z3719,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1444,(R Z2166 u122 122),Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3101 u122 122) u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z3910,Z979,Z979⟩,(R u96 Z1618 96),(R u112 Z2366 112)⟩,⟨⟨(R u1 Z379 1),Z3353,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1152 71),Z3995,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1847 100),(R u121 Z2531 121)⟩,⟨⟨Z590,Z3566,Z590,Z590⟩,⟨Z1330,Z4081,Z1330,Z1330⟩,(R (R Z2033 u36 36) u48 48),Z2719⟩,⟨⟨(R u1 Z804 1),Z3780,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1475,Z2203,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u64 Z3172 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1027 u5 5),Z3934,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1649 1),(R Z2404 u48 48)⟩,⟨⟨Z425,Z3422,Z425,Z425⟩,⟨(R u96 Z1204 96),(R Z4015 u76 76),(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1883,Z2579⟩,⟨⟨(R Z632 u69 69),Z3598,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1373,Z4125,Z1373,Z1373⟩,(R u57 Z2080 57),(R Z2750 u125 125)⟩,⟨⟨Z858,Z3821,Z858,Z858⟩,(R u96 Z1508 96),Z2252,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3254,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1071 6),Z3951,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1715 u36 36),Z2425⟩,⟨⟨Z477,Z3470,Z477,Z477⟩,⟨(R u121 Z1251 121),Z4037,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1923 6),(R (R u51 Z2616 51) u59 59)⟩,⟨⟨(R u70 Z677 70),Z3651,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1405,Z4152,Z1405,Z1405⟩,Z2122,Z2771⟩,⟨⟨Z895,Z3861,Z895,Z895⟩,Z1532,Z2301,(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z3038 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,Z3898,Z951,Z951⟩,(R u96 Z1570 96),Z2348⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3323,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1122 7),(R Z3979 u76 76),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1783,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z537,Z3521,Z537,Z537⟩,⟨Z1296,Z4063,Z1296,Z1296⟩,(R u71 Z1988 71),Z2688⟩,⟨⟨(R u71 Z727 71),Z3733,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1451,Z2170,Z2801⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3106 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z998,Z3918,Z998,Z998⟩,(R u96 Z1625 96),(R u112 Z2371 112)⟩,⟨⟨(R u65 Z396 65),Z3376,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1158,Z4001,Z1158,Z1158⟩,(R u100 Z1851 100),Z2547⟩,⟨⟨(R Z601 u5 5),Z3572,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1344 u59 59),Z4087,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u112 Z2045 112),Z2726⟩,⟨⟨(R u65 Z824 65),Z3786,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1479 u125 125),Z2218,Z2830⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3204,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1037,Z3938,Z1037,Z1037⟩,(R u65 Z1673 65),(R u112 Z2411 112)⟩,⟨⟨Z434,Z3432,Z434,Z434⟩,⟨(R u57 Z1220 57),(R Z4021 u76 76),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1890,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3610,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1378,Z4130,Z1378,Z1378⟩,(R u121 Z2096 121),Z2754⟩,⟨⟨Z868,Z3829,Z868,Z868⟩,Z1512,(R u112 (R u100 Z2260 100) 112),Z2882⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3258 u125 125) u128 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1086 70),Z3959,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1722 100),(R u112 Z2463 112)⟩,⟨⟨Z484,Z3486,Z484,Z484⟩,⟨(R u121 Z1258 121),Z4043,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1938 70),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u7 Z691 7),Z3666,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u96 Z1412 96),Z4161,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2132,Z2781⟩,⟨⟨Z900,Z3866,Z900,Z900⟩,Z1547,Z2307,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 Z3069 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z961,Z3902,Z961,Z961⟩,Z1575,(R u112 Z2357 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3331,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),Z3983,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1831 100),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z549,Z3545,Z549,Z549⟩,⟨Z1312,Z4070,Z1312,Z1312⟩,(R u71 Z1997 71),(R u100 Z2692 100)⟩,⟨⟨Z735,Z3746,Z735,Z735⟩,Z1456,Z2183,Z2805⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3116 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1002,Z3922,Z1002,Z1002⟩,(R (R u96 Z1635 96) u128 128),Z2382⟩,⟨⟨(R u65 Z405 65),Z3384,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1187 u32 32),Z4007,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1866,(R Z2562 u58 58)⟩,⟨⟨Z612,Z3578,Z612,Z612⟩,⟨(R Z1348 u59 59),Z4114,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u112 (R u100 Z2054 100) 112),Z2733⟩,⟨⟨(R u65 Z832 65),Z3792,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1487,Z2222,Z2840⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3208 u125 125) u128 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1045,(R Z3943 u76 76),Z1045,Z1045⟩,(R u65 Z1682 65),(R u112 Z2415 112)⟩,⟨⟨Z454,Z3437,Z454,Z454⟩,⟨(R u57 Z1229 57),(R Z4027 u76 76),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1901 u69 69),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3629,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1385,Z4136,Z1385,Z1385⟩,(R u121 Z2104 121),Z2760⟩,⟨⟨Z876,Z3837,Z876,Z876⟩,Z1517,Z2276,Z2891⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3263 u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1095 70),Z3965,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1730 100),(R u112 Z2470 112)⟩,⟨⟨Z500,Z3496,Z500,Z500⟩,⟨Z1269,Z4047,Z1269,Z1269⟩,(R u70 Z1946 70),(R u51 Z2651 51)⟩,⟨⟨(R u7 Z700 7),Z3707,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1425 u76 76),Z4165,(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R Z2141 u58 58),Z2785⟩,⟨⟨(R u51 Z907 51),Z3875,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1553,(R Z2323 u125 125),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462266 ok2462266)
