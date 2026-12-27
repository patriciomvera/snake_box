import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2173217 : Store4 := (node (node (node (node (node (lf 286739) (lf 4228243499) (lf 7315497035) (lf 131407411994831)) (node (lf 819742003801809042) (lf 35737953558553) (lf 52232641470487) (lf 17248952545)) (node (lf 10671579287) (lf 69823216705567) (lf 140202833862863) (lf 3178845)) (node (lf 127005875364007) (lf 112713432342723) (lf 860201) (lf 126457259802696))) (node (node (lf 630813) (lf 1450033) (lf 15906611405) (lf 508967238281003056)) (node (lf 7969714099905612644488) (lf 101717107875993) (lf 5973401625) (lf 3244301)) (node (lf 10625756967207516225564) (lf 140200551866543) (lf 436899747296051232) (lf 105563317338136)) (node (lf 128104984289417) (lf 118210990497987) (lf 131407546245323) (lf 131956831289446))) (node (node (lf 1812127763) (lf 864788446912544936) (lf 14966972619) (lf 9445818463007429755056)) (node (lf 837756402579759250) (lf 104466222637210) (lf 14966939803) (lf 3178785)) (node (lf 6644129827) (lf 106115691421873) (lf 59380608024644) (lf 131952670539816)) (node (lf 129205167038635) (lf 3837283095438648967176) (lf 132507057873101) (lf 129205167038635))) (node (node (lf 47832447000599) (lf 279253966913945638) (lf 123709085573321) (lf 8523726910)) (node (lf 14832378013) (lf 12685107373) (lf 1826911) (lf 3350935)) (node (lf 30239321546787) (lf 9445602263833815416992) (lf 1071984270166769830) (lf 123157785346106)) (node (lf 7315365933) (lf 8560262142083443769480) (lf 61030076833839) (lf 7315365933)))) (node (node (node (lf 1597587) (lf 7449600047) (lf 6241755205) (lf 140203773452495)) (node (lf 1253401) (lf 4362543145) (lf 396364601467912214) (lf 1157564758318907584)) (node (lf 14966579351) (lf 106115691405495) (lf 14967038111) (lf 3318163)) (node (lf 26940786663461) (lf 13691846853) (lf 132506789404841) (lf 1884262))) (node (node (lf 1679517) (lf 62126769446953) (lf 5436465223) (lf 141303419363561)) (node (lf 1269787) (lf 101717040758936) (lf 5973286937) (lf 3211535)) (node (lf 106113677893785) (lf 7084410014100092207262) (lf 8302034753247350751392) (lf 126454038577176)) (node (lf 8560118005452542083208) (lf 127008023060679) (lf 130857723322538) (lf 139654083887216))) (node (node (lf 10403111059) (lf 483379) (lf 16040845519) (lf 6577340466)) (node (lf 4093878299) (lf 1548349) (lf 14765605018) (lf 3309863)) (node (lf 93469629776035) (lf 141300197744801) (lf 1892455) (lf 109963377180726)) (node (lf 129205167022243) (lf 119311039013063) (lf 16175177933) (lf 129205167022243))) (node (node (lf 10256632915856673923090) (lf 101717107859607) (lf 132505178579145) (lf 141304358756543)) (node (lf 1302559) (lf 864795044787617948) (lf 69825498701903) (lf 3293509)) (node (lf 56628540137507) (lf 5570601027) (lf 1908841) (lf 139650460008506)) (node (lf 15906218155) (lf 13893214411) (lf 69826438291503) (lf 15906218155)))) (node (node (node (lf 40134926082057) (lf 16040468655) (lf 14027432139) (lf 8855513644349823500462)) (node (lf 3246879172297385738248) (lf 466985) (lf 122060287959190) (lf 3219847)) (node (lf 35736342749209) (lf 106115691372719) (lf 140202699579551) (lf 3309935)) (node (lf 101716168335525) (lf 56630151028807) (lf 131957033582760) (lf 123159664394326))) (node (node (lf 1433759) (lf 97318524526761) (lf 6375989323) (lf 141303419347177)) (node (lf 10671595675) (lf 279256166205636650) (lf 123709622395033) (lf 3326223)) (node (lf 864779649745649816) (lf 9371810785588483047582) (lf 843875) (lf 100066832859176)) (node (lf 58827831894059) (lf 127008023109831) (lf 1941613) (lf 58827831894059))) (node (node (lf 1946361877) (lf 3691405347) (lf 62128917192783) (lf 17248919773)) (node (lf 6241361941) (lf 4094124077) (lf 191321264979996) (lf 3178801)) (node (lf 3020234789) (lf 141300197728417) (lf 495453140528414758) (lf 126456051843126)) (node (lf 1053944579064422562) (lf 128107132035269) (lf 62129856929895) (lf 1053944579064422562))) (node (node (lf 118207768879251) (lf 101167352037526) (lf 1080978823360118984) (lf 140754602934462)) (node (lf 2080595991) (lf 35738356244511) (lf 12913153249393488019486) (lf 3227975)) (node (lf 100616656707747) (lf 13356277955) (lf 7047274537) (lf 123158187999296)) (node (lf 15906349229) (lf 15772262603) (lf 132507192090831) (lf 15906349229)))) (node (node (node (lf 110512261243017) (lf 12819226791) (lf 14027432133) (lf 1974385)) (node (lf 119307817394327) (lf 4362543129) (lf 1777753) (lf 3178761)) (node (lf 53328528777241) (lf 140200686117023) (lf 436900847076180048) (lf 3219847)) (node (lf 101716168335497) (lf 12027664488512367419458) (lf 61030076801067) (lf 126458870415456))) (node (node (lf 1204243) (lf 106114751766697) (lf 14027448519) (lf 9445818464107210014896)) (node (lf 102815008776339) (lf 105016045559963) (lf 123159866572952) (lf 3277079)) (node (lf 2885984291) (lf 292768064666533920) (lf 7181492323) (lf 117659019165736)) (node (lf 102816082665643) (lf 1646665) (lf 7584194637) (lf 102816082665643))) (node (node (lf 1237015) (lf 30789681315860) (lf 62128917192777) (lf 140753327849660)) (node (lf 12684861595) (lf 11658630518499585654812) (lf 1810637) (lf 3326257)) (node (lf 11275640994) (lf 9445602264933595545776) (lf 128108608413863) (lf 105565599039546)) (node (lf 3288703013) (lf 128107668906121) (lf 62129856897071) (lf 3288703013))) (node (node (lf 100615985488019) (lf 4362543159) (lf 5839151123) (lf 17249067249)) (node (lf 10805829787) (lf 69823350956079) (lf 15101321375) (lf 3342667)) (node (lf 127005875314855) (lf 1613893) (lf 925801) (lf 139650862661696)) (node (lf 3288719399) (lf 15772246211) (lf 132507192058031) (lf 3288719399))))) (node (node (node (node (lf 548899) (lf 7449468971) (lf 5436448837) (lf 131407411994799)) (node (lf 963857191877664914) (lf 4362543159) (lf 47834326425623) (lf 17248952513)) (node (lf 12819095707) (lf 69823216672815) (lf 140202833862815) (lf 3195229)) (node (lf 1035923583082487970) (lf 112163609419970) (lf 7584161865) (lf 131954818023496))) (node (node (lf 630829) (lf 35737416622121) (lf 8707854109071898132676) (lf 508967238012370992)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 6510288969) (lf 3260685)) (node (lf 106113677910169) (lf 140200551866527) (lf 123709890961569) (lf 109961363914776)) (node (lf 6789194545579406164104) (lf 127007083520195) (lf 130307900137643) (lf 139653412798566))) (node (node (lf 5570224147) (lf 1080961229026328744) (lf 16040714443) (lf 811091)) (node (lf 1286173) (lf 855787295844155546) (lf 14899970250) (lf 3277089)) (node (lf 11208532131) (lf 106115691421857) (lf 59380608024612) (lf 139649252048936)) (node (lf 102816082649251) (lf 3837319124235667931144) (lf 132507057873069) (lf 102816082649251))) (node (node (lf 47830836371475) (lf 279253966913945622) (lf 132505178595529) (lf 8523595838)) (node (lf 12684861589) (lf 12685107357) (lf 53332690001999) (lf 3178821)) (node (lf 56627600613411) (lf 1597507) (lf 127558852591782) (lf 126456320278586)) (node (lf 11879686315) (lf 1663051) (lf 69826438324303) (lf 11879686315)))) (node (node (node (lf 1597603) (lf 11879702699) (lf 7315497029) (lf 140203773452463)) (node (lf 18143619768329) (lf 4362543129) (lf 423386749323493398) (lf 3162371)) (node (lf 14966841503) (lf 106115691405487) (lf 17114587343) (lf 3195245)) (node (lf 3837174995301750325284) (lf 1630279) (lf 128108608430249) (lf 1917034))) (node (node (lf 1679533) (lf 11215908654132681343016) (lf 6376005711) (lf 132507192074449)) (node (lf 32437539397651) (lf 105565532782744) (lf 123709622509769) (lf 3244303)) (node (lf 123705863938201) (lf 9371810785588751548590) (lf 9445746397716005191840) (lf 128653061865496)) (node (lf 8560118009301034123400) (lf 118211393151171) (lf 1071986469458493610) (lf 8560118009301034123400))) (node (node (lf 84672462880915) (lf 417827) (lf 8781650092566125297862) (lf 2105581)) (node (lf 4093911069) (lf 4362575931) (lf 14899822746) (lf 3195179)) (node (lf 1351717) (lf 106115557171361) (lf 61029808365607) (lf 1490998)) (node (lf 837765199746654370) (lf 128107132035271) (lf 16175177901) (lf 837765199746654370))) (node (node (lf 10256777031044749778962) (lf 105015642742935) (lf 132506252353741) (lf 140203773386943)) (node (lf 2214846491) (lf 1564735) (lf 69825498701855) (lf 3342661)) (node (lf 56628540203047) (lf 5033746499) (lf 7584161895) (lf 109964048269376)) (node (lf 12685025453) (lf 129206509478091) (lf 110620845065368920025317422) (lf 12685025453)))) (node (node (node (lf 145138219417609) (lf 11745452199) (lf 13758980293) (lf 9372026984762365821102)) (node (lf 3246879176145877778440) (lf 466969) (lf 118761685827734) (lf 3285391)) (node (lf 53328528793625) (lf 106115691372703) (lf 9371954918370892693662) (lf 3342703)) (node (lf 128104447402149) (lf 56630687899719) (lf 128108541313192) (lf 126458199326806))) (node (node (lf 1695903) (lf 132503030849709) (lf 6375989319) (lf 141303419314385)) (node (lf 102814874558611) (lf 279256166205636634) (lf 123159866687688) (lf 3178773)) (node (lf 1008894837821505688) (lf 9371806279240076607646) (lf 876643) (lf 102265856147496)) (node (lf 58827831861283) (lf 963883583378350274) (lf 7584194667) (lf 58827831861283))) (node (node (lf 1243008891927830546) (lf 4093943829) (lf 53331750395977) (lf 1941725)) (node (lf 6241624093) (lf 4094124061) (lf 15101305037) (lf 3211569)) (node (lf 335909) (lf 141300197695665) (lf 468430992672604198) (lf 128655075131446)) (node (lf 1417261) (lf 128107668906181) (lf 69826572574827) (lf 1417261))) (node (node (lf 100615985504407) (lf 855785096552431766) (lf 1080987069898670284) (lf 1153061708313116862)) (node (lf 6375596059) (lf 69823350956091) (lf 15101321431) (lf 3162443)) (node (lf 127004935774371) (lf 13624713411) (lf 62129454243913) (lf 126456722931776)) (node (lf 8707709976289488486564) (lf 13893198019) (lf 132507192090799) (lf 8707709976289488486564)))) (node (node (node (lf 13423018121) (lf 16040452263) (lf 14832771277) (lf 62129856946257)) (node (lf 119309428007061) (lf 3825541145) (lf 53332287348809) (lf 3227913)) (node (lf 53330676293661) (lf 105015911309487) (lf 436900847076180000) (lf 92369177608216)) (node (lf 128105521160359) (lf 12027736546106405347394) (lf 495455339820105802) (lf 128657893703776))) (node (node (lf 1543675923) (lf 132503030833321) (lf 14966989007) (lf 8892402629997261095088)) (node (lf 10671579283) (lf 103916399583387) (lf 14967087307) (lf 3162395)) (node (lf 2886000675) (lf 292768064666468384) (lf 6913024067) (lf 123156577386536)) (node (lf 129204361732267) (lf 44535120453701) (lf 7584194605) (lf 129204361732267))) (node (node (lf 30238247673875) (lf 32989107224596) (lf 12396644407632502292552) (lf 2089087)) (node (lf 14832345243) (lf 106115557187757) (lf 1810589) (lf 3178813)) (node (lf 11544076450) (lf 9445602264933595545760) (lf 131407143297191) (lf 109963645616186)) (node (lf 4094042157) (lf 7969930299079227113608) (lf 69826572574799) (lf 4094042157))) (node (node (lf 118208171532435) (lf 3825655833) (lf 1522263958621798418) (lf 17249067233)) (node (lf 10805829783) (lf 69823350956063) (lf 123710025162959) (lf 3178833)) (node (lf 100617059360931) (lf 4899512387) (lf 7584161865) (lf 1638472)) (node (lf 4228259887) (lf 1053955576194228418) (lf 140203907735759) (lf 4228259887))))) (node (node (node (node (lf 141841429446674) (lf 4228243495) (lf 6241787981) (lf 140203773485263)) (node (lf 963870386419859607) (lf 3825655849) (lf 423386749323591750) (lf 17248821441)) (node (lf 14966579355) (lf 69823216672799) (lf 14967038159) (lf 3277149)) (node (lf 1035927981531652258) (lf 13423386818) (lf 7584161833) (lf 1753174))) (node (node (lf 147339658756124) (lf 62126769446959) (lf 1695823) (lf 508966138500743216)) (node (lf 7969822190145161576584) (lf 105565532897448) (lf 53332287234073) (lf 3326221)) (node (lf 123705863954585) (lf 140200551833775) (lf 123709890896033) (lf 1245208)) (node (lf 8560118009301034123428) (lf 118211393167559) (lf 131407411765419) (lf 131957099724906))) (node (node (lf 10134659219) (lf 1080969475564880044) (lf 14966972615) (lf 811059)) (node (lf 2214830107) (lf 103366643761306) (lf 122060556288154) (lf 3162407)) (node (lf 11476967587) (lf 141300197744825) (lf 57181181870116) (lf 102266795671606)) (node (lf 129204361715875) (lf 3837319128084159971336) (lf 15906726093) (lf 129204361715875))) (node (node (lf 47832446984211) (lf 252231819058266134) (lf 132506252353743) (lf 69826371108926)) (node (lf 14832607389) (lf 12953559213) (lf 69825498701911) (lf 3195205)) (node (lf 56628003282983) (lf 4765294659) (lf 1071984270166769830) (lf 128655343566906)) (node (lf 11611234469) (lf 1486230763086635074) (lf 69826438324271) (lf 11611234469)))) (node (node (node (lf 13020446866) (lf 11879702695) (lf 7315628109) (lf 9372026984762366017742)) (node (lf 18143619751945) (lf 532537) (lf 122609976533143) (lf 3187075)) (node (lf 8191210140627843104918) (lf 106115691405471) (lf 17114587295) (lf 3342701)) (node (lf 3837174991453258285064) (lf 47833655337027) (lf 132506789159081) (lf 1966192))) (node (node (lf 13691617436) (lf 11216124826914795126824) (lf 7449747535) (lf 132507192074417)) (node (lf 1270031589472165906) (lf 1531963) (lf 123709622509721) (lf 3260687)) (node (lf 123708011454621) (lf 9371810785588751548574) (lf 9445746397716005126304) (lf 131951596797976)) (node (lf 8560118009301034107016) (lf 127007486173379) (lf 129758144315562) (lf 8560118009301034107016))) (node (node (lf 1220629) (lf 417811) (lf 1712209) (lf 2105565)) (node (lf 6241394717) (lf 35738222026797) (lf 1810525) (lf 3260715)) (node (lf 2751766563) (lf 141300197728441) (lf 61029808136231) (lf 117659958689846)) (node (lf 1053937981860438178) (lf 128107668906183) (lf 1080994218401956012) (lf 1053937981860438178))) (node (node (lf 10256777044239291965458) (lf 104465954168998) (lf 132506252353737) (lf 140754603065566)) (node (lf 4228128799) (lf 35738356244535) (lf 69825364418639) (lf 3162439)) (node (lf 10846928735012546469922) (lf 5570617411) (lf 860263) (lf 1572928)) (node (lf 12684992677) (lf 13758980291) (lf 132507192090855) (lf 12684992677)))) (node (node (node (lf 145140366901257) (lf 12819226795) (lf 14832738507) (lf 9372026984762097385646)) (node (lf 3246879176145877762056) (lf 35737953443865) (lf 999917878962077846) (lf 3326211)) (node (lf 53330676293663) (lf 140200686117047) (lf 1843297) (lf 3252619)) (node (lf 101716705222823) (lf 56630687883331) (lf 131957033337000) (lf 128657222615126))) (node (node (lf 1695919) (lf 106114751783081) (lf 7449862223) (lf 141303419314353)) (node (lf 10537361555) (lf 270248416591036442) (lf 123159866687640) (lf 3227925)) (node (lf 1008911880453079196) (lf 1581121) (lf 811075) (lf 105564391079976)) (node (lf 10994520702001000833058) (lf 1035941177416278210) (lf 7315742797) (lf 10994520702001000833058))) (node (node (lf 86321931657363) (lf 32989107339300) (lf 62127843418185) (lf 1941693)) (node (lf 10805813403) (lf 4362575917) (lf 1843421) (lf 3244337)) (node (lf 368677) (lf 141300197630113) (lf 495453140528185382) (lf 131953610063926)) (node (lf 3020251173) (lf 128106595131529) (lf 69826572574823) (lf 3020251173))) (node (node (lf 118208171548823) (lf 104465886920854) (lf 1080987069898670280) (lf 1153061708313116862)) (node (lf 6375596055) (lf 35738356211743) (lf 15101321423) (lf 3195211)) (node (lf 100617059377319) (lf 13624729795) (lf 7047274569) (lf 128655746220096)) (node (lf 1433647) (lf 129206509461699) (lf 140203907735783) (lf 1433647)))) (node (node (node (lf 13423149193) (lf 16040583343) (lf 14832738501) (lf 62129856946225)) (node (lf 119309428072601) (lf 106115288719529) (lf 6510288983) (lf 3178765)) (node (lf 53330676293657) (lf 105015911309471) (lf 436900847076114464) (lf 100065759117336)) (node (lf 128105521160357) (lf 12027736550504854511682) (lf 495455339820105770) (lf 131956428636256))) (node (node (lf 1812111379) (lf 132504104607917) (lf 16040730831) (lf 9445818464107209818288)) (node (lf 12550660251) (lf 105015911211163) (lf 14967087259) (lf 3195163)) (node (lf 3422871587) (lf 292768064398032928) (lf 6913024035) (lf 126455112319016)) (node (lf 102815948431523) (lf 44535120437257) (lf 13429734148749316948012) (lf 102815948431523))) (node (node (lf 47830433718291) (lf 1499191) (lf 12396716465226540220488) (lf 69826438225983)) (node (lf 10805813397) (lf 106115557187741) (lf 15101305037) (lf 3277117)) (node (lf 11544101029) (lf 9445602264933595480224) (lf 130857454854342) (lf 1523770)) (node (lf 7315267629) (lf 8560226109437932765320) (lf 69826572574767) (lf 7315267629))) (node (node (lf 118209782145171) (lf 466999) (lf 1761367) (lf 17249067201)) (node (lf 12819112095) (lf 69823216705591) (lf 140202833862871) (lf 3342673)) (node (lf 127005338427555) (lf 5167980613) (lf 7584161833) (lf 117661166649416)) (node (lf 7449485359) (lf 1679437) (lf 140203907735727) (lf 7449485359))))) (node (node (node (node (lf 1335443) (lf 7449468967) (lf 7315529805) (lf 140203773485231)) (node (lf 963870386419851410) (lf 3825655833) (lf 423386749323591702) (lf 141303419248833)) (node (lf 12819095703) (lf 96114251527134608856825886) (lf 17114587351) (lf 3277151)) (node (lf 1384489) (lf 13691822274) (lf 132506789404873) (lf 1835104))) (node (node (lf 1417373) (lf 62126769446957) (lf 5436465227) (lf 132507192107241)) (node (lf 7969822190145161560200) (lf 105565532897432) (lf 6510288921) (lf 3162383)) (node (lf 123708011454623) (lf 140200551833759) (lf 9445746397716005191888) (lf 117657945423896)) (node (lf 8560081976655523119240) (lf 127007486189767) (lf 130857723322570) (lf 139653681234026))) (node (node (lf 10403094675) (lf 450611) (lf 16040714439) (lf 679987)) (node (lf 1946378261) (lf 104466155389082) (lf 14899970202) (lf 3227943)) (node (lf 11476983971) (lf 141300197744817) (lf 59380607778852) (lf 105565330604086)) (node (lf 129205167055019) (lf 128106595147973) (lf 15906726061) (lf 129205167055019))) (node (node (lf 47832447049751) (lf 105015777091735) (lf 123709085556937) (lf 69826371108926)) (node (lf 8117414157133615939732) (lf 12953559197) (lf 53332690001951) (lf 3227973)) (node (lf 56628540153895) (lf 5033730115) (lf 130857387475110) (lf 131953878499386)) (node (lf 12684992683) (lf 1486246156383641666) (lf 69826438291535) (lf 12684992683)))) (node (node (node (lf 1122313) (lf 12819243183) (lf 3984911095072614334532) (lf 9372026984762366017710)) (node (lf 3246879176145877778452) (lf 3825541145) (lf 122060287959238) (lf 3195139)) (node (lf 1318945) (lf 140200686117051) (lf 140202699579599) (lf 3285391)) (node (lf 3837174995301750308872) (lf 56629748359235) (lf 131957033582792) (lf 2080894))) (node (node (lf 148439304618014) (lf 11216124835161333678124) (lf 5302214727) (lf 141303419363537)) (node (lf 102815008792731) (lf 34638710399019) (lf 119311441666201) (lf 3293455)) (node (lf 123708011454617) (lf 9371810785588751483038) (lf 9445746396616225063072) (lf 139648178307096)) (node (lf 1400875) (lf 127008023044291) (lf 130857655943338) (lf 1400875))) (node (node (lf 1677893651) (lf 3959873587) (lf 62127843434569) (lf 2105533)) (node (lf 4093878293) (lf 35738222026781) (lf 191321466445852) (lf 3309867)) (node (lf 303139) (lf 141300197728433) (lf 495453140528414790) (lf 123157516910646)) (node (lf 1053944578930204834) (lf 128106595147913) (lf 1957999) (lf 1053944578930204834))) (node (node (lf 100615582834835) (lf 104465954168982) (lf 1008921229322191048) (lf 140754603065534)) (node (lf 6375612447) (lf 35738356244527) (lf 69825364418591) (lf 3211591)) (node (lf 10847144907794660253730) (lf 6644359235) (lf 7047274569) (lf 117660629778496)) (node (lf 15906218149) (lf 129206375243971) (lf 140203907735787) (lf 15906218149)))) (node (node (node (lf 145140367032329) (lf 16040452267) (lf 15906480331) (lf 9372022478413690945710)) (node (lf 88520954929289) (lf 4362543145) (lf 122060220711062) (lf 3350935)) (node (lf 35736342732825) (lf 140200686117039) (lf 53332690051153) (lf 3187075)) (node (lf 128104984289447) (lf 56630687948871) (lf 1925227) (lf 131955757547606))) (node (node (lf 13825851550) (lf 132504104607919) (lf 14027448523) (lf 9445818464107210014928)) (node (lf 12550643867) (lf 279255615845777434) (lf 119311374549144) (lf 3227927)) (node (lf 2617548835) (lf 292768064666533936) (lf 811043) (lf 1376296)) (node (lf 10994736874783114616866) (lf 1035945575865442498) (lf 7315742765) (lf 10994736874783114616866))) (node (node (lf 10470203538) (lf 32989107339284) (lf 62128917192781) (lf 1810621)) (node (lf 10537361557) (lf 4362575901) (lf 15101304989) (lf 3309873)) (node (lf 95119098552483) (lf 7121298999747529801888) (lf 495452590436827174) (lf 139650191573046)) (node (lf 4094009387) (lf 128107668971721) (lf 62129856897103) (lf 4094009387))) (node (node (lf 118209782161559) (lf 1515577) (lf 5839151171) (lf 140203706269886)) (node (lf 6375858207) (lf 69823350956087) (lf 17114603743) (lf 3293515)) (node (lf 127005338443943) (lf 111063963566275) (lf 7047274537) (lf 131954281152576)) (node (lf 3288719403) (lf 15772278987) (lf 132507192058063) (lf 3288719403)))) (node (node (node (lf 368669) (lf 8781505959783715651750) (lf 15906480325) (lf 508967238281003088)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 5973401673) (lf 3195149)) (node (lf 10625612834976808796184) (lf 140200551866551) (lf 436900846807679008) (lf 102264782405656)) (node (lf 128105521225897) (lf 113812943986883) (lf 495454789460115498) (lf 128658296356966))) (node (node (lf 5570207763) (lf 132504104607913) (lf 13893198023) (lf 9445818464106941382832)) (node (lf 12550627475) (lf 104466222637226) (lf 14832722075) (lf 3277083)) (node (lf 6644097059) (lf 292766964886405152) (lf 7315431461) (lf 128654135607336)) (node (lf 129204227498147) (lf 3837319128084159971396) (lf 16175177963) (lf 129204227498147))) (node (node (lf 30238650343447) (lf 34638307581975) (lf 114912858317001) (lf 8523726942)) (node (lf 12684894365) (lf 12953559227) (lf 15101304989) (lf 3277119)) (node (lf 1368103) (lf 9445602264933327044768) (lf 130857454854310) (lf 117660227125306)) (node (lf 4094009381) (lf 8560262138234951729288) (lf 69826438324327) (lf 4094009381))) (node (node (lf 118209782210711) (lf 35737953558569) (lf 52232641470535) (lf 141304358904001)) (node (lf 14966595743) (lf 69823216705583) (lf 123710025162911) (lf 3277139)) (node (lf 127005875298467) (lf 1459208065542299714) (lf 860233) (lf 123158724870216)) (node (lf 3154468903) (lf 5167996997) (lf 140203773485287) (lf 3154468903))))))
set_option maxRecDepth 524288 in
private def p2173217 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x210403f8175006e1f5c3c7891b053a09b40b8884100fa00340ba807f006e05e43c485d50bbe1e343c583f510cf16fc2d3483d853a09b40bc87890ada0a7413681790f1201e43c28175108201fc01b853102be1f5c3c785510b9e0a741368175108201fc01b81790f1217543c6823f0b1a118c341863e8faf143c3eb47c78cde19c42248555821200da03cc91d0f1e0a7413681790f12057c420805900f21dec2ba839311ee138433b85cf0aa901e648e878f053a09b40bc8175108201e42b487ad0cfe08fc1af886701f600da03cc91d0f1e0a7413681790f1205c40ba815f10822484080810900f220f41638677001a0b7416d85cf005a07342aa83ef07021f1a490c0370a161f5e33b85cf0fae154429c878a923b0a7413681790f1224842ba891d0ef5248614e826d02f21e240af884100b224743bd83930aa6247e3218488923b0a74420826d123a173c0bc87890baa1e342ef878b047e11f402c858d123e1c944918787096a0a4c49049238d0e11b431f492189ca122c1c58921021e024c28f800f089a0f82490c68306bd247e2c6829d04da05c411f8019035a245c0e0815a923b0a7413681790f1215b4136815f123714c42a8491987d60fd4016800d05ba02cc1604917858e0afc06c87da922b0834109835705ba1f6a489c5a90f152446146827d0eda0c243a5490f8cfa1db2486c3990da2242e38b86ec9213150c2a3853506fd241e29885d50aa124160bc826c920705e443b48a38afa228a480c24f05fa0aca47fc7bf0cc223f6179874691f705fc13a48f98052009c2e6432d874e158a195c32d00620caa47bc393091523d6277866290e3137443848f3805200ac17448f1862601cc13748ef8a721922476c5fd064219ba475c249048e1d12474c0370fea144433848e78a6214cc3cf48e58e2e1a9a471c37307f52386124825491bf08a4312485b8b9e216a46ec24704fa098a46dc2eb0cc123662e785a891af012416048d58cf217d433648d38ad6211a459c49b11652346008818c919f173c33048cd85e61982465c5b3119314cc2a148c784c61fbc13048c58d5600ba432c67d10c9230e30a85a69183174429c854e917f11642518518917b091c12a489f8716227a45dc5cf0cdd229e25388a69173054c40248b782a6151245ac5b10a8122ce22c85189163054c12a48af80ee0a7c05248ad80ee0292455c2cb056522a60a9825884b7054c12d48a7823a146a452c061090d228e114862091430b2412a489f8b9e153a44ec5d30cbd226e2ef854e9133139432f4897849e098a44ac4590c49224e2ef855091230df42a043c386f60e341e1488f88ee1a32446c70509a1222e27084c2911314cc2d985790a81221e08b8051011d1a3e38c868e8fab1f54017488580c209922cfc4590c3d10062cf859d08020f92441c5df10a92206028825690ff0a3412482cb04a91f462c5855c8d3b1a74012468d8d1a1f4243ec39309091c4601785eb0d5e1c2438846f38e2e1bca43dc37308260e1a43cc17903552036173880c90ef0a741364875825a137c295485f8762217a439c42110e3137c016486f883a0e1a04ac28f00220252436c4910792125a435c0fb020e0d723f0c4db0fc121a622184370c7d19d618b85fd0ce9219e2fd84630c7d219618a867090c70a8c09780a48fff17e43ff4861847e0d6242fc5f70ab921762e7865e90b7057c2b348598716159a42bc2fd1045215617b866090a71394383c2f70cc51b7e356870f0dbd1ac61c9854e885b10ac2164697846a0d5a349c02f0d2e1ac2278c6ad0d261c1c278485188b2147a427c217057d21362f3865e90970ea424948498b921902417c5c9105d211e2ea88458a62153a421c5310baa15ac2a84841861209ba41fc1790abd20f618f82c09077182433648398752157241bc219006d20d61c5854e885b10b432f483389561242418c4f3092120be2e5802c905b13f4338482b875212522abc5df0aad20a612782608d771c5c35d482782160cc2412c663086a198235ec7190d79208e272866290430fe4264481f847e0d7a40ec5390aa1206e28283f70995206616f82c0902f138432f481582f209c2409c4e1092120462848496901f0b2c158480d85ca00b2405c5d50cc1202628384968d531c543634691805e1aa434886bd01591bc61d485628d9b1c5437846bf8d7e1c3c366480788ee1922402c5310a85200e22387fc900314cc2d9859c8fff17dc01b47fd843a00da1f4c0b7017e02f43fe800d037a070c01683e9006d1ff605b80bd07da0fcc01681b9006d1fee299859e8ff3059c2a847f783720b0a3fac323064200da3f9c5fb0fe319e433647ef80ce01943f6c16902d61ede3db80048fd702fc26347e980c2098a3f3c16704c11f9624c848f0f551f8e286850b006d1f8626c802c8fbf0c8416347dd85c61f123edc5a90b5e07c420b802c8fb3052c0a447d78c0e181401b47d58d521a7e01286910d3d1f4e2e885508fa31a2c00247cf87f216b23e6c005004a1a2c38b869c8f9715e42a147c983d20afa3e3c38b06ed1f162e385c500591f0e1fb87c18a16130a3dfc2fd0cc11ef61d4848e8f770fcc1bb47b98c9a19c23dbc02f0d1e1c6435447b58d5200ba3d9c3730b4d1ec603b8492893b12743c884a30ef9127624e849f0efd1ebe13e828d0e8d1eb62b685790f411eae3c2849d0f0d) (ReplayFast.packedGroup 6 0x17543c5878d047e16342df863886ab091c45d835509420184132841f04c51a2e34780048a9b24b41ae44fd8e121ba220fc0610cde19c427088a5091611dc23c87e30c161e2427e8397000a1fb434580ed0e2e024c34c801686ab247c3c24351834a09dc03c874b048e0a8c392835506a21284030826504c6153433e841f0f1d15360af80610b9e19f43c7865d09160e2c2a6894086a324bc3c28355034a09dc03c874b069a091c1dc8335030e19f43c787c70d0a1e1c3eb88f109121e241d4835102be158a244c90702d61222478c7850f8e0ee40c381f509121e241d481770ac5122624488468faf16cc3c582bf038e070447b87e109860fa426347c78b9e175441c87888dcb07ec0fc826086ab01e43a582470b1616343c4878d0a620d5433e878f108e175432f847f0c910d562c6878d0b161e240d280790e960d3415183b9066a061c3c286850f0e0d543c78907108e17540b5838b09121b9447b8925092d1b962d9878b0a07071c15f44898a6220142a086210c3e05541b2822b08a224321aac335121d0d3e32388a4860f1c64372427b8b9e1f8c33941a5869e01e43a581a5060e1c94030827b044208fc11a82390f1a128414385030f12162c494878f06aa12242bac6210b620b7c43886588913173c2af855d02be0e2c13286470911140e3e389330f1e19bc33885030da909ee03c874b034a0c1c3928061069e0d641af82c9021e091c13d84a104aa0994490814b11e1003e0078092860f0d3c0d28307044208fc11a878d0aea1f5c3e387890b1624a43c7893d05be0d6a494c66f0b9e17fc31088d78b661e2a3e3c7c70f1e17541c047c78fc619c22bac34f0032069423e80590f8e1e3c2ba87ab07020d542ea858b0f1115d6258812f014e15d41ad430780320d3c03c874b034a0cd415683590592091c13e8255029606b40d1858b0b1a057c3c4878d04ca241c130853100ce0c1c2a848638b9e19744314047808e035c02b486389160e2c2b04145828a056a42ec019013d1bb608783568a7b051c15f434f8dda08fc3c688d700f21d2c0d2847d10c60eac1a7872500c219f43c7868506ab0e042ea885d0f110d3e0d288d70dda218c11f878d069e0d5411c823500321f5c04f87870cfa1e3c272889d0f1614f40af89070f1205cc49483a30aba180401b87e1017a2082494c929001921763c384e50702122c2e7838b0ab914f633e878f09ca14f43c4885d0abd25062b287888ddb0b7c376493f80c21c92376c86311ae01e43a581a508fa0d5c08783ab124206b40d5814b0cfa1e3c497815f021e0ee40c389070f1205dc49e872500c20a1c0498265002e191432386990a8a121c244871709da0d94376839a927b1f5c0918787006e13941d3889d0f1618042ae4921801e00643928061050e024a46bc93d069e069423e807911ae2484043493d80f2069423e893c8aeb01142ba493d85be0d5c46b80fb010d24ee2ff86768a7b14f4495486390c624ae33e878e90c716343c6858b0f12069429ec5d5083f1a141c0c8990f0d0d461328059125506963c283510f120ea41c081a50926125c25784ab083e08d447b441f86b20d7c16e80ff026506963c2838106a21e242c580790752069411a8863083d06961d4858b06b20d7c29e82dd05b603ec0408133000e12ac0ad848f034a13ec0bb803687031e141a8878907520e0411a892b07020d3c11a878506a21e242c583a900f2218c492493982be0992431c4af003201d41f080370dbf10ec24743818f0a0d443c483810a7b162c1d484af003206ac1f081770926123c03a843b006d13f60b4853d0aa10c1e2eb85d9005e1b7c18343518f0a0d4443184fd0f1e24cc49bc78d047e24d616f83589267175416f835906b6088411c86210b621964438892d907a0b0227ec66f0ce2112428884fd11d208d41ac835f05ba04ca431c35110c61e1433e878f125a24ba498c5df0cbd24be341878c925b211c1c5892d07030b7c3428380925b08d4495c49711ef141428480368dcf072415f46d5889200da1c0c2c1107a0d5a1a8c8630f0a12bc00c80a502460e042578019014a01e42a4835506a21b542c681ab035a050c0c28213057d1b562578019014a0d5403c874b066a1e34495878f0baa14c41dc818711ee16e42dd8907108e057c0b5838b0346052c2a2837906ca0dfc1ed86e7089a1c5431186d5045524ae28384909253011c1604927847e1e32492c8d70102248608082c0883f0b7c1ad88d701f602021c0c019095e0b7c1ac835b046a08e40948037005a0e9422f83db070221bc20f865890c7218c16f807911ae0204080810901f60d5c11c87e1098d218e2988785095e006403888630f1a08fc2c681ad0356052c0a1800d07420f7c1bc854490c724843c78785095e218a490c7850cfa247e283867091ef14c42a186210aa2052c47b491d8a0e19da47bc22111e3057c0d148638baa197c270848f0716211a41ec0f901aa04ca3ebc019025e12c405243ab8f0a12643d584a10e4a0064431439f923e153a03cc29d04da05c40ba884100f212641d587850f56127c250877b0e4a01bc00c88f1025e00340538037073e11841f0819706ae15d616e80568757126403b807f00fa1c9401b800d094e0eac3c384fb091d01e603c8785053a09b40bc878902be20f43bd85750fae173c48d47d7853a09b40af81790f12)) (q (ReplayFast.packedGroup 6 0x1982086c3f70c02169a042c017061e1e3c185830d006e0bac03d85d30f16173c030407b90461e1203cc0170f120c3c3c7830b061a00dc17580510d0e1e1c33088230b9e177c3c2878b00c30fdc40d82bd0b5d01463c48017061e1e3c3c685d511b5005e00b877b0afe014200bc2df00a215d413d835104be0d7404280790e9601ec086827705461c9400b8061033102163058084802f17d43ff878f10d603fc00b83a9092d066612f854c821b097c1ac857500a10216304803701fe19c2030c2a30e4a1e3c03c874b00a209f41a8827b00f615a442782c1057e0184309803308c20e9c196819907c212ac042801680c30a8c392835104f601ec03c874b0c02072401b810d020a040424b801787720cd40c387850756018432f84ef002e1bb618186608dd30064053454d86b20a8c2a643518f1215b4028427b80a20d4416f827a8dcb1e1c363c8990f0909ee028856904f60e8a355c5a309911a9e01b80bd058109ee2af817704f501ee028807b0aeb08fc26fc5790f19113e06a835a80f70b7c028807b06a1099621c855c80f701442b485cf04be0d64151807b0a9a248c3c6407b80a2097c1ac85cf054619bc3c783a300f21d2c123872504ee15a42a6807b0f0a1284030826504c6057c43143a38ada1e221a8c57f0ef5097e12f892e84f7157c2ae853d021b0e9c1d1810c84bf15e40284195820a0b02045c4d50cb1014613d808b00f21d2c028877b06a209dc1518725095206543c6823f089e0b7c1ae810f0a9a23c4096812709be1984182825e872311ac296425f848e14943c587ff0f1214e447785510a9e0db412f83910fda013c04745258be613c62f8803689bf18f431c846b08ca06740168037037207ca227c1950f1a08fc1a882a30116173c16f835d0a9a23c431e85250cb10d362e085c300590656028877b06a20a8c03c874b04ee09ec0458335030e065416f834d0f0e113c3c584f1025a137c1ae8659044216c4310444f913a198407b85b3048e188430f86e5089e00bc35387170da208ac0ed81d904a913c63e2865910e20e7e0e082be832b0d44151827b0116173c2ea85d30f121e2c1cf819f032a157a1cfc2df06ba153409687c50b5219640e0887086a3022c49b83510f0e022c278839f044208e42ba44f186a21e1c13d808b0ba61e2c1cf823905be21c41ad8659091304b43e2439f811624d21a8c08b06a224da1c0c8e5005d0d46028877b011611641a88623044224d21a8c0510ef6128c22c827b0116173c2e9878b06a2088411c86250b620b7c3f0865886a30d7c087835084f71e3c045827b0f0e13dc338427b80a21dec3c7827b05461c9425480790e9609dc04582471176006c28a834d0f1a08fc1c0878500c209940af854d059209540a581a70b121e241c9839e870319c4476850f11d10d3628a84590c46088416f854c84f7022c03c874b00a209f41a68787105a1e141c08221046a08e4493827b0ae90e06123835906be0b2409782550e4a006c0a580611272068a1a6c08b00a21dec16f835906b6088411f810f0f1a128c22c86230a3e173c27086728117022c49742078412081c13041a5860a044e2758662811701e43a580510ef6069413b82a30e4a091c495808b0f0a0184132815f0d0a01842548787070213942e785d5091621643c4408b925601443bd81a505461c9403c874b069a1a14254878708b213c422c824704ee173c2ee85d50bb6174c3c4878b06a2044c01786ab0e2a1b1c244855f0aba057c1c5826501160f12244c789048e09dc0c3819b0ace0e2c1e2808b011a099412c814f02dd0696028877b0cfa12243c281a50d0a127c3c7878708b2139416f86230a3e088437641a58d0a06921f4c0d104ad069633e878f0ba61e2c2ea87890b9e01443bd84890f0a127c0d2878708b2139416f851f021e0d5c11082390c4a16c415f85a70392157448c83e8891319f43c781a500a21dec16f86850f0e128c22c848909e31f5c30f44898b9e17542e987890f1615741a8855f07620ebc087853d122a04361aa8036817313c4017407b8b9e17543c4855d0abe0ec41d7817702e600dc00684ff024e02e403d810c834b01443bd867d0f1e0b7c3428787094611640d2861f0c4608841ab810f0a3e13943eb8784834b01443bd84a308b20b7c2e785d50ba61e243c581a50f0a139428f810f06ae088411c81970c4a16c415f85a7039224642b383e986ea0eca0d2c5d50f12174c3c585cf00a21dec251845906a2043c0d2835686ab024416043518a3e148427084cd0986131c1f48916834b08d40cb856707620ebc01b891705820724048c0b9001901460d282a30e4a01e43a5824706a2061c19a83b904ee0d543c7848900c21284131826502be0c0c18280170dd2197a00bc4e509da00bc35686a70e1e1c5c3618699002e0244049805102411ba6250841f0f12162c4314489834a0a8c1a882df0f0a12243c4858b07521ba42a684ab0f8d1ba60ca856289131e1437481a505460d44244878d047e0b7c2a684ab108d23c616f882f114b04b41ae4847914a2112244c7850dd2061c03c874b0772069413b82a30e4a0d441aa878f05be1224255884689130cd439283550f1e1e1c3c287d70911211e42388a587161f1e279848e8dd3061c03c874b0772069413b82a30e4a0d441aa878f0b9e107c3c4868f87521f4220fc5cf0bbe) (ReplayFast.packedGroup 6 0x1db41488683053e1e342ed84610d86218c3d588e300b60b4c1f4405b823e0a1c28f40478e6e145c27484eb09c213341248047051e238c11184c70eda02a442586830f1a161402d8661056e174c2ee87b50aea1a7c0db8409029a05042a2405b8cba24b430f840d0d3d011e27284e909d6138426682490e4a1e1414888e30446131c3b680a9008e1a0c3c6805b0e960bf43df8829040e0adc2e981610f6a15d40db405b80ee1244257801d00ee0a7c04f834910c500ee157808d00761adc3a5403b8e6e13a4275824900760a3c3a588e305fa1efc111876d1096098c41482070d06016c0b087b50f1a1af42ba85d3015a06dc15b403b89ca13a427582490e960a4417e87bf0e32098c01d88a8811b0abc062808d0e6e198c17982ff06020a3c3b684a711c61a0c3c6884b123d023639b84e909d6092414784a711c6088c3b686830f1a161442586c10cc2174c2ee87b5050e1af42ba852111520a3c124804f011a02b415982b704a606dc09d818c8d8313a427582ff0cba0e04360484b84920b4c44046c18b0a22c434e40c58e6e0abc49986630cbe0c0417f82f30b9e1c943b686830f1a213c45f85db0baa1dec1c0878910961b043d582490a36047c06182d3018a1f1415a81af0b5124ce15784e109d613a427287250f0a0a4403b849104461264257876d003a1dec14f86830f1a1164290810f013e011c497c64d098d24b618082ff0f6920b6127882c9257104423749298f1217543c640f181e2010405649278a6215c42a2470587561c1201ec03d00a501a62458485008601a2243c03b08f2121a492c8590d3d16662cc81b69243057c421491f850e146241cc587107124661d48566922b14dc29a868a855f0abc3c3481384c6198c02c881292230b2c030490f8ef20bb43ab484b80ee12bc425490d876200da483c659098e0b2447ec0a905651c6613182070e3201aa478c5d50ee51afe05686bf036d1fb60df85a88fcf0b2c08a83388a3b03fc1ae42af8f1e092439b829102a6160434d82c905960b4c168876d04b2013428e84e109d613a40be86610f7e0bac17f82af0e961ed41c0869f0da21f9c3c588b10f1a16fc32c84db0fda1f82458c5b908ae187a3f6c619047a08bc1ae835903160a7c0af813310d609d23f3c5330b4716d42ce417d8e6e054c2e785470f161f9c3c488f10cb2131c26185c70f8a02c405a83f70b460fe40ae800d029205f401b47e782a614c419685e91161151e29985e50fd9147614881530492160412c804d0d360b2c3b682d105a60b243f386630cbe1e2c18082ff0b9e23c432c85b10b7e151c2a1878d0a6a14dc2ed87b507021a7c34586c108ae1024027811f0a3923c632987e10b4e16a425f83f707f2078c0dd81bf001a00dc435804a8447092417982cb04451a6e0a988e08d23054c2a34203807a031c10186908447095c159833700c20ce401e80c50446014c34d88c491d323243c5444188820912472c5d30f7d238e14888598492216246dc5d50f7d22ee1c588d291730bcc33148b18a8a1ed4205869e8fcf054c29982910a861f9c470489380ee12420b1c16502c61eda443c3810dc521d6114833690c701dc137485985a2054412a484f8f1622743c6482d85fa098a40cc6b300a51fb62a187b50b6a1a7a3f3c6630cbe178c2da85b705a61f5e18082ff0fa91cd629885330f1217fc3c5471d8492192238cc6a111891c5e14682910e691c56148827d0e610a2616582888e1f06ec2d5470b887611141f0429b8392245a143c45708a21f52142c2850e620a6c38e4285850e0a1438d470982fa159a1a6c34d0b4d1c0e01a84410b5e1abc0e546ff8b0e157237bc44508820dda23ac43b08e91b8629c88928d8b1b8436246f585e60bf43a346e18cc61adc47e46d98d6e1d5444e87528d97041406046c58eb21c1c3a246b785fa198a35ac02901810a26124828911611abe2d381e90b5d09fe12782ed04fe1f9a356c309103101e61058078804b1b8401240058dc20012352c6e10db100be384802e8d471c2437b44618e1e11821d5c70f07551a8638a86b68d371c5435a46958e2a1a6a33ac7190e15184e38c87028beb1c6437a45758e321b2a2abc7170d8911ee37f847a805f1abc01744618d5a00ba012c6a50049107e350802487571a8c01240058d2a00121d1c28b110d0d4629c8556865b15c445c430f8cfe19d2132c68510e905160f28144848b104c471407983c60912030c11d05160ce2028c0190149005e00b830b061a00dc03c805100c208fc3ff858904ca18fa030c78d002e0c3c3c7830b061a00dc17580610cc109ee1d8856684bf14b4293812f096d01862e785d30f160fdc2d385af0f8a0af426d84c880a301443c48079002e0c243a5830f0f1e0c2c1868037084a0bac030878708ca0cb412f82a30e4a1984123823f0f12173c1d1841f0c7a1dec2d885310a82198c130826306f603d402d87ec84bf005c185830d006e119411f830f0f1e0bac12f827b0cc10cb6488801684f7173c2ef863d069a1e2a12fc2dd025a0d82030c017061e1e3c17580610cc10666094836080c31e2400b830f0f1e0c2c18680370b9e177c3c582eb104601843c24085889210ec31f407b8c7210f43204079802e0c3c3c780850d0e1e1c03c8589061a0c2c01b82eb10be01ea042c0850d0a1e1a042c78d002e0c3c3c782eb010a))) (q (q (ReplayFast.packedGroup 6 0x20d41ed4995839216a244bc059101105c60b8826c867f0bb444b41fb86720cfc0fd822c8a6f19f419441378a6e04da465c5791195252622885db0c3d13f627e86d68107020c4a44407881a101c290499383b608b24c8c4eb05f6198a4c7c5bb0d3925ae1ba83b4826f04dc2a14225844a25aa376c5dd0dd9263617c898b8bd219824c4c42b086a187a4c3c2f70fd126161fc84c29307077419b419b84ea066c1374981817e0b124bfc0bf09910c0e18185dd0cc925f605380a5008a021a454c291115125ee11f863892f316cc2cd494984e225241374421839216b2072c42101ca00b24bbc58912eb05dc2af4973863219c24b8c67d0c1625be18b866e92db1a0c11f864090b70bf43df885b04c109e6123827904c125ae11387d492d3036406040e181c204ca45ec27d1179259e09d816e89df13bc17d866492cb139428c4963853a0c2448248078c06201a4b0c5ff0cdd257e33c866e92bb0404041495b8b1220fa4acc07f04e9255e2ef866092ab19e433845f187ee17c42d349538986254622485a681df1814285867681db03b40778662929f19dc3148670929b0a7c03b884092970c7c33b49498432060a4a2c2051289251e09e813704a925160fc833692871164311494186420afa49ec2d504aa24e60ec83368acb05dc2b2493785ae046c19c4935838e0b1a1b7c36f002524ce219854e924b091c13c8262923f1aa40b747df838e1f7a474c24704f20bd403382628fa71f4c33143058bc60e0207ac30504c603d433148e3857e084c0e6405f860a017c13143c1877e0f0425480128dbb0b641d586dc90c31a0c43048d186ce0f92464c0bd0996169416348af85be0afa3f3c2f10fcd044e180811281970cf40658336910319ec3364859895e1242427c5db09d2197a2a3c12f0a5614b42588546906305d41888272840f0c0c1038660900f071c2d447d3904a02e23dec2f704c11ede2c0815311911c862c081530a85140628087f28e27043c19c46c387262302360c103065103fe07f81348d430554464469b872a0e5c3db468b816e13222f5c2c103ce0b1a0ffc1ff027606d22a5c64504a9148e26384cb01ca1054016424b8a6e092c32442d38a1e182433b42d182020202132c43301ee1ed2129c04f049a095a117c5390fa506de2f6855e829b11dc345405d812a00ec02e814d0592058e148869a829b1a0417982eb0eda054c2c081630cb2148c0a641638b6216fc474414d86ba048611e887080bb0bcc04a803b05220174270876d04ca20bc34d86810592022a02ec291012a00ec34d82eb05fa0bcc164805d0e4a1d2c3b686810d41017617982ad00ba1db43c28681011f13cc390405d8cbe0b4416982c905220bcc17f83010c32092428a84a1036e24b43498461005e1c4c36186d7024208bc02e848704a6023c02385ea811f15dc0c5854b100e058a02ec259011e053402e41b78cbe178c3c5868109aa16fc32c4139856204e40ea81b68a8f10dc2384383878e0dc41c142038afa080a143c375087e0eca101c153119504fe32f889d0baa1e7a04ac7370076080c04a8203109e1e3401d813f050d05f62d9861e827f00740be85950ef61b0414887bf0cc2161409f869b085a135416485470c3d1b062c285cf0baa0a4427082ad0f0a1e240a987210abe12b40af88d10e490fa617f83e88d4304bc14f835a8a8f16c432c42878076198c35b865f0bb60a1c00e8585027f1e143a5813f0a8e1c92143c65f0bb617542e7866305fe0c0435b85850ef61e24462849f031a04fc35082868a8f04bc25688ae8407151c42782030f1a00ec0be86c08e43099426a841f098e049c060804910611b0627087850956123c1c583a909db234c3c4417d89c213bc276817c851f174c330417d8522238c124858509aa054c34d825905920b4c026865902fa16c433086910c3e100c3eb4203909e1e3401d8203051d107e26a84f30a55009622d80250df90a3e33186b705d60a44392874b025e0a7c34d82c906b5080e2c286630cbe176c09fc28f1096092442c892d083e1f5a04ac291012a1ef409f4161895a224a09fc29104921ddc17982cb04ae0acc15888250cc203cc101409585221454156813f02c21dac04a87210cc61adc32f86c505d60c0417f85cf0baa176c3b984610d7206341c586c10ede12b403b82750302124427f890c8d83127c034418d8b2a15720b0c2f30d81025645c876b0cc61adc32f830105fe176c49684610d721b0c04a413f91721dda04ac5850522092400884a9109605840908455012602541e2805d09060534324813f0319213e01d86850a8f0a442a387bd8f7a1b043b647bd85e61db2360c2cb10e9151e148877705961a6a28bc4ab0f79107e0a985b904b2150c0278914880b153c321848487d31774330438d895e224a1b7c695083d00ee01d878e8693115c205861e855f0e3423b8484850f0e2c03442238b4e19442614161851e212c49241418282130a066c49b08b222cc066851e812b004404a8093009e01b2023c5e3008d050608284c8823f047c23086c2818b147c202851a811b06042b3405d80ba1a2c23b864906de121202dc17b04d9011e0a985810a8d00ee3c382af0076011c39b866305e60bfc180865f00b60a3c3b688e30d061e342c285db10961ed434f840d08121a4202dc66305e60bfc18082eb0cbe1adc12487250e96) (ReplayFast.packedGroup 6 0xf541e98a4914c20dc41b9800b06f204fc041830b065600dc224815909960af4316408385c217ec2b4820f149a0cc40058009063a04d402b8a570556020a107c215041e0a2a316c63103e6280c316844b006d17ee1908323006e142c2fd844a827f042c09f4a4d949a0cc4083810b0929293618e8a4d091d298e283848e94c321bc06e4a5d948207042d48a478b5a0fdc30a4a458976169c22486148fb300241fc87d88cd700cc3354a3f80761d7251ec14900191c0e3ae80950f1d036e06d80dd147a12ec52d810b10de002c3818036947b297406e4a03843a280a396c1790acd19ae01a8332865f159c473413f8066040c12284ca81b7037420e837910f60f1c524886f071200241e983d501b6132c2b4866b021613843f0813f006e0cbc2248a47065708f4527413f89b613543f08569043a08641078567147a164410e82190ace083c10a813f06562034145c1f3029628fa09fc4e1043a086408580350a26159c10782eb062204d4249828b04ce068c0a5872d027e291251ec64d0c7919ae08587e10cd6142c01b8837042a083c2b388e70cae28f40f94a5d90f621bc00487d98996036e06d81030181037606e87d910f616b415e84c881bb1f6406e8a5c94bf092412b4a5d90f6131452d80370e06130a52dc21d0b4d294e3f58a530985296624f877a8d871e2c3c2877b0f121b0c3c648ab849222aa52bc0a104ce029a52ac0350651294e1b9800c949b141401b4a4b807628e63b289b3146510661e8841908dd1f66526887b09861f6433484e105d6292a3d3c7a70a6628e23ecc7d90cb1293643d84c514920de45268a53065e00dc26184e108922954523c2eb148d29563418a4f06821962529c87b098a1f0401b4a4f8d0618f2526c03110f613242618a4d0d6a1384107821d14920bac1bc8a4f148d294606c89ae949f15a431e85870b1a1a04473803b13661512526c031062e19a44ccc65911e603644cc83869497198c3c746b5870a0e2400486b494930f4420c8388878f0f1c1b88384948f198c3cc48b783860522210c323006d037606e88b700160de443d8385078e130c0858a01006e1c240858037038620dc21047d9857213223ccc7a711121ea2210c4210fb21e62522ca330f4d290e3318661146e17543c94a41843a08542d440dd80160e1c43d802901b928fe4738544946b1a1c31e479991ce15a42a240dd81ba13160858103098903760038a348147028c05280dd00ad1ca63cc87630ee62444394472d8ece1ddc3ce89110e5922de45b803310f6001c0058387005228d606084c8916f28d400583790ad221ec1c285870b1a108426184e10a1622da51ec14b0a8922de47382eb147228ec33285df116e1cfa51dc8b70e7928e645b87428f271e642728792946f1ea43cb84e50f391ede3d287b70e8128d61bc887b084228c2519c5330a8928c63c588890f1928be1018736945b0b8c0164a2b816e038c1624a29805a289e1f8834c944b15b448d4a23846a2886188835e943f08fc2c481aa943b1f8417284db09aa1ab418480bd06b20d7414f81329437160c114889486df046c08e836e90eb0a5c43a4a1990f60f7250bc06f055528561358566942702f401b4a118bfa257a1d3c58b0c120e9a507c3af001927de03f89f6941b0ec418d831d006d282e14e881494130c241604a0582f20a742c48a04940f203432c4a059346240a501c20f0c792806224810b0ff927fe3018601006d27f6288807f0ab6125a4fdc0df026127e60c0832504d927de304860b006d273e27c89ce93eb083412143058bca0c1231ac29f108118c631a863103e527ce26384c3016e27c61f8802c873f0b841cf49ef838a00da4f6c2f3056118ce319852a85bb0b7416d802c93d70b8c170802c93070c2413647118cc22094388493983c2260a0efc1df127127a62f9803689e3169c2d6821709e1279e15f82c10382279605b802c93c715b40aa880503c209521d3c3a70ac122b6298856d0a810a2e15088ac84a70a2c12949e18f8a16a24efc48f092e12bc04049a384e2158c4d1855e93bb110c4edc4cb1012130c4ecc0db135d0656085819490fb002400383870056056a24dc49b10f9275e17b8664839716b42d38217039527561768283118d274e10a81ca89af135c26349d180160fd40e649cf87e200b426b80b1098d1bc62c586f0939b01f413a49cb8c1619da4d7c101135d272605b82c4930f16344c349c78216040c26349c588aa0df41df49c38bf619b24e0c58d0c8126fe0d781f2846708cc31e498b8a661922495c2ff131510de21b892a937b0424085826e9377078c12049b982ea21da4dbc1810abd0e4e1c988448adf0e4c2b78844936b10541fd49b382a61cca4d8c4cb0986036c06049af809203024d6c671134619b24d5c677042a16ba208c437082211ca4d4c1c7122d269e302866c934b181c33743e1843a18421efc3df07c210641c349a3820e200a4d0c0190359261e00c81aa92f3086c01b485b80fe12423fcc24f10b5025632d80948d430a044c3460f8b6e1a82306c60d006a183a02ec18700b9167e2bd859e8aef15dc3fc489b8a6625e2381c4490e0514e629c889a92ef17e44bb499f8bfe159a418c29d106125ae21f896a85a30124168495d809225724cec2fd1051013e02782588d8715cc361499b89ca22724ccc0090181265e274884c906b)) (q (ReplayFast.packedGroup 6 0x1e1c3a5872509ca0e343c2416582ca17a448d440d881a15024bfc1c10059134e2e083f109a6108a45ac7e113e504c62df84d50d0211b432c83d70a4e037c25884c7098603e41f8880d0261220e1f88422870715a41bc88b5070510c621888d0827b177c512853912ae220c21982f901ee00bc46286c90d9a05b41b6813d0c910db6219847f06da0e6202ec05d0f15254616f865880bb01743c448e381f2238606a813087cb11b4255852680bb15a437089570bbe197c29c88e70e6e183c102843300ba1c840a983e4860f0c1c1bf43e584ca15142da85750bea0d940ff83e50ff523663ae88cd0ed92216037800c8a7714ec2a7487b90f60f3624b83cd092121ee03e807f001a27bc1fb8951136121de13e874a816b02d426347c9856219840d788d885b70b6c3e4486f8a16270a3fbc5d5102d1ee61fc83770b4e111c53243a187420dda3d9c4c7098602dc1f6802c8deb02f42f5852305810f5e29683d70a551b5643889f28d6b0ed424745039482140a225ca410895161e2f8858705d6290433080370b9e041c2d3860d92d6125a2c3c44b006e02f446484d70bd628a2225c5f313510416082865e827f0fcc01b41058bbe1e2a041c383027e020c1bc81051276253c5184387806e02f426541058706041420e83890b1613541c38a3e88831efc3a54387820a1f841c1841d06f221ec1c481350b0e28c21c1c105027e020c3dc887b020a10741c3813f0996136c004837907060304019844114ca28c2220c105083a0e0c26a83890b1a28fa1c1c87b020a107409f84cb0fc229241c1808305c204d405e86b50b22183422580370462110235ac87b020a10743f0813507120de42b4858d11ce1e9c2a246338dea243a161c78708b21dea0b3c73702ce1d2a119c2dd058504fe1198633027d106617087f6846708cc08284d50fc212f420e80830d6908ce08284d50fc2142c2868679083200dc2fe82328d6b0e242c685eb147d18ce319810509761ecc4a887990b9e00dc28684e10cbe1e3a319c86f020918b627c803686e70afc1058358820b04141b98141098517ee14e88e110ed0aee3198528828304141b9800906f20aec2648141048a25a432c86b5146213842b486790b0e17ea314c77b09461e1a2fcc74b110a1c92107c20f0cbd0aee0828373048a050404183790576142c01b8a1114610aee0828373048a0de415d8a3086e316cc2e9859e8577041436a802b06e62924122814106e2002c041862d0b1218a415d85f90ace0834327863c85770b7c32782ba8f4f054c39b46298cb218a447185668dab04141b9824506f20e2451885870c5b04141b9824514d117ee2c685fa89e318b42ca44418372299c0f942bb806e090415d441383720afa15dc43b089218f2122c14112a61e6401b41058882041412282bb082627aa220c245020a020c3738245020a020c4bf841313cd0aee26482bb0b59091636a84f104890e1608d81fa848b11042708385048a0de42b485fb8f4e239c32f85451476054c2ef873e8883041422080830bf51b561c28245020a110404183790bf6138436a45fb93ca06f417082be848b04fc0828245017a020c2fd850b142200da2fdc0830bf511060828a53088225fe4bf800c94d31384526878e93cb130c263841313c90e160828083070a04344038a69039200dc05e82c694d30414006887b12fd0e1609f8587070905363da84790299299e0c9821e84bf1a1c12f48b791321e520bdc03702f622dc01b4a658b4e1e6430a4a61830209b2461c79912a6230a52bc77305da1d42528c073006d128645c85090cbd0f561ea84a909421df2526c65f14731e2c2ef8788841f198c10785df14791b6636c8a390ec9292e04a8764921f243c3b44a3d8ec60bcc3b947318e62197a51cc89d0ecd254e1fb895293df27bc4af495187ee2542478c76109ca1d7a284c8f10eed125627984c714a212520acc03302b214242634a17933213e40ac84c693330fdc27a84c292bf16a44bc8a3c848b131c264850b04890a9e15381a283bb188c0ee861e8e4700dc05a8722889f036422748e1832e0d5a24dc7890f0a1e1c24d877a8fc702d4006479f8eee0bb43aa41cb8f3e1d2a082c1cb02090116022800c839721bc43d81cb09851e7e176876c820b041409f47998b4e085c2d647238e4600b2398c7310baa1d5435b87668e631d8c35b8750839721bc1c3887b005200ac0e5470f8c0e1c3a0acc0310c2a0562391c607037616a236ac7990d97036c32f462d8c1605dc2b345fb8cee130c221824489e316341c2410590de041443d814109e114be3ac82f70e89127e2f7895e87a727bc2d441cb89921b2c00381ca82b302c405d815900590f4613a826d142e00321a5c67f0cdd05663f6800c820b056404183790ad221bc24f838507a60f442c6838710f600a426489af015204142fd86810a5e19644cc82c9069609bc3c787150c5918c617e874a8c5b28e4470890102a61cc22fdc38502b216341bc85691495127e43d84c287ab1c9c24f87228663060413a428b89021922107c76505e61dd20acc083129e28443f140db81b617542e9879e81b71e842ef87a48107036c530808306e616b452087b3057a132c08586d48107020c09fc37914610376444878a810729841b980db01ba1f840418135838216b2041c0db01ba1f8417084db09aa10741c4858d0b0e) (ReplayFast.packedGroup 6 0x230c20888bb07b504f60e2805d0b22163c02280a70546006426c87e10b8e08e442181bb02be104423981a3087a05142d540e391a606ec1c586df08e5036622f8a64814f0a8c00c84d50d0a04bc25883d7083e13d427c897d144600da022c05d0b22163c02288e70f12061c3b683b90ad2028609e878a808b011432a805d01420714022819b0b1e164400c8953118610441f889eb0f12029c490819305d2037c06c80e30a461ba442e8109095e144a0c9c1ed03d6068a053c5d500320a840dd88ff095e1d643b087450ebe13944eb40a1808a195402e858f09620714022819b0b2200642b48083070e27ac3c485d507420ba409580e3014e0284150805911fe1d640c987448743175429881eb03da210c469815f0716068c24a82a111fe1d643af874507420e5417b87ef11b9071602e878c809b1ddc1c389eb08cd01160cd805d008a1a2432c85b10f8a030c02d878d038a1dcc51e8763009a0a341658712838b01742c783b90b22061c2b480638a6217542a188ad0c42187c42188d303b207e4201813708520d9434e869f0aae242c34683810da605b41cc80630456064e17b88dc80b702dc35589c8808b066c02e858f0b221e3402d8193025601142d881c5077e01363b98a3d0ec60a34165824904ae013447e80e6877f01742c784b10b2200641c1c5d50ad2187c22681ba838b009c4f984f509f206720ddc5690a6217541c18834808b064c09580290962006404187b91332285c0ce8045054206ec3b9840b0ec506ee2ea83be808b0294053803700aa01140e2895e833b075401b41938f8a020c3dc899911860fc40168a1700f207cc06bc1bb006d016e02e85910336163c25880190ad2052c0a28193033a0f2c013812b02b6029c0268a2b00b616c440287730ec60a341658a5e80b704ac05380d7004e16a42d684d7088618544e784f31402016c4be43cb8f8a254c4f085cf0c2a140c1e5419b80ba163c2c887e109b60f540cd82e103d6134c150849d077d134e00c81a30f1a12744908773119a1d8a24ec49d0f19066e1ea805d0fc2171c26d858f0b220064229847b093a01e40df81f30336068c15083be8337017422987e10b8e020c3dc84d50b1e16442b4815f001a084c0c28a4510f601bc0cd82eb12361e4c33240798b8e01e41188a4713c112762e785090baa27843b181af059609244f6447b8eee119e205876688a71f842e384d914ba249a205c2f3059609243e443d580ba1f842e384db0b2205140c9819d03da27842d685cf088612fc30a82c50797290413683bf91fe1d721c3c467110504f609e893085e30bc4294432b828a068a178c3cb091d0ad616f830b0a9904a6443837e820b1a0c32c8361025220ba02ec05d0f1d02b615882b505e202b207cc0f902090816085851c83ab272405b8131842a0b02092c5cb05ca1962082c2050b7e00b432c80d9098d03e62e5865905c2009c26389af03ce261409885f10b520ed431585f3092e14b42938037024a12da02ec78901f2041402e80f911ce16340c385690ef61e2c2ef81d481f303e419583bf070e197c2e7840b0b7e1d7445c89e70ed90efe32f86630b9e0bac493839f140d0e3e4f58658870f1f8425d865f0b9e1aba195c0f900ba1634195866305d60e1c26183f10eba27bc35b838e86570e1c32f85cf06561d7445c876c865713543f084d90b7e0caa07cc0f900b90dee05488aa86570cac2f8846e85770b2c146833681f313842df80830b1a15a422982bb0ad216342df808308a613841bd80f90f250dee1bd84e1070e0efa1bdc4e101f216fc041858d0ad20dec272878681f316fc26a8681040a19642f884c701b200b40f387db0c5617cc29680f9006d0aee24c83d5093a135434082050576149c09581250c561194016803703762782229c78909c20e1c269847d0b0e0dec1dfc4c307e20efc27085bf070e197426380a90eba092445589070d061db21bdc77b09c214c41c384d909b6227c1bd83bf8cc20bac3ae89ef0f7e0e3e3b685b70e950dee3f085bf0b2e173c21a85e90fda1e1c27587e103a614c430c84610d261c343ae800d00720924324847b06f60e3c2a083bf08a616f22dbc80d053a21821c3c5bf070e22d4170823b038206fc4c0800c8b0f16fc26a8681133219644c284c7076a036424b8587135d134e24c862909aa26644c286b484cb11e4324420588d6134a0eac6e10a72255c102843304ca0e3c07b88c50aea17d43548401027605b417e81ff0b6e07542a14a138be200dc2f983d2913f0fe41bb889f069906fe0ab81bf03e5112e151812f06c10e1e1fc85f108960e1a503c029145119d63f0823d14390e862f383970a9d05961fc83a080bb059402e85930cea16fc04189e90b7e281c3b68683101a196401d87e10eba070409a84bf0589281e45c875d0cc60bac49349e98b7e0fc423484d90845279e3418a06924f279c1cf8a2c8ceb16fc26a868108da04c432c84d309f213d440689e90c7a16a410581eb0481102e0148a2682cb01742c984e102620594205803b0ec50596270813102ca102c01d8732881716fc45a81c105c217c42818a13058905962b481650a62138409885970c321e1c27484eb0f6a19d401d87a70eba1c8449388b50816074c2de49ef85d60bcc3ae839f1169101e08e84a7080e148420188ac93cb0e7c3f044d38b82020c26949a989c2)))) (q (q (q (ReplayFast.packedGroup 6 0x24fc3c241f788f2223a0e8c78710ae1d2a0dfc1f70ced055e176815683631db439281cb0e961e140abc24f05021fa20a5c6310eb9038e3c585df0f1d02ee336867103460f82047c4c313b2132a00fc67d0ce1001e047801f0176001c012c88109aa19ec0124007811e164405d801f0ad20ba4071867d000e0096261844307c219c2003c67d066a061c3f08a3105ca08e40e981bf0b9e1d7401285b10ce20f8410e84431362001c0e881f302961e2c465878c804b239c3c5878d0b361674310861f07fe109c0d880250455038e04780bb01c6130c1f181f881c70ba42e7808f0176007c2b481570eba1e2c3c688e70eda0a3416587890f0e1e14071891b118210bc178c9450299055e326815685d3007c336864d09860f8c04780bb03f10abe3ba82830ea507e63c5878d01c7038c3c441f7806629520a4c3250ced038e2e8889a8177023c2c8801f01c6181430380bb0cfa04f433840bb803e038c303860503ee131c4c284c307e216842d28037138e02ec3278670817702c405d802d029200320fbc01f0fc2193432986570ce20bac0fc875c81d70cdc19c81f701d61afa153c67d0cd9038e00f866d0cee19343258223098e26143e189c707e21c8c1e980e28537102420641f98eda092443f82cb0576052c1588221137d079e1658776837f00cc01886108347111c4ee4197874a298a0abc671043a068c40189dd006d03f612789d4814b03f408380a48293055c0a48197037d071611c835681f703ec13741678eba059c414874a82cb0c8450841598b7e290206cc67902b1023e00f80d9011d04f618c803681b319fc437813d0a1a0a6c06c413d8cfe253c3368319053502862fe896e811f007c09e81650a1a142c050829b11da023c3374165803e04f4050894f064621bc14d866c8143028400f813d02ca13dc26a81e682cb05942c681bb8eba1cdc144876c82cb007c09e8569037602844738593038a07e4270850b0a1a1e2c14d81650cde1dec3ae8785055e0a9c2d8882f0a861504061837d0936183c0a784790f990a9e175865911e611bc3b6863d04420aea0b2c7e10b96059214dc5fd006d07e600f813d0b2602840f387e1047607e43ae42458f121e141c9877a83f3079c3f085cb10de19b44a785fd09b21f8401b810309960fec00581d10cae07cc0a5887f0ed9079e437866d129e189c2fe865911e6130c4e3813f07f50716283806310de253c2fe81a3006d06ee24c87ab14c6141c4d68490829b092414682cb0fce19244a3814c8347141c083810309960f3430640a18b7e02820cdc12d0a5903e6190829b0019038e3f180c08143038c050858d003e17bc09e80f910de19b4337850d1426059432c85a903ce274a0b2c7e109b208ec237863c81f3007c27b84d501f105662f7866c828b0fe4122413d8cf2007a071c01f093e19e4190808e81b319bc18b80368143007c2f780a101b21f8424f85a9138e284c4e940d98142164c041801f0cf227a43f0838e8143007c2f780270cf221bc336866f0a1a028425d865903ce1f6a050ca5b006d023e191886f006d018e283866c80bb09243b4404d8bb2246c0fc8620808b155c1c088e902d9007e00f878e804b234435186d6803f1e242b4805d0b22163c1dc8045009a16c405080250f1a14c40c38063003e023a012c56900ba163c2c883b9009a028406d85b1030e14543c68025003e008440288ad0c42187c4698843029e07e4214845b06ca1bec37e855712161a341c086a502da0e64126822b05060bd446340a18ad201742c8858f077201342d881870f8a030c03181c4804b175440288ad0c3e234c0aa840308520092047c0db030e1e3404787870e4a1e2c00b82930eba22244a4880b125a0d24425869e809b017402680a10f1a036c09e878a8143017402688e70b1e0ee42c8856909aa1e2406d80a10f1a1e1c3c5875d0b66092444488ef1016187c4a48369125a100c18340a1830e005c047c0a10ed901e62538786809b1e24041805d0b1e01e406c805d0b1e020c03c808f009a203432c868501c5013602680d987e20364441404d809a1a2432c878d13d60562026c14513d601340acc5d511b10516298814508f61754469865f0eba1c74205847f0edd05163dc8a1712a6140c01b408f80f2011402e858f0b22051404783f11185023e041808f02ca0564406878d0fee254c26383cd107a0b4401b8a410bf5023e3428387095619644f5808e828b01742c7808302ca01e402281450d1219643c688c30baa0fc40ac89eb102e131c1e6804912d105160418165070e13cc2558a17098e2384178407980ba135403c80e3828a1e3203cc7e100ba163c2c8856908fa01e411c80e307b21e342ea80170cbe210c0af85d50336052c0d1829d08821d720cdc8d3086614c41dc88050a8a16e41b2839903270c1c3774079808a01742c783d50f1a175407183d91086057c40b805d08a6163c041816509b61f842c8887b00f20a9a071c05d01c6141425d8a6481c701742c780e3079e123a071c05d0b1e1e3426a84d901c5051e1098147030901160228788827b226c44e80a787c6222a022c05d0b22163c02281c5027a029c04485d5002e1e2c3ae89310f7e26a209ec1c500ba16442c78045014e04f425781458baa1b9209ec1c500ba16442c78019027a16c41c1413d827a071402e85910b1e011405380190106) (ReplayFast.packedGroup 6 0x2862033c1b908261f82029c00503ea014c3b68317029a28440d9405381f200143c4847d0f5607d400e833500a61e3403381490c0e0352029c01d01b2014a07cc00503ea007407c8321039e067c0eac005003a0c840e780f903ea028e19a80a2839f17f433c8672814711f40514169844a1a7c166833682cb0b3434f40ff801200e42b340b593c2194405a403986ea26c2002c47d003a272c192821504320bac4b888d50c1612643d581f50f0e1d743c6876d0e96093c14180ff0072001427384e30f6a098c0acc91505150016141824f0af2098c0ac80050716120c4cf832f0c9105662d885b3122503fe23e860b139608642b38971093200c401a89b106ea0ecc0ea81ba803b14342858037003a03fc0a6c67d07fd019e3c2878d0f5a019c3ae40ff803a056400e850701fe1eac3c3878d0f121eb427081f50a0e1e1407c875d0eda053414682cb049221fc12b87e7090e053c34d414d8f0a138420284850bae190c0a6855280cf1db43a581cb0506093c414826302d20194033869b080a12142eb847701f903fe07f8159003903fe3c6801d03b203e43ae87870a0e1eac303850d0a16073c1c58165064a085423489e109b603fa0ecc5690b0a129c39b41cf8eda181c4cf808d02be1d2c0e582831051059600e80f90eba1db428387850f0e1eac30384e102ca085c2af85a9030216c4002874a82cb138428387ab0f0a122c02c801d12c2102c3c380f909ae03fe3ae876d0a0e1e1428584e10e96072c141882902be267c00285b1028a0ecc2c581ba800b121423b86430916150400284090dd603fc1bf401d8a0e1e1400e831702ca17f41a5416582ca00740fa81b3866a067e3c3878b0f1a1e243d681898ba216cc46588890c4208bc10681d9031213f4115416592e20076283801d0f0902b635d864708f207dc0d980ac803b067c0b2801d00a718643c3878b11ce1db43c4875d04921924124828d0596095c43f856d0512183c25d80530da2073a0b2c1650039073e08e81fa838715b42bf8780833f00740cf8165037506863ae82890e6d067e2c48504800b0a0c12782ed00ca098409b800481ff22fc066889509a2089c38240d58f0e1e143b687ad05e21d7200ec507003a07d4051c78d0f1601163c387850eda1e242d9832d119622242e8814f0089007600e80a30f1903062c585648147182c3c5820303aa1cda00ec5070d86141c270801d099a1eac3c38519010f0b0c3c6401d8386007406a86690a16141c28681f307660dd400484c9018225a447c8658803b141c282801d0a1a182c0e184b30abe127c0af8181001223ac04382a50146108a06ac50b0a0e143424d860b038611d42ca817701fe020c2b383b30a3a0dd41f68231099200b406a819e81ff16540bb860b11f203fc0cf821f03d2073a0cfc5950966067c0d089f912fa06c43ae41c38a0e070c30586c283870c8420c81c308f510663f084bd083111ee28386c28387070c190866f042e193c15f44238e2e11ea0e1c3210cde11d429480830386108c260864f0261070e4f581c28a530c84325866e81c303841ae44f189e2132a291c3230ced13c621f8375085d0146151805088270c8420941b98372250225dc53309761c72204c409080614620eac58b12e9070e0ea81c284771d6c2b7875e8473261426383b5020220220d6c23b035a07bc31d41f389e211020c8c23906ae06440f9451d80120dd42ac84c9043e030401381ce8a0b182c4ba445f88be00da014c08f07f610bc01489ae893f142c286849e837f18240df44d7864a0cc2269c95d04e912ee0a781f68963142c41d44a78c0625d224fc3b3088112761fc89b0858f02f419182c68937002c01b83b30c161c2224cc32113950b1e01882c6883b10741c4449583c6073220bc44508921572163c417058d085e10982170abd114e229878c88f717e43c244738382170c2d44469888220dc401855e88cf174c44d445f875a1eea09fc035006604fc26144538ba61e2a226c74f0b3e1d22220c56312f2157221ec443087e15721f6c3ed0845070e209802c83731fac0e181b90f66003206fc2370622037a071c0e30f1104c609882c48423190431b82110481109e247849112d6109a218c9250ed910be26589b5098d0f863a987510e9e1d541f0874885d30ba43bb44298ea616cc3aa442785a2132a0aec1ed02b9037e1af835901be04ca20fc5731285105e2f581cc872b1164112862282a30e5429d40158d321a7400a8151031d103608a851e801f047400740f981f202fc3ef40f98c0e071c07c83f90b5d0af615e85aa808b15ac298854f0aa208341cb80450dc508362b585310d62153c458839506fd06a60d681a9041a0612205c4bb0fc21944387415982b228421ffc31713490f862e882e487b711a442443d98b76055440243d78cb6290a1eac5ff00c50ad611a82b4809b15ac026437386160dca1e7c58311290f362bd89c48797141c4ed43bf851a24da07cc60701f10e863ec898487330a745114393830224321c3c2ad0c6504963418124870b13dc440438387fe10c21b4c03513a107c61ff88d081cb07c4072434985462682178c28d05961e243c588e7118208bc1cb82f0860f17840b5881c80a711e443f82cb04920a340b189e3029e07dc35986d1070a014a17ac4170b990ba63b887750ed60b962d9859e8503190403d846e83f3)) (q (ReplayFast.packedGroup 6 0x9c0f781e503da06441b080a5020e027c02b887d0052156c1e481ac80530f7431786fe804b006411f82a3143e0d240b9815a803b0a8c00c80450355004e0028512801305dc11a81aa800f0a4c126804e800b002400284f7000e269c003800509ee004c3388037003a0012004c0070052002400284f7007a00942808036807b00a400484b1006d00a600284f70ce2007626a89c68027001427b8385043a19c2004c00509ee0e1406a860b0049001e33d80058012001c00e87f3000a004c30283f710361f0c07780f9054e0f2c26687e10d820e2c1d283b103a618a43d6878701d21db4043877b037614841e283cd030e0dba009c009000e00743f98013007a219401481a301762474175814d087e202403b800f0eb900a600e803d00120c7c014894a807b004c0048007003a1fcc0198005007a068c05d8537123900f600980090066001c00e803d009a0e9440489df05a21fac265864d0886018a026c4b9084d00f60048007007a12bc0cb403d803a002400387f300260f8401e82eb009a019c404404d803a111c21f814d0cd900f60048007003a2474014c67108860532009c009000e0b4c1d8860910122854003801d00120ec440484b10cfa00cc00281bf0026020432687ea803f10c43a540138762123c40486090fe600cc03884af02920632005c0790e49002600e8007000a00dc0048013003e0e84005810710120ed4029838b064e0c6406c87ad0052173c0264029803a001401b80ff003f001c48e85cf003a002400580d9000a00dc3d6801f00fe20241c58028803f002400e8007003e00140098037007a204403a875d0396003a01ec00b0012007406c87ad000e24742e7801f000a004c01b838b007a0134029c07510b10136026884514ae1ca2026c8450ec500f60058009000e00743388005006e193411c4029908a1e22005c01d000a001c0048037127603f41ea4009803a001400380370012041c08184f11011002600e8005000e00dc48e89550c2200244fb89fd101223ec4e68a0e80130014003891d003a255430886710cfa173c005803d005210bc40480a907520ba402688ab05da00243cf404d8ec21d943b382e50eb500f60028007123a00744aa86110ce200dc1d78811020224ba009c8b50b8e070417089810f9e1084373800c8017001400e800b006d001e01e80070c0a00741fb82230cd9003e3c3876d12221c92003c7850f5600f400e80d9000a004c02687ad0146014c2e7800710ca1e1c01b87890eda0c9c48d8735048a057c2a7838b015a09d4136805900e609dc25a8725001e0f7a056c6710c9a2612029c01d000a02b2026c04d1275004e01e80130bfe007406c80a3000a1eb42ff85cf0eba1d2c01b87890e6a153c1cb80530eda0c6400f401380260074153800501460ca407fc66d01fb19344e340f98c0a03e433640a3814600f207cc3f70f8222d432881c10b55028e002801d014618143fa88c9006d028e00e80050a4619dc336803707ee1f042658651057901161a481430309002e16380bd001610ba01ec005003a011433e803d0f1a19c418c87f3006d00f63c2803d003a011443286190f5a0cd43c4878b0f0e1d2c1838188808b0114051801d000a03a63c689550fe60132056c677009b0c9c01b40458f1600f43c480450b660132051c78b0f0a00f4051801d0f0e1e24473876d0f1a1d2c141824701d21d74176882904fe1c7416583bf127a0aec0b5822d015a1b42074c9550fe61fd2051c78b0f0a00f430c87ad0f121db43a580a30ba205ac48d403d800a007401e867d0ce220ec09e403d803a23543c6876d051a03f407c801d000a03fc01b80e9064e19dc2e7875d0f0e1e2c01e857911120bbc44d817d11620d9c2288459025103fe07c801d0c1219dc175875d007b1e1c3c2878b119609241df82cb122212ec45582570d6600f207ec01d11aa1e3407c87af11d61e1c3c2875d0f161db40e5874b02ae0efc13188cb059612ec032881904ad03e600e800501fa252c18f80f881fb001400e88d501fa0bac19180ff006e1e2c3b6878d0e96232c3d3827902be0e9a07fc01d11aa03f419182eb000a03fa0a4c66d029200340b98567087e053632684c2829304fc20e845e81ff1e1c3c280370f161db43c6874b0ef610942d98889077e0f3c1be88e9044903f600e8677000a03e637a8609006d02d62bc857f0f05019e02c88dc801310a42264005803a019c06a80050c0e19b40048031006a00e632583d28013002430386770cda085405a8a40801300c424e800c800b1e343c5803500620074033800500120c940a48979139a26c41f185cf113500263c68067000a007407c80bb0cfa00c401a80390f361d943ba82af0ea6093c176826300b220242488009076a12bc488872a8073019c00280f901f90026004803881fb007405d867d0f121d743b681cb0f5a1d2c12782831182098c1c5889681f3019c0188035003a272c305897105d6086407f842f01521d74455876c800b00143c2406786420074338864f00cd004e00e8676800b00140fa87870f12004c3b68317029a28443c587ad03121e32009c01d002603562fe87f080a7054407e4013800a1eb40ea875d003a001c19a878700a6138c0fa84e7118a1a543c4847d0f5600d4051860702921d2c0d881cb050609fc0ab80fd02ce004c1b183c3076e1dec00c89ab0822) (ReplayFast.packedGroup 6 0x131a121c4e1098d006626584c7082a006211cc4db0059080647b84c6836b08040da423787fa168c0d789eb057d08d618482bf13060dcc1ac853d092908c64c888250f69000e3da85f50a661fec200800306d614e41a8857103ed08be0208077066223da0c0c97706360604155826c845b1a0c4a8422b8972123a114c07f020d046e34181d2822b046c08a87d483f7096c0fd40cb819600a444a41e5932a0792105c2670415088e1568730828b0a340a2419386ca064a004c58b0011072618889b8837f066c0df40a38d0a028a006c1c9001905d6146876c82c305840d681750445089e24b843910da0ed2111c077054209c2110c26d053a00ea103c99101b20e020f2c1e50b5106d610381b483ff1b3c0ff421f80ca2452008c4a5002105b60a98721115209540678028827714640a5829b0d39026e34d824d04c902460b6813b00061002036c45d0a32052c268404b85ae0e8c129806c808301dc4498497075e2834431827511f6026c025809107250006412824f0082000438c41dd874a00da0b2c2eb120503264b380c8829305e40b2819b120503c60ee822a814319fc07880a1029103c633f897301e106fe14f81be84331a1c1c8818483cb169c006c1c70382079401b83eb06d2003210bc6850cb2122429641098616042210ac4330171084e0d68160842304dc1288260841b0eac446420b84d6268a0ccc2a30331082611f844a808b15b449c81df100900ae0158044812716a44dd863c8023004404942078aea1ed2101c5db0f6907de46286a902d906164068184809709a402541f590be1ffc4db803683e700d414e819b0d2d01ae021806a83df16d405641ed8a621e220ebc8e50f2903e631e8a03048103c633f80f903d9010612787bf0d6e0bf4416820701ea10d438c802f00860104367864912020adc0eb859881df082c07740c985620adc06480f083db0c3c01b41298b160ea4257812883d329643c241e58392070404880af07de00b20f1c58d12f5018e3df80630cbd078623280850a4d06ce11f81e08147028c0d941e18546261a006c00d0059073e13681cf04e9076603f89fe83ab27fc2b341d38b1225ea0e7c2a112b9072e14887428327064c1cd41bf94c229441374093823a0a5404941bd800a1d0a0ddc58b107d06e6110863c836f13fc42d41498a1e05220d9c687047e11b44e041b188c600da0d6c4fb09fe00da0d5c58902f2158203dc63900f6185a0cfc2a1033d04a6249848f00ea04a20d1c41b08dd067e03b881483370c441898036832f21342f38932832309f412380f481471954051418d825e1a1c06a417d89d61032096c57b08b208941ca86250bba0e0401440a3847e11b42c680a30c82172c4178873027a04b422482050ffa0d720a2c5bb05aa05542a587ca82830bec47a413f8bba0be4330410189d603b428d40bf8af205f2059c4a310a10036059800c80fb01f4006405580aa003204cc0bf0019025e248849709560ed2024c2490ece091c3aa818b0d0a0c2445786ad05be1934325884104da0124080853d042600dc0068145039a00ac0f18357027e20f437b8099012e0e240a0870a83170c2445786ad05be0dcc1ac844f01de078c016884102e2012400681cd0b8a27940a24189800a28da0a5c11b0a3d018e3a780630e9904863be87910f2a0dc43cb40f98a1e270a072c4dd1019037e11b8a4e81070264139403382961e3a018c0330062185a025c04b001901be01880de80cf0394149871b0e2e1c5413b800500761ccc184806700de09ba033c0e50e7600143a187150e2e00ec399830904ee0a4c38d88630e72139407c81890316282415f80b7017a20bc090873f032229840c6823d037a00dc3ff800d08be020c033863a832300143a189310e790636530826d02fe07320c5c0e5000a1c5c01d82df0e65062607280050e2a1c5c01d873301f21a0c33a40f981ca1cec149871b0e2e1c5413b80f9000a00ec39988630e720b7c35680b7017e062c1cf87e10311062e00287430e82266c39f41898f8a048637381450019039638b82770e2a0a4c342871b025e039407c835f06b607ac4fa826d01f30c541848743012a1cca072c71b025e062c072812106c1039638d812f031203e401b8465031603940c682eb062a0d043a188cf1469063638d812f031903e607c871a831b0d7c0f58870831704bc0c480f9006e119427a852c81f304bc18980f909ba11ac4de852c831308dc51041858d0a19620bbc619010e187a0b9c449002505ae222855482cf16a422185ac82cb180413d410b821600da0abc31b12690546114857d031505362b583d88293144401b40bb88b202ea0a1c1c9058904f6343819a80e7123c27d849300e6123a094c417088104261868036820f125c24883a90971040e2e0846b0c6d03fe0bc8589036d03f62e7895a81f31a14406835a81df078c12140e98d6e120441640d98cbe082433140d58546207a05dc11d094a1482056c25904aa033c0f086dc814b027c36a40a3847e1634491409f804e07044f040818902199a03cc4ab105501ce2468109088101c62478417088204242494067887604fa031c4e5000a1d5a02bc2cf02c9014e1a786a0809f00143c7404d921e0e1c297404588d6084201ec76711a61d8a014c5b9131d00960bc86f0803310f41fd400980320a8c004823f143e0d2401b8123004a))) (q (q (ReplayFast.packedGroup 6 0x79439282e300a900fe0158786807300e4444403d8186044201cc1f108cd00ae3c78039007a00fc015405384920b2c09c887e807f165c3b6817500a607b403e875d05e60924165887f0e3a22ac0ef803e80a71db403c80ff034100fe1588257029e00fc06380ea80571e3c3b680530056135410784e1098e1d7405482f31155020e07188d880a7135401c802b007a1a0404980530cb227ac235878901c6289432f815f09c2131c15c8082805700f401c876d00561d74165816311b203f439b40358b1205e44ac81f480571a0426a80530ffe256c049865905c227ac01a815d08d600ac0bd809d01f215641e383ed07a1024e02984d5105e195405b8131049a131a046c68109aa13cc12084c707ca25ac3e38497095a0b4203ec5bf0d0213540da838e809b01343b688eb101e1d7203cc5ed0b7e1a0440384d50cb227ac23581030b12024a02bc5330f15014e26a8244807b1e3c3b6803d009a1b1427084d500ae1d7201ec76d007a00e443b876d0cc2198c2e784e10d02135426380b7105e196416489eb066e11ac0dc403d85ee1d2a01cc17501da014c079809b00e611f428a80390ef200f403c87730a1214c404c875907d212843308197060202e201ec0390ef203cc04d874700fa1efc01e407d80721d1c3bc805301e6026c28483a90ff200f604c87588073014c079809b00e612ac01e811700f21e8c423805301e6026c08b84ab0b9e13542798241098e06dc0d9889309220fe4471807d007214aa03cc08d00f2180c0d6411780a6026c0b0803d0ed21d5c19f805909e620ca01ec16100a603cc04d80ed022e04fc23e85150256233432f866109c20bec03c8215007901e604681d900f104ae2e785d5011a13541064117809a1b14270880b027e11f428a85170ec6090c3a8408d8752023409540ed8eee0a343bb87a900a6026c0b0811701d901ce25585690f5a0ea403940ed8ece11f428a88b909c2145c3d0816901da079a0b4c6610bd21f4a0b0c09b013203ca0aac33d13260ce204dc78f013623643b6892901361e140a080f30b9e014c0aa820302ea1d74381816103761d2a0b0c24f01d20cfc10f864882ab05042a485970ece045c0fe871081371db40aa878d01e6137c3c284ef014a07b43c4854f0cbe04fc23f809a82ab1e3407985d5014a1e220a8c7370f4e0542088c1110f1d04ae0d685168223114c46c40f380a6145402784df0f161e341dc85b30ba6197c444861f0856100c22d86fb08ce1bcc1c140c3855a1e3c3c6857902aa1e2a04cc0c309aa090409584f3098e06cc1fc82e1038202f401b8099057e08741e940c38b8e04aa052c4d50149014e029878e814b03cc04f80a503ca13e427a82e30339014e3b6805305e6069c3ae82eb01860e7c09540c385ee0bcc08880c281e7180c300862d01e5030e3bd878511b215bc0618789014a180c300862c8223173c061c0c30eb9014e0298660814b135405280f38c061804055c037017a131a029c78d00a6069a02bc37b098d014e05a877b00a61d2c05581690eba03cc02b829705320582079c0f31171015e23e85dd0bb6175410188c50d2a1b3402b84550b72082c1be88df0a6a0e741e0405780ae21d408881618e6e058439241698b9e030e0f4874a815717543c4877b0bb6173c2cb85150f0a07a43ae81410406092c0f280c3051a02ac105816883cb1f140f240ab8c2617d43228535122a0f9c055802108aa16e41be84cf081d02ae02b816901560aca125c6af050e1cb438141e9813e1b5427c84f5006e071c18d891680a717543c4877b0bb60a0c029847d03d21d7412787f901ea0e2c101800109520f3412541e98b9e027c095c4f30da9014e14185d50f12173c0f4878500a61d74127882d01d205043248065122a080a029c4d5013e1b5427084f909ea014c01b8725038e201c4f087dd025601520f3c1e7067107f60fe82ba834f069c3c5424b80ae0442121c24f01ea1f4a0d3c1a70f1a1e3c2e988d881e703cc455424189e609020d3c78b0f1e0ab43c680b502ab235c29987cb02aa053c44e828f0ba6262407b81a6841b1d8c51e88ab117202a4121420b8b72224204dc24b0135031628d80c5041906d61f8811f0991069e0da8800822f1ea4179876682230cdc19c8111022d035e292834d13c20fd406b41478b1e051c0d341cf920a20542c5820a822f045c112418d839e0b020c4c189051e1e5206ac123047e1904140818d01a909561fc85a6831b106c26240e581ca06320d1c683068619ac19986590346280a028c12300a1094e0b381348467051c1954135838204d408484bf0465086e16f821b100e180408486a68437201c4ca85a707ee0fe41f88109006e0b741aa42038bba080a0d2c6ed034a080c32f41e593e2169a0a1c5a708e627c208fc0bd0a4a0792004c00903c503c622c80f1083d022e342808a81cf08fc4178683023d015605b814301ce208402a4075850e130a028c075095e01420d9c3f70985047e173819882170fc426140e58d0e203417382df105e0394235866b1406042c10c401d909e044c1f4811e801306cc2c6823f043600742fb800884a31a0c11f896d0b9220bc406819880cf0a44033424189aa130a0f5c099098d027601b87ff0119020e296852713f602740414035806a11942fb863d0c6e07ac2c48240849b13d401b413d88ca04f2122c0bd09f2) (ReplayFast.packedGroup 6 0x40430d838112ca1484393811900510096010801b001e010c012875d00c6088c32e83d680b31d2c02c85d511b608ea012c0210086006c00788770049016647588770e96014c478898907d2267407a88c5026e247a029c6b70eb900d63ce874f006a1d82021c0210036003c47588770972010a013c47d0d6e1efc17e84e100f9003e00082df009a00bc32c821b001e0d141a381090466059a007c58f00020b7c373839f115e056c0d48353028d000e00082df004e02dc345800f07ee000a017c04d0002192c3e282b5005e1a2c1fb8036809b000426d84d90f8a00b40e08252807b000401e84db09b2194c016810d026900f6000821b0c9600bc4ff803c809700040e481ac808700cc409874a807f1e343c4803310150086000868500420164032804d00b61e8c029804b09aa010c02e803e80a7016c02c80690041013602d802100b20134034404380021a1416f8309031622bc32c829d01de010a026c00109aa0264015804d00a61d72034c0010d0a135412084f3009a131c1f883f90a8e0b4404b405b8042016c02c406580e602d202dc00109aa0904279804d07e2145c238880d042d012e0e5829300961cba02cc78f004211f400085150f1a1e2c2298047017e0a3c44e875d085603dc17f80b8809704bc1cc8212808f1e2c00b8a2e80831e2c019828e80430084027403f8a62000434284d50056013401b81c9037a054c196803f0a8900860208021008e0004342804b0eba000426a802b009a014e04a81c9006d013626a89988097000416f83090d5a062c45786e7053e0a740e3818309a5011e000878d10ee145402386470e9600d426a875d05be022c02d87c4808f00040f6874b0f1224a438e85770eba005c39b40418082013a010c0210f1d011601f8542808722943e2402189aa00840008041014a00ac3ae809502f2282c48181c903aa066c0b581b280831e3426a878b113a029c233402189aa00843c7402b8056000201fc5b10a7e228432c402180421e3443b8515014a23ac3ae874b006b0fa407a82fd0d6e1efc41687d3040601940ac40218f1a0004342878f0e9621dc01088eb006a1d7407481d6806b262c3c5402180420002017c00105be0c3432c82c1015e1f12015c4f900aa131c0c280b10f8900963ae874b0d6e1fe4270807480430b7c32c878b113a0a3c27082eb09860b6c17a40139366232a000c0050001000e0ca801280031db43c7802500060004010801f05e61d72010c0250006000400f802b0f0e1d7401087890b2e198c27484eb131a00bc3678052804303fc01d401f8b7e047c00f84d90369007e0ab89eb05820b1418e81c1006e00b41fb84db0d15003e02a8239098d00063c780250c3200ac00780010eda000c01285bf023e003c01581750f0e26443a5878903da0bdc4298707131a01144cb8247124a24dc324866109c208c402184c70d3e1c642668406801f009400185bf0bda16a40d7804d000600942df85ed0b4e0fc412a811f100e26540a189eb0582209c26d81ea80031e1c3b6874b0f120bdc141875d11b21adc13f88571256044c21a80010702003a008c2c509b613644bf400f823a1b440aa40038f1e000c526876d007e000c3c587070e960044012802b1172198c3ae82eb001e007a008c78500561eac383874b004a186445c865f01b20504411875d0bc60c1423082eb0df61c0435c802102ea0042010c57f0b0201b439b83fd02f227ac0c64011860a1b442f185cf0e9614cc2a486190c1e04ec0088069071606ac39b87a7008e28cc01083bb0325004608e88a7018a034c06881fa801f08bc0c088f680071db4007803f09d613a43c5878901c6020c512856d055a215433082f90c1e00bc0ff8002801f1db403c803f09d613a427284e1001e004200fc041020e060403f87ff006e20e41d8822a802300ac012878b0a66198446c82eb05f20bdc23083810e961ae40208725001608dc01a804b0d3a1cdc2c0860e801f01e401f84eb09d213942708025005619742e7878b0a66179423086b9003e00443ae8a3f033e003a008c01f00821c94083883912b601643bd80110e6d007e00f874b00b2091c0838649011201aa03ec82d00020164044810680f300fc030c4e50f09015626c810a804b1db401287ad00561e3c3c380550f1a05d43c486c710aa22c40a288d30e960e2c32f84e109d213ac24b87e500b201dc392811d074608943ea82f9067901563c78929004b00943b6403d813e079426d82e3016e131c09888f6804b1e3401f803d00561e3c26f805511b221543a586c7004a16c4403810d11ee00dc0208228804b228c012817680ab137c3c6803f007a00ac3c7805500f201843a54025804a1cda030c5dd0bb6173c03e86290ef6021c030817d0b7616e430e812d022a052c290865d01a60cea03ec02512321cdc0af829702a101862e784590946286c0be8737040605e40cf86130ace1c941c5811d01760f3405984d10cba034c030407980561e3c01e803f00aa17742ed85cf0a920bdc141807d0c521dec043817d0702032c30e821100f101f61d489190fa2057c0a84079850617742ed84590946286c0be802f0d92091c0b787bc80ab17742ed85cf0f561e1427288b90eba214c3a580550ef606ec39b87a7028a01e42dc861b022a147a03cc8df08ae242410386e280ab173c04f84e5116602cc266810f023a)) (q (ReplayFast.packedGroup 6 0xec39b878b0e96015c12387a703de1c82005c00d000e000c002800b147d003600380050006007c51f400b80021a0c16f83090d5a007405b80bd053e20bc099822d06ba08f43f04003809e001c00980030013000416f80930115000e00680070026196c00588770012000c3a6875f03f220b2001c003000e196c006801300160004051823f0d06002426a887711d61d7425b80170b1225dc0f0803709f2003a005c0010d06002a00bc65b11ce19243a5882d05fa038c0404013801a000400480170025000e0038003002b00042df84d50116049401582e70a4a0792001c009001a000c009c75d03a21e12006c00700260004341823f053a0034051800909aa072401b846509ea097a009c0070026006c32d801901c6005200dca05000100660008a050f1100562a480090cb600543c285490386239c44c86b10efd005600081c9053a08fc341858d07b601ec40680e710c20d840cd883d010a21a42654013800e000414e823f0d06004c292831301f60d7a009c0130b7e000411f86830c7a078c21b8866801704bc07282088013001c00d878f0002001c341801501ce002401080190016006c51c81c3002e1e2c3c4875d1236255c0af82eb044200ca004c0230011008600a80190016001c01280010546039c00d823f0d06000c01088f700aa2034082819906c221843f081230346035c2928077044e293a00ac00700361e3c003801b0016006400a8025005220bc2e58001047e163434183db101a1f840168027053a07241b088f7107a131a016c001016e0ad41004029800208fc2c6868307b620340f1807b0cb200c410e80e0804b000411f858d0d060f6c40685bf03c625b4292886b040a21b200ac00700361e3c00c84b90016001c00d8001004a005400b80278f161e240198956802b0004341829d002a01bc47b8491091e25ac0474025803212e40058007004223dc248848f084e01fc4b5852510cd00862df80010be61e6421b80de8037028400040198032001c00080a3001608fc341801b053a012c00684d50482131c4b58497039200744d7813d006d007600082df0469006e005808d000d0066003800b011a004e00085bf047e1a0c14e81c9001a149401b8465149d0036093831306bd002e00980070b12000411f8683001604a41d483db101a00343ff863f018206c2006c86b040a041a005c001000e162400986830016039c128811b086e03543ff400b8002001c005823f0b12003425c858912ee01c447b83af020e0b4400c4013800e16244bb885f035a00dc007c001024e13542638219016220ba006c29d033e006c43c400b80021a0c2f685bf03a5001e002878f0f1a003c006800b000e09740108001002600ec0c3801d01b6239c01283e90226213c36588c50d2613943c986a90df21e540488842804b01dc41888f7004d00760cf81650cc6208c0c44013801e00340058007000200740098309129a00a445780db0049004e0098a4a8053000414f81bf0c6a260c0bf8885075a0fcc1bb837901b90076007800d0002001c0058021003a036c01487650b66167c3ad865f09c20e344784029801a036c007800b000e0004184894d115e00960d78801116d00764b1819f0eca23c444e400d8016001c0108001001e003400e803a804701dc01180511062077200ec01d030e0cd4012402780ee125c1c584ec804b213c1f48113118a1b341c086d10af224a43c481ed0cbe234c078836d0e39007614f8089066a067c0e787850ef6139405980cd00390036003800d0eb9008e25787b0801f00843c3400d801a0002005c0010016003c0238702801f008400580070f0e0054007875c802b000414e82df06121ab441e88af03e607140b881cc801f044c42783e90f6a17d401c878a8017001c000800b0e06003618486ad073e22bc0e3800d017a02dc01b87c5005a169c22480548017002c14987248017008400380010f0e000c007818704ba1d7439287891096002a007c14900c20594331400b87d215e40a685311016210c0cb87d7060207dc2dc8136800f1e343a580070e060084003887711d600d40c3884f0dda03d43da88c50d7a1aa4007875c800f1e3401e88770e9600840038025002a0ab4044884f00161cda00ac579055a022400083350e9e1cec12381530016176c216861f0b7202b2005c6ed0af2000419a82470322054c4548381117a033c36d82d903b600a4011818f0c4a1a441de8014800f00bc0058021000e00ec3b34007805e002c010828511d600ec3b087450e661c7c4d9805f000e213c3768381004e1ed2017c02f055a002c1428001066a0aa401f87a50e821edc024815303dd00fe017803d808e0002017c74b005e00843c384e50f0a002c39b803d12521e240f68576805f1e34010800b050a1e1c3a583030e6e1c943d38247000e03d442781a50702009e48a816c801f236c4ce882d049e0bf4064400b8016003c020878c8017008443b802511d600d4005806100a61d2a005c02110ee00944758035001613ac3c6874b0eba236c01387888017009400587310cbe173c34740258042000e00082df009a00bc281802511ee06540b98003013e0792012c1b30155002e010800b0f0e21dc00786d909d613943a58121007e009c3ae400f802e0002005c0210016006c05a818710ee003c47580430f1a016401284cd0eba018c1f48035109e) (q (ReplayFast.packedGroup 1 0x142c080090eba13540008685000614cc3d38249008a1512002c007000600140058a3f0b7e000416f811f002208b2005c0030016001443b8001066a) (ReplayFast.packedGroup 0 0x7000a005400187370002000c03340018f16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2173217 : (runProg 6 (evenMask 217) (s2173217,get4 s2173217 0) p2173217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h42 h45 h58 h59 h61 h64 h122 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u109 := (R (R (R Z4114 u42 42) u45 45) u106 106)
  have u50 := (R (R (R Z4116 u42 42) u106 106) u114 114)
  have u60 := (R (R (R Z4120 u42 42) u106 106) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2173217 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1124 7),(R u6 Z1915 6),Z2844⟩,⟨(R Z521 u67 67),Z1381,Z2183,(R u126 Z3304 126)⟩,⟨(R u71 Z723 71),Z1550,Z2416,Z3742⟩,⟨Z942,Z1720,(R u60 (R u50 Z2662 50) 60),Z4107⟩⟩,⟨⟨(R u6 Z262 6),Z1163,(R u70 Z1951 70),(R (R Z2881 u64 64) u184 184)⟩,⟨Z575,Z1409,(R u60 Z2233 60),Z3375⟩,⟨(R Z763 u8 8),Z1575,(R (R Z2461 u64 64) u176 176),Z4019⟩,⟨Z996,Z1774,Z2729,Z4154⟩⟩,⟨⟨(R u1 Z379 1),(R Z1210 u72 72),(R u71 Z1999 71),Z2911⟩,⟨(R Z627 u69 69),(R (R Z1477 u89 89) u125 125),(R u109 Z2317 109),Z3469⟩,⟨(R u1 Z811 1),Z1615,(R (R (R u50 Z2562 50) u58 58) u178 178),Z4044⟩,⟨Z1039,(R Z1822 u164 164),Z2782,Z1039⟩⟩,⟨⟨Z484,(R (R Z1344 u59 59) u155 155),Z2042,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u70 Z674 70),(R u126 Z1516 126),Z2382,Z3613⟩,⟨Z900,Z1639,(R Z2643 u113 113),Z4082⟩,⟨(R u6 Z1077 6),Z1850,Z2819,(R u6 Z1077 6)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1130 7),(R u6 Z1923 6),Z2849⟩,⟨Z527,(R u26 Z1386 26),(R (R Z2194 u59 59) u171 171),(R Z3315 u124 124)⟩,⟨(R u71 Z730 71),Z1561,(R u109 Z2421 109),Z3756⟩,⟨Z952,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2680,(R (R Z4117 u42 42) u106 106)⟩⟩,⟨⟨(R u70 Z278 70),Z1181,(R u7 Z1965 7),Z2890⟩,⟨Z580,(R (R Z1425 u90 90) u124 124),(R u60 Z2243 60),Z3384⟩,⟨Z777,Z1581,Z2483,Z4026⟩,⟨Z1001,Z1780,(R (R Z2748 u113 113) u125 125),Z4164⟩⟩,⟨⟨(R u65 Z405 65),(R u57 (R u26 Z1223 26) 57),(R u71 Z2004 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u6 Z641 6),Z1481,(R (R u109 (R Z2327 u105 105) 109) u125 125),Z3505⟩,⟨(R (R Z840 u89 89) u113 113),Z1623,Z2594,Z4065⟩,⟨Z1048,Z1830,(R u126 Z2793 126),Z1048⟩⟩,⟨⟨(R Z495 u3 3),Z1356,Z2049,Z3247⟩,⟨Z686,(R Z1528 u90 90),Z2390,Z3639⟩,⟨Z913,(R u1 Z1649 1),Z2647,Z4089⟩,⟨(R u70 Z1093 70),(R u109 Z1880 109),Z2824,(R u70 Z1093 70)⟩⟩⟩,⟨⟨⟨Z161,(R u71 Z1146 71),(R u70 Z1935 70),Z2855⟩,⟨(R Z551 u140 140),(R u60 (R u26 Z1390 26) 60),(R (R Z2219 u105 105) u123 123),Z3320⟩,⟨Z745,Z1565,Z2427,Z3824⟩,⟨Z979,Z1752,(R (R Z2695 u114 114) u124 124),Z4124⟩⟩,⟨⟨(R u71 Z311 71),Z1190,(R u7 Z1973 7),Z2896⟩,⟨(R u109 Z610 109),(R (R Z1450 u61 61) u157 157),Z2267,Z3390⟩,⟨(R Z786 u72 72),Z1585,(R u57 (R u50 Z2490 50) 57),Z4033⟩,⟨Z1019,Z1789,Z2753,Z1019⟩⟩,⟨⟨(R u26 Z433 26),(R u57 Z1231 57),Z2019,(R u126 Z3198 126)⟩,⟨(R u6 Z651 6),(R u26 Z1486 26),(R (R (R Z2354 u42 42) u45 45) u62 62),Z3545⟩,⟨(R u26 Z856 26),Z1629,(R (R Z2616 u59 59) u179 179),Z4071⟩,⟨(R Z1056 u69 69),Z1837,Z2807,(R Z1056 u69 69)⟩⟩,⟨⟨Z504,(R (R Z1372 u89 89) u123 123),(R Z2060 u72 72),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z697 7),Z1537,(R Z2404 u45 45),Z3645⟩,⟨Z926,(R u65 Z1670 65),(R u50 Z2651 50),Z4094⟩,⟨(R u70 Z1103 70),(R u109 Z1886 109),Z2835,(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨Z187,(R u71 Z1153 71),(R u70 Z1944 70),Z2859⟩,⟨Z560,(R u60 Z1394 60),Z2223,Z3351⟩,⟨Z752,Z1570,(R (R Z2456 u64 64) u176 176),Z3868⟩,⟨Z985,(R Z1768 u3 3),Z2713,Z4141⟩⟩,⟨⟨Z368,Z1200,(R u71 Z1991 71),Z2907⟩,⟨Z618,Z1457,(R (R Z2275 u106 106) u124 124),Z3427⟩,⟨(R u1 Z798 1),(R (R Z1610 u64 64) u160 160),(R u57 Z2499 57),Z4038⟩,⟨Z1032,Z1799,(R u50 Z2765 50),Z1032⟩⟩,⟨⟨Z474,(R (R (R u26 Z1293 26) u58 58) u154 154),Z2028,(R u126 (R Z3208 u125 125) 126)⟩,⟨(R u70 Z667 70),(R Z1505 u62 62),(R u126 (R u109 Z2363 109) 126),Z3551⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z1635,Z2630,Z4077⟩,⟨(R u6 Z1069 6),Z1845,Z2813,(R u6 Z1069 6)⟩⟩,⟨⟨Z512,(R u26 Z1376 26),(R u57 Z2080 57),(R u126 Z3292 126)⟩,⟨(R u71 Z714 71),Z1543,(R u109 Z2412 109),Z3670⟩,⟨Z933,Z1693,(R u60 (R u50 Z2658 50) 60),Z4101⟩,⟨(R u7 Z1116 7),(R u109 Z1895 109),Z2839,(R u7 Z1116 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u7 Z1126 7),(R u6 Z1918 6),Z2845⟩,⟨(R Z522 u67 67),(R u60 Z1382 60),Z2185,(R u126 Z3305 126)⟩,⟨(R u71 Z726 71),Z1552,Z2418,Z3743⟩,⟨(R Z947 u67 67),(R (R Z1742 u66 66) u114 114),(R u60 Z2664 60),Z4109⟩⟩,⟨⟨(R u6 Z263 6),Z1168,Z1952,(R (R Z2884 u64 64) u184 184)⟩,⟨Z577,Z1418,(R u60 Z2240 60),Z3376⟩,⟨Z771,Z1576,Z2474,Z4020⟩,⟨Z998,Z1775,Z2736,Z4157⟩⟩,⟨⟨(R u1 Z383 1),(R Z1212 u72 72),(R u71 Z2000 71),(R u57 Z2926 57)⟩,⟨Z633,(R Z1478 u125 125),(R (R u109 (R Z2323 u105 105) 109) u125 125),Z3472⟩,⟨(R u65 Z821 65),Z1616,(R (R (R u50 Z2563 50) u58 58) u178 178),Z4047⟩,⟨Z1041,(R Z1823 u164 164),Z2783,Z1041⟩⟩,⟨⟨Z487,(R (R Z1345 u59 59) u155 155),Z2043,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u70 Z676 70),(R u126 Z1517 126),Z2387,Z3632⟩,⟨Z902,Z1640,(R (R Z2644 u113 113) u123 123),Z4084⟩,⟨(R u70 Z1086 70),Z1852,Z2820,(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1139 71),(R u6 Z1924 6),Z2850⟩,⟨Z532,(R u26 Z1387 26),(R (R Z2195 u59 59) u171 171),Z3317⟩,⟨(R u71 Z732 71),Z1562,(R u109 Z2422 109),Z3811⟩,⟨(R Z973 u148 148),Z1746,Z2683,(R (R Z4118 u42 42) u106 106)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1184 u8 8),(R u7 Z1967 7),Z2891⟩,⟨Z586,(R (R Z1427 u90 90) u124 124),Z2254,Z3385⟩,⟨Z778,Z1582,Z2484,Z4027⟩,⟨Z1002,Z1783,(R Z2750 u125 125),Z1002⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u57 (R u26 Z1225 26) 57),Z2005,(R u126 (R u122 Z3195 122) 126)⟩,⟨(R u6 Z647 6),(R u26 Z1482 26),(R (R u109 (R Z2328 u105 105) 109) u125 125),Z3519⟩,⟨Z845,Z1625,Z2607,(R (R Z4066 u42 42) u106 106)⟩,⟨(R Z1051 u69 69),Z1831,(R u126 Z2794 126),(R Z1051 u69 69)⟩⟩,⟨⟨(R Z496 u3 3),Z1365,Z2051,Z3257⟩,⟨(R u7 Z688 7),Z1534,Z2392,Z3641⟩,⟨Z916,(R u1 Z1653 1),(R u50 Z2648 50),Z4090⟩,⟨(R u70 Z1097 70),Z1881,Z2829,(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u71 Z1148 71),(R u70 Z1938 70),Z2856⟩,⟨(R Z552 u140 140),(R u60 (R u26 Z1391 26) 60),(R (R Z2220 u105 105) u123 123),Z3324⟩,⟨Z746,Z1566,Z2433,Z3825⟩,⟨Z981,Z1754,(R (R Z2697 u114 114) u124 124),Z4126⟩⟩,⟨⟨(R u71 Z312 71),Z1193,(R u7 Z1976 7),Z2902⟩,⟨Z612,(R (R Z1451 u61 61) u157 157),(R (R Z2270 u106 106) u124 124),Z3412⟩,⟨(R Z787 u72 72),Z1586,(R u57 (R u50 Z2493 50) 57),Z4034⟩,⟨Z1022,(R Z1794 u67 67),(R u50 Z2754 50),Z1022⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R u26 Z1286 26),Z2022,(R u126 (R u122 Z3201 122) 126)⟩,⟨(R u6 Z653 6),(R u26 Z1487 26),(R u109 Z2357 109),Z3546⟩,⟨(R u50 (R u26 Z860 26) 50),Z1631,(R (R Z2618 u59 59) u179 179),Z4072⟩,⟨Z1057,Z1839,Z2808,Z1057⟩⟩,⟨⟨Z506,(R Z1373 u123 123),(R Z2061 u72 72),(R Z3261 u125 125)⟩,⟨(R u7 Z701 7),Z1538,(R u109 Z2409 109),Z3661⟩,⟨Z928,(R u65 Z1673 65),Z2653,Z4096⟩,⟨Z1105,(R u109 Z1889 109),Z2836,Z1105⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u71 Z1155 71),(R u70 Z1946 70),Z2862⟩,⟨Z569,(R u60 Z1395 60),Z2228,Z3353⟩,⟨Z755,Z1571,(R (R Z2458 u64 64) u176 176),Z4015⟩,⟨Z986,(R Z1769 u3 3),(R (R Z2721 u61 61) u181 181),Z4142⟩⟩,⟨⟨(R u1 Z370 1),Z1202,(R u71 Z1993 71),Z2908⟩,⟨(R u109 Z619 109),Z1462,(R u109 Z2304 109),Z3441⟩,⟨(R u1 Z804 1),(R (R Z1611 u64 64) u160 160),(R u57 Z2502 57),Z4040⟩,⟨Z1034,Z1800,(R u50 Z2766 50),Z1034⟩⟩,⟨⟨Z477,(R (R (R u26 Z1295 26) u58 58) u154 154),(R Z2033 u8 8),Z3211⟩,⟨(R u70 Z668 70),Z1509,(R u126 (R u109 Z2365 109) 126),Z3598⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1636,Z2639,Z4078⟩,⟨(R u6 Z1071 6),Z1847,Z2814,(R u6 Z1071 6)⟩⟩,⟨⟨Z513,(R u26 Z1378 26),(R (R Z2086 u42 42) u45 45),(R u126 Z3293 126)⟩,⟨(R u71 Z717 71),Z1544,Z2413,Z3689⟩,⟨Z935,(R u50 Z1696 50),(R u50 Z2659 50),(R (R Z4102 u42 42) u106 106)⟩,⟨(R u7 Z1118 7),(R Z1901 u69 69),Z2840,(R u7 Z1118 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u7 Z1127 7),(R u6 Z1920 6),Z2846⟩,⟨(R Z525 u67 67),(R u60 Z1384 60),(R (R Z2191 u59 59) u171 171),(R u126 Z3306 126)⟩,⟨(R u71 Z727 71),Z1553,(R u109 Z2419 109),Z3746⟩,⟨(R Z950 u67 67),(R (R (R Z1743 u66 66) u106 106) u114 114),(R u60 Z2665 60),(R (R Z4113 u42 42) u106 106)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1172,Z1958,(R (R Z2885 u64 64) u184 184)⟩,⟨Z578,(R (R Z1423 u90 90) u124 124),Z2241,Z3380⟩,⟨Z772,Z1578,Z2476,(R (R Z4021 u42 42) u106 106)⟩,⟨Z999,Z1777,Z2742,Z4158⟩⟩,⟨⟨(R u65 Z396 65),(R Z1213 u72 72),(R u71 Z2002 71),(R u57 Z2927 57)⟩,⟨(R u6 Z635 6),(R (R Z1479 u89 89) u125 125),(R u109 (R Z2324 u105 105) 109),Z3498⟩,⟨(R u65 Z824 65),Z1620,(R (R (R u50 Z2565 50) u58 58) u178 178),Z4063⟩,⟨Z1043,(R Z1824 u164 164),(R u126 Z2787 126),Z1043⟩⟩,⟨⟨Z490,(R (R Z1346 u59 59) u155 155),Z2045,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u70 Z679 70),(R u126 Z1522 126),Z2388,Z3633⟩,⟨Z905,(R u1 Z1644 1),(R Z2645 u123 123),Z4085⟩,⟨(R u70 Z1089 70),(R (R Z1874 u5 5) u45 45),Z2821,(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u71 Z1142 71),(R u6 Z1925 6),Z2853⟩,⟨Z538,(R u60 (R u26 Z1388 26) 60),Z2214,Z3318⟩,⟨Z735,Z1563,(R u109 Z2424 109),Z3817⟩,⟨(R Z975 u148 148),Z1748,Z2692,(R (R Z4119 u42 42) u106 106)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1186 u8 8),(R u7 Z1968 7),Z2892⟩,⟨(R (R Z602 u5 5) u45 45),Z1428,Z2256,Z3386⟩,⟨Z781,Z1583,Z2485,Z4028⟩,⟨Z1003,Z1784,(R (R Z2751 u113 113) u125 125),Z1003⟩⟩,⟨⟨Z421,(R u57 (R u26 Z1226 26) 57),Z2011,(R u126 (R u122 Z3196 122) 126)⟩,⟨(R u6 Z648 6),Z1483,Z2329,Z3522⟩,⟨(R u26 Z847 26),Z1626,Z2613,Z4067⟩,⟨(R Z1053 u69 69),Z1833,(R Z2802 u114 114),(R Z1053 u69 69)⟩⟩,⟨⟨(R Z500 u3 3),(R (R Z1370 u89 89) u123 123),Z2054,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z694 7),Z1535,Z2399,Z3642⟩,⟨(R Z919 u3 3),(R u1 Z1655 1),(R u60 (R u50 Z2649 50) 60),(R (R Z4091 u42 42) u106 106)⟩,⟨(R u70 Z1100 70),(R u109 Z1883 109),Z2833,(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u71 Z1150 71),(R u70 Z1940 70),Z2857⟩,⟨(R Z553 u140 140),Z1392,(R Z2221 u123 123),Z3327⟩,⟨Z749,Z1567,Z2435,Z3854⟩,⟨Z982,Z1760,(R (R Z2699 u114 114) u124 124),Z4127⟩⟩,⟨⟨(R u71 Z313 71),Z1194,(R u7 Z1978 7),Z2903⟩,⟨(R u109 Z613 109),(R (R Z1453 u61 61) u157 157),(R (R Z2272 u106 106) u124 124),Z3415⟩,⟨(R Z789 u72 72),Z1587,(R u57 (R u50 Z2496 50) 57),Z4035⟩,⟨(R Z1025 u5 5),(R Z1795 u67 67),(R u50 Z2759 50),(R Z1025 u5 5)⟩⟩,⟨⟨Z448,(R (R (R u26 Z1291 26) u58 58) u154 154),Z2023,(R u126 (R u122 Z3202 122) 126)⟩,⟨(R u70 Z661 70),(R u26 Z1492 26),(R u126 (R u109 Z2358 109) 126),Z3547⟩,⟨(R u50 (R u26 Z863 26) 50),Z1633,(R (R Z2619 u59 59) u179 179),Z4073⟩,⟨(R u6 Z1063 6),Z1841,Z2811,(R u6 Z1063 6)⟩⟩,⟨⟨Z507,(R (R Z1374 u89 89) u123 123),(R Z2062 u72 72),(R Z3262 u123 123)⟩,⟨(R u7 Z704 7),Z1540,(R u109 Z2410 109),Z3663⟩,⟨Z929,(R u65 Z1679 65),(R u60 Z2655 60),Z4097⟩,⟨Z1110,Z1890,Z2837,Z1110⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u71 Z1156 71),(R u70 Z1949 70),Z2863⟩,⟨Z572,Z1406,(R u60 Z2229 60),Z3372⟩,⟨Z758,Z1572,(R (R Z2459 u64 64) u176 176),Z4017⟩,⟨Z992,(R Z1772 u3 3),(R (R Z2722 u61 61) u181 181),Z4143⟩⟩,⟨⟨(R u1 Z373 1),Z1204,(R u71 Z1994 71),Z2909⟩,⟨(R u109 Z622 109),Z1468,(R u109 Z2306 109),Z3443⟩,⟨(R u1 Z806 1),(R (R Z1612 u64 64) u160 160),(R u57 Z2503 57),Z4042⟩,⟨Z1035,Z1812,(R Z2777 u62 62),Z1035⟩⟩,⟨⟨Z478,Z1322,(R Z2034 u8 8),Z3231⟩,⟨(R u70 Z670 70),Z1510,(R u126 Z2369 126),Z3602⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z1637,(R (R Z2641 u113 113) u123 123),(R (R Z4079 u42 42) u106 106)⟩,⟨(R u6 Z1073 6),Z1848,Z2815,(R u6 Z1073 6)⟩⟩,⟨⟨Z516,(R u60 (R u26 Z1379 26) 60),Z2170,(R u126 Z3294 126)⟩,⟨(R u71 Z720 71),Z1547,Z2414,Z3696⟩,⟨Z937,(R u50 Z1705 50),(R u50 Z2660 50),Z4103⟩,⟨(R u7 Z1120 7),Z1905,Z2841,(R u7 Z1120 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u7 Z1129 7),(R u6 Z1921 6),Z2847⟩,⟨(R Z526 u67 67),(R u60 Z1385 60),(R (R Z2193 u59 59) u171 171),Z3310⟩,⟨(R u71 Z729 71),Z1558,(R u109 Z2420 109),Z3754⟩,⟨Z951,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2679,(R (R Z4115 u42 42) u106 106)⟩⟩,⟨⟨(R u70 Z277 70),Z1178,(R u7 Z1962 7),Z2886⟩,⟨Z579,(R (R Z1424 u90 90) u124 124),(R u60 Z2242 60),Z3382⟩,⟨Z775,Z1579,Z2482,Z4022⟩,⟨Z1000,Z1778,(R (R Z2747 u113 113) u125 125),Z4161⟩⟩,⟨⟨(R u65 Z399 65),(R u57 (R u26 Z1220 26) 57),(R u71 Z2003 71),(R u57 Z2928 57)⟩,⟨(R u6 Z638 6),(R (R Z1480 u89 89) u125 125),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3501⟩,⟨(R u65 Z830 65),Z1622,(R (R (R u50 Z2567 50) u58 58) u178 178),Z4064⟩,⟨Z1045,Z1828,(R u126 Z2788 126),Z1045⟩⟩,⟨⟨Z493,Z1354,Z2048,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨Z682,(R u126 Z1523 126),Z2389,Z3635⟩,⟨Z907,(R u1 Z1647 1),(R (R Z2646 u113 113) u123 123),Z4086⟩,⟨(R u70 Z1091 70),(R (R Z1878 u5 5) u45 45),Z2823,(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1144 71),(R Z1926 u166 166),Z2854⟩,⟨(R Z550 u140 140),(R u26 Z1389 26),(R (R Z2217 u105 105) u123 123),Z3319⟩,⟨Z739,Z1564,Z2425,Z3823⟩,⟨(R Z977 u148 148),Z1749,(R (R Z2694 u114 114) u124 124),(R (R Z4122 u42 42) u106 106)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1187 u8 8),(R u7 Z1971 7),Z2893⟩,⟨Z609,Z1430,Z2258,Z3388⟩,⟨Z784,Z1584,Z2487,Z4031⟩,⟨Z1004,Z1786,(R (R Z2752 u113 113) u125 125),Z1004⟩⟩,⟨⟨(R u26 Z424 26),(R u57 Z1229 57),Z2017,(R u126 (R u122 Z3197 122) 126)⟩,⟨(R u6 Z650 6),Z1484,(R (R (R Z2352 u42 42) u45 45) u62 62),Z3524⟩,⟨(R u50 (R u26 Z854 26) 50),Z1628,(R (R Z2615 u59 59) u179 179),Z4069⟩,⟨(R Z1055 u69 69),Z1835,Z2806,(R Z1055 u69 69)⟩⟩,⟨⟨Z503,(R (R Z1371 u89 89) u123 123),(R Z2059 u72 72),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z695 7),Z1536,Z2401,Z3644⟩,⟨(R Z921 u3 3),(R u1 Z1656 1),(R u50 Z2650 50),Z4092⟩,⟨(R u70 Z1102 70),Z1884,Z2834,(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u71 Z1152 71),(R u70 Z1941 70),Z2858⟩,⟨Z558,(R u60 Z1393 60),(R (R Z2222 u105 105) u123 123),Z3328⟩,⟨Z751,Z1569,Z2437,Z3866⟩,⟨Z984,Z1763,Z2700,Z4128⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1198,(R u71 Z1988 71),Z2906⟩,⟨(R u109 Z616 109),(R (R Z1454 u61 61) u157 157),(R (R Z2273 u106 106) u124 124),Z3425⟩,⟨(R u1 Z795 1),(R (R Z1609 u64 64) u160 160),(R u57 (R u50 Z2497 50) 57),(R (R Z4037 u42 42) u106 106)⟩,⟨(R Z1027 u5 5),(R Z1798 u67 67),(R u50 Z2760 50),(R Z1027 u5 5)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),(R (R (R u26 Z1292 26) u58 58) u154 154),Z2025,(R u126 (R u122 Z3203 122) 126)⟩,⟨(R u70 Z664 70),(R u26 Z1493 26),(R u109 Z2359 109),Z3550⟩,⟨Z872,Z1634,(R (R Z2620 u59 59) u179 179),Z4076⟩,⟨(R u6 Z1065 6),Z1842,Z2812,(R u6 Z1065 6)⟩⟩,⟨⟨Z510,Z1375,(R u57 Z2078 57),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z706 7),Z1541,(R u109 Z2411 109),Z3668⟩,⟨Z931,(R (R Z1687 u105 105) u113 113),(R u60 Z2656 60),Z4098⟩,⟨(R u7 Z1113 7),(R u109 Z1892 109),Z2838,(R u7 Z1113 7)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1158,(R u70 Z1950 70),(R (R Z2880 u64 64) u184 184)⟩,⟨Z574,Z1407,(R u60 Z2231 60),Z3373⟩,⟨(R Z760 u8 8),Z1573,(R (R Z2460 u64 64) u176 176),Z4018⟩,⟨Z995,Z1773,(R (R Z2726 u61 61) u181 181),Z4153⟩⟩,⟨⟨(R u1 Z377 1),Z1207,(R u71 Z1997 71),Z2910⟩,⟨(R u109 Z625 109),(R (R Z1476 u89 89) u125 125),(R u109 Z2311 109),Z3446⟩,⟨(R u1 Z808 1),(R (R Z1613 u64 64) u160 160),(R u50 Z2560 50),Z4043⟩,⟨Z1037,(R Z1820 u164 164),(R u126 Z2781 126),Z1037⟩⟩,⟨⟨Z480,Z1339,Z2038,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u70 Z673 70),(R u126 Z1511 126),(R u126 Z2371 126),Z3610⟩,⟨Z898,Z1638,(R (R Z2642 u113 113) u123 123),Z4080⟩,⟨(R u6 Z1074 6),Z1849,Z2817,(R u6 Z1074 6)⟩⟩,⟨⟨Z519,Z1380,Z2181,Z3299⟩,⟨(R u71 Z721 71),Z1549,Z2415,Z3703⟩,⟨Z939,(R (R Z1715 u2 2) u42 42),(R u60 (R u50 Z2661 50) 60),Z4105⟩,⟨(R u7 Z1122 7),(R u6 Z1912 6),Z2843,(R u7 Z1122 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2173217 ok2173217)
