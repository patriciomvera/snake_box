import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2476559 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68726792478797) (lf 155653) (lf 155653)) (node (lf 106113677893785) (lf 3522875) (lf 106113677893785) (lf 106113677893785)) (node (lf 94300641405253634983526424) (lf 131952670539816) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 14027448523)) (node (node (lf 647175) (lf 140203773452463) (lf 647175) (lf 647175)) (node (lf 127005338443943) (lf 3375461) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115557187757) (lf 136353804124246) (lf 106115557187757) (lf 106115557187757)) (lf 712729)) (node (node (lf 17044108140563) (lf 1720444884026638398) (lf 17044108140563) (lf 17044108140563)) (node (lf 7315267629) (lf 139269) (lf 7315267629) (lf 7315267629)) (lf 12953575613) (lf 69825364418639)) (node (node (lf 102814874558611) (lf 3211543) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557187603) (lf 16107233392) (lf 3557187603) (lf 3557187603)) (lf 14027382921) (lf 131407143297191))) (node (node (node (lf 1335443) (lf 139104127639781) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 3490115) (lf 11208532131) (lf 11208532131)) (node (lf 101716973658265) (lf 139650057355316) (lf 101716973658265) (lf 101716973658265)) (lf 12396716465226540220432)) (node (node (lf 139273) (lf 16175194349) (lf 139273) (lf 139273)) (node (lf 26940786647049) (lf 3178861) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356244535) (lf 128658296356966) (lf 35738356244535) (lf 35738356244535)) (lf 12765570287955625000986)) (node (node (lf 118208171548823) (lf 16980582593) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228259887) (lf 14227767301) (lf 4228259887) (lf 4228259887)) (lf 5570617411) (lf 778273)) (node (node (lf 6241361941) (lf 3359011) (lf 6241361941) (lf 6241361941)) (node (lf 11363464594523139899412) (lf 12483436602) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 50033081278531) (lf 66528037642281))) (node (node (node (lf 581639) (lf 9298226494919463764140) (lf 581639) (lf 581639)) (node (lf 88255274414891845003001860) (lf 3457357) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 33539064422427) (lf 119859250413626) (lf 33539064422427) (lf 33539064422427)) (lf 5704933397)) (node (node (lf 3422773267) (lf 16712016057) (lf 3422773267) (lf 3422773267)) (node (lf 6789194545579406164104) (lf 3391859) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 96111964126363120197550110) (lf 68725718605901)) (node (node (lf 2214797333) (lf 3293443) (lf 2214797333) (lf 2214797333)) (node (lf 12819226791) (lf 16912449541) (lf 12819226791) (lf 12819226791)) (lf 11953940565910645915652) (lf 106993846205060452603936802)) (node (node (lf 2214846487) (lf 3457321) (lf 2214846487) (lf 2214846487)) (node (lf 11437260579666835849238) (lf 16107315312) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5167996997) (lf 16712016101))) (node (node (node (lf 630829) (lf 69826438291535) (lf 630829) (lf 630829)) (node (lf 1368103) (lf 3277145) (lf 1368103) (lf 1368103)) (node (lf 33539064504365) (lf 138551351017536) (lf 33539064504365) (lf 33539064504365)) (lf 1761367)) (node (node (lf 83417800140907063963435012) (lf 208915598770236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816082665643) (lf 3391869) (lf 102816082665643) (lf 102816082665643)) (lf 140200551866551) (lf 995415378645057692)) (node (node (lf 828750302635262088) (lf 3293453) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 91882494649641645491191824) (lf 12483354682) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 12027736546106338197510) (lf 129757943210180)) (node (node (lf 14966579355) (lf 3277107) (lf 14966579355) (lf 14966579355)) (node (lf 35737953558553) (lf 126454038577176) (lf 35737953558553) (lf 35737953558553)) (lf 15906513101) (lf 58830516477995)))) (node (node (node (node (lf 286727) (lf 62129722662957) (lf 286727) (lf 286727)) (node (lf 864779649611399312) (lf 3162431) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 101717107974313) (lf 100067638165556) (lf 101717107974313) (lf 101717107974313)) (lf 13893198023)) (node (node (lf 9961593105864873607174) (lf 9372022478413690945710) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 127005875298467) (lf 3539301) (lf 127005875298467) (lf 127005875298467)) (node (lf 103916399665309) (lf 126458467762266) (lf 103916399665309) (lf 103916399665309)) (lf 8120868889)) (node (node (lf 47832447000599) (lf 2089151) (lf 47832447000599) (lf 47832447000599)) (node (lf 90673421238059478307651620) (lf 10200743941) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12953559225) (lf 122610245099679)) (node (node (lf 120409073868947) (lf 3162395) (lf 120409073868947) (lf 120409073868947)) (node (lf 3959840803) (lf 16912539772) (lf 3959840803) (lf 3959840803)) (lf 15637979273) (lf 1071984270166769830))) (node (node (node (lf 1089541) (lf 139104127639725) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 3293509) (lf 1351717) (lf 1351717)) (node (lf 136902151184553) (lf 117659958689846) (lf 136902151184553) (lf 136902151184553)) (lf 1080978823360118928)) (node (node (lf 1187977) (lf 16175177961) (lf 1187977) (lf 1187977)) (node (lf 89464347826477860678582308) (lf 3342701) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 35738356211759) (lf 139653412798566) (lf 35738356211759) (lf 35738356211759)) (lf 14967087323)) (node (node (lf 118209782145171) (lf 1144052860462170304) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449468971) (lf 14630469637) (lf 7449468971) (lf 7449468971)) (lf 97322144410151951708749891) (lf 6241787937)) (node (node (lf 10537361557) (lf 3178789) (lf 10537361557) (lf 10537361557)) (node (lf 103366442524820) (lf 14228267092) (lf 103366442524820) (lf 103366442524820)) (lf 12175328513094859710530) (lf 136904835916005))) (node (node (node (lf 1630343) (lf 62129856929871) (lf 1630343) (lf 1630343)) (node (lf 125905424130211) (lf 3178833) (lf 125905424130211) (lf 125905424130211)) (node (lf 32439015923739) (lf 131953878499386) (lf 32439015923739) (lf 32439015923739)) (lf 6241820741)) (node (node (lf 10403094675) (lf 2072795) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034123400) (lf 3539315) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96114251522628260181950494) (lf 6241820701)) (node (node (lf 88520954929301) (lf 3449251) (lf 88520954929301) (lf 88520954929301)) (node (lf 1450033) (lf 139271) (lf 1450033) (lf 1450033)) (lf 117111747289283) (lf 59930162520101)) (node (node (lf 4228112411) (lf 3244331) (lf 4228112411) (lf 4228112411)) (node (lf 105015642742935) (lf 16912621692) (lf 105015642742935) (lf 105015642742935)) (lf 6241787981) (lf 136905372803241))) (node (node (node (lf 1679505) (lf 132507192090855) (lf 1679505) (lf 1679505)) (node (lf 56628003282983) (lf 3490139) (lf 56628003282983) (lf 56628003282983)) (node (lf 68723570860061) (lf 125358553464916) (lf 68723570860061) (lf 68723570860061)) (lf 47834326425623)) (node (node (lf 117108257235091) (lf 1711436585126035516) (lf 117108257235091) (lf 117108257235091)) (node (lf 129204361715875) (lf 3506557) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588751548574) (lf 6376087639)) (node (node (lf 50029859676187) (lf 3244303) (lf 50029859676187) (lf 50029859676187)) (node (lf 132504104607919) (lf 14228185172) (lf 132504104607919) (lf 132504104607919)) (lf 15503777987) (lf 1062977070777794724)) (node (node (lf 8191210140627843104918) (lf 3473717) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279136281) (lf 138548666662936) (lf 66524279136281) (lf 66524279136281)) (lf 1695823) (lf 13355929156955920744490)))) (node (node (node (node (lf 548899) (lf 68726792429613) (lf 548899) (lf 548899)) (node (lf 3422855203) (lf 3350935) (lf 3422855203) (lf 3422855203)) (node (lf 106115288719513) (lf 117659824472116) (lf 106115288719513) (lf 106115288719513)) (lf 16040714439)) (node (node (lf 1302663) (lf 62129856913489) (lf 1302663) (lf 1302663)) (node (lf 8486322021408760414342) (lf 3457383) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139101174472885) (lf 138553095848026) (lf 139101174472885) (lf 139101174472885)) (lf 52233044189259)) (node (node (lf 47832447049751) (lf 17114718431) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686309) (lf 12080021509) (lf 11879686309) (lf 11879686309)) (lf 12953460897) (lf 1004422578034032798)) (node (node (lf 2214830107) (lf 3490077) (lf 2214830107) (lf 2214830107)) (node (lf 31339638579237) (lf 10201735192) (lf 31339638579237) (lf 31339638579237)) (lf 127556637982856) (lf 66527500755045))) (node (node (node (lf 565253) (lf 139104396091597) (lf 565253) (lf 565253)) (node (lf 55528357404707) (lf 3227975) (lf 55528357404707) (lf 55528357404707)) (node (lf 9150449853405433594024) (lf 128655075131446) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 5704933395)) (node (node (lf 1204243) (lf 8892402629997261095088) (lf 1204243) (lf 1204243)) (node (lf 89464347826477860678565896) (lf 3342703) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 69823350956063) (lf 139653681234026) (lf 69823350956063) (lf 69823350956063)) (lf 1810525)) (node (node (lf 7896026205551489900678) (lf 138555110064320) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91277957943850287122169894) (lf 15435874309) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 111063963566275) (lf 7181475939)) (node (node (lf 12684894365) (lf 3162407) (lf 12684894365) (lf 12684894365)) (node (lf 1499191) (lf 14630920282) (lf 1499191) (lf 1499191)) (lf 120410416439491) (lf 16175145191))) (node (node (node (lf 6198790635083801870468) (lf 62129856897071) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 99517413531813) (lf 3277139) (lf 99517413531813) (lf 99517413531813)) (node (lf 11584825526706189451290) (lf 116561118134336) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12544200348022960848916)) (node (node (lf 15944596496403) (lf 2089147) (lf 15944596496403) (lf 15944596496403)) (node (lf 32438613270563) (lf 3424633) (lf 32438613270563) (lf 32438613270563)) (lf 140200686117051) (lf 68725718556701)) (node (node (lf 101715094462601) (lf 3178761) (lf 101715094462601) (lf 101715094462601)) (node (lf 62125695688745) (lf 10201653272) (lf 62125695688745) (lf 62125695688745)) (lf 15369609413) (lf 13134568226422340206628)) (node (node (lf 6375858207) (lf 3522861) (lf 6375858207) (lf 6375858207)) (node (lf 855785096552431766) (lf 98966247473176) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315628109) (lf 1925227))) (node (node (node (lf 1679517) (lf 132507192058063) (lf 1679517) (lf 1679517)) (node (lf 56628540203047) (lf 3375457) (lf 56628540203047) (lf 56628540203047)) (node (lf 68723839311917) (lf 136353669906516) (lf 68723839311917) (lf 68723839311917)) (lf 14899929238)) (node (node (lf 99516339658901) (lf 16980484317) (lf 99516339658901) (lf 99516339658901)) (node (lf 1053944578930204834) (lf 3408255) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 35738356260913) (lf 8523604055)) (node (node (lf 32437673615379) (lf 3391763) (lf 32437673615379) (lf 32437673615379)) (node (lf 132504104607913) (lf 14630838362) (lf 132504104607913) (lf 132504104607913)) (lf 118211393151171) (lf 61029808365607)) (node (node (lf 2214846489) (lf 3424567) (lf 2214846489) (lf 2214846489)) (node (lf 31339638497305) (lf 102265856147496) (lf 31339638497305) (lf 31339638497305)) (lf 7449747535) (lf 1941613)))) (node (node (node (node (lf 1597573) (lf 110016824881924623227781164) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 3473729) (lf 6644097059) (lf 6644097059)) (node (lf 136901614297241) (lf 128654940913716) (lf 136901614297241) (lf 136901614297241)) (lf 5436465229)) (node (node (lf 1695903) (lf 111225344864161882050265136) (lf 1695903) (lf 1695903)) (node (lf 31338833174565) (lf 3359083) (lf 31338833174565) (lf 31338833174565)) (node (lf 139100905971869) (lf 131956697071716) (lf 139100905971869) (lf 139100905971869)) (lf 52232909905995)) (node (node (lf 87421443301523) (lf 17114800369) (lf 87421443301523) (lf 87421443301523)) (node (lf 8707709976289488486564) (lf 12482723845) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5033730115) (lf 778333)) (node (node (lf 2214830101) (lf 3522847) (lf 2214830101) (lf 2214830101)) (node (lf 33538661720085) (lf 12080783412) (lf 33538661720085) (lf 33538661720085)) (lf 43435877294147) (lf 66527500754985))) (node (node (node (lf 1613957) (lf 9298240007368016167116) (lf 1613957) (lf 1613957)) (node (lf 55528894308389) (lf 3244363) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638710399019) (lf 139650191573046) (lf 34638710399019) (lf 34638710399019)) (lf 6107586627)) (node (node (lf 5570207763) (lf 203416228479026) (lf 5570207763) (lf 5570207763)) (node (lf 97318121824393) (lf 3457393) (lf 97318121824393) (lf 97318121824393)) (node (lf 69823216705583) (lf 138555109113976) (lf 69823216705583) (lf 69823216705583)) (lf 6241869853)) (node (node (lf 13745439023113) (lf 3219847) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040468655) (lf 16107044869) (lf 16040468655) (lf 16040468655)) (lf 55531042021443) (lf 6913024067)) (node (node (lf 14832607389) (lf 3326247) (lf 14832607389) (lf 14832607389)) (node (lf 34638307581975) (lf 15436226662) (lf 34638307581975) (lf 34638307581975)) (lf 1053955576194228418) (lf 15638257833))) (node (node (node (lf 237573) (lf 61030076833871) (lf 237573) (lf 237573)) (node (lf 6641602578041397330052) (lf 3408215) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222026805) (lf 126456722931776) (lf 35738222026805) (lf 35738222026805)) (lf 14765695124)) (node (node (lf 46732801122323) (lf 1144052859522465978) (lf 46732801122323) (lf 46732801122323)) (node (lf 10994520702001000833058) (lf 3539321) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200686117039) (lf 121510733455517)) (node (node (lf 720660063086346376) (lf 3178765) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 62126769446957) (lf 12080701492) (lf 62126769446957) (lf 62126769446957)) (lf 1630279) (lf 130307766132933)) (node (node (lf 12819112095) (lf 3244337) (lf 12819112095) (lf 12819112095)) (node (lf 31339772813353) (lf 116558433779736) (lf 31339772813353) (lf 31339772813353)) (lf 14832738507) (lf 59930565173291))) (node (node (node (lf 385041) (lf 140203773485287) (lf 385041) (lf 385041)) (node (lf 96218610196643) (lf 3514795) (lf 96218610196643) (lf 96218610196643)) (node (lf 95507501207548606221221916) (lf 125358687682646) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 712789)) (node (node (lf 6641530511650192507012) (lf 210015244632158) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094009387) (lf 3539327) (lf 4094009387) (lf 4094009387)) (lf 11806208975238779502624) (lf 69825364451415)) (node (node (lf 10404224882845128286226) (lf 3227925) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8855301943827363070096) (lf 15436144742) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8486466157489704943750) (lf 13208337187768711561254)) (node (node (lf 4362346525) (lf 3211577) (lf 4362346525) (lf 4362346525)) (node (lf 66524816023593) (lf 119858042454056) (lf 66524816023593) (lf 66524816023593)) (lf 6375989319) (lf 62129722712109))))) (node (node (node (node (node (lf 286725) (lf 68726792478765) (lf 286725) (lf 286725)) (node (lf 725166411895472272) (lf 3178813) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 94300641436780481776779288) (lf 136350717116456) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 14027448519)) (node (node (lf 385055) (lf 9372026984762366017742) (lf 385055) (lf 385055)) (node (lf 127005875314855) (lf 3391845) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557187741) (lf 138552827412566) (lf 106115557187741) (lf 106115557187741)) (lf 8120885273)) (node (node (lf 30238247673875) (lf 1720444884026638398) (lf 30238247673875) (lf 30238247673875)) (node (lf 4094009381) (lf 1187845) (lf 4094009381) (lf 4094009381)) (lf 12953575609) (lf 69825364418591)) (node (node (lf 120407060603027) (lf 3227927) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959873587) (lf 16643981319) (lf 3959873587) (lf 3959873587)) (lf 15637995657) (lf 130857454854342))) (node (node (node (lf 1597587) (lf 130307900350669) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 3178821) (lf 11476967587) (lf 11476967587)) (node (lf 136901614280873) (lf 102266795671606) (lf 136901614280873) (lf 136901614280873)) (lf 14027448525)) (node (node (lf 270353) (lf 16175194345) (lf 270353) (lf 270353)) (node (lf 57727649128485) (lf 3195245) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356244527) (lf 131956831289446) (lf 35738356244527) (lf 35738356244527)) (lf 12765570287955624935450)) (node (node (lf 118209782161559) (lf 16980517057) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449485359) (lf 14228168788) (lf 7449485359) (lf 7449485359)) (lf 6644359235) (lf 6376005665)) (node (node (lf 6241624093) (lf 3391779) (lf 6241624093) (lf 6241624093)) (node (lf 11363464596172608667668) (lf 12885426193) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979639883) (lf 13282196222757368004648))) (node (node (node (lf 1122439) (lf 1957999) (lf 1122439) (lf 1122439)) (node (lf 88255274414894044026257412) (lf 3490125) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638576115755) (lf 125356808634426) (lf 34638576115755) (lf 34638576115755)) (lf 51132995625029)) (node (node (lf 5570256915) (lf 16712007864) (lf 5570256915) (lf 5570256915)) (node (lf 8560118009301034123428) (lf 3424627) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96114251527134608856891438) (lf 68725718605853)) (node (node (lf 1677893641) (lf 3326211) (lf 1677893641) (lf 1677893641)) (node (lf 16040452263) (lf 16912523388) (lf 16040452263) (lf 16040452263)) (lf 13758931139) (lf 1876069)) (node (node (lf 4228128799) (lf 3522857) (lf 4228128799) (lf 4228128799)) (node (lf 11437260579116744491030) (lf 16643981329) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6241755211) (lf 136904835899561))) (node (node (node (lf 9887797121271134814212) (lf 69826438291503) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 30239321546787) (lf 3359067) (lf 30239321546787) (lf 30239321546787)) (node (lf 33539064504349) (lf 139650862661696) (lf 33539064504349) (lf 33539064504349)) (lf 6376054855)) (node (node (lf 83418980732527781374738436) (lf 208915598639164) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102815948431523) (lf 3416479) (lf 102815948431523) (lf 102815948431523)) (lf 140200551833775) (lf 1135028616763637916)) (node (node (lf 1269787) (lf 3326221) (lf 1269787) (lf 1269787)) (node (lf 106114751783085) (lf 12885426183) (lf 106114751783085) (lf 106114751783085)) (lf 12027736550504384708614) (lf 129757943210148)) (node (node (lf 12819095703) (lf 3375413) (lf 12819095703) (lf 12819095703)) (node (lf 66524816023607) (lf 128653061865496) (lf 66524816023607) (lf 66524816023607)) (lf 14832738501) (lf 13355938164705535475786)))) (node (node (node (node (lf 548871) (lf 68727060930637) (lf 548871) (lf 548871)) (node (lf 1335331) (lf 3277119) (lf 1335331) (lf 1335331)) (node (lf 101717107974297) (lf 102266661453876) (lf 101717107974297) (lf 101717107974297)) (lf 14966972619)) (node (node (lf 1302673) (lf 1974385) (lf 1302673) (lf 1302673)) (node (lf 127005875364007) (lf 3359079) (lf 127005875364007) (lf 127005875364007)) (node (lf 139100906021045) (lf 128657491050586) (lf 139100906021045) (lf 139100906021045)) (lf 991257)) (node (node (lf 30238650327059) (lf 17114718431) (lf 30238650327059) (lf 30238650327059)) (node (lf 11879686315) (lf 10201636888) (lf 11879686315) (lf 11879686315)) (lf 12953559217) (lf 140202699579599)) (node (node (lf 837756402579759250) (lf 3195163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959840787) (lf 17046683655) (lf 3959840787) (lf 3959840787)) (lf 127557309087940) (lf 130857387475110))) (node (node (node (lf 73733) (lf 139104396091621) (lf 73733) (lf 73733)) (node (lf 29139809902627) (lf 3342661) (lf 29139809902627) (lf 29139809902627)) (node (lf 136902151184537) (lf 119858981978166) (lf 136902151184537) (lf 136902151184537)) (lf 5839167571)) (node (node (lf 1319057) (lf 16175177937) (lf 1319057) (lf 1319057)) (node (lf 89464347790445215167578120) (lf 3211631) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 35738356211743) (lf 131957099724906) (lf 35738356211743) (lf 35738356211743)) (lf 14832853195)) (node (node (lf 118209782210711) (lf 139654890193088) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243495) (lf 14630821978) (lf 4228243495) (lf 4228243495)) (lf 13356277955) (lf 663585)) (node (node (lf 12684861595) (lf 3195173) (lf 12684861595) (lf 12684861595)) (node (lf 101167217803412) (lf 14362001425) (lf 101167217803412) (lf 101167217803412)) (lf 113813212455107) (lf 15638257893))) (node (node (node (lf 1122313) (lf 62129856929839) (lf 1122313) (lf 1122313)) (node (lf 99517413499043) (lf 3211601) (lf 99517413499043) (lf 99517413499043)) (node (lf 11584834534455804051498) (lf 136351925076026) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6241820693)) (node (node (lf 10403111059) (lf 2072763) (lf 10403111059) (lf 10403111059)) (node (lf 8560118009301034107016) (lf 3252619) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691405495) (lf 8389369933)) (node (node (lf 84122774184073) (lf 3482023) (lf 84122774184073) (lf 84122774184073)) (node (lf 26941189365801) (lf 1187847) (lf 26941189365801) (lf 26941189365801)) (lf 125907840311491) (lf 55531981545509)) (node (node (lf 6375596059) (lf 3260715) (lf 6375596059) (lf 6375596059)) (node (lf 104465954168998) (lf 17046683665) (lf 104465954168998) (lf 104465954168998)) (lf 7315529805) (lf 16175145129))) (node (node (node (lf 1286277) (lf 140203907735787) (lf 1286277) (lf 1286277)) (node (lf 56628540153895) (lf 3178845) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738221977645) (lf 126458065109076) (lf 35738221977645) (lf 35738221977645)) (lf 12617996332616565440534)) (node (node (lf 99516339626131) (lf 2072813) (lf 99516339626131) (lf 99516339626131)) (node (lf 837765199746654370) (lf 3539325) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371810785588751483038) (lf 6376087631)) (node (node (lf 32437539397651) (lf 3260687) (lf 32437539397651) (lf 32437539397651)) (node (lf 106114751766697) (lf 14362001415) (lf 106114751766697) (lf 106114751766697)) (lf 14430101703) (lf 1892455)) (node (node (lf 1318945) (lf 3522869) (lf 1318945) (lf 1318945)) (node (lf 35737953542185) (lf 139648178307096) (lf 35737953542185) (lf 35737953542185)) (lf 5436465227) (lf 13355938164155175485482)))) (node (node (node (node (lf 9518817198302440767492) (lf 110016382146554406048989228) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644080675) (lf 3375425) (lf 6644080675) (lf 6644080675)) (node (lf 136902151184567) (lf 119858847760436) (lf 136902151184567) (lf 136902151184567)) (lf 16040845519)) (node (node (lf 1433735) (lf 62129722695729) (lf 1433735) (lf 1433735)) (node (lf 8486322024707295297670) (lf 3506535) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 139101174472877) (lf 139652607492186) (lf 139101174472877) (lf 139101174472877)) (lf 52233044189211)) (node (node (lf 84023517438318590189256710) (lf 17114833145) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12684992677) (lf 12080685108) (lf 12684992677) (lf 12684992677)) (lf 7121298999747529801888) (lf 1144036915530088606)) (node (node (lf 1946378261) (lf 3522845) (lf 1946378261) (lf 1946378261)) (node (lf 33538661834789) (lf 11274616849) (lf 33538661834789) (lf 33538661834789)) (lf 127557309087880) (lf 57731273498665))) (node (node (node (lf 1122437) (lf 139104396091565) (lf 1122437) (lf 1122437)) (node (lf 55528894275619) (lf 3342663) (lf 55528894275619) (lf 55528894275619)) (node (lf 9150449853405433495704) (lf 131953610063926) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 6107619411)) (node (node (lf 1543675923) (lf 811091) (lf 1543675923) (lf 1543675923)) (node (lf 97318121824421) (lf 3375473) (lf 97318121824421) (lf 97318121824421)) (node (lf 34638576148527) (lf 136355548954736) (lf 34638576148527) (lf 34638576148527)) (lf 6241869909)) (node (node (lf 7896026205551422750854) (lf 3162371) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879702699) (lf 15436128358) (lf 11879702699) (lf 11879702699)) (lf 1613893) (lf 6778806339)) (node (node (lf 14832378013) (lf 3211559) (lf 14832378013) (lf 14832378013)) (node (lf 34638441930791) (lf 15301640209) (lf 34638441930791) (lf 34638441930791)) (lf 129206509461699) (lf 132506789404841))) (node (node (node (lf 237585) (lf 69826572574799) (lf 237585) (lf 237585)) (node (lf 125905692598437) (lf 3342675) (lf 125905692598437) (lf 125905692598437)) (node (lf 11584834533905444192282) (lf 117660629778496) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 121510330671253)) (node (node (lf 29138736029715) (lf 1925339) (lf 29138736029715) (lf 29138736029715)) (node (lf 58827831877675) (lf 3449251) (lf 58827831877675) (lf 58827831877675)) (lf 106115691372719) (lf 105181121517887267174711324)) (node (node (lf 88520954912905) (lf 3211529) (lf 88520954912905) (lf 88520954912905)) (node (lf 62126769446959) (lf 11274616839) (lf 62126769446959) (lf 62126769446959)) (lf 15369674949) (lf 13134550210374361710628)) (node (node (lf 86441664369572614550798358) (lf 3522863) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 104465886920854) (lf 100065759117336) (lf 104465886920854) (lf 104465886920854)) (lf 100344827939109294114947140) (lf 61030211084363))) (node (node (node (lf 1679533) (lf 132507192058031) (lf 1679533) (lf 1679533)) (node (lf 88858040197222780681601030) (lf 3408225) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723839311901) (lf 138552693194836) (lf 68723839311901) (lf 68723839311901)) (lf 14430027926)) (node (node (lf 117108525703317) (lf 16980353213) (lf 117108525703317) (lf 117108525703317)) (node (lf 1417261) (lf 3441023) (lf 1417261) (lf 1417261)) (lf 35738356260897) (lf 8523604047)) (node (node (lf 50029859659795) (lf 3490067) (lf 50029859659795) (lf 50029859659795)) (node (lf 7084346957107568115856) (lf 15301640199) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 127007486173379) (lf 13208364209916567371846)) (node (node (lf 4362346527) (lf 3473719) (lf 4362346527) (lf 4362346527)) (node (lf 66524279119913) (lf 105564391079976) (lf 66524279119913) (lf 66524279119913)) (lf 5302214727) (lf 62129722712165)))) (node (node (node (node (lf 1204359) (lf 132507057873125) (lf 1204359) (lf 1204359)) (node (lf 3422904355) (lf 3522881) (lf 3422904355) (lf 3422904355)) (node (lf 106115288703145) (lf 131953475846196) (lf 106115288703145) (lf 106115288703145)) (lf 62127843434573)) (node (node (lf 1695919) (lf 13577312605488510795824) (lf 1695919) (lf 1695919)) (node (lf 31339370061863) (lf 3391851) (lf 31339370061863) (lf 31339370061863)) (node (lf 9298023808194401632412) (lf 136354743648356) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 52232909840411)) (node (node (lf 100615582834835) (lf 17114800321) (lf 100615582834835) (lf 100615582834835)) (node (lf 1433647) (lf 12483338298) (lf 1433647) (lf 1433647)) (lf 5570601027) (lf 6376104017)) (node (node (lf 4093911069) (lf 3178785) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608782372) (lf 12214255633) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 50033081294923) (lf 66528037642341))) (node (node (node (lf 73735) (lf 9298240007368016167084) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 3293515) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638710399003) (lf 105565599039546) (lf 34638710399003) (lf 34638710399003)) (lf 6107586579)) (node (node (lf 1812127763) (lf 2039929) (lf 1812127763) (lf 1812127763)) (node (lf 101716168335497) (lf 3482023) (lf 101716168335497) (lf 101716168335497)) (node (lf 69823216705567) (lf 139654620758136) (lf 69823216705567) (lf 69823216705567)) (lf 51133398294605)) (node (node (lf 1677910037) (lf 3227907) (lf 1677910037) (lf 1677910037)) (node (lf 11745452199) (lf 16107217008) (lf 11745452199) (lf 11745452199)) (lf 55531042086981) (lf 6913024035)) (node (node (lf 8117414157133615939732) (lf 3375401) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11437260579666835947558) (lf 15704342545) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1053962173398221003) (lf 136905372803301))) (node (node (node (lf 368645) (lf 61030076833839) (lf 368645) (lf 368645)) (node (lf 8412490009117514285188) (lf 3424599) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738222026797) (lf 128655746220096) (lf 35738222026797) (lf 35738222026797)) (lf 14295793812)) (node (node (lf 29139004497941) (lf 2072701) (lf 29139004497941) (lf 29139004497941)) (node (lf 10994736874783114616866) (lf 3187075) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200686117023) (lf 139103053766861)) (node (node (lf 828750302635278484) (lf 3195149) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 62126769446953) (lf 12214255623) (lf 62126769446953) (lf 62126769446953)) (lf 56630687883331) (lf 130307766132901)) (node (node (lf 14966595743) (lf 3260721) (lf 14966595743) (lf 14966595743)) (node (lf 31339772813337) (lf 117657945423896) (lf 31339772813337) (lf 31339772813337)) (lf 15906480331) (lf 59930564976683))) (node (node (node (lf 647185) (lf 131407411994831) (lf 647185) (lf 647185)) (node (lf 100616656707747) (lf 3195235) (lf 100616656707747) (lf 100616656707747)) (node (lf 95509714830349899919622172) (lf 126458199326806) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 8120885333)) (node (node (lf 7822122132367603810436) (lf 210015244632126) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7315234859) (lf 57349) (lf 7315234859) (lf 7315234859)) (lf 11806208975238511067168) (lf 52232909938719)) (node (node (lf 10404368998033204142098) (lf 3277077) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691421747) (lf 15704342535) (lf 3691421747) (lf 3691421747)) (lf 14027382981) (lf 13208364209916567142438)) (node (node (lf 4362346521) (lf 3359035) (lf 4362346521) (lf 4362346521)) (node (lf 66524816023577) (lf 125355600674856) (lf 66524816023577) (lf 66524816023577)) (lf 7449731143) (lf 68726792478821))))) (node (node (node (node (node (lf 548869) (lf 68727060930661) (lf 548869) (lf 548869)) (node (lf 864779649745649808) (lf 3277117) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 94300641436780481642561560) (lf 138549740404776) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 14966989007)) (node (node (lf 647199) (lf 9372026984762366017710) (lf 647199) (lf 647199)) (node (lf 100617059360931) (lf 3424613) (lf 100617059360931) (lf 100617059360931)) (node (lf 139101174472891) (lf 139652339056726) (lf 139101174472891) (lf 139101174472891)) (lf 991317)) (node (node (lf 30238650343447) (lf 2089199) (lf 30238650343447) (lf 30238650343447)) (node (lf 7315234853) (lf 1089553) (lf 7315234853) (lf 7315234853)) (lf 12953575601) (lf 122610245099727)) (node (node (lf 120409073885339) (lf 3424537) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691405347) (lf 16644104312) (lf 3691405347) (lf 3691405347)) (lf 15638077637) (lf 130857454854310))) (node (node (node (lf 1597603) (lf 130307900350637) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 3195205) (lf 11476983971) (lf 11476983971)) (node (lf 136901614280857) (lf 105565330604086) (lf 136901614280857) (lf 136901614280857)) (lf 16174948559)) (node (node (lf 401425) (lf 16175194321) (lf 401425) (lf 401425)) (node (lf 57728185999397) (lf 3244397) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356244511) (lf 136354877866086) (lf 35738356244511) (lf 35738356244511)) (lf 12765561280206010400794)) (node (node (lf 100615985488019) (lf 16712081601) (lf 100615985488019) (lf 100615985488019)) (node (lf 3154468903) (lf 14362001413) (lf 3154468903) (lf 3154468903)) (lf 5570650179) (lf 761937)) (node (node (lf 85837127663781805736280084) (lf 3424547) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101716973625493) (lf 12886089792) (lf 101716973625493) (lf 101716973625493)) (lf 58829979607107) (lf 13282196226605860044840))) (node (node (node (lf 1237127) (lf 62129856929895) (lf 1237127) (lf 1237127)) (node (lf 95119098552483) (lf 3457359) (lf 95119098552483) (lf 95119098552483)) (node (lf 34638576115739) (lf 126456320278586) (lf 34638576115739) (lf 34638576115739)) (lf 51132995624981)) (node (node (lf 82814444134824463330082835) (lf 2089213) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8560081976655523119240) (lf 3473779) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 96114251527134608856825886) (lf 6241820749)) (node (node (lf 3825410069) (lf 3350935) (lf 3825410069) (lf 3825410069)) (node (lf 16040583343) (lf 17046683653) (lf 16040583343) (lf 16040583343)) (lf 14295802051) (lf 59930430972003)) (node (node (lf 6375612447) (lf 3162411) (lf 6375612447) (lf 6375612447)) (node (lf 105015777091751) (lf 16644186232) (lf 105015777091751) (lf 105015777091751)) (lf 7315497035) (lf 15638241449))) (node (node (node (lf 1286289) (lf 110620845065368920025317422) (lf 1286289) (lf 1286289)) (node (lf 56627600613411) (lf 3391835) (lf 56627600613411) (lf 56627600613411)) (node (lf 68723570860085) (lf 117661971955796) (lf 68723570860085) (lf 68723570860085)) (lf 5839052823)) (node (node (lf 86321931657363) (lf 1711436585126035516) (lf 86321931657363) (lf 86321931657363)) (node (lf 129204227498147) (lf 3441021) (lf 129204227498147) (lf 129204227498147)) (lf 140200551833759) (lf 1135028616360984732)) (node (node (lf 17044376608787) (lf 3162383) (lf 17044376608787) (lf 17044376608787)) (node (lf 106114751783081) (lf 12886007872) (lf 106114751783081) (lf 106114751783081)) (lf 13893165251) (lf 127558718357668)) (node (node (lf 14966579351) (lf 3391797) (lf 14966579351) (lf 14966579351)) (node (lf 31339772715033) (lf 131951596797976) (lf 31339772715033) (lf 31339772715033)) (lf 15906480325) (lf 13355938164705535475754)))) (node (node (node (node (lf 286739) (lf 68727060930605) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 3309887) (lf 2617548835) (lf 2617548835)) (node (lf 136901614297269) (lf 105565196386356) (lf 136901614297269) (lf 136901614297269)) (lf 16040714443)) (node (node (lf 1433745) (lf 62129856946281) (lf 1433745) (lf 1433745)) (node (lf 6715398561535624495238) (lf 3408231) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115557138605) (lf 131956025983066) (lf 106115557138605) (lf 106115557138605)) (lf 1549304248285167640)) (node (node (lf 47830836371475) (lf 17114718399) (lf 47830836371475) (lf 47830836371475)) (node (lf 11611234469) (lf 11274616837) (lf 11611234469) (lf 11611234469)) (lf 12953559201) (lf 140202699579551)) (node (node (lf 981871590655615122) (lf 3244315) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 92484965266054652776169490) (lf 17046757502) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 114362498449544) (lf 1908841))) (node (node (node (lf 172037) (lf 132507057823949) (lf 172037) (lf 172037)) (node (lf 55528088969251) (lf 3162439) (lf 55528088969251) (lf 55528088969251)) (node (lf 136901614182553) (lf 125356540198966) (lf 136901614182553) (lf 136901614182553)) (lf 6107603027)) (node (node (lf 1450129) (lf 16175177905) (lf 1450129) (lf 1450129)) (node (lf 89464347826474012186542088) (lf 3285391) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 69823350956087) (lf 136355146301546) (lf 69823350956087) (lf 69823350956087)) (lf 14967070875)) (node (node (lf 6715326495144419672198) (lf 139654890127552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7449468967) (lf 15301640197) (lf 7449468967) (lf 7449468967)) (lf 13624713411) (lf 1585318752055590944)) (node (node (lf 14832345243) (lf 3227941) (lf 14832345243) (lf 14832345243)) (node (lf 103366241058964) (lf 14362484822) (lf 103366241058964) (lf 103366241058964)) (lf 129206509478091) (lf 128108608659625))) (node (node (node (lf 9739988966106397196292) (lf 69826572574823) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125905692565667) (lf 3342673) (lf 125905692565667) (lf 125905692565667)) (node (lf 11584834534455804051482) (lf 138550948364346) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5704818709)) (node (node (lf 84672462880915) (lf 2089195) (lf 84672462880915) (lf 84672462880915)) (node (lf 1400875) (lf 3375481) (lf 1400875) (lf 1400875)) (lf 106115691405487) (lf 8389369885)) (node (node (lf 101715094462613) (lf 3547567) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695688749) (lf 1187975) (lf 62125695688749) (lf 62125695688749)) (lf 125908377182403) (lf 59930430971941)) (node (node (lf 4228112407) (lf 3309867) (lf 4228112407) (lf 4228112407)) (node (lf 104465954168982) (lf 17046839422) (lf 104465954168982) (lf 104465954168982)) (lf 6241755205) (lf 16712016041))) (node (node (node (lf 1679493) (lf 132507192090831) (lf 1679493) (lf 1679493)) (node (lf 56628003266595) (lf 3342685) (lf 56628003266595) (lf 56628003266595)) (node (lf 35738221977629) (lf 128657088397396) (lf 35738221977629) (lf 35738221977629)) (lf 122609976533143)) (node (node (lf 117108525670547) (lf 2072797) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053937981860438178) (lf 3359103) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9371806279240076607646) (lf 8523604059)) (node (node (lf 50029725442067) (lf 3293455) (lf 50029725442067) (lf 50029725442067)) (node (lf 132503030833321) (lf 14362402902) (lf 132503030833321) (lf 132503030833321)) (lf 15503843527) (lf 61029942616163)) (node (node (lf 35736342749213) (lf 3359031) (lf 35736342749213) (lf 35736342749213)) (node (lf 35737953542169) (lf 98967321215016) (lf 35737953542169) (lf 35737953542169)) (lf 5436465223) (lf 16040960235)))) (node (node (node (node (lf 1204357) (lf 110016824881924623630434348) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 3408193) (lf 2886000675) (lf 2886000675)) (node (lf 101717107875993) (lf 125356405981236) (lf 101717107875993) (lf 101717107875993)) (lf 8781650092566125297862)) (node (node (lf 1695879) (lf 13577312605488510992464) (lf 1695879) (lf 1695879)) (node (lf 1384489) (lf 3539303) (lf 1384489) (lf 1384489)) (node (lf 139101174472861) (lf 126459138850916) (lf 139101174472861) (lf 139101174472861)) (lf 51133398278171)) (node (node (lf 84023517546404981246148614) (lf 17114833137) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15906218149) (lf 12214255621) (lf 15906218149) (lf 15906218149)) (lf 1597507) (lf 1144036915530023070)) (node (node (lf 4093878299) (lf 3408159) (lf 4093878299) (lf 4093878299)) (node (lf 29140480991253) (lf 11275477032) (lf 29140480991253) (lf 29140480991253)) (lf 127557309071496) (lf 66528037642343))) (node (node (node (lf 1220741) (lf 139104127590605) (lf 1220741) (lf 1220741)) (node (lf 29140078370853) (lf 3162443) (lf 29140078370853) (lf 29140078370853)) (node (lf 1531963) (lf 136351656640566) (lf 1531963) (lf 1531963)) (lf 5839151171)) (node (node (lf 1812111379) (lf 811059) (lf 1812111379) (lf 1812111379)) (node (lf 101716168335525) (lf 3408241) (lf 101716168335525) (lf 101716168335525)) (node (lf 34638576148511) (lf 138554572243056) (lf 34638576148511) (lf 34638576148511)) (lf 6241869901)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 15704342533) (lf 11879702695) (lf 11879702695)) (lf 46734412128323) (lf 6778806307)) (node (node (lf 12684861589) (lf 3227943) (lf 12684861589) (lf 12684861589)) (node (lf 34638441930775) (lf 15302008932) (lf 34638441930775) (lf 34638441930775)) (lf 129207314768067) (lf 16712016103))) (node (node (node (lf 368657) (lf 69826572574767) (lf 368657) (lf 368657)) (node (lf 125906229469349) (lf 3424597) (lf 125906229469349) (lf 125906229469349)) (node (lf 855787295844155546) (lf 119859653066816) (lf 855787295844155546) (lf 855787295844155546)) (lf 14765695172)) (node (node (lf 29139004465171) (lf 1925307) (lf 29139004465171) (lf 29139004465171)) (node (lf 58827831894059) (lf 3473785) (lf 58827831894059) (lf 58827831894059)) (lf 106115691372703) (lf 121510733455565)) (node (node (lf 101715094446217) (lf 3227913) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737416605737) (lf 11275395112) (lf 35737416605737) (lf 35737416605737)) (lf 125908377247941) (lf 13134568224772871192612)) (node (node (lf 10805829787) (lf 3178801) (lf 10805829787) (lf 10805829787)) (node (lf 1515577) (lf 102264782405656) (lf 1515577) (lf 1515577)) (lf 14027432139) (lf 61030211084331))) (node (node (node (lf 918828892453732484) (lf 140203907735759) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 88859811084653856798556166) (lf 3440993) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723570810925) (lf 139652204838996) (lf 68723570810925) (lf 68723570810925)) (lf 122060220711062)) (node (node (lf 117110136316053) (lf 2089087) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288703019) (lf 3473791) (lf 3288703019) (lf 3288703019)) (lf 11806208975238779568176) (lf 8523603999)) (node (node (lf 50031738740763) (lf 3178773) (lf 50031738740763) (lf 50031738740763)) (node (lf 8855234388183685070992) (lf 15301927012) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 127008023044291) (lf 13208364209916567371814)) (node (node (lf 35736342732825) (lf 3522871) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524279119897) (lf 116559507521576) (lf 66524279119897) (lf 66524279119897)) (lf 6375989323) (lf 68727060930667)))) (node (node (node (node (lf 1335431) (lf 139104396091627) (lf 1335431) (lf 1335431)) (node (lf 6644129827) (lf 3547567) (lf 6644129827) (lf 6644129827)) (node (lf 106115288703129) (lf 136351522422836) (lf 106115288703129) (lf 106115288703129)) (lf 7583965263)) (node (node (lf 927837191354318982) (lf 13577312605488242360368) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 57728185999399) (lf 3441003) (lf 57728185999399) (lf 57728185999399)) (node (lf 9298010295745849426076) (lf 138553766936676) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 50033349713947)) (node (node (lf 118207768879251) (lf 17114734785) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288719403) (lf 12885426181) (lf 3288719403) (lf 3288719403)) (lf 6644342851) (lf 6376103969)) (node (node (lf 6241394717) (lf 3211553) (lf 6241394717) (lf 6241394717)) (node (lf 11363464596172608782356) (lf 12215001142) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 58829040083011) (lf 62129454227497))) (node (node (node (lf 188423) (lf 8855504637150434525356) (lf 188423) (lf 188423)) (node (lf 88253503491431971867082756) (lf 3342667) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064487979) (lf 116560715481146) (lf 33539064487979) (lf 33539064487979)) (lf 102157552558725185994768402)) (node (node (lf 3422740499) (lf 8121032761) (lf 3422740499) (lf 3422740499)) (node (lf 101716168319113) (lf 3539313) (lf 101716168319113) (lf 101716168319113)) (node (lf 69823216672815) (lf 139654889193596) (lf 69823216672815) (lf 69823216672815)) (lf 68725718605909)) (node (node (lf 2214797335) (lf 3252619) (lf 2214797335) (lf 2214797335)) (node (lf 12819226795) (lf 16643981317) (lf 12819226795) (lf 12819226795)) (lf 11953868503918561476612) (lf 7181459523)) (node (node (lf 1302559) (lf 3408169) (lf 1302559) (lf 1302559)) (node (lf 11437260579666835947542) (lf 15704662122) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1679437) (lf 16175145189))) (node (node (node (lf 368669) (lf 69826438324303) (lf 368669) (lf 368669)) (node (lf 8412526040113556504708) (lf 3473751) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738222026781) (lf 131954281152576) (lf 35738222026781) (lf 35738222026781)) (lf 120960574849172)) (node (node (lf 46732801155093) (lf 68726792364093) (lf 46732801155093) (lf 46732801155093)) (node (lf 10994736881380318609451) (lf 3219847) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 105015911309487) (lf 139103053717709)) (node (node (lf 828746454143238280) (lf 3244301) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 91880723694654925561987088) (lf 12214919222) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 56630687948871) (lf 128108474179749)) (node (node (lf 10671579287) (lf 3309873) (lf 10671579287) (lf 10671579287)) (node (lf 66524279136309) (lf 119856968712216) (lf 66524279136309) (lf 66524279136309)) (lf 14027432133) (lf 61030076801099))) (node (node (node (lf 253959) (lf 131407411994799) (lf 253959) (lf 253959)) (node (lf 127004935774371) (lf 3309923) (lf 127004935774371) (lf 127004935774371)) (node (lf 95509714816837451367415836) (lf 128657222615126) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 5839167513)) (node (node (lf 7822230220957683957892) (lf 210015244501054) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288703013) (lf 1105925) (lf 3288703013) (lf 3288703013)) (lf 11806208974138999439392) (lf 69825364451407)) (node (node (lf 87421711769747) (lf 3293461) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959857203) (lf 15704580202) (lf 3959857203) (lf 3959857203)) (lf 15637995717) (lf 13208364209366475784230)) (node (node (lf 87045020344130017658339344) (lf 3391803) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 66524279021593) (lf 126455112319016) (lf 66524279021593) (lf 66524279021593)) (lf 7449862223) (lf 59930565189709))))) (node (node (node (node (node (lf 155655) (lf 62129722662989) (lf 155655) (lf 155655)) (node (lf 864779649745617040) (lf 3309885) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115288719541) (lf 139649252048936) (lf 106115288719541) (lf 106115288719541)) (lf 16040730831)) (node (node (lf 647215) (lf 9372026984762365821102) (lf 647215) (lf 647215)) (node (lf 127005338427555) (lf 3457381) (lf 127005338427555) (lf 127005338427555)) (node (lf 103916399665325) (lf 125358956118106) (lf 103916399665325) (lf 103916399665325)) (lf 696345)) (node (node (lf 47830836387863) (lf 2089183) (lf 47830836387863) (lf 47830836387863)) (node (lf 7315365933) (lf 1187973) (lf 7315365933) (lf 7315365933)) (lf 12953575585) (lf 140202699612375)) (node (node (lf 120407194820755) (lf 3490073) (lf 120407194820755) (lf 120407194820755)) (node (lf 3691405331) (lf 16912449543) (lf 3691405331) (lf 3691405331)) (lf 14027366537) (lf 127558852591782))) (node (node (node (lf 873787397950718084) (lf 139104127639757) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 93469629776035) (lf 3227973) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115288604825) (lf 116560447045686) (lf 106115288604825) (lf 106115288604825)) (lf 16174948557)) (node (node (lf 663569) (lf 16175194289) (lf 663569) (lf 663569)) (node (lf 89462576903014139050622984) (lf 3309933) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 69823350956091) (lf 138553901154406) (lf 69823350956091) (lf 69823350956091)) (lf 12765570287405265141786)) (node (node (lf 118208171532435) (lf 139654890193136) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243499) (lf 14362386518) (lf 4228243499) (lf 4228243499)) (lf 6644392003) (lf 761889)) (node (node (lf 10805813403) (lf 3522851) (lf 10805813403) (lf 10805813403)) (node (lf 103366442524836) (lf 14227767313) (lf 103366442524836) (lf 103366442524836)) (lf 12175256455500821782594) (lf 132506789404901))) (node (node (node (lf 1368199) (lf 69826572574827) (lf 1368199) (lf 1368199)) (node (lf 99517145063587) (lf 3490127) (lf 99517145063587) (lf 99517145063587)) (node (lf 34638576050203) (lf 128655343566906) (lf 34638576050203) (lf 34638576050203)) (lf 46734814781461)) (node (node (lf 10134659219) (lf 2072811) (lf 10134659219) (lf 10134659219)) (node (lf 8560118005452542083208) (lf 3506547) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 96114251527134608588390430) (lf 8389369941)) (node (node (lf 84626873552489231146975240) (lf 3416479) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8781505959783715651750) (lf 17046741118) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15369543875) (lf 57731139264549)) (node (node (lf 2080595991) (lf 3195179) (lf 2080595991) (lf 2080595991)) (node (lf 101717107859607) (lf 16912449553) (lf 101717107859607) (lf 101717107859607)) (lf 5436448837) (lf 16712081641))) (node (node (node (lf 1417361) (lf 110621361578709332567638062) (lf 1417361) (lf 1417361)) (node (lf 30239724216359) (lf 3440987) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570860077) (lf 119860995244116) (lf 68723570860077) (lf 68723570860077)) (lf 52232641470535)) (node (node (lf 99516071190675) (lf 1711436585126035516) (lf 99516071190675) (lf 99516071190675)) (node (lf 129205167038635) (lf 3473789) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751548590) (lf 1826911)) (node (node (lf 32437673631771) (lf 3211535) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030849705) (lf 14227767303) (lf 132503030849705) (lf 132503030849705)) (lf 14430036163) (lf 129757741613220)) (node (node (lf 14966841503) (lf 3424565) (lf 14966841503) (lf 14966841503)) (node (lf 66524279136297) (lf 136349643374616) (lf 66524279136297) (lf 66524279136297)) (lf 15906611405) (lf 13355938164705535279146)))) (node (node (node (node (lf 548883) (lf 68726792429645) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 3326271) (lf 2885984291) (lf 2885984291)) (node (lf 106115288719529) (lf 116560312827956) (lf 106115288719529) (lf 106115288719529)) (lf 14966972615)) (node (node (lf 1695889) (lf 62129856946257) (lf 1695889) (lf 1695889)) (node (lf 8486285992611741450374) (lf 3424615) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557138589) (lf 136354072559706) (lf 106115557138589) (lf 106115557138589)) (lf 1794139)) (node (node (lf 47832446984211) (lf 17114587327) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906218155) (lf 11275378728) (lf 15906218155) (lf 15906218155)) (lf 12953526449) (lf 1144036915530088654)) (node (node (lf 1286173) (lf 3277083) (lf 1286173) (lf 1286173)) (node (lf 1482805) (lf 10200743953) (lf 1482805) (lf 1482805)) (lf 1044949476048404616) (lf 62129454243941))) (node (node (node (lf 303109) (lf 132507057823917) (lf 303109) (lf 303109)) (node (lf 29140078338083) (lf 3211591) (lf 29140078338083) (lf 29140078338083)) (node (lf 7084382990303170461848) (lf 126456051843126) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 5704933443)) (node (node (lf 1712273) (lf 16175145137) (lf 1712273) (lf 1712273)) (node (lf 89464347826477860678582280) (lf 3309935) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 69823350956079) (lf 138554169589866) (lf 69823350956079) (lf 69823350956079)) (lf 999920078253801626)) (node (node (lf 7895918115861830975622) (lf 139654621692096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7449600047) (lf 15301910628) (lf 7449600047) (lf 7449600047)) (lf 13624729795) (lf 6913040483)) (node (node (lf 10805813397) (lf 3309861) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163456660) (lf 14630469649) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206375243971) (lf 136905372803303))) (node (node (node (lf 11342651529) (lf 62129856897103) (lf 11342651529) (lf 11342651529)) (node (lf 125906229436579) (lf 3227987) (lf 125906229436579) (lf 125906229436579)) (node (lf 11584834534455803985946) (lf 139650460008506) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 51132995510293)) (node (node (lf 1220629) (lf 2089179) (lf 1220629) (lf 1220629)) (node (lf 58827026571307) (lf 3408249) (lf 58827026571307) (lf 58827026571307)) (lf 106115691405471) (lf 68725718556749)) (node (node (lf 88520954929289) (lf 3383707) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737416622121) (lf 10200743943) (lf 35737416622121) (lf 35737416622121)) (lf 14295867589) (lf 13134568226422340206660)) (node (node (lf 6375596055) (lf 3457325) (lf 6375596055) (lf 6375596055)) (node (lf 101167352037526) (lf 92369177608216) (lf 101167352037526) (lf 101167352037526)) (lf 7315497029) (lf 9150666052579048063144))) (node (node (node (lf 1417373) (lf 140203907735783) (lf 1417373) (lf 1417373)) (node (lf 56628540137507) (lf 3318163) (lf 56628540137507) (lf 56628540137507)) (node (lf 68723839311925) (lf 131955623329876) (lf 68723839311925) (lf 68723839311925)) (lf 14899929286)) (node (node (lf 117110136283283) (lf 2072765) (lf 117110136283283) (lf 117110136283283)) (node (lf 1053944579064430763) (lf 3383707) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1581121) (lf 6376087583)) (node (node (lf 50031738724379) (lf 3326223) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607917) (lf 14630469639) (lf 132504104607917) (lf 132504104607917)) (lf 15503909063) (lf 61029942616103)) (node (node (lf 35736342749209) (lf 3408183) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524816023605) (lf 100066832859176) (lf 66524816023605) (lf 66524816023605)) (lf 6376005711) (lf 1071986469458493610)))) (node (node (node (node (lf 1335429) (lf 110016824868412175078228012) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 3440961) (lf 3422871587) (lf 3422871587)) (node (lf 136901614297257) (lf 126455917625396) (lf 136901614297257) (lf 136901614297257)) (lf 1712209)) (node (node (lf 1433759) (lf 13577312605488510992432) (lf 1433759) (lf 1433759)) (node (lf 26940786663461) (lf 3178857) (lf 26940786663461) (lf 26940786663461)) (node (lf 139100905971885) (lf 128658162139236) (lf 139100905971885) (lf 139100905971885)) (lf 51133398212635)) (node (node (lf 84023517546408279781031942) (lf 17114833089) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15906349229) (lf 12214902838) (lf 15906349229) (lf 15906349229)) (lf 4765294659) (lf 1144036915261587614)) (node (node (lf 6241361947) (lf 3490079) (lf 6241361947) (lf 6241361947)) (node (lf 33538930286629) (lf 12080021521) (lf 33538930286629) (lf 33538930286629)) (lf 1663051) (lf 62129454243881))) (node (node (node (lf 1351813) (lf 139104127590573) (lf 1351813) (lf 1351813)) (node (lf 55528357437477) (lf 3195211) (lf 55528357437477) (lf 55528357437477)) (node (lf 34638710399027) (lf 138550679928886) (lf 34638710399027) (lf 34638710399027)) (lf 5839151123)) (node (node (lf 3422724115) (lf 679987) (lf 3422724115) (lf 3422724115)) (node (lf 101716705222823) (lf 3441009) (lf 101716705222823) (lf 101716705222823)) (node (lf 69823216705591) (lf 139654083887216) (lf 69823216705591) (lf 69823216705591)) (lf 8389369947)) (node (node (lf 18143619768341) (lf 3195139) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243183) (lf 15704563818) (lf 12819243183) (lf 12819243183)) (lf 55530505150531) (lf 7181492323)) (node (node (lf 14832345237) (lf 3309863) (lf 14832345237) (lf 14832345237)) (node (lf 34638307680295) (lf 15435874321) (lf 34638307680295) (lf 34638307680295)) (lf 981897982156300482) (lf 136904835915945))) (node (node (node (lf 630801) (lf 69826438324327) (lf 630801) (lf 630801)) (node (lf 125906229502117) (lf 3359063) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548349) (lf 125357211287616) (lf 1548349) (lf 1548349)) (lf 120960574849172)) (node (node (lf 46731190509587) (lf 1794235) (lf 46731190509587) (lf 46731190509587)) (node (lf 58827831861283) (lf 3506553) (lf 58827831861283) (lf 58827831861283)) (lf 140200686117047) (lf 139103053766869)) (node (node (lf 6789122479188201341064) (lf 3293449) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62125695672361) (lf 12080021511) (lf 62125695672361) (lf 62125695672361)) (lf 8412670172895966150788) (lf 13134568226422339960868)) (node (node (lf 10805829783) (lf 3211569) (lf 10805829783) (lf 10805829783)) (node (lf 35737953558581) (lf 105563317338136) (lf 35737953558581) (lf 35737953558581)) (lf 13758980293) (lf 59930565173323))) (node (node (node (lf 253969) (lf 140203907735727) (lf 253969) (lf 253969)) (node (lf 88859811120685952352403462) (lf 3490145) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723570810909) (lf 119861129461846) (lf 68723570810909) (lf 68723570810909)) (lf 122060220711062)) (node (node (lf 117110136348821) (lf 69826438225983) (lf 117110136348821) (lf 117110136348821)) (node (lf 3020251173) (lf 3506559) (lf 3020251173) (lf 3020251173)) (lf 11806208975238779568160) (lf 52232909938767)) (node (node (lf 50031738707987) (lf 3195157) (lf 50031738707987) (lf 50031738707987)) (node (lf 8855301943827497320592) (lf 15435874311) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 127008023109831) (lf 108202919607636519910162470)) (node (node (lf 2214830105) (lf 3178809) (lf 2214830105) (lf 2214830105)) (node (lf 35737953443865) (lf 117659019165736) (lf 35737953443865) (lf 35737953443865)) (lf 7449731147) (lf 62129722712141)))) (node (node (node (node (lf 1597575) (lf 132507057873101) (lf 1597575) (lf 1597575)) (node (lf 87650737709102135901454371) (lf 3457347) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 136902151184565) (lf 138550545711156) (lf 136902151184565) (lf 136902151184565)) (lf 7583965261)) (node (node (lf 1187857) (lf 13577312604388730732592) (lf 1187857) (lf 1187857)) (node (lf 31339370061861) (lf 3457387) (lf 31339370061861) (lf 31339370061861)) (node (lf 1564735) (lf 139653278580836) (lf 1564735) (lf 1564735)) (lf 12765570287955625001034)) (node (node (lf 100615985504407) (lf 16980582641) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288719399) (lf 12885991488) (lf 3288719399) (lf 3288719399)) (lf 5033746499) (lf 778321)) (node (node (lf 4093878293) (lf 3277089) (lf 4093878293) (lf 4093878293)) (node (lf 11363446580124630417428) (lf 12482723857) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 58829979623499) (lf 66527500738601))) (node (node (node (lf 319495) (lf 9298240007368015970476) (lf 319495) (lf 319495)) (node (lf 88255274378863047984037892) (lf 3391821) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064487963) (lf 117660227125306) (lf 33539064487963) (lf 33539064487963)) (lf 1744981)) (node (node (lf 5570224147) (lf 206716307046456) (lf 5570224147) (lf 5570224147)) (node (lf 128105521160357) (lf 3359091) (lf 128105521160357) (lf 128105521160357)) (lf 69823216672799) (lf 51133398294557)) (node (node (lf 3825410071) (lf 3260675) (lf 3825410071) (lf 3825410071)) (node (lf 16040452267) (lf 16644087928) (lf 16040452267) (lf 16040452267)) (lf 11953940561512599404548) (lf 7181459491)) (node (node (lf 2214846491) (lf 3424553) (lf 2214846491) (lf 2214846491)) (node (lf 11437233557518980268054) (lf 16107044881) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5436448843) (lf 132506789388457))) (node (node (node (lf 630813) (lf 69826438324271) (lf 630813) (lf 630813)) (node (lf 8412526040113757855876) (lf 3490135) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 68723839311931) (lf 136352327729216) (lf 68723839311931) (lf 68723839311931)) (lf 120960574849172)) (node (node (lf 46732801187861) (lf 208915598770268) (lf 46732801187861) (lf 46732801187861)) (node (lf 96218878664867) (lf 3375485) (lf 96218878664867) (lf 96218878664867)) (lf 105015911309471) (lf 139103053717661)) (node (node (lf 828750302635278472) (lf 3260685) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 91882494582086001678942224) (lf 12482723847) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12027664488512300269574) (lf 130307497435301)) (node (node (lf 12819095707) (lf 3195187) (lf 12819095707) (lf 12819095707)) (node (lf 35737953558569) (lf 125354526933016) (lf 35737953558569) (lf 35737953558569)) (lf 14832771277) (lf 61030076801067))) (node (node (node (lf 385031) (lf 140203773452495) (lf 385031) (lf 385031)) (node (lf 100617059377319) (lf 3342691) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115557187765) (lf 131955757547606) (lf 106115557187765) (lf 106115557187765)) (lf 991319)) (node (node (lf 1237015) (lf 1720444884026638398) (lf 1237015) (lf 1237015)) (node (lf 4094042157) (lf 1089543) (lf 4094042157) (lf 4094042157)) (lf 106115691421881) (lf 69825364451359)) (node (node (lf 120407194837147) (lf 3162391) (lf 120407194837147) (lf 120407194837147)) (node (lf 3557187619) (lf 16107044871) (lf 3557187619) (lf 3557187619)) (lf 13356277897) (lf 131407277777063)) (node (node (lf 106113677910169) (lf 3440955) (lf 106113677910169) (lf 106113677910169)) (node (lf 94300641436780481776877592) (lf 128654135607336) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 100949364644900102929465414) (lf 59930565189677))))))
set_option maxRecDepth 524288 in
private def p2476559 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x37c270dc94d15b125be23f83a6928b02244a2896e9bd311942264de5909a383c6efc9c111f1375e31986e90d41373e43088f89b331034461493d8d0224f26c6cdfb1c1d35a64168074927b24f46e649c3929a270a6b3c81b116124f6592813f01fe24f458e891b124a2d1459c8d610ce615ac3388b310ab21b9c42688f915da2bcc4a7894913762a3c6b38b151bd21dec6de8797118610a45864d67882635a446182611b7926fe56989be938335e4540493d93822c54592813f027a03fc017802d00022bec6cc849f039a36d408b8b11130624f44b48d67168a373c5a0846f074619c44f3870712922ca45728d709acf127c6da8b1116022bec25784a701122c642f48d67079a098420b8b0d1bae253c5768d8d11f221846ef4dd7805e00b401589bb13c60a9c27883a29b3300bc0168de5168a375c6e78db51b322d026f2ce19161a37946ef4e1583ce0d042754de59c2a2c44017802d005637941be86730ad619c458c8d670dce23f4576894f1376278c1d1846f1682247c13082ad0f2e2ce270cc4171c2f1f344614e159aaa1034461878d04c200bc0158e15161a0ab44dd894f15da363447e49c1964a04fc09e80ff138212842568b1911a22d1257ece0b11c52706017802d15fa2d146b08dcf12322cc45a08b3913822c346e88d99962211bc27b8df307452706017802b1b3209ac4e04afd95fa2c441bd8de5805e00b433886e711fa2bb44a789e3073d2bf657e8ddf9ac22cc257ec13515fa2c0c0148e1500a22c3447a84ef04d6377c496868716421f1c33888c30dce23f46f28793165a154c32d8595074a22ac3b44e15806200bc6c1878d0f921f0c3db8b39165a2cc4426872f11f6384e576894f15021d4a708c6f31201383e018802f1add20ce2a98760906320c44194e0d89ae362a705cce913cd38264268e078e5e1dca702c72f0ef1380e397884d0f1e1dd2700c4cb079937fe14187849bfb1bc447e4dfb9bd626f26fcc56f0f0537de6bc8a709beb0d0404e4df39bda28526f8c5f111f137be501847a9b7b00bc015878d0f9a36f26f6cae313c937ae5718a82906720cc03a4de98ce615bc598826b161a374c6f3c4291185261e53c89869b7733844268d7c93830ab41ad89c11b7613ea6f2c02f00562bb4579894f129226ec4f882ad07762c341bd84231621378e2a987649bc3215c3be4ddf9b9e247c5a28b390ce619c42ac856f0dce2cc447e884d15e625244f88a8f077622d43be4ddd8a9e19526edc9ed15de284a6e9c2611aa6374a6ecc94915a1262656d89889baf243c3384dd595a22b4c50b4dd396621f341358b0c9ba31f346c14dcf922637363458b3c9b9723f42fe88fa9b9302240bd896713172b744c54dc7900a1e3c6a44dc58a9a370e2d585309b8323e419784c09b7f214c47c4dbd855a2c326ddc94b143136e656a8a910ee936de2aa80749b6b10341e64db388be238a6d8c94b138136be45c89e315de2afa6d6c83700e936ae4a78aed11f136a611182ec9b4f262c56e89809b4b238c6d1cacf1b432b8c5704d9f9af2278a6cec2211b3714041d34d2d855a34b45764d998f2e246459c4d97805e00b41bd839f0776365668189e29b272a0c3ba8d91928e2a326c7c6ed11f9363637386709b17101c1e64d6d9ada27026c4c7090ced361e4a689ea8927124c03a4d85959e2b8c4f2839e9b07108c4614d819a3e27a26bfc845102d35f647d8d7b959a35e65778aec9aef352c5664d75913a35ce5688ad3156d35c635b88e29adf1cbc3a94d6d95762b524dacacb136935ae22589fb929e27ea6b3cd6707a535a65818afd08260f4426a84d30139359e5818afd09be137404e4d6586fa358e017802d073d35862b786729abf15643394d5d8f7a356e2a985949ab315bc3c34a31959628c2694cd2913c9355e3168b209aab10341e74d538ade1ed43c34d51931e272e55689ca9a9f0df4232839a9a9b0dec1ec826b073e1de44f18d4b95de2a2a6a4c72f0ea1351e2468074826f0dec5768af3129e25244f18a1313e20e7427b81370779351618e82d89a8728d456d8a229a6b1d943b185e5105e01d2308c6111a69350639887f30fc934fe438809c9a7b1cc43fd87e29a771cc43fd8cf70fc634e656f8d3795de2a6269ac345013934ce39887ea9a630aa4697ca8b1a5b2bbc4dd4d2b950634a65718ace9a4f0eec3ba8d2593e62a4655d8a909a4708a43b34d21819e0e7a68fc94b150d347608483bc9a3709ac1dd4d198cde3302685c0130476342a68bc5330cb534564b38d1380c624e649c895a9a2321143ba4d0f9266004a686c0131a17018c4998adb12b1342656d89329a0f0eec682cacd1a072bbc4f64d018f361d4267eccfd12c933fe51a8cfd95b62922414c5490ca9209e414882700e933ee25b88fa99f3201467bc46f11c133d62b7866e99e71c2c6604cf184de09c4677c013011224dc56e896699db259c0444ceb91be33a64a48ae499cf10540af4ce58ab21de2671c1230ce533863ca88be99bf15bc66ec2830f0d336e3cd88be99b303d432d4cd7982e1e5460d4cd587de3092669cc2519a30fe45f74ccf98d61e546374ccd9982332e2a986549993331c61283ef1811331e1ee83e3181933166628c9b194a1e3c6594cc5998a32543ca8c98998b1e443cd8ca2998719fc63c4cc199821a1433f8c64998331c465fc6791901) (ReplayFast.packedGroup 6 0x2aec55c4f3b8f5620ca79cc7bd10653cde12a87ad0ec93cd625388fa9e671fcc798c7310ea13cbe45a83ba92d325a40444a7794f229da796c08b169a03d4077812c9e571fd446f4f29942a13da793cd390fc93c965678ce09e471a145d44f2181fe0ef278fc8d117413bc64838ef09df302ac05484251df13c763f887629e372e4407a841d02c13c6633f8bac9e2f11944714f158cfe2f126adc0af0152356a684c7cb1729266e0098d0913353c4e42688f89a1f336c4028d0e9e2323e44a7cec30ef525263c68aed15e6253c4a48adf151e237c4028bc10f921ebc5ca8bb91cf31cbc73c4f0f9a962b7a0a6c08b169a0534063812c9e1b238c11c8f0b95d6361c1cd4f09912a3c1e5768f0595de2aca781c78d118624942148bc1172a1e5c780ced117713bfe05780a90f1a1e7c2ca855317693bf624f84570a253bee05580a907aa0f741f48b9917223be607a81609def04544714ef5822a23e2779cd0f117d3bc6047808b1ddf1aa438a4eed815602a4775c1230832057a774c8450e6e1dca773c68b1721357e07f8d5e9dcb0dec1cd4ee382c61a82770c0cf1a2d3b7e07f86729d7702ac05483d507c60fec75d8b9c886310c407a84329dbb08e46a44edb84721d4a76cc297112d3b5e3f8874e9dab15bc5dc4ed38d0a2f12768c0af01523b3e2b787b50b253b363438b909d9703741cf4ec984d61dd26c8c26b11721dd46c88ac09d8f12b471783bb1d8b2bcc4f8cad313e13b0e5798ec195a62a3a75fc1230822057a75ec0ab01520f541fa8ebb97223ae6091815e9d6f01a403286e49d6b10345cc4eb3815602a41ea83fb02be2e42758c2391add3abe1ad82ae9d5b15642c64eab86b6225a754c0ad0152105c7224ea792322f02752c84711f1377e39887f3108e377c3a84ea393821d42750c49f11f93a7e69587509d3b244c5e24e9b85121e2a74cc2890f0d3a5e46588c917422ec474ac4a71b1d3a4e05680a90f1a1e7c1658b949d232be450dc4f7129b253450d4e8f90ae1dca746c6f111f13a2e4928bc09d130e0c1de4ce999d22a12743c40d074d3a1605680a9082e0b2a741c8570ee93a0631a89349cff042473ec4a1077939ee3fd88e09cf309ac3bc4e779a0a0ef273ac7310ffa14ec3a74e73923e2f02738c7310fe61e6c3a7493795ba24da737c1fb09f9345668a80889cdb02bc056806900ce21bc48a8841116139ae18182fd09f939a61bd83bc9ccf1fac3f285c50b4d39963fd8cf69cc7215c4a34e6183e612ac27d4e5f88460b2a72ec0db0739396e22c84f69cb30fbc1be84590735395e3dc878292b325640314d0f99d62b4249ac9351a1d395623788e29ca703741ce4e51811221944b68a6f155d393e16982d70d421a7c0b781770b4a167c68648ff894e23fa726c7b11a7e1e0a51acadb1469392e29685d70aad392611083c70755391e4718adf129e2bb467d4e4585060b22249c4950925390e2f085dd0ec1390620783ca9c7f222c2b78cc4950f15dc543417f82fe1aba71ec5751c761e0c33b887310e204ac04e4e3b804a15d43c1878710e60a3271cc5e30aad38de63c878f18f538d63b28b2e9c6723144648cbb15331bb4647469991ce2b7c4a78a99157e1f8c34c88b89c5312441d44e278ada1e0a6e9cdd313c934fe4398d3e9c3727ac70d88be9bcb09e41634d9384f60f3a543c8710f0525fe25b8dfc92972cd43fd8b2c928f12b447d493d84c21e12383ca81109a253c576890280031c1c59e800107aa03fc017802d07fe24f458e8921123624945a08b451672251c58a8e0116320df423283a113d2252c5438e2c928f0f646c98b0c927b0fac3e68b0c8803045446f43ff87aa230a08acd7915bd0006588870707aa2cf40008de507aa230c3c680ff005e00ac7148b151aaa09843e38b391ba2251c5864001967a1c1c1ea88c3127a000457d8401163a389c08a83ff12fe2b6c4fb4e27924a2ce448d8b45076a1ed47168e271661100659e870707aa2c44461878d127a03fc017802b00022bec7148b15022a35544bf8261126a27dc20087c71672251e1ad82ab137a251c5418e2d8f1a1f043da8e229c530f7c6e88b0c9c3b1d8447886549b2f1fc444d4707967a1c1c6cb8e1d1bcb2c7448d8925168a2ce437888c30f1a1f043da8b2d1bca2cc270ecd9711861e343e687c70f821ed45868b39165a2cc47078dfb1c51374e57189bc9b2f38b4588893d161200bc0168419085610b44608b15163a2c341bd839f13c627944a7894715da26f450a8dd3168a12b46cb88fb04c209ac42187851661374e017802b12322ce41ad82a70772244c70e84f49b1b1bc47174707967a2c9438380ff118636341308dd3079e2c52383c93d161238b458880ff005e00b420c842b162a2c741bd839f13c6279c4a7894915da2b9433886e71c5e2d14489870716822ca4718c46f1ae138be25688fc94b72b4c52d4a5795de295a716c93d1612109407f88c31ba21ed46c68b0d166209841358d55162938ae21288c29c5300bc015879706b60ac26c9c78d0f861edc7148b2d16620ee4397884d1b26383a6decd4b150136363c687c10f6a36346de4e239c462cc2714c78d0f861edc5968b311c1e389e4268a8711f6252c57a4d8d966236345964e258f9224b2711ce0f1659388604484c1141725ac5568a0a9c3f09543df87629c3b11bc5a04df18bde)) (q (ReplayFast.packedGroup 6 0x230c6388feb184e03fc7f48fff181e1f1402788c318e20f7445f837b159e2b345718aef13ca27b41df826105920b1c28882291a420582800c7f518d93ffe12a896e9517385c6388a8b1fd13ff647c8ff58dce19ba545cc6911a231d47f5872f0ed631945b48b23009e04747fa8c6f06e21f2c16582c90452098411080270526159c19d83430b22164c2998e4b11561d4c3f78a8118da2bbc42b8a8b0ee93fd64688e171fea3fee4658c729ff3159c3374ff787ba336a7fac88b1fe7236c4934fed8a6615647f64ff183aa069c1014fdd86e2013c10082cb1076094c7ee4fef8d062f627f6c6170b193fae7f58fed18e13c167828a8a9fdb103c70b4feb881e380445d8cc102463fa63458bd89fcf15c43374fe58b6614c27f1c63318cd3f8644b88e11fbf368455a4fdd80ea3f6e2a887609ad31fc444f483b905e35a241cc83900e620ea516cadb14593f663a887570e6614f27ebc72f109a1dd27eac28307953f4e5698a8f0ee93f463ce8eaa9f9f0e0c25b844c9f9b33ec47d8fcb894e30927e4c28907a520f6038806f107913a62b6878689cf13a404b84e69f8f12fc381c70311f93c267848cfa9de322d477888fa9f8b1dec7e1ca8f15a63f0657988fa9f7f115446a833f05d93ef6694839a857f1b7c36e8074857b0afc15e85949f77142428083ca9f6f10640918fb702be3ee62c186729f6f06bc10281db0ce13ed60f384ea9f671e4445f8d770ef13ec61d583a7036a03ea7d7c4d5023e0f327d6c8cf11ae313a7d5cc9311a231027d4cc4708be316a7d3c3df1f4b0e0c7d1c4a107752b0656088b89a4f1cdc6934fa184921d8a6fac0471be93e7e01a80390cb53e763dd87689f370df41bd8c229f2308e47c88edc9f332e1404e4f9783c619da7cac72f0e6232827c9c5a30b3e0b5468a496595b625927c8cd8107353e3e29685b89b7b1dcc6de874e9f1b00d401c865c9f173adc5e28f7f8cfe25227b8c37d07353ade4a48f531efe3ada76dc37b1a393ade7b88bc112923b6c75b86611f131f1c7b14f878ff6237a7c0c7f111bd3dc67a98edb17723e044228f709f0b0d6c44f4f818d62252476d8bb917923adc3308f851e8e2ed439788051f0e3e042998ceb8e9e33ac5424f879792201476d8bb90e5e1ac44a48eb70cc23e147b4cf690ee53e163c68f629f0302bc0548eac9ebb1e3c3a74edb9db6234c7a94d67815e02b44348d6694ab2b4c52a4edb8f6a25247a9806500d21ac47c08bc91db624943728ba51eba2bc45718ae11caa2e6477c8f838d022e427aec919179a24945d28dfd094e3bea76dcbbd1f022f245e087f512921ac446183d51f06234448d8ba1174a117c4728ae115c628547ae8edb173a3aa420c8b9517220d6c7374f8397922f043fa8bcd0de210047524f8192923d4c7bfc6d71ee719e45d44f6b99d21d42796cad315092616569898492933d4c46489489de33dfc57a4edb8942246c5d24d09895a3c0a4a4c6b11ea634245e28bc91db62e747788bad0ce203fc4a48b9911a6235c5de8ba11ee6119472384b7108e3c0c5e0892517492bb621788c292933d4c75b8d09178a3bc45d686711db61ac477c8f2d1722196c7b98b9d1ed619c407f866f173a2f244a48925173a2e940fd83e111ae2e8422f838309ee376c1de4949979215645e08f8111f62bb45778a1312920f5420f8423174a2e540fd835b09f5252646183ab12921d745da4f819782211c7b84f0386f639541eb8f809db72f245d68d09178a3d4c778806500d21ac437286710cde04a47818edb1ee53ca63dd88c29db72f2447a8eed17222e940fd8f291db63df646187c712593b6e5dc8065160e103420b8b9901f22e5472a865b15ca14cc5698f47150a2ed439787931db53ca647a8ba5011a022c5838b4d0aea009c14488d7174213ac6d9845f094e0f2c57083d515c63ca2781c9251e06246c5e68ed1178215645dc8f6d1ef33d1c5da4f6d900a38247b4cf0f11bd34265d68f691a123bc47b64d099a123bc467a4d09973a3de45e68f531a123dae25b8efb91ae2e8276ac73710ae3b22684cd0901fe3daa684cbb9173a3de45e68bc91daa2f0405780ad00ca01a435886e51df63df445f8acf15a22b345718ad315de2b8457989ed11be23ec1e087f1108609ac68488b09f032b944f883bc93eb28744fa4f7f95221dca7bec7911e9a2ed27bdcb9102462e727bcc8cf1ea53dde45d89269eeb09541604ed59de23b547b6c67102463b9a76acef11daa33d45dc4ed59ed63da45e48ed51ea63bc4358866f1eda3dce4678bcc9edb2e747b68acf15c62b847958f7191a62ef27b7c4270a253db64268559015a02a45838b4d117e0f541f383e907ba2e545c88b99023a159c013824705820b2c13087c50ef62ed454688051e872b8c7a14f6b9de219c27b4cf530dae3c8a7b3cad3151e1dcc7b2c5590cdd3d8e05780a9169a023c2c985950a8a15e27b0cd7b11f13d067a088fc9e433c843384f5f9e7a28627aec3d509ee13d40fd835b172210b45ca4f5b8f1e382476188fc9eb33b0c47c4f5797223be45cc4f55815e02b43f887fb116221a45de4f5380ca01a447686e29ea336cc7a7cda3117d3d363c68d5a9d7b3bec75e8b9c9e97127c1e54f498f521e127a3c7c11ab53d164268bc09e872b8446f4f419af622fa76ac0af01521e343ca8ed50b253cfe57a889d1e7b) (ReplayFast.packedGroup 6 0x3b72089c03d02250d86052836086bf02941af41fd814607f2071c02d01c50d76052835c848700bc121423d805e08f2120c02f048108fe017823e822f00f408b4275807e09d2139c03f04e509de01f82768abf01042af45618082158a2a0c0410ac114fe018853e8a7b00c429e404d80621502015c02b00991886053862081c300b40704fbf8f82230a7c7c30d20353aa620f896e86ef02b41bb4e4d88363ffa6b3c7a71acd392e3db8ea89c7300e471c4579809215e2314c0af0c5103e601a80f881f700d407d40fd806a03f21bac0ad06e90dce056837286f302b41bc42078156081a028c04300a1082605582089a8b0bd46a242038156080a308c0490c2104b6022812c825f01140974131808a04c2146c047051904ce022813284bf00dc12f420581560812148c04705210a4e0238292851f011c14745578072155a12ec03704b9096e01b825a84b300dc12c4d3f81563fc2570c03520392b462eb8f8e95733eb47d54a838072392a499c72f0e721cec009823f12662b6c4d4437786160dda514c1fb07da13da4f5c8471f81259e78388fa85730ae44b389eb0f662ea45b484cf1452133404e8a871981259e15c8503145231c44f584d118ea2da45d484cd099e02742658c27093e2a0c3d68fff12ce303c1bd8ab90ada2a7a55cc56d20112a7e3c38261151f0eec76288fa950731a45148c6f0572140c4f585050996309c2688c7516d22ea426684cf013a127c6388b69175215b43dc900911f62bcc5698ad119b60fa46608a8317b128a615c8503151627ae15c89eb16d22ea426684cf013a28a463887cb0c4a3304345856b17b2013c2c94a2993d628a47fd4a858ad619ba514c2b909a23fca4f5cc6b0572140c2658c2709a231d424f84ef052a2e9c5908925124231bc639884d11f62bcc5788af515a62b8c55d8a85151e2b8455c902d109a1e3c7eb872f100a352470482710e9e23841818a28890b2aec54f42b985721214284850b209e31c45b48ba919822a0c7f44485a09e31c44f5902317522da415c84851a7e0dc428981d71c9a33024f5d04f090a2414801450f809e058215ccfeb184e31ac242902b05721e345d48b230a1e31c46678791123a248c4508c6918ea31cc4b38fbf08ae11fc2418481181e01d41bd85510ed208a41cd89eb143a2bac57c88e30e3223e27dfcc6b0572143c638879118d2121466788a10f1a2da45d48b230ec21d8c2a3855104a60924013807503023efa287cc6b05722494637878f209231a2242c50f090a0dc4637836b05721e347ee8c710f3631a446a88cb0f0a0acc81ac7650ec6154441f4fdd890a0dc463788d118ea248481a8c728a1f12141b8850f05721e3466788c318e1259e1ea83dd206d12168278c7105721e345d48b2320a63f742428483090201d48288967124d416e1cd89e795a6279a4b3c627116217944b38cc0a0a31e345d48b2318d6333c3c8862718d220ec4584fdda09e0ae43c690511fb9416637c8c669fbb413c6389023057231ac3c88c69199e1e345d48b230a263f747f44a9b95c62a6a829c91d20a5412621489e492cf15bc2c5495ba09a2174044896715ba256c82488031002018a815d02b18de247463a892510860ae43c688d518da215c8288c6aa0af151c29850558f1a230a829c2b90f1a246c6388ccf20a31e0c2b78cc0a05723448158c74a09f0ae43c68de692cb2594044430f861e0bb2826c6cd209711dc471504991c2237c23b84750d96018a823c32f065a0eea822c4bf20871bd447e504181b611dc1ce503f83420e724b0c06314de258281ecdd9117d40ee3fa88e0a0731adc63350379ffe303a81ac8d711aa319c63690338dda1adc818cea5205f0454795502d93ca31a27fec5591ff940ae42388d518d940a63978c689453145c5144937926e004a514c897112a0d742e389dd0a7a29bc51450278d6e3caa49cc35d00c624e44eb4a279596289a812c321063e0eea15cc2b9085231c4811c4271fd14086067839c944b2b74512501f8fe631b280ec0c9035203f280dc22304b940660278156a02f3c1c44b5015809e057a809c6b711bd27963e288c285730ae43308cc113ca230a808c7cd1981403e5718ae111c127b648d8cc093cb1f3415c866119810ae67f58c2718ca2794635856f0f720ae47ff88c30f0e303c638826106f60f7445f8acd15de27b476f83bea013210c3c142b998ca2794635856f0ce640241b2837118d231944f28c6b0f7215bc7f58c27151631c48078bd907d222fc56a8abb1572232c63783490f7215bc6398805112e227c42186170f120ae42c9500f96d22ea402781210b260274302866ea01331944f28c6b0f722da45d48a8311864022726c56f0a2639340ed867695171ee44614a838f7215bc02782c90b260a04339866f0242181404e49e595162794541500d84de1cec3ba49e58f8a3ffc6078feb184e0dec4618c7107ba22fc5678ae313ca40347f44a0b909e21440448a0b09894036027815d02be033c288839f201708a41654a839506385c804cfe918e1401e42b88f8a00b188467eccfd01112a0e6348a8b009e057c0ff815d035e3fac613876b16d214442868e1718e240143e582c905960984110829304520cec54183dd181e039c22a88d703192a0e39788bf1f662b3c2ac8ae30b222a0c2998752a00b385c46890039196249a545ca8b0f8a))) (q (q (ReplayFast.packedGroup 6 0x43566fe8a2921a7253457c50d19ff612dc1ec826b2199433e4f89080a19b3b1484050cb8f761d8a864c4b71a35431e1ad83eb09e943161ce844d145213dc0c880b5037e430e0bd80e312f22632860c4b7077942fe39b8857217b291485dcaf111f142e64ba80e2a16f1ea43c150b581e6197a859c54d0a6142c625d84b91a2942be071893f12f542b60bb8d0ca15725e44ae50a998f21ba46434bb19762007c00d801d149d429e1ad8ac6a14b14fc0098a2aa1470df452250a1943a34dc72787e4a13f260c4b4509d9ff6426e5228af0a13307f44a1899ea12f1cbc522509598261ba46085093933a07f2846c733211942462538adb1b3e23f2847c98b19d9423639a8ceea11728dc2d45089a1120fe41f78beca1132fcc1f98c0ca10f421c1f383f31811421e5f683dd17dd2b6e22c8adaa107420c842c6ed0de231da841cc850dd2324a840c383077541fe35b8c8ea0fb1c2c386801ea0f718143078592a0f3128422f84f4a0ef2fcc3ce8c5ca0eb187c30e8d14a0e731f463f8c7b108a1f92838c0f7091e0ea2837d06f17de0ff45e9506f87d20f9c5e7506d98621fec616506b8d6e324a834cc9f0f3e301a833c1db04050a1e143878aa0cb30d46258ffb1975418e64d8e7b195941863d88782a0bf183c3058530a0bb01240228672a0a707ec3964e838e6e3a0a828c6b71915400e7e59002a09f129c25b8c249f9723f47fd8fcaa047408c81bccb10ff6327a816cffb18663a94618502b908a1f8a811ccb11ffe327a80ecf9520371fec3a750099962327c631845f1cf5400e61d8e2f18453ffe398874e9c13382465587fb19313fee25b88fc9cf3327c6038ca91cf230e2389c037006a0eaa387c71301321c3a7f9c09501221c5a7f8c1e5025d3fae2a7858c9fbb15142c64b5d96d22d727ebc79d0f42326a7c8c65b0cb2178c37181b30b1205827c7cf8f17de0f845e74f8f87ee0f7c5e94e098fea201464b4b8d967e2f1403a4b899806312c60e8b5519352e163458bde96e32d845b8880517031adc6434b6d8d6e31da562cac516da237a5becb790dc619525bcc65b036e19525bac12907992dc65b08b6d91c2119435b8c1296d319fc3458bda96cb19fc55d4aef80422bba5b0cf1711be201460a4b5d99021a045f34b59982219fc60e4b5588ca20145958e0b11c12d46038818a969b0124023878a8cd31cbc1358a450ef219a41df4b438f4222fa59bcbd108323022595c2391a9d2c1e3c78bfc95df03bc571c3ab07520c4c12d4ac5958a237a56ec7b511852b6e1be83eb04720e6a569c8c302463edc339815d0afe196a565c4a107be13d2564c1fb07ee13f2563c38309420f7c13583bb1bb613d2562c6b718812b0e11b8d4895831e4c7c84abf8f1e3822013cb3b004d2aee5938aba955b2c8c5564aa3963e2a8a53fcb1714fd29f65a18a7c94f72cfc53d4a79968e29e2537cb3714dd29a65898a6894cb2c2c5324a639666298a52fcb2f14bd294e5878a5294a32c6c5284a4f9656293a508cb071421010e019804286ef00dc7c7409d86660dda028c03300a100ae050803b0055007e00f809c803b007404e401b80360272013cb81004d2aee5b68026955b2da40134aa396ca009a53fcb5d004d29f65c4802694f72e140134a79971a009a537cb7d004d29a65ac802694cb2d440134a6396f2009a52fcb75004d294e5aa802694a32d840134a4f96e2009a508cb4d004d024e04980268123024401340498092009a023c047004d010e0218026812b02540134045808a009a031ca1100c5004e5088012941f284450749b9942226e2044ca6f011125065378940947729bc51d495794de255a4beca6f12f9257e556895e92872ab44a1493f955a24fa4edcaad13b5269e56589a692772b2c49d49ad959626b24c1cacb130525e6565897892ab2b2c4aa474195ba1d024cbcadd132d291e56e8aa2946f2b7451b49c795ba271a4d5cadd135525de56e897694132b6c50449c595b627124d8cadb1361287e5698a1e93272b4c4c94a4595c62b024d1cae31345087e571821e818b2b8c0624a4395c629924fecae313f9278657789e092e72bbc4b94a1d95de298a198ca1d06610c2650e8308932328744c841d3943a074a0d2ca1d0349280650e8a00934b29e44d249a194f226824ccca79133125c653c897092d729e44b5496394f2258a520ca7914d128fe53c8a5e8bff2aec2ff45d39576174a294cabb0a51265655d899491732b2445c4a21958e22e250fcac31171278655f88b893bf2b1445c474194f61d024e9ca7f0e81274653e87408c7b294431e49cf94a618f24d3ca4f0c7917fe52285fe934b291c2ff45d39482174a4d1ca3f0ba5268652185d28a53287c2944999944214a21c6c9e10719265e4ef838c8663274c198430993a20c224cac9cf0611087e4d1821e9327269410f4991934e087a4b9c9a1043d074e4cc81d292e3265c0e9496d932a074a0d2c993034925ae4c881a4818b25c4062496392e60312044c96d0111257e4b5808880c7258c031495d92ba018a4a1c95f00c5004e4a1801292832504009493f927e004a49dc93b00253db63c78f6c826f0f6c09b4a0b909a282a6dec72f1b7938f600f8e3c9c77007c71d4cf1807e33c2666c8bb199924ce01789329f671cbc7d94de18e6e37827e0c7ab09d13ebe21690149dbb10447d745638f26) (ReplayFast.packedGroup 6 0x344c4b08943019e28bc4bd87190e4a1f5c34580e3001e02e450f80070ac233b23ebc65918e1158645f867f0f3215844e8895b0fae23e44d28af693a711945e18ba71c36332c5d942198432373410c89d30d162e0a4e9c21915e6119478b904d097212ec21a81350d961ac4470868b0e322d7463888f91996210c64d8b89102232cc6898ced1b9e462c65242199e2e1ac423289d304322f9c5ec8e1b19962f7a4e9d1a313a619fc59e51a38cfe2e0a4e9caf31d1a210c37886611e2e1b2c358846511c2413425384b9097610d4660867f1996326c5c48239165620444f48d131b62254c4eb8ced00560d846e782b1054e32943c6893c92af08ac68642199e2e1ac423282191902386c6668c788433129c25b849f12ae08645b189b9a1d62d6a4abcb1d21d62c5210ccaf313fe3c5c365846511c2413425c84bb0d1e0df48d2871911f2256c10c845105f6344c4b08ced139a2a9c42982db102608746d78b2a843323e425384b9096e12ec1be8465234e27a44f18db113c246a411a8811060208640bd800d001e46ac6e789d113a6255c4dc8277234546ae044896913a225543b891a2843326344c78955136a257c6e791a3043209da8d4cd1312c2250c4d989d719da2a9c4c78dcf10a605ec1b08813001a08e43a282770551469e1be90e7073a250c05a898f02f5469657989ff1e2e1b2c23288e1209a12e425d837d0e3223e44ad91a508a20bec4b08943139a0b6c31ec00d002218f28d2c4b9096e12ec061817b131a263c4aa89b5134e257c4a180111b9e08d4873830104ee27a46d891a380560a9a8d0c37d15ca2b7c4f38a1f13f61134225821d0fbe0b6c02e823502f6467e06c83a09ad7439c17d8d6b13c538ee6b08a87221237e4090811d1c7621cc00e8044a33b1f7c16d519b81be0e828ccc6f30dea1b9c8b48685180545a63638f1715ca279c31f868f08ca3304342868717062f0c5f38ced1316465c1ec9168a32f0df48a7839d01b205ea8caca9113bd464e3638f1715ca279c25384b7093e0df4232839d01ba1a1461a917397ce317c2089172a3231cc460c518f9836213460b518d9832211c60d518b8f6237e28c4c7350e6624da8c3c62f0c6224da08bc0bb022d43363dd87a9196a329c426826b219a23ea8c2c22505d5460e4f18ded1af237f447e8c830dce19c48c08123186d46064f78af1077a446c47e517f937a0aa28bec95504ca00ac156515388b2454a8bdc62b190945e663184a1187145de4f08a810ea145d61448577229945ce31f90e9198145c605080a5056145be191832d055145b61948d14a2cf0df45c18bc322ce278c68189fb077a45ae84f80bb0899459e1be914f073a03645c18bc3213e459c4f7509f877a411c84f8112a2d343fc61a516793fa11346e4844a9ddb2e745c88eed175945964268c58a2c705ec6a882daa23b315c88e87bb109a31728b0cc99108e325a8afcc5b108e31728aec73118f9456e215841317a5456630f872ca2af225c44a835120e94556317873d143d454e06e8a2913b737cc1ce4599894e166447e49a388b207cc27b46c582122f3a2cccaf313ce453c57c894d15e227f41be84a708b2423c27a844d08963dc41ce8087016a083c0bd898d131e26b449d89db128608fc29c835f0d8a1664403861f134545463158a1ea29f0df423180df0739423e57c894d15e227f457989e706fa129c22c844d08960e7427a80b502f60c74847514d803e006c023514b873a064c22651498fca17143f551479316271c16d8451016a05ea8a2c8250ecd450e3d38762a1eb22fc3c6879f0f3219fc3458c9d194e320c87a8be8a2832b3c56c8ded13fa2534898513f900e187c44a513d8e621ff43f2513b83fa1cb2898c37d094e11648984e1b84721e7c70d8f70a27308e43ab513793ce44d61ce9133819e1962862caf9129a2bc44fe8af313ce0df42538459218929b60318a6d0da537261948dc8a2630e7422684f5145213dc05a8191069e038c4bc8968a18702d4861512f8ade1ec4896c8690f0544ae4238cfaa253280457c46c98d921b14689512787e6439e1be90e68c8f0e7c45986470ea5449645f878d0f3e1e643d0868b18d231ac6378bd90ade37e441588730f0e1d8c1108ce30519147628e853e869736041cf43098a4e2bc45218af91c9e1cfc2cf85a30fae24dc49a895919da118411a834b0611448e29390910e621cd449b8013133a28f40fe872d0b7e17ac2d451218c5e18c449a511f933607f288ecc570f52316288dc6e7223303fc33851178c7624ea88ac4a707f23d02889cded073e033c521865922021ac445986a0a22320540318aa8a21f0a5c840510d85b6272c4bd510b8d162f3c884c1231ac135ee8438bef117e35ec7fd5107976e2ddc68a510584724402881cac915962fac20c8c38a20337ac6f687531dc20e7a87fc1230ce143f639e90fb8c72291287cc26904ca33ba87bc45907393d867b088bea1eb154c6b0856f0cb6052c2c850ed88b232945fe90ed07de43ce72c82a309e943c667a8d611bf2184c0f28714a1df0d6c27a50ed994a2ff41f988bea1d71044874c1230799439e23090e5846a0e6a871c2b1055e083413b50e1945a288a86fc35b1591437631d863902ea33ba86dc03f06fa358c132829712763dc4231895ca1b3287c34f86a1217e1ce42df85eb02de16a486bca3512b1)) (q (ReplayFast.packedGroup 6 0x48b63768c6722cf1a14647506588c640fa3a0c5d11a25035621a80d50e823fec83291418d0a309a3a0d22d245e1bc437986f506fa459c6398ba716ce31c46138c6507e612dc67d9125159e2b348a08ded1a06314484f83bd2102411c491800d001e02cc05f826b19da31bc1cf8a45108e08e43a051678de21bcc37a86e70d1e1a1465c8c35190212dc1ec8cfb22ce116462f89231966213467a8ca481ab0354917c6870d1631c272ec37d08c639728a9c37d22a548b6601922b8d0a2fd2913cad515221dea06ac0d511fa23e4253922718e62f64628892318de21346359229a2123302913c8fd094e45ce24f917281ab1b9c37880d5244b1b9c3428cc121fe2f9a8b9c68522e5488e4918b3aa4432fa45eb892317c9487e3079204a43b119c47082fb0895486e25d84b919d948662098c08a42f2044561521587064302909c4a7241548468748b58a41f1e343cf8833182942365728adf143a1a8434f8177088a17dc8468a1ea41b1b9c87f520b88be48260fd84f6a40f0e0c8c052059732006c00f801d14d1480e8408c08a40319fc64251ff9b423c5a81cc6c7207147f625c84bb06fa31c4647907f17062f0c31686ed1e2e2b9456f8ae9143e28746bc8a770d3e1a8447c85f70fba149c0b7894512be28f44cf85a903fa16fc39651fb873a033c8fcd1dd1e2d47de5678acd13fa35e4226869311f947d645f867f0f1a1e6463b90f1191147ce0d98160a3e322fc33f868b0f3247be5c491ed97be30b463c9109192947ae64784a718aa12dc615849f0cfe1a2c63b91e9a1d62f728f3c6b70dda3c5c8f2c11511f92a663638f1715be35e43428a9911f9478e2d48a3d00c62d2400951e1a3c2319c63886b70dda3c5c5728adf1bb235e445f88f919821e343cc88431bf231aa8f0c4b909760df423286c71e2e1a145728adf191e2cf45c18bc313ce28746bc86ed0c5a3dc41ce88f90d3e287c11580d90bee149c67751df838e02ec0bd51d786fa475a8eec6b10cb1476e39787930ea547660e491a6a3a731d41be84651c36327c8e98ae513ce475e1ce91d5819e2e228e9c4651c36327c63a8f1723a31ac466551cf87aa2e54844908707ea2f3c33f8bf721fe43a4384870509a6007c00d91cd803a294a8dfc08305b545b61be8acf159a37b44fe8d791ee2112c47d830522d93e6687487090e0a134c7cc51a9803a29ea8a5cc3523522f9a849c37d08ca3c5c35891cb11fa44dc5794d6b8dea11944708d6b1e2e1b2c4e9837d237e250c003803d16b6263c1de817b13de27f422649d386fa11948a549a78d1e0df423289d315ca2b7c4f389fb1af2358c7b890e7073a11342258dfd11f623f411580b506521bd40bd898d131e25e44e580e305b61f7c50f89a70016470c3458bc293a70df42328f1711c21ac43658d6b13a6472c47e8af315e2279c4fe8d63073a2cac2268943019e02d44bd80e30d16424a8e5c7191e2d452e8268ae515be279c4fd914aa3932e9c590868f06fa11948e488fd15e62bc44f389f11b4227f41de8f17089a071c36591a6a3932d9c5d38b210d1e0df437891bf18ca471e6d09180a38b41347059040a3871bcc37a837d08ca46fc5728adf13ce27ec6bc839d089a112c47d91c181a637228dfc6f30dea0df42328f1711c21b2c6b58d1312c233b455391bf11f62bcc57889e713fa469c22651bf86fa119442f832910aa112c40989ff13ce2caa6b5c37d1ad546f685580e29c772e9c5908b2317521a3c63883f3237622fc3458cc10f1a1e643d08bd918d638ec63751bb86fa11945678acd1b4237b44fe8d791e2e413422688fd0d961bd48d351b98dce1bc487f8bf6a36f12dc5f784a7093e1a2c5f98bcf082246d633f90e917ed45166388c9b2126154c06783a104524514656884719661ef43b251b39996326c11c91b1a2660e822b0c95f0ac225ec00680e2a35f215c65251ad846a0e828d4c6e70de243fc64051a596c62d6c5b9900588263efa2cec4b909760df423286f311ee25a4676893b1a26451c2ce88010e7a1f8a4d2c7d905b5086661380d597b243fc632404d896e08645728dd9009a2f0c5cd88bf0cfe1a2c3cc8bab171e44245db404d88ca0df410c8ae513ce0e740678f71045608a459590e71ac62ba453b8adf1af227ec57384851bb212e425b84bb0d1e424c45f867f0d1601343cc87a100be063c36680d50332064c22889a5234a1cb46f89004a34b376445f878d0d1619fc37386f311ee02244b489cd12760b6c39e8a1f0a4a1f8c3f891a5235246b487f8cf517c146b663c91ab8aa61da28d4cb9d162e30b469a8c32a34b309c66090ff17b1424e6388dcd99362e262a9865a93a3048c0ae404d95ca376425b88bf0cfe1a2c3cc804d134b2d3c5ad8b6b22122dda026c46515ca279c7b8822b16560df41ce90e71ac62ba453b8adf1af227ec57384b9097601343658719234e344c4ac88f908a233b44e2885d05b5013634584a7097212ec0268d13133a33b40fe86f30ba737c4396404d8d16129c25c84bb06fa119402688f90ac2186442e872d228e424a2b0c95f19da25ec8a380e3017202d450f87df08a1013634584b909760df423286f30e3e257c4a28ced12f628ac8a380e31002003c05c80b5009a287c22887e10ba5086625c84bb06fa119478b904d11c21ac436589d30432279c6ec8d631ee2439c1ce8b2b0456) (q (ReplayFast.packedGroup 6 0x50c5788da11e2e1adc5798dd90cca47d20a1c0d502862d4c5868b93236e37f447d88fd1b962fdc37386f5134e1a2c45f8719179e43fc67a8f1717de2ff4572876f219d269e4e98465159e368478b88e10d9645b20a1c0d50d0a050c02691e71c76319a026d1e1232601320a1c0d502861bb433291eb23ea2ca45d791ba8ccb18fc02689d30c7e01344d341438c7e119470d837d1ff623f402691eb0d6e3c5c57289e71bb20e7406791f081ab03540a18665180632e463890c107aa0f641f583f1186a317c4919225196631c45e18b83167a300c57a8f3d15e2290c1be8e1d194a1e5c42688c9191e18b43598a45217e1a7c3508d7b0e761ce40bb806106ae004c44e8a3d0c3a16a270ecc7117862e0c59e8c0315e2290c1be8e1d191e18b43598a450bfe432270ecbe718be33045e28f991c3943060a180d50cca31c45e18b83167a32e46018af114862bcc4f3837d229e43049168c8f0c5a1acc52290c98d3e1a840bb81750612490a860c0d5028619944648cb89c3b048c2088bc5167e43a433b8edd079e134c8ba46658cca25f63428c728ccb2bcc6ec922b07e61a148928cc08287050c92080d515e6376433290f5180919960a186ed246e2324876414381aa0df492c897d180632e464781430cca32948688c3521820fac62f89231c3943068688c3517862e0c65c863f15f2253457889fd15e63b044f3837d21ce38744918c5f094e11644d19131089a112c27a8f71073a021c0b7817704560a8c14b80e31d06443270ecbe719722bcc7608cb30f2e213470e90bf2485387645986330ee632046efc55919c535ee57b8a7715e2290c5798a450bfe1a8486c873b0e7205dc0ba911f0e5919966018af313ce19944918c5f08b20fac8488f71193608a44cdc7a710561d8a332c14317ce300c57989f106fa32cc3328c811336300c1ec91091869266e6b09109218119965f38d7b191e2e0c59e8af714ee2bc4521837d0c6629142ff8ddf0d621a8470e869e8bff1ae486445a18c662bdc53b8af114862bcc4f88af5096e0eec1de82670cca043c08890750b421ad434f913b0a4e266a2d0cd1312b233b449a88530b4217fa758ccad0e62326a70ec17702ea448c64d87ab1c39377e6658c9b118e08e46ef8cac9af71e347eb85530eca1d8418a88f1106a42d45c64143991e2f0c59e8c0315f2253457b8a7715e2290c57989e7137e3cb41be83f121ce2da462f8923196635ec65287971d621ac447890f3073e034c0a18141055a0ac439690d90c3e18e486d50f3845208e464d85530ecd35ee6018af307e22f1409a805113e20df48f78d611af6430607f90c1186935ee6b0856f19ea079409487150c0a184c7ee8e9b14f52da62538b0f88b228a24bed25901aa2bcc6ec897d180a0fcc45f867f0f1a1e6464190f1194d25f606a8af31bb249643458b690c7e43b45fc897d111624bc5878bfd0f2a33846bd83d50cfe2fdc87f812321d219cc26a860f0e292c3e58790f292fb2be44a68af113fa2bcc4f3837d1802248c5f99089094e116472c844d089613d41ce82fd02de05dc18e835f01c625f44ee50f39af619fc8858bf6961f2c3c5ca878d0f362fec2a987650ec20c544788835216a01d2876c0d515e637643458af9129a279c1f988bf0cfe1e343cf87990f4243cc8f69231185e328c25b892321da3162918c78d21e147b61d891eca1e71e841f9870f248e48c422c90f2a3db47b470ec5531c392da65e783f3117e2da43c6879921e22f8292cc0d515e637644648c05197243d61f990f49d63195466585331d62326a927c3eb218929b62e88a6ca19305bc35040d5a19223f425380d51972317c4918cb31d4a490e4638caca477038c00780b30a8219aa8f7c13516b903568648ffb01aa24ac61b868b17d210448f752218cfe320a8f7cbe91ff630dc47e849f0cfe43a464151e983c2033206ad0c911fa129c06a8bf3124630047529127918e2ffa06ac0d5219223f424f88f91ff60fcc921868b2442222c3d08853109a24bc45f8acf15ae37b453b8d65224e23243878661137247bc23191e9171e43ac5cd51e9894e12e425d849f2436257c4cf924f23d230aa8f7c3f31ff60df470d839d019e47ba89dd075227526e64dc8b4ea4434324921868b11f223f4253849f1ff6488491d88c90e1e43a4208910918b2215c92bc8c718b5495611c872f2201494e0fe895f133d490e86488fd0d16490c47c884d1d4a3fec33f925119ea30bc87f8be0a4a3231c63e524fa0ea344c0fe86b50e59493614283caa497248c64652498352032407c524798a6248c63f52458cfe2eaa921c67f2461432686492419c6632e291fc37d08b228a422689fd142948f66f69180a1931a2c864523b984a248c61950c98de21b9c8648c0517d2320c1f990ff19ea30dc65384b724731e6413588bf1a0a4202864c6ed219248de4648bf8a1931b9c1f990c9117e1e64464908319ea3222918c4a724614326373837d159a340c464908317ba43fc67a8c2b21923222918c4b7244248c44918c5321fe413a832c37d20c948d66128bd7246743fc6295231a44248be61990ff18fd48a63d58df89b930df41ce844d089603640e58dc881ab0354916922f11fa129c9188c7318a2248c6378ffb184e23e44268c6b24522f62918c8fd094e23e47fd8685197230d45f38c5f124632cc42692291949) (ReplayFast.packedGroup 6 0x436456e8ca70f2e3efc64e82390e5e21348769100a1b3324424f84b7186e43a456e8fbf1906329c87a8c9ca0c701340a085a1192243345f4842b124a32d4376906311f1433637690f315e62bc44f883f106fa433425b83bd21a203fc08490d8a19b050c86650f3924a32d437690cf9ff623e40a1906294db0fc472e90e71a25168631f804d1242247c53690cf15e62bc457c89e7129a43cc2d084a7218f116486345a18c7e248448f8af115e6279c57c894d21e627c41be8c5517ae1bb4885904f184a0f641de83bb21a2439c07f826318b21bb45b18ba3163a2bc45218af31ac2314c3198a1f0bfe1682885c9210832230c5d28add15a61f0462c8c5318ae43d6319872f143d43ce4fe837d191a2dfc59c8c5d094e11641f584f709ea0e747b8844d0896439c0fc834f016a08ac86dc0e312ea271449a90fd05b5433e536804d123e24841be90c1219e129c22c83eb06b623f427a86e70dda420c50b8bdd0ce227c487f80ff077a30aa867c04d1242247c8608a6d086a31545eb86ed11f2400c42690c988322b7462c50c1991a3a5462e4a99894e23f2536c04d123e248409a8a9915f225345b48ba500a2432457c894d16d22bc41f8837d14da1e343da87c121b63162536caf9129a2da462e8af51e7a2bcc7968af107e20df48608a6d0fe2433c62c883321b7495462b4a6d912a185c2ca85330aa629b2867caf9129a2da4878868118a5432648f892118ba211c92b50c198ba1e7462b8f998aa616543b085910bc238ee301862895330fc448f892115320df447e88fb1b961bb437a8b6f175e3154646845916d248fc42a8a1712be279c4c78e5d073a034c0bd4a99923e24842538c5518ba1bb47cc4141809a18fc1be868f0282232454c8af315e22bd49278f2d13e23b0479e8c61124a433c5f4842b218230dc1ec83bb04d638ea860ccb506fa41546b790c121b64324876cb41170e18fc56e8fbf194e32743978f5b227e380c52287530a2e0a6c132853d113a288c30e8a2d126a18dc2af50c1a0aa0df486050db996a211c2b050cf86fa0fc48678c37077a0eec07f810904d643666418d61194d433e20990cda0aa0fc4860cadd1f7e329c92a8c9c95332d045e38b870c7e0df447e8dfd11f6372c37386f5190619c407f8a9917d243fc61b83d9077a46048c18d0313fa439c509913118c224942158cb520aa230c42a8847219a33b464e89c7047244041cf873523120b6c05a8452953337f464188fd0dce1bd46e588fb178e2e1c347837d07e22a6465a892518c211645b4923f142e28544f389fd1cba0e748e0844a9533213467a8ca694db44e462b4141809a12ec25b84b9094e2a645798af515ee3cb44f38f3d14ee05041ea83f11192318461b8be9124a32d482a906314da35be37386f1218129b686483d506fa29b423183a1019e196c2998add1f7e329c6b78c9ca1930f5486c4a6d87aa433c5a08bc7170e29b486450cf86ae225c40490cea1930fc45a08bc7170e0f5489d899d1a2644fc8674a6d8d1e18fc3588a6d0cb2033c70ec37d08c246b20a0c04d15322bdc53b8af51e7a2bc44fe8af313ce129c25b88c918c230dc4928143196a41540a086e70de2320c70e9065a1fe2fa20a0c4a718c22f1c5c384b90976127c347863f0282418c83290c908c63dc486cc239219f3efc64e50c9a1ce0df46b190752276455c44e872d133a0d240f58d130a261fdc22b839d1ee208ac8a35065a1ce0df46b1906514db29b48ab4141894e31845e38b8721ce0df46b184b90976127c31f8e5d20ea418c44e9157069229b439681eb0282144c22b839ca0c7213471dcadd194d2a6625384b71c762a6437386f111ee418c4908c3717d2430687f8c82a0c72f5c9198fcc9f333a9492b4e3b894e12dc09a8a990dce1bc447b8e1d18c23f3462986d70ce219bc0948b8c9c3b04d44908143186e320c6e6c6710cde35ee4618129171a1b6407c857d0cb52e3632c8655249203e429586af00e2234c30485b895332a644648c60953324944908cb51d4a15864698cae8287104c06ac921186d013606a88db125613bc0a18c03009a0fc41ec8c350ac231c454c8c8f23fa479a54cc6c71e2e2b7c6bc89fb08ca0df48b988fd11f611342258dcb0dce1bd419491688ac3050c60180d511b601341ec8c3507e22f9c1ea8bc317062cf4493837d22961584647907f23ce3c5c24f84bb09722b7c8748a1d1af2320447c863313c21a7c84687dd193632b44d3c5530f7a199640d87608ac3050c06a8c030ac22bc46d08f170d62119457989e706fa46ca2b0c68f0286300c06a88db009a0f641f8914b0c7e2f0c5c18927111611941be88fd11f212ec25c86651e2e2b9456f8ae913ce27ec53b91b30daa1b645c682f3228a08e41d089a712ca1584524805f0332188439649a791f221744698cac8ccb050c60180d508ca0df4358866515ca279c8d946659996234c831404d980611941be8665009a31c454c86c71e2e2b7c4fd8d79089a112c47d89a711f91996601846506fa199483f8f1715ca279c1ce8b2b019e37324d3c3292331050e0a183f507e62f3c84383d501aa35ec5fc89a723cd35ee1f991ce934f127c8da414381aa1194342814315e62bc44f38dd91b42353c45f88e104521d343c687f1134e2fd48d58bfa934f03540a18af11b423c5c34289a7009a38ec81c49a781aa))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac8d288f709721bd437691470b3a029482a889c9af7486c8588a6d171b0d5c40689e91e7a226a5b8c9b90cdd2a9e25b837d07e2471409a86f10dda1b9c23284131f3e2d6c58a8b9b173a30a433789b90d621b5436c8f1700ea2b945738adf05e6279c24289fb073a353c530c0d3045616724dcc6710cb2031c5c6430986fa0fc48e281350de21bb43738b7f16722efc63f91c30cde19c425b8c33082635ea0a1c141009a0c240a18aa721e626e45788da11f7e2dc24dcc04d02820c240a188fd1ff6127c5308041007a2dbc4dc86b716d63c5c3198ae521b7296c3354a61954e23e4426885311fa12e425d8ea5009a0504184814321e613bc31f846511760df45628ae515be2ba44f389fb143a29dc88690db228a1a364af921b14c2271c51b868d0322494a346c72d0c3e1a343198a1f0d3e149c2d45145814e028c396510d8d6e436a562c4351e2e413456286cb0d6e20345948baf216143ce8ad842b096e479c5ee4aa7809a05041848143124a2dfc5f28c8d08561adc8f38f17093e12dc56f8c331af243ca0a1c92508ca0df41f88aa716aa443484883f106fa47140a188fca23f1adc78b510d88ca0df4460841321223fec6158c2d0d6e3c5c57289e71a9e08a46f14aa786fa0fc48e28c8d0d6e479c78b84b715be30cc6bc84130287050c47c4309809a24940a08465061244345798af115ea279c7608da113fa3cf478b904d11c21ac43658aa7100a451488f8ccb16e5447e23288e1101a1fd478b86cb0d6241341be911f2126112c32c80cf07420a9414f86b10cb2033c1d0822b005e45a4392889ca2d3215416d89cd12c2454e4698bbaa23f1194470880d0fea3c5c358904d097212ec232837d0cb2033c1ce83a1005e0a7c8a382a5113a214c426911ea28f029c83a514587aa456c25b9092954f0df459c8bbf17ca10ac32c80cf1c3a0e741d08961054a0a6411c8aa71932204c74188c30f52328a886c9251ff623e48ad910d22632dfc4268add16ed064602e837d033206441d0912788a208ac16d51258d621b2c32c9123019e38746895123962a2c948748b08a21b3fec8ad8925221a1a3c47e8ea511f2214c42690daa23f1a3c86dc4b9097618fc232837d15ba2cc45db921b12ca3efc5129055192a08e440290db15ca2b7c79689e713f63f643a883a100c2017c39a9146a21b23f424f8ffb18662f94879d0f321d231fa885c8b30ea543ce461878d177e2ce447e84b9097618fc1be8add1f7e328c64c8dcf04721cbc90d8965144a436c5728f2d143e158c3a98635101e14f286dc4651e2e413447086cb10222562184c14108ca0df41f8830921232bcc57889e71b4247ea847c0cf23b90c260268141124a0c24469902c861323e41f888fd06fa47141844dc98f52230a184c41302872b747df830916fe050a184cb55109a32520a1c46506fa2ce45df8ca31932373c560921b101e20446894141809a0df40a08c0517262d4c4908bf3094e11640a18bf506121b9c37686f30de22fdc2cc8bcf21fe19c45f780ff07ae46041de8ded13fa27d48a78dc915f223ea2ccc3ed22a50c264908bf308b2129c48f8c0116a62c345c9837d11fa2bc44fe8a4308960c245fc862d0d66393c893430997e6129c47e8af9129a2da45e78b53161a2e4c347867917ee16641eb830917dd35be0ae815f035e08122ccc37d08b2129c47e8af113fa112c57c894d15e6279c7b889a305ee1662184c419024644247df867317fa2fec2ac8f5a8287050460281430dda48da0a1c63f02820134602892117e6129c5a98b0d06fa23f45798af115f2279c4a68b69179e23245fc830902862fba184c37d08b2129c4fe844d02ee05bc22583d71d8e3dc41ce8325042a0bdc86d4143972a106456e8fbf15a62ff45fd8bf70e5e18cc5224141809a0df40a08309170e2f1c639814318c224b4253845907d6454c5f490910dda1bd437986f11906460c6b7914f186e423c67d918113fa3722848c3eb094e454c5f48459212223f464e8af315f21eec4f389f1129a3dc427a82972102434661b90cf8832230a0a1c925196a433c5798ec121a21b9c3788c83124a32d433785590ade329c3cb884d157e1dec64e826b02863efa868caf10d0e2fa4215837d21e643d465390d1186e3efc64e8f5b0e5e1564522862b19c6320a87ac42b15b943ce24f84b7186e43a4876c6791905433e4928cb5219e1b9c3788c830d0e2fa46b78c370cde33ec426856f194d43663da8df8a19f24948678cb4a1934534860c12507990c261be8921123e23248608309094e11641f5835b09ea285c50a8a1313ce27f46bc839d1ee2439c22688fd11f6372c0c9822b03961bb442a884716de2ebc8a38cec86130df46288c55163a2e8c5b186ed0c5a1acc8648af315e2287c52185ff0d3e1a840bb81750612495a864c6ed086a23e48018687109a43245eb50cd88322b72860c37d18de32345bf8b39177e317486086ed0c5a1acc253845915e227f4521844b1c9e231c6555063945e157a2a0c67918a5148e29185408d9333b44af86c9133e44ea2d0c68718a105061be863f028216845c38b4119221bb48318c61094e11641f588fd15e62bc457c89e713fa25347b8839d21ce112c2268b6909ea08ac0b78177069e436a831d06315ea3cf45798ec11e5a2bc402681410b4232448668be90856249465a86ed06fa) (ReplayFast.packedGroup 6 0x1bcc378888f0d8e3c5c5728adf1b4227c46bc88fb11ee22445d58aa707b2460247bc03d007e2d3c5b583c321fe2d6a448c37d15be27ec2258329089a2b944f391230112257c67689cd131e4684318918702f608ac8cd488f853e1b2437886e723ce319c10c83d913a64722364c46511fa2bc46d08f1711c21b1c81c8c6f0fea234c636468d8f821d8a14fd1e708ca0df414f88fd0a3a17c636381fd0b3b382c78b451d87e20b441be91c523ce2c845b391c2853f0fc4168837d238a11945798af113ce36844fe912303fa353c8738f1711c211342258c6f04561b2c3fa8961234e27348df419188ca236c1be84a7032224b4628904f0d8e3c5c57289e7171a07f61f88e52832312dc49281910dce1bc40fe915b0a3a0864553910d096e1b9c37889cb06fa119478b8ae513ce2b7c4fd8ae7090a3cf447b85f1053e167440683570e3e226a2cec37d1e2e2b7c4fd84650976037c379921b13161bb406c817b08a22b944f3912315ce12142ce821d0c82287a14fc3a1054a0a7c11c871f113a36aa2f8c37d08ca448c3768d4f073a439c8a7822b01b2167228ec6c7043107f6232837d07e20b440fe8b670d8e037478b83099c160e72168c687174d07f61be83f1238a1bb423281fd1e2e2b945738adf13ce12144fd91231a9e0e748738a6083fb0df41f891c511ee1bcc36586c70e362c846bd8c6e832312dc232830922b635ac56f8ae91af229dc47c909103221adc8988adf1af223e41be8ae513ce448c5748a77143a27ec25384b9097622ec0fe862d0bfe423450f869f0d923e4429387dd00c2422c90d41fd91f2279c25384b909760df46378ea510a61a320c8cd6b15be35e447c91311ad62ba453b909115be35e447c89fb15ca296c4f389bf094e12e425b84bb08ca0df40c8805d00c208d470e851d03fa036433c85f1243625144b49253131629344aa89b50e5a05ec015862108a221341ab889105a209dc15545f190a621846198be518fe442465141fd897212dc25d849f03f9147625c84b70976127c36381fd984e31bc5ec8853109a486c4a28977146643a40718c650c6e48ea0c8cd6b15d229dc8488adf1af223e41be846515ca279c89189fb1e5a369c0c881fd00be037c1d0822b047214747c8921a8a3b29545129187143e147432841fd91f20df423289e72246129c25c84bb0d9208e41d080d90c82287c8c4899d243607f42f8872c8d933e443648daa832323e41be9123094e12e425d8c6f1d4a214c90d895f138e28944cf913b00be06443968891111e3efc63482391fb1369e3668da6a1232e9c36391449f23214c6d5cfbf1931369e36586c72162214c6374d6b88ca3c5c47086c718de20147df8c68861312dc232837d07e20c245728adf13ce35e4595839d11f203746138c6f18d2104c4268dc918d50c261be83f1238a12e42328f1711c21b2c36386b716422e9c5b38c6f0fea2034858896110a6273447c8af315e2279c4fe8d4f23b2449a0a1c14108ca236c026837d0c7e050c49683090dce1bb437a86f11ad6369c6d589d321262b9456f89e713f60e74861844c9b570fac1ec92349b4f0fc4849837d07e24714376846515ca2bac4f3894d2246482c5d18b63238535ae253904f163e2e9462a8c5321fe19bc5eb89b907e21ac436c8f1715ca279c5958d4f18ae08a43dd8d34861318fc232837d061235ac8f388fd15e62bc492789e71b423c5c35890930cb20f5406783a10472230c3dd8c569ad7129c8278b8d97ae2b1620c8a6d8f8e230a184c3f1061223f45788da121250c261be83f108ca129c1848c550d6e3c5c57289e7073a2cac0678b8918ad0c261f8846506fa0c24536909111f129b61be83f1238a230c2538b6317462c74232837d0f5e447462c8ac11022218440790b08613129c5d28b1f08ca0df44608309073a353c59580cf0452315c32c86d91a690c264f18dab094e2d8c5d18b1d097212ec6c38aeb12b6234c62d4143809a050423288db06fa24940a186e70dda0c248418c8d14da43cc5ee88c321fe3e4461580cf096e0f6491e839c94db1bb45d78b6f16521bcc37a837d07e247148e184b711ee2b1490d8c2b15ca2b9c20989e71e7a415453690e71016455a184c6f10dea1bb4492846506fa0c245c68d6b22d20f648e589d315ca2b7c4f389f113f60e741de844d016a044c6d391dea2d31bc437986f50dda1b9c232837d154e443438c8f1715ca2b7c4f389fb1af2113422588fb10aa211c044895f139a263c8b4817b00ba064c16d822b074145a600680b51c3a0b6a6b5c6f10dda1b9c1be8b39177e2f9463f89cb21fe0f648e38d6a971b1bc437384b722b6272c8868b8d1e2e2b9479691690fea45b48b988d3186145ce338812311a62f8a8b6c8d318f945a637886e722d245b487f8add1f7e30bc2b18c2ca2db2b747df8c7b0ac631e28b4cbdb0cde2b747df855917c23db45ef512586ae203444b5123805a00bc1d0510d969e2d6c87f8b6a971b12dc24f86f122461c6c36686cb0dce2a9c47b86f3243642c45c69124954f2e3c5cd90ff1755272e9178be486131bd4376892508ca0df41f891c506122a9c8e58ae515be279c4fd839d1a9e439c226844b01a608ac0bd898f139635e447d8855108e0b6a553c3f116aa0df48e284ef08ca12dc55387191e2e2b945738adf13ce3cf424289fb1ac60e746a790e701a6)) (q (ReplayFast.packedGroup 6 0x219440188e082d730745f6816b1142483c6d3416b97da30743cc8c170f1a37e45ac410d8286308460f843b1242247c60d8b2b17da30344a98c0d07be30241ea84a706b623f457c894d1b9a2f4457a8f3d15e227f45798ec11e5a2bdc5cb8b5716222b747df9055182e30544268d231eb61cbc89f8e031fa2227414c8269101218748ed8517021a303c0b581f309f211744ac9121126a0e2c50f416b8c3a09a483a90f908ba05ac0b8c38b089904366068b9716ae2e64588863f15a614f46088a2312ca24d40f98171021a25c2526c7a90ec5254e25388fd15f225345f6835b09f607cc27a845b08ba373457a8f3d15e626fc5cb8b57162229346f18c0f12a61e5c60b8add166e0e0c76382611aa6387633c8c109bc70d6c5cb8b571622378c4a9c89d0c3e41d4689895300560abc1338269166e2b7460b4de386b62e5c5ab8b110f2e1e7460b8c1515ba3cec59b87f107063b1c44d826720e937361fb81fb09f510ee0a18c1f183a10ec6d3c685181d35ee24f84b721d630226b5c26b2101348e39d82650ee9293642388c7183110ee0a18c1d17da10ec60a879f1a462934530c8bf07aa2982526c143183a2fb421d8c150f3e348c6108acd1af235ac5958bd118423fec6048411149935ae0a1868b1839348e0a18c2117da303488a8b2b8dda2324609443b828630745f6843b07aa4224530d08707fa2f44526cb59242243fc09184d509a6487c339443b828630845f68c1d19961b5c4788c13241e1bb445f9115159a30346bc892311f2306c4268f3b182d07f6253920882870df40268b4517162f2c603843b08ca293465d81fd07d60fc46318925196e298464f82390f3a20144708ae515ce3cb44df89e71e7a158c89c8751074232a429987330e6a033c32d8c750a76050c06f80d912a624ec3da802b12ba44941ab8843127a0aaa530cc07149a32ec0fe83d51f7d07f66038a4d197607f464f8b55165632dc6c3892515d63c5c80488d320d507f60fe8d8715d63c5c35886c7199631d20fecc07149a32ec232837d1a9e348c63a86c703fa3c5c5f58ae515d627c44a68fbf085610645308c629a47353c1148c07149a2a9c65d4a6198722984250910e9a43344c0f9834f19d92e3653b872c954f1f046f14a4d87e61a148e9443b809a32f421d8c071242318c48f8cb706b60fac22c8bcb168a293464f823915b61e744f48ded1e7a36c450a82b1159213f40fc872b113e00ac403880912aa2572526cc071242318c48f8cb706b611645268aa718ea301c4908c63123e32dc1ad83eb08b20df40fe8beb0cf229846428a171f7e27c420c8c3909420eec56382611aa632a2553cc071242318c48f8cb706b611645538a4d9bda28545264aa7980e248463183eb08b2475a530cc07149b440c7df49d383f6038a21dc04d197610ec4e5c68518e9267630f85cf1129224639e893a887701346038cbb07e632f421d892318c6116470d8c9f105626745678ded1121267645f878d106522466038cbb07e6318c22c8e1b23ae327a21dc04d197a10ec44886e7009a32ec60383f3196e1e8445f8acd1a060df44ce8beb1192420c87f8f21187122460268cbb180e0fcc65b87a1117e2b3c6f68cbd0c7e2e2c5a2837d133a272c64f82391c360e7c23188c91926224488081770e661cd485749cb809a301c1f98cb70f4222fc5678ded06fa332c47885530cb6033c4dccd23073d2696067865c933f02cc089443b809a32ec65b843b0dce301c1f987a1117e2b346818cbd06fa26745f588c9210643fc61c8cf5195209ac88c83be933b01343458cba91ef08a4690443b809a301c1f987a1117e2b3c6f6837d0876386c1ce91d5193d10ee0268c0707e61e8445f8acf197a0df421d8891193e23b466548919bda08e41cf80cf111e444c649488f8dae1962364c6d7199514764648c92865303cc32c421d843a269214fc413118506464f3839c828708e48cf91888283202c44a404d809a0df40a0846502862e4c5a9819117ea1b1c78b8ae515be279c4fd8d79053e479c226844b11fa37f46e588fb03960ca43738bf719da262c8cb851d180224945f9859907ae2f3c87f8bee8a3b210c42690d917f90a7e25b84a717de2fcc4928c01053e1b9c3788bf721fe1a1c5e7429f91f2210c4268bfd21b219e45fb419182860504232804d06fa0a7c8f38bf90a3a30044928bf3032223f46fe86e717ee19c407f86c9179e46e45f783d7077a3c0c681871d142613da364c66f026a0fb490589b9142a1ac48ff4191924a2fcc5fc863f08ca2bc48628da107aa230c3dd8bfb1cf6064228ed1e717f2147447d8847032117c66d089ee8a3b2fe4232851c853f01340a1814108ca12dc2538bef17e6104c4928c010be22f3c8dc829e8be3050c02684a717e6249425b8bef0826050409a85f10dce1bb43788bf91b9a2fda2f8cc01094e2fcc25b8bef0826119414fc29f1e2e2b7c6bc88f9109a2b745fe429f98021adc5fc829f0a3b2bc46d088e10fea064214fcc011d4a06464698bfe82870504232804d06fa050c0c891e7053e249428e85f10d8e3c5c5728adf15d627c44fd8d79129a113447e8dfd1b9623ec0e586e711ee22440528ba315962a9a2f8c51d23ce314463383eb218a274c47e8dfd23921b9c10c451d88ca0df42f883f123ce314428e90c511f90a7e8f3846506fa0a7c36486e70dea) (ReplayFast.packedGroup 6 0x134c1e85289847611ac1cd5287897a411c47d52858032005c00a86b10d8e4a0e7c68aaca5031a1493fcf9f155949f60f580ff006a00cc09e8159161549ee25683baa4f3193c1cf5275806600dc93a52778f3e08e474fce9f117d49d61b882caa4e744844d4823ca4e31e0c937c78710e60a32936c06b006a00cc0b0815d02420812935c7330e6a24d2591c6871645274601a803313a12b2e1ad8acaa4d31ed459952678f6e2cbc6f18a62a4cb1094585526382c205740eb820480db00e4019806d24c3164471d8594a4bf037c92ec53b0a72343292dc9e115bd49660ed8204a4af1bc48014f3184763cc292ac825104601d2927c425249303d41d452478ab615746775243892e126403a524193ea22e291fc52b0af148f61bd878f0e5e158c560826b150211bc6a58d030eea0efc1dd81cd141548ee22f90a6a46f22546b988bea46b0c9410a82d8a46709543b1523186b61e8444e522f88de0fac11c9218a45b1e7439888470e9e48967e891199bd62ad2799c73122323cca0fac47303ea13f290fc3bd239212ac4b252199e5a279c908c751241f22d41cd520391fe3c1c7e851ff881a102c5ae51fd8b8214f28fdd1190e9d47d612a882510460e9c1d581b500e947c639a837f143d342e1198d0aa3df23ec8f6c2611e95474e23a881111c13db639a837f1489378e402872f0f1e21346f188f923a61dcc7b68ec1156e47ae38d8894a3a721346f188f90f1e1cbc40285f923a62adc55a8f2d1b421d3c46f851723d628bc331855ea3d7173451286490a79478620683caa3b301048ec51d3909a378c47c85f9008223ec8e981d10f1e1cbc4029113112a251451991e10e9e347c573871b11bd47862fc85170de2157a6f1c84d0f1e1cbc4028af315e22bd47968ec11b423cf46a4874f1c1e380c6f188df11c2444c44b8303041a173418f81a31a2625844eb89af06ba33dc11e51d99a26472a8ebc6b10ca9474e426878f100a0cac1908e031e0a225a8e7c41d12dd472e2fc81d119d947261de832b077d47160698381073936de32c865b037236da6a3d0711a8d470e3e291c1809e1642688c7371a2146fe3cf88bea377007400f8044a3731bf46e74e1b87e6386a8dbc8690f0946ce2998654a35b1bf447c51a78c5a1a828d2c0c701f1222630988889a5334a41ce51a1841e0bdc16d519f8cf62fd28cdc79b17f54666109823ea32f201444f51938e72287a8c1c805112945ce56f8a1d0d3d45a633d8b6694032804575515b82ee05bc07151458f1a40f289dc731143d394e1f68e52a2631e74799c2391e65449e47c8ea5109a3282891ce71223b270475251199a3e277a88ac2390559444e05380a51139443e42a88fa9b5b20d46d6510da2e208e45d951039e5a1d423f0c4530fc21a9a879c62d06fa03640bb8962a1cf25944a8802aa1c71cdc52250c98d4e1a7c0bb816f0d763432862c37d08c6466a861c53b100e44e2849c7f30e9d41d686988fc9f230fcc1f58c5e8877316467a8c5282d72b6c643410d82863084086816b0876424c37386ed0de2304c6088925181a129c83a88fb0cde15bc7c85093924a3034253907511f93e4660b88571f2142463d788c2a11b1c9c27b508b87ee484a83ac925181a2bc46d08db30d6e304c3638c0f0d62117c6658c151cf63e42595c29909e910ee0b5810d11b6050c6108bed125a306c21d86e70de22cac6084f9191a6306276cca611c7a2564365880b11bd38f63668d7b88d2238a595c66f0ce215642b7856b0ace305c3cb884d165623ec5798ec1157e1dec60a826b24323efa595c49f096e3024209812b025248149268a688877043446d892d0286306c0b58c2108762fb2530c46712a72034470443b94c223f45798af51e5a27c47608f3d1af6254c71e8c091db2305c1358de3165610ea76cc38315ba0f542158b2b077a2f4413081091aa6304271ec95314c223f457989f11af62bd479e8ec11e5a104c56e8c170876378e70188051db235224a9ca6111fa2bcc4f8878d0f2e305c4a983d50856104c5958bd1181209841c183bd0f0e04242b78c109af7210c4268c170f6a1e141308add16570f54209920294c32e5c5ab8b11093e12ec25b8c090826254c53088f915e22bd46d08f3d224a2cac3669157100a10ea595cfbf16c129865cc8b131086213460b87b50f0a1e0c144828b0ad215b4864804692a71e7421dcfbf182905ae08688db028630844958927087605ac37386f1182230745f68d7b14c22b346818d7911f6254c6049087210209ac59549539086254c60b8857183219bc33885670ad604a40958a69240a0a141b484d305d20d1a6bdcbed0f322cae67a8c1682d710ec47e8af31bb205ac530cc1d14c22fb221dcc1d08761bc46088d7b15a71a2c5e8495397321ec42b78e3d1d3219dc0948a68887712dc604849f17da05ac4a98acd1af210ec47c4953983a254c45f443b896e302424f8c1d0876254e1ea83fd24222f4221dc4b7181212e425d849f111613bc60e8b9716ae22fc5678ad51b4236c43458bd1082210ec430896512a227540158953055e0ab417e836092a72f44604826107a2048c5ac443b97a212dc60484b90976222c2778b9716ae2c4460b895312ca25a44a889d5136a00ac871836100ba018421d49538f62210c5cc8b130bd21e14144828b1dba453221dc4b9097625148588ab108ce))) (q (q (ReplayFast.packedGroup 6 0x34324e8c40f09963f52014c23306fe0e7a00cc40f07a1005e09583cc802b006400b801525062c7c94180290032005c00a86870cf22c2c55d841913a116762ce8d4ea5771e7491752b98f6637fa95bc91f14f94ad6235823b07454ace1aa823705514ac622c837d15814abe37f88fca54704ac1e9529d88ee036c1d152998e02373a942cde3004d49fe28988af124d49f642b88faa4d3185c2c75265869213d2904c5591f65439637c88fc93a327440144b478e721cec49d4b3f8386071447e4b3388222cbe0918e00963f1a1453d4b1786820a3a589cf0511392bfe1a1828e94d30d6c2378fe094a713d4528c8e10e27368450a4037865600da245c217041a0e6a01bc31f09e900d61c38631148900ce0598d0c8053005400b801900662c4c58b8aff070629442458a7d0e2600a458f8035006e294c5a384ad07560eb4942845711c62b945758dd9129a29a427b8b3f03f64992529c015002e00640198b13162e2bfc1c18a51091629f49428a52891700d401b848b0759294e00a8019002e1c4c0198b1300522c7c01a8037165e2b945758dd9129a29a459f83ab075a108c212845714a52cbe0198b13006a00dc471845707592bfe0198b1300522c7c58b80350032005c00a8037165e128452883ad08ae122c53e928511c600cc58980150032005c58b8029163e2cbc01a8037075a115c1d584ad168e1c4c5728aeb1bb225345348b3f08461094529ca5314ca2b241ad8afe965f2cbc389c03316260f543894b2f80662c4c0148b1f006a006400b8015006e2cbc4f889f5142e2b645349208965f006400b801521ca285c6ec8b3314f629a60198b13006a006400b8015006e0eac3458b0b0842294c45f879f14d22cba599cb17077609841de8033162600d400c8017002a00dc1d58423084a294c532826b02122ccc6a98abaa4cf1af44715209967e0eac1d6842508ae482453250e5962e0ef40198b1300522c7c01a8037075a115c93e4a4f88d64392036c46b073601ae17e84f48067005400c801724fe00cc03640398d8e3c5a019c02900722c2c527812100d600d4019922382b249643384f8d8f661e12527c015002e00649118a7d00522c7c58b8f8d168e12b4035820500722c2c1bd83d7006a00cc0ac80ff077a27c457988fd0dda2324527522380522c7c58b8f8d168e12b4237928511c63c0c575894d24cd3e369118f8d24d149d64d6823ea4db17e43b9526992262cfa933c029163e2c5c1eb927ca44700a403582050032005c00a8a7d244600a401c8b0b006a00cc00c8017002a49b40ac80ff253200a458f846f00722c2c58b837b07ae006400b8015085a294c1de89f11232285c8778026a44700a458f8b170032005c00a84a125393e7e50a8da11ca9396e23784ad06f60f5c5798af913ce27c44a6839b077638d614b8b3b88de13d2593c37b07ae12ac08883bc92af08d44ab4b2387ae128472d4b05908e23ea57fc919167500e67cf8b228053006400b801500522cfc9338029167e38d401c8b4680db19e4593403980722bfc5974039807200cc01b87c10ed21654455806c95ff006400b8015124a009c0368de324d1050e18488e08053050c01a803700522c4c23f83ac955b211c6a04a03851a1e2a014c143162e38d45a38019002e005493a8a5314062cbc465802914f929be42e8964805300e401b802916661eac3b2402987ba29a445f8acd1a0635e456a8a91159e36841bd8b050072006400b8029002a00dc13583bb1d0612f453787670fe2206c46f88e1004e11dc23a884d246e23e43bd85c923b129a601c80370f1a1d92501c43514d22ab450182390f3e0f741bd84ef117e2b3c56a8deb1bda36c41cf839b033e11ec03082ff060e0ac493b91390e66288c4a8802b01ba14f2556c015002e006453e82390f3e0f741bd8b0515fe00a445f8acf159a37b45218d791a060e7c1cd92ad244649dc45987350e6624d405a80d901662ab48e492a312ca293c37688f90bee1a9a911c19f002a005c00c8a7d09de2c14014830708f6281c4b0880724454ab625f83bd2557073c47e52a9901e44e494fc5cd11bd29a63cf8a69253d4a9e05a8178a53f0f7445f8acf1b42237c00c8017002a1fec46a8a6e94d30f7411c837b0f3e22fc5678ded14d20e7a93ad29f250a49d24a9c47512a54a9625f8105077949d694f8b17254a1a2c58587cb24e94a961ee8019002e00540138d0f165e00e401b87c50ec94a7e00c8017002a4a7c53e52a3807200d436b865ca54311ec4a18a04a53f232c0a1c1430032005c00a92999f1a29ea93ac42724e94a0e00b8015003249fa0a1c015002e00640a19267924229f258dc6cf11bd29a600c8017002a1ac43259282828738d45a38b1b0032005c00a929914d2050c7c68b3f0852249446189e524ce009a27fc3ab09fe0eb294bc5190b4d4a064fa83be9c6b38d458b4f8d8032005c00a92809c6b005c00a8019253229a448b891b123a29f453d8027252e38d445f8acf1b423e3494ec8d114a13e3600c8017002a1a1478b8aad0d623e3294dc943140a11e294cc035006e0eac28483ac9c6b1e3401c80370f3638d2799c79d1e6536e613583e71b722d0a94bc3d507ba1c4c5895295908a1cdc6c849a3894a268a949c4bb208538464298e10a4fb49f427b529189f6066c27a528f90a61bcc47c528d85020d941a3528b84fe) (ReplayFast.packedGroup 6 0x1e3405680a926a62f143cf8791172a2ee42048e44a6a71e346cc4f578e5e1dd2420c841094e3d5c5d0534d9d1a3d8e3438eec9eaf0234045808f1196235c5e48bb1269a1bb477a484190822ee43979353178a4d545d686f112022bcc57c8f2d1d8225343b98559175a2ee439780af015219e45d48f8917823d8c2c687cd0a662e543a9835b047237347ab5355a6a62f144208bb90e5e01a41d886611dda23ec5798af115f23b046d0894d0eea09849aa88cb269a2f229aac4ef11ea02340458ba109d62da48f08b98908301a44208b951c962f149a9c8fb15e63764759c8bf0cfe3aca420c06911f62bcc5788af51bb2368479e814d178a21045e48f5519ee3f445cc8bc126a310348484f55900a2f043d78f54a69f1fec3988e7b0ea2115c11483a6a69b0234045808f11aa235c5de8bb126831adc7c34e978442096a420c74300d20a5447d8af31bb205345e288f509de0234045806711962e84275810d081a0f2c144825b11de0e9a0a6c3f9237d01a65ce814d172a0f7c0348841178a46fc5668d791d2d39ce404895891ef12b4397879304d63f0c3ba484191ee01a40a68b95173a12b448f8bc1118e21043f98bbc91ef01a45ce814d172a0f7c47b8af31bb246fc5e2891f1782211c9a04967909a39ca47bce9700d32e740a68b95095a13bc47a80af015a2f240348967100a1fec5e08bbd11ee22c49a5c7c71255259e0348bc9029a2e545ce84ad011a022c277808f26922ec44b38bbd1fa62f049a588fb15e23684470845f1df54d2e47a80af015a210c42b88b117721ebc4954fd3908e21024b3c08b011a023c9a68b9c9083259c7e8406997921d0c033806910822e74045808d011e1fc49a548f7908621a447d8bb915e61cbc3c9881d84d63f4a0a6cb9d0e8602bc056808d0116019c0478069029a2f0447b8843103a2f143e488b1123e1fc4420934d97924d2e9a488d317614d2635b840126894d1e05680a9059608841644ecb85960b24110825c903b05345e088f7108622ec27788f51d962ee442b8bbd0f9620729a2c6ed1c5d207605780ad116220744954ecb89de23d405780ad0f6622c4475892a91ef2e7405780a911ee2f141f18ecb15e6376445f878d0f2219fc5dc85930ade2eb2765c947173923de5ce84ad11f605345e087c9173a12b457988f71b062e6247bc9f113ce3adc05680a907ae0dec9668ecb04c22ea416288f70cb14d0e3e48d829d9727c44f380ad01520f5c1bd92cd04c20b141648229085a3b2c5c8533f9f123dca0a6c88b09de23d4497814d267e2e442168dd126594d064638bbca67f053499ec68717514cee33c8bac829b222c75b84ef11ea022c04787cd118624b42168b910d022eb432c814d0ce2232438a5339833a13da99bc0cf073a03d45cc53358d221f8a999c46f26630dec1ce532f8da2238a996c0ab015201940b0815f018e03f2995c3e30781351e1a98d46a65320341ac8896a64f03fc6da532590aa4c8e25e88faa643103c7ea531f90c623ea98ec45f11c117be2f785fd11294c6e1148d489a3b12b468e4cdd8f5a33727bdc35b09f93ace1f18eb307f63dec5d653198756031c7d85317860213d298ac7f31b794c4e3fd87509eeb02b405580a9011a0f540ab811b173a0a4c1f383e307ba2e545d28f7517314c4652586209ab7356c7914ceb900a33aa987c71309ed4c363638f2aa6172ad46d08f2a90d721ac5de5309948a27bc68e53078c66426c87253058f56356a981c0ab0152102c0af4351897a21544804331897a21541a8826706610e3649f838ca60305840af80c702654bfe07a8658a47f1d4c45a839e9b53164c91f85948667132c203806f25fa06a40d784550a2623541998da9074d4bf620383a8a5f71fcc3f152f99846313c76a8c46a5ef0f3c58b83cca5eb008c07d52ed87560e9c0da92eca5e70e9c978c487091201d2977c3ab074e1d8c3b281b50bca4bb618b8074a21f0c8488752eb8f6e360a974c8df11c6202c2348958a5cf108c2128050a5cb290457b52e3868a13b404c8886a22f18e488b41a78d5e235c0ea81a703154b8679689e7241e1d4a96fc2810f0929fe5ce801d0036007c53f52dd99ea35840f2812ca5b74b6c38c88e2a5b72bac4a6872109ed4b6647d8dcb167e0c8c6764fa398c231347d18c36a5af00c40178756a5ab2c245c78960a5a71e143c1856905120122968c035070a24ea409c0631552204a967ccdb1a5639c2532cb91003a007c00d8a64a59b0dec1eb83baa597211460c52c99ad60eec1de826b02122f82963cbed182e302460d8c0d214e302a6b5cc7b1ad630fa6a3c3591a29005600a8d46a487005492151bb802a46ea6d6c0151b59495600a9254a3eb00548fa4db7802a36da8bac01522e9453600a914c812700540494ff3802a3fca048c0150121011600a8044812b005404a4047802a011a82ec01520b9012600a8048969b00545a642bf802a0afa41dc01510753ec600a8fb0906300544184493802a124a69ac0151a6901d600a8074904f0054413523d87b248f2962c6f911f14b0e0d5818aa57f245c49092bf14f50bae18682eaa5830dac16052bf802a02440228049012a232438a867716c93ef61ee837b1f7a22fa7bac41b1ee94af61d483ad0846096a685c46f11d12c2e29d85391a152b0e6a48ac316154a0e134916f0ee92c7e11b8b0b845a)) (q (ReplayFast.packedGroup 6 0x2ed466680691ace092450880e909a1359e047808d0116359c902806900ca2ed405680a91cbe39b43e282ca9cdb01945da83d5084e10547a68ba5173a22fc237837b159e37b499b4e5f80d213441ea8e45884e10545d28b9d011e02340458d67240a0dec2378e4515ca3dfc89b4e45977a19626b3c06900ca2ed412a8ee701ea10841d54ccd80ca2ed42a68f190cc2252432a4bbd8d62237a5ccc46f1e152d2e12a8e5e960711944704951885a230a04fc065260a2ed2034cb95013e01a477f8bc48ebf12b4966465d9e8e2f1204fc069178a19745dc8b950ebe2e6404f8eb31e362e9204fc09f011a022c581808f159e2b545668da1152235e447088df0d961b3435b8bb1119e235c4698bcd17422ef474184670e6e215c134877311f2476447d475f811a022c04783f3117e2b3c6d088e111be119435b8ba111ae2ec232ec0690cba2f147c58065176a3914666465d80d22f145ca8b9d07ce22fc5678da111be023432e8bcd0116023c35b88cf176119760348bc5172a2e741f388bf159e368446d88f511be2384493808b011a023c35b8bb108ae2f145ca8b9d07ce22fc5668d79208a2b3c6d08065176a1e9c6b38bbd0ebe1974773475f973a33ec77d465d91ea236c0328bb5169602bc056809f1606210c42f895b11622e6449580f50cba10743af83ae90d71dec1bd9281152901a67bc8065811a022c0478069179a3a2c5c8806510d6244c48c891b17922f045d28e6d1df248147a18ae512a23d0c5728f2d00ca39b44358eb71d162e4421688c30f1a1edc5dc872f23661d3a7a1c08f011a022c7458b9100ca39b477c920500d22f3448d8ba512262f244358cf69cdb01947458b911cda10944618f430f9a2e527a1c0651cda01a45e6891317922ea4363886b1f063d0c55a4f8380ca01a45e6891b174a24645e08e8b17221094461886b1fa21ed45dc8845119a2ef2736c069179a01944898bc917521b1c48c8bc112362e944358e8b17220234045808f240a4cb4685842d15ca254695d8b9490d701940348bcd12262f244028ea68caf1c4c56544d1815602a40b0449d8446096a032c069179a2314032406792a200ac15740659cda2f147458b91011a022c0478bc910d6222c402893126b2481403283d5084e10445ca8b9d04720dec0338acf1f1637ac6f68d0f22720e7c3638533019e195c5d4406590d6222c4988bc9100a01a45e680ad01560194268851308ae019c8078ace80cf023c046808b26b248144358bc519b61a147c14065811e02340459359240a21ac4458931179220145e28069179a02b4055806700ca2e8424e84650a26238426b8ae5173a37647fb5359978a3a2c78ad359172121ae5e28e8b17224d64435465d8d621b1c5d480f50cb921ae5e08bc910d601a45e6935b0ff624745d2808d0116023c902846f00d22f345e0891d174a2f141f788a31cda3a2c5c8867f175a1f2c8c58b95177208e47de8f15173921ae435935b80d22f3448e8ba51cda2f147458b91011a022c0478eb3159e36849ac8cf7240921ae0348bcd015e02b43f887fb10d622c2736cbc500d22f343a1878d0f221e6c5dc8bc11cda44b42b78f18a6b31a147c592ff17514d5e07a83aca6ab11bc917934795ca238299fcd1f267b2b5445f521184f60f2a7a9c02101f93a262508e889e3f108407a850e9d3b37ac6f692109d1701a45e68e9d1d16347c5738069179a2f243458bc512322f04402891b174a4c7478f4ebd89ee13f4190835e9d173a2c5e08069179a246475e4e8b9d162ee4397933f179220143c7874f0a6601a45e688cf1ea6195499e4ac788be2b1a99fc069179a3a763458e9ca60700841108fb09f130dec1df4f458d8e33aa77ec735041a1d42768c4d71c813af63458bc49d171a2c5e28ed10d022eb2034ce8b178a01a47734e9390c623ec1958f5680d33a4c5668d03159e37b4047808d01163d149028e8b178a01a45d280ab01521a1433f8f8b17522eb475f8ebd173a0dec77e8427172a08e4899839e9dfb02b405580a902be058407f93371dfa0ef2749c08f011a022c7a292051d162f143458b911d261a1445f8f838cfe2ea475e8bac9d273d147458bc500d22e943a180670f1a1e7c5ca8427268e3a4a7a2ce8b178a01a45d28f4517523c6e05580a90d163c6a7a2ce8b1da53aee6f5874e9d6b008c07c4e8b80d22e9475a8e8b17713ad60348ba51da22b745d6842b1f053a2e745892117913a2e0348ba51bc63a2a742cef711f5210636388de80d301a44208e851d6a1984340867917222ea420c8add17723e247a24eb5811a022c0478bad1da22ee4426885712ce2f045de8bc911aa234c3e38ba11762230c25391e71d693a164208069178a3a145dc884d10ae19fc3458bad17223aec78ac1231e293d56180830709f93c563c88eb3159e37b46f5872f015602a404f808d01162c0c047815902be4c0c0678415240a4ad45ca823924ee476c1d185cf08da11bc8884e85978a01a478a8bad1c8b1a2c8848b9099bf0bfc1af484180d2210466f8bad1e2a01a44208cdf175a1bc43c6808d0116023c7228e4b172a1e745e08d99240a23e448f8af1179236847aa8cf69c8b01a44208cdf175a2ee43c7933f1781337e3c6874300ce391466f8bc526aa2ee43c98b95082e3a149a3d34704b94d5666f8ed11789337e3c6879f0f222e5466f8bb89c8b) (q (ReplayFast.packedGroup 6 0xea29c6c6c71f0d4736032801f23993dd603283cf0f0e3dd43c2538b9fbe22529afd35f241537be063812c89e30f6413587930e5e08e43a98a811512352c68189c31b0e3d5c3bc83bb077e4a0c154839b073e17ec0e682ff09e2067c4b28deea7130d0c1464e8f86b637345f484250f3a13d422b9291178e2e1c5a0872f04d649241d38c7304520aa44de89bb1bd6352c6818d490ea61de41dd88071012145c747895ca70f24049c2cec31ead3a7e3cd8e9ea70725dc4c0538180ca154c66587610eca2de42f3831500e914be304852f0b6d4dfe3db87849ab31ee46ac537d82520f4a9bdc023025d4de63fa8c18a6ef1e9c3c253758d7a237a9b9c85718313d1e3e58f46a6e3081c0af536f87d230229b6c45f24cd4dae30e8894a6d326c44d4536788e20d6427a52a78d4a1a7c0e592a6a6cb049c048536387aa42029b0c42d0a1d4d7e3898db2a6bb2bc467d535b896e0e0c1e15359823202429a6cef511bd4cee0868c0aa66f237c08a8e2ea65b378c60d530584fe390297dc679181d4b460c991e2a59707cc8a352c79e6a045498e52bb84fa0b1a958c28b0f094a565228af112054a2e77a8f8692d71b1c7c38ae7090a350469e8adf143a3cf45728f2d15d21fec3988ceb1cea1d4444a88970a72083c17b861d063a451c67689c7146e461c49b8d450b4e05dc06b85ff08d21c8c4b55281a63a49de08a8a989ca335e450e88fd11f21a7c19785f71ca1495e20983caa0371cc480d52538706485a923cc0b0706302291ec919183539f61eb8e7ca45b18ac90bd25b11bd481e6248c4317e231145cf8c2316be3c528fecc4304722fc28e5c3d707d62fba8cacc0d1816117c963518598922014621514d8d0e2f4289bcc0d18122f44605910787c2128490545a18b422f5a87cc065003646ea80ec72f20393d763978f5ca1931a1c5f050c398364b2c60b501d8ee61e4c3c78c00a01f18042ea86289fef04843384fc583d63eba7c5d1951dd13e0e3438be89eff09fc1e54207840a081c0d7804f02b929f6032801d003e006c53e4f798b22164c2ee85569eeb078c3084f738a6616427b1cc7918a631fc5fb846f100a0fac5604f4d809e0b2a7a3c04f05913d0e1a1808a9e63309c791c68717a53c6e3438bda811701940454f19a072237a334c7930cd13c56402923c9e030e3c7134eff8f2e4a5277dc2951be93bb63f9922c9db713bc92b404d871e013268ec3e11a393b4e3e8901c9d9b0f6c76d48858ffe3cc2441c88301362212759c62d21913a3e45a92d09c4f0a540864df591ea04326dcc8051fc12c7e0178b1e961700bc5854d5b8f3236e25e6c041248d013647a804c979300fc87c4bc587e649da5e0c0a324a52ee65989106976b1cc497d4bad87d64ac2527c3eb149d2ea63ce90c2974b1cdc7474b9d8f26485a5cac04123952e46207928a838f14648fe4117838e045a10ec2fb04392a8e19d918485d7088c1754a639232328a4b3c5910c0616524a4c065003a006c00f8a62815f019400e801b003e2a8a054ce2700ca006c00f801d1699023e6018283194902360328df4811700748a64069a1da31ca032c065176a01a43e08949178901a60348065176a022c5e28f471df63b345d4406980d22f14045c0651ab62ed2034cb9d174a01945da80691792247c5e08f47175202bc05486790d0e164c5d68b910ab215bc7df8bb9085a244c5ca8bcd0f2e09ac25689671f8901a65d2808f011a022c759920500ca2ed4034846f0fe23bb43b18ba904521b1c7698b9d15fa39b2769c0690fe23bb45d4868717223b4c77dc065176a3be620c8fbe974b01945da8949178a3d1c5d48ba51df210ac7664ef992922f140328fbf17693bb603288331769252633f8bad12923c8a773c40709ae0f2a4a4c661129201946658bb49dcb12dc8404eb380ca2ed47598bc51e8e2ea43438b911d6f10947df4eb38d163c52753c021049e3ec2745c46f1cdb0f5c7724e5f8d6e36ca725c0d3073d2ec63788ea4974313841e5465d8246102c1e744d1804203e2055cfb12632008497b406980d202ac0328bb51cbe2f14056c41f1f7d01a60348ba91da601a45d480ad267619847b140ad81562e94056865d15be35e4575894d09a22e546d0808d0116023c7258bad1cda2f349a284ad1762235c9038ba09cdb23445d08ccd1d4d392e0348f728cbb01a44208ba8815b02ac0348ba90d8e237c1ea8ba500ca2ed405680a915ca376432e8bc507f22e5412a82cb0f1a3aca32ecba509a22e541fb83df0cb902ae034808d0116023c90280ab07aa392c5d283ed1d15392e0348ba90d8e237c73683d5011e0234045920500d22ea47258b9d07b63a2e9968b909c97023c046808b240a0ec47258b9507e21972725c91b179a24945e083b115be35e47258bb9109a4d32736c0691da62ea2055ce5f178a023c046808b240a01a45d486c70d0e19e45c88bad265a02ac2158ae51a162e92055c66113e2279c72f8bc5011e0234045920500d202ac0548b911dda0dec996842d08562e545d2846f073a033c0ac80ff077e09ac7804e5f80d23c8a722c4650285359e06e83db0739333622f8aca8cbb19e4776406980ca2ed4034865c96971f0c4a84a11895a04dc71744d180ca2ed43e180ad01522d2a034c0691dcd027e3798dce80d3333404f806900ca2ed46b38249142203a47ba8e4500ca) (ReplayFast.packedGroup 6 0x532620383a6a98f1eac46988830afa161430a54c58afa19baa61c7bd296d530665e8caf1eb2329aa5fccb90d162fa2a5bc8d701320094010849f0a661e342ab8a8300e2062ca5b87c70f6a52f646788d311921abc7ca86e70e0a5244704948b11fa2bcc5788f2d1b4252ee3a788df29731b1c63454b791ae02645418021004a155c038818b28fa1abaa5ac7531da6306411c8bfea967421c45f54b1995a326c80d8cb8a95f107492454ad8ff62f12a55ccad1936329465c927d13823b4aa54d4a711f546be8d78caca94f325c42b8c94a94b32f465d8c07193e40dc5e28c20a947108c9ee44f1993a2e1c5e38ca7180a30dc60f837b09e1528665b8ca31956300464c8c3310ae09ac9c3549f997a1bc4641549d8de231e2a4dc6f118f5526665b86f118fd525e86993dea92b32dc6518f591955524e64b8f591929524665a8cbd190632bc64e87f30e9e523e4e08bb09f2b3e5464b87371929522ea458c84a8f351e4637548d990631cc33e8be8a91719e463a54898de23202a43ccab180232646598c1b0e622f12a42c36b0631520e6618c9aa403480465d548193821d3aa3fc68717bd51f63828cc0a8f70e9c1d6842101f551e633c8c7ea8ef32d465e8cb9195e448c64e547598d231d46368c6f224631c2a39cc8118f231fc7388c7c9e373c6c33c94718d022f6278dcf1b18c94a1667b88df0d8e314252fd28514bd51be65386bd191151b611c83eb055935de3c88f571aee22faa35c4b3096a33b2a34c26928cf216c3ba4a79803a29e27c5c7371f1551961b887b30591518e2ea8530a8c301d424693f8a577091c95d4f4f8f360fbc7a78cf8a8bf178c246545d97a61a0c614545b871624eaa2cc1270ced21e643c8df8a8af336407a86590bc60afc921945584a20ebaa29c12121f1131e0448a0d098d4b2e96584faa8a31eb43c250ad82de42b2a05c56f28155136386944ca89f33d46b0870d0e1643e2a26c70b0115512e3d59380a8932b3c56a8da11e7a41344a99156a88f44c43f99224a88b247460d537d85160f4c9be866d050d510e2328b032883280422643d1824610441e8543f88ca40ea07cc65b16f203e2a1ec27f07a150ee3dc93b2a8730d94160543789ca04941e953b390fe4ecaa1ac11f07a13e364378f8ca86715d4024542b825650129bed2a307a64df4a02942b00894a8e27292a2a86311bc27b54278aee13542699426a85f4404567542d900a237aa15c5750f154c6667a86051fb942ce859875d263129e600d801f14f10bbe1b582eea8531354046840709a643e41e75427803a5062a12c87d10f643e2a11c87110e643e2a10c9ad12b9507e386812b0f0219daa0ec4091fa9506e1ad8fe0a83315d42bb801b0091505e22b83a89577007c00d801d157550562d586150bba14c29f0c45f24164f8450a5413a1f204a41428ff9008950462048f7ea81f155432a4fb19f6203ec037825aa81b3684809437586220dd2a05c7b90f11502612783aaa80f0a2c27183caa80b21fc44090f8a80714cc675540184ae4bb43b353ff8ad619d23a0c20d064a0bdc3a053fd866a0dd2537c85f14dd4fee2088e00a7f303c41d453f785060f3a9fac6bd0d494fce45788a906311236247848d00e94fc6130826b0cba30b29b4cb850caa19642a78b3b81e601d23b8c46f006e13d41cd806d052e1d0613a9369047d00ce25687710e7200ca180c46f142e2b945798b3b09ee33dc72a830125b206743a053ef89ea37cc1cd53ed8832105c02853eba7d62f5c1f18bd2a7d70fec1f48c2489172f8c1fd8c5a806711bc1eb837b11f62bcc5788af913ce27c46d0894d07760ef472a8cf700da0e7424581a10ba200ca9f4c2831da14f9e229844f07120e2c23484671a194f967309146a7c709243b24f5990ae3d6474153e19b4235c29efc35b1b994f7612383a6a7b707f486993449b5f2b6c3978daea7b3248464153d7849e1d9a9eacaf315e22a6c50f843d0fc94f4e48b810ca7a32b3c45f53cf922a32129e6c91718a51206241848100e94f2e3d580a8a793167c68a4431874e10c41d653c78e6239ec3fd8f26a78b132c1e553c397ee0fe46295317860e4c5a035c30300d54f061ef838504c649ea9dfd3bf17f61e6464a53bf8f221e7c5fe53bd993a1e7c60252e78d66323a032c06525cd4bb603292eca5e7019497952ef80ca4bba00ac0650029490e0329242a37701948dd4dad80ca36b292ac06524a947d603291f49b6f01946db517580ca45d200ec0650039006e032801a803f019400f4fb780ca3eda15fc065057d20ee032883a90630194418449380ca124a69ac0651a69014603280508c230194308407580ca01d2413c065104d4eee183929aa77318bc3188cf09a0f1e641358d07117d4ede3c8823b1a920c1c1cd53b58f6221c49d9c56d0f114ec639787910e9d3ae620a8eb8a75f019436c86d500e94eb61d5824700894eae0d89248a7530fbc670539b81ea4e6a28ec8c50a39059e4ae816712d14c4e3989312a74f0c4c12e53a5882a43a29d1c3ed238946a6032801f235141f630786131d3529ee0328a7b0e1a1c2c00d4a7b80ca1c34385801d20fa29ea9d0c06504aa48cc3b285e525d94e7e65b84ad18b94e7645a83bea5e30194978539b80ca49241d5801527330c4c0dc849aa72f0c5c18a83aea72b484c9c9c71326394e46078938f883a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x432a9dcc47188630fc6258c490de2448aa5ec3d5080e0434a5e553989a60a1ca965373a6e6305aa9bccaf186e307c6418ca717d2215c7668ec5120554d661c83dd184154ce2038ae2a9b3233c0d3828704be53642769523050e54c6276809b0e2e19642be85450ce6031c04954d9a696233c0d3828704be127c29984d329b21ec4a9789251f2a1e3490094ab16ba1f2c97f8b3b16b154be382801f00364172a6cc925050e127ca9786590a6603243578ad10a5a025407794d8aa5f134ca96c6712a5719bc87c9529825215c4024534b919e24b4467934aaa13542454c428781320a1aa91c1a70136025c56895198d5e032432c54eb995e538642b8ca6a97b311c6218c4b259e3122a58c4210751069e46b81a694071edc50140278036009aa3acaf111f933561358d10998f331c61a83d718bd331e6638cd496a331d43428cba8d5b53aca8988fd15e6376445f94b0834f51d42c2857d1506097ca5e81df0d5a16245a886150d5a19bc46781df09d613b4a7088830efe140c1e780cb034e54625a8c01f00362d442ab54e1919e13ac27687b10f962c5ca7088a30c2952f646794751506097c24f85330f1a1abc0f384ed09d6548c20987c70f6a1f3497b94bd21f1549e0868c3caa4b327465787312921548e46781e709d613b4a3e808d29c343e428183cea9b3233c3c687b129c1032606494d8aa3b243c4955519819604bca6c8160a8eb0d041a2857d093e233c464878b28ea5464a8e84d30a661e34a9186e70f9a5412a91c57d0a661e343e6866f2a0a53dca7d95219f2a5244a4c8de32935424e64e8caf212632d2a8fce0911c1547646488cf2a16139aa8dc8c9119e3eb465e8c63206e544c674931caa331f1ca3a5517821a544661e94df8d0e2f52a3ac8c90afa0d041a2878b119e14cc3c694df28e953f66f18cb2a8eb127ca558d190dce1a14a3a54df919215f41a083450f16233c24f85330f1a52aca7e951109a6537c373951711fa2bcc6ec87cb29d9545e46789caa9bf233c2be85330f1a1f2c33794deaa27408c65e54fd919e544ca8a84e70a02233c2be8341068a1e2c7ca88c9093e14cc3c694ab29fa106c1d3822929e653baa7ecf95093e14cc3c68503074e08a4a7e94f329f554562be8d18aa27134ca88c8c92a1f233c49554ef8d0a31a2a6dc07100e6126a12fc8d704bd402662b846f18290bbe125831884bf0bbc143801d067a023412f875d044d0a1e0f381df29de1aba12fc8d3119e0cf41a0809704be0bbc01085330f1a2b4414394db044e08a480487cd0f8e2324a8386e71f2a127c47e8af315ea3cb479e8753193a529c64c8bfb29f6382444b84d32a1b0d6c62b550b89a624b2a83d3f109a653da804c25f012e0d0419e822700420bbc56894db0afa0a1c467853320114da63458beaa0131e3432c80970e2e127c46494ab04521b9c7ca8673201223f45798f2d0ea62e149b48123048a53ea804c49f193e1d4c345900917d6134c07a9506a9b7536c3575509a1a6422a143c3450afa0a1aa81ce092a063272a83c8c91f5a32ec61c8cbd184211947de425f91ae097aa82cf9529ee53ec47e8af31e5a1d3c7049503995e1fcc65a55018cfa2f9aa7fd3eb117d53f664f8cb119761cc4a7954fb97f6325464b8c2d24fa53e67618ed4a9ef301c65e8ca9196232dc61c902304d62a046a58d10a9eb2fdc0a68c52a96f301c0a68c6284bf0bbc12f875d296e53be4698ad0a9db0434a598c4aa9d323f447d9499109a526aa50d4a111fa2bcc6ec94b318063bec62554a1980e32ec61083f3180e32a465d8d071871097e177857d004a14cc2ab8a8329ce01c4a5b80730042062c35788d329d2097a9f8cc07197a327c6548c4f1962318c65b835b108a117c6dc425f8dce00741a282290042127c3c688c9050e3e54a7784e729da1f343e3825f083e140438b94a1075203ec9f887531502347c6bc8ae7224e32f463a938d196153b600e8287045200843c694f51f2a52aca7994eca9eb1b9c3c68673025a53d4a3a8685295553d67ca86e704521e343e5825f295653cc9f8cc9717f6327c64a93f11eb153ce3738753150235e4a78c8fd139553be1a28287093e134ca7754aba95632eaa77cf9511921b9c114878d12561f1c80487531886325c64e8c9f18ae32643fa9280a01323245408d1f1af22b9c47e8fad201232f2a76cc6918f2327c33d94aaa9d72a0468f8d7915aa23f445f8cbaa9d300840c5890f0d5d52dea5b94e783ce077c35754b7803a023419e822685df14cc46b94b7119e16242be85530a9e234c04c809b09da13ac24f82eea9b7536432c4b3b809a31345f88c43295a311a177c09b013200843c688c90cb25364a6d94dd16761c1417794e729bd2cee32c94dd119219bc1778b3b29cf1f1ca72d4d729c704346278c43188a378c6244b3ba9c61f3a177c02104f6103c1e782ef048a2cec09754e38f1a53863e594df91924804a55810d0cfe30faa6ed4cb01ee092c03a54db9d3641f430686aea9b306a40c554d7821a3132177c22705de0b02a61c10d189537a61be8de8a96f52dc3ae94c30c12182c3468d18a9ab05740af81af01f9534e39b8774a9a3311462c8c17161e2f82a67cc4918ba306c2cc8be4a99b31b439b8c6aa98f32e465a8caf180a30dc65388450e6e356aa61d4b70eba1a34a5b88cf298651f4a6354cb891a) (ReplayFast.packedGroup 6 0x493414283d51676312ca5594dd02192cee7ca853316762e1445f8acf159a37ac6bc875311f208a49b9822701ee0b7c03a5579aa3655e4a5255898a66155c5a88b5d0dce1c143848673025246ec022924d2b12562e5f3868718e156261ea80711f2a2cec45f8b85159e2b346f58d790ea623e411493732a16101ca6d5587959e2b346f58d792b02406c47e5585896e30d2abecc4d096e30da80dd57f096e406aa87cc9f196232f4a898ce91f0d53cea8788cf2afa178c71c857d0f9619bc3d892011f2a53ccabd557daa1e233c0d385330f1a5454abe87b10f9653147ca92012ade2cec5ac9583a5fe2d72ac0cc4d194e32bc61b885719f5406e80d8c42aaff55fc616501ba036311aabfcc3120da3ffaabed515298a48043d887cb0a9e19647ca95792af72d640868b3b189555e66c59577a9ba03bc02255759886129c62b5573989a129c63054ab9896317c25394aaaae3311c2538c5aaadf312c61a84b7295555b611c8c1e8a07313465c8c05186e31841f384a10a0555ae3428c6caad3128462b5567868a238c7c38fa8aacb31346308c1f161e2fa20d3c8d7034d558eab1884d108e3282ab1cca310ae32aaab0c41f07510cf619e83370631557e61683dd182945768ae8c78aabb30c43fa8c32aab7211453455599d1a30faaabd195183d55566258f171839077e1f38d06834f069c35481deaaa731d4a9dc68717d55466a9d951911bd5546639862b190554ee78b953798363cac60c550b875a0e9c20580faa95306dc0dc83ac83bf077c2a994a8a8ef0264a3b550788120eaaa5ecc3f02122f52a54c1df0eba1a34a8a46e5836e1b92a48c6890cf62f6aa3ec3831dfd4b8e20583aa83bf234c0ef52398de24d32494c4591251330e232845f1819140e6268c37194e32e491c8c04868b310c6d98c5683bf069c35488cf034e0d1436b86530bc61ac424f85330f1a077c3e387cd0f6a140c496841f169b12341d44503821a311c6218c4d0ff652a20efd47d034e178c2be8345119e19bc36b93af0ca6127c299878d240215142818cc32a761ee40868b4d091a524427692e303c6077c27f80cd0f16092c0235491a97a0ea25a6c4eb09ce02640f181df110e3a6c0668b4c8a070d1446781a70bc615f4337878d0a661b5c9008653093e1ec43e58f9529562cec4958b59091a140c1d4547d868a15140d383450afa233c33793af0dae1624a3e87c70f9a1ed4a8584e7066e0cf404b849f0a02141c2818319260252441258aef01255246a718c83197a1bc4a9b547d812e51f4a4884e6a9e71234a578b5ca923140c283930116b951f6269892aa8ef026c2764929989a30dc6308ca7196a429c6024707aa0655421a2c8c9034e178c2c48e390afa1ac424f85330f1a233c49481e7068a007ca3e87050f8e1ed4a92950329510d1637386b1093e1e341a287c70f9a1ed4a838f952aaa32d48498707194d0d16373849f0f1a0d1464e8caf197a32e4a3b87310f621f2c6538c051eb21ab414c94f2868b0d041a286e70d62127c3c6878b0dca06dc0d994a929561ab470483d50f96058449584d320dd24a629981a7150615f42c28e39119e1ac43c6866f2aae24a43e387b51f2a5554a4849298cde233c3589553004a127c3c695592a06237ca548ae515be1ee47968d792a2623ec42186150f16007c14684d5125155663c687b10f96228c0128615003e078c24f94ab295240dcaac84d529f61fec636867b18f9556681b849f09ce4bdc1ea88bf159e2b346d08d7911c623ec7d487fb294d555e0d3857d0a66233c358878d068a0d043c58f952a2a1f1c3e69555193a32bc65e8cb5212630145408eed1a9631842699530aaab540c24f94a99f2a52a2aa9cc73190619ec65c54a991be2b9456f8f2d1af2544c3a794a8aaa337ac6d088df2125069e46981a6aa9f4bc41d6554d87c622faa7ecc9b197632e4a7e8ca4aa9730b41f48bde834f235c0d3425f9d8649f20d3c1a70aa6097aaa4c659018e19caa1fcc4b195a32e4659943f1839550665d9535117d54e63ea844a84bf069c3e0825eaa6332bc61b8ca71daa3012a73c8e30d8e31b481d8c6ea8870df4a2154a1989e550465e425f919e097c0d3849f2a2a1b9ca7395310f1a1f14a5055318dce1e343d694c329662b340868d7911fa313aa50d4a1021a3e6c60554e7aa62069c3ae85010a060e9a97ccc4525f22fc212fc1a70f82097a6cdc4131b35097ea9894e704be5454a9c8cc0a31b463461055298ce254a43375547989632b46598c1d06fa1fd4a215545988a213462445d7a996101c2eb83ab01921abaaa1ccbb009a3072aa0ccb1196e50fc6104d6b985235ac5fb5531919254c2a9ed089117d54c646781a72a1e1eec496552381d60332a8ccc470fea3122a74ccb10fea32daa73c09915a2539aa6cc37d08b211329a5c10d189d35966b28b189fe7316c93e8c58834f235c0d3428790ae240a0d3c8c9034e0a1c12f88cf269653647f984ed2a460a1ca988ff3aa320a1ca9c849f0a6654f420986590f6a15143e694e91fe554fe8fe8c0aaa7b1e34661920116ba54ec3dc92ff021954e6269952eaa33134c143849f0a661e34a9c952d1986104ca8c865915a214b404a87cd29d3031c97b4cc39f2a52ac90094e915e63cb48498e090e9e330aa9cc2872a721ed429992012a7654642998ad10a5a02543dc94bd15de)) (q (ReplayFast.packedGroup 6 0x1b9c17785330f1a151c2a287b10f9634ac8338f4529561ab4ab8962707aa2bcc5788f2d1bb236844be934f2c49419e3c68533119e234c2a387b10f9634ac2a285430b1214ac01281a7091a3304339927f20ce46ec5a8506799c654cc0d79066a37734ac37391bb294a561c0a4820124b155a6ab48c42a4ff1b9c3c6927f0f621f2c6958407083a46eaab8d57111f1594e607823917e9594661a84ad18bd593e62b8e2f18595936363934c99a7334cb25c3e307ce2fcab24cc5b1c5e30c2b23c67918dd591613c8346ac872ff442b8bfeac83558c47c563f986212b462d50179d4a211c80b563d8c1e184c3c5563baac63bd2b1cc37b1dfd3c9e3fa8f27207555b6ab68c04ac6f0dec7994891912225a2b1ad39f186558ce62c84ad185d57feaff8c6eac632a6c3f2562f88de40ea7bdccab18b63dec5ff42ef91ae0bbaa7dcc2d18ae12b4a7d562d88fe52bab15cc570ff6316ab14c6c718d9588665c8c05194e318442b9620ac4f326c5fd8c57294e5882b12ccad18b605345ff562398d619ec63d562187f23d82177c8c905dd38e6aba94fa967719e463d42ef96761ed459d87c70d1a233c59d87cd29ca587471c854f16761f3434688cf083e123457782ef0ca64ebc1d7824b2c3f024c04a809112910bbeb0e8e390a9e123459d841f034e196497f80f700ea0e9c18683110a260bbc101561d919e24b2b07cca7193a32d46028c61186e579e42688f6abaf378c621557fac1e32f2a8dc04d182940b614583ca9e8b234ca8d4bad980e30845d68c629c731a344678b3b0f8e1f343da94e516761a343da87cd0f8e155c71c88cf034e1e342998a830b7a01cc49685d711a6540c7ca95ef2ac63d14a8f88df2bba52e40d184670e9e2a046bc8cfb205a23ec58a8b9b16b61bcc8585513985a12dca7d4f4595ca2b7c7968ec11af255fc67d92f89507327c65e8ca9196e31d43978f448baf107c54185331b6a4784aeb82611d2e175caf383a70dce115c4699525292a547c5728adf1e5a35e48939512ac373b1496656199e1e3caab0bcec507855856af78cbcac2712341d3561198b630c465090a717fd583e6278ca9196e301c631923b18711a3659d875d0d19481e9038c0aac1b32545fe8c5915b6305a747c4a107be27c450b8e8eac173e9c2f8c5f11b65582662c84a1185d581e61e96058cf230fab01cbf518a2303c5d6c80517595806afe8c6aab7b56f4641492992523182affc6c7196957f63638ca6a4ef49dc6d955fb9b66045479a55f9909a3cd2af8c8bf07f257c27d3c26b1f4d57de4718cc31816395461d55c19986570460555f5823e43e2af9c8e311be3ea43fa8c491b663172af8d19f17ed2cee4648b3aab232a648b288f896772cec3de9590abdf54c47619580abdb042490a55eb9daa3b0c67d4d07988e2ffc6838c30abd3311c6578c5b17fe422c5f155e7a1d202aaaf2c68518d555c647e957110ae576aaf1c7f5112d55be816956f188d5786624804d1835577e623804d1831032e0658044a6f34de460d5179a2f2313aaeecc4d0d8e30f2aedcc45094e3162aebc1e52bad57662568c3aa913522465d55d783ba1aba8bdd17b18e95756ad388f8aadf3a946245559aade3cd4aac55d3895a4b6a683c38307ce341a00cc045008e0062ae8c6f1187d573e61083ef18c545968b28c5cab9b10241d355cb87061142ae4c44b2b6b07240bd549197b22fd486f8c509fdf56d4a488fef18c9571e62c8f7b17f95716228844d064e0b6aae1cc3f2b7a3c5aae0c46f187512d62268451094212cc25a82d7163a2d8c67755bf987e30a462984a11ad556f63638c64ab77508411e55b998ba128461955b1ab62309aa86d50d17f556de1c18c349677232459d4d299a5222faadacc812a0231c2ad9c0c7008956c62508c50ab5f10cc57155ad985a30c461a9123186556ae1ee83f517a556a66218cfb1859569e53e884d18663fec6244a7d988a3fec6174a5f848a0b024a4c01b14fa252400e8a5f14f156966168c1507ba0e72ad1c245044d56860ac815d084e0812acfcc491e2e306aacec8051605566e6748b02ab332204acbc2810f152cee59d9590ab2b09441d346ad8d5a52aaac9cc2d1bc630ca80dcde318b927064e0901aab23233c493558f8c1a2b4259dc8d3167544a68278fcb2252113aac6cc3b095a308a177c0f701de123403a82ef012134ae0868c4b18862fc4a9f8c0b188a0fcc695558988ca1142abdc673018e4172683c4b71a0d55e68448f60aadf318c7468c529a5722fc69591daa48f03241d64f9b9f36491aa79cc7d2ae237f2142c3cd0796011414290f8a9db12dc61354e184722fba59dc8c916751ab635688bf2ae255d45678acd1bd635e476994e111f152966258c9b195a32e461a87fb1ff627047ff4b3b919e53cc37381a70a661e3435485890afa1ec43e58f95167646eca52956f2b0e53b445f92ff19820f542ab897d0ce601c492c81492af249fc22b957b188630b4a5c94a71c8d55eeabd8a811a3e35e46a58ae711fa4be473d84b7186155eeabf8ed307ce2ffaabcd00329b62bcc1d38f2d04521d4ca775259917e0f540b083a90a1a4962a52ccbb294a4bfc4e551bba3764da465d51bbaade561c83788be96773e543548b3b19c64804abd92ff19812cee7ca86a90dce14ccac4854f0cb255e45ae87050e1219cc09491bb008a) (ReplayFast.packedGroup 6 0x36845ca8c3717d243fca4f4b958e323e1a260c5f90cc613041938d332292147c2af85a7146e28ba260c5f9008207440448969141a28c426086670abe277c28f84430fd511f637383fd1d062e9414c86632626320c8329530886f37ac6d0934e801f215c1c7868f117e35dc7b08acf15aa2b3456c826b1bd636c45488d79129a383c5d2843711b6248c007805500a6028c02b80a517362e8c8b884fd1e6a08a422b847d074e281c205868b25a9003e93e81d10bf22a6c132826b04d200fc42b8b9512d244f44e38a311e6a199c0078a44886f22fc5668d7924fa2b545488ba5159e37ac7078da110ae35dc132826b04d23d841c7843709de55d489ec1d10bf22a6c1358269007e02244b48a0d146213043339521148910de34794b503a217e454d8da1007e2e544b489c71462199c5228437001f003c03082d92279199e2fc86670a4314842af557597362f1c203934eaa430e2c2218bc90a3e34caa5acba31e6a235c5cf4437886a10dc73d9572801f28dc4e3800e9e0359ec5fd88570c863e543c694ef1e020fe41fe8c5717be4b0ea578cd9250712342f280fa9e0322fc7b08ad515224b0ca4e46439192190a683c6d71152265e3468654801f265c00785a70fc61fac3ff92348e0f48d43f54643acf61e3438384ef0c862e1c5e38ca7193a32bc60294eb183e0fcc45f8f611aee2b54566826904d62a446bc8f011749190e38384ef2cf63e543c686431a0e325c6508c1925062ffaa56ca2b0a794a0e11c83f3117e2b545488db125062b3c6d08bc5101e204459a8bbb09de222c826896112ba27744aa836105621a2c01552c39ec2534c3b94d079f2a4b0c68383b10c7e3e543478857295a1feca5a8a8d15e23ff45d288f90cc62fdc5e28c10a96b37ac6d08a9b296a4c4c7078f871cf634f42e683030346071c5118a2b146a018c03d92969ffb215c5468af11ffa2e92a69c5591fe952b642b8bb316e62fec60a83f3117e3d8456a8acd152235e45d294691e0349f42fc81d11e023882321d56b1f2a190c961cbfd182e52b464a46439a0e235c3218f4b951a2b3c5788e83117e49f413083d51e95190e42b8f951bd6368454d94ef0ff652d49898f871cf61f94b29953f087a190c8714d0791ae341a732c23926251c1eb3d8f950f1a1a3c383953d159e2b546f58a9b152239945e38ca7193a32bcab98c61180a5884a758c1f1d062e94ab68435095e22145e285f9172a1d4c3fe89c7146e145c91a85a71a6539963c6967b2a7a2b3c6f68da11bd642247ca94d31cca325c62d8c1917fe4b0ca5a846f04721ac429989a5074539963c6967b2a7a2b346bc8ad515222b3c6d08e6510ae2e94abc85590dce19bc46b9558a9a71e34b3d953d159a35e45678ded1b4237ac84494d31cca215ca908f351986315c5f98e1b18195486b3d878d2a7a2b3c6d090891bd637b4a69870711ae55d4a9f9312a9a73e5464b8c5b18322ffc63692c3296a11bc11c864f0745399660b8c591cca32528f7c85715ca2b7c7608d7923de534a9eacaf127aa5482b3ec567009159ee46487bd124d59e63428c6eacef50a41e6540180e65002b3ac3f907f62f3ab39c68518a159c66228857188d59be6248cfb186559b62428af4acd71b443678958a837117ca0d51f584aa47d43b352ed823601123adc75b10464bb2b34c7390ee5599e2f785f9156e3b045d25665981e0f74613566388ca0df4225566187e60ff45e847598eb203ea683d4b315aa2b345488d7925f2341c60c8c1718123b545f64d079a0e3c045fe4d079a0e215c67d8f0117dd597e5fe8c171e023112b2ec8fd11f258d44269632acb7558c47d565995361f8ab28d6511975595e43b8369068d595626f84dd0039100620088faac4f159c29855878ab23ba2a92d3af0ca954866d0903aaa2b1074a3051a9803646a2a62c47511c538e64b289d506c125ce115837f04ca25ca383d0892a7a2b346ec8d791fe623ec9b9870724fa2edc5bb8b310602329a383cbbb16f62cd41808cae8d5b32945d28cac8d1b03ec3da86ac8baf396c6c640fb919203ea0c5ce39193d03ee467818b01f61a3435694c50f8e14cc3c688d30d623e54a87870715e2175cb20550b98be11bc60e468d91ae151c3465505a486542aa7bd04f22f152ee5fb8c7b18fa30a413594d2a9572fd41358c26a587306472a8c5aa57b279c745527f8ff6315a7a2c049008a19d2541cca9180e32c46318c39189e33546928fa6940730046518c3304d652524e0cc01196a32646248c1b17ca08e41f8859c85df109478d41a7885a056a0c5c6a901f7069c299878d05de008c012852d0d5a234c46480fb0d5e235c46787c70a8a151c3e687b5298a220c54194e50bae062c04b8a028baf5484a4e418b83160324961806f257903ee46788d71e8a1b9c17788d30d5a14ac0128023034e14cc3c6927f0136025c2a287170a8e1f343da86731506270409194e5125a104c2eb806f01f62b8a4e0d5052bde2704b2054a5883e0e9a93fc6e724b2151493f87cd14071e3429985472a4a009450187b5051e4784a71527f8e0a1c2400f52598c26221a8ddcf8318e5419e3638c26940714ac01285330f1a280c83387c129ed419e299878d2c822bcc5788f2d1d823684a9885472a063e54a5d4f458f8e1ab617786ad0a8a5452695c371081e144a356c8c9119e249c46988cf11ae))) (q (q (ReplayFast.packedGroup 6 0x31a463a96f30ff64b1aa76d4ed18795bde9b98c20adeb529c64f56f398da215c63a4015802a5652b78c3d918395bbe760877aaddb12842cc56b381be5aca26dc4d909b646a2916c6c7245951061c1845f263a1284a2056eba2a232026dcc35310a236e2b74c53d0c3e227ab73c2570ecd5b966248bf11d5630eab71c60d0b715b866518c5d18663e9c60056df9942316c6188fa717fd5b760fd8be2adb731ec4228c7eadb331a46358845176906ae0d58074a2c713d427b831d037e458a6a8cd5102f534ce2e68d32adaf30543978c16adab0944ae656d39f525842ae1d5c3182147d620d91f4a0571cdc81556d183b2078c0af4345868a237c4719185100a117c62e56b1ad620d72b67d4530ce15b363428c3c969b106c5a656cb99463254b00942cad930dac28956c5ad8a3292b63d5b1090f30f4a559081184d0b8e24382e2ad8b3e9c61a5629ac5232bab61d5672bba52e4b1487fb263a4e3462856c197f6315c7d38c2cad7f330c47056bd9a9e44dab2bc4d92cad5aee64195bd18a65ae66d98c3ead6f0474022400f919e003ab5aca911e7a21447ab831f112d5ace06c8b0a801f232400756b194762772748ce9124f95abe3978d4916161d3ab56c62b21753fa63428fe8ad57302c1fa8bd4ad531a2c5f256a78676089414950bba14642eab52d0ff0cba43a4382870901194e5e9cb93aead4719fc63d40fba5fe03d466c80fb275d003e0078926a8bf336497f945f295d50e613c9438ad430ddc16055f987ba39a20d8ccb518c257e462641af835e06c41d4569f97aa2f5c6d98be8ad3731bc6f18c72a7e731fc6f18c8296a302e4071400f8f96003c5a888d7189e4fcc65d810d2d365a7697f9368ad37003c08693af19761a2c5f58cd901ea107407dd39701f55a662ac8e0496a3003c5a853f3919224aa171c2e304964fcab4bc37b0e5e08e41ec8ed50c8e2a32b4ac37d13c15a4e4f783ba8c8f37ac6f6864714895a4620d825105810066207921116ea0062b47c45907de13d2b46cc3f06fa3042b45c7530b9e20520cec19d1d795a266058a9918195a1e11995c4a50759ec941400f8f96003ab42c88519d2474ab40c6cb101e237ab3dc81108ce2382b10d1d312b10b9612282e50631566e6228db318b1003e454800e8d5b070c396464d94965882007c8c9001d1306326839e801f1a34007967b193632943c6868f1972234c260959b195a1e34a4486550d623e1c6d08ffc89833294656885717862cf426088f91d861ab2acdcc712cf6326c65c8cad0ff6300c652878d2d02317c46b8c4b2d0a3074acd8562ad0b2cf45c18bc3194a32b4b418c35080e10dc8f6ca8d15e23a0c8f6927cad071fec3978ed5151a37ac6d080351da611e47c385390da22b0ab40d67b193632e465687fb194a215c96388d7189559fe430855d0ee5592e1309625880e0f2aabccb9d102255e2b11c4df09ba46a2b10cced0c4207cc39655f1901e11e4abccce9108155d65ce8ce9227954c607b8658aa431a2c5f054b580560ac299cc68b17ad4cbe3458b8ea5ab1a2c5ea52c38146029427d51cd8036473294fc5ed0ee54a0e71e90b094932924310516f974e19ec5d5400f91a6003a8a4d16f11f60c8419582a8a27b204423888e0a1af19bc142c4070ad6159ca148b7505094196277892a9e971a145d34f018de61bd46768d130d9a11cc4714ed784d2218c7ab4d338ba21d3a683cad9129a2b3c6d084732672238a5cacda11bd6203c94f93b0940b010401f87788c8711dc997400facf63e54321800f192e55ac5028bff0f1a589445f83d507fa2f8c66c9283249128165678deb0c923364331c68b17c519263c685331dae03ea24ec30d093911e629d880f0e9d003e321967b0f1a003c5fe8c950cc6192423c88c9194d19263c68acf15e2053445f88fd18b20f541f383fd093e30bc5f090e92586588a23ccb3116ee2edc1c78deb1b424c4c7698f871cf608dc29985cd034611e45798dd9117e19241fe8c6b19b22f8223cc943140a256447c88fd10ba29bc85884b108f1198e64a878d0d1e2e545678663194e341caf24b958dce22fc1f383fd185e2f8487f949a8cc72cc45bb8bb71bd6368454d93131da63e1c73d83030b9a068c0318959147a11f469e86f514dd11f62fa9296801f190cb3d8f950f1a1a3c42b8f01001e2c345c9847d11f23d847ac8af304c23b046ec8ba5098230144918bf32c960fec5f78bcf0cba2e52260c8f915e22a6c6d08af31e5a4a2c9898ed31cf634f42e68303034617cc86b929688fb2e4c5a986e708fa248c5f984c12c960fec5f78bcf0cc643fc5cad5f10dae4bfa331cad515223a0c130865d0de22fda260c857117e35dc5678ad5159a2a446bc8ba524fa398c2fc84af03a202244b489b7146209cc3338217148911f63738b93161a301423e88bf07aa10dc5468ba50ab2198c3378bf688fb2b3c56a8acd1bd636845488d7926263b4c7c38e7b174a3a4c93e83030b9a068c8ec400f90ae3e5400783f907ce0ff423e8923184a2f5c26088f91eb22bcc13082991e5a19743a98c530a6619ec66c8c5089831b9c87f86f118a511f61f383d51f2a130423e8b9b178e10dc7a544c187fa215c47c8f5915e60a6479693130ea62fa42998cd912f911f61f383f910ae3e543478b95151a2bc45d2927d08fa2a0468f8d3709812e561f386e707fa) (ReplayFast.packedGroup 6 0x254478d56ff95ca2b7c6bc96ff22f632c439b8a1eae6731946288c75181e2f642538b6921a637f2b98c40d1f7d5cbe7df84191e355c46b888b4b2e5b56c46138c5117b20f846328c51184e2f6490597239bb639fab8ec38307ae5c8a73fc38307c239fab8ac3d707b62f5ab69caeb129a441a5d6cc512b625c7461342ef919e0bbcb8b972b175a582e7b29714975b5cacb058c4d18e632f463095732da62eb4b7c8c1eada71034211960eac175cacaeb908b175a105c21696d32c2a378caa9508b87aa103421184252c16422a8a8d15115e55cae20f842929c95a6e1be922c99875a6c63442ef924a5c5c1778cc31ecb0f546538ca92c02576cacd8d511b4243fc2128f9b230230ba661c2ef2e2e24946618c4d18e6327465e8c612ae63d9460f94d72df316642168be89ecb1cbc626840d084630dc60287931f4e09ac4f98a911eca1de2661c2ef2e2e2494b9596f919864d2c343842d17d5330e36395f715d6253457289f107aa19c407f8cc3181a302c9099215166d5cae1ea840d08461094b93960b189e310c61d8c2317e223dc4699670ac171b1cb958c631872582c603572b8d8e5ca46d98ae515d627c44a6921317a63e9c5e757298d0e2f5ab93d08b18790bbeb8b892505de5c52b92ca1f06010bbe1778c4d18e6327465e8c83293e3184397862b15322bcc5788a1f21460e0c60f840d186d0bbe17796f90d8e5c94086914eae4b10b478d5723860227c473e419183220c02b90c3d723015c56b009714ae3f18ac54c90a315e15be646996f8ae331e4c989514fac0a453ab8bc01511855af66088c1f2e2e3032661c3d50d1e5af46618c4d187657dc2378ae513ce1a1c5ea90ff085a3e6c8fe839a99875af41ea810d085a105cb0a872f198632f46318c3922f23c0ab5ecc3d2a4e10b4b8f514fae3230f26a8cc45194e32a462c95db17c2566c389920a9987413c6618be918c2166460f4cc3a09e3e6cafb8cc315ca2b7c57589e7143e35e44fd894d0c6249f494988fb0896113489b96bd10c646848a78d50ae3f31cc63a8bd918a2303cafb871316d1422e6398c752b622fd45ec8c51090e376c845571d87c2482ab8dc67918515c666398c7518ca3144b8bc6f124ed5c566228ca71952526c93b8c58ad2f1e4cb4b401591920052b89cc3f18ca314c2cc8bdaae1f37ccb06570d98f230446298bf7288e31f2b85cc150fe63062b81cc1517da3f4460654cfa99e31bab7dc12925ed5b4e6379635299d585662b8c43182a327c6348bdf094e1662b01d0d316d151e6ab19478ab53314ca8dc67918a1544e6218bf11846579c61d4015919e00543e0800e802b00546548c45001e544c60b87cd0099544e00787cd002a329c64a970119462014654800f2a2631143c68bfd11a63284ab1883928361a3462c8cd90caa196c20f80510d621b54077843727162bc430b8bb119f6163463d8c2f0ace537482e5513919e00546229513001e1f340865513ae0200546548c451946003c4698ca12ac6329c3fa8c6b0f1a21045728adf0f823cb46bc8c95262633ec5d887cd045230bca898c7a96772cec6354d6ba97634946b55001a0025c2a00ac00f0f82233c00780152e021f34a72522f93ae0d72494c92918993d8e034970d0f9a1e34a8d95a9100a3d8caee8bf11876302c9178ae51a153d8e3e6867918220df47b155a998923004aff8c1b18ba08e41f5859caa3731bcb018c3c975b5494a6b95d72a362eb464f5525abc232daa8dcde32a354e361a0829295df32d44268cbc8eb332644268c9e8d5731346398cbd17d2318460f95730b31062e63a8c850cfa2faa00ac00f0f82233c007818b08464e34b8088d310721a3432a86d5275e0054496418b919e4e3400797010eb21e3446988390d1a195432d80ef0316107cb0a86d5031612349d78f950d560e9c114824b2c3e14c42ac856715de435c3b98a8d152237ac57a8dc727e356a464f418ba7e2062cab1960f1bc651e286bd563108a32c2577d49914051d669c6800f081a2bbc3ac94012a492bbe007938d2e02233c20688d310721a3470c8cd90caa196c57786d5125a537497b96d321ae04bab69c09709aa59be14791e0804f0074013538d801e1f049c654f9ada6311aa3cccab180230cca7c966ea71b003c3e6938d193a1cbcb808cb528f2233c65e884d189a003c3c68c0511a619c4a81866f01fe156480e8a8d152a37ac4fa87510452544cb818c36aa271034b7d538da8f2233c00797012bae4e3464c8c9f109a1f34b8088cf193e1e3446986712a06544c33792c702560a1462b5683ab662b8a9c6c00f0f9a5c04a3c88d30cde15643c6970f2d06378c63a8cb11cf23c3c9c65683995632dc59c8b7f177e31bc600968318655c3eb8088d3001e19bc338878d2e1e04ac14293f0a7174e2c46f570b97ea506c62855d7abae313aa3cc0692c0e003c3e69701001e5c2ca4588d32a061e3448d94792e2619e45fb8c7d18a65b6ca0d571398da2fd4628884528355c466378bf5184e48ec628570bae025c2aaebd5d718915c3e206970ea05f326464b94b918f240bc5d8570f9bc65bf4655570bae165c36634867918f15c2e9f986792d355c266ed8fa6ae0f3b141e057058442011ab81c26b26b55c063e3800eadff53cc42b9558adfb10dc5468af11d0649f4130849f23c15bee87f80aaadf331cc6288c3d18da)) (q (ReplayFast.packedGroup 6 0x230abbdc1251b695de66538c61193a32f460288f7186d5dde07381190199330e6618c6aaeeb20b47ed577380e201bc41f577180de095c69a54e998c632f465b8cb11872301ca7490d70f2e33547828eaaa5e71094978d2f125e60ea412b80f100e95dbe3b3868d0ec55db623790deaed73be461b57259df230e2b34c55b2cd1279620b89e48ccb1eec332403386f60f5c0199724aed30dec50f5767911624b2bb2c46f09fa285450c8da11e7a342c38d889aaec7225c7af84fc9fbf202c30f86cb112a3f7c6855225a44a158abb0c353112d5d6e5729284aeb31f344a857538cf231f2b92c37b095a0f5cb92406b91ae01aaba8c1151cf53a863788ea0a7e74fcc63c5593ab2630da661ccc318e956f680d8c5680d701ac660509d87064272a1ec7c527414bee12a974316770b2c1638335052501ae0358b3b287945b675b8f1a96772cec97d89211236249403482ef12421b9c8b68679124231d40568cc2a2db321463f95bd109a4d343fa916ca87b2cecb03806b287a5d2ab5dc42313c94bee97d8c10a87b0bbc37389192d76247ca1e86792eb2320ab5dcc0f123e5aeaba5c8cf2e23232449656ff97e6335461256bda20e2f6ab5dcc21183e1b1cb5e543d925a31cc8458a6c9f5f1e3c7e88f051d9101ae0358cc0890f1054a1e4033806649ea035d74b090e2cec03596069ec72494624406b80d60e3c0868faf1e3501ae48d891312325bfcb03873b0e721cdc39788b5071e1a3c78d8679164a2dac62996bb08b22b9456f8aeb1ec6279c4f889fb129a30a47368e7d164612841eb806b03f25d44ba956ff8e5e30f46348f1b2eb62464b7f4487890e2ceaae1caf115314f664898ca6890f5d2c373838f090e249448d9711190a31fc42688f915e23684ae193d8ae2319e448d89250dce30f46378c75109a23e45788da1124231cc232947991a6539a8a7c1151ff53d8e20c8ef91ec5121e24396069ecb244c6264487ae965c44243838f229e04347b28faf809e1f3483d871703ca076c7d74f65871e413ca3c884d1ec95d7e4898c829ec73d8c461514fae96453cb888487122643b2baec3ed17a5121e373838f18a231bcbae8c75094e5644b998af315f2253424390c70832385c5fa575da29e5d6e4898c72a15f0f5c736839d046642bab8fc84518d95c468a79711123e3132b88d74b2e22453c3738919123e3184641971f19795c468a7891f18e5453e8a788db2c3917862f08628adff3be4b88514f91b65bfcaee8919229d5bfe46996feaeb3236cade8c8524ee314ab7fc38f1232043478d842d11b60df4b7f96c3071e2794086575786d6094c7a657558aa201d23b6c89f0eda226aba8c9ad2ea224eaba9c98d1392477cae2575181b20e741d083eb047d5d2e1778cc0ae7b202411d8d4895871e4c561495b90be256a9eac7f527a94ba653092e8ab43013cad054138256504a859c52d21653f4e3f98fd2adf70084b7d552f8e1254ba9bec4e326f94e46247939099ab1e5c66a573b91024ac2a2bc42128ad4fd631693f4a1af222c86b433389120cca561d2d71585455e8899156896b0e0c25a555991ea5562019c03f006542ce29590b2ae6b1e7c9aa52d9814a4b627ecd2d71fb136e63c78db8ad6b1e3cb5a4e39814a38e2939c02f24e5252600f8948a6fb22049be54698f223a4a77dc38f1df53b5e3c98ed6a63315ac98c4edb8e6e51a2722c37d1c8939f61bd8e7c8db310d476d43298db20ca2b52c40b2d495a461b59690a1af1dac86b49738e7625caac4c37d2b1145d61459174a9ef10d4a7b571d89de5cea982c4d3260911f62e0847c998f0e3c6635717880e38a294bc5c1252d09b6689895919da09b449a571386fa1b1c92d8f169e9b109c7a656ad8146029427e426d90a209b43ba560b909e33b2ac0c6f1200d533e1af84f8a4d302d4ae24fc5a4b657da177c8c905dd367e6cf8e529ecb0df47b28c530de25ab2541cca915061e5c603448793e23e6c6288c0f184e121c73e8b2301fe3f128a8c533009615649344f65894e3cd48a88f64a8f331748e5c4a7299d413e33c8c84890f314460791cb090d3fce65b947919453d96b898c1090d726240bd42efae6a5c5c1ea82ef0826107c214891b2cbe19c4337892501fe156499d9525269604344268c2317e209ac3cb886a85df5874b8b8f65081a0bbc00a891911a63fcc6268c61197a5604762973c9fe75cd4b8b88d3123219c407f8f650846109420683d51fe6582cb8b4ff3ae4e3fcc61d8c4f188e308c5f884ad04d65c1c93e4ff3adf23fcc36397092e953fce8278c251fe63b1490a57099b661c4c90956f998c62fac8bc8c39180e5c249054f65ac3a5c5c48c88d31eca31346398c61183e32f4a6b95732df13d96b8b97351eca19c407f971d21fe105caa9933b009a5d4461e571dae3a10b49a5933b021a577461d8d0918455c76aa9971d2ea31b1c343974b17a95c7661e8b21174e2d9c6288c0f184e53b4b8e574fae86095416582c706ca0a4ab9ecca72e7a5d3661b8fa718095d2e5eb8be310ae57eaba4c2d71ccd5d1e20f88c2ae8b0954ae64e818c6e3a02ba1c24f25dd5d0648d948aae7f215c8718af111f535ae63d8c7f17ee1e5c6b54f2f8f2e09ac1ef8f2f1d915cf612a842325dd5ceeb8a83e117a15ce64e18abcae6f24646375735802a5cd47158f1aae6b581c4678015021a) (q (ReplayFast.packedGroup 6 0x2feca868ac918ad39be5ea8e6f1875618e64e91db18093da6402872f1ed1618664e8e07194d56ae7878e049993331c6648c1ca7c71f149f1536fab564dbc5e8585f8f56493280ac427202936166c288be9a731f8c69c951eb0bb1fd457384852055616e2bf82c4b0b3071c6a19296b0af32bc3988c9cb0ab15a4298585398361e6c60a58518f9e01442c753018a12143498055b5ab6a1142c27c8b7089961361e982611c094d9e530871326cd612e20583ccb0930db412882ca849b09343b1584788424e82243c4e3090d2b4664e8c1f178a30122edc60915a21d84bb985dab08b32d43cd8c9c856b0dac28982b50631610e73d8c469edf07fc7b75841995a326c3fd8cb8ab4b327480495a4b07f11bc694583db02e314a6c0cadb1b0244c2c1dc681179d60e60fc84f6ae471284b9193deb01732d4c058c5cb0370dec237981ab06f08e422c837d27dd60d65aa8bf2b067305c60a878f2dae33ac60a50c1a1820242c18c3eb179d60be3408be8b05b30cc60d8b6188de2d82184c46f1a160dec1eb8308b0573a044ac582997be1a0463c582797ca1a0463f58259e5a371ac11cbcf0d022fdac10cbe3303f1a0463e581d83661962c0dc3091a1560663ce8ceab02f1a045eb5397a5fe03d42129397084a336434688c2b02b2fa4c09c681190560463408c28b01f30fcc06c68117a9602e5f28c3318fe3124c04d723220d60167cd8ae515d6279c4a69805226d601e1de8ddb28615836b068c44b00b11bc1cd52dfa232225243ec87d25bd600e14184171eea3f527d8cfb115c5600678d97ff884a2b72bfec1af04095246a488c6e9cd327c47344ef79dee23e2bfdcc61095a30dabfccc1f0ebe3182bfbc60f0c261e0a19cc339066a1e1219fc33b067e1e12bfacc85184230e47668beaaf4f5e9c64e570dae1a31fabefd7df18dd5fce6318cb7180e3f4464f43959e5a1d541ca8a1eafe3458464f57ef8f0222c2bf6ce5b11f55fae87a8f1aa1df318c8778c06afd3211c3f987312c6f1f8cb3688fa808f011c0248786ac53327465a8c37180a58dc60f523998fa32bcb149238afcf30541bd8c2cafcb511c64f57e38f0e1e0c1a18886afc31edc1408786afbf211c6364f6b895a2a3a474c4171fa918363c38f430f05182630686090f052076a818f9511d23dac40e575dae3a5d7280dd61f17d1251e4a3901aafbb1cdc3f257db8f2e3aaabeccca7197a32d46308c05186e32bc4a38ec319a95f5e6538cbd18c230dc60f8c0515de5e741bd97d584d62a3abe9c79714d1406e80d8c58af530dec84d578584d65cae4268a8eadf723f408a88e0a4ff41b4b1f84ad24fd5bbe0848bd6acbf310c6228c4f1892378c62645dba49a1d842ed8074a7e74fcc63d4d6786f6359ab0fcbe117ca378c5ef55bdab7a3162926c765062a1d824a3d563128d3ee661c9593185d2d861bd83d72f1501ae467806a903b540cbc28c9885df2d84acf406b80d6235c17787090e0a1b9c6a888d3124a597c7ca97a919862524a8188392e56385c461878d0d1a20747dc96fb09a60144926961f0ace1634807d00f0a61597e6a8806b124a235c17787050dce3efc78087c10826107c21495252cbe4d2c0868051109a57545f88c232f622bcc13587970ab25bba996cc171842307c9968c14afa303741d0481d94065f3c363963b11be32a46038c3915ca435c40e563bac76237abe7cca7180a30dc13594c0ade75bcc63557cd966a2dec5dd8d14af972cb45b98bb31a295eb62f3883eaf5324846a8578f85260b22b88c12308325e3c874560186ce4cee13f82c89aa3235cb88933b123e5804bd48d50ae4f09ac5f956f9997a5d34845cec5200535463e38e2b1aa2230a7c1d6f9189d35466a883d52e4e3e0c84594deae9b3134ba68c60af535c449a1933aac035c4499d9517881a29b26a8cc5917fa2f84b0083f71aa14cee46b82ef0dce5c44a8b891f2f5a5f24a6b934b021a4cecbd48bf11846396c80157c98f922542bd6d5530d56400c5788af91b422534afb86c72f59545e03588d72e225eec7dc9516af8f31b4be2c68717c55f0e7618e82af83417408e8672af7f1fec60c57bd825643e2a5cc8e311c258a43fd94b8af77105cbbe57b999d21d52bdbd7b52c6623f2bdad0072c915ece41d8760af63164c2c885dd0c515b86b708c48af5f30ec5f88c4311ee308aaecc3bd242a5762bd6d4ed18a22f646078b0f1879569ead38fcb2b1a2402b65d6cb194d5eae6288bd907c2309ab52cc511cd2303a7dcc1230832230c7dc96a502461064b7d94d4af53043461d57a7995e307c6308cb5288e3012bd2d7a3194154be62c8f5918b53dfe3828709003a54ba26ec4dd1efd097e12f8ba4af47328c5fe97a18fe63f42bcfcca111ee2ffabcec3d707be2fb2b85d70b183539a61eb8e68af3730b461887f318655e661298768af2f3c1466a579598b22fcc62d826b1eb15e4e1298762af23236c4964d938246364abc7c08d079d5e360228047079d5e2e18488e2a4af132c92b4f0188563efa50dc4ad208a38bc6768f011a262bac0fc847314355de665e94eb2ef15bf63c996fcaf13071c3aa578798c232bc61b8c05108a3ebab6ec71315913dee62d96dd1ef55e1664a8c5717f6327464b879706b621147f05783870e24eaa74d4e919515e0664a8c99193e2fec3cb94faaeff558c480577d8f92) (ReplayFast.packedGroup 6 0x4641b8842728ca3d3413e813300ea097438897050ad2151c2c788ab31cd1c4621380e5203104ce03880730c4e09742a8883b2fde163a08ec427009e628c16441198232109c027815d28c6405407a80e703fe04cc38b871119e604746d4811d0e2e046480a81ff009e109c0ae80f50f726324c7c801f1ef136a68088da90b225ec42ee984900e9047608c804f084e05740738133202a07fc38b871119e603d48088119202a013c213815d01ce518c07a811d02661c5c0ff871119e601242b4801f172236a459d974f04a201d43138de499e719d42b38f448e2f04cc08c93ff0e2e518c02787b90ada164c311807504a20dac7a647178136046480a81ff084e013c38b87cd1c324c0428894a32f1d1c5e08c804f084e057407a8cc08267047408c804f084e057407a813320f61f143e587b90f9a33ccc7e4133823240540ff804f084e057407385850e2259f408c901503fe04ca388c24728720072099c6730b09047608c901503fe013c213815d01ce03d4a318f1f257e04cc388811d00ea09441b58f4d2a0a1ee43e693ad001e245c38a47118ace15942c2c711119e1c5a099c1330232013c213815d01ce03d4a318f1f257e159c4908cc08267013c213811902ba039c07a94631e3e4afc33a811d00ea09441b590111e9904762a185910b1a1f2c8074119a8f6517c08e94630b0a3c7c02285670cde046409987cd001e51eca2f94630b0a047478f80450ace245c0908123009e1c549d6c09b0c0a0a4c2c696910a8601d22c2d3ad0b0a51ec090811d28c6048c213804f31de63fc1b2834105825a441238075008a150c2d79626b1ff235427658ef89b243e4b09c56b31dd16169d681330f9a0464a3d87c528be048408e87cb084e013c41c8585008a584c123857d287243e4c7798fc8b0b518ca3d8123023204cc3e6800f009e00942b385850b1a150c246807504a25a4419e8292a8c7109c07894558402143a2c2c5850a62175430085baa75b51ec090811d084e013c9d696130ace1634a319454b1f732cc6528d11195963ce4be8cb8a8ab109cc79850f04025152c79c42701e20524c7d5613808a091ca1c90f90ad616343119612a75b51ec0908123023a0464213804f31e6052410093ad21f251542a18045048e50e29d6c09b275a00942a182932d2201d2c7eccc30d0a53f2c79d47b026615f43e681210f96109c027850f01e263ec2a195b3048e50e487c892731df1c2c337547ba8f663b607a865b25fe178c5a6547ba02204ca95dc62d0c5631da78fc247092251ea6f2ccc11236330c2bcc67927e504ce09981ff02423c7c6e88cc082670464213804f0266143cc77857921f215ac2b298ed0042046c1498511059115e6c778119084e013c1b28f4d0592091c13f8579023a159c3368f4482670464213804f01ea039c07881491bca56cc95d85910aca159c87c813326770d9499d4de5804a091cba18de5003a63b42b58f78a57756cc2a1848d00ea0dacc794119884e013c3dc98f9023243e42b698ef0b26039c3038dff1bf204ca08cc7b9084e013c95d811903c607fc048850f0ad203c42c985910bba63ee24696c900e963e61408365059163de2b686230b1d63d681c88e2b1e763c4164851307920a4ac78c09b012e0d94164808d0a2563be213804f0a1e164c2c882010bba5156246945500e915e6149809b012e15e29f9d3f3190963b60228133048e09ec16345798af2008c0995019823207fc80c58eb9faa0a0c7ba58e9869e128c6e64e4b87ea0e0472558e78f561d82c72c55316f1638e20f9070a75703dc21293ab02c134c61ef826b1a623b22c70c62d1925637ec6d98dd951601aac6dc42d2aa563663408beab1af400c08a95f6ad9b5b3462558d588de0d6c7cf84f49c6b11bc2568e5506022bac4f389f1129a0e6c71a927ab1a713bc1c795f6b1a327c418058cf98822c0c60958cd9896391460e4d7d895a35f4aa641c38d0a333a0e0c1c303820ef2c65c2d90fd163263d6860ca9031cc43f994811d49631eb8a83baa003400463758c587c22f9ac61c2570ec563061c38934804f007c01358bf82f65712c5ec7ad24655a4e8719692b1772ad444f58b997e60ff45eb4b1b90162c6a49ec93d07754af695e8ae48ee31dc496658b798e630f46138c6f17ea62d622f8ccd0e262392c58d8b1188540068008c72b1673d7c9ef58b19fa22fc2c2ed85d261962beb698db2b15b27f4a6c482f905e22c2c55c7a70f055a96b528c26b15356c4c53566bac125342974ca612cd64ba2c53cc51181e2c3c5ec58a584d60abac51cf4d04420a4ac50cc2907ba3042c4fcc3307ba306ac4ec17b08a14b2e94892cab1370c34176589984aa10841d3589786b21fe444b545185065142c25c11f309550ee141943ab12b1fe41ab8896b127311c2508c30aad355a4616586ba33632ccc358c98a3373f5c8cd8c02a5f7013c97d42539a6a094c03a4cd187c63342c48c45b1a2552d61ad94b4b11f1ea4306465788be195ac46c6c72bed5cb661e972d18e5622e22c8e1ab11331e43ce8bf6b10f41dc62b5885945a157ac41d3bf117d62060278158b0ff0a0c9d9587d809e0b12c3dc7b1001d61e641d8f38b0ef1ef49c05875882a013cb005873959e54f2c38d7e72b4961be5cb910d172561b6b608c42b0d71e7c6005869900a306ac33cc05100a3002c32cc9917be))))) (q (q (q (ReplayFast.packedGroup 6 0x19542a2854f11a6163c46b8fdb305218240b186af0dce49c43408beb17ae18445ea5271990a314c61f861188be49c2304d8291fb6184430494b9302d182663e87fb0c1152e638c927111ba117cc068608a83331dc9edc68117b94d7e35891792122109495dc65901de4b72308c33f0c2149c647e96fb15f21fec4a695e8a4df12b4b7d51e98a5649c28bdcc51184e2f6463a8c3d27b6319a8bcc91920db247c5d6c7af300238ac5d691bb2aa61ebc71589250b42404402387af1c5641b45e98bdf17ba1bb49a492770ff62f548b5c8d517c541b6023906d0d0e309a836c7af0d0e31a463393490ff631b42b7912c975b1ebc4928047300238ac46b8bad11a641b4572969f2ace40da836d1bb20da537c8b58c63187262bc5f5516ba0da27c433097291fb63e3c22f8db328325c247238adf070648545a78b8f1af227ec93b81cf1b9645aa836cc5117b231d4bd5970918792eb63d7892511ae011c71595dd20da1b1c5d68c51142a117c6d088d3297141b63d78e2b237540de3438c72975b1b1c5d68bd89fc745ec467818383064aec6324fdba2f253dcac645b79886610c62644e9a0da30da244d081297a0f0219fd03719790bb66438c910ff6322a093cc2b095a3152023c047049e450c3d79743084a34d44509229295254c478d40478f5e366402387af024d060e95d8fe2824f151c2b48f37024d060663086bd18a104c6a7b9080824f49bcc5540479232247c09387af008e5aecbb889250262025c0c0807102fa548cbbb80ff03c60794092828d0f0a210c43488a12dc60bb441984892e5a2364848817f07aa1ac4a0c935f2ab22bcc4f892152c0906063d79771067d04c63d780472ee206040c18131067f20ec7ed807483071e14274887300350606c558871311d04c63d7804701d601c448c891f024e5aec3c08dc9081a1094146813101360cfc0668181030616dc46c881b0fdd049e3d78047150e049c8f49704a8b3117c472535f997a318c7d68beb22f24d7aa0ccc25187230dc5e99709184512262448454a3d35aec04b94592451049e3d780470f0a1e1c4399419024e548c41d91e8aa4705f4a9151e98f5e47a48485459824e1e04146945903ce36d28f4d143150e093c1d2804723d25c162b7860ca3d3049c8f4867093b70dec4ed55d9997a2bbc47c53158caa15f46714ed184fe3b4287bc8df11c617140ca93ba9cd338bc2568e6915e536567cd90f70dce19c407f93152bee1ac432c8b71019e36547ad95738dda30aa6cad78f1b2a576298acae5262a2baa87bd0f7019e196435898d6aacb32f45f48c37183e31846268f5b16d143de7cd9565142e3d6c4f38c09184a43dc6115565a0062bcc4f395d92ae65592aeccf9b226e0e74237846518753d6e5098d79142e27c4801911b2bb1223e3e689511226230c20b888f1eb523ae4758762a1df0afc47897929eb73d6c2a990eead23558cc018af315f24c564f8894d2f1d43be3e68655057e23c4bcc4f5b9eb65d3a4edc45913b62c8a7adc7cd12a2360c461841712260f54490891f2fde19cc33885590dce231c46590ef262a5c1409d8f5aa62b14cc65b8c9f195232c43c790d726293d6ead38af315f23b044a6984929ee59acb488c151eb6306ac24cc4918862afc6225691ae0a569c57c894d15e6279c7cd94f72cd65a4462b8f5b18b95e3e7cd978e9bdf07946f757ef81fe1f344a88d831186105c1ea89211226247c46388cb21df3e6c87795632fde600e7e6958d11f55fbe5798af913e22534bc7d5d92eab30245e98c2516d2308a877ccb718c6308461c8c4f22f239f46ed90eeae9f23b432a570597d62f845ef8be517aa53dc7ad5595ab2a01d2b48c3ed21ed2c3e8698b0eacff1a04642488fa5ba358467a80c7024e223c38a907b0c260aeca05567d919632f2739c8071ce5591e49696278f764e02a82c92518c5528e12b8074a8f70a0c6ac546590563ce2877cc6308b22c3c877975917d5518e11c879d100a48629d6c68718e94d4e4908cbca69f145c2af53019e5a46cc9d852e79a92225c77e82fd052e56ea95fd2e718e1404681c8c910d6631ca0c8c46f03213dce2ac8f7283a75d647a281d3195610648088021004a591c92780f507565c147dd9019919a24b2808c74308322b8c07a96469e8b591c78fd24f01ea23cc6f2d2431b53153c32f4cf38f6e600a0e9c1d30e2f5d6460041d39b5210646f588c30f1a1cc467987511b52368420c8deb11861e349a78cb51226248452187170e6208a411b83a703a616f49214da99b5232dc4898cb50d6e1d0c3e895030e620e3c1d886330dd22ce45bf8bbf2eb230049a997ff1946404c90b8ae515be3cb450e87510e9e2e7434f86a1045a170428c90ad01820e326d4caf10fa21ba4bff96408e2f18cc374871699e71d0c3e895030ffa1ffc31986e90e62290c490891303a61c5e2ff88cb1891074e62e840d16722efc3e8895912ba5ffc65b86e916722dfc5df96412ac652546518af315f2098413282691d820f2c1e7967f2cd2127c07f8965127607cc0b981d28e233aac7838fcc8c2330e4627944118c518266148c3f2882314a2dcd7f127e1163e30485b88a0b5d5cbaa42b59bfe337426a86108117013c21398f90a0a0b24b68808a84bb01d46d68fda8267013c21398f906e251947a6808b03fe04cc18a830d06265b4415a4133809e) (ReplayFast.packedGroup 6 0x12e447d59078d6e45ce8b990128a5f234c29787eea1f71ce487d55a38aa64f8a021c2450086568ac82d8cd1971640e2b499018a8a162aafdccb91976317cafd8c4ab1ff19ccb71866eb1fb512c7f458f98ec61d8412b855500e9562e5f5884717c53fa67f4958ab1df1eacc73d7f70c19633e3d693a09fdf3fbcc6486730cde0794a128e56b19315bc7f758af8dda3feac56c8df1979628e64f86ed190d6246267801ab11f2fac1f48c38b1131acc615587f98660fa45f24f9783ce3e5ac36c8471965610e2f285e70ca9565620d9071091a56528a7c8df0df2453ac1ec86900e6207c45885d511aa1fbc55191b68f670a0c3d991b6b04331c435e8c8eb00721cc438801aab3315bcacc944eaa33540ca8c86b7319d60061358fb2aef715b4830573b919e31daa1bcc4518b230bc73f8be0a5a732e477b8cba89b750dc3c68dff2e76136c5f984d71b164b4c09293ca89b750dc3c687832e761e84bbd8c5f25a64f2c2b684db024a362abbdd2d327961394bbd57fd990618445ed8c1117ee5db672a87132ed950de3c68dff2e764b4c6fc80a9286e139409283cd0832609cc4486812ff32f7c3ce8bcea877321c3ce8bf8a86f5fe48cd8283287650dc00d57f9996632643cf97f91802006c1419436aff31e7ca1d8c00ae771e34b9d470b8e161c342b7959700355fbe634879b18dd5f6620590e8af33195432c854f01ee01d254fc843153d5e36437918aaef320ac70f577784420a32ba7c62d242d4e6e97f8cd90bc64e6ab8fced51a4a175a8dec233001a00a41cd819f23795be663188cf18a95a6627184e530fe006a75cc7c5308d081e02790ff02463ae40ed8206a56f04846b052a18e1a1c2c00d5205807a00fc7c48b5aa39b23e419788fca35330cc616878f185d43e6272801a82d731540b58bf8a0bb27c450f872f30d9407eb8f8c6e9dd72a0c65b409598fa3f4c5fb4093881a0ea2048c0950126024400d4daf8cf231da6b7c56f0f6a33d455dd07b2f6129fe402901294f338ac77581230b0619d2532d01f18d125b63cf8e6492930e7c1cd819f060e4a822ebc3e704d63b920f7cdcf10c217e43bd41079b160432057c8452fb5010e18582c4804f05d40f784a50df6041cc56896c803f0df46d7401d8dce3fea00dc01f003a006c5b290f914ca009c20c978c804f010c0138b650bae02bc48c8a788baf010c013892516c902be00d801d003e2d9482e8abb14fe43e453280af129210942169205239a175c021802716ca007c00e801b256d252687c8d6f14c9012625683d706f60642021c88b16ca007400f801b0092010c8d4888b16ca2b747df9699015e246c4908948ad335a6453290f9803a007c00d804921f219cc3408abaad3313bc6b7c01f003a006c02190f91add46a646097b096cb46a400e801f0036012487c867316c94b7620c890f0799360e2119090820b46ec0829699125a1ebc8488d8325ba1962082c105268624b2082d6470209559646a8cae820b04146538a8b085a5d3c4964105820a389621685619c4a230a082cc9d0e5e30dc60f8c6107ae2fa4c0a9565086a1584137827111ae0dec1eb8cbd095a2f1c5c38b41192237dc9a29181148a39a409b8a43017e445c082846b08da26344b4895d02f21ad42cd86a28ac3318461b8cbd095a5fe44f88af3268a49f42b08c90ad33329cc0a96992df2589cbec56f991aa5be44698df6ad33329c64e977911aa30143c98c3704d65be4ba686e713e619bc54896989b0760544618be90d6232f46308c372e9e014467a8ecf0dce185c6c19052ae9f30dc492842318c2307cc0a8919197a358467a80ff0dce39a2ab2cc37183e0decab252dda5ba03bcba752dda5ba6052ba7c925085d02761bb809d05815cb6bd886070b255c1663a86c719793e8e7d18c4d070630dab71c66d03ca1832b4fd7f70c1a0794339558da1221034836554986ea144a775c4251dd643a40ec97fcaa6315bc76790d90c0e5f8a9c9d39320f14e269c48786a84735848c581212845548e2d188590fc536966d288bea9ef247464654bd975e233c5e554b98de21ba461c88cf18554d7e0fc819509f94d1e6178c39109a1bb447c4eefa7564e5c66c92ff0bc61b8a5d6d219268d10ee21d9091084a24645f58681175a1b9c21d8cf519092eb621d909100ca058c0238925175a3bbc48c8c63193e32140fd935f14e636846d98f87189e2354658535f8e5a185c7674bad88764244212868117593bbe848842508762eb648c8bea887742442128163008e249421d8bad1dde60a221dc42507aa1dac37386ed0de233d421d8c7717b65c2495dc8d7187d3bbe848840d084a2eb4777981117a53bbe47a9091081a2eb421283d502c61ebc4928eef1f0e4aec57989f1304221a43c2826126be3f6c244535fa12210949af541980de1b8a9afc8d530414aee80188d52c913bbe56f8d791c5e60f25d6d0910846103446d88f5175a01942128ecf19ea15bc6b092dd0c4a07947779548a4e335e471751798dda49da835cadf1af2400a833c2d508953ec622e98909bef32f43768c909b0737dc71741638f5e36640b14b6da0d632f2308cb6d1905031e57180c71f61058e3d78d8302c518268338c3682c724643589179123e4244212816317d24aecc09458f9af24d120b1d091084a1adc9af94190d6245e49af9091084a1ebc492891f008e)) (q (ReplayFast.packedGroup 6 0x441c73680db01a631bca1884fd045239ac25584a906be2a9c9e489d51932271493582331a8a1fa243cc7cd1186233c646901315ca2bac4a689e70d6e1f345bf8b39052a0f542168429082e2f9462e8c330d0e07ec237982706f631bca1884fd0736471443c938109520bf41af8ca3193227644998233222e485aa69ca23145627144b2893500c6351437794b98c7617fa9d7c8d700294dfe3fa963aa2f703d493151038d022f82785c7cd1e1542ce80394d317493c2e46488cf0d55229e12282ca8f031a0480d46ab91860aee214892c841345ec5e98c0907da30920c3cc0d095a30820bfd4b9185103e66318c21067e33da066d1030f6e23244678a8b085224b445280cd05761e042c940cd8f6e1aac88188c9119e2a2c214892d114a640c85988a73006105cc89810510860f54975878726fe235c07c80910412061c2bf8f0b058a1ac432982292bee03345728aeb300a03fc4f8894d2f1e318a07cc02101f2563c2a7857f00864ebc0bf8074a6ff1edc35591031192233c5458429125a229c20b9913020a210c1ea92eb0d523c2e46786550cb215fc06788d7058a3e6c114937f2ab2318c610833f1e154dfe7cd8af315f2279c4a6839f226d440e3558a8b082e10a41ea88c925d61edcc8988cf26fe5b0c00d94f30f0a1e0c130827d056e15a446788c9020a24b4104857b11621fc446b91032d7e603a881cfdb15ca2bac4f8894d22065fd2104c091030e233c32a865b16f256cc10488d70d52139c0f456c38ada1e2415d85930c4a24b29bfc28126fd1aae355991300d553ce8598df88d575d74492975d00d653cc3558cf528161c24c0146ab919e235c035996f19e63f6c7cd88c904c2554c35596c315ca2bac4f8894d2eaa631c89b569b8cfa3212a79c8c932de637c46788d72c2a1aacb618adf1af253cc39887fb2d361a1cb998c3cad372f645ea8bd12d362f6abaed74b08526372785ccf708de5d74785596fa5d601aac6fc8cf31bd472e62e8cb7239631222bac5750f0565b6606837b17e63bfc62d4f6b9ed601341358bf09ed721347b5596b86f638d61f58e34b2d30dec25693eeb2cf0fac67c846f28c62b92cb2c4b723cd658e2378c0eab7b56f463041b18362329a80dd01b17d560c6cb18bd730622f42cb1d96307e20fb45f95963981a0fdc5f65921809a2f52be2cbdd2e3b1a1c63356ed98c22fa461b8c1f18e65bb4626571588de395457289e71cda3cc2b48d92118e9280e64686ed140542de4f288cb216d45eeb8e9715181942de85b8dd122f624843e18951118e247c44789131fb65f840358e1707aa3e6cb4897c52cb603fc57c8671129a1b9ca6890bf0d0e654a8bdc7c312a2223c49097ab216e01ac607917b11ea5f82cafc6ed200d5f86489991aa16f1f0c2b78787216e5f84463995eb2c31bac34f595f923e19bca269258b11b3184c468c50a793168c9e4595d821a2fc2cadcbdf179e2f5c56d8bd09fe30f341e58ff100420a3a920c4a1248165663768c66b2af32243168c6ab2ab321c3168c68b2a72f643168bdcb2a331ec7ac8c7cb29f32143198c92a9db53b463a594d98f230fc6088c5317ee007c63d594b98d230f45fa8c6b181e007c6284b0f9fb630fc5ed8c1118a630a45878e2eb293445c4ae517b98a230f422c917ab1c34644398804d188d516e62a84a7188150ae0668090a323464460a4125989e0df46104045824a01129fed8e118e945d66188c5b268a322a143c4b7050d41767cd89e720ba5832881c4892ea942ce3da856f19ea184cc7f4fb18f6a15bc496890b118619d4a159405024210ba251c4a3089e114c22d845d07120e2c68644a3894a128c4b48ced1f6211441c4945a94772e7c5af808888fb17d416c89cd1476022437f847c8b57440c55b41af8256048c09483c905160a248ba801b012265243c198ab2166500429893fd0b56123403a81af0a25652600d86130cdd5dd63de9774b28f142c458594597fe1fec5fd51b597da0fd45e79089210e0f545f691b509ae132c603804d17e13c264238f08a7134e243c15943894e3a54ca0d0d31b9964fe1f297d4b27b0144c9d50959822425437888cf184147ce07891f2b2772aec3374ecf8f823b3c2b792290c0e5ec2c9cd2e50d415846b088c46b26f0dcc458593581e2102c1d440eb81d6024241bc837318564cea5183a6a197206c86559318f820972a1ac41528691c4e38984fcb25f4ad41cf802907460e04236925ca2fb1e4c4ae917d24b964b6130826b1872106409183ce9c2b1064874865d1c2a29e294fc78f109e4a7c44a5337982630346108c091822303c37c86bd266d14de49b85371a2549061c1924121015ea6bd48e2eb257371c6fd9926b253103c700592786b61e7415459258856230ac91c099013613aab96cc211116646c3da97ff0ade0144b968782b2431acc649591b8f9a230cc8d8c75111e10b4c8fd67f17d564764908c62b23718fcc8cd8db1c2d645e39785390a7600c4760862d1c06213455f8a1f140a23e410b8af115ea290c54d8f3d234e1a7c88980c10be624ec4e48a390b521fcc80b8d411c9e3512973c78f2e7a20249735915aeb24532c89c42d1515644642692c4b21f1a1c5ee590d8dda4d32076c0ed01215766aec8ca6b21732a46318c39180e3e9c627566f881a4bdc04b81e32cdd080e0d782028a1b14341d4590990c6) (q (ReplayFast.packedGroup 6 0x24cc73583590e561db2c54ce450f8625443f8881b1042234c0d898dd3206246c633901315d62534c5488d51879640e824892cb1bb3914c68c7c32701631e609804d1881551647c95912a8960b608d8be4afeb3be4aa94e45b01e06c446697f51e023912bc2cbf92f0a3222722c8210fe22354722580f8f824e02bfdd7fb1979061e0c38c08afa75f4c5f757f59036208480c578f985e2ff462c8acb18895d76685901318255d3663d879717ed4af66098c911856315495e8d0aae572b944df8eaead871a045e8563589424f827c7cf8f17ae2fcc1f28c24a9db32d46248be518ba56e49f08c8ca47730a46418c7b187e2fdc91d8c52836323340d8516598e6319c61e8bd927c2314288ac6f9185212b4629475b8f2e3e120d8c8d524aa06c4c7194ec8e231bb45ee413993e226fc1f282ad02720efa0d8c82111a6206c3f896bb03621d6c46141b187aa107c2068fdb2afe06c48b2946f222a1af46468bf90f2e1c4288ad4ab22291c466468bf9188231544268710a8df51bc635516591be10045728aeb22ca27c44a696e1109a31146178ccd17f906c6653974d1d8a06c2b0dc79717f1563e20f8dc8a9db208440d892ca20b09843c54e45a9ae441472254d5821a308a722cc4f18ea2fac6038c2107e203747225105aa4e1a1c88242bb85762a2aa3ac8cf2e22233ca61487d90fa21ea5bacb752422024298ac797287a300a954d74301d60ea288acc3d18de31d4a768c2718d60e0cb955105b2422f42873ccb9183a32ec6258c35096e1194b7d487b803621ec0544dab8cc21ba46d59498a1b703fc7c44dab919e32323b8c0f525c51c5e86d8af283df234c64641d38d6e643208dc771023610ac0e98c8d119e01ac7df939703de30cc70c892111ae53920f7c11b03a632343b8806b08563efc64c93971836328c0f7871714070dec39783d90f2644120f7c1d3191a1dc4035939718360dec08d842b0ee2074c6468fbf1932233c65b8ca3026a2efc5bf871715e22a344f789bd04d60f643c991151dae07bc95690e683a7046c2158dab0236248465a86b7140604d43b88ca303a630cc48d8cb706f613bc5df8b7f16721cbcbac8c0107b21e4c11c8afd08ea11dc96e8deb1b4237b45228647255246f4ca452dd8f2609ac4de89ef151a2bc415492ad1dae07bc71c511584d60f643c991149407046c215891b196e306c08c81d318661a3c3b88ca31f7e24844618c99196a1e3439786ed14064b7446a95d6a5bb4274316945f18dd4ace110829083a7046c21587711df2326448d92b318365d640e98c7f1b3b048c32e90e91b3a4bda959cef919321dc46518e1918021e4c1c7811b0856248465a8cb7256631fc37c94e309960f2c13088d529294ace215892102463804a72411baeb2046a938c9d91d793c3646786b7191934b61ef8f0c8237046c4688d2c9a431cbc13583df11c62b945758f2d1d8225345ce8ec91c0a13dc27a85fb03f2348292fd8d12599046ebc8811aa1730f7c1bd96c29e8b497c1d14e5f8d421a7c0c985191a1934b66968cb7119e323472f8ef919323d1460d81d318fe048c96e8a789e8b30046248d2d196e397c77c8c990832233c646811b18ba1dc465183eb003e08e4319862d0b3a31fc63786b1262a230a72fc7712dc227bc6d08d2d196e233c646811b18ba397c62440fb81f601aa696c11b1892013460d842511ea236c7be411b98ba1dc465a8f4518fe5d64600811b183638ac46589131892385465b8c3307060f7c85c86e70dda0054646411b996a244c65b8f4518fe5d646008c5d07d60e3c3b888c9191a1bb4938837b1866048c20c8ef90236374c1e683cf29aa230c64c849f04c2012c3c682391a5a23f2938ccb5122632dc3b888c9191a1bb47a28c7f2eb2300462e83eb194642e409184191df2374c1e688c3193231bc24f878d0e5e08e43239474a17332dc6518c332c6a597482dcec51a35374e091841919c649c42c188c2949f0fac5278dd325653d1665a905b1e8a306a82dc38f21723864489905b196d046e010811b25ed42e6619837b0ee2328c33090b919321cbc4898cb72c6a4c1c4648c8ca17331743b88ca316963be44898c01186658d465b949904d6586c47e4771a86631fc87a8771196a19e46378add2b1e106461990b919325cce79d90b58aa623c485a8dac8ee31dc446d9711a1ea24b29cfc083010a2192938c3cd02be0574b6880f3040942e6a1987712e2232d4a4c8c5d322630041f58239196e31fc09a8b7f16720dec9cf927108da23246469345260e39a457987330e6a043c4f3893521720e7a938c2391cda49c44f157118ee25e42b61c23906015afe1bd823922ed1dc646887709e1b11bc1bd8f0c8ee3244c65a891b18ba31244678c8d0d6e1dacac7837d1caa2b9457589e713e22534b5f8c991b922d2c1ea84191802167461995b904561dc2b5fc8cf191a244c65a891b18ba1adc624958f1caa2b944f38adb32263002ac7d7ff183550ce3da94f295fb2bf41cd505b91965782180c30108de416a5cccb991ca93ec63da8df912263ec254fc7b50ade2a7c6fc4fc9883243fc671943316ea3f22a19cce30aee43fc0f397109f9350cc3368fc8aab3223c3554879977e2dfc59c8295071e233c64686b720262b945738aeb13ce12144a688791956385c1ea842d0852105c5f28c5d186660b434381fb08de) (ReplayFast.packedGroup 6 0x317cae0990517ce30740138d39278e036c1698f9284eb233c64786331966231465c88cd195a1fd481984350706485c50f86b115ca4c74a1f865518be153caca41af991e32043199821035e494c61a41af811e63ac3c38415319103263c6903319662ab463880c9193633148cd81af190209d461a8dff31d638fc42184150812317c5f38c1d1e6a11641be8d9e84eb18ac1c184b704ea323c46988c9195a32e4423873127aa23ea13ad30721ca1cc43a28af1195a36844639375197106be2b78df928f635644218c3504c233ec57989f11dbe4d6a064caad18e223d43c69033196609d46018797194a1e8c06488c7119220dc6568c8f04ba211c3168071031e06bc61a8383096e33ec5798af113e2287c8aa89fd14861cfc3f0828b190215bc9c487872e8609849b1428b908e33ec57c894d15e2290c57989f1167a2e0c5e186f90cfa2f9ca8a8c5f15960f7c7d2845b04ce4f2475941af906e097424c993531f903263c688f504ea32cc6018797194a2ab43d18c71206632e406488d3191e60840d78c35074a320437c927718be101cba1828b10861e0c958856d0ad202a4a1490c085174bbc12b97430df218b49628ef715e2115c5218fe907521a7ca8a80e70b2e1544c2a41af997223d43c68435051606bcafd428b90862234914914f190106be25b84010fe23fa43b1876104ae1544a8a40c999721e3447a82751966300c3cb8ca5155a1e8c6389033086a2cf45c18bc3195a23642ed88470fea032461a8383096e33ec2008af315e21ac44f891551b4240ec9748457035e5f8c2b78c810c564f5439f8935021e4d6c14e9214835f026404d8fc12fee5ddc92386ae819340cc6598cad108e1fd49638c5f086a101c0d783cf1b160a2c24f942909aa02a447d84010c262bc435886af1b420324a0b903a835f32fc203856f035e1e1a1d2c56f0f0e37e41a18e9910f61fb40958f970ec61d8433b83cd074a151c0f0942a8f47550c8194275955a31c447a878d206610d459e8b8319662f0c13a8ca5109a1e8c46388d31972323cc10862d2bf624f460e888706fa11945728ae91c8e3bdc7428a1f186a1bf424f87390e76103c90d83cd126e03fc879493d883650f23d1ccb3194a21348198cad0e6e1e8ca1e9233083610243f88c5f186a3f34963838315e632e450f88c90c5a323a3d1cca5195a1cdc659884d206610d459e8b83178630741be87a3197250fc3fa846515ca2b9c56f8f27143e12146bc82d7230e40acb20965b0bea486a3d1c8c9191e18b471990ba84eb0a543a18aad18e223d43c69033086a2cf45c1876b04ea1e1c3c18cdd04c20a044218c3519f60e0c25b8af315e22a3c4f88da107aa4d6c9d080ff110e32b492c943f22aa19dc4648c81191e4c1c087873f126a2a5c3d14887918e234c65c98212aa909d6556903304ea1e344438c35118e32e44698c8f127a2f9cc2390e6927b04d47f74887b1d610547f742758ed60a543a18aad18e21e348198b3d170632cc65688470ade1e8c6408a970c5609d461a98eb082a540213ac9b10ad215b414a8383096e33ec57989f122aa287c39f893504ea02c41ea93e3049209f42bf82c68fc31bfc0ba87e084eb1dac47a893d151e221c18d8274b00f09340745805ad3e19ba873d96518392ab63c68aad195a439c6409381198a358467a8df903ca5092873c78d2702439a89dc04502fb05f4a1550e7955a32b44698c8f0df2231c65c88f50f1a40cc21a8cb3193633148cd88052502317c71f8c3521ce453caca86b11bb938fe20798ea955b23d43e88e3f190252245564e3f8f1a32cc9c08cc51c7e33d4bfb97e2955b32cc3c68ea515e236845568c3527021f443c69033086a32cc64d8cc523361cc4c758409081e3074a1f8c5f06fa23242539307191d2ab66598ea515e22a6c6d08af3108e1e348198b3d17062f0c1c1913b191e232465c87f52f0e326c9a68a6111c21cc45568d3d08d2287c16b85c330555e1e3c69380a2773a94579913b2702326a89dc633070644ea973d02b0d22237a819cc4b11a232ec46b8c8f11aa32b44658cb3206632e2136ca0504d9397e0168e5e80c30184973481d91b620727adc3b11eb5497e1eb925e961f23d45874d398fa234e2b9ec20930095c7e3979786acd759ac622569d86f6601aac6c3d732d14a7e397929e9f5f1cbc7d753158f2a4c52aadd69d197547a61f598d493b70f5c4ed4131876204c2836c02523d1360e6c1906caa531e5caad55238f325c7a80fc7372a4535463c7973c8313360cac640ef919e3542048c0ef012105f60be8090825304a404840e581ca0242074c0e90121039e073809081fb062404840b181620242011c02301f90636011818c804300840c6412d804204b2097c021025d40066358c3d203e4002a09c9072a526434a0983ccb21b13940465529a89a3a9ca9458f397f21af45fa418183023152a26d7d902461974271944d0ce162a65f28bd7179e431c5ea581b84921f14161575d99c222fc3cc8c00ae2b5c54c729254ae2b20840d898f299cf013c6734b99992630e463a8c630d7a0dec1eb8b98abb3046cc1341b1b1ba39143e1882112a246ec4f281b090f337dcaec41b19042234cc6e90111c8a1f0c4a881b110361fc4c81891b31526454104829510f21684864975d15ce2bac79e894d0d0e2d3cca98bd32e2a0decc0d921701b2)))) (q (q (ReplayFast.packedGroup 6 0x2bf45728adf101e22dc1c0837f13ce4b8450e8e5f0745367e6218887123e313462787a3188a36545f887931b3d365648f97c91b29367e49e8c41189e1bb46228c2304d6221c6278c431b3e03fc33985591c0a2a4457a8e47924a400a6cfc887124a34e66228c2304d6313c61d8fdb20060f7cb83493d8f46310c4438c4f188a34e4611893d17e21e4c135970111860f544928fdb1b3e38142ac866f0ce61b9c07f97072005367e54a8a9113ea2bd41e0911b200524f648f8c4d189e24f46cad343124a08246ca4d39910e5eec3d18c43110e247c6268c45189e1cbc5f8879311a6311cb3887fb1a721954299874f1b7a2a046bc85590cde1b9c8034d398ff61cbc35888df25162b943738f66910f3114aeb8c4d110e33764648c4097531a0461f4887988a575c6268921189e31143768c49109a310c3c787a316322e7c5af8c3b110e2bcc5788af51d82290c79e9849227e15645d4975917e25ebcb72835b1dae338c40487f3113a30fc30e87250c6659a434f86a10b5228f40318cbf82d225125d4cc4f2bae3134624884d18861e3c5ea8681187e223cb7287f3155b231c62347a3aa2201ac3d18c4f187a31043168c4518861cbc5568c3b17521bb4bac97a917e2302caf38e2b0f8e31225d4d6070f4631145568c2308322ea46268a6d2bad2ea661d891f1c2a21ec60547a3923601ac6208c3d1226313435e8c4518862ea448c8c49230a0d143c78ae71e7a37443d196e4975330ec60589190fd92ab649295d714d724846264a01923215824cac7c30ec524f62168c45119e24f44648560927b233c4908925189a2d2caeb4891a72e01aa446c3eb06f612b4bea487b98920e3c62284ef00d631044898c4f110e2bcc43d975918862fc477c83eb18463e6c7b548878dda551243dcc3d026a3114624878f0e5e1d0c58c8b9f16be3cb44df89e71aa25d645f891fd07d62ea41d2875322fa037cc9747ed988a31243a18c4d230a11bc67c99671b722b945738aeb17e23cb44f38ec11e7a2534bac8d5108de0e3c3c78b19173e2d7c5ea83ed1452471470c8c231f3612ac820929f051633b2369c96514d61b4a3f0c28307a509a66218c490f1e0a541ad87ed10f6302c1348c4d230a62c47f08ab708ae3cb46ec8dc7029a08a47438c4a84d3302c624835b052a13bc3c78b1916be244c625814d07f235dc56a8ad904c209a479e894d2dca227440492cb093e1f841e5487b98920d6c14a8c430f1e1cbc3b583eb23fa48948c28c4d1226312c3e7814d159e2b546f58f3d1b622a443a9889d056245443b947ed8f4631223f0c40b25a91e8e42288cd188d1a6e4618c0b0d3630ec6248c431ba22fc43c98c2304d60f7caf38c4f122631348c2992b1f5e08dc42881f51dde162466c41f5919e310461183df06b62c645af8bd514fe2b9c5758f3d129a3e140fa93e48e07374433ec0511add05966248c0b0c7e1a1cb028bd52eb2109471597ff1f7e1e34622806b18863104397862d0d661a6c61d867d12263134675853b0a72059234dc9211236575c62641659882310c715878d17e2312458c8b9f16be13bc33e8913189a461453f990715ca2b9c56f8f2d1e7a28746e38b9d2dca02bc350822d109e21442d48a3d00c6004c0b289448cfb313c70a95128bb71bb448c8c4e8a6b1fcc3988e9e8a532e54a348d1489b72024235823b241e3402263c4b10e0512ce25788fa856b1eb415a93208947105410343a5870203641cf428ba3121d443a782330a6d035e3ce835b1cc24a4496589651ce63e12064c0f31b5a1d842aa854d300e01d2013ccb30f1a032465d802701ae0a2c9c0959923350a765818a012cc50a2e3c693811989035e0138cb3019232ec4628cb9119a32b43fa88cf191e40cc59e8b83178631c4c10862d11be2b9c56f8485143a035c727828b194a2114bee428b995a31c43168a1d0d3e168c2cf85a50d4205dc0ba8bc317062cf47278485196632e43fa878d051624ec856896905e6119c1a6884b132a3504114903519350a2e5e18b83167a31c4316878d0e7e42840e7c8431bf1035e65980c91976231465c88cd195a1fd4467982111be2b7c50e89fb15ce12145758c71004e323c8198b3d17062f0c0e7828b01ae0e2439f82d70fca1fa4425869b0539035e37384851976233c647862d1966231465c88cd195a1fd459e8b831786035c9fa817702de0e9416982d50dd633b449b8d130cde1cf429a85590a510e963f387e91096212444840d79976231465c88cd195a233c6478b3d170632cc5e185a50b3e168c34d80d72b12128c9f38c1d074a30d41c184b3053b1144233829c874b241426d429d8b4a167c9f385a309464f2426384692b95035e34d85a30b4a0b4c16a8ced279224dc23480d70e420692145c0c91976233c3778c8e839f32cc0648cbb118a32e44668cad0fea233cc1088df15ce121457289f114aa31c46479033086a2cf45c18bc3194a3314422878f0f2e407c81597dd18061a6c16982d705aa0a2c0e881cf2a8e4c5449e83d50812317c7448c348517167c2d2862d19da4f24512893701ae14fc3284027804e330213ac73f0fc9009ebc38026835f0e0c49d893712d251ac8334027990232cc0648cbb118a32e44668cad0fea233c647878d206610d459e8b831786326c6628fd723361e3c39881af04ea30d46ff98eb1c7e210c1ea84150812) (ReplayFast.packedGroup 6 0x337462b4d17b28a0f54a8187fb18b633761fc8a6d30812f3607a93ab24c52c9e593994514d60fdcb158b2714d665141fe984117532494a814b71af7e3052593d503180a2fa41fb83fd18c22ab6492984094d72f8c3fd8bde927b0dbc03a41dd88fe0ccc20384cb1c020f2c010845506760894c4d896e804324f40ee8020927b032c0ee818c911b02e44e947a39b9e2184936474b9eea0f2a380c7b9001d1bfe1ee837b25591b4e1bd83dd08ee40fc6d245db8dfe12c447e439582560a121a7c1112d990d2e3a5927882c715bcc9d887b00a104e67df8ecf08520142088c1392866044209cd607022204e43d49380827304e42ed834f189a57041a58c0b18861b4c5ea8c3b07da058c0888b1916be634c5728ae915d6279c53b894d1cde28a41908e1918463e6cb9e8fdb0956410411d891918921a048a38c3f20a61b9c67a434f86961b4c5ea888f17510d2e1a78c4106962bac464870086970d3c62088cf0bb654fc3698bf117aa302c09c8c3b07da361c3d18c4d2b820e8c067865b0a66234c1a5434f8bb654fc369805117e2302c6218bd5027230ec1f6839504c222344e18d87129a1e8cc938c4d0e02570494e8adf073622dc50e8c490da62f542ed8c0b027230ec1f6816302221dac58c8b9f16be24647378c4f069e0d5451486ed09621a7c9e48e50911b176c5f88c0b18862a245758701123e31248988aac872b0e545758af90e02247c08887b51ade1e144898c3f10864b146274701827230ec2ed8c0b02c6395462643958bb6302c3698bd5027230ec1f681630222361c3d18c4d0e02570462483a30736483c3d791b7019e22dc62387fb11ce2b9468b83948f471b4c48f87a3189104e649081392092249408881390da601443d485530b2216542b687ec82733d8c088887b1886176c5f8953f111a308c7cd879d0da62f542ed8c0b07e23134402816302222c645cf8b5f11be2bf4572847508ee3cb44f387570ea20e7c069813924d609844ac85c72716210c3da8784911b04442098adc8da7044486686d28e03659c62646d38222644c5f885db1816058c6118f9b07b243d461d86d3189a34b4ae084c718851b4e08890f51876644c5f8891f122631246278fdb06b65ccc62186d30f3a18744298f3f1c211b4e61184ad0222644c5f8891f18920d6c2ed8c0b07b23e6c58c8b9f16be310ca9f958d08d6232462093450dda2bd457c8ec71e7a253413380d68bb70444bff85db00ca04443698c49123e10ec62646d397aa044444587008bb72b7408845b7881a2b720fac1e3025d058e2db8c2303ea312448f8c4d0d6e31044678c4f0bb630f4088816318161ac458c8b9f16be196449280cf009230ea2dbc1f51892247c62686b7188204440b187af0bb630f435885b71f922dc43848f7f30064ac22dbc11103ea31243d78c3f11861064c06434b988e3134ae08c4f188663842db953f0ff65ee20fac1f5189e1b4c1a586cb189a1ad466e46d38d9a1ae466e8c4c83eb233c0fa8c4086971b4c61d8a6b111a1b4c61d8bf11116176c61e86b102222b7466586590caa0f54209841f18864614067853318163e6ca9f879d069644e2446c6d31876044443dc42915b91b4e47a888b0bb630f408884ef0f6a24b43698bd50f462fc4aac8ba88f472f544458111052a0144380cd6f17511b4e08885db187a2b741ea84ef11ea644cbff841917e2302c7cd8c231fb60d6c38086d30c3a214c7088af51e7a227444d879d0fe23cec62146d38222176cc898bf106b6236c58c8b9f16be1b4c27d84f50e3a11ac6898ced04ce3b1a369ca17142627c46bc927b268a099c36947018222398450b89f124f62c9c1308d53187d096611082588bb718fc3598cdd2bb905963808dbe82231e8c61e806b18821acc3d18c3d29be044478081651876176cbac8bf106b6044477c8c2307be1f043d1806b18821bb43908e2b189e244c62695f72b821c4a0b2c1111df2308c61d85db11165d645f883df188a1f043d18c3d00d631043168e2b02ca3e6c43d8c4d2b822bf477f8229188e39143b145db82221f043d1806b188230f4624891f0bb6313435e888d1df224644928c4f1c56635a446c7a32a21221e3e088328fdb178441947a3b01e044234dc84d1119131e57e826984522a9a0fac6b71ec904460888919098e30ec0fa81111886244c3f68dd1181507d6088891903ea2f542638c3b188a310c5f881110f46244c1348c4d0fda481c212869a83eb31242638c3b188a310c5f887930222233c620813507ee244c1348c4d184629fc8c2826b32562b9c11b96b503e9131e48d8111898e24f462188871d662fc472f8c45184609ac3c98c3f189e1bc458c8b9f13e23b0476b8925187634e49e08111021e2f347024eb3987e5d64c064e5f989e221c49e8c3f0de2131c5798e46898f221c4928887123e3bbc49e8c3f189e221c62286f1123e30ec6268c430f2655d42638e5f1881131e4438c450f46313c49e8c3f123e31342638d9fae023662263cc3b188655d43c9829516322e7c5af8c0b2a7e57049aa83eb101e131c4f392e11a2b3b841d144c78de22b94579904d2532131c8e68d14927b221c48f8c45127a31046cf89251d663bbe5f88edf882e1582759cc4d189e1bb461d8c430f2655d472fce5f1ce710347be4e5f852a313435b8c3b18862e7c5af8c0b2a7e5704afb935507d6)) (q (ReplayFast.packedGroup 6 0x33dc575894d15be35e42378bd31862222cbaa8a290f4a401c46b95728f4b12bc258829516b62e6c6188c2d117630bc3d280cd152e30ac53789650b4634ea4d5c42f17de1e4c21d8c2e8aeb04dc09a8ac5185a30c43988925184a15d44d583d5085a10945f78b3708de33dc11c8a4b95ca3cb44f38d150ea926ae8488c2f2eb21e4c5f74575924a30942ba8a6c92972bc4ac04575826a10b42128bef26aa2cda09bc8db1c120d9cc20813714d626ac46d8367308236fc19f8575026e29ac75987fb17762dec065962b129612b45258b7121725d64ca24a4b91b60d9cc20813714d6382450dc7c71c5526ae3e390cf09d104de70488db06ce610477088db06ce6104065962b1dde29cc274927f07c207ec3408dcf026e2dc46e8994504d62ab466e830708e626ac93e8af313e23b041e08d5f1bc126ae4a58e5f1356344c52580cb2c563bbc2ba8e0911162dec64b979f10c6218450d97cd0c422bdc37a8b8c99bb032cb158eef1296397c7488b7b1776325c3c98d20955b237438c907509ed04de46d86811b9e032cb158a7309d20f8493f857508de0dec09b8aad0e325eda539c0cb2c56382446d836730821f1c6cc8b7108de3bbc47a8e5f11163864086811111ae0bb435b86ed1caa3bdc5398adf10ae218c43090531af22dec5dd86211f2e33f2539c0cb2c563bbc70488db06ce61043e385751cbe29cc5388da11af24734bdb8f97013e33746cc8f629b7f382446d83671ec926ae72f807700f201ec66e436791b615d406583671ece2b3c6d08f43067e233c17686b711a2559a1b3c9ab11b63d0c19f88cf05da032cb158eef0aea3e544a58e5f1c121f2c35b868b0d0a19fc5358dbf1b9e3afc7e0836708422dc47e6987509d13f3672a8ae508de0f8c1bd8b611b4a287c57e80b90f220c140718bb321550d9e1b38097009e3d1c13c96b726e13f069508a852d9d26ae065962b11b63d0c19f88cf08e60bb436188e315ca37647e68eef1f821e4470485751ece1f2c14a8aeb129a279c0c7805d1176222c5c294830d0a07e40278dbf1d7a3afc4eb89ab1fae2dc47f7841509d23a2c5b0823f019e082cb5b92229fdf013c9318207019e61c27ebc42122f53f3645e8fc191b615d4065962b1e860cfc467847305da1b0c4718ae51bb23d9c0c788bf07aa0fec1f78a6b16e2013c93180f50d0a36fa7cbc4b120853e4e23986cd1b493d9e59398829e8723d445d80cb11b624aa77fc56732010cb63bc832d0ee53a662059248955b236c27480cb24fe471c47143b7a61e238a1bbc10d03b7235c08840cb9c12236c5568eff0aea3bbc1db87912dea38249df83710f1a19fc6e788db067e076c2748b851ece04747a68119009e109c342809b012e0ddcbf382c91b7e02347a1964504c24e9c54784b71d32115475f80cb1eff03a40ae4ebf8ace15148e04e11809e38420edceef076e1e442ba93bf0f1a19fc6e788bb1c122e1402790ff30ea3afc83d81db16c90ede33f8dcf11b638241db88bf0d0a2c9c3458dbf0f9629aca2f804f16e20f742748e11a1fe3afcc3a907b03b6006a1dbceff11b60cfc2778eef0aea3e544a58e5f159e2b545668da1152235e4502809f1c22325c5d98803200e3a0c93e8ba50dea0cac8ec89451c7a28cc7108667076e2912708c8db1dfe0cfc777809f1b4219fc6e7857512961a2c3428a6b1b7e517c5b8904d1c224a4c8228e99166613a27b3cb850232557a79fc6c320953bbe777857591b63cfcc20857509d238247b3833f124a58ac7bf82ed0d6e4d145788da11caa10ec5b84f7f9c12236c79f98410f5e24942ba8f7f1186033421d842e9eff236c79f98411c123d9c19f8575124a58ac27487af3226230cca2842516e2043472d8111268a235c1764f6b8b1e2b7a7b3ce0911b63cfc7b2c91930813cfe704868b0cfe3cfc5358dcf256e600a7b1d04d16e13cfe704867f2316373a77fc91d1c113a6662387fb1885397e4078801192d0f261e4878a8aeb3a642ba8dcf219a236c72f4e998aea29ac3408dce9b8718942c945759c121ec42b78e991ac204ac2ba458185064ed43d88fd527ee078c00d9803066e5804acb858111612d36aca9305081e362c908812b0252006c2b885491b851b96aca86e516993bbe64a87fb19413b76762897e9d6722ec7778edd085a3aca777cac51c113b76ca288db3082325470484e91dba09ac215842516e23b8462b88db09d22ecc5968b7324fe497a76ec8db3082382476e8ee192320cfa76ec8db3082382449288db30824154a7d4eb394da3822737c10d022115d6c0185750251361e339866f0242639a69cd803116133765d48c9710225f325d4c8030ff65f2a593d50307aa2c9c66e8d39328a2ea4c2083e709d239bc76e98031b0e40b4bbd801a9b0f33745d48d87164e0f542809249198234e45939945175261041f384e919ba39bc09194270ce539be6c38d39328a2ea4c2083e709d2337459383d51b3a34e46e78ba91cbf19fcc204e118ff620445dd85291941373e63e87fb18f12ea65d48cdc9b0f34e4ca28cdd2a06361c5b84dbf98da1fec6344d3999ba540c6028d39183e361e1f98aac9a73301466e95031a7213a41f38aac9a73337459383d52a062494c208d390a0249244be4d39afb2488226ac4d309aa006a68bd4292fb133761ea95031a2e301466e8c609a2f0f54a8199451a2e) (q (ReplayFast.packedGroup 6 0x415485cd44b00d141566578ccd15ba1a045f49759084a58a2819c7f531693ea69c98f4991a204420e7cccd0eb6073a666d07701ae40fc66689132069333683b80d7207e3d2448d8ccc9e933ea483b88450eb6035c81f8f491186246c216841929f13ea683b80d711a240fa7a4d077108a3d243ad8fa92066430c6e88d992c2140ce83b884517c63d2408880d7207e233c85c903319160fb4bb693e117fe3864c494f4981ae3d2483b4ccd9942333486b9055085a430286bc75b1c56430a82acbfd20ee40cc06b903f119e42e42378e5532ce2bac82a894d1df22344bc74ccda066035c83b903f119e21143fa90b917c2435c5fe976d218643042068ccd28b24392666cc2f20ee035c81f8aeb129a3334872c8d11889435e83b88451ba21d6c4a88be12066035c83b903f119e322486188d107da044470c960927c143063ad88c2a173414435b8845191142ce72a962f20a11c2e3858cf4a0ef035c3ad8cb7119e244c65a90771236230c4688858a0ef035c65b891b1956244c65a88cf191a1adcc16907711a23122855c98f02f21a9283bcc3318ba0e0cadc845f220e28546d089fd2a72239206bc0d7305a046cab188f50eb61a1c34097df18fe556433e5075ac063a52556c8f52f21035e47a875b01ae2ab467ec8c3085624b2556c8f52b16211cab19077155a457c3ad8de6955b035c47a84ef1259035e423956311ea1d6c42188c91242457c83a80d72b1633f455688472ac623d406b958b20ef01446b7981e99fb23d48ba963f15f21a044a68c7d27be55645ff40d79192419c47a95630eb61bb4490915f10a6215442388431186644c1ea8419084a2ffc618918d01ae0dec8b08cfd1d8d41d642397df2ea6558c42190d881af0fac11c835b17762cd45bd84ef22ea30c4b1f8af515f2563479e894d08d6035a833cc8d108e322a3adc75b0f6a558a819cc5d18b6211462c475ba066244c3ad5055992a325c4228c98a09711649f7504398aa1adc6304bcd884a2f3281fd0d719513d267a4891b21ad3d2648d8ca890b33d242068c1a8eb71e343da87c10f9a558c7ca90352a061d6c64c811b195632dc6008ca300a2216c42c88cf191a40fc619826b12361adcc168bbf16fe317446f81fb15ca2ba47968ec114ee1d3c3408e050a66156428b855f0b1a28cc30b89450dde1cb281fc75b0f6a558c65b9035119e323435b87cd18021f04655982d1932540c3c6891b18ba237c9aa81fb07ee2b945758c1b1e5a26144a6840d262608a41d583a7019e115c56484f70542127c99381468eb71f04a8187b5206a3e54ab187cd0f1a40fc6588c9719422ffc4678c8b14fe2b945758f2d129a1d442b1822918321d6c48d840d07563a1c22b87cd17fe316c1ad8ac917c61dc463686791f6e31f23adc7b519421f345ff87c1192e233c6458a7f15ca2b9c79e8ec1137e41447ca878d19d614cc618826b0ef2156448d8c5b07be1d6c1ad82af0c2e012c2c6503f8f82540c3da90352ac61f343c68845109632a464a8bfd119e322453f8ae515ce2bac7968f3d129a399498990c3045208dc81f8c2f12362ff45bb8b3118b20f7c1ad8f851cc2451c0fc84732b8d40fe3da88cf19121f0464a8a7f15d625343e68bfd081a3a1c1d58457207e31ec48d8c5906b62b247db8be0a07f19e46358771220540d66538cb5108a32ba819ccb721ae1ed46544fef881a5bf2577caef194d3f3656a8acd152235e473c8cfb30913d9e62c8b77176e2cc461796332171350e6a185a89ecb211c5da4f638bb6259453791ac9e9360b4088868718de0e3c46d811b07aa3234a7686b7082e167413489c09b6f0eac12b8db707513b0e37486f12df11bee071800d24d11bde37b86fb12d12296c888ec31c051fb62a987c10b2a164430187ec878f35842b78593078e22943c44131919e318c0988c251b321f043e388c92b7904c60358c59119e0ec47a48af313e24e5c6e88f8f17e609ac09881da9e93233c63188d32f6d3d0e62b8c6118ba233c62a8a7f15ca3cb4bff8c5720ee2fcc6308c0d1cca233462d4f2f857e125c15f8257075a0afc12b86df1b5a194c3b34f078d6e5312782c56f19ea1eacb4f4eef9ac20484c77866e9dc35c1c9a24d259a4a346a759c6873059010e13e80429cbf32f46318c9f196e659c60344d19d6a1344abd4947928e26ac5784181a9d2558c70498f3030251bc1ad8e5f0d7a533461394ab18da12b47ac87f50d2258da72fcc2b1916578c7828ed49c1338246128bef185e30c4aae930b015d38267049633095a58fcb0c96fe9c13558cb2d840115e61fd44f88ec118b632847978bfe9bff0dec25691c719ed37d6bfd97d69b9f1b0c4ae4d6b98fa5b6c6b54dbf8fea54a26afc8512c1534ee31993089a2b201498e4cfd84c23d2266ecbdd01ba319a5b8cdf502212ab63db8dfe952f01346064a739e0e4b12535cae515e641144ad47a58d6e18ccc8387dd242d0c864928c2d18621cc42ba81370f4a29b4190842f087630bc48c8c3913562bc454690b32b0230a24d5cdeb1b421d3c46f853323ad0c8653683d50f4a30942ba8bd316b62c545cd8c31185a222c09b829508463024237873103f65a1467b8ae515ce2bac79689e7243212144a6874f274608cc5148ebd09fa27544eb8321138a24d414585191cba632a3d2d0550aea30b44d58919187204dc2118c09184a) (ReplayFast.packedGroup 6 0x11477c87c116960604bff8dc902a233f43fa8d8111ae04449638a969b031fd462a8115266d060603581812c3632226a2cc9100d6235cbff975929ad33f66188c5b2c7e3064bf68bfe822b12b4b17811511f52a0e054811b008a13940c58c7311d3319c63687f503a51d6e054862d0dda1acc3ad971111d25dac6578ca714f30dec85f48e99df2046cbac8f011c111d6e0228eb7183e4de40e9418b917601ac46b97ff057651d20a8c56f2a625f8c0a897f727fd04e6ba694ba815332dc65880a915ca3cb41e28c2102722324c8d8c072262327c3e0875a82730f1461080a915be32c409c8c070f9a062caac8e1909ca30e464f8f0b06f61cc4ca789e0831704e4c8c8c0682730f146108cb1196e02a45728ec11e5a44c464f84e5125a32dc8028f011872062c66a8139195113965418d44878b02a456f8a1d15ce121479e8ae51e5a2f2c5a28b8b196232dc0228dd1180e23a464f87f31a822ed43ce83c5197a33f49899023083e08a411682370a321704754811105aa578c44a861d09ca18fcc2c94d3038d139665e87310fe62f2c5a28b8b18ea5c144b588c30f6a01ac64993fd0dde42821e2cb45119604440228cb101522b9c2428cb711d2327c6a082d31192324c5da85a51716167c5e582d7215a3744603879d071e2b7c50e84e50d6618fc8d3908312425cb41e28a7899fb32dc7558c6291d33adc474863f09ca3512474c7c11ba2301c0548ae51d8232c465b88e9195233546cc8c3891d331d46e88eb700a22fac3e095312d351d6e47484e4815302a463a84e50eb633f46a2cfbf125a10a469bc0510fd933f66588cb70152139465e87f518ea2f2c5a28045193e20e453f8f8719261ac436686cb1e16301c3ce86550a661a347ff8a811bd634dc55a8d3d1a824494af188951fa22584031861d18c6273451e85a70022351421a974729411d6e05484e50eb62a0e3e08cfc8eb702a463a8cb1196e139465e8c9f107229fc7c38c930d624bfc32a80f90d1a6492272cc7509ca1d6c541991b180d2a0e6548cb1008a32dc4908c631506333464f87f3244a3c7c6104ccd8f82154c46181550cb52a0e6318cb7179a30843f697e48eb731d42728045196e32c45f5991b180e1d6c0288a83184224843f697e518c52a0e6548cb7180e1e5c6588045119624846318a8307ee07ec6cc87c1193e1fcc44b9763156e115c796931b1d0d1d6e65b835b3239139663a87b51962011449084e52ab2644cc8f44e5996e301c2728c632896366464f94471841139665b9433180e318c64290f31842511c64f8add2e6610ba054ccb1015213943ad88e98c7e23a4c8d8ccd193e24846588cb70fe632a46038797008a318c53c92251842232c1e28110999b646c474863f12425fd453cc8cb1dd523a60228cb7196218fc4748c9f2aa62b7482792291d9e15bc0a897e30c2619d2474d91b180e23a46109447323923a6bff953a8eb732dc9868cbc89cb32c465b930d220502a631f80a90f6a01aa054ccb10f82327c65b87f30c7e01149fe8f19197a1f3460380a918721ed4654947d229d02a631f8c9f196e1fcc3c687b5195202a461088cb022224841e2c40d180e5a449fe8c930e6232dc3f98bcb168a2e2c6318fd1156e2acc79690a10ea21b9c841822914f202aa054cc07193e158c6f58ab512425fca022c1cf01ae0114642975f008a073c06b8c85119e333483b875b11b6246c62980a9185243344748d992ff902a60e7804518a60f145fb83df20ee0d6c06b8c85015231f21e2c1cf008a035cbac8c53190a2f6c6e883e103f6233c63b86b7182211bc1db84a11e9101166c088db078a24b4666887b00890f160228ccd0eb623a4860842d09ca360402290c1084610b446790770d022f8c5ee8bd10fea1ba41e248e9ad3223a27a1d0cd1e3501166c08045039e333406b88db1f52512c81c891b1e86605a81cc8db125a43d4c6c4fa9ae82546a022cd81199a41dc06b804517fe301c4678bf91f522fbc866983a9f531ba43fa8681179e5ffc5f683c586f61e92054c7f51f5101161e280450152233c6c0907720aa40e43fa867918d940e602280a9119e0f1482a8d810152233c81c88db0cf22344c5b50559b0241dc46d81cf199a2b74a2597ff07aa540c82a9967182642545cb8b571832464431986b7320e16943ce835b11be2b945738adf15d63cb479e8a1d129a3e1435093130c3e287c060935f163d415664390a92fce1e9464b43c5808a02a446784ef1b023e3c1e286b727b50f1683b8d8111a20f12272c68117a50f161ad84ef022257cc22f8aeb129a437c83c8bd2815336042779790808b13bc6c088db2c3a360427788db125a33343ad804509c6139400d93b3078a2b72022cccd10861d6c8668d8120ee13bc46d88d10f061e1495880a9022215a4144804508be36d482a944b2a322b9457589e7129a437ccad5055839e3c6a6c0cccd01ae440c82a8d8112264334c175151ad3250726c0c0d7220641546668cbd219a554c06b8ccd1242318cc8d8c07219a41dc0288cb115ba10348c687ed2fe236048a7c8cb0221440e46788c9197941560e780d720aa653c31990e79226324282ad0551226439c666907701ae32c461c991b2fe2301c39887f30f3a5afc61090f3affe6362873cccd01ae512c4898c753236439c1c788cb2695439ea9d90d79d6e308282acccd039e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc44b0895d139a24ec28c8bb50fd2212c16c48ab900a5cd2448c96112ba281c4aa94b508f520de5b688e3197920ce81695f50799166e074865a89cf1ccc0bb90ad2312166c676425784ae24b206bc0d72a0640bc9459238895f41ac1a2418191f2060447d42f19dae218c2578fc284af02b403297470f1a1ed40358921198640440a882570fa20bc4759806b09de0e3c2738bb3190e32545fd8b73165a65544268ef711f2115c5798af115ea558452a8ec11b42290c79e80cf1a462c6c350869f224a194487b85192159139e0358de3100a655c5fe8c8916622edc5bb88df22e62b7c50e84c78d42201446f8adf1af22b9452a88f911fa473442981c919da28dc26385c10a7216a2263d8190ca202d48c442f19682301464e8cb51922329c57788790c5a1cbc5798af115ea3cb452a8ec1143e645c5218f3d30c6618469186510d421a7c89f82370a3e17cc05b92d084af019405697470f6a01ac49081512022330c3c695032c76327465a8caf1922329c43c9481322e2bca0a8d8a310661bb46fb8de3191102b60be80ad06ee02a412b815100a2019426382f1291a420c80884e70e2331bc8188c6c89cf035c84184e711f1131e054825702fa1c446398c91194e3efc3168413098d1c46054901104ae054403280d70e2223a4637471181ae139c47c86870e2120ce3768c8c89cf2bc46d097c71e563aca263cc05196a307c6579639186d095e0be84990f82107cba1958f1c8a1d8c3b082570aa2151c2468a8300e9126646a8e6e86f32f9462e8c331cfe31fa178c7c12a61062e7958c7c83034454093417d815224b205ed05918c902a64658e6f0f8223ac05487c11d6e014478d8567327502a646587c1106e231c12782f13262126475b80eb2ac2024c1bc84e71e3601443e0993b1d9e15ac9598883068e006c9b2817c80cb019405488c7017a1f0403280a903021d8c11480f9180e32f4b8284c71842062c5f583f10b3a2a5a0c5c0a901f232f43e0876304523be40c58f011731131e05e80650f8206043b085510ec6095c2638ef92ffe4bcca8a957e898f02f403280a901f2554a0c0c0bd00ca02a407c8c751c8a2084b88953a81f31f0427288211065019605e87c101f230840c085531f7e6394032883b0b2a3e7431394a2830302f407c8c210f8238acaa940f9aa0a247c65e80bd01f24eb45f5972506f6131c7f193fd1e0a01aa07cc91f197a03e461c837b030103e67df85530f824fb42ca88ab110d02f66038c9f017a308407c8ca90f2622446318cbf123e2b0c65e8c9f067e4d5265fc891017a308405488c71cbd22469a980bd184224940548cb701f232a46038c9f0472130c4698c928987130c53f43c584720fac2378e5526aa2bf4572881107020dfc4f38f4525c103e66038c9f017a30841e28c631122247c65e80f918ea5c146968c392a763f24a4540f9817a30841e28c631122247c65e846f180e0fac64f8239197e32c419f80f90e62292a65fc0bd158723549a548918152231c49683c58f6a0f142b7892512425c44c9e43c58f6a6494c8f40bd817a0f14bff8703123e10ec65e43c5817a5ffcc8f40bd817a318c64f8ca90e5e301c5618c3904d60f7c4488beb078a642c7c18fdb13e232f450b891f27be32da1e2ccbf193e32a439780bd158630e4603826b18c60f7c44880510f26232c46a83c511ae2db21e2ccbd193e1cbc1e281372a1e1f1c4d58533151a33942c84cbf993e32a439780bd158630e4603826b18c60f7caa9889198c610944488f7d1e3e232c9fe924102212b0e20680bd19fa3df205eccbf017915762ef858c817b02f46038c9f0aba24844928ac300a232dc0548ca911a632f4402872f0f26324c5b68a7f3032485c572853327fa3b0432a8b790ef21b8c2ac85df1fd502f66038c9f0aba24844928ac317d632dc65e8805015213bc654872f0f2632fc05e8a8d1b4226ac46f806b2d2132fe4908cbd124a32dc6548c9f180e09841358c391dd63eec6498e8712e329fc11484c3b04a2b9205ec661193e1cbc60387930ef23d5c2fd885111a632f43978bcb168a2e2c6498b6d14fe60645728ae90a2e3cb42af8dc7145e28cc1168937141e25141c580c1017a0e1c26181f10dde25c2561c925196e248465e8805083e230c3308ca90e5e1e4c5a28b8b325a517c07d8fa918ea4ff4b488f191a962784c0c8ae50ef23d5c29c8f2d0bf6371c2af8229045a28bc7548937071604422aecca9180e647c2ae826104d630e47dd924f2915157664f8ca90e5e647c49280a9124232f465b88051f52401445b8a1d1a961f446428c070f262f2c5c587791eae15742ad88511dd6324c8418b6d14fe641c350981915ca17040608f2d0b522b0c65f8a3ca00b321491689e118ea4e5cca74fa9900a32a45408adf1eba404c2998c9319b201aa775c9251c13234c0544d9b8442366a6c0c0f51b6d351613583d90472280c8bf4cfd923e231c0544a9791aa0442541c0eb2ac129ce5018a8c8eb71d9c32a82290d621672332ca731139131e492891918c6435c48c891f07ae11bc26386652196154c114970515f9131e23783d7123e1f0465881812e0a238c57e8ae50452287c39b876319522284914948a8303474423783d7098d0546541863f0eb63514541875b0152011477c8f0102a255746158c2511ae4b1c08841518152046c541863f0eb6) (ReplayFast.packedGroup 6 0x24fc4a0898f12f6273410e8995a4ce038a37dcda108ca238c0d08b030ba200b41b389fd06fa474c7b6894312c2263c4bd89cd0df6571435e89948c87065c2328ded06fa0e846d088db11c61ac406786592bfd065e1b389fd1bda3684232837d1606238c81d89530ba2190c31f81970d862d1c7b883a1005a250c4b0897b139a051437d4b47832e27f46d0846503de40ec4a988e3160617441b386c3005e25844e68f290d2a26bc32186b11bda0df45228f45052a3bec7229134832f07bc1c78e271e1a2d1c6d08b03100a11944718953207627f40cb4f0d9b4200e458187f1100a119447186b10c8618fc6f6837d191e326c7ce87d68c8736841b380391faa2cf40f78c7125d227144c4864319763c3423288e3160627f46f6837d1df63f0c1d0864501b22654522821d08993f567868da103de2c0c402895308ca40ec47189fd168e3f5463a8efb032f3f0c0cb95891e52083c93a89c89f8700bc6d08b03100a119447185d112a640ec1b389fd06fa250c4b08b01131e26bc4e68a45047e3ca40618fc29fab2d1c0178da11606201423288e30ba2254c81d836713fa37b41be864325d225844c489c5135e3ca44ca839d07e608fc0068fc3841e57224cacda10c8611944718b0313fa0df432280d9148a05ec0e48994968f368423281ef11c62c0c2e8895320760d9c4fe8ded06fa0e3c7b883a107aa0fcc1fa802d034246d44a1896112ba263c4bd89cd0df6191406c8a45132a127c10e8b8b2a6a3f545a38ca8843b12e425d821d31392656b318de9132a0872786cda108ca00e40f788e3160617444a9903b06ce27f46f6837d0d1e499c361982118ea2c845b3894312c225744bd89cd1df619247b883a107ea1bea324cda108ca238c3618b030ba20d9c4fe837d0c923c327c1d1a12cc53ca6232837d089a562419391a09e1b2c045224e5f98d21af46434cef8e5e31e25a4cb83167a33ba541d0e31949192634a9117041e56220f7cda108ca35c446d88cf1b421194471803920fe07bc1ea83dd07de0fd4615904317ba135c874867f0c2107be4678da108ca238c6f6837d073a033c46d91dd202100e601c864903de368458189191506201488f8c8696030c14a108f448073192401c8da108ca236c41b452f8a5e192601c88cf00ca637c01c88cf00ca19243db8e091bda11941be83728c9307bc01c88cf193e38246f68deb08ca0df4654806b0e5e195432483729507447c64641ef9bda36840f788c307aa2c0c6a787f115051a4e035901083df00e46d084650f761f0c3d480651cbe238c786903b119a414201cc1ef1b422c0c3f880390f761a4c541c2290ec51a4e6d0846511c61ac43498ded06fa46c201ccda108ca35c40f780391506249462a4a839b422c0c47fc8d3026d07be6d0846511fe1d0cace951f1ae207ba4cac08302f523fe47f88db11ea640c02648ff9b4211946b88c8711a6547a349c6930a5e3684232892528f11a4e01c8da111b60e3c21a988c8a5f368423298f4856f2494646403993fa36841be8cf7094e39543f896631bd20b3434988ff0e8604dc01c82b70a5e31ac035872f1fc6319a297c8ff1bda2b6c47a838f086a65746d0837d1caa1ac43498ded08ca1f241b9c8c30cb20f5481042b789de1ebc43491b7225a14bc039983d066a0dcc15b8adc91ff368467b837d13fa129c90e8e550ba20d9c6f481971bda23fc6b189611a9e598c4d7820f1df608fa47fc69307aa0fac47f8f2917f523fe34983d52ef91a4e6d08e5513fa129c6f4819719ee1744b31837d243a0d9c6f68465132a00b405a896112ba25644d789cd12f2262454188ff19f21a4c7b883ed01c64db4322817b010608745224693841e1a4c11f48ff98de394cc1646939caa065c253838f086a0a54af0962f218e4684509808310aa35e40bd869311fd2a0e6d08cf71caa17444fe84a71bd2065c1be921d06ce11946f69663211e26561ce83a107d60fb4017820f305a258467c8a8286cf37b46d0846506fa00e45d3836717862c045d18f8319ee39545a487f10d622efc67c8bb30cb2033c1ce83a107d608a44ca8b929f07447ca5e4b4996022e8c01c8ba706ce2f0c0518ded1b42236c47a8cf71caa1fc43588b491726196406789db1dbe2e6a5a4c4a700f601e403b80570146014c02a846515b60fac5d98d4f0452432c8a197cd1d222ee2580c367178624946d08bbf08ca35c481d8749a2a62eba1b3cded08ca0df47e180cf00ae014c03c807b00aa01dc7c197cb074208cc5a48b0113fa368458188e31cf60d9c3a48a4511a62ebc34a911713925712802d03d142d3f8e34a8a449f8700e45d38da123f13ea68ee88e29f0700e45d38ded1b4211941be8f83175e2c0c47187f10d6219647cec0cf074208a4bb74f839b42447a01ccda100713d163a491989dd71b0c6d24e7f8cba2c5c8744e09919e3824467891f197a39fc03286b1124a318c77583d5085a108c5f58c2103f611bc46b8fdb076d3ad62a28eb50cb53bae467977d00c939fe46780652f76233c7044e5f919e003c03287c3001d39160328c0707e632ea6b9c4632b8934b62c685950ade003a096ccf51ac20794096455d99b2195432d8b7900a2024403a85670ab933f6a0496b699cb35cc44f4cbf8f56003a5ccc5190a7d2c6e870853c8bf3157c2f985f90d3d2b0e39a838913c12a0e4d7823e91d3)) (q (ReplayFast.packedGroup 6 0x33c68a8ba31ad203d47a54d699176028403d807900ee015c051805300aa2e3cc7e97cb1ac2053407f8ad7130e051a4cac8bb014a26543c687a10f3e2efc5d998fd25de1d8cbba841d08161fc4415954f17462e6c5e39393173d26563418995178e0eb4541c45709222e8c80296ac932b015403d805700f2014c03b97cd117e2b3c6d083ad08ae39ec470903b17661fc48a18bbe8d071a0c54189952e8e2f0c68ac6850d162e9ca2f8b8e932b1a0c5d18d1517860fe44ca8bb313422efc40d912f1e7245ba4d0c0a5014e1e844d08b4304522b543b18f3d1ad1265668a8bc31746231c5e380a5014e05343cf8ad51e7a26548cb8bbe932b02945d18d1517860fe4050879f0d0626540a64d159746231c5418bc7014a01ec03c807700ae014c053805508762efc6f48d6d2f96201444f8ab51b42345453f8def973e235c5d74d6d918e2f1c5418295087635b26f4c8c7178e2a0c21d8bbf052a1e745d98d6daffe2e3c0288d6c9b9f222c3ce8bb31adb3b3c672c68117552db626a83ca968f33945a14a83972e0a5446688d515062f2a580c8d5173d2a0e0268b9e93431e844d08b4293b722fc4d0cd6d22e11f6625087d8932b2b546d882af131309848db48a787d624845d146838d06229c4b7c3f907fa0fcc5d18b8f172e1a14a2f8ba68d071a0c453c7b517851f667438b9a8faf231c5e346838f561e3414a80a501421f6456a8db130de0abc8b887d704c208a45cd88a717561a0c3d992e3171d229e2b7878b0ce604aca1247d980aa015c03b807900f6014c3d591bf2f951f5e3d5878d052a61bc8b882290fae1e341d684570fb120de66d8dd52d591f6646a88cd173e234c4638bcb07062ebc5e384b7117e47dc6d247d787621e343d5829530de1ecc5d58f4b01ea35846f78cf48f6719ec3418ba701ea2e3a37dccbd29d66182325c0652401192605c83f327a1191604886588b03348c1328e050bf6157a10ec41b12dd0196032821d0b021914c8987b717d65564b3f46458b02019432298d1193d1916032991b043a32dc654878f0e5e19142c0863f00ca2d145c58cbd100a19246498b6d329e420c2619173242e33ac28c81c70422386451198c11871192610e86450b02019470486550cb215142a7991f0652192403a836b125919263e6842d0652013c07488a700e9191610e80650b0218663e695588b036464032421d843a01943e498db118508760328925123e38942c0892518c62fac0fd8c210c32382432c80cf043a3eb230cc06517d65eec61c837b123e32f44928c6308de0fb40fd864b1962222c14a8b4517162f2c6498b6d0c92191441b83b715fa036c5748aeb095212ac4a684fd1cd6196c1af93c90a6627544eb89651a26186440089a08c9701944928c63123e32f44698b6d0c962fac2c081fb18420fb4bdd846f076e23547ed464b923e01944928e248c93033c322c91f16da01944928c63197a160461097bb16c230e22c0d34300c9087603297bb13b630e205cc38f03de04343228295017200bc1b389fd1b4211941be8d711606238c18285d112862c044c78a45043a1604006820f2b6919166d08e3c843b368423288e3017227f4b318de9041e1a542c040dd9b42119447186cd1b422c0c23288e30ba202e4182802f06ce27f41be894312ba25844c789ad139a013414a8b01148a087406e8581001a083c2258451097605ea2c0c0b91b422c0c182846511c617441b3802f12c227344ae89ad1286263c4fe837d047e39ecae280c302f6020c0e48f82843b001c03e8009047e35c473d98be828b1a2c5ee40dd81723684581830508ca238c2e8802f06ce19246e740b99bda0df423283a1005a3dc40cb836713fa368458188e30ba206840a28743017208744a18813131e25ec06e83f5148a1f642258451039202d44ca817a81bb0d9c0cb8da108ca238c58185d11bda0df41d0802d028a1d0c0d0821d102602e40f7803913fa32ec06e8c35148a12dc32540dd86fa00e405c8367032e368423288e3160617446f683a1005a05143a181a1043a204c54187f10b0219145f380dd1e7631c22c0c1ef007232ec1b381971b4211944718b030ba237b41be83a1005a05143a181a1043a204c05c87f10c863dc41ea84a707d65cfc60185811949191609a83b103de00e465d8da108ca238c58185d11bda0df41d0802d03420d9c10e8d1313f219147b8464b8fb2598a10ecded06fa11941d08da111c6192c6f6837d08ca0e844fe8da116060bec22880b5243a072447181a11ee208741fa80e312ea26246b8817a843b00e410e8c708c8b3bec201421d8c86368458187f11e72051205ccded06fa11941d08da111c606843588b03019e3dc401c836713fa191405c86fb05f6487422881c90d2a05ec4c6897904391bee05c864503421ac42e880cf005a250c4bd821d81c60fd43eb41459bda0df423283a11b42238c0d0802d1ee2087432280b90df6051407146fb9b4211944718b030ba207bc1b389fd06fa25d44bd89891286474c17d921d193e114425d869502f508766f6837d08ca0e846d088e303422c0c2e8802d1ee200e41b38a45043a0fd40698b83193649acb10421d86fa29146d08b03026e1f446f684650742238c0d085d10c8600b47b8819703de00e41b389fd071e1bec64d8b73193e204c1f9955f05f648748da87b308a2325405a873b0e72) (ReplayFast.packedGroup 6 0x1f62364c0f917860fe4445807700f2015403d805300ae0aac5dc82951b622b54bae4693972e03e45e183f911b601dc03c805500f6014c02b82ab17721e6405280a1014e0abc8b8826504521a4c12189ad154a1b246b48a191e7a22746bf8f848d9303e41538bc28d2703e45e183f9106e115c153c3a70353102c997418d81f22f0c1fc807700f2015403d805300ae0aac5dc8799014a028c05393a915aa2b644ed8f3d1b62253411c889d1f0a06a4b5684fb108a116440b84c9141e2aa207cc18d178e293403b807900aa01ec029805705562ee40c68bc7123e2efc3cb829511ea21348898ab31af20a9c5d980ad0d9203e45d783ff8dda5902153c07700f2015403d805300ae0aac5dc818d178e247c5df884d0f2e444c5598d79156e3b044df82950e861cbc7018ec904c22e6c1538b97114e61ba153d1e1093e23ea0c6c3ff137e0a9c0c68bbf00ee01e402a807b00a6015c1558bb90d262f2c439cde31f7e2eca349c8f5297a1adc1ff89bf054e06345df807700f2015403d805300ae0aac5dc8797014e3efcbe588050d264e2a153c2a7172e01dc03c805500f6014c02b82ab177206345df8797014a02841ea840d055e1f661358b9a8d270634341c8cd00890ffe0c68bbf00ee01e402a807b00a6015c1558bb90f2e02940538ab7113a011419dc84d119a2f2a153c18d177e0a9c5d987c100ee01e402a807b00a6015c1558bb90f2e0cec11483ff156e2af44df894d03522e6c7df83d50826190e5d185ab88de5ab21ffcbbf014a029c78e889e867706345df82a717661f0403b807900aa01ec029805705562ee43cb80a5014e266c4de89bf0c862adc5cf889d11aa0112153c07700f2015403d805300ae0aac5dc8797014a029c11c88050b56371a0c6c18d10e506a603b807900aa01ec029805705562ee405280a107b262920c6c18d07aa29b20c6c3ff172e0aac14a82a72d5a4b0c22b845f093e2e7c0c68b9b095a24645e5418d9d0e024c8f08db504420a3cb3795b30676115446b81a903190a9e1ff8b9700ee01e402a807b00a6015c1558bb9014a028450b8a13137e35e4341878d0f262ecc48c8bcb0d2636641148b9b04d60a9a349c07700f2015403d805300ae0aac5dc90cb2f9a36647318b9a8d0726fc5cb807700f2015403d805300ae0aac5dc80a501420abc135951717350ffe03b807900aa01ec029805705562ee414a838f07d611bcb568a17137e0ffcbe5879330dd0ffe23783eb2d5a28546d088db055639543588ccb0d250ee648d8bca86cf151432a42ab80aa01ec02b807900a601dc34197cd014a029c1b3822907725f2c39883ff17861e7c1558bbf0fe634042d5cdeb31750aae1558bc707720ffc5e183670452015402b807700f201ec02997cb0f3e276c1fc892317450aae02a805700ee01e403d805307725f2c1ff8bc30f3e0d9c11486832f9a0294050931315022a246bc89c322e20aac1ea83e707f209845cd8ba3079623ac24f84d717962c149da8bbe87ff1a0c02a805700ee01e403d805307725f2c1b382292f9a0ffc2d5879d177e247c5e38ba9123e2f1c492843b17461f645cb45ab80aa01ec02b807900a601dcbe680a5014e45c44de89bf1bd62adc9898bc7123e2efc02287f311310ffe02a807b00ae01e402980770d065f341dc97cb0e620d9c11480a5014e0ffc3c687af177e01143f985ab1131266e1ff917090e724945d143b9852a0d9c1dc89a113362f0c3d590610f0e600c4399777248a04ac339499b8f56266a4d0c7ab045226845e1899ba8962e9ca79899a93432efc3d587a1014a02843c3878304c2210c15597392225266e33c8baa91d70294050917105560f541f383f904c22e6c5b68ba2877315bc5d5944b0cf22e9a1b3c05500f6015c03c805300ee1a0cbe683b9172e0d9c5e188eb178e26844cd8bb294a324745d149a187e608e43cf896d1bf645c24cdc05500f6015c03c805300ee1a0cbe6836717860ee45cb83f311d62f1c4cd8bbf0f4e1d942a98f4a9337029405387a10fea2d1a475c36717860ee45cb83f313421e344cd8bbf00aa01ec02b807900a601dc34197cd0f5623aa4d0c9a1177e266e1f9805500f6015c03c805300ee266cbe582390f3e276a4d0c3f300aa01ec02b807900a601dc34197cd0f422684475c07b00f201dc02b805300aa5f2c8868dfb22610d9e1b38bc7123e2efc34183b9172e015403d805700f2014c03b97cd1bd22adc796913117661ea44754a4d92262f2a3d9c91301590d9e34183b9172e015403d805700f2014c03b97cd0f661f645d189250d06015403d805700f2014c03b97cd014a029c5df804511362ad46d08367204e37ba3ecc46f07d62944b5647b380f601e403b805700a61fc45268ba887731a0c3d98bc307720eac1d683d5083e109422b8ba3171e5ab43ec8a19178e3cf421d8de9177d0ee63d98bc3052a033c6b68b8f00a21f641dc8dcf883e2b721dcc683178e10ec5df8de9157a253455b89bf130a029405080a317460fdc0a396ad2586115c7438b9b0772373c15747d98f662f0c341891f119638245df8b9f174637a41fb8abd129a4b0c6b487d89c131244a524de980aa01ec02b807900a601dcbe6888b008a0294053889b22261fc43f9878d0ec62eca6b6c7b32ffe2f0a6b4c45709225ab45d147b38f660fe44cacd1517451ece4ca87b31756))) (q (q (ReplayFast.packedGroup 6 0x31349338c4081431e343b08cc480f7323448f8c8e80f307fc9ac901480ef3c5c2328ae513ce5f4202bc50b05920b2c13e93a680ab1a0463b405380a62e3c0538bc301425d645c9405399ca029c5e180a1172601542168b8f00a62f1c44782d080a702845c980a7178601542118b97082e2e6c1bd842d171e0f540298ba308de16ac50b8a1513ce36841ce8e53019e3ea45d34055814e2f0c0508e171725014e0538bc3077206345e380a11726029c5e1842900a624945df4053814e2f0c03b807900aa01ec0298057014621cc5dc418d814e24845e140a587ae5a72051c0a11726029c5e18a8b031a02845c980a71786029405183d5084610b42148417172e2e3c5d18b9b095a0dec27d8a1713e234749668bab04c2354a0c6c0a717862f2c0c68913178d06360c68ba3297a1adc13280a7178602845c983d508462e5c7cf85aa84cb029c5e180a115162e4a0c6cbcb014e246c5e140a780aa015c03b807900f6014c19d97cb014e1e445db867f175615bc3c68d87265d029e02a805700ee01e403d805306765f2c0c688bf159e2b346d08d03014e2efc32197cd04ca235c4658693175d099602a805700ee01e403d805306765f2cbe68da104ca09841748b9b031a2e7c7d28ee5174652f44918693a6822f1a321c18d117e2b34681826504c20ba45cd88d5119a2e7c7728bca814f063402a805700ee01e403d805306765f2c45f8ad51e7a0294053889f0fe620143eb8bba8677063403d807900ee015c02980550e922efc3218bb90f2a1a4c5dd8ce115aa3cf419d91128d271d245df807700f2015403d805300ae190c5dc879504ca098405280a7108a2c4c68846438d262e3c32188178ade3bba349c0a117261f1434486928e9302845c987bf0d0a1a4e9c08ba684cb09945db80a1172635649224643975619eca258ba689931e6c3f9923684cb02845c9864304ca1f2c3a4864317461a4c5e582e91736063405280a315b2253427d84a109911d260c68685117e2e9c3c8938117651a4e1748b9b031a12b49618a131af24d14731874884cb205c5e38bbf0f2a2e8c1748b9b0d26128413248179176236c4984643831a02940538643173e205c5df879519c22b5479e889d109a23445e547d986e21f62321c643178e20dc0c680a117260294053879519c22b3c56a80b91e7a2e5c44f87f1100a2ecc3e292328c87248c48b8bbf0c862f2a44cc255074d1a4e1748b9b031a1a4a41bcbbf102f02845c983710d162e3c3ecc4271e8d190e0c680a5014e190a349d54d1baa4b0a321c84d0f2a35d467042e985d202845c9868b0cfe2e3c2518baa89ff15141e8cb791d690ba60508b930cfe2eac99782ab82464e9433990ff0c1e1352103c409287906360508b9307aa06345d183fb07c62e3c5cd867f040e2eaa153c2550d9106361ea80a1172634545cb83f507ba2e3c5cd867f0d0a2eac5d381231b26338c02785671efd03e61b5827b14bd028607c8bc312de063403b807900aa01ec029805705562ee407c8bc30f320a9c5e388bf15b225341748857177602845d196ad08be2c02050c18d00ee01e402a807b00a6015c1558bb905d2215c5dd80a5014203e45e18799054e2f1c45f8ad51b620abc1358b9b07a2101c5cb864916010f461e88b8f00ee01e402a807b00a6015c1558bb9014a028407c8bc30f320a9c5e388bf15aa36c4157826b1736098456b898713b608a405193c5173e19245cb83cb079e03fc0a380cf09fd0f4603b807900aa01ec029805705562ee405280a101f22f0c3cc82a7178e22fc56a8db1055e09ac5cd826115b2253405183d109f62e8c2088643175619745978b970c922e7a321c18d01f22f0c03b807900aa01ec029805705562ee43cc88bf159a35e46fe83d180ee01e402a807b00a6015c1558bb9014a028407c8bc30f320a9c5e388bf15aa36c4157826b1736098456c894d093e0f4492242e981f22f0c33f82e887a319741e88643172d0ba65d5807700f2015403d805300ae0aac5dc80a5014203e45e18799031a22fc56a8db1055e09ac5cd8f610dce098454889db045219bc33885590ace15ac0958ba502522d945dd82e9044d0a9e03b807900aa01ec029805705562ee407c8bc30f320a9c6d8933c854f03e45e18693172e01dc03c805500f6014c02b82ab17721e64541807700f2015403d805300ae0aac5dc80a5014203e45e18799055e09ac5cd917104520a9a364c49129911a4e0c68295009a09964658b9e83531e6445f418d979606345df81a9122a2f1a0d4c0f9178606345df8bcb00ee01e402a807b00a6015c1558bb90f3206a413288be835306345df8bcb01f22f0c0d4826587f229420d4c265172e2b644a68ad51b622f2c03b807900aa01ec029805705562ee407c8bc30f32029405080a3055e09841358b9b1dce2e8c27d849f03520f2a132cad9129a06345df8bcb01f22f0c1f985ab14a106365e5807700f2015403d805300ae0aac5dc80f917861e640c68bc704ca2e5c32484c991a22e7a132c0f917860e3c4ca80f9178606345e3807700f2015403d805300ae0aac5dc8799014a028405180a707f233844ed8ad515b23cf46d8894d1f0a0abcb5684fb100a0994135845f0486132450489a8831b2f2c0c689171745063607c8bc311b601dc03c805500f6014c02b82ab17721e6405280a107f2063436482af0d26) (ReplayFast.packedGroup 6 0x2945c1803f00823ecc1fd83f9169e2d4ca2b87488013002403f8b66810302945c1803f007a22fc56a8acd1522340c9ce8a0480ff02943494009814a2e0c46d8b63000e2d5c07d8b6b007e00f402087171f662dcc0f78acd1a0600245ad807da6563a242568b5f11a22e2a004c0a51706010401f8fb316e607bc56a8a911b620dcc4ff800716ae020403f803b001201f41038b530f320abc1568a0506aa22d439b824316f626a44d788cd11aa271451d8b8b2342129c22f844a8e2f2d8c5c183fb07c62d3c5ad97d92a3a43fa1b9c0a5170600fc0208ec11bb20dcc5b987911c090dce0038b57014a2e0c0f783fb07f20f8c5a78b5316b609543b841ef814a2e0c005d787117d001e0528b8306e62e2c4678b6f000e1e545bf891d122a2d8c5c386b707de39545728dd90e2d001e1b98b8b014a2e0c0038b6307de22fc56a8a91140a1cdc4668b7a800f1f5c02983731716233c5b78917170e1adc48e8b7f0102002c004807d000e2bec5678ad51b42290c0f78a9120263c1c813904d140a202c8f18943116642aa3ebc0a5170603ec5b588bf0d160f741f98b4f16b60aac5a947498d0a2d9a349c68517050dce0528b8306e62d8c34983f507ba0fcc5a78b5b16a603ec1558b6a8d270dcc5b1803f00821a4c5bf8923170e1c5c5678ad501ba2a443a48b5e8e2f010401f80a517063ecc5b988bf0d0a1e349c08b668d2702945c1803f00821e54426922719c10dce020803f014a2e0c1f784ef11ea24ac1b9920513e62a446f0860686e713bc47a80a512560dcc303c8c716f50dce0528b8301f62dac01f80411bc22a4457a868b200e48345a7433b91962d7a052c03f00760cec5b983731716181c0528b7f1bc61e3c7018b87152a24844e189f516c651b43af8b531c322d6a052c60706e60cec5b9891f124a2d8c5c38b8b007e00ec02080a51c0a2a544e189f528da1d7c5a98edf16b5029601e878d0f262d4c4619759082e2d3c5ad81fb095a0292303c37317160cec5b9803f00822d5c3038b7f124a2d8c349885716f61c5c70287931ba22d4a38bcb8b0ed600fc01e8a95152227d457a88d516be3a549ad8b6f1b3e2d6a349c72f007e01043be8a9115ea3cd447c86930221181e1b98b8b06762dcc01f8de3109a380c5c38a911242232c57a8b631e6a2d7a1b9c33b16e600fc02088cf122624645b78b8716fe1e3cad58a7e867700fc01d833b16a60dcc5ab86071716233c489891912362dbc5c38b7f16c61adc3cb83eb2e563952303c37306762d4c01f804111ea181c38b8925021a2dfc088884d0f2e1dec5488af511f21a4e37686928e2f23d401f8041021a044438b87499bc223545bd471796ae2d8c5c38a8d1b42395435b869391ae2dba303c37316ae0cec5a9803f0076010448f892116fe2d8c426879707d61dec6978eae86e70cec5a9803f00820dcc5c3891f122624844658b7f17162d8c5af884d0f2e253c79a437386762d4c01f803b007a0dcc5c5891912362dfc5b187971d6e2d3c1fb8eaf13761f046a58d031b3228149ce8b5a86e71dac1b98b6f00d64e5c5a7860711823efa303c03f007a01044618d9907aa107c5ad8b63095a0f044f989f11522285c6f09213152e2dea1b9c03f007a1bb41b988c31b320f5420f8b5b16c612b47704373807e01043c687bb16fe2134788433b86765aec5ab433b81f62dac85b8b8706762e2c3b5837316ce01ac5b786bd0c0e41245b14607a16e2e1c01e8d0913ca2d6a1b9d0b7170e1f0c01e88c313ca41241ea8b5b240a2d8c1bd8d0913de11bc3588ded06e50cee07d8b6b0f8625445a790b7170e00ec01e88cf12362dbc5b186b703f65aec5ab8e5507da2b944c28687028e47545b340fb807a010407d8b6f0c660cec3038b8b23461ba43358a591b42244c48c891b170e2dfc5b186b70f2e39545a98dd116ad190e9028b568c0f0cec07d8b6f0c6600fc01e80410df219ac52e8a911bc22dec3038b830f2a1e445bf8b7310363ce48b44607808200fc07d8b6f0c6600f437c866b14ba2a446f08a5b15e629645218da10102002c004800715f63c4c5bf891f170e1adc34f86a10c0e404c4718811101e06548f1460781f62dbc319803d00821be43358a5b15e629745488f1316fe247c5c3803f1bc229645218da115f60ee219dc0fb16de18cc01f803d15f6010419d8b870dd219ac52c8a5d1b42290c5488e050ef21dec39b8b7b119a2e2c42683b980a61adc80988e30d3e1a8418385c5032a204a19dc67f1706247c5bf80fb16de18cc330803d0082244c5c590830e2e644207dd1a3119e2e2c07d86f10676296c5798f1316fe0ee42d5c681169d0ee68678b5b124a36345b1433b919e2e2c37880fb007a010433588b70d022d3c8678b5b06762494215892116fe3efc5c38de316e50cee5c5803f007a2d8c71784ad2c2d03ee33f8b8301f61f1c5bf40fb808200fc3c683b916e638145488af5152628fc19d8b570cfe2e0c3b5803d0b5619ac34086e9169e2dbc21280fa8b5718cc5b788cf1716213474643b98cfe1f045c1433b8cfe2e0c3c6803f00822dcc7028a8d152a37ac4e187cd06762dfc5b9878d007e00ec5a9946d0ac62d8c4028921170d0cee5b9878d007e00ec3e48b5328da24945b142e984ca0b4633f8b6a84cb1eac2b78df90b16181cc7f418d870a5e0a053c283283a10247ba40a3987a)) (q (ReplayFast.packedGroup 6 0x15642b7856b02a6006c266845485c7531ca818ef285c30cf41748673068e0ba400482e105c6048438a907b02964e3a1a3c33d0cde0ba219ec2e900120b84171848f008200f408c841d117615642b785670ad60cf41a3820100ea19c40a496b704960eba1a3c8bb0cc2107409a86092e86054c3388121003613342898369124d0cf620e87150cda07fc0f3815b0a2603c449e892685c7241c171414f8ce6053c55d42e3a8be10743378ff90ce215acb5b9743123a155c314859502960ea2170c2e90232107445d833d040201d41708907123a0b8a170c48f11760b8449342e38b5615bc2be94010f9d0b861b787bd0f6200f4174945f0f1a22fc5668d7915aa2a44567800903fe08040208119083a04d4454850711460b842d586e70e2a182c1a3830d0fde3e541b182e325f10d8e1c18ffb27fa29121a3c607075d0b8e22a80210ce50b8645187bd0f6219842ac856b02a6006c17182e105220d1a19ec48f05d2107445d84c70ace15ac2c1860902be058409080f1003601d41b1824b0a260cf426c88a9124d131e3c6848f05d2517c01e88bf159a35e4337841d0dce241c007cf77001e127ca78400f915e144a004c8bb001261ec2634009883a00242fe848d05d2123c467800f0c861a4c00d88d728be1984020803d023204d4263942306d2144c24f871711a65dc433993bf0c1a03fc45f83851ced1c5e9fc80748d271c14337464382423622306d3bf117e2b346818d7915aa2a445678da125f202ec19f97053159003e46782e90cc2010401e8119083a04d445d85590ade159c00786092e86235c0a945fd8012123c45d88cf0bfa249a304c0e72d6e056a2fec8d705d2508c31388bb30f6233c1748661008200f408c841d026a17f40ad86090b1615642b38cfd02a5182631388bb30f6233c01e8119083a14cc2f2855111a64efc7ca83a9117e0eacca38acf159a08a44218deb1af21d4c9f845fd8c4e22ecc3d88cf0cc204d4bba81530ab2164c286c14b0ce5054e0298007277e22fc5678ad5159a2a446bc8d031cf2054c1c18cfb1ff612dc05d92ad0bfa003484f4153988a310cc008bf08177014c00389fd070633ec7fd84b7242a4a1c95685fd213e022405f80bb139a29147e7845305f24672004c8bb119e0ba4020803d0232107410081ff098e61ec46b86090ab215bc2b3856b00360da4286815301ce5d0c9df88bf15aa2b345488d791cf218343138d2d0bca234c458800925f11836246807504960e9a286c41d0a191826c3d86090c4e164c0a786728c13107424683a90c0f052433945ab8cea05241d444c7919e3ddc247c8c91246131c24882e90232107445d8e29074e054c0a485ab013615ac9ff977720f61814309858d0eba123a2d5c4c7083a38a40a48491074e07fc08c82e9122e010401e8715003619d42ac856f0ace141c28892b301ce093c11193bf11960d1c45f88431f99131e08c82e9122e1244020803d083a232c46383a9074e131c2d580971fee0dd40f385128b571c547fc866f01ce15642b7824f277e22fc7f98fcd2ac640fa263c09b28ee5522247c78b0f9d0dce07383a8867722ec8df948285d322eca2f8cc085a3323435e8c6e84bf2fdc3d08c7e81f7112c229819523bd01f603e8bf7168631fa03ec67b117e2fd43d08c6e808303ec02086b125fe1822020c0fb186e00f40208da508ae01f2020c11917de1e343cf804081f7124403ed4af228100f6a2f803d07ce4502020c7a1185a090c619403f80a6001c35e862d100a45cc46f8adf1af2287475284c6807b0464a2f922a8013210c67d400780822e0c16880fb001200f45b180411706001c5bb868b169e517c1b99109210d00260208b83007a2d8c07d800716ee00245668d0304be2dac3458b4f28be44243214009801201f40208b830f3e00fc5b9407d808222fc5c1403f81f6001ca258b76807b01045c1833b16b60f8c174803f007a01f2174c0411706002407d800716ee27d456c814d16e6154c174400996a601045c1800906e7001c5bb80a500820b445c1433b80822e0c12f8b6b000e2ddc3459109169d097e02091a284875dd4bb8951483df15bc91487ab10fe1e1ca0f860c81f72d9c0208692814b1ee42b78d86808303ec52b80a516d600f402081ef1716233c5b786330dd219aa0f7c00716ee2b741ea80fb14ae340c3da80a516d600fc01e80410de219ac34088b7169e0efc8678b5a81f703ec5b180a516d6001c5bb87b5324a16aa07dcadf014a2dac0038b77007e00f407d8b5b0d022d3cbff8b5706f60f5c1df89f115e607bc6c68b8a83df233c4898b6f1c622e1a07dc00716ee1ed40528b6b219e16aa052c00728662dda040c7b500ff43d40b140098d162d3a003c009000e2d5c0528b830d0a1a2c5b3945f169d00ee20d88990f7e09542478d348013001c5ab80a5170600fc0208b6300122e1c01d8b5b07c63ecc5b9807f0f1a1e543cc8b7f16a620ac12a91ab0e9101fe5b180a5170600ec5ad83e3010100ee0048b8716c6001c5ab80a5170603ec5b5803f007601fc5b981ef04862d4c3cc825f122a2dfc157ceaf1b622b545a1425f80122e1c19d80a517162e0c1218b530f3200245c38b630082129c12f86068487001c5ab807f16e600245c3825511de57320f7cb6317060f541fd83f9169e2d4c32e945728265de4497407f80122e1c5b1800716ae) (q (ReplayFast.packedGroup 6 0x121e091848714f52d9e428976096cb28cc5178d510466018c0b68642908f052c4f0475b9006200426343579902522437488cf191d0bfe2a986e719724e0432a866f16f2196c3388cbf0f8a1b8c2b38c8f0bce56cc37687671976093c4688c1d234a312c3ad812316b5085e6478a9b1a82326c4fe888b004e2cf446588c51c66312c65d8217194a2d9c30e861f16ca1fc46d687e5031e22d439e873f108e405c1ab835905fe300c62f844b056a5612423c959108d2d9e71988c51976085c6528a9b1a82326c445802711f22bd479e88950fe22d9679d8c710cf2320440b8fe896c717fc52f4b5fac622ad2423c4c70fae1824480838b15e227f422942e38d4e1a8c49a86b909b1085e4458027200e2bcc7608ee90ab22bd479e8af11536290c7ac876b108e23d46478217193653f43f98f651a8244fc94f90170b4a085417a8b5f0cde23d4445876b042e53f44658c4b004e401c5788a9b108e326c6a08c8f14862cf46408b5d0c660d8c2ff86b1257e0b8c97f8c1c842f222c013900715e63b047748f59042e32045b18c030f8a4e0433c8c7096c7401c5798ec1108e222c0138c812cd2323c3198af51e7a348cc4a8cc1200e2bc4521876b11161f4459e8ccb0d621a8434f859f12b2312c465937f1971085e2ac88f50cc2085c2a993810ce61f1433781e518061c541358605186a16346718050842f401c5788a43191e2cf463892bf234e18b434f90bf0b4a030410b85f9002628ca5afc6e7167a23244658c8f0e1e312c330855f145e190ca5c84ce96b7421c60196f118692d5e12791ce90d707e40f9886b098d2d4e50189ee969f13940564b498c1617f25a3d43718f52cbe2369838963f40a46354b1399de31ea585c49f270d00fe01f8c94940b299c5728af30d421a7c7fd8a04960324946614afb8c12131a552cc99123e3272549c5d5098d099672f82648447088c64a418d97fa378c5fd4007800e0632029c0531691204e02988129513014c84c48e980a6001c474489180a62242273c00700a6139a37bc00700a61bda541c00700a63d8a1e2c053000e0f1253ec00700a6357a535c00700a629aa537c00700a6534a0d7c00700a606ba52fc053000e4f22145c053000e0a2a52ec00725b9295e00380531c4114a602980070a512946003805324bd0c06029800706012936003805332d528fe02980071a4111f6003805308f9018602980608a6f014c00385369477014c8de495780a6001c4ab4a0f80a6001cc974a0b800e014c92e4049800e014c0244191800e014c0c84a09800e014c71a4a0580a643da4a4c053129127fe02995ba93b7001c96549a1800e3a024cdc007215d09b6029826c932b001c852493980a624e24c3c053222100ce0038053006525be00380531a8d25ae0298007250525a602980072d65259602980072d5d2586029929a92bf001c71c495d800e49ca326c00700a6193225ac0530969256e029800728d5256600380532159253e003926a928b001c02994489287001c0298a6e82cf014c00381669283014c003896a927f014c9dd493d80a64ee249dc00700a6394249bc00700a6428249ac007222d24ce00392d89223001c0298b1e920f001c0298b0a91d7014c003921e915f014c76c48a9800e014c78a48a7800e461a451c007224121f6003918890e7001c8ab4837800e014c90d47d780a6001c858478b800e2f023a4c007228d1c5e0038053213d1a4e00389408027001c009466d800e24fa321c007126d1836003805321b9182e003893a8c13001c49a4607800e014c67645fd800e014c4b445d580a6001c4b245ab800e014c4a24583800e014c4af4089800e014c044450d80a6250a283c05312c1018e029806289b3014c4ae44cf80a6344a263c05312b1123e0298bc8875f001c499438d800e014c505436980a6001c4ad4363800e014c727434780a633c2098c2e902610cf61f28bfd17f6378c60042e99d86314a171c053000e1cbc426991115e62bd47968ec1143e47c479e8d512cd20e0489f8d0c85c3014c0038b2518222fdc6298c8332d630a2132c053000e305461697e7165a315c5fd8e351939088e60b8bfd1ece329a0fad5831981054e003838c829f0f3c0fa83ca829756dc62540a394fa32a2020c7cb0b1500f665d8c4b194a326c61a872f213900863dc887c801f4bd4ad94009a8be00f42478009001e115c051800f091a046401e804105d2517c247800908fe0084bba848f05d2046401e804128be0024007848d08fe00842a882650385008622b802102961a14bf7414b88ae028e8088da512f90086a119011277e22fc5678da111c6028c6488c73194e32741c1862d212d003e20e83a705c201cc1748119083a003c12d855106e6159c29885d50b1a14341d4400f84520ba4a2f848f001240443308041007a046420e8135117600941278223044200849c7833d277e003c2ac856b02964a84b2b88cd05c5052e0a98715099e078422a400fa77e1b9c0a788bf159a35e433981490296003c7bc414fa5421364b2b814e867b15bc339963d0f1604844888714829f22ec9df87cf117e053c55d8acf15aa144c0258deb1b4236c41a496cb056230046028dc717f50086111824f05d2517c2478009202200f408c88bb004219bc2b788cd277e2474171402185c201c400482e90cc2010401e8119026a19c47fb866f0042) (ReplayFast.packedGroup 6 0x321c2db8c911bc6373c64449db90a6181a2dbc921024e319c62a89db119616da4edc05517f20fdc1f58bdd1e3e304a2dbc06528b6044451f8c2b00aa2fe462a835b04d250ec6438b290b6e322442682f11e6a2bd457c8f3d129a5f6c44e880913b516de032945b022201545fc8c5506b609a464385b7306e304a51fc05500ca2fe462a8269190e12b47e98955918e322a093c0651176049c03d8a8b185601545fc8955119604444908c5507be643cbff8d1492ab01944aa81279b5e0194648863f20222a2c6158269190e01545fc8b2919ba31540938a4d182634bc6c18c890e5e1e4c47b95f110ae28fc645845f152d34be31f805504ad33760328c9104d2321c4928c8d1bc63372323c7930c8e297266ec08119112a2e6d78a8b1922643c0328269190e3f2420c88c31912378c3e38c8c951736bc54588cb321e248470a4a8b80ca255602a88cb318d1c4e7c291192271015602a8d2f18cd015602a8cdc8d3725542fe40558d36015438986b11652223c32a8659192214cc0678a8b1912351c6468925123231540328edf009230aa6a3c269190e20146f18f5d00ca347c48d8ae719f23152545cb2919e62a2c61583d508523154024933300ca279c48c88cd15ca42cc64647139ba2304c389891f0f92249448c8c9118aa01942378e5515d625344a88bdd14523b7c09347139a5e319c3898c91111e31dc3408cdc8e271c4c62a8d0b8852385a389cdd1182609a46858c890e262bac4a68ae914ee2b9c2428ae513ce644c5ee8c8d190e201446d8b2909de11bc1f681fb125a28a427e88cd06a60d6470c8c8b008a30ac95e87311e4e34f41bd9107095608cc16c90410e92273482985f50111342e6468269190e20146e88c1316521e3c6f18065123631542378d0b15ca2b9c5758f2d13ce3b0479e894d1aa2371c7ae8b670466385cbac8e1907aa2f746159333238a28a406d853709564a7c3034d379af23632697c68719bb5d645ee47bba70a23ea389c269190e50b4646426984d23154824871304d23154492891b01591c4e1348c551242249448d84e484d30c04032891904d2304c3e08eb70e2601447cc87ba904749343b085951046390c41f48238ec216542c888231c751eee1348c131d6e5f12389c2690d37374460942698602019448c8c8d04d22f745a58bf906b61a6c61583d71226324438991e909422ae2389c46f0e4e1c4c3dd4269860201944898c910d3630ac3438c6708de246464687bb15ca279c1348e6c8f772334859469b9df22f74b8e830100ca3be448c89e51a6d0c062778b290d3632441808bf91a5e351c64687bb1aa633740238c1314a2433c6154a519cb6294447d826110864dda66ecd47191a1eec697830117f21a6c6488c891c56433c66e8c129aa7433c0934d478d3623d427797669a5f5f14277869b11ea591a66ec4ef165230ac093826b14a10c0634d8c9109de2ca4bac8bdd2d76304c1f689e51856049c1bd8049060209a466e469b8d365aec277869b1196516c6978c771bfa2be44a688bb00f62fe49ef8eb717b934be277869b11ea349685b891f02fa3cbc665469b91ea13bc34d8d21a16e247c5dd817c8d3731dc690869b191223d448f84ef02fa1fb4b9980508d3723d4609891f117601ec2778d2517f21a6c615817d1a5b3be469b4d2598ee34863408b4b17b9347646a8c8a9a2b0e0c25b97848b0b026c04b85849a2717f44da82729a1b47d42aa959495ff0f9468d477f95461fbc3bf8afe99fb124ca424cf1a31633d46b087b110e25b8a677c2d505a6297a676cc2918a6320c5fb8c7d0c2240ca672cca717c22ff4a848c58999b28c42fe4cbf983e37d4468892897972f5c5e98be110ea2f725e4c12925ed243e048966f26f5243660b8c1921865e5caf1461589c624344878614978f10946c04bc38dce19bca4c4bc1946a131a5d4c84d17512efe6928cd49777223c48f87ed174601425dcc31f12712ede3e290ee97671f148778cca90eb09ac5cf4785813621d4c9b466580e6506204acc79012a314a244cdab18fd099eaf6848916122f5c5ee8bcf04c2099c565835b0f0a116c42189db0cc92ebe4ac86a097575b0c6084ba9922601925d3c111094e2da4c544ba3999a1fb2583cba30f3a2c1a5d1cc010f26328a3b4c5550ed116fe82985bf0bd6133c3264b9fa68a3b1493d42bd8aa6179c2ef82bd23552e6e48c8104905f01bc41783111a692e5e07a840b1b6d2e4e3df8b8f88124e825c5d4a32995138e27190f8970f03dcb73807496bf09543e291aa8e4b5a2461041bb81e606ea002c795000a0a6e39b884d2cce23e45798af11d822a6c3b985f3205500163ca884d0e4a3a94002848515362b9c55a91eb11bd00163ca8b5f170e07442fe89b50b5628f4303884d20565f740028ae515ce3b046ec8f3d1d0622fc44b83b3042a0a6c139400591c2237c0d182f90b861a4426780050b4d1c963ca8af115ea368479e872511bd2e1e3ca884d11f6100457a8f3d0e4b1c9444a4b5f8e6e21345c38af5160a443c1938b5f2bc52e1e4268f3d1522225c18f8e8296db01145b64b8390865144ab14769905a1da25bfc23508ea3ef259acb451662215c59a4247848e08725bdccad18320f746184b77a77e3bca5b9c13711bd2dbe65d8c9f1aee32a25b6d86d19592dae65c8e7b19352c2e1bd94e094f70f3c1e682611615))))) (q (q (q (ReplayFast.packedGroup 6 0x314c2998c2907ba4b3c66d8c7d159a2b64681894d037a620407f8e7d023d06f662981eb1646047a0c8c5450a660dec1ee80f918f2098413e81b918fe4b3c66d8c7d159a340c0c841b9850209f43dc804f040a006c9ac815903aa50aa0cbd42f117d06467c480ff2b4201e462988cd24f63212021cc29032231ec1bd83dd01f206e402785450a9e065c03a81bd0cb2010c07441bd8a9e30a41bd83dd032e01d447681bc840b15b46e141bd8d620dec64186652f16119495d419781e6196435886df0366320c287978b08de06f20c8c37b07ba03e40dc854f18f21e440c8819700ea03cc32c86df0366320c287983f037b109c629419186f60f7407c8c790f2214cc63f92cf117e31f45678deb276220140c841b98a6631e41ee88bb0f961ee43808c7f18f631dc9678ce118fa2b3c6d08a7f0323231c641402b98520dec1ee80f918f2196c0678191009e19545bc802b238216544b385df00ea18a40cb879118f615a4021859a832f0db402783dd06f622fc6948acf159a37b4681839f04523d341628c5304c211bc3af93cf190506465fb818b8f3e08e46c2402b8cb6033c614837b07ba03e463c81350f1a062c3e587b117ee31ec589826b0472280c6a28d4d137a27bc5469025055a346c7c48ec9005607342fd869a83171e3432d80cf18520dec1ee80f918f222ec63f88bf159e2b346d08ded1af20e7c11c8bf70e0231dc53f8c830e021ee446288c7190a420cb2040f98aa6332c32d8b790d62033c9c087c50f7a2fdc63f8b43159e36846f6818b1371027645d8cc116ba02740dc8b5901f261dc5fb8c79032e248c62994f5159e37b456d8190832f31e43cf83f31906192445f8c3f159e37ac732820481f331fc04e8bf7044e314c1fc88bb19822d740dc8b5916862b3c6f68da104be2c94185865b16f2195407c86b118f2062c0de8196861731fc04e8bf7044e314c1fc88bb19822d740dc8b5916862b3c6f68deb0a66154ca398c7915b6047a0dcd2ff23fe360407a924925c62b8c32d81b90496153c03a4227917633045ae822728be2d62113c22718f222ec63f809d04be33045fb83f3237e2b3c6f5913118fa37b411c838f09de2c9418585330ea61d5c45a8807100a2334086894886170e3c32d80cf073e2354b46422791762d742088c7f013a2fdc66085531996360432d8b790d622d6406783f316862b3c6d08ded0316065c3b388cb04525a341cf41979b421ac464181971e56057a102c8d518f9062e6d692550316320a0dec767045239640c8c8cb187d057e63e811f91aa30fa07cc14d15aa36c45678ded1bd60fe445d8b5d026a330406780f516b222ac11c8adb09b60e7c1d188b508da22444038bc4813b22ec5ae8cc1082a013c19b87cb0f721f1463f8c7b18f202740de96d1023e50d40af815d04c209ec0ff80f501d2314c5ac851507de35dc7d9884f10a233342af409d861622ec660865b06160cdc3e28c790f9631fc3dc8b1318f61e343f0819118ee0a5445d8cc1164a2d7434280f516b2027427780f9190618444028a7f0986343c6758ae515ce08ec1198391143e3cf4b5a89350c7218ec4ec860906ba288cb7440f9809e105432a82bf040a03e42cd420598fe31dc5928515044e232cb4688c718fa08146f58a9b21c63d746a4902b0c76294e1198a4b838e004c5154205908a2a3455a8ee9112a156430b8fdc813b03d40678c7918fe31dc0278b2518a608141f793a919ce2b3c56a8deb1b4237b45218a9b1e7a2a446a88a7f0052320c32a82bf013a4bb428a82271eba5ad494f92511437211481597dd227e225c53781c6844f31fc3f99250813b105413d8245013a089a185c7e111762d7402784151982153c2a28075143603a413d824505820c2c1134a1b882a057493180f925d90cde3f088bb19822d7419b85908fc322ec5ae8cc101e6607450d4591809e1054164801b04fe0b1c03a854f0b2a177c32a433791762d74027841519825b4408f87e1286a057c0ae8c7b2702098413d81ff01ea31e40748c5316b215141f792090b21064645d8b5d009e105466083290e020cdc16481910036188e08f8ce68593013c20a862300ea259c2a282c704f64bb47bf42c7858e0c4416446238a9e188c2ca433784fe0b2419b83ca832322ec3808cc116ba0ca402784150322006c99d8204832322ec5ae8415009e233c6428cc106522c9446b811f03fe30fc0ae8c531fae232425380cf16b25a3464183ef0321286e20a850e8b6f1a14633405580f6439c03d88cd00a909a6b6e88e080ab16dc6468269190e201450d805517f2322c0228731149631547558ab51b4226ac78c4a4b923601ea50dc26900aa50ec64685b7923201ea176c80506b6294a15bc26124ad01ee02a82ed022204342db8c8d00f6286c5ee407b80ca09a464388bb0b6e01ec6488c8d08763224176811100aa2fe459482b718aa5424aba82f107ee28feb8486f30dea1b2c3668a9285db16dc646892505d90ade2db82b685db22ec2db807b192209a4643812718ce01545fc8c55147e304c11c83eb08de235464582ed0e62292c73d4a3f98aa019445d85b700f63244646843b1912347402a8bf904d2321c42b8fef11ee30aa2dbc88b0b6e24b40328055147e631c51f8c1300ca09a464385b71922378c64480552876222c5fc808118ee23546458a8ba91e399251fc06504d2) (ReplayFast.packedGroup 6 0x31841ef826b02223a3c7d1426d980a30dc63083df196a0d6c653826b193a1cbc5a08c1f2ada24a41bd8d31324e10d4527884f137a26ec6d884f11bd637b46a58d031432158c736839f0ef23e24730880708da145c059826c87332354626437792361ed465387c1193a1cbc3e38cb50f9a30143c688cf00aa31841ad88c106ee320c31988cd195e0114a81835d015e2adc55a8ab3157a3cb47608a9b129a3444bee826123c22e844f08751093e044421e8b2a851f08841474377919a23043e38c610f6a329c3e08c9d0e5e32d43e68c050f1a32bca81835d015e2adc55e8f2d129a1d441148e870756115c86f8fb717d10d7602297a686173c047d8806882ab3cec2a98fbf0fda617c02881552f5a197a0edc52d0ec1033611389250616089c373835d21060194066841f11861ea49d740cd83b603321aec91b044d0c2e113830b1236420a185c22706162494785430b919e0dda066c0cd2939076e113891b11a6420a066c8f52106076c2448de3293623d484180cd021a373c11342ad8d063f42113c2ad21062334113425f938e181a113c2ad210624642448159048a01541748045044e1fd412f90a91fa21cc455a8da115364cd446f425f855a015435b82270fea0ba40ac824506b60ab48418919008a3cac5738aeb1e7a253444d82050e46097c84a8eb717b6090486f425f86b60facbb241b18aa6208a0bfc7f5153a2b949734159855a0154374830b055a056485487c305d2236c308835d04be06c491990951caa2b944f38e8b13ca05fa12fc35d055a015437586ef2106246463f8b2506160564854825f05d2011411387f520262b9457389e7090a40ac2cf975917b60e64b5d9094873307ec1f69765253a25ba1aec2ad2106246463f815921521f0c18582290676089c3fa82ad21060c2c0ac90a90f8608a419d82271232011402a86eb0dde236c3088c7f04be0ba446f8b25052a2b9c5758485129a40acbee820f0b3e0bdc11f9759135226bc5ed85d50a0e07ec1a9832708e613e219dc1b10ec50566185825f052a0ab402a908312320ba439781592bb24254402878f19f211bc5728ae715be36e47968ec11e7a3d746e38e0f0bde08cc37785fd0c0e24d419d976904be344c3bc433b8a2e190c1c089e082b30c2c12f82ad00aa420c48c815904521ba419bc4c318fd090622f8f4882b30ab402a86e9071e0c2c12f872f0e860a5415680552106246417488db18fe1bbc3758159100a1e3c2618ae71e7a12145b385fd135a09040bf8e872a0e06d419b823d041e2334839433791b60bcc468849a84830ab402a86eb0dde420c48c8c7f100a0c2c12f82e90f1e1d0c46d815915ce3cf45b385fd135a2b9476084c3052a0904466822684835b6c806824086174bac1854241847a090423882f7278d0c2e156908319e605fc4668227123201143db876b052a0ba4aec90950fea11bc8598ae515ce279c4f8848507ae3a2c999837b1ac60c2c5da87e30fce1d0439e873f05ee0efc11f80b30c1226a2185c229044e0ab48418919008a015417488db0b461a442d286990e621cfc85487650ec65dcc2f2807505e608fc4d48609016623aa163c0d901be2bea156c8db119e24b416387c9055a05fc46b811105d2254418590950072285410296bc86173744163c8d702220ab40bf8383119e0ba403284a711b624b412283df021a10ec035949b272e09ac7d38a8f13e2285c46988572bd10ab615688d3044d0ab617488cf00ca235c08884a708be0ab4a4d927d15e2368405c8e7b212a5cc4a4e42ad9c32233c03288d70222236c4969351009a425213eccf300d5097e1028c7a848b08145fb422798fa081637886e900ca233c02a41d98ae23f920aec0e92d6e05720eac0f3023d06f667a856f0e12639a0dccc9f19624b3c65b41b3916a0dfc1c08753002652b20c5c3f30315057e3e586270b29047e2139454805719fc01540f9894e4c1a04ec04f084204640af92fe805722ec5ae8cc1013a00ac5ac92ff001203d432d86b118a614cc2a9854f18f203e4641819117ee53d408f8acf04523684aa796b88323013c210815fa3e63f5a08fcc791852314c1f1879f06762b3c6f58da10ea636cc08f915c81f331e407a865b0a66490c1d694b104522fdca7a879f159e37ac3a988c722b900ae614838f06f60f7407c8c7900562fdc3cf82391f7a057c641819722ba235461f810d08b24f320afcc2906f60f7407c802b17ee31e419d8acf1bd61e7c324896d02bd010e28389dc8057010c0154159990631e463f93f314fe5cea021cc2906f60f7407c8c790372064463f8cdb159e37ac3cd8533009e04d4021865902b231ec58993b10ea606cc402822904c2320c15f81bd084e4b020dcc0cf008506463e5853318520dec1ee80f918f204d40c88c7b16261e4445f8acf1bd61d4c11480430cb20e6435881b304c261f41b682bf1b4a320a0d9c3dd0f2222fc5668d0315aa2a441bd87791aee0eec7c490470bf607344cf89830bf9064632c81598d6215142a78c2906f60f7407c8c7902b201d415f81b31906143cc40842701fe343c6298d0918fe32140dc8f8c82b31ee4027854518520dec1ee80f918f20e3c0378191058e109c62981bd18fe0db41628229062a0c3412293a7040a210c4379803190a4d64256815911f607640ea8af308aa279c72c8c3e840b22c42bd8788837b)) (q (ReplayFast.packedGroup 6 0x2bdc25e84bf15121d245c6403f966200fa297c8db024f1a1c80d40d791b6049c06b89250101035e29780ef00ca236c31f80cd0a82035c12b88d516e1150649281268a5f049c077863f084724940564127a86603bc03288db0c7e1b1c2118257024d108e03288db0c7e1b1c0c481278cf20b82077c42301de342c09340d78d8e18fc46d80d6824f5d642a040ef80ca049c46b80550c5a108c07786c70a5e15b45798af11b421a1c72a8665124a31646128c570e5e5da2332d7592c3d15b62978065024e235c02a86ed08461f342b68de72cb915b603289252f921a0cb94452f8c7e049c46b80550846019446d80a501021a0c49285a0824f108c03288db0c7e04442978af10cca1a6c376856d024d1a6e0328e470d1b019404095d48ccb108c032863f0a5e2bc40668ffb2e35108ebac8dd1229903be032863f16961994492868d0d36011c02a84231e45011e077806b008e2eaa211cb4b268a2bc46d092670d0e115c5e8842311311a6e49297288d1b019431f854101de01542d086838d8e39547b58f228a83019436385408ccb236c332892c8a83150472a86871e462b7c69b8bda8ccb236c136459b91323cdc2a8848c8adb50cc035452d8c7e3c6a185c4131b910c062d2859f05a62bea0aacc5b18ba309462c8bf307062efa049c093060214b40aa86e719ea527a049c52d012650ccaa84301812631cc876859b17d215b40aa8cbd18c20c2c049852d0312307c180912f1f92615cbd48c368b37024c81b456d924a0c2a296c09318e614b4343975917d114b62b6838f012601ac0aa8df718e601ec3168ca7197a535c29690bf2ac914b6296856d86161f1c60f8d99124a38ac5cd452d86161f1c04991bb06f64342185c09318e60c0464e8155197a32d41858081194e01ac43c81510a5a1e3c03d901115e6301412b956d1e5a645c8ed4081810224b2296cdd1183e386461b837b02aa024c6398301193a329c03588790e5e01ec579862d143d0ca63978d908617024c03442bb8bb6473430340938576055465e80930616329c1948301193a249476f8c0500a21f1c29687931b32535cab688d5195e53ac8038af31e5a3b04c318f731c0d14b60aa8093124a3b7c3e38d990a5a235c6fb430b8ada0c2c602456d81262494679856c8617024c3d78329052a01442cd8c3706160f1e1e388c28bdf37c42ea8a488b370ec415dc2bb0adb024c1948b9a85772494049c15501260aec1858093065219f2185cc83065260ba15bcedd2429041629e875281270ca45f4981302aa32f4180830b065204140288c05056e327465a8ca70f1e1cbc577887915e63b0480e8ec91c06156461b82610ce619bc20993c50256539438a86051f763f747f5809329ba04a2082cd0b0652055476f8104856f055415b87cd0d550ade0aa82b711ae535a2b4c72f14e63b2215bc8d302aa32f41808c9d196a329c3c783290ad2041415b95ee8ad320e46cc868d11ae1954354801486535d64194452d82aa535a278d0ff19c6048c87484db8c1e0f3c046c1e701190ca60aa832909b610647be432989b6433c3da84db124a433c3c68419060232740aa8cbd194e2bbc19494e5272e03d49248df715c63eec7248a7a8653329c4928cb5219e1e3420c8301193a055465e93c516660984641949f114a0ca4a6044db980a0c0464e8155197a30dc2788ca704d6136c4928cb51c062a345488af510f24e5c5018c1e89b713c426d830102aa32f43e3960e89e330dcbff8c1f06f630141ec8301193a55b426d878d02aa043462684f122022354c2b44f1affe055465e810d189a136c3d788bb15e2235c6fb88f911aa2db226dcc37180a0c0464e8155324a230cbfd83d5084a307c26d8c8309e250cc65344f186f62d4c68d44db918610940aa8cbd186e0c04c9283d509b632d40868c4d180a3184bfd8c1f06f613c446b8c9089e321d49838b9f194e2624c2b44db82aa5d9a194c8d319210ade0aa88d511ae37dcbe782b729810c2e0aa892c86030554136892d06023be45f4980f206d03be3e094f301dd0c060aa826d186e5fec5cd8eb7183e0decbac8c0502aa32f4185826d18c21f0446183d5021a313446b830110ea2a7c653430ba1720c2c77c98148617329c0aa8cbd186e6054bac8eb71e023efc6028df5183e31841ea826b06f62e7c64880ef065261e2136c92520922d3a0aac30b04da4e040aa975923750556185891b1232055426d91bb1d6e32fa26dc30b04da3be45f4891911864fb43f6903689372344626435d9646376c744430b919a0c2c5f48caf193a0554653826d119e01545a08919118632d4022950312360f54630835d0846105c60f8c37206e0dec31f843d0c7218ec24d86331905126e31f837b193a32d43c79503195e1cbc5a08661091237ac54d9101212640ac6a0820f149512263c78a8d156a381c806929f08e3190c831443d8f1e1cbc52289df1f1628848fd8a8d156a1214b5a85171482403494f989714350d760aa826d12362464a818045196a327465397a71b325c7a185c26d12325d64461804512361094bd34155887a5ffc48d89192eb223341ae830b087a5ffc48d891902aa0d7221ed81506ef15bc48c866f289e35bc485959700a109b63e087c704da540c3da8ca7193a1f3465a837712365c7a136c7b5194e1f1c65a878d0f8232743e68c0506ee246c13688d5186e) (ReplayFast.packedGroup 6 0x15b402c891b04ca1b1c31f872f0af21f3430a837b070246a461984c319d608a47988907085a013c0c78b3b1ea6498a30ac007119e015431686c70d0e485c402982c84cb18b43638c95165a30b4bf38c5704ca0f5c5b0868715ca2b7c57580d913e2287c50e894d0e721cec321860b130226342fc86a10c2a070425594308c2b044c73e80ee8bf3260437586ef0c0e044c8e445798156001c46780550c5a1b1c759872f100a130c58592168adb11e4330830b0156001c46780551812305c58896d7182a48f4297c62d0d8e29fc402878f09862b945738da1242e33ac1088ec11e7a5ad41c385390a76004c321929f091228f430388450dde16a4c8344798cf230440558c2906f60c2c63d8007119e015431686c70792314c72a8ae5143e1cdc4668c7c8773305c5f688cd0f2e0d6c486430b8c7e0c2c1dc8f1a8793246c00343b9800e5664003830b00a21ed42b7891932750c2e00397ff1232246c18580a51f610c2e003891b2eb2001c48c811b0156233446788db11a2044433c8cec815702ac866830a866f4df4950430b800e02ac2968307a1b221fc440801b283e4a8a056c577079219da055c0ad000e02ac48d8059060e054c46895c082a7115c467805504823a1c114829e815b02b40a943078d0e19e40b9cef917b5054e05580591d660c2c00388cf00aa02ac066862d0d8e01649338adf143a1a844f080c102e61a7c5728f2d076238746cc878d0cf231ec5928c791c320cdc4028f5d08f22fdc11b822d0a3225640a94173800e233c02a80ab019a18b402c891b071e57641859713022213840b98306861719e458943078c5a1b1c9338adf143a1a8434f8ae51d823cb41e582610cf22c4c63d8b2518f238dc70284790986147c5b285f884fb11bc8048c59053e20143978393242d05ce20c841704f902ae0038919000e246c0b980ad119e0154363863f1c3209f42068d9901561e34114829f0482233440e429f98ba315c2618c5884fb001c467805504fa317462b8c59181a2fcc11c84c284fb60c400388cf00aa1b1c1328ae515d62534759914d08de1a1cc329463179d099680988e31caa61a48044173800e246408d84191186246c09180ad2eb2233400389190f1a233c02a862d0d8e01147ca8b73026e2b945738adf27163cb47608f3d090a287430b861f1c5a225ca86875119d60bf41328eab17fa2ffcbee8941041e1bbc350836302e605a447442659232011462c8bf318b6158c14b8d3d181a1ddc2cb8db50ab21852056cef9000e02b448d9728815b016400397310d0e27945e8982d17c22f3c4668dbf17c5016648c8007815a249400388db1ce602b400380590d0e2b145e8405980b2001c363806504ca09f402a86ed24ee04440568e550d0e2b7c46a8d790f8e433c5f0900717c5016600386c700ca099413e80550dda49dc088862d015a222c3b587af053e0c1c18591cd0bb60ee472a8adf11aa287449d81370d3e1a843ee85a50b46485c303838106fe262c321805902f10ee60038687219a2f42185c6c715e236848678e5522990c1e03286ed0d8e3bdc23790cf22990a7e05680070d8e019413e80550dda0ec414f88431dee11bc3438b3721210a7e05680070c7e462cb97427d815a001c31f806b11ae0624088827d0219099631f80ad000e2b142d041279af2287447e812711f1061e3768d79143a23f48e6809f0d42072452b4127a39a1a7c35081c90bee295a056c0070c7e02b41328127053e2bc40c38da11d664c3477c88d52f8d0a7e00380ad019a0994093806511f23acc4268ef92191061e5788da1030e1b1c08895f720920432132c7b511b624b414f8006830f001c0c382650f6e029a132c8db0c7e095a0c3c8db0c7e095c00389e5015a049e46d8578815b001c31f80ad081a385c46d8256815b236c04080ad15be35e40c3800700ca18fc03580551d661bb40938f132191049e46d8264815b061c00388db024e02b4132c92d166639ba093c0070d8e049c5b988d505de0442093c8db061624b2056c8db0c7e02b409341879c32001a077c0b5032605e206bc0451dea2dca01fc5ef0e59001e07780d7007e1f1c44580650c7e01ac02a86ed11b61b1c0c3874304da3efc1ea852f1c56635c13286ed0c5a1b1c5798af113e2368452188df24ce1a7c35083070b8a06542a0800718b22c746068a790771001e376846f095a2c445f68c171a360ee400384d88a83302472a8c248a5f3c8c46d818704da3efc07780d7007e222c1ea80650c7e01ac02a86ed0d8e14bc08890031fb6339493b838315e62f5c5f989f115fd14be3a186ed0c5a1b1c1328af11b42290c46f92670d3e1a8434383070b8a06545848bcf102613645e580078b4a001a132c8d52f6d061e07780d7030e51fc07780d7030e432407780d7030e00fc032863f00d60154376862d0e5e2494132909d02225ca49a483c591aa04da132c0ef01ae3c8c0c3c03f0f8e222c032863f00d6015446d86c7124a38ac1118265030e00b458e8b1516c22c420c3c72f0d8e1bb4c6b862d0a5e23f40c3854124ce2b9450f837b17de30943c983c48a831cbc2378475184a2fcc1bd83d90472291452e452f8d8e2bc46d084bf91aa2dca01fc0650c7e01ac02a86ed11b61b1c05682571f724cb41bd852f026a046c0c683d9007e378c426826b10ea4d345968ef711f22a3c406880b08ee))) (q (q (ReplayFast.packedGroup 6 0x1ac4277960d0a7e227c3898ab70a663cb43a888b506960e7c4d28c6a8a7f2014297442f93d2347c79e91311f0a3284402842e8a5f232c653452d994e231c650442f918e329a1e4c9130773329c003980f18d50d361bd91c885930b24c3a801a81e303c469a43478b3e1aec34f43239246558a185cacd1a0635e45678ee504c602ea167c8ad0a2508be03d838f00720434088983100aa23540328e5515d229dc47c88fd096247340039127166a0b3c0bc805f03f200fa0bcc2bb12ee262c72a8ae914ee2b7c50e8ae513ce23f425891cd08de0a7c006837f02f20e741cd86a301c608bc2df42cf813e2174650429f9caa2b7c50e88fd0962473423782bb0bfa262c49a86a101de5e2c1c081788073019446d807b08de001c76f803900d62f646139959142100e646d892d1dbe019403d846f053e033401c8111301e235409b926f06410a7e46d87cd125a3b7c2b083d500ca01ec6ca88d5270204dc6ff832080f7001c46d8c5118b2090448c8065059e314c191829f2eb23654185807a853f001c62882410f8e3164191938118ae309448c8bf30f260a7a03dc38f000e31443e383232702236c48c8f7d00ca10bc6ca88d518b62dcc03d80648647001c628891900ca236c1c78edf021a044446a8c5b06160c8c03dcadf1af2657c46b807a8647603c5b9430b91ae410a167c8db048224647be82cf0832605a167c2411232316403282050072044446d8f7d07aa30941bd82cf17e60c2c46a97b48617001c6288c5915e62bc44f88ec11b4219a462b8ccb1e721ac47c042cfaeb2605a01cc06511b60e3c21a810d00723b7c5789002853f0194026811111aa2fcc62c826b07b2019462d97951daa1b9c0668a950ce227d486d424198b2236c62e8aad18c6233c02a90430482315c14f8a7f0e5e20143c78ceb047608cc11c8ae50a662fcc4f3805511b6410c0038c51163a386470b9759184a0f545eb837b2082485c49a8b7d0b7a1362132c9e51a59090646d800718a2332c2a987c1110e4934c6e97ac809344cc02442318c1628e20bfc0b30779038601196b6815f304463c8bf732ce314a055d82d179e518c5ef405986f612b4b90400780b23acc07083b90cc20164132830b0156001c46780551ba2246c0578c59184a2c745f981cf0f2e09ac62b8eb70f820144c9d88cd0ab2011462d877b1d8205fa057c265000e0ee448d80e11ba2233c02a86ef0dd6016418580ab0c5a1b1c12088e315ca2b9c5758a551d823cf44a682cf04623adc3e080511f1e64ec2ac88cd008a3dec0578be103f6571a057c7f50c5a1b1cc2e85a50e6e02bc5f792170efa0e1c1a342318d8e001c46780550c5a09044718ae514aa0b3c13283b9123603846e8866100b20c2c0558230859f00c4016865084631b1c4718aeb129a2b9c79e87210e3e08c4616950d17f60f7c27e4231900a2c1c7c2823084830904003423197de073c5fe40e181c2234400341cf8e5e14ba070c05904ca0e3c18580ab000e233c02a86c702221a1c48d81cf100a203440582311c56038475b834481c318b45728adf1e5a295450e8e2d0d3e1a842ff81770a1a13644bd8a2701c22e64328423197a62f845eb8dd108be429c5e741cf84ca001c48d8687022202ac36381cf17a62f5c6e898b5179d073e00388cf00aa044431686c70c7e3c6456f8a1d0d4205d40bb85ff15d229dc5738f3d15ca295479699070d0e09941c78e2b0f1a38b413a82cf0462073c8c1872d113e25bc191878a859f1b1c13a85c10c3e19449c5889f01c20c8c4bc85fc84eb17ac2fb938a846309942128007119e015431f8f1915ce12145728a5512360e3c18580ab0c5a1b1c13a865101c225d44bd85d50a1a0d3416741cf8e56001c46780550c5a641c2f5861f02221b1c31f8f1915be2874350817502ee17fc5728f2d12361a1c96b81cf098e1d2451a894f19d614642d4884b126d073e00388cf00aa18fc78c8ae51e5a4b5c3a18aeb129a29541dc805904ca0e3c18580ab0c5a1b1c23383c912ea03843288519039e0a7c6a4896f2c1213e20e7c2fd04623f8430581cf14721f442d443c9a5ae253c67587510a3208c430442cf9f7e5d6462b8c95185a2b1c5fd42758a3214fc4ca8a23145628d42ea80630b52212c167880d04e90ee613283b91d6e14b21dcc52d000e233c02c830b0156015408d8679185231ec5928c79162614ba19dcbcf2c6a2fca132c00712320c2c19d80ab181209940038c1b0792246c5a583b918190f268a6833b800e246c0038919079209940558007119e015431686c70c7e1f047df83d508f23cc419d8ae51caa5ca219dc37b0616001c46780550c5a18fc4f38a1f0d0e1684745873704520cec5f144798f82046c5a588cd008a11e4612955d2fa511e61bd996d1caa11bc5728ae715fa287c79e82290e6e1d8c5ff87f12fb50f26132830b0156001c3638c2f16620f241bd8c591caa11bc1eb8b610d0e2b9c5758afd01be2f8479e894d045224645a5811b17fa571c8f4835b046a07cc25487490f8223343b180451b2d09f64668c3084cb001c467805501560c2c23c86610ada016448d82650c5a1b1c2bc8c2f1662328c62c837b14fe201413e996707ae2d84343861515ca2ba457e8bfd019e037c06c8be10e6a1ccc79689f114ee1d1c11d936105160b1c0f585f922b115e600388cf00aa02ac18584790cc2) (ReplayFast.packedGroup 6 0x1f2c16444e983fe188a264c751072e238224cc2b118cd108621087c525f50d7644b899d12710cb63e2938082d70cb456780b9192205ac21a84ef28b614720dfc055191e00ac34584a317b905ae22c8055191e0fbc1968ad9129a13dc1be8acf1bda0e740cc816b218e13d40368e5913fa2ca422594d9041e06fc05a831d22c605ec4c6898f135a14342c1823f0c362124264432d82d6015464783ef19b64ea45a18c8719122fe4a258c670cf61a2463b80a517b905ae646832d086a1c840b5432d865a31dc21a8055191e0fbc0b586e70d162f7433890ff01fe0d74615432d80aa19fc64742bd80aa00ac647416b80aa323c0b5867f18ed05ae02a8c8f188211641f784ef057a1a2c45f868517ba1e34633816b13c635e454c8c931f8221dc8c58c8906431e449c08c8682d70df402a8c8f073a033c5c48c8702d61e440528c88857b31045678acd017235e46488a99122a324a158c05522cd0ab665488cf19110a7e64388cf193d055e21380e502ad0a6610491652dda001c7f44163800e024a076c6550cb2153c076807481ab1cbc702832d1a2502a60548c39123602a461c80d5186e0ac414c8bef055a30b206ac2bd015302a461b8921015230dc48f8c3311ea0354ab988cb02c5035605488c9186d02a6158829f01aa30bc46d9593064230b414c8bef01522f4c58a8925184a3e3caba82f1152e28fca8442b1b01e0a7a0d8c91f0fd9058e6128c3905322fbc0548bd318463f6ca4b8fca81ab06c406a81b1056230cc054829900a22fbc3da816315ba30a420f8921123630243f68c37187239bc61688d50f3a2a2c61841b1856230cc14c8bef184a0d6c054805117a606c461b8d6f122630a461c88cb18463f6cca086d8857b244c61c427d922605f20d8c2990152014446d8007184e09f43d481b084fb236c054827c85630a64054891f0f5e30dc21d892515d90a660548bd30532604213ec27d12590a6614c82b12b3230e2158c299056230cc48f8c37000e309ca25891f186e001c6138299225e0c82158c8f505321edc4459559053d0a661588299053e30dc0548e170f9a37446048039119e09f46658553057a2df214cc4290532230a215d1d52f150ac614f80a917a6223cc08429f984e02a479140d5984e001c06a42998f921f0c48d89211f7102a614f80a918120a6487a8c24853f0a7c46080a918120a64612891b124a24847df8fb881530a7c46080a901ea4e5c5e38c2b185a5ffc61787c71e3e30cc1d58971186d0a6614f88c11c2e0a7c4608fbf17de0e3c14f878d185a0a6461b935532ce13a4619891909310a7e054829f11850a665f7891f185a231c6198c31008a511a054c2b1185a309c0038c37123e30cc58a89211226309461c80a9185e01ac8d4884d0e5e30acc4495730c5a4d1cbac8af315e22bd457c8bef1e5a2954760991714863cf44a6835b1a463bb47ae87530ca2380c55f86a10d3e44fc44e8809016a0a642f6851f26be478a054c0a915b90ac67df80a9984e001c61b891307aa1094604842d17de309c0038c37123e10ac0548c2d047230cc612835b056230245f78c27000e30dc48f80a9185a22ec61c88d50bf10ac66128c0918463f6c7cd904a853f15042168bef084a30242158c250bee30dc14f8c3332ce30b41ad8c2b08de0f5435b88e315ca26fc3f6804b154e512c1148c2f0f2e0ac22fbc5f711761094604842b184a10b45f7891f122630e461688c70bf330cc6188b6d288d17de47680c9819219622a0c8cf085a109446b94d486ef39547058376853f247c61b97c917de30ac58a89251186246461283d5084a30e460495730d6e15045728adf13ce35e450e8377053e08e4616429f845608a448f8c37184a2c548658c312f6e450c69a87f1031e11bc9408ef710ba0a7a1bbc46f15fa16741d188b706fe1a8434f8ef7032617dc14f427d97a609f41bb981084fb233c6158c2d000e24646198a7f15be287457384851e7a2b947968805184a2c5461791a916ce130c7ae82ad17de3744604823b046609f42f5d02b203e169450d42ad919e30ac48c8c3314fe2b9c79e8805055a30920d7cae515be27ec50e86a10d3e05d40bb85a50b46287c39f81ae8b9315c4a0a45a198e218b48714579acea62e22b6cd571269158613884a9077514fe1fc879904d622fc682932a8a5f0f8c256852d0e3238ba296caf9129a4232217c68b2d46128c5f0434b885e0d2c652442f852a0e3c27793bf085e37b4c39442f852a4efc2178c95071e13bcb06852f07d646fc5678ded1bd608e43588b3108de20441cd920f07460dfc1c08753019e068450585330cbe31aa1a5c34b123e329c35b80550a5a279c57288ff19ed14b664a834b123e329cafe8c6b08de08e41f586b122660e8a217c34b192a08e41f58295071e13bc217921915ca14fc6f68acf11c254f4296453f84720fac9078bc526aa14b6652891f194d10be2378459194e232c622434b992a0fac14a838f09de328c583834b085e329445f88ab159e329c6f688cb2c1910be6518295160e10bc654853f100a1fcc296453f8e5217241ad823907d60a542778b310a7e068c23580631456158450b8ab709f63f4419784b10e91158611c83eb1e5a279c7ec91390c9e283a29fd5c72432285a217c8cf19121adc9ec434b9946325414a8b07085e328c1ad8c95052a2c1c11c83eb071e)) (q (ReplayFast.packedGroup 6 0xe740fd81f901c50c663768d8f11f2576c43082bb106e30ea076c2bf01d90c2e1f7928885930db418c42bd938a28d416c92970fcd06fe1e7930325ed05ae267931081631e54427936a80ab05ac15e88f500aa02c449540bf817e1c5a0bfc273042a0044733416b82d61aa205bc0b702fd05ae02a8c8f016231540b583e307f230ac5fc80b1037d05ae1648c910162315402a8c8f02d6304c15e86850d1619fc6338bdd013a4bfc5fc8f2f0dba321c921814d1d320c2c615442b8816490cc9a99328177372c1c180bb001a1c5a16dc4a70a5a1c6454c42c98162315415e84a70592117c96d88fd0a5a49da15ec49905b6321c15e8c1300aa323c3458bdd06cf03d45c442db80aa323c1b385b681f70b6c07d43678162315428e8c9106ce117c7d54367857a304c3748055191e147464882c906ce2fe43cf8da50d624bfa1ddc0f529610d9e15e85f718250cbe00989ce857b02c462a816b157105161c0860a816302c464481450d55079637a939f11f1065e11c9148828b01546478145032e23d4387814503ca02c46b08c8885032b3c5668da11af20da447c419799261c3401541458dce01540588c89191e0af41408c930e2a17a41b38c87032e1e7c5fc80a50289065e02a819719220b2464785f918262ca437886831ec22b3c566832f1b4202e46bc91d32d02413462084cf0776181a1b3c2810e2a184c0588c8901364f2a140c0b119120af49508881245202c464482bd2542220402a8197192217e46098c8f190e0d9c05c8465159e386c3788bf905021a6a1b3c8f51571065e0588c890856193c63b819706ce19ea354c8cb188119ee0588c890856193c63b89170e2a15dcc774197a496222c64389171926065c4639066832f0154647879b0c9e31dc48b8c93032e255402a8c8f0bf2304c7528f6115e60f746ec86d91855193e2158661122e1c3a215c0b10d5632220cbc0b119121b9c35540b180aa323c2db80b11922231c0cb42b18eea1dec39c855e832f065c15e82b10d5230aa158c055191e17e460980b11922248c646891719161cdc649884d09de0f746ad864f17f22ecc643419780aa323c2db82b1190e1cbc02a8c8f0f2217e46098c4106fa02c464889171246324c6468efb109a0af421581971b763d846bb8233096e12e425d86f31a25193e39788450cf510ae2fc8c1300aa323c1ee83f307ea1aec61542b180aa323c2db8c41016232442fc8ccb176e4f4a058c5f91826015464782c9016231041be80b908ca1a145678c670de21b4c3c886b10856321a058c055191e17e46098b290562319c3278c9301621b4c5678ad5159a36845488d79209a027c3808c8723a614a41ddd04507751c061588c670162332a369c055191e1bc43c88ccb190d0c867fc96b681631ac432782b118ce02c464685f918260eec64986d3208a2bcc6ec83208da70c8402a8c8f16522b3c56a8acd1b422a446bc904d11be238c04f87f108ea3ce42948c868c9f53dc058c055191e16dc058829511aa193a0a0c61f0281193e02a8c8f0bf2304c1648ce115aa2a4479e8acf1b421e542778b291916344442287012bc6254c8268bb8816310d45fc80b1077730ac35482bc8163015464785f918260b246708acd1a062b545488acf1bda1e542778b2906f6335413588a916fe0eec1df8c8b190e0734327838d201a356c39c86d3128a1fc440584d90c1602c4059854d13711c4e25e931e8bf3015464785f900551c0636588011de517e62fc83b100aa323c00481448de3015464782c9117d17e661586f10bf22f7487f860f1a2d080e20397d91b16144c09582028de330ac2fc8ce317b91ba62fc8bdc8db3015464788bf0d160fcc35dcbdd05562fe2354c055191e2ccc0a24321859201541908c8e8c9f1aa46448055191e2ca446688c711aa324c6488c4105921aec32788bf159e2b545668ad91b422a446bc8d03129a38f4949809f321217544578c8d0db2321c127881b0ece155470f8bf90bae30ac3b894cb17ba484c62a46d99b4259ec294464f8d52322402a8c8f0c9e1e445fc95a3190d1aee4638c910592015464788d5188223346498c1301ba2b3c190c8bf0f1a0c82354c8cd0d521aae02a8c8f19ea00aa354cc930e1e231c46a8c410d520d9c38a46a999220b24373907d2fee30ac3c684b70d050d9e0f28d6081db0d9c076464586ce191234dc055191e1e7c3c88bf928163222341c0551e82323a33dcce1159e37ac6a88ad515223cf454d879522621fcc96787e3112e4a7cb5a96b1252d19a620888328ccb0dec94345f58f323b6c39b87a31daa49f480381d114ad169e47d83270fca1f9c39e85c30bea2f042d344cd899a6242327c055191e1e643cf8c892896321a30dc80f099d166e20d859a83bb23540ee45f980aa1a2c64745658aca37120ebc40709aa144c10181d72ced0f9e414864485930b2402a8c8f0bf22fe41fe83f907ce30ac30d85b700aa323c62a8bdd01ea1dc4a9982210c471974015461b80aa323c2fc8bf907fa2f7416483d50d0a360463346159cfe048c68b97d9284e417c33b45f980aa323c2db82c90bef0154647809d028913a639787a30a5106460c892fe859301546478c1307de0fcc1ee83f517f22f7424c80551856315464781d509d20b2464685410f721f146448c871bc6324c2f6c02b0b23048c5c88fc08a83075427485908593) (q (ReplayFast.packedGroup 6 0x4ec46a80bd0152247c48c809300ca04dc9a4413bb01e04ec25482b9216e058a254c13b124a04ec25480070cf512a609d980f11ae015403f88d5017a02a46368c6b17ea31bc66a8a8d1b4219ec1bbd02718dd04ee09d980f11ae015403f88d5017a02a47df83d50c2242dc6e88093000e2c8463694cd181e31445ec837b007211bc808891929ce2bf41bb81fb008a31bc57480db076e3c9c3fa8a77095612a417b86990e92414a308cfbf07aa603c46b805500fe235405e80a91196024c8088007164231b46358bf518a2084c637891900ca5bcc0e9995932be21d44018ef715e222dc1c2838708e60b86521851d0d3d084e8138f0f19a904ee780980f1696235c03f88d5017a02a445d8eb70276024c8088007164231b46358bf5181e31441bd8a091b7e5cdc296413b923e1eca065c07f017a019446a80a9019637fc03d40cbadee074a03fc07f2896032c46a8137045d032e03f944b0312084c49280bd0196084c17087af02762bb2170c8d50196084c48f80930c22237c56f8d790d1e1ebc09d80bd0152649448c806522ea4d1460686ed03a60dec42187a523160b82308c213123e1adc049441786f6266a109c8cb11ae024c46a804500aa084c48d81d300c9084e02a807f15ba0f54a198093019a032c46a8045027618fc05e80a9086a5764b8690130d6e50343198ae515be285455a990713ce2874b8186a106f6358c50f8417310e11bc18482131d15105e44b950d0e62316c5348bfe82db024c46a88d702da0152113c9973249062646b8054830305b404940cb9196024c03f88d50302638c48d8065124a011446b805503a61fc406587a931f10606465809311a210ec496413ba5d621eca1988d7322606245d580bd0152644c0c0809311aa015409b9013082e09845728a5b044e1edc30886330f0e156409d866a8c232354c8980bd015206040498055026e404c57289e704120dec6b18aeb129a105c5748a7713e2089c3088c7918a645745ed9053242e11bc74593492082653c01b81c1047624643a49826882f235405e80a90126015409b901315ca08245d589f11f1204ee1bd813700aa1adcc1482d118a62f6c09d83088313512c03f418180fe644c447944b017a02a4104891300ca235448f80451192060457989f117560dec20b8af9129a2bc454d89e700aa60a40c482d18c661a0450f873117c506261bd8d6318fa31fc6298bdb1a823d94256806d165e4a941928a5e80ff01fc0bcc007045d01fe03f822e822b244c049407f80fe314446a8c6d11ae015408a81791232011463787f5204e2b9c79e8eab17ea566463286812eb22f620bcc8db00fe314446a8c6d11ae015405e80a900ca4044cac934520622bc46378da1031239546074115822a0b4460788db00fe314446b8055017a02a445d90111caa2b7c6bc934502f1045605e80a905a2303c03f8c5111aa31b445d804518de0454327c8d10a590b4616892eb17e90b461688c0f087631bc3ce8c691d6e2f64381868118c90b4614a807f18a2235463680bd01520e3c16887fb2ca63a2c4f3975a85a301fc628846f017a02a41bd83df0f1a236c46a8c6d1642235c45d8c6905a214b48088e5515fa2b9c5758229046a0a8c79e894d0ec6398427e84f50fe207e42548919008a31bc3a4889a85a312b45268e5b14a22c14168407f80fe193a33dc921012501fe3da892500fd193e49280bd01520ae43278c0f06f6319446b818317ea23546368c6f1e6631a478094708c9f232c48d818904ad184e6288c0f07ae5a9459780b71452038c293d383022507060e084ab076d084e0c980b50426149c3058609131a25d407780e3095628a22ecc9130a5915d63c78f6885cf23cc15f82e708a9105e93d83bf2dde314a1e3c5e70bb21fba1e2cf0300f50dde5b0807a817b235c46880bd045f232c04941dd824e024c48f8065008a5904a979493292a654457a88a51e7a5e92093c093123e2c1c5528c950f2e2fea05ec0bd08263efc05e8925024e236c02a806502a21adc03288d501ad02f646d892d03ba01940938055017a0ec446a85750dda015403288db026e503457886b711f208bc739937285771e4c15d41dd91b624b4b1380bc824f02f4a258055024e249446a816d80ca1adc37680d6824f235402a8065078a07748098adf15ca279c05e97910f5e433c679863f076210d41e38227143a35e4c1886b702da314c319812682db2eac35b846f0bee0ddc20b8bfb18f2325c319816c882f08e4c1143c78f5e433c6798051078d077646d935103ba24b215dc9ab1ff908ae88e8e6482f3246429640bd91aa234446588d7017a05e40328093000e4044cac8065000e31b48188c6f28661f1cb798d9932c63bda0bcc8cb012602f40038c510826024c00394331f7e2c0205ec43511ae105c4658093000e019405e818318da2fd4590805520221c440bc816d2a2e303a0bcc007124a31420b6d0311caa11bc1f58adf1dee35e450e885d02f21a8434f8377057605b42d2822b0c85105e4658093000e0ae430984171401184e04980070572234449645f99dfa17aa2fbc02d005e0e8a2dbc0e30741167e0888c4a8a5b019465d451d8b4a167c57d449980561a2c0528bea86332b346bc831913c21cbc65495db1b1d0c6656c894d159a35e45678ded0c5a24d431c863b13b2190c336897b0632313c63184591d7a) (ReplayFast.packedGroup 6 0x2f67af80bc80273744019811101520e0c347822702f23e547c7815517e62c345fd8bcf17fe12840c0804518022c1c3f98d2704de34ec21e86390c76004c2448a2b1bd62a6c3a781c71769060648f891906ed0556054826b006604441c18179044e05542508fdb2ad2316c48c8b07008a56e47ab83290fe62a3431c863b13fa2a6c5da8d41203e1a7421c84b482ab3e3c019811101520e0c3478179044e346c4f789f31b422a440c0809306ee1adc48c8db302a906067ca88db123e01140938ec882f3089c15d806b030205e446382668653315c1948bf284cf024c13380072f550d160198111012640440038c5108be36cc575894d1c2e230c3e39490809300cc0498049119e015448c86b7301648ec1bc8ae506890de60548033022227c45a398230d023e9c5eb4049819a012215dcdd10302089cc0781790576247c48c88d306ef00cc7ed80650126044405483831f1e01543768ce52006416c19d4179881a23340bc42bb919a231c46982bb0125012603280331fb63e3c8458048830323340c042e381ea10944618bcd0066162492483ab2732197a0c0c42502f306040bc422f85c61ad43514227844e08bc48f97ff0e0508be11388bb045e1762174c7e519de1f8a117c22f044e4bac5fb82e92ffe2f6a174cc53123e31fc019811106b6650c168c8c900a90aee032803300aa1adc37684ae8547024c35b8f8f015200cc08894ed0676195c6d942678126001c01981112b624592113d7ff04ce089c3814267affe024c11780330222314c5ed8add044e0f54206892d0152233cb1a8054845f5ffc3308f1b044e5d2c113944b054602a401997ff0cc20444117891300ca3f6c4bf8af313e20de415180a9006604444bf8af30d022be44a689f12ffe19846e887b51f1e5fe4133422fa03208ba151c22f26a223340bc422faffe015434092eb17ae2f8c5e7822715ba512cc16840d17be08bc05441af8706117c3fa86b7035e2392117c03302220e0c44587f3008a3f441688ab6844f247c21d80928303247c7be4179918e24b20b6cae3121e4bda09cc0b915e104c60198e6e81af02e408a40bd86b600cc08888bb27be2b24253845f02d90126019811101520e0c96492150d8a56fa019c033124a012203fcaf314d63a32024c0490546024c0668033030201fc05e88d5008a246c032964115e63b040bc81390546024c019891b11aa012403f8065019a59045788da1026241341bb80d70d621b2c35b805509ca0a8c04988d5009201fc019891b00ca0334b208af11b4204c44a9837715e627c44f38181017a02a41bd8f951072063450f822707b218dc31a901b1ac6042426c83bf04c6182a06bc2a301262354024807f0066246c03280cd2c822bc46d0837709ca035a019c181017a04c4019804900fe23546298c5b18b201ec049891f18ba5bfc5488af512262ec40324181830208ba151c8d51192015401980491242314c319807f18b2316c17480bd015204c41bd8913217e01920c0c131006601fc685807a826306044928049006601fc60681310302015448f8093000e00cc628807f18b2235462d89190f8e019442b81d3270204da0c0c033009201fc46a80bd0302317462d8c59181a232c04987f51ba204c4b7f825f00a90606490891b05463aa415d825503023c2c02a42bb81262354024807f019a246c032964115e236841bb841f0576230a1bbc00711aa235c636837718cd0aee05e807f0092024c06688d512361e3402280652c822bcc76094bb083e58b47df87808547024c003807f265a1394607425fa81a2a32111c25f05b105e602495d882db17640494033917600cc32740cb800e0452019c22f09de032c57989f102da00cc46a980f026d00ce46a8137000e02f4054804900fe235c5908c6b030600cc607804922d905b627780cb02772bc4a068188819701fc05e804911aa0334bdb404980fe235405e80a9027605b448f89190126019409b84a90092315cb7a84ad0802235c5c040498952235409d816d123e024c09b891900ca01fc05e80a9009231649a481888093032c46a816d1232019403f80492c8612a40bc813b123e024c09b80bd1f2a02a442b826b0f26316cb1f89ab07be27bc57883c122365922024c4a902f2235409d816d123e024c09b891900ca032c03f8f950446012462d82bb17e50126111816d123e024c0bc88d5027604dc03f80bd123201940658f95015212b447b979f080223ecb1b8b0d0d622bcc57885c30caa01247968da1153614cc470913d0fca1d540d1820f13fd088e0b6891f012612a40bc88d5027604dc03f80bd123201940658f9518b2088c5fe9633080223ec3588af315e22be432a92ff1e5a26ac4a6853317c21d541518dcc895324940b6417991aa04ec0b6891f012604dc003807f1232019446b96f303a6319a0b6c22f11a2235409d813702f205b4065807f1f2a02f405480652f022c1c4a3417982da235402280cb027601fc05e80a902f231bc6358bf518d231445328fae82db248409d891b02d9058e80685ea819704ec0b1888f01963c2c02a88d1030323540c040cb8276058c46a888f012604dc05e89252f924d0c48c8209019606220b1c1790572314409d8c6900fe31ac46a8c6d1642235c02a8661017a02a40b1804518de29943c78dd1181e0dec21e86390c7612246f58a9b1eba352452996d882c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x429c5b08ae5000202cc0fc8bfb13ce417431c899a812b004c055801f015202540659433019a5e7401981110942233c02a8f9b0072244c04982a32aae570435b978b02362e8c8f480cf17fa2fec32d8b070e5e500a066c01f015202ac5f98013181a00e462e80cb18b209043cb80931776315c5d485688197025406680cb18a103360558095119e015408a80af803e02a40198111094200e400980070d6e31bc60791e917e902ae0198111012a233c02a88f50cc2004c00f8f9b01525f8404980072b821adc6b88ae515d6279c4f8894d015656c46078c5107ae0e740e08612815700cc01c809511ea5f8400980932b82233c02a8d7115d6253457289f113ce1f34acc801f1f3602a40888e1712a20f5489b8d4f04820e7411484a1259a39f483c80cf04c203fc1a4865b30b619ca04ac0130066044408680950072186204ac01f00663f6c0098111021a5d64055806b012a0a6469096148157007c0098033022202a4032810d2eb208247ed8f9b153d025601c80330026472c00f806502223f6c7cd806b00aa1bb4ad38af9129a59acc53884d0e5e18b494a401f802600cc0888e19021a032c00f8095015650cc63540ab803e02bc18380af0156025400980330222305c62c83c908b203345f081fb07da3864ae38df32c1902be04a801f0066019405795db019a004c60b803900660444a688a17142a279c05c8093111e01443f6960c815f007c01c8fc919e619f2055c0950072004c0198ca319e602acaf080648157007c01c8033119e0cdc3378671122615dc095809300362164a0340958156386400980950ed602bc01980932b8200e400f94e3119e015435b8d7115ca2bac760894d2c26138c066986513821cbc3c78ceb0a662de432d84d1234a1564c2640cd9ba6007a057c03904c9025600f888f012902ae3b58039002600cc6378e192a4e2fd43cb8913007200cc4669000803f004c019801f015601ac0c180af019a3be4bac994a819b19e405781350066007c055806b0306004c0b99759329902be00f8f1a81573d0c00fce19003d016625390d4803f00e400980330222016400f90cf023602ac02288cf00aa244c04980af182e2ff41e483eb16aa3252057c093019a004c01c811b083204bc7df80ae825f1adc01981111b662b7c50e8ae71e7a2b94796878d0c6617fc350869f1c5a05d40bb812f06fa287c39c873b0c16190c53e8fdf26521362097c6b700262fb43e08c153066130c2e085191221049e4ac822e8157004c055401f80b2004c00f80ab981a01ec04980959226011200fc09500265b0c04a820500b202ac00f983a815700e4019811100ca56448698ba6803f025402c80330222233c02a8633301e1a045f0801f17bd025601c8013006604446088bdb18a62fdc63f845921be285cc0789e715b631e202cc0450072004c0198111119e0154866944b3062244c04995d92b821adc17780af15d62534c328059306a303202cc033022200e400982ef15d62534ae0805917da437c5e84059802600ccae0803902220bbc57298310d0202aa01cc91900660444009810d00ca247c0498007006604440098039181e314405c84a7142a2bc45b48a991bfa1b9c0ac8059043100e601c8cf30072644c0328033123e024c6ca8126807300cc48f80930026246403280952f923b7c0548f9b0412049c7ad8039226d049e0098033022203345d581391f95031e05c95c2812b2464022c1310027004c2128a6d0026011478f82e2808b004c1139759084a3efc0bc8f95023600cc088806b00aa0114003862d0126244c03286ed213a02a470a81dd04c2478424f867901290116113806b00aa004c21288c30f1a5d647df8179008a046c019811118a240046348a6517ea244c03286ed240502f60ac9085009323240494047919e0152009c0131ba25cc4009838f0092247cc07804704cd01260248051002605e405e81b104f902f67c780a90066044404980bd119e0154a76833b0546084c62d40bd89ca05f2024cf8f0152004c0bc82270066044462c8be12c122ff40248ca32e460f246b58d251259012648f83b8802705e411380330222004c62c8c9517c20124054960907c237445fe80bd123e024c09b93952c6a0ab205ecca1008a328cc5997a08093089c0098be11ba210341138c9518b205e4019811117fa0124049813708be09a41ad8a631ef901261138bfd02f2328462c891f008a328c05e97a28027089c0bc8f95006604440248055002618fc00386b30c5a024c48f8045025e103470c81bf024e031c105930323c2127c0f18913118613ac032831b0dda551494a8af315e20e2c7788f2d148638b48d3869f02ea147c2f98b48825f37440248055002618b40bc80a9044e3e540198111070622e44fa89e11502287c55b80070126247c0228051024e5b7cb7096c11f161fcc44a8fed0e9d01260bc82270066044446788c900ca37440498f7d026e0f5420680a91fb601241c18f5b230257a46d08857151e4c74b934013844e05e47ca80330d1e004c6e881551b321e343e3812f1226024ca8186b702a623945728aeb1e5a2534c3287510e9e08a42998e8729b62df2097c179008a103434782271f2a00cc03286ed2a8a2bcc76087750ee609842ac8d5523c2648c0f187150cde04bc0b64155881a05e46368c5117b231a45fa8345123e011463787f31fa2) (ReplayFast.packedGroup 6 0xfec5f5401580022cf46258cad02ee05bc28e40138a5a22fca5b8791093232a2003c12319c643fc30784d507990006000891b00260004003842320920002003c0130072001c00089250029001e00084130f6a24840039091014e095a003c0011242024c003801f18ca01940198111181e043405c828315e23a8472040398026007c01c80132fd6000201cc0a90002005400f806b030601940198111123e024c8418007163e427200ac9210029007e00089212866249400ac093000e330a009c0010072249400980650092016400f807b083e2484a2f84e5118601443c68081002a02ac8f08db5008a098409582850cde2f0c05794948157007c000945f00a213542808a850ad61814ab086731fd63f74abb4045800224840498de3165a213400f818d083e230c3c691e11b6a098409582850cde1b9c47c949315e62bc457a88d31d823cf402a8d230282011200ac07b0102007c000945f00a2248449284e500b201945988ca3192a2ff400a849f23c236d409582850cde02ac7ca80af91a61c5404d8605051e3faca6540ab8066044425d80011242024c402841f11861e344d580af156a347c573968114c238f44b5885310e50056000892500b2328c03d89210126139464a88050102107c461878d00ca00cc05589ab15e202bc68f8ae714fe015400a88d30dce5dfa057c001083e230c3c6801f28be01443a8874f045214cca658e870caa177c280858d072a36d2055cc951946024c0328f9511a601540a891e514fd0206000807b083e230c3c6892500b22484272945f2036024c00f8065006604440548383096e02046518c9517fa20141f291811b4226ac53f8f95012b234c02a408180ca00cc08880a9096e0e0c000892500b201ec49084e528be406c049801f01020634426993e810301940198111015212dc1c18001124a016403d841f11861e3449084e528be406c00f8c01193209ac57f89f313e22a445798e050d1a15645e1407b803e04c202cc00112420202024c01300ca0004019804915ba10a420f8b708093004c00089250092000413693f28093248400040458d6e290c6d080330222298471e84d91ae224d4350843f21f6256201cc661000200e420989251c2e3efc56e89211236230c04980650f1a012402a8059023601140c64059800224842098fbf15ba246c0328093124a1a04b0f40498002104c7df80330222385c56e891b021a230c9cb801502da16147f88d9b029d011604982050066044431986b7008a21344298b31192a201453f940d15be2bc450e8dfd0d4220dc0bb844510fa485a022ce8d03a62bcc5788805101a202c7608a43165a3254b348d23040a00cc08886330d6e2eba01cc205000200cc08880a90072246c03284b711fa2bc46d08001124a64944908093123600cc87a87cd1e02538ca57939708ae35c402a40398002007c4908001124a02a401c980f1236024c019811100ca406c084833d056d00e6000803302222b7448d841f0219007e68580008027246c000c0950002314c057981680030004bac8013012a00cc088801f11760124296804508b202a42508bdb00f628a2009c01f015201141eb8033022201644f880390026025445d80490a5a233caec80550942000414a8f9b1d9a18cc1de810f015602bc5f0891301261adc9b3859d075e287a057d759000102ae00099131176012429688cd0066044400f80a9094201141eb805913e2233c02a86331d9a081422c89e70bee00e404a95d917c606bc08a40598066044445d80490a5a233c02a804508b22b946b881148093007c05480450066044422c8059142e2b945798b231d2a2a6438e88e30092015202cc095000202f404a8059003e02a402283d7002600cc7cd89f10222485407f845913ce0e7406780011ff62c3c57c842d129a2c8c0f5815a80b30114055801f01520f5c019811108b2279c25089f100263e6c1ce80b70bee025402c897f15e22be44a68b2f015e3c6c31f899b0c6a1ccc85140af803e02a402283d70066044422c897f15f2253459181eb13ce27c40098f9b242a03fc1ce80cf034e0002055c0ab0002025463c86812eb22f7a055c01f015200cc08880af1ff602ac57940af812a02f400040ab803e02a402283d7002600cc7cd89f124f609844f380af022211642508001012a3fec5878af90156253493240af803e02a402283d70066044422c84a1000202540098f9b040a25fc5798af115f23b1c4f380b9129a098404984f5069202ac5d98f1a81571f0c0198111085a0b0c1148f70808b004c04a80012eb22eaa000c045015e0004a258033022200e40098095003e576405480ab181a2fcc62b83d916aa0452055c0390026025400f95d901525e740658c1517da02ac08a40cb8072004c04a80330222007c46795d901525e7425080551f36116406589a3159613d45fb824517f62c341ac83530c66244c04998670d6e3f14a2091730e6a139a065c033022201ee06b8a148003000401c8013012a00cc088801f2bb2305c62c960917fa431c1e4970e800300e400980950066044400f88cf2bb20154057863f01521dac48980932aae48ec35b807b0c666024bce82a308f20002057c045119e01544898093000e02bc62840ab803e02a401981110942004cae082ec8003007c05480132f3a00cc08884a11f3600e445d95c10d6e35c48ca83c5076e)) (q (ReplayFast.packedGroup 6 0x12e025886f23160992025c8cd0302305c0258c150f22011c15780c5183e04dc08440c5808e1c34606804b055e245460c8181182e30543c896d71622306c861970b19b635dc74f8acf15aa2b341068deb15363cf4b5a8d0300b62ed46a0901f1d5608f42d289a9136227142ea860904e60b640ba84a50c760e1c05b810b01890abe3868433030107162528175089e113427a84f705ea0b5c45b838b03da071428e86a6806f1cdc01b94668097012c0c098771b4d04260aa8ef280970604015870f090e06043868c0d18361c540288bed00960fbc60b82af04c209ac6048123021219ca38ac04f0a051c3e24381810e1a1c3c1f78715117e306c2438c1715aa3cf4548871d0c2e16342ac8ee9119a306238ecbed03021c346068c1b24622334861471583021f1493085950bbe332c6d3470f8302154c6d3470d83021c3c386891d0a0609943428c0f0e2a121ca59804f0e3a245c2a987c510451c7613281810e1a247460d85030d0a303c7e0870f0e2a121ca598365009e305c67083d5008e3054b6b8917183e055453f84c319d62b9411485331d8250e416082611c0a15642c6900f2f811c5e7748dbd151a3b046f58a4315362adc3a887e31a82407c89f88970b4a071c10780608e2b0294a2583e129651c460528c168e1b2474386443983021a1421c470fa88a135c445818104ca1c3c2d08c150e2a1c4445f4715808e2b3c48b8da114fe307a387c18109ae07bc60b870f19c21c4628183d521d11c3e445870d808e2b3c48b8da1183e055446695368e134a84095952a8e0b0e3c1fa856901722fa2381c62d24b6499a1efccd103ba0f7c11346e383c605e4191873725291b4e2a186270b151856144874a868319741a097d880c30c74030405b80ba016a012c0250c2916063c9858080070dfc00145858b0a1b4a121c7ab048500163fa80048d1f1a3c37147018d1e2362370c68f0e2916ee34786e081fb1a3c2dd405581fa01522d8c5b100a91b5636a8054830b061402a46d78dae015236dc6db00a91bc638480548dd31c1402a45b58b6a0152332c88b02b5018617a8a6e80b7016c030422b8f3a08aa30ac40b0c29085e46482168b0300442c04003800628ea284c3dd0cc9015e284805685174b5c145408b8f72022a36cd68112d51b4ec2b90928d8b1adc8bc41bd837a43c203bc37d00ed1aee56881a68d6b12bc73c412f825e01aa129c7bf04a50d1e31683468d5f01cc67e42c7805a0b1a355c40b1cfd1aa63e58e108d3754840bc4537806214da34cc02f12ad14163e2850482671ee4099468d8062282a341c02f13fd19f601889948cf725f40d3466989aa19a232fc7b922a1195e3dc8e3e8c9f101cb3b46198f8a5d5a20ac7cb30e90f3e20a83ce82a7054c035461190de4dda2fbc6dd1bb90c161828f448bb32094c6145c3a442069a2d0d85303011626c50818c8b0b61140d34569ad56167a281cad303011406aaf817289cf59940c144e5aa6a14b2268d5cf0a59122e24581e2896b4ef40d344afa0d214b2254cb8502e512666678182890f335c0c04479a36a089a21ec54723850f3e09193f6811b4e9404683ce88771abc02a43ef88660fbc1fa8bd72112104c251802a88733ce46074433981a0fec5e890890826128c1324431983e069c1f78c60879f048c20a83ce885b558c0e0817903c605cc803966d1a8110a63ca8774884b07040bc82270f2e0dda211c21522c50116b5b804487970f2c203840f021903767fd80dd15e1000600091ae883f00042d042ff80020bfa20cc00116f5104e0008cc8881b00045ad43e1800261aa1ecc00116dd0d5e000835687af00045b542178002085a1e4c001108d0f1600095ae8783000424341f5800207d20a5c0010295014e0008052807b000401e40a1800202821dec0011d61009e000802687730004afd43b780024b4a1d5c0011a310e5600098fc86f30004aad4377800263ea1acc00131990d4e0009850868b00048cd433d8002521a19dc00130810ca60009622860f0004b6242ef80025baa176c0012ca10b8e000950a85770004aa042b78002331a156c00129f90a8e000850285330004ad642838002555213ec001086109b600094c2811f0004047426980023e42133c001229509960008b5884af00045ae4245800238ca120c0010865089e0008c028433000459e42098002317a102c001125d078e0008cac83bb000461a41c1800232ca0d8c001124d06be000892a834f000465c418d800232020c1c00118e106060008c1c82fb00045f34179800232920b9c001193505b600087ce82b7000466241079722134c08341598002233483241558d6e307a0a9c001013a2d720a8c26f201a3ecc2fd8866827300042778cc92b8236947cd8791188655a46168b852b4a3a241db80cf01fe07acc404131994e1adcacd412f8002128c7f4411ba77e54f208ac0011972313464e988b180904466d088cf00aa57046b8410f8c66485a084c56b09c60f4a072c8bf01af1e44a9040cd926a49c2065d12f005502f600093eb186a631462f40af8002233c02a8c810c660d5c65c907f0d3d02ae7968562815304dc809409380023b046ec88bf31f502065c28791085d01ee0008cb9195a326c6018c1d204e33a4732406b80023302032c0011fd1016600094be809314cc75d404581ca50aa01cc001126100ce2d58ab0803f) (ReplayFast.packedGroup 6 0x69c72a8ae914ee1cb417f825686430c8412181db0e390c8611e8173034e0934465859f02960df40c082551e5e5734a07924283b7092419081db049a08f40b983ab17260f4e10688c5034d0eae02387f10653154c32a93d716f23cbc2ae80730d1d0936049806483b7095c049c23d02e6024c0c181db049a2e5c190c18105c30df41b9424d8126060c121823d02e61fc479c820483b7090c0a588cb11a206ba049c243047a05cc31f806b102e076c049824991a2052a049c63f00d6048c2518093289a0602049c22702f208240f1837d0e2a09a42cf81a709c224541e981c104c21e5c1ad8845084a024c54a8a17156e270c44e82a90e560e4c27e41db8a5a1fc411e81730c7e01ac40b800102f2090c45a81e304920a4437388f915e63b040ed824d2d6e5f042ac856b1bc20b840ee837b04d6060475c822685c3128c32e83d3021a0ca42cf424d902e05e42a38567087a1d8467182270f1a3b240ee41db80d6205c130824d1bc21564be0854703b614c2148c3210ce10936130878d0f8a3d6414886e709d5092629687f1047a05cc31f806b102e05e40f1824904c208843b187670f1a15f47ac86e70755092611e81730fe218fc035881709e205e412181e304921ef41024249841614b445b8219049a1d843b185510492093c03a8181021a063c1bd83810b3e077409183d3093e595493e93ff0dd22bc437386b305c113c6296863f00d6090c11e817303c6200c3fc81a703821c84163820902f249f457c894d262e0f542788421882610841ef47218a5a082425384328e3b236c0d74715916e22d4224d71306e723442cf4243847a05cc3f884490e2a1c742cf814b06fa06041b981a7041a387c208806b2fb219743de82432e862c5a1b9c14b0b3e0df40c0841109221b242159899049e0dcc2a5802500d51c76465871d03ba0dec0c0823d02e6112420e92f1034e5dd4106471d8e2a1124599806a8e2b112411e81730e2a167c0a5837d082236040c04715847a05cc3f888cb0de3069c79c820c8bff1e343d385fe8d4f101c838940f17151a5e6658064889311240d3820d02fa08f40b987f10d0e3ce40c14449916e078c465859f122e14b412282d1124607045b68ea515e2290c10b87db08921a9a34ac8b70dda64e447c45ff9daa05e2275d0ff00d50cee37682d98c5a42fa11ec743067608f421942c78c7e0abea118064847b1d0c19d824504790a1e16b8052847b078c3a1833b055e0b6411e8695058e0a1a252c6f10dd2006a163c2c70bfe442435c42c78a5a07743ff87fd0e620b1c84e862b031a248c7fd820915e627c49e082270d0e02940be42c783ba0b1c42e885f0faa427410c86310c5e228c30584c71246059c104845d22510b1e10c869705a10a1e0f187f30ffa1ffc3a1833b055e0b6411e86950a5a1cc410c8179000213ac0ee8287096e2bcc5788af9252a3b044fe894d058e0e3c491820911ee1c542cc88a71146275c263845d03f21294225459985ae166238ac74d201a2572163c1dd0e620a1c579915513ce12dc94a8af90ffe1ff410c81812d2e089c38a88a3058e131c23190c51ace1d340be938704c21f6422747158e620b5c119859984de2642275c7430676078c39882d9047a0abc34a817909d6248c2cc470f87e205f22ccc1810a5a10d41049571021a129c579859905de128c0be44eb886a14b485f862b031a248c27586b98d0e05f234bc62d0d66287c94a8a67097212ec5b1869e8d2b248c1be8181086a052c31f84350bfe0194275d7d9068213ac7da8ff68bff18fc035452b8cf2063211ec743055e0cec491823c88a7290c54d84530d3a1a540934453948627f422887db05ae08ba11ec743067608f4168444f830207742099330847b1d0c19d8183047a10ce465859e856f060415b82692572089a11ec2d90a5a082421982d90a5a082425381e30ffe1ff410c823d148627f4376885d10be1f543e9852b0d72133c30381750d4e22dc229423d8e860cec4768a9b14860b642968209094e10d437681e30ffe1ff43f987310432240457c894d047a1fac09382d505ae1ae411785070882277422792ff02fa07f40fd83f7299d08f652189fd05b214b410484a70dda078c3ff873104321f6c30185ff047a1a5c229838b0712147211ec52d0dda082425389fd0c06290c21a86a1047a4a52301c8b70d3a114a093c7eb0d3e0b5c31c81268a57217442f87d30d4605d40b78a92894b13e416a835e890f290c4fe85ff02de613a227c52d0412167c25387ff0ffa1cc410c818106fa113c24389fd089653643ea86952529121e29682090866167a227c4a7066e10ce5788e94866f0df44fe8a43089653641b182d70c72256216cc743055e245419d423d8b3e0e2400a40eb948603ac2d2869e81d7290c52291a707122562056c04b119a231407580ad2fb208f409b8058847b02b4bec839481d72314466804b01d608f404c809b10fe4f2c16c423d8096233446280eb047a0b6609b9220847b24140258909047a006c3d592b0847b612c1ca40eb8fe2069c19d820d10de1844c5587a725620a243b097710a5608f400d977500ea03ac89d423d8c06247411e40ad89c621fc19b80ac855f078c0e087f302e508f6c5e87a72ee21e12106c1e30fea0702085c137263903fe07f8121077e501488240c58d162f44884802a80971c3402588c50071))) (q (q (ReplayFast.packedGroup 6 0x13e4052989f0826008c1008c2f09ca21342388fb90a021e5414c414983ba4dbc20684f90046013c2b584f10b1a181433a81490cb60f4a278c3c1067607749b7840d09f20294c4f84130046080461784e5109a11c47dc85010f2a14cc14cc8c708325e6c14c8e710e3e4b7a238d36f081a013c20986190f8a141403a85950bbe332c1e9402383ba00ac1e0833b09e214c47dc8c2f08e207749b7840d009e104c1ea901502c2008c0708655057e0bccb64849f0a8503867a980e08a8714040ee83c1313e0cec272884d0f2a2c5431f88c70caa1064bcd86d7160a1bb49c38af315e22bd48918f2d14862a6c79e96b50bf1008e1ea81dd26de10340278161082640541e0833b09e214c47dc8501185e11c4c4f84e50a8601d4b64849f0046231c32984192f364c044f540238046155a2a1c54f0a863d4cb5b454da02a048402798f1023a006c1b589670ad601d42ee85928a6311c40ee936f081a013c20983d50f8a1414c7884f9202a259ca2944f980560772278c1dd09c34dbc20684ab814a00aa238c1dd08a74dbc206841307e707541e9c68509cd0f06209840d03ba4dbc1ea87cb0fb2013c1b882cb04420f021a1c7d90f960dc41a1811d10e204ca1e0c04f03ba00ac3428c271d7e05721dcc7cb06e2026c3128d3902390cee209891d008e07749b7840d009e302458a841307aa627c19b8c370d6e00ac34288bd0cfe02946138c2f065a3f042808365100a29fc261872f15ca2b9c114823307223b0479e82c1242e4a7c13086390c760ce62388e04866f245c20943278caa33642b78cf500a216342ef86050c510a363cb8795044d09661c783f308f1094e26a859f0a5a0704422873704a642ec1538180849b40b412642538382089c3cb852d04da592c7ac424daf7a0f32075c62d094e240c5788a43068e03aa11ec7bf0bfe089a0b3c3db02f903260648166842f0f0487f41adaeea5dc4a3040c9835a032448e852c835b08f410b8092808b33642a68cd925fe178c34794a9035a093c0224093819214b40498915034d024e035823d01260324296824d04a605cc3de818103c603242968047049a024c11e817304b20a3417dc06505b3102cba186aa851b06045c7817284b3200c0c1862d041205e439b8219144229143818a4113de115c239875b04b26264032425983ba060c359862d0432089c1ef826b2d26158425585d514be6582129c047030608240f181790e6e11bc381424d847a05cc064852d0fe209340b387a7228618444378761315615ec41788b105660962126c23d02e6032429687f1071e02b40b398bd0f4e450c308886f0ec2093c14698ab067215ec458416781920f4c29640c9847a05cc064817b02cd07ce3d3906d0ec105ee032881700d5055e2a3825d0402055a0b3c09301920c840c4823d02e6024c064824d000205e40c181e30b3e059c0ee817b19f62bc46d08253034e0834363803b050505ee47a8253064d059e2cf823d02e6024c064824d06420a540f181790e6e000447a818304320ec416c82091e6a129c5798af115f2455450f89fd129a18c419388db03e6112c226817b05aa0bec16b87f70c86182c4358167136613e4379827311263d620f9c45708b25d140c0417b8c62112c22682d505f60b5c451860b13aa2a844c6835f103213e402f81f302f50c9e0d386c707710b662cf823d02e6024c064824d0642078c0bc87370002060c16c81a7041a1b1c01d818105065c4c2328ae70c6218bc77b8e85090a1bd437984b9064d0b6616c8182864f16ac0298a3d2e910c860f181790676060a126c1790192060c0f18093049a167c19d818885ff248c0d342a5844e05e40ee826b0002078c93e8a8f15e60f541f2840d1d8205f423f8ed5084a37845ab92f107521e342ac86d301cd093611381e302f21cdc00080c90306024c10c824d03ba12dc13582ff0642069c363973f1d0a33ecaf58a8f08d22be4152875b0b32228a190c9232bd61e5c0e042ff83ba08241ef8a8e849b078c04980c90306093416cc17904a7091416c82d0849b10d400088f50192060c11e81730fe2069c086820d0d8e0ee420387bd0ec215442a3848d25522e2a064c0c9034e083411e821684470c9c111421782e61fc479c41278a9a1d82079c4cb1a550326465823d02e6090c16881270b3e093411e817303c61fc434b885711ea657c57886590caa032497f80f30aaa1d74086807504a61abc0e082cd042d049e2cf824d047a05cc0f18093057e3cbc0c087f1024e05e417f8efb044d0bfe3d69792824f1b5c37682bf05e63cbc0c086b104321cdc42b892303821fdc7528af113fa290c54d8127148a1f6c2d184530c06118c3eb424d847a05cc0f1821904120bfc0d3832109c205e41268af1048a0b44465859f094e332c3588f2f057e1b7436f818105e6013422c833704a61fdc0e044e1847a512c0b9443d81ea3cbc32c432185fe069c11e8173026a0c840c083ab9e5e1a5a190c3210b3e0bfc46581a68643078c17f81a70412024c5b484a708b2285450989fd1af2112c3ea824512010bfe47a871c849b49f480384ad04cd076e09a8209017a0fdc5c98226812708f40b987f1012609340ed86971e5e1bc2121d44b02f1076e11e81730126076c358869683b7090c04981db049a0c84028823d02e60bfc30b8d5d04090bfe086859f030205f410481fb1196) (ReplayFast.packedGroup 6 0x6dc28741e98f8a4e041bd88c705a20c840dac0a50a5501c60398071081a07a43dc825d02c6025c0da840d03d202940c682bd08260d5c48b84e50382231c167c023012e06041bd8419077a426c75242cd8a02025c0e081810046106406483bd16da08fa0f4c097048a025c0bc8413122e139420681c1004606041bd81e90f8a140416881bb0c5a17dc0c142bd8c5637740c1429dad4e5a820f4c2d1012e05e4209891709ca01cc038840d02c6013c0e0802303020dec1ea825d0a023b2c0dd850b0a2218cc2a6818c836b104c48b84e5012e103404581c1004606041bd86dd0db6178c273862d0dda06d40bc81bb02e61f143b041b582c6072c2064185926a464c305416190aa276a099c13301320ee204bc02307ba012c61083d302c2138404b918e82c322f41e9840d00460f74025816302c2061401580a5065a4cb20c2c3d3012f1034209837102c600ac3e587d903aa508c75f8f4d023a088404b80e9ad6e03a4ad041618826248c0158163081a008c1ee804b1842627c5d980a5118e1404b6b84192e16232c0c2408b882610340b1816107aa022c1b8816482cf1bb404a410f821e06320b2c04f0f963b2c18a82ca82c7008c9b78167030105860b0816301160cdc41c4163919a058627281610382060410c808b0a021fc4011840d08260f540b281b503d210645b6883d077a08fc14e862d0c661bb40c694811d4a405c0528af315e22bd40bc842d1d82290c54d8f3d2d6a0bd40b1429d809e1fc411881830dae377432a80750a660dac18a8fff05960b0454087b904c2352c70181788463086431586310c5e06340528179053612246f58a9b1eba1d447b2823304624a5a11fc37b148a27844ef91fb156a2bc45408485112e3a9467d8751110a1f947b2910f046611f20f4c40d0046022c280816109ca231c0b241cb814a01aa0ddc72f109a42f20dac161004d059615680a5031a0d5c01381c1034e378c0c082190fe206d40b28deb1b42474c47088412d024134031839714563f620b2c8b314b22bc40b290451bfa0d442fe83b51462148c33541b59072069c0c087f1031e2bc44bf81ab91aa167a0c7cdeb1b4213220b0c08b004610341ee804b02c212ac99641618116008c1ee85a10096627c0b08419231a4644206802307ba012c6108b11011614043f88185086a01845828ea50766425437680a5182e380c3428a8d09ce37ac36b91b31ce101865798af115ea3cb45218a9b1e7a39c468086851eca350444b8895227e146417e81c7063a083c30e8a2300c20af20c2cb111f36302c25b912b1e125fa45798af115ea187430f8f2d143e290c54d8f3d1ce21a142928d41112e61640e382d700c10586206841307e6209a045c40d01160cb4273408b881a1f1404540e19076080424182ce8117022c206863f26de061420983d50cf21624061820108e1030e02790150242058400d80e1036a63c2045c1850e86008c206841307aa06041bd83db02fa06ec272808b06e220ac41d882d1036069c10083c10832063c0be82190fe20a540d584cd0b3e02e42328b0328860a7457896fb15ca072c16982d705aa23ec6e589e70baa181c3ef89751352287c11f88a7018616da0d5c20106e21fc428984570906228447096fb0b3e2b7c3738357053a35e40d582cd11f6006c9468000811706ec0d88821037606140f484e50826008c0c083db02fa36b41008495093e008c0c083db02fa0dec206841307aa013c3e2832d31e2139c00d8121031a0d5c315808b0dc507a6209802303020f6c0be8dad040212540c2840d07aa144c1b2801b065a139c2958121824240520ddc413122e104c48e8413081a008c0c083db02fa06ec4668619107d06ae0ff8f6f02420c5c0d581e8837710340c2802303020f6c0be85e10bca013c3e28594830b1fc420981850376245c011804b07ba069c19d81c0869323340f1433b8046012c1ee83db02fa0dec20980470136026420687c52702139c19d887f27950cee359862d009e404c5738f3d013605e408e9217069219e43b6818d0c2e15ac2c941bb830a1fc4011840d08260f5427281bb038206041bd83db02fa1f149c081b1104236b420c8b6d040223c40358299809e026c052856b02f20474287859320f60d2457086170c02226c21d841f156906ee2298185313e008c1ee936f09ca10342098dad24aa307c20c8005182e1eb402786190a0a63dc03a41858fe2104c415883b105a206c48e84e5083210343df841306e2026c011829926de0f7460f8185150e04720c2c4130402139404d809900460f54608833b15e2368446f88e110821ac422b84e70376144c276940d03090cee6fe897f093e302c240851285330f540c081a706f60f6c0be820105320f0419d86e9150e05e4000927d0e6e100457896370d6202e42cb843b030a167a1e0c49f096e144c240859e86770d5c0c688fd2df62bc422b84651b4219e42cf88df0306061435881ba85331bb40e980010f4a2a1c0c6402383ba4dbc2068023095630ba0a4cb3f0f15008e01181dd07820cec2068413029214043e2938107a505263b581dd0e863ee424986850bee309a011c1dd07a60a64299814903ba4dbc20684f9014a30bc1e0989f0826008c100833b09ca213423885010e5e3ee43ca804f162a18fc46386550bee1064bcd86d70c523ab438b429987820cec0ee936f081a)) (q (ReplayFast.packedGroup 6 0x2fc40528c44812f232c01582d10dda23e4801884303c2231c04b41e19ac233d42b7910902563a6c72b86e10252014498c40f987de30546058725021a2bcc6ec88bf0a061e4438840b797ae029462c40b38dda08242cf84a70302116480181dd01f241d45798af115f239a44f88487129a02cc05b89a30a4d03e6104844f03ba163c4f140ed841214b40c0818d0b3e0ef41be80f880df01bc076416387c2197c0ad4015802a17dc9214015918e0052080d33f0ead005646280150626236c08080f51d320eec9ab81f30452058c36b82bf0496196c299854503c200acb5b8d6103fa327cb3e990b1a0a004a0fed3bf1f2a363c70994fa83c3232c7ed4163a5fe04060b181f303fa1b5c15f82570cb615141d68101049604a43398671285615ac0f086e083fb058c32c41f583ea05b4930416391da058a06bc0d7095107d62b783270f7260120b1c1f301ee058c2fb8075002a0c4c46582d103ea5b541028cf131062b346bc809706f107d607b81630caa17dc03a8645049604b413e820510621f2c1b682c9044a0b7c16285870afe22c4444866e83e75194102416380560052080c3ad04960eb412883c4812f1bb4ab84015918e231410480c9002a058c15f8497012e070479796d507c2089c1ad86d703c614b43769016812f00540b182bf092e3a6412b831302c6005435886d7057e125c7978173077a3a64b6a8227041205f448a888b05e6232c2cf8cf10a5a129c37681fb03c6032410c81790002657c1788e912c6e2bdc22e8a770b7d005697f8015118a081200ad465077a2454104817d03f60c4c46582d1048a095c104852d0b3e129c0f180c9043233c40bc80012ae2196432297991d2258dc5788af7019e082c179845d0b4a27f454d851d002a025c1c5863b0202258a0b1c8c702c62314296416391da07d40b181dd041212b418988cb048a052c8018af313e23c820b1c1e303ba08242568163077a032410c83130dce23f45798af115f227c45218a9b129a232c168814b0b3e2e7c97f817d03f64a940fe84fb08b611748128a5f0fd20854220822e82c7231429688c703c6058c0ee820906262454415852d1196052c1689779268a2e7c1138af304d63b040bc823d087a07ccc7c824111de4aa2189c5f706260cdc1ea92431d320ea41d380f700ea09442bc431384120cdc19c822707ee05f43b880f51d320c4c92182bf1b510ce61ea833706720afc19d80f70bee01d219dcde507510ce624b96d4866f02f4a2b83df19a60822191c33f19ee32f20a7c289029d0c863768f60816f02dc071431b8dde181a18bcbe51ce22f8a18acf95043205cc0f180c902f2211438b430d843217f42478a310abe1df2180c8b7088a1a8217fc7d1019208643f183010fc903ae253890301d62bc41698a9b2fb90b3e16782e78dda0b42167c1790fa20c8c2fb81830192086447c8af114862a6cbee82d10c5a1acc1b18432859b657c29642cb919609b2161c9170a590af66c782d082e31514c2a416391ea081204bc59f03c603243f282d50fc6086417485a3002a11740b8805280ff1f2c1614071a7ba024202ac6bd2e9d008e2098023012e0604038805500fe011c27283571246069c06e81338312167a045c09503c501fe2098071012e0bfc206841300e2025c0458163059a167c03f813302f21cdc46a81e280ff025c209840d02c6022c038807f026605e203fc07100aa01fcc3b806a80ff1dac04b818100460dec02a818d0c66287c5798ae5059a104c206816300e22474272837104320f54280804f0f9604741658ecb063608a4179807f209a5a0404f82bc859b025c02a818d0826008c0c08071123a139437c80dc858312f443182710f750af628384d9099e273430382dd208a2bcc5788a1f126a09bc10f4299800203240ffc1d303110156206841300e20dc404b81810116058c01183d502661f2c1a187d9024204747a688b12d4e09e49c6891d12460ee431384e5034e030c9d3801d019200040e981e90b3e115402a8ebf1ff2139c373964c83d302e49ae401d8fde23542cf99650b6a02e4b5b8af1003a19c2061c7cb0c3261dc03a8201018501c604b818102c6103403881a703d214b4023829909ce18b415e80a5089205e439b8348824307fc09042bd8826025c0f4852d13da0a66206832d012e07a4296804700e2069c35b8163081a013c0e0802303020dec10c841307aa14044028a7f15ca2b9c7968ec11e7a0a6433080a51f8205e4332836509861cbc7ae929f045208cc90b851b058218ec13083388533011c0d386b7021e23341de425d8532030a0f4c07111ea06c2038c8c700e106ee31681ba80e301c42738413122e13940f48501081a058c04b81c10302008c20c80c9077a2db415e82cf059a09741ab42bd838218b43158231031a0976052815a80e3104c038891709ca07a428080970382231c122802708321954299948080e307a40b1840d009e104c1ea8071057e0dac12e830d053a1ee47a6425d882610340458071057e07a404b86af0452097446383bc84bb025c209840d02c601c448b84e50dae1bb435881e90a020704011818106f609740c68633260e287c167909d093e299c2cf8ee305cd09760e080a5118e19940648ea3224d01c62098071081a058c1ea82d10b76080412e41e98826025c20681630302008c3e29381122e139c0f484e484bb) (q (ReplayFast.packedGroup 6 0xc82053c0611042004c04b86190f8a013c7d0876102ae151cb5b802a8143025c05380eb118e004c08680a104b20b1615e8c0a81d7008c46380a1812e0184a2590b50aa6558c0508320812f019407580610026025c36484071e5e41c412783e71715093626a824c812f0b444638061014e014407c944b0aa60ffc5799145012d03ae03280610756018407586d70d2d03ae16288c701d6014403083ff15e637642a980970f1a52ca162d44b00c103ae03280a79766018600980eb00c2029c16284911d3259e2162c01300c203ac05382c5057a5782162c01301d60afc053428f8f721502053d6a900c3004c03080eb014e1b2408c802b04b7442411240a7814e12a20fac33506e9029e015801301d601843648229118e029c1f08051119607d47ca816d051e4b5412d822107950a3e24f84d52cb62bcc79687530a66259a12dc0eb014e07d40b680510026018420386c90922096c5e492f7062204ac0eb809b0ae22aeca9641f5805603ac030801303ea0a24b1284d52c7a33d20fac0eb014e014400980610d925c5c248825b00e60c440eb857700ca55ec2a281f4814f00ac463801301d601842489717014e220c03284072b2a01c45a6854909aa417c2e440a78f72029a112c341051e1972030c0eb0026089403082bd058a310a030c22501d6004c03082c5821a0afe155802a80c3231c11280eb0026018415e95df181654fc39887f304b23a7a030c79b118e03ac11282c52ac63e5415f8c4716321fcc03088f90dce43fcae842c5879e00aa15fc22501d6004c15ecb3300550896112806484832f641fa8c0e844b12a446588c7044a03e4aef810d2a7e14d2112c02b044a231c3cd863f01d6004c037849f09aa134c15e8a8515e62bc457a86e7094a3cb47608a4315363cf471185030d161a6c5f183171a2235443f99017063e17e2112c02b28f603aa037c013081e2dd4908806f1d6903ae009822500120904b3c8241118e32ac60d88cb2a4a008c619822501d60b42120c8cb044a04d400982411886231c2dc8af31bb20024011810d005622fc077815a8483089400980091196008c66d8acd1af2231c173956e81d7326407584ab02b503ae376837b0e622ce409a88bf1ec22b3c566885d21fa29146bc8d030c6618ec82280eb04664402112c4a92d52232c463822520de336c5678acd1af255bc94786ed057e30c46118b05048228dc41b42bf9196231c112906f19b62b346bc956f0dea1bb49478acf264a16ac51e82410cc5089603284a9043e008c46396a919b62b346bc82d11196086a10fc0130bee565210dc6ed2add08163dc81bc822718dc32140ff8822001a07cd66108f103be0528bde81d7190c4c0860702260d32060c26f05ba087a055c56f01fe19ca009c8c50025024e375831a810733fc310406da2820f8cb394013918e0814445801301561d0c0368219041214b40c1809303c605ec032806b02f2000439b82d10dda1acc316995f057e03ac85f8af315e22bdc251869514aa290c54d8a77044a030434f8347203e1f940c085a50436051433e8643131a1944326808301dd01b6055801305a201b4032806b139604bc40b822507de1a145fa96f318d61e64190406d85a20814055882b0026019403589cb2ad6205c3428b2118a231aca668c27058a01b42109523095a2bc45fa80f91d72303a036c9cb00ca01ac40b956b16423144b798c6b299a309c16286ed084235f43cc84ad15e62bc457c8bf513ce27c454d894d1d7210e43af837b2f522cbc036826f0c7615b428e89c90e0d0b166289345184d05363cc8bf481570814009814d0126078c1de817305a20194035852d0dda0afc2518227221205e43c982c532be06040558af2858b5f6432e849f04c25f0c47e42bf8026060c316852d0dda077484e8432848b0b1c035414d8026272c0099673002653bc15f801305ce1a140a6824517ea0b140978c26857f004cb3982e7002655ac3428acd1af2401c717801318d60afc613424598d231acb7987911ec235f41fc8245184d0b167178af31bb21a2c0a68bd903962fd215fc02b04fb442403240319cc630b2016c031005a00bc91f8b1084a30bb447d4245825e2fd2120ca9b1bd639c494b8f64847b14e4346860b12b21afc37b91a683530fe40d4422588561aac41a855127ad083e9e195a907f2467a0fec6fd0be61a7a0f9c4fb19be13da0f0c7311a0100ce0198864802723140f98012828b0dfc0a241258106212c17440f988b20df46f689fd21f6291472c839d29b2112c31d816f041e1a2c336897b16a103b61be893512b227246b984d8816f07e444640b3846617aa009c8c50025025e32a86dd24c100562d981708027232c04b8c9f002a04942688c21189e318c22c8013159e37b41ce80cf0a5a3964119830b040a222c9a58295168a192c32c86d70632508c9b440979196005431f8097041206040b9859f094e02dc33082d10dda23f45798af913ce253456d8b69044e05f42518023016502de00a809711960b4446380ec812f232c00a83ef00560b44376809718ae30ec08680f915e6376445f868b0f2202da07cd00309464ce204bc015119600ac16886ed01f20fbc31f809715e62bc457c89e71bb227f44a68d65117e1a2c0f0837d094e116472c94d92d1e0e74225820f02ee0c748ad8975138a182487e91a083c3310c5ea91bf0f22) (ReplayFast.packedGroup 6 0x25e00e816107c2025c03541618026065c2968173034e00740e0880503061b1c46f8adf1af22b9c79e8ae514aa3cb40c08219038607840ee837b208a05820f0c013032e069c0b98181003a070440281830d8e237c57281c301be01e432b822680f3279c796823900f207820fac3bd05c227820b0d32501620584267828b0d9e14ec31880d90ca1037e00981a7100a060423b80df28c60d644e8822683c308e489c83a50d19070e23a823b2431058630381611be2460a0cbc013003a065c3428c0f18d231cc6378b1f19863d3c402804718a22f1435b8bf51a1e019403582ab0045065e3428c0f032e008c1208259079e01aa0cbc0130d0a31cc6348c0f003a31bc6878cdb0d6e2b3c05c8189069d047e009867a80b7004c0d8401d8026065c0d381810306016c48e81970a5a007401181c3030100760098197034e060c0c0801d00b708240ac80c9077a016c02382e100a9016e00981970412069c0c081830d8e3954572868702fa2b7c6bc8f2d02b2078c06481730a5a016c0bc80010ac6560412882270946063202dc197048a060a00ec91d0026065c0c0818300ca01ac0b284ef034e1b1c0b9888b0a5a0b1c0bc872f038607740f082270f960dc41a1811f009e1f64213811d1e9a0a7413c8229003a03245b9805b15ca19044f3839e83c31cbcabc82390c8d070e035806503722ccc026859e832f065c1f780230d0a303c12c81b980ca1aa4035419780261a146078c6918e60194035819718ea011c46694230d6e04dc63587911de5065e009806b00ca31cc590819718d61e4445f8acf15aa2b346d080b9152235e468191d3209a0d3c04f85290dfe3e5c6138b3318a1065e157806a82cb0df41bd859f16660772092c4cb0b3d047e1b8842702c902c623b86d101be5e2a037c04b06fa01a64688c4280c3004c034405b93c22a044f184c10ea90096284819717dd00860098c57193a04dc67b4013918e06e4030806f0042004c02d8923119600940e0859f03ba089c0f1852d024a44aa02dc06105a2047c0f183bd02e6032401082270372004c02d84910a5a1bb405881c107c23a9480b94af15e63a8c0be8ec1052e1a04212818d290214cc19341bb99e205e20dcc8c700c20b4408f81830c5a1acc465859f03c60084113806f03ba086429686ed0162070410d81b9213a2bc457c817702ea1cf439f8a430d3e0d8c2d1833100a506e635986ed234e4b94752415780120192092caf31d823354121405b8026245c02d811f8026248c01240eb8de621747b0406f8026248c03740e78c7218ec321860d0a3a024c11740a18d1603fc5f5409180ca13ac67181230822136c87540798e6a1d42037c021002601e403786c90122096c47686968123009403780610a5a231c0f182d10dda01e400986c9049e5c5c203818d0c6601ac838809128962e2c465856504a605e2037c013122e01ba03cc013122e00940b9802107c20704009852d00de12443648229118e2db406481e3077a3a8c5d888fb031a127c10181f52c4901be012805b85960086009892300de01ac196802500260b0c01288c703c60324075863f02e600840bc815b00de063402d86f903c603240e08179109a23d40b9872f02b608641668f59085a1c5ca40829b202e2bc457a8215064a0bd42ad8a4315363cf450d405b8c7e00940c681c106ae2ec4a40829b15e2616405040578e5e016c1ae874e8043009400982c3004a05cc01080c903c60ef407387b900de06340e0801317622bcc796811f084e013c2fb81d524c201d4299836b20161d52010c7b9002603ac08f8119009e17dc0ea805724c2209c03a854506d60b9403c8020823f01bc12b40eb80de01aa073c02500de063433c818280df004c491806e8163248c00940a195363d92037c0a1043e01ba050c01300de0464032406f8026245c012801300de02840c182ab004a1ae2037c06f004a14b44638b6d03c603240c081c1002607741bd80a1012e1f140328427059e186403a8201023e06dc12e40a1865a01be03780130142029e1558064814300940e081730a5a231c5b681e300de060c1de80c9030207741bd809702f2056c050823f04621ae2037c63f004a05cc29688c703c603240c081c10432004c053947b055605e40ad806f093e132c26984d52cb6167c5428af315e22bd437384a51e5a290c54d8f3d2d6a10b4a408d5105ae17aa053c63f004a05cc46383bd0a5a078c5b680c90cc206040e081dd040a056c11f82d10192078c0bc829b04320c54376863b0c72157c7ac8a2f04de190a050c6ed0375025e0528064804b004c48b802480c3245c0094025804a272c012801300c2124434594af17d5018601288db13960184b3e934a80c30cb40308097004a32dc64f8c210026231c65887310fe62f1415f8c06812f009465b8c9f0f36308461c802305762b3c56a8f3d118e06e403089cb193e32c46f587f303c208cc8988c070a661e6c44287311536290c6f6837b168a236c31f864b0cb61954b3e80cf0dae313c052839d21fa118c65481250162286a030d369004b004c03080970142029c15397170d9210ac12780e70a96009401540a7812e0284004801281430b4405096790142029c08688cb069d029e050809700c2004c05380eb17061bb447c8af31d820ad4035956b0d0a338c63584992b0d03ae05380a1012e008c25595630386))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6538791117e2b346bc872f15aa2a443d18e932526160c567819d0cc20a5454d888b0c7e0ec40bf87d101de18f406a855919c60162077c63901dd05fe0098ca70f4617f44da85ab147a32bca75995f02fe3a0a0cec013194e1e4445f8acf0e5e428c5228c4d06f630dc20793c504c235dc46a94ea807f004c0088ca70f2222fc56a872f159e37b46f58c1f168213bc00e863f180a55b435d810d29ae618c2e7894911aa00fa021c791117e2b346bc8ad515223a4c5678b950e5e37ac6d081af15b225340ce8b3f0962341c02181f2833b1e4439787a31d2613a4044847313ba06746d241af90222384181875083431e4445f8acd1af22b545488acf034211a477541a19b4259ec3c8872f0f462e5429487d7255d03be0098ded1bd61cbc3c88b410b5617f45548145148a4edc49a82332d16352204bc93513b100fe0098caf194e158c3fe91db16822a4437d85170365004600888cd00260044023803f193a1adc09b8ef30d1600ac25480ef28460d1419e403f8022011c01f8cdb159e368453f8096832f004c01c40978022025cacc81698026170a052c013032d00fe01f80a5002221bc385802a807f00440b483e110de00fa0b4c1690022067e45f8acf1b42011c46680a882d3004c0088cb510de05a404b4197959a5a5424d41698e1648820b0c9350d16000a04bc0130022012c60280970936118c70d409791a2004c5a088cd195e615c35d87fd0ffe136451384b5009655b460291bf159e37ac3a98047003a18fc626837d21fa14f2008c0110026025a0aac80b0d823bca08ac013035d004600880b5014b029401540338466088a008c01100660434084c189188503ae0098c9d117e2b3c6d088e108ea2b346bc8a9b1de61b343658b2d01d60a041b485a72f9500ce0098011006602d41f08cb5180222fc5678deb1cca02546554101821230da065c2330e8e0e4c4d08a44818b1e340de802a814b0294b5440118022081401540b599e200aa008c011193e03140098c99016a3272062c0131932058464e4011806600442578013197a301c8df8acf1bd639946588649004b235462740118022009401683e1016b074c421803fa31600aa016c6b71de500960098011006632d425a8c052ada1aec45f8101116622d4c2b8acf0316290c74e803f004a318446a8114804b004c60284ef005a009201fc0130b9a170434f86f9225e320a016c01308c20e62012c013033e2d042838a071df611ea008c033003a18fc012803f026e004406583e080231dac45f8acf1bd636846f6802d1c62204440788bf159e368479f84d9144e141c4ee89b7159a340c6bc8ad51b6237ac5f980110a12068201fc013004a00cc5a084b52ada318445f8115159e2b3456b84351bd637b45218d7914ee176c05a816902aa07e406286ed007d02d602f85cf0ba217143a9923f11661cd439992a70d4a263405a860a82d3004c3ff956482ab004c2ed8b41130e131c4a184b315050096019876b003a18fc2778169117e05545678ad5159a2b5c6f58da11bda36c46bc8d0314ee00b40cb8811101e3cfc01284cf03422fbc37f86071be21bf435b872d0d162a220d0c811117e2b3c6d08f3f101e141c4ee836109b2289c4db84cf0ff62b346818d7915aa36c46f5823900220aa47de86ff04c6237430389350dfa24ea0cbc013117e2b3c6f58ded005a2b346818d7909de1dacab68c3706f61bfc08689490dda1ff42e785d1221624ea0b4c013096a0f840b0c0cb026d05561d884ef00661dac45f8acf159a37ac6d08ded1af200b40aa8f3f0ff6204440780b90a0e283455786ed1b1e07946e04011847245241b082a904ee004439a810482ab004c0868c4d0b8604265998058818b06840d183a2806700cc10282648067004c0628c091842305460f801d0c7e2fb43cf91bf15aa2b3479e8d790066201468781091f0a1c6c71741098026307c6878bed237e2b3c6d0880511c2068c5888c21159a35e49928deb0f3e1b2c9479045021a17f44b08a2706063f62019c033021a062460540df812a04da019cc1517da1e7c610876b01be00cc60640df802630545f6879f183e042400984ef182a2fb48df8ad714ee2b346bc879f018a30246108b11183e203c06f8da5021a24fc3769045033600fe8e6803e81bf004c0aa4097911606c2019c013117e2b346bc8f9715ae29dc5678da1183e055437683211b1e4d046d291cd006613cc2e94079a026062200ec013003a065c0b98181038201e4156815b012e008c00981a70306011c35e817302f21cbc40288df15ca3cb46e385630722089c17780a704120fb410b817c812f070400981a70306011c35e81790e5e20140c08ceb11be14e45728ae715d63cb47608f3d1b8e158c1198969044e0d6406f809704120b8c5b3814307024a7c4b2805303da05a40d240df8026069c0ee837b00a9025e20784dd00d6019495090fe80f3065c0c1807900461a1c0be910900d501e6009819702e6069c00e81c103060604343817d00f20824cb3816080f3065c0c18173003a07040c0868702fa025c03c81b507c101e600981a703ba0dec058817d100a1b1c46f8ae5038601e40da8226812f004c0cb818302e6069c00e81c1100a1b1c46f8ae50302025c06f93e9044e0f840e18078812f004c0cb8183034e05cc00e81c10302025c104868732ce05f40b0c1cb044d) (ReplayFast.packedGroup 6 0x340128013008e23340378f95182a327409b8c5719ee2b9450f863318f2376408d89f113ce325425486b70946234409c4025923a0032010c8bf1ec23bcc56786912cb100360098003193a327c0088c15004a315c804800d0d6e39546d2802b1b4200e49df400d8026000c64e80252012004460a802b193e00349df80391b42025401040398026315c64e8af10952128c61695d32c9d003604a800c804b00ac0018011003a00943c693bf095200de1b88100804b004c2778003193a327c4458011192a305459688bf159e2b3456b8da11af229dc826809f004a0c8437686b720263c1ccaf88631026172c396868b029100960098003193a22fc60a8acf01720422006c013193a327cb7a8c97026e3d8437a80ea8007004c008801d0c7e0034023804b0006329c59886b71a1e328c4668f9516e604dc5728aeb0d162f145bb89e7129a2f840158fc1082a30bc1bd92170c7618e448e8c5908de0c2c1848e8b082e066411980cc8007004c0128039004a00dc008800d00960074009863f008e01743e88791117e2b3c6f58cb51aa2388c4fe8ded0e5e015c02f88d1189a0df472e8a4521f6000c076405d80261e4445f8acf1bd632d46a88e2315aa3cf454d8a430e5e540c2c28caf2d6a02cc74f4057802613bc3c888bf159e37ac65a8d511c462b5479e872f008e18fc02b87d1012e0df4522863b017e187c40396b500b902fe3c888bf159e0df487d872f148a37ac6a889fd09b203b451382330209015e0098cb50f22388c5488f3d0e5e540c81a96b5178a015c21440978026126a02ecbc5051648bc44f403f86f61cbc26c8507126a273411980c0806f009400680470f2222fc5678da10d6e29fc468959e804b004c00688cd11161cbc3c8804b008e004445f8acf15aa2b646f58ded152225347118025195e029444288b7007e318402e846d03f200dc1cd84fd047208cc04b835e80bb004c0238791117e1cbc46680a5159e37ac657888515b2253456a8a911536290c6f6849b0f22116472c80370466039c49a901f0ffa136201fc91d001900966d080a8801b004c0d88013002200fc0068ca7182e32a462c802b08de00949df805d159e2bc407284a3185e58cc96d8e2e80bb004c6538da10172395462286b7031100960098ca718b211bc6d2834b0a5e2ff42178c2e801b004c01f8011003a1e4445f8acf1bd63684711800d197a308463180b9004a0c8a006c0130f2222fc5668d7915aa2a445678da11bd61cbc0068c1f181a06bc7cb8f9309d10036009888b01d2318402e800d005501763c888bf159a35e456a8a911d261cbc3d18f970baa27543038a470bfa2b644a68acf1bda37ac02e805f08da07e475e82390ac6476c1cd8815028a145c5d2400d8f2222fc5668d7915aa2a44749872f0f463e5c303897715b225345678ded1bd618fc006846b04764edc95a8e9d0702274c7aa400d8f2222fc5668d7915aa2a44749872f0f463e5c3038977159e37b431f868b017e00340718028817f004c5f486610f2222fc5668d7915aa2a44749872f0f46181c4bb85fd1a062b5c567863f01de22dc5a8818b023a12b447d80bf2bf104760098c371bbe0352077c013099e37ac522837b0702051461b828b0a6e338c2e28559133103a60748791117e2b3c6d0904c81d31e4445f8acf1b421cbc6f581af159a35e456a8a9109d202e437a8f97200e316c46a8c3a807f004400e803f01d203bc08e864b0f2222fc56780b9189e37ac7118161033906ce823827107b106763978791117e2b3c5228deb1b4206bc826812109b2289c05c863f004a408c28d853c82c30dec61c868b16662faa090c80f0d963bca08ec791117e2b3c05c872f1bd636840d780111c462b346bc8ad51522290c6f6801d0c7e2e543d19469209a13a426c850700c6143426386f5208a25e44da8a31139a28f447e900705ba07240158661024204740ae863d04e614847d9415d8c721adc2d486a2823b22dc0c5811d16a104863c888bf00222b3c6f58e230e5e36840d780b9159a35e456a8a91209a13a437a9045005613bc522815d11fa127c0c4812082bb1adc0c341219f3643ac96a411d847225cc8ed8e4b0a361822041c6cd0dda18e4351872d010616a2077c0e90f22004445f8acf1bd6388c6d0803f01de38f436684bf181503be61087910e5e22fc5678deb1b4206bc5668d7915aa2a4427486f525263d8460588d52ded03a601f8011003a32a401580ef159e039445f9883084e1e341b88f471d7e04840ea8f4d044203a207dc40f09963fd42b38b7481df007431f8011182e36848e98b312d0241340778ded09b2058405c8189188903be00e8011182e00ac077878d277e0dc407d8acf01ca040615584270fb23afc027811d04f2057207dc0ef277e2cc46d08ded01725a0482691d3188a136407d8a450e8a1d1c46f908f073d03be598888b117e2b3c5668da101725a0482691d3188a133c55580ef031103ee598837b028a30bc28a840f09962dd2077cd790dda4d0435b81e5127500fe009888b0022007460f8ca7197a00fc015819d01f606240098791117e2b3c56a8a91159a35e4749872f0f46657c0779045020103ee0098ca70f2222fc5678deb1bda067445b93b715aa2a445668d791d261cbc3d18d0313fa313494985830112263c4e681b3186e55f4772921524fa363c13780fa8367)) (q (ReplayFast.packedGroup 6 0x13bc03580650d162ccc61394ab0e261bfc5bf85d512be019a027c0fb010a03ac29681830d8e013c10482e302b21a1c064800102fa100477b849f05da4e941ab404f801a0dc43df806b00ca109c3ec8f4d009e06e411082930136030c2a8815e810b03ec4e580850229050e06d80b91879021607d80850d0a0ae2042c0fb010a369a09ec7d724f902161a7808502771a1406d40858d0a02e46358acf117e02140dc8c2682271efc40d812702ce00fa081c8bf15aa2b345488d790be903eec3b800c80f7154c03d40dd8d16038a065c00d016f1efc9c0407b96f25eca034c4cb081e1efc5998b7509ba484446a8127061e20ec2418d2b1a7e115201ccb891996033c358978a801b000c01c8027001901162e085191a86071a006c00301d605cc0c08039038200340238a7f15be0074022817900d207d403d86332b320632034c8cd001901160758805008e29fc57281c315be287457384851e7a3cb410c863f2d6a371c7ae8233119a17ac0f14039800603ac00680470d6e06040b98219003a18fc44588cd01920ef41708b73242e2bac31d8639129a247410482e302862bf411c823b046624d430489d912ea02dc75e400d801a0452019d1d32d024134267402981d6119406e96fb03ba127c990400d8072000c0068357030203ac00e80cb00ba167c022813b00060074075852d001a0d5c0c681810072032c02e859f11aa0ef40f18173043218fc47e91cd11f221740348ae515be279c50e80fb03ba0dec7e38a1f006617f431a863712ea182c1198029073611dc3408b5081f7167c0c684ef01d60ec452b81c903121adc6eb406986ae03ac02e80690b3d032e0c683570a5a05cc07582190c7e05e439780fb0192078c000958125162bcc57886cb0d9a3cb46d08a9b0326474c69e84c700c6032c515978881f706ac3c982270f1a14b4075808503ba150412b4039800600340c683570a5a06040b980eb0432007401c805d0b3e23540f183bd00f22b9456f8f2d1af24c4c73291cd11f208cc113885d0cae07741bd8fc713c2181c31a811280f303ac034c04500f10176296818101d60374086865703b900e6075863f02f200e402288d5000207fa022c8d5019100e60c080eb0b3e00e43fd885700d1003602d8003003a05cc022800d037500ce4a193230ba900363c6852d030203ac31f876b0e5e1e4c1138037001a03240f1800100ba074c21a80fb15ca2b9c56f8f2d090a35e4bee8d3d013e401c93e98590dea1d5411d803281f710d433080eb0432474cb40904d0a0e018c26789cd146603ec5798af11d822a6cbee8d3d246a37842f9851f0abd03ee04f900724fa1bd407d8607097a0772006c17d0f26089c397878d030203ac10c87d1001a017421a80950dda404c0e9940d15ca2184431876f13de2bc44f388fd093e034c0ee837b255a0efc2fe8607020606144e3823313260e6c17c82dc81a703cc00c86251dfd01760be8793044e0dc4397818101d608642cf835906fa02e458180d315e22b9404f929313ce287c6a78229046602140ee840f00fe09fc02e86ed0c724734029405d8cc218fc19784a50a2a0172042c0b913de07a43b78ee480bb006454284d4807f03ac05c8af111fa037424f801903b900363e88793044e222c27780eb04321d340068095007e2b9456f89e71af24a7402e403f8dda03ac35b8219001a167c40788110e5e222c277904d11c6009422b805713e201745788af714ee02142f4808701e607741bd803f143d03cec9493052f79021610c888b01d61adc376805f02d6181c39681eb027a0d3407981dc80bf02140f8816b0e59017601286ed0d6e203c408809f239a05ac02e860714e2017a02bca7515e6027c8e6805680bf2cfc396400d901e204405c800d15e2009404f92930fae4c7c3034045800605cc00e805f0375004e0098044836b004c38041b180261a3a0d3c0130e09067600984308333004cb2f415980260562098c013026101660098058815f004c057407b802601ea0c9c01307ad062e00986e4830f004c593416180262bba0a4c0132035051600995bc8273004c9cd413380260eda08ec01330ad046e0098fb88213004c156410580260a8a080c0132af903be0098cae81db004c61b40eb8026069a074c01318c103960098c1e81c7004c5f440db802631ca066c013196903060098ca6817f004c65e40b38026320a04bc013193902260098c0480df004c626405f802614b40c081a70ed6017c06481e30002074c09980698e5e0df405c846503d22b045468af1175a1e8c7418e93252608cc689405f8a5a18fc3e888d5007101763768d7911fa287440788110d6e018c0128a3d0c0e41140e4815d030d015e47e816b0d5a181a01cc0130e5e06040d382190b3e0df405c8465151a2bc43d18e93252617f4044860712f2273401c805711c20d645d68ae515be468450f89fb2b12064c5a8405788ca0df44088025209a1b3456f978b15fa27ec0c996868073004c0d381810b3e119410c800d004a23841ac8bad15ca034c11d8f2d05150096408861a801b11941be86cd01b65e2a001c013000632740068c990022009460a8c9519c22b3c05c8068804b000c60a8011192a003464c815b193e1d640098dbb193a33845668d7911f207445678da112a62b545488f3d165a027c33f904d02825f2c26c832b14620ac2006c0110006) (q (ReplayFast.packedGroup 6 0x4625d92ae8007000c00c803f00460e54008403f805600e426b870d00064c8412c81ef0021006600180690046004440b802a800700fc02c803f0a0600fc34d803f0032000c01c80470d6e01e49b7828d02aa3bcc6d2880d08ee119402388f509de19fc0314003807e00649b780030095006601f80390e1a006434d807911a203e402386b7051a369423292d480f3001cb544019807200fc12b84d7007e006427f8064809b132c07980190dd23f9a01fc04d01ca01e40768007007e0964060975d0072022456a8a91019a335446680ee80f3013401c84d721d601de33f80b2809b00fc01c870d009a01dc5fe87a10c92439203bc02b007e01a420684ef00721c3402386b7009a0a346d2846508ee3bcc406815511ea1984031c8d1000e1034bae8acd1a062b545488acf051a3e6c6118b1917e243ec283806304d6077c5068a33077e07341c684c50ef6021c2af404d8072001c468804c80d300e4015805d89ae43aa026cca3189230043cc8648807f00e4468803e8007008c0018685065a0ae201fc03f0046012e00180070d0a012c19681031e4a31aa025c32d18dd00fe2f68039800e016a019d6610e1e0602003c0070ed600e4011803307de067410482e3056e06041f583ed10d221bcc018227011e05f4064852d286a0f3c24f83572df500ce48e80330072001c011865708f206041f8817d07aa00fc3d3804b0b3e19a49fd861510e24bb42b998aa809700cc01c80070046195c0c0804d0a5900fe019852d0072001c011865708f206041f8817d01d60ec41ea817304ce08e402e859f0cd24f149fd887105124bb42b988d50f06078c3c6931319d201e2019c0070072008c32b8259009600e400380230cae096407c810d0589001e01c8023000e012c01f803307de09a4104822707da05f42518068807f001c02588cd008e00e40118f9500660fbc0ce8269041202a4170822707da2b940be8217031a18cc50f4033923a001e0038257022a00cc003803f0072008c1ea8069021a167c26580e11e7201aa034c32d00d500ce003803f02f205cc1ab818d0a5a0604075803304120b8c063859f11aa078cba89580806705cc397801d0a5a06040758039004600cc23c810d0f26167c46a818703c6063c4a5403f800e00aa019c7cb0a81001e01c8023000e060401f808d02fa0fc41f68227041200cc03480908067001c296803f011a00cc37680eb0d6e060401c817d07da08241f882270ad2119409980010d0e044c0c1403380720f54011818102fa0fc411383ed04120dc401980eb031215a419681830d8e01dc114807f04fe12940658677025604a400d85b10285023600381790a5a060401c8023011a0454052c13501d60ec42778b330b3e01348f380b9052a12e425d8af10806027c2ea89f6807f001c29681810072008c00e80b702fa0fc41f6822704120354376803f0f96032c77f86730cde1894052403f803200fc09240d5830200e40be83ed04120fc4113802301a7032c3379305094902de1ea90ff19c6183c04686e103ce43a2046d0ff19c6183c25280b704d2023411340b782462ccc083859e806709ecc0d40078066001c05b80648197159c2b584d5003102de01c80b701f100ce0038503006600e400e800707de008c1ea83f517be2fac5f086ed0f22032c9e282611eb245aa065c3f501c62fac07c83ef004615a40d391e715e2127ccaf801917c6159c2a281d90ce619bc052c12b0dc100ce003803315a5013e6d08e3d252613a2019c01d000e00e41f783f517be2fac5f0803901f218fc33080230f9600cc26580d280671e4439783f51612038cb308023076215a40d3837d151a2bc4a34809f252617f43038583146200cc5728a1f0c7a148406a400780720fbc01183d5000d00e6006803902ca00e4bc6804e8073013c466803903c605e439b80eb02ce0b8c02582e1008e00343819877030500e6015804f2f1a00ac01c80650072013c023800d019601ee02887bd1712154c66581b70b2a189c0d840678e6e1c0c5fa86b70f32369201cc00d007261dc09d403980ce059c027804b001a01ec6178c5906f611bc342803918d501ee033866102ce013c02588cd01f655ac39b807b11a2013a03dd14106f6011cae08111069e1c0c4f78a152b6231444d186b70c265e2a033c04f02ce012c4668047001a2344251806701d203bc060806f0112116439b837d0f3206a40528d290c5a033c5c480da80cf128c02788d10096011c0068111159e019c45f878d029a01ecaf2414d8f1a01ec0a64167923a013a0b2d44b00d5053623286b70d0a05346d2415f85ae114434e87e88287159c82b41038286303a00bc4df002d030e3f88ef281372fd463687990205019e61d8c4503522fc2027c00d009e05ec006944b009f003407d804f021a019c07581810a5a167c04d820902b20a6204dc59f030603ac03580650cf20594599809b15e2368446a80c91081026e0ee80eb0d8e089c0bc809f208a23540f180c900020a9439b8841097a485c572862f0c623b04186406781f6272c445800d0e8603ec02780670d0a303c06d8b2118d631445fa846f03521e645678acd15b236946d08d79129a1b3436587190e4e4a148038f551025019e07d89cb01f6013c086868500cd02162fa8bce80cf222c6078c6b187a2fd43cc88bf15aa2b346d88d791a06027c5fa879901b6) (ReplayFast.packedGroup 6 0x101c8388b8b107601cc2aa93d71792049c0da85af03b21dfc26a9624805300a400640419a1a000a01bd07117161b54353402380460d3a01ac003083a3602014c0030aa6332c5c48039170e1ac4061402380061a2ca2f8bd4803b1914001401988ae532200ac6d11af50036015800d29de0064011801d1fb6003400a8ca918ea313c6318c390e5e1e4422f83830e0622fc5678acd15b2341c6f58da113fa00d4681894d035e39ec225844d0846420200ac00d2bca0064011801d002a1e4445f8acf15aa2b346f58da1152235e47118042802b3f6c6228b191876308c3c88015117e55d429f8acf15aa2b346838a911af24aac27440238032198401b401d8006006400681568033003409d800d29de00344e58019277e620c5678deb1c462b3456a8a91001a0d3caf28da12cf635e40274019801a04bc00680190372056a00cc00d13960034a77800d069e22fc5678deb1c4600a4af2400d800e19840068037003a620c9df8acf15aa2b3456b8dd91bd636845218a911af229dc7118041004606646228c23189e2fc4621888b23722e5476a8b9d208a35c49a286b70dda14a40cd8195003101069df9883159e37ac7118acd1a062b545488da1008201146548c39053e301c35a872f0706048471e8b9d1d92346c26785fb12b501169df9883159e37ac7118acd1a0635e456a8a91008a32545fd85d7185901166d0967b008a30bc05181211c7a4a4c1c192870de62a4a022cda1008759ec027404180064efcc418acf1bd6388c5668d7915aa2a446228c23189e2fc46218b9d208a027c29486cd1b4a115c2398c3b295e4b5201bc0c100de02fc04b80ed02021e4445f8acf159a35e468188fb25261a2c05d401d852a007400a8037000602745c287911952117c5f082db2e1100de001845f001a13bc7ed88bf1ea22b3c5668ad91a0e1ac46f58da11af22534711931d09ea13dc98b85d1099e24cc1bc401d801a0074020803f00461e340ad803701ad008e45f8acd1af2008c64f98af1859008e45f8acf1bd6388c5668d031af22b545488da10046119c2348043195230e402d872f0706222c09093410366291426c8507126a2abc0a8404383421bb4051404198b2315c6318b1d0f2200a201fc0032b2a00e636a8ddc805322fc5678da12cf62b346bc8ad51522013a00ec0070332311458c8c23189e310c445872f0f2222fc0908acf15aa2b3456b8dd91bd636845218a911af229dc0d787a3208a14a43668da516e63e1c0cd8195012a1bb400cc0831409003600680c1017e025c3978791117e2b545668a911af23a4c00c803301b9006605f806f117e2b346bc929315aa2a445678a9b07620a540bf8019012a3a540744019800622fc5668d79017e02546c7849f1699003600693bf0066007496a845f0046007400693bf0066006496a401d801a00cc9df9883159e37ac7118acd1af22b545489339003a4b54254803301420684a90401d80520072019c003044a1dc2014c003277e37ac7118da1080e025409b8f9516e600a44708c95193e325c23484670f461b2c09e401d988a313c5f885f5003900a60018da11bd610dc6508cb1035e013a00ec095188d00360018295013a003499c801508be007401180290f2232a45f095db27c100a63628c9e80471adc6d2401d800602740408019917e2b3c6d080df263900560cc8c451632313c621888b0085003600195950196034c2a786730cde04ac37086050082016a003c38f0007001c0cb8003007200640148164800700640018007001a008c0e080eb02e6005402386b714fe2b9456f8f2d143a00a405793e901d6001c0e08173100a007431f8181044e0f84898913904ea0112014c00d0046000c02e803327d2089a00ac00301d6001c0e08173100a00340118019030214b401f8357002a00cc11389d10052167a00ac003007e0d5c2968173003a00340118019000e0f540e0818101d60a3c113826d04564f14700866903c60a2400a92ec807f00640068023000651ec8848033044d0066001801902f203ac02386b7007e063431988cd00c500fe00680230032135c1ea8003007e060c87480030d7100fe00180eb0032011c35b803f11a20a0c57289e70302167c232837d1712154c067865516f20e840d882290bce1d9a01fc00301d6006402386b702f2001c00681c1030205cc0ad872f14fe130c6758adf072214cc01f818d0c66278201fc003030205cc00381c1008e03ac0bc84c30472089c00e800d00461644006802309ae0f541e88b748033000c0bc8007021200640c1852b000600640c1852d001a008c0c0803f014a1ae201fc00300320034011803f014e09b201fc00d0046000c5998033009a089a00cc0030a5a00fc196826c801b0064006804b02f5018e0c080eb000e01a200cc0630072011c001804b030618b407586b7000e05e40e081810432167c141837d017211942ce80192e262b9456f80b1156a1a1c06c87390e6e1cec4fd867902fa0614321818d139201e4113828d046a1a64ae2814102ea29f203cc003043205e439d87390d2626bc32180eb030202e455a800703820a542c88305075e077417e82f70eda598c30e895a8097018c0254069841a078c1708737242d018e46880388097000c0758039008e1adc0c0859f0032033c5c4800c807f001c00181c1109a03ac46a820d03fd00661be84652f15)))) (q (q (ReplayFast.packedGroup 6 0x589400140df8406000a06ec1d70005036e078800281b3633c00140d5848e000a069d2fd0005033632f800281972e4c00140c7840e000a061cee7000500ee01d8002813b027400140c1843a000a05fc5d9000502ee74c800281731dc40014007800e1a0a05bd45f000502ce21b800281635a0c00140ad850a000a055d2ff000502a6aa78002814f123400140a599b2000a051d51500050286753800281334e4400140978666000a049d0710005023e5718002811b393400140899c1a000a043cd8b0005020e2038002810303dc001407f81ea000a038c007080901b61d4800280c711fc0014061849e000a028c2550005012e20d8002805f1024001401d8816000a004c009001b23440054009822a000c00582bd0011002e005801d005e02f42bc83d5001a00ac022c0032c26138c90894110e120f32017c01d001a002c0178cd300a2000c0058045003a0034005802f19a6012c028c05d041d012e001802f0016007466983d501ea1dc4571824b1d2e188a017c00300160074017809d00d900be00e812f00c6007600e802f00c90076001800b005e00741ea906f00a241c45c5804b00550146001800b003a00bc006906f1c1a01441ea891d005604ac1429613049a05b4bd8404587aa3602017c00300fe0022016c02d00050076011801d00c9008e08c8002803b0cb4015800d2b32020414a800b0106056c011806100e20114c3f954b0e5e00bca2e8007100a0034023800b07d20e0c5ed863313c245dc90b8adf0d621b0c3608a61003a082c341402f80061984005808100e2201439780450c7e003402386b714fe130c6758ae515ce2b7c6d0802f0d163b049808f3d2d6a28745e9929f03160e0c2de89e10c7618e429e8489144628944228a350baa024c0ba815c8107247400640818056000c006800b07aa135c9088ed10e12383203fc003001a3834091802a80fb007c0a283fb029101ee5fa83fd17b1012e0258038808b0114005400d801a016a03cc11b07d2052203bd595000501c607683e901c500360158cf1001901be5ef83fb18ad007e00f8c6280d32f841fd8c58801b003408a40638322000a006c00d00b2003408f800302320024019816880c32f841f48c2e80af301c1fe8bea808b2f541f48c22801b00340154041954601fa011d8ed0005004600197bd0c9d0036001800b001a0044004906e8023000c0ab800b00060dc41ea80090f96623caca80390c4e153cc218eff1162195432d88430d6201c422b86ed1ded0036011888b001a00443de804500d10046001800b0d160f5403088bd0cc20104254806520e22f845f58b09179e1cbc35b86ed00222a0456f8b9d16e638f46b89681098e133c26c8457145a015ca648ec1045212742c08753126a14cc50f8655087e1a540d88843078d004637686b70e5e35e46a58a1d28d246e40088d8f0b5617f41808a3313c2160449a406180060244a2f803920e21234a6580750622075c027c6e91509003600187cb019606e4aca86270a9e162a005c00d00c6013c005944b00c1018e0058f05009f00340b4800d012e018c0668cdb159a340c037800b00f6013c076838301560162031c00d00de002c03d804f01da0e0c466811d10de025c0318a45159e46fc044870b02d1018e43780470c66462c059404f80ee017402c40438d86010a014d4af000500360068079032d0036001800d001601e403d944b0b36020400380ad009e011c03e940d159d0036001800b00f201ec006800900ca000c005807900f60034004806307c222fc5678da10056000c0968645119a00a2031c07b00160066acc802a801b018c03280030cbe018c7738289080e501c7068163008e513c466968302e24dec04c80fd00e63a5c00c800c810300241ca407b80b601e605a800a809f000c20394131dcd00a63588b72801b22fc6d1951e8017002c02780588017013c032802900162b3c001800d008e368480987f116be0ca40154029801a00a40ad819e809f00a4027819680cf0d9c001404f800600340318008805b3b9c706800301ea3924a994029805a01640278029005a0034082805d02d1013e0168059005a000c04e813a805b01e40278029005a0034466802b00060034023801300ba579475c879917e22fcc5ff8bef08be0e0c033404f809e01e601687bd00d34e04032406380560176a268002809f000c0168eb90f7a00a40158003001a011c45f8acf1b4204c45668d0300260b6434296c7069d01160018045001100b600688cd0052000c0068047005a4efc02787910d0a1a2c635819117c1013e001868509520644634402d826e00b2026c003083a04e2021c46911cd00a648e800d822a00a406080bf009a00340b080cd0f2a0c82006c0290276000c014800d0076022402680bf00de0304376804301da175c7628ffa808700a4026800d008605a2026c05b001a00a4037811f0006030401d8089017e00dc076952301de5c5479c40298052272c014800d006a4da2014c0290055011600184070f7a06b201bc003080e00da014c05b00521e340069381008a000c014878d001a00ec9c082fa808b055c001402980b600a4006800302ae000c01d80650083000c2038d9c805322fc0148acd1af2003402280410dda5752020c003080e41c45c580410097000c66585e70651010602081b4808b000c0068035007601ea021c0030076) (ReplayFast.packedGroup 6 0xd1c2d28643145e19342af885b04e21df2007c0050002003c0c1801700ba14aa00bc065001f0014005800f000223340f180c90412011c00ac8d100230014003800903ba05e435b88df15ce121480f8adf143a27ec39b859f02960f2422f84a12882112c0b782d305ae0b54073400f800e00240028001119a0324023817903c61adc46f8ae7090a407c56f8a1d02e61cdc468859f001e06341ab80af0c66375c49b85a5158605d40bb885b00a5003e00280070012002c1048001119a23442cf845f076218fc064804702f2078c35b88df15ce121480f8aeb129a2b7c50e89fb15ca261479681730cc20044113800f0f265c640be8ed3045a0fdc0fd98e9159214cc0e285fd0542260c51389350cb6071c06786a5022e051a008c001001b00bc022400b923a00060038005002a14b400088d5000a167c005800d0411002e0028007002a14b40058001819200040e9400b801600443de9775017e028c0324011800e001400880150a5a005c06481d28023001400580110a59005e4d3800a802b04540c48005002a14b40bc859f012a078c0648001000a0024003873703061b1c420840115ce2b7c2428d790fca027c16b8443106e229c90b4015800a002c01a817d001600dc0c48005001600ec11381dd07ca05e4135852d0b3e052c25b8a8f0023269c000400b800e0014005820902e614b400886b70dda056400a40118312001400582090b3e00360ac800c801f00140038227006602ac18386b10be1003600280070a5a032400092c68017001c002800b02e614b435b86ed002a2354002800b0a5a1bb400681830c5a00f403280ff00d50036002859f0a5a002c0bc888b0022089c00681dd0296003c0be80a5015602642f181b0801b001400382270b3e14b437686b702f205cc397800d02fa00cc05d818d08ae18cc6b88ae515be287c6bc8a1d060237f2006c005000e00240b987930b3e1bb435b872f001a074c47c8ef71022203c5798af108d23b0452184d91dae348c3b9893503fa005a006c005000e167c37686b710c2218c00b8005000e0024431886102e61e4c37686b70e5e404ca068ae515be2bc47968a1d252623f46a48301001a17f200bc005000e00240b98811101e005c5788af71b4229dc71e805f0035005e0038009101e204494988fd0bde1b643eb8ae903ee2e32008c007001200142cf817300161adc29686ed002a13bc0bc8295002207740a5803d096e3fec31d863915e62bc44f88da1281a5a0471e967b004a131c4fc860904de42041e1813f00e1004600880e8802b0014003852d03c60004945401180ee207c039804b06e24c14008886d0b5a1fbc175804080170624002817902e61cbc296859f001607740a580170306007c113879304d600645798af10cf23b0450f8da11d921de4317801510c2621200fc02300c90056002800702e65a0400a4019800e001400481730e5e57c416084b72526027c47e85d50b5628cc00a8ae51d82287c49e86671c0900560028007001205cc00a967b098d005e002800b029607742cf852d02f200fc113800f009a05f2007c005000e00240b98793058209ac25b83e515fe2a3c4f789f110c237ac6d08af3173a5a0471e92931525002e005806b0122002e002852d02f200fc0028173044e1e4c041800b031a022c00380b31295002e0058083012600e4053807506de013c06e400b805202ac36a80a68013001410c400781d600160038009072a002c00283e1016a001a005c0070032001c0628004800f001c00597870009002e002800901ad001600588d1000a002400b83d5003e008406c906f001e15e2010c01f002e001401080090af204bc05e402187aa0024050800b00c60234036906f012e4bd4ad980e4803f016c00b80050012002c00f906f0af2025cc3c4017800a00241ca8016801f002c03180090106025c06980a1001e380200bc05b002e045200fc0510f7e03b43b4883b010202a200bc8bf09de0014005808d0042005c344801e802f005c0024021800a002c04684ef002e61dc015401f959a35e456a8a910012002c21a8beb17c202145f140178012269c032400d845a24d44f04005800a002402c4005801a016c05a800d000e03cc7ca8137000a002400f8c9f00ae005a00fc02101e63e5409b80050012007c1ea906f0d16404c5f091ef17c500ae004800b086a01ec63a809b18d500860c4800a803f002400b84a8803700943034005800a001e0048064800b00ac00680f50012001c0798f95003601f400b8c99192a327c0028c968037001c07a80090016035403b801b00f203da00dc0c10996037c15980e0800f03d400480e301e63e54003801f003602f400b401b805e006a00fcf950012327c64b94a700de008200dc009002e007c2458069016647b200bcef3117e1ac456780490ca9001e7ca80e30cc203d431f82950012005ca7f80bd159e2b347798deb1af2388c0038c95053e315c0188c96800f368447081a31bd61d440d78d33000e143431e82111489005e005802f002e13742528a850035038e07a800900160dc406a8077018208a40798f9501be03dcaa587511a3e038c5738bbc81ef3bcc35880e281bf018c26580de81eb04dc079c8d50015036e06d80a88007076c00140f182c6000a077c327000503b670f80028027004c00140e982a6000a072c1bf0005038e1f3800281c3)) (q (ReplayFast.packedGroup 5 0x28744258055004206344688025801e0034004801b000a08442cf814b0716033411e8237044d008600d80070026001400a801d03060ef402a8021004723440074021800a003413e814a803f004c002800b000e006c1de8173003e14cc35b8cea803b210c00e8013000a0004006800f077a0f84066870b002d00760028019000e005400e8ae51e5a210c0b993131ffe08a4299801f0026001400783bd002e02e412b401f801e0034000870b01dd0076002800b000e006c53f81728037011c0074019802600140f140158026001c0008005041900460c6809d002900360008197000a05e40078013001a006402380050016001c0ee81e30e6e004410982268033002c0028001000e05e4006800f018e0a34061826100260834023825f06ed003600281790026078c39b800f001a005c0058001000e00140078047001a0634319815b02f2004c0f188450e6e083446880c30b3e09841bb8a8d1b422a6c871804307160e2417f400d8002001c00580050cc2056c0b981790026078c4228737041a003c0238019001a003c044805d025602b4002800b000e0004113815b02e605e400981e3108a1cdc106800f008e1adc9c598190c2e14cc1a9400d8016000400280070cc2056c0b981790026078c4228737041a003c023800d00330774004800700161adc0e7938b0aea33ac30e861f269e145c58d40178016001c0028173100a011c35b8249021d0056340817c80272334007401180020014003820d011a0cb40a580550305003e000805a8017000400281c08007001400383bd0b3e052c92d810a800300043d8800300d615bcc0240038002512c005800304ad002e67880008007000c4688007000a000c46683bd0192078c023800120261adc5728f2d013a002c0a59423021d002e002800700fe05cc05c801d011e08a430a878d2625000e05b81148003003c000825700ce01aa000c00300ca00140008047119a078c064800b0412000c009801103ba060c330800f02f2222c00b87bd0dce0a44030977501b5004e000800300ba0192001c005000e000400780470d6e002c10488cd0192004c0be800303ba0dcc00396d328b1000e00280070012002c10481fb001e000c00080470d6e05e446681e30e6e032446880cb0b3e089ca2c845f15ce2b7c575848513f628744a6901f241663a456481c50bfa0d5400a88b702be24d200ac009000a005400c85a514be05bc0d2845101a20a1a00cc6a5088e1fa200ac00507160e2422280530b4a1a92007c00500022334064800b008e078c104800f0029005e00380090e6e01541c383850c5a1adc46f8ae7090a407c5748a7715be28745728ec1320e) (q (ReplayFast.packedGroup 3 0x578c6a0831d15be28741de8ceb2716171c004818d004a0152001c00f11a2006c00a800b000e0014007800d002600240c68633003a167c00b82092836089c0668002802f004c002800f00120ef400b800f000a003400a8007003600240c68633019a135c0438083005a053c05883570a8a61542cb990680130004007800d001256641f04009801e234400980070036005400c8009000a05cc00f81830d7a2dcc00e83bd15be18b42cf89370032001c004800b00361bbc4a0401f801e0034a278881003d00760008005004e00640058015000e004c0078005003605cc00e8183077a1af46758b7315ca3cb49898e7515be) (ReplayFast.packedGroup 2 0x3400181650001000e0068f05000300040078013000e001400a801b077a000c078800903060154011814a801300040028009000600441f04003801e2344009800b000a006400a8007003600740b9800303061af45b98ae7090a2b9479693131e7a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476559 : (runProg 6 (evenMask 217) (s2476559,get4 s2476559 0) p2476559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h48 h58 h59 h100 h112 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476559 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2761,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,Z3596,Z777,Z777⟩,⟨Z1399,Z4044,Z1399,Z1399⟩,(R u71 Z1988 71)⟩,⟨⟨(R u7 Z294 7),Z2850,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z931,Z3775,Z931,Z931⟩,⟨Z1509,Z4129,Z1509,Z1509⟩,(R u48 (R u44 Z2230 44) 48)⟩,⟨⟨Z475,(R (R Z3236 u59 59) u64 64),Z475,Z475⟩,⟨(R u6 Z1073 6),Z3899,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u128 Z1617 128),Z2399⟩,⟨⟨Z612,Z3424,Z612,Z612⟩,⟨(R u57 Z1226 57),Z3972,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1832 100),Z2639⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z821 65),Z3629,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1415,Z4062,Z1415,Z1415⟩,(R Z2034 u36 36)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 Z2887 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z963,Z3810,Z963,Z963⟩,⟨Z1535,Z4153,Z1535,Z1535⟩,(R Z2299 u61 61)⟩,⟨⟨Z507,(R u128 Z3303 128),Z507,Z507⟩,⟨(R u7 Z1118 7),Z3917,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1655 1),(R u48 (R u44 Z2442 44) 48)⟩,⟨⟨(R u6 Z651 6),Z3477,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1294 u58 58),Z3988,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1863,Z2665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2804,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z869,Z3675,Z869,Z869⟩,⟨Z1436,Z4081,Z1436,Z1436⟩,(R u44 Z2121 44)⟩,⟨⟨(R u1 Z385 1),(R u128 Z3096 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z998,Z3835,Z998,Z998⟩,Z1555,Z2337⟩,⟨⟨(R u44 Z540 44),Z3325,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u71 Z1153 71),Z3935,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1717 u36 36),Z2511⟩,⟨⟨(R u7 Z691 7),Z3512,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1347 u59 59),Z4008,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1912 6),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2823,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z898,Z3729,Z898,Z898⟩,⟨Z1486,Z4100,Z1486,Z1486⟩,Z2170⟩,⟨⟨Z442,(R (R (R Z3180 u58 58) u61 61) u64 64),Z442,Z442⟩,⟨Z1032,Z3874,Z1032,Z1032⟩,Z1573,(R Z2377 u112 112)⟩,⟨⟨(R Z579 u108 108),Z3378,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1187,Z3952,Z1187,Z1187⟩,(R Z1769 u36 36),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3559,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1381,Z4026,Z1381,Z1381⟩,(R u70 Z1947 70),Z2719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2766,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z791 u112 112),Z3606,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨Z1403,Z4048,Z1403,Z1403⟩,(R u71 Z1997 71)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2858,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z939,Z3783,Z939,Z939⟩,⟨Z1513,Z4134,Z1513,Z1513⟩,(R u44 Z2239 44)⟩,⟨⟨Z484,(R u128 (R u125 Z3241 125) 128),Z484,Z484⟩,⟨Z1079,Z3903,Z1079,Z1079⟩,(R u128 Z1626 128),Z2421⟩,⟨⟨Z625,Z3441,Z625,Z625⟩,⟨(R u57 Z1234 57),Z3976,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1841 100),(R Z2645 u123 123)⟩⟩,⟨⟨⟨Z35,Z2788,Z35,Z35⟩,⟨Z845,Z3639,Z845,Z845⟩,⟨Z1419,Z4067,Z1419,Z1419⟩,(R Z2061 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 Z2896 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z973,Z3817,Z973,Z973⟩,⟨Z1539,Z4157,Z1539,Z1539⟩,(R u125 Z2305 125)⟩,⟨⟨Z516,(R u128 Z3312 128),Z516,Z516⟩,⟨(R u7 Z1126 7),Z3921,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1661,(R u48 Z2450 48)⟩,⟨⟨(R u70 Z664 70),Z3488,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1318 u89 89) u122 122),Z3994,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1875 u5 5),Z2675⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2809,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z875,Z3689,Z875,Z875⟩,⟨Z1445,Z4086,Z1445,Z1445⟩,(R u44 Z2128 44)⟩,⟨⟨(R u65 Z399 65),(R u125 (R u121 Z3137 121) 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1002,Z3841,Z1002,Z1002⟩,Z1560,(R u48 Z2342 48)⟩,⟨⟨Z554,Z3333,Z554,Z554⟩,⟨Z1163,Z3939,Z1163,Z1163⟩,Z1724,Z2548⟩,⟨⟨(R u7 Z700 7),Z3521,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1365,Z4012,Z1365,Z1365⟩,(R u6 Z1920 6),Z2691⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2833,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z905,Z3739,Z905,Z905⟩,⟨Z1491,Z4116,Z1491,Z1491⟩,Z2185⟩,⟨⟨Z451,(R (R Z3184 u58 58) u64 64),Z451,Z451⟩,⟨Z1043,Z3878,Z1043,Z1043⟩,Z1583,(R u48 Z2383 48)⟩,⟨⟨Z584,Z3385,Z584,Z584⟩,⟨Z1198,Z3958,Z1198,Z1198⟩,(R u100 Z1775 100),(R Z2593 u122 122)⟩,⟨⟨Z735,Z3568,Z735,Z735⟩,⟨Z1385,Z4030,Z1385,Z1385⟩,Z1958,(R Z2725 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2771,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z800 1),Z3613,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1407,Z4053,Z1407,Z1407⟩,(R u71 Z2003 71)⟩,⟨⟨(R u71 Z308 71),Z2865,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z948,Z3789,Z948,Z948⟩,⟨Z1520,Z4138,Z1520,Z1520⟩,Z2278⟩,⟨⟨Z493,(R u125 Z3251 125),Z493,Z493⟩,⟨(R u70 Z1095 70),Z3907,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u128 Z1633 128),(R Z2430 u112 112)⟩,⟨⟨(R u6 Z635 6),Z3456,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1271,Z3980,Z1271,Z1271⟩,(R (R u100 Z1849 100) u108 108),Z2649⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2793,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z852,Z3645,Z852,Z852⟩,⟨Z1423,Z4072,Z1423,Z1423⟩,(R u57 Z2074 57)⟩,⟨⟨Z368,Z2908,Z368,Z368⟩,⟨Z977,Z3825,Z977,Z977⟩,⟨Z1544,Z4161,Z1544,Z1544⟩,Z2329⟩,⟨⟨Z525,(R u128 (R Z3316 u112 112) 128),Z525,Z525⟩,⟨Z1132,Z3927,Z1132,Z1132⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z673 70),Z3498,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1322,Z3998,Z1322,Z1322⟩,Z1889,(R u100 Z2679 100)⟩⟩,⟨⟨⟨Z188,Z2813,Z188,Z188⟩,⟨Z882,Z3703,Z882,Z882⟩,⟨(R Z1453 u61 61),Z4091,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2142 u58 58)⟩,⟨⟨Z422,(R u125 (R u121 Z3144 121) 125),Z422,Z422⟩,⟨Z1009,Z3860,Z1009,Z1009⟩,Z1564,Z2348⟩,⟨⟨Z561,Z3351,Z561,Z561⟩,⟨Z1170,Z3944,Z1170,Z1170⟩,(R u100 Z1731 100),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z706 7),Z3534,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1373 u123 123),Z4016,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1925 6),Z2700⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2838,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z916,Z3758,Z916,Z916⟩,⟨Z1496,Z4120,Z1496,Z1496⟩,(R (R (R Z2219 u105 105) u108 108) u123 123)⟩,⟨⟨Z459,(R u128 Z3198 128),Z459,Z459⟩,⟨(R Z1055 u69 69),Z3882,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1589,(R u48 Z2388 48)⟩,⟨⟨Z592,Z3403,Z592,Z592⟩,⟨Z1207,Z3962,Z1207,Z1207⟩,Z1783,Z2607⟩,⟨⟨(R u48 Z746 48),Z3575,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨Z1389,Z4034,Z1389,Z1389⟩,(R u7 Z1968 7),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2779,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z808 1),Z3617,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1411,Z4058,Z1411,Z1411⟩,(R u48 Z2013 48)⟩,⟨⟨(R u71 Z312 71),Z2882,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z953,Z3801,Z953,Z953⟩,⟨Z1526,Z4149,Z1526,Z1526⟩,Z2287⟩,⟨⟨Z501,(R u128 Z3295 128),Z501,Z501⟩,⟨Z1105,Z3911,Z1105,Z1105⟩,(R u1 Z1647 1),(R u48 (R u44 Z2436 44) 48)⟩,⟨⟨(R u6 Z644 6),Z3467,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1286,Z3984,Z1286,Z1286⟩,Z1853,Z2656⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2800,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z860,Z3665,Z860,Z860⟩,⟨Z1430,Z4076,Z1430,Z1430⟩,(R u57 Z2081 57)⟩,⟨⟨(R u1 Z377 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z983,Z3829,Z983,Z983⟩,⟨Z1549,Z4165,Z1549,Z1549⟩,(R u48 Z2333 48)⟩,⟨⟨Z529,Z3320,Z529,Z529⟩,⟨(R u71 Z1146 71),Z3931,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1701,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z679 70),Z3506,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1339,Z4004,Z1339,Z1339⟩,(R Z1901 u69 69),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2818,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z892,Z3718,Z892,Z892⟩,⟨Z1482,Z4096,Z1482,Z1482⟩,(R (R (R Z2166 u105 105) u108 108) u122 122)⟩,⟨⟨Z431,(R u125 Z3155 125),Z431,Z431⟩,⟨(R Z1025 u5 5),Z3864,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1569,Z2362⟩,⟨⟨(R Z575 u108 108),Z3372,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1178,Z3948,Z1178,Z1178⟩,Z1746,Z2579⟩,⟨⟨(R u71 Z720 71),Z3547,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1377,Z4021,Z1377,Z1377⟩,(R u70 Z1940 70),Z2707⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2843,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z925,Z3763,Z925,Z925⟩,⟨Z1502,Z4125,Z1502,Z1502⟩,(R u48 (R u44 Z2224 44) 48)⟩,⟨⟨Z468,(R (R (R Z3232 u59 59) u61 61) u64 64),Z468,Z468⟩,⟨(R u6 Z1065 6),Z3886,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1611 u64 64),Z2394⟩,⟨⟨(R Z601 u5 5),Z3415,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1215,Z3968,Z1215,Z1215⟩,Z1798,(R Z2618 u59 59)⟩,⟨⟨(R u48 Z755 48),Z3582,(R u48 Z755 48),(R u48 Z755 48)⟩,⟨Z1393,Z4039,Z1393,Z1393⟩,(R u7 Z1976 7),Z2757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z787 u112 112),Z3598,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1400,Z4045,Z1400,Z1400⟩,(R u71 Z1991 71)⟩,⟨⟨(R u7 Z295 7),Z2853,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z933,Z3776,Z933,Z933⟩,⟨Z1510,Z4130,Z1510,Z1510⟩,(R u44 Z2233 44)⟩,⟨⟨Z477,(R (R Z3237 u59 59) u61 61),Z477,Z477⟩,⟨(R u6 Z1074 6),Z3900,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u128 Z1620 128),Z2401⟩,⟨⟨Z613,Z3425,Z613,Z613⟩,⟨(R u57 Z1229 57),Z3973,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1835 100),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2785,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z824 65),Z3632,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1416,Z4063,Z1416,Z1416⟩,(R u100 Z2038 100)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z2890 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z964,Z3811,Z964,Z964⟩,⟨Z1536,Z4154,Z1536,Z1536⟩,(R Z2300 u61 61)⟩,⟨⟨Z510,(R u128 Z3305 128),Z510,Z510⟩,⟨(R u7 Z1120 7),Z3918,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1656 1),(R u48 Z2444 48)⟩,⟨⟨(R u6 Z653 6),Z3479,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1295 u58 58),Z3989,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1866,(R Z2671 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2806,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z870,Z3677,Z870,Z870⟩,⟨Z1439,Z4083,Z1439,Z1439⟩,Z2122⟩,⟨⟨(R u1 Z386 1),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z999,Z3837,Z999,Z999⟩,Z1556,Z2339⟩,⟨⟨(R u44 Z542 44),Z3327,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u71 Z1155 71),Z3936,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1720 100),Z2541⟩,⟨⟨(R u7 Z694 7),Z3515,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1348 u59 59),Z4009,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1914 6),Z2688⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2824,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z900,Z3733,Z900,Z900⟩,⟨Z1487,Z4101,Z1487,Z1487⟩,(R u44 Z2175 44)⟩,⟨⟨Z443,(R (R (R Z3181 u58 58) u61 61) u64 64),Z443,Z443⟩,⟨Z1035,Z3875,Z1035,Z1035⟩,Z1578,(R Z2379 u112 112)⟩,⟨⟨Z580,Z3380,Z580,Z580⟩,⟨Z1191,Z3953,Z1191,Z1191⟩,(R Z1770 u36 36),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3563,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1382,Z4027,Z1382,Z1382⟩,(R u70 Z1949 70),(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2767,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z792,Z3610,Z792,Z792⟩,⟨Z1404,Z4049,Z1404,Z1404⟩,(R u71 Z1999 71)⟩,⟨⟨(R u71 Z301 71),Z2859,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z942,Z3784,Z942,Z942⟩,⟨Z1514,Z4135,Z1514,Z1514⟩,(R u48 (R u44 Z2242 44) 48)⟩,⟨⟨Z486,(R u128 Z3245 128),Z486,Z486⟩,⟨(R u70 Z1086 70),Z3904,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u128 Z1628 128),Z2425⟩,⟨⟨(R Z627 u69 69),Z3443,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1235 57),Z3977,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R u100 Z1846 100) u108 108),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2790,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z847,Z3641,Z847,Z847⟩,⟨Z1420,Z4068,Z1420,Z1420⟩,(R u57 Z2067 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 Z2899 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z974,Z3820,Z974,Z974⟩,⟨Z1540,Z4158,Z1540,Z1540⟩,(R u125 Z2310 125)⟩,⟨⟨Z519,(R u128 (R Z3313 u112 112) 128),Z519,Z519⟩,⟨(R u7 Z1127 7),Z3922,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1670 65),(R u48 (R u44 Z2453 44) 48)⟩,⟨⟨(R u70 Z667 70),Z3489,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1319 u89 89) u122 122),Z3995,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1879,(R u100 Z2676 100)⟩⟩,⟨⟨⟨Z141,Z2810,Z141,Z141⟩,⟨Z876,Z3690,Z876,Z876⟩,⟨(R Z1450 u61 61),Z4087,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u44 Z2130 44)⟩,⟨⟨(R u65 Z405 65),(R u125 (R u121 Z3138 121) 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1003,Z3854,Z1003,Z1003⟩,Z1561,(R u48 Z2343 48)⟩,⟨⟨Z555,Z3335,Z555,Z555⟩,⟨Z1164,Z3940,Z1164,Z1164⟩,Z1725,Z2551⟩,⟨⟨(R u7 Z701 7),Z3522,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4013,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1921 6),(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2834,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z907,Z3742,Z907,Z907⟩,⟨Z1492,Z4117,Z1492,Z1492⟩,(R Z2196 u59 59)⟩,⟨⟨Z453,(R u128 (R u125 Z3186 125) 128),Z453,Z453⟩,⟨(R Z1051 u69 69),Z3879,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1584,(R u48 Z2384 48)⟩,⟨⟨Z586,Z3386,Z586,Z586⟩,⟨Z1200,Z3959,Z1200,Z1200⟩,(R u100 Z1777 100),Z2594⟩,⟨⟨Z739,Z3570,Z739,Z739⟩,⟨Z1386,Z4031,Z1386,Z1386⟩,(R u7 Z1962 7),(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2776,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z802 1),Z3614,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1408,Z4054,Z1408,Z1408⟩,(R u71 Z2004 71)⟩,⟨⟨(R u71 Z309 71),Z2872,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z950,Z3791,Z950,Z950⟩,⟨Z1522,Z4139,Z1522,Z1522⟩,Z2280⟩,⟨⟨Z496,(R u128 Z3291 128),Z496,Z496⟩,⟨(R u70 Z1100 70),Z3908,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1634,(R Z2431 u112 112)⟩,⟨⟨(R u6 Z638 6),Z3458,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1274,Z3981,Z1274,Z1274⟩,(R (R u100 Z1850 100) u108 108),Z2651⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2794,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z854,Z3651,Z854,Z854⟩,⟨Z1426,Z4073,Z1426,Z1426⟩,(R u57 Z2076 57)⟩,⟨⟨(R u1 Z370 1),(R u57 Z2926 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z978,Z3826,Z978,Z978⟩,⟨Z1545,Z4162,Z1545,Z1545⟩,(R u48 Z2330 48)⟩,⟨⟨Z526,Z3317,Z526,Z526⟩,⟨(R u71 Z1139 71),Z3928,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1693,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z674 70),Z3500,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1327,Z4001,Z1327,Z1327⟩,Z1890,Z2680⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2814,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z884,Z3706,Z884,Z884⟩,⟨(R Z1454 u61 61),Z4092,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2161⟩,⟨⟨Z424,(R u125 (R u121 Z3148 121) 125),Z424,Z424⟩,⟨Z1013,Z3861,Z1013,Z1013⟩,Z1565,Z2354⟩,⟨⟨Z564,Z3352,Z564,Z564⟩,⟨Z1172,Z3945,Z1172,Z1172⟩,(R u100 Z1733 100),(R Z2565 u58 58)⟩,⟨⟨Z709,Z3543,Z709,Z709⟩,⟨(R (R Z1374 u89 89) u123 123),Z4017,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1926,Z2703⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2839,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z919,Z3759,Z919,Z919⟩,⟨Z1497,Z4121,Z1497,Z1497⟩,(R (R (R Z2220 u105 105) u108 108) u123 123)⟩,⟨⟨Z460,(R u128 Z3200 128),Z460,Z460⟩,⟨Z1057,Z3883,Z1057,Z1057⟩,Z1590,(R u48 Z2390 48)⟩,⟨⟨Z593,Z3408,Z593,Z593⟩,⟨Z1210,Z3965,Z1210,Z1210⟩,Z1784,(R Z2615 u59 59)⟩,⟨⟨(R u48 Z749 48),Z3577,(R u48 Z749 48),(R u48 Z749 48)⟩,⟨Z1390,Z4035,Z1390,Z1390⟩,(R u7 Z1971 7),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z809 1),Z3619,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1412,Z4059,Z1412,Z1412⟩,Z2014⟩,⟨⟨(R u71 Z313 71),(R Z2883 u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z956,Z3803,Z956,Z956⟩,⟨Z1531,Z4150,Z1531,Z1531⟩,Z2291⟩,⟨⟨Z503,(R u128 Z3297 128),Z503,Z503⟩,⟨Z1110,Z3912,Z1110,Z1110⟩,(R u1 Z1649 1),(R u48 Z2437 48)⟩,⟨⟨(R u6 Z647 6),Z3469,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1291 u58 58),Z3985,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1854,Z2658⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z863,Z3668,Z863,Z863⟩,⟨Z1431,Z4077,Z1431,Z1431⟩,(R u57 Z2083 57)⟩,⟨⟨(R u1 Z379 1),Z3052,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z985,Z3830,Z985,Z985⟩,⟨Z1550,Z4166,Z1550,Z1550⟩,Z2334⟩,⟨⟨(R u44 Z531 44),Z3321,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u71 Z1148 71),Z3932,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1710,(R u57 Z2503 57)⟩,⟨⟨Z682,Z3508,Z682,Z682⟩,⟨(R Z1344 u59 59),Z4005,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1902 u69 69),Z2684⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2819,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z894,Z3719,Z894,Z894⟩,⟨Z1483,Z4097,Z1483,Z1483⟩,(R (R (R Z2167 u105 105) u108 108) u122 122)⟩,⟨⟨Z433,Z3158,Z433,Z433⟩,⟨(R Z1027 u5 5),Z3866,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1570,Z2363⟩,⟨⟨(R Z576 u108 108),Z3373,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1181,Z3949,Z1181,Z1181⟩,Z1760,Z2580⟩,⟨⟨(R u71 Z721 71),Z3548,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1378,Z4022,Z1378,Z1378⟩,(R u70 Z1941 70),Z2710⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2844,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z926,Z3767,Z926,Z926⟩,⟨Z1505,Z4126,Z1505,Z1505⟩,(R u44 Z2226 44)⟩,⟨⟨Z469,(R (R (R Z3233 u59 59) u61 61) u64 64),Z469,Z469⟩,⟨(R u6 Z1067 6),Z3895,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1612 u64 64),Z2395⟩,⟨⟨(R Z602 u5 5),Z3417,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1220 57),Z3969,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1826 100),(R Z2619 u59 59)⟩,⟨⟨(R u48 Z758 48),Z3589,(R u48 Z758 48),(R u48 Z758 48)⟩,⟨Z1394,Z4041,Z1394,Z1394⟩,(R u7 Z1977 7),Z2758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2764,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z789 u112 112),Z3602,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1401,Z4046,Z1401,Z1401⟩,(R u71 Z1993 71)⟩,⟨⟨(R u7 Z296 7),Z2854,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z935,Z3778,Z935,Z935⟩,⟨Z1511,Z4131,Z1511,Z1511⟩,(R u48 (R u44 Z2235 44) 48)⟩,⟨⟨Z480,(R u128 (R u125 Z3239 125) 128),Z480,Z480⟩,⟨(R u6 Z1076 6),Z3901,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u128 Z1622 128),Z2419⟩,⟨⟨Z616,Z3434,Z616,Z616⟩,⟨(R u57 Z1231 57),Z3974,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1837 100),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z830 65),Z3633,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1417,Z4064,Z1417,Z1417⟩,(R u100 Z2043 100)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 Z2893 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z966,Z3813,Z966,Z966⟩,⟨Z1537,Z4155,Z1537,Z1537⟩,(R Z2301 u61 61)⟩,⟨⟨Z512,(R u128 Z3308 128),Z512,Z512⟩,⟨(R u7 Z1122 7),Z3919,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1658 1),(R u48 (R u44 Z2446 44) 48)⟩,⟨⟨Z656,Z3481,Z656,Z656⟩,⟨Z1309,Z3990,Z1309,Z1309⟩,Z1869,(R Z2672 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2807,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z872,Z3684,Z872,Z872⟩,⟨Z1440,Z4084,Z1440,Z1440⟩,Z2124⟩,⟨⟨Z391,(R u125 (R u121 Z3132 121) 125),Z391,Z391⟩,⟨Z1000,Z3839,Z1000,Z1000⟩,Z1558,(R u48 Z2340 48)⟩,⟨⟨(R u44 Z543 44),Z3328,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u71 Z1156 71),Z3937,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1721 100),Z2542⟩,⟨⟨(R u7 Z695 7),Z3517,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1353,Z4010,Z1353,Z1353⟩,(R u6 Z1915 6),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2829,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z902,Z3735,Z902,Z902⟩,⟨Z1488,Z4113,Z1488,Z1488⟩,(R u44 Z2179 44)⟩,⟨⟨Z448,(R (R Z3182 u61 61) u64 64),Z448,Z448⟩,⟨Z1037,Z3876,Z1037,Z1037⟩,Z1579,(R Z2381 u112 112)⟩,⟨⟨Z581,Z3382,Z581,Z581⟩,⟨Z1194,Z3954,Z1194,Z1194⟩,(R u100 Z1773 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3564,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1383,Z4028,Z1383,Z1383⟩,(R u70 Z1950 70),(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2768,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z795 1),Z3611,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1405,Z4050,Z1405,Z1405⟩,(R u71 Z2000 71)⟩,⟨⟨(R u71 Z302 71),Z2860,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z945,Z3786,Z945,Z945⟩,⟨Z1518,Z4136,Z1518,Z1518⟩,(R u44 (R Z2247 u36 36) 44)⟩,⟨⟨Z487,(R u128 Z3246 128),Z487,Z487⟩,⟨(R u70 Z1089 70),Z3905,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u128 Z1629 128),Z2427⟩,⟨⟨(R Z628 u69 69),Z3445,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1237,Z3978,Z1237,Z1237⟩,(R (R u100 Z1847 100) u108 108),Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2791,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z849,Z3642,Z849,Z849⟩,⟨Z1421,Z4070,Z1421,Z1421⟩,(R u57 Z2070 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 Z2900 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z975,Z3823,Z975,Z975⟩,⟨Z1541,Z4159,Z1541,Z1541⟩,(R u125 Z2318 125)⟩,⟨⟨Z521,(R u128 (R Z3314 u112 112) 128),Z521,Z521⟩,⟨(R u7 Z1129 7),Z3925,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1673 65),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u70 Z668 70),Z3491,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3996,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1881,Z2677⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2811,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z878,Z3696,Z878,Z878⟩,⟨(R Z1451 u61 61),Z4088,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u44 Z2132 44)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u125 (R u121 Z3142 121) 125),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1004,Z3858,Z1004,Z1004⟩,Z1562,(R u48 Z2345 48)⟩,⟨⟨Z556,Z3339,Z556,Z556⟩,⟨Z1167,Z3942,Z1167,Z1167⟩,Z1727,Z2554⟩,⟨⟨(R u7 Z703 7),Z3524,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4014,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1923 6),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2835,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z911,Z3749,Z911,Z911⟩,⟨Z1493,Z4118,Z1493,Z1493⟩,Z2214⟩,⟨⟨Z454,(R u128 (R u125 Z3187 125) 128),Z454,Z454⟩,⟨(R Z1053 u69 69),Z3880,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1586,(R u48 Z2385 48)⟩,⟨⟨Z587,Z3388,Z587,Z587⟩,⟨Z1202,Z3960,Z1202,Z1202⟩,(R u100 Z1778 100),Z2595⟩,⟨⟨Z742,Z3572,Z742,Z742⟩,⟨Z1387,Z4032,Z1387,Z1387⟩,(R u7 Z1965 7),(R u125 Z2728 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2777,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z804 1),Z3615,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1409,Z4056,Z1409,Z1409⟩,Z2005⟩,⟨⟨(R u71 Z310 71),(R Z2880 u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z951,Z3792,Z951,Z951⟩,⟨Z1523,Z4147,Z1523,Z1523⟩,Z2283⟩,⟨⟨Z498,(R u128 Z3292 128),Z498,Z498⟩,⟨(R u70 Z1102 70),Z3909,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1640,(R Z2432 u112 112)⟩,⟨⟨(R u6 Z641 6),Z3462,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1277,Z3982,Z1277,Z1277⟩,(R (R u100 Z1851 100) u108 108),Z2652⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2796,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z856,Z3661,Z856,Z856⟩,⟨Z1428,Z4074,Z1428,Z1428⟩,(R u57 Z2078 57)⟩,⟨⟨(R u1 Z373 1),(R u57 Z2927 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z979,Z3827,Z979,Z979⟩,⟨Z1546,Z4163,Z1546,Z1546⟩,(R u48 Z2331 48)⟩,⟨⟨Z527,Z3318,Z527,Z527⟩,⟨(R u71 Z1142 71),Z3929,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1698,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z676 70),Z3501,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1328,Z4002,Z1328,Z1328⟩,Z1895,(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2815,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z886,Z3710,Z886,Z886⟩,⟨(R Z1475 u89 89),Z4093,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122)⟩,⟨⟨Z427,(R u125 (R u121 Z3149 121) 125),Z427,Z427⟩,⟨Z1019,Z3862,Z1019,Z1019⟩,Z1566,Z2360⟩,⟨⟨Z567,Z3353,Z567,Z567⟩,⟨Z1174,Z3946,Z1174,Z1174⟩,Z1736,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3545,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1375,Z4018,Z1375,Z1375⟩,(R u70 Z1935 70),Z2704⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2840,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z921,Z3760,Z921,Z921⟩,⟨Z1499,Z4122,Z1499,Z1499⟩,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨Z463,Z3211,Z463,Z463⟩,⟨(R u6 Z1060 6),Z3884,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1609 u64 64),(R u48 Z2392 48)⟩,⟨⟨Z596,Z3412,Z596,Z596⟩,⟨Z1212,Z3966,Z1212,Z1212⟩,Z1786,(R Z2616 u59 59)⟩,⟨⟨Z751,Z3579,Z751,Z751⟩,⟨Z1391,Z4037,Z1391,Z1391⟩,(R u7 Z1973 7),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2781,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z811 1),Z3620,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1413,Z4060,Z1413,Z1413⟩,(R u48 Z2019 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2884 u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z960,Z3805,Z960,Z960⟩,⟨Z1532,Z4151,Z1532,Z1532⟩,Z2294⟩,⟨⟨Z504,(R u128 Z3299 128),Z504,Z504⟩,⟨(R u7 Z1113 7),Z3913,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1650 1),(R u48 Z2439 48)⟩,⟨⟨(R u6 Z648 6),Z3470,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1292 u58 58),Z3986,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1858,Z2660⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2802,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z866,Z3670,Z866,Z866⟩,⟨Z1433,Z4079,Z1433,Z1433⟩,Z2086⟩,⟨⟨(R u1 Z382 1),(R u44 Z3072 44),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z991,Z3832,Z991,Z991⟩,⟨Z1552,Z4167,Z1552,Z1552⟩,Z2335⟩,⟨⟨(R u44 Z534 44),Z3322,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u71 Z1150 71),Z3933,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1715 u36 36),(R u57 Z2505 57)⟩,⟨⟨Z686,Z3509,Z686,Z686⟩,⟨(R Z1345 u59 59),Z4006,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1905,(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2820,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z896,Z3721,Z896,Z896⟩,⟨Z1484,Z4098,Z1484,Z1484⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z437,Z3178,Z437,Z437⟩,⟨(R Z1028 u5 5),Z3868,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1571,Z2372⟩,⟨⟨(R Z577 u108 108),Z3375,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1184,Z3950,Z1184,Z1184⟩,Z1763,Z2583⟩,⟨⟨(R u71 Z723 71),Z3550,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1379,Z4023,Z1379,Z1379⟩,(R u70 Z1944 70),Z2712⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2845,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z928,Z3773,Z928,Z928⟩,⟨Z1506,Z4127,Z1506,Z1506⟩,(R u44 Z2227 44)⟩,⟨⟨Z472,(R (R (R Z3234 u59 59) u61 61) u64 64),Z472,Z472⟩,⟨(R u6 Z1069 6),Z3896,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1613 u64 64),Z2396⟩,⟨⟨Z607,Z3418,Z607,Z607⟩,⟨(R u57 Z1223 57),Z3970,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1828 100),(R Z2620 u59 59)⟩,⟨⟨Z760,Z3591,Z760,Z760⟩,⟨Z1395,Z4042,Z1395,Z1395⟩,(R u7 Z1978 7),Z2759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2765,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z790 u112 112),Z3603,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨Z1402,Z4047,Z1402,Z1402⟩,(R u71 Z1994 71)⟩,⟨⟨(R u7 Z297 7),Z2856,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z937,Z3780,Z937,Z937⟩,⟨Z1512,Z4133,Z1512,Z1512⟩,(R u48 (R u44 Z2236 44) 48)⟩,⟨⟨Z481,(R u128 (R u125 Z3240 125) 128),Z481,Z481⟩,⟨(R u6 Z1077 6),Z3902,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u128 Z1623 128),Z2420⟩,⟨⟨Z619,Z3437,Z619,Z619⟩,⟨(R u57 Z1232 57),Z3975,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1838 100),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z840 u89 89) u113 113),Z3635,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1418,Z4066,Z1418,Z1418⟩,(R u100 Z2049 100)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 Z2894 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z972,Z3816,Z972,Z972⟩,⟨Z1538,Z4156,Z1538,Z1538⟩,(R Z2302 u61 61)⟩,⟨⟨Z513,(R u128 (R Z3311 u112 112) 128),Z513,Z513⟩,⟨(R u7 Z1124 7),Z3920,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1659 1),(R u48 (R u44 Z2448 44) 48)⟩,⟨⟨(R u70 Z661 70),Z3486,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3993,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1874 u5 5),Z2674⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2808,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z873,Z3686,Z873,Z873⟩,⟨Z1442,Z4085,Z1442,Z1442⟩,Z2126⟩,⟨⟨(R u65 Z396 65),(R u125 (R u121 Z3136 121) 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1001,Z3840,Z1001,Z1001⟩,Z1559,(R u48 Z2341 48)⟩,⟨⟨Z548,Z3331,Z548,Z548⟩,⟨Z1158,Z3938,Z1158,Z1158⟩,(R u100 Z1722 100),Z2545⟩,⟨⟨(R u7 Z697 7),Z3519,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1356,Z4011,Z1356,Z1356⟩,(R u6 Z1918 6),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2830,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z903,Z3737,Z903,Z903⟩,⟨Z1490,Z4114,Z1490,Z1490⟩,Z2181⟩,⟨⟨Z450,(R (R Z3183 u58 58) u61 61),Z450,Z450⟩,⟨Z1039,Z3877,Z1039,Z1039⟩,Z1582,Z2382⟩,⟨⟨Z583,Z3384,Z583,Z583⟩,⟨Z1196,Z3957,Z1196,Z1196⟩,(R u100 Z1774 100),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z732 71),Z3566,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1384,Z4029,Z1384,Z1384⟩,(R u70 Z1951 70),(R Z2724 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2770,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z798 1),Z3612,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1406,Z4052,Z1406,Z1406⟩,(R u71 Z2002 71)⟩,⟨⟨(R u71 Z303 71),Z2862,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z947,Z3787,Z947,Z947⟩,⟨Z1519,Z4137,Z1519,Z1519⟩,Z2276⟩,⟨⟨Z490,(R u128 Z3247 128),Z490,Z490⟩,⟨(R u70 Z1093 70),Z3906,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u128 Z1631 128),(R Z2429 u112 112)⟩,⟨⟨Z633,Z3446,Z633,Z633⟩,⟨Z1269,Z3979,Z1269,Z1269⟩,(R u100 Z1848 100),Z2648⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2792,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z850,Z3644,Z850,Z850⟩,⟨Z1422,Z4071,Z1422,Z1422⟩,(R u57 Z2072 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 Z2903 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z976,Z3824,Z976,Z976⟩,⟨Z1543,Z4160,Z1543,Z1543⟩,(R Z2324 u105 105)⟩,⟨⟨Z522,(R u128 (R Z3315 u112 112) 128),Z522,Z522⟩,⟨(R u7 Z1130 7),Z3926,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1679 65),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z670 70),Z3495,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1321 u122 122),Z3997,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1884,Z2678⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2812,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z880,Z3701,Z880,Z880⟩,⟨(R Z1452 u61 61),Z4089,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2135⟩,⟨⟨Z421,(R u125 (R u121 Z3143 121) 125),Z421,Z421⟩,⟨Z1008,Z3859,Z1008,Z1008⟩,Z1563,Z2346⟩,⟨⟨Z558,Z3341,Z558,Z558⟩,⟨Z1168,Z3943,Z1168,Z1168⟩,(R u100 Z1730 100),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z704 7),Z3531,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4015,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1924 6),Z2695⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2837,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z913,Z3756,Z913,Z913⟩,⟨Z1494,Z4119,Z1494,Z1494⟩,(R (R (R Z2217 u105 105) u108 108) u123 123)⟩,⟨⟨Z457,(R u128 (R u125 Z3188 125) 128),Z457,Z457⟩,⟨(R Z1054 u69 69),Z3881,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1587,(R u48 Z2386 48)⟩,⟨⟨Z590,Z3390,Z590,Z590⟩,⟨Z1204,Z3961,Z1204,Z1204⟩,(R u100 Z1780 100),Z2601⟩,⟨⟨Z745,Z3574,Z745,Z745⟩,⟨Z1388,Z4033,Z1388,Z1388⟩,(R u7 Z1967 7),(R Z2749 u113 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z806 1),Z3616,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1410,Z4057,Z1410,Z1410⟩,Z2011⟩,⟨⟨(R u71 Z311 71),(R Z2881 u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z952,Z3793,Z952,Z952⟩,⟨Z1525,Z4148,Z1525,Z1525⟩,Z2285⟩,⟨⟨Z500,(R u128 Z3294 128),Z500,Z500⟩,⟨(R u70 Z1103 70),Z3910,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1644 1),(R Z2433 u112 112)⟩,⟨⟨(R u6 Z642 6),Z3465,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1280,Z3983,Z1280,Z1280⟩,Z1852,Z2654⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2797,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z858,Z3663,Z858,Z858⟩,⟨Z1429,Z4075,Z1429,Z1429⟩,(R u57 Z2080 57)⟩,⟨⟨(R u1 Z376 1),(R u57 Z2928 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z982,Z3828,Z982,Z982⟩,⟨Z1547,Z4164,Z1547,Z1547⟩,(R u48 Z2332 48)⟩,⟨⟨Z528,Z3319,Z528,Z528⟩,⟨(R u71 Z1144 71),Z3930,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1699,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z677 70),Z3505,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1333,Z4003,Z1333,Z1333⟩,(R Z1900 u69 69),Z2682⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2817,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z889,Z3716,Z889,Z889⟩,⟨Z1481,Z4095,Z1481,Z1481⟩,(R (R Z2165 u105 105) u108 108)⟩,⟨⟨Z428,(R u125 (R u121 Z3150 121) 125),Z428,Z428⟩,⟨Z1022,Z3863,Z1022,Z1022⟩,Z1567,Z2361⟩,⟨⟨Z574,Z3357,Z574,Z574⟩,⟨Z1176,Z3947,Z1176,Z1176⟩,Z1744,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3546,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1376,Z4019,Z1376,Z1376⟩,(R u70 Z1938 70),Z2706⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2841,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z924,Z3762,Z924,Z924⟩,⟨Z1500,Z4123,Z1500,Z1500⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z466,Z3231,Z466,Z466⟩,⟨(R u6 Z1063 6),Z3885,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1610 u64 64),Z2393⟩,⟨⟨Z599,Z3413,Z599,Z599⟩,⟨Z1213,Z3967,Z1213,Z1213⟩,Z1789,Z2617⟩,⟨⟨(R u48 Z752 48),Z3581,(R u48 Z752 48),(R u48 Z752 48)⟩,⟨Z1392,Z4038,Z1392,Z1392⟩,(R u7 Z1974 7),Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2782,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z814,Z3627,Z814,Z814⟩,⟨Z1414,Z4061,Z1414,Z1414⟩,(R u48 Z2025 48)⟩,⟨⟨Z315,(R Z2885 u64 64),Z315,Z315⟩,⟨Z962,Z3806,Z962,Z962⟩,⟨Z1534,Z4152,Z1534,Z1534⟩,(R Z2297 u61 61)⟩,⟨⟨Z506,(R u128 Z3301 128),Z506,Z506⟩,⟨(R u7 Z1116 7),Z3914,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1653 1),(R u48 (R u44 Z2440 44) 48)⟩,⟨⟨(R u6 Z650 6),Z3472,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1293 u58 58),Z3987,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1860,Z2662⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2803,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z868,Z3672,Z868,Z868⟩,⟨Z1434,Z4080,Z1434,Z1434⟩,Z2117⟩,⟨⟨(R u1 Z383 1),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z992,Z3833,Z992,Z992⟩,Z1553,Z2336⟩,⟨⟨(R u44 Z537 44),Z3323,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u71 Z1152 71),Z3934,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1716 u36 36),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z688 7),Z3510,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1346 u59 59),Z4007,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1909 6),Z2686⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2821,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z897,Z3722,Z897,Z897⟩,⟨Z1485,Z4099,Z1485,Z1485⟩,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨Z440,(R (R (R Z3179 u58 58) u61 61) u64 64),Z440,Z440⟩,⟨Z1031,Z3873,Z1031,Z1031⟩,Z1572,Z2374⟩,⟨⟨(R Z578 u108 108),Z3376,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1186,Z3951,Z1186,Z1186⟩,(R Z1768 u36 36),Z2586⟩,⟨⟨(R u71 Z726 71),Z3555,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1380,Z4025,Z1380,Z1380⟩,(R u70 Z1946 70),Z2713⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2849,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z929,Z3774,Z929,Z929⟩,⟨Z1508,Z4128,Z1508,Z1508⟩,(R u48 (R u44 Z2229 44) 48)⟩,⟨⟨Z474,(R (R Z3235 u61 61) u64 64),Z474,Z474⟩,⟨(R u6 Z1071 6),Z3897,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1614,Z2398⟩,⟨⟨Z610,Z3422,Z610,Z610⟩,⟨(R u57 Z1225 57),Z3971,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1829 100),Z2627⟩,⟨⟨Z771,Z3593,Z771,Z771⟩,⟨Z1398,Z4043,Z1398,Z1398⟩,Z1979,Z2760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476559 ok2476559)
