import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2439041 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 139100905971869) (lf 7181475939) (lf 3514795)) (node (lf 14966595743) (lf 1026932878649893058) (lf 13355929156955920744490) (lf 131952670539816)) (node (lf 8560118009301034123400) (lf 16040714439) (lf 1085498367919390896) (lf 138552693194836)) (node (lf 103916265447573) (lf 51133398278219) (lf 3244301) (lf 103916265447573))) (node (node (lf 1695903) (lf 140200686117047) (lf 130307497435301) (lf 3482023)) (node (lf 1351717) (lf 1646665) (lf 132507057873101) (lf 139650057355316)) (node (lf 12684992677) (lf 6107586627) (lf 2089213) (lf 136354743648356)) (node (lf 104465954168982) (lf 14832853197) (lf 3522857) (lf 104465954168982))) (node (node (lf 47832446984211) (lf 106115691323553) (lf 7047258153) (lf 3416479)) (node (lf 125906229502117) (lf 58829979623499) (lf 8523751535) (lf 117660227125306)) (node (lf 12819226791) (lf 120960574849172) (lf 2089087) (lf 12819226791)) (node (lf 136902151184567) (lf 69825364418591) (lf 3391803) (lf 136902151184567))) (node (node (lf 10805813403) (lf 55530236715075) (lf 132506789388457) (lf 1867876)) (node (lf 100066833784994) (lf 15906480325) (lf 1144045712696787118) (lf 139650862661696)) (node (lf 3557187619) (lf 66526426882121) (lf 3187075) (lf 3557187619)) (node (lf 33539064504349) (lf 14967087313) (lf 3424597) (lf 33539064504349)))) (node (node (node (lf 13020446866) (lf 1564735) (lf 811075) (lf 3457381)) (node (lf 14966579351) (lf 1630279) (lf 68727060930667) (lf 100067638165556)) (node (lf 58827831894059) (lf 1513271052884099148) (lf 811059) (lf 128657222615126)) (node (lf 103366442524820) (lf 12765570287955625000986) (lf 3211535) (lf 103366442524820))) (node (node (lf 1812111379) (lf 140200551833759) (lf 129757741613220) (lf 3473779)) (node (lf 29140078370853) (lf 99135754527527676485877768) (lf 132507057823949) (lf 116560447045686)) (node (lf 1433647) (lf 48933972254741) (lf 2089195) (lf 136355146301546)) (node (lf 35737953558581) (lf 16980353237) (lf 3178801) (lf 35737953558581))) (node (node (lf 118209782145171) (lf 106115288670369) (lf 8121032777) (lf 3408255)) (node (lf 1026919682631073957) (lf 120410416455883) (lf 69826438324303) (lf 136351925076026)) (node (lf 11216124826914795126824) (lf 52232641372183) (lf 17114718431) (lf 11216124826914795126824)) (node (lf 136901614280873) (lf 17114587355) (lf 3522881) (lf 136901614280873))) (node (node (lf 12684894365) (lf 55531042054213) (lf 136905372803273) (lf 2064508)) (node (lf 89464347790445215167578120) (lf 5436465223) (lf 132507192107241) (lf 125357748158536)) (node (lf 3691405331) (lf 136903762043093) (lf 3293443) (lf 3691405331)) (node (lf 106115557187765) (lf 14966988961) (lf 3359063) (lf 106115557187765)))) (node (node (node (lf 1638537) (lf 34638576148527) (lf 1876069) (lf 3408231)) (node (lf 12953329823) (lf 5839052867) (lf 68726792478797) (lf 116560312827956)) (node (lf 96218878664867) (lf 16174948557) (lf 8120901689) (lf 139652339056726)) (node (lf 31339772698647) (lf 1810525) (lf 3277079) (lf 31339772698647))) (node (node (lf 1220629) (lf 9371810785588751483038) (lf 1612349146718289958) (lf 3375481)) (node (lf 10773132750418941878306) (lf 128107132035271) (lf 139104127590605) (lf 128655075131446)) (node (lf 7449468971) (lf 12544200348022960848916) (lf 1925307) (lf 138554572243056)) (node (lf 66524279136297) (lf 139103053717709) (lf 3506485) (lf 66524279136297))) (node (node (lf 1269787) (lf 869299194036617376) (lf 62129454227529) (lf 1474612)) (node (lf 3691323431) (lf 5436448837) (lf 140203907735787) (lf 116561118134336)) (node (lf 132504104607919) (lf 119311441649815) (lf 8523849793) (lf 132504104607919)) (node (lf 34638710399019) (lf 14967038111) (lf 3342663) (lf 34638710399019))) (node (node (lf 14832607389) (lf 117111747289283) (lf 1117024664621449416) (lf 102265856147496)) (node (lf 101716705222821) (lf 7449862223) (lf 132507192074417) (lf 138551887888456)) (node (lf 33538661834789) (lf 14564368585) (lf 3514795) (lf 33538661834789)) (node (lf 103916399665325) (lf 14564335777) (lf 3490135) (lf 103916399665325)))) (node (node (node (lf 1679533) (lf 69823216705567) (lf 13134550210374361710628) (lf 3539303)) (node (lf 2886000675) (lf 118211393167559) (lf 68726792429645) (lf 128654940913716)) (node (lf 7315234853) (lf 6107603027) (lf 16712007864) (lf 136354072559706)) (node (lf 11437260579666835947542) (lf 68725718605901) (lf 3227943) (lf 11437260579666835947542))) (node (node (lf 117110136348821) (lf 106115691421881) (lf 1908841) (lf 3187075)) (node (lf 125906229436579) (lf 7969930299079227113608) (lf 9298226494919463764140) (lf 139650191573046)) (node (lf 12819243183) (lf 121510330671253) (lf 8389500989) (lf 139654889193596)) (node (lf 106115288719541) (lf 52232909938767) (lf 3424567) (lf 106115288719541))) (node (node (lf 837756402579759250) (lf 13624713411) (lf 57731139051561) (lf 1638472)) (node (lf 100616656707747) (lf 14027432133) (lf 140203773485231) (lf 128655746220096)) (node (lf 864788446912544936) (lf 122060220711062) (lf 8389599345) (lf 864788446912544936)) (node (lf 1548349) (lf 140202699579599) (lf 3211601) (lf 1548349))) (node (node (lf 6375596055) (lf 125907840344261) (lf 1117024664621220008) (lf 117659019165736)) (node (lf 6789194545579406164104) (lf 16040730831) (lf 132507057660081) (lf 125358553464916)) (node (lf 11363464596172608782356) (lf 1117012018962530504) (lf 3211529) (lf 11363464596172608782356)) (node (lf 139101174472885) (lf 122060556337312) (lf 3440987) (lf 139101174472885))))) (node (node (node (node (lf 1335443) (lf 9298023808194401697964) (lf 6778806339) (lf 3375461)) (node (lf 10671579287) (lf 1026937276696404162) (lf 13355938164155175485482) (lf 136350717116456)) (node (lf 8560118009301034107016) (lf 16040845519) (lf 1085498367650955440) (lf 139652204838996)) (node (lf 101716973625493) (lf 51133398278171) (lf 3293453) (lf 101716973625493))) (node (node (lf 1695919) (lf 140200686117039) (lf 129757943210180) (lf 3359091)) (node (lf 29139809902627) (lf 57729259987013) (lf 132507057873069) (lf 102266795671606)) (node (lf 15906218149) (lf 6107586579) (lf 2072811) (lf 138553766936676)) (node (lf 101167352037526) (lf 16980353243) (lf 3162411) (lf 101167352037526))) (node (node (lf 47832447049751) (lf 106115557171377) (lf 8121098345) (lf 3441021)) (node (lf 810742502202319010) (lf 58829979639883) (lf 8523735147) (lf 125356808634426)) (node (lf 16040452263) (lf 1761367) (lf 8523735135) (lf 16040452263)) (node (lf 136901614297257) (lf 12913288357382577569822) (lf 3440955) (lf 136901614297257))) (node (node (lf 10537361557) (lf 46734412128323) (lf 136904835899593) (lf 1917034)) (node (lf 100067236438178) (lf 15906611405) (lf 1974385) (lf 116561655005256)) (node (lf 3557187603) (lf 66526426865737) (lf 3195139) (lf 3557187603)) (node (lf 68723570860085) (lf 14967087265) (lf 3473749) (lf 68723570860085)))) (node (node (node (lf 17717067785) (lf 35738356244535) (lf 811043) (lf 3506533)) (node (lf 14966841503) (lf 4899528771) (lf 68726792478821) (lf 102266661453876)) (node (lf 58827831861283) (lf 14027448525) (lf 679987) (lf 131955757547606)) (node (lf 101167217803412) (lf 14967087323) (lf 3244303) (lf 101167217803412))) (node (node (lf 10134659219) (lf 7084410014100092207262) (lf 1062977070777794724) (lf 3506547)) (node (lf 55528357437477) (lf 99135754527527676485861384) (lf 132507057823917) (lf 117659958689846)) (node (lf 4228259887) (lf 12544200349672429731908) (lf 2089179) (lf 138554169589866)) (node (lf 31339772813353) (lf 14832803997) (lf 3375413) (lf 31339772813353))) (node (node (lf 118209782210711) (lf 869299194305118384) (lf 8121032745) (lf 3441023)) (node (lf 1368103) (lf 129207314784459) (lf 69826438324271) (lf 138550948364346)) (node (lf 11216124835161333678124) (lf 12617996333166656897094) (lf 140203706269886) (lf 11216124835161333678124)) (node (lf 136902151184553) (lf 14967070879) (lf 3547567) (lf 136902151184553))) (node (node (lf 14832378013) (lf 55531042086981) (lf 136905372803241) (lf 2080894)) (node (lf 89464347826477860678582280) (lf 5302214727) (lf 132507192107217) (lf 128656283091016)) (node (lf 3959840803) (lf 14564384969) (lf 3350935) (lf 3959840803)) (node (lf 106115557187757) (lf 14832836817) (lf 3408215) (lf 106115557187757)))) (node (node (node (lf 147339658756124) (lf 34638576148511) (lf 59930162274341) (lf 3424615)) (node (lf 12953329821) (lf 5839118407) (lf 68727060930661) (lf 117659824472116)) (node (lf 129204361732267) (lf 16174948553) (lf 1693419987324829752) (lf 125358956118106)) (node (lf 30239992635415) (lf 51133398294605) (lf 3293463) (lf 30239992635415))) (node (node (lf 46732801122323) (lf 9371806279240076607646) (lf 1612345847780524070) (lf 3408249)) (node (lf 95119098552483) (lf 119311039013061) (lf 139104127590573) (lf 131953610063926)) (node (lf 7449468967) (lf 121510599237829) (lf 1794235) (lf 139654083887216)) (node (lf 35737953542185) (lf 139103053717661) (lf 3522869) (lf 35737953542185))) (node (node (lf 50031738724379) (lf 869298094524989600) (lf 62129454227497) (lf 1490998)) (node (lf 3691307043) (lf 6241755205) (lf 132507192090799) (lf 117660629778496)) (node (lf 106114751766697) (lf 122060287959238) (lf 8523817073) (lf 106114751766697)) (node (lf 34638576115755) (lf 17114587343) (lf 3375433) (lf 34638576115755))) (node (node (lf 1302559) (lf 125907840311491) (lf 1117024664621449384) (lf 105564391079976)) (node (lf 128104984289445) (lf 14027448523) (lf 132507191877809) (lf 139651399532616)) (node (lf 33538661834773) (lf 16711885013) (lf 3547567) (lf 33538661834773)) (node (lf 103916399665309) (lf 122060556402896) (lf 3539287) (lf 103916399665309)))) (node (node (node (lf 13691617436) (lf 106115691405495) (lf 13134568226422339960868) (lf 3359083)) (node (lf 11208532131) (lf 118211393151171) (lf 68726792429613) (lf 131953475846196)) (node (lf 7315365933) (lf 5704933443) (lf 16711876792) (lf 138553095848026)) (node (lf 11437233557518980268054) (lf 68725718605853) (lf 3375401) (lf 11437233557518980268054))) (node (node (lf 98966516703378) (lf 106115691421873) (lf 7584161893) (lf 3219847)) (node (lf 99517413531813) (lf 8560262142083443769480) (lf 1957999) (lf 105565599039546)) (node (lf 16040468655) (lf 120960776315076) (lf 1711436585126035516) (lf 16040468655)) (node (lf 101717107974313) (lf 69825364451415) (lf 3473719) (lf 101717107974313))) (node (node (lf 1286173) (lf 111063963566275) (lf 66527500509225) (lf 1736788)) (node (lf 100617059377319) (lf 14832771277) (lf 1144046262788374734) (lf 131954281152576)) (node (lf 1080961229026328744) (lf 1777753) (lf 8389599297) (lf 1080961229026328744)) (node (lf 35738222026805) (lf 140202699579551) (lf 3342673) (lf 35738222026805))) (node (node (lf 10805829787) (lf 125908377215173) (lf 1925227) (lf 119858042454056)) (node (lf 8560118009301034123428) (lf 14966972619) (lf 132506789224625) (lf 128657088397396)) (node (lf 11363446580124630417428) (lf 1794139) (lf 3227913) (lf 11363446580124630417428)) (node (lf 139101174472877) (lf 122060287901856) (lf 3342685) (lf 139101174472877))))) (node (node (node (node (lf 1597587) (lf 9298023808194401697948) (lf 6778806307) (lf 3391845)) (node (lf 12819095707) (lf 1026937276964839618) (lf 1941613) (lf 138549740404776)) (node (lf 1400875) (lf 8781650092566125297862) (lf 1085497268139327664) (lf 119861129461846)) (node (lf 103915996881045) (lf 52232909905995) (lf 3326221) (lf 103915996881045))) (node (node (lf 13825851550) (lf 140200686117023) (lf 129757943210148) (lf 3391859)) (node (lf 55528088969251) (lf 99135754527527676485877828) (lf 139104127639781) (lf 105565330604086)) (node (lf 15906349229) (lf 1744981) (lf 2072795) (lf 139653278580836)) (node (lf 104465886920854) (lf 14832853149) (lf 3244331) (lf 104465886920854))) (node (node (lf 1252030385236402194) (lf 106115557171361) (lf 7584161865) (lf 3359103)) (node (lf 1026915284316102818) (lf 58829979607107) (lf 7449960527) (lf 128655343566906)) (node (lf 16040583343) (lf 52232641470487) (lf 8523735103) (lf 16040583343)) (node (lf 106115288703145) (lf 14967070935) (lf 3522875) (lf 106115288703145))) (node (node (lf 12684861595) (lf 55531042021443) (lf 136904835899561) (lf 1966192)) (node (lf 1384489) (lf 8707854109071898132676) (lf 7584210993) (lf 117661166649416)) (node (lf 3959873587) (lf 14564384981) (lf 3219847) (lf 3959873587)) (node (lf 35738221977629) (lf 14967054545) (lf 3490133) (lf 35738221977629)))) (node (node (node (lf 17717329929) (lf 69823350956091) (lf 7181459523) (lf 3539301)) (node (lf 158331889238044) (lf 5302198343) (lf 59930565189709) (lf 105565196386356)) (node (lf 10994520702001000833058) (lf 14027448521) (lf 203416228479026) (lf 136353804124246)) (node (lf 103366241058964) (lf 14967070875) (lf 3260687) (lf 103366241058964))) (node (node (lf 10403094675) (lf 9371810785588751548590) (lf 7449894951) (lf 3539315)) (node (lf 55528894308389) (lf 114912455614661) (lf 139104396091597) (lf 119858981978166)) (node (lf 7449485359) (lf 12544200349672429731860) (lf 2089147) (lf 139653681234026)) (node (lf 66524279136309) (lf 16980353229) (lf 3391797) (lf 66524279136309))) (node (node (lf 100066162565266) (lf 869299194305118368) (lf 7047028777) (lf 3473791)) (node (lf 2751782947) (lf 1053955576194228418) (lf 8523735119) (lf 139650460008506)) (node (lf 106114751783085) (lf 12617996333166656897046) (lf 8523849849) (lf 106114751783085)) (node (lf 864792845495992488) (lf 14967038159) (lf 3457347) (lf 864792845495992488))) (node (node (lf 12684861589) (lf 117111478853827) (lf 132506789159081) (lf 98967321215016)) (node (lf 128104447402149) (lf 6375989319) (lf 132507192107185) (lf 131954818023496)) (node (lf 3959840787) (lf 16711885015) (lf 3416479) (lf 3959840787)) (node (lf 106115557187741) (lf 14832836769) (lf 3424599) (lf 106115557187741)))) (node (node (node (lf 1417373) (lf 69823216705591) (lf 13134568226422340206660) (lf 3457383)) (node (lf 105563922088092) (lf 12027664488512367419458) (lf 62129722662989) (lf 119858847760436)) (node (lf 1053944579064430763) (lf 1080978823360118984) (lf 136904835801273) (lf 128657491050586)) (node (lf 34638307581975) (lf 68725718605909) (lf 3293473) (lf 34638307581975))) (node (node (lf 46732801187861) (lf 1581121) (lf 1612349146718060582) (lf 3449251)) (node (lf 99517145063587) (lf 128107132035269) (lf 9298240007368016167116) (lf 136351656640566)) (node (lf 7449600047) (lf 121510599237781) (lf 2072701) (lf 138555109113976)) (node (lf 66524816023605) (lf 9298154428528259072156) (lf 3359031) (lf 66524816023605))) (node (node (lf 50031738740763) (lf 97322144410151951708749891) (lf 66527500738633) (lf 1523770)) (node (lf 3691372583) (lf 7315497029) (lf 140203907735759) (lf 119859653066816)) (node (lf 132504104607917) (lf 122060287959190) (lf 8523817025) (lf 132504104607917)) (node (lf 11584834534455804051498) (lf 17114587295) (lf 3408201) (lf 11584834534455804051498))) (node (node (lf 2080595991) (lf 125908377182403) (lf 1080992018976014504) (lf 109962437656616)) (node (lf 128105521160357) (lf 14027448519) (lf 132507057856721) (lf 117661971955796)) (node (lf 31339638464533) (lf 136903762026697) (lf 3383707) (lf 31339638464533)) (node (lf 106115557138605) (lf 999920078052524192) (lf 3359067) (lf 106115557138605)))) (node (node (node (lf 148439304618014) (lf 106115691372719) (lf 130307766132933) (lf 3391851)) (node (lf 11476983971) (lf 113263121064130) (lf 132507057873125) (lf 136351522422836)) (node (lf 11879686309) (lf 5704933395) (lf 136904768684216) (lf 128658162139236)) (node (lf 11437260579116744491030) (lf 12839492372788972978204) (lf 3408169) (lf 11437260579116744491030))) (node (node (lf 116558702747794) (lf 106115691421857) (lf 8121032805) (lf 3375485)) (node (lf 125905692598437) (lf 8560262142083443753096) (lf 7584211051) (lf 109963645616186)) (node (lf 11745452199) (lf 120960776315028) (lf 16980484285) (lf 11745452199)) (node (lf 136901614297269) (lf 52232909938719) (lf 3522871) (lf 136901614297269))) (node (node (lf 1946378261) (lf 1613893) (lf 136905372803301) (lf 1753174)) (node (lf 100617059360931) (lf 15906513101) (lf 1144046262788374702) (lf 136352327729216)) (node (lf 3691421747) (lf 48934106603593) (lf 8389533761) (lf 3691421747)) (node (lf 68723839311931) (lf 9371950412022486253726) (lf 3375445) (lf 68723839311931))) (node (node (lf 10805829783) (lf 125908377247941) (lf 13355938164705535475786) (lf 125355600674856)) (node (lf 8560081976655523119240) (lf 16040714443) (lf 1085498367919587536) (lf 131955623329876)) (node (lf 11363464594523139899412) (lf 52233044189259) (lf 3178765) (lf 11363464594523139899412)) (node (lf 139101174472861) (lf 120960776274080) (lf 3318163) (lf 139101174472861))))) (node (node (node (node (lf 1597603) (lf 9298010295745849426076) (lf 876643) (lf 3424613)) (node (lf 12819095703) (lf 1026937276964864197) (lf 62129722712165) (lf 139649252048936)) (node (lf 58827831877675) (lf 1712209) (lf 811091) (lf 125358687682646)) (node (lf 103366442524836) (lf 12765570287955625001034) (lf 3162383) (lf 103366442524836))) (node (node (lf 1543675923) (lf 140200551833775) (lf 127558718357668) (lf 3424627)) (node (lf 55528894275619) (lf 99135754527523827993837576) (lf 139104396091621) (lf 109963377180726)) (node (lf 8707709976289488486564) (lf 46734814781461) (lf 2072763) (lf 131957099724906)) (node (lf 1515577) (lf 14832804045) (lf 3309867) (lf 1515577))) (node (node (lf 1252047977422446610) (lf 106115557105825) (lf 7584161833) (lf 3383707)) (node (lf 1026919682631049378) (lf 113813212455107) (lf 7449960495) (lf 131953878499386)) (node (lf 8781505959783715651750) (lf 47834326425623) (lf 1720444884026638398) (lf 8781505959783715651750)) (node (lf 136902151184565) (lf 14967070927) (lf 3350935) (lf 136902151184565))) (node (node (lf 10805813397) (lf 55530505183301) (lf 128108474212521) (lf 2031736)) (node (lf 89464347826477860678582308) (lf 1695823) (lf 7584194609) (lf 119860189937736)) (node (lf 3691405347) (lf 119311441764553) (lf 3227907) (lf 3691405347)) (node (lf 68723570810909) (lf 14967054497) (lf 3539285) (lf 68723570810909)))) (node (node (node (lf 1376393) (lf 69823350956087) (lf 7181459491) (lf 3359079)) (node (lf 10805829789) (lf 5839069255) (lf 59930565189677) (lf 109963242962996)) (node (lf 10994736874783114616866) (lf 16174948559) (lf 2039929) (lf 138552827412566)) (node (lf 1499191) (lf 999920078253801626) (lf 3326223) (lf 1499191))) (node (node (lf 10403111059) (lf 9371810785588751548574) (lf 1612349146718289990) (lf 3252619)) (node (lf 55528894341157) (lf 128106595147973) (lf 139104396091565) (lf 125356540198966)) (node (lf 3154468903) (lf 12544182333624451366932) (lf 1925339) (lf 136355548954736)) (node (lf 35737953558569) (lf 16980353181) (lf 3473717) (lf 35737953558569))) (node (node (lf 117658348609682) (lf 869299194305052832) (lf 66528037642341) (lf 1376296)) (node (lf 3154452519) (lf 1679437) (lf 8523735087) (lf 109964048269376)) (node (lf 132503030849705) (lf 12617969311018801217558) (lf 8523849841) (lf 132503030849705)) (node (lf 1531963) (lf 17114587351) (lf 3211591) (lf 1531963))) (node (node (lf 14832345237) (lf 125907571876035) (lf 136904835670185) (lf 100066832859176)) (node (lf 128104984289447) (lf 7449731143) (lf 132507192074449) (lf 136352864600136)) (node (lf 1482805) (lf 136903762043081) (lf 3482023) (lf 1482805)) (node (lf 139101174472891) (lf 14832771233) (lf 3473751) (lf 139101174472891)))) (node (node (node (lf 1679517) (lf 69823216705583) (lf 13134568226422340206628) (lf 3506535)) (node (lf 2885984291) (lf 118210990497987) (lf 62129722662957) (lf 125356405981236)) (node (lf 3020251173) (lf 5839167571) (lf 16712007896) (lf 131956025983066)) (node (lf 11437260579666835947558) (lf 51133398294557) (lf 3227941) (lf 11437260579666835947558))) (node (node (lf 117110136283283) (lf 96716463925156082222497824) (lf 1612349146315407398) (lf 3473785)) (node (lf 125905424130211) (lf 128107668906181) (lf 9298240007368016167084) (lf 138550679928886)) (node (lf 11879702695) (lf 119311307415701) (lf 8389501021) (lf 139654620758136)) (node (lf 66524279119913) (lf 1826911) (lf 3408183) (lf 66524279119913))) (node (node (lf 50031738707987) (lf 13356277955) (lf 66527500738601) (lf 1572928)) (node (lf 10846928735012546469922) (lf 13758980293) (lf 140203907735727) (lf 125357211287616)) (node (lf 132504104607913) (lf 118761685827734) (lf 8523751489) (lf 132504104607913)) (node (lf 11584834534455804051482) (lf 122610245099679) (lf 3490121) (lf 11584834534455804051482))) (node (node (lf 4228112407) (lf 117111747322053) (lf 1117020815994978472) (lf 116559507521576)) (node (lf 101716705222793) (lf 14966989007) (lf 132507057856689) (lf 119860995244116)) (node (lf 11363464596172608782372) (lf 16711885001) (lf 3178761) (lf 11363464596172608782372)) (node (lf 106115557138589) (lf 122060556402848) (lf 3391835) (lf 106115557138589)))) (node (node (node (lf 1433759) (lf 106115691372703) (lf 128108474179749) (lf 3285391)) (node (lf 93469629776035) (lf 117661570228418) (lf 139104396091627) (lf 138550545711156)) (node (lf 15906250925) (lf 6107619411) (lf 136904768684216) (lf 131956697071716)) (node (lf 104465954168998) (lf 14832853205) (lf 3457321) (lf 104465954168998))) (node (node (lf 1237015) (lf 106115691389089) (lf 7047258185) (lf 3391869)) (node (lf 125906229469349) (lf 50032947060803) (lf 69826572574827) (lf 116560715481146)) (node (lf 12819226795) (lf 118761551593620) (lf 139104060407996) (lf 12819226795)) (node (lf 106115288719529) (lf 69825364451359) (lf 3359035) (lf 106115288719529))) (node (node (lf 6241361941) (lf 46734143692867) (lf 132506789388489) (lf 1785946)) (node (lf 95668787273890) (lf 14832738501) (lf 1080995317913600174) (lf 138551351017536)) (node (lf 3959857203) (lf 66526426882133) (lf 3162371) (lf 3959857203)) (node (lf 33539064504365) (lf 14967087321) (lf 3391829) (lf 33539064504365))) (node (node (lf 12819112095) (lf 954875284611965122) (lf 13355938164705535475754) (lf 128654135607336)) (node (lf 8560118005452542083208) (lf 14966972615) (lf 1085498367919587504) (lf 136353669906516)) (node (lf 103916265447589) (lf 52233044189211) (lf 3195149) (lf 103916265447589)) (node (lf 139100905971885) (lf 827491) (lf 3342687) (lf 139100905971885))))))
set_option maxRecDepth 524288 in
private def p2439041 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x66a310c0ad0ed9187e0c5818902420312300c15f036602b40bb451d88c614722fec0ab0ed1171e220861e8027171c00940018bfa00022cac5fd0b29164e2fe85928acf18bc2b345978c5e165a2bdc62f0af5168e31c85a28b9b18d42e645f78c8221222fac6410bed170632085c08b0b191c2c245cb8c8e17d22e2c5cb0b8917c630085f084ab188412a450d8c5a1432311c62b0a191736313850c8b0b188c28645818c52143212ac5cd04a9004e2c280128ad3160400940018ad200022b3c567000121ee20087608aeb11642ba459187fe16423fbc43f0fed1f4e22087d2859b0b5c166477586f20fca312c6410c4a1dd243cc09304a5218e0e5886290ef13fc17c850490eb072c430461d8c821872432c0610499217643286ff10ba1534293870090e70c7c37a45878942128c00d401d8b0e007242cc28f10b1208e1478822826b04d409981968b07004c2fe858290e30c7c1a5486f87e21412436c4ff05ba140a432c1cb10ca149c380852d0a9e1c0a435c093049d158e2b1800090d300c40bc4867890e1bea42cc859085d219637e886388d61462430c4650a31217e2a7870090bb14b4381485b863e1bda42cc507069d215e18985028f9309e421143498692066a25bc4ab0f9112d625a8019096d08be0b2821503ad08b6117801f045921561d983b100351e661d6879890a7062c0c3806d0079214629585330d991fde1ff87f6909f06bc0b2820b032d2136235880c9097190418c88498c4a1432423c0d1107210ba422c14f09ae140a421c36f0f652106134883a907f057c0ae86a2902b0da419e476184d21d8420a874f0c51187e056861f0fa5161e31c85868c3f1e340bb42cd84b20b322c8c42f0fa210522c6c50d102a0d2a022c01d008a163430f8590907b057c0bb483b8656182420c48398eaa065a2f0c6350bc1181e31a8606906f101c261881c8b7b172c2de4835817e03e2419c28f10630d2c217882f8c2a17ba3abc5210a4613822efc7570bbd20b624388289057117c28248298802105a0cac1950869162e2c5801c903320640cc482786e6146a400c3ff1001209625e8823880e10ba410c15d02ed203e144880e903f00c412e833e8fa702b43b445b58fa616d240ec0d10861206e0ae856d81a21434218856d0c49206632585b98c6a16e240bc64b0c2718d43094575815a05dc3c6876a8653143431185750b56180c0bd8329083120562f586410c490ae6219825d05120ae222dc45b0a25204e0ec817690230c5c195480f897610ba406c1c90a311cfe31985128b93143439f85128ae715cc2e4480b898610ba404c1650b11201e0b28198900b0a3c2194803898610c2133c2670829200606884328c7700c40c545638c76158a2bfc57f003915f62be80128fff10f428947fd88aa1e4e13484148ac31e4c20a455f8ac2157a3fdc28f06951fe611082508fef09a420a860906551fd6083810b07120e1c02980570fe70b1416087488fe31e3420b420584b20b5c1424203840a0054101479b82f605f40d3879a8f2b07f43ca47ef85ba0b6421147ed837e067a3f5c093075e0fda3f4c2e300360ebc25c47e785be09fa3f2c36d0e0d1f8e1bb836d0dc91f8616f82848fbf1f7c34084450ce91f7e22684470dd91f760ae815f0d4614b435c47db887e110433a47d983f206223abc7570a251f5e1e683f28fab055c12546458c0613042ba86450a8d1f4e32386028bdb18d42f645e98c8e17a23e8c60f0c051f3e147842e8f3f07143cf479d86261dc22c7c1c50f3915ae00e856b0b1d1f360f181d68f97095c14e47c98952006a2d0c5730b411f1e3c9876a8f6b12b43da47a584421e923e2c3ff085d1f0e1ff84328f8310ec21847bf828200923dec36d0f511eee0e3851a8b5b19042d647b9878a0d523dbc31308da055c28146058c8218123dac4af00351ece23485168f1f09dc19d42c788de1e3a12dc2c704b51ec626a830f0a01167e0de81a08adf15bc2cf47af8a1a16ac32386228f5b09c419d44b38966006a31fc6410c7d1eae1b4851a8f5306f428d47a786da146a2b6c56d0c211e861b687a08f4b06e40d047a386ca1e861e783548f3f055c12843d787ae0d623cec15704a51e6e0ec82528f330ebc00d45b38ae616ca3cbc1cb0a311e560fd801a8bcb0cbc2b8c5710bc91e4e19786098c1218842f147918c82177a3c7c1c90a391e363a785ae8f170db428b47898c8e19123c3c0bf030d1e16146842e8f070dcc28b45998c5e16623c0c1c10a3116fe2ba85be8eff070428d45d78ae2175a3bec3750a2d1dee149834b05e210ba3bcc5470bda18d43254777838e14623bac4070a191dce18f83b905260d2a3b8c36b079e0fea3b7c1bd03451db60af81e302ed183e323860e8ed709a420c476987fe105a3b3c03706791d960c6876383ee07d400d4761863214323afc36906a91d76213842505c212ac00d475b884e1094170827e8eb31004243847e8c37191c30d44838802120a3abc6410c651d562dd86158c4218523a9c03106591d4605084288e9f15bc304458981a2065a2bfc5890acb004c2b2857e8e9b12f4218455f8abe00023a5c0350e930004009855f0c7215f23a3c6470b69113e22784168e8b034c06a8743800200742b1863b0b111d062c4801c8e7f188c32386308e7b1a9c1b086aa8e771cec390843b0e5d1cee21e84430e3d) (ReplayFast.packedGroup 6 0x2496261869890af0ddc2a8854f0d1a1a6c234892510ae072c0a8800f110e009229bc26906ba0c5c1ff87fb0a6e17aa486c69b0a9e1a822a1c26906ba0c5c1ff828f087e14dc2f586110ff6150c21745378c0a1e4420a853706550aee234831306ee24941f981cb001e243415d82570fc126fe134828f087e16424dec31706ba1fda345c68b02ca1a224ddc6c3015a19c2317c62f0cdd26e60178058936f10fc21d86ec936b0ffc4da495192a21a6a4dac42f088210ec34049b3917e20924c1c0db033d25d60a180249053012c1aa44dd891e20a226dc4db0046137249cc4491305237e2008974836706cc49c445388a6237a405c407101517f622085fc9363111448c479388021e4a4d7c36511c123ee01788fa935b030c21449ab837208840cf49a9842a22224d3c1bd0a3120860d48820934b175c15249a3800600ea4d0c853130e000c461499f88ba1dda4cec0bf038a061a491c15d124618624cdc1ab015a22ac3c6883c933303640cf48078416201a4cbc0030136214a4cac2210fd9264e3dd803a9323001401d498f809e230a14fc90d053e0aea4c6c3ff0861262e04d80c48bff0c7c1dd87fa878700fc2cf42f18ad617fc1e142ef85e20bba4c4c0a10ed1261e0c5802b10a52616245841693070d844194981862e20ca3c9c4510f2525fe0d585c692fb059445f497b85760a7c15e497982ae13fa3f8c459015a1fc4300497788d6070c28c4975890e11f21a3c50b068d25ce35186cd106e1b12461c8c3034525c603787e712db001401e41f38316061c036896c83e307c40f9801a92df062c0c38425084e01b4170896d824a006a1a5c60f0bd20d2a4b5c1c9001d1e4e243879292d30da419d496785c601c400d4061871e14cc03d806100b1259618c83630b91258e29f8421868210840c6496186260dc41f942678932099a4afc155049525760ab850492b70e7c489495992ae1b7c2aa873892af15342ad86e092ab021c027495380da00ea4a8c4bd0d31202640486c0929f0adc3f3494d85c20a024a5c06500b125160fc823f12892526033824e928f14842938232928b019c0c44835838a20d24a1c189031a0724062412d819e04b4218494186ee1dfa49fc4691235230e46181a0927b11ac28f493b89d60fe249cc1db126f057c2e3493580960692499c13704a124be18f892e9263087c027440384c2100c20c492f87760d32496c03f04120682495c3170bed24a61b6804e9187050406f431d81220fd20b4c169063a17da174c2e9061122be18c83950659223e28680d1111d02a605488c283cb0794457492788d60732086c0d102192496234851e8993132400e4239831608e40c649238b7a066a416c453105915b6223856c92430d941a9456d897a101c2b6491f86da1eea48ec36d0efd246e1bb851692330a3c412491784d609943a44915880e20c2489c365067920a6057882892230344204819b0082159a487c017002a12e2417c34f105e10ca486c4690579242e14882930e8524260ff82010035241e2de850c920b0c4c15d429f84ae0a7a481c31307f904363088430813304bc04c810c91c702fc212482d8802238c416408181020252480c8e3082923fe20281610bed23f60de819e91f7020c026474d880e1d323ebc30f0fad23e61ab82ff0f9523de1b9877e91eb05ec3c688ca91e713d41fe48f187761c1a477c319071123b60aa850091670d7c459410f812e045c08748eb8ae2188a474c815067e0e9c473c2af04ae0a023acc39f0679074630181d10c361d62472c453105b02b441648e38e9e1602259c4b1096523861d4833c918315dc00641e182be078446048df84d6125445548dd890e105246dc39306550d2e21785070695033620580cd0861236612c82d70501235e14782a48ba7174c152412b86ce0cea075c12b01d52356212842908c609fa2e9c5e90ba5234e18b834a8b9f173c14a48d1893a108a06ec0dd033d233e031802d0075233610c82170e8117f624d85fc9137059444d48cb87fe110420c48c988ba1e02463c27b0855231613d833a9187028c3a448c1806a05f245fc6150b010bbe177834a84c700743a0857d04c6158a45ec3170e2122ee370820b0d7122e62c28603082d05d60ba876a863709a4197412d825a04cc07342638636098c195441b84d2106a45bc4010e1122d60e0865291670c5c1a648b182be0784457c03502f122b6040824e915702b420d48a984d21a3a0efc15f03bd229e0bd83278a0e0c9c20c48a58f1a05ea451c3690a2d2286056881f8c0a16b420c881f02f51036206889f864217da0efc1df015205da3fac6cf03821a9a2fcc5c30bf21fd40ea489d88ba109244dc21503312266203871c912f130c38e457f8432085c2bf48958a36070432b4893807e0682448c0570e91223e2de8196911b057c2fb488b911606c40db8688911719b40d6866e8c03076c300488982ca065a1edc3d907b60092443c2f705fe0aea0fbc03903ee0622442c6530362193a441c6b109161aba401c4071005220610682150d492126424887f8e5a122c392487d897a11f2424c72d0c8e1c92400c3ff09161052323c401082918d631a872709161c7a320c7250d0e200435c46398112013a0d7c64f035e194a31ac48909261c72317c6af0c421a22316c33f00de0cea315c049034118a600b80588c4f17dc2198347868e)) (q (ReplayFast.packedGroup 6 0x8406443f1810a008c00f82cd071e00b419e82b707e20dcc238402f805e013a1f8c085003e00b419e82b706b604e40a2852b04ba10e4527837306ca140418382d907e20a04002805900ca094c0d38a2b8bae27b433488d78a9a28aa2ebc60b0e9e175c31b85130dde235c3864a4f810a007c016833d0a560dcc36e4a4d89861caa519c69b0aba1a32494c31710610e36068874c810b14cc4a88929010a18a415b838d07e524a64948205071e022c50ec3c70049215e18b882c80c7153c4cd8856805b00b40314a0d862e15b2494c01f12a209742958525146628344948a1d076e0f144e082b71497146c524c23f07f9270621c86691382153c39287030de614dc38849298a4a14ac12e8439045a24a42378a4d03d924a60a0801f050611d400281c3034624a428d4a1d92a208141c78a1d0c512376391872b11ba1cc2519c525144714ac50680f5944603d439b854f0e5d288629586dc941b051409c89510a0127b642487388c530a0c14380050c51254615a82d9050d11ce09c81450ec60b6428042af855e095c1414183822a27b439c4115944a2882059c1150192009409f87bf0166107c04f40f58a9a2832064c08b010a28cc1c740b38a5e04fc0a08951000603d415b809f016611bc19e851b0306032400a803a83db292410e8a46816725440a0813f01ea0adc04f8277056a14ac09c81450a4a1b74280847301660ff4049801a81eb04541668139028a2544003828105b207b4525850108ea03d44134a4b8272051428084708c6b18d4525872292a314cc4a84a4d944a27b64f68730944b153c5124a4b8e56121c3984a478d0e1ce439687330d72212406886030c1e1d324a8c11512a2107c0f68a338a5e0b324a8c11514660ad415b800704ba0a1410282c9002e07b400c800300b20e3c2978a4712a1292639c8a218dc215743994951804a04e40a282090a4a2924116895108de1eec06449519132028421c83c50a0211cc51080b512a21c8c392854d0e4125461db84190c061e24525854712a220fc2c28a41062e154c3864a4b8e72283439b4a49828a149409c821d1492032423786dc949302d43d4850108e5291e001805907920e3a519c007050609fc20f82d703db07b4164c08b010a0e3a0f6c0250f7e04fc04f41158a660b242958115056e0abc13d8021004608cc1188021078e0d4c0f6877f146529162a786c69467258423941ed800603640df804f0345018e0318058822b14cc29582c91466107c1e3852f0042008c1198231000607b447b8011022907b6011802104620c3c1fc806104820bf4280411588f207b40df809f022a03e2519c0210a66001c0018281002e0b5c51948058e2220143794a3582be1f324cdc7270d8e1c7c39886810d66122c17dc1e313350b260038a3505920bcc17d8a1d04fd290e203843094831bf418b870a9473101c37d4a358a6614ac51a83c7147128fe3b18a3d8372061a51dc6c1062e1afa51cc021000e000c297838f09b6016400b827f055e0ad41824a37856e0abc1a94a358a6628dc003845f04fe00840018a34946f14cc01082050006001c1428a35802e28ce02c83c7071d28be3038613145e28c644c8958945f1c7438386e9145b0a3c40549598832200434c80ad0cfd1b7636e895894571ca44008720938318d439987270e3e1c2c51389c0945310d4375828f0e11245638587330e4e289c2618914944f0a3c376489987fe2262512c7330aa21b6a511c7310e72154c39a4a218e061bf42a986fe943f0ad450ec2b707e50ace15982d904fd1d163a281969437121c2008900854b0a3c18b82a50bae188a3a0c0170032081a108c21104261d0250cc47f0c3a184250bc0cf098e10c250ac3d1079a0092509c2d905be0ff24d9c4071365255e10e82508dbb255c36e85510e6d2246408832b06321c123adc2d90629137e00f802109bd02de05b875a80a7014c4484a11867e18b401d4a0f86c6196249ac229126928362ac8732941704e4280411582a60452504c21f043a00922cbc50309fa047c0ac45698b2e15a2503c06901290ba626a897485570a9c17482aa930706ec4c14a05803609f419d4a0390a600f400a80c482b704740ad44cb862e1632264c4cb099124e62618407127128061b4835281030ff404083f28f670dd43d9478d91ca1e3431049ff838e209a3d7c60107fe1eba404c6ab101219e20f6c0d908f107ae0f681eb003527f625e870a93f70a3c2c64985887a112c33e411b887a02bc3b4811b02ed238e1ff843d0829109e20089848243048406341f3817e238c21382e103e527e6307874713ca14240cd42db87ee0fec16d8314904b20943aa819893ef0d544fac02b0099174e2e9834e93e70cf41a08371050127c61d383ab003527be001876f037a00ac30f49ed8aae1b7a4acc9590e6927ae237851e93d309ec4628423084e18b417181230035279e0e5851a93cb03442268432927b072c49e49e3800a013a4dcc08313712786033809493bf122434c49dd85320d4a425c1651095276e236850493b310042e449d7844a088c01249d582aa094a4e9c4ff09fa0554188879913a31e5429f429f890a0c1c27e40f7853e03dc00749cf842a05940ce49cd862a0fca486c4d909a624324e5c54f0d3527261f480930b0e14023f6c0db0fd9271e1b68352938b17dc324854693870a3c4e0c4c30b21) (q (ReplayFast.packedGroup 6 0xbe017834791321c9436687370e221ce44f6887f0d0e1ae40b2860301a206c4480860f0e8e0d1c21948b78de21c3c1fa87cf102f205c2a348358cba0d8432c414f94b6009425d814e87eb1b2c10a86b687bf0f7c10a83f50d850f7e1ef86ae87eb200436243df8d62220c32340c9871e0fd403d80c8841b1b2c10686de866702b434f427f89ae0544280414f829e1402016c533005908e626084c30e4d08b616f839f050904fe22e8469050101be45b8706805b14bc01640518666253a016c051083e00b416f8209087201bc045823904de09d413f88d508ba11941e283c7074a0e8c1ef8025003604fc09c8127045a080c10e8834845b1ea43b1822c91ab09fc037802d074603d404583c707c21b8401247e7874a006a13fc3c900dd08e6016839f00de00b4028841f05be1f9c46a845f07922492037c051083e00b410484391272001412c825704de09d4295852504fe282c23284db00de271c0c18835043a087c3bf802507d60c12037c06f047208b40de89a0941714ac29280f484ff1494295805108ba09fa11cc03d047126ee37f86c90e521c3434e83171022101c0af88ea9373153438886a10d0e1c0c0db85de80e308f41fd406f80de01c40c64205804208124c7c1bb031525ce39586f10e1e26c43984939805a0e7c028841f005a0b7c3f388d508be14ac492c3a301e920ee11f83fa86bf0d7c32e45df8bbe20423cdc1650ad90146297805083bb078c0ee868c80a300b41cf80508dc305145054645838611d2157c7250dc21ce2119ca5108e90816011823283db072423a4051805a0e8c02840b3862e20ea028c02d05be0a1c4a8825d0a5602cc0458a1d076e082421c805108d211bc0f68899040a1cc432288dc840b226431a81150a9e08741e286c70e3e29043598165120102ce01682df040a0abc4a887e1050e0adc29580b3124a11a426d879a924b0d4c29580f5000e0014236879b09c20084118823307f608fc4c7479b860a009403f83fa816700b416f8287056e09744a8852b08722264511846908de1e6c39c873111ba180c2ab860f0dbe0874059479b822a0b261fd823f0a3500b6297802c83e307c40c640518272051428080f4805b14cc292879b05920144295802d04f609f4166845d11ee08cc011831506e6292a166c52b04ff256c335402f8a9a19a2016c52b0f36014420f8439005e09fc22e846508c6082401682cd078a20d2166c3b70f760d6c1e2865b0cd211cc2a78a41122902ce39586b7106e1a12016c2c90466008c3e582cd04120e3c0168239016620d647d89250a9e1b2c39586b70e021c3c34288350d3d249639386c70e161acc340869b144e057c20384c30356211a47dc6cd0e5a1c0c39986870d421c4435c883582be283213fc52b005e0b241198139028a1e6c028825d04fe20d407a83b70872117c1e28501060e23ec3ba86ff0dde1c341ae89248eeb15343ba872a91f71f3447d483580a21e6c295802f04fe0b24119841f127220d415b82b504f21d8c5248186906b04e40a08479002220d249cc3b70a56014422f83c50cce0bf439587390eeb1c0438786f1062e24e217ec54d0cd509fe164823300460b3420f838f005a08e407a82cd071e097421c845f0f9602cc3ba830705b209fc002806107ee0d6c47d89250a9a1b2c39587010e1e1bc417e869e924b1bfc36487290dde1c3417e869c91f71b3439687030de61a8438882fd82be101c152429b92e619c2059c8fb06b100be3cd821d0592014405982fd08c60b5c50e846501be07041c7829b005e068a14dc02506da0a6a17ec79b05fa0b2410e8a1c90a30d841af86e28f9b175c38142fd8a560bf407a42d785ae096413f429b86aa0a6c1a942fd80a20b243cd80b3043a1184012830f07f20904049823f0a02230c17e89b9071d1e6e292852b00a2288422e81828baf1bcc1ae871088e71cb437987330e220a3c18b8407097a20c2238c98703450fc636986cf13621b6a164c021059a0b221a5c15f03b6075a042c023045501462998525010a14ac428805101ea0dcc28d81cb14920ad423a42f3859a0bcc1f940c98f9a0e3a028c8510a560214064820904ba10e40288233028a04e41f8850108e20edc1e282b507d20d2c235833d00621eec28d866b034e19a4517864b0a8e225c518860d0b66249441f879b02f2078c4dd434b810a03242958051046605141f8813908e20f144288501056a0fa418383b704ba10e43ac803114ba094c0ec84730bae0d2c4e1c7210e521cd4377870d11af122c4e1434b8a9a1b2c39586b70d3e1c3c3788165035a130c1b0828f069605e22ebc73711ae175a52ec1a70bae256e334854d0ccd235e35c81ad0d41175e38886f30e6e27b41b085d68f9b00b419e405190a2032410e8a1d010a214447b821d0a560324104825d0872258446c838f00a200b44ad847702ae06fc52b83f90a0208f425d818914b619a42a688d70d921a74301815f0b7e1f3252dc7250e721c44379887f14b30a3c2c84a57861e009252ac1b90c3d294e1a980250537012414d800890a314ac428818294a3070c28d4851819214ac11883f1076e04e40a2822d0412097421c8471144211a423587a910a219a21a5c34b0b5521464288a4f8dae15443924851913228c430187890dc215442a384c30db11b8642886e10d421bcc43f87f10d0d11c61f285008193) (ReplayFast.packedGroup 6 0xf6001803c868f071405d80f8862b06fc4cc862b00110c260ab81c50ec6092a165c31105950aae2bc85d900160aaa17dc09100490b962668293085d0b2e250802d0595033e06784cf13190b2e25082cb07420b92168c1ef0a7d0ade05684268553283c32d42a790061c9a143c4c30d8906561b0828f032a21620a5c56b0bb6052a139c7510ed909c60f1815f03a90836205891083e306dc32840eb819e03aa0a5c2a705520b4418440f5883a00b2059c6150e9901961d087e680c70d744194061818207c201dc01d0b52052a017c4c3106100b601783a30a56019401d802f05be29a4143802d146e11bc03082b704ba10e4299852f03061dfc3dd8062805b14ac07a852b005e0b7c01d8a69050a01941438a370a6614bc0038005056e25441c8802d04ba10e42368a2107f60e94048835f007a013c0598a5512b60d1a059c0b31376069c0d0888a8167226410686ff0d061c84386869d015a02ca106c9b9041909be44088ba84db19e438486ab01a2290a12cc3ef049d083638085df0e1d032633b80d10d51020e1ff87ce80f713542a54065871600ba030c45d08d20a1a02cc755109d00ee1cf802f805a00ec0028259005e1494041807b0a5614cc1c7806107f20ad416c8315004201640c180650a2a0fda03dc2590a660e3c22e8469019218a44a8807a81930964002806106e60fda041c52b0a66020c01d852f005e09b41db825d08720f14064820d056e11bc0c18a6b0efe018a106c25d1381018e17d80630d160832064c3c504da0f5c01183b704b2001c0028439083e09bc232827305060c540c180c911f6044c24940c983820324461426d87ae008c1368271062a007c1b9847307f90f5e1e383cb00490de61f886d8841b153c39587010d0a1c3c39188570d3d020e292803b07960f1c012852f005a00bc29583c508d611a422e83b7000e001421c8533041a25441438019018a020c28a83e70c72214c0d08741100a136c1bc4083850e005c12e8a13012a22640a887bb0efe1404402868b0976020c45b420d8a561174234800504ba10e41b9833d08e60ff427d83d70cd608342a886d70db21b4c46b86ce841b1cac378870f041a130c40b882283bb154436b86d90d7619cc346848b03ba24da239c005067a019c4c9809487af15a44c9437991320de439586f10e0211cc38743798aa21b5c36886d30a6e1b3a18ec65d029f0d7432c4083913219844ac86030b0a020c18b865c81070c7437d402f941600ec12c802f0a4a14ac2978533071e00140308257005a097436e8a1f07f20fdc0a7830709f60d6c4a5825101060f5c1bc81a7087228aa1bcc25904ae020c1eb800500c20fdc50f827506f1116e0dd8188829f093c27d83f8805f149429983b700760014016825d08722874295852f0dba0f1c1e283cb004a054422d814f056a09b4236850112ea18e40d28347005e29720a7c3b7143a14ac29783c508b60f2c1e38025005a097436e843908ee1fb42e987370e721bcc3888849029e0a3c1b0860b060e26922e9c8991386153439584c3116d116e36e8439083e09bc13a827308c2174c22d8a3f1009174e3ba87290dde1bfc386840708e7130c23944db878e093c0a8802488e70a3c1ae892886671a440568676863b1c0437a88d70dc50bde18b87fa807714cc01d42838f9a11ca116c2f7060614020a6c3330d09051e4a486aa8227145442940e1851e174a01dc52500750326041804e80c7266c34d403b859a0a0c1b98a69045a14ac12e8439007611a4235813f11b2005c16c83f307fa03241db852f0a3622640d38081038e23dc124866b0a0212ec45b8a2f0c96151c1ef86030c1a183c2d9829b042a18ba01dc2cd05060dcc534852b007611d44f3818280770b3414183730eb229a4116852b005a097421c82b508de09dc26d8a0d11ee0c7450f83fd076e0f1c0498025003600ec0a6800301c20bec031868b0226051c25d890d14c21c8c34286b707ea0ffc05681ab0a8e207c32442fb8e4a1b3439c87330d0e1a8417d86b889b70a0c16683730f762832141ca6d059a29a4141846f08d20adc4a887e10a56097421c8a6f063a287c3bf8a470a5e018e26d80630cd129be1668a69050611a45064a6d859a29a414184690a56060c535c2b70f75291e2978a4694d31494534447388e61c0a534c2cd0a56299a064c3c50191299e22e8a658cd6298e332854f0cd10bce179838e941b14ac0c148fb88ca117434588fb14c61cc4342872b0e1e1c0450686b694c71174530c54f0cc9124e1f983b70cd2124c2a78a40892719a432d854f0dda1c2c1ae891485f7124c17d4a5f8f222042427c0d1109d297636487290d061bfc35a870d02ca20dc2038317117d2016366872d0d0e1ae445e816501a2101c402858088b71b3439b872d0d0e1bcc3e688bd0d42057c0db86250c66116a52dc2ff0539277e4ef869a917722ec36648058c2a2012041c0890105083e10786ba8107020c1c748bd917a1c0a03dc3cb00f60e3a528c3e9049d01ee03d83f8863b0f2c18e48658ada193a1afc66706be196a032c06510c9292e14789e492931fec353456980da2522058c5690161292636d820b0d65288e0b286b4835b06b4329490d921a1a7a50ec3c901e927b605d8186929f153c35949398d76083c351492586ae235601580088d1720fc345487f842a1aa2166c5250599)))) (q (q (ReplayFast.packedGroup 6 0x1b2c089837b0e1e019429580cf0de210fc3dc829f02ca1e0435b40cf8e460ffc36582bb06ee1cc428f843b034e07040e381cb0c521a7c06786850b56077a032c5750e021b2c089852b03061c3c39180650de20a7c0b2815f0d6e269c34f429f86ba0c5c1ff829e80cb0ddc032851e81ef0db407b45758aea19942a7852b0cd515d608987e7034e1fb425181c10576071c0e5878b0cc21a2c32a83ff0fca1b9434985750cf11f960a787e4894714ac3f140f78226145a032c31307f60fcc0358065012a008400f80f70a0a140c25184e08fdb20040e081c7039614bc3f641218a3e0db41bb86610cd613d432c410182ae0404081809b0242031c129812310dd200636885510a561c0a3f3c1130a311f961ff86590cba0c5c14fc8bf053d1f8e32b82a58aa219aa0d4c1a90cad0a7e18b83ff0b021d3c134843f01060a9420a84bb053d1f861ff82690afd15d60f185748fa3113433e47cf8d221a5c34989bd0d1d044e29281128aff23ac19540f581ea18ea089c52b0225114e0d58652822719a408983c18cca153c33542e5917e1f3a0f0c54f0e3d033e36587310e461c0434287390e1e0534260815f07fe0c5c446850d0b0a184432485b30c06033c17281e108a615fc2be85470782007231ec63d0a751f1e38586fd0e3e26f437647b98e621c8c378870f0982004a0a0c14101c5130639884c10e711d3611c84bd0e59190606f88fc8c770e7c1b9833a892f235430f449584d21bca02cc0591039004e18b826906ba020c52c8611092e1254009462b86ee1ea2086c6810d6618ac0864591814218ea089c52f022513d632e85430cb50f5e2a886d085e717c431142af815a1614301876a840b0d7432d41dd84d206240c3803101421f1a089c2cd02260e7c1b983f3067613d40164113859a1174089852b113211ac234843906f608141eb836d0f520abc28d81a705e6077436586f10e461a1436f869f02be076c2ba43d791320bcc1eb870f0e721cac3788723062e0d741478a4d04d21644217848d091e1844009c791002620421ebc3d7149e0bcc3f386d30aa21c42179c7010da215443814205859a1174295889908d611a421c819d138e0a2410282f30d961bc434286df0bf61ada179c2f307af1bcc2a886ce85e7293c44c83d704d20bca1ebc6c50cfe1ac42fd86d885e7122c40085910c06130c3078640840b1b4435f86e30d5217ec33b419d833a1f42089c113059a0bcc295845d087208141eb81c10efe067c1b687e30fca032c38787090dea20c4134874d13190f5e08982cd08ba0bcc295846b08d210e43e8836d123e271c3dc851b0d160a2401f81a70fc2201439c872b0e021a1435b83d70d3d201634587e10fda201440486750dd61bcc35383d70d1d1f8644c87250d5e1b0c33e87e1042a211a404c26914612016301860d0c1e1d1c2d9829b0c82226c31747ed8d7e1bec35486f90cee1a4424585d88fa31b9438787090dea1c1c418826904da1d363e88800840b044c16682050efe18661b6865c840b0b34179852b08d611742348439040a18641b689c70f72109e14e808707bf00140264113859a044c179c39f06e60cf43dd833b119e0bca089c52b06860b34235845d08d210e41ef819d0c3219a41668469101219643bf835b0382117444c846b08720a3c21383170f9e184430b85f1069e00fc46181a30006026c08987e70d86223434b44278df6017c3a687d110450f7e44c819d03820f7c36587390e561c043788a4d10460c5c1ae828f0c220d14446803f0b3e1a7a1efc1c111320f7c33a86eb0de61b8c35e86e9062e109c0af81a1033e1a3c4c3898b03ea257a213c48b0382161431286030c22109c3e9880301421a3c065847087bf070444c828f07be1f3c30886170c0a17c43a6831706ba224c1a7474d83821bec37c84270142268419943df851e226402f831706ba224c1a2c82f0196067a0cec899019220143a6834507ea1f3c30886150c0a0f7c343831704d206742c0468790fe1afa009c013065d186644c86190dca1c3c38486f50e0e20c42458269082a180c3078a0904d918661048a0901930d0c44c88050e9a0d143e780c90c221b2c38086870d6d0d1633a86eb0dc61af4353831712fa20da064c7cf0c22186430a85bd0c9a151c06483170a8617dc0cec6af02ca1b0a064c6bf0d5203240b2819d068a16023a6c05f0fda0a1c2618317051e19fc3a686b090631c44261870890130b3410288f708ba11a402f87e10fce1fb637584c30de51f9e2a1866a8fc3225c392405f8df6130c381401380be004a3bac7270ab21caa3a8c28f13651d360b288bf13c91cde06084288ddf1b6c359884f0d011b7605f898e810b0084042469d880e21f2343c165125518ae52085d30d6518a636587010e1e1adc18b862782ca1612305c4d70446152a2fdc84f0eaa27922efc6bf0192222435445db901219e40d886aa8bb305940f1897e8ba705942fb45798c621d1c31b86150c6606c406881650c4d136e26d86e8832710cc0c9858489b71be417b870689431bd404186e28927008401184d50456152a1cec09307f104f609e809d01c5004e00985fb073911ce42f86fc87e31c2c2a7870e87df08743f6408b811622b21ebc15d07fe02b40d58837071618421d2c15f0b090e8e0a884d313910e860b2888e871f12bc0fd853e871718142d688a70bed) (ReplayFast.packedGroup 6 0x99412a82bf0b050aee15d868c8adf201437e443585c20cea0cdc2690cb1065643386f881d706c406889a880ef18c43a380d1036218dc30a844b086214240cd819700ee102421a80cd0bd215bc0ca80411216157c46080ea8f5f057c3d7482188ba1e0a3edc37708d224123b3c0890ece013a3e8c97b0042221c3e6c3f307f61f2603580948f270ea44d789530a7d1df616184c508f91d761bb83f48e7304240ea41e18136187c01581e08d4314fc25787b5095a00e41a08943000e0a0233ec8bd0a56175e2eb83170de909be45d826f1271192644186b68bfb1c4c38d848b0e290cbe457832f0be71bc413487228baf0c5c42d459d879e0fca2c8c5610f9600844fa40db81b62652287c35706a60224287458d811227d228ec3690a3915de4f6801a8ac30da42b042cb86d20b2c451851b08ca07240e1851d89ea14742b0c8f90ebd14761b4850f004202243e58a008a1f27d4026833d000a0ec414044f5867e2844015800509a71d7c52d8356899f030400d428d85160a343a1440f881e17da20dc2690c0a1e4420d8591065d054e0a9801a862f0c6418b8704899b088c12844c18e4a22f438184670bae158224ac2f906060fea239c3250019119e38184950e49049608f8125049d111e2ad86d8885b17c41a7440b8e561cc42218a42840f1b6436787930dad07ae125825103d61d8c0928069040d0f2e37a86fd12321b8a1e3c1ad0ca10f16398869b03c61b1a1aec43d08921ba21a2c7090dd6292c33f42c786ea0b1a165c37508de145a143c4630ef90786501861e81ff1a5c0ae86ae801b14ac006406585ea0fea006c00d078a14cc032400d8a1e03fc299834500ca1ce423383c7038e1494410851d001a078207fc50f01fe14cc1a280650e72119c1db83c70796071c4cf800d0d821afc36686bd004a1b0c1ae843f07fe0b2c143898087931f6c3e886e885ef1c1c37486af149619f2080c46b0022040207fc50f0a660d140328739078e0f2c233812101fe003429281e18d9a1b1c2a786ca81ff143c1a2846700ca0edc292801101fe1f7c32d852f0cd2078442381e1062e053c2a7891480cf019c129420f8dda155c36741e18de61ccc222828283bf1a844e5869e82b31b2c0ef86de8277141427e813b02b104a60cc889b041d03fe23281c901fd04360e1886081d31abc35884870d65032625487c8802b0054060875c80771bac226867e803b1174468400d80ca0f2c1e3812107920edc0648025025214940e3866b07e20bdc10a8165033a0c5c00e800d03c216342a7835d0dd9003611a82a106ee0fd428f84390019007639184c107fe2712006c31702ca153c38f868107fe03442fb8585021a16742db86110c0613344e784330bfa010c020801d0076242c2bb80a5001a03a217bc94f0d6d06762398702819301941e583c70242032432d4121838e1dfc504819f07ce24cc01240c980ca0f1c41085250792071c1e580c90e1e1c1c01286e5087e0b2c0ce846b02410b2e0a884d30746094c3b182cb10d9032603283c7104214941e483b7062e13d406482f70bd617cc2f685bd0c96111c0b282150bee151c204840b085a133426789cf008601043a144478d6e111c35740c98a4a071c03283c9078e0f2c35386f1004a08540908151087211ac06483a305961d8c12944f58e4a1f3437986b907fe1922233c06507921a8423385250d3e272c39c86910d2601941e383b7119213d4297868b0d32101c419446780ca0f243508739078e0edc424869b0a9e119a424c6970d221a4c29284f50d3e111c347482188d20ddc189851f12d625ea28ec3770a391ce6292806507922022233c5250d3d0aee2ab869a826f119c0f940ff817e0aec08180ff026e038a35dc61113c919260b289fa8a6f02fc4c34345868a101c29b41e187fe078229bc52f0cc507860f0872287eb072c4f543c18aae1b621a2c53707920f1c1e583b707821b341fa85250d7e009451d86c102de192435e828f06ba132c34581c1043a06840cf803f01b60d1422686708c931b2c27a8a4487eb1b3429286bb0aa21b2a1e0c52502be14dc1e483c7076e202432d83c10e1e1ce418b86230bee17c432482f70de20ddc27a84c10a8e1dfc1fa44f588d220821e0c3c707920edc27a83c08e231c44423c54f0e15163618b858d051e289c2a786f289eb202432d815f108e117423484f510661c1a27ac8490e2213d43724849888e1962423c15f10421974419c317029e208e2c6828f0cb120861bb8313127a003c4bd41018396040449e48118da6154438748098fc619a2402c4bd0df514de0328666806b00d4196419588920652223c43f0a6d020e21f8082871b111c1c6474d89c61d323a2c199008601043a2401388a2004a2bcc44b0af1200606889f8868f101c50b42f786ba0bda0a9c153068d1fb625788ec84df073c13747d983721f623f3c54114491f9619c89708f7304944b34629898e0354521411383b62082032c52502261e2c03245758eaa20da0efc6b7109e1a12032c11303be1ddc03242bb817225ba032c1df02261e040ef8065057619a2251c54f0df90aee29583c10a5e197432a852b0cd6196c3458653062e044c10a8663080e18942db861105760ddc32c828f10ea10ee4f2864e8577147c49e81a7053f162432741df894619a207bc4c305c9033e0d4865080cb03dc2ba87230e02)) (q (ReplayFast.packedGroup 6 0x18c1b9822d8cc2193c44a87af0ca103de1f380638ca614842938001000a148c02484690872018c335889901ed018e116806300ce196a116c0670cb6194c0008469000a1474024824283f71484335406780920004234846b08720014290822d00ce149c291868b055e16dc308829b0cd607ec1b6851b034e194c11dc215053d07ee0d28663106e194a033c0010742071c0fc80670a7e07ec3dd422d87420704000822d0f6a14f427b8878845b0e843bf81c103f60db42908525000211ac29f87950622133421683f90476087c11683dc847706840cf823b0c711336123823d012214040d0819f009e050c11d41fb87da07ea1d0c5210741130610580e08743000423483a10cb10f4e292865e874313041e987bd07a6149c024800108d6001413784cd06da194c28d81a70c9e0e8432a43d3898213cc002866b07a613340008527009211a421c86530a4603da1e9c325009200042358439000a06f43d489a106b6148c44c81dd03fe262c4f783d289e7001433044c1800a130433044cd8a462262260c00108d6193c02486570ca21ebc25cc5270ca90126292804906fd128618c86e288e319ec18c867686ff196c18c865e8093012447b837e811b239c182404986fe0004234808d06d21ea427a85610092012c1d489af0f262784479408d86fe02341f3c3730f5102361b9850b0a4a000423580050a36069c1f3831f0e2619ec046869487cf142c3838679011a1a4a1bfc00108d2001421c846b0a0e149c1bf852505660f9c28e806386d2146c0008469000a0ea403189ae87d70d4c1ab850f011227d419f43e78da61aac33c86c1109e16ec30a881d0a42148c418437f8a4a0004234800506fe0acc1f38693038e1eec0fc8189066a1a821f3c00108d200141b487bb0a390dfe0008469000a05bc28e852506971974159c31f0cbd090e29080010a4e10e42918005113211a412142af913217da000c51706e6145c1b6800081871a5418c86908003148433582b3000a030c3cb89770ca2195c29385250cb6198432e865f07760002061c2b30a4a175c49f85230a4e001433186510cb6198432786590186100422c82ae856714942eb893f0a32148c2938521000a06f4426865311320f24121c66b01ef195432e86630cb2059407b41a58cfe19d45168678827700342eb411d8d2619e40d986d281e3089412740c382be195200ac8f10e25001622e8517000a11742538425023a108c1b987990a7e005428c80f10486030c09d800705650016253845d0a46141427f84bb07ce007c26b81450286149421184250fde09740508527002a146428b81a706b61e2c1b983eb0bae0acc29f800503b21e5402781a504de1a2c32881770b5616c43c485bf0b0a15c43358a390656151c32b865f0caa0dfc1a543e7894e117443b875709fd01ae16d801700d62732064c45f01910aa617181230b0e12dc25c40dd8a421a12034c221033e01a4141854b09aa25d406f80910136094451f89a109e60e9c1fc406984421e940a8860b085a037412583cf07d20f9c03483e304fe1d9c25b82a9130d119e0a884cc83f707ec3cc423b8006037a0fdc1fb13a908b629f823b045910b60a8895687ab066c32d43d391fa25543b74343875214fa18dc1f90a7d004e0098474860f1194406406783f21ed427b806703110a0e1e983d5004908c62168622841f0dc41b5867c83af01fc03e81a481e706ac0ae87d30b6a1622070c165120e2222015c46f1235004e23584650056148c3308373001a10e429386590a42226432d80130d7203cc35640138a6a038438b874d0025038644c80e101e708e402340e18d9a1ccc0b2874d01ad00ae1b981c906b6063c29080e1130e03b401581d681c30d0c23283730a42063c00685d708d610e40e4835b0a6a167c0d1820901da062c0188523113203cc11c80e10a8e192c2f085ed0c26136c250831b03ad03ce39987250e5a121c26040e1877608e437b871705061b9a015c34301e600342eb846b08ca10e429381c90a6a11c447e876f0176082401f80870f3208c40278523004600ac1ee81890aee0fe4183820f01c20eec11c86f70e2e0a0e009871281c3119c070420f86860a0c1a682390ef1075e23583430d4e1bcc10780f3839207e43ec818701e603b412581d70edd1656376854f0de1164e0de88c3003e021c32045838812227a2bbc23d140d15ce41a8666899327c4502447b884a108c060827d00350e4e01c83ab06790aa609180c483cb0aa433341d7805624c20d4c1c503ee1d8c2bb4129872a224203ac6ff072a1c62000c65307fe06a42eb854104de20fc2e6850d0b86192c2d985bd0a8e07940948655026a076c0eb883d00ea02bc32f80010cc617e426483930af9000641f85b303b611ec00044e58d82059435542bf8072006a132c07d13e909561e7854a846f0d4c0eac29d0f96001450841818f920fca0bfc35507f601f40124149830a14fa075c8370eaa03aa06bc31f05c9023605683a911c20cec018825d11e9018e0c086a0808f0c641dd8062802b11742538015084a14643cc817f0a7d00be1dd802e800317141a5805503aa20f405780a711620ffc2c086150ae616f43008001021e06642d385a50b4616542cc85a9011a035c11b814909ca1f02000c3ff0b8a20f405780a702f200cc458834b03aa160402a810f0b4e164c00080470522) (q (ReplayFast.packedGroup 6 0x1c2203cc71b0e2e1e3438a4049861a11d2013c223044a0094141800b061e0b22005c36d00161972002c3ff04d21794002400b8a42002a011c6e30dee28e4348815f01ad002e011800b044e08a40128529044214b41b6837306ee0d6c295802700f20c3c26a859708ba012203cc6690cae1574332402785ce150433e810d038625dc03c85eb0c22009c4b983790aba1fec37640798c6a226432a8605055e057c28c8439010601e438085f311b9020e37e86ed0e3e106c34d40798c0a157410386d0804f17ac308837912e61504013867d11320a3c1a780790172020c21f856f0266034c17840b98e3a26c438f40498cbe196432d86610cd2198c1ca843f0081002e2968655004608242a0836d06e619f41bb835b0a56002c02485b70bd606bc290865302ca02e41838875019e19a432d86590cbe0ee41ca87450812097c2bf40b98c9e19540b285410cfa16240d380b900e61464294899f0cca196421c80d48093194c29686550a820db41b9867d0a5205942fb84070cc5002e330836d0a5a19542a083730cfa0ddc1ad852b028600041ff800b0f2201240c786a90d5a1adc1348128831f0d6c1b6837306ee14b432a81430016150433e8165029714a415740498ba61a9a005c00109c6150433e852b0baa17ac30885290cc619640d783ff051e10fc1a781330ef6197c03c858b029615ec00586a900921ada005c28f02ca13dc005414386da0dcc2a0867d0a5a19541ff865302ca17dc1bb86650c2219644d881218a52198a08bc6fb0dc611141e540238a5a008a013c55d0dd9008e30c85290a820db41b9867d06ee195401380230ca2057c32c844501db196406ac7510cc501ce229865080930e540204023804e195430c85290a820db41b9867d06ee008c33180490c2226c432c40498c4a01160b2865280471864022802709c614a42a0836d06e619f41bb835b11fa269c0de859f007e261c076809b0b26037c01181430a960edc090834d0bde18542ae8378808b009c27186550c3214a42a0836d06e619f41bb835b0a4225cc39586f10c22185c312828f0be2057c0b2834f0d3e0f0c35b4027804e1992020c269091622443048646804f14a433186550c3215041b683730cfa0ddc1ad852b080e01040c7804900e6069c0de81c10cae19440af83a503b616ac0bc865f004e113432c40278cb2101c2c08615068e188c2f8877b051e1fec11883bd004e0112039c61906da0dcc1bb85290082012407280010caa150433e852b0a3210e422e807301aa23f42cf81e11341035633486950d221a3c34b80d3894a0e544de4073880e0e943348603056e1982024c9770c9d010620385410cfa0d6c29583490c721614311850d086e17742d585f10b7a17140d38515035e0edc2a584d709aa009403986530c9e000432a8863101a196c32b84c10416201c06a80d30cd2194432f8049008209c445883950ee6045c13146398caa1a2c0b2884d0cdd10de31185f1035e0edc2a584bb0a3210e423582e50ce90d2620386550a8219f41a4865301a2059431185810be218540d783b70a9612ec28c843914850d2620386550a8219f40d38639038e1a2c31185810a1a17c430a85bd035e0edc2a584bb116a03441a484368c73195c20386530c03034426045f98a421c3a04ac4e50ada1aaa00fc54b09ae14a4290869f13be12ec34b801f06da0dcc1bb86930d2226fc347401f8a96135c34d86890a5a1a2c294852b0d2a007c011851700d611bc17c80c3063e08f4349406b8a36145c23a806b05b6072c04a45c391ee194a2dfc605056d16d61e88828826710cc099842e8b1b20544b485910ac216344e345b1802e0c4416f80808b5314b432a45a786d21eea2c3c1570b0d16664f889608b0f0c4c4ed4571863e0d842e4423786ca08da28ec7b100490ba60e2815704420fbc3fc849f033e02441744069837201a227fc44102ba02b40bb85af0b5618543a3881d0a8a1622270c4ff10ee1382207c3a71029059e0b3840e8a1f19a4252c66309161982126c763049a092c04981550035127e141854a81e30244078404f810e013a1eec5890a1220721c5c45d0a2d0dbe0e5882686cf0c3c3e54265814e0d9c47f423d86de1e2c3d083cf138e28dc158833f04ca0fea0c4c23d03110c0e0ab831308da1edc282849f094e12bc3da87e901170e7404983030116093c0a2802486cf141c285838a85df0d9c4f442cd82ca159c2b1858b04221ce2017c407005d03ae1ee82cc816f001c05b404d889603aa01bc4070ef9002601b80088007000c026404f8006013a021c3bd008622ca129c52914c9083610684a5093a298a106c5290cd506c636a83190da106be3fd865882b7157438540b9835e195a04fc0b9013d04d61298135049904e622b89d8826b04e40ad4077836218dc31880770c2a1d1c2f4880113ca010c2838509041a0bbc09a858a89ef101c31286ba89e705741ff81ab08822282266c3190df912d618f8401092b057405688b887bb0f7423a442d88d6145a1eec00d0a4a12d4295818306e618ec0e5802d0a3d0e86067865285f319b42b68698853f090c0c0c49505f2060214dc24300fe0b6a121c2db00d60252089c65f0cb21d8433040f78a2e249c28d406790ca198a031c4650f150126329865102261952000c5270caa019c000865a800b057c3114001800a0004235804901ee) (ReplayFast.packedGroup 6 0xd6c0d3851e825315440f1815f0a9e0ffc2fb85d70362047437b8717025211c41b6893c825316b430280ad08820c9c0be411d8632196a086c1a710d1041616a82d30a7503de29f8963007212ca076c29505d60bb41c340e1880a05ac2c240dd8e2a0e5437d40d786d2169c27a40d589e61842040c5310ca901b61bb83a90a7e238419d806d056a0202069c0cf1236118c32a80d50e2e1c7c34d84cd01a503562ab8656819f0c4c2348377001e1f6c15e82570b62033c14288a30fa1033e1bb838a8187234c52f85ea817308e405c800b0e6502e611c84bd00161cb2059c731097a1caa04ec4bf11bd026e22586250e7d02560fc8135030d021e29a801e810b021403cc85503fe01e2042c085096600e41008420810b021c04281490851021e1a0808584fa242429f407990aa030403c818c810709d4214407990aa03041d984b3067210a2035c019096226b2032c7550b1100ae1b6802b138e0d5c1e88065004e27d4207406586da08cc45140599322268c492402b86da146c45180490c8a00aa024c36d11d100ae2c8836d09ea0db445181ed0a35009e1b689c706ae0f444fa83df05020cfa00fc1830017002c00f838b0a2e118c02c8065004e1dfc3dd852d0a52148411a851b08ca10e4295802b009227f43844065879e0d4c03282da80b314b401385290016007c3bf85210f7608d428b846508c610e428d838b0a5608fc04880590a9612ec015835306aa0c0406b402b8cd21a2c32a80490e0a1c2438586790d2609b424481e30c2200ac04a861d07021a72024c6650d16012202cc00b003e146c01382450492024c3bf87bb0a5a1a2c2948521046a145c232846308720e2c2958541079e0f8c334866500b2132419d841d083e049c082806b0093198c25e804880d71c2433c86ab080e27f42448a1907190166332868b0cfa03b438480950cf1012620382b305ca19d42b687f48057101c244853b0c86184c2e682b304d9009e294801f0016145c231838b004e0f3c296802b010a137c14f402b879e007c005851708c60e2c2da89c704860bd43e640278cae007c005851708ca0e2c01386810aba0372013c01f00160e2c01381330e15009e00f800b0a2e118c1c580270dda157429086f0804f16a414780270056007c005851708720e2c29585fb023a0a3c024855d0d361ea4359404982be012418f89b30cc900ae00f800b07161c9c290855d0e55009e01384070171009e005801f0716101c393855d0db1008e00d89f107e60b6419d401f8046002c28d81c9034e1ea43dd801f0cc214ac29680b30ca5008e015801f004e12ec330800b0a5614b429485210a92145c32a843900b2135c26a846b09d213bc278802507e60fec04880f7040603540eb80df013a026c09389f10cd2008c25289bf0cb10166005851b0a2e009c2a48529005611d426f81cb030201aa024c55d0e2d00ae00f8661001600ac3dd852d0a520fd432a851b127e1dfc0d3868b0a4201e434980830cf100ae00f802709761984005852b0a5214b429085170a3624fc01586550872069c44c80870f52012436f86b700b21a12043c0d5019e057c086401f80160f3c07089dd01c200ac3c5800b004e021c1e784bb0cc2030c012814509b214842968635138e195414482b107e60e443e6891f0efe007c33481e30a76190c30989b481c3002c013878b010e0f3c4e3830100d6030e29484de810f0f3c26b84d509de05fa013c00b0a5a009c3dd87a9010e030c1e7854b138e0214249842706a9035e1ef829c8187009c00587a90ca6009c005851b0392069c3dd852d0cc214ac059c6550cae193c1ff834b0c01021e296800b004e1eec3d485170872146c0e4893f010e19840d38049016502e6290872a8167148434287310d6e14a40ac80d10e5602cc2dd408780160f3c2a589c706aa0ac404387cc809314ac32a8049149214a42ae86730daa1a9436986d9063e1e6a024c0490ce61b5435286d301a20c7c1ff80e08093056c2ae87170d661a0418f83ff0c01009e061800b0a36069c28b8439009202e429686550cc214ac06b81cb08ea0004013852904aa194409486a70d5a1ac432485c310f6196a094c1290cf21c3c25285d882530ffc15985810b0a18542d581290cea18843784129851e10ea06bc00b0a2e035c23586650252195a099c55d0bf104a62ae811d8a4219a2042c54b010a0a6a06bc00b0a3601240e640c38a4214a4015800b0a2e11a428d81a70872012405c852d0caa198429588990c6a01e408e80d70d121a6c34982f9047a030a08ec66f0d0219fc33c83cf06aa152c01f820906a60a2441240d78a5a02b40418417079e18342a585b304120d541a981770eda00fc14483c50e56209435b40798056002c28b84690a36069c21c86550cc214ac06b80790c6a226418f85850c06105c056864e81af1a54344869b063e0be2067c6351132035a024c0b90a5a1954330800b0a5614a429088990a2e146c3bf8439034e070c02482270a960f3c06a80cf08d218d406bc0d7021b28cc34f40d781ae0c7c03cc0790cf5035e06985850c06105c3e9814d0aba19ca069c6db0f5e1a02067c6550efe070c06a88990ca2033c06940d58e121c3c245811c819f0c7c06740d38dce1b542fe87f10cf5033e116865480930a0c24f8229004a1f341878048817314b432a815f0ca1020e387870b0f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc33787d303a2171a073c00106ee002c28b846f0a36069c0f587bb0a4610e433580e70e4e1a04359869b106e03440ae883881cf00041bb851708c611bc28d81a703d61eec29180b9087203b433f86b10e3a1a6408c80d1015a03cc2cd84e701cd03b61bb851708de07ac076864e813b186c2c28385013903b61bb851708c6146c0d387bb01da03fc03286ae81db00041bb85250016145c231851b034e1eec29180b9113210e432f82a10cd6121c0f6868911ca02b4301860d0f12183c30d85cb0b42151c3e2812d013a00dc1dd83bf0ad60e141be82c50ba203b20f6c3770a36069c3dd80650a4e1a2a0f5c00b06ee146c0d3851708de10e433580010a4e148c32a826f03d6155c39386ef0d0215d435941eb8db21b6c352867302ca019206bc36901ae009c28b40d587fe035440e40f581ea1e0a0f0c3bf0a8d076e2b185ce806700cc3a54191846218440c887c283af18a448541bd837a0f9c4d041ab87fe06ac27f417d8a16183c2f4817c80d7290c5144017802e09f403589a30681073e147802e839b117c17741c3842a01920ddc2ff13ed009e16f88e7004d0196032838c8363002419e41ad84fa1e520d1c44d0dc9065e0dd81f28327133c51f418f80721cdc00d418388be231a062c123000e0312095c277025505660d181a1019605620c0c2210a9505fe31885e90c6e18540bec193069d056610481588233183c3a383dc816309a43b58415023202c20bcc5570dad056e0ae865082b3205c4c6414d8d02153c342414b88ba12dc23d404f8346013c0cf414993e20afc4f9413780162024005866b0002195c2ab86648267288c36441318e2e0e5437e412982aa1e6203dc3d900f5040e0e28787038a118405f815702061d8c254842b04f20042092c8510dca0d8c37a41218cd6077c1638594821f11b4189884505061edc2c3815709aa009404880f10f720fe2086c587060612b43ca410b837604da084c4b10635037611080db093d02a60fc8a3c811f0ea425389d0811b115c2894075803627c43c7404986e2240a00ac049002a0bf43334049802a0124046863f03c6057c03a8129011d01d6397852b079e14a439484890a760e4403a836506a6167419d82ad05ea1d6a047c5290e51023602480578ab21992024c52b002a18fc0f18049090a14ec1c88057011e0234099831f00fa04c4084408d811e015c31f81e30092121429d83910a56150400a853502be05bc0e7808d079e0a0c26b822302a2042c28180dd034e02a438c831f0e190376125874103d502a621c8507090a16b4302817900620cf41a0820f04ba107420a86e90e0e15c4389408d811e015c31f81e30092121429d83910a5600542e085ad02be073c30580a90a9608241128221146a0e0c04687188153182c26a82fb1275023e295837f00af057c02485f70c7e078c242853b0a56015c20383ff01ba127437c83950e25015e0af8049011e17dc2ad81cf002a18fc0f184850a76015c1c885ad01520434305854b044a0884046410d8a6a05bc141822302160544281810d049e04943a0801b0ad20d0420e814a821b0e8c04984b71131042e141822305ba13e41f283e9021502a620383ff0152127436b410b824a006c2b4833c811b009418783f912c208ac0d6839d048205e425b850300620d0446c82e10119023e0af80150c7e078c242853b072214ac03a807d021e1ca42fb849d07fe1c8203ec3cf06ca25842ce835306ce0cea02bc39109a2135426b84eb050600941fc808f096e0aba024c52b002a057c0b781210092015c08786250a561c6426a84d7004a0a0c18c86ff0f460d9403e83fb062608da02bc55b0092042c02b810d0cad050e1b285b4821b135c26a802501221e7426b828309aa14ac0b7823706fd042e090815f0c49015e295834a80a30c7c32e4049824214ac2a080150b5a078c0af805100ae095402486250cfa0434084c133063e1b4a024c2350ab6012409940578a5600542e0815f04120884113822904e228d4012810902160b9c099805500ae10343a141338e32156c36a4051824217040998255041209c4083810b146a0f3c295801503c6057c0a1855b00a2195c27e860b044a295a0a1c61d0b821c6435a840d00aa015c02982cd092200da028c13304aa0f3c00a85ad02de156c32b860b044a00943d8830f02ae09041fd877108ee222c1fc836500a209ca099c12102be18942a0867d0b5a078c0af810d0a56005432b82b30263156c386410d825e0a0c13f83e107ca0fa419e810d08cd04be2a589d70f620c3c0aa824113e20fe2094c52b021f012438c40a9888e1ca2028c05105ae095c18240a388c225e2024c70d063e1892014c3730019005600a800b0cd5005653081290aa2005401488210dad00a60948551002a0dcc2d681e302be0ffc2fb80290ce618840d588950d4900a61b9816f08d625dc45183a10da605e418f80310eb21b5200ac12906e617042d681e302be05bc47b893d00e61db40bc80310eb2193c31088210e26160c317822f042a09c42d688f706e624f40398179005201740518031014218fc0548567059e0e642d2853b090a1244087812f0262065c2dc864b0a8e22741b9875911ee00543c588430092009a039c16f00e6193a094c00d0cbe04a432d854f0cca0c641ca86610c7e078c29d84850b5a1e4422e8423084a0974050832b107a) (ReplayFast.packedGroup 6 0x1eb40d84101830a0cf2079c21d049d03b62fb816d0231035e06b858c81d314d400940cf84c21052061c01d002502f614689e4813b0c3c18883090ec6163c03f80930f7e054a020c041002502560a884ed093d01a61748068810f0c4c1b8827f050616641fd815501221472040c45f04f60dc4189806f057a02f4007406f86e227c4462406783720c441878a09049901963f6879880670194020803306e62252032c00b0cd6010401983730d4a019433980871042033c36b83c9035614e4079854501a901960198373001619ac21687e68083002c1524033801619ac1eb801d801619ac2a88657003a0204252800b0cd6153c0378325013a00cc0068095020204c43e34033806603b41ad809d003a020403784730cbe0e54020808101d1010634786970d3219b422c804080670c940338325013a03b4040806f02261974005866b06b6007425285350066190c29d800d0cbe0eec032815d02e205cc329832f0f0217742f184390bd21d3c3b484da80cb0c94005801d01021294037809d01da044c006865f0cd60d6c061878108720192061c65d094a19841dd812d018615fc26582a30cb1044e192813a806700cc33040ed813a007404084a500de0c943dd84730cbe0e5444c83c90f9e1dfc076409d864a003448f865100de007404084a5001619ac2a7809c81db1984061c3190ca6057424a87610ce9027648f809d0202199204ec3c900ca057448e865281030074005866b0a9e0c9429a808106da0e2c28d85170fce08e439381c1038e072c21c800d080e1acc34d814d0cbe20740ae83190c4a1842040c00b0cd6154432b801d001619ac037832510ea003432f831701020e2c4cf88c906b6027434986790e121aac41884070346206a04ec317077606bc2f585ef0c2a1964331828f10161894226815b0cdd0206192800d062e002c0378711063a002c335854f003a1c9c0378325001a1f7c513802f0cbd0076005866b0a9e020404e801d133e199200ec06f01da0c74040800b0cd61544192800d0cbe0e5429a87e70d9e204400e83bb051e097406140ed813a0204005866b06da247c1c587e6813b0204005866b0a9e027422e8664813b02041068325001a197c1ca85190a2e108c21281a706b60db412e80a11122179c2d985310caa1db43284081813a0204074c66101d201bc32c8325001a197c1ca891f062e002c3dd835b0cd609a444885e30e9e150c33c82690eee10e43dd835b123e071c005866b0a860ffc3f088cb03ba02840f481bd09c903a600587e281031944037809d0cc219641ff8325001a197c18c82690c9e02b446586030b0a057c040409d801619ac2a8809d0396195a04ec095001619ac2a8806f0a6a0274080846b0d9e1b5c28f854306da204204ec00b0cd6153c03786ed0e3e150c3d38710812b002c335854f00de14d40e4884d0a361bb438f836d0a860fc2019c6070bc2193c05683250cb20f5422c88ab06621dac201849b09321014019407384d211643234067872a019a037c00b0cd624fc530406d8016077a003c0070539019e006865e80cb19841ff81128027004c005866b0aae19a40008664802719a4293866900da195c039836d0a36072c0d38655002601bc48e868b0016149432f85230cd6000404a80650ca602e4005866b042a027414480670e4e1a0427b86ec813b0db4005866b138e0d5c1db803f1032151a032c3190df61aa4343847100ca1bf204ac3a90b1901ce334806d0caa195c009806f0016149432f85230cd6000404a850b063e175c38388f710ea01ca04ac66900da195432b801300de025434586610016149432f80010a4602e4335887500e60eec32982150a8e192c005866b0a4a197c1dd85ed035e0d6c0a7865b075203b40d6833a80e71a4c384870b0d5619e403981c2812b19a4036865700161494291877f0f020d6c32e84390cbe19ac32c81cf0cc501be00585250cbe148c33589ff0f761ddc48f835b0872175c03786e90e0e073c38e406f838e1eec0008875012a0fb404984b30635004e04e89ff0a4a247c2eb877708721eec1ad81f9038e1044291800100261044372806f03ba1bd204ec4110016149432f85230cd61954000809d0f0600ac1d4837311ee10e419d851b0d160cf412e81a7039600c432880010172045c18f83bb01d204b6200866281d3104448089c5042a03a208bc7090e1619e405688a511c90276208800b0a4a197c0008523017219ac32a812d0dfa1a4437d86e3032a11440af8401022e175c1b6891d0a361a1c0e58333082e180c3c4809d0a8d045e29186fb0802000437e882d0bee19dc30881cb0a360db408b412d8a4a197c291800106321944331866507aa26dc0af8a1a8233186c2c2847d08fe05ac16282c1020e1d22076c78307520dcc29f841d0675034e2b188cd0a8d01b633483770a2e11bc005866b0002039c3bf806d0d02155c339406d86ee19a4073877f0c56145c23784630a4a002c335800101da1c7c36d869b0a4e195406981b3090a01b2076c52306ee039c3bf800b0cd60f041bb877f0c56002c3358001057603b40af84b881db002c33584bf06ee1dfc28b84630872149432f82a102f2121c472882d0c060c7c19083230c1e186c3e280cd006e076a073c3770a36069c28b846f08c6002c335800103d61eec29180b901ce149c32a868b042a1acc35880e90d12)) (q (ReplayFast.packedGroup 6 0x194a0b0c79101d20c642fb80ff0d160b441c8819b065505160748157011613844ae814506221e5412c89d082b3024410f8250829b00b402ec52100b9051e07483ef142904d60f8864e82330eec497892d0a8d042608480e903f22672084c0e903f202a40dc80c1026a024c0844115890a104c409853e82270c6443940ed8a12057420a88a90d2101661e687cb00b1017633285530cd50156203811480a7100431986310f2217d42fb85e901c202fc196838902da21c4029805d00aa123c07684c71215041e18c86050f2218742fb811308fa11fc0b6816b0142041c3f9818b072e1d4a08ac6330bee18dc30a8631022a05a40b381d681b30c64203843f028e09a43fb841502da0e5c08c860281a702b418c84010a2604e4319816102c618143c884dd083200d448b402f887a130c1dd802f05260a4406c87ff034e056401f892f02fe17b40b5816d0c96034a06cc6330c6218742fb878901c2151c10b821901b10266261843d0632144c31986370c0a1e4430e85f704ca185426e8035029a058c40187f30b460264241414d806a02fc26e857c806b0c641cb803481eb049437d86f90dea03d437141138802113a05fc31904d6236a014c0bf005103a6290802d0226195a067c0e9019d052e0da865681eb115407a41138aaa19aa06cc16d03a6120c16282c30e85006e089801a80170d0c00584af0f6a12b401c8149031a116c062404b8342260c02580251332044c004833706a2096a027c0d9009d008601081ba828f10fc43d413f818210a43f2818c81f703e407d846d002104ee1e3802c825706dc32741118a5a1b2a04fc0090726027c08884c882530c4c22f80c90a0a04a44e840df862620aa003c60b0256009449a804b01be001c1ac40538bea014c162838680a717d42fb88ef02d6014a09bc5210a52143a040c407098a1e12037c08100de12ac0c140ed8c6603b43184133837e055c1f782fb04a104ae26a818082430f6c0258a52822b14240be4077851e01da07bc37b0769007621f801c80ef0d8403b40f5863e073a017c31f005d0186205806081ab03540a340418bb6010203ac37100e903ae1d8812a81d30a841ae40e78f6a0aa206bc77500f1035639e806c80ff01fc2bb4001800204ca061c0010ae502e600081e4811300041af407b80021a0a03cc0010e5101b600086b480c70004397406180021cd2020c0010e1900ce00086fe805b00043334029800211e2013c0010e7500761ff831f0ae20d84147801c803f0d84147813a803b17dc0c8401384aa01ec26b8024801b0f3c0df815704421fe4305807b05f5000609b801f0001002e03c80f680030004006800b1042000400687830002003400e839f002500760148000802700040068525003a0a8419e833b005a2534297890f1321002e005852f0001002e000800d003a0a8407a80eb0f05000601980410026002c335836d026e007415080010caa1eac45188f70b1a069c27a86530d160e9c01382750ac2085409f803f0332153c2db80150d3500ce328865f001619ac32e80010caa004c00a85eb003a17fc102801d001619ac0008655002600542f5865f0cba17fc1ad85b702be04dc47b851b0ca6069c0e5823a803b00cc00e80c30dc50076005803300c204dc3c0846901d20072030c033127e039c00ec669003a0672019c659050e002c09b87b306ea146c0e08001038e194c0e586550cd6004c073806d029a153c0f181ab0e3d00ae295865e800300ac0098033003a00041b7885c800314cc32f8013005601043c1843906e6002c000853102f2194c030831f0cf220c406a870708ba1c42030c013005601043c18439001619ac0bc865302ba05bc000853100c222642c0861500c61ecc1a288370349018e252865f0a6a0652030c01300821e0c29a800b14cd0106009801d0cb500ae09b8651003f004c00e89ff0cb5000602080010cd20074015801f00c219dc37c844100820004334852d0cd6154400e802b0a6205e432980610df619dc3688837123e18442df869080c3010400086690a5a19ac2a886570082210c00f817901ad0106020800b022a004a020c36d01d219a400e804100160672020c01f0a6219a405c802b02f2194c005878313fe19ac0368439029a153c06a871e8057007c02082cb0cd20da4005842d00560a843ae80330241007e00f800b00260db4335801d0716128a00fc36900c209d419f862d1322149c0a589ff003d01860bc8061050e018c001802101120a74500406386d2134a030c369033e235419e83ab033e2354207801b00c2067c01f8063114610e422e85270a5a1eac0d381790cd619a42988653139605342a780d112460a9a0cfc3690ebe0d5c17f8287053906562a78711029a1c9c34d84b50e3d0616171843482ff0c7c179834c82f314b4009866b0aa205e447b83730f5200cc34641798a62002c074866902f219ac00e8551123a1b420bcc66b01d219a400e86fb001a197c2eb86f50aa21b443c0877f128210e41ad81cf0dc501060748669003a217402086d082e70a64012415b8372067a045c4eb09da12b43da8795075e022a0a9c1530f2a0eb418884ad07f2091c2804153829e054c3da84f910d5054e18889d313a213ec12c414f80ca14fc1ce87b4827705fc2894131861e0c4401287630c16088c0a88a50822f055c0e2824a8213006c3cc81088227) (q (ReplayFast.packedGroup 6 0x1400b81cd079e0d941a981d509aa1f5c1d584b7025d001e016801700f6001c328802b022614a42968063011219540af807d8c9e026c3314007802e088403183cf002601e4003407b805a002c00280170ca201ec296806300de030c03e807f80ca144a03ec633002a195203dc2210286004a03cc09106260f441b583fa80db112435e406b86d60c4c48183f30126285425b815101bd005e00b866a80cf11241b18512802f005c01640658896112433a4063844204cc26a80dc800b00140164001800203da030c0010165017e000825280bb0004030405b8002035a02cc0010c69014e000872a809b0004380404980021cc2023c0010de100f60008722807300043654005800a198201ac9850067043c1ae40058016015c002800b001b156c32b4005800200bc29480050ca210f4015854100161294019810f02ae00d41e783650a5a00341a987dd051200e430887c30f8a032c25d854b025e275c487807d061e039c41d80fa80730ffc21e86050c7e16b400a881f0b0617dc471811b0d7a029c191825d04ce157c19d857d0722079c29d40358066043c01a863301861ffa01ac033021e14a425283ff087a00ac302863f002a1da4471803500a217da01ac0a7015e14a4252802b02c605c429d8105073615f42af80cf0a5a1af2019c529094a14b432a815f03c6171c3274031800200c2002c02d0cb600bc294800b094a00ac1ca88990632194429680050ca900c631883a5022100be33580178a9a002e0008668800b078c1d2863c800300bc0058085000a005c02e852300f201ec0318527021200041e9806b0065005e074800b03f200bc2538129063604fc3cc400b81d200bc0058017011e053200bc02f00160ea400280168017053401685270caa0014327802f01d2129c09485230cc602e4002813507a6148c29080310a160c6438186e300be002a018c0b9000a04d4328815f013500be016803100ba00d40178660806b03a40fc800507520d0c1c787b5095a00e40a480c5031900be018805d000a00bc01a8885008e193a01ac0e9007a00d4045831a808f149c32a80310a461484023803d0cc619ac0268652808f00c402e80e907a60c6c3da809300920474023404986b6240c05c4047806201743da805b090a00144c28523011a18cc3188605008d00d607481f9006a019c10e8a15029d00be29383d30a460014044811300a60124442866303f6195432e8401005d014e002864e809300c4290852707a6148c0248391007a1954044808d022601fc089816509ca1aa435c86b10776014a01ec3af01d200143ec81b9007a25b424b88c28093149c32a805d006203a418d87b500b61214044808d0c661814318845707a6044c2918005008f038402780e90a1205940b68417082a0284055891701521aa2018c02d0cc20014023805d026a0ea429386510092244c1b2805900620cec345825d0c9e148c22b80ad02f616bc3a7812d083101263288005008e193c00280e900ba04d41d48457015a0204283850b00da01943da86330126023402480c28103001402e81350101016607483a906ca01643da853d01261fac1fe8a1509f203ca040c5270caa03a429183a902be01b43da80930092030c03fc1390cc501b605680e907520e3c29f81d903fa05dc03a85ad018601b202cc3a901d20d9419d8913071e14fc4e881fd01d6016401140478a4600b402383d280cb18142d6806480db18cc0464047800a193c3318527000a04d432d86510cc219540af804680d701b418c856c809f261444c85c8808f0c64056845708020ca4069403581d206e405481f9000a056c12581551315002e203844b0136144c19183210c6e18c430a8789019a10bc1a380810ac60a3446681e0800b05340028521014500160fd8527000a0534074810d0022011c01a800b0cb9011e07481f90b1e045c4a2809d01221ed4370894680170f4c1dd831f0a460534074810d006a0014061868b1132208a002c52300fe002c0168523029a00d4074810d07a603d4089812506ba226402781bf008e1c1c38486c10dca001434981f903b900161d28099000a180c0ba4047801600b4291814d006a03a408683d301ea044c092835d1132013c02386eb0d7a00bc374404f81d206fc0f7821b0fa9002e07481bf005a05340ab80350a460f4c08683a9071e013c07481f90015013e027835d018e03ec065806b00ff130c331406b818601ac30b86150be2193408c865c806b0534290807f006a028e07484610a46129c0a280a280ff03a40fc81c5022e163c4a287b50a7e061c05d8798806b03a40a6810d006a0ea41b289af071e0cec03f81470fd6008a03fc3eb00421f2a01ac1fb07a603b40a3814d0a4600d432d4065883204543b4403581d2055c0df8159005a043405c803507de02c40128153061e01940a7807f07f102c607481bf0a4e0c64086802d06ba2264008815701ca12ec331865502be05b40b586970d1e09a406c848d091e02fc30886050f2202c41cb832a817f0c6440588030516032c2af80f90afa02841cb88408133144c3188319074a026201ac31906ba22642fb85850baa184430185dd0cc6198427180e5006a1a3c3b588030142032c07d4035817202fc26e80350aca19641ea82aa81db0534074810d0a4600b41ae889901720f4c09d85130c66181432d831902c217dc24280ff01da) (ReplayFast.packedGroup 5 0x141c9807503ea021c08f801b049d008600280690ca605941ad8393018601d40fa8087023e003c0158209049e006c12e80511201006e189833b057a0f8c274854a800700141c98069079e1e8c01181f502aa03c4098801313ee000c41d861e800f00140088985005e14a444c84a5005618cc31b86310c0a18543a380690caa001c33088e304ba006c020831f008a161200dc00500d20f3c1b2802506a60cfc01089d6800f001403489850c0a187429488990056082400d802505ee194c01d80c30cb21da40b28037009e033c0038211064619e40528562804b0f3c1b28255101e0d4a00dc0050412003c034860500560c4c1b88087012a06143b180f10026194c0b285f7063e19e438380d10572238a008c02f006600bc00880670a25004600281c506b6043c1c980c30022006c01283cf013a01c40c34067800a00bc0338157038a14a444c84a5005618cc31886050e8e01ac036865302ca22240cc85f7019600fc18f80fb0f462624383406d800a00bc29484a5113201ac31986050c3a170431f80670056082408b81d90a76043c01286590ca6059410985f70b06001c19183810e0e1c242408769006e025c166406b800a18dc30a86330c0a055c0e286c3021e1da400886bd014203e4065843305120a3c36083cf1241019e03480048053001423d80290851018e00283650726132400c819303ea030425b81550106049c09e8765013e063c50a83390fae0bec1fb4031800a112c221867102061b1a00dc005017602d44f8801a804b00140ab81c506ca0c2408b879f06220e9c0c2810101221f5c280897501f5007e00283650b6a0fbc0d48a15004a0e9c18583f2802f0f3c00b4005805a0014005401786d6007c1a9400580ae00143288017029600b200bc0170ca2001409d8063025600b200fc2970532282418a4005800a00b200ac449003d0016005800d000a00b2003c4490ae1001600a8007002e1944294802b000a00c404481130ca6057403e4031802a001c00b85290056043c018403b8e121ac4375803b0cfe0d8403b8512800b00140378015000e005c294802b0063198c296868b00a2030c31286330a26112432c4015805a01ec00b86510a5200ac0028001002a013402980470632101c0188066802b005c01585290ca214b403d8663000a000404280070a821f74040806b002a18cc03f406b880e01b2000c02b062601ac064877101260002042c3cf0c160d6c05c835300f205ca040c017079e182c03d80070a8219443ee852d0a5200ac002846102ae043c05b80110172038c07e80a10cc6101c03680150eda18cc2d585130b0a1124250406d8d7a1afc036896480f7)))) (q (q (ReplayFast.packedGroup 4 0x2c0068005000600bc294802b0206001c018806500d201bc000811301120042003c0050006040c0178529005601a40078013018600ec2898407000e193c32985790cb9004e002802f00d2000c08185290056018c04286550cb60c64008400f800a00bc0348003020614a4015806f0002044c0448513001e0046329816500f9003e089800f0d81000e001800c800f1a8c36086bd063e0052001c02f006a000c01780070a2602140444007800a00bc29484a5000601a444c802b0c62001c08980890b0a1394022800f8c6217a435186c50d7e010c02a4007800a00bc2948899000e18c431b86150c6618140158069001e1da43a380850022004c00d8165009e0c6419186fb0cee177c3718629014a084c05e401b8d521ff435340138d8a19c435f80730d79004600283cf00d20c4c1b580790ee227dc009823f0311001e017810f0172144c002810f02ae07140348529113200ac31986370c62181430a85e9001e1da405080fb019610c425d8997000e05043058255076e044c32a862701a9003e36186af10961be2003c005132e038a001c005005e14a444c84a5005600444c280070a260d6c034800f0006030c33086550ca60594010801b04ba238c4808603063e1d1c020401b800a0e4c03a81f5010e048c189801b04460a0c41d81868037) (ReplayFast.packedGroup 3 0x41c3084011800a00bc1748056801f001401782e9001200040d382211332036c3d2802b026e14a4090835b001e00e401e804d00a6018406c8017008d003e002802f01b61e9400081a704422664090835b0a5204dc174800900560dac06e84bb0caa156402d871f0dfa03643764009800a00bc1748001034e08844cc89ab0f4a07dc0d480110dba042c0cb800f00120cd4077804b02b2278a008c00b000a007c01782e9004e06a400c8001034e07dc4d580cb0f4a00fc01585110ab2017c385807511320c7c513882e801f09f40c28028800f02140924003800a26ac29480028003002c00080568007032c030805c8003)) (q (ReplayFast.packedGroup 2 0x1962001c0050006040c00440038006002602b800a8007000c01786550cc200240878653005e00ac0b28659003a1972004c005000200bc0d381f7035200641b283cf0045000e002802f0002069c3d280090a6e0014004802f05d200ac00081a7001e02240088039007a013402483ff00be016c001805900c2) (q (ReplayFast.packedGroup 1 0x2c0068005005e000c0008885001601a402b4003800a002c001810300ad000e0058057005e1984015800b0006196c1ca83190a52043c00384a50fee) (ReplayFast.packedGroup 0 0x2d0016000429682fc8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2439041 : (runProg 6 (evenMask 217) (s2439041,get4 s2439041 0) p2439041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  intro h12 h51 h58 h59 h64 h76 h112 h115 h122 h125
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have good : Claims4 f s2439041 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1526,(R u57 Z2493 57),Z3763⟩,⟨(R u71 Z721 71),(R Z1742 u66 66),(R Z2725 u61 61),Z4044⟩,⟨Z1002,(R u71 Z2003 71),(R Z2909 u128 128),Z4121⟩,⟨Z1307,Z2281,Z3375,Z1307⟩⟩,⟨⟨(R u71 Z312 71),Z1567,Z2586,Z3830⟩,⟨Z845,Z1799,Z2782,Z4062⟩,⟨(R u70 Z1100 70),(R u57 Z2081 57),(R u125 (R u121 Z3132 121) 125),Z4150⟩,⟨(R (R Z1371 u89 89) u123 123),(R u112 Z2357 112),Z3515,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z490,Z1621,(R u51 Z2651 51),Z3875⟩,⟨Z889,Z1860,(R u51 Z2811 51),Z4080⟩,⟨(R u71 Z1153 71),(R (R Z2168 u105 105) u122 122),Z3211,(R u71 Z1153 71)⟩,⟨Z1408,Z2401,Z3591,Z1408⟩⟩,⟨⟨(R u70 Z661 70),Z1696,Z2686,(R (R Z4025 u12 12) u76 76)⟩,⟨(R (R Z948 u67 67) u115 115),(R u70 Z1950 70),(R Z2858 u115 115),Z4101⟩,⟨(R u57 Z1225 57),Z2231,Z3318,(R u57 Z1225 57)⟩,⟨Z1487,(R u112 Z2463 112),Z3710,Z1487⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1534,(R u57 (R u51 Z2502 51) 57),Z3780⟩,⟨(R u71 Z730 71),Z1746,Z2755,Z4048⟩,⟨Z1019,(R (R Z2035 u8 8) u48 48),(R u57 Z2927 57),Z4127⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z2299 u61 61),Z3384,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z373 1),Z1579,(R (R Z2592 u113 113) u122 122),Z3839⟩,⟨Z856,Z1824,Z2791,Z4066⟩,⟨Z1110,Z2132,(R u125 (R u121 Z3142 121) 125),Z4159⟩,⟨Z1376,(R u112 Z2367 112),Z3545,Z1376⟩⟩,⟨⟨Z516,Z1630,(R u51 Z2655 51),Z3882⟩,⟨(R Z897 u66 66),Z1880,Z2820,Z4087⟩,⟨(R Z1186 u8 8),Z2188,(R u125 Z3251 125),(R Z1186 u8 8)⟩,⟨Z1416,(R u112 Z2411 112),Z3619,Z1416⟩⟩,⟨⟨(R u70 Z673 70),Z1707,Z2690,(R (R Z4030 u12 12) u76 76)⟩,⟨Z974,(R u7 Z1965 7),Z2886,Z4106⟩,⟨(R u57 Z1232 57),Z2252,Z3325,(R u57 Z1232 57)⟩,⟨Z1508,(R u112 Z2470 112),Z3716,Z1508⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z1545,Z2541,Z3786⟩,⟨(R u112 Z775 112),(R u51 Z1760 51),Z2761,Z4052⟩,⟨Z1031,(R u112 Z2051 112),(R u64 Z3071 64),Z4131⟩,⟨Z1330,Z2329,Z3427,Z1330⟩⟩,⟨⟨Z421,Z1584,(R (R u51 Z2616 51) u59 59),Z3858⟩,⟨(R Z866 u2 2),Z1831,Z2796,Z4072⟩,⟨(R u7 Z1126 7),(R Z2142 u58 58),(R u125 (R u121 Z3149 121) 125),Z4163⟩,⟨Z1384,Z2372,Z3569,Z1384⟩⟩,⟨⟨Z580,(R Z1638 u128 128),Z2659,(R (R Z4016 u12 12) u76 76)⟩,⟨(R u51 Z907 51),(R u6 Z1918 6),Z2834,Z4091⟩,⟨Z1198,Z2205,(R u64 Z3268 64),Z1198⟩,⟨Z1430,(R u112 Z2415 112),Z3651,Z1430⟩⟩,⟨⟨(R u70 Z679 70),Z1724,(R Z2694 u115 115),Z4034⟩,⟨Z988,(R u7 Z1978 7),Z2892,Z4111⟩,⟨Z1274,(R u112 Z2260 112),Z3337,Z1274⟩,⟨Z1512,(R u112 Z2479 112),Z3722,Z1512⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1550,(R Z2565 u58 58),Z3792⟩,⟨(R u1 Z804 1),Z1777,Z2770,Z4058⟩,⟨(R u6 Z1076 6),(R u57 Z2070 57),(R (R (R Z3100 u122 122) u123 123) u128 128),Z4137⟩,⟨(R Z1345 u59 59),Z2337,Z3501,(R Z1345 u59 59)⟩⟩,⟨⟨Z466,Z1614,Z2647,Z3866⟩,⟨Z880,Z1847,Z2804,Z4076⟩,⟨(R u71 Z1144 71),Z2161,(R u64 Z3173 64),Z4167⟩,⟨Z1402,Z2393,Z3575,Z1402⟩⟩,⟨⟨(R Z627 u69 69),(R u65 Z1673 65),Z2663,(R (R Z4020 u12 12) u76 76)⟩,⟨Z926,(R u70 Z1944 70),Z2847,Z4097⟩,⟨(R Z1210 u72 72),(R (R Z2222 u105 105) u123 123),(R u64 Z3275 64),(R Z1210 u72 72)⟩,⟨Z1481,Z2425,Z3690,Z1481⟩⟩,⟨⟨(R u7 Z704 7),Z1731,(R Z2698 u115 115),Z4038⟩,⟨Z998,(R u71 Z1994 71),Z2901,Z4116⟩,⟨(R Z1292 u58 58),(R Z2273 u76 76),Z3352,(R Z1292 u58 58)⟩,⟨Z1520,(R (R u112 Z2485 112) u128 128),Z3737,Z1520⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1529,(R u57 Z2496 57),Z3775⟩,⟨(R u71 Z723 71),(R Z1743 u66 66),(R Z2726 u61 61),Z4045⟩,⟨Z1003,(R u71 Z2004 71),(R Z2910 u128 128),Z4122⟩,⟨Z1309,Z2283,Z3378,Z1309⟩⟩,⟨⟨(R u71 Z313 71),Z1569,(R (R Z2588 u113 113) u122 122),Z3833⟩,⟨Z847,Z1802,Z2783,Z4063⟩,⟨(R u70 Z1102 70),(R u57 Z2083 57),(R u125 (R u121 Z3136 121) 125),Z4151⟩,⟨(R (R Z1372 u89 89) u123 123),(R u112 Z2358 112),Z3517,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z493,Z1624,(R u51 Z2652 51),Z3876⟩,⟨(R Z892 u66 66),Z1866,(R u51 Z2817 51),Z4083⟩,⟨(R u71 Z1155 71),Z2170,(R u64 Z3219 64),(R u71 Z1155 71)⟩,⟨Z1410,(R Z2406 u48 48),Z3593,Z1410⟩⟩,⟨⟨(R u70 Z664 70),Z1698,Z2687,(R (R Z4027 u12 12) u76 76)⟩,⟨(R (R Z950 u67 67) u115 115),(R u70 Z1951 70),Z2859,Z4102⟩,⟨(R u57 Z1226 57),Z2237,Z3319,(R u57 Z1226 57)⟩,⟨Z1488,(R u112 Z2465 112),Z3712,Z1488⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),Z1535,(R u57 (R u51 Z2503 51) 57),Z3782⟩,⟨(R u71 Z732 71),(R u51 Z1749 51),Z2758,Z4049⟩,⟨Z1022,(R u112 Z2039 112),(R u57 Z2928 57),Z4128⟩,⟨(R (R Z1319 u89 89) u122 122),(R u125 Z2305 125),Z3385,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z396 65),Z1581,(R Z2593 u122 122),Z3840⟩,⟨Z858,Z1825,Z2792,Z4067⟩,⟨(R u7 Z1118 7),(R Z2138 u58 58),(R u125 (R u121 Z3143 121) 125),Z4160⟩,⟨Z1377,(R u112 Z2368 112),Z3563,Z1377⟩⟩,⟨⟨Z519,(R Z1635 u128 128),(R u51 Z2656 51),Z3883⟩,⟨Z898,Z1886,Z2821,Z4088⟩,⟨(R Z1187 u8 8),(R Z2191 u59 59),(R (R Z3262 u123 123) u128 128),(R Z1187 u8 8)⟩,⟨Z1419,(R u112 Z2412 112),Z3620,Z1419⟩⟩,⟨⟨(R u70 Z674 70),Z1710,Z2691,(R (R Z4031 u12 12) u76 76)⟩,⟨Z976,(R u7 Z1971 7),Z2888,Z4108⟩,⟨(R u57 Z1234 57),(R u112 Z2254 112),Z3328,(R u57 Z1234 57)⟩,⟨Z1509,(R u112 Z2472 112),Z3718,Z1509⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1546,Z2560,Z3787⟩,⟨(R u112 Z781 112),(R u51 Z1763 51),Z2764,Z4053⟩,⟨Z1034,(R u112 Z2054 112),(R (R Z3076 u58 58) u59 59),Z4133⟩,⟨Z1336,Z2334,Z3428,Z1336⟩⟩,⟨⟨Z431,Z1586,(R (R u51 Z2618 51) u59 59),Z3859⟩,⟨Z872,Z1836,Z2797,Z4073⟩,⟨(R u7 Z1129 7),Z2154,(R u125 (R u121 Z3150 121) 125),Z4164⟩,⟨Z1386,Z2374,Z3570,Z1386⟩⟩,⟨⟨Z590,(R Z1639 u128 128),Z2660,(R (R Z4017 u12 12) u76 76)⟩,⟨(R u51 Z913 51),(R u6 Z1923 6),Z2836,Z4092⟩,⟨Z1200,(R (R Z2217 u105 105) u123 123),(R u64 Z3269 64),Z1200⟩,⟨Z1439,(R u112 Z2416 112),Z3652,Z1439⟩⟩,⟨⟨Z686,Z1725,(R Z2695 u115 115),Z4035⟩,⟨Z990,(R u71 Z1988 71),Z2895,Z4112⟩,⟨Z1275,(R u112 Z2261 112),Z3339,Z1275⟩,⟨Z1513,(R (R u112 Z2482 112) u128 128),Z3724,Z1513⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1561,(R Z2567 u58 58),Z3801⟩,⟨(R u65 Z821 65),Z1783,Z2771,Z4059⟩,⟨(R u6 Z1077 6),(R u57 Z2072 57),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4138⟩,⟨(R Z1346 u59 59),Z2339,Z3508,(R Z1346 u59 59)⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),Z1615,(R u51 Z2648 51),Z3868⟩,⟨Z882,Z1850,Z2806,Z4077⟩,⟨(R u71 Z1146 71),(R (R Z2164 u105 105) u122 122),(R (R Z3183 u58 58) u61 61),(R u71 Z1146 71)⟩,⟨Z1403,Z2394,Z3577,Z1403⟩⟩,⟨⟨Z633,(R (R Z1687 u105 105) u113 113),Z2667,(R (R Z4021 u12 12) u76 76)⟩,⟨Z929,(R u70 Z1946 70),(R Z2853 u115 115),Z4098⟩,⟨(R Z1212 u72 72),Z2223,(R u64 Z3277 64),(R Z1212 u72 72)⟩,⟨Z1482,Z2427,Z3696,Z1482⟩⟩,⟨⟨(R u71 Z714 71),Z1733,Z2700,Z4039⟩,⟨Z999,(R u71 Z1999 71),Z2904,Z4118⟩,⟨(R Z1293 u58 58),Z2276,Z3353,(R Z1293 u58 58)⟩,⟨Z1522,(R (R u112 Z2486 112) u128 128),Z3749,Z1522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1530,(R u57 Z2497 57),Z3776⟩,⟨(R u71 Z726 71),(R Z1744 u66 66),Z2753,Z4046⟩,⟨Z1004,Z2005,(R Z2911 u128 128),Z4123⟩,⟨Z1312,Z2287,Z3380,Z1312⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1570,(R (R Z2589 u113 113) u122 122),Z3835⟩,⟨Z849,Z1820,Z2784,Z4064⟩,⟨(R u70 Z1103 70),Z2117,(R u125 (R u121 Z3137 121) 125),Z4152⟩,⟨(R (R Z1374 u89 89) u123 123),(R u112 Z2359 112),Z3521,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z495 u3 3) u12 12),Z1625,(R u51 Z2653 51),Z3880⟩,⟨(R Z894 u66 66),Z1869,(R u51 Z2818 51),Z4085⟩,⟨(R u71 Z1156 71),Z2183,(R u64 Z3220 64),(R u71 Z1156 71)⟩,⟨Z1412,(R u112 Z2409 112),Z3596,Z1412⟩⟩,⟨⟨(R u70 Z667 70),Z1701,Z2688,(R (R Z4028 u12 12) u76 76)⟩,⟨Z951,Z1952,(R u64 Z2868 64),Z4103⟩,⟨(R u57 Z1229 57),(R u112 Z2250 112),Z3320,(R u57 Z1229 57)⟩,⟨Z1493,(R u112 Z2466 112),Z3713,Z1493⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z1538,(R u57 Z2505 57),Z3783⟩,⟨(R (R (R Z761 u8 8) u12 12) u48 48),(R u51 Z1752 51),Z2759,Z4050⟩,⟨(R Z1025 u5 5),(R u112 Z2042 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4129⟩,⟨(R (R Z1320 u89 89) u122 122),(R u125 Z2318 125),Z3386,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z399 65),Z1582,(R u51 Z2607 51),Z3841⟩,⟨Z860,Z1826,Z2793,Z4068⟩,⟨(R u7 Z1120 7),(R Z2140 u58 58),(R u125 (R u121 Z3144 121) 125),Z4161⟩,⟨Z1379,(R u112 Z2369 112),Z3564,Z1379⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),(R Z1636 u128 128),(R u51 Z2657 51),Z3884⟩,⟨(R u51 Z902 51),(R Z1901 u69 69),(R u51 Z2823 51),Z4089⟩,⟨Z1191,(R Z2193 u59 59),(R u64 Z3265 64),Z1191⟩,⟨(R Z1422 u76 76),(R u112 Z2413 112),Z3627,(R Z1422 u76 76)⟩⟩,⟨⟨(R u70 Z676 70),Z1721,Z2692,Z4032⟩,⟨Z981,(R u7 Z1976 7),Z2889,Z4109⟩,⟨(R u57 Z1235 57),(R u112 Z2255 112),Z3331,(R u57 Z1235 57)⟩,⟨Z1510,(R u112 Z2474 112),Z3719,Z1510⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1547,(R Z2562 u58 58),Z3789⟩,⟨(R (R Z786 u72 72) u76 76),(R Z1768 u3 3),Z2765,Z4054⟩,⟨(R Z1054 u69 69),(R Z2060 u72 72),Z3098,Z4135⟩,⟨Z1339,Z2335,Z3473,Z1339⟩⟩,⟨⟨Z440,Z1587,(R (R u51 Z2619 51) u59 59),Z3861⟩,⟨Z873,Z1837,Z2800,Z4074⟩,⟨(R u7 Z1130 7),Z2156,Z3158,Z4165⟩,⟨Z1388,Z2380,Z3572,Z1388⟩⟩,⟨⟨Z596,Z1661,Z2661,(R (R Z4018 u12 12) u76 76)⟩,⟨(R u51 Z916 51),(R u6 Z1924 6),Z2840,Z4093⟩,⟨Z1204,(R (R Z2219 u105 105) u123 123),(R u64 Z3271 64),Z1204⟩,⟨(R Z1450 u61 61),(R u112 Z2418 112),Z3653,(R Z1450 u61 61)⟩⟩,⟨⟨(R u7 Z697 7),Z1727,(R Z2696 u115 115),Z4036⟩,⟨Z992,(R u71 Z1991 71),Z2897,Z4113⟩,⟨Z1283,Z2263,Z3341,Z1283⟩,⟨Z1518,(R u112 Z2483 112),Z3733,Z1518⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1565,Z2579,Z3803⟩,⟨(R u65 Z830 65),(R (R Z1795 u67 67) u115 115),Z2780,Z4060⟩,⟨(R u70 Z1095 70),(R u57 Z2074 57),(R (R Z3102 u122 122) u123 123),Z4148⟩,⟨(R Z1348 u59 59),(R Z2353 u48 48),Z3509,(R Z1348 u59 59)⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),Z1616,(R u51 Z2649 51),Z3873⟩,⟨Z884,Z1851,(R u51 Z2807 51),Z4078⟩,⟨(R u71 Z1148 71),(R (R Z2166 u105 105) u122 122),(R u125 Z3193 125),(R u71 Z1148 71)⟩,⟨Z1405,Z2395,Z3579,Z1405⟩⟩,⟨⟨(R u6 Z638 6),Z1693,Z2684,(R (R Z4022 u12 12) u76 76)⟩,⟨Z935,(R u70 Z1947 70),(R Z2854 u115 115),Z4099⟩,⟨(R u57 Z1220 57),Z2225,(R u64 Z3279 64),(R u57 Z1220 57)⟩,⟨Z1485,Z2434,Z3707,Z1485⟩⟩,⟨⟨(R u71 Z717 71),Z1736,(R Z2721 u61 61),Z4041⟩,⟨Z1000,(R u71 Z2000 71),(R Z2906 u128 128),Z4119⟩,⟨(R Z1294 u58 58),Z2278,Z3372,(R Z1294 u58 58)⟩,⟨Z1523,(R (R u112 Z2487 112) u128 128),Z3756,Z1523⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1532,(R u57 (R u51 Z2499 51) 57),Z3778⟩,⟨(R u71 Z729 71),(R Z1745 u66 66),Z2754,Z4047⟩,⟨Z1013,Z2011,(R u57 Z2926 57),Z4125⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z2297 u61 61),Z3382,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z370 1),Z1578,(R (R Z2591 u113 113) u122 122),Z3837⟩,⟨Z854,Z1823,Z2790,Z4065⟩,⟨Z1105,Z2126,(R u125 (R u121 Z3138 121) 125),Z4158⟩,⟨Z1375,(R u112 Z2366 112),Z3524,Z1375⟩⟩,⟨⟨(R (R Z496 u3 3) u12 12),Z1627,(R u51 Z2654 51),Z3881⟩,⟨(R Z896 u66 66),Z1879,(R u51 Z2819 51),Z4086⟩,⟨Z1158,Z2185,(R (R Z3237 u59 59) u61 61),Z1158⟩,⟨Z1414,(R u112 Z2410 112),Z3613,Z1414⟩⟩,⟨⟨(R u70 Z670 70),Z1705,Z2689,(R (R Z4029 u12 12) u76 76)⟩,⟨Z973,Z1958,(R u64 Z2874 64),Z4104⟩,⟨(R u57 Z1231 57),Z2251,Z3321,(R u57 Z1231 57)⟩,⟨Z1500,(R u112 Z2468 112),Z3715,Z1500⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z1541,(R u57 Z2506 57),Z3784⟩,⟨(R u112 Z769 112),(R u51 Z1754 51),Z2760,Z4051⟩,⟨(R Z1027 u5 5),(R u112 Z2045 112),Z3052,Z4130⟩,⟨Z1322,(R Z2324 u105 105),Z3390,Z1322⟩⟩,⟨⟨(R u65 Z405 65),Z1583,(R (R u51 Z2615 51) u59 59),Z3854⟩,⟨Z863,Z1828,Z2794,Z4070⟩,⟨(R u7 Z1122 7),(R Z2141 u58 58),(R u125 (R u121 Z3148 121) 125),Z4162⟩,⟨Z1380,(R u112 Z2371 112),Z3568,Z1380⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),(R Z1637 u128 128),Z2658,(R (R Z4015 u12 12) u76 76)⟩,⟨(R u51 Z905 51),Z1905,(R u51 Z2824 51),Z4090⟩,⟨Z1196,(R Z2194 u59 59),(R u64 Z3266 64),Z1196⟩,⟨Z1428,(R u112 Z2414 112),Z3644,Z1428⟩⟩,⟨⟨(R u70 Z677 70),Z1722,Z2693,Z4033⟩,⟨Z984,(R u7 Z1977 7),Z2891,Z4110⟩,⟨Z1269,Z2257,Z3335,Z1269⟩,⟨Z1511,(R u112 Z2476 112),Z3721,Z1511⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1549,(R Z2563 u58 58),Z3791⟩,⟨(R u1 Z798 1),Z1774,Z2766,Z4056⟩,⟨(R u6 Z1063 6),(R u57 Z2067 57),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4136⟩,⟨(R Z1344 u59 59),Z2336,Z3491,(R Z1344 u59 59)⟩⟩,⟨⟨Z457,Z1608,(R (R u51 Z2620 51) u59 59),Z3862⟩,⟨Z875,Z1839,Z2801,Z4075⟩,⟨(R u71 Z1142 71),Z2158,(R u64 Z3172 64),Z4166⟩,⟨Z1390,Z2382,Z3574,Z1390⟩⟩,⟨⟨Z599,(R u65 Z1670 65),Z2662,(R (R Z4019 u12 12) u76 76)⟩,⟨(R Z919 u3 3),(R u70 Z1938 70),Z2841,Z4095⟩,⟨Z1207,(R (R Z2220 u105 105) u123 123),(R u64 Z3273 64),Z1207⟩,⟨(R Z1451 u61 61),Z2421,Z3658,(R Z1451 u61 61)⟩⟩,⟨⟨(R u7 Z703 7),Z1730,(R Z2697 u115 115),Z4037⟩,⟨Z994,(R u71 Z1993 71),Z2898,Z4114⟩,⟨(R Z1291 u58 58),(R u112 Z2266 112),Z3351,(R Z1291 u58 58)⟩,⟨Z1519,(R (R u112 Z2484 112) u128 128),Z3735,Z1519⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1566,Z2583,Z3823⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1798 u67 67) u115 115),Z2781,Z4061⟩,⟨(R u70 Z1099 70),(R u57 Z2076 57),(R (R Z3104 u122 122) u128 128),Z4149⟩,⟨(R (R Z1370 u89 89) u123 123),(R u112 Z2356 112),Z3512,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z474,Z1619,(R u51 Z2650 51),Z3874⟩,⟨Z886,Z1857,Z2808,Z4079⟩,⟨(R u71 Z1150 71),(R (R Z2167 u105 105) u122 122),(R (R Z3210 u122 122) u128 128),(R u71 Z1150 71)⟩,⟨Z1406,Z2398,Z3589,Z1406⟩⟩,⟨⟨(R u6 Z651 6),Z1695,Z2685,(R (R Z4023 u12 12) u76 76)⟩,⟨(R (R Z947 u67 67) u115 115),(R u70 Z1949 70),(R Z2855 u115 115),Z4100⟩,⟨(R u57 Z1223 57),Z2226,Z3317,(R u57 Z1223 57)⟩,⟨Z1486,(R u112 Z2462 112),Z3708,Z1486⟩⟩,⟨⟨(R u71 Z720 71),(R Z1741 u66 66),(R Z2722 u61 61),Z4043⟩,⟨Z1001,(R u71 Z2002 71),(R Z2907 u128 128),Z4120⟩,⟨Z1306,Z2280,Z3373,Z1306⟩,⟨Z1525,(R u57 (R u51 Z2490 51) 57),Z3757,Z1525⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2439041 ok2439041)
