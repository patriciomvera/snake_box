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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389500989) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 12885991488) (lf 1384489) (lf 1384489)) (lf 96114251527134608856825886) (lf 68725718605909)) (node (node (lf 1695879) (lf 3227927) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 12886089792) (lf 1433647) (lf 1433647)) (lf 46734412161093) (lf 876643)) (node (node (lf 5972860937) (lf 3178813) (lf 5972860937) (lf 5972860937)) (node (lf 11363464596172608667668) (lf 119859250413626) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315529805) (lf 136355080077480)) (node (node (lf 1318945) (lf 3457383) (lf 1318945) (lf 1318945)) (lf 34638710399019) (lf 12544200348022960848916) (lf 69826438324271))) (node (node (node (lf 172037) (lf 140203773386943) (lf 172037) (lf 172037)) (node (lf 128105521160357) (lf 16644087928) (lf 128105521160357) (lf 128105521160357)) (lf 7084410014100092207262) (lf 16980353229)) (node (node (lf 3422724115) (lf 3178785) (lf 3422724115) (lf 3422724115)) (node (lf 11745452199) (lf 16644186232) (lf 11745452199) (lf 11745452199)) (lf 47833655337027) (lf 130307766132933)) (node (node (lf 120407060603027) (lf 3408201) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579666835947558) (lf 139650862661696) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436465223) (lf 68727060930667)) (node (node (lf 3422904355) (lf 3391859) (lf 3422904355) (lf 3422904355)) (lf 68723839311931) (lf 52232641372183) (lf 7584211053))) (node (node (node (lf 4899282953) (lf 3195139) (lf 4899282953) (lf 4899282953)) (node (lf 129204361732267) (lf 12483354682) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421873) (lf 14967070927)) (node (node (lf 5704687637) (lf 3457321) (lf 5704687637) (lf 5704687637)) (node (lf 106114751783081) (lf 136350717116456) (lf 106114751783081) (lf 106114751783081)) (lf 57730333745221) (lf 1612349146718289990)) (node (node (lf 10537361557) (lf 3391829) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136309) (lf 138552693194836) (lf 66524279136309) (lf 66524279136309)) (lf 16040714443) (lf 110016824881924623227781164)) (node (node (lf 88253503491431971867082756) (lf 3391869) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665309) (lf 5973401685) (lf 132506789224625))) (node (node (node (lf 1417349) (lf 3195149) (lf 1417349) (lf 1417349)) (node (lf 3288703013) (lf 16107233392) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 14967054497)) (node (node (lf 84023517546408279781031942) (lf 3391797) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691405331) (lf 102266795671606) (lf 3691405331) (lf 3691405331)) (lf 113813212455107) (lf 7047028777)) (node (node (lf 6375596059) (lf 3195229) (lf 6375596059) (lf 6375596059)) (node (lf 8120639529) (lf 131956697071716) (lf 8120639529) (lf 8120639529)) (lf 5704933443) (lf 9298240007368016167084)) (node (node (lf 30239321546787) (lf 1105925) (lf 30239321546787) (lf 30239321546787)) (lf 1564735) (lf 51133398278219) (lf 16711876792)))) (node (node (node (node (lf 1204357) (lf 16980484285) (lf 1204357) (lf 1204357)) (node (lf 89462576903014139050622984) (lf 14228168788) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691405471) (lf 68725718556749)) (node (node (lf 927837191354318982) (lf 3424537) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 14228267092) (lf 7449485359) (lf 7449485359)) (lf 97926090784102505085681668) (lf 7181459491)) (node (node (lf 10330573028833030750216) (lf 3277119) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 103915996881045) (lf 136351925076026) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 61030211084331)) (node (node (lf 10805829789) (lf 3391851) (lf 10805829789) (lf 10805829789)) (lf 34638576115755) (lf 119311307415701) (lf 140203907735787))) (node (node (node (lf 1220741) (lf 8523849793) (lf 1220741) (lf 1220741)) (node (lf 8560081976655523119240) (lf 17046741118) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9371806279240076607646) (lf 9298154428528259072156)) (node (node (lf 10134659219) (lf 3359011) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 17046839422) (lf 16040452263) (lf 16040452263)) (lf 5839069255) (lf 129757943210180)) (node (node (lf 981886983952629915) (lf 3162443) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11437260579116744491030) (lf 15301640264) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6375989323) (lf 59930565189709)) (node (node (lf 11476967587) (lf 3539315) (lf 11476967587) (lf 11476967587)) (lf 68723570860077) (lf 12617996333166656798742) (lf 7584194641))) (node (node (node (lf 368657) (lf 3285391) (lf 368657) (lf 368657)) (node (lf 129204361715875) (lf 1105992) (lf 129204361715875) (lf 129204361715875)) (lf 106115691323553) (lf 17114587351)) (node (node (lf 117110136348821) (lf 3195179) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833321) (lf 102266661453876) (lf 132503030833321) (lf 132503030833321)) (lf 99135754491495030974873608) (lf 1612349146718060582)) (node (node (lf 12684894365) (lf 3539285) (lf 12684894365) (lf 12684894365)) (node (lf 3825655849) (lf 128657222615126) (lf 3825655849) (lf 3825655849)) (lf 8781650092566125297862) (lf 132507057873069)) (node (node (lf 125905424130211) (lf 3539325) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138605) (lf 66526426865737) (lf 1085498367650955440))) (node (node (node (lf 1679533) (lf 3326221) (lf 1679533) (lf 1679533)) (node (lf 7315365933) (lf 16912539772) (lf 7315365933) (lf 7315365933)) (lf 6644392003) (lf 14832771233)) (node (node (lf 819742003734659206) (lf 3522869) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339638579237) (lf 117659958689846) (lf 31339638579237) (lf 31339638579237)) (lf 129206509461699) (lf 66527500738633)) (node (node (lf 86441664369572614550798358) (lf 3318163) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115288719529) (lf 131957099724906) (lf 106115288719529) (lf 106115288719529)) (lf 5839151123) (lf 1957999)) (node (node (lf 3691323431) (lf 1187845) (lf 3691323431) (lf 3691323431)) (lf 69823350956091) (lf 52232909840411) (lf 2072811)))) (node (node (node (node (lf 1335431) (lf 2089087) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582280) (lf 14630821978) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200686117047) (lf 12839492372788570325020)) (node (node (lf 401425) (lf 3162395) (lf 401425) (lf 401425)) (node (lf 4228243495) (lf 14630920282) (lf 4228243495) (lf 4228243495)) (lf 125908377182403) (lf 59930430971941)) (node (node (lf 50031738724379) (lf 3522881) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366241058964) (lf 116561118134336) (lf 103366241058964) (lf 103366241058964)) (lf 14832771277) (lf 13355938164705535475786)) (node (node (lf 1335331) (lf 3244397) (lf 1335331) (lf 1335331)) (lf 11584834534455803985946) (lf 120960776315028) (lf 140203907735727))) (node (node (node (lf 73735) (lf 8389599345) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 1187975) (lf 1400875) (lf 1400875)) (lf 4362592305) (lf 52232909938719)) (node (node (lf 1220629) (lf 3195173) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 105564391079976) (lf 35737416622121) (lf 35737416622121)) (lf 98530627489893313900199942) (lf 1062977070777794724)) (node (node (lf 1946378261) (lf 3359055) (lf 1946378261) (lf 1946378261)) (node (lf 104465954168982) (lf 16912449608) (lf 104465954168982) (lf 104465954168982)) (lf 7449862223) (lf 68727060930661)) (node (node (lf 24741763391523) (lf 3424633) (lf 24741763391523) (lf 24741763391523)) (lf 68723570810925) (lf 122060287959238) (lf 132507192107217))) (node (node (node (lf 630789) (lf 3416479) (lf 630789) (lf 630789)) (node (lf 1053944579064430763) (lf 14362402902) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115288670369) (lf 122610245099679)) (node (node (lf 1237015) (lf 3457325) (lf 1237015) (lf 1237015)) (node (lf 8855234388183685070992) (lf 117659824472116) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1663051) (lf 8121032805)) (node (node (lf 14832607389) (lf 3473751) (lf 14832607389) (lf 14832607389)) (node (lf 4362543157) (lf 139652339056726) (lf 4362543157) (lf 4362543157)) (lf 12396716465226540220432) (lf 139104396091621)) (node (node (lf 99517413531813) (lf 3441023) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472861) (lf 14564384981) (lf 679987))) (node (node (node (lf 647185) (lf 3260687) (lf 647185) (lf 647185)) (node (lf 15906218155) (lf 11275477032) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 122060556402848)) (node (node (lf 7896026205551422750854) (lf 3473719) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 29140480991253) (lf 131953610063926) (lf 29140480991253) (lf 29140480991253)) (lf 1053962173263995074) (lf 62129453998121)) (node (node (lf 14966595743) (lf 3391845) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184565) (lf 136355548954736) (lf 136902151184565) (lf 136902151184565)) (lf 1744981) (lf 62129856929839)) (node (node (lf 88858040197222780681601030) (lf 11275378728) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148527) (lf 12765570287955624935450) (lf 2089179)))) (node (node (node (node (lf 1597603) (lf 1720444884026638398) (lf 1597603) (lf 1597603)) (node (lf 128104984289447) (lf 15704563818) (lf 128104984289447) (lf 128104984289447)) (lf 105015911309471) (lf 14832853149)) (node (node (lf 1450129) (lf 3490077) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 15704662122) (lf 11879702699) (lf 11879702699)) (lf 1026937276495052932) (lf 13134568226422340206628)) (node (node (lf 10404368998033204142098) (lf 3457347) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772698647) (lf 128655746220096) (lf 31339772698647) (lf 31339772698647)) (lf 15906611405) (lf 13355938164155175485482)) (node (node (lf 6644080675) (lf 3342703) (lf 6644080675) (lf 6644080675)) (lf 1548349) (lf 1761367) (lf 1144046262788374702))) (node (node (node (lf 1122439) (lf 1729451534196801600) (lf 1122439) (lf 1122439)) (node (lf 10994520702001000833058) (lf 12080701492) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4362575905) (lf 69825364418591)) (node (node (lf 46731190509587) (lf 3260711) (lf 46731190509587) (lf 46731190509587)) (node (lf 91882494582086001678942224) (lf 119858042454056) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 117661570228358) (lf 7047012391)) (node (node (lf 6241361941) (lf 3244369) (lf 6241361941) (lf 6241361941)) (node (lf 1515577) (lf 125358553464916) (lf 1515577) (lf 1515577)) (lf 14966989007) (lf 68726792429645)) (node (node (lf 29140078370853) (lf 3539321) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187757) (lf 122060220711062) (lf 132507191877809))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (node (lf 3288703019) (lf 15301927012) (lf 3288703019) (lf 3288703019)) (lf 869299194305052832) (lf 14967087321)) (node (node (lf 5838725143) (lf 3244337) (lf 5838725143) (lf 5838725143)) (node (lf 3557187619) (lf 131953475846196) (lf 3557187619) (lf 3557187619)) (lf 58829979639883) (lf 7584161865)) (node (node (lf 4228128799) (lf 3391835) (lf 4228128799) (lf 4228128799)) (node (lf 8120639541) (lf 136354072559706) (lf 8120639541) (lf 8120639541)) (lf 16174948557) (lf 139104396091565)) (node (node (lf 6641602578041397330052) (lf 3211649) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401697964) (lf 136354006221012) (lf 1693419987324829752))) (node (node (node (lf 1433745) (lf 3490067) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 12215001142) (lf 12684992677) (lf 12684992677)) (lf 55530236715075) (lf 827491)) (node (node (lf 3825475607) (lf 3391803) (lf 3825475607) (lf 3825475607)) (node (lf 11363464596172608782372) (lf 105565599039546) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755211) (lf 136904835899561)) (node (node (lf 12819095703) (lf 3539301) (lf 12819095703) (lf 12819095703)) (node (lf 1116994424628740264) (lf 139654620758136) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 51132995510293) (lf 8523735147)) (node (node (lf 100617059360931) (lf 12214902838) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705567) (lf 14967070923) (lf 1794235))))) (node (node (node (node (node (lf 286725) (lf 8389369917) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 589829) (lf 22542605918217) (lf 22542605918217)) (lf 96114251527134608588390430) (lf 51133398294557)) (node (node (lf 1433759) (lf 3277079) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 589841) (lf 3288719403) (lf 3288719403)) (lf 55530505183301) (lf 811075)) (node (node (lf 10330428900450144256008) (lf 3195197) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 103916265447589) (lf 125356808634426) (lf 103916265447589) (lf 103916265447589)) (lf 6241755205) (lf 136355549880488)) (node (node (lf 4362346527) (lf 3506535) (lf 4362346527) (lf 4362346527)) (lf 34638710399003) (lf 12544200349672429617172) (lf 8523735119))) (node (node (node (lf 303109) (lf 140203706269886) (lf 303109) (lf 303109)) (node (lf 128105521225897) (lf 16912449541) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588751548590) (lf 16980353181)) (node (node (lf 5570207763) (lf 3211553) (lf 5570207763) (lf 5570207763)) (node (lf 12819226795) (lf 16912449553) (lf 12819226795) (lf 12819226795)) (lf 4899528771) (lf 130307766132901)) (node (node (lf 120407194820755) (lf 3457353) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579666835947542) (lf 14227767368) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6376005711) (lf 62129722712141)) (node (node (lf 6644129827) (lf 3424627) (lf 6644129827) (lf 6644129827)) (lf 33539064504365) (lf 12617996333166656897094) (lf 62129856946257))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102815948431523) (lf 12885426183) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421857) (lf 17114587355)) (node (node (lf 46732801187861) (lf 3506473) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849705) (lf 138549740404776) (lf 132503030849705) (lf 132503030849705)) (lf 48933166948361) (lf 1612349146718289958)) (node (node (lf 12684861595) (lf 3424597) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558569) (lf 139652204838996) (lf 35737953558569) (lf 35737953558569)) (lf 14966972615) (lf 132507057873125)) (node (node (lf 88255274378863047984037892) (lf 3416479) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021045) (lf 66526426882121) (lf 1085498367919587536))) (node (node (node (lf 1679493) (lf 3244301) (lf 1679493) (lf 1679493)) (node (lf 7315267629) (lf 16643981319) (lf 7315267629) (lf 7315267629)) (lf 5033730115) (lf 14966988961)) (node (node (lf 100615985488019) (lf 3424565) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959840803) (lf 105565330604086) (lf 3959840803) (lf 3959840803)) (lf 120410416455883) (lf 66528037642341)) (node (node (lf 4228112407) (lf 3277149) (lf 4228112407) (lf 4228112407)) (node (lf 106115288719541) (lf 136354743648356) (lf 106115288719541) (lf 106115288719541)) (lf 5704933395) (lf 8855504637150434525356)) (node (node (lf 2751782947) (lf 1089543) (lf 2751782947) (lf 2751782947)) (lf 35738356244535) (lf 51133398278171) (lf 136904768684216)))) (node (node (node (node (lf 1335429) (lf 16980353213) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582308) (lf 14362001413) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117051) (lf 68725718556701)) (node (node (lf 1187857) (lf 3473689) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 14362001425) (lf 3154468903) (lf 3154468903)) (lf 97926681079912863791333380) (lf 1876069)) (node (node (lf 10330573028833030733832) (lf 3309887) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 103366442524836) (lf 138550948364346) (lf 103366442524836) (lf 103366442524836)) (lf 14832738507) (lf 59930565173323)) (node (node (lf 12953329823) (lf 3441003) (lf 12953329823) (lf 12953329823)) (lf 32439015923739) (lf 121510330671253) (lf 132507192090831))) (node (node (node (lf 1351813) (lf 8523817073) (lf 1351813) (lf 1351813)) (node (lf 8560118005452542083208) (lf 139271) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1581121) (lf 1826911)) (node (node (lf 10403094675) (lf 3391779) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 98967321215016) (lf 16040583343) (lf 16040583343)) (lf 5302181955) (lf 129757943210148)) (node (node (lf 981886983818403986) (lf 3195211) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015777091735) (lf 15704342600) (lf 105015777091735) (lf 105015777091735)) (lf 7449731147) (lf 59930565189677)) (node (node (lf 11476983971) (lf 3252619) (lf 11476983971) (lf 11476983971)) (lf 68723570860061) (lf 12617996332616565440534) (lf 7584194609))) (node (node (node (lf 630801) (lf 3293443) (lf 630801) (lf 630801)) (node (lf 129205167055019) (lf 14227767303) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171377) (lf 14967038111)) (node (node (lf 810733704834072708) (lf 3244331) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132504104607917) (lf 105565196386356) (lf 132504104607917) (lf 132504104607917)) (lf 99135754527523827993837576) (lf 1612349146315407398)) (node (node (lf 14832378013) (lf 3359063) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136297) (lf 131955757547606) (lf 66524279136297) (lf 66524279136297)) (lf 1712209) (lf 139104127639781)) (node (node (lf 99517413499043) (lf 3359103) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138589) (lf 5973385289) (lf 1085497268139327664))) (node (node (node (lf 918828892453732484) (lf 3162383) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 90673421238059478307651620) (lf 17046683655) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 97322144410151951708749891) (lf 14564335777)) (node (node (lf 963857191810515078) (lf 3359031) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339638579221) (lf 119858981978166) (lf 31339638579221) (lf 31339638579221)) (lf 981897982156300482) (lf 66527500738601)) (node (node (lf 10805829787) (lf 3342687) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184567) (lf 136355146301546) (lf 136902151184567) (lf 136902151184567)) (lf 6107586627) (lf 7584211051)) (node (node (lf 30239724199971) (lf 1089553) (lf 30239724199971) (lf 30239724199971)) (lf 35738356211743) (lf 50033349713947) (lf 2072795)))) (node (node (node (node (lf 1597575) (lf 8523735135) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678565896) (lf 15301640197) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200686117039) (lf 14832853205)) (node (node (lf 663569) (lf 3195163) (lf 663569) (lf 663569)) (node (lf 7449468967) (lf 15301640209) (lf 7449468967) (lf 7449468967)) (lf 125908377247941) (lf 57731139018789)) (node (node (lf 50031738740763) (lf 3547567) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 117660629778496) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906513101) (lf 13355938164705535475754)) (node (node (lf 2617548835) (lf 3342701) (lf 2617548835) (lf 2617548835)) (lf 11584825526706189451290) (lf 118761551593620) (lf 140203773485263))) (node (node (node (lf 188423) (lf 8389599297) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 11274616839) (lf 58827831877675) (lf 58827831877675)) (lf 4362592289) (lf 69825364451407)) (node (node (lf 3556941843) (lf 3227941) (lf 3556941843) (lf 3556941843)) (node (lf 62125695688745) (lf 11274879016) (lf 62125695688745) (lf 62125695688745)) (lf 118211393151171) (lf 7047241799)) (node (node (lf 4093878299) (lf 3440975) (lf 4093878299) (lf 4093878299)) (node (lf 101167352037526) (lf 17046683720) (lf 101167352037526) (lf 101167352037526)) (lf 100949364644900102929465414) (lf 62129722662989)) (node (node (lf 29139809902627) (lf 3449251) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 122060287959190) (lf 132507192107185))) (node (node (node (lf 368669) (lf 3449251) (lf 368669) (lf 368669)) (node (lf 1053944578930204834) (lf 14630469639) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7121298999747529801888) (lf 140202699579599)) (node (node (lf 3691175955) (lf 3440943) (lf 3691175955) (lf 3691175955)) (node (lf 8855301943827497287824) (lf 119858847760436) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 58829174317131) (lf 7047258185)) (node (node (lf 8117414157133615939732) (lf 3490135) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023605) (lf 125358956118106) (lf 66524816023605) (lf 66524816023605)) (lf 14027448525) (lf 132507057823949)) (node (node (lf 125905692598437) (lf 3473791) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971885) (lf 136903762043093) (lf 203416228479026))) (node (node (node (lf 385055) (lf 3293455) (lf 385055) (lf 385055)) (node (lf 11879686309) (lf 12080021521) (lf 11879686309) (lf 11879686309)) (lf 111063963566275) (lf 122060556337312)) (node (node (lf 1543675913) (lf 3506487) (lf 1543675913) (lf 1543675913)) (node (lf 31339638464533) (lf 136351656640566) (lf 31339638464533) (lf 31339638464533)) (lf 1679437) (lf 66527500509225)) (node (node (lf 10671579287) (lf 3424613) (lf 10671579287) (lf 10671579287)) (node (lf 136901614280873) (lf 138554572243056) (lf 136901614280873) (lf 136901614280873)) (lf 51133264076883) (lf 8523751535)) (node (node (lf 96218610196643) (lf 12080021509) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148511) (lf 12765561280206010400794) (lf 2089147)))) (node (node (node (node (lf 873787397950718084) (lf 17114718431) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128105521160359) (lf 16107044869) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866551) (lf 14832804045)) (node (node (lf 1712273) (lf 3522845) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 16107044881) (lf 11879702695) (lf 11879702695)) (lf 8412670172895966150788) (lf 13134550210374361710628)) (node (node (lf 87421711769747) (lf 3342661) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638307680279) (lf 131954281152576) (lf 34638307680279) (lf 34638307680279)) (lf 8707854109071898132676) (lf 1071986469458493610)) (node (node (lf 2886000675) (lf 3441009) (lf 2886000675) (lf 2886000675)) (lf 35738222026805) (lf 48934106488855) (lf 1080995317913600174))) (node (node (node (lf 1237127) (lf 1729450434685173824) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616866) (lf 12214255623) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4362477601) (lf 12913148743045081579550)) (node (node (lf 46732801122323) (lf 3375401) (lf 46732801122323) (lf 46732801122323)) (node (lf 91882494649641645491191824) (lf 125355600674856) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 963883583311200390) (lf 7449894951)) (node (node (lf 6241624093) (lf 3342673) (lf 6241624093) (lf 6241624093)) (node (lf 35737953558581) (lf 128657088397396) (lf 35737953558581) (lf 35737953558581)) (lf 16040730831) (lf 68726792429613)) (node (node (lf 55528357437477) (lf 3187075) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187741) (lf 1777753) (lf 132507057856721))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (node (lf 3020251173) (lf 15704342535) (lf 3020251173) (lf 3020251173)) (lf 869299194036617376) (lf 14967087313)) (node (node (lf 5838921751) (lf 3260721) (lf 5838921751) (lf 5838921751)) (node (lf 3557187603) (lf 136351522422836) (lf 3557187603) (lf 3557187603)) (lf 58829979607107) (lf 7584161833)) (node (node (lf 6375612447) (lf 3440987) (lf 6375612447) (lf 6375612447)) (node (lf 4362543145) (lf 138553095848026) (lf 4362543145) (lf 4362543145)) (lf 1080978823360118928) (lf 139104127590605)) (node (node (lf 8412490009117514285188) (lf 3244417) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401697948) (lf 1794139) (lf 136904835801273))) (node (node (node (lf 1695889) (lf 3522835) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 12482723857) (lf 15906218149) (lf 15906218149)) (lf 46734412128323) (lf 7181475939)) (node (node (lf 5972959255) (lf 3440955) (lf 5972959255) (lf 5972959255)) (node (lf 11363464596172608782356) (lf 12482838586) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497035) (lf 136905372803241)) (node (node (lf 14966579351) (lf 3359079) (lf 14966579351) (lf 14966579351)) (node (lf 1116998273120780456) (lf 139654889193596) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 12544200349672429731908) (lf 7449960527)) (node (node (lf 783718705347707014) (lf 12482723845) (lf 783718705347707014) (lf 783718705347707014)) (lf 69823216672815) (lf 999920078253801626) (lf 1144052859522465978))))) (node (node (node (node (node (lf 548899) (lf 1711436585126035516) (lf 548899) (lf 548899)) (node (lf 57727649128487) (lf 1089608) (lf 57727649128487) (lf 57727649128487)) (lf 106115691405495) (lf 68725718605901)) (node (node (lf 1695903) (lf 3375385) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 1187912) (lf 3288719399) (lf 3288719399)) (lf 55531042054213) (lf 811043)) (node (node (lf 10330573028833030750228) (lf 3277117) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 103916265447573) (lf 128655343566906) (lf 103916265447573) (lf 103916265447573)) (lf 7315497029) (lf 1925227)) (node (node (lf 4362346525) (lf 3539303) (lf 4362346525) (lf 4362346525)) (lf 33539064487963) (lf 121510599237829) (lf 8523735087))) (node (node (node (lf 565253) (lf 8523849849) (lf 565253) (lf 565253)) (node (lf 6789194545579406164104) (lf 16912523388) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588751548574) (lf 139103053717709)) (node (node (lf 5570224147) (lf 3244321) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 16912621692) (lf 16040452267) (lf 16040452267)) (lf 47834058006599) (lf 128108474179749)) (node (node (lf 837756402579759250) (lf 3490121) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437233557518980268054) (lf 14362001480) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449747535) (lf 62129722712109)) (node (node (lf 87650737709102135901454371) (lf 3473779) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504349) (lf 12617996333166656897046) (lf 7584211025))) (node (node (node (lf 79174032212100) (lf 3227907) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204227498147) (lf 12886007872) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389105) (lf 14967070879)) (node (node (lf 99516339626131) (lf 3522857) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607919) (lf 139649252048936) (lf 132504104607919) (lf 132504104607919)) (lf 99135754527527676485877828) (lf 13208364209916231598118)) (node (node (lf 14832345243) (lf 3473749) (lf 14832345243) (lf 14832345243)) (node (lf 4362543159) (lf 119861129461846) (lf 4362543159) (lf 4362543159)) (lf 16040714439) (lf 139104396091627)) (node (node (lf 88255274414894044026257412) (lf 3441021) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021037) (lf 5973401673) (lf 1085498367919587504))) (node (node (node (lf 1417373) (lf 3260685) (lf 1417373) (lf 1417373)) (node (lf 4094009381) (lf 16644104312) (lf 4094009381) (lf 4094009381)) (lf 5570601027) (lf 14832836817)) (node (node (lf 118209782145171) (lf 3473717) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840787) (lf 12214403126) (lf 3959840787) (lf 3959840787)) (lf 120410282221763) (lf 62129454227529)) (node (node (lf 6375596055) (lf 3342685) (lf 6375596055) (lf 6375596055)) (node (lf 101717107974313) (lf 138553766936676) (lf 101717107974313) (lf 101717107974313)) (lf 6107619411) (lf 9298240007368015970476)) (node (node (lf 30239724216359) (lf 1106053) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244527) (lf 51133398212635) (lf 136904768684216)))) (node (node (node (node (lf 1597573) (lf 139104127525053) (lf 1597573) (lf 1597573)) (node (lf 89464347790445215167578120) (lf 14362386518) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691372719) (lf 12839352759550854397980)) (node (node (lf 139273) (lf 3490073) (lf 139273) (lf 139273)) (node (lf 4228243499) (lf 14362484822) (lf 4228243499) (lf 4228243499)) (lf 117111747289283) (lf 59930162520133)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (node (lf 103366442524820) (lf 139650460008506) (lf 103366442524820) (lf 103366442524820)) (lf 15906480331) (lf 59930565173291)) (node (node (lf 12953329821) (lf 3457387) (lf 12953329821) (lf 12953329821)) (lf 11584834534455804051498) (lf 120960776315076) (lf 132507192090799))) (node (node (node (lf 1613957) (lf 8523817025) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123400) (lf 1187847) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356260897) (lf 52232909938767)) (node (node (lf 10403111059) (lf 3424547) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 100066832859176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5839052867) (lf 127558718357668)) (node (node (lf 981886983952621714) (lf 3244363) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101717107859607) (lf 16107044936) (lf 101717107859607) (lf 101717107859607)) (lf 6375989319) (lf 68726792478797)) (node (node (lf 93469629776035) (lf 3375481) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311925) (lf 122610110881943) (lf 111225344864161882050265136))) (node (node (node (lf 237573) (lf 3326211) (lf 237573) (lf 237573)) (node (lf 837765199746654370) (lf 14228185172) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557171361) (lf 17114587343)) (node (node (lf 954848892909928580) (lf 3260715) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 132504104607913) (lf 12080185396) (lf 132504104607913) (lf 132504104607913)) (lf 99135754527527676485877768) (lf 1908841)) (node (node (lf 12684861589) (lf 3408215) (lf 12684861589) (lf 12684861589)) (node (lf 8120639543) (lf 136353804124246) (lf 8120639543) (lf 8120639543)) (lf 62127843434569) (lf 130307900350669)) (node (node (lf 125905692565667) (lf 3383707) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472885) (lf 8120901717) (lf 811091))) (node (node (node (lf 253969) (lf 3211535) (lf 253969) (lf 253969)) (node (lf 11879686315) (lf 17046757502) (lf 11879686315) (lf 11879686315)) (lf 13356277955) (lf 122060556402896)) (node (node (lf 963870385950048390) (lf 3408183) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33538661834789) (lf 125356540198966) (lf 33538661834789) (lf 33538661834789)) (lf 1053955576194228418) (lf 57731139051561)) (node (node (lf 10805829783) (lf 3514795) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297257) (lf 138554169589866) (lf 136901614297257) (lf 136901614297257)) (lf 6107586579) (lf 69826572574827)) (node (node (lf 3691307043) (lf 1187973) (lf 3691307043) (lf 3691307043)) (lf 69823350956087) (lf 12765570287955625001034) (lf 2072763)))) (node (node (node (node (lf 1335443) (lf 8523735103) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 15301910628) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117023) (lf 14832853197)) (node (node (lf 1187977) (lf 3244315) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 15302008932) (lf 7449600047) (lf 7449600047)) (lf 954875284410613892) (lf 59930162274341)) (node (node (lf 50031738707987) (lf 3359043) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499191) (lf 119859653066816) (lf 1499191) (lf 1499191)) (lf 14832738501) (lf 13355938164705535279146)) (node (node (lf 2885984291) (lf 3285391) (lf 2885984291) (lf 2885984291)) (lf 11584834533905444192282) (lf 120960574849172) (lf 140203773485231))) (node (node (node (lf 319495) (lf 8389533761) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 11275395112) (lf 58827831894059) (lf 58827831894059)) (lf 35738221944865) (lf 69825364451359)) (node (node (lf 5704425491) (lf 3309861) (lf 5704425491) (lf 5704425491)) (node (lf 35737416605737) (lf 116559507521576) (lf 35737416605737) (lf 35737416605737)) (lf 113263053914246) (lf 7047241767)) (node (node (lf 6241361947) (lf 3178833) (lf 6241361947) (lf 6241361947)) (node (lf 855785096552431766) (lf 117661971955796) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448523) (lf 62129722662957)) (node (node (lf 55528088969251) (lf 3473785) (lf 55528088969251) (lf 55528088969251)) (lf 95509714830349899919622172) (lf 118761685827734) (lf 132507192074449))) (node (node (node (lf 630829) (lf 3482023) (lf 630829) (lf 630829)) (node (lf 1053944579064422562) (lf 14630838362) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 869299194305118384) (lf 140202699579551)) (node (node (lf 5838659603) (lf 3178801) (lf 5838659603) (lf 5838659603)) (node (lf 3691421747) (lf 125356405981236) (lf 3691421747) (lf 3691421747)) (lf 58829979623499) (lf 7047258153)) (node (node (lf 1302559) (lf 3539287) (lf 1302559) (lf 1302559)) (node (lf 3825639465) (lf 128657491050586) (lf 3825639465) (lf 3825639465)) (lf 132505178595533) (lf 132507057823917)) (node (node (lf 125906229469349) (lf 3506559) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971869) (lf 16711885015) (lf 2039929))) (node (node (node (lf 9961593105864873607174) (lf 3326223) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 12080783412) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 122060287901856)) (node (node (lf 3825393685) (lf 3522871) (lf 3825393685) (lf 3825393685)) (node (lf 33538661720085) (lf 138550679928886) (lf 33538661720085) (lf 33538661720085)) (lf 5436448843) (lf 136905372803301)) (node (node (lf 12819095707) (lf 3457381) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184553) (lf 139654083887216) (lf 136902151184553) (lf 136902151184553)) (lf 48933972369429) (lf 7584211023)) (node (node (lf 100616656707747) (lf 12080685108) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705591) (lf 12765570287405265141786) (lf 1925339)))) (node (node (node (node (lf 1089541) (lf 17114718399) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 16107217008) (lf 101716705222821) (lf 101716705222821)) (lf 140200551833775) (lf 16980353237)) (node (node (lf 1204243) (lf 3440927) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 16107315312) (lf 12819243183) (lf 12819243183)) (lf 1026937276964839556) (lf 13134568224772871192612)) (node (node (lf 102815008792731) (lf 3227975) (lf 102815008792731) (lf 102815008792731)) (node (lf 30239992635415) (lf 136352327729216) (lf 30239992635415) (lf 30239992635415)) (lf 1695823) (lf 1941613)) (node (node (lf 3422871587) (lf 3482023) (lf 3422871587) (lf 3422871587)) (lf 35738222026797) (lf 52232641470535) (lf 1144045712696787118))) (node (node (node (lf 1368199) (lf 3162371) (lf 1368199) (lf 1368199)) (node (lf 96218878664867) (lf 12214919222) (lf 96218878664867) (lf 96218878664867)) (lf 96716463925156082222497824) (lf 12913288357382577569822)) (node (node (lf 3557007381) (lf 3408169) (lf 3557007381) (lf 3557007381)) (node (lf 106114751783085) (lf 128654135607336) (lf 106114751783085) (lf 106114751783085)) (lf 44535120453701) (lf 6644359207)) (node (node (lf 85837127663781805736280084) (lf 3342675) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772813353) (lf 131955623329876) (lf 31339772813353) (lf 31339772813353)) (lf 13893198023) (lf 110016382146554406048989228)) (node (node (lf 55528894308389) (lf 3219847) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472891) (lf 48934106603593) (lf 132507057856689))) (node (node (node (lf 1679505) (lf 3178761) (lf 1679505) (lf 1679505)) (node (lf 4094009387) (lf 15704580202) (lf 4094009387) (lf 4094009387)) (lf 869298094524989600) (lf 14967087265)) (node (node (lf 47832446984211) (lf 3309873) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959873587) (lf 138550545711156) (lf 3959873587) (lf 3959873587)) (lf 12175256455500821782594) (lf 8121032777)) (node (node (lf 2080595991) (lf 3490139) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023593) (lf 139652607492186) (lf 66524816023593) (lf 66524816023593)) (lf 5839167571) (lf 139104127590573)) (node (node (lf 8412526040113556504708) (lf 3309953) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401632412) (lf 52233044189259) (lf 16712007896))) (node (node (node (lf 1302663) (lf 3162391) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 12483436602) (lf 15906349229) (lf 15906349229)) (lf 55530505150531) (lf 6778806339)) (node (node (lf 3825393673) (lf 3506491) (lf 3825393673) (lf 3825393673)) (node (lf 11363446580124630417428) (lf 116560715481146) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436448837) (lf 136355549880548)) (node (node (lf 14966841503) (lf 3408231) (lf 14966841503) (lf 14966841503)) (lf 1116998273120764072) (lf 12544200349672429731860) (lf 7449960495)) (node (node (lf 819750800968704134) (lf 12483338298) (lf 819750800968704134) (lf 819750800968704134)) (lf 69823216672799) (lf 1810525) (lf 2072701))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16980484317) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31338833174537) (lf 14227767301) (lf 31338833174537) (lf 31338833174537)) (lf 106115691405487) (lf 68725718605853)) (node (node (lf 1695919) (lf 3408153) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 14227767313) (lf 4228259887) (lf 4228259887)) (lf 55531042086981) (lf 7181459523)) (node (node (lf 10330573028832359645192) (lf 3162431) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 101716973625493) (lf 131953878499386) (lf 101716973625493) (lf 101716973625493)) (lf 7315628109) (lf 61030211084363)) (node (node (lf 10625612834976808796176) (lf 3359083) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 33539064422427) (lf 121510599237781) (lf 110621361578709332567638062))) (node (node (node (lf 1122437) (lf 8523849841) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 17046683653) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371810785588751483038) (lf 139103053717661)) (node (node (lf 82814444134824463330082835) (lf 3277089) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226791) (lf 17046683665) (lf 12819226791) (lf 12819226791)) (lf 5302198343) (lf 130307497435301)) (node (node (lf 981871590655615122) (lf 3539273) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835849238) (lf 14630469704) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5302214727) (lf 68726792478821)) (node (node (lf 11208532131) (lf 3506547) (lf 11208532131) (lf 11208532131)) (lf 68723570860085) (lf 12617969311018801217558) (lf 7584194665))) (node (node (node (lf 237585) (lf 3252619) (lf 237585) (lf 237585)) (node (lf 102816082649251) (lf 589831) (lf 102816082649251) (lf 102816082649251)) (lf 106115691389089) (lf 14967038159)) (node (node (lf 117110136283283) (lf 3162411) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766697) (lf 100067638165556) (lf 106114751766697) (lf 106114751766697)) (lf 99135164195684672269221896) (lf 1612345847780524070)) (node (node (lf 10805813397) (lf 3490133) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023607) (lf 125358687682646) (lf 66524816023607) (lf 66524816023607)) (lf 16040845519) (lf 132507057873101)) (node (node (lf 99517145063587) (lf 3473789) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021021) (lf 8120901719) (lf 1085498367919390896))) (node (node (node (lf 1679517) (lf 3293453) (lf 1679517) (lf 1679517)) (node (lf 7315234853) (lf 16912449543) (lf 7315234853) (lf 7315234853)) (lf 6644342851) (lf 14832836769)) (node (node (lf 118209782210711) (lf 3506485) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 116560447045686) (lf 1482805) (lf 1482805)) (lf 129207314784459) (lf 62129454227497)) (node (node (lf 6375858207) (lf 3277151) (lf 6375858207) (lf 6375858207)) (node (lf 136901614297269) (lf 139653278580836) (lf 136901614297269) (lf 136901614297269)) (lf 5839151171) (lf 9298226494919463764140)) (node (node (lf 3154452519) (lf 139269) (lf 3154452519) (lf 3154452519)) (lf 35738356244511) (lf 52232909905995) (lf 2089213)))) (node (node (node (node (lf 1204359) (lf 139104060407996) (lf 1204359) (lf 1204359)) (node (lf 89464347826474012186542088) (lf 14630469637) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691372703) (lf 12839492372788972978204)) (node (node (lf 270353) (lf 3522841) (lf 270353) (lf 270353)) (node (lf 7449468971) (lf 14630469649) (lf 7449468971) (lf 7449468971)) (lf 125907840311491) (lf 59930162520101)) (node (node (lf 32437539397651) (lf 3408193) (lf 32437539397651) (lf 32437539397651)) (node (lf 101167217803412) (lf 12885491776) (lf 101167217803412) (lf 101167217803412)) (lf 14027432133) (lf 59930564976683)) (node (node (lf 864779649745649808) (lf 3178861) (lf 864779649745649808) (lf 864779649745649808)) (lf 11584834534455804051482) (lf 990910679573102740) (lf 140203907735759))) (node (node (node (lf 1105927) (lf 8523751489) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034107016) (lf 1105937) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356162593) (lf 69825364451415)) (node (node (lf 84672462880915) (lf 3178789) (lf 84672462880915) (lf 84672462880915)) (node (lf 1450033) (lf 102265856147496) (lf 1450033) (lf 1450033)) (lf 5839118407) (lf 129757741613220)) (node (node (lf 1286173) (lf 3342667) (lf 1286173) (lf 1286173)) (node (lf 104465954168998) (lf 16643981384) (lf 104465954168998) (lf 104465954168998)) (lf 7449731143) (lf 68726792478765)) (node (node (lf 1351717) (lf 3408249) (lf 1351717) (lf 1351717)) (lf 68723839311901) (lf 119311441649815) (lf 132507192107241))) (node (node (node (lf 368645) (lf 3350935) (lf 368645) (lf 368645)) (node (lf 1053937981860438178) (lf 14362001415) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115557105825) (lf 17114587295)) (node (node (lf 954862087049461892) (lf 3309867) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7084346957107568115856) (lf 116560312827956) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 99135754527527676485861384) (lf 7584161893)) (node (node (lf 14832345237) (lf 3424599) (lf 14832345237) (lf 14832345237)) (node (lf 35737953542185) (lf 138552827412566) (lf 35737953542185) (lf 35737953542185)) (lf 62127843418185) (lf 130307900350637)) (node (node (lf 125906229436579) (lf 3408255) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472877) (lf 8120901705) (lf 811059))) (node (node (node (lf 385041) (lf 3244303) (lf 385041) (lf 385041)) (node (lf 11611234469) (lf 11274616849) (lf 11611234469) (lf 11611234469)) (lf 13624713411) (lf 999920078052524192)) (node (node (lf 963870386419851398) (lf 3424567) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 33538661834773) (lf 128655075131446) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173398221003) (lf 66528037642281)) (node (node (lf 12819112095) (lf 3375461) (lf 12819112095) (lf 12819112095)) (node (lf 106115288703145) (lf 139653681234026) (lf 106115288703145) (lf 106115288703145)) (lf 102157552558725185994768402) (lf 62129856929871)) (node (node (lf 3691372583) (lf 11274616837) (lf 3691372583) (lf 3691372583)) (lf 69823350956063) (lf 12765570287955625000986) (lf 2089195)))) (node (node (node (node (lf 1597587) (lf 8523604031) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 15704342533) (lf 128104447402149) (lf 128104447402149)) (lf 105015911309487) (lf 16980353243)) (node (node (lf 1319057) (lf 3277083) (lf 1319057) (lf 1319057)) (node (lf 91277957943850287122169894) (lf 15704342545) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1026932878448541828) (lf 13134568226422340206660)) (node (node (lf 10404224882845128286226) (lf 3391811) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638441930775) (lf 125357211287616) (lf 34638441930775) (lf 34638441930775)) (lf 15906480325) (lf 13355929156955920744490)) (node (node (lf 3422855203) (lf 3309935) (lf 3422855203) (lf 3422855203)) (lf 855787295844155546) (lf 990910679573102740) (lf 1144046262788374734))) (node (node (node (lf 581639) (lf 8121098305) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 12080021511) (lf 58827831861283) (lf 58827831861283)) (lf 4362575921) (lf 69825364418639)) (node (node (lf 29139004465171) (lf 3227943) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446953) (lf 117659019165736) (lf 62126769446953) (lf 62126769446953)) (lf 117661100425350) (lf 7449944103)) (node (node (lf 4093878293) (lf 3211601) (lf 4093878293) (lf 4093878293)) (node (lf 104465886920854) (lf 119860995244116) (lf 104465886920854) (lf 104465886920854)) (lf 14027448519) (lf 68727060930605)) (node (node (lf 55528894275619) (lf 3506553) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187765) (lf 999917878962077846) (lf 132507192074417))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1417261) (lf 15301640199) (lf 1417261) (lf 1417261)) (lf 869299194305118368) (lf 9371950412022486253726)) (node (node (lf 3691241495) (lf 3211569) (lf 3691241495) (lf 3691241495)) (node (lf 3959857203) (lf 128654940913716) (lf 3959857203) (lf 3959857203)) (lf 50033081278531) (lf 8121098345)) (node (node (lf 2214846487) (lf 3359067) (lf 2214846487) (lf 2214846487)) (node (lf 66524279119913) (lf 131956025983066) (lf 66524279119913) (lf 66524279119913)) (lf 16174948559) (lf 139104396091597)) (node (node (lf 125906229502117) (lf 3178881) (lf 125906229502117) (lf 125906229502117)) (lf 7084401006900703232156) (lf 16711885013) (lf 8120901689))) (node (node (node (lf 1302673) (lf 3391763) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 12214255633) (lf 15906250925) (lf 15906250925)) (lf 46734143692867) (lf 120960776274080)) (node (node (lf 5972877333) (lf 3359035) (lf 5972877333) (lf 5972877333)) (node (lf 93089501971846011145191444) (lf 139650191573046) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5167996997) (lf 132506789388457)) (node (node (lf 14966579355) (lf 3506533) (lf 14966579355) (lf 14966579355)) (node (lf 864792845495992488) (lf 138555109113976) (lf 864792845495992488) (lf 864792845495992488)) (lf 46734814781461) (lf 7584210991)) (node (node (lf 100617059377319) (lf 12214255621) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705583) (lf 14967087323) (lf 1925307)))) (node (node (node (node (lf 73733) (lf 17114587327) (lf 73733) (lf 73733)) (node (lf 128104984289445) (lf 16643981317) (lf 128104984289445) (lf 128104984289445)) (lf 140200551833759) (lf 14832803997)) (node (node (lf 1812111379) (lf 3522847) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 16643981329) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 13134568226422339960868)) (node (node (lf 120407194837147) (lf 3375433) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307581975) (lf 138551351017536) (lf 34638307581975) (lf 34638307581975)) (lf 5436465227) (lf 62129722712165)) (node (node (lf 6644097059) (lf 3359091) (lf 6644097059) (lf 6644097059)) (lf 35738222026781) (lf 52232641470487) (lf 1974385))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 12482723847) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421881) (lf 14967070935)) (node (node (lf 5704491029) (lf 3424553) (lf 5704491029) (lf 5704491029)) (node (lf 132503030849709) (lf 131952670539816) (lf 132503030849709) (lf 132503030849709)) (lf 40136939708425) (lf 7449665575)) (node (node (lf 10805813403) (lf 3375445) (lf 10805813403) (lf 10805813403)) (node (lf 3825655861) (lf 136353669906516) (lf 3825655861) (lf 3825655861)) (lf 14966972619) (lf 110016824881924623630434348)) (node (node (lf 55528894341157) (lf 3375485) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665325) (lf 66526426882133) (lf 132507057660081))) (node (node (node (lf 1286277) (lf 3178765) (lf 1286277) (lf 1286277)) (node (lf 7315234859) (lf 16107044871) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 14967054545)) (node (node (lf 47832447049751) (lf 3375413) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405347) (lf 139650057355316) (lf 3691405347) (lf 3691405347)) (lf 12175328513094859710530) (lf 8121032745)) (node (node (lf 4228112411) (lf 3539291) (lf 4228112411) (lf 4228112411)) (node (lf 8120705081) (lf 128658162139236) (lf 8120705081) (lf 8120705081)) (lf 6107603027) (lf 9298240007368016167116)) (node (node (lf 1368103) (lf 57349) (lf 1368103) (lf 1368103)) (lf 9298010295745849426076) (lf 52233044189211) (lf 16712007864))) (node (node (node (lf 1433735) (lf 3211543) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 12885426193) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042021443) (lf 6778806307)) (node (node (lf 5973155863) (lf 3522875) (lf 5973155863) (lf 5973155863)) (node (lf 11363464594523139899412) (lf 117660227125306) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241787981) (lf 131957033566376)) (node (node (lf 8191210140627843104918) (lf 3424615) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 12544182333624451366932) (lf 69826438324303)) (node (node (lf 819750800901554310) (lf 12885426181) (lf 819750800901554310) (lf 819750800901554310)) (lf 96111964126363120197550110) (lf 51133398294605) (lf 8389501021))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x27dc4f786b503be31cc19b833313e60da416b89ff13f6106c62e46b581a203e407d82050872036c35a886c990f0e6422e46b593ee27bc0ef80d10046008463989f305fa237c42d899f13961ad435b87d30aca167c50788190fe2289a436c9f713de077c4368c85943e0db41994c838c4601aa436c9f713de077c3ec89af10a22384011802118e60ccc4f9836910d923a642c88e8887310e450588b918fe287a640c375059a08b263fc6cd171531f61ba87de91731b745014883879e01aa21cc20513de077c07c815d01a201344f380030002277c21c89f701c221f443f8883107e210c42488a1112622e408b81f105220a2c63989f305ae30ec46f885b11ee0e341cd818698f7008c01087d9135e31e64e188e105f931ce1b283328873282c10289ef01f603e40ae80d1063a0c7c21c8a1f17161be45018a130cf231ca63bc57f18eb215c4a34c738baa31c60128023003e1a6c4b88c6f90a224842658c6d893e16d2635c69b18d315fc633c975133a2512632c94718c725b44734c619242317e4e18940986b0dcc3f14bfd977e23925c5c5d50fb910e65058c3513ce277c0f78a030fb226d442a892308722ff45c54439803e00943ec89b510aa248c265849f135a216c4cf81ef009e013400180011126232408b8119087208ec3408beb140e17442da44398fb226b442d88f7087131764168a26887310e41c64c5b8b661924513422786de07541134c57939a272a61ac9ff13de008c0108c3513f61f6462b89af1426214447082fd13e6311e1b783b7188d30d64ff89ef0046008461a87d9135a26bc42d885111ee23841c682fd073227cc1b78c5718b3311c5094c578cf23142623c1d5061530d602689e713be0a2c6238075186a21aa62ac6c118a72fdc4d64c51804a008c34d8c4f97a21f62623cc45051601344f38c35188d313625386c0989719e434d4c47809e000c4638c4704753126491899d1369311e3bd868112f61b042538a02987f1fb45114c338aae19ca618c5d70fb930be1f08336916f26ac45b4205870e081260dc36b0fbd30163ef8bff86e2105e17e89f2840b08140ef80fb01f2057406880230042007c5ff80db13ee301450f8c0313e6105c10988bd10a22384199836b10db27fc21c8300882f077c4fb8c33050a300c4f9804d13ce00044ef841700ea21b44218893022e0b5c6178c1b071a30b642d88f6882f147420b8c2d13f5105e20b8336985b147461689ff086a10bc60189f305ae306c4e68c30985b27a44f0836b066a103c2068088980b03ec07c8023003e3014616441793d2278420c8417011130161428bff01f603e40ae89e713be30fc03a8c0510d530fe21d8c3f188b216c621c9ad0fb131061b18332987f057402689e70002252c60e8119187b224461ac83f1142061a5ffc20503be03ec07c815d01a20134011801f0002277c0f489f701c221f443f883f1086224c08b8bff143e300c4f98c3b11c2214445e8c35042530ee16b8c398046008417e4c3786d61f8261ac1df180627cc16b8c2f1836216c6188c3387c210bc19a836b13fd30be1578181185d30c6157818111ee0e34617c399086a27fc1b5845c97ff008c00f8bff185b084c615c8c110aa309a614c4cb05ee230a613c9b50fb123364db838b89960bde42b8924840b077c145820503d20bdc1c3c6e114050bde4fb815d119a0e1c1c580fb01f203440118021003e084c45e88c110a2215447089b505ed309625785a30a621b0260bc819129e26cc4e84c0786e21f7a48ec9ab123908160ae828b119a0e1c1c581df01f603e4068804f009a279c001800113be0814603811903d227dc60b8a0b0aca306c42d894b133e307403a886d1086232411d8c238d021f4a610ca03183f12a42654c1d8aca18b425785a29837008c01088df135a0bde17b89f318061f6450f4c1986c6302260bc00113be16640708c0510f930565fe8a029827157c2bf4c118046008417b8c0f8fb230365e788e097fb009400f8bfc9817157c5034c09879a1172603c891180b20fc5ff4c0386ce0cca600c3cd14452ffe450804d13ce10ec0c34bfd8996148426748cd809e01340018001022e08e444b899511992fee16b83a705f12fe646f8bf7939a25ea5fac4850d352fce33c869897e3031c2c84bef8926162418883cb17db0f240354beb8abe1f4a5f4c5d30b652f9e141823897cb1ab435585170eaa01aa5f1c6ad0d56145c24a4bd98a8a2f625f0c67b0e3e1c4a5efc94112e215fc34d80b1035e0c425eec67b0e4e1c425edc9cd130d2f66155808897af19ec38c4bd592f62f4e4e688ba97a325c45e7c9c3135d2f3606f80dd171d2f2e19086c3179323c45e3c99d13012f16058857c978706bc3574bc188fe1a5a5dfc85512e92ef606d8322977707a41904bb981822ede2d2857d17632ec44a54bb590a2238417d4bb390a225042be4bb190b624fa5d7c6cd0fb92eb646f82fa9757001c0df8b9a975326f44514ba790da2e9602b8ba3908621825d0c76b0d852e7e41e8006973b001c5cdc057107a26ec42f4b99800e24d45cbc9bb10792e564e688ea97271b8c34c4b9190b612a44bd86c0971f07b40f78b8d800e01d442089bd10d92e2e4218b8990da01d25c3c85313892e164cf89cd13592e0e1a98ae297032b942e18ae896ff0d041a38aca96fb2df45b186cf16e12df636886d716c1) (ReplayFast.packedGroup 6 0x42c443888b10a2215447088c1180a1b3410789ef06ea326a480c9ff004600842dd8ced13e632fc63c88bc9123013c0268001022e224441f8901076932fe2dd8023003e2e2c3f086cd06ea32fa676c3710fc133ae4e188e099c703ec0688021003e338c18c831d19ca042c443888b111a214442a885711c2248c4db8ceb144e33b435a8a1e99db009400f8a03180a1b34265849f0c9217542db4c05804600846024ceb99da287c0f489ef03be008c010882b0fb20bf450d86cd0da227cc1668cea99e71b743ec4cf19826283c677c63f0b6533b62ea8bff804600845ff87e0936326c45134ce599ca3382675c227142533962dd8cab8fc20dd46554ce381f6338c6728339069a326c50f4ce99242339e4e1897099cb0094010801f02162214443885b10a223ac4a083210fa20b742bf89fb140e339450f8ce70fe6289a673c01f0042042c442885b11d60c8416e8c3f93f6209461f4ce58ba6336a671c5bb01fe336c670ca1f19bf173c5014cdd8eb201aa66dc023003e1f843ee837106ea1b344f989ef05aa083c1908cd9972a22ea66ac9b718b725b44464205941603441028a0b0b76316c66a8cd7905a287a66ac5bb19a7334c50385cb1405334e4f08be90b6a150c668c8291446187425a846d0b19333e3bc86ca9363280c2e586b290a7214c4d84cb1905e286a655c1e913dd1ace64b8a06840b27dc1a280fb0042007c102810a88731fac5074205910a216c47580d1040a10e43f38a2707da0c8416e8cb4840b034418e82050873288c41988291956287a20bc5d50b6508163f38a27105a287c2ea888710a2238401180210fc207a44f78373082d03ee0ae80d101f203ec102843901b632c43594cc7804a007c662c7df19871b346104cc189c211ca63dc21919851ace4ff89f7030201344f38001030e2284453883f1092224448388db022e04642b28cc70822289c31786b3143e31ec51180231982307c5fd89f298f7008c0108ccd13e60b5c66246b38822289c63d8181004600843598ccd93c210341e6836308ba0c2c19981a7042a07ea663c9ff13ee008c0108cc7143e0dac657845713e60e646608300998f27dc6638a23199a2094649c9ff13ee008c00f8403050e32644f98bfb11c2214445e820913de20c46494ccd9822332e4128a26982327fc02789e70046007c64c87ef13e60cc450b83a717f60b5c1b48c1111be23844f7885b10a21bbc47b88bd071a082411a82ba998f27fc66389f699930f341b18456998f1f9c5138c8f13de20ac649c36919251ace4f982d705fa237c470885b10a2252c4cf89af0b461f4c35987d8998b330417e4cc3841227ba658c43901b627dc10280fb01f2008c0108c8b143e32c45118c1f13e633041d683009983008c00f88e111ce214442b88bd128e32ec50385d70fc21f741b686cd197f083c4f74cbd978e1b1a65dc025004232ca658c023004232c460f89f305fa0b5c65a4c1f804a008400f83670fc21f7c2eb86cd140e280c2ae857f128221444908c1e99731e3c65bc5570f8d32d63f689fa9963009401088e710ae251c65889ef06da1f842eb8a07196715742bf4cb191c2214445e8023003e10ec1044caf86ce0cc2654c8e5041e31c642a88c098bb1f4c46f89cd133d30f6246858c8ebb1d74035443988720f8450580d118e232a44ff8c3d13ee0dac1984c3d82ba034402689e70002317451383f5187a045a656c1a9049d32a650580d1195232ae62e8a2699530574026800113be0fa41f6811701c2224c4de887e98e310e46388a0a994f0b3422c4c71943e0f8410280fb01f2034421989ff191e27bc63889f706d20cc2638c0f901f6081450f8c8f13de03440ae8433063631c263dc825144531c650f8c7113e622e463d4c7193fe0dbc6384ca5935e32764e189c098e327fc1f08181021a27a44f0804d13ce00044ef8187114220fc4358891022e0fd41f88a2700ea192428e817f08b60b040444baf9032315c46f4439941610e450f820501f603e40ae80d1009a00044ef8c7113ee038443f88431126045c64e8baf13dd328e2e987e0975f008c010801f0baa32844f982d705fa238442888bd175e083a650c3670fc1327e5e989ca982700940108c12993b0db464dc5d50fc131c663889ef070e00940118021003e083c45d88bd10b62144475897b12820c843e787d10d8e15fc24f8a070ba616d263fcb9511bd31c601280230baa31745138c710f9e0b544f98c3518fe1be437d8a1314361a6c3b989710d863256428897c98e3008c010832111d6216c46f82fd13e630d463f86f91406284c33c8c7098bb175464a4439840a03ec07c815d01a2013400089df18ba038443e887f107e210c45088930872046264cc3630661325e2e88c958c9216ca21cca0b009a279c21c81869927286c648c2cd08b510e645c87d9135a10e442d87cd0abe25ec50386c70ba231b262ecc5d13de323e36f8023003e30ae615820e991b1b7c10746518ca216e262ecc5d0f9e0b5416e89f318a327ec64589ff06de0edc62c86d118a1322e4168c899066289c642c7e7144510e60128021135e21444a0857f140e174421c4c5d864223ac42d89ad0d6921b6166845c8d6b22e43ec4439905a316a102c0d1040a10e406d86b513ee27bc0ef83e1066a0da421989fe8d6b0344102843901b627dc4f781df190a0344102843901b6)) (q (ReplayFast.packedGroup 6 0x249618f8cd690eb034407f831f143e27cc06b8c13144e321464589ff069a282c02689e70042007c60f810b0302061c450883f10d620c450d8875124a27bc1f08c1586de3242263cc97140e19240128021003e26bc4da885110aa250449184c6924b0d3449286b5069a279c4ef89ad136a216c42a88eb12460c8445c81ef182a01d260fc88710a2250461f4c1381fe0c7c50f89f3191627fc1a68a0b0042007c21c810b030220ac4128a1b14460f34436887513dd21b61b7886c8873221c42889411056209450d8a23079a307c5038c130871307e4f4801d0ba218742c8880f01923002602c88d10ae26dc35a44c78b06280c2fe85b90ce6127c2a584c693630edc1854925869a21d44f787cf05ba314243ac1e9191d213e4b5843580ea213c43a431f863e10d419c80ff0fc2175c50387df0d9a32ec4a088511242301247bc3a7071d224e4bd89cd123d10d607f80d1063e036c4fb8435112627fc47b89f306d631644fd82d70046008417e88e110a2248466348f7863e036c4fb80d101fe10d444989ff06d61f7c366801f004632646018c210822077c42d8a2712f6338c4f7820f1186215c4928c049127008c01085d7140e307c4f98cbb128e215c4738301075a0e6c449443593ee23dc21a89b097ff25244748300886b060465089f3004a008c010801f0fc21f741b686cd140627bc21a8213117a230c428885711c225044928301099e0eb42a58a230cee17f430e8583140d10d63668023004210d415b83011436239437a8855142625d462549b1986e27fa47bc01f0042042c44588551246009466187dc863f282c47b831e918b0ce43f0431f9416175450580ff01a223144ff8c3713ee26c418f80250046007c2da87e10fba280c24f83750d9a27bc614820e936330dc4fb8cab19b5231606880ff1416231450387dd0d9a280c6788025003e31bc4a048c597d216d42a18c97144e2784668438788da12d207fc38701fe338245fc75300d50e1642c88c481ff282c07f85bb070a27fc67689f3186e27dc16a88bf063e32fc45e885111c22ffa45fc5bb01fe339466d4891936622fa1c2ca0b01a226c42dd80d119a505765ea86c681f731a45fa400381f60574068800301b627dc1c383851122287a625c0250046312a448cc8b13fe224419c836106b227bc4f98cb593d2278400e8c9918e61034208840f144e022441588251436288c16683cd199a155c185818d042e074403587570f9532c63a987ca9123322c4ff8021003e042c443888b10a2215447088c1121e27bc64689f3187624044fd88910fe6332a646c3630046007c19981df1919243e00f80210216223442b89b7110e21444708369121e27cc61d8c5913f530063ab8cdc921f0da464c87d90822289c4128c01121d31e62088c98912732d451143858006036c4fb80fb070e03441c283391126289c67a89ff082231e4657833510b627cc4bd83550fbe32c44f74cf58672009400f835106b627cc4f78c030fbe1b345018cb109520e2e1c58982998b2e1c4a1489381a203ec00180db13ee0e1c1c28339112627fc63c885b12f633144f9835513de338e3ef86cd0df61be45018a1b142612a43b98cdf8cf21b02662c0d1180632bc650840d0fbe32c44f0801d03f600540d3830b061e0f2c2eb80cc99631b340ef86f91406284c2548c7b8cf21b1a63cc3391843247c6634c05804a007c610489386720d6c4f787df0df632c243fc6790ee61b3c36143858046008400f810b111621544608923180a27cc4808399070a289c44989ff06d6104422a8335055e077c63d87de870b007c010810b111621544918c0513e62404443885111c2008c43f89ff06d631644fd838505f931662028330980b009400f83671989224e3f989fb0736307c4f9487f9052288c3f689fb183e27cc1cd8900870f1714501420599ce22f2001c0fb02ba0344026800113be282c102831501c221f443f883f108624d4449811700060e1c4f489e1180a0ce41b0835906be27bc4f989ff18e607dc64c8411081e289c04488251056288c50d83cd0c8e155c166830b0b72085c2a287c8980b008400f810b110e222c428885511c2248c61d89f3191627fc64c8411144e20ac4f489e100a2279c012801f1932103420780890a3a191c2a885b9093e131c501490f8da231621c3ccdf000701340ae800113be081418a80e110fe210c4498117141603ec0688a1f00060f841c18caf13e60e1c47b89018046008400f810b060233ac443438781a2081450f800307c232bc4f98001009a05744ef831501c221fc4218893022e0e0c0118021003e16ec07f830111c2214445e87e106da27bc1c38847841e077c19b4003943e01340ae800113be081418a80e110fe210c4498117141603ec001884711ef0ce464d4881854e0222423c021003e042c443885111c230ec4f986b38baa3282001ca1f009a057400089df040a0c54070887f1086224c08c81171102211c43788c901f603442dd80ff186e16ec50f8a0b009e279c00189df13fe32844f98c3b05ae0e6c46f88e110b6214447b899f1396243c1c6843d050601d411d831b144e1a045f586b2863718cc3bf8818840b282c07d80d10042007c4fb820513fe338c18b831f0636240450f8cdf0216221c4288941180a289c61fcc97140e1fc46098a0e980b0fd461f490193fe008c010801f1202) (ReplayFast.packedGroup 6 0x29d46928ce512e22a843758a891a7219ec2ae81af0b7628b44f4808b00b227b419c8843154a3484689831117be033423f809d000e20f441f885f00ae180c3f58a909a4334e4696857d08fe34ba689ca99128225c43628a71037606d40de8a751a4a2a843758ce50cf62684544855d1a720ce44218aa5078629f43e982e5079a2a0404d809900f601e44308d290d2e2a7438e8d2090c317f40da81bb145a27a404d8097011611fc003883d107e217c02b8603152220b433986431551210e2dd87d9136e215c44689ad10b6252c5448d390aba19ec51689e901161c9c34b847f1a5e15f4305805710be218441f8843107a228c00380d50b4a04140ad8833030d33964b88d250d8a344c5448aa1153219ec3458a851a021c046724d3f8bfa11d42ca4d3d83d21b1a69dc5610ac62e7269cc67b0e52121c34b4d2d8cf61a5c2c1857b0e5234e2692c6c514e225c454c867b1a4a2a143768d2c9a7315846974d37821234d647589cd110934b634b871d0e4e1c7c5528d2d153934ce2ae857f1a6302c41874ce58136026438e871f19c931461e18aa518a220d454e4d2f945a27a404580b5017e2e72696c09b013201ec03c8d219a421f1a695c2dd0fa534a633d871f0dc61a5a693c5a7097e041a420c9bd10812e9e5d380749a2f036c19246c592e22a6433d86c5153a1c7c36786971a4a2a84418882b1a2e2a92692ca85090a175c5444d2385aa0c8a68ac7190e2613ec26e46c59532026c04c807b00f23454362871d0e4e1f1c5528d218fce1e7268fc35f1501347604c809706a60d046788a809a3302f417d4d158da62a12659c0c119651b164b881af153219ec34b8a85090a2a243628aa11a2a346468e835914e9347619c8099012e0c2c1af8a8108b60f342088cf9154934661a68a789a2b16ec54c867b035e2a142428a890d8a2a843ec89ad10b625ec345809b0132017402d8d150ed21f1c68c87669a3728b44f4808b06420c9c0cb82e101ae2e3268cc7791a2f1f9c5544d158d8212a4689c5d115191b1604d8099012a174c37d8a8d0f9208a411784a90ed2077c19c836d06e61b1453c8a7513020b5406d885511e20c92688c2d714f9343e4168a809a1b217c02b4d0b8136026436686e319c9342631586729a0f18ac40c4d058da21f62681c55d018215f2680c6e919ff121434b4cfd98d21a5a67dc6dd15092e7e41f8b9e99f320945544cf790b6252c67ac4a90b4533c666e8a7899c7338c4db4ce58f962a72671cc750af9338653c8aa919bb104422d4cdb8132025c4198a81100a20941cc83a7155211642058a7c99af030417d4cd38fb20ce422e4cd1890a1a5c666cc670af5332e11982370bde17b4088811509b613545ce4cc797fa1a62494c9bb12510f6e237850909350f661ed806507b1330e0d3832d061d321e17e82ff0672321a658c5591961220e1e88882997f144c28786a8996b0da41974cab831a188c3384c938a3201ac31187669923047c2fd4c8f8a2a1252646c5d5168d32262ea8b249827304c6448ab30dce2ca2644c6f10dca2aea642c09701362a342ea867498df31bc55f86d9156531be37086db1659314602d805d01361d9c3e54c1398262d8261fc6e1140930ee1aa8c298082042a610cb510ba62d0a60fc2d505ae2b843f98af698272cb43768abe98231b4c36a8ab2980b05b40bc8458979f150429a87c8930f20144df885b130e267c38885e70fa52ea61e6830c93bf2f3c3ec49618c8e19b24a7c2cd08a924964ce8922921f285c3938a129213317c4d7490790ae26da1c5c38b0d81240e62f85829203216c4e5881891c3077c19948db90b625ec36348c1939a25ba45cc9b3129d21d6363884997aa083a308cbb10b45131e4e6894a863f0adc109400397ee25ba000c0d1063e287c00080db13ee000c1b0835906be27bc4f989ff067232d221ccc4b14250ffe03a83ff01ff21c44ca890880a3152c339404f83aa013637b86aa8007000406d89f7063e287c06c80ff0006034421c804f144e32144fb89ff144e104464c89f3009a279c02889010302061c45088a7107e212448388db13ee27fc51384110fe60cdc4fd81df19263042028c3a70fe627ea027c9ff009e01344f380230042007c4128a23098e27cc0288a07197625044a3885110ae221c473810b060230ec0c383b5114626f448140519446014402689e70042007c2b887eb0fda283c4fd85650c5e30ec46f88e110b621444ab88870bde042c308818717522582263c021003e326466681810216222c487885513de23046464439863e287c4928c8881c312a4360400181a203fc18f8a1f141610e443a89f7098e27fc1ac804d13ce008400f800113be22e442888870216055c07048b991c230ec4fd8c59080a0da419b89ef03be323a263c3590042007c41684c690eb0c7c50f835901fe008c01082d505fa238442889af0fb20c7c45c8a1e8d6b073c0fd4439863e287c43a89f70d6a27fc06889f3141632642088a2713d22784207840d01120d8c199843906c227bc41588251436288c2ab82cd079a191c18585b9042e2f643e4487d83aa1bdc3a186aa88730c7c50f887513ee1ad44ff80d113e6282c64c8411144e03fc010801f104a10e4511810b03023332070c0e1030e21f44dd88a08d6b0c7c50f835f141603fc0688021003e2494263ca27180a042c0c084c70d69))) (q (q (ReplayFast.packedGroup 6 0x2144475895712f622f42f686c30d8e083c29587850946346a6b7c9d112ff26cc4bf4d0f837a0be45fe8bf493971a043f48a98901b2a246ad8aa901de18fc548855f1a1e29d4315882d150217f404d8099012e0d642e680c119c615f4366893f10b6272c4158a9d0f961f24406876908b20f8440c4ce38b9a030467187d89a1f2aa46ad880b0fda343c04c809700f201dc60c842908b135b604c809706720d1c6048a809ad702c42c04c198132025c60c4d5b81de017402c863f0c5135464128aa09a97254c4b688f29a2325344e189a097630d9c53a48218aba12a424285a3176215ea077ca89151a157431586591a9603bc5508a810b7e0d7c4108bb79ab626b2410c833154a026c04c87d90d9a20dc54e87cb0ea21b4454a40ef95122a346a58aa10b7e03bc31585fd0132025c02e80591ad635b43218cf10c521f644108a7501822edc62880db128e29e442b841111ce11641cc83bd1a220bea410c6cd0136026404b83cd08ba11641b7882114e21f246a84d6d80f601dc55486570c2e35a26b5c5bf0aba026404b89ad135e216c428894b1282353c6288a79018229d41b18c7908ba2aa41e68d69904a2a92678c099012e0ce41a68cf09a97352c3f04d67876e10a26a5ca8d151218ac2fe8d4a9acb157454285bd1ac712a46b0c61118a1352e6a58a750aba17040608c51127e356e42d894b1ab6168a6afc1bd0601356e2548a849a970ce42ae8ca106e60dc453c8a711502036c2e085a51296216c45d893f0fba2a140208bb91a962a525dcc6cd0dea2a740f480f1856e0842077ca890bfa18ac0778a7501a22a342ae85c1177103be03b8a3101e2356c5508ca101dd356e0688a8d0aba01dc51885bf0b4a252c42d893f135a15ec0778a8d0b7e356c5428485152a0c3c0ea8a711abb0d846aa4d5b86720d943ec8a711ab31bcc54240f181a22a3403b8a31016202a40788ca1154216fc5dbc55d176d355e26389ac9aab1bcc3ec4d53816203041868a749aa31bbc54e4d4f81b61692483c953120e1f626a6c93f01b6216c4a585a499cb339417d4d4b890a15ea6a4c39905f1351632186729a8715742bd4d418ed21b02672c4c711bd33861b987de98a315742be4929935e1f6242fc05709ba24a442f4b8597a21a62488c7d3170a1f6242cc6570ce520fe42c89108d8b1de4360409595321b14428888712fa20fc5508ce5012a3142662ccc51009314633d81af19c229c40de8a75150229c462880b10baa2a3403c8a3100b227b41ad8d4101a2036c53c8c030bae033400a81fa98a306bc187409599ca2a0441f8aa10d8a21444768339012a29d41b9836714e229e46288a7d07c634fe16e8bba98a320fc55086c510a223b46728a81012a29d41b38a7906e629c43ed8339110e06bc69f8a8d01b6350405883110d1602646284d3f907e175455040958fb60ce40d78099012a06f4538836d045229e40ef82d506420f8c1f68a7d0fe62aa2672c83f154233941ba837114e206f453a4ce5907e2a8467286cd0fbd339641f8aa10fbe2a640d7867b0d8a21444be883f1542338453881bd14ea1a2c04c809700ba016c22e845b079a1d9c6724d2581b6342e16e832299cb29c4362885112fa2a6433d809b013201ec03c8ce5153a1f1c3b4879d0d8610440f48a7899cb1a2c3cf86fe99c3026404a8225045e077c36686fb17422a72669c805170f2e1c4b94b9b86ce0c2a41fc5bb0d8a21444be89af107e2a044b8c6d106be1f62430c4a90d8d20fe0d78a99107e2184538867b12e20ce468249718132025c04a8225045e077c36687d908ba0f3453a8d1d155222363bc86c290c3026404b81bd0dd629d41e68cd290870d8c22e483f835e2a6433d868b00ba016c5528767107e29c4685809b013202543ec83391062089454e81df111a1f1a41fc099012e1bac3ec83390696209467046c5953219ec4b889c10d8a29c40de8a751a4a2a84375884310c220fc1cc830517362a041e68aa50e4e1a5c69f880497371b145388d251542339442188610b761bac19c87d9135a216c4a5809b012e20cc552882d155218743398a850c56190c54889238aca33d2446c7690d8520fe3628a71037a29d40d783111a4a2a842dd8ce50d8a29c4375886106721f644db8857111a26d442a8923037a29d40da81bb12e22a6433d8a2d13d2022c0588d4301b6035453c836315022e6c0858185150a3514003883d107e217c02b87291a8f120c34b4d4588f212842654b9b8d8a2e6c5384d43867235062dd81071737010454248618d8a29c40de8a75035e0c2c6728d2515421b1453889c113422a641cc8b9b10c22a945efc727100921862dd86eb035e06f453a83610fb226dc42b888d136a2154491867b078629f45ef8a85061e02c425480410dd616ec26584cd09fa2182699c0db1a5b0f8c1914b9b99ca16646928aa10bfa2e6c04d809700f601dc3398d218fce344e3f5865697bf15a417287d297371a2c04d8099012e017402d8aa50ece20cc412883115022aa454e867308b620843e3486186c206f453a81b5037616ec51689e901160f345408a85008211e40858007030a2e6a421cd25154233943628a710dd606f453a81b5037625c44a081af153216ec02c89ed1512157469c8bdf1a660c3c18580b10afa03341b0809d10862a941e6886115012f7e54c89410d8a29c40dd81b5037a) (ReplayFast.packedGroup 6 0x2f2e3408bca871701041c54ce999d2132a4c0c1e913021b026d2c6f51715220601e88809b4700a401685929b4312146c74d9f85ae0b545704d9d8ba616425f5c48517d61a5c5df89a49a5706f46ce88c09a2334ac6888d4e840b0814107486b937621aa6cecbfd05f1366e23784ec9b331b0400186969b2f1f4c68885a29b2b0b5c17c4d8f8af6319c34d4d2f81a2169a630c41b066d270663185a293032f24190497b98c215ea35ac0590c2e016430986b492eb271440249418d9e1a5a35acaa5190a016402d809b012e17f4544855d0cea16ec54284a912ea2a544bd8a9d0db21ad44c086c10d061a144a089c3129a169c4138d8f1551250604c8097128227042bd857d106a12040608d2f150229d439b837108ba0e644024d8f81b629e40778835150126063b587f515311ad62ae8079146225f44c089c3133a25044a8857d0b4e02c406080d101b629d453c8c0306ce1f7c18786f90d6925ee2ae84a912ea2a5404d80990dea1f2c3e4871d0e861da454c86810fbe25ec4e1894d12fa169c36080db0dc229e41b68a7092f725044e08989134215ec2be88050e261f4c24084770342097469749758136026433c84850da615ec49f8941128a27344e1899d12f624844ba86c1099635943b48041153a29c437d87c8928726cc4a14d6998ce1a5a5c3cb870d3125ce4d98972911326cc4444c859ad22a8402d8c849aef19e436a8d769ad3363c5548d631ad1364e3408779101923d648988f49b1f1fc402c4d8d83aa08926c3c76b0d8135b61b4845c9acb19e43988cfe9ac7185c02c4d598952347e2d186c118c72f1c4a8405980b2016c475c09b012e19d202ec7510136026437a87ca80b3016c02c805d11d62a3464285d10c52356468f4947928e318c17d4d5980f201ec6a9c7e71aa31fa43ce4d1f9542026c04c87e7100e2aa43e38d1e9a4b1d4468fc82b1539277e4ef894099f71c7c6214c0981b60d146a783ed14fb352c19148eb91d62a8402e80590bae18a45428a89152215942dd85fd19f62aa43178d1f14ea30245408d2514f2036c1a28d4f07da254c4b688f306460b743f68a7c9a4b17f41b38d651016354a68fc0c11ac533ee4758aa100ba01642eb8cfa9813026404b8371181134765ca893e976f0b5c17d48eb9522016402e8bb70c5e2aa44758cfb8fce18a2621c67b0d3121be437807491d72a445db862f155216ec02d861d150a2a94621883110662a7454086dd0fb226d44d6899d139a26044758cfb10461da46c380e099f70f84208840b14f2349453e4cdb8952169a5dbcbb715522094552861d0faa31162cc85d898330d7c1a68359150229e460c8a74976f311467d8bb6988b0ce468e8a75188635b453c8d8d1a3d310e552883319e22a025dbca910aca16ec5db87d892971da43e3485b97720c8a42bcc4511d521560688322833f06bc34c415d8aca353a077c099012e10441b5845a80b7363c5528d5102ba2a34077862b0bfa026404b805b00b2067c550883310622a0454e861315222154621885b10ae29e420884590fe60d8c1ef48578aca215c4a54c438672026c04c89ad137e310c53a8cdb0e3a1f2c36687d90b862a12621c33906de29c42e38d590fb1252e4cf87d305ba1fcc53e48578672026c04c8d870f92215c366894b150a216c2e18c429b0f1e245cbc6811531215e54285c31a9d215604c8097103e116a0cfc0ef033e21462eb87e0833f363c55280ef0bae03bc3ee86cd02ba2a3431585fd0c262a442b2819f14f232841b5836d14ea2a045388835153a1bd45428a950952171433c85a31296254442d885512de26046a08d92833f1594366819f150220d454e86fb0dea29c45428a9503d212a433c86c7130221544a880db0b55067e19c842b06ea33b45388a75150a036c16a8565145a27a404585c5008216944a5894d12a6216c4288857110a25644d088f3020e04242f687d3064a0c8c05980bd02b211a40cf8187000e2e5c4504bd38fa6083c5e9899e9aa30574077807b00ee184c32b415d81de19245548d8f154a354453c8825104e20a45508a9d1502175c3ee86fb19da1f8436686f514e22a1453a8339152a07a433c81bd1b0e01042da820f093e057269ec6791a7935463248aa91b1e2a946a880ef0ba61f843248aa91b1e2a941b588291501364e04d80990fba1b343e386f50e3a230454a4d91870a084a6c7c61d01dd363604c809719b9362e3b58d898d021b026c3c077146201744f680e9002e02a424b859298db03446364d8585aa0be26c1c49f1a8135e60588d789b03127c6bfc1071afb03442da4d7b818e0c426bcc4750b2523060de8bf28a57230447540ef81de19242954d77837a1a6a6bac5ad066d35ce38e86969ae315ec6adcbf7127d327e0d789cb81820bf2406c1e90d8514ae5548d5b01de2a2431585fd0cb218fc548855f101a2a843f087dd0a5629d44e58d7114e21bec1ba8c9f153935c654a86790d9a06f4542848517ea25d442a89450182160268dc2d5192b07a43e986c3192a26824e5c6cd0df21bd45428a71153a272c53c836b193f20bc54049cb8ee6157c0f480c10b9615f449f885b12f6272c3614bb993a223be4d988ee8a570ce46508ced06e629e45408a7107da14ac54a86f5150a2a7402087731772327c40c452b83d20fb4366855f0cf22a1424285cb008215ec49f8941139a)) (q (ReplayFast.packedGroup 6 0x387e3f48b6e95232a44009800f002224ca70ec8df1365122e24580071235386e47a83209c330b5c48b426b8e5609aa70bc4870af5385626f88451259384e33c89169c2338441a58357158d38465558341155926ce1cd89b29c1f0b741904e0d81920f2c1864e0b81b616a26d4c34d06c22ab269ecaef0e4e2bb2695c3610082084a536cb670dd62b12534c76100d6124c3574a65854a0aa40d64a61807e00ec2da488d8d02223252ec3e907ea2b8a526ca4d14b32dbc3938b6694ab2dbc5ba8a518ed61c42526cb6f148a2d9a524c6790e4e1a5a522c67b0d2d28be5178b690e4e2d82520cb67158a34f457b4a3d805600a41874a3982f603aa51acd4b06491bbe37386ef16c528c61ad8345155928be390873116bd289657689c3158d27b606d8aea93cb164c0a7858c93c3039419849cd80ce04924e1c1bd17f526f6187830d04f2076a4ddc4970b1926ce16b834f037a0be24d5c1bb17e526a636a8d2a904316f4410401b943a006a4d3ca0d134d269650489a4934728044d1499f93f2267a4ceca2513392656510899492db28a44b64969943225a24aeca0512b925664fa895892af28544ab495393e2254a49ec9fd127924ce5088932811327b4044493193da24c2495c9eb125500e60138038805f278c017490d803a24323bbc02b0eed0116013804480870234018804281132794044401380260222008c0110111003e00780888037298400d49a794a2006a4d2ca4d0035268e522801a933f28f400d499d94d2006a4caca65003525b6536801a92d3297400d495d9492006a4acca390035255e52c801a92a728d400d493d9482006a499ca55003524c6518801a925728bc00d407f80fe006a03ec07d003500fe01f801a807b00f400d40398072006a017c02f003524364f0801a8103020400d403b8076006a02bc90d00ad001e486800680eb25a403a484b92d2212a432c99510c921364ca884c908b26ac42248b3935622ca48cc9bd125523264de88c8916326f445848c79376231a455c9b3115521ee4d9887a922f270c6d4489b9386226a0d2c9c30349029e4e180a6922b270c4ac48f9938623e2454c9cd115114ce4e685329133273444c4879939a21e2489c9cd12ad05a64898168827b244c09e4871922621c247fc91311fd223e489888e90e725b4439486992da21a2469c96d12b923464b6895288d72674235426b933a09aa3e9c9a90fa522b64d387d29157268c3e948a9933e1f4a44fc9a50fa515be49e856e8a6724c4299489d926614ca235c91908d5226e48b846a91332454235429791a60a5a135c8d104d5069645581a490f722b40d24879915206920b4c89f02d121de44e8168827b226c09e4873913204f2053c877014d21c643d80a690d321e4053407590e601d2432c87100e9015e434805690c7218c02b484d90ca015a003c84d000d212e4258006908b21140034e098dae1b745964e078cf62faa5f7c02d17dd03fe3b980fe9a1f1bb46874d998cf23662668c6d319a12f360198bcc971f00d45c74d658db23592671c35919c520f6011883c999f1a0466748c18daa230215dc09105750ae604882b8830f023c0c341c5804607120e0c0230381070e01181c283e300d40f844b1806e12c2245c0250915122601284888aa3024c2a84043803e010a3bbc26f0eed38161b889b0870f00fc1c34c8f805a323a25dc03f097512de01f84b6897300fc25c44b5807e12d224cc02d0931156e04d855a819700a406540cf8052033a066c02901990b4604c82d0859f026416742d381320b4a0c7c097031d011601c804497cf09645f34bd9807e2f62074c03b01d103ae01d80ea81db00ec07641fd807a07f224ac02d092907fe01e81fe83f700f40fd449b805a126a24bc02d092d1276016849c83bb00ac0ee41db8056076a0ecc02b03b1366e2848d9a9b6736d46d943db805a0f6a3f1c6f90fc520f633c86830d0a001c0e1883d137622ba701c5c71a9d308e2ec866c9343270c4d08c229c03191c33a4dff831a11726e6c3751b9937f62a385390f9137ee3e2853b0f9537e619f8bbc9bef0dd46e5498d933a26326fac1d3045d238e4d988e29313270c4c44dcf827e115a6e3cdcf167e371c41287ed168137ce2b28b349be3156433947498e8e1d24035486b90d601d26e1c4a91b8536262548d889bdf0a5414983209bdb02ac1864deb817a0ecc17d486780ae25a44334de98c5e379e2b285a29bcb1f3434b4de38cd61f2a6f0c7c50a261f226efc2d501b60cfc1928d4b0b51373e1ba8dcf0fda2d043f988271685377606883249bb7063422c4dd98cf22ce2420c841000d2e8e02b8ba311ad375e05882fa9ba306bc6e84dd58e3e2cea3bbc1a903b910060f686850d8503fe3ba877700ea03fc2004dd38c5616c26e8c1df0449370e6e186c09b9f2cf46e6c6fb0fbd372e37c87de9b93209c5a044e989d211ca6e3c7f3168537162b28b369b871f342d348bf83be034419a45a18b420c923b0c755117d1d7e3af80690ec1370616e83f5071d36fe03380650ec510960bc817d17d1108e2128083084536f606d85c50b4d36ee313862500d5320e3108c829b73019c03483d69b6f0c3c185814d019936d63f887f9161936ce5ae87f316012f8e5f1802d0d59334633c8cd09b630d0c6d7c2dd07c60c826d6c6fb19c136ae4e1855f1b5326843e94da783d2) (ReplayFast.packedGroup 6 0x3f56013802b1fa93f5e4168a289fab0b341174fd3941218044994fd18f221e3c0444fcf8c9e02227e6c5d519d93f2e33c81e91c1e23b44788ce718e224945e386970422133c361871d12970abc2a5894a9f93240c4be4fc78baa30da78bc48517ea0bf43e68f169aef003400580090df635dc4a94947928e160a793cf27020d3f1625480410d9a03042e0855d11ca237c4738925098e31d462d84cd19ea15f461d854b0c5617f40c086729d473a8c17e4faf8dea3ebc50a4fc38bae368a7e0c8ad1f7f23446de4fbd8952362a672c55d0b8203046728d4e9f7717046044fb983d2254a7dbc6c701b2391a7dac73100353ece413801a9f6331942bd4faf801a002c00486fb12a63a5c5024fad890e11fc5ce4fab8d02347a7d4c00d0016002406d832311e623446a785651f4f1fac4994fa587a6203c13d830a9f4717442c84c43837e310a7d0c74f0e9a01aa7cfc1e90d060c9406e88449f3b019c03287669f37169c7cccc630d8d3e5e25486e100821b1c7cac893099910be0f480db09521b840208dbd12a22554638888f11ea0844084842f064d3b5625485c5008236f476a84cc9f2712b42578b8c9f230f4c1ea806a9f1f0c8c7c6c8f50fa53e2e2ae85c10182317c2bf4f898aba170477a4f878a9618ac3364f858aba170406089470afd3e0e4be86c29f0317046814f7f86463df65da88ec9ef70b543678679118226a40f4896f075a2fdc5ca86c3064a0c840b180fe9ef30a2c0cd82389e2307543554cfb8cf63c4467d4f778d323dd63e782f882e305c40c74f739e221a5a7b8c1d50e9e1d34185830f029a01aa5d5c1b717553dbe33f82d9122d3db61b3832e9ed7035c5c74f69874e18047b3c2fb18ca15f27b2c17301d10a46191829106493d8e2b384a10b4d3d8605982db05f52fb67068bec97431a045d04f5f8d461a9428d4f5d8022004c01d4f5b9eae16ca7acc55712c13d5e2da8f558a860e1a7a9c5cf0b8a2d327a8c5d7186d3d3e23a858c9e9b0bf47a5cbfd12c53d263dd86769e8f024c04684cf15053d1630e86210c2e0164504888316213b8623a8ee09e8718bc5a34f418ab219da79fc2cb08b13cf62af85ee9e7702a40654f3985961f1a79bc61d0c262d6a79acc0d05f53cce2df8e709e63065412d823a8dc71b8c55d4f2f99aa0412796c19903853cae0608106803f008400f80011d4630e2794c1091e4f223c4aa4f258afe3c8e63a88ac99af0d4466b4f219b3a3c7e2c9861b1e3b11b424b4f1b8c261642427c6e719f518ee427863a9e3319c433b85390ab533ee0de8cfa9e2f31942bf4f159146061a789c64b0c8e39aa788cbbf113d3c3e2e88cab1e0a16cc07280ca9e1b00c401a8a57037a083a642c09701363214339475d8eb61d72785ce81037a2a4a784c7e90fd62d52475c74b005600b4357405b80b623aa783c029005a282430e859680b7025c04d805b0ced3c1630e85909e0719ec4544f018abe0b5c05d811510d128463f58a109dff00dc01985a69dfb084c107828505753bee2fa85ed022a04442ff8b9c9d3b0b5c1d28e9c9df31c7c34b496790ca2e244b3863b0abe2e942408ef78bfe15ea77ac0c10afd3bce36087cd0b450a26144829304213bc6172838e9ddf1a140f186c29ddb11bc28484969dd712a42624ee99daa1312773c55f0af53b9634388449dc7128476c4ee181621652143c28704213b7e4c489150bea1f3438c4edd892a1aba76dc35519ad3b662b385a29daf0e1c2c94ed5898e247a769c73b1a193b462ae85a29d9f0d5468c8e3f17493b363a186a89d972dac33d8b629d9301042654ec781a2041a0fcc1f9065d3b160a080ab01953b0e7198aea9d8311c429e84b49d7f06cc17e4d1985ae0e9468c4ebd978e1b2275dc3f907ee2e2275cc73b135538c616e8e309d6f29d400780130022256275ac04102113ace0b181590211258e33c86d50d351836306884d12c53ac600889529d5f00444ca4ead91da23e41c74eab8e761cdc59c8b3d1d531bd460d4ea78ef22daa752c021003e00040834ea391ce316c0834ea183662e7274fc4910b193a7606182fe9d37158c05d857c9d332f1c44f4e978cf2343a74ac52f0b4511ee435847b17113a4e33d8ad69d2302fc0854e8f890a132a23dcd0d08f62102746c55d16a13a2e59083e315ed3a264a38c509d0f22a44b786989d0b0bcc5fa4e83890a15fa740c08d0122084a73fc2890526082a23dc56108f615ea73ec57b1cf711d43574e79890a1a7a73bc67b169139d624285829ce7158434388aa9ce315742d24e6f8aba22aa736c2d7074a030c17d4e6b8026003c01e4e6980820842733c041099d39960de869e9cc712145664e6186ae38fe16b8e3e9cbf0bf42bbc7cd0aee1a6a72ec107111e261272dcbfd05f939662b08563173d395e0688be89cab15b44224e538e7e015c4c941a5846e0692728c5d30fb9393e0de8d7999ce33ac34d8d7905f9393605885929c971a1c724c56b122d391e0f381e3171939162a587c69c871ab4354827b03b139063a887c29c7f0e8c0dc82f89c7b15b42b58113171938ee587836b15c938e647d895b19960e3271bc6811ab138d637a86aa9c670fd45dd4e3187ea0c8a717c49108e538b63408b5e9c571de45af4e2987f20fdc5d34e278cf6245a135c1bb073a0ad4119826a9c4b03441984e23822a2e72710c5071a19)))) (q (q (q (ReplayFast.packedGroup 6 0x239c2638c5b1a4d03b60318a010012002c006899d075a27e44828a0d05aa0cec01680291ff217f47fd80ec9ffb1bec1bb4ffb818217047444ff980c628041d689f9120a283406d82d5067600b40148597141203042e08ce505f618ac4738c5b020a060433849058baa368c50480c113f20b540318a0106760b9c7f182fb120a28547f5c7e10fba1be41bb4fe3801a002c00483ad073604ac4ce49058baa368c50480c1001a002c00488e5177e3f8c482899c9fc7239c63a800d0016002450285cb090a15fc73ac55f1f4d389e2e58e74920b018c50083ad13f20b5419d82e7001a002c00487e10fba0ddc7d786f9003628546b28a0482571fb449e4063801a002c004812b00c624126a6c55f0b82340c3178d4c9337331c17e406380160024006899b14423f0c031800d0012002c20bc5cb12b9018e0058009001a00ac095899b144238144ac8063145227e416a8e27142a0cfc0608a051fc618ac7f586f912a601040f48d3501a2036c20b89a69feb12d429b866c9a6b041c69a83249fd715c4006802b17c53e0e0f48f829fc72814006800b001237dc4a98fe3171628346efc1e90952377a7f1c00d0016002437a8fb29fb33ee47d94e2793f2002c004800d005604ac4cd8a211c0a25640318e2714513c5e0de86ed1e2d389e4138a1d1c4e27c41ba8fb98df63f52713c67901820cfc16a81bd03d21b5417e88e511be2f1c5ca86c3102a0c82508c77f10d5045e04f81169337018c5148825133527ae1fe80d70645266e095800d00160024482c7ed13391a4e45687d3122e31d447489af0afe0bf434987d8803b03042e689eb003a338c2bf813b0a060ed61da884d120904ae4fc806313fa04ac508800d001600244ce899b13c73f644d2499b94520024005800d133a26541a68ff712b20fd416e802d0056173406089e30642389c4cd8a150ea21ac437b8fb89c4f00340058009132a28a4710c82b0035278e006800b001223b462f8ceb05f60e644158a1d1fd21fac40789330fd21d442af8a191c4e28524cdc0270056077c4f182fd19d626bc3ec86cd0dd6266a4f1c1df13d6278c013801d0056064c0df81bd13e20b3411486cd0fb228144d784850cf2339c62f8ceb0afe160c34b8e6d1cb23882508c00900160034095899d00c628a450889f89f53174c6d14a11801600240068ff712b227f41fa82dd067e28447f18fa91f4d3f8e0058009001a3fdc4ac833f1fc6245c47683210fc20dd47dc4fe38016002400686811f7f1fa44b44fa993fa0fd416e85bb0baa28343178fa89eff17545068a051e0f12147c24a11946a157c5084a35801a002c00489a50bae3c1a095c9fd00c627e451a89f51efe04ac5104f7f80c620945144a35945200340058009146a380e4128994946b0cfc1d38a2907ea0b7451a85d50bae283450480db01823dfa51aca29001a002c0048fb3067e0b743ee83a7005a00a4006800b00123ebc076c5931349018e0318fbf01d910fe187843f062125d6455897484a7118c26e40ed93f20034005800901da018c3f38fe3132a3fd43158061005200ac3f987ef0fe227f4129893305ba3fac4fa830f0622112c32686490c9e022450682ad0aca036c70181df14693fc647a83249fd71fcc3f389fd0012002c006899d074e27e416e80631fc626547fa862b0c9228343b28ce514111d9601680290ec93f8e004800b001a2674315812b0fe625644fe82d5074e0cfc3248a0d19ca3f0e7e189a494fb036c53e8d4e9f7f104c20a864d0111018e07689f9001a002c004806319f71f9c4ce4063801600240068cfb12b20cfc4118413082a022420589fd07c2002c004800d19f6256416a80630fde1fc427889331fc6265416a8fbf1412173425d4fbf805a00a42ca8da30ba228343328a050aca036c2a48323093e3efc47944bb8abe12ea7f1c009001a002c49987fd081627f47f585bb1fc53fae02f802d0052018c2c987e10c52111c3384fe38baa175c5068a090aca12ea67dc02900560c3c188843f1045266e4f882cd04511e562548dbc8f271b9c67d44bb81823da2095c02900563f8a076c7f100be00243f9812b103612ec20a808513f2062c0bf80ed0fe627f416e8009001a002c3f889330fde28643f3899d1036017c016806300561eb450486290ce619c42ea8995140a156c3d886af0d021b7450a872717d512ee4fc84bb0f251d966d186590b2912f636d8fea89770034004800b0f2a28643c8801b0552021c3b48061005a018c01587e70fe2206c3b289330d5e285425e8ff10abe12ec4d287ad8ba2368a25ec009001600343f3899d097a20c44ca479380c200b4031802b01121e3c3c987ad0fce266a7fbc02900560f341884ff586720d047f9ca3d13e93f8e1b8830e93371d9435747ad81121e4c50c800b03fe0034004878f003615142a3876913f228547f18a211fe212f638f86cf0d02009c01587f313fa0b747f588ab122e3dcc4f8899b12fa0dd43608225140a0abc25e87ac9fc70224006800b00121e3c00d87e71fc53fc6006800b00121fc449985650abe269c4d28fef8ba216c27f6c5bb0fb13fae3b5868119293f6601680291fb13fa6006800b001217f430b89331fcf157c2be4c518b7e31427f2c55f19c53f8e418899c9fc307dc20683349fbf20cc4ce4fdd87da0c827edc5cd14111a3662f89170d1a15ea7ecc61d0b29) (ReplayFast.packedGroup 6 0x25641a8800b001200344ce8027140220cc5108a3d12b220a451487f313fa0b5c1d68851141220d450e802d142a3ebc7bf87e4804f0024005800d133a007420b802d142a018c0138a29104a28847a8836b1fb2282451e89530aba25641aa80c118d22572013c063001a002c004802b0036009c510836b147a017a015c06308220024005800d133a105c0168a15202e2564015899500be0ce41b489530dd606f43ec89af19d62fec7eb405f80c6104400e859900c2017c00483310fe60f7c22b816d01d500ae00e859900c60dac7dc832f1fea0cc200ec00d001600244d3800b00120034031801d0036009c51085d5186e28345004027801a002c0048831108e267200ec417005a28540318027001a002c004802b0f5a268c00e89f106d20b347dc8fd5044a265436681f70cf22864044864713ea101420889fd145220944ce8ff71e1e256450483590fb20b5c4d78e75122d27d6005800d00121eb44d18063003a27c41b48a19004e00ac166822503ee3ee44ca8a35133a20945148fd113e928d6005800d00121eb44d18063003a27c41b482cd08b6060419880d1004e00ac11281f7143202243238fb9132a3f5436684171fee3c3c4ac8a0906b21f640608f2e9433018c207802981ce0cc200ec00d0012002c3d689a3082e00b450a8201143226543758361005228a4412801d133a1f642e88ff7135e2824502895919ce030478b40298016003400487ad1346018c324841120223f44411401d801a002400589a306c200b450a86eb082e00a4412899d0fb23fdc78289af12b228246738c5f19d606f406082fd06021f3c3e882d70d3209a400e4a19801a002400580630f5a268c20b85d506d63efc3f247ad80c600b450a800d001600243d6899d106620a45108a291f5217545048ca1140a1fbc4ac8a19075a19ec7f18953069e030451a4fe380c60db46bbc6fb0fc928d620b802d142a31a43e88d0e8f5b018c0168a15001a002c00487e7145220b451085d5146a328450287e10fba2564242833906da03046bb8953037a3f8a20bc00d001600243d6841714112836006800b0012006c41a882f1ffd1eb6006800b00121eb45108fa9141a17144ae47ad8012002c00685c70f5a269a7f1c97911d23f8c180502d8082399c29084caa05705cc07550298f6219ca634c6ed090a31a478b416982260f9c0b450278daa12a42428ec89f9f01047e7413d830a02fc09e50258736408e16b89a8a023018c005808301ce3f6a807c0e7066d40361d980bd06013f66006800b00123f62800c29b08b53f4e2b28fd29feb002c00490229fe7103c0754fbf805a28540058009001a28f44ac8a0500c63d44504848501823efc4bb8c750b0615fc2fe855f0aba24cc4d3863f0baa3fd42d84fbf801a00240058a3d12b2018c7a88a09005a285424286cd1aee006c33c8d650d2e267438f8fbe9e2f06f478b87cf17e93fa623c867d0d353f4e31785a49f9f128c2654da381a20f8419847658aba245a17ac55d0b4d0146060900a805b0034005800900a226547e7899d1062287441989a3201e254c7f986df202e25640318825145210446d1802d00561f6435786ad135e26d44db871d0f7a1ebc64e8c7118b6208c50282f50fe21d947e988049f9f0034005800900a22654016802b108e3f3c50e484790564042028c063001a002c004900d0036211c028836b20022802475c18f0ce90146006800b0012403442388eb203625643ef8dcb0fc21b344a98a05143200340058009003616ec3b58681146a17540608a0d06aa0104254855d1b0e347c4be89830c56317c62d82f71fd2042c266818100a1211e006800b0012403400d8063133a211c41a88270df2268c514836b186e10442ea832f0662408e0fd808301d5408663185a6a03f1754075501d854e07ea80dc063005200ac1b3830e908f00b401586ac85eb0e64031845903020104085810905ea03444234fdb83f60cda6d1c5bb1b463f6a80cc5ad1471405e031802900560d8c1874ff386720d5c7f9500f80c60da437b8fd49fbf06740c982f89f9f1d443574d0985c2158c48b45218a42154261fc477173927e62428d010f9a15fa4facfcf104503b60c08d0880c703b44fa8063140227e4006800b001230fc16e893d1fbe403c4ce4fdf805200ac1e18310987f3f7c07689f500c62804030805f00520034005800900560c4461f899d07ba403e41487f314513f3e3268fcea00320bc8084c3fa002288407689f5005200ac807800d0012002c187837312a627e461f81e9064223c45e387e7145222347df50158b82353a800c0632001404e41690118fce28a2807c0ed13ea0ce451e500d805a00ac37a86aca017157c300857ca013218c803c8b30385386e3e981e91c35401600d882b13293a860dc8ea0a00718dc25285a29f0f26b426389b5124a12a467a8f8709894006500800d0016002441688331fff33ec5144ff98fd626727efc063140227e41f68a290012003400583e31faf1fcc49e40ed801a002c00480ed132a018c5008fd7001a002c00480ed132a018c50089058fce3f7a076c9f905aa018c500833b001a002c0048905141a036c0768a351ff2349c4ae4ff980c63f8c5004d278aba17040608d2681db27e44828a0d01b60b540318a01067600340058009133a0eb407685bb0bae282450280c10aba349e7c282fb11be)) (q (ReplayFast.packedGroup 6 0x15ea045c08b172e15c4622805a81172e5c2ae85c100ba2a9404d8099012e01e403d86b50ce62a1431580ef1552209c54e808b0f961f2438e879d19ea1d0c4a68a9519ce19e43698cfe81df18ac2ae85c1206e03bc53c8d4f129a254462f8bc70af6340c23a848514ea2a5425489e90d9a1bd437c8a9d14e207a476a87a50d9127a635687df03aa0ce41b88a71085e2a02077c55d0b8203bc5408835153a208467a8a95129a1bd462f87df1a062ec2045c6cd172e1704516808b13d21bd437d8a85152a29c481384a91f4a247a6b1c0d1195d25ae1a280c1075a0b547be80948c7b10d44b5863c9a4b036431c85a49a4314c474a4d13839e0c4267cc6f1063f01041ad831e990b11d43544b97951a2e5c80e8aa0983306bc1074b9780ba2a946428cf895330334188469f835e2fca04ac3ed1779017602e8aa11832017455087e71552348438e805b0b762a6454a869f151a17445448a85090a1ba43ec89af19ce025254cc05d15421f9c5548d251a411a7e04d80971ac619cc3f3807b00ee166468940958d3e20ac04a874515390176690871d0136025c6b186730c56016c2dd85d50bae2a345448a850aba40f45cb8cf512a22f1c02e8a950da640ba02ec4a900ba1d2c54e8a990db2361a5cbc679152a1d2c5cb503d80b6175404d80971ac619cc03b807b1a25354636c86811f41348604d80971ac619cc02d807700f6354455085d51a41354604d809900f201ec3f38aa910562a746a887c6a0770c3c0548a1c84370cdc10d8330a0731c9c34c503780f201dc03d86010c862a4281ac5c31ab140ce2ae8d589f231b947c84cf78c5633da818c33d135140be2dd85d7190a2a24542855d095212142d1869719ce253280ec5d500b5406e5e88d00a02f0b7474c4c85951a192464250138dbe40463008ce2a00b245c7ffc8ed17793afe16c8ebe9fef1a6c3e782fc995b10141b180651fea05040a3839708a61fdc14c8cad06153fd61b1830c9fc70e845704fd9859a1f12663c6ed037a331c4d94fd58df60db43ef4fd18e3e1c427e1cae1161a364c582400b80160cca7dfc14f191e3ee600b80cc9f530c3c185814d1f513ede1df83c100d53ebe187830b0d561ab40a685171f5309f40354fa597ee131c77985a30b521e0c3e685670ad23eda779cbf7098e3bca7d0c5c51ab13e4638f8cfe9eff174c2c64f7b8a3205440354e558ad6395209fc5fb0ff205ac09f81249eeb157c2e489109ee3203c353c5950d4e0c426a3c7391a8d3d7616584549e5f29e4008800f0026267a789c2cd0f953c3e3098fa29db339fc58f882d16f539fe4128833164127e62e489f89ceb0094011869e9cd7342416f88449c43015c4c9873c9b771a3c7ba4db782f203a26c6c2d506760c826a2c17901d534fe0a680ca99272b3456c8ad10db212a468f876b15ad320e69f8afe98c3121467e4bed88c23b62004c00917d931060048f90980300247894be580123d723aec0090eb92eae0048fa094d300247b84a61801239aa51ec00914d101fe004807e80fb002403e403b801200ea040c009010100f6004803c946b0024530403f801200fa514c0091b751d86004876094430024641474980121d2250ec0091b6d28660048c92942b002460048838012220a504c00917c901ae004806a9403026c04b8d4493fb0cf47bd49318a2e125a20bc50909d509360a18124825b09bc126402b825a006c0158371082e2652015c02b079a27f40048931061609cc64149fd801200ac09683cd00fe3e943f382d1061625b410f8c7d200900ae004807d007a00ec03f802b188228124acc3cd088e2802015c3cd08aa0dc44ca812d1c4200aa096c009079a01f403f87eb13fa04b4499837106c6265450487590fd2203c50289690fda17f422c825504fe19a430e81af03ae1f2c4d289570d9a157c2e689590cf6363a504c00913fa0d8c1b7812d079a01f403f89311412203c60087510fce1fb40ed8429062228360a38458941300244988c82940b1f9c3f68428825b27f41b1899f06e226541b787eb079a0b2c22887ed0012254c499807d126224f409682dd140a1c743f48c010ea225a44ab86eb100e054c06489a51c0e2572502c009126228224fec00912620f3403e803d007601fc4fe82cd05962814504cc83101d28163a881db061527f61e687ed13fa1152500c147061927f63f38333085127d61b78d8c93e30c34188837303b5278e243847f175525664ab848512b924262d3852d0b491e865f989ab0f41211e0f38e7f0d8503b62d280ed02091eb60dd87a1836a2e7220bc82b00550226004803d00760b5416b899f18c224f2016c1b705b20bf2015c7e712d9009e208801d86d20cd2006c0db0209002e80e83308013009c004800d0016278c5028027001a002c004802b132a00748098a00803b00340058009005626540168a150dd20074242855d004e105c7fb895906b20304031c7d900c324242bf402b80160024006901b12b200b450a8485003a157420b80c10afe00ac4a9835518d100ae4a28bbf127e2fdc031802d142a121400e800d001600241b687df0cf212a436986fb0d2e1b043d0801a804f002c004800d133a009c5008833144228147e1800d00160024031899d004e28044198a2100560db44a9836712b20ce400e8417005a28542ae805f818231a2015c009001600340138a01147a) (ReplayFast.packedGroup 6 0x1f6289bc3870b6144d617288a8a25b11d4896513383922f8a485c1d10625100e03a890b080544c61c78e238222388a897c0450449032e2c989e5019544b62fe858ca2570b04112512981822be46728b1ea24f107c8074efb88ee3bea892c6770c8e156a891c55b0ced44864478ec7066d447e441880ea23b20c45ba511b853a1f1a748c00f002625b20c2c1851d2144661638250a22f103c4408363081a2f941995115816a1eb2889cb21106e2dd2888c7c90f8609dc167510f9166218a886c149031d269e009800f0022269a885c78f2079442627085490a1e11ca883c85d008544160a780cc8a43132c29084cea0870d94821510380d6124c2c65101943a033403281daa1ff335408350fd84e60b427d4c1d71f521aba87dc55d1b2d43e614d82d0a1ef1eac4024a118f02284281ac7790d0240d287ac6010be543ce1e583c900d543c62e985b0a1df0d947d450ed86be0d3457150eb86be2c620b8c67702e219b2874c84f17fa270a538c2dd185a2e541ca8323046629c2873c37110a143964d9867918b9438e1ba8c8395d2320c55b424984920042870c1f50e05437e1dd83b900d50f1e16a89a0878b0f1c1e2806aa1bb13545d350db86f60c2a86cc76b1695435e202832ea1ab12a43178b26a1a71de4868c62f1f41433e2548d96a19b0ce41878e109ef71b4436f8aba80b301647bd4fa980b23ea27d7c0591f5d002602c8008988301646204c0180b230023aec0590eb92eae02c8baa94d301645344a3d80b228f2008c0590021003e02c800e802701640094a2980b228a23b0c0590ec1288602c8a208e9301643a44a1980b2286250ac0591429220e02c888297df01645f74a0980b22822022c05900892f6602c8bd880d7016403550cb8ac2158c5c750c98da206fc5f9826905f1431e33c86d10d2d336e2e18cdaa18b1f9c3f58b5ca07319ec81c4f1184f20772757c05900263aba356c05903aa3c4435685171f51430e5fb8b951aee1f3c19245118ce219d4288855aa183362c5e483229f6f01647db50bf82a20f72758c05900263ac285ec83110662c6a85dc5b3217302a40744205840a258a774cee90b4d42de24b8594a16b016430d861f00d542ce00a8c0306ce02a44de50b1905e2c7a857cb17105a2d9a856c0590022003c009893ca1573b645bb50a995f220b458450a7904a1fa456e50a586ea1f826bbc1e90dc21b1a631c3751aed21c625485c5206e11c663185a8821f14f423884ea81732e9442080b9021e21c2851c01701d541260b99048a14319e4680509f828e063a84ec5c90dd21214262509b8b9e2b3284cc34d158d425e20f841d1d6d36ae16e8daaa12b07a40f681c0a1271b745664e6b9cd6245a08bc5f30bda058408b5091857e1f1a847c67b1221423620a84131d6d422e165845ca1130b74488508780b21f143e182cb0ab22884441880ea10b1c742a587c2a1070fd416e8328a103156c336507f831619c283ec82715b141ee0bd817d066141e64148adea0ef0164331818d0e921f1a83ac1f7196941ce2ea85b0a0e320a45655053890a414a837c3f520db245c835c9cf103141a68318adea0cf12a4832c7791b31418e3bc8ad6a0c312142de855d0cf233d482d894ca0bf2b644138adea0bb12142de855d0cf212a4369905b129a25f467a88130d81416e6738c5f0d2e1ffc2bd505989521c9c6cc5057890a415625490538da63662828c55d0b7a3342827cac905ba2b1a696c33b1a59413658181bd155d28965128aaca0972c1c3988b02a09302b409250478da61b3c5964be580b2003c5f249418cf22502822ce991b15410e0fb832e9efb3df45de504198ba26ca81fc0590022004c007899ca07b0aa45304f6981ce16ca530c05914c110be2e2842e99cb157c7b44095868a0252621c2d519c91e663958c428f2f1e5c04387989df7157c77d4e6b8f9e39aa78bc6ed1e2d1eb601187ac93c7008c4f1442f868610ba7c9c0371f253da616b8f689c8f00d472350358dba40d26a8c76b1aa1409e2e0902689770b5c25d4f978b8a3e5a672c33f19c93f4633d8fd0a04b0d3c81249ab8daa26aa695c6f31a551b1634086c49d731b5475c50378db23ef27c8c67b1f213f861b48fe0a05f1744782412d835204b27b2c0ad1ec9268e02c8011001e004c4d1502b815a40aa440c059110129860088a60a03b07643574f77911e252274ac1af08ea1ac26fcc2dd064937961b18411065d361e1fa8e0e9b0b0d9c3ef4d7f802a073c50e4d0b875a340e19d8d8499ff0bdc2624cf180820d6c1094cd9818201046bf4ca9802a032a622c0411952272a5d8ca1d207600540054b978dea301a554c0c1067e0bea552c1d506de0c2a550c2d5153b3fc44c24a95867a06f47328bfd1b2929e662f8ce714f12a360fa832e95130f8c6854a8599ce33ac7bb49fd8e6227f2540c015034e287253ccde50af529d616a832494e334340698b9e945b19fc0c986989403104465a49e9864a3364107492385aa37e235acced0195026e00b80ca812f19e4361408b834e076a03dcd4b1c1501e65ca8bbc80ef0b5417d405d8aca18bc67a405b802a049202cc05901162a2402e8aa50136025c03c807700f6016c2dd85d70ba22a845468a85104a20cc5548a8119e21b743ec89ad098e28043398a910c56248a02cc08b1512184c02c40ef82c6169204cc6090902))) (q (q (ReplayFast.packedGroup 6 0x2cec59a8ae71646468c59e51f396262c3c81b8b1aa34302146cd91a0a3e30b5c1cd838ea3db021c21043db8ff20f6a480c779120147ae0f48f96a3a71de440c46fd9052268a1edc7eb07b61fc48e986fd22c6175c826c7e106ea1bfa643d04d159129c653888f70a6b366c29a866c977317448ef4b8392e625fc34b917c91ef2e0c2fd46fda3a61fc41ed8a7107c211d436688f708520aac14e86fd0f8e467c315863f0cc647ac37d8591016233b43f0918306722ee48c089d1103238ac8bf897911d2418c6cf8c8705f60e9c82651eb87b629c43f888f708520aac37e829d233e18fc8e987c70cc6152c31583e108ea1b343808f1b016247b422e8399235a47ac8eb91ef96c62dac5bb8b2f169a419e3939066a3af20945858b6d15ea2b745a78b3105ba0d043bc85c30952475c17d51eb96f247ac8f151ed86720dbc8f18bb9104a45d45978f531dd52ee65b68af515ba2d3c3bc8923177220628f5caf706822b7a8f1cb5116662de48d885c31dd52e0e8c2859091ef474c3f883db14e210347a88b8307b6474c7a8840d0fe229c41f084750d9a3bb42fd810d230a3c6c78785bb0e020b341b491e30ce61f1c09f84430ed202b4186833303be479c47b8b6515ba2ddc598809723d3314c8a548f7904a45d45848adb12de0b5c61688f6a3cf2d9c5bd8b51166629648f2c4a91b31478e28785570026125a8f0c3631379477e2d991dd8b622f948edc0e5096600fa8e9c7f123a642c28ecc36d0fc1474e53887f1084e1bf4315829d0556108c1f084750d9a18fc8cf91b50df632848e98b0b16ca2db458f8b7b15ba2d3c5618b3113661de42e284a923af3bcc46f51d3a3a6475658b882916cd474e716917f12de315c8e78829103247463bc8b18a39f36d45908adf166629646638ac4a33f197c3e34a71810a467a37ec3db010e020c6cd85fb230a164453885d70df9473605680ea94e30f6c04191850b2216ec086829d05561fc41f084750d9a473420685d70ba21f1c2a5850f0cd6125c00b845f024a04bc0a18e2d0e02117443683391dd646c48ba8b0b16ca288c5338aa316da2bd456e8b770d2e1a6c0db87d90e5229c44d65175904a45d2775c977177e0bdc4da87d9165e3bac5a651cd87b6020c8c285910fe2175c85551cb8ef22db28e4cad9106a2b2a8e3c55d1a3d4716007801a97071904748800f207e20947574b7f83d22e821edc7f907b50cee5bf8af306762c725bfcb7f1705470e5b78b7523622d4459991c192de2fdc81b43db87b605d44e6501f97ca1e748bb833287b7407c1ed85fb02fa12643208012a37712a487d4e038c82004c0078e911c0640fa694cb6716de2dd46948b78a30b02ac8c251b9906a2c428d9c55d0979407e04184750fe21fac8dc91b3203e10348dd862b0c7e46f28dfc7e1088e19da8dec6cd234e41944138b6716862ccc8308b50a03f1fc421182a70106126437f801706da0ccc80f87e0a3770f6c4e685fa9df32d945b68ef916e546e63f587f12366458e8b1911da23a2de48dbc82716e146d63f890aaa3670aac14e91af0f8d46c65268b7a939b126424e8017139946be287849ca35b0a7415590f30a1e1f1a8d2c06700d20f72858d0e121622dea870d16723490886870919f00220a8c44082210d4a06b28d3cb3116da2d3c5b991a315e9377e55f8b2d15e2377c5a5511d904a44728d1c0db10e1467e0be8175234e17ea110c7f521c2366c14e82ab2346006424b850f233e46b43e386ff044221428d6c29d05561f1c37e51ab945e46ac5b250b1a1622dca8b3c82722cd46ae5b6871f16e546a65bd8b671686296467e51a78fea366a8d1d0e123454696590883516e9468e00c8499092a1a94284919fa33e46860be81750bf5467e0088881054606b28cec41f083a00428cdcb0d230f209c583518582820492870c7f90fe2461c8c286a50c821fd404280870852109c00a919b1ea20114870519b810e021421385570ce604fc22491198a821f1a870c70321c20da40d691190449461604287f90032005424b80670a124612430cb5110c22cca8ccc2d711ed2a561d38a94a32f2b4456b90371599461e00c918709c612528cac6810d85464e59e855d169546463408b3aa31f43cc8c6c3630615462e57f855d15f9462600c80150bf604940338494a30f1fe400c8495010a00540339185824a19042fd518396662b145b78b7b16ce2d4457b84a9149207a406d8349218625ba8c0c97312fe45f48bfce2d22f145f65af8b47165245ee25486c4a2f31a6c5248ad7037a2af28bbc4450f8d42ae73f90aaa2eb2dac5248b62a2e70b3c3e35065945e2dd45b48b61169645a48325171954e29ac5628b6715be27f457b516f8d922cac2548b48a2db2d2c5ba8b6922d23eae3bc8faaa2d72cc45b98b4f1aa22db28b4c4a9165938b633c8e2ca2cf2dd44148b1aa2cb1e5c2a4516396e62dec4158b76a2c30b54190515f8a1e12528aecb8f06413ece7d9903ea2b712a42ae84c505ee22b28acc06700d20f7a8abc1bd069e083a8aac33922a717343ec515187e20fcc5c4514f83aa0dbc189514d8e2626244be514b86b233ca8a4c1e70efa1b0a8a3c64b0c8e3a460088e90a28b143c28a8676a08b1a04822514385824506206845a9cff39fc58e882916f144fe6a1857b0abe2d1289ec50f0ab51e6e04180850f3544ee360913998a6) (ReplayFast.packedGroup 6 0x2c2c5988b7715ea2d3c16e83f501c20d345e48bbc80f3215c412917516122b045a68af312de0b741fa834900f1215e5858b7715ea2d3c16e83f51b52215c5de4c2796f22bdc8d88bbf069a309a927d24d1605492e9258aeca49b2924582524b95de34f452252498bf619bc0b588f6a48f1744677524596060fa458b52419dda125c2fd806720924902921cb0b07d22c7a1bdc37b0619490610d8700a47f06f456e523d8f220b143e3523b802a076a91bc2c30f8d48861f18b1684431fe411052138ee61de45b4449b8a2a184c24d51cd8dea125a151c2a3053a09fa73bce77168d45c65a78add1b6f248c57a42218fea0882211c585191d08868b886a5044214541f086cd1b6e18ac0be92130922488491b86f50df218fc32086190c2e1964009806b05460a7413f842307b210348e64423994243cc2115239958a3b6c56f5237a442484c6db82210c2e458c0be86410cb6446c0095235905a20ac58d522d8c3201aa910c6431b6d45565a0855d169d36de8b886a504420f843669213002e11bc23684910fe21fac6db92030df21e5c910907321624554206840f186e004c3328548a44348849168423244f0d9c5d852038fe21fac8b14db7a426088400b87eb0fe245c4248846d0d4a14542fe84750d9a1bdc37a8619244e108c91692031b6e16e2901d2331c2248c45a08b31169e16f49015233967e2d3459785bd246548c69188825243148b6066843ea44f186403585fd2446489c2dd86670cca48b4919923116822d3c561922f15b948ce59f8b0916d62d3456d855d1a861a0416b8f22a46320945a88adf158a2d0c917c357240548b688d85b902f20cac21382cb08ba0e649148a7116162d045618add06ae48ae16b87d9181a3b6a914cb3f16122b0456d80c106aa0b5c4a34a71904a2c3456f8b33168603041ac8a712295489e00c90ab059610342078255002609fc2ab9225888619d2911d18f215548860a78151062146de04291b6a43f0d94187521d81b62bfa90dcb6d16622d3c81b8b72a29f43cc8a752138442184c6478220a417111c33a520393be350a8fdc2dd097942f685e8b7716e220d458e50bda17a2c7c41b8b72a3b30e9c1d08acaa2e308843099170a2370aac88d51d786da1bfa8e7cb67239e2dea8dfd1d90dfd46de0438428a3430dcc37f51718442145424e4fb78cea111c3f042218fea0882701cfb7062135ee8b88b7494e30b5c79a49f596f246dc5bb43db869a2bb2110c7f90fd6480c8d083db0fe227d424982210dea3d4421480870ab6175c8df42218fe2458c1ed89f5092612443f8920323421a9411084750d9a1bdc5388429010e0aac14e807f096a380c3158d7b0c7e467c3e385910a96198c058921b06f211741cc91d723d72ccc5a885c3119935ee8798d7a9c07468421480871b360a74155847511ee17ec2dd8589015a10fc2dc87c7119a0e2c2a5882516da2bd45a78ac323d62cc2538c7f124064684110840d1c0629c2004c36300120c2a62acf3900d529c63f883db0dee27d490191a10d4a11d43669213241629c42dd88cd071620945b68b4f16622b743408779095231548a5438b96d62cbc5608b4d0d021de4254838a919b2de45998ac515be2d44254914b0082233280fcb2b157a47ec5a44fb38e120e324fac7f124060f6c35286cd1f6627d437a86f9203d47368d391ad104e473280fc3e1203e487431f9154a43b18ac67685bb0c7e485e8d191a723fa209c8c9916ca41f2db457a8d931585407e8d08429010e0e1c6cd83e10bf6461421f901f22ab46b48e6882716162db457a8b41169e2b0c8aa8adca39b2da45838b4b15e22afc56c916905ae1a043bc833d130146b65868b6f16862dd45628adf16a22bdc8aac2d7236527d63f88fb3234210a414e82ab24060f6c23a91cd13ea458c31586cd0c7e1f1c2a5915522ee2cfc5978b4d0b7a485a8bbc825243a2db28aad219241d27d61ed92030fe23ecc8e691a10852455414e82a70e0601144fa51558c561fc48d08fb308520aac90183db0d4a11d436686f7235a0c2c8bb854b0cbe18fc90d915516da2dec90ecb41169e2cc42ae9034a4372dac5978ac115e62d348f5c68123d545564128b4316662d4490c855d1f0e45528e6d1a10852021c6cd86a50bf6461421f8d9b0bf611d43668387203e308c2a5850f092a005c09f86710b76483c90b882516162db45a08b4f1662473456e5217967e2c245b58b2f169a473456d520f961a2dbc5a18b3315be2d448e6c2d70d02456a7e1cfc3155d407e7b285b89f67480c20687f123420f6c110901f0dea48548e686411d22004c0078fb2a39b1be40fd836b0bf6483c8e68332a41f483c2ea91daa03f1fc48b183db24061fc490b8221081a1bdc0fd91a1081a1904009915f203d485e901840d0fe2468490b91631846143c2ab8013092948668ff8b42a42f1fc49099162a42b14242378494a3b716cc8ed85b0a4270f6c8d092030442103437b920f0aae19cc224818d088e1f1c0058541242341242fd520f97ca48361c385b8a417463c1b18509061e46142fd5209888619ca903d0f30621480e3f59202a40b2c2456d82d7071d480e3f883db236a480637a90b0a3ff2ccc2de8b50a3fb2dbc5998b7516a212a42ae86810ed6347a8fdc4a91d9147e681d8332a3ef2dbc3908b74a3eb462c57c8aff15c22bec2178aaea347)) (q (ReplayFast.packedGroup 6 0x42ac36686a50922123c37b917724b2463c5325177a2ee2dac5978b3f169a1a04955c779238d4aa668b8ae6a54f2efc5225221a4422c0a952c64108b20b140095235a2262de45b8882f1639444e91a9112a38f12a42de91c6a5472b3c0de8ab4a5432bcc1f68b1ca53f2d0459a906716454a762ae8cf4a5370d1c1a58ab080131fe40044c8fa432323a621caef18862d22946c5390a8e1f1a93fc33d0082036c4f45263958a2ccc5a88af7085e2c826add21b1ab6499a924cb75158a2bdc91fc2d50979484691f8ac29dcb3b944374f879f0e1f628fed27515d1460658b8727163145ae3ed8a1c9dbb12a4774449b978e364a004c7eb001112660b980ea8013002424c85d70bf2126c3f884750d9a3b7437d91cd1dda019c287866d0cee492431587f50fc238b419c817106e23d4422891830f8e1da491b918113a2206482c896f12f22fdc4748fc307ea289276ec0090932175c2fc87f10dfe42948584499893217e63f585f8991f47f45a145f9991e184c2fc48f78ee61b222fccc8f0926002437a87f122d63b743fa85d71ea248442fc88f7249318fc9245211a09e175c2c880b10df21bd476292010a6a18ac6ef8827234d14d629a85fa9bbf2cb45a58ad90b8a377a900cb51158a2ccc56f8af703d2010419e80db0b8a34d28c4c7f1216117e676085f921e145ae647849300121a9476e837121e60c2a47bc55b010a14e447b4edd80121fc49004c8f80121a943f882211dba323c90a806700d21fd48b59159240248448c491b38df21bd482791ad24462dcc5618b6d169e2d048d98af4a4471be437a8827160e2cb455f8b3d16962b6490bcfc5074e3b6a866c66d0c564332908c6f90dea0dac19790f908a946262ea863f231145ae2879215191e1be437a86a50d9a42c41b8830f22d633b47e685bb02d646142fd862b242d462690885b2a2d70dc45d850cda34e43344139192a19b45ac8d18827165a2d2c2de916c952b1cc454a4f4b837a3d2c4d94db198be350a004c0090c26323a42bc5b1093e1b121c5c1e91b6101e68ec927f159100263f587f100f21b343fa800924c61bdc1c590cd0a7a462442b8b0916d62cbc5608af3169a12a49464857a312209494c8856a3d7036c718518996f22dbc5628b3315ee2d44340834b0b8612a48f550cd871601e493186f700121fd43f886a50d9a485424a8067231218fc2fd9185209233bc2dc85bb093e488c8668b0916d62b04579928d8ef21a041fa82dd06922602866d0cd0fb226d45e3927d904a483a911cb7916de2b145998af7219a1a048f5d27d0fb1462636687f500f2498c37b87f1071629948c48b0916d62b0459f8af3169a0b746c986810aba3a628c4c4950a1e45dc89dc62b184529965868b6f158a2bdc13682dd03d21a04946889e871701e493186f700121fd4110838b0a7a18fc24a8067242a46242fd90490b720cdc25a808703f50e2e3f8807924c61fd453284930dee1a9423a86cd244644ec5978b791ea60e2a89dd1eb104a2d3c5618b3115ba2db43bc86810b860d5c254913aa5333d4c2e38b24a52f2bec1f48b0e94cb01e493184950a1e48543f886f700121fd4352822114ca4964611862b22ee2c245b58b2f167e2d3456d82d70d024a562ae85bd219d49665868b7916de2b14599921904da2b7c16b8357134226bc6aa4a65a4b246142fd864121560d8c94982c50f8e40f4532926d06694a4e5308be5066949662ec9258a36b16cc746c543096914f631f85d111ee366c29e85b09d17427c3384123815a00ea004c7f50fe201e43528221010a020c6cd817324c61bdc25a86511d1a124c00481fd236a19140c5816b02461f04879837908b523367458b0c801302146cd84930dee05cc352822108ea1b3419b833103be0ce485580090c8a062c33885bb119a0e2c3ec89b5124a2f1c446901ea51b2f1c4304e8d810a366c24a850f02d505ce0bd8172992326d44928e6682e705cc2fd426d9d1a2d0a0b5c645251a17ea091c5fb1922048c0b5806b00fa116413681aca523198c22c528f82a601aa946c16b0ce54a2e01d803d00394a2656f835316414a1e1b2830a85830da400781f7058244ba942cb2d15e245a46de5283a5022d342e08b3ea50317342e38b3484770e4c1c7828d047549fe1d68af89b9f1e2441141438286373a93ec9b524f72f1c6bb5279895235da93bcaff15d22c4c1f18c82a4eb33d4572527385ba365a506c14d141949c688781c0a4df0b74579526d815200ea03cc7eb00f149ae0f981aca4d32bc456c834105f5499e5a78b4119662b72932c64322c501e603c92638fe2458a930c1d10615497e31f85b0a4bb209c578525b84360d94197821703ea00f4054921ea4b30c3c18891a5089a19da03cc7f500f1495e57c83ed15c149561d38392a4a716d40548a34a49f2d3c67a8b30a09f367c827524787ea2b9a03cc7eb00f12e462e387d880f31fc403c863f0c821914315822108ea1b3424b850f248e1c0471691e721560b343e38769246e20948ba8b2f169a2e444b7523796622d3c92080e11adf35bc40c51e7a3ce3a443b49236a48f1904322870104362f940fb8cb52155490658583f515e9416692583f5249d01e624d91b50fe2088423a86cd1dda125c24c92410bf6019c28790492492491c2dd8c2700f20b3471687c70ed249444128b6316d62cbc82c8b4ca4a3) (ReplayFast.packedGroup 6 0x1ac51e851b039e4b32958d1bd06c62b0c91986cd256218fc3398bb11afe0634351800b00d6146c07292cd89ca26722fcd2630bf126568de83630c7e35fc339800b031a0394035899509ca04fa965c5cd0b9e2c8a964c88d16d14b1e1b185590f82155c879911708a94b1688b83309f5301a47d452c38b7646f4338866d031a156403552c195f6172457e50efa1de469494352bf8ef22c1295ec0c70b294aee41e891694d3075453486aea5731a0c36052b7894e1b1227ec435127613f25e1cbc317f54ad60b292b49f3f0e9c16b838c97331a147cf428783ce0a1a103c5c309521a0466d8f9b129a254446881e318be268449289b701320b943ec82070996133423b8b990aa14ad60ad810889fb132c26684fd0aa14abe5a885c31b122f1c4da92aea5672dbc3408b33158a2de45358aa708561e7c57b834b03d2173c02087d9136a26b46388bc7172a083c10891491aee465470782610a5e0fcc46a52b196622db43bc8b4f1b122f1c4da8b770b864abe1b087d8a4fb2b0c585927d15ea49044c2834b03d223d470752ad8c722062955cb0915822dac57982dd1b2607a41fa898511ea0d2419052a589e601aa45fc3e1117d48ce35080088bf348cc5bb8b6d15862cc456e83570bf24a862e787d88bf31de459889b5178e1b146c4849f169e18fc2dc85b101a216ec2e885f8a46720949198b6b15822cbc56d8b090b1a1de416b83a70b2a17440588b4d06aa36245fc82faa4c717f4309926316f22c345bd929f96662b7c5a183a70b9229c2931d2331446299c5518b7716162db45618b3115ba2d0416b87790d020d5c2e48d55135e26d44d68c5f122e2f1c62b8e9b0ac21b148a48eef1082129c75d8b89103205942fc5233904a2dac5608b2f15b62c2459f8779074e0b5c919888712fa04946c4849f169a18fc2d885b90b76034402080c1246f0d54083523399d63b6a918d2a116f148be59884a9169d48b63408d76a45712e423952298f1e1f1a911c1e91b260b545e48fdc9b17127c6c5520396da362c5b951f3894e2e3a757c00f1d5d479e2ae8cdaa37b18549164a1d880e28728d6c5bb0c2616326acc5bd1ab143fe0eb8e0291ab21ac46a82ba9ab713944ca4a998ef2347a43cc1b305b2078c43c45f9904a2d045618b3106ae01048a580c121fd12364148b6c8443209456e41258d8a2daa004c12500121454110849c88e32c741d68ada8443002430b87f1237a1be40048515024a11c43fc85f908da006400b86a5091a088423a90730fea186485891e71ab643cc54c4d5b8df2413c8d692231ab5479e1b58c37065e199c80081faa37b002430b91bca3c7297446651bd8fe2458c3f887f5024a1fe42fc80190d4a123400485150bfa088423a86cd0dee46f4855861900d6478c879923324622d045988ac3169e2b742e4922ea3c70b2c22c827f0cd209541528f38a37b11b428a85fd08ea16c42dd90ab0c32199c8de806b073209d4879845b245229c419c8b4116162b0c9158adca37b18643338f3f9e7e01aa8ddcab716922ba48d9c1e9232946be13692629ab72d046ad85c1169d460e3348458a2f32ad40f48ae6a19b20a458c4b838cf203824e6c78f104517de34086c689330b2c86f827e891b17dc00444718dea1272126cac516de2c8457b8b0d16fe2f241c541739b1212a4238416b95f62acc572838b161d050e3c89090824b184c004c2210012005c23781730fd609340b587f10ff217ec09f86730a1e156c04281252162050c3ed867082d711bc3fc85fb0dea12344e691af02d512362378017027e175c338424d8fe21fe412680090fea05cc110848d22f218ac31f849908ea1bfc858907523791ad67168b82893318fc2469179010e18ac2378019002e1b3435286f9091e323c2ad90b1093246cc8b590cc89330dac24c800a891b45e4043848d0ab6020c2eb86b50ced45e632086450025419e8f98b189dd72cac55e8b4915ae2cec2ae85c100bd33fe11f806a943b0b1422c424d8fd60024322864100261fd411081730fe218fc37d86f50c56006400b86cd0ff23bac8d7849d00d2076c12687db0cc228e450e833122b229949528cfe849b12740338475228a063c71682c519da30dc3e38a65209e1da412692369dd71fc437a8e2d0df6005c23a86cd0bae164435a86770f823bac83391cf1942460a833d02310522c5c58c8b1320ce2c3a811cb6d16622d3c92187791ade362280fc829162e2c6457c8ab115961c9c8ec90228d6b005c2c881470d6a063a775ca0d0d6933fe716857516da2cc45a092ab169d15d64148b1716222c4c8308b0e8ae717042e58b24849b38b4126865122f225bc4bb88a918ea33fc2ae85730aea389c5924cffa53e2cea328cb290b962ce2126ce2d049a45e44b7897717ee22a417b901f253e157455b8d9315d109365948b3923762d1a0b9d203001211bc67f87eb0fe21fd43fc85fb002e04fc236822108ea42ac339867123ce152c3e085bb049a116c0b98651255a0ce485586cd1c5a1c0477591e306d245d4957881324a14ab6237846d02e6194400b813f0ce212442ec526586ca0c32229c2cd06d2114a8f3c4590f8219ca67fc7eb0ff2002431592650fe21fd431f92ad0c8a1904009822108ea42ac366870120ea4abc5bc8b7b16662d4452691e70952170c4bb854b19fd4abe71691ef104a2db43bc9236a55b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bcc1608a391fc13d4e5318a1f06fe0edc11c8adb119e212c2b482db113d35b616b88a890bf01ec1cc831716ee42ac1038b630cf22a7c50f86cd0bb62cbc3fa8b6b0e4e1de46b6818b0ff22c2442f8b3f0c2614f45a691ef1b1211d44be8595131246147a94d6d862e1fd45b58779040e2d8c5bb8727215601ec59783990cf22a7c50f86cd0bb635b4584885f167e184c29e8673169a47bc2ac8d8908ea43cc4be859513123b147a9c71109a217ea42fc7790e4e19e4242905322ea129c251896f177e2f6c4e387110e262014119860b0c12217a6b6c3b921be46f46f84bb58aba19e44b988b912fe22ac5228c251a4a2234172847f1c8d02b649f8f8080f742ac10383170d9a02b4315863f0c8219145a68eaf0e022cbc25480451ea601ec5b5877902e6034406d8fe115e501ee32286411d5e0b1431f8b4d0c562ed46028adb08ba11641b483e115e601ec4914c05858a1e3483b40ad815a184c18b8b772156081c5b186cd0e022cbc3fa8b6b0ef21fe429e8b4d23de362423a897d0b2a26245ee84d10bf646149558ec4815b1b343fa80ad0c5618fc8bb40ad862e1fd45b58779040e2d8c5bb8727167e42ac3668701165e0b342429053008a45d48f7849f0b9625bc4bb8bf717b631d44468bdd03be13448f485fb0b7202b460280e9027e35b28f4c5fd237a160c96880c115b5429e05481cb0015428647a83269c370b7470d4db791da0c825dac2cd09ce4b1c43692ab11020634968806a862f1fac41282070d9a42ac3808b310b9e42845da862b0c7e19043228b4f207e12a46db8b6d239636240b98ef3178e03444d689d31fc21f6440c831715e936de3228641207e18fc5a7862b1662173c16686cd09ce1e34879907715ba12a48a590a7135a116c8a18b9507c236da5dad0a1215620945da820716ca2cc42e787010d9a1fd45b691cb0ff2494456e91e90a7b184c2e885b30ce205b429e5251966219e430986cd21e61564339866d0316110c2e88b4f24a236244be8ce71ae64af4961c0eb043547a65a791e91b11429e19c83690fb22bd44d684c71c15428641290ab040e2ed45b287011662173c33c86130d9a1fd48e587f921422b748a589af136a339c5e38d7301c2356c5a750a1a3962db41668b310cf2184c366836f10da4aac22a818d0a7a2d3c9288d89250e10344be81af03a240fc6738bf300d6155c6b9871d09c6146a29ec6130ba214f42c64c0f981e36525dac7eb176a18ac366863f22ee42ac5da8641104a191481f82c5168218fc5a7855d0b7e081c5b286790c56139c3c6907725aa2c2c3808b310952365c16b90a721e621b27e4c7591a770f3c4074bb58fd63f24103882521562d945a086790ff22c2c85087f516da472c96b8b3125862ed469d806722b2156461186730316110c02292d90e3a143482985fb093e41242dc52d986de156459882cd0d9a002428d87c709c6139481e8225035e071c5fa899d177e27844da8af5069a1f6269dcaa314ce288c36690f31a752ed69618b3116da2c2c5a0820716ca2a8c5338a230d9a2ed40c6806b1bda34ee56e8d3b22962f443cc4ded859a0dbc22a92d90a1a17ec6f6813ea5b31564004851b0f8e446c271879c976b0b345858aa314ce288c22e886d06720da456e87d9209e34ec06089af07462ed2850c8250ff22c2c1038b6516822a8c5338a2321561b3412b80690fea2db496b8b310b9e42848798d3b15b942865988b6d0596095c5858b411546299c51180451a762b7495592d125b2077c38e888d0006428269dc67905ae03048a583590d2626bc6738ceb1a7239b40168d3aa5b30b2c03492b103a24b44151842904fe07d412a52d7840e1c0296ad0df080e11627e4c617040e1c042fe88250d9a42ac5b28b31168218548de82cd0b9e12143fa8b6d1f9243cc96a4fc9966201144818add06de0744968831303be02c47e4888ca5ab240c56e4e5f99ce33ac72f8916a5a700540664903a296030448189aea5a30dbc0e88224a5170da454689e125154b3e57f82d715a11cfe34d85050e7d4b36049808d151612a4266509d8a5e149484e42f185e215fa963c4e725614ace1f092b1859a0dbc879845489cf156427352af877e4982955c18b10d9428659890a1168149f63c184af0d813ac60078eb0a4c706d4109525984ea0b3a8d6c78d058a101c83b845889cf1d1c00484e6a277079c3c280969f531c7434c44e78e8e139c30a851a9e6b00dc01a86c69ae71b3423a8d73001129c624387390d2d26561de880e92370b5448b4489923612224b6c1bd207117e655d880d15d9081e3f591630fea17e45b787eb16f6176c6d992330d9a1bdc8558a7125660d8c9638fa9237a081c95e8e0d0ec201ac51e851b039e13944b6420796662b143cf8b7914d6289c5a1899516a24abc1368c230ef61904103911701a232624cacb430b922b144ca8c5b06c226dc6aa4a718fd617e437b8ac516f62de42ed8db30ff21fd491986cd15be498c1d382d706ae29c492c91ad0b2a1f640588f3494e32ccc2e78a711ab717442c64995968617241b18ac50c7e35fc33983610082002c0c080d1021117e63f587f90fea48cc366916321561bdc2fc927d25564b1c1b18fa9237a265470692bd0ec201ac51e851b039e356a4cad1bd132a44ec8bb527d8dee48cc366882524fa0d8c9638fa9237a4ac470692bd0ec2) (ReplayFast.packedGroup 6 0x389625a8179176b005c0744893803a224c29ac6130bae1644676858d1d8a14d2449c7f10b32007437d86f50d9a389480b8765176a2dec5b68b4116622d9456191cb1b12224c8134bb5803a30dc2dd851d07c21bd471686fb0d9a4be48b58ab31406291c5418b2b16662c8c57d8b290e4e15745da92e91316274417282e317ba1c4c40c82350c7221bc7c9884508c636628b5cc370b760dac37a8e2d0df61b3425492fd0aba03844be898311a2169c068800b066600540d3916b25ea2c0c70c8ad4a5eb38b497a52fd967647bc97e80031b113896716901706d638945858b7b16da2d0459891cb1b1215742de84a912fa416470c80d1195e2b72712c36b1c5a38945598b2b16662c8c57d8b290aba4ba416b8331065e2b3481d808b1ebb0f247ae52e98e4e0dac45489a112de25f481c88c1111a06bc56681df23f138961b58e2d09524ba4070897d1306339c46892fd0aba16f471285a6a5fb0dac59d8b39207206bc5d892a2a5d312a471691ef0aba16f471290599f36077c19750179c5a167c53292e9202e4904070897d178e339c82c92470aba121497e889ea48f491c57e4139827215fa3b2ce2d0eca2c945a78b49166a2d1c97d8727090a1a5c4b78bf72376103420789a68ecb0f84716859f081a103c88b90ad207e004400780131d6e26944ae895712d20b5c2ae84850e4e3dca2cfc5991c5a2994974901701c2167c4be8b0b16821d9457a501795662cac5918afb15ca157480b8d928b3f03844be8985178e23d44e988190b3e157482e891725fb2bb416e8b028b3f2bf4573917905ba0ca42cf889ea5d347bc97b92bf0ef215742548abd25d22bba97dcb510ef22d2297cc01d236e3d4437a8e2d0df61b348f78e2b25ea4bde595877916654bd62ae85bd090a417482d8ac525e724848134e2b9c562d9a8f7cb3b0ef22d0a628cb0b16622b0c58f91ef15e900763f8801c979b09cc13c845881730b7433c855d113e1f4c7b98bc7090e11fc36086c3080212bc0f78bcd01722e224efc5bf13be314209cc13905814bc6583883116154bbe5b4883116d94bb62549044a5d70cf456d52e985ba3a646bb52e785ba2a72972c0db06920c92971c2d720894b8662f8f80a5bf23ec1c752dd882610547574e6f9cde2d3296dc1d70d5d4b665838afb160a3ef457f52d783aa487a8f6c08523d94b1e33c8ad4a5870a8c21052bd8a8a1504239808094d30dbc5344a518d022942955d04f13413ed600780111f6a255a3b2c2dd0ec94a7e8c9917715e1496e16e88a8a4a31e442098822a3df12a48f4c38b179235da8edcafd22f2383c57351bd99062adc1a58ae8a36345e4954503185ba0e9c81851a987162bca8bbc2dd122d44d61ab89c2a2572d042df8b4ea0eb4b345414ef38022004c4ab49ab8e5626aa771cded16510c76363831d115137b659c929d168d374657f8afb231633d26e4cb3517062c8a691c085010e1e3c2108822984f2aec58b838b15d925960c6867290c30e641de82fb05ae2c3200ec7eb0039217e1cc880e8c1f1f444e5458f86b22b22150c2a1035607fa29ec27904ea089200ec01d22c507ce0f9912a8583015c4b2860e840f0d04691419f828e0524186413f9b922cf203dcb4b104e2d3a00ec7eb00f64b5c5998b7b027e18ac1038b6716f21b3431f8b510b8641845a1801d161a42ac0cf87d90c821914748834d15ee092e2069074833f184c32086451d220b0c599863f16a212a42e1862b0cf21b344d789ad19ce131c7798d730b521da40cf853c803b4b5c03d813f0c82191474882c316662de431f8b510b8618ac1038b670cf21b348558407003a1f6419c8455076e0d6456f401d880e2ccc5a884a9144e2a9c4da89ad178e131c77988611dc616a43b481df01a20ab400e824b15ee2dbc3bd8bcc833f2d442c68045233e036c38e8af706ca0b0209fc7eb027e01ec3fc8b0d16f6217c1038b6716f21c04599819f0a7b2b7c16b83a70c2619e45358a27154e1b341ac85cf0fb226bc6738ceb122e35cc6a390c91ec234645fd82fb1a1a06dc0588b9f0b1e159c2e88b50833f0b34599861316f62d9c366836f008a173c0cf90f30fea156452c853d0ce6062c22182c10fb20d3457b92c3002e496a160c679135e26d46738bc70d323744430419f9666173c1b782cd0c261b34955886d08aa06340cf8bbf136a1f641a68af7081a49841868e9100d6461427185fa833f2d9c33c86cd0fea0c2c52c819e827f01ec3fc8b7b16f204fc94f8b0c827f01ec5a1820716ce217c1608701166612145bc85c90d9a0dbc89a8bbf136a1f646f690f309ce15643398c230316110c61389e1027e32d482184e314c137b642f807b16f221b40c6834d15ee1fd46f6917580d607448c7513596862d9c59984850d9a1fd48d850779ea63432160c07b1686081c5b38b790bfa0b0456f8b330b9212144814f539cb244d45cf42c180f62d0c42f820716ce19e45bc86cd0c3218548de90f325ae4aac1b7886d03a22ccc33383132596121405880cd0fea309c8d480150582476c136485f8fd642aa18bc3f9103101ee3f5807a824b0b5433c81bd067a364c72f897c80f7081c18b8b630cf21b348558b7700f6217c315863f0c8219145a68eaf05021c0459784a90fea2dac8f781250e4e1de423c897d178e339c4c489d320721c4c40c81af04b606547a98b0907ea)) (q (ReplayFast.packedGroup 6 0x245c46f897d1db6421455952f598222c8c59a92f516854aa63f285d5008a4cd47c7d3370cf2304497f92a9164632245728ab30aba0b74788c3f501b60d247c74de3859a08b411781a71e22077422e827b1bc54cde59c8c8d15da2ca45b38abb0aba0fd47c1c4a91f054cd6166822d045e069c0ff82a9054e1f24335845aa5ff09b45998b5115ee12a497f5333962220a43f88b42a6631ccc3ef532f9d324212996c2d723b24cb45898f07161d4cb633c82d701820bec46f88a9105209b2995c1af17e94c8e16e8f8d0715456e59c8bdd1675025616e891711da0252842c55d0cf2227c5df84850da62e0c8ad86970ed242120a0c0ab02820332986c6d5207148ce3e88bc50619485e33c84851e45343e1d38d0ea3ef1b8455d51c3924a133a860cacf15aa2b448288acca0bf2b5438f8ad68e671fac3994f239e4615ea4c0d23323891cce3f89217003a470c37c8733024a1b344c08b0b16e62b0c5bd8add05ae42c483985d5186e1fd424f85b315ea49041aa8b6d01a243024c0c733242e00748e186f9024a1b34991904f20e617543fa849f1d8216cc3f08f65067217ec2fe905f1302209c5868ac515ee47dc5b783a7261a2dfa4c0cb0716ea2afc5788b6924260fd43408980a647485c00e81252645485e00e91c32466471439981250d9a485c5858b7316822cc45a78add05ae12a42ae904526531fd45b65217824a1ccc90b91c2a64f1a049875217803a1be482f9327104e2c345a18b511666485c5625327960e2d2c59e8abf242e2cb2987ce9901c1470e00e930f0fe2470a989c0db1a4d4c364be8c9d10094c2e9868b60a387007409291c320e61fd424f91ab26264c2c9938827262e2d0c8298b32a64f2dd459e8b2d2426414a8e1c1250d9a176c3fa91c2a647175498d531396ca2d04598931520a5470e98991ab2386484c9919325904e2d82991c07b104e04fc596916920a54c864df8804a63f2d2c59e8b6120a22cb28e1d1c316cd4c765118aa316e62d945988b4f262a04e298dcc3721614c6615381fea62b2dcc3b98b7aa627288c5518b7316ca2d045988b7b169e1dcc09c4733a6261ccc9199314a62f484c3b58b6ea62b471400e5313803a1ccc987c125261d4c460fd8f6ca61f1fd43af8009238b184c2eb858c8e671fc43994f95895215747c1c1e921411cd600891c48e671cd43994a659f2a1b02399c7f5003a1ccc37c812514ca2d045a78b31243615742de84a9130623442d380d11f0636f457a4f8386ce4c3a532c7f5003a1ccc37c81250d9a4c445329213104e2c1c5b486811f054c461b3931316ea09b45a8921916662dbc2549311206d4c4e413921306ce2d2c5b48b3d23262cb48b485bd1b124c464c188d10b4e0344987cd7f00151cce3f88732a3cb49b44de5065890a2cca399c7330e6b049400e8fcd21611cce8328b41169e1fc45b2812516e62a8c51186cd0bb62dec3b98b310273157424285bd170647944be87350e6604e2832c1250fe24c2c3fa81250d9a470c413813f165a121483251c396862ccc24291c2a61b20d458b530b96c24c264138b66a53f2c1c5a59193165a45a45788dbd253e25327c1cabf15e24a7c7c14ef3801e3bca983c2dd15c934c60d78d30824b1fd4092530586aa3e1290bc2d7242d473e33c91cf25eb12a482e85c5140e2a1c5258ab5159e0d544e188e511be2f1c7d2881317054aa697a86790952417455a8ae722f20b746bb834917924aa2850cdbd01b60d248508954a6072adc5898ad1069e0b5c687530190522c4297fc2dd1f814bf646888aca5eb2adc59a8ae9090a172c35a527f956a2b9c8bc8acf254649fa8e7cab7166a2b4416b83a706aa343a80fc4850d6903ee242830d061602c40d780faa02f2ec40d790388d6b01041fa83491f95049600e81250c26175c336858d0f760022092c01d0dea04943f88e2d0df61b342ed86b5202e175465091cf0fc20ce48b5901f16162cc45b28ac3163e2b7416b839b1a1d405e716916b202e2d3c5bd8b6d14462a8c5988b650aba16f425491cb090a366436087290e5625f409ccc5f0272350a80bd01723aa45ac97a917f962620a45a8516b96822c443b2c82916851ad600e86f50fe238b437d86cd0a6a41cc24f86b50eca2c2c5988ac3163e47a457a47658eca405e599889390522c3a3b2d1d51c5a1d944494cef90522c5a3b2c4850ec9224e5828abd15de47a458c47658e4e29246cc896f0ef22fdc52046b596222bf45918ae723d22ad229ad01722d50496449801d0a6a1fc437a86cd0d6a04941b58c37065e17546448c8d03be2d3c5a48b3525f612143b28096824b224c00e86f50a6a1fc437d86cd22d617547e6907319de1f84827849f01a20ce497f917f16f62db45a08ac315ea049456e517fa09e4bfc97c92fd22fe2acc5958b3315ca049456652ff9c5a2d9c5768b03157638ac1fa8980a2ff12148bf52fd92de25e45fb8b9511d23f0c5208e3114494be657e8b3b15ce2ce455a8acf0e4e40c28b5cb25169e2d2459a8b4725f612148dd87658006292235ac893003a1bd429a87f11c5a1bec3cf86cd22d630dc2dd85d5191232345a88aff156e2d3c5a48a0b149e2cd497d8765090a1c9c28e8a491b321ad44b789770946262c5fb82f717ba3bbc7338f5309eb13d4974c9350aa145ae00e85350fe21bec37a86cd236e1d942ea907319de) (ReplayFast.packedGroup 6 0x378c99a87e506720dac6255079966a2d0c5a08827167a41e43458b43104e2cf4022934d25e941e659c8ea90fea41e29a6c6fb1bc70dd46f18c62a68f45ac9a3934b96a24d265898829169d4d1e2ae9347163e2dec1f48e19139e20643fa91caa68f157416b83a7115a22a446888df253a224c9a2ccd716414d0e37e8e90a683335c58b533f96da0e9c621533d801e004c99e495d801e004c008895ca67b00444d253398ed62cea981cb2507364c0a722c2af1c894cde2b384ad1b2d1cce24693370e65402653a86bd0b4d1cce3f5848d26722c2416b8b4d167e15745bb88a9115624fc46f898b0e661fd45b88b0916ee2a7c50f8b6b0ed64022399c48d167e2c2416b8b4d0aba22a446f893f074e4ce45b18733267a1d0c74ac0c11f123a5417f533d891a2cfc58482d7169a1574455898b1152237c49f9339153e287c5b587f116f21de4804c3a705ae03047c08edb05fe1ffc304860b0e26096c11b9008a673123458487330fd64ce299dc98d113d4ce616b93390fe227d299ccb3f169a36d459753378d021fd45b5533385ae4cc61cd8cd687cf0f9c8f85317818615f23d0c6d50f41240e2e48902a0c31b4c8304b838da62e0a5bfc6db16fd43d62af90f4a2bb1e7c98b4cad878232b27e5c32301be03748ae4e758da63f2a09cc6e502711e8673a87a0a4ff1b4c93f4c4586aa3112102c6d50409235604888d4a4470d3c9114fbb8aba3eea861c1e921853f3e3708fce9dab1b8476a4fb580263ed289dc6d5227512660348498a65f172c99b4d558b9235528a4c6812291452e2e7914a9a5b0b54696529d8b7a4a72968c2c725a121e63428878a65b1d6479c525585ae495292fc5d124bd450e1b491429d7f0d5c75f51e386fe478a19dc2e706754c761b18ba8a5331f5494c51679022459a8a3c649228d094e27b82529f7f162c7df441788de105a02cc27d00b14c4e3be81ef2329093612686db15894c2659a8b111a1e2b9a97fcb51161a2c841368af705ba3e34687448d8fd6123297cc2fb253f35b446f527b9ada237c66b51f581b62cd2246c733171612328eccbc90d9146265e48d92a30f2bd41c58ac292d708dc68a448d8e661234603896a9f5f2bf459a8b4315ce491c5918ab522f2036c2549083214223c43e6927a9efb073c7d74cb38a2a1aa24b5c48d0e66306c2468cb30bb6413c4b58b0b14462a8c5a08b4f15ba2bd42e0833f01b61fc45bd92411c623df447683a3074a317c7c092670a060b028bfcb43220f209c59e5079a0f22d0a4b5d04f0fe21fd44b58b3515fe2ba45688b5107ea0e9c060833f05f6237c5ca8df7190525ae3f8904f12d645fc53d8afd147e462c5648ae1160a26842e080c1067e036c44388ed129a041c4f5829114ea169c484886b03d212a4883517f8fe225ac83c855d209e45fc5638ad71342170406d894d0b4e12a4566517f8aba0e9c8bf8aef0d021f4c4748edb1bee2ab28bfc3a707ea3df6060833f1ef941e68278a07150e292c5678ae7248e2cec8f783a712460cfc47688ef19d623e44d089d11ec22fec7cf85671032065411a86370c722e324b5c96b16191d964768922891b32cc399876516822d3c2ae848d163e2d3c6c28b3115ea34cc2178ac2891b1d9456e8b4f16821fc43fa8b1f16160e6c2ae848c8ecb32cc3b287f10e66361469991f51f2b361469991af14ba41e45888b1315c62c3c7ca8ab0a0f336146998829235d34ce0ea83731f5d25ae5b7868125fd1d968c487f112d63f543fa917f0eca2be45888b0f15962c8458c8ab10aba1b8416b86810ef24c3a3b2d3390eca15748ec9079091b0b5c66b88df11521a042468b6e92d71ccc3f8917f209e1f7c19c87f512d62be45888b0f15c62b2c8ec931292d7413c6998afd161a2b244b58ae09a6747643b28d331f1f20a457b4d338aba343c4768ceb1342335c56b4cb39a6632cc5b28b4116161ccc2ed8b4f1f1e1fc459886d3263a36d416e8c1b15e93e3e6598b4116161ccc3f890b1169e2d945988db505ba0b5c57a8d8515b936d62de855d0cf24cba659ccb31a67175499d4cb3996634cc5b087f1261134ce6598db51f1e1ccc60d8cb31a6542164e18abe9b6b461c6da4f8f99664622699c679253e209c3f892fe9a1f0b741a28d3299671ccc998833925f232cc1b5837106ea2e2c8278d0f16062bb45a38ad51652036c1d38d269a1f413c9968c4b8cf2312c5928ad11a1e2ada625c679182215742e088a9122e25bc46f891f129a25f49998a711896289483a8eff184a42148a88ab31d9e2b32659c73317164cc497c8cb306ce0db47c78b03265b2bfc8c58ac9155e170499b8afa9f1f4cc4659836723b20db497c8f8f162e2d1c56a8abb0aba0b5c76d88df267e22a27c7d33119660d9c97c83390fe24cb483c8aca99674cc497c8f8f1606462c5708af915fe2bec2e08485095210bc6de8aaf129a0dcc62f8cb315913e3e99892f91f1e2c5c57683e305ba4cf299fc8291c5a1fbc5b3533d86722d1c2ae85c101b62ef447988d10b4e12a45944f8f9f1e4cee39987dc9f1f19e499892f90e663e3c58987f110524bfa7c7c5bb0cf20ce43f892ff14ba4ccc82783731f1d4cce2ae8679122e23b44be8bbd210a2b9297cd33306d60dc41ba87f525f14ce64148b0ca66f0d5402f5335874e0b5c2dd8c1125ea4cd45a891cf19114cd633c855d1152))) (q (q (ReplayFast.packedGroup 6 0x42629d5c1cf0d5d0a665b6867b16c904b614c812ca75312a457f53378d064cda6fac71d0e35370e0ef8c7a8eeb2f1c4da914a87d712a406d8dbd1ec6370c3e687d10ad21dd43638bbd07d62e3a163c2c71be94e9e16481d1045d4e960e686aaa7471b4436e8b28a4f32d24595927915794e8662484cea73f2dac5b1872716ed4e7633c939ba7261f44217539985ba4e4a9cbcb13161e2ac49c98ae2a72b4e4c25487cd1b794e4e25481e90692036c54e8d769c872f8c72181d900d212529c8caf9271f2c1c41a8b0aa20344044de501595fe2bf48c5901515c14e3633192d4a71709b47d75389963e0fb457a538796a22b7c4918af6a3272b6459e919316c22afc9978b2ca70b17046a1538396863e045a8538180264dfe008803ea15b2b5416a8aec9f5f2d0c5998adf158a4cbc5b340dd8fe203727cac5370ce9123686f845681bb037431f87f909191cce34087128aeb2b8c4178af089cf157480a40dd8faa3ebc3fc8733091a15d47ca862b0c8219141b88b9701ba2bfc57e8b0d15f642b458185bd0da619e427392bf206547de60891f716514df65a38b2915da49e455d4eeb9dd62d7a9bdcddb0ec1378e37d80451bc54dde5a78b4116ca2cc456e937715854de65888b13161e415c58b533d9d623bcc4d3895d267a3adc9bbc55d265d4dd613d81dca6df2bd44148ae29f574cf47488013001e00444d3895d1d6225a42ae84a90dc23eaa7d7c7d50ff21ccc24685750c8219147ca85351f5e03743f58b0d160e473e4138b0a9f5f1f543998f95091a18ac3f58045267e31bc7d787f5234e4dbc8e7936f0aba1704413916c857b0af496a5373828e11729b8cb2d105e2c3a9b7cb3316ea1b64647536d808a08ba924cb6f24922b7a554c2d515514dae6f08af6a6d32d3c5988ac3085e2bd29b3c1d706214d9699e90ad12ba3cbc7488eb1203e3bca9b1cadf20fa2b729b0ca1714b62a5c5d3535f9426295c5498ba6807f00fc01d85b8a6bb0cfc4e5535b858607dc11651879616461c58f535596ca19e49aa429f8f961f0c14f82cea6b31c9c56b535781ce2f929aac6d317e94d2e0ef81af04514d1e45781c2a67f1be41b99352a5ff300c4408caea5eb0db46e55227835e489a82fd05f15b14ae65768aef0e3e2bc2954c0c11a6900f601d803d06654a4e58b883516c9497617088449ac315746b0516b80ca075c50450718d5e00243555001895a4ae235dcb2b0dc22af2321c6f51d99167e01b8033006a3e6a06ec48d0c8a190429a86430c5603743f586bb00f637841fa82dd027e15742cf9000a0c316f4596500196ca4c5433c906c8b3f157416e882716c219e42cf4de1a4ba2bd235dc7eb027e2d441368b6715ee19e49aa459f922e253480a413f827e2d0a06ec48d0c8a190429a87eb0c860374838453586e230dc88b832f0cc2400494940dd891a19043f5864306e2191406e8b4f168e269c59286d309ce14d437d92a889cf0b143c68c0508ba43cc2738de081bb12343f586430c5615748b5859f253a16f44a689551172317c47a89d11976418416e83f5122e206433c86830d0a1aec3c187851526295c84180df01ba2e32830caf520c22bb22cfc7eb06e2123432186410c8a2b94598895d07ea4aa416286cd0df6167c60284e721e611728eac7490f8d45ae5b3921916662bdc33c933ea0e30dc499e82c520e230dc88b866108b541c65a092a90df63eba7cac48d0c862b7c7ca87eb15ba41f42ba868b159e2b44246862b1d521fd48278ad70d024bd27cac48d0c562b545678ad10fd62b748308acc8aeb15d47ca8af8a0470d0c7ee4f95891a190c3f59347161915d683885750fd6123432190230d0242c424686430dea1fd47ca8b6ca047123432190b1091a190c37a8d851f2a34cc6284575a0e21fac24686432696123432185750cf247522bad16b091a190c31592ff1b0a1b343fa93570aea408a9abcb7b16ce418459952ffa5fe4d5c58f8af505ba3eea9abc55d10522b8c9aac5c11a2145ae3f5848d0c8645aa838c48d0c862b7c83887eb15b94d4e0ea8f7d26a308bc115829b03fd4d364be8d76a67f0b7486751d5a3aa2d92994c39924654c9657690cd9a9e352c6874c5198a22d3a82cc1fb175f075481d47338e662ebc82c86810fea2c1283ccb0b161a20a457c50598c8618ac82c87eb0f9e0b9c33c868120f2433499f932526520e9c4139335165a4a744a68ceb1bee3b6c55f53258cf24c9299fd34d1d521fd499f534d808a0b9c5b28b4716520e9c94e894d19d63b6c9a68abaa64b4c945b250cd8d02433282cc7eb0c861a0486687f520b143363fa8b6ea0b343345b64baf8e66190c32086450c562ebc9a88afd215a462c57f82e715f612a42de90fb209e0dac2068331065e03440fb90590dc22aba9a8cb0d0fd64d3e57c934790522c2a5d7c7eb175d312e589882f16952ebe16b87330c8618ac173934720f22ebc5a7855d115a234494e8b30975f0b9c321862b268e41e416b8baf266a157445688d1253a312c596533596a2473e4138b4a9897209c5994baf85ce4d1c83c82d7175e1b3437a86fb18964bd45a34c4b874e0b5c1738c4b16a2473c5924c4b8aba41844548ab311be3b6a5d7c3a705ae312c97a8b51168e3aa43fa8ae925f60fd45d78aa8a5eb15742e088ad1b2e23442548ee31ce23aa406d8ae49897011416b82e70d16) (ReplayFast.packedGroup 6 0x44007849512ae269401e8f2f05aa36d47214933802600440078be301ba24ca5f1c0110026003c24a89571d621bb401e946317c626743f687e726c92f8e0088013001e26942af849512ae1214a3186010af62514492893f17ee004c008800f092a255c75886ed134a1214640803d1e5e518c0f480971cce1da42a59110892b32044d1803d1e5e1bd45f18eb71a663ac424a864312d21a049cd8e429f5711dc42293d2892b004c6408be31d6e1bd469984950a1e145c034829e97c70044009800f01ba2a4437a89a519020b9c5f185fd0c0226743a887ed101e36e424a86a897c70044009800f134a0374548855f007a3cbc37a946317c626743a8946705aa32147914be38022004c00789a501ba2a442af803d1e5e1bd464089a328c60eb47d5868117c625a40d786431a0611d47d84fab9902268c1d6803d1e5e0b543e988e919ad390e5c589a6990329840098011001e00e46408eb1007a3cbc7218eb706e23eac37a895d12ae4cf44d3946522014cf633c86cd03d212a463d898311a24e4c3e88dbc9f5729840098011001e00e46408e43180e3ada640c6fb1901390e173801100263eaca34933d1de61bd4721533d85ce1a2c99e546992ba0044009800f1f56269406e8a910abe3ac46d2932f12ad5176797904183d20cf416a80db272a352c53a4fab9d6200f479782d5002600440079465134e25742eb87dd0dea255c33c9392807b004c008800f1f560dac01e4fab97ca29846018eb70022004c00789a31f5651944d385d71faa1f7475886f512ae19e48208e9128d21fb4a2e546997ca29842138336a083004c008800f0fe21fcc0448a91127a159482054658ba628d27d5c0110026003c4d2946506da2f945308c031d6e03044d183511f56269c06e80110026003c4d28a910abe3ac45f28a6118063adca31895d18d236947794fab8022004c00789a528d251941b68be514c2300c75b85991d220044009800f134a0374548862f1f560304a318d61095225727d5c0dd15220044009800f134a518c300899d0fd23eaaa34cbe514c2300c75b89a306a2518c0098011001e1fc43f98089152224f42af84bb0736267466b88df1152519e34087e912d151960098011001e00f2a31c95d0b76004c008800f146a518a4fed03113f9518e2e289a6a8c30dc43f2545f8ace1a1c48b545d905240fa5f8c17b17e203aaa2dcadd10622b62a2cc1510c51515e28785150ce5515650a80c9205d514e05f857c90af2f1c42b54518fa2513e1ac82faa89b19b433a944b8296063a69fc61d205e34fc407544989b21dec3884f6b85aa2e544548207064215b42b58f6aa88f1bac3ec8bd120714abe1b792aea88b2a3c3f88aa6a88708d41c6439d873e0e72a20c1a724af26f4054910093e3203c3ac8a150eae03242ca89f10032125a8f1c62f1da109b613687f11b893f8e5718fe315e937166e293f71669233646691e324ad34f669e8af4a87f383c90e832694b329645bd543d903218bc9a4543b96a62d6c3938b5493db27b45a25439a01615fca1bcb31090a2d92a19cb53166e2ae45aa9433164d50d62ac829ea86719ec24286ed19f937169fb8dc4a8632c7c3008b10a3172bec57f8aaf23164282a17cf77021530d637d8c34a85b1924336542b97d20e1c04290b8a85307dc50054218b6a16c40bd9420a84f05ec85c4f578ba63d5aa12d26100d52fa62e98be8a847174c72887e10df20dcc1b68f57a83e508c5f4cf5717d1508e2e99421010a05ec1c390f0a84342e40748591002e189424b541f8b26032c05480171d1b2fa474685b4a8332d9c4298b4328322de437485c9283b0d643ec541b81ba2d72a0cd0651686250c06e8b5d0abe505e06085cb0afd50561d6839b16f6504e3f68b0ca8232bdca07c1e914e950366388cf0a817075c0355409835e0c02a03c4a3094e2e32a02c2d512de25e45ca838511d229d410780f305f9500e3448916a803395443753ff890a339c62f8e791a6334c42bf53fd8c9216c29fdc6530b612e865b88ba116d54fe6968806aa7ef157c2ae8b44921743cc485806aa7eb104c22d53f3a28e2ee28ffcb6704da2d0c83291ff19f94fc629d85470ce94fbe050813717394fb606480650bae42d42c853eb8abe2d729f4cb330b962d0a1f5c6d907d54f9e13d806aa7cb15c406e53e386a20eb49f0c6011ff54f7e0ac815706454f7658985bf162141965a1906516cd4f0e9e18b3ea7a32b8c58b82dd27a146e68dc8b3c84fb09dc13e8458a7b720c481f473580261cd29dccbe514c24ee26dbc9a11b6d1ae606d83250d72169a9ecc83316314f5e5548ac8a7ab176433853d38e5a1cbc43149698026003c0088968a37346e45a053d196262c645de867b1f194f3e46885a6a703003c9c053cd9a022c3a9e5c1e904214f265b68b730dae46529e3cb9f108a343444a8233074604641c9426f84de093a17ac03700660bd452753c5960a0f8c5775221a4422bb2377d3c116311b8e37786e315814f0e597848516c54f065878f91162d265e4cb8786a77f28249dec1d300d54eee5e48b7e873b0e745d253b99d6e31cc75853b788aa116c86f90f304fa05241ef53b595f235b45655303a6062b427decb35167a3ef459153b38da208a411781df06721b0c629cc531a094ec64768a749e1729cc7858a6ea75f2d944b18ac2a75b337c5b2509986b2)) (q (ReplayFast.packedGroup 6 0x128c24f857101ba2bac57b87dd0abe1a2c4a986fb0fd22ab4577877912ba1f843f48aef0fba1bec55687ed15ee0ce43668a7714760dc457188cd008216c42da862b0c9603a440c809d13a225cc4448bf51a7206143d6499d8d8a260c17b8ec892bb4cbc56349578c5e2a624a9cae515da121436986790ae20374575855f0fba1f8437f83730b962b1c3f480c1257233f24a0cabd06da2bba49eccd715522b8a495c41f00212436173839b05f2243499992a2921b4d0459c4905a6722cf239acb47162e4c9458146fd849a2dd22cec5170b1912561b3830c876b0d9c57b408995de3e44576403996521c7c595402f9baa2ce2015c6eb12d9006e17e82f9026e09a41da4013808213f2008c02f1d5e003c4d18039105a3a42007c01b0022004c00784950fd2267200dc013001e00442ce893d005e3abc00d8eb10dbe518c24a899d00563adc1ab87d9136a2f1c01c8e9117ca29844b48d930112267a2cec02f1d5e006c75886df28c6003c0098011092a26740158eb706ae1f644d68b9518ae26d45e389af00723a445f28a6107d6267c3f489690d021b1470c8c2f00723a443bc88190b3a18ac9c089a6892b00e44868e9087d70d2c0f48d868113101419b403d935a2e540f4834b136a2f1c36f86c30f9e345a01cc03d13461bf479780390fe22a445f2800f14c20044009802f1d5e006c758803d134612540448c97134e15941f546fd94c22f942088336892b0ce41a586fd133d02260088013001e26943f3903f0fe22a442af803d13462f940448eb718f23cbc01c83eb80363ac40178eaf0dbe518c3ec89af134234ca044c0110026003c4d287f1152218042af801b1d6200bc75786df19c500f6017803d1d5d00fe62f8e7c807b0044009800f1209006e0088013001e006c4ce803d0fce3a4200dc01b134600bc4198eae807b006c4d1802f105a3aba01cc0130022003c16e8fd68037004c008800f0036269c01e80130072006c4d3800f26fd00e600d89a712ba00bc75786dd007e1cd4166946300260044007803914c2022477986f7045a0ce43ec89af19d60fac4d285d11469022600d89a70c7e2a44408803f0e6a2574100802f1d5e518c0098011001e02242e88661134a12142af80611d6e4ee44368d671829022600d8495134d01868a580c100c100fe00d89a700260044007892b007b451c01f40279442203a00dc03d1d2225044a98eb7005e3abc5f28a61004e3cbc1a094630022003c009801b0dae1f644d780890fe22a442b28917005e3abc1a094630dae1f644d684c7172a159406d900892a700440078013003600bc757802b27b5250601e8e910fe22a442b28be514c2009c797802f1d5e518c0098011001e250437b895d12ae12a41a68dbd1aae34124a0c2cd007a3a443f88a910aca2f9453080271e5e00bc75780110026003c01c822d06de3adc06d895d1267336c6ab914a925700bc4158eae921b00bc4128eae807b25740178eaf007a2a442b2862f206a25a43f48825207d0fae0098011001e00e4530822d04520ce41b78369035e3adc79782d5139500f60178eaf0026004400788251ff100bea3180130022003c01e801b1902269c0178e91104e1dcc4ce87e912d21a044ae86d901c2260c468805d1f4d00be008800f002600f400d8be514c20fac75b802f133e24cc77443eb93fa00440078013007a006c67089410db63ac2017cc81134e00bc1f58eb1208225721f5cdf71da900be0098011001e022464089a70fe22a442b289570cf200bc4a9891711da25344be89fd1902269c008800f002600f400d9463125624343ef833906ea268c1f5895c805f004c008800f005d27f6721895c805f33ec0098011001e255c01e801b125600bc7da89fc9c8729845f28ed512663cbc36689411d6e32044d387f115221594008800f002612a43f3903f1c86175c6de89a5129a18049704ed593460044009800f007a3b5400d4fb191a216924a0c011001e004c01e801b12823ba64d18ed5906a33ea4a0cbe525fe3cbc64089a70fe22a442b28011001e004c01e801b28c6439c4d2895d01b625042548eb10b4e07a476a89510f4a3af24a0cc81134e2f9497f8f2f01b600440078013007a006ca31803919c24cfc36689570cf212a42428dbd1dd225344a88ce7178e25043d180e090d30b5c2b2811501aa02cc7b0886911cd3e2e16b90e4938327043644e4399da1f7475b8c81134e390c37c8c3712ba51747584e4380260044007895719da1f7464089a70fe22a442b28eb7007a2f94530895d0dfe12a41ba802710a23cbc6de89a5129a12147c54c818baa1252499c36b0dfb104419a44958026003c0088a34807b25740088013001e1254a32803d134d04ae9cd87cd085d00f64998e911902268c01e8f2f28c6004c008800f0dfa26743f58a910aca18bc866812a8dfb24cc7488c810df924ce24a89331de636d637a8c3092671fc4548800f0022004c24a9465134e12a42b2803d1e5e19e449989531b5a3adc5f1cdbd05aa4bf2499c00f0022004c24a9465134e00f464089a327363cba24ad4630026004400789a5092a255c06e8a910abe24cc5f1860119a21c9c699c7ef12d12f8e49980130022003c67d49338022004c00789a512660374548855f092a255c33c803d1e5e1bec7588c8113464d0c4ce87ed264624f2499c93317c636b475b4be38026) (ReplayFast.packedGroup 6 0x7ea845c35915550f3e1e7908aa8c7203c220928ca2830b148a042f3915225bc49f8bf505e615faa2ec685122e06743634d459eda3514601544b8c3a203aa12c39511fa17ca9edc3cd101d04e609c86fea79f036c1a48d4f1a9638c29dcc62f0fd62b4a830cb4b0d9a41848b6539b8df233829b9c3cd142a1ef49b9830ca36b441400b80a9236a494a9bfd16b26b94d963f491eea6bb288414f880f0ab231029a9c0c500f94ce63269338a0472ad4573917920454d0e3a18e34a683051c99ec45708ba0a7416853398c9e004247ec8d311f94c969e788aca623343c590412d8f861f142ab8417025a1c6a3c6c78b0f1a0042013c7eb16ba157c3f487ed16de2ccc5868df726221b3437a8b7509524b8c56f8371079a0c2c35181d7004d4c462cc9201980e306c56f8c1f0182480297fc16f02da0cda8ffc829162914ae19e852a88fb210423e8ba48a570b54460852b177547e65e4880ca04317f44b24fa7874e26a276ec2dd1f1a383a741c0592051305e1b48c58884f0214043842682731bec37c8c170fd216642eb80dd1b8a16ec09c8c8f96c22ca45af8aed095240dc06d9020827338b42eb80dd0d9a1fb42dd8e830fce38b43fe8c8f02722bdc7d38aea991f16645a18c8f234504e63fe8edd141e2a3c5ab915d02713b767168edd1f4f484c4d14edd961a2dd416e915d13493a0e2cc8dc5164e4b845724c178bae0dcc2dd83150fce3a0c81d8217182e4bfa741c5990df2175c3f3831501ba371437d86cd06e616ec3fe8caf06660f8410b830f01621fa47168edd2426323c40c89d1128622e44bf8ee31b923a0c97f4edd96ea2d9c5b7871f23fd323e3179213141e2a3c59b8b571dba2c9a60bc5991f4e03746e286fb0df21b343f683730ffa47e47b68c0303a20f8406881791442109c07587e9010e02a432b830d23e619cc2a58c17191e18bc9098a0f151e2cdc5ab8edd82722d4a647d0651db9305e2cc8c8f0b4a484c60b52ff8df616645728b3326e23e9e1b983cd263a0c2c10f821708aa3e9c60152e18fda2bec688862f0fce2cca32ac65500214b2e6688c8ca56f0b549ae4e718b8239c2793c5c11e4e39c2956cb2115ee2b141c58b0ca5330d9c005808302f24c4261fc55f0b96402c2bd8099017e02d461f410f8fea043c38d4e498d063922007c4150826003a8f9c4432219451e2e38b4aa2274a645a685c5165d440e85a9102a2031aac35481d7092601aa872c0c90c3e164281fc5cd1679402613d81da9ff34b2c59f85cb165d3fce5b98b57167a3316805860119893f5e20480109f6b0d3457b4fa781523fca7b5c34d15e101fe3b68b7080fb01f403f4f4d9142061a040c36f1c1a43cca12407f810201fc0084f2f8c0244fa781d0df08121162307cb43158a2b7c7d783550c1d3bce06085cb037a0cf416a89cb17fa3c5a774cb3f0c022d6276cc62f16b53b5675d92ad17113ade44184568917140c1c681a319ea122a234c8fb12b627141c7838d0bda20140d1846909f6097c7114c439b8a367c5768ae715c62b84414835101820e6c57a82fb0fd2237c7818c429d632adc5928b35265e2d1a0aec5c702b93abe57f82dd15d123aea168c970c92187c07388ea9d2303240354e7d8ba2325c324867102da42e26b3c9a1135d29863248822946b298456590ed0faa28d43f887e70fe62c5458f90bd15f22c3c2e784bb1622359c32485d11c87348c6eac5b1019712d41c380170195359e5878a350fe22c545308acb15c62c4c499c0db0aca24ca54cc5cf161d28d676c87eb162a1fa458c8b2115c6298456582d521da29fc4ff8b0f153228d458b4d5981b62ef46a0cd4b1fa534ce00886472899345e0cf818e99b3512c3364c2f8b6619d40b6801094c343b45718b0f0b9e33648898ed90fd61fb43f48b1515f22c6416e8c2f14c233f458b867b0dd21f644d789170abe15945888b130c3a51548178305860a203a67ec751009d30be3f48b190fda2be45908ae3185e2ac266ccb0f0b9e2c3c36e8ae30fe62be416e87f1162a43b43ec89af136a26b45e38b9519b22c4467e87cd0aca2c4c2e88649192e16c4068849f06460f846a0882299fb1fcc57c82dd0fde268458c4cd98fe22c542b88cd899f7034464b4cd995c61fcc57c82dd0fde2c644d78b111903157c4d04c2f8de62a425f2c309101d2a663ea8a9916321fa48554a9996422a644128b1e95331a0436e8b2115c629fc4ff87ed15f223344158b1b0ea22a44558804f1596452c4da89ad178e4adc7b54a919b262f241f54a61808a2c3c3f68af915c60b7487687e716421fac58a87e9163229fc4ff9113146a2c5c37b9352946b1b7434085cf1a0a26bc4da89ad122e392c5e38b950ada223436289eb23e527f6019803514ea28ea4d3c115047526962b2930e92bb06f430e8f050b1a02c423a8f4c92a725743f58aeb0fd236b45778aad12a62b9c2eb861d1e0a1f844cec30513e1254e572895d15da1b5457b87790cf212144d18ae90baa172c4a9899c9347157c3178d5892bb25744cfc6f50ea245ac35587df14420c0c407495d8fd62bac57b8af112ba1dcc3f483711f9a2bbc57287e110a22ba434086d90b762b9c317903292bb15d457b495395ee1f843ee857101ba2bac2af8ae5093e254c57686f512ba2b1c1b8857492bb1fb457087dd0df22ab43f083391c32221c66c495395ca)))) (q (q (q (ReplayFast.packedGroup 6 0x27cc51b8679090a1e7c4b182051b1e25bc4bb81e30bfe0bdc3f685211f9e2b247a98934975b15c442487eb09161bec10e9033175a3eba819cb5320472ae49978ad2975b1fb424588490df61b3410e8f070c5e16f42b88cf5129a33ac5d68ad516062c5c486c2d706a224325d6c5bd19ea25445e38925129a339c25484850cf240cc63d84cb17ea080ca384849a046157c5d6848b0fd62124a3e87e70df608743f685cb1885408e5d6848b0fd6212410e94790fce1bec3669023162252040d792a306e20f34185502395ce3d246a987d10f9a408c4788bc728fd5206424848b0df61fac5d6917915ce51f47a487e70f9a1b341a48041041e22ec5fb947fa6ca20325d6c7eb10923714a3f86b3175951fe3f58849091651f410e94790df63d243e887cd0d9a0d540de947f17ea2ff44e5547f89161bec3f588491e920d54a3f947d043a51e43f38d530fa21f343668a07150e292c59b8b110ad61fb457e890d07d2331c3f488e511be2cec8f78bbf178e30b44d587291dde388c8f8547f8fd621247e38dc4834b078c0d2547d964e51ee2af8b22a8f32d4c2af8b389e932ae42af8ab490933d247a88848a8db3c742a44f499092122ca3685d3194234fea0f8be901ca039c30e902f1a7e427c7a4546d909251b4a3bc5d7194151b62eb87d10fd6122c37d821d0fc20ce4a36856516a62ae44ae8ad2a8db1f445a38ab712ba2b42424c48b043a1b3437d87cd0fda21243f5941528da3d5c4cec5d30fc2087430e899d205d51d62d885b5284205ec85c8592a8db2c4c5748ab715fe0e2c4788bc7101a1f9c3f492fa90931fac24586fb043a2124a0a946d15a227c61b88ced079a0c342c389f0a8db08742e98ced1ead50563e887cd0aca2c9c55c939315d521263f387e90fd608741738f5727722124831cae90aca2baa424c7eb09161bec3669063282a2c9455b8b49037a0cf402081e91092364aa0ac565164e410455c53b996a215945ae539da48e2d0a981c78d0f8d4a7e7168916a4ef2acc67a8ab6a48b087456a8aed20c6474e3f38b66a0c7087424586cd0df62aec0f4833d0fda1fa45818b5f07ea383c5e4888ca06716f433c90cea03f1fa48314f8595be2d9c5868b211f162b12783cb4715fe2b445898f8b156d3bae5948acd15f62acc7c58b0e9d132ce457e8ab5159e3e2c5884e75958e2ab4573932f15c930266048aea89171f742eb848a8e6b2d1c39a856516a5122e3ee85d5091538760208e74988747dc5ae8b53164e2ae45808b37203e2baa604cb53164e2ae45698ef3166d2eb6569855f159d122e3ef83390fda1fac3f3821d1b8a49dc2458adf16a2038c5a190651f5e3e1463e94151641122e93b87eb1b8a1f742dd87df06721fa43f687e7043a122c63e8fd5209e2334a3691d318122cd457f8e7701820e6c4548bac9813371470e862f1812310a70ecb5515d63a24580448b843a1fac6e292771d621f7c19c87e91dd61f742dd87ed00be122c215836b209e38747448f0715d93a2674480db11da23cc48b88d10cf63f4c5a94eb19d622b42783cac7155a4cbc5734e8987ea2ef270ecb29164a2c9c71d867b0c5e3442245c21d0fda1f7c19c87dd0b761fac6e2927700be1fa4775848b16522b345918b0f0cf64a7a245c21d0fda1f7c19c87dd0b761fac6e2927700be38745098a5715aa2ce45a39245162e2d4c4cf82d701820e6c4868e891f0a21a446f8477185a131c24588a89c3b08743f687df06721f742dd87eb1b8a49dc02f8e1d15622aaca38839b1e0d38763ef833924ee08743f48eeb0cf61fb43ee85bb0fd6371402f946f20662b3c6b68e1ca06708743f687df06721f742dd87eb1b8a49dc02f946f0dda1fa4775867b265e4c0c9dc90632065017e5648afd16062abc02f8afaa4ef1fac6e287df06721fa43f687e7043a0d9c6d6895306e2233471691af23a6025457f8b03155e4e7457d409585ba025448b88ed24ed51ce5778b05279e2af2999c08501061e7294fd29f266551c655782d715553c1e55a8ab71e0e2aaaa37cacb265e2c429f5c8df1b2945ee55e8ab322f62ada057c0af00f94f4606e8dc4a3a74f4457c4e939d262b528afcad1156e40945894f43882a116277acafb19a22bf2071cb0d05ae2b7a01dc0e30075354e9f58b42997f0fd48e9499f9e862d4a10ec6f50fba32fc37a87510d5609cc35485d71442203c4cf87df043a112c0ec829f0032457a65fc7510dea1fa43e587c51aa6020c3c882ab05521fac35486ab197e11d40d787ed133e1f7c3ee83390b762e2c2eb86651b8a457c40780170732220c0758337209e51b417c88df11ce22a463a8ef5232151b656f8acb15a62b245688ac7220b18bc8664d538ea21bd46fd8d530f89429e154829b0f8942065668f91159d40662888067029642020cfc51904f61d243b08766818b0d7c558908b1b520ce4a368ac5104a20ac5618abf079a2ea418590a7059628849ed8a150ea21efc0cf8965018a022c33b90190665429e1e6830b1752210c22a8959142a4f6ca258a21214e4412a36c35f156236a4845833928d22afc418946b8fce2b0aa34c411065e51a499c88230f1e40f40fd818b034e116c8c78bb10f72186c3395469882231e41629251228207e422a86490cc619840a4865d247a2fc43b0900920754fd616293f4a8cf2af43938aba879f0f3c5105465802a) (ReplayFast.packedGroup 6 0x26849a651238aca4c9a88ac2d50cf20cf436a8e4e974f044c5d350dd8aca19ec868c2d5037a3a1a3afc75f0dfd42ce06e85d70ebe420637d87dc8ebf03743f5875f0fe242c42eb91c506ea00243f245f98bf22b1c1a88ae2a0672dbc56f8b7516ce1e4c56243d7829a09e418483d6a04717545a2501f955612f456b4ffd8f3e42c27e1c6f922653f065a08e1b16613e66042818b0c961442783cf8516662b7c7838b0c9f0b209c7abcb57165a2b645838f078b9612ea744d159089a51648914e459bfe33669f8853b19b12ece6ff816f0a2106160c286031766221a70ece1d06aa0d445584e1d95960d6c5554e1b95ba2b0c9978b649bff144480c818e9bdb12d429b8085289935163ee8ffd0fc134fe5888acb22522c5268ecad921022b524f8cd1d1775254e892867092832cf455a8b3b097a2b9a424c6f9171517e61a2833f1595122e0bc85b6843b136486e405f8bf2250461b85d700be1fb457e8953043a2ce424586fb25462b3c55a8b23150e281c4a0842b10921b343cf89f117471f9c5a149f186aa010416b86791c3222a445e897d12de237c109913b0d3638fc68c82bb09062e8a4a9c5f912820dac61b848b079a4dcc217880e928317e44a086b30fda17e44a0805f1092122c37d821d1d12174c69f49418fda21243f5848b0df61b3410e895312822be45818aaf16022bfc33c89f1190e35143f38f849a8b01042e284a913f628fc53d862f12ae3e847d28b050ed222ec48f874519e2391426649f18bf2017ca3b8afc9283254c02f88490fd6122c366821d12822ce459b8679166a1f9c9b290d11685250642487eb09161bec10e89f112822d4c55c8b151f162b4a4a0c7e712812f4e16b88ac9283087424586fb1092254c4f88f07095217e418a86cd1f0a18bc2eb87e90fc238b42e28fa112ae38ac83489411f162c624f8d4770bf126762548f9919e9254e2fc805f1092122c37d821d164651dc77547bd957218bc56245f98bf21f9c4a985f90f7a27c424587e70fd21fb437d86cd133a05ac5598b3323122caa4cec7e70fda122c10e87e910921fac37d899d17a527c610e89f098134e4c5a84bd39c5a2f4c6048b5127322c32604c1e91c5a0d2460484a915fe0fd476e4c099c5a35dc4be8983253e23446de8eae97a72ae455b8aaf158a12a42e2862f24e526762fc899d0f7b1fb402f884909161bec10e8b39156a2b9c57e91790cf20d2476e87e7273917e63f6904f248a017c424848b0df61b3433c87bd16462ad456792a322f20d542fc47bda48a19e482788490fd6122c37d86cd043a3d5c3de8ae515d62ba425485c5113e365c5e387e70c5e29023dec48b043a3d5c9228679209e212437d87bd15662adc2548fc08f7b08747ab92450cf2413c42481e90f7a2c9456680db067a3e3419247bd843a3d5c9228679209e1ef45d6d39315a11ef624592450cf2413c42486cd037a0cf40f485f980822f4a02fc8490fd6122c37d86cd043a15c43f387bd00be1fb43f4904f1c5a4a7c45688ed12fa31d47e18faf18122eb42ea87e10672351471585f89a8b15c473a83f517762acc5558c43890a505a5d6ce2d0ae23ac49be917b0b8218bca398d931ce9017e245805f06e20f349b9880f085e33b24b3d23b01991ef602f836b0916259c50a88090f7a37fa4b3c05f186e0dac21785d50fce1fac24586fb101e220c2ac8967228219cc51c840f28c6195a51cc331065e519451c4967889e110c0c587c706620cbc07582a928c910be33383ce869f1884441405f8fce017a04ac3e31db9017e24586fb00be2acc587835b0fd62c9c599821d165219e45418a03148e212436687ed15f64a5c77587e916564bdc04a8c891942386c57240958cf218bc2e0895720da206425784ad05ca0b8c4e88845117225fc692913b10dd017e2b8805f069e02543f587ed09161bec2b8821d0b96310c65085d51a89025602f80950d6610ba486c54b1ccd10be04a85990ae2017c1a784850fda0b9c424848b0df61b3410e88cd203e17544a987e90fc20ce421785cb119a24344f78a6f155e2af416e8edd242e22a45f581ed0c0617fc4b7872b24e22fd2486c5cb119a12140f480410d6a081457c8a7b147e27ec95f8b051f8606ec4b38d39222a260a217d3e9158a387458640958ae2017c1a787ed09161bec366821d175a3514486901f09161bec51887ed1092254c04a8aaf085e2bfa6a2c5711092122c37d86cd043a0d9c6508bb10b761fa471680fb07a6022c8598d44975b15c45a88ac5235e409c33c836712422ec4673932a921b2b8c5908b1315f20b7433c862f25290d3e3f6884909161bec10e8b67121a08743f5848b0d9a19441a7899f1bda25443f48bc722f924365818aed184e0b7447687e9253d0d3e2cc8c8d1941017e2b8884909161bec10e8bad15aa2aec58b8651069e1fb402f82d7121a237c454901f8fd238b25d6c8490fd6122c37d90230916212437d84850cf22eb455585cb018215fc49f88a90fda51c25d6c21d0916212437d8571175a3ebca37932f09161b34424835b206606ec0da89f3146e29cc33c85990fda2b241f487e9203e2b5c4b38d39222a260c4ea88ad22761b0440c82e50c6a501a88ac35b0b9601042428c7518b60bdc2bf81851f9e44524b3c35b0b9601044b7897718ae2fdc63a8c5b103244ec0c286330c6a259a819c5cb0082)) (q (ReplayFast.packedGroup 6 0x3bd4745526b81ba3bd45808315161a2bf45818ee515f249ac583919b0d9e2c2c3f48b050e3e49cc93a904f1c0e2bea93acb03160e1b3c57e855f0cf23f341b883cd15fe03ec970526b862a157c581867900be2c2c30092751592413c93588a90b76237c6318c87256d49d67e68aff0ee22bea935cac9209e0304454904b927e15f277ac0dd16022bf493592731dea1f9c5854ef595fa157c581904b0c023bd2939c5cb15f549ae57d8afd1606172c06e8b0115fa017c585860115f6157c66887270fde2c123b8c62f0cf21b4c41091c70c021dcc3b88b0a9d174914586455b8f9e1af419245398ab6021429c8e8a9cbf06dc72f8f6ea48b3b9457c523b90562c1a900c82b161946be20884150ba219d490590bb08860c328c4c41106d211528bfc6ab101e074c5104e5f8f9a1f4472f50a997162bfc02f8b0b062a1fc458087dd0bae2bec57e90a91b5a04ac55750a99592413c9f14ee588564d3c854882f0ee3017c583476f82c2059c90247158e2a1c5c3b8876f1dc945f60c58672a2e30b74422884110de4544a2140e58076039405751338ab614dc86ac6470b61374e24f8dd2857b186c85a865d0579416649f89bf0afa20145a04ff38cf226727e2d42f0af91ad636986b49f8719e49d94185817e06127d8c34928093e1601093ee80c3173403049578d02255a3afc75f00392a4600c8fc2824f0064899411b8dbe2a42063c681289101f6063807c81cb046c03e40cf81ca01f2055c0ab00f9027604e807c802f005c0934015802a033a783c015024d03a600a80e881d70054075441b8c92106c783833101ce40f44114f07883e220220dc0871afe416420d431f96e62b0c58f831f16613a2655c8601156927c6a188b14883702146bf833118f216e420d853700164b5c84f81d506161fc43f38953a34a5164339474f93422da23a6c1c9225d1d2e30f8fa3028e254a246c7ef22c50c4e3a1874b17561fd4189874f231227c43a692f50fde37148588375031a2edc2468e8922fd12365bd86a307c212349204e89a66a1804744882715b235345784e8995be2bdc5999383095224fc2638dbc976f2d5c5ad882716b927c6424874e90b31be4618474f8e861d2c3a68bab0fde052c8be90b0829721640a587ef06261fd43a78bab0e9a1d2c3a1871d2162306c61b818d06d616ec2ea933d0732437c4f8882715b22cf40608ff293e32b745618b4116622d3c58580c106aa3f145db485982961d2c3fa87ef06262eac3a7874d0e8621645a18ac516ba2b7c5bd90e106d6063499e835521be3c1a42cc74b0e86175c98d46a39b8a2d6c57a8b4122e22d3c47980db0b8218bc7d8414b82961a8c3f7874b0fea0c4c5d5874d0e861c74637917d10b22dec56e8af515864c5416a833d03d22eec47888ef178e27443648819093e43543159073169d216642c882715b22afc5788b3d16ae2cb41aa80c10b960b544f8900a90b329ac5138aa715be2d745628af71aa62d0c599860105aa0cf45dd88ed18be327448b88050d0a0ec461f42d18182172c805414ba3120f8435187ef06261fd43a587430fee4e741688059235e052a168c7430e961fd418987ef23121a8c7448b8b07c22eac0c687f7273a1d3c3a6885905a2116c19c8f852401216604380830ab62162744d1890d461fbc18987f50e9e2eac3a6874b0e861fdc1f0939d1d12063499e91af86723e145bd8f0716b93e167c292409d1351640a491af08b61f6c74486770a7219c28d7c2d1010e020c2ad86770ce6175432b51898d462eac3a6874322fb187c2eb8f19831a3c62351c74b0fde1a8a87ed38916f5423e58a855f16213e0e9b48b1e9d6f353c93a43138fde0c4a6dfc8351695330e5188ab106922b8a5f8c1cf03592e665898ab115c63e0c58746a38e8642c2189c74b0e8642c43a690f306e21d3c5d58743180e1be435193410625278622e8b9908ad277e4f08a8d00f90486090807c8ec73df49a9830c84ef072493540cd896a16e2054c0cd01522b62066c2d717e102a613b8cc315e22dc43e8931d079a0c2c05887eb0fd21f9c5ab8b7513be203c13d80cd0ec602a428b858d0b7617445a58b7d0c5e45b2066c3cd0eb61d740ea818d1d6e117420690fc81530c2c5b48dbf019a2d8438e81af002a02a48048c7316fa077c446800317e5277e1e6830b0bfa18745108b3d04e607440eb81cb08ba2afc5b086670cba1bac92b83610b66277c5a54cc385ba2fc63f68b0684ef2dc48b1827715e20b745f84277a2c62dc45b9882504ee2b6416b8bf18fe64bc213bc277065e0cc45b8908f21f20edc1e5845b160e062c8be8abf06c21b7c5f888230552330a5f8c0d116e218ac330865d0c922fc45a59283167a241c7994cc3a67200440fd88230a8a005466180cd1fde03aa8bec27705ba2bc419782d715b243e422d818b03be31e48218a8d2672208c3f7876916d245f40d781d516c22df481c8003232945f6187903b01524fcc07550f9a11e43cc1e4832f18f2113c14d90f926722a3410a882328ae1fbc3cd903d257a02a4187508f865e115414d830b042a43f213bc41108162bc416e8b068297146422b8455029609dc0354def8dd6423a5f6c2fd0afe2fb47504b99853a43f206fc7d9007b0d2c4da89ad007a2f1c5ca84c7218635dc06f87cd0f9e2e646908def10dd45e616a9216a25312a42b291258d02) (ReplayFast.packedGroup 6 0x4e4c2e284a90fa23e6a54ec7fd252e296451785d718c6519c21f8f511a7a2d7c5cd90ad153a478c8209118953b07a42eb8e51283e1b345f48d9301a22a7294bca2f0bae318ca3387fd1ea234f48738b9b223241045a3864920e6507ca158f1d249b186c6ce4ec7a39e1ff406e943b0c0251e47168a2f06d64464328924d14b238ac4d18b47191a3f346318b9b087e519c06084bb008215f407f894918b2223c763524d86d6473c517871d252e1fcc6e68c9b1736493407f52458ffa20cc4128b1714b244648e785cd28f228bc3fe871d0dba338c5cd92971a7a0d349228928a52f104463c836323160cbc81d94690ab2085410b87caa52b01047e25275928622ac16f8c3ea4e720a452c526b859642d2926c7fd087e478c1d382d70ffe3fea922d1cf18be2d7c3978a931426295c3fe943b28f2180461f922d85be500a90ed21d16be1cec9b0521d8e5e1c9c9af51e396921c9c5a351cf96761c9c59c511996561c9c5945117881a103c0084f5d810e1e3c86145558cc648f221fc55528ce0d6c8c091e31a7a1554a33835517360d849cf833923561c7421f921d239d2e6e9ac8ad4887f10342078011080a104421f8c368aab478c69e833923561c74561835506b60d8456e8b1f273e32847ae8411222e103c202843fa43a48b45cd843f231e2ec422085550b0e162488c851aa45b076c0458c0301d6174c06e87faa43b01a48c781cb00163d4492b4f5d95860d6c58f91ab06aa2b7419c8f5d23c634f45618361273e0d5456e835b163e0ce48e751e3a3c60d2456151e38692519a8e7cf511eda022c5d8518ba1e6115c22a818d059601aa861d339104542a616e834b1bdd3d0e0c58f429f63145424b4ef58f06313275ec83315f133362af8ccc9d6705e40754d918bae33b47bf90e502e22a462879132887736444bc43438afe3ddc08342d397761f3c40640ff85a603745808afd087629ec51f8afb01fe2be41a18ee525ea2c3455787ef0dc22c143f38b0b2722010430088350dea2e2c6c28aff15923e0449f8c5f17ee25768a49156885b06bc67c434395c203fc57c8afb087601141a283430baa216458386d9085a4cfc557804103d23bd2216cfeb08750d0e07f8af915c20d1457d82d315fa172c02280dd1602157c21d8aff243a12a409585a7155e25344aa933f19d6223c47a8ac927ae248c060842d001903fe57d82d315fa0374580855f087603fc583805f0dea3aa45858ae10c022e2c57f921d008a16f425485a7129a254462f8bc7270a3e0423a8ac90c864cfc582922d155d03fe4ae8ae115f60d0c57f84a908560b4c57e80dd1602157c21d80451b7a03fc4a686f915220dd499f8ceb26a22b240d792b692bb2bec1a18aff09520b4c57e85bd01ba2c042af836b12ba478c2d38b0d01a21044198495d86862bec36c879f12a22f1c96c87e90fde2c2c4138b0c81ff2bec557804115fe12a457e85bd0db229ec51f81e9069248748618dbd231622144a88eb301fe3af21a1cafb0db20b4c57e80dd1602157c21d8fcd0baa37dc5648c37155e0d540608ae1209e01042e581e9188a34d425e81af01a22c142da85b302963d5435742d386863d444ae4245848a09fc0d6829b05a5257621d85d710b225749228b0c92bb10ec2eb8859160e20bc57c48598dea1f723b8c0cf17d10d0e42c8b070ee22abc4ae8af915c20d0c36d81e915f6010477ac0f111762fdc5bf8b050fd24e424aed0e70ee22abc5708859160e2b244ae8b0d105e2be42eb8afb20822bfca0f8f9917d242e481791ce92bb2bec3b88aaf15c22b2419e8859160e07a48208aff0ba6507c5f487ef01a22c149dd8a7490b32164564843b0dea1dc45578ae11ca22bfc57d812b180e2be242cc43b0dea1dc45578ae11ca23ec23b8c85908751b3e2eb87e488771dc421d86cf06da2142367c43b12ba2b8477a8af90d9e1bec85446cf9dea2be421d87710d9e508c9c746cf92ba2bec5708b03160e1b3c3f88b0115fe48742b284a90b8a169c4a88bc70fde4b6277ac43b0ee2321e1ba885088771dc42eb8aaf12ba10ec5708c371942321c77a92458fce4e4277acca115921dc44ae8c3715f21f8419c8b030daa1fc458089fb14f628fc3cf805f16162bec03c80411dea079c0f1907922ae2bfc324941f11d616c48cdc557070d41e636a867919ce351c7f49078a2af17142548565124225342d38c1d01b213f283ccce719d63ae48068f6117393bd657d804116062b2436a877122ae081445d847517ee507c9d48c7a9d1711d4a0f443b8fba1bfc4ae877115f62abc0f483150fc20ce458186d5008210ec6768ac9209e321c7d88cfb13d110ee57d804103d20c5457c812b15fe192464b85b11a46034424f83872186164c45d88850162084421d810292bb1dc4586895d00be3a2c57f934f0bae318c5578afb0b8a3bd27d8caff20822bea77acb030daa1dc477a8ae11d162bfc4ae805f16162c3433c8afb095235dc4be898319ce234402e8b01238a11d43fa924c9deb1dc47a8895d00be41e2745c95d00be2c343b885d31d1630dc9a74e8b8ee2174c581895d00be2c3433c8ae1269e373467691f7283e2abc5648c8708ea07a47d8869a92bb2c348cd8b0b0ee249142eb8b03186e33b4564904f0fc20ce41ba895d155d1dc69358ae11dea03745808e8b06d62c3457e8b0315f61dc464d8afe9d17))) (q (q (ReplayFast.packedGroup 6 0x2576020895c884b175c3ee87f3192e192469190f1096a2ed4212816d14c21ed433a495d92fa257252cc7791b122b92487c6fb186121d657686d315c90ebe1d791188a47166c4199180893b159431880d90b4910fe3258f68875f166c8c087fd071620cc9cf42938d8e0a4c360438b8b3628bc3fe843f23c621d4a1d849d0716148c2af83ae8a471ff469e8b9b0b3646041d68e2d145e4cac1d7d1cf0ba635121c5c43f23c617543fe849d1a7a166c8c08875287628bc61a9467121e1f446e983af0a4629643f980ff07160f8c0888eac921f10fc8f1849d1cd6243c2fe8d9d9b3a3dfca158be9284e41ca6e9d467008247dc3fe849d1a7a166c8c0834510ea50ec21f91e31c5a1f442b5856d1ba629643f980ff23d2127c9fe4dd38ffa34f4a3381e90b36460495e8cef1fba1c9c4788a5b152e31c44a5c7ad041d243e3fe849d1a7a519c0f4859b23020d14716890f129603fc9e28edc921f519c3fe849d1a7a21d4a1d843f23c6166c8c08e2d121e1c9c52b8a9319de29643f980ff24420e2c1d082dd23d223bc6e98e389cd7519c02087fd093a34f42cd9181068a21d4a1d8e2d121e4af48e7855f0c02172c0c2922916be295c549872f27a634344ce8477243a39ac4be521d8ffa21d4a1d91cf0c02127469e890f0abe4af4a3380410b3646041a285cb030a48a45498e2d14ae2d7c397927512b647dc6bb880d2292129c383921d0bda05842f9499d8b96267479152298b961c9c39d8485242e296c54b8d0d133b15ec16f82e1128a2e7c4928fce893b166c8c09229087e478c4ce8a2f0ffa4b6424e92970c9249ca96cc0670ab214540b85297a1e211b46f65229887e17548f1499d99422e6c3fe8875287610fc8f1859b2302507c1a891cf0182172c67280ff129720a43f98a589237174c1b3941e887f1ff421f943b10eb166c8c087fd245110fe3fe843f1a7a166c8c088750256519a43ac5650ffa10fc69e84a91c5a28bc6de894d1b5a246c5cd45238b3620a48c0443f8a462e6c1b385c5095216642cd91811c5a4af451787fd1faa3284a33843f23ee175c02091cf01ba37145d8943b035e06144a5862d0c6248740f3887492971804716859f121e208494e899d16be2a4c4a681e30e5e4a5a291c5231faa28ba291c5c50b3646047168a2f0f3e1ff4a33843f23ee148c01a81e703c601044a58a93105229643f8943b0aca455c48b82d7248b1fcc07f494b8082166c8c083ad095238b44878a2f0e3a1c9c0de8a9720f222f4490897d042613344a580e08a47171492291f70ffa10fca3384a91c5a1b1c4c283851e1a0b9c785898305ee316c2cd9181145e1e7c0208f97256a084429182b1002549162e291f70ffa38b42cd9181133a1594a1d92298fe249ca745c5d319d9195632986548b3744643fe8e8b273e209452c8a2f24520b1499c82cb055e4cf47bd843f28ce166c5cd87f10ffe173c02087d9136a31c46958211037a077c92281e9216a34f420890c30f720cbc2288672a4533a2c99e8a2f0e3a48a438087caa4531ff4745939f0e3a28bc4128a59267a4d0465c8011082a430c99c8f7b087e166c5cd87f1287638b499392d922320b5c7ba91cf24524d362b285c312214d063c887010f894cf63fe8e8b273e209452c87f1287638b4517871d059a4cf491e92510ab218ac324866325aa44648f1914325b2170c2b28d111a794cf638e8a2f0ffa3a2c9cf882514b20b3465c859b17361fc4a1d8e2d267200440c5841508b60ce41b48d3d05aa44642e793a31eea1f648e789af122e1594914d1e31bab17446ea459b8ffa3a2c9cf882514b228bc38e859b28ce0b349148413082a32e40085229859a3054958818b0ab248f49148010a2170dbc166841104963374861832f0316442a2cdc7fd1d164e7c4128a59145e08042cd8d3d256f0d8ca34459b8ffa3a2c9cf882514b24cf495b81e916be08047bd87fd087e1fc4a1d8e2d2682478c2b2891711da25f44d783250d8e166c3ec534183d24d0448b8db712fa0f84406876914c14d0632487f1269a51e299ec7fd1d164e7c1008f7b087e209452c87f1287638b40f4933d2682245c2af8565239e478c324934d992e174406885b1064a127c65e88f0a68307a41008f7b0ffa10fc71688ed12fa26bc1928bbb101a31ec3ec83e10ed2166c53091e2a67b1ff4745939f104a296495bc2dd0fe64b62745ce8b256d4bce36a82d5037a0be447288df178e2e54406881517753a2e51785d718c6519c3fe8f511a7a2a740f4843f21ce44645cd8041208206f48f18e8b04094ade8e787fd01ba50ec2af8e2d145e4adc36686fb2232519c2e5933d17362a747e6848523c6416c97952b7a39e1ff406e943b0abe38b44878a9d0e4e1cec52d8a97267a2e6c6c28fcd1a7a478c88c84a9256d4cf654e91cf0ffa0374a1d855f145e0b9c88c8de3265e519a995c2d518ba2aa2993c18b0f72156478152d9960a1c9c58152bd8e721cb45af4ec78f8a37ec3ce4a9d8ffa38b454e91cf01ba50eca3c92bd1736030476390ad115224fc328900a9d8f4af454e8a2f1d8e378c8fb52bd953a0374a3c87fd2876473c7168b5f0e5e2a4c5098a571f9a478c88c84a9256e34f476386cd1b094ade2e0860101b636f4992894d05be4a5e62f8c3e953b38b451787fd1ea2175c69e8c6328ce07a454e8fcd28c2478c36680db2232) (ReplayFast.packedGroup 6 0x19e42eb85bb129a25446738925178e358c5738ae5090a12a45c184c50f461a5a6b1c94d0fe603fc40885d50bae09b48bb4c8f95e228bc33c82dd25f928be9428b4a8b432cec59186d91f7902b63f980ac817320d459640ad9cd61fbc40885d50bae09b42dd87f101fe02b46b180b9145e31f42d08a3715ae465c4f98a73159e323c56645a198fa1ff416b83a70b422cac59186810e42180406088a920b1168663e86d9095241146e4921d0c024bd42d04c7d95a62c9c16b86d918f9372659d92e3159d323e8c0897c945f03fc408826d0fe2413c51792970db21cde94b873725da49d263ed2ed16a928be827879f01fe204413687f1067217e495e92cb1b9638b45178c8f253e22a44a6897d137e3adc8cb862b074e208c4028c7d0ed21b346e4930f0c022c9a965c79f18de48749768ab2a57b0d541a48ac6a52f2c9c56684bb164548765aa8b3b15ae2af41aa84ba99c30ea440245358c0248a205ccd63015a1e7c07f8e6b0fde20442ea85d704da16ec3f885350e6e3bfc75b862b10461da493a86810e4248744be903714062a0c5918b2715ca180424e8b7f05ba2acc4c3939b19c20ea464786cd017149d6595879515dd48764c48c5f0d021c844d0871305ba0b8c1198aeb15ca29dc4fb8ae7187f180461f4737929a25445e38737206e4c1c4d0473792a22f1c4a68c9d18be296c54b8a1716aa2cac59d860109521b64a2e8c3f07521cdc40245359cd6358c056879f0fde20442ea85d704da16ec7b68d8506ce32bc068903b042e069c94c81fb010e0aa4411862b0a6a16944a88bc7106a419a6b1c0ad0f3e03fc73587ef102217542eb826d0b761f9c90d8b6d166225f44c189a10952234416b82dd0b4e2b746b18af499272b5c3408c92815b03fc056921ca4531214393913f18ce291290ec7f116ae175c59e87ef0baa48743f38b732356180498f521d8fde2da43408e6b165a2a6c50d8a5f0fe22d5c2eb8b3d1022175413685bb243a4604910c7e716e5487659684a9129a25f467a8dbd0c562bc441192f50ed231bc07051818c02317c64e89a105c630fc69fc3a90e5e2012056c0ff1cd61fbc2eb85bb0fe2017c0568b6d16aa2cac59d86010b421bd43ef833909762b5c6d68b971b0a2af458c812b15dd16865af83af20a102b602f80ff1cd620442ea85d704da16ec3f886810b4202b48c0833906ce0dac69f91cf05ae35b41cd88df123e0bec939921d0dc24884598521da0ea48749148b30a4e7030459b5229a43a48869f18b22a43b1a0445688d11dfe478e48b895ca39f28dc4f98a7315a62b745678acd0c0201e4370895d18be32744d0880505c61cbc61f51819cd61a042ea85d70fde1684056820100be03fc408826d0b761fc43ef86cd0dea3e9c88c8f6d195e51045d851199f822b4c5678acd15aa3f8e1d7860120a13e9e340859f04020b9c16b8d6d1f82245c4b7891f12da41d45a98e9992ba2ca2056c05f01fe39ac40885d50bae09b42dd87f11d323f5402f8ac3156a3a247d38d6d01593e9e55587df17623db465786f528813a6619c836706d60db469f8aab158651c455c93e315691686340805f01fe204413685bb0fe216847d388ad0fa63a6446888f506721f6c7d58fe320331e545594fe380be03fc6e68ce11a1e34fa7d5caf515d62b9c55684bb19c22b1a7d3c0ff209e0b746d68aac9d3322b44688eb70c56208c3b487df0d9a1bec9878ab28b431a0402f80ff102209b43f885a11d3207a416e88ad113e23445e38eb70c56208c3b487df0d9a465274cc05f15ea2b9453b8a3b15d62b9c370860112ba317c89f84850fbe1bd457645a184021a0407f881104da1fc419c8e9906e2413c45488ad113e1f4c49f88d1178e23d475b91b10c56208c3b485a115ea2b1c0288aea8b4307a42d086ca9d3308043408f831d322b8c16e93969d331a041d08f6915ca29dc4fb8a3b15d62b9c370804112ba18040c28c5f193a268489f880505ca0b8c7d54e6b8fde20442ea85d704da16ec3f88b25168a2cd45a486811d3218041c58e6b16961bd43ef83390fe603fc25d8ad127362e5c6c28ab716262ba47b4c1e9012939ae40885d50bae09b43f78b25166a3a643f88b450c020e2c5a485bb0ed63da4568939b1cd62adc3f98dd31eda0d9c6bf81fa9ed32d2439087f1168a1804060900b1286271440283a70fe62bfa74cc5d51d5939ae3f785d51692175c59a87f1168a2c94408826d1cd62d2c02f87f31b5a2d3c55b86010d021b841c586f51b0a3abc74c91ba871716ec1c592ca9cd717547358ead8fce2d3a735c7f30baa2c942eb8b35102209b43f78b490e4216ec3f88b450c023344646939b156e020c04388351626374c7b685350552208a6e9ceaf097a2ba252cc7e10fba1bfc80c851106ea063a43acf5110a30ebc5768aef10ea214457b8a5915c921462eb8c63155a439c3f98dd310a129662eb8c63155a010436a842b0f3e1de452c8ae91d161f84563941f067206f44b6847512de25e41028bdb070a23a40f387330426270c12c8f79057638e646488d694b31de42e28a5920aa260c23a88d1238a01745754dd381fe413c56383391f4d2e6e673896c90eb2bb457783af10ea243c5568ae30cf628ec53b879f10522bdc3f88aeb15ca1094574941512ba245c6738c9d0d2e351c23c87f3147629dc3fe80ff1fc60b9440286070f41)) (q (ReplayFast.packedGroup 6 0x2d2c5898835169d2e1e2b28b5b16ae20d458a4a9d8cf203fc6478a9d15ca2ba42e290ce953b19e454e867901121f8419c8b87176720d47564b8787c6401254ecb0f15c622b4468879516251cd641191ed17650dde04487e106ee0e2e03c87f3015a02243f887ef0fce1f743f08c3706da0e2c20e88230c56192407f8c3706da1c9c3668e2d0dfe1e7c39a8a9d170d1c9e5a48b4f0e4e457a54ec56515392e1e5938b152876331c55c4a9d9c5a30dc4568eeb0b8a234467a473595ae28dc5398ad315562b44566856523c50e2e99c90c3083e0044a2685570dfd01e63f9904f0fce1f4405680890fe21fbc3f980ff05ae2b5c51b8a7315a62b743ee87e1186e1c9c03c86cd06da2aac8e4879f1dd60e2c20e8a6122be44644ae8ce7193a2924896880487172b5c56e87270fe24ce4861841f0656425c2d9855722be19b433a91190c3e063a056c0890fe22d4c0568ad507161cd43f78a9d0fe6208c07f864905ae2d1c3f08c370aca0ce41ba8aed1576036c94f81e927612a761c580890fc20dd455d8c3715da02b485687dd0d9a1da43f787f116a62b543f987e701fe2d9454e83a7170d309e0c58010970f2d7c716880d12fa32744c489a112a720142f087108e6b0e2c2128089209a1f72212c413082a004499c80890aae3eda1c5c089162e10941c5841d083e4ce400887e716ca20d45b0855728990e2e39a808721861e3c1c54735815a2b5421287f301fe0b5c3f78b5f0fe22d4c52b8a9301121cd441187e70c922d1c3ee87e10aca1b341b68abb1c5a4a4c48b8e988e6b1da40568ad5084a1fcc07f82d70fde2c5c3f88b5301121f9c3ee8b650d9a20d45b08791002238b4594843f134a2d1a212c0ad071602246a2438ba6161f9c5b240ad811233b458b87e716ca02b41c583e101121f841b98abb067232845768ced162e1fc459481e902562d1c3f9842501fe51e43f782dd1b6e2d7a1c5c0890fc20dcc55d87dd0d9a32845768ced0fde0e2c41187f30ed203fc71691f9184d0e2e0448ca119da1fc43158649168e1fcc39a85c5165102b641a8b6081131fcc07f85d50bae16ec3f88089168a2cd41c58ae9015a2b4419f84bb1d59241633c84850bcb31dc5e940ad8baa02243f9838b0bae2cd43f88b45164a02b41f0881104da3ab47578ae901fe293c5058a8b0b76180490b8c8d27362adc02086e1069207a46418edd11da23c43428c5f18e230fc107826104210e2e2ea80890bae2cd43f88b45164a1fcc07f80ad07c2204413685bb08221fbc5898b490bca36143f38b4f0c020e2c37a8dbe8bcb293c5058a8b15a24b3c060839b19ae237c4738c2d122631d48f8838d0afa15fc2ef85e5046608dc77d40898fce02223edcb0f159a1bbe16b839b06a23fea0b2cb23166e464456780b985ae2692044c0ad0112107420f801126721fbc20887f301fe20442ea85d704da16ec3f8816501721e7c2ab878f22221b3437a87db1c5a1bbc4828b3b16462a1c5258b3716722ad44ae8fa7239e339c80b4905920a0ebc7168b2716522acc5878b2b0c0240948e783a1176220140d78b86920b0ebc7168905090a1a5c4bb8c7505ee44fc8138e88920b2d4c5498a5714262d7c55d918112b91bbe5a08b3116ca386c07d8d1712a502e607f881104da1fc463791b901722c7c5988b6d16e6486c56184a925c6261415b8add070a489c67840b98dde317c65d8905017220d45ab8a5f153646045b44905961e2c545218b1914fe4602377cc6f124225f483a9067106a14d66378b5714be2cb45b4895d157d059628e881104da4bd41b68fd50a6a25344be81652436419c41a8cf5165914d68d58e2d01fe339c94f82d70fbe1b343778535168250dc77c46ef967a2cb45b093ff15b114d667388350dde2c420b2c921129a25f4833921b102202e41368eff1c5a12a42d381650a6a2e0c369890520ea0a4c7f1863c8a6b2d7c81b8b6081131fcc07f80ad07c220442ea85d704da16ec0448d6311da24844a6897d0fce35947978df70a693cbe408826d203203fc735c2dd1b930d245dd4d659d6e1fc45738ae515d629dc4fb84a90c6218b42d380d51aca2ab43708041099611dc72386c70d0237226b2c20127361be46fb85f91f55358e2ea87f301fe20442eb826d1ac62b9c5728d651b931fbc5774d658fe22bac51d89f714ee46043f38af49ac702243f980ff015a0f8440885d50bae09b43f782dd122e1a0493a895501b623d41918535069237dc55e45359a1e248c5cc8329a7362b2a044c5d50fe603fc40885d704da02245948aed09520b746de87a3129902262ea87f301fe02b41f088110bae09b42dd87f10112017c33c832918be14d46b18ae715d62bd42428f2e9ac716ec2ea85d7015a0f843f980ff01120ca4408826d05ba1e8e3f7929e8a6b45dc572432980be204413687f111da25343f7927506522b9468782dd161e2ef46e6834915650ca625486d30b4e27b43ca8ae70a6a2bd2044c5d50bae204413687f301fe323c2dd90470cf2358c04482dd122e1fcc07f87f10b7617542eb881104da323c8238d6301120b7475b8679015a0f84476892112fa41d461287a314062c8c593863101b622b4992832918ea12b49708b8f016a50e23d1d0370fde49d2044c67915ce2b9424284a90b4e0224490897d098a132c5c180f30f463182044cce71aca02243f48af49ac7) (q (ReplayFast.packedGroup 6 0x21a498282b70de248e430185ff08ee2394750940c876b03fc16e83b501c529565a88b6f16ce2dd438f8c771bfd009e5b78b7518ee29545c58b51004e2d9c38f8dfe94ab2dbc5ba8c7714aa2d9c38f8dbf16a237fe82b8b329b7f17547e68fc70fc22b7c57b837505aa40ca52ac0270df239145a841a18ae22a9c5358b6f16ea31dc39084671b7e201406e8b5d1aa637fc70d86cd0df22b1459986811c7625f462f898914aa1ccc26d84d504ba39145a89219134a15f40d08f849c8b3f347e392489c771a046c4880d16a23f1c57b4e1b9716386c49f8bf717162d445b78b751c4b40dc5994e1b8ae24e0c6038ade9bff15c406e8d531b7e2dd45b78b670e422ccc6e9c5cb19a136fe2b88601283536de3f887eb16f536c67688db1129935965a892e515ed358e0608c609a8b1a047b44d3d8c5641ca698cf291fa5345e6738c5f1a621a6a66ccb2d164e2cac5598b29164a00e457290dd159905a606c8168991f3d442eb8b2119421fb456f8cc701fd320e0688c7898ef484c63b807916e931de909876b00f22dba617cb730ed62db25f2d15d16e92f4e7a8916297670e9c554476d8eda3f425d6c6df134224a25d5c3cd13c20c2a54ac467217929662e2805c9453174ca0f44a186c2173c0208c2a88cf1ff40b540f38942119c7b180f30995252e316863110dd1f6e25485c51c151a9e353862794520f4c31346a78fb61d7406483d50d4d1f6e4a587db17ca1aba4a5c5950fb7124c620880e8c4f28a40eb862706211ebe24886ae8c4f28a40eb86270eba162c357479b80d21d6c80e424597922eea0e6c1cd07b21fec5d582448a6b175429a90730b6a192c3cd8425217249323cdc5d5237e394239bc09b1952494a39ac5d51efe3e8c84f8677228a44ca29ac5d50fc2394439391d70a691c9e2ea8f208a6b50ac29a459b96f62d9c57b8adf152a2dd229ac5d5283e175472891a10fc110962ea90730b6a192c85c8bb5092e164a1bbcf7f28563e8a0b5c0792161022630980dc80f3022403c88590fba14d4288816b186e33b43f987ef0fce10ac3f086f90d9a1fc41bb842521b22d22288c6490b623e5428845358fe605ac3f7808900f230dc3f38ced08561f7437c86cd0fc221643f88447031614d4411876906ee16c42d9854512950dde827837716da2cc45a78ac315ea1a049c94377a09e03fc2128b4516922d2c55b8ad123761c841d3897d06ee374c4c485e114a110962128abf165a2bc48208ad8884b413c2124535811201e43f0816b089a11440c68c3719da1fcc82780ff0fde1f9c21583390fba1be436688590fe2204431586490cba469c6ef859b2206163435086a504fe08c439384258a6a2cac2128abc8a6b1dac29a472796922adc574868121b21c848a68b7e8b37377c827826d2346166c5a48dd3156d166e2e087368a6b1a04a0a930f156612f471d442595de410456b43778d021c8440289c512fe22aca0a91ba82d71fbc03c808910b205ac32487f306ee1cd43cd8e4486ef192403c808910b210fc8398dff0a6e51320b5c16b00f202243ee86f90d9a21643f8837716362c3c58a8b1320ce2c64558876b095215944c180410b8a347c4688a650c5636f42a58ae3289a020c3cd841f21850dde03c80890fba1be442c8377157e20d4a35437780f2022442c837717662d2a1bbc079011221641bb8b2d106a1f9c5984377a48a12a40b5837700f202243ee86f90d9a21643f891e9084a166c29a872719421f9c7c147278fce2b7229ac377095247a43f8808900f221643ee86cd0df21094971808900f2216491044258952109441a8ad919422bc2212c2d717a6159482289a1153614d21bbc079011221645b487e7106a2db20b5c16b0d020dda0b5c08900f221643408b69106a2c62056c06b216a19b4287858c80f31c9c04487e106e60ce43ee86cd194233b45d680790ed202b43f886ff00be1e443c487b5267238b433685fd0fe603fc62883af02d61094428416ba6f20e8440289c512e623bc34b816b090a4c22393cbad00f21da405680890fe21fcc3f787e710361f7407f86cd14b21e443c786fb0f5e1ed43db80110cda19d40c585fd1a8a0f6439392ff03f606ac0d3827f216a4ddc0b283af20ae1f6a52cc0890fc21f7403c881b0fde1bfc3cd837519b229624bac3a712e92f4e41a8b56975b022403c8b8b10ea1924839854514b21fbc3cd48758c921e443c787b5185d01e604487f300f233b465088750c92208c83987351a4638942d9494b976a12d243ac07901121f841b987dd194202b443a8aad0fce2bd44a58ae70fde214437f4b87926e15424a5cae915ca1fc457584850c024e144a28925204d21d603c80890fc20dcc19c87dd194233b43f980ad0fe210922cdc7f10fce2d3c2b28b5a884b03fc16e86cd0cf21bfc9cb805f07c6314421283a107c619e416e81e917763da447688f1282a339c47c8c71168a2c945458a4f1a8e0e3c2b5856d008204444a5442595722adc1c5c56520090dde3f38b6c80f302243f083390fba1b341c580790fe603fc05687f10cf20ddc1ba86ff00be10943f78a61153a166c5728aeb15d22bd45778d3d10ea381c93f459b970e2adc5a7859b20612e1e33c941517a622a446888df0f2a2acc4e18b30953b2b1c5668bad15550dde05680890fba0e2c03c87f30fe20ddc37d87350c56192454e87e7170e) (ReplayFast.packedGroup 6 0x125614287390e76218c43388dd05760eb47b08fdf108910de2e98e8b283d10b688a897c86ef2b1459981cd16ea017c5bd84950bae1b843738ca115ee07a4020842d06923a2c42c8b2121ca2d9c33c824d084a127c1bb8a4123d217f44be898501fe1fdc64e8385075e084421b8804849b156412646e796662b140e6849515be1b9c5ba8b51095230c437a8b670cf206f402f8b7b0dc22a9c5138a6b0082171421683551ea22c841d686fd08ea47145ae87a905f20b6483c897d0e691ea625488e519d62f1c39ac29322ad1bf63708ce912c51b9e5628adf039a2dd424a8c310dea2d9c0de805f16f6175c59987e10672507c0208475040a258c0f48979177e2bdc47489c71ea2270c59080ff075a1fdc18083af016220142fe8590892b1b9c06e8d53039a2dd424a88591f5d1b9e5a181cd16ea017c5bd80dd16ba18046a9849516662b145538a2714d6328457b86e71f9a21644628b2116ce419402085cb0cf233440c2899d0e723b4a373c49519422ccc562859b8dc210b224acb43039a2dd402f8b7b16662b142dd85d516a209b406e86e1085a2d74300849515be36141b386f517622d9c83281af0cf2363a24acb7500be2dec30084a90dc201045538a6b0b363e04590893f18be4f8c5fb91570f9e0a4a0e6c79f004e1fa424a85d726362ccc0e68ac50de210b657b8b510b8a10b43e682d18fa24e4a0e6c2d116ce12542eb879f004e1fa45bd8b33158a1bc43f083390082073457b8ffd03d23f347cc8adf283e0b545f487f701a242e407f83251f460e9c47688f10bfa327463890f70421073672889810bae1f843f48c37123632843fb843f0922124c3b887350e96073485a4495892a175406e8b5d0fc20ce43cf802716662d0c2e587e916f63ff47e68adf0c1f12ec29cc7f701fd12563cf80270fd242c41368b5116662d0c2e58ac500821e7c01382d116ce1fa45bd86f10a720dac06e84a916ba18042cd8adf1afe4a6400590a301a249b42d38495129a25441cc8c9d124a20143d484cc8b3718041b5835509763e0407f893f18b2131c697453984da2ccc5a185cb158a1bc4216cb5115ee036c25481e91b7a3e6c4aa87cf11ea3592168c79f004e0b441dac7e916f50b463458b33158a1bc43cf873108ce0b447e68535158a2b7c0de868b16662d0c3078bfd1cf10b463cf80270fee2d4459985c50f3e119c56286f10e621ff43458027154e289c53580ff05a22b7c9c580e3037a0e9c1aa8bd317f61fd457b859b11be2d749dc90d101b611e45ca84c710d219fc2d28291060b21144a542d18d161e7c5998ac50dfe19e46c28af705ba302215bc18b1e05093630d81708343017c3f4802796662dbc0d089c5004e2b7c5ba82b7158a09344bf88e3206e2dfc5a88af705a22c843f685d501fe038c21f839b19ae2d0c30e873485a30adc5628b75034227144bf8b6f16fe2bdc81b8fc716a10ade15b824d004e2b7c0d089c516de2dd45b394190e3e0ed215bc1a1138a25fc5b78b7510921bf2126c1a1138a25fc5b78b75049a0adc5b781a1138a31dc4bf8b330a6a42c45c58df70d9a38ec56242b796f6009c0d089c5166603745ae8b4315be250c1684027834227144b98b750a722b140138b670dce0adc5bd90b1149a439c83242b796de009c5b3867b16ea1c7c29c8ac50342271447789730fda03fc5998f91168614d464790e716a24c4457b4027860a15c463b8b6f034227144bf8539158a2ccc41a87eb1aa622445ba802716420adc1b3842d176120d65ba86f11c7642c2182cb43060a439c858430596864fb43ae85d70c3a3c1418287e08a734e6c29c46fda06e2d4229cc1a1138a25cc5b78b7516ce14e45998f910a6a2d0a29ccb6f03422dd44e2897f049b38945a841a18342093461041a18a7209345bd8b6f16ce2dd40d08b430bae2b7c41a8b211ea22bdc19f87e106ea2b148748d7a849b2dbc5ba853916ce1c7c0d08b43049a2b7c1dac5d70fba1b3430e87e10fda0ce41da80ff1e0a16340588475148a25e447482fb05fa0e6c0de8b2106ea2b12126c1a11686175c6508ced0fda2dd43f08373049914e60d08b430bae358c3f685391942011499f8ced0df914e60d08b431ac618742eb87dd14aa30dc782858d0d42124c407814d0a7205c252ac1a11686175c6b187dd0df22b143f680e316662dbc5ba8af70dfa2dfc4c188d1272a29526b1c1a11686175c5b78b7516f6308456f883516423d4457b87dd05aa260437c8ac524922dfc0f4833d27722614a0f88f51bba2fa2610c1a11686175c5bd8ced1529295656f835516862d446108c3715ee2dfc4c288f5282228a40688be88867036406a8b8c856f1fb437e41a18ae22dd463b81a11b6e2dec5ae8d53004e295415b8b7518ee10cc5b34cf98b96358a219cb6f16661fb407f867b0ae22a9c5138a6b1f2212149f4896f12ee2f6c63a8be11fa215ec119823709f2136c3019076856f1b34590857116de1fb437c80ff158a093459982b708660d9c6508bb10baa06bc5a88cf117aa3622219cac500820d6c2e58aa7144e29ac56f80e30736030491c88e511be239c6388c2d18ea316c67c857d0afe042c0d981b90bfe11dc219913094ab15c46a98b5d171629543f680ff004e2e2c5a88b3316422dbc5ba87df06720ed46df8af7119a1a048024dbf954e289c5358d8525ea2b7c562839b1ff6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x16540d681fd0f8e09fc2ac866b251d07f616182c9084205bca2b928e835b1f3471240af8bfa42d440292c304fe0a8c1d7817905921abc24881fd035a02ba71ac81104da1fc499c8e350b22196c84890b49c6b1f348cf82c31c4b4e5ca0a8e1b90662d32515ce13267248f432d865f0cc6164451593f49c27208c0078cb90aae0b2c22490b50ce537fe3f88dd79b762d624b4c08912d21fbc6e7d3d916d525a63f88089033223e46758c9d074e0b5c4b487ef075e2d5452d8a1716be373c4028bfb0c0a181c0df88631ac64a7a4b4c08919d60e9c4b481af1b2a1fbc6e7c35916d525a64b484150826004499c8cb90aae1e3c16584490ce619d485a86af0847108c90a846d0a9125a63fe8dd724a2373c411878f12d2377635786ab0316515c3f887b70f6a3d0c33986750b0a51626ebc64926721e4491e82c50cb6197c331845b0f8a0ce436686af0fe2022423a87ef16d62d545a48b2b0aca170c7c34dbf8dee3f625d3c089143e298c0cc88f91f3e466411a8111174d36ee3478b4c9af71bdc1668369045d289647c8e4b0e1a28926b1c5e31caa065492a4a259c460e4a044c07901111a3e2b289a08aef099c887868e8113358c0448a250aee0b5c2eb837716ce1f7437d85352772384a6b1c089144a15dc64e83a71ac601e45b3837716ba2d0c30088050e6242045ba4d639ac6022651285770fe22d9c0448ce701ba19e42eb858d1ae61f72512ca251af636de2eb80dc9af728946b1c57700f2317c5ae85d70baa30e65a18601270528963ee8a250dea119a512c5770e4e01e41bb47e3977607a48ec472786ea1f8a2bbc577144a3d442eb8db719d60e9c16b8d7b05f602c478d8bfb18721c9c408819911f232743fe87dd1bee1b346b18827176e06e40d98a5f15e22cb47248f611b820fd40f480411c4621147cf8bbb0c0a232c478880518e21cb410882831e6136de6bd8a250aee1c9c2eb8ceb0fc20dd4413908516c135ee51285771ea21c9c40887fd067e4daa512c4670e4f15dc4148727144a36d458b4a258aee20a43938ceb074e0b5c33c8917144a2ac46b2c355138528962eb82e70df63f5472885f916260bec2b280b11e362c52393c5770bae066447c8ceb074e0b5c1738f5118c635345fd82fb01623c6c6b189c31b6a2d4c7248a57144a37041fa8f9f19d63d442eb8c631a9a0bec04f8131036602c40d78c39193a3a8442284f30c0a232c402871d0e5a3cc4145828f064223bc4e888191c6a175c78d8f51133e1c9c2124d6399d60e9c16b8d4d05f62fec61c819911f232745568a33157237041fa80b31c923e7c12d81951c462e7c30288af100a1ce40e14d4d85ce4af419f8aac9a6f2c547548aea8aef03742bb4d2f9a5e0d5455a4d2f874e0b5c17d8bfb05ce0304951457799d60e9c16b85771a5e2cdc5a98bb31db62bac97a8ab89a5f15dc4148ceb05ae34bc5888b39220e1bd47548ae71716371419f89a117f62cec0d793429a5f20a44088ceb18be18044138d2f08ce2ecc7c08af11f8e4cd2697c3a70abe180416b8d2f162e33ac1738de31db62aea697cc9d074e201438e8ceb18be1bd435486ab08ea06bc2bd8d950b760ce43f2457790520e9c16b88270cf2245c6e2908f1a5e2cdc5ab85771e921754631457799d6339c0de86d50aee0bfa697cdc519d60e9c173855f167a175463192a3156a29961aa8d9494570ce46eb468d99ae2cf20ccc199153e1a3453f898f90522642346c68d150e066454f808d011e33ac16b8a2b131e2fec0d78d2f14de06f454986f51d52394453b8a831516299406d91eb0b8a34da697c6fb06ea33a6166936c94cb06bc038806f00da012c0238049288a37345418a6f037a2a4c37a93431ca24d848948a8a9457066454f89e79536269e413899180f22a9a4c7cf51067e29da0cccceb074e0b5c0cc80b1289d06661d38c9d131e2a3c025804700de01c4024806d03324d7c3468a8705ae19e448b856515163e8c2fe88050a4620943f78aa6931f176c6744199833233a239ec4a90ef229920ccc19910622a6a0ccc199106629fa0ccc1990aca2a2c3468a870ba233ac1d3873d28a202c47d18593216a0b2c4128aa70c9232e489b473d8ba21d543b090b5031a20943388649154d06663468a8700e201bc036804b008e01246758c9d074e0b5c48b8199100a20c42fe8a9b06b22fec17d81af01623e8c39e87430d024d8239eca831516170c35586cd0fb2312483a419985ae245c3458a2b0096279c02488f919d60e9c418835917f6066472489a10e7a263c46389a7173d1a3664e83a705ae34bc4028d4d153e209441894450abe245c346855f122e28ac02589e70092317c54185c91c9226843428e9b0e7a21144c8468d99d61a343eb8dba9a9b4f94547855f1a5e0b5c03c8aa71052209c53f8a9b122e19e454986f51d522e2c53b8d4d151534be2b88601151e34bc06e8a9e9a5f1804674c82528891a3e3478f2c8a0714142818804991f010473385210a0213fc4024c2184020ddc5bc83610b9e1f644d78ceb1a3238fc4d68aa7144e29ac43182d7175a395443cc23710f1302636f8ac497a70ddc562835716f129564078f7101921d7233fc67f12370b8c4544117909a218c44b884508c6045a462c279029a01aa41acac316e62b745b6923f15e918465a785c10c223e2239acb550c022cea373ca8124ad) (ReplayFast.packedGroup 6 0x444c263805c8f470bfc0118199122a23e41d382d7071e495440b83f907ee0654a0085ee8f170bfc133871d0112298c0118421033238a45d38b6b1c421e340de87c7059a2b02151c82505fe06bc0448ceb074e0b5c1518b3f01823b6c17d8ac1067233a2151c0890aae0bfc0d7819911f233ac64e83a705ae1e8c5798dc107ea0cfc0868f9f032a096c5128a0d16c6270c56082cd179e1f2c3e4871d0f1620145b585fd0bf60a8a512c62b0c82191c6fe8b59169a0b342b28ac122264f3a3d1c557035e1e8c56081bd16c6283432085470c8e2d643e18b4d0aca28aa506c557141a37ec35882cb092642d44b2806a8f470b341b4936c85ff0d040448ceb074e0b5c6ca82ff0672289473f83590f460cfc060835515e62cfc56082cd0dee375c6fd8dfd0aae28363aa8761216a25923d1c089074e33ac6ca83590f4602241d38ceb1b2a0d645b18a0d06aa2b02506c34101120b5c1d38ceb1b2a0bfc0588a2506b21ff473f80210672066447c8c9d19ce0b9c1bf82cd018202f459f8d631bae155c6fd87c90e3a28343c58679100a1a741f08b6b122e140c7cf91990466178c3064dd7859a445c22d818b002236ee022935a9ac7339c366801d16b219e448b869b0aca11d45a685d10b2532f62ab8dfb0f9237f47414bc392fe1b2a512c34101124472210c34101121ff43cf916286830224057833b193a0e9c16b84211bfe0d023d1c33f15e510865b887f10c921fbc5b58721100a17f477485d10b6250b42c6853722790d063f78b6a867702bc19d88310fde2da219dc3590fe202bc1d38c9d10622d5c50d819911f233ac16b8bfb05f60cec40286050c0e0d04431825b0726178c4d04341815e1fc45ab8a1b14be0b5c72588f91ac6245c34480b310890cee05783a71062286c52f87f116ae33ac5fd82d7035e1c140cc87fd0e3a1cb48d58135122e15942af8b4b167a19242e885b1165a127c3558d190b9e1b349e987d91caa26d40c98cbc826b1a243978a24815f1fc40448c9d074e02bc38e88050bfa0d0409a833b084615944b48e1b1b7507f60fe8a62867704d41a08c9d074e02bc38e88050bfa1fc404487fd05ae0b9c1bf84210c924ce43c88413058a0cec3e48a0d06721e8c5ac85651699283622a9159276d1e8e36687cd0e3a33ac67382fb0162165423a86a10d2e2ca45a3934d16a5108609a8341193a0e9c057871d100a17f43f8808911f233ac16b837f24a21cd441183e1082a10448cc85e308422d6239ad2510e6904d61a08c9d074e02bc38e88050bfa1fc440880890ffa09b47748649106627c492881350e6b1e3c6139028826b1fc464e83a7015e1c7440280891dd220cc408834104da23e46758a610fde0f8409a91990bc62bac5548b3686830b5c0578917193a0e9c38e88050fe20d0434086790e6a1d0c59c860116a50d0616b80af1786245c419837f011232741d3871d100a0d042fe8ceb1bae1e8c9288823082a104421047a38ffa0b9c99c841306760b143e48e2508b209f48ac806b141a165435087a29c4b30140c687611c590cee99c84130a261efc32f86630675375e34086791b9e1d0c58b433b84fa01ac5068590826b23e41f09199026a1fc40448411084627fc6e7860506751086008855708420d644b282fb0ec202c42ca8eed0a2e51b25e1c2d7011232741d3871d100a17f43f88ee912d228ae6eb8b6b122e1d0c33c8b6292d319242e8942d0b62466c2c643418bfa1e243c787910f624ce4008867303121d8494f40af8fe2022416b82e712d202bc1a08dd713421fc45ac878f0f224ce42af8dd5167d0d0641980af0f1e1e4400889690e0a1fc416b8a2b06822f0c7128a351bbb174421f4bc38f224ce43c787690fe226246758c9d074e1ff41738dd506b251445fd9273018206bc40f83af22b617844024a2b92d20b5c4d0481f8f224ce43c78ddd00210d0641980af12d21fc40448dbb0f1e1e4400881550fe2066467583a705ae207c1a09062903f1da43f88a2b05ae392c2b68565103d28ae5e18b4486831da41a082fb014628ac2b28bc3964e1b743ba8d889457293c50587cd164a1b748a589b5178e1b042009313280d207e505878f0f2200443e681550ed2066459286dd229626d45e386c10d86129c0ef8e4714022ada057c9690fe220440448ceb074e0b5c057881f14c22f0c4d0826d145636ee211856516252f0e21588331b76108a40fc7f10112066447c8c5f05ae0f84208841d083e207c7cf9199002208d411b82330a3a155c2118113022a2f0ca2685bb0ba238944198a63143e2cbc5d38b3f1c7a0262712d08f13412f0e7258b8d10661a3c5894b8d94c6287c5c6442396b220cc58a433b833223e41f08411083a107c7cf9199002208d411981130a3a2e945d38b8903fb20cc52140af92d223e40578a6107c23e7c1198237233219243f8808903320e9c16b82a3106607f451a87c324a210542ab93808547262447c8a63143e2d645798e4b0226045471191710e5a031a0fec0af14c219240448ceb05ce20cc51a9251082a4e0465c8557059a112433a87011c2219cc2e88423178502be4b482d7015e26820d6c08919d62d6455c913516a502be408826d19d60e9c16b8a2b102209b44b487050fe2022447c8ceb193a0e9c3fe82d705ce0dfc1ec833b17f60bec0d780b11c6a208c1f08f9f233208c408680af0b22)) (q (ReplayFast.packedGroup 6 0x20cc551882d08431f9c55343b581b60422104c1bd012202341aa8208875b2a9c1bbc82515450d0641b8a7f05ff0f344188aa285470234049823b899a31243ec41a196b637a45a7419996f6472c9d641359dde078c63d852f096104660c58669260503ce1b789b0804f009c1bb8dcb004e0ddc97a8af70df203cc3ee85d516a2036c0d08b7b16862ccc19c837306ea2b7c59082d5075a349a013cb6701e62ccc06e86d30cf2354c08c8b510baa04d45ba80270fc203cc5a18b3306ee0dcc56f8cf90fd21cc45bd411981e603746a98b5d16ce19e459986d320ca2d0c1bb85bd0952066402f86fb1b5a2dec0228adf0c0204647c48d8f127e06bc5fb8dc30455066659980f3168603745ae8b6716ea009c1da86010e624142079c0f30332175c59983770fc21f741b986f915be2d9c29a867916a24ee425481188333175c09ad08106ed04661bb836d17c62bda079c5d701e62d9c3fa8859004d03ce1bb868b0fea42ca04fcceb0682046404f8bd31a3233ac1d382d70682046404f8bd305f602c40448b79158a44d417f81b31cc210845358023033223e464e82a30bc6219c43188cf1caa245c09a88050bfa18045a18b331f461bcc5a885c30fb226d44d68925098e308411d80f31c4504d609a8e208bc7140c30288050a022b1436f8b330a67173c6488d5c854733ac1d382d70682046404f8bd305f602c40448b79158a44d45b3842116ea0bfc0d78c9d16ba0a8c2818533100a182427f8b431e362ccc2dd86f319221f62299c72d0a662dba151c341023233ac0448b79013e2b1489a8b6716ba00741d382ff035e32742f182a31009178e17f802319d60d04044811916f2027c5628e61033234341d382d717a60bec0d98a6b0c1a396405d89170d063a8204fc341011239fc1a0811901122de41ac8341084204645ba82ff035e33ac1d382d705f602c404f8b6701822d0c2f185910dee187c50445e38682046404f8b6719d60e9c16b82fb01822d0c2108b7505fe06bc0448b79008a35ec57b86f7059a08a40ef8b330ba22d4406d8a75082f23d44dc914a813f0b5c0cc808906820bfc08c842116ea105c0db8ceb074e0bec2f1809f037e1cf40d78b7916661ba416680230b9e01143ec822f045226b41b481df172a2bdc53a832101ae0fc43c545e399d60e9c16b82fb082e0d04210811916ea02245bc82ff033223e41c7925507c208c40ca828d04b63d840608b430cfa1cf40c682cd004606bc59980450b9e08bc1148369089a2bdc1f985e316a217443c58b6722061d8413f478b83be29ac37487d9136a2f1ca038c7a8e7b0804535802319ce1b3400e86f716ba2d9c3c58b328cfb33ac17d80c116863d8405882cd040229ac0118ce708b611641b48af70cfa2d74599873d0d9a1bdc5b3878b907a39246a38b9c8e7b0b345bc81af0e7a178c5a8473d859a2de459980450b9e3e8c30f80591fb21da439e8a0916cd1cf67e18b788cfb0b345bc801d0c26178c5a8863f0ba219c22f1c0db0b8e08045358023035e2ccc022822903be29d447988f511a226e47b187d9173e1ba49a3441799d634641a0811901120d645bc41198682022408c8e7e8373192c0084119868202243fe916305fe10840448199074e0b5c20b8825023232740d781bd16c633ac76d8b3f06aa0bec0588b2f00823d846f581b9054620142fe860509fe3e8c5ac8b4d222614cc5b585778dc21a0439e45338e8641c2151c71d0d5506e659f81bd0372298c0118c9d1d4239245ac860d1e1e20145a6945f1c4104660448825082e0a8c560853315e60cfc08c453386d2375a08cc825011233ac1d382d705f603047b08deb14c6105c15182ff0046066447c8c9d15e637041fa8f9f032a096c29988050232218c30688b3108a178c0e1867d122d046664e83a705ae066404482ff0546105c4128ceb1bd63d8417d80c1167e23e45798dc107ea3e7c0ca825b0a6620142fe80b105ce0dfc27986050aee2254465811900e61dbc4f58f3111de274465f457794c6008c45988450386117c34590b68a672b041668a63035e1c747ec8045045240f40aa85330e721aac5b14533804621344318577112e211448b856b0231105e41286cd05460bfc0118089033223e464e8ce7074e0b5c531801d16b2105c56086f716c62cbc0df81b71c9219e448b8d471caa388c46588630476181c5ef441781120bfc00e8b590d9a06646758c9d074e0b5c1aa8deb1ec21e8c59785030c0a0104402850109f6105c25386330f0614cc48f84c8882f022417f801d19d60b5c1d381bd16c632745ac819906aa37ac7b087a30c0a201438e81af0e5a2dac35784170372008c53181b31c92211446588f90476044c5cf893510822cbc02085030d9a108475d8e47171a3e7c14082830f0a08c400882110e36062c45d88c30f6a315c17b8819191e18ac2dd86748547022464e83a70a3a0a8c412878b100a205c00e8b58902f022453182ff0046066447c83a705ae181c3028817071e495412d8e28902f1814303808914c60bfc0cc82d70bc604543d18ac10dee2d8c0df92ba8f47298c0118e491d411e2e2ab82a3104a022453186cd0a3a021417f8023033233ac1d382d70e3a1ffc00e8b590f46044c08a81110f161cb439c8b6b16c61e3437b87c71e722b0459782af06aa3b6c0208e4905f62cfc72380b1216a08447d188bb169a) (ReplayFast.packedGroup 6 0x1bc036804b008e012436e87d9135e317c80580b10fde453c3f992ab26c102360468a87047651145538a8311862a4c3d18a9b0b9221d417f87f314f60ed40488a6f059a1f9c1138aa3097629ca11dca83011a2a1c4618a930f462a6c43a809114de20b44128a7f15460b343a88cb10127220c8bf408d90ea024453788cf0f462a6c0468aa7105a20dc53f82cd1961023654186dd15060bfc04680930546170c254823a85470d0454585d10546236c30e8aa2919f22545418049009601b40378071008e4d7c374834114ee0bfc4678aa3104a2a9ca2287f314f60b7433c934d15161744151c825154e2a0c17f86490b62127c2e782a291b739f42c848cf95060124025806d00de01c4023935f0dd221d41a08a7705fe024453787eb0c3a1fb454787e914f64d8416e867b269a2a2c2e8902f1cfa2a9c4168a7f059a233c2ab8dfd0cd921d65418049009601b40378071008e024453788950dee4d7c4618a870cf21f5400e8a8f0d9a0d0453b82ff11b62a8c419882514fe2a9c16687f314f60b749a68a8b0c921fbc2e888751c2629847ce89690f76067c4b0d20b225d236e5418049009601b40378071008e024453788950dee4d7c4618a870cf21f5400e8a8f0d9a0d0453b87e7154e18743f487ed119e4d8453d85570ef20b744d28a8b0ba22582461c5c91185233e036806f009201c4023804b26be19e45418a770c3a1fa43f6936114f61de416e89a5151617442c68387284122563d18a9a8dcf155c00846db8c363d021daca7f10661b6a1d6caa7104a1fb4551408f868229dc17f808d011e0ed21a0c5e3075a0d045458a8305fe1b7425482a2875b0eb41a0c09114de0da43738aa3112a233c1a08a7305fe0234047833101a2042462d89b722962a0a467c09114de0da43738aa3119e225620888948dcf01b4037804900e2011c025834114e60bfc3f587e9151e1fb49b08a7b0d020b5c46d8a870abe245c4d789910dce1f624c8c6dd1505236e1a08a7305fe0234047902f150602c42e7810b19aa452a467c09114de0cc41978a8d01ce07dc60085cd17722a1a1d6ca8b0b862a0a1a0c07100de01b4025804700920eb41a0935e91870bfc0468093090a1ba49d087d8875b1b9c0488a6f05fe023404792d70162042c62d89b719e62a0a1a0c6e7012229bc1b282ff011a023c68289b718b6042c058830d06822a6c1d685e2912f075435e42ff85fe0d3453b4895904a2a9a17fc33906b20d7c5398a7f075a0bfa39ec75b27b50bfe54d809114de1cf4553841105fe43e48c443ad812229bc8858421075920f637b8cb088430b3435e83cd03a2210c1bbca21031a28549ed4125882250a48614091824a2a7c1b08421024a2a7c41e809106ed20f62108125153e1cf64158a9a812310840928a9f012220b453f409188420124038804b00de011c036809114e61fa49b08125153e1fb453d811b14ee1b7c046808f263a0d8c35e80b1035e3a0445d88c317ee316c44681df112a0cca35ec3cd231902460928a9f0dbe02440468897135e26d44d689b718e2131c62d8211024a2a7c21087eb0fda2a3c53d883d0d7a2a2c39e80b1018240bc54346bd8aca37a435e8e18907b049441e4897824a2a7c173806d00de0124038804700961b7c10080930fb216ec3f587e90fda2a3c9b08a7b05ae225c7408f0b035e1d4435784750a662a0a44bc421024a2a7c36f808d011e22f445d88c313422fdc62d85650abe1b145458a87093e40bc2da80b1112b034408146db8fce2a8a2f1c5e314fd10862108125153e1b7c44b8a7306ae225444b8a730db62a6c55389af015e1fcc53d4897824a2a7c4198a7f0db62a6c55386df0402024404692b714ee0d2c0f4821118e226d444ac7d9107b2a7c373c5cf15051b6e09287a3153d04960928aa300be2a6c3738079154e04945518a8300da01bc0248071008e012c04680930db616ec3f485d526c215dc54546db986e29dc36d8ced14e51b6e36d80dd151e2a1c2af81251546017c54d82d5097a1fa454b46db80da01bc0248071008e012c0928aa300be2a6c36d80790bae2a9c3b98895186e1fa48738a7726c229cc0f4883d17aa465244ac1251546017c54d86e78f1629fa092c12513cd082606085cb187504964c78a7f011e049453986e715061b841048f4720ea11d421b8a8701ba03045478c3b1eee402a104c06d00de012403880470096263c53f812514e62a0c3708921124e027c1c28a7b107a29dc1b58ea9080a0cbc9af81df041120f6048808d067a4f2a373c06d00de01240388047009616ec61b8a7703d229cc16a833d0122023454186e1042222ec5fb8b95064a03443738a8b0b6a1f7424f86f518f64d7a373d04114ed04964c78a7f150604947e685c5151504964c78a7f172e01b4037804900e2011c025935f0cf21b540928a7703d2263c53f8a831f9a20f2092c98f14fe1ff4036806f009201c4023804b18363aa461b86cd26be16ec54186790dce10142088aa71f9a2a2c966883d0952247c0ef84c7180637a40688a8f0b5218ac09246e780da01bc0248071008e012c754935f0cf2306c5418c370b761b341b882011eda32bc0ef883d1d161b9a41eca8b259a12a446d891e906f1e8c54d882d104a29fc55188178c3a1d4488f47a3906220ac210c42115451e2e41789908e7b02340478361021519f637587d88bc7))) (q (q (ReplayFast.packedGroup 6 0x28ec51b82d5255100de00e8a4f012600d401b80910d0219e452d8a5701e21b243f78a6b0ee6369452f40919e6a26141c280f103fa02440fe8f3501e2295c4c288f513060bdc049823b045e291a11dc33906da27f2117c01d149e024c0188037045d07f679a80f114ae260c17b801d149e024c0188037146e07f41b98a47045f328c3f08a4b0b763a3a0fec093146e3cd40788a5712fa339c4c2801d149e28cc0fe8a3b06ce08bc65181af14962fd452341fd812623d41c28035006200cc1a48325064e083c16e81af047503c64c288f5070a00745278093006a00c401980f1146e4e6c51981fd041e06bc1178a3b064a0c9c16e823b81fe381452183ed0fe629aa117c36719462ec20fec01d149e024c9cd8a3306b63f3452140f1930a23d44c18c5b012603c452581fd147627f419c833d1b9628ca0fec093148e00c401992f5146603042e5923681e323d41c28093003a293c01a80311ca2328c37a86f90672297c51989fd01e20dac521409394c6024c535822f03fa08ea117c09314d608bc15187f114a60074527803500661fbc52d86810c921fcc51f834107c210440078a3b0fce155c1938edd14ce23b42af809f149646bc51b4341803a293c3f98a3f0c9249443f78a5b0d0200d4019803705ea29843f380110ed2299c0c586cb12fa261404f88f5146e305495b8df914750bd632989cc85470d341ac835f06c228ec51b8a43221628ca117c09314d6297c418823a8127024c51d8035006e08bc4c288f5054508be667822f14b50a8e0198035210628fc41287ed14cd024e00e8a4f054628cc1b082f5146e024c2e68a4b105620944168a5f14ce290c30e945527b5024e36f8035006200dc3ec89b518e224945e382110126333c63d86c9055e297c52d834114ad0bd61b086df006a00c401b82f50fb230ac4da81bd18e224945e38a570422024c66786c9055e297c52d83418ed21d0c3e38a470a96133217ac5cf148d0a8e17a8a37006a00dc4128a67148e452c15189b485eb20ac412882d14be299c2108a42839b0dbc37b81d519d1024e01a80370dae23da00ec093003a01e45354093839a298c36e8a46803b024c5298565006a00cc01b862f0b5625445e38ccf14b60074531822f904a0bd200ec037006a024c5298565006618bc2d58951178e333c52d801d0d9608bc17a401d806e00d40498a530aca00cc31785ab12a22f1c6678a5b039a00743b4877314be04b417fca570da6291a096c3130c864d0c3fb812c845f00dc01a809314a61594019862f0b56255447a801d0f9e19e452b88271052297c5218ea914760c9419c87de839b024c5298565003a00d40188033006e0734531822f0b5625444928bc718f61b1c3648a570d021da452d83130d5211d403c8a6b0ee6297c3e1854b0992291a17ac7e914cd07360498a530aca00d40198037039a29ac31788250b56299c4a882a38fd22f1c6678a5a839b073411dc7e714cd0736523883114be024c5298565003a00c401980370b86336c2cf89510d0219e44928a5b14ae132c23a8ecc8127024c3f58a668127024c53187f1104a29aa049c01d1862037200ec035006e1b3400e8a63039a295c33c8c7b12fa260c67388d1148e024c525823b14a635cc8e2423b803a298c01b80350d9a073452b8c7b1306234401985650b5608be3178079004d073600e8a63148e1bd452f86f90d9a00d4019803700f207343b986c9130623440498a4b1302294c2b2862f0b55024e2cc85bd05e9024651983551e1900762e38093146e1f5400e8a530aca1b3401a8031006600dc77f8f9b0122254433c8357124a2f1c52b8a330d921bdc52f8a470f4a1332049c5c70faa007452985650d9a00d401980371f360244340867914b6295c3f48a67106220940fe8a5f14d61bdc95b8a33069628ea048c7d91aae3bfa047c2df24b9023680f8ad880e3495c005406d8aba15c42e080db068a139c7dd90cd129a255445c82df05c23b9462f891511ea27442bd8cbb064e206401a87ed00d901be5ab805f16b101b64168b7701ba2d6c2f687830ef213dc2318e1480973b645a740498c12385a023c08d153e0244537808f1546017c54d878b14fe0dd40238c9b1515011e036806f009201c4023804b011a2a7c0478aa300be2a6c0498aa70fd24d8454187eb151e1594057c62f1aa1024e0468079153d023e0468a9f012229bc4c78a7f134e2a6c63185bb059a1bec1ba80790d9e17545538a83008a2a1c06e8a8b045e2a3c82e84a90c0218bc5498d6103aa0304539408d80e201bc036804b008e0124047935f0da222542f1809314f608eca228aa7068229dc16e8049009601b40378071008e023c9af808d03be0bfc0488a6f0fde1f9c9b08aa30cf62a0c461934d150e2a2c64b85d101a2236c192861b11da02040578a728477024c53d808d03be0d0453b82ff1b0e23d4541822793724a82049c7f30759023e44a85e301262a1c0488a6f0dee02341a082cd1962205c1138aa7011e3f6485381ff034e207a047c09114de089c5538a8301262a1c37b82cd196202340ef834114ee0bfc3aa85cf216a25a4545808f01b622145ca8a75064e4acc539422781262a1c0488a6f0dee0b3465888368127024453786f70bc60b346588227104a2a8c3a88092844f024453785e3154e2a0c2e487e7154651142af86f7059a32c41a082ff00e2) (ReplayFast.packedGroup 6 0x740474047808e2e3208bc01d008e045a3d4c047003a1ea2219c01d008e10ca4aec01d008e25724cec01d1339289600e804722e11c56023801d0e290876023801d04390ffe00e804707fd00f600e80470079286600e804717d90e76023839c88fb011c00e847c9423011c00e8ed4941b011c00e8ea093fb0074023940688d30074023846893cf00740238c3e93c700740238f84939b00740238fac8037011c00d4013803a011c00949a7808e00749e34991808e49c231ec01d008e18f24c7c04727a5252e0238fca91ef011c72948db803a3d4a160c0470581235600e88d48c77011c00e863a89fb011c00e84fc8807011c00e8402919f011c00e9150918700740238e22912b00740238a1090eb011c865486f803a3952435c047003a3e923d6c01d008e1eb2433c01d008e278a432c0471f25218e00e8e58909b011c767484b803a011c75d4847808e0074714460d808e183223dc01d008e11ea422c01d1095001e00e8006908300744204837803a011c71e47a5803a21123d1c01d173d1e8600e804717111e2e00e804710dd1d9e023801d10d510d600e804708691bfe00e804710c901d600e804700e91b8e023884c8ca7011c4334057808e015a2f1c04710c5167e0238ba48aeb011c6864523808e391a27bc01d008e332a264c047171d125645c87da8843418c023801d0c5e12a433c8aad037a27dc6a680410b8a1ea437e8ff31b2e3e94806848308f20b6c4b788bb0f42125410943b58dea0a7e3b091008533209c01341fd895216f46b041498dc20382087cb63167e19e40fe40dfa0722d945a08299286e1a6a04ac71b0a16043a001c1cb039e071c00c809501be000c85590bd0fde052450c8303053e1924332837b896a16c2181c0870f1e155c8b9414981be025400190ab0c9242f40e581a7039e071c0d78303053e15642ab806b09920ed43388149028e0dea1dad0ab0fe61fc42dd85d123ee0ed466187d9135e26b46738b950842461a264d127233a0044231c79114c10a7e380829e86831f1c88d82ce8607025400190bd2156037c3f986490396069c0e781c712d21d9c7ce8559234a19cc0c792d3224e0dea001c0950682037c04a81cb039e071c0d781910fd238b43f587e70fda1e7c38091f726ba1c74a2a8ff9099200747fc91f71c5a287c5ac8ac116c62c2459f93c3165e000c34c855f1b1e128c020896f12ee17fc7a982f7126a1482001ce2d16c62de45b5869900061b120fec55f03f9037e04a81cb039e071c0d780df0606118c85587e91c5a1fac38091f726ba1c7427b928109931324062c361018913de5ac8b4d16f22cfc5b58b2f0ef2268a264c7d9135e339c34c90ae88c71f9c3f887f301be20441368095039e071c0d781910fde118c1dacb771dd20ed2231ce2d1ef6118c41985231b9e108458b8ab127ba2c444f8896f12ee2efca2388a918ea271c19c93291009118e023801d163e2d6c5618a2316ca2d045a7912b16162db41ae8def0cfa0b944d789b519ce24546388bc704d64ebc69c884708fe3eb44228e230c06252c2f74421906603c21dacb1d16ee2c241d08ac116c62ddc5b5939f19a64c32181c095068242f206fc09501be0c0c1a0c7e724690c0e06f87e90fd6072c85a8095034e073c0e380190fce1fb488983050eae203c181834106970ccc759832e86830d041a58b59169a2bcc5848b79075b1594882434b905a2bdc9dc8b0d16ce2dbc8548ac4868328d458e4305a16a3a4485b42a38696163206fc1c7012a06bc0e781a7215642f406f834123ee1e7c3f887ef060a2dac5a682a3165d0c1604a90ab217a1fbc0e381af039e069c06f834110662cc45b68b4f0b860c121a0cac110662b0a182c047003a1fc43f781cf1c5a1fcc0e391f70f3e06bc0c8835b0546322c41987d916b62d9458589af136a26b42b2934d19ce31c45e384c705ca3fa44238305249d0a8e00e804716b22d8c5bb930d19ce257206fd1f70fe22c744ff8b15162e2ac458f8b13161e15942e180df15c61fbc58c80f1288e25bc19c84c70666034466d40df808e00742e184a92536037a04ac1cb034e073c0e3801900f2009c15190b123ee0eb41a0809526920bfca0a8f8310522c5458b8b99161e18bc33c88151f41025603c82a323ee009c0d785d50fc2328419c830726de0ed43fb80ff012a2c5c587908f162227c433c85cb1b4102564148b5b15862d945a081e90cf2157c04a43418032073c03c81c703960a8c85883ad004e06bc1a085d50fc2328419c830726de0ed421089f110522b0c5b28b31168207a402094370409108671691f7084220a444983af19de423c6e98b1088432d6c5b28b311682157ca1b85cb1b1d0ed685a8fa2868300640e78079038e0a8c85883ad004e069c17f8340875b03748e285d706974b6424b4341a69238b48fb94151f0620a44498b1521a62c6217fcc031d663db2151c079004e017c3f687eb01fe0a8c62586ff26e23614a0a8a5d0aea2e64417822e8547017c11dc6ff171508be55f8b570b8a159431793ce83fb2c2458e8ac126462bca0dcd26f161103c658b8ab1261a2c62049d2d31f7249b2048c7d50fb21b8c55f867d16c100de5ab8601167900d632381b8806717f49ed40318b96030478b401d806e0bfc00e8a4f012600dc3668e51149600d401880330fbe1f7452383390b761b8451992f52736)) (q (ReplayFast.packedGroup 6 0x16d4315849f0296274c40c90b1186e20d43fb924082972b0c5988b730db201e498a809d18e22f1c364920303d2052c57a86af1f8e06bc18f41b388ea0d0c0688f5a813b2dcc598807916f6288c2e9816b0e4e2b0c3788fcd18623d4456e8a2913022bd495e8f9909222fa498a803103d20b5402080d101d227a453a809d036623c44778c71178e2744108920f0d920acc3fb89fd24822ede31a881894ef11d453b4ba990b205aa0d3c1a703f52c562af8cd088df11bc35447538ea632ca464c8c90f41299605d80c314b9298e3b38a7e86334c944be831918f513a625984e889132c3c4168b32800f1f3c16c82db0d36001c24447d596b22c54211882d16b61f9c5ae43ed80f200c20d6c9c317fa25b2037c2b514ad00c663e80270faa06b40378b5b23fe06b4018877316a60fb459b8a6315a63f3467683711b8a16ec593867901f5298e67480ff0faa06b40378b5b074e0b5c5d48ab90ee62d4c1f68b37164e0d5474b43ed8faa01bc5ad8ce901fe009c5d48ab90ee62d4c8738f5115a62bac1d38cee835b00c4013877316a61e7c4178bb7162a1fa45aa867b035a3f3467690e706e216ec59b8dc501f62c9a0d6c7e916aa33a407f8ba915721dcc5a98ad305ae213c3c9897911d206b42eb85d51b8906b65d48ab90ee62d4c0de87e106720bf40588f0524e500c63b98b5307da00c48738b37164e121467685bb1f9a37145a28c070d9a0dc45d48ab90cf2409c68b89208063298c5ad83ed19d203fc5d48ab90ee62d4c56981ad05ae23b453288e5177e0d546868b3700622c9a686cce901fe009c5d48ab91ea23b0a532ca6316b633a407f8ba915721dcc6b28b5294c70fb41cc8ce901fe2ea455c877316a61f5403783cd0fd22b4c5aa81bd109e25e44748a6487db0fb4531802699e70d9ca3b8bb099df19e419ec33d25e50ade3e385570ab20adc0084ce98fee1fb45d48773287633a45698cef162a0dc41db90e71f9a33b41868dc50b7602c4a194cef8fda297c5ad4ce98fda2d545ad802723fe1dcc5a987ed16b62ea455c8c7d12da25bc5fb80271b26223457581df06d6435a63ecba915721dcc36a8b5297532ea458a8c7d0faa01bc66ac079105e009a5d4cc7d00be1f540378ba9166e1dcc5a983750fc21fa45aa8c77164e1c7c82b902298fb01e40138b5b104e2d5c63e8b450baa318c8ff4c7d964e2ea459b8079004e2d6c3b9905d16a52ea603c80270bae1f843ee83750df62ea458a43ed87da009a5d4c82f16ad298e58a87d514c51dce03c80270ee62c543ea8ba914c62d6a5d4c079004e47fc3b9c07917522d5c37a8c0715a610ac69b8df715721f545938773208239445a24ba98faa1dcc8738ad31bee1e7c0138ab917522bac16a833d18fa03fc1fa8ce898fb2b4c6fb8ab906aa2ea457581e90faa2c9c3b990410bae2d14a0f8be901a21fdc53a93bb16a92ea63ea8f510ee72c9c5ac8df70ee63f345cb83711afe2ae46e28b450d6e2bac94c800b214649b45d48bb68ee72b4c5938b591bee2ae43708b37004e10ac93983550082172c66a8dc5168a12a48208aeb1a6e0dac5ab877318fa435c62c81df01a239743644c7d96ae03fc63e87e9176d33565698b591bee2ae41aa8cd515a603fc16b802715723f1c5c58aeb0dea0fd45ab8ce9848a3c245db4cd596b21fb45c586f5176d334e3c588b703e1332e8ca916e94d329a424980808f37019c249879b1952165265dd455289532be2548956992308d4119821c991f428c03e4c6da13e05bc0b683308f7b171406d88110fc20ce41ba91eb11e6316c46881071a9e01043de4c3f87ea0912615cc6d1a69150e2a190ba9843021404184b5003207fa600c0cf00152f4e28a8f1d08492dfe5e984de848b09145bf4877a7be21da5f6c07d0b212f8e184859497bf124c4414bd5846e230a293c52715612f4e48c87a09527124c5494bcf8dc22c92293cb0f0de22c6a28fc5270a3e1332356c3650d592e9ea05918e974b127c2d8492b883a24aa475c5d111d52e7e4618394973b1c0c3584b9983be37925c7c0c925b601aa5c6c5b501a238c25c4c3870d512a9e1eb86ae9547124c28d4a9f846a08dc2194a9b84f600640ed4a978ba22d3a03fcc7700fd2a4e3a986b0951f071c0794a8b8b8e2d1a03fc07f16d529ae199833103be29aa543c41110452a0e0dc88a894ff1cbc396857494f7384456092eb15e50c764d684c7136a2f1c18e85a694ef190c5b64a738f4a1e2a537cad10aca2b4a535c3e1146d294e56886b7159928ee1008a5318de28ea169cbf7172a0b4a533c20f0422098446a4a63905e01ba1f6c3ed1629297e414802694bb1e8c2ba4a43956a2cd459186b78dc2290a1f6c82916b501b61a280db07da18bc7e98fbb129a255445c8829105e1f3c16f8ce718be23d44e8806d19760c9c40c85ff0c061adc52e8a5b165a017c5984a5d96c2017c5b24a5b890a2fd434b82671321295e3b3857492472adc3de8aab1566248c6a587da94a728fc5614a4f95a22b4c52c8acc94971f3c3e882d515a22b4c5668aab20d218bc523c6e11f41290e25481e901b617141a48dbd1f3625543e78ff08d9f1bec1b986ce947f2d3c598904115b928ee0138bb7146607a40139335104e18bc2b28b2d22d217148508815138128de6b7809694672afc4138ac29457036c1a48326811f472c41491d0803b) (ReplayFast.packedGroup 6 0x245c55a897d06ea1f842ea85a0807301e43f580310abe1a2c02f87e918ee009c0578b2d159a2cac01c82d70cf608ec3c98ab28477280c2af83750fc216ec4d0889f139e26342f340af80f21fac018855f0d16017c3f48c77090a172c11d83750fbe38b436680af0182179211dc0790fd600c4345805f0fd231dc11d868b1826157c8c980af05ae4cbc55e871f1c0d02be2e5855f0d1627cc56b8e9320be34747038c6112de0b9405f8430813b1fac58780ff00f2017c01880af0fd22c6415c8b1727361a9c293908f1622172c3508cc3119a0272350c079004e32842ea8caf162518460eb8a208bcf1c4438984d909b6135411a82370466179c454893f0c22167c30194528c23212c3d0863520d9179e17283891082206431a87a088632f6c45487110e260b8c216c4db09aa10b215cc7e91632017c63b8079006227fc58d8b0f004e1a2c372871f0cf60ae48478b112782172c630896f016a02fc5ed876d17c2136c26a8237085b08cc52e42b98fd22c6433d868b00be2c3c03c80270a6a175c5898ca10aca18bc2e28d1115c502be03c803100be2c6c58780ff15960b5c3f48c7716320ae4057868b0dca1c7c33d82d1162214d430e85d7162616342b284751ee502be58c805f01fe2b2c03c80311636009c58b831f211e2c4406085cb085a2e2c0578b12885b2c5c58c8c7715960b5c58d8079004e1b3437c90451c3a2ac434089a51342127c0208c4b110e041c2ea8d7c863f30c430e85d7101e1a842c642b981fe2b2c16b8b0f00f2009c02f83991b720ae458b831f16223d1461885d71d3e1b347f5858d0b221a040a68ca9134a1dc4625431f962e03fc56582d70abe0c7c46f868127690c9e420884b10310c7e49e8edb25ea2ac215ccacb00be2c6c587868b0dca1c7c33d82b905a3157c67c42b996223d142eb85910457053404d89ba840b2f6c45485e70ed9027658c8b1b15c62ac416e824480db273c48a89d11286180c2be81310bdd012e1688b4100f201b4018855f00960274a1b8b3116ca2dec51180450b96081456e8fc1265e03042bf893f128a25245fb8bbf107e0c9c9aa86790da6241416c82db035e06fc17682e9161608ac0ef887f18f61b0c5b984a30f0a378c42089fd163e235c0c183ef057210f2115c36d0456435c37d816a840b01e4036803116f62cc41688b410b96012c04e8b650da60d9ca1b855f0cf2345c4a6805d0d662d3a036c2d101b9012e598804b1586081457a82d10baa2d3c8aa86b6809708142dd8af5013a0b445a08b3116ca01e45bd80dd0cf21b4c018855f0baa2d3c917804b00da347c6e69314840b2bd404e82d1168250dc5988b6500f2172c18f8b1f21fa0d1406e86790da600c42af843105c210b402081e9040a18440c287ad0bfe15ec66889450a02470a308cfcf0946247c5fb8d76885b02741688b41286e2bd459885cb085a2b7418f8ac3186a05aa218c09d05a22d04a1b8b310b9610b403c80dd0062157c5b286d30cf20d145bd8a23064e245c90b88a9017e23b42ff896f1fba37240f68a5a885b0b442168b4080db0b445a080790062157c58f8b310b962dec04e94370b3212a435b862f0c2201b218fd0a5063d10b606082d5064f01e41688b41013a2d9406e86790062157c792431f966202745b282d1168233b45618ef315b90b4618f8b3105a2174c3ee86fb013a2cc41688079085a367421b861b084a127c87e8b650da62bd433c8b7b15860d240f4843105ba2c2c3fb8d772396261451b88f50c56395c193443797a610da218c42d15ea07a41a48b3105a2367404e8b650cf201e45bd8b1f1fba186c4788425178e127c6bb42d1885a2bd404e8b650cf22d3c2188ac305a21ada218c90f063d10b604e8b650cf201e418f879f16f6288ca3b8fd515ba48445988c11158601042168b4f245e171437e847508f2120c8e28031009615944358d971f42247c16c82db0f0613344208b86885b0c7c7ea8ac3013a2d946088b311ea22c7ca3b921115ba175c03c8b7b283e11d496c89631e3a25bc4bc85b118ae0e14474862b19e226cc58587f7239610c440c431f80f242c42eb87e106ea2b0c61886cd21ce2b747a88af5013a2d9498a81a08567061c37f88a68367015c49d41a18cf210b4406412da16a165a04ec1b3163e01e45bd809d025a43f418f8db522aa03740229369267e1a8a096c1b3025a36d40b5412d8e4e01e45bd81b30566490c04e922f169e2cc45a080dd0b7a00c40d088b92162274437a812d0ed250f2393c07916f602745a78b3116da472c340831f1b6a4bd48aa80dd1586012c523431f836605aa159c1b3056616ec5d442b3813a2d3c03c87f9006215945bd922f03662cc40d0894d2162317c97a86f51b6a2b0c6c286e124ce32bc53b41b380f202740d98df715860acc37a831f16823d448738a3b15e90c7e03c82b30dea4c545988df715861b8404e922f03662dec0258b4f253a254445c8bc713a2206436483e103be07a457a836b1eda0cd456e804101820d540688f26856737dc561809d180e306c51f8af4836703740a5c981186102766d285d500f2027439390b0813b175404e8ced02d502765988ac3008201e404e8b410b96175456e83550182052c0688107110a2e548588c37281e2bd20a5c09d1682175459885cb00f20374018855f1586010456e8355018206cc98a8b7b0b66)))) (q (q (q (ReplayFast.packedGroup 6 0x24545e385ed28ba147c26f82998f4a24b2147c23b0ae607f403c8027105215c406e83ed0c021ff48b38b0f2692190c31784a908ea36c211dc03903fa01e401385d51f9a21648b340398ae207f406e8079004e209c11d86f50df21fdc01c423b83fa0c4c2b880dd07da180403c80270fbe1f7435486ab067216ec2ea8475035e44fc49f8949098e23a43fb80ff17f6293a0fec70504760a3c024c2991f9a33b41b88079004e15c406e83ed27ee18040248b29157632344cf86b703fa2bb405891e115020d2a024c57101ba0fb430082991f9a4fdc03c8c070d9a33b42dd8371004e0acc5018ab319120c7c4b78977057231d4024431f8cf218043fe8eb914e20ae449f94390af602c405a80bf139a06444de42b98c5e19e45fb84c7122621ac89d927d1a4a17b42568b7e856715c406e83ed0c023f349fb807919da16ec0138485227e25145df905d156e121460386cd19da16ec7e6837100f2009c82e8679242e258c07d81af076e33cc757429980f2009c41488270ffa15c458789ff162e2ac411784850dda010406e908f13e219e46c78cd11e46416c0d78739124233cc2908fcf15c6007449c428f8ae201e40138827047603741f686010abe47dc414828f13e62b345658ad5258e2aac82e84850b9601047588cd120b63f1c39c89211cea14844ce8934851f08ec2b880dd07da0a3c3288abb06aa183a147c57101ba0fb42af8679051e2acc1aa81bd053231744e5429985ae14e2147c57101ba0fb42af80c10b96241429c423b80f601e401388290ae203741f6855f0c0208ec1b6837515c62b2c5878b17045e45e211dc07b00f2009c41487fd0476378c37d8b0f162e1f9482e85d5269108ee03c8027104e2cb45b0905d19364cd203dc079004e209c3fe83731b5a1f845968b610baa417403d422f8b962c3a10ecdad19e6069c60182ff24ad081603494348347053c33b4165890a1bb4522402f8c0200ba09cc07926c502be03c8298813b244c79e406d8ffa2a5201ccad91eae0d5455f403181822b32017c0dd07d9007e00f8cd5007201e400f802f01fe012c02f8ad9165a1fa43f58b69006201b459e855f013a17543f08ca106720dcc5788d45157d027602f85cb0fd600c42af8027169618bc8668af120c23612036c7eb00be2cb403c80270c3a175c6c887e119422d2c1b9822f15e100e601780ff003e10ac0258079004e017c17382d7073601b43f5877319aa2cb41a88039186218742eb87e9063e1b3437c858d1fd63a7c5b48591157e02c40a680410d020bec65487a90ee22d2a01cc35114360e6c16b83e9167a1a3401c855f0182172c46f88e71ece315c6168c7523e20e342bf8113022a177c0d184771032210414787830f4101b600f8079004e20bc036408d98862aca036c01f005e03fc1cd82d700f2009c1f4804b0fd201e402f8b61004e31dc3f58b69006219ec01c853516961594317906c80732cf4346855f18b900be3f6804a803f012c3f6804b013a007c2ea87e106ea0ce407f802f00723f1c8278b8b0d9a01e43f580310fd2009c02f806d015e25040468af115de2b1c5728aad134203042e58041208a221c6c0408d98ee01e401383f5011a059424f813916d22afc8928b2c8273030409c41658baa01e401390730b6a18ac068885b103104e62ea8139157a2cac02087e303d2172c615413980f2009c340904520da127c69e40af8abe2cec57392471e92091459e406d8c3a367200fc04b01fe0274017803900f21fac01887e9004e017c00f87d10aca37145a38f511bee01b200fc04b01fe0274017803900f21fac0188027003e413c0578ad516522d1c576833f23d6036c2e28d40815f01e43f5803100be1fa463b80271bee01b43178ddf02720fd440c89d112fe02bc6a6919682732bbc6a88ae4815f01e401387eb006218bc6fb88ef11723adc2dd85c12362187418f8bdf0b1901b65688b4916962ba455b8d4d187d007e02580ff013a00bc01c80790fd61fa402f8c3706d6306c7a885bb0d9a02bc6fb801f164a2b445a48b4b259e2cd455b804101820d543409045134222a4253888712fa237c1048107229239b40ab82b2803f1b340188c77004e18bc0b2916d19260b5c00f8a0316562acc340904513424cdc83684af129a25f41fb8e711dde10ca00fc13905ae0d5400f806c827332bc55e406d8c5e04e440c89d500da03547804139818218bc1f083f707f20cc40688fd31e4e349c4a6804107460e941c08383157a087476f406d81822744036894311c622e47c4927709022862057c04b18361b3461b85bb00f21fac01887e9015e009a01cc0790fd600c43f4802721ce33b46038fcd0b761b346e28039015f2ca45a38caf16bd00e61b88ced00be37dc5d58667031a1d749ed402f805e439c3f58fcd1b8a301c3668ced0b760f341b8868b0fd2017c09c868b164a39dc07d8b34805f1a2c03c87eb00621fa401380ff00be00bc61885350c3a175c7a886cd0b1a1f84827859108ea0ce41ba80b119b200e45378ad10f7a2b1a01cc05f18ee1fac01c85650c5e02bc33d87bd15dd02be3458f7320da0fd495c403996922d2c55b81bd1cb6213a017c68b00f21fac018805f0fd231dc01380ff00722cf45678b3b164600bc37282d70cf602bc6e285d51f8e1f84923837525461a644b78c57040a2062057c7e9167619ec02f8b3d0f26) (ReplayFast.packedGroup 6 0x14e634287a48a570fb42e68b588a4f0fb44188b588747103422c437380ce17443a540f98fe22bac3f78aef0b760db45798ae50ba22ba483183730f3e03e41d184c7093a1a043be819d898e34845fb86dd09521b1c454819d19a63574624801287471e7c3f8906315d201145728aeb06da2bcc4b789ad123e1b74254868122961df43bd8ac70fce2bd41d18d5d0fb22ab419c81cd059a2bb481c81af044a077c7f98f9b0c62139e07e84fc81f317445748ae50fde2bbc1b68af301f225440accbc709bd03e61b985d115d22b943f78aef0b760db4579852b0a72149c27387f120c62ba45728aeb06da2bcc4d68eb70dba336c26f862b13061f9c57a83a30c0e1f64928815901f203d45708111075621ca29cc7f115d22b94575836d15e6135434084df12fa1f9c4c48af50e5a1c42295c7f120c62ba4572836d15e63adc34084df0c5625f43f3898915ea0e8c397925102b21c4c1198ae08a4f1fc457585bb06da2bcc2e88ae906e61e7c8318ae513ee015c49d8527135a247c36e84a919b630742a884cd01fa1f621d1c36d07462bca293c5d115d22b943f78aef06da2bcc273cbf709bf1b746c44467922e0b94218437386da2bcc57887e706e5108633d934c874720cc57143818cf231ec1498cd286e720c457a436d8746007c1b984670ffa3784572836d10a22bb44138381155a1b548738ac70fea2bac21b842115d110de21b8d9c88cf126c57a836d08ce36d4578449b8ffa007a233c827074701e457b438388f21a5a1c0c36d003e01e42eb90810ffa4daa1b9cae3003e01e47c7436d95ce0dae017801e865327f46bb431f943e2b6c1d38805138a26fc4558c2d0ad615b41c78f9f022608dc512431399022cfa177c8051cfe1fc477442d1981621ba15cd0070bc50ace2ab8559256243cc436816f031a22049fc4259859a0d649398b37164e155c2ac88830476447c2fe866908b2445c575914b05aa26bc5938b3718be33ac71389cb16a606bc026423b8b921c743a2875116aa2d4c374867b20361f62117c3611cd100e601c801e83fb0b143d990c282c7442c95b41598816430c3c7801103164c9c33990b50c360b2c781410391d22fea078c4d50bfe17b2046c3630ab2155c88b918a81134cb4510407b8dee0b349bd8fd8806f01e4013916700f601e4013803913fe00dc2eb8db51faa2c5c5588b0f23ee06f4020808d01122c64078877912de315c5fb881917061b143158ba5162502262eb87e1067206f433c8079004e1fd43fb83ed01fe022416b89c3117a25f446f820f1dea44ec61688a903c620dc8cc408d80f2009c08188150119040e7ea8b0f1562175c02087e1067236d458b81bd0cf21e7c03c8027075e1cec3fb80ff01120fdc1fc88bd12fa084c77a88d4811b3f545878ab10bae01043f083391b6a2c5c0de8679062a01e401389ff118225bc4bb897917ee2f6c62d838511d22e0c77a8eef0d8244ec10989c3201a2c4c24f84a307fe03fc92f816302b21fdc1f68103163202cc5ee87330f46135412c857480f701e40138039006e175c571807b1562119c6da8b1723ee33bc400852b102a068203dc0370bae01e4013908122cd01260ef8f9a807301e452f403780f2009c980802f80f2009c414802f161e08ec58b8039075e1ff42b880dd211e27c41178cd0805f00e411d83af00f2009c413857105a200bc06e807b1bc600dc98f402f85a208ec189802f009215745928c8d05662b42024c02f062616ec1688039047601e401393e507da180404681fd180e1b3402482b924522aec57686b7168d0ae65598c8915ca18bc10ec4e709362542024c23b009107f65668ad515ae2aac3769228811b0fb4300802f05a200e411d83af0ae243041b582d1047615c40fe821d010e10340fc9257258900be2b8802f0ae20b44189823b05ce0ca47588079004e16ec01c83af0ffa0c7c4e2880501ba0fb4317808d05aa0bb417782b92872306c49f89450d9a131c5df8bf31dc502362b887fd007208ec1d780dd07da38b404643298ae24f4218fc9430ae23e04758431385a200e411d83af0ffa15c467693e507da180471691f7218230dc18942d18ae203747e6803904760ebc1f6855f0c020b445668dd315a90b4601c823b075e01e401388270ffa0b42189c55f0ae20c4c32890ad018222a449f94388627157c2b88e7505aa43445f58ab285a30fb47e685d51c5a0c4c1ba8de30fca2cb45b086cd05a10c4e71683ed0abe3f342b8808d05aa3f1c15cce75215902362af8571115203044b7893f28721944460808c847700e403c8027104e15c43fe823b0baa21643f087dd22ce484c5b4836b06e20dd436680dd0d022bc456c8a3307da203416a855f134225f211dc03900f2009c41487fd04762c3c58c93490b7a15742b880dd07da27c42548caf0c5e358437080c106522ac211dc03900f2009c2b88df701ba0fb49fb81fd10b22e5c75485bb04762b4455b8b4915d24bec3408bcf1a3508ee9fb862f1d6e25344a88c5f178e402c018828f095208ea147c0c115ad08ee36289a10dc2292c55641fd8ae203749fb8079266a15cc03c8027104e00e45b4857101ba31bc8b4895707d900e603c8027104e1ff42b8870503fa03741f6855f0c0200e49cd823b0ae60a3c5cb8b2d143628cc6379335008245a4317805d10d635846d8894d12a2247c05a848108ee)) (q (ReplayFast.packedGroup 6 0xa74068832b196a2ae40208107016240bc939432b8556445c19580350a7616c42179209101d0a762dc8337055600d211dce3113d6034c264422780e22b4c1f68b5922960fb45ac807115a626bc04f8b01104a15ca0fec07b07da2d643f487890a562d6a03dc22704762d5c1bb841500f62ae414e8b5b07da2d6436f81fd08462c9a0fec1fd044e08ec5ab8377053a2d6c0388ad307da2d644d7809f160220945ae8823218648f43318a1c83fb0fb45ac829d16b6089c11d8b5706ee10543b0818d08b207f42954415853a2d6c113807115a60fb45ac8b53082a2c9c21189af013e20946d9444582460cda20ac3ed16b21ba45934377853a2d6c11d8b57044e01c456983770ab22c9c86f8b01013e26bc20a842388460fb45ac87d9104a170c5ae8a611689105659383ed0dba2d621bbc399053a2d6c211823b16ae089c1f68b5900e22b4c1bb871d00b210545a98761031a0eec33b8b010b76027c4d788250fb22d7436681fd0f91105611d8b57053a2d6c21183ed16b201c45698a0f082a2ae416687c9164e173c36687d9104a26bc33c8b5d19ce32746758a851a8e04946808805037e2bac30682d51bd5105614e8b5b0846089c1f68b5900e22b4c37581bd104a2d745308b45150a26bc5c8437784762d5c14e8b5b044e0fb45ac87c7058a430c295429d84762d5c113833b06ee2d4c78487510fda36fc580829d110615643e3844b058a431401a8ab907da2d6408d8a3915d50a763a8829d0c850dde113823b16ae0cec1bb8415053a198c3df8458882b0ddc11d8b57044e0fb45ac807115a60224407871d0e8a28545aa818d0cf6115c22c867706720b342dd8ab9082719f437581bd17090dde11d8b5707da2d640388ad307320ef44418b010c4215643ab87c30f8e1b34166844f157219dc1ab81bd0b76303a19dc33b110618842ac87570ce6113c3e3433b84b20a7450a87bf1bb50a762ac9087223e1f048c142598112203c4b28a148477149c5ad83ed16b220ac862422787da2d640388ad306b20fb45ac829d16ba111414e8b5d044e0f841f68b59047609645ab87c70f9202243a28a150d9a2d540c689650cee18ac2dd87d9120226b212cc29d06ee2d7211dc29d16ba0f841f68b590676445c5758407160208ec44185590d1908ee0388ad305aa0fb45ac8a0f04b20ddc5ab823b164e15c43f4881728962d545a9871d142a19ec37485cf025e1f644d789ad19ce38645ca8a450f32081c5de848308f2015c069856e84b31884289880e84772cdc0388ad305aa0fb45ac8b270476172484386cd0fb226b45ca8bbb04b22ae2203c4071fad0cee1f68b590aae1a3214ec22707c21044205841508264ce458080110fce2bac1f68b5900e22b4c5ad833b11da26bc10380d1053a183c65c87c90d9a1f642dd86750cda06344f68519192e18a214ec3ed16b2155c4188b56844f0fb45ac829d044e1b8c20a80110aae1b965ab87e70dc91b8e5ae822707da2d6435987c10f7e421c222422787da2d641138b570dc61b964188b5a8dc74314359c37716ad183e2938b56844f1124220829d07da2d641668ab9044e4ce45ae860f16a61114321c0890ea2203a307c3ed16b201c456981bd0dd620945ad8089101e19dc38e87450b762d5433e867b170911164128b5a844f0b3455c8449088a0fb45ac807115a619d4339842f16b6089c295c82516b9089e1f08a8708162bac5808d9f013e23b45dd40718c1e2d5c1f68b5900e220945ae816315d6108c11387690f221e243c7933916aa003c00886810316305455c86df101a2f1c4da87d90b7619d42ac87b921e63d0a113c60f16ae0fb45ac8071104a2d740b18aeb08461b8c20a84130d464ce411386b311ea26e429582cd08922ae433a86df1fd914ae1f68b5900e220945ae84132672183c5ab84150d46108c3fe86430f8e1f642dd852b0cda482c59b861f00b2067c18542278c1e2d5c1f68b5900e220945ae86e3082a1a8c0b18aeb084607a455c82cd0c861f1c593871d0dca23d411346e58c1e2d5c1f68b5900e220945ae816315d607a455c81cd16a619e4593840b16020b74007851d07c2108c507832301a21b945a28c97166e035c24288751ee51b964a585c30952159c18ec31d0fb11b8e3078b5707da2d64038882516ba058c57584231046430c530862b058a2d1432185c70fb226b426387db164d1ace1f0840b1c1e2c02351c5570ab20044879925108260b1494846a1859a0dbc22a46518e72167a321c6cd0c1e2d5c1f68b590f922c9c379804505662ae2307c3ed16b220c4038437787da20ac5ac407196b601c435e8aeb0fd22d541f68b59079a1fb48628b010c860c2a038cb5b0ca20f341f68b59218a0ddc4078f37144207440e5882b16ae183c575836300e10dde86283ed16b21a3413d8651100e0ddc3078a152012022c575818d06c602348a0834b006a2592307c7e916aa0fb45ac87ed218a2c043078377879a21b40e883768ca31fa45aa83ed16b2431432881d714424f6c3a8868d90562d5a328c7ed16020f341f68b590d7a0c2c575864386de183e08d8ab88bcb01ac510873c8bbf1b8c45345a18102186c0468f410cda16842218a8d0b9730f45f645c1861216422d0c081059a115488b859d2519108e2d083ed16b220c4412842316ae2d740b1834d15d5168656983ed06b22d622b9c37f1b65) (ReplayFast.packedGroup 6 0x339c62f8bc700f2107c530900f0ed2077c8ca407996621b742e78af501ba1fbc5b686810fe62c2c3f880590f3e03fc20e892b0f1e155c03c8d330dee17445b28b4101be12142af81af0afe35b456e80b1243d03fe53082f50f22004206ec64906d20b342088cdd24a20bd4613407995ea1fbc5b686810fe62c2c3f88059163e0d7c03c8a61083a107c49585571a661f0c2dd85d10e3a2d04598855f0dba1f644d789ad19ce35b46808add16ca07548774079963e0d7c3f78b6d0fe20164025cb4f0aca171c3408b31245e1b743ec89b5135a2f1c26384df052612740ce40378b9a15ec2be80bf139900be0048a1f16122dac08a81110ab5007e16e8f8d1511002601b800921ce007a013c62714a9007e01b80090352012c07f8079003e3f340178b3501ba2ad4013836d273a0b748fa8349064623cc4689394804f04fc00480dd003e00bc01b8079004e301c1b8852724ae1bd4883413f801200dc7e6837115020bfa06ec01f005e1ff401b80791b9a04fa057cad9035a2da2004c0af01ba052c6da80af01ba30c405780dd04de184c004426f9b6e02ba004c0af01ba1fac2c8858d001224c43fa8f9d0135052e0a587f5015d052e05780dd02961d7c61840af84de175401b836b050602bc59e885918c647dc16840af815e007a168c36b009603fc00f8acf013e22f41d382d700f2009c01b8059035210ac59e885918c6376459c8ab51a5e4a8c020835519de237c10789a906da22a40f18eab05a21672141c01f00f2009c2ea8037009603fc6518e511ea2367419c941f06da413c30d8bd309222fa41fa91cd01a20c8c41388ed013e2b62137c36b00b206a401b804b01fe01e4013826f15a22b3c537862f1ea2175c1b690a50b8a0fd49e7892284df016403c802706d609bc02580ff003e027c4a68a59035109be02580ff003e027c4768079004e00dc59a8f510bae0db43f083f5067e438a0d4c1a906d62c8a11cc3f3099106a603c802703522c9401b804b01fe007c7a88fcd06da413c5668ca307ea027c1ba88ed1b922aca0d4c037009603fc03c801f1ea2439c2eb802706da1f848278acd07ea0ce404f8ffe8343159434688ab01b2262c09c416b8fe2016209cc71319221c4201cc113072100de02580ff00f2007c3fe802f007205ac5888db5121e175c01b8b1715622c3c3f08acb0cf20ce41b3836d119a0b745dd939711e236745e3861b1aee127c212404b8272007c01b802f0096321c6e3404b8ff2016400f8139035230c436685d700f2012c3fb864306da08e42b28ab725f606845a386f5266908e609c81a918621b3403c80270c860db416a804b0fee08e4716889f178e49e46c9917a8473007c09c81a918621ff403c80270c860db4173804b0dea28ec51941a9803e00bc321836d009603740d4413980f2009c00f864300961fdc1b68827027208e456b8ad90d02373454e8aab0fa2294a11cc01f005e190c025836d21ce03746e381a99b8a290a09cc079004e007c413802f0072190c02587f706da2c6c5898b1915962c4434086cf161e2ac49cb87d10d6d023e0d4826e80bf232411c404b8272017c025802f0a6a0ed40478437156a2ce436a8282886f023c09c805f00961fcc0138829076a394421b86cd05062c5a047c13900be012c01787f3004e1fdc047843723dd0a0e09c805f00961fcc0138829005e14d43fb864306da0a0c59d8ab51622364c7e6897d17362b3a141c13900be012c3f9802710521fdc1da83af0f3e14d4716864306da0dfc6518339086e2c6455888931b2607a44be898519ce26241c280410d3226ac3898211036a0a0c15d8e3917cd10de1da8643086d04e609c807921c2007a09cc5d50936012c017813900f204fa09cc3b50fee012c63b85350c860db403c8c3121ce009c09c86cd1466209c0d08b608a6b0ed430785d3210214d21dac3b500f2007c2ea8027005e216488343b58ba61acc248859313ca026c3f683b521ce05aa359c6430dc61acc074808502f612d487846e38ba61acc93685910c3e1acc936924d00d643fc35980d11092394436686f50fda1fcc65183390c86009c02587f706da41f4519882703d22a8496446b38ba63a322cec8d91df9146628c859c8d1b159497e85a48a1314242ca46438fe6007c01388290c863d442eb8ca1006e2b2a321c7f700f2126c0258643004e00bc4148fc71621190e013849b009600bc59d80dd00b2371459a88291622306c61b86cd0b7632bc591460f8936012c0178dc700722c42306c2d7022622ac96f457381fe2c222b7c02716f1156e26d84d514b914ae164827e8a4f0ccc540800a8a270a6426e44238ab6169a20ac2db0f490fb61db8311061a0dbc0ed437786c60cba14ecd050da20ce44709194844f22c40e1407b8b9e30a2038c7371f45016602c83ed0fa901660388b5d00b20fb43728b5880e31acc02cc07b00e205f402c8b5a82fb1ec43d98757142a220c311818d08b219cc155817d0a8e004202cc07b00e21ecc1f68b59104a2d743c8878f2672004439a80591e8501c60388b2683fb37c488f407187da2d6436e81fd16aa0fb45ac807115a6089c5ad87e70fda2d74580829d22950cae166883c853b1a0403d876900e22b4c1f68b59136a26b44db8bc7172a316c6c491950d8a3bd45a2849f09460d640ef807115a60b5c03d83ed16b2283c2e7823b15d6))) (q (q (ReplayFast.packedGroup 6 0x15144f8cdbf0bb127b61da859d067e38c247ec3f50e5a1cbc4a587ff11f927a62ce871d0e021d7c34787e70c3a512c3f6856f0fd615cc0dc83f500ee447c1e68559076a0cfc1c584250ba251d42c68f550cd901de3f685730fd61f9c2b7944b0c3a16742ea89d500ee16324eac5bb0ba20eb61d6842480ef1fb430e8591016201dc24bc24d188101de2b983990b3a0ed42fc8db900ee248c24b88df0aca11b45ca8b8d084927364958822819b49444a08011224e039c06649bb822225ae0898a62925f10d4023892f12d5269e1fa8da6851b07a4972405f851a017a4cfc4910d5126763f9857293331c9439185749323015c4c9874093031b346c9495d89262f8c51e409d813a24fa4abc235046e011a47ec77f0e1217c447e8393071a0444423494b903241b44e7856b11f20e3c5ea838c912b06e48374077876a16742fc807690ab21bc2f1481d8f1215ba2f8c77f0f021c1c2f881130222295a01cc7090072225240dc9151036136c2f6481b922a245c79e82e311851c8639087e70fde46aa390c7ef0fce1c041d78b650da21c843b487910f1e207440d8011224e039c0ef83310b66025c19c85bb18a51c863f387ef075e1c0438e8159062a058c58f835f14c224ac2ab87c300f20db2347c5d30a6a1c7c1b845a38ba61c8429a415982b22b2c1da87e70b4514ae340877b1899095637b82c9274a1f1412a81d30a55095615282548b4720cc56e4467935e119c4d6415992ae1a3c208894b107a168c041864f02b2039c80780cd819a00640fd41598d1e10442d1808321861da44a5883d15560ed41b088550fde2b5c56885c70fb226d40ac8acc8b4721543478411129620f455587f315921fbc56b83b513e605ac07f801115a20a0492885650c560d842e387d9135e26b4263849d0b4a168c06a89a105c6219242ac68f0822252c41e8aab0dbe0ed241ec369059a092c613845a8d1f0ed484c909312ae2b1c41e8aab10aa26bc4da89ad178e2e5434787f3209d1a3e0b587ef15ae2aac5dd83e112ba1a3c568495d8fde2b5c5308769236521561da895d0fb120f656383b502d61fbc1668ad7159a260456887f3209e26441f0908d103a155c65c87c90e3a1bdc41e8ad50fb2381c4d68acf172a215464b499182d61fbc56b8acd076a27cc07f8a6102aa1da42e786810fb226bc4da8917178e15b420086c1262627f24c0cacd158e0ed40b585650b861f644d684c701b6336a4aec3b50b762b1c4ae85c715a125763f78ad70fe619242d98ac90b62034424f85f783d24b9c2fb49578fce1fc24a5c4111eb925063c78a868cab195407391dc927b16ec86a492385ae4be2487c16b0fd6183a485c359159511a63e78468826b1b5409a40df8e0a037a32bc36321f100f6254803c8307157ca1c4169830605a22edc5db0cad1fee2ed87fa8c53176c31444f18bb63c1a00bc5db002d13be2ed84f089d7176c27741298bb613aa090c5db025101660908058823f047c02c44e589ca0162322c64500b1190632080588c7f18fc02c46198c32016230bc61700b1185630a80588c27184c02c44e389c601623f5c7eb00b11fe63fc80588feb1fd402c41178042045a480c2d7134d0bfe36982fe91c31b844ae4135800a04d206fc68b01bd207e3f3881e830b157c0c2403d8b8600f246bd2690a6916861b785a08003000454f41698c6205a2466c565195d0936033824c9193019c78c48bd8aca255a453d3c909351ef63de91fc8fbf1f7c6e84893a37a10923eac7d51481221637b93be81e3157c078422f8de608ba03dc36100f521fe0108a648a671bcc2994433800210ca250c6f3094111f6012847c90eb008c5064873804a2732435c0231321216e01a8bb890b3173c6ae485186c64b12424c36f121520f684d83b4906b2a2c1b84489891210da413d03f0a69067e50a819e8fe3516c1da458f8b1e15ca3f2d12b09351f8e97885728fc34bbc2e947dfa58215ca3eed2890add1f6e87585d28fab29b42b747bd970216723d9ca350ba905be0b791f28f63422c2ec47a99916175a2fdc5fb00b11e4e2dc853709690bbe13388f680130024177478980123a9a18fc009063d0c4e00483128f0f002453d477380122e723b8c009150506e600481b8808f0024023476f8012373a3b6c00924691d7e0048eca8e9700243b7448d80121232054c00901511d1600493d48e7b0024889473580123fe2393c00917411c0e00493c28e0300249cf46ff801246a237ec0091cdd1bee00492dc8df300249184471801211c237ac00921791bb60048c228dcb00248b146e3801227d2367c00924091ace0048d288c87002494146278012436a307c00921550df6004837c8bb3002456045d78012287a2eac0091639174e0048b6a86f300241bc459d80122bca29ac00916e1126e0048b76886f0024597442580122d3220ec009167d0ed60048ada86eb0024381437180122d8a1b6c0090e010dae0048b7c86cf01f45f68fb10b25043e004810e868b20cc58b42ff8cf215949a685c309520bfa18ec1110ae90c662e184a906390bfe48b831885a300248768af3068a2c72141c00915e62d346888b0884df00242ec41ad96062bb47358aba83530b6c2ad414b8f0e10d44cc413f8e921f0a025c0090fe201645bb83150f3e2c7c1af87ef00962db203ccaf50fde2db459885cf0dba1f644d789b5135a) (ReplayFast.packedGroup 6 0x1e7c21581b90ba613cc2838505223e220c51082550bb20d241ec89d1128623bc2c0857b01ee0c8a1ecc34907ea157c2eb88190c6a18cc41d89d713ba1d9c0f28e0f1dba23b4343868918be211405a858087831f9c40e438f846a1d9c4eb883a83d7157c4c8860302220ae447d895b072a1c3c2f9412d809a1c7434785a3093604b49ed8a210c42075c9038fbf0d5d04b62b9859d0b46126c3f3856f07ea01fc095841d0fd6157c2e985350e461c940dc85d7076a07ac46f833f025907ae6168d6d0d0e1a243868b9e825b0fd439187250e3a39b44cc812d0732203c2fe82b911f6262c4e888190f5618d43198767046a0e5414b85e903d61c6434388c28573157c73988ab0d121c3438588c3284904b62af82fb0176043c739812d1155043e47d89d1071d013609585d30baa043c2fc804d0d1e14d439287230eda1a2c2b983b5073616741f1841d0bae05ac2af8681264635b44918edd11be030c0f682b91a05013608785f9076a15cc2ea812b083a174c02687010936183c0b5855f013e23b4397868b073616741f185d71b1a1bfc34081ed1ada248c46f80c30eca342a026c7eb0ae6175408783b5073617e42ce83e3037204ac20e85d30bae1c742af83c10d020c4c3b8860d124622ac76e897d11be030c47d81ef03da340c1c681af04ce1c2402687290d2221fc2ba86c109561d9a026c04d06e10f06095841d0abe15cc2ea859d0ba617641dfc6812645043e2ce85730baa0f8c0dc812b083a174c2eb871d077e1c041b8875f0fce1fac394872b0ade157c45588a911f6274449f838f0732203c2fe8a21021e10740e883110e0635aa1c7c38f071a044c0888709046a15d440c86330ecd0efe2b9812b083a174c38e8585077e013c2ec43bf8b3a175434093230abe243a096c6890f4504ae1ec85c5025a17544f484370b3a1c7437c81b9009e17641df81d7039e42d409584250ba23a7c5f643bf809e189c1df83c114791be62e983d90e3a16744f4812d0b8a0f5c24d85d5086e1be42b983a1009e16741f185d914621bfc37081e911da2f2c47c8fb28df3175421b859d009e176451886e103d21fcc2ce85d30ade1be43c48bca87b3174c38e859d13d204b42e283d709361cb439785d50d16175c1da84710bf20b54414856f02d61fcc2b983d907c6027c47687871a1606bc37f8daf0bb207b437b825503862a4c03588b5025e194a3c3c5730bae237c616838f071a04443868237131e21bc3b84765838622cc4c743d78baa1f9c30e944b0fda15bc3f5857313aa1634782849307ae0534620888514120ed42ec86cd2445171609685858b46126c2aac7e70ed904b64f484370ba61c7409685a309361f9c30e911f0fd615bc24986a90b1a082e36681758b7617444668424825b27a4105812d00ce01a4881412d8416174c38e89e902ea205c24d872d0aaa1abc13c88c5025915562ce85d30aaa10942c989e501622e3c79d83b5192e0b5419f856f0d5e1aa444281af0d9a176417e8bf91b25155621b85d30b8a16141e3420b8e3a27a40ba84370b3a174c2dd85d1084a082ca25849b0e5a0f1c2aa8584878f12a435b8dbd0bb225340e683c707691bee34084a926491616a25849b0fa215942b3856902d6184c2ca80b10b0a2e3c1da458581b610dc19f858511be239c5ca8c5b177a041c00683e10082060465385d88b0b37ac17e81af10ea1d8c2ec420b8ba21094105856502d61fac2b7849b0aaa437c8798573076a0fd404f87648aab1f443e685d1084a4e4c2aa420b8ba2109410586b70aab0cac2ec420b8ba2109440b90df21e6126c2b983b5013e25343ca417593d210dc2ce85d70e3a124c40b849b0aaa16ec2e8842501b605d41cc90df21e615cc0dc83b5013e0cfc476894d23d62ef46fc8f630ade0fcc0b5856510d2242426441758b3a174421280db0b1216ec24984370ba605d490383b50d0212a416a9041264a17642b2816b0ec505d62e884250b0a16743528175059a1764105856f02d6197e2b286b682eb036c2dd8dfb0f8a1f2c6cd865f0cd6116422e86fb080e0aac19c856f0ae600448f5817511e617ec4688fd28aab27a4249871d11fa1e1c2b789f119723d0c2aa80110d4a1e443e249f185960b1485a806b26720634338455599723d0c37d8011103e11642aa88228f0f124c21b859d0ba620443c4820b0ec6176437081e91b2626145e388f513a61aac4f689f500d609fc4f8858b240e0ed43c382d517760f841bc845493e327c40c583491b0e15cc11f82b700221ed4946866c93eb063430f89f188b219c41f08d0693db0b2c3e090b5147a063433b47638dee0b346df80451d8e0aa4114420b9022124c352820b059a36fc4428ec70556376a105c6a5035e204424984910b3a174c2ec86e103d2364c4c2838504161f1476382ab08b211540c6910106f1082e15782cb041601ac19c87630f0d23f62e989e90b3a27b434088fc93db124c40b849b21e60ed486f8573013e273c2e9816b0c2615bc2c88cbf0c5619b42ab8ec51b3617ea47ec49321be06e421b859d0e3a23f42b789ed0c924ce42128791225227c24f6c493102e126c87983b521be15cc04f894d086e27b42d884250aca1e524f6c3870f1e384a47ec493102e126c87983b521be15cc04f897d11da06e41cc84370b3a175c38e88fd0c5618bc21289ed01a216dc24f83871aee)) (q (ReplayFast.packedGroup 6 0x1cf40a491c70aee05cc4be841d0a960344309811d002a0cd42b98363013e0ed20d5c5d3086e4ce401a856f084a06ac00881770c8106ae0bb8644817b01342e9871d03b2445c05e87690ef21f142b782c5218502f6026871d03b2445c2e9849b0d021cb4397862b0bae06ac00882c50f961f14046865b0cc61e4421b83b5002a450c8a084590ade15cc2ec83390732027c370897d139e46540a486c50a56206421284a307f2211c31f8523017a15b449141d98aae151c3e141ab8ba6193c322864b266615bc2128dbf0bb2064621b86e102ef1cf446640b38d9a38dc21b405b901e126c2b985d30bae016c1f08411222e15bc2ab89650ce619b45d38181089216ec1da8dfb013e1b3437b888712fa273c8ca86c50bb210dc40c8eef03ce0d540208c3b256a02cc4fe405b8ae6174c02d81770bf6064400884ed0316116433987c108dd06462ab854112ca31520bbc80f093605dc008855712ca19b45d3806b0b760ed4165809f08aa25f419c83690976176421b8681029210742e8842482ef1e7c0c5845308ae05fc2ec836301ce0ed421b8121884a027c470405b8ae6016c090818b02ee1164339856f0f72430a090c0110242155c4b24177901e126c0c584570ce20ce41b185bb076a10dc25d809f083a25342e8805d0849016e02d818b023e3cfa02dc0110aae2594035904900b60b2c22a83691fb5005600a87f8811f138c00840518ab20cc419b844b089a04740478672802b1c744ca804d0fe615bc3c48701002a1fcc02886f702470b341258ec680a3437c2ac899501560ed424d85d906aa0144086811d006a19cc33681810b76174421b841d008203042af86011f89047616282a90f8d043686f8559080a435c19b844d1e8216b43394051a1be1fcc2b785d3084a15943178051058a05dc658405181560ed42ec835521be15643f9856f0ba60434339818103161134227805101d63162086d0df080a023c2258a38811f15643e3928d0f39005e7d08436802b013438e89950e0202ac1da87f30ade10142e9801508b211540c6818b06720da42ec801709e20e5c12182470356010421b4017880a11541b485d9067211640c5818d0302014404787c70ab201ac11f8397055a005c0ef832d0cc6152c21b86811f2e1e4c212408f810e40f41528337072e005c09140518bb2265424d8405056e004429d85471bf607ec33686cd066e16ec21b80d1119a010421281090ba2221c20e8c5f00a10056026871d132a1c04055849b0fe615bc3c484050ba6175c16682cb058a0434097898f002a076412786ab072e1f040fd8965066e00d48154015821a063416280ab080a174c2eb819110de0e3c008811d072e054c04780150d561abc2c489ec871f155c4b2862b006a151c21287c302ef1a0421b86cd1f41043605583b5059a17641aa82c5059610140358559086e010408681ab072e13c40bb917c8357023c0d58a3d0d5e0cdc20e873508ea0344060855f068504360ec824f0d5e0e5c0fd848f088902ae2028363076e32b44d8845708aa0c340eb81cf03160b1412783970ff2005c055404d809a04343fc42b980820d24108425f8aae1904339412d90521752086c04d021a1fb424d412b87f61d9a086c10d0ade1e24096812b083a174c397859d0ba61a042ec856f0abe175c21b86e1192a364c16f897d18be279a0b0c41d086e1cd494a41338dee0b340c58cb11e0504b62d183af0dee0434026871d025a0b346588ec721be28743b1818d277904b63fe860e821b1fcc02640f79f020ed2026c12b083a16742e985d70ae606e4026812d01ee1c0424d810d02d6157c34088a9115a237c469813302c207345d983b482c310740b5855f0bb23254370843682671dec3be8707137643d2086c5d301ee126c396872f037215cc095841d0b3a175c2b783f5021a180415c8801021d043608685730b3a15bc1fa85d301ee126c396872f0e0204b402681b9025610743c48681134241b4454889f0fa620043ff897d139e24fc47f8dc1071a05843878237046a04cc2cc863b0a5a1b2c36281e90bb2073421b83b504be11dc260887f0af9097e2c0846b10fd04ce20e85d7084a18dc508859f0262190c2be410d8ade03dc24d8701009a04b40dc8573025610742ce85d30e3a1574212810d0f1204cc38e838f0d5104ce2b78789037215cc2ce85d3242a0e3c31f85730ade0fd420e85d30d560e5412f8615196217ec2278451028204cc18683b484bf0fd403588850bb2097c6e44395a8ae01ac1658bcd0f8a0aac763410d825610742ae84250c7e1f3407b849b0e0206e42b985d30bae1c74097861914fe218c2e982370b3a15bc1fa878903da0f642fd810d1eca0e542dc88fb093e2f0a1ecc4d1242a1c64357898b035e21ea1c7c6cd0dee17641a489a684bf23b4478809f178e0ed44c0916a826715cc086919911f6238c5d940f7809a04b40dc8573025610742ce85d301ee0dc43af87eb04be157c099425f87ea09a2099c7d311fe1cac39487fd0f3e10ac2eb825f072a0e34099859f13b220ea12fc7fd0f3e10ac12f82698fce15ba12fc70920da18d4319838e81ef15cc2ce804d0fce15bc1fa871d025a1ff43f5868b0f3e06e4095841d0ba6175c07b81eb04ae09a412f8a21071a4f6c47d83b511c62aa207bc71d009a04b41e085730b3a1f9c2b783f5025610743fe87eb0abe) (ReplayFast.packedGroup 6 0x24f421241738156288416586170abe01342fe8123017a174c22c8843080a445c1da85730aae19d406085bb0d0235b482540f78f9637ec33481728157126c3808123017a013438e843701ee11441ca80ab0f963b1c33483a2815715bc21b85fd0ae20abc16682cb0bb20cb4370873501550e562b785fd0ae21b3437b8735072a0abc165832d01570f641da80ab0ff50f662af85d9086e01042e98681093603041aa824f0ae610148058fc5127e25140c088a918e2115c10982ed08810e5637b85d9086e01042b887350d9a174c0a880c106aa093c2b9840508b20604333810b10ae222a127c5d906aa030421b80410936027c1d3888707f505461da836310860c2c0e78ff50cce46d207bc5d30d0217f421285bd049e054436686f70bb20e543b487b7029225f462f80f7082210142b78573119a027c30a8619174e0ed207bc45506c603da1caca871e7215bc466832d8c2a1864035424f8ab2155c334911708a611642ec82cb0f721b840358a870c3223342b74151884a12a42de855d0ba61a042fe87cb0f860b3416287690bb21b840a4897d1306317c4688d430b4e11d406886b1034e05444a0856f065a233430c4151a22e0cda091c0bd009a1c741278123069e1c040a883170bb211442b78789069e126c1cc8571086e1b8439a8041072a0ee41e48573076a027c1ec8355110e273c1fc92b510310e562b88151062e1cd42ec84370dc211442b78789069e126c2fe83990ba601ac30a839508822ec41da83df0182435c80581df127e2fdc8ca44418abe010437085d706720d8c1da80c120163d9c7e2893f12920b6c16c8bf7111e4524362810702ae27f21cac571062e1cd424d8399035e0e54220833906c60ed40608bff201511062af831708a2110420287fa8883176421b80410ae21cd41e0845b01820d540c08fc4872b0b142258441034e0ddc86b83de862f0da437b832b056f0114163806a8247111415b824f017a013438e8451072a048c18b446f808a4d6c7634395881a11047634317888a0134127871d062e1f0c3e28557058a112c014c02900210c5e38e804d0ae2093c15b83c105ce176405e84510ade1e24222839926660e5416282a91962043488f857301820d5421b849b05ae0bec370809f11be0f644e78c2d0e960c5a1cac0bd009a1c74008801507291146208882301fe494406e881f034e403a222c2b7049e0e642b880bd009a1c7436686f70bb210dc00a8735008215cc1ca911707820b5c06083551db6239c62d83fb8412041c0ab83d98bb20b5c76d88e5131a2f1c2e98681086e0e3c2af85630ac2033429591490ade1e2449743c1876a0d8c0468bb106ee04740d343958ae6174c34085d9073225042ab89650ce605bc226844f06621f1c82485410bf6157c1c783b5079a1fea1c7c0c106aa248a15bc0bd0e020dc41de83cd110615cc1da85590cda16ec0608437120a0ab62af87ea849f15c405e824f0aae1bb438e80bd049e0ab402689410ade10940a88789065a0adc1a78700865b37ec16682cb0bb201ac30a862f086e1b848e342b78aba1b3437b85d9086e05244d1897d0c2a437c87985731c320ed2156c6810ba5093e2e982478d02048621282470aba0482123c41d048e0f3487983cb07921c0430d895c848f107412785730ba6013421281ab0ade0ed4123861d0485091e1da841d049e15cc38e85d3009a02f421281ab0ade091c88f8242848f091c8ac424fa1be186c00a4247a22e10ac19d88831e8a1e742ac81fd023a113419742438f1201342e9849b013e10dc4be84a901c2052466786cd0bb2077c1b482cd008a08b20d5d1170f3e05ac3f387f302c6126c2b9883d076a10dc04f88e10bb1048602681ab0fe6058c2b98121076906ae2b88425017a013438e856f03560ed41e6808d21e61c043c486ed0c8615bc2e986150c5e02cc65887c3058a1e720d5c56f0ae210941cc85d30e3a04842b990df077a1c0419587890bb2190c00a80c106aa17f430a85151f0218bc4a480b311d250243584121884a0e6405e871d05ae35b449f88df02421c0474a8edb02f71bdc2ec41218ae2220c2ac86210dd902f6026871d017a1c043af812082e7445c22c4121824200d420682c5049605cc88f855906da1f2a090c7e70fda15cc3f58371084a15940909117107a176c2ec818b02f6332419883b506720b5c6b681bd11be0be44e5839928961072090c7ed0ae6155c9468547059a02242ec93db101e0ed41cc8d6d037a0d549f540bd809a1c7405e812100a31f9c01a840d058a05cc88f880f0ab2014408e85ad065e11347a041738cba202c22c41218fd610942b283c10fce18ac2e9873d0166421c0ec93330bb502f63cf804d0ba6126c05e86cd0dee176421b81ab010610340b9816b0fe6058c07f857302420ed20b9c49b017a1b3437b81ab0bb205cc31f82430e6a091c00a87fa8487126c05e86cd0dee17640d581730c7e15bc02684370c561c74127811d011a196c1da83550485093e026849b017a1b3437b85d9035605cc31f856f086e1034020862b06ee0ed41aa82430bfa091c20e80c10abe15f48908948848f18fc15e87fa84870ed43c485d30d021cb439785d7002a15cc1d3809f05ae12ec4be894b083a1b1429585d1093e211c7d185b5025e3cea0b9c56f0f1210dc026840d0082020c04385d30d0218ac38e84250bb6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185c00a85d50bfa288430e841d0f12047c3f68573086e18d42af82570ffa1e7c2eb812106e209542ec86e10e6a0d6c020818513221404282897b099d048621b841d0a3a175c24286d30e6a36842bd8f23035e24fc16b82e517ee0ed436086c3250e128c29185d8823f1a0412b85d7072a03c62af83e91032273c48a80f1103502ce01d80b281cb18bc94e403b8072155c0438015009a1c740b587e726721e3c38090c30f8e1f0c37b834100d205fc13988eb0f5e12dc27785488073005438e80390cb600ec30e90b50c1e050c99c40ab8c92183a01dc0390cb6196431585fd002a175402685d30bae1c7420e803b0c7e192401a855f0ade446c0598a210c42095c15f87c70f961da415282a90d020cbc07283710e5202aa072c6f702420df48da812281670054307403b8072196c2fe80150baa00ec0b5861702e615ba01dc5d30d021074212871d007615bc2ed878926661f0c36689a3086d02ae3f6857307d2206c835403b8ba61a0420e855d0c56175c3f387f3093615cc397872d103610dc4a685bd19e900e600a804d0e3a02ac08f8039016605dc2b7816b0fe624ac4118791002205fc12880e50a2a142c3a986af0dee12e40d38473066e0cbc01d8bf106f90396055811f007202cc0bb856f009a1fcc00a816b02fe42fc2e9892b10461a043c880110ae6126c20e84250aba17f42ea85d700d613ac097814f14fe190c37783b51a26039422f8189127e350c23a922a8313246c46d417f80d2019431441778156047c01c80b30936005409641739052126a059c68b083a10942ae85fd002a17543cf85d30bae1ff43f386171442188c3f6856f04ae15cc31783e901660ed41cd82d703d605cc078870d12be23fc1c640b38fce15bc20e84250aba174c0eb864314121e2405940398156107408f84250aba17f400a85d50ba6175c38083710ebe1f9c30b87290e5615bc31787ed0ae60fa440d89cf10321c243c0877f0be2257c47f8177072200e418e4177873a05a43d041739156256c2f6870720da0fa41ca411f81560054026871d023e1c043f3856f0f1228843af8173087e4ccc33287c30f8e0b241b64173883a185c2af83710bfa175400884370e6a1b4c90b8da1035e065c0b987031ae105ce1b884370da6288415f82810fce15bc3108617062a1b0404b8ef5093e16c4332911b0f8e1f2c152836d04fe08048218399078a334c1da857307de183208fc0ab009a1c7408f81730022039c51087e70f3a05dc3e38665087d05de139920d0d5d05ce3f3856f002a174c3c486810fce0a042b786211442185c2fe85d50fda15cc1f48257083a157c3fe868b0f3e175c21b8735028a20643198635086a264c3a084fb0a0a3c8c2bd82e505c625144fe846b008d051620e89d1139e250c70c857d076a02c4091cc4126cd047e0268015023e004405e860e82432fc413b837c823f1c7402680150156047c196849b0baa020c07381210c521454307892b0d5e1aa4807821b034d04860c4814502fe107c414856e823f01a4032862902d6183a055c015009a1c74309861d0c3e186c85a8701015617447f780e1896a0e1c3d7859303ae026a05ec92b08c502ae2e9805b084a10dc24d873d0c1e1e7c3f98573110a176434084a9008223840a486e1013e260c1da82f703ae39ec265405b8ed21e244e6856e802b01342e980bd0156107400a861d0e02016c08f842501c206ac40e411f8c3e186c5d385d10b663fbc79d8ed681c3016c055841d002a42d4165804d0c3a1c0430f86130ba61c74212873d0aca06ac2b7862f016603dc13c8a0880b702ac20e8015216a0b2c02684370c2602f42e9871d1282155c6fd856f1e721b342a28fef02ee109200ac0ab083a02f4026871d002a047c070840d222e110c224855728961f1c38087690a822a8c02d40e1823e0634055841d017a10dc2e9871d01c21f9c88f8fc9101e15bc3f58559089e02b410587ca81c302ac20e80bd0e0203842e885b10cda3a7c2ab84b481c303842e9811f03161a0400a8573009a1094090801103560b142b7845504860d8c1da4121884a03842e98701023e062c34080ab083a02f400a8573009a021c4a0856f04860ed41b1918d0d423fd40d381cf191e0cd2070c5d30e3a1c0408f849b0d020634055841d017a00542b98437089e048433687cb0f8e17443668769084a03844be809f076a43cc1e4895c8243174c380811f0d0202ac20e80bd0aae19ac0908e9f06f5047e055841d017a005402685d30e3a19cc33881fd0aae17443808425035615bc3c482470ce6155c88b855908b20b1402d40ab817a013438e8571024602ac407849b02e619cc338808d0ab2155c2dd83b5222e116422b82cb058a0ce40358011002a1d142b980e70976047c0bf417382461c74055880f0e0215c405e804d031a00542b981730822103488b8449088e3b1c2ab87c70d9a1bdc33685410e6a09bc12783b506163d7c5d341738ae205cc1da86a1078105ce0c68181101e126c04f8887062e176410484368157048c2b880bd009a174c2fe80ab0c2e288431086230abe0b2c0b981810cd20964199845506720da41b185d9076a03040b043d985ae0e563f685728667062c34087e70ed215bc2b883e1080a103488b844717b215cc1ca83b5263a1af40e88ba725a6069c92b8332872b157c16b80c11ada41b449f862f0afa) (ReplayFast.packedGroup 6 0xe7c7788046834701ac186826f0345088e39d81bf0d31088629482350c75086e20082170d061e9210bc4010d861b040f789fc842b10044fe86c88417088456f41c98392426419f83b4816f175c3b38047016e15d2102c29904a5072684c859c825b0ee41dd9102821f0b9c1ab87b0809b0d6421240398fe62c2a014c71d00721a3c2d1849b0052013420e40cf80fa43945f8823d2205013621b87eb0fce15bc2e9861d0a6a1b640ba858d092604b2014c5d3007214d439187250d1e168c24d804d0bae1c7401484250fce15bc3f687eb0ae61db43d380cf076a4f6c30886bc819f18bc3b586810aba0b5c97188ab20da12bc4ad88470c06044479e40ab8c5e1364252854d200622e444e409d8f4a24e201dc603022202742bd40298ae200e434785a3093601342e9871d0052191c01d80ab0fda16c42dc87e70f2e043c90a86af0392074c0678a21221204b688f876c821f174c01c85350e461c942d1849b0e3a15bc3cb85490aa61994407911f0732310408785d4815717642e9804d00721a3c2d1849b005200ec2b8871d086e1f9c055812d08ea0ab410283b5042a0344020820b01821cd41a142158c8e16e2105c35b06aa17549ed83b4840b1f9c9ed876c825b1c741ba86a8815710dc2ec86470ae228840558773035e075c1da87ed0b721cd42b980d100820d5406082d71d4502ae3238571242a16c4332916480b717f47f38616807715c429a849f09661f9c21b86d900761db43f687eb0ae6157c97183b506c61af444b8bab12b2075c2f2403b8a6a10dc36c856f0d8a260c17b871d007617641ba8735190a3b2201dc9df06d21db2014c03b007201342d1849b0fce1a3c29a871d00521db42b887ed0e6a15cc2ec843700821fac2af85350de20dd435586a9035e016c4288337076a077c16b8c4480b711d406880e70022016c19c8363068603041da405b83f20cbc600829b091e220c22a40298fce15bc41785d506d2092c014403b807201342d1849b0fce445c3b64039809a1c7400a80390076016c055812d010e24ac07f80e7040a16e2043c085010e155c3c786730f8e1f0c0c786f700ca0b3a102c92b070e12d405e83370d5e1aa400c821703f507662e88fa3087e3a7c2d8909f096a155c337412d8e3a013400a80390076020c3074121894e10da055c0830155016e38e804d002a00e401d80830936174c34085d7084a016c3158437095204842b7816b0fe6193499c85650ae624ac1408791025a176437081d90e0e1dec10286c703be0cdc06885ab129a24542f685f50c0e25aa102c4251306234439e8de683b310dc370842509521cf468f412d8dee0b0c3e24121810604b424d405b884a174c38e804d002a00e401d808309361a042ea81210ae60e84096856f02d6159402d86f7009e1aac1da81af05ae35b446f835105f1016e026871d002a00e401d8083093604842b9812d0ade17640b584250baa1e7c2e984370e7a07ac02d80850aae0c0c0ec867283d70d6c02086e10952159434081491f42260c4c2897f0c6218b417b8385002608d414382b103ce0a5a0ecc065031d048604187f30c1d02e6495816f1865020e2e985d50fce203c3f6856f0ae61e243f583e90172048420e8083084a18bc40c89d11172039421b40838fd6174c340880f0fda1f9c2b787890172048420e855f0ae60e642ea81ab010619cc2ac8c41076a0b5c93d40838fce19ac886816f01064ccc0738e410f8e086c92c41ab887e443433841218fce15bc2ea87ed0ae60fa40d585d102423a7c6f641ab886e1094317881913a222e40b940b98fce15bc2ea87ed0ae60fa43f5862b103227444e788b912fe02e421b812302ff10940b9c73d00b9048e323812281731fac3f685730fce15bc407841d06260b5c1da8c4107aa33f42ac8205086e1b34072888d084a077c01a911b1aea05c201dc71d009a005401c87010172047c1da85570fce15bc3c4880f0732174c1b8872b0e521a042ea85d70fda1fac2b983e905ae00ec4a5855f0aca18ac20e84250ba219b208fc80f0fce1fb46208427023e053e1b68204823f155c0438365065e053c763928d042e047a0a7c3650aae086410a81d9023f487c636867281731c7401c8701101e01343f38015023e00443ce80b918820f4c2ac87c70f860b3c111821918e605e419740b986e21c7400a870100721f9c21b86d30ade1e242e98681076a053c3f681230ae61fac05c8424829f1c043f3856f0e3a00e42e983710e561ca440780150baa053c3f68db8829f0e641e2810e823f0134380871d0072203c1b880150ba6047c381814f02e605de0fb8c4106ca156488d832e82e71c743f3856f101e0e6439587290baa1fb4087c3b50ae60b5c1f4841d0bae335c471810f0fd5053e1b885d50bb20db410283c5188215cc7a583b4823f1c041b88039002a1c74091811f02871b4c21b4123901e17442c68387024340bc0a685d10b6a125c79d411f8e021f9c2b787eb0f12174c3408017884a1594317801681670c3c636867320f6176a01dc3b505ae174c2eb83710ebe1ca439588ab021d00e605986170c3a10742af8a210ba600ec2b780390aae14742fe80150baa1c743c48681023e18d421b87ed0ae60fa4090839907a609d41da87cb05ae386436688ab12fa23ec36091f1071a128c08a895682431c7402680390166174c340803b0ade)) (q (ReplayFast.packedGroup 6 0xc0c682833914d603447e9868d11720b8c17289d1064d0c0e4d789ad1312245c62b867f10320fdc1fc8302863b1de4368855f0fb226bc4da8ce718be262448b8e5f178e1e6418b831d05b622342ad88c71ef22f5a18ec31700ee1e642ba43178abe180c98b42f18e3a285434c8697025e219a115d28116762ce459a831d1645086e320879c836702fc0d940f18fd2086c2ce8003083a15bc2ea85d70eda00a42e980f10ea21fb4115857303721fac2af87890d020efc0d187711156176431a88df1316013c09c8e6d076903c610d85d3000610742b7876d0fda06e43f5855f01e1086e3f4876d00061fb43f5821b16422d0c57b8b6f161a0d1c2af82dd077e1a044d088a9158a26bc46f82f119fa4cc456f42f180062d0c5b382a38b9a3412115c1c919fa330a10dc82d0f65076631f85b0835719ec5c9414799ce317c48b82f117e9048e2af806080ef157c2438ef6804f07541ba40038fd21f9c00140198aca2442001c76d0912187400c87510006174c1eb80830b39000e30e876d0ea21fac3f6800300ee2b2c4858b1915f21ecc16b86dd0d024d340138b1280ef000c3b687ed0ea2512c6dc83990c3a1fac4168adf0fba2dbc07186dd0d024d345a8902f0162053417d888511be2e5495680278246076200cc76d0fda187424480031c5a086c2ea83b506e200a42e9856f0ae61b4c663878905ae176400c944b00ee1fac4d281750356109200cc61d00060ed43f6857305ae0dc43698a150fd626940ba84251e0a16340a389310cee19c4013804500321eec3df803526ea0c5a10dce2d00061db43f6861d09124e8c10d8acb12162be416b822b28961fac3d9934d162617440d5c123035508ae10d8b1916421de40018acb0eda1fb457c82d7162e242c24493a31c5a187450a87eb269a2c4c81785d1028e163402282a30cee11d42e780190a961eec3df853326ea3f0c558421b89124e8c71680030fda18744168adf0fba2dbc58680e30736086ca258db90fd64d345a8902f0ba208aa10dcb670c3a1c743f5934d16a240bc2e880b10b1a0bec23a92a711c901d63c58075132e086a1a0c2d908290cfe2eb80290ba61dac09c433582260f9a199d3a307050c5e0fb822885632b5c5668ad10aca18bc81a424d8dd210820b8c3531215009e30e8003205e17440138751101e05340b88737031f155c06540278ba218742c682a308da51d2001c7e70562009c3f4876d09121fac14d8c41049a000c2e9856f06e21b4c0ba40038eda0ac414d8c410ab20c5c39e880907aa0e643f587ed0912009c30e87e90006063c58b8b2116262c6418ec6e91199063e3b6879f062a1ea44168b67161a2dbc5a886e90fb219ec2b289af135a26e49a6867f1312131c41f8169031e0f940ce8302831f15940c786730c5633d20c7c181031e10f415793330f8d0ac63f380270fd2000c3b684890fda1fac18b87b30e7a0c7419940278c3a0ac401343338b3a15bc1d68572863b20b45b38b0d16de2bdc5a886e90cf60b749a643178ba2125c65d430385ca0e245eb84db09b229ca177c4a50c5a379a167cb61160e2da45788b4b05ba19ec1c542c38a1a13ba15fc86f0f150ac662083c30eb6124c5538594854b172c035429ba896009c3ac8a150eae0324182831124ca2a6a10fc3312086039c0088a8d0b9601f42c485af1981076e1af8b0e81672c841ae8ac480070b4419c87e9053631041e9862501660c3c00185950926145c28787e703b61db40bb811f0f3a1f0c10f87c68167155414d83091882189448782d106721f9c059429b86720c34064829a816715643ab824d18da17442c48673016614fc28d429b8c3a203c3f38a150ed90a660fa834a852f139403e42878f122e0a13cc8250fb20d6456e42778ade26b45c840ef82ce03ba13ac61d0ffa00a450b871d0fda447c4078b0509e60e6459585cf04ea2da42ac827719d626bc3ec88590d9a3c4c55e42779b2a34641774275905600a2139c7e716dd018e147835900c50216042854284ab175c3c580470a46247477786cb0dc212c2128c7050052175c388842d0e25091e20e855f0e0a00a42eb889f115641b44c6895b07f21c4c09c860309ed068e2ce88950ae503c6123802f828a17543bc86810c2e187420e855f1442095c2fe87050052175c0d188ab11f6262c388873309b61fb42b983e901e208dc31a802e849f1b4c70341a394421d643f684370c2e187420e855f144217f438280290ae60b5c1da83d30e6a33441b8815183ae1abc7df8310828b1de438280290d02175c21b81a30bfa185c30e862114420d3c20e873505961d642af8cd106e21fb412a85730bb2051437085e71346262c21288ab03720b5c0a841a39f92093c1288a150eae0f440c683d9076a1fb40dc8843011a0d8c16289651c1a00d40d14251a7b626541da82d70ae5093e21b87790d021c1412787ed0ea21fac2b9911f27b6203c2ac832b076a0e642ec86e106aa26944d384250b3a014433685d1083a157c1c7424f848e093c156841c849f091c21b83710da61de438280290d02175c3f687eb0ae605d44d2856d0ad6163421284751b32291424f84a712de16c4a3a8c5717ee18ac01a824b111a20642ec83f90a45091e21b83710da61de438280290d024c3c7b9842508ea356c38142438a1613ba017c5730ba600a438982350e22175c09c84d9005e) (ReplayFast.packedGroup 6 0xdee1b087b0812300641bd83c30c3a02441c6c38d205d0f0e1c1873c86f71fa400c837b078320ac413437b8fda0f0400c85bb01221874817838d0153187400193db0a320202048c82b228e0062041c67b12460dec7b940198032020c3f487ed0fd602445a18b7516de2c342af86d70d0202a40d58adf1ada26b4a0e40a98d021b5c57b82dd23f6245c56289af078607243ec409181061fa43f587ed003202440d580a910562cf45b48b0715b22afc2af82d7021e2eb2054c1ab0fd21fac3f6923b1056000c1b4921314362cf45b48ad90152157c340889f115a245c4c68c75139e0d6406085e71246016c1bd43c58c5e3f4c6d1881883570f0c0d5409181061fa43f587ed003202442af83c107860724827882b0e9e26bc70487d88787000c1e68aa4878348ec4158af116d2046c55f437d82ae213478a40a785ba157c08a80d3016a029a160c7a30ab6266438a41ab80060f3435e836303ae27840c685e481071fa4041409190562cf2041c019010602445a18b7516ce2dbc33d8be503562b7c1ac8d05055a0df20d5c71f0cf62d0c5138003079a1fac3f686bd06c6157c58681af035625bc4bb88a918ea0b94919860308610246048882b16c10246415808300322cf45b4867b06d60b0456c8359055a0242160c0030fd64c7435e83630abe02c40d780a9113e22b45df8c750d32016c38e93da810700640418b6707822dba09dc13b05810f0657b8b430fd61fb42af8b0d05ba26844d78fb51a09020e4158b6115e2006459e87eb0fda157c5838083135e0d3468243bf98be339c00183cd122e48cc18585fd035e3ea49ed43ad86b234121bec9ad1ada504a048c003167a2b645b480910bfa0df405483691826338a048c0030cf60df405482d706d22c1c6098091157e0ef44d781bd101e339c7d4439d8e3a1a546a4880e8723157c6f9437d8cf6030434942cf8f9e0b5434b8e63159d0066001861d00320b3c2e8837322061d7469d42cf80321a9c3f587e90fda3824167882b1c3e038c5a88be522462cca00cc0190c3a0df48178383071b17442c68373152219b41c4c647070e1cda1c1c5d1205e187400193db0d7a032428c93e686fb1fac3f487ed06fa0e0c716836b1056038c5a88be5134a2cca1c1c7e91c5a00643f587ed16ea286c5b08b69160e2d2c2b2830286fb00643f580030fd218749ed86bd0e3a06bc9d182cf1056387c5a88b67166647040d542cf96ea2da45a588cd1659006630e8003003217442c682cf09260dcc1aec75d223d0b3e30e80190ba2163423a87e9059e07241be836b06b90df630e87ed209e07242e8858d08ea40bc0588b6106d61f644d78ce719d6431c46b837b8e3a217a167c61d003217442c6847500061fa49ed871d0a3202046098da9059e0d764158c4f0d650b3e6098b6116d22afc33d869717a219f200cc7eb0fda006435381c9209e0d744158af716a22b7c4998b3280331fa4716836b0fd61fb4167920106f600644158fb480330b3c415801916a10dee16e882b15ed0b3e578834d059d0d765ba8af1160e2d2c1fa8d58859f2dd45788b0707ea0b3a0c2c8850bb105de99d8712829f392429c89168297193499c892b208504c621d869881e319ec4d789ad18be245448b84c70cfe01dc2be85ef05ca379c40d813102261cac233877d10c9000e3f380028167157c6738c5f1312245c0d587110e260b9417181af0466156c18786031789020e5b48af10cf645da017c5310295009625688650f4a08d43be892d1a29008e33d872b03761a62010c0250042008c7fb89f280071fa40018735016615bc2e9876d005e00a4001841d0bae03c43f685730f121fac21b811f06e21d44041411f8abe1a04369824f090a334434b82e50c0610c44b740b38fd2000c08f8b430b9a000c08f8b430fd6157c3f68b0d16de2c8405980e315be0e6c34088a911be4d12059c003023e2d0c3b6814f0ea21fac2af87ed161a2dbc5908a2719fa05dc0598ac50d9a1a043ec8b33135e26d44d68c5f18e224940208357030a0ad4678822f035e099c357846708ea1afc26543578abe01040c283530a6615ec7e784ff068d0d4e2408477068f06242ba414f823e000c5a185cd023e2d9c59089710006047c5a18b6f16ce1fb41a3867b135e317c673800316861db43f5855f16ce1b440788b3320ca340468b857b0e3a0d942fe880f029e31021a3cb0d0da219ec51387dd01c62b7c68289af19ce33ac48b8e5f1a721e6473688630ae90d0e38e8a150d2e04bc4394327837a157c33d87d91bde26bc16c82db19ce317c3cc869b062e21ca08fc003105a2c442e6882d0eda047c3f687eb00062c442af8b190d020c9c9da89ad12161f6436e8b0e864f1fac0018b110abe1fb457c89ff19fa05dc55886cd161e172414e80c50fb10a763bc89af136a26b44d08bc718ae0b8c17291490d8a27f41fc8bb682ef33f43a8937e823f03c43b680031c5a1fac3f6882d16222c5c57c855f0da2047c48593b5135a454a08fc003162217341738b190ef2000c588855f162e27fc716830316260c9c58b8d0506721b4458c8003162238b4587848501f6345c404880b188225f408f814f053a05dc9ab43278da21de42af89ff135e26d44d68ce718be262448b8bc718ae19fc69c82e50d8a179c3958b0f006e2fd425186030f5a21aa181c6d10ef218bc45e84af095a))) (q (q (ReplayFast.packedGroup 6 0x2b5c58286eb0b9a06f416b87d9181a272a010c7ed00620dec0108ad516722c0c2af85cd05ae0932010c79f0dd600c41bd87350cfa26bc4da8ce718be33ac4928023004202945678acd0abe34e424280410a4206cc2bf40a58dd619f44d78ce7004626d46388ceb0cf6000c21581bd064e0ac434d8b231a32120c05242b18dd619f44d78ce7004626d46388ceb0cf6000c21587fd064e06f434d8b230d321284695848308f20a1415d801b068223620f0c3f5135e26d44d68ce718e2315c5ca8023063615ac2b682dd05560c8419181e503c2035c15f42ab87e60fc446788d524c6210214dc59d0abe12f214ccadf15ae2b1c555811b159109a65828bad155d09367bd8e2d1221091e00183630d7a0f34018837708aa0b2c04542278dc2233208ac5d30f121a0412340fb8abe2eb2054c6810dbe2eb43ec856d0ad626d44d68bc718ae3bbc36091490a5621044fe884b176d0296329804111ba3bf2026c1150226011a018c0a900621f9c1554031815200c402680a5044e03ec3f38b50844f011415840fb814a01343f587e90fce07242b78b6715ee2dbc5998adf05aa0932052c0a90006013401883690fce1fa4716856f16a22d9c59986d10b861fac2b280a5053203ec5a140a580622d442b785c301520a6c2b2856f01c62b7c48b89af283901363f6804d0152011415881c900621cf43f48269209e089c5058b4715d22d2457f8e77164a0fd437487d9135e26b448b8c57172a361c71889eb014a1fac725831b09910ac600183cd10da1a844ac82b30316285488d8a04844f1fac31785650fd200c4026873d209e089a115c3c315dd089e71692fd1d6d03ee07d8002809b013413487e90062000c3f5822b07224a049d18e2d06d220441588e2b0ef24bdc07d82268563013413487e9015200c400187eb04560e4494093a31c5a0a6c1b482b114162d1c5a48aff164a0b3c56880fb879a03ea167cd6d082a24144b78e848563013413487e9015200c43f5822b07224a049d18e2d0536268c5958afb1652280c181429b80060da41de8405129d0136001836904d202a416680310fd21fb43f5861d1f92013414cc003079a0a6a026c299274638b440882b103ba44bc0ef804d25f61de495f92f7059e0b5c9a6404d8e7a332c4c18bc711a226d44e987d9078a0132134c0a90fd20512054c01904d200c400c842505e210742ae87e90ba601fc05480310032109434087ed0fd618bc0d140a98032000c0548897076a1fa403f85d305e200c421286810fd618bc3f6857305ae091a178c0a900321fa42e982f1086d0f0e1fa8a7c85e3006429a86d90fd605d41ae40a9803209a400c87e90ba60dac01884250fd61cf44668436806302a43f382f100620aae00186f70fd21d441558dbe85e3000c1e6836f0d4221b44ac8a15101e0c2c0e88a208247000c1cc888305f213cc0db8854811338b42eb8371076a10dc20e8703002a174c3c486d3148a33e4060905312de25dc2b18561094e2fdc5ed8c75111a1c4c3888e27033613e42894031800602a4018861d0ba240bc7e4858d01120f0c65580ac811351d40428386806302a400187e70e6a1fa40188e2d04d22b7c5b38b33168641949d1812300c20d640608d050c2e158c4d78ce719d60bc4430880e80631fac01883c300060da405487e9028a4e8c71680450e6a0b340448acf1b8e2ce459d83d715fa341416b89af136a339c6758bc70d8a223424f81df0b62089421781af073b1a6c1ce8bf28113000c166836907d2051439a840f04960f4c008833b0aae022412c816f0ce50f4e00183690fda157c0a293a31c5a011416682010ed20f4c167858f05ae0b941718ad513e62b34242811f0e521cac20f897d19ce317c52d86030af5107e2af86c5111a128c0ef87a3044a15d40d786031b410f4e2af800306d205149d18e2d0fb226bc4da89ad19ce2f1c21c83d316be2b544468d6d03be435c58143d3828a1f644da8bc7135e339c2af8003059a089c1e984158fb226b42af8d6d0639089e56b82271655103e2af93a31c5a1cd448b88a912fa26bc4b787d9059e103c56a914b1651103e1ac83d3959a2fd444681af03be44ba167c35915ad00c605480030fd205149d18e2d0e6a1fac0e487d9135e26b46738c5f18ae2e5421c840f0abe00c448b871d215a0b3c1e9440f839220446e38b3b273a2b9c57e904f1c960fee190831b047500c662f80030abe245c856904f132a17f402d857b090a00c2155c003059a05f47638f13055615644419183223d051600181450ba5048e56f8b331686419409143ef996e00421f4c18b081e116a1f3c40708b1089e24280628153000c11383cd01522a941f340a98ba202a21f3c019049f1fa41b887e70ade1fac03f85d300521fb42b9841d0bae10dc39a811e844f006429a8201076a1f9c2b7824f0d161fa43f687eb0052174c03f857305ae0e3420e855f0d0222ac3e9824702ee262c47486330c6a08dc11a8233067e1e841138e9c871b17441ae424f8fd200642e9802906e20ed41c6841d0fda15cc16b8437049e1faa1c6c61d07190f9601b8ae680331f9c00c43df9f72300202cc49100b10f661ac8f2a87af0d6456743d5816221221e9cae715da2b1c57280c113f102462e68b428033024400c83c18b9e2cca1aec0030c3a1634464849306b9024600c809107810f0e001824b0069) (ReplayFast.packedGroup 6 0x15cc3f485d3101e0e64340838e80471fa43f381450fda008c82781c90fd61fa4018873500662bf42af8268806700843a8802300620de4031880f073207243f587e900a22af45558ab50abe0304019406380421d4400187ed0fce0d3c51083cf0596062c3348455223610a2028c0210fda008c82781c90ea21fac3f487e70062203c1cc829900a22cec5b7828f15de0bec63f83ea80a31cd407d8122804700843a887eb0fda00c41bd873500462b2457e8aaf15f6157c06086f31aaa338c4d785fd0c0617fc62f8ceb101e15fc1cc847706023d8443a40238042000c3a8803106f61fac3f48023157a2aac55a855f018200cc1cc880f0bfa288467182cb0d9a03da019c6811245008e01080030ea21cd4018837b0fd2008c1a78a21059603dc36687d9135e317c0198b3b051e016a019c73500620dec3ec89b718b63a943f587e90fce00cc3e8855f16862c8c8f780a880671cd4018837b0fb226dc62d8ea50fd600cc0d9829d159900ce16b8bac8047008400187510e6a00c41bd87eb0fd21f9c407911f0ab2008c02881fd089a05bc227832f06761f2c0ef82a9034e1da436686af0fb211d44da8bc70d8646548c88ad7055a018a011c55904de1bb47a0818b089e4a342ed4021806200843f480230bb2174c01985350fce15bc04587ed0ae6020c2ce81b907ea0d241224083800618749ed803107061af41b1827b0105022e011824f00671fa4158802380421fac3f4803100321fb43f3803300462d7c59c8b671606029457680e3011502962e68abb06c2157c50982dd07ea3dec3ec89af135a48b40538e4b18ae2e543d2831b1b0e27ac0f2878a8117000c9ed817d1f9200c435e836301e2020e804808b069500ce00183cd00621874a258fc9142a1d5c064830515360c42011c0210fd200643f687eb006202947bd80331b52008c55e8ab5155e2ab433d855f0b9a4222019c00301c603c40be93da804700c401080191ef6000c3f487ed0fd6020c5828afd13f619ec2af85cd0cfa26bc6738c5f077e008c1b18ae1245a342401b83430065020e01087e90fce1fac04185fd1442038c12b81e1021e157c0918b3a83c307842e68b3a83c31734091cb4302362b9a087c67d135e26b44db8c5f0cfe316c752810f16762bbc0538036821f19f44db8c5b1d4a26bc62f8def21520b941f240838062008400c80a51ef6000c3f3879f0fd61fa421593db0e3a05f407887350cfa020c4d789ad0f9a157c6738b950d32281c59d8b4315ce07841018d868107008400c8a15025e1c740188f7b0fd219f44d789ad19ce020a078c003079a091c046840d006a0962052c0f106c20292078c7eb0722190c3f487ed0fce00c45628abd13de2abc55b867b0c5e34441818aac814b008432187e70fda1fac3f4867d135a131c05285fd01c603c45708b0d15fe036c7e940f18c8619f44db8c5b1d4a0e440788def16de2d24317822a81e30e4416e8eaf15ce2bdc577862f01e1038e311800300624c741b192d31f72479400540a58042000c00c86430cfa26b426389af0dd61fac1c887e90fda4f6c50a818d0e8a18ac0528b0515fa405433d8363077d029600c802100064f6c50a812f0e3a190c33e89af19ce26b437587eb07221fa401880838cfe093400187cf05ba0b9434c8697035e06ec43986bd15cd008601087e901060ed41b8875f0c3a1fb42b982d7006217640de87e900521fac1aa80a50aca10947d186d50162266a052c2d70fa635b4474896f05fa3b8434e408380421fb43f4803100321f9c0418abb16be2d9c58180a5064e09ca052c03106f6020c56a87ed16060b5c3f487eb168e159441a824c810700c4010801906f61fac3f387e90c3a1fb418e80a51f46174419380b10b1a413c23a80e3158a2af44f78aaf155a0fd47bd80830ad6043c47689cf07f5043e33d8ce719d61a5c3cc8d190e3a048c40740e380061fa437581bd05fa23945df8e650d3619ec13a8e1e814b0c74018802106f61fac3f487ed014a2adc55e94710aca19ec48b85c7135e3dec3ec40a580620dec30e86eb037a038c3e687d1021e0292071c03100320dec3f387ed050a387c0718b510b8e37ba193c0030c3a17441938a15101206346558677006a1efc1d14285837a1bac30e87ed0fd20a145828aff0cf6171c33e89af19ce33ac34d869908ea1c742ca880f01620e646af4285837a1fac001879f0fd210ac16b873d0cfa37bc4d789b5135a2cac6758c71098e34ac2508e61050a2d2424e900311a9029639e80a4863b00c401087e70fd21fb474982990fda2b243f48ad70fce2b7c3f5838915a2159418e438980622aac3758003003218742e8858d08ea0c9c38e8a150d2e06344bb867705ee2b3484d890c864f187400185d10b1a3e8c7e4880f07a20e24056431d93e6171c18140218fd20082167c0c11396319402d4021804200641b8841d076a1d7c16742f19ada2672167c0190a6a174c15680310bb2213c4b78d6d072900863f48020857f155c88b42bb82321162010c02105631f9c0a2c1450add008601087ea84e7046c576410f99ce33ac1ce402180620084139810f0fce2b12139c02123a5043e01080310366043c5d182730dd606cc2e683268367056456f40a5935e19f2010c03106f6008455d8abd13de2aac55a867b0abe1734060869305ae0c72010c03106f61fb40108b5f1676)) (q (ReplayFast.packedGroup 6 0x584513879f1666059e3688ce717e606dc4c480c70f3232746a385cf2296059c4da82db05da249402b86071009059e67589a11bd6215208ac5d104960452087c005104a1b445b78adf075e38b40038b5104ee2fdc5ca84c7021e04ec5a886d116de2b7c1d78e2d19ce2fcc0d781b71666137c25485c3066614ac3be8c7b03be2d44166912f08660da42d4938702ce18f2087c6d104ee131c5ed8bf70402159406388a905aa0b642e3849d005b0e042548b32800b00040038add16f61b94307802d16621dd40008019021e1fd433c86d1000a1e141498097093e07bc0b78af4800b00045988add026e00144e88853229504de4d7914a800b000459886d10cf23bd4382882b15ba001420b817c800b1b44100809703be04dc002417d8002339c00c810f16621b4433c8ef50e0a20ac56e82010ed220540be8c7b03be00140a28af505aa27aa0a2c019059a0da40b7912f1d8206bc3bb8df517e500163c58145116e001472482d503e105f6000849f0d7e05bc8b08af482df17442d88035180a450a0a2c00119d6339c33c86d1144610d43c589930682245c864886f036e1cfc5f9410f80022d3c0a385c71a0a26b42638de90fe900b60008add005a2f1c4da8122805b00045b68b7b2396183c3688add000e00640cc849f028e05440a2802d13a2214c08741458ba20a0408a402d8da200b40a241518ba20762016c001012e077c09b802d0a562cc209bc0010c6a20641f083fd196a2bd2016c00119ce1e64675867914461e2c3d08b3109460d0448b886f005a28b47ef8729026e167a0a3c001245d001e0038147104a05440b0c9af22962cca0a8c825158a06f46738ceb122a027c4608eb912c62c343ff88010e721fe417c8d5f0fa20b6416d900d022d053e1b681498f1a1f0c3e285570111051e018800681472164599400780022b749088b7b000e000441580a30fee2c2a051c0010e0a2b0c0518145935e048e000810fa2962cc2051c0011446339c67588c112c639846ca8505074a23da003c00116f620ac416860f0dca484456e8f7b0032472c0518b0b028a1744003897d139e06649078097093e077c2d88035057a0b1408689f500e1001e00080a316da2b0c5118f7b0ae2339c67588c10e52006c00389b50245001e0008b6d11821ca44b18a2318e22f1c0cc8461021e001a0a2c00116da2dec8e58ac31ef62d3c09d8001144615c46738ceb11821ca400d8145178e26d409741458cf205248008006814700045b68ac31446028c4d7812390b22cc2051c2d70cf2339c6758e191182258c4d58d9505fa119439483a50146048a09dc9af025f171c68241238bc606943d2402b956e2bfc5a489c317fa00aa03fc00100fd045601a85b0821f0004511842b068223640208d2b04c63bf2083d1ad0069000e0c6800281130b1400840198002022400c849b06e20ed420e85350e621b8c0b586790abe180406a87f312ea15ca07bc7f30fc503c63af82f081c7157c0a740bb90622d82044c73501110296000860e811300641b88679083a0ed421b87030da6038c05d856f014a0bcc2af83510baa1fd404440bb8002126c0b587ef0abe18040148cd0814b000436986790936175c3cf856f0176158c2b080c101e206dc3d280f7037e029430485e281ef0ecc305894681e3396c5fa40bb8da619e40a3921700a222a47b98f25124225f4304896f0e7602ec77a8bf5036e015a071c6d30cf2107407880e301aa15ba078c7d105d20bac63540e380021b4c33c841d0fa20b542ce849b01c631a46308c6b0bb21c7401481af1052008c2ea40e38182107206ac2d71339030e1a885d481571fe42b940a58ac6218c43985750b06319c53840518766182c0618f66803301445678b391bb21b440458b430fde0f5c39a800116820ebc59c87d9082626bc4198ab5013e006202bc0570aea24ec3d1855108f2128c262408b800220945a0408382b20b5c3f98b0280a301440ac816b0abe4e8c808800102d6157c598943700c101fe4d68d6d00710146000805100c72d9402dc82516cd014601993a300a219e44128b3320ca172402d89af0759016e2e48ce718be051c5388d0117ea158439d87ff036e21fc2c1405180024e8c5bd8b31286e172413c80010cf217244d78ce719d6051c9aa8d01037e00042af8a230182240ca288507027500ce000820a8063209456f4023859a0da41f4912f0f1a07dc1f740219ada4c8200ccafd1b8e2c42001c3bb07cd000601080010d4e00c400180190fd2174c2ec85350fda06ac0dc87eb05361072001c00300020f34010875127b605445104001800600843f587ed0fd21f9c018842b004618740198817223e006429a835d071a1c743ae85d70bb20ed42e9856f0ae610dc2dd8425025e01fc0208565015618bc1aa82d703421a1c3448051103227444e788e31172262471f8fd3093a035400082c080a30fe41fb84330ece3d3469840338042008c30e80310f35008e0118019076a00cc00c8535083a030401885d906aa288412b80030042201c2fe87eb0abe1fb42b982d70bae10ac21b873502c21bc4020805b1ece0b3c4a28949074a06bc492888f0d5e041c23a81571cce061c2a785de8067008c00c83b500421fac00c841d0abe1fb42b982d70fce15bc3f485d30a6a00cc3ae812f022a1a0431a88ab13160cfa019c41d006217643f5855f0fda) (ReplayFast.packedGroup 6 0x10dc0ee898b138a031c3998711100a13541d98575118e3de45e583fd025507764718deb04f1008e13883b904fa19740114071803217447ac8407003217447ac8115059a077401a81ef0cee0634065807083df15649c641dd9eb219c4336818d0316156400890df00d608fc0114115822a101413d84b3251506861cb8ec51f4500ae0028161076a027c4be86c5093e22340ef83710bae10dc0158173803217441668369008a16c489780350c8e10340fc81a103b9040e00283710cf215bc0ec80ab02c20ed400c81030bb205cc212856503de08ee3fb857283df0b5c62e89c282e717440b98573020e0db40a4818b0c961024140867082e717442ec83710cf2058416b83a7067a26a42ce871d087e053a081c0050ade076408187f7000a05841da8573013e253421280ab02e610da081c7f7000a076421b856f01560ed41b881610bae15cc081802b8b3a027c4768d8703de19e44be8ef505ae27ac11d87a10ad611e44548f7311be37ac0154103800a05841da809f12fa00642e882cd06e219e40b78369087e127c3c686c703be44bc0a281af020625e2055c7f5000a0a140558005084a0ed41b88161013e25f41438436853347ac2ce4285800e0062140d0b505960ee415d427b982e092c9ab427992e6351c34c86970bc606dc23c886f068222aa000c0010ff5012e000804a80f3000403c427780022a5a0ccc0010331037e00080de84eb0004617427380021232134c0010fe1098e0009430830700040c14259800250da127c00122a9091e0009202848b0004453423980024eda115c00126a9088e0008c50841700048c3420780021c02101c0010fc907f600087e283e300043f041e580021bd20f0c0012395076600086e48367000492741ab8002483a0d3c0012355069600091a4833f0004511417d80022db20b3c00115e90586000849a8277000458f412f80022b72087c001168103de0008b7281bb00045bd40bb80022cc2057c001169d026e00083dc810700045b2406380022b0a01cc001161500ae39d8650800b00040028b65017600040028b65068a001401587ef1c5a020c01c93a302d62d1c2b28917135e20d43ec4039800200ac0028ad516ca00643f98b03013e23b432485d1192e16c406880390f1e032a01cc823150e0f841038aec80570004002806280470e5c7b285b2800f184c2e881510c7e19c4336818d0aae0e1c25a809b0b2d001600080070dea001c00c800502b21b440118039005619242e88c970b621fcc068849f015e23b44be8c7b19be077c3b488311402208c57883e1040d02be04f8831160d00ae01180070056008c00280070002056404f80f6807300040118005000e1b443f787f30fc620c40578abe805726bc6828831228d008e0008005000e00640ac86d10036008c32487ef0ba2325c2d891ab185e127c6cc84750b26279479d4023800219e40b58b4f0aca245c09d401b80020b5c01c4007803200140ac86d1000e006c01586490ba21fcc2d8849f004625f466f87691066208c3d9802d9256155c475402b82b21fcc01189af1a0a20cc2e38b128047027c75e401b8002001c002801902b22c7c00d80230c92174464b87f30b62034458582d7073600ac4768a8900f100ae2e88ceb05f602c478f8fa28047000433c816b169e159403f812e8037000458f87ef16da288c33c86d102b205ac561801b0fa215942b58b4f152e19243f985b11616127c72789b3073640944be88df0e521cac66f8c2d10f2230c3848392803700045618b1f02b23e2c01c4007800200143f7801902b21b440b58811000e0ebc00d82cd004619242e887f301ba16c460f849f005625f463d8cdf03be1da44118e13001e3e744b48557033e2582015c6790da2339c64e8ceb013e35e472489170872431c8648afb036e15b423a8d470f4616342ba85fd07662012011c023135e1cf468240238fde0ebc3cf86790da205ac6738c9d013e10e45f990c70046245c2b28b4902ce2c92011c1b7037e1fbc1d7816b05b60bb440285030c0e15d43d183330fe62bea00dc7ef075e1b4400d897d135e34142dd80230c9216c424f8cdf0ed2208c709800f0a32155c4f8836d0f91008e3f780230fe600aa011c13b0037339c04f88c10fe62aba003c001000a00640ac86790da2001c598914b00022cc43f78b6d144605ac4da89ad00fe2f1c5ca87d10aca15b42b5852b169e325c3f980dd01a22c2c57a820704720c92003c001000a1fbc5b6801902b21b445619211000e25f44d78d050b76171c5a78649192e1fcc2d880d11616127c2fb93ad15ea1da4543400780022b0c3f78b6d085619e43688ce719d623043cc87291662452c0008b6d144605ac4d6807f0fa20be400d83a510f22152002c0010dca0004307810f0fea069456f810f000e001400c8161144e19e43688ce719d6027c586802d16a217440838b332296351c2e789b5135a2494011822302f9008e6f5900d05aa06bc0118af682fb19e43cf85e302fa3dbc48b82db0682015c23c84a309ae2262016c5c7005a34120bec7d102f900b64d684c7136a2f1c33c86d1040215942e388a91ede309424e82d500590696412800483430da488b853d08a9063e2e1805c820f17443a4861f031a0eec083867082fb21bc0db8d78821f006408785d102fa184c31f8151031e19b20bec005104a2dbc56f83af1c5a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b742af89af136e338c0308ceb18b6180c23b8ebf023208220a1c64b0316174436d867124d63c0a095c42b002a001c002868b104a067c05d86dd0256043c2af80510b9226bc4da89b718be33ac5e38c5b062e0114060806108ee050c031820900823afc1ec81570233061c08c83411149050e37b82cd002e05f44d0888d05aa077c0b38369045904ae05d86dd0b3209dc018812d00f61fdc85a817d059602a48a5865d136a2f1c3628129893e3fba054c45d08b210141bc407b8ba23d6474f8591002212d416280030e6d00c62e886f7059a06fc7ac8e9f0b22000c25a8736802b029400a857302c20ed404f894d0ade00c40038005086e05fc0b0809f11da0b5c054864b031615bc2e8843f0db619c42ce861f1c66061200ac0a5002a03740a18ade802b0434018842b02aa001c002868b002a0b5c03d8825033e043c2af80bb0dba01442e48f75135e1a1462f8317023301444db8c5b135e33ac060806113960bec24082650b3e194c45188b5030e08240e1407b8316209405d817b015e09dc32586db087e19c40b3861f110a02ec031841707d500c60188573014a001c1da807b015310740b08735097501ee00383b5086e058404f894d0ade05fc0028007076a10dc0b0809f139e25f41d382d70ade166403d85fd037e1b3437b85d9012a174c01487890d02452429586c5130e20142518819138a0fe4455856d04a9025630f8761216a17443c68f390aae196c0088241012a16c203dc5d102c20e9c16b8fa30b1a3a7c7ac80b1092612d409482fb0256239446f88e30ba600a43c4898d138a1a044a98d6c8063001c002807b0bfa00c406e812f007202ec16b86dd014a05ec05780a9021e157c02885c91eea26bc34186850d02317c675817d0af615f43a1878d090236fc43f8e6100c502a6002800700f600c406e812f014a42d430f876100720b5c05d819f037e1bdc03181dd0732452c2e789ad172a0fac0b3811903c202a40be411985961e3408c8f39057e11620eec6f700c6174401c82d7229626bc67582fb0162164c23a85330002152c3c68f38837f42d4165861f0ec2267c3e58dfb0cb612d47f74031806220940a140f18dba2bea03dc00700f600cc0de80f101b906f641281b7815e02ec0bdc6dd0b86241c02e407b814a00cc03d80dd02872c345998137813e04da03dc42b000e0014412819f007202ec16b86dd0286043c2af80510b923dd44d789b70d02317c6758c5b02fa0c5c00b86f700c60304030804100f612041be83d8828702ec36e82d7033e17447d1858d1d3e3d640588387092604a4008812b058a07840be80452296173c4d789b5015233ac5e3806305fa223437b934a82571d0c3c6871b0492494a00ac8250071001e3fc8007002a2b7c5868b430ade037404f89af1666014636e85c90fb10056003812b02c2175c1da841d0ae60b5c04f894d12fa273c0528437028610942ae85bd0952400c028817b0ba600543c48681199e05dc454828b046624fc50880990b3d05ee20e842502c20ed404f894d000a10dc94e862b110e0e9c16b826f1ff617f43388181031608240bd801682bf1bdc16683e9002d050e0b083b50ae6027c4e783a705ae10742cc87f50ba600543c486810286206406082fb11ca237c4c68c2d0e261c443a58220828705841d382d70bae0fdc1fc80c105f6248c47288df11c615842b1898d185a271449787130e22201426982370c162402098c0c1124504ae052810d000a1fd40038825033e043c05d803903c205f434086dd0b920b5c3ec89af136a26b44db8ceb1c322f1c62b8c5b0ac2158c3618ef503be04ac031852307f220640ad820882571bdc1668045193e08a2086c825025d001e00380a4820302ec05781e109be05f205bc6df0dba2aca003c005000e1fe4080857302c20ed42b78437084a027c25488ed12fa02dc2ec86e10d8a1fd42e940b7816e0a62080c0070202037405d80af028e1b742e187d9136a2f1c36281038fea05f2080c7f9000e209456f80f196662d4458686dd0b86027c49440b7859a1bdc195861306d202ac0c682b68157097c88b845a802f1d0c0a44005800a0dc40a18005002e267400281610156175400b87ef0ebe0ed406a816b0032027c47680b70b3a34b41f180d1192e0e2c21240b7800a05841da809f12fa0dc400b87ef0ebe081c05584710baa174c06a816b003210dc29580ef084a159425480f11ee6248c3e98e87052626fc281847911fe06fc0db8335016d03be2e8864911d63fbc29b80ca815710ac00280170fde081c3af85d3076a03540b5881106e2175c0b0879f0156176403884370b3a20e436989d713b626741d3809f11da25f429593130ece0fcc306832103da21ba055c0d502c226a41d3899c80e3104441e878f0249005e00b800502860dc200bc017014900ae3738d32802f00142b781d9015610ac1da837102c2175c00c8679020600a42e98789002e17640de896d12de25e462b8bf717b6131c48988e9111a1b146c991491dde031c399871117f6077c24f859d0462136c2b9802b084a18bc2b288191d0e0ffc1a080ef02be232c2f78be7100604c40808300805710142e885b1006a0af408681a0802f00142b781030f120dc433c81d90156005c002856f02061e242e9802906e219e40ec80ab076a05842eb8019005615cc08a859d05aa01c42fe90b504ae) (ReplayFast.packedGroup 6 0x7643f781f10d02001c091812e800f19240b5812f000626d403f8bc70abe091c094810e800b000c134883103b200143f981fc800b027c4d7914b1659000e001800502b2001c0b880c2800f00140ac8003039201c41aa87b0800b000c0e4833900360ed41aa83510bb21754166800502be0cac37b846f0ec208e40c69117197a1172002c01b076a000c00284250ade05841b884370e7a1b4c00385d3050e23344be87f9013e163a003c425076a0584003809f0475001e4a6805d0fe9001600d856f014a0ed400181c906720d542ec82cd07d2006437b815f0656001400380450e6a10749ad82c7018200d4008806b0152155c196896480330ed400181c906aa17640b0801906e204542c78437013e1b4c4be80330ba61b14446849f03be05ca019c00303920ce41da83550bb2006421b83710da619e40b081150b1e027c4be8ef5074e0b5c14282cd07d2175c3c6816f093e0a4c66f8c7b102a077c0a2896f185a22a43678f9f033620da00dc03306b2000a003c6f71b76216a002c1f50e99000e00d8161000a11c400187ef0052174c0ac80d50bae05ac3408007084a159445488ab137e237c4c58009100a0be417d80c70bfa181430380b1086e12a42c885bb0df6365c06c85dd0e221c5c3be825b14ad001e00187ef0036174c0b0800508e200a40ac80d502d619243f98007021a348c30081550839001e001816b000a006c3f980cb0e6a001a00dc0ef000605643f7816b01e202bc0be801b026504c636e831881e303bc002800302b21fbc0b587f310661dbc5898af9161e1a0416b812c81df000c0ac800501e204ec3f9803907361fbc0be816b0d0203bc087855f026103be00187f30c9200142e880ef1c8503c600187f30c9200140ac816b026e348c0788155800619246ea413780061fcc0ac816b019603c639a8833162212ec57c40cb81de000a018c16b015e05f42b2868100fd001600180050062032c07884250b3a05ac2b287ef0ba60f1c21b40f18196000c0ac80f1015e05ac00d87ef02fa04ce34080bb025b1b749a64127895201ea08cca1716922bbc59586bb157a170c01e87d881e3032c018800302b21fbc0b580f10fe6413c08c8565164a04dc57f41198e7a2684476894d135e1f6436e8b250d722b92078cb4915de24cc59540cb8062000c0ac87ef02d620443f98c1f019603c40b085d3005215cc20e83a70c020432078c0cb000605643f7816b01e2043c0be80bb0abe1a0403f805081e3000c0b587ef02b21fcc065812d0e6a00c44088c1f024e03c404f89af023103c634080f0825b2cec2e6812c824f000c3249251019600c44088159183e1fcc3f7816b000a1bdc1668127008a1cd40ff8229035e04b434080f1013e2fec4d788df0fb222a436e947a81e32bec57e80f11ee904b65828b3b051e3392086c161100a26fc61689c7131a15cc2ce85d70d02031c3b8831f0ada15ac4678841046e0e4c2f58716819b0bd441180110ed2055410b40cb800a000c32485d10b62032c3c78f590c3e1d847094031800605640b587f3006203340868161084a03542b9841d074e4f82086c00302d600c406683910fde1fcc0ac810d0072080c0be82d7175a01c4031410d82d60e443f787f300e2190c08682d709762cec5d68ab4821b2bf48098aae819b000c0388649019900c600187ef0fe610ac0ac816b10221e7c018810d02c2175c21280d50ba600a42b985650d020e9c45489bf11be2014302883900e2276442685d8821b000c0ac80310fde05ac08680af02fa1594340807f00e2018c095c85901750436001815900621fbc3f9831502d61e7c038873d021a046605b87d8821b1cf44d789b5135a027c5e384c715f62c1457f80f1155e137c24e86810aca45240ce4031882200566ee80fe800f05842b983b509761072001c0a5006200540038003023210742b783b50c86043208cc0070062000c212856f002a001421b873d023204cc0954119886e15bc212873d023204ae2ec86e1119a1fdc2e94003806215bc1da8015000e000c20e8735021b03043fb80a982c2402c49f8bdb0abe175c2e980290f121a0466288a90e220ec41d982d90351000e0028007002a00c42b783b50bae05842e8812d0fee174c01487890d02000c2fe861f216a06fc3b0812b05961b34054865d02ae25f4086415784ae1a0464e8ceb131220143998711076608c426a84db04fe178c1a081af0d4a393417e40038ba204b40a18f590b1a00442038493058a000c67f81a0806300c40524095836e0372030c0e708320cc2018c015000e00143cf806115be00c45a8809502aa04cc56286df166612a42e187d9136a26b46388925178e131c60e807a812b2d442b280dd16661b742e187d9135e26d44d68c5f18e224945e384c7183a33d43188c3916a22ccc254879f02322b1403dc0130082079c14486c88063018456f80dd002a001c59986dd0062050c03d403180c20014003801516661b7456f80dd006201ee5a186011fc900c659986dd15be1744018807b025a187c85a80950ec20b2c5b786810152452c32e8669136a3ce45e38769021b04a43604061821a001c03081bc82330cac3fb82cd0256187c0c692d5023104ae195876100d6074c3b14119859a1bdc1958011110a155c6fe896480c310ac00a8007000a1a2c09581550266050c412819f0176018c087914b0182)) (q (ReplayFast.packedGroup 6 0x27e001801b007a00e400b810f011a019c03980bb174e4a04057824f013d005e00181cd00c6037400b81670236040a01ec03d03b102a60018ff501621734805403d800602a44128b0d0036073401e8b430c02030c5628af703d20b745a1855f166601442e489af175a317c5b7857b0e8611d435781af0941030e00180a9104a00f45a1801b039a2b1436f879f00022d44599921900a212a44da89ad18e224945e384c7018330746f3863100f500f60018825003607345628a2701822bdc0298b51166600f442c40c180b2006a054c1d900062094586801b039a02a457b803116862b140f482dd0dbe1e7c513842b166601442e489b5135a31c44928bc7172a2eec6fc83f107e6128411780d30082098446a82150a5e149426640a98006209400d8017168601cc046806716a209b45999219174e027e0288615135a33dc37640278006440401386ae811346142fd405980060d8c0468e0d0ec22e9c249861b2756165428d807d09c21abc88b830908ae11540c580888063000c30987f500b21d8401893ab039e124c51e8bef21e60b2c13f823d013e155c008864520fd027e79c821b0cd900c602c809f0ec202a4001849309221a9401840a98006184c3578595171e01f42ac84e51ebd01660018613031a0f2c06481530b2a344c02c409f853e000a033c00306c6019c0c686192316097c88b4017800602341b18e0d0c261d845d384932756146c14b85948003000c0e68363011a35fc2938bb11802039c0008743002e1e3435287c709d20222039c003039a18fc1b1808d0a4e2ec46bf8c0103ae0cb44b28ba7209213942fd405380061744872910300d22e9c1e481d70ec20b2c3d7827f0542481c0678b8f006a162c7ac8c270ce1010e5348002806301f4903401b814a00c404186d1003602bc06e85c70fb226d45e381b70fea0402018c01b104a20c45138b51161a2d9c33c86d100622bdc017c2dd0b8e036c3ec89af136a26b448b8bc7172a131c2b48567177a37e414883f303da132443286c11c161dec0174031800620945b386d10cf22c3400d8b5103b20234018826d168616fc3ec89af135a327482d867f008617f4029873b19c1014e48b82e518be289c01b40438da216fc3ec89ad0cf219fc513847f11b6228442e89af122e0b9442084c7136a2f1c612848519ce29c44db8c5b193a317c215809f00e6028c0298eb90e760ea40c38043100a15e408540a38aea182c01b409f890a11fc2df84330f423ccc07692b5017e010c75c88728063000c0ec8315104a2d9c3688679161a006c5a88a271062171c3ec89af136a26b46738c9d18e224945e384c7013e1594018849d122e0ebc5b782e517e606bc8c68399100a181c218877d033a2cca04fc82516ce1b4400d8b510b8e1f644db8c5b135a131c4da8bc7135e339c33c86130fea0ebc5b78a4d17e611d42ca80b1166612a4199852b18f60a4c0c98433020a16a40ad863c80eb18ac376403180060d8c7068b51011a1d242e3849d183a00c41f4930280631e7c5a882cd158a049c599401b803600c403a80390106043c151800502ce0b740418679021e03740cf89af135a339c48b8b951b0e07b443188af017608ac6808267212901d600d882516862d9c1518005104a2c340188af705ba2d9c3688679144e006c5a181d9135e26b46738917172a01d470781ed10c622bc5998d0117ea1cec84a4075936a2f1c4928b670cf22d0c4d78d0919ce1b44513879f07e60fc45999065042e292484e8074813b06d47e7809d205900c600d803100720374041810f0da220ac2e687d9135e339c04f8259218d027e4da8bc7124a26bc62f8ce7135a020c33c80dd033e016c2af80770cfe245c17280bb030608ac77a80bf04ce015a02dc005010619e406e819f0176096411582670fea07840cc817d012e128c394819311b622bc49a902d038100c6052805b00364e8c0ec88251686289c58685cd0fb226bc4d68ce718be02a45628eb9013e00c405140a9859a01fc051d065218d027e2e6855f0c02402c33f80b5006d01fe001808d06c60fa438e9303075d00c63fa83ae803700c400d803901ba020c031807f02ce0fac47a89b91a0a173c05d407f814a01c40ec401b80623dec2cc80a503b220cc412883100362c34562807101462bdc16e8b670cf22b1451389af136a26b46738e49122e31c45e38b951d7215b43ea880d17760a5429783f305561e843c580411082247409a407180061744872843f00e2445c20686471eb2477c056861b0396463a038c003011a0d8c2e890e506ee462c0348519015a047401a403180061744872805d006202940ec836f059a00cc8db912f054e220401a8c210915017600181d1038e42d4152403380060b341b785d125621a8460a85590c3614642e0818b1eb21f1c81e912e80630294010c0030ba210fc1258081006a004430d85530cd9006e2e886130b1a07647ac838702a10016173800380061fcc00d4003803600140108425000614d41da81610ae6027c4be80330ba640dc21b402182d6000c0028535076a05843f987ef0ae6168c2e9809f074e1a044be8031083a157c3008020806300c436c843680671fbc00d40318c921fbc2e885b11b16174a00dc00303b1006615e8034800f05b40744005800a001c057800303b203dc36b812f04e600c41ac8b90800f000c00280f70dae) (ReplayFast.packedGroup 6 0x1b7c009813b002e1fbc0be86810072067c3cf816b010602ec2e78859135e26d44d689b918be31c44928bc704d62e5429583570416043c00a80af028e05a403d402d801e004c00b87ef02fa1a0401c816b005a1bdc065816705ba02ec36e85cf005e012c9a680ae8097192469180b6805f043c04f87d8805b04ec3f7817d033e05ac04186d1005e01e405d82dd07c6173c3ec89af136a26b44d08e4b178e2e542b6852b005900be04186d10fde05f4340819f0f3e2044057804b005e059a04fc55f1acd004e001800f002e1fbc0be8681007205ac0b1816705ba027c03180bd0176173c9c9801300a602ba05ec00300c61b7c0b1816705ba1fbc0be8681033e1e7c0b58811005e02bc02887350025027e001816302ce0b743f7817d0d02067c0b581cd274602ec09685cf015e1f6432489af136a26b492889a11c962f1c5ca856d0a560334016c2dd1c1e0c8c06b84c8802703ec087400f8026027c016809f001e032c41987b2805b1b7c4198ab08027027c00780170fde1e7c0b58811005a1cf43ec89ad136e2e5462d8ea50026032c05e80d50d02030a06acaef1632343c5a440bd960a1a0405e4013805a005c3f7809f0f3e05ac39e87d9135a131c4da8bc7124a20cc39e8b1915622c4c58791490952307424e8012818312a406040cb8dee1ab4001402d8006027c00780170c9200b42e885b1002a4394691876101c2440a016c017013e1fbc0b58ebd0e6a1f644db8c5b1d4a26bc64e8c5f135a1dbc41986811622098c587855f0afa032c2bd4015805a005205bc0030ba216c487287611711027e001800f039a02dc04f40a7993a317c300855f245a34fc4f3409f8006003c0e6842b002e1fbc3cf816b1022058c053873d02321f6434089b5135a26dc05e8c71124a2f1c5ca84c718b63a9404f852b01aa00bc9898893156e0fcc0f4804114cd035655680d515d1029e001801702c6003c0e687ef02d6014c324873524a21f644d789b5135a26dc62f8c9d18e22f1c5ca8c5b1d4a036407382dd014e1a044d0855f0ada2c8c8ed80cd87c20332053c2dd18be2af45958b3b03d218042af857d014e026407184a1045e02fc13085e281cf2b9c5778ae50c02157c2bd857d0d02032e23b80bf0312032c1a940d9922a317c5708b0515f62abc57e868103d218042af857b0afa342404c84a1045e48b405f8261022d032e53f8ce0801f003c06586d10689032e00b87ef001e38b406587ef075e1cd43ec89af19ce20cc58b93cd1621032e00780cb01b220cc5588859161d03664d789ad098e26d45e3892518e2262406580170fde003c71683af0f3e05ac015873d0ede20cc5588b13161e031c06ac49d024d032e00780cb0fb220cc54c40cb802e1fbc716800f0f3e05ac40889af136a339c5e38439008a00ac03580bd018720cc0618ae2817b2b8457f8afb0aca04c2035cc9d19ce1fbc1d7806b035e2fcc1a2406b8006052c1b29287061e0e640d280c918da201403585fd274e14f433980b903ee1ed4861402b8c92174464b85b101b237b40bc84b3176a02f401540c3805e2c4a007d3a3001e030c39a87d88187005c3f783af001e000c00b87ef1c5a030c4d689b5178e26bc673843902d6058c0658bf3172a1cd406a80e705ba09342af856d16762ad48ed8b23262606d41f9832881cf2b9c6808ae481ab2c145578afd02ca2bea061c0170e6a1f6400182cd06de058c3f78e2d02d626bc4da89ad19ce2f1c26380cb17e606bc89781df0d861da454080c326324944530862b07221f7c92d87bc81972c0c5768dab1671030e0018a8103fd01462e880c2801f005c0288f7b001e1f642dd873d0187000c87281630c92325c05683c905963d0c35180ff217603a490589bc801f000c0288f7b002e1fbc71683af02d626bc4da89ad19ce32744c48bc7172a131c0b180cb01aa06b48638475001e224c2b2867f11520b741728aef155a030c2e39149018e3ae42fe849d0f4211f4042c3ab1009003e00181630c92174406c85b10b26021400740d58006058c7bd8ce70872262421587ef1c5a1e7c0b5881107c203649be80d502321cf404f8bf305ba031c1268333025a233c2b68ab7036a210206cc6490ba229846c185b081ab05ac4088aef155a2ba48a480c70b8e127420140cb8006058c5708aaf101a07a43b486c7093e032c1f0800f287e17449fd40cb82d629844118aff0c560572028d3a3002e032c02887d88197000c1b785bb21ca1cf4022805d006619241599225061501460018017007a0b341b787ef1c5a0ebc0b589af135a339c5ca80510196033c85a80c305ba383c191891703be03442b2912f192e1a7c5a340cf80060dbc1e492608197000c00b87ef075e38b402889af19ce10e44c488f9193a00f43cf816b10220f843508399100a17f4019809f01860b741f989171c9204b42b685e1168e2d2438b8bf3018e065451240c381f23d3c925409f95ca00bc5924051800626d45e389af19ce0b341b78b0317e6011457d81af044a077c363849f09522bfc3248fee807b058c0014017802e029200dc2b504ce084a00bc1d9000600f406e803900360734031809f021e014401e80170036027c06e8001036d027e001803d00360734031801700a6016405780bb0cbe059a00bc1d9000600f406e8039003607340318017021e027c028c16707d623d44dc80510175))) (q (q (ReplayFast.packedGroup 6 0x286c5b08b3d023e2cb2013c0030036442c003833908222a346f28c791c1a020404392d70d5a009c03e85870432087c1f490a2810f000c00d910b1bca077c63c80d102d60dac0108087010602bc33c85c70aca051c7cd40878006008400d910b06d6001c6f281df18f203440b587d7106209cc5a58e2d0aca45a47cd407986c22afa02dc5d12205006e00d81d8804f124c28c802680af0d345724055869a059a024c36100c5006e00d80a480770d7c58b40258006174421f90e500ba0c2c04d82c9225e07d40fb885a8037000c0028007067201240cf803901ba0d841a6806302ce073404186d10cf202ec2e78055021e096400d80af049e051c012818f0c5e253441090fb0076339c2ff82e314b50096001824f015e043c16683e9011a02ec2e781cd010619e4368819f00ce00d40be81e10202009481a930f12fa1cac31582e505c6317c37685fd006d00d63c691d48037000c0e680dd017601540878259059a0fa404680830cf200e40cf879f049600d400d851d00b6157c03c817d03c2047c395872900ae337c44684a303be44bc0d7822b1b4225bc301834680af157c33c897d1306317c48b82f703060b9417180bf00ad01e63c687c70e3a1d248108cd080b7000c06e8055021e073404180390f3e010c3fa893f128a05f45fb8bbf124a016c522405580060b341f4808d00e20204057804b119a05f43c687470f8d012e00180810c36168403882cd07d202ac33080551fc2004427185fb230a012a02ac0eb2056428c93685090bf5009633c80790c6e18e402a897d19be025c0ef912f035e3a1c5f982e505c625bc5ed802480ab339c5e0805480f319e468f84af095a01544a6897d139e169404b88bf103101566738989122e1a5c38882e505c60812024c087000e01e400181cd059a0154003807f011220945868b5116ce15942e38049168618046688b328093000c2e381cd16ce1b442b28679144e02343cf83391c1a02042798b33095201245c190551f424c3c4c184790c5a0b9417182f711a2210466d893701fa15442664049800612a42e381cd16ce1b442b282cd0f3e0ce43b487c70e922dbc3bd877d009224844a6849d09ce336a024c4a90b8e1b4433c8ce7122e1a6419982e3035e10cc024912e8113000c0e682cd00fe0154003882516a22d9c33c86d10b8e02241368b4316664194630905b01ea25348f3408f98be262482d89170e2611fc17282e304661e8c051408980061b4433c800706720b341f4808d0c26168404080ab0cc22ccc254808f12de2fdc36087690f8e145c28680890b29023e00383390da2431c5f98475035e1654897918503ee023c2fd405580aa021e0038825010b0d845624055800e015403c407b869a2b9a019c003059a1744872805d006644bc8db888103161b6c0404079904a3ed2036c5d10c2605447ac83870b19015600181cd059a001c19c807100fe4e8c39a882516ce2d0c8328b330cf21a5c4bb8c750086157c3008cd08087000c125801b006a01c403380430bfa18541ea8e268087000c03382cd0156010c27185fb02824124025cff508863262021d1750005006e001935710a1005e3038084801f41945264007800e006c0578017001e00e402181e48027000c6f287ef0025010e2e3816b0aca03dc36b804b02ce036c16e87d9135e26b402189168097000c07b86d71bca1fbc0ef82752272091200dc007001e00e400b81e5000602ec2e780f70dae05ac3f7827502fa006c00187ef017619242e88c970b620dcc0688511093e02b40c0824700d2260c0408c5b1d6a018a017c1110c060e7c09e401b8fb200bc4da82dd178e059c5cc8244800f003c036801b000e003c00b8e090e6a1f644d789ad136e131c62d8ea51062000c0b58b07167a2cb42af804b169628bc64191e68097000c59e816b0fde2da40538af106c6106c6f24043972a131c211401b801e01b4007836b000e005c00d8831001e0dac003801702d62d845838b3d104e2bc433c855f2111006e001816b06c610443f78657034e11541cc8831167a209c30087d9194a2012003c00f00da000c0078017000e20c47048b2d0b9e1f644d789b5135a26dc5e38b9518b6006c1b184111bca31e43f7865703be03440f88cdd232a06043b48109024a010455f402d800619242e88c9706e63e6405690b903ae0f24188401b800605ac5838af100360b7402181d506de1d3c1878565169619242e88f992175006e5838af1157e0b740f4828d1bf233ec5a54007802e003c00d8831000605ac5b08b0715e22cb416e82ff1696174464b85111f32001c5da83668037000c1b583630822379463c87ef0cae116c0ef80d1034e38b40c0883116c22cb42e787d9135e26d44db8ce7178e316c86386c7097e0422009c1df04ea0912007c01702d61e7c3f7800f007205f43408013027600b403186df009602ec00d80550416088c4788bc70055015605d80410b9e1b7c09d87ef02fa1e7c0b58015015e051c0f587690efa1dec02a891f09fa05a44aa849c80ab05ac0578565028e02ec2e786df0fde05f43408bf7098e1b1c0d98cdb03be078c31580d108660cdc22f892b096e155c2a482430586021a00dc0410b9e1b7c340819f021e21642af89af136a26b462f898918e224945e383570a56015411982b500361ccc11787170d7e136c266818925d1012e007802d00c6) (ReplayFast.packedGroup 6 0x364c40685d30ed21d2421b836d05720abc3e2403380e2006c01940438ff2001c025856f0ae6010c2ce805b00c6176203dc3491db901e62e9878906922f2a031c00706e210dc38187350d69016e003856f0ae6010c2ce83f50372012c20e83710cf208043fa85d300521e2402d84250dfa15744c589d10ee205dc836871112de08cc11b82350c6e2844458891900f6094c34e405b800e003402a856f0fea1e2401485d3008606e42ce804b083a0dc433c863f086e1c0c02286d320a604147b98a49094e128c2b1896f17ee2f6c44684010e22077c3d280d9125a0cb426e89652549010e0038573009615bc3cf87f50ba600a43c480430bb2001c006805506e21b5420e8679086e1c0c39a905302ca0484251896f12ee2fdc5ed82f71dde2f7473388db09e9010e003841d06e2010c2129057086d010e003809f083a0dc433c84370e061b4c6b4804280971fe4003806d084a15bc2b9804b0b3a06e43fa85d300b632fc4e88495086d016e00380550ba6109406d83710ade18dc31c84370e7a0a1c37d89850ace15a447a84c92105012e003800d0ae601b42128371013e012c39e85d9086e304402087f50ba600a43c4828720aa25f44c18bc713120bdc3998bdd046a147c129891913a6284202ac0070bad00360b0800782060154006800700b61b7c03180ab0149016e0528055001a001c0558825181101569d1800d800e1fcc052805b00f2043c2e6808300aa1f644da8bc701ba003400380ab0fee06aa041c079001a0294003803b013e02f407c80c91f7249b462c4079814a016c00680070156018c0ec805900a6059c05d80af0cbe1fe202dc825001a001c05280ab010a076402d80910fb226bc62f8b43158a00ec08b900b015202c457b807903d206bc2508b3280b7001c0558ac516660164029859a809f03e406483de80931744075805a8033009437b804f15261d8404780cc801b001c3f980a5000e00ec00c81d9001a027c20280bd01de0424035806912ce0312006c00d03b204640be80dd03c20064087808300aa0a8c4d789b519ce2f1c04b81ab03be006c166912f035e037a00cc0070fe600640ec403781fa020430d810a8033001c00c87f30149006600387f3022e003408c80dd0032018c01b81ab178e26d4095403781ba0064024807101290066003803b003603cc08480b3080a017405d805502f609da006c10303b2028c00c81170232003404586010abe20945628b67144e02145b7867d049a511c4d781970376317c01b80a12015028e0608019814a03a408b879f02320034003803b104a2b145b3808516de19f4a2389af136a26b40d78ce718e224945e384c701e201e452687d508ea127c05180070ba2050c2c690b9003216da074c8250781022e0458b428183209404840a3958a2d440608b32801f041c0a1814e801b040c0528007001a371c01d8119104a076408484050b9a3ed43ec89af19ce003a006c0070fe6029400387f3023238b400380fd01d202c407981af0076047408d882503b204240518b6716a210140c086990b8e2bdc7da897718b6003208ec0070fe6001c052801b01e602cc08e41038fe6001a074c0e9020504762e8805c82370ebc08cc7f7000d045e3fc80068007052c0014115a756000a027c04f000504465c78002821b21f4001410b8b96000a084c6a100050416159800282070fb4001410186ee000a046c08d000503fe2d0800281fb2a3c00140fb974e000a07ccff5000503de6f2800281eb073400140f381e6000a078d18d000503be8c5800280fb01f400140ed8cae000a075d0e500050206040800281d34abc0014005800a21aa073d2d70005038e9d3800281b34b4400140d5a50e000a067d21f000503367018002819335fc00140c59762000a061d03b000502f66568002816f3df400140b39c1a000a055cc470005029e63c8002814721b4001409f86c6000a047c0c9000502261858002810f00140e2407b800a070203cc311000501ae186800280af0c3c001403b876e000a01cc3c90005009e1838002804b0754001401b86de000a009c3650005001e0038013018a0b4400d80cb03c9006e012801300360792012c013000e0d7c09d401b80361fbc0038013007605ac1d780250e6a076c4198b1104c62c52012c01b0fde001c009803b0fb61e7c16880c502d60ce4013804503b61ba4419802500d62c4c490894d12fa15945c182ef0952336c24e877d09cd009e003801305a2031419c80250e79004e001801b0026001c6d4804902c620c403c40138006001c0098055004e073401c40278036001c00983db02d60154013807b0c02157c3f78735075e334402b403990623daa013c0130036001c19c8045019e009c07c8003216a3834040805d015a172c0f99338804f0d3400340138006006c003833918f2009c5d78003004e006c885816b000e0ce404386430112067c01c8083021e03dc33c827303e2004c0d38275016625f2044c003004e006c0b580870722190c885836b1bca077ca14841103fa20c413990c303e2286c5b08b3d034e38b43b491950c0225f453c8487011d021e00280030036442c013800706721044546942918f205ac39087ef0caa16ec043819f0072020c087817d04ea047c05d4087800a000c00d942918f2001c19c8411151a19542dd87ef0e42442c013816b024a1da40fe883103e2)) (q (ReplayFast.packedGroup 6 0x1fbc2e9868102d600542128565001e175416880db003e2672001c00d000e00040b58015084a003c2ea87ef0ba600a43cf87f30ae60e840018805193a004c2ec88e1086d004e006800700021fbc014816b0ba6003c2ea87f30ae60e840018805138e26340638015084a27240b483710aca26fc33f89c512fe0c5410084370da612a41c04003800e003400087ef0fe615cc1b8816b002a10942b280290ba61e7c2fe86070c0a000c2ec86d5086e238467389a12072291417284790f59000e00380010fde1fcc2b98315002a109400785d50052174c0b582010026000c21b8045004606bc06a80cf029a02e4636809b104619cc3da80e28047001c00684a906e21b4c2b2868120723a1c4b7897905c62fdc0b4852b07010056003800d0002003c2ea87ef0ba61a04014816b0fe615cc1d08023002a1074004855f0c0227144e389bf1392250c4448891131a244c3b880cb0e6a176421b8cc51dce0d6c02086e1005e026405a84770056044c95a85ee8057015406386810272148c3be806f0421005601180010fe6192400780490ba2005403287550b62348c0704023801a001c00087ef005205ac1b8805b000e00043f98573001e17543f785d30d02325c0688437002a1b4c2ce82d100562f24544401d8fe606e2007c007001e03d42ec8001007a167400e842502d615940038022803b001c000803d0b3a003c07a85d908561fbc2e9868102d61e7c3f980530ae606e420e8735086e0c4c2af801d0692010444388ed11560fcc08992b501ae21da00ec00700aa0104370859d069207a40dc85730d021dc400e8edd192a449445d80d307e21dec4fe82b9041e06c446a401d800e16742b981b91f1a37e2007c007000200f42ce816b001e10942b2801d0bb2008e35b8436803b001c0078425000200f42ce80db02d615943f785d3086e1cf437d81b90076102c084400f801a001c02a8371085600043f785d30d0200a40b588110f3e1fcc01e8573001e10742af86010ee224fc4df8017100a0ea439a883900ee167c4ec400f800201442e88649010203ac03480ac800302940038031083a008c007856f01ea176401a85d3000200cc2124001800e0154006856f004600d401487890ba61a0400780f50bb200c420e86010abe00041bf868b086e1b8401b859d03d232546c982df05c225f44c28c5f193a26241c288050e261c4412e84d509b6278c00e87a32016160446588af09862f9c043820c806f00ec04f80bd009d00d63fb800180020292019c4370b7a089a000c007004615bc00084250c5e003c07a85d9006210742af8573006610dc2de80e50dc212a445c89c113a2077c0f488190b3a0f840804033801a001c31786010abe1e0c3c284370b7a039437084a9129a25446d88915178e11dc79e945d00990006003800d00aa008c018841d0abe15cc007856f0066174c01487890d0200040dc8771034622ac4df86351316005c09c4033801a001c00780f50bb2008c018841d0c02157c2b9856f0e8600cc000859d037210dc1fa81e90dc21cd402083491b920b4c47688bb183200fa019c00700aa003400780f50bb2008c018841d0c02157c2b9856f000216740dc843707ea07a440983491b923b7447688ef0d0a11a462f83a913cd00c605280070046003c2b780f5006200cc2ec84250322174a019c007001e008c01884250aca001c21b810d0bb2016435b859c8063014c00740238ff20294003857300461094007856f01ea17643fa85d30f121a04018841d0aba01ec0038023084a10742ae800f01ea1764033808d01f610dc30a86e100ea3e82018c031001d008e05287f9000e003c07a85d90ade10dc370806d0ae601cc2ce81b903d20fd43fa8078801f029400383710ade010c01980370bb21b54007841d0046109431787f70ba600d410e859c806b00ec04f80bd00d6024c62c4023801a001c021800f083a157c3008371006600dc01180290069008e003800d00aa0db43818437083a157c30083710bb21b5433c879f0046167439a803500c63684773873905c201fc4a24023813e02f403087490291003e003800d06e2010c01980370bb21b541bf86790ade003c21285650c5e012c2ce81e90fee174c01487891b2632544be898505be339c4c488f51d721c4c0638a2b07fa017a007c007001a0dc42ec86d5007619e400780710ba2174c01487890b3a364c4be8ce713124c345248713035e11d411880890b1a42d424c8023080e111c2ab8e00806f0034003856f0fee174c014803700b71074300855f006b001c01a841c806f001c01b85bb0ba210dc21286d3119900ce003805b008600cc041857280f716741fa81e900f5020e003800d00aa0dc42ec86d5083a157c30086790f3e10dc381873500c636847738cd105ca251439c807f924a027202dc04300660034003841d0abe18041b8805b0372018e003841d086e1cd490b405b801a001c166841d06e201fc01ac4370e6a3342019c0070ae6010c1b886790ade00cc21285650c5e00d42ec804b0b3a06e4788404b800e0dc42ec86d5084a19e404f808d016610dc1b68fa10ed204fc3c44035800e010c2b78033084a18bc2b283710cf200d439e8282806b001c166801b011a03fc1f480b3086e00d436981750ba500ce003857306e219e42b780710ba216740dc80eb07ea00cc2ec86d503d237244788c71178e) (q (ReplayFast.packedGroup 4 0x2c2e9876b0d02168c2b981b90ee222ac0bb8e87137e262c11b8233002e294426a80048027000c000800d000e00240b5800f084a15941b5800b0ba61dac34085a30fe603dc2b981df0e4e25f464e89891342005c17282e304a1003e000800706d6002c2e98009002617643f986490ae6003c2e88c9706e616c406880ad093e00e400a859d069217da00ac001013e1044076845480270004004801b0c92003c2e8802106e601747cc90bb00ad003e000800706d60dc400585d3001205ac20e87030e6a004a005c00104e5002600081d88007000400385348003001c000816b0fde174c014800f002a10940018643133a003402a8007083a18042b285d50d020e840048cc5138a271c4df89c9017e02d44a188b9115626342188169183a0b8c3be847b008e08cc26d87168007001c005859d000610dc000816b002a10942b2800f0baa1fbc2e9868105a2036c35b801f0bb200642b9400b800e00340008003019617643f785d30f3e05ac21b8015084a003c2ea87f30ae61cf40f588e1193a1df43bd80410dc20e842b286810052268440282e505c617f401184750b2a023c3b086af022a0444013800b00fa156463690a30c9e19ca011c00709521594265891f124e131c0b48cf5008e177444d4013801a18046668a488007001c00080030b3a) (ReplayFast.packedGroup 3 0x40f28001001a001c004800b0b46174c002800f0fe6001c00184370db21dac340816b037200444d284248023000c0008007001a01540dc8573086e1b642ce876b0d0205ac016841d0626157c4be88a902ee100449f823313cd003e0008003000e001400585d30012027c053841101ee034421b800f06ea02dc0fd82a9104618ac32488710849003e000809f082203b41f480a70496049401280e7151a00442a080c324da15147174005800e002c2e9800902d6003c21285650026001400180070b3a007425e40058fe60004003800d0006004c004816b001e10942b2836b06e2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466246 : (runProg 6 (evenMask 217) (s2466246,get4 s2466246 0) p2466246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  intro h12 h51 h58 h59 h64 h76 h100 h112 h115 h122 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3173 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z951,Z3914,Z951,Z951⟩,Z1558,Z2335⟩,⟨⟨(R u71 Z310 71),Z3425,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z3990,Z1110,Z1110⟩,Z1704,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u12 Z542 12),Z3598,(R u12 Z542 12),(R u12 Z542 12)⟩,⟨(R Z1295 u58 58),Z4081,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1921 6),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨Z739,Z3789,Z739,Z739⟩,Z1430,(R Z2142 u58 58),Z2821⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3257,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z992,Z3934,Z992,Z992⟩,Z1581,(R u112 Z2369 112)⟩,⟨⟨(R u1 Z376 1),Z3469,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1148 71),Z4010,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1748,Z2579⟩,⟨⟨Z613,Z3653,Z613,Z613⟩,⟨(R Z1344 u59 59),Z4101,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1965 7),Z2755⟩,⟨⟨(R u1 Z809 1),Z3835,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1485,Z2188,(R u64 Z2861 64)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3319,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1034,Z3952,Z1034,Z1034⟩,Z1615,(R u112 Z2410 112)⟩,⟨⟨(R u12 Z437 12),Z3512,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨Z1194,Z4045,Z1194,Z1194⟩,Z1813,(R (R u51 Z2615 51) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3708,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1379,Z4121,Z1379,Z1379⟩,(R u71 Z2000 71),Z2779⟩,⟨⟨Z866,Z3874,Z866,Z866⟩,Z1513,(R u12 Z2227 12),Z2904⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3373,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1069 6),Z3972,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),(R u112 Z2468 112)⟩,⟨⟨Z500,Z3564,Z500,Z500⟩,⟨(R u57 Z1232 57),Z4063,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1879,(R u51 Z2657 51)⟩,⟨⟨(R u7 Z701 7),Z3743,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u12 Z1395 12),Z4149,(R u12 Z1395 12),(R u12 Z1395 12)⟩,(R u57 Z2072 57),Z2801⟩,⟨⟨Z900,Z3896,Z900,Z900⟩,Z1534,Z2281,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 Z3193 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,Z3918,Z972,Z972⟩,Z1563,Z2346⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3434,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),Z3994,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1715,(R u57 Z2506 57)⟩,⟨⟨(R u12 Z552 12),Z3610,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1312,Z4087,Z1312,Z1312⟩,(R u70 Z1938 70),Z2704⟩,⟨⟨(R u112 Z769 112),Z3803,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1439,Z2158,Z2834⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u64 Z3268 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1000,Z3938,Z1000,Z1000⟩,Z1586,Z2380⟩,⟨⟨(R u65 Z396 65),Z3477,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1155 71),Z4014,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u51 Z1754 51),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z630 u69 69),Z3661,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1348 u59 59),(R Z4106 u100 100),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1973 7),Z2759⟩,⟨⟨(R u65 Z824 65),Z3841,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1490,(R Z2195 u59 59),(R u64 Z2873 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3324,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1043,(R Z3956 u100 100),Z1043,Z1043⟩,Z1621,(R u112 Z2414 112)⟩,⟨⟨Z466,Z3519,Z466,Z466⟩,⟨Z1202,Z4049,Z1202,Z1202⟩,Z1822,(R (R u51 Z2619 51) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3715,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u12 Z1383 12),Z4127,(R u12 Z1383 12),(R u12 Z1383 12)⟩,Z2005,Z2783⟩,⟨⟨Z875,Z3879,Z875,Z875⟩,Z1518,Z2237,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3380,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1077 6),Z3976,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1659 1),(R u112 Z2476 112)⟩,⟨⟨(R Z521 u76 76),Z3570,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1271,Z4067,Z1271,Z1271⟩,Z1890,Z2661⟩,⟨⟨Z709,Z3756,Z709,Z709⟩,⟨Z1406,Z4158,Z1406,Z1406⟩,(R u57 Z2080 57),Z2806⟩,⟨⟨(R u51 Z907 51),Z3900,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1538,Z2291,(R u125 (R u121 Z3136 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3211,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,Z3922,Z976,Z976⟩,Z1567,(R Z2355 u48 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3441,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1127 7),Z3998,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1727,Z2554⟩,⟨⟨Z590,Z3619,Z590,Z590⟩,⟨(R (R Z1320 u89 89) u122 122),Z4091,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1946 70),(R Z2721 u61 61)⟩,⟨⟨Z792,Z3813,Z792,Z792⟩,(R Z1452 u61 61),(R (R Z2166 u105 105) u122 122),Z2841⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u64 Z3275 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1004,Z3942,Z1004,Z1004⟩,(R u64 Z1596 64),Z2395⟩,⟨⟨Z421,Z3489,Z421,Z421⟩,⟨Z1168,Z4035,Z1168,Z1168⟩,Z1768,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3680,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4111 u100 100),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1978 7),Z2764⟩,⟨⟨Z846,Z3860,Z846,Z846⟩,Z1499,(R (R Z2217 u105 105) u123 123),Z2888⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3331,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1054 u69 69),Z3960,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1630,Z2421⟩,⟨⟨Z474,Z3531,Z474,Z474⟩,⟨Z1212,Z4053,Z1212,Z1212⟩,Z1852,(R u51 Z2649 51)⟩,⟨⟨(R u70 Z679 70),Z3721,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u12 Z1387 12),Z4131,(R u12 Z1387 12),(R u12 Z1387 12)⟩,(R Z2035 u48 48),Z2790⟩,⟨⟨Z882,Z3883,Z882,Z882⟩,Z1523,(R u112 Z2250 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3386,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1093 70),Z3982,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z526,Z3577,Z526,Z526⟩,⟨Z1277,Z4073,Z1277,Z1277⟩,(R Z1903 u69 69),Z2666⟩,⟨⟨(R u71 Z721 71),Z3776,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1414,Z4162,Z1414,Z1414⟩,Z2117,Z2810⟩,⟨⟨Z919,Z3906,Z919,Z919⟩,Z1545,(R Z2300 u61 61),(R u125 (R u121 Z3143 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3237 u59 59) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z984,Z3930,Z984,Z984⟩,Z1572,(R u112 Z2359 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3456,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1139 71),Z4006,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1743 u100 100),(R Z2563 u58 58)⟩,⟨⟨(R Z602 u5 5),Z3627,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1330,Z4097,Z1330,Z1330⟩,(R u70 Z1951 70),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3825,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1481,Z2170,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 (R Z3289 u48 48) 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1025 u5 5),Z3948,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u64 Z1603 64),Z2401⟩,⟨⟨Z428,Z3503,Z428,Z428⟩,⟨Z1186,Z4039,Z1186,Z1186⟩,(R (R Z1797 u100 100) u115 115),(R u51 Z2604 51)⟩,⟨⟨(R u6 Z651 6),Z3691,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1375,Z4116,Z1375,Z1375⟩,(R u71 Z1993 71),Z2770⟩,⟨⟨Z856,Z3864,Z856,Z856⟩,Z1509,(R (R Z2222 u105 105) u123 123),Z2895⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3339,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1060 6),Z3966,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1637 u128 128),(R u112 Z2462 112)⟩,⟨⟨(R u12 Z481 12),Z3547,(R u12 Z481 12),(R u12 Z481 12)⟩,⟨(R u57 Z1225 57),Z4059,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1866,(R u51 Z2653 51)⟩,⟨⟨(R u7 Z694 7),Z3735,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u12 Z1391 12),Z4137,(R u12 Z1391 12),(R u12 Z1391 12)⟩,(R u112 Z2051 112),Z2794⟩,⟨⟨Z892,Z3888,Z892,Z892⟩,Z1529,(R (R Z2273 u76 76) u100 100),(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3408,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),Z3986,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1696,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u12 Z533 12),Z3591,(R u12 Z533 12),(R u12 Z533 12)⟩,⟨(R Z1291 u58 58),Z4077,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1914 6),Z2688⟩,⟨⟨(R u71 Z729 71),Z3783,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1425 u76 76),Z4166,(R Z1425 u76 76),(R Z1425 u76 76)⟩,Z2135,(R u51 Z2817 51)⟩,⟨⟨Z935,Z3910,Z935,Z935⟩,Z1550,(R u125 Z2316 125),(R u125 (R u121 Z3150 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3174 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z954,(R Z3915 u100 100),Z954,Z954⟩,Z1559,Z2336⟩,⟨⟨(R u71 Z311 71),Z3427,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1113 7),(R Z3991 u100 100),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1705,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u12 Z548 12),Z3599,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1306,Z4083,Z1306,Z1306⟩,(R u6 Z1923 6),(R (R Z2698 u100 100) u115 115)⟩,⟨⟨(R u12 Z745 12),Z3791,(R u12 Z745 12),(R u12 Z745 12)⟩,Z1431,(R Z2143 u58 58),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3262 u123 123) u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z995,Z3935,Z995,Z995⟩,Z1582,(R u112 Z2371 112)⟩,⟨⟨(R u1 Z377 1),Z3470,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1150 71),Z4011,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u51 Z1749 51),Z2580⟩,⟨⟨Z619,Z3656,Z619,Z619⟩,⟨(R Z1345 u59 59),(R Z4102 u100 100),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1967 7),Z2756⟩,⟨⟨(R u1 Z811 1),Z3837,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1486,(R Z2191 u59 59),Z2862⟩⟩,⟨⟨⟨Z164,Z3320,Z164,Z164⟩,⟨Z1035,Z3953,Z1035,Z1035⟩,Z1616,(R u112 Z2411 112)⟩,⟨⟨Z440,Z3514,Z440,Z440⟩,⟨Z1196,Z4046,Z1196,Z1196⟩,Z1814,(R (R u51 Z2616 51) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3710,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1380,Z4122,Z1380,Z1380⟩,(R u71 Z2002 71),Z2780⟩,⟨⟨Z868,Z3875,Z868,Z868⟩,Z1514,Z2231,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3375,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1073 6),Z3973,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1647 1),(R u112 Z2470 112)⟩,⟨⟨Z512,Z3566,Z512,Z512⟩,⟨(R u57 Z1234 57),Z4064,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1880,Z2658⟩,⟨⟨(R u7 Z703 7),Z3746,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1402,Z4150,Z1402,Z1402⟩,(R u57 Z2074 57),Z2802⟩,⟨⟨(R u51 Z902 51),Z3897,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1535,Z2283,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 Z3194 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z3919,Z973,Z973⟩,Z1564,Z2348⟩,⟨⟨Z315,Z3436,Z315,Z315⟩,⟨(R u7 Z1122 7),Z3995,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1716,Z2541⟩,⟨⟨(R u12 Z553 12),Z3611,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4088,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1940 70),Z2706⟩,⟨⟨(R u112 Z775 112),Z3805,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1445,Z2161,Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u64 Z3269 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1001,Z3939,Z1001,Z1001⟩,Z1587,Z2382⟩,⟨⟨(R u65 Z399 65),Z3479,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1156 71),Z4032,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u51 Z1758 51),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z631 u69 69),Z3663,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1354,(R Z4108 u100 100),Z1354,Z1354⟩,(R u7 Z1974 7),Z2760⟩,⟨⟨(R u65 Z830 65),Z3854,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1491,(R Z2196 u59 59),(R u64 Z2874 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3325,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1045,Z3957,Z1045,Z1045⟩,Z1624,(R u112 Z2415 112)⟩,⟨⟨(R Z468 u76 76),Z3521,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1204,Z4050,Z1204,Z1204⟩,Z1823,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u70 Z674 70),Z3716,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1384,Z4128,Z1384,Z1384⟩,Z2011,Z2784⟩,⟨⟨Z876,Z3880,Z876,Z876⟩,Z1519,(R u12 Z2238 12),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3382,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1079,Z3977,Z1079,Z1079⟩,Z1661,(R u112 Z2479 112)⟩,⟨⟨(R Z522 u76 76),Z3572,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1272,Z4068,Z1272,Z1272⟩,(R Z1900 u69 69),Z2662⟩,⟨⟨(R u71 Z714 71),Z3757,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1408,Z4159,Z1408,Z1408⟩,(R u57 Z2081 57),(R u51 Z2807 51)⟩,⟨⟨Z909,Z3901,Z909,Z909⟩,Z1540,Z2294,(R u125 (R u121 Z3137 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3219 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z977,Z3925,Z977,Z977⟩,Z1569,(R u112 Z2356 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3443,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1129 7),Z4001,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1736,Z2557⟩,⟨⟨Z596,Z3620,Z596,Z596⟩,⟨(R Z1321 u122 122),Z4092,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1947 70),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3817,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1453 u61 61),(R (R Z2167 u105 105) u122 122),Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u64 Z3277 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1013,Z3945,Z1013,Z1013⟩,(R u64 Z1597 64),Z2396⟩,⟨⟨(R u12 Z424 12),Z3491,(R u12 Z424 12),(R u12 Z424 12)⟩,⟨Z1170,(R Z4036 u100 100),Z1170,Z1170⟩,Z1783,(R u51 Z2597 51)⟩,⟨⟨(R u6 Z641 6),Z3683,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4112 u100 100),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1979,Z2765⟩,⟨⟨Z847,Z3861,Z847,Z847⟩,Z1500,(R (R Z2219 u105 105) u123 123),Z2889⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3333,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1055 u69 69),Z3961,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1634,Z2425⟩,⟨⟨(R u12 Z477 12),Z3539,(R u12 Z477 12),(R u12 Z477 12)⟩,⟨Z1214,Z4054,Z1214,Z1214⟩,Z1855,(R u51 Z2650 51)⟩,⟨⟨Z682,Z3722,Z682,Z682⟩,⟨Z1388,Z4133,Z1388,Z1388⟩,(R u112 Z2039 112),Z2791⟩,⟨⟨Z884,Z3884,Z884,Z884⟩,Z1525,Z2252,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3388,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1095 70),Z3983,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1687 u105 105) u113 113),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u12 Z529 12),Z3578,(R u12 Z529 12),(R u12 Z529 12)⟩,⟨Z1283,Z4074,Z1283,Z1283⟩,Z1905,Z2667⟩,⟨⟨(R u71 Z723 71),Z3778,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1416,Z4163,Z1416,Z1416⟩,Z2118,(R u51 Z2811 51)⟩,⟨⟨Z925,Z3907,Z925,Z925⟩,Z1546,(R Z2301 u61 61),(R u125 (R u121 Z3144 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 Z3251 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z986,Z3931,Z986,Z986⟩,Z1573,(R u112 Z2366 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3458,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1142 71),Z4007,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1744,(R Z2565 u58 58)⟩,⟨⟨Z607,Z3641,Z607,Z607⟩,⟨Z1334,Z4098,Z1334,Z1334⟩,Z1952,(R Z2749 u113 113)⟩,⟨⟨(R u1 Z804 1),Z3828,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1482,Z2179,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u64 (R Z3290 u48 48) 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1027 u5 5),Z3949,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u64 Z1607 64),(R Z2404 u48 48)⟩,⟨⟨Z431,Z3508,Z431,Z431⟩,⟨Z1187,Z4041,Z1187,Z1187⟩,(R Z1798 u115 115),(R u51 Z2607 51)⟩,⟨⟨(R u6 Z653 6),Z3696,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1376,Z4118,Z1376,Z1376⟩,(R u71 Z1994 71),Z2771⟩,⟨⟨Z858,Z3866,Z858,Z858⟩,Z1510,Z2223,Z2897⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3341,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1063 6),Z3969,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1638 u128 128),(R u112 Z2463 112)⟩,⟨⟨(R u12 Z484 12),Z3548,(R u12 Z484 12),(R u12 Z484 12)⟩,⟨(R u57 Z1226 57),Z4060,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1869,(R u51 Z2654 51)⟩,⟨⟨(R u7 Z695 7),Z3737,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u12 Z1392 12),Z4138,(R u12 Z1392 12),(R u12 Z1392 12)⟩,(R Z2060 u100 100),Z2796⟩,⟨⟨Z894,Z3889,Z894,Z894⟩,Z1530,Z2276,Z3098⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3410,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z3987,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1698,(R u57 Z2493 57)⟩,⟨⟨(R u12 Z534 12),Z3593,(R u12 Z534 12),(R u12 Z534 12)⟩,⟨(R Z1292 u58 58),(R Z4078 u100 100),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1915 6),Z2691⟩,⟨⟨(R u71 Z730 71),Z3784,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1426 u76 76),Z4167,(R Z1426 u76 76),(R Z1426 u76 76)⟩,(R Z2138 u58 58),(R u51 Z2818 51)⟩,⟨⟨(R Z947 u115 115),Z3911,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1552,(R Z2324 u105 105),(R u125 Z3155 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3183 u58 58) u61 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R Z3916 u100 100),Z958,Z958⟩,Z1561,Z2337⟩,⟨⟨(R u71 Z312 71),Z3432,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),(R Z3992 u100 100),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1707,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u12 Z550 12),Z3602,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1307,Z4085,Z1307,Z1307⟩,(R u6 Z1924 6),Z2700⟩,⟨⟨(R u12 Z751 12),Z3792,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1434,Z2154,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u64 Z3265 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z998,Z3936,Z998,Z998⟩,Z1583,Z2372⟩,⟨⟨(R u1 Z383 1),Z3471,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1152 71),Z4012,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1751,Z2583⟩,⟨⟨(R Z627 u69 69),Z3658,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1346 u59 59),(R Z4103 u100 100),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1968 7),Z2757⟩,⟨⟨Z814,Z3839,Z814,Z814⟩,Z1487,(R Z2193 u59 59),(R u64 Z2867 64)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3321,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1037,Z3954,Z1037,Z1037⟩,Z1618,(R u112 Z2412 112)⟩,⟨⟨Z453,Z3515,Z453,Z453⟩,⟨Z1198,Z4047,Z1198,Z1198⟩,Z1820,(R u51 Z2617 51)⟩,⟨⟨(R u70 Z668 70),Z3712,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u12 Z1381 12),Z4123,(R u12 Z1381 12),(R u12 Z1381 12)⟩,(R u71 Z2003 71),Z2781⟩,⟨⟨Z870,Z3876,Z870,Z870⟩,Z1516,(R u12 Z2232 12),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3376,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1074 6),Z3974,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1649 1),(R u112 Z2472 112)⟩,⟨⟨Z516,Z3568,Z516,Z516⟩,⟨(R u57 Z1235 57),(R Z4065 u100 100),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1883,Z2659⟩,⟨⟨(R u7 Z704 7),Z3749,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1403,Z4151,Z1403,Z1403⟩,(R u57 Z2076 57),Z2803⟩,⟨⟨Z903,Z3898,Z903,Z903⟩,Z1536,Z2285,(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3204,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,Z3920,Z974,Z974⟩,Z1565,(R Z2351 u48 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3437,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1124 7),Z3996,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1724,Z2547⟩,⟨⟨Z580,Z3613,Z580,Z580⟩,⟨(R (R Z1318 u89 89) u122 122),Z4089,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1941 70),Z2707⟩,⟨⟨(R u112 Z781 112),Z3806,(R u112 Z781 112),(R u112 Z781 112)⟩,(R Z1450 u61 61),(R (R Z2164 u105 105) u122 122),Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z3271 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1002,Z3940,Z1002,Z1002⟩,Z1590,Z2393⟩,⟨⟨(R u65 Z405 65),Z3481,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1158,Z4033,Z1158,Z1158⟩,(R u51 Z1760 51),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z632 u69 69),Z3665,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1356,(R Z4109 u100 100),Z1356,Z1356⟩,(R u7 Z1976 7),Z2761⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3858,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1494,Z2203,Z2882⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3327,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1051 u69 69),Z3958,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1625,(R u112 Z2416 112)⟩,⟨⟨(R Z469 u76 76),Z3522,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1207,(R Z4051 u100 100),Z1207,Z1207⟩,Z1824,Z2647⟩,⟨⟨(R u70 Z676 70),Z3718,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u12 Z1385 12),Z4129,(R u12 Z1385 12),(R u12 Z1385 12)⟩,Z2017,Z2785⟩,⟨⟨Z878,Z3881,Z878,Z878⟩,Z1520,(R u12 Z2239 12),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3384,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1086 70),Z3978,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1670 65),(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R Z524 u76 76),Z3574,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1274,Z4070,Z1274,Z1274⟩,(R Z1901 u69 69),Z2663⟩,⟨⟨(R u71 Z717 71),Z3763,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1410,Z4160,Z1410,Z1410⟩,(R u57 Z2083 57),Z2808⟩,⟨⟨(R u51 Z913 51),Z3902,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1541,(R Z2297 u61 61),(R u125 (R u121 Z3138 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3220 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z978,Z3926,Z978,Z978⟩,Z1570,(R u112 Z2357 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3445,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1130 7),Z4002,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1741 u100 100),Z2560⟩,⟨⟨Z599,Z3621,Z599,Z599⟩,⟨Z1322,Z4093,Z1322,Z1322⟩,(R u70 Z1949 70),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3823,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1454 u61 61),(R (R Z2168 u105 105) u122 122),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u64 Z3279 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1019,Z3946,Z1019,Z1019⟩,Z1601,Z2398⟩,⟨⟨(R u12 Z425 12),Z3495,(R u12 Z425 12),(R u12 Z425 12)⟩,⟨Z1174,Z4037,Z1174,Z1174⟩,(R (R Z1795 u100 100) u115 115),(R u51 Z2598 51)⟩,⟨⟨(R u6 Z642 6),Z3689,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1373 u123 123),Z4113,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1988 71),Z2766⟩,⟨⟨Z849,Z3862,Z849,Z849⟩,Z1505,(R (R Z2220 u105 105) u123 123),Z2891⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3335,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1056 u69 69),Z3962,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1635 u128 128),Z2427⟩,⟨⟨(R u12 Z478 12),Z3545,(R u12 Z478 12),(R u12 Z478 12)⟩,⟨(R u57 Z1220 57),Z4056,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1860,(R u51 Z2651 51)⟩,⟨⟨Z686,Z3724,Z686,Z686⟩,⟨(R u12 Z1389 12),Z4135,(R u12 Z1389 12),(R u12 Z1389 12)⟩,Z2040,Z2792⟩,⟨⟨Z886,Z3885,Z886,Z886⟩,Z1526,(R u112 Z2255 112),Z3052⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3390,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),Z3984,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u12 Z530 12),Z3579,(R u12 Z530 12),(R u12 Z530 12)⟩,⟨Z1286,Z4075,Z1286,Z1286⟩,(R u6 Z1909 6),Z2684⟩,⟨⟨(R u71 Z726 71),Z3780,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1419,Z4164,Z1419,Z1419⟩,Z2121,(R u51 Z2812 51)⟩,⟨⟨Z926,Z3908,Z926,Z926⟩,Z1547,(R Z2302 u61 61),(R u125 (R u121 Z3148 121) 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u125 Z3252 125),Z35,Z35⟩,⟨Z988,Z3932,Z988,Z988⟩,Z1578,(R u112 Z2367 112)⟩,⟨⟨Z368,Z3463,Z368,Z368⟩,⟨(R u71 Z1144 71),Z4008,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1745 u100 100),(R Z2566 u58 58)⟩,⟨⟨Z609,Z3645,Z609,Z609⟩,⟨Z1336,Z4099,Z1336,Z1336⟩,Z1958,Z2753⟩,⟨⟨(R u1 Z806 1),Z3830,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1483,Z2181,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3317,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1031,Z3950,Z1031,Z1031⟩,Z1608,(R Z2406 u48 48)⟩,⟨⟨(R u12 Z433 12),Z3509,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨Z1191,Z4043,Z1191,Z1191⟩,Z1800,(R u51 Z2610 51)⟩,⟨⟨Z656,Z3706,Z656,Z656⟩,⟨Z1377,Z4119,Z1377,Z1377⟩,(R u71 Z1997 71),Z2776⟩,⟨⟨Z860,Z3868,Z860,Z860⟩,Z1511,Z2225,Z2898⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3351,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1065 6),Z3970,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1639 u128 128),(R u112 Z2465 112)⟩,⟨⟨Z490,Z3550,Z490,Z490⟩,⟨(R u57 Z1229 57),Z4061,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1874 u5 5),(R u51 Z2655 51)⟩,⟨⟨(R u7 Z697 7),Z3739,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1393,Z4139,Z1393,Z1393⟩,(R u57 Z2067 57),Z2797⟩,⟨⟨Z896,Z3891,Z896,Z896⟩,Z1531,Z2278,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3422,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z3988,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1699,(R u57 Z2496 57)⟩,⟨⟨(R u12 Z535 12),Z3595,(R u12 Z535 12),(R u12 Z535 12)⟩,⟨(R Z1293 u58 58),Z4079,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1918 6),(R (R Z2694 u100 100) u115 115)⟩,⟨⟨(R u71 Z732 71),Z3786,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1427 u76 76),(R Z2140 u58 58),(R u51 Z2819 51)⟩,⟨⟨(R Z949 u115 115),Z3912,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1553,Z2329,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 Z3192 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z959,Z3917,Z959,Z959⟩,Z1562,Z2339⟩,⟨⟨(R u71 Z313 71),Z3433,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),Z3993,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1710,(R u57 Z2505 57)⟩,⟨⟨(R u12 Z551 12),Z3606,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1309,Z4086,Z1309,Z1309⟩,(R u6 Z1925 6),Z2703⟩,⟨⟨(R Z763 u48 48),Z3801,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1436,Z2156,Z2830⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u64 Z3266 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z999,Z3937,Z999,Z999⟩,Z1584,Z2374⟩,⟨⟨Z391,Z3472,Z391,Z391⟩,⟨(R u71 Z1153 71),Z4013,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u51 Z1752 51),Z2586⟩,⟨⟨(R Z628 u69 69),Z3660,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1347 u59 59),(R Z4104 u100 100),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1971 7),Z2758⟩,⟨⟨(R u65 Z821 65),Z3840,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1488,(R Z2194 u59 59),(R u64 Z2870 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3322,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1041,(R Z3955 u100 100),Z1041,Z1041⟩,Z1619,(R u112 Z2413 112)⟩,⟨⟨Z457,Z3517,Z457,Z457⟩,⟨Z1200,Z4048,Z1200,Z1200⟩,Z1821,(R (R u51 Z2618 51) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3713,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1382,Z4125,Z1382,Z1382⟩,(R u71 Z2004 71),Z2782⟩,⟨⟨Z873,Z3877,Z873,Z873⟩,Z1517,(R u12 Z2233 12),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3378,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1076 6),Z3975,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1650 1),(R u112 Z2474 112)⟩,⟨⟨Z519,Z3569,Z519,Z519⟩,⟨Z1269,Z4066,Z1269,Z1269⟩,Z1886,Z2660⟩,⟨⟨(R u7 Z706 7),Z3754,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1405,Z4152,Z1405,Z1405⟩,(R u57 Z2078 57),Z2804⟩,⟨⟨(R u51 Z905 51),Z3899,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1537,Z2287,(R u125 (R u121 Z3132 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3210 u122 122) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z975,Z3921,Z975,Z975⟩,Z1566,(R Z2353 u48 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3439,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1126 7),Z3997,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1725,Z2548⟩,⟨⟨Z586,Z3615,Z586,Z586⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4090 u100 100),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1944 70),Z2710⟩,⟨⟨(R Z786 u76 76),Z3810,(R Z786 u76 76),(R Z786 u76 76)⟩,(R Z1451 u61 61),(R Z2165 u105 105),Z2840⟩⟩,⟨⟨⟨Z88,(R u64 Z3273 64),Z88,Z88⟩,⟨Z1003,Z3941,Z1003,Z1003⟩,Z1595,Z2394⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3488,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1163,Z4034,Z1163,Z1163⟩,(R u51 Z1763 51),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z633,Z3670,Z633,Z633⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4110 u100 100),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1977 7),Z2762⟩,⟨⟨Z845,Z3859,Z845,Z845⟩,Z1497,Z2205,Z2886⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3328,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1053 u69 69),Z3959,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1627,(R u112 Z2418 112)⟩,⟨⟨(R Z471 u76 76),Z3524,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨Z1210,Z4052,Z1210,Z1210⟩,Z1825,(R u51 Z2648 51)⟩,⟨⟨(R u70 Z677 70),Z3719,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1386,Z4130,Z1386,Z1386⟩,Z2023,Z2786⟩,⟨⟨Z880,Z3882,Z880,Z880⟩,Z1522,(R u12 Z2243 12),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3385,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1089 70),Z3981,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1673 65),(R u112 Z2483 112)⟩,⟨⟨(R Z525 u76 76),Z3575,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1275,Z4072,Z1275,Z1275⟩,(R Z1902 u69 69),Z2665⟩,⟨⟨(R u71 Z720 71),Z3775,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1412,Z4161,Z1412,Z1412⟩,Z2086,Z2809⟩,⟨⟨(R u51 Z916 51),Z3905,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1544,(R Z2299 u61 61),(R u125 (R u121 Z3142 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3221 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z981,Z3929,Z981,Z981⟩,Z1571,(R u112 Z2358 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3446,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1132,Z4005,Z1132,Z1132⟩,(R Z1742 u100 100),(R Z2562 u58 58)⟩,⟨⟨(R Z601 u5 5),Z3623,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1328,Z4095,Z1328,Z1328⟩,(R u70 Z1950 70),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z800 1),Z3824,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1475 u89 89),(R Z2169 u122 122),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z3282 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1022,Z3947,Z1022,Z1022⟩,(R u64 Z1602 64),Z2399⟩,⟨⟨Z427,Z3501,Z427,Z427⟩,⟨Z1181,Z4038,Z1181,Z1181⟩,(R (R Z1796 u100 100) u115 115),(R u51 Z2601 51)⟩,⟨⟨(R u6 Z650 6),Z3690,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4114,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2768⟩,⟨⟨Z854,Z3863,Z854,Z854⟩,Z1508,(R Z2221 u123 123),Z2892⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3337,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1057,Z3965,Z1057,Z1057⟩,(R Z1636 u128 128),Z2434⟩,⟨⟨(R u12 Z480 12),Z3546,(R u12 Z480 12),(R u12 Z480 12)⟩,⟨(R u57 Z1223 57),Z4058,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1863,(R u51 Z2652 51)⟩,⟨⟨(R u7 Z691 7),Z3733,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1390,Z4136,Z1390,Z1390⟩,(R u112 Z2045 112),Z2793⟩,⟨⟨Z889,Z3887,Z889,Z889⟩,Z1528,(R u112 Z2261 112),(R u64 Z3071 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3403,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),Z3985,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1695,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u12 Z531 12),Z3589,(R u12 Z531 12),(R u12 Z531 12)⟩,⟨Z1290,Z4076,Z1290,Z1290⟩,(R u6 Z1912 6),Z2686⟩,⟨⟨(R u71 Z727 71),Z3782,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1422 u76 76),Z4165,(R Z1422 u76 76),(R Z1422 u76 76)⟩,Z2126,(R u51 Z2813 51)⟩,⟨⟨Z929,Z3909,Z929,Z929⟩,Z1549,(R u125 Z2305 125),(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 Z3253 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z990,Z3933,Z990,Z990⟩,Z1579,(R u112 Z2368 112)⟩,⟨⟨(R u1 Z373 1),Z3467,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1146 71),Z4009,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,(R Z2567 u58 58)⟩,⟨⟨Z610,Z3652,Z610,Z610⟩,⟨Z1339,Z4100,Z1339,Z1339⟩,(R u7 Z1962 7),Z2754⟩,⟨⟨(R u1 Z808 1),Z3833,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1484,Z2183,Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3318,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z3951,Z1032,Z1032⟩,Z1614,(R u112 Z2409 112)⟩,⟨⟨(R u12 Z434 12),Z3510,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1193,Z4044,Z1193,Z1193⟩,Z1803,(R u51 Z2613 51)⟩,⟨⟨(R u70 Z661 70),Z3707,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u12 Z1378 12),Z4120,(R u12 Z1378 12),(R u12 Z1378 12)⟩,(R u71 Z1999 71),Z2777⟩,⟨⟨Z863,Z3873,Z863,Z863⟩,Z1512,Z2226,Z2901⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3372,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1067 6),Z3971,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,(R u112 Z2466 112)⟩,⟨⟨Z493,Z3563,Z493,Z493⟩,⟨(R u57 Z1231 57),Z4062,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1875 u5 5),(R u51 Z2656 51)⟩,⟨⟨(R u7 Z700 7),Z3741,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u12 Z1394 12),Z4148,(R u12 Z1394 12),(R u12 Z1394 12)⟩,(R u57 Z2070 57),Z2800⟩,⟨⟨Z898,Z3895,Z898,Z898⟩,Z1532,Z2280,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3424,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,Z3989,Z1105,Z1105⟩,Z1701,(R u57 Z2497 57)⟩,⟨⟨(R u12 Z537 12),Z3596,(R u12 Z537 12),(R u12 Z537 12)⟩,⟨(R Z1294 u58 58),Z4080,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1920 6),(R (R Z2696 u100 100) u115 115)⟩,⟨⟨Z735,Z3787,Z735,Z735⟩,Z1428,(R Z2141 u58 58),Z2820⟩,⟨⟨(R Z950 u115 115),Z3913,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1555,Z2334,(R u64 Z3172 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
