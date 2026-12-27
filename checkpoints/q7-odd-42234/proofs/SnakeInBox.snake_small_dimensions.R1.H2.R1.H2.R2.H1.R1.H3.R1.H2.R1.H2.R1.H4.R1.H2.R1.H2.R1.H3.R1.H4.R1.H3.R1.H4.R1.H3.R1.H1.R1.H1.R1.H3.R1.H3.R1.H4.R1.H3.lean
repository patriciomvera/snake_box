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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277089) (lf 155653) (lf 155653)) (node (lf 101716705222793) (lf 136351522422836) (lf 101716705222793) (lf 101716705222793)) (lf 106115557105825) (lf 6778806307)) (node (node (lf 1695879) (lf 3293515) (lf 1695879) (lf 1695879)) (node (lf 62126769446953) (lf 138554572243056) (lf 62126769446953) (lf 62126769446953)) (lf 12175256455500821782594) (lf 59930565173323)) (node (node (lf 10330573028833030750228) (lf 3441021) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 4362543159) (lf 51132995625029) (lf 1144046262788374702)) (node (node (lf 3422855203) (lf 14630469639) (lf 3422855203) (lf 3422855203)) (lf 139100906021045) (lf 999920078253801626) (lf 140203773386943))) (node (node (node (lf 73733) (lf 3162411) (lf 73733) (lf 73733)) (node (lf 102816082649251) (lf 117660227125306) (lf 102816082649251) (lf 102816082649251)) (lf 111063963566275) (lf 13134550210374361710628)) (node (node (lf 1812111379) (lf 3440987) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 7315628109) (lf 68726792478765)) (node (node (lf 981886983952621714) (lf 1187845) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614297269) (lf 120960574849172) (lf 132506789224625)) (node (node (lf 95119098552483) (lf 12080021521) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 121510733455565) (lf 3195139))) (node (node (node (lf 1630343) (lf 3359031) (lf 1630343) (lf 1630343)) (node (lf 15906218155) (lf 139650862661696) (lf 15906218155) (lf 15906218155)) (lf 15369674949) (lf 6644359207)) (node (node (lf 5704491029) (lf 3408231) (lf 5704491029) (lf 5704491029)) (lf 11363464596172608667668) (lf 14027448523) (lf 132507057823917)) (node (node (lf 12684861589) (lf 14362386518) (lf 12684861589) (lf 12684861589)) (lf 34638576115739) (lf 118761685827734) (lf 16711876792)) (node (node (lf 2751782947) (lf 15704342545) (lf 2751782947) (lf 2751782947)) (lf 140200686117051) (lf 69825364418591) (lf 3227913))) (node (node (node (lf 1417349) (lf 3309887) (lf 1417349) (lf 1417349)) (node (lf 4228243495) (lf 125358956118106) (lf 4228243495) (lf 4228243495)) (lf 15638077639) (lf 66527500738601)) (node (node (lf 47832447049751) (lf 3424627) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835947542) (lf 1712333) (lf 8523735147)) (node (node (lf 14966595743) (lf 1105937) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 16711885013) (lf 8389501021)) (node (node (lf 57727112241189) (lf 119858042454056) (lf 57727112241189) (lf 57727112241189)) (lf 1581121) (lf 14967087265) (lf 3211543)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118009301034123400) (lf 105565330604086) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 869299194305118368) (lf 7181459523)) (node (node (lf 927837191354318982) (lf 3424597) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 106114751783081) (lf 139654889193596) (lf 106114751783081) (lf 106114751783081)) (lf 120410282221763) (lf 13355938164705535475754)) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (lf 8120639543) (lf 12544200349672429731908) (lf 7584210993)) (node (node (lf 11476967587) (lf 15704342535) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 51133398294557) (lf 8523849793))) (node (node (node (lf 1122437) (lf 3309867) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 131953878499386) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 130307766132901)) (node (node (lf 3422740499) (lf 3277149) (lf 3422740499) (lf 3422740499)) (lf 3959840803) (lf 14832771277) (lf 68726792429613)) (node (node (lf 6241361947) (lf 11275378728) (lf 6241361947) (lf 6241361947)) (lf 106115288703145) (lf 52232641470535) (lf 1085498367650955440)) (node (node (lf 125905692565667) (lf 12482723857) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148511) (lf 16980353229) (lf 3285391))) (node (node (node (lf 237585) (lf 3506487) (lf 237585) (lf 237585)) (node (lf 12684992677) (lf 128657088397396) (lf 12684992677) (lf 12684992677)) (lf 5302181955) (lf 1612345847780524070)) (node (node (lf 117110136283283) (lf 3539303) (lf 117110136283283) (lf 117110136283283)) (lf 103366442524836) (lf 13893198023) (lf 139104127590573)) (node (node (lf 2214846487) (lf 15301910628) (lf 2214846487) (lf 2214846487)) (lf 11584834534455803985946) (lf 66526426882133) (lf 2089213)) (node (node (lf 30239724199971) (lf 16643981329) (lf 30239724199971) (lf 30239724199971)) (lf 140200686117039) (lf 17114587355) (lf 3260685))) (node (node (node (lf 1679533) (lf 3391811) (lf 1679533) (lf 1679533)) (node (lf 11879702699) (lf 138553095848026) (lf 11879702699) (lf 11879702699)) (lf 15638143173) (lf 132506789388457)) (node (node (lf 819742003734659206) (lf 3252619) (lf 819742003734659206) (lf 819742003734659206)) (lf 105015642742935) (lf 5839167571) (lf 69826438324271)) (node (node (lf 14966579351) (lf 12080021511) (lf 14966579351) (lf 14966579351)) (lf 68723839311925) (lf 51133398278219) (lf 16980484317)) (node (node (lf 89464347790445215167578120) (lf 136350717116456) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738221944865) (lf 14832836769) (lf 3408153)))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 125356540198966) (lf 58827831894059) (lf 58827831894059)) (lf 1597507) (lf 59930162520101)) (node (node (lf 401425) (lf 3359063) (lf 401425) (lf 401425)) (lf 132503030833321) (lf 1053955576194228418) (lf 62129722712165)) (node (node (lf 10404224882845128286226) (lf 3178881) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825639465) (lf 12544200349672429617172) (lf 132507192107241)) (node (node (lf 55528088969251) (lf 16643981319) (lf 55528088969251) (lf 55528088969251)) (lf 7084401006900703232156) (lf 68725718556701) (lf 8389599345))) (node (node (node (lf 1105927) (lf 3244337) (lf 1105927) (lf 1105927)) (node (lf 7315234859) (lf 116561118134336) (lf 7315234859) (lf 7315234859)) (lf 13758931139) (lf 129757943210148)) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (lf 31339638579237) (lf 15906611405) (lf 132507057873125)) (node (node (lf 6241624093) (lf 12214902838) (lf 6241624093) (lf 6241624093)) (lf 864792845495992488) (lf 12617996333166656897046) (lf 679987)) (node (node (lf 125906229469349) (lf 14227767313) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672815) (lf 9298154428528259072156) (lf 3416479))) (node (node (node (lf 368645) (lf 3440955) (lf 368645) (lf 368645)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (lf 13893165251) (lf 7584161893)) (node (node (lf 954862087049461892) (lf 3457387) (lf 954862087049461892) (lf 954862087049461892)) (lf 846777897163456660) (lf 16040714439) (lf 9298240007368015970476)) (node (node (lf 6375596059) (lf 16107217008) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 14564384981) (lf 2089195)) (node (node (lf 100616656707747) (lf 17046683665) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866551) (lf 14967038111) (lf 3211535))) (node (node (node (lf 647185) (lf 3342661) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (lf 1044949476048404616) (lf 16712081641)) (node (node (lf 5972877333) (lf 3473785) (lf 5972877333) (lf 5972877333)) (lf 855785096552431766) (lf 6107619411) (lf 140203907735787)) (node (node (lf 4362346527) (lf 12482723847) (lf 4362346527) (lf 4362346527)) (lf 68723570810909) (lf 50033349713947) (lf 139104060407996)) (node (node (lf 97318121824421) (lf 102266661453876) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421881) (lf 999920078052524192) (lf 3162395)))) (node (node (node (node (lf 1597587) (lf 3424553) (lf 1597587) (lf 1597587)) (node (lf 96218878664867) (lf 138550679928886) (lf 96218878664867) (lf 96218878664867)) (lf 5033746499) (lf 57731139018789)) (node (node (lf 1450129) (lf 3490135) (lf 1450129) (lf 1450129)) (lf 8855234388183685070992) (lf 6241755211) (lf 68726792478821)) (node (node (lf 837756402579759250) (lf 1105925) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120705081) (lf 121510330671253) (lf 132507192074417)) (node (node (lf 55528894308389) (lf 17046683655) (lf 55528894308389) (lf 55528894308389)) (lf 9298010295745849426076) (lf 14832853205) (lf 1729451534196801600))) (node (node (node (lf 581639) (lf 3424565) (lf 581639) (lf 581639)) (node (lf 7315234853) (lf 128655746220096) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 7047241799)) (node (node (lf 3556941843) (lf 3457381) (lf 3556941843) (lf 3556941843)) (lf 11363464596172608782372) (lf 6375989323) (lf 130307900350669)) (node (node (lf 14832345243) (lf 12885991488) (lf 14832345243) (lf 14832345243)) (lf 34638710399003) (lf 122610110881943) (lf 8120901689)) (node (node (lf 8412526040113556504708) (lf 14630469649) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96114251527134608588390430) (lf 52232909938719) (lf 3547567))) (node (node (node (lf 1286289) (lf 3195197) (lf 1286289) (lf 1286289)) (node (lf 7449485359) (lf 131955757547606) (lf 7449485359) (lf 7449485359)) (lf 963883583311200390) (lf 7584161833)) (node (node (lf 5838659603) (lf 3441009) (lf 5838659603) (lf 5838659603)) (lf 34638307680279) (lf 132505178595533) (lf 69826572574827)) (node (node (lf 86441664369572614550798358) (lf 16912523388) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311931) (lf 16711885015) (lf 1925307)) (node (node (lf 819747502366670982) (lf 102265856147496) (lf 819747502366670982) (lf 819747502366670982)) (lf 9371810785588751548590) (lf 140202699579551) (lf 3326223))) (node (node (node (lf 1433745) (lf 3342663) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 136355146301546) (lf 16040583343) (lf 16040583343)) (lf 1663051) (lf 1117024664621449384)) (node (node (lf 5973155863) (lf 3219847) (lf 5973155863) (lf 5973155863)) (lf 31339772813353) (lf 6107586579) (lf 140203907735727)) (node (node (lf 12953329823) (lf 14227767303) (lf 12953329823) (lf 12953329823)) (lf 106115557187741) (lf 12765561280206010400794) (lf 8523604031)) (node (node (lf 128104984289447) (lf 119858847760436) (lf 128104984289447) (lf 128104984289447)) (lf 106115691389089) (lf 120960776274080) (lf 3522847))))) (node (node (node (node (node (lf 286725) (lf 3359011) (lf 286725) (lf 286725)) (node (lf 6789194545579406164104) (lf 138550545711156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115288670369) (lf 876643)) (node (node (lf 1433759) (lf 3342667) (lf 1433759) (lf 1433759)) (node (lf 91882494649641645491191824) (lf 139654083887216) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 12175328513094859710530) (lf 59930565173291)) (node (node (lf 10330573028832359645192) (lf 3473789) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 66524816023607) (lf 46734814781461) (lf 1080995317913600174)) (node (node (lf 2886000675) (lf 14630838362) (lf 2886000675) (lf 2886000675)) (lf 106115557138605) (lf 1810525) (lf 140203706269886))) (node (node (node (lf 172037) (lf 3195179) (lf 172037) (lf 172037)) (node (lf 1053937981860438178) (lf 119859250413626) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1613893) (lf 13134568224772871192612)) (node (node (lf 3422724115) (lf 3490139) (lf 3422724115) (lf 3422724115)) (lf 3959873587) (lf 13758980293) (lf 68727060930661)) (node (node (lf 1286173) (lf 1089553) (lf 1286173) (lf 1286173)) (lf 106115288719529) (lf 990910679573102740) (lf 1085498367919587536)) (node (node (lf 99517145063587) (lf 12080783412) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211759) (lf 14832804045) (lf 3219847))) (node (node (node (lf 1122313) (lf 3408183) (lf 1122313) (lf 1122313)) (node (lf 11879686309) (lf 117661971955796) (lf 11879686309) (lf 11879686309)) (lf 125908377247941) (lf 7449665575)) (node (node (lf 5704687637) (lf 3424615) (lf 5704687637) (lf 5704687637)) (lf 103916265447573) (lf 14027448519) (lf 139104396091597)) (node (node (lf 14832345237) (lf 14630469637) (lf 14832345237) (lf 14832345237)) (lf 32439015923739) (lf 999917878962077846) (lf 136904768684216)) (node (node (lf 30239724216359) (lf 15704662122) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372719) (lf 12913148743045081579550) (lf 3178765))) (node (node (node (lf 1679493) (lf 3350935) (lf 1679493) (lf 1679493)) (node (lf 7449468967) (lf 128657491050586) (lf 7449468967) (lf 7449468967)) (lf 15638143175) (lf 66528037642281)) (node (node (lf 84023517546408279781031942) (lf 3473779) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437233557518980268054) (lf 16174948557) (lf 7449960527)) (node (node (lf 10671579287) (lf 1187975) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 2040025) (lf 8389500989)) (node (node (lf 57727649128487) (lf 125355600674856) (lf 57727649128487) (lf 57727649128487)) (lf 4362592317) (lf 14967054545) (lf 3227927)))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034107016) (lf 116560447045686) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 869299194305052832) (lf 7181459491)) (node (node (lf 1187857) (lf 3473749) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 129207314784459) (lf 13355929156955920744490)) (node (node (lf 50031738724379) (lf 3408255) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542185) (lf 12544200349672429731860) (lf 7584194665)) (node (node (lf 93469629776035) (lf 15704580202) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472861) (lf 68725718605901) (lf 8523817073))) (node (node (node (lf 1220741) (lf 3457325) (lf 1220741) (lf 1220741)) (node (lf 3288703019) (lf 136351925076026) (lf 3288703019) (lf 3288703019)) (lf 55531042086981) (lf 128108474179749)) (node (node (lf 3422773267) (lf 3342685) (lf 3422773267) (lf 3422773267)) (lf 3959840787) (lf 15906513101) (lf 110016382146554406048989228)) (node (node (lf 6241394717) (lf 12080021509) (lf 6241394717) (lf 6241394717)) (lf 136902151184565) (lf 52232641470487) (lf 1085497268139327664)) (node (node (lf 125906229436579) (lf 12483436602) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705591) (lf 16980353181) (lf 3293443))) (node (node (node (lf 368657) (lf 3522871) (lf 368657) (lf 368657)) (node (lf 15906218149) (lf 131955623329876) (lf 15906218149) (lf 15906218149)) (lf 5839052867) (lf 1612349146718060582)) (node (node (lf 117110136348821) (lf 3359083) (lf 117110136348821) (lf 117110136348821)) (lf 103366442524820) (lf 14966972619) (lf 9298240007368016167116)) (node (node (lf 6375612447) (lf 15704342533) (lf 6375612447) (lf 6375612447)) (lf 11584825526706189451290) (lf 5973401685) (lf 2072811)) (node (node (lf 3691307043) (lf 16644186232) (lf 3691307043) (lf 3691307043)) (lf 140200686117023) (lf 14967070879) (lf 3293453))) (node (node (node (lf 918828892453732484) (lf 3490115) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879702695) (lf 139652607492186) (lf 11879702695) (lf 11879702695)) (lf 15638143185) (lf 16712016101)) (node (node (lf 963857191810515078) (lf 3375481) (lf 963857191810515078) (lf 963857191810515078)) (lf 104465954168998) (lf 6107603027) (lf 8523735119)) (node (node (lf 14966841503) (lf 12080701492) (lf 14966841503) (lf 14966841503)) (lf 68723839311917) (lf 51133398278171) (lf 16980484285)) (node (node (lf 89464347826474012186542088) (lf 138549740404776) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4362575905) (lf 14832771233) (lf 3473689)))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1335431) (lf 1335431)) (node (lf 58827831861283) (lf 128655075131446) (lf 58827831861283) (lf 58827831861283)) (lf 4765294659) (lf 55531981545509)) (node (node (lf 663569) (lf 3408215) (lf 663569) (lf 663569)) (lf 132504104607917) (lf 1053962173398212802) (lf 68727060930667)) (node (node (lf 10404368998033204142098) (lf 3211649) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 121510599237829) (lf 132507192107217)) (node (node (lf 55528894275619) (lf 16644104312) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697964) (lf 12839352759550854397980) (lf 8389599297))) (node (node (node (lf 73735) (lf 3260721) (lf 73735) (lf 73735)) (node (lf 4094042157) (lf 117660629778496) (lf 4094042157) (lf 4094042157)) (lf 14295802051) (lf 127558718357668)) (node (node (lf 10403111059) (lf 3375461) (lf 10403111059) (lf 10403111059)) (lf 31339638579221) (lf 8707854109071898132676) (lf 139104396091627)) (node (node (lf 85837127663781805736280084) (lf 12482723845) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1116998273120780456) (lf 12617969311018801217558) (lf 203416228479026)) (node (node (lf 125906229502117) (lf 14228267092) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672799) (lf 1826911) (lf 3449251))) (node (node (node (lf 630789) (lf 3506491) (lf 630789) (lf 630789)) (node (lf 3288719403) (lf 119861129461846) (lf 3288719403) (lf 3288719403)) (lf 14430036163) (lf 8121032805)) (node (node (lf 954862087519248516) (lf 3342701) (lf 954862087519248516) (lf 954862087519248516)) (lf 1499191) (lf 16040845519) (lf 9298226494919463764140)) (node (node (lf 4228112407) (lf 16643981317) (lf 4228112407) (lf 4228112407)) (lf 35738222026805) (lf 14564384981) (lf 2089179)) (node (node (lf 100617059377319) (lf 17046839422) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833775) (lf 17114587343) (lf 3244303))) (node (node (node (lf 385055) (lf 3162439) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 138553766936676) (lf 16040452267) (lf 16040452267)) (lf 1044953874094915720) (lf 136905372803241)) (node (node (lf 3825475607) (lf 3506553) (lf 3825475607) (lf 3825475607)) (lf 104465886920854) (lf 5839151171) (lf 132507192090831)) (node (node (lf 4362346525) (lf 12483354682) (lf 4362346525) (lf 4362346525)) (lf 95509714830349899919622172) (lf 12765570287955625001034) (lf 2089087)) (node (node (lf 101716168335525) (lf 105565196386356) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421873) (lf 122060556402848) (lf 3195163)))) (node (node (node (node (lf 1597603) (lf 3457321) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 139650191573046) (lf 102816082665643) (lf 102816082665643)) (lf 97322144410151951708749891) (lf 59930162274341)) (node (node (lf 1712273) (lf 3539287) (lf 1712273) (lf 1712273)) (lf 3691421747) (lf 7315497035) (lf 59930565189709)) (node (node (lf 981871590655615122) (lf 1089543) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639529) (lf 120960776315076) (lf 132507191877809)) (node (node (lf 55528894341157) (lf 17046757502) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 14832853197) (lf 1729450434685173824))) (node (node (node (lf 1122439) (lf 3473717) (lf 1122439) (lf 1122439)) (node (lf 7315365933) (lf 131954281152576) (lf 7315365933) (lf 7315365933)) (lf 125908377182403) (lf 7047241767)) (node (node (lf 5704425491) (lf 3506533) (lf 5704425491) (lf 5704425491)) (lf 11363464596172608782356) (lf 6375989319) (lf 130307900350637)) (node (node (lf 10805813397) (lf 14227767301) (lf 10805813397) (lf 10805813397)) (lf 33539064487963) (lf 122609976533143) (lf 1693419987324829752)) (node (node (lf 8412526040113757855876) (lf 14630920282) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405495) (lf 69825364451407) (lf 3383707))) (node (node (node (lf 1417361) (lf 3277117) (lf 1417361) (lf 1417361)) (node (lf 3154468903) (lf 136353804124246) (lf 3154468903) (lf 3154468903)) (lf 14027382981) (lf 8121032745)) (node (node (lf 3691241495) (lf 3482023) (lf 3691241495) (lf 3691241495)) (lf 30239992635415) (lf 1712335) (lf 8523751535)) (node (node (lf 10805829787) (lf 17046683653) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 16711885015) (lf 1794235)) (node (node (lf 819750800968704134) (lf 105564391079976) (lf 819750800968704134) (lf 819750800968704134)) (lf 9371810785588751548574) (lf 9371950412022486253726) (lf 3391763))) (node (node (node (lf 1695889) (lf 3162443) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 138554169589866) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979623499) (lf 1925227)) (node (node (lf 5972860937) (lf 3375485) (lf 5972860937) (lf 5972860937)) (lf 3825655861) (lf 1744981) (lf 140203773485263)) (node (node (lf 12953329821) (lf 14228185172) (lf 12953329821) (lf 12953329821)) (lf 139101174472891) (lf 12765570287405265141786) (lf 1720444884026638398)) (node (node (lf 101716168335497) (lf 125356405981236) (lf 101716168335497) (lf 101716168335497)) (lf 106115691323553) (lf 827491) (lf 3178785))))) (node (node (node (node (node (lf 548883) (lf 3391779) (lf 548883) (lf 548883)) (node (lf 8560118009301034123428) (lf 139650057355316) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7121298999747529801888) (lf 811075)) (node (node (lf 1695903) (lf 3375445) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 138555109113976) (lf 106114751783085) (lf 106114751783085)) (lf 12175328519692063703115) (lf 59930564976683)) (node (node (lf 10330573028833030750216) (lf 3539325) (lf 10330573028833030750216) (lf 10330573028833030750216)) (lf 3825655849) (lf 48933972254741) (lf 1144045712696787118)) (node (node (lf 87650737709102135901454371) (lf 15301640199) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138589) (lf 51133398294605) (lf 8523849849))) (node (node (node (lf 303109) (lf 3244331) (lf 303109) (lf 303109)) (node (lf 1053944578930204834) (lf 125356808634426) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 46734412128323) (lf 13134568226422339960868)) (node (node (lf 5570207763) (lf 3539291) (lf 5570207763) (lf 5570207763)) (lf 3691405347) (lf 15906480331) (lf 62129722662989)) (node (node (lf 1946378261) (lf 1187973) (lf 1946378261) (lf 1946378261)) (lf 136902151184567) (lf 1761367) (lf 1085498367919587504)) (node (node (lf 125905424130211) (lf 12214255633) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956087) (lf 16980353237) (lf 3227907))) (node (node (node (lf 9740061023700435124228) (lf 3424567) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12685025453) (lf 119860995244116) (lf 12685025453) (lf 12685025453)) (lf 8412670172895966150788) (lf 1612349146718289990)) (node (node (lf 46732801187861) (lf 3457383) (lf 46732801187861) (lf 46732801187861)) (lf 101716973625493) (lf 14966989007) (lf 139104396091565)) (node (node (lf 14832607389) (lf 14630821978) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051498) (lf 122060220711062) (lf 136904768684216)) (node (node (lf 3154452519) (lf 16107044881) (lf 3154452519) (lf 3154452519)) (lf 106115691372703) (lf 14967070935) (lf 3195149))) (node (node (node (lf 1417373) (lf 3408193) (lf 1417373) (lf 1417373)) (node (lf 7449600047) (lf 131956025983066) (lf 7449600047) (lf 7449600047)) (lf 14564253833) (lf 136905372803301)) (node (node (lf 118209782145171) (lf 3506547) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579666835849238) (lf 16174948557) (lf 7449960495)) (node (node (lf 12819095707) (lf 11274616839) (lf 12819095707) (lf 12819095707)) (lf 35738221977645) (lf 1794139) (lf 8389369917)) (node (node (lf 89462576903014139050622984) (lf 128654135607336) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356162593) (lf 14967054497) (lf 3277079)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 117659958689846) (lf 1400875) (lf 1400875)) (lf 869299194036617376) (lf 1876069)) (node (node (lf 139273) (lf 3490133) (lf 139273) (lf 139273)) (lf 132504104607919) (lf 129206509461699) (lf 13355938164155175485482)) (node (node (lf 50031738740763) (lf 3441023) (lf 50031738740763) (lf 50031738740763)) (lf 4362543157) (lf 12544182333624451366932) (lf 7584194609)) (node (node (lf 1351717) (lf 16107044871) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 68725718605853) (lf 8523817025))) (node (node (node (lf 1351813) (lf 3440943) (lf 1351813) (lf 1351813)) (node (lf 3020251173) (lf 138550948364346) (lf 3020251173) (lf 3020251173)) (lf 11953868503918561476612) (lf 130307497435301)) (node (node (lf 82814444134824463330082835) (lf 3318163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1482805) (lf 14832738501) (lf 110016824881924623630434348)) (node (node (lf 4093878293) (lf 12080685108) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 47834326425623) (lf 811091)) (node (node (lf 99517413531813) (lf 12885426193) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 139103053717709) (lf 3326211))) (node (node (node (lf 630801) (lf 3359035) (lf 630801) (lf 630801)) (node (lf 15906349229) (lf 136353669906516) (lf 15906349229) (lf 15906349229)) (lf 5839118407) (lf 1612349146315407398)) (node (node (lf 810733704834072708) (lf 3391851) (lf 810733704834072708) (lf 810733704834072708)) (lf 101167217803412) (lf 16040714443) (lf 9298240007368016167084)) (node (node (lf 2080595991) (lf 15704563818) (lf 2080595991) (lf 2080595991)) (lf 11584834533905444192282) (lf 8120901719) (lf 2072795)) (node (node (lf 3691372583) (lf 16912449553) (lf 3691372583) (lf 3691372583)) (lf 105015911309487) (lf 14967038159) (lf 3326221))) (node (node (node (lf 253969) (lf 3178821) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 128658162139236) (lf 12819243183) (lf 12819243183)) (lf 1044953874766020804) (lf 136904835899561)) (node (node (lf 963870385950048390) (lf 3408249) (lf 963870385950048390) (lf 963870385950048390)) (lf 104465954168982) (lf 5704933443) (lf 8523735087)) (node (node (lf 8191210140627843104918) (lf 12214255623) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311901) (lf 52232909905995) (lf 16980353213)) (node (node (lf 89464347826477860678582280) (lf 139649252048936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 4362477601) (lf 14564335777) (lf 3490073)))) (node (node (node (node (lf 1597575) (lf 3375401) (lf 1597575) (lf 1597575)) (node (lf 10994520702001000833058) (lf 131953610063926) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033730115) (lf 59930430971973)) (node (node (lf 1187977) (lf 3424599) (lf 1187977) (lf 1187977)) (lf 132504104607913) (lf 1679437) (lf 62129722712141)) (node (node (lf 102815008792731) (lf 3309953) (lf 102815008792731) (lf 102815008792731)) (lf 8120639541) (lf 121510599237781) (lf 132507192107185)) (node (node (lf 29140078370853) (lf 16912449543) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697948) (lf 12839492372788972978204) (lf 8389533761))) (node (node (node (lf 188423) (lf 3375413) (lf 188423) (lf 188423)) (node (lf 7315267629) (lf 119859653066816) (lf 7315267629) (lf 7315267629)) (lf 15369543875) (lf 129757741613220)) (node (node (lf 84672462880915) (lf 3391845) (lf 84672462880915) (lf 84672462880915)) (lf 29140480991253) (lf 1695823) (lf 132507057873101)) (node (node (lf 10805813403) (lf 12483338298) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 12617996333166656798742) (lf 2039929)) (node (node (lf 6641602578041397330052) (lf 14362001425) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 96111964126363120197550110) (lf 52232909938767) (lf 3482023))) (node (node (node (lf 368669) (lf 3522875) (lf 368669) (lf 368669)) (node (lf 3288719399) (lf 125358687682646) (lf 3288719399) (lf 3288719399)) (lf 14430101703) (lf 7047258153)) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (lf 34638441930775) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 6375596055) (lf 16644087928) (lf 6375596055) (lf 6375596055)) (lf 35738222026797) (lf 136903762043093) (lf 2089147)) (node (node (lf 100617059360931) (lf 98967321215016) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833759) (lf 17114587295) (lf 3260687))) (node (node (node (lf 9961593105864873607174) (lf 3211591) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819226791) (lf 139653278580836) (lf 12819226791) (lf 12819226791)) (lf 1044953874766020744) (lf 16175145129)) (node (node (lf 5972959255) (lf 3539321) (lf 5972959255) (lf 5972959255)) (lf 1515577) (lf 5839151123) (lf 132507192090799)) (node (node (lf 10625612834976808796176) (lf 12885426183) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115557187765) (lf 12765570287955625000986) (lf 8523735135)) (node (node (lf 128104447402149) (lf 116560312827956) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421857) (lf 122060556337312) (lf 3277083)))) (node (node (node (node (lf 873787397950718084) (lf 3506473) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204361732267) (lf 105565599039546) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 13134568226422340206660)) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 6241755205) (lf 59930565189677)) (node (node (lf 981886983952629915) (lf 1106053) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719541) (lf 120960776315028) (lf 132507057856689)) (node (node (lf 88253503491431971867082756) (lf 11274616849) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356244535) (lf 16980353243) (lf 3162371))) (node (node (node (lf 1237127) (lf 3506485) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 136352327729216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14295867589) (lf 7449944103)) (node (node (lf 46732801122323) (lf 3539301) (lf 46732801122323) (lf 46732801122323)) (lf 11363446580124630417428) (lf 7449731143) (lf 139104396091621)) (node (node (lf 12684894365) (lf 14228168788) (lf 12684894365) (lf 12684894365)) (lf 33539064422427) (lf 122060287959238) (lf 16712007896)) (node (node (lf 1368103) (lf 15301640209) (lf 1368103) (lf 1368103)) (lf 106115691405487) (lf 69825364451359) (lf 3178761))) (node (node (node (lf 1679505) (lf 3162431) (lf 1679505) (lf 1679505)) (node (lf 4228243499) (lf 138552827412566) (lf 4228243499) (lf 4228243499)) (lf 15637995717) (lf 66528037642341)) (node (node (lf 5838725143) (lf 3359091) (lf 5838725143) (lf 5838725143)) (lf 34638307581975) (lf 16174948559) (lf 7584211023)) (node (node (lf 10805829783) (lf 17046741118) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 1777877) (lf 1144052859522465978)) (node (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (lf 9371810785588751483038) (lf 14967087321) (lf 3490067))) (node (node (node (lf 1302663) (lf 3195211) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 139653681234026) (lf 1450033) (lf 1450033)) (lf 58829979639883) (lf 61030211084363)) (node (node (lf 10330428900450144256008) (lf 3391869) (lf 10330428900450144256008) (lf 10330428900450144256008)) (lf 66524279136309) (lf 51133264076883) (lf 140203773485231)) (node (node (lf 864779649745649808) (lf 14362001415) (lf 864779649745649808) (lf 864779649745649808)) (lf 103916399665325) (lf 14967087323) (lf 17114718431)) (node (node (lf 128105521160359) (lf 128654940913716) (lf 128105521160359) (lf 128105521160359)) (lf 106115557171377) (lf 7181475939) (lf 3211553))))) (node (node (node (node (node (lf 548899) (lf 3522851) (lf 548899) (lf 548899)) (node (lf 8560081976655523119240) (lf 102266795671606) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 869299194305118384) (lf 811043)) (node (node (lf 1695919) (lf 3391829) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 139654620758136) (lf 132503030849709) (lf 132503030849709)) (lf 120410416455883) (lf 13355938164705535475786)) (node (node (lf 10330573028833030733832) (lf 3359103) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 66524279136297) (lf 51132995510293) (lf 1974385)) (node (node (lf 11208532131) (lf 15301927012) (lf 11208532131) (lf 11208532131)) (lf 139101174472885) (lf 68725718605909) (lf 8523849841))) (node (node (node (lf 565253) (lf 3260715) (lf 565253) (lf 565253)) (node (lf 1053944579064422562) (lf 128655343566906) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530505150531) (lf 130307766132933)) (node (node (lf 1812127763) (lf 3195229) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 14027432133) (lf 68726792429645)) (node (node (lf 4093878299) (lf 11274616837) (lf 4093878299) (lf 4093878299)) (lf 136901614297257) (lf 48934106488855) (lf 1085498367919390896)) (node (node (lf 99517413499043) (lf 12215001142) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148527) (lf 14832803997) (lf 3252619))) (node (node (node (lf 756683911430455428) (lf 3473719) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15906250925) (lf 125358553464916) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 1612349146718289958)) (node (node (lf 99516339626131) (lf 3506535) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 16040730831) (lf 139104127590605)) (node (node (lf 8117414157133615939732) (lf 15301640197) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051482) (lf 1777753) (lf 136904768684216)) (node (node (lf 3691323431) (lf 16107315312) (lf 3691323431) (lf 3691323431)) (lf 140200686117047) (lf 14967070927) (lf 3244301))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (node (lf 91277957943850287122169894) (lf 136354072559706) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15638077637) (lf 16175145189)) (node (node (lf 118209782210711) (lf 3539315) (lf 118209782210711) (lf 118209782210711)) (lf 101717107859607) (lf 1974481) (lf 69826438324303)) (node (node (lf 12819095703) (lf 11275395112) (lf 12819095703) (lf 12819095703)) (lf 35738221977629) (lf 52233044189259) (lf 1711436585126035516)) (node (node (lf 89464347826477860678582308) (lf 131952670539816) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4362592289) (lf 14966988961) (lf 3375385)))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 119858981978166) (lf 58827831877675) (lf 58827831877675)) (lf 869298094524989600) (lf 59930162520133)) (node (node (lf 270353) (lf 3539285) (lf 270353) (lf 270353)) (lf 106114751766697) (lf 129207314800843) (lf 1941613)) (node (node (lf 50031738707987) (lf 3473791) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023605) (lf 12544200348022960848916) (lf 111225344864161882050265136)) (node (node (lf 29139809902627) (lf 16107233392) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 68725718556749) (lf 8523751489))) (node (node (node (lf 1613957) (lf 3178801) (lf 1613957) (lf 1613957)) (node (lf 4094009387) (lf 139650460008506) (lf 4094009387) (lf 4094009387)) (lf 11953940561512599404548) (lf 129757943210180)) (node (node (lf 10134659219) (lf 3342687) (lf 10134659219) (lf 10134659219)) (lf 33538930286643) (lf 15906480325) (lf 110016824881924623227781164)) (node (node (lf 6241361941) (lf 12214255621) (lf 6241361941) (lf 6241361941)) (lf 136902151184553) (lf 12617996333166656897094) (lf 811059)) (node (node (lf 125905692598437) (lf 12886089792) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 139103053717661) (lf 3350935))) (node (node (node (lf 237573) (lf 3391803) (lf 237573) (lf 237573)) (node (lf 8707709976289488486564) (lf 138552693194836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12027664488512300269574) (lf 1908841)) (node (node (lf 954848892909928580) (lf 3441003) (lf 954848892909928580) (lf 954848892909928580)) (lf 103366241058964) (lf 14966972615) (lf 8855504637150434525356)) (node (node (lf 4228112411) (lf 16107044869) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 8120901717) (lf 2072763)) (node (node (lf 88858040197222780681601030) (lf 16912621692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309471) (lf 17114587351) (lf 3162383))) (node (node (node (lf 385041) (lf 3227973) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 131956697071716) (lf 16040468655) (lf 16040468655)) (lf 972891882010476680) (lf 15638241449)) (node (node (lf 963870386419851398) (lf 3449251) (lf 963870386419851398) (lf 963870386419851398)) (lf 101167352037526) (lf 5704933395) (lf 110621361578709332567638062)) (node (node (lf 1318945) (lf 12214919222) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 52232909840411) (lf 139104127525053)) (node (node (lf 89464347826477860678565896) (lf 100067638165556) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96716463925156082222497824) (lf 122060556402896) (lf 3522841)))) (node (node (node (node (lf 1335443) (lf 3408169) (lf 1335443) (lf 1335443)) (node (lf 10994736874783114616866) (lf 136351656640566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570601027) (lf 59930430971941)) (node (node (lf 1319057) (lf 3473751) (lf 1319057) (lf 1319057)) (lf 7084346957107568115856) (lf 5167996997) (lf 62129722712109)) (node (node (lf 120407060603027) (lf 57349) (lf 120407060603027) (lf 120407060603027)) (lf 4362543145) (lf 119311307415701) (lf 132507192074449)) (node (node (lf 55528357437477) (lf 16912539772) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401632412) (lf 12839492372788570325020) (lf 8121098305))) (node (node (node (lf 319495) (lf 3391797) (lf 319495) (lf 319495)) (node (lf 4094009381) (lf 125357211287616) (lf 4094009381) (lf 4094009381)) (lf 117111747289283) (lf 1062977070777794724)) (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (lf 93089501971846011145191444) (lf 5302214727) (lf 132507057873069)) (node (node (lf 10537361557) (lf 12885426181) (lf 10537361557) (lf 10537361557)) (lf 34638710399019) (lf 12617996332616565440534) (lf 8121032793)) (node (node (lf 8412490009117514285188) (lf 14362484822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 96114251527134608856825886) (lf 69825364451415) (lf 3514795))) (node (node (node (lf 9887797121271134814212) (lf 3178813) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4228259887) (lf 128657222615126) (lf 4228259887) (lf 4228259887)) (lf 118211393151171) (lf 8121098345)) (node (node (lf 3691175955) (lf 3342703) (lf 3691175955) (lf 3691175955)) (lf 31339772698647) (lf 14027448525) (lf 7584211051)) (node (node (lf 6375858207) (lf 16912449541) (lf 6375858207) (lf 6375858207)) (lf 35738222026781) (lf 1777879) (lf 1925339)) (node (node (lf 783718705347707014) (lf 100066832859176) (lf 783718705347707014) (lf 783718705347707014)) (lf 7084410014100092207262) (lf 140202699579599) (lf 3293455))) (node (node (node (lf 1302673) (lf 3227975) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 131957099724906) (lf 16040452263) (lf 16040452263)) (lf 1044953874766004360) (lf 16712016041)) (node (node (lf 5972877321) (lf 3187075) (lf 5972877321) (lf 5972877321)) (lf 35737953558581) (lf 6107586627) (lf 140203907735759)) (node (node (lf 10805829789) (lf 12886007872) (lf 10805829789) (lf 10805829789)) (lf 106115557187757) (lf 12765570287955624935450) (lf 8523735103)) (node (node (lf 101716705222823) (lf 117659824472116) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389105) (lf 122060287901856) (lf 3522845)))) (node (node (node (node (lf 1089541) (lf 3522857) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 116560715481146) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 13134568226422340206628)) (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (lf 3557187619) (lf 7315497029) (lf 68726792478797)) (node (node (lf 981886983818403986) (lf 139269) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107974313) (lf 118761551593620) (lf 132507057660081)) (node (node (lf 88255274378863047984037892) (lf 11275477032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244511) (lf 14832853149) (lf 3187075))) (node (node (node (lf 1368199) (lf 3522869) (lf 1368199) (lf 1368199)) (node (lf 11611234469) (lf 138551351017536) (lf 11611234469) (lf 11611234469)) (lf 15369609413) (lf 7047012391)) (node (node (lf 3557007381) (lf 3359079) (lf 3557007381) (lf 3557007381)) (lf 11363464594523139899412) (lf 7449862223) (lf 132507057823949)) (node (node (lf 14832378013) (lf 14362001413) (lf 14832378013) (lf 14832378013)) (lf 34638576115755) (lf 122060287959190) (lf 16712007864)) (node (node (lf 30239321546787) (lf 15302008932) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405471) (lf 69825364418639) (lf 3211529))) (node (node (node (lf 1286277) (lf 3277119) (lf 1286277) (lf 1286277)) (node (lf 7449468971) (lf 139652339056726) (lf 7449468971) (lf 7449468971)) (lf 13356277897) (lf 62129454227497)) (node (node (lf 5838921751) (lf 3391859) (lf 5838921751) (lf 5838921751)) (lf 11437260579666835947558) (lf 16174948559) (lf 7584210991)) (node (node (lf 12819112095) (lf 1187847) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 16711885013) (lf 2072701)) (node (node (lf 22542605918217) (lf 117659019165736) (lf 22542605918217) (lf 22542605918217)) (lf 9371806279240076607646) (lf 14967087313) (lf 3162391))) (node (node (node (lf 1433735) (lf 3244363) (lf 1433735) (lf 1433735)) (node (lf 35737416605737) (lf 136355548954736) (lf 35737416605737) (lf 35737416605737)) (lf 58829979607107) (lf 61030211084331)) (node (node (lf 10330573015638220111880) (lf 3416479) (lf 10330573015638220111880) (lf 10330573015638220111880)) (lf 35737953558569) (lf 48933972369477) (lf 1144046262788374734)) (node (node (lf 2885984291) (lf 14362402902) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 14967070875) (lf 17114587327)) (node (node (lf 128104984289445) (lf 131953475846196) (lf 128104984289445) (lf 128104984289445)) (lf 106115557171361) (lf 6778806339) (lf 3244321))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x940118b4f12560af441a87bb11ba241c31d863d0e6613c429589430ef61d4c4ad43eb925e249c0de83eb16b3254c19382ee960f16ac03543eb925e249c0de873b11da1ec441b802500462d3c177892b06460faa41fc7b9107d0cf619e893f03c62d645834b5b865e1cfa5acc92716af193c0b786570ca6253c4a38811126e2cd614a8b3496ab0e240354b359242246400f855709ce1ca42fb85f90e5617342e886bf0d8202240358279028a102a408c16f0fcb155c59a433d83c6249c0de80f3029a0354027891f0006000448b833d125e038c3ef87e10fca1e7c3d187a90ff61fcc4088111039e098412d8b4f12560a7458d88350f7621341a2835302e92d4e01280230e7623b45a8c8ff106e0af25a7c31f05dd0cf649f81e3124e03d4079814d01aa0b6c16e833d12a62d3633b8b1096971edc4464b49888e15025a3c621168b14345a1c8b911b6222a5a0c88d167f22c441e4b3d91fe221a59dc32d0e852cde55c883a867b2cdc19e4b398f1a256a59bcb37127d2cce599853e966f155c0b78797129e2cd6273878d0bee2cce2e7895a96630ca40d8820496572424483433d926e249c0128023067a24cc39d8b2b11da251c3d88837057a24ac597c32906ea2c5219ec937124e0094011833d0e7623ac47687bb0f62213441b8345057a0d44495832916562cb658a8946965717ec5744b1583620b2219ec93f009e247c48b825b067a01d458a87ce963f2b8c4754ae9804e009431083cf95921cea19ecb2304b6013c48f8b1506790f362fd8620867b0144027800300021fc44108113042e1b8c30188bf11ba19142238aff15b624ea0f1c1bd01e6053406a81e3067a193c58f80df125e196c4a983cd096a06f4576892b02de013c48f80250046000448b83cf126604443f982ef05e61e8c192839b07a21f4449b895b00ea098c57489070f7620d4160836916531d3c4ab4ae98ef616cc2db878f0f12250c4a789570b3a137c2fa43cf95da24ac574829d106a1eec4268b25126e0d4c59443cd95da24ac1e783cd126e24cc1a98ae9053a20d43dd884d16530d14593c39b05e5203e474880e963f0cf458f893e964b0c9439f4b1f8cb62c1e4a98b058c9e2c42577c73f0c7f0cac1f2c2bd12550cf60f181bd01ea03cc0a680d5004a008c010863f01be24bc19e895315da24ac1f281ef102e1ec441b82ef064a0fae49b83eb05812ba65768b1b1255209e14e82bc87cb06f44978b0504aa2bb4495804f123e000448b83e500ea1f443d187f302220a744138b07068a0fa63dd884c87cb12d41e683e512650f361e682f287cb12d41e7893707d20f94576892b053a2c1c4848ae8879f248448c832505e20f141e18088867b03d4079802500422bbc19e43cd924224641e783cd01112bbe12a863f01ea03cc0a6891f122e2c7c03a8aef0f9d2c7e1f68b1f16471eec475873a96430c741774b1f829a013c48f800111222c240898b1d8fe22c563cf87fb02e918fe0f181bd01ea03cc0a680d5009e00940108001122e071c49780e30fbe1f843cf87a30fe6044431f895315da24ac58d88370f62205c58a81ee96370a7458cc02500460af258bc3250e812c560de8aed12560a744138b070f762ba4582c39b07ca0bc41928936904f09f40b7882695d309f40b7884d068a209e1a883e9126e0c94207463f804a0084574833d83de0ade40d87b511e21cea0f1c1bd01ea03cc0a680d5004a008c12d882706860cf40f181c7125e2c14327863b0cb618fc4a98aed12560adc41a87bb11222374588893f162a14ac3994b158a5e13a449d8b138ac21cf2588c55b0e792c16497814d104e0cf41a180f501e603540128023004207bc40b881b0f621ed441b88f116092c3e226852f097e1912586c895160723bc4864af186561cfa43bc8e910ed078e0a6825b104e0cf41a181bd01ea03cc06a8051009e247c0018001122e078c5788113038e24bc581893f09e22c1c3dd889111ba2c2403a87d10f46208c10b8b0b8c061cca584c4f10b6a11342974b07804a008c41a88eb160b0adc4958aed0e76254a579c31d15e52c0e00089170a4a038c57787de960313ac2864aff8aa6150257ec5570b9e17da57dc02500460adc57cc73b15ef2b1c41b4af589d624ea579c387081d2bc63f88aef8f3e2ba2576c32105dd2bae1c3895695d31fec027891f07da05d2413c051009e000c0008111042a1fd446a882695cf0a741af82b895cb0a6c17c81c7057a192441a8ae3921222fa570c5fb0c3d2b7e064851c95bb110c28b82cf070a0e0c0354adb89d61cca56cc25304292b5e3198631095e1b040354acf89a22b3a56ac5fd0d221a22569c5fd0d321a1a568c90911952b3e13c8088959b17f43464acb917e242440a4ac9916a2b1e47f88ec958b0b7c3238ac3908e2b0646d88c4957f02dc2854abd816e0af255dc4290c392ae63da88b8956f037c1704ab5838e0b7a559c0c3155f14c42858aaf11212ac63d8883705752abe3dd8884955b193c39e4aa18012066c5504aab91f21ff2554c7d10f8b015c3d187c4954f1b5c3234aa58f3a0022551c0091543015c3ce88f70f852a7e4848840953b197430f4a9b8396073454cc00900ea1e8447c87d0952f1f4403a4a958f662402549c8dd121223aa548c65713fd2a3e1878a08951b0bf418189f295172a2c538865114fd2a2e329865714dd) (ReplayFast.packedGroup 6 0x354011802116d20b5c16d8289020e1fa43f687b10f6e20dc479863f12b6173c598c5570a7d2bbe012802315dd18fe31f8953038e249c0de802500461e2c39d82bd129e193c329892b052a2cc25d4cb0112862e9e2e2853e8c7f15641f6c025004618fc3a042898512256c1f2863912a50a262a383ed12a6153c144893a974b139c33a82950e510a264908919003e2bfc29f84cf0ba202240e3892705121e143c58957129e169427386750bf2146c395817b087a2e8a598cb31128d0fb62a38741065e0fb25b4c0f316d22e9417a830916d6254a45ac8ff11692e9601380230042041c3f387e90f761ec4420888705be1cc4151850d126624ec5d28953174e1d544ad4ba78042008c08387e70f76210416f82a3165324cc3c28b28974b15545d04b6981aa151c07c8ba112a6153c49d8b6907ca256a5b4c5471742254c490801f0f0a1e2c4ab894f16d21694273892b0bf2146c1c3817b087a1dc45d1c6c500d52e8601280210e821cf4195832f0c9e24ac493829b03d60b7c54f8814973f23cc5cec8b10fd903d649f80d501ea24fc2a38b3317322e6e3c689529733151c5ca4b978ce21cf25cac73d0f1e19c44a74b8d8dc219325c5c43d0a3518e62a386390e792ce61f28b3896db23dc3f846398cee0fb60e3892687cb153c19ecb5f127503d6497830101e6008c01080f5020d078e3a6894281eb1f9c3dd884101aa03d40f1874912b60e9416f82a316f503d606a82db01ea078e4ab87930f122db44a940f58e92256c3c689530ab21fa43d88837004a008c3a081c7124e0cb41f240f3829a035407980f503c60cf406f83ed0c712e265c187410ac224ea5a9c6a30ca22b825a4c1f9171518e649b892f02de013c48f800102ea1fec400879f0f521fc442e88330222044c2788b49078e256c2db863912a62d4c4ab802517122e04573892a96a700940118b8f12560a745c64639878e256c5a9816f004a008c31c8b8f92320f0c1c3831d081e0b24177818703e2075a5a4c937125e00940118b4912a60c945bb840912560d445c482c0969324bc5c78957172a1e140f2c937125e009401083b904ae2d944958ae7106e1ec440b81e5124e1e445a44b9595f62e4e3c2895a95f724dc028891f004a00845b2875112560bb44a5835f15ce0a741918afb106a20dc49387bb0f62198c4268817068a07941088282971f24dc5c7892e97230e1c18e8408971f1d244ad8b59124e1e2c5a4c323169118e6495829d057a20d441b87bb0f62224446e88ed0a5e1ccc31c873a971b2e2415e4b8b83ca249a1f6c33d01be24bc0f180f501e600940118b5712a60fb44ab8b8112562e241b482c0971300940108837107a1ec43db8817111a2e0c49d855f0e821cf4193864f170f07ac4934b85958219225c1c02700462de21f6c02500460fb45c0892b057a0a745bd4b818642158c3a04b7f8dee2df626f872696f71d3c49943ed804e008c41e87b7111a0fb449383270e82157c49d8b7989d214321f6c8370f62205c012802107da07925bbc32105d92dd641d81eb16e31ed440d4b1d8e6620d448488dc886f10dc28d43e78d9201aa19ec33d073624fc06a83e716e224dc58e892f064a0bb258ec14d01aa013c48f80010a56256c1d58b1d02212dce0c4822296e324fc06a8aad16db14ac4ad4aad829a013c000891707420e9408880e30fe623e43f043e7867a24fc4a9839b03c603d407980d507ce24dc5ac8927155a24bc19182ec955b03cc07a81e312a62d6449380d5029a0f9c16c8aac96a71e144ab4aad926e254c0b78aad12562d4c32786570ca6253c59acb35128d2ab649b832915592cee47688fd91fe23f2556c937073605bc08489211232013c48f8001122e05d43fd879f0f9e1fc408883ab074e256c03a85cf096a05b4206828901110cf649f833d12a6078c07a80f3029a03540278001122e2cec49780e30fc21e8c3f9811116da249c0128023004215645b7892b053a0af441b87b1102e2ab40f54b6f86421d02580c02700462c025b6c32716d715643a04b3b9676249c5828027004a008c01081eb102a205c3dd87b1108222fc44382df0e5e1cc4324850d088e24ec2aa854096d30094011829b057a0b7c5aeca9f10692cee01380250ab214ac4ad8b5d0e5e0a6c4958b3b160a19b43398947129e188436d88b50c8e2d9e3d888c096bb009401182df10821eec41a82bd125619dc59d452b8ab22d7219ec93f03c603d4079814d01aa013c00089170a56038c3ef87e10f3e1e8c3fd87f3067a044a5b2c31d05d92d8e2ab8b6189ce17da5afc55116bb173c29f433d927e013c48f833d02e92d264a787e5852a103219ec16f067a195c3f2894e867b1cec475833d0f761cb427588bf127619242a88b488a5714ac4938b598cb6009401082b7856e07aa574c65b03d514ae295872f05360a8c495893316ae24dc1948375165a194c5744b578f1a20463c9895b0c7b1d244ab433d804e008c47687b1110e143449d8551067914ae16f88410f7623ac295463b852a103a295cb570e750fae32b8811129d0cf63c68b3283c703540f1833d01be0fac4978927037a0e6c178832307ce24da1f5c0d503c60cf406f892f124e06f45ac80d503c60cf406f892f124e0fac0de8b4f05e60bbc4958323053a24dc49983d116710fae06a80f301ea078c19e80df07d624bc49381bd01aa)) (q (ReplayFast.packedGroup 6 0x2bf23d7c0f303d2254c4958b57126e0c2449f80230042078c083816f0f161e144a78957070e18ec1f789268c770ca431d41e38fd21ec4443878b0f0a253c4ab83870f5e24ec58081e28f5f248400f85510b4a14743b880cb15b51e9e3f487b1110e22fa31cc37505910fbe0e38b5887db22bc16ac0750f5e1f620f4c0d503d2037c49787e305a90f961af834685ab03cc06a81e901be24bc16a83e5126e0fb449583250fa224cc14e802500460af441e87b7111a2e221f6c1e901be24bc06a80f305aa0f9449b83250f4d0f9601280230abe24ec5c0892b170622343db883d05820da41a9886485b320fc16042d581ea24ba0f4c93f05b207a2144c2f50e8107a649f8559127e03cc06a8025004607a449b8bab162e24ac497829b051224ec15e883d0f6e22345d44289962e2da449741e981aa24fc5ca8b3281e70b5449f80f312a607a4144893685bb1afc035428981aa0f944ad854f1276151c4908919003e2bfc29f84cf0ba202243c58785129e255c273828d0b4a17e428d817b087a117403586c50e5507a6079895301aa2ce449f40f98f72207a079c93f01f2151c0798937175624ac58b892f053607a416e8b87102e1ec441b83ec83d3151c06a80f905122e82079c0f901e607a4497428191de20620f4c54701e903ce49f854701aa2e644ad86390e7a173c338866b0cee150c4a78947124e111c2fd802500422c1414081e915961922001c0f3029a035400180df125e0b541f787f112a52cb6013802507991fc65ab89370fe20bd418d8315124e24ac594c9211232007c5b28b4f07860f1c1e2895b01121e2c3c2894f12ae0a541c38b8f09be0b240bd81f5035a01ac575c6c30e552ba635f872a8fe32d5c49b80230042041c3f487eb0f621ed441b881b0672249c3f6892b16360cf449987f10eaa2e4a3f6c31d004a008417781bd15d10ce60108023020e1fb43db88f30fd21ec441b8323067224ac58d87d112652b6e3618ba286730c8c5b2873b078e256c3c28aeb06712ab61e38b6490cb2dec4ab47f3952a20e21f7c00301be24bc07982d501aa0fbc3f1c7f305ea0c5c3f14857952a22223f9c7f3126d21362fd8644904f17ec32447f385ea1e9c49583110fc7249c3f0c6770e7d1e9e5768b7716de0f0c39f86771232007c0eb8017030e0b2416683850ac2033a3d1c5fb0db6194432343ef804a008c01081070fd61ed440d87a712560cf41a883ef12b61e8c49b8325078e101c178827d037a2d2439f43ef8042008c08387eb0f6a206c3d3892b067a1fa43d88837004a0fbc49b83250fa224cc19d82bc8fa30eec17647a795da0c840de8bad0e7d1e8e3aa893306a62e0449543ef8f12255c3a78933170224ac1a9833c85ab037c49785470a9a03e44a980f5804e009401087410e7a0c9c192864f0ce219ac4938937129e251c14085fb03de188445a8816800703cc0a680d5009e000448b893f01ea0b4c07187e10f461fcc088800305aa248448c83ef05ea0c6c18a8319124e24ac49b8b4f03a62d941e383c512b602243c2878b12ae253c1c385cd09be0a54164854503ea134439443ef8046008408387e90f6220dc58d892b16ae24dc490891916ca0f0c1e280890683173422a85448673194c59642d580060004027814d122e03d416980e30fc21e8c3f981110fc61e9c3e9893f01aa248448c891f004a00842a380f90a9e0f9449d895b15fe14fc26785d10112094403a86eb05aa0e6c1a08339155a0bb41798937063a0c8c0de892b124e0ae432d8b7485ab248448c85470a9e24ec29f8aff099e174404485b307ca256c01280230ef6241c3dd883505aa0f0c5b2882712550b561f2895b0f1a24da001c04f029a000448b80f505a6038c3f087a30fe6044449f80f301aa254c001839b06722ddc49582d505b20cf601280230042041c160863f0fd10b5606a80f512a6000c1cd8b7712560004027814d122e0b4c07187e10f461fcc0888339127e009401180210a8e03e416088370f62205c3a08327124e2c140f581bd05e5000e4a9804f029a000448b80f505a6038c3f087a30fe6044449f80f300060b5416cc2f516d50b5e13a808885ab008c01081070fd21ec441b8b1b1256094e2ac8b6e8007254c027814d0002245c07a82d301c61f843d187f3022604443f187a70fa6208c07980d50a8e03e458b854712a624fc028891f0006245c49b8b6f12562c6c14e8353106a20dc3dd87b1109a23744838865068a0fbc1298075042e08844ad860315b60cf2110c5bb0dce1dea07ac93f01e6053406a8023004224bc07a893705ae0b5416e82d910ae254c11081070fd21ec444387d115df256c45fcb5f12761d4c58089428fa30eac594422187360424027891f0002245c2a783e51276256c1d883ab126604443f987a30fa201d425a854712422464012802315fe14fc22384530ba20224375822112560af441a87bb117e1cdc32542219232007c1ba834f0442007406480b490af24dc01280230042215c08387e90fd61ec43da883710362bbc32781eb124e0cbc5b54857926e00940118547175624ac5c38b51102d1fc6028804f000204443f8879f10ae0dca5c3c547004a008458887410c9e0cbc5c34bad804a00843278677170d2eae195874096d300940118aff0e7a1d04223864f0cee19ac1958927128e24ac2fd8ae48c7f23fc41b42d781e6) (q (ReplayFast.packedGroup 6 0x19cc1978b93138d2e6e48f89bf0bf6193c36d8b9b134e0a6c5b3c1c70e66191c5b388de97370c945c9c78f135d2bce486884591de2112559cbab135e1e3c48fc671138d241e48688c391de230a448c9b31122274c1e685c5137613ac48f89a30b661e3448389ae955f1ccc46e87bb106a22cc15e85050c41241e2c1809b0132025c18a854f01862164285864f110a1eec483878b138e1cac394876f0daa102c497c39b0ef521662a780c310b21cea48fc9d311221db43a7891f0132025c03c8077118a0f7c20548c58132025c5794891879a017402c85c50b611ede44c88b110911ec644988ff11bd0f364d989b709d216cc2c1809b012a17741e687b7139626bc2a48319118a23ac47687bb0f622244443852f17361422462c793139e026c04c873b0c9e1e5c4e3872b0d7a194c4df47b7936626dc1e689cb0a922acc2d985830132025c02e8059117223142e487b50b621cec5c989a301862abc5bb80df111a269c3db83c7107a102c1a8837b125e0aea5c9c64f0136026404b8387081e102c1948781133e1ca45c948c580f601dc4e985db0b3a217245cc54909d2026404b88eb11da1eec3d88891110e2e3c5bb89a70186268c18e8aad081e274c1c3885d8f0a273a3dac099012e0bd4184885c879b1d044db89b30b66160c46289a309d2152c0618b77110a222c3dd87b5112222e45c789a7064e267c39e83cd0a5d2e8e0cc82c0879b193c223809b012a19ac23789bf084606641e648c589d22dbc19689a7133e037c2a585311122225c3dd87b5110a231439e864f0136025433589bf0bf6071c2848ba18c922e6e2118b99888e11ba559c9b30b0616cc5cc89a301aa26dc274854b15652e6603b89631732272c5b780ee973303544db84e90a9214c444887bb110a14242118b990032026c04a807b12c611642374b9980ee258c0754aaf89d22aba5cac1e511d52e4e33189c6971f037c29843ef91320fbc39d4b89910a037c3dd88910a61219643282ba970f17242fa4b7b89d214225bcc6d50c8921960f288348f6713a404d8095120e24343dd87b3110a22544324b7789d2142a5bac8ed0e752dae564861e96d3194c549c73315261cea5b1c6e10c892d165a2862290af215c3b34b5985462ad25abc2a305c12a563b38a95116d2d5619082c896a3194c18c873a96931b843234b39863a103a59ac0df16670e741704b2d8e9a176a594c1c70c912c6e2fe869b08561872582c105108224243f34b01816e0b3257dc95f1242022c05d80c115452bbe151873295d317f4348865d0c391e8647c87a095532aa403a4acb81be0b8a563c29b05c1126e346868909361202555c0bf05752a960618b789287231414d80df0f6a211c171492f853a26aa48fc78d135d1f0e3e18056922f16cc2fa48cb8b661dea45fc6530e7522be27488a78186142a43dcb450c392196297850d088e108c238479f8f3e2a9242fc78513a5217641b89a690b323cc5a5850a906f0f1c20648338132025c3c989af0ece1e141a8835f13a6102c1e089aa903f030c15d481b841e084c2ba85730216043c23f847b1545206659b861e902323dc43d4395883e128c2224393872a01941c94801830e0b9c16647f189ca2ba23f6c38b16a91fae19182ea8fcb05ec2d585f28fbf12c403585ab0da51f6625684448fab025c04d89b70ab217da3d7c76711f61eec46588dd0d0e15b439947a9870e0b2a3d3cac70e7518f62e685ee8b2f15245c143ef8f6e23ca1f5c8b30db60ed63dd89070ef50cf6327866b03c50ce648488b283d323bc44a41e592122242071cae31165000e06a81e912a6038c06f892f00060c6c18a8319124e24ac49b82f51651078e596894681e701d41da80538faa235442f40518362013e33486308007038c06f892f03d2254c06e80f3000603540f1805112b618f4497893712b60f1c5b2892b009e247c029833d02de05d43fd88010f3e1ea442e8833125e24dc4ad83c70eaa0bcc49981bd03ca2bea029c35f0eaa24ca028c93700a2013c48f8025004600843c28957067224ac029893b1706221c44687b10f6e1fa441e810705822c6c0ba83730ffa23e442c405392ae014c027891f0046008427d874d0e9e250c49984f10b6e2c6c41a88370f761ec444e87e90aea041c2cb81751556229a19cc02300422d945c7816f020e1fac19c87b5124e206c3f641e383d2254c3ec881081c7035407981e912a624fc0f183eb125e0fbc49b8315009e247c01180210002245c3d387b10fd2041c0a480e28f4f20dc58d89330fa20eec19182f3124e06f45ac43ef862a008c010878d0f4d0fae0f48953062a03cc012802300420a6c15e8837107a1ec43db87e911da2234083873b01e607a44a980d507d62bbc49b816f0f16253c32783ef0ca62cd449341e383d2254c3d7892f0fca24dc06a892b127e2d941e3895b124224641e283c301120c7417781e30636249c3c58785129e255c26f8295070e1734164854503ea2b3c39441e383d2254c3d7892f0fca24dc06a892b127e2d941e3895b01e6008c010878503c6255c083816f171d038e07181750fbe23dc3fd47e583d2254c18c893f01e6035401180210fb21e9e4ad87a7020e05bc2e7879716c6253a3ecc1e917351ebe06a80f303d2254c3d7895b0c7a0c2449f802300421e9c3ec81068fc70ca43f247d982de1e444a787b989ce) (ReplayFast.packedGroup 6 0xc6018801c90c7246400e40818102007201ec03d0039015e43180568013218c0044075915a01d23d5c8ad0f5521ae45688808f5b23543d647a591d21e92406c8e910191f0647487c090d323e443e482391f2208a405c8f91015208647b88208ff323bc3fc486791fe2f3a20dc8ff0835061647f8184815b23fc056485591fe227a427c8ff109d1fde48487f68f9b24243e6482d921222723ebc8670fad056643381588267219c099482b90ce21523f7c8670fdd1f6e45887da8f9322c43e448079162228a402c8b1113108f646d823c8e67239c399480391ca1cca3fcc8e10e651fde46e87328fbb238c399441b90d2106a3edc86b0835099e4168266847b20ac11e4185900a06123ebc80703091f36401818482b31fe40ac41338fee04ca056c7db01591f263ee80ac80eb1f5c03a40578f9a015a3e3c7c700ad1eb63e4805680131eb400447ab8f5600223d2c7a500112eee32b864f0cb6279c0d884410c652b760178adc80a71b6c0294b8d8bf62eea54dc0371535216618a88588f3b00943ce4ad98c062e32448c65511210a0e048828282eb023c0ba419d804a06720cfc025033d073e01b81ce889f00e4227442f804e10ba216c027085901160108044959f0cac31c47d9805e1f6222cc04108b1033601580cc81a300ac06840cf8056033a14cc09905310a5e04c829682fb025c0be40478076011a115c22b15b1128e0208ace81d300f407440eb807a03aa076c03d01d9076e01f81da81a700ac06941bb805a06ea0ecc03f03b1075e01f81d6888b00bc22241b9805a06e20dbc02d036d06d601681b48923128c248474397aa2f4a1cac02f072919b633687428f3b17ec30286070012067c3ce88f710112c2e2a68b8e81df16dc58580ef0ef5237e47f88df1615303e2e685f6981b134c262872898171c94263872a891f123c26a4c0980860822603c2fb156d2fa61978be691a3236c468483991de20e2466c8ff11992f8e5f48a4d17c61e143a78a4e980b13c45214c0389ca17d2600c6b50d6e01aa3e7c7cf00e92ffe05f837105752ff639882e28f97015c45687ca97f716dc5fcc4f10a5d2fde396861c97d30cbc5f4874f149e1d543c38a5097eb05ec2054bf38bf6291a3d0c7a1001121be474886e97e302dc15d4bef8ac61d1a36ec18d037a08121dbc1cb0c0e191a029c6dd0dbe01d402983b697db10d43174beb8b6614f25f4ca4b0ce61cfa5f3c66d0e7d2f963c38a4e8e8b19dc2ad8744891b12342104be38eaa29425f0c4f114892f7e273872897bb10fc31746cd837a035417842dd8d820b72365c6cb00d21b32439c8f710e52f6e15183ab068d0f6e03380650d9d0f661ed808307b12f662d785ad00d52c1e2d48b0697af0b341648141019d2f563a9875b145d2f4e535875514450bfe17f82a3073a0b7a5e8c8ff09d62f3e46f8732979b071c562c603158906960d286309797071c591864485af00fc16b4bc985161be43944bc7805600bc28f4bc38ab62e5a1c8c24507212efe14e829b140d2bbe0cc8bbf11211ec657787b1171d1f3e47b87ce977f2cdc15c4491883e12425ddc64501c618725dcc7330f6214ba5d9c29d05712ea62848b430c412cfe1e882f296472b0c16f48b792021d9a444c8ef1111217647788b68fab21744e5805b0fa9217648f89d3118a2172581c6030dc22aca425c8671095247e3a98058918b167402c48b98a5e1914443cac1112d03be58188e080b3016402d805d8136025c2fb405980b6016402e80ef136e1f542a885b11172221a446c88d167e0aea45cc07900f61d243a58704910f272c04d80990e921da44e987270f16271a3d3c7a7110d03be07785631395225634887b29083037c1808b8f074a20ce3db82e081df26ec02c805d01de16dc41989d28fa7199c39547b38bfa187a3b7c7d300e903be4dd84f11082274c48f85250a8e01dc4b185830f161e343c289c7135e273c2d289b30ede193c39d88591172268c46280ee8edf026c04c80970e562ea43b786d508160e6c3bd890d0f6623bc061889513462e3c46289a6923f21044e9885d06320c2418a89af134e23144d1484180b20174419c7490aba16c23ddcb2310810f362788b8e812b270c378872680b72ecc4e78bbb177226dc1e685830132025c02d8059123e272c3c98791135e271c2cc85dd13762efc04a87bb1066269c1e3840b0eaa0c741cc483389e22f0c5e340958136026447588fb012a268c419868f0e561c9c37889c30d32199c4df409585ea0ca44cf854d012a1cea5e3c8dd0e660a8c4d5c75513552f0e5e18bc58de2180c4e14bc3813602643948bc18cce17ec4df4bbf8132025c3bf840c923f0f3448f8bbd8abe1d0248fcbb3139e0f342af873d177226dc5de89a7064a247a5decbbd123f26bc3ca891e977b193c17a832f1756267c4d1829b01be19c44e3866b137e071c35182e3067222425ddcbb9079a01ec03b85990bb52ee61e685cf13a62ecc4e787850f0e272c4e38bb78abe2e5a594c5fb1651025604d80950c9e198423b8441137d2ed607c81ee976716941e64bb18dae180c3224baf85360ae25bcc44716f12eb605b84230a3d22460cc8ae086730ce442043cd879a173c4484ba9813602643944b9b8d1e18725c9c0c305792ace0e386469123274c1e689b30bba17144dd84eb1122272c3a0873d1566268c3358b9b133e)))) (q (q (ReplayFast.packedGroup 6 0x34d60e3889e9a67192406e8c3c9a631a8c00e4d2f8f0e0072696c42b08522a8a695c7f711f534a6007800d0016037c1708849100a2e3c2788d278e9a2262692c38d0ee2348e12582c89a43154428e47b383361eca35cc6bb0d7201aa68fc06700ca1b4a443c533110e192268ec67108ed346e225844d153134661c6838f00d5345e1708d1590961cca653c4e90a96329a689c6b10e452236274854b018622342864d1189ce11d2687c41d08b1343627385f89a1723043234d098a9622ba683c2e115632ac44214053853619442fd889111d2071c459836915c62a7c32382e305be054c029418384b6060c10a4d05836218c244ac5fd19822252681c85d1072340630f8cff8e5e0ae20b0c16102f933f624b842c99f7330430e4aa183262a8267cc601053e219a67bc32105d533d61af858719e70aec5a0850a99e3058c074426185c209841714cef81720a8415d4aa78c062a9a314c6290c5612ca671c6bd0fda1dc4671872a99db004c00a803c99d700ac01785228c7b137c31e4ce98abe2c5a673c4230a35339615e8b3718fd01662d285a90b3a016449e87ed1461338e1498b0699c3108c64d4cdf8b6e295266ec4e50bf1336e275857499b302bc0664cd785261c9a66ac5a50b3229a2669c54918b1085e0bf822d042d334632e89e2973f2e7c08040a7814e3162667c5910b1e30b2666c50d19972d2c401481f861a207a664c5990a39331e0958174998b22cc19b8ad115a9170e32f889487db0fb42e1489583322252661c56318b9330655c87dc8fcb15443f28cb70a7e03940664cbf806600dc4c2819903d51f5604b809b0faa17d21f3c6c707cd32f62768199137932ee3a5874d14c5017609d85f880b7016c02e4cb9805600bc49e85a50a45016e04b809b00b617e265bc5a50a3925163a68944996b00e401a853284ab07bc0f58255050532ce2bd8573021e042c2c28aa298d70a741ae8c6a8d4b10ac352862499631a4430e4caf8b0a1422656c313061628f2655c557195316946384ca781861432652c6450e5a14ba651c4410c5d32861558346993f181c0e086468f831f043e34c9d89d6142264dc0b70a4132662a9851a84af095c0f6486f90de10b264bc66b0c613256188881e9927110428f4c9189e614ba647c4e90a5d323643a844e99171ac43174c8994f217f45384c878aea12642bd4c8583aa0baa641c13701620332640c18f05792aae14e835d155530ce1d783ad152d268e35488ee829b0a8c61941139346004400a80131159029e0a680a7022531fe2fd86550c41164e2c987ad115131f6009889e98f7004c46d409f813e13d42984c798cca2c9263bc6e114f131d601180210006040a639c4410c6d31c6220851a98df063c5514c6d89ea029c2984c6b818a0afa634c4ef017a142a633cac10fb910963e78a970f8610943d04c6589d2297a631ca41073a286a630c88d16ed317e3fb88b30c3d13b6046809103dd096612c826303cd109627684250a113176335873c98b713b430487f898b313a42984c5789d21fe262ac29d06ba031415d4c5382c2102a628c015002200fa312c1990c49313e1898c39853a30e2626c2bd0a071cb4281862096bb2d7447b4c4b91121422624c4ed09de1e7a623c4f90f491ab6356805711a506161098184988b155439e4c4383322eb645a863f0c422eb415e4c418c1230fe27b8866987b07140e08a9898771af43914c3986b6065415c4c3790a2228440d8344986b19943184c3387560b82618c60314d930be3708a6c985b0ebc1d68aa884ff17f4433423d832e0d5413f820f047930ae0878aa298531d2c53e49bb9376005400880131131309e217800910e1309614e8866984720b4568881b0d1108f634e823c984310ac2844c1f89e214c260ecc1d060e0c4c4f74c1d93aa0bf44eb48f786a623da60dc2a305bd306626284cf08e9305e06583850595305606f853498270c2418d89d69823284c34c8a1097a729d433089ec979f0b7403584430c692d26139827703152ca6020803d0a812bbe26584929337133c22c49978c062d224c9c3a1075628224c3c987131f29f434c8a7493171b5c343498794fa25fc53a49838bf61a6430e497f8bfa18724b0c96114ee1a64537497b94ea27b45948a1a92ef00b401582cc92e705a4075496f8f6e0b8a4b5c43d08dd259e219846e8cc7197c3318a7092c70c5c18089d692c31a4c3518a6c92b3284447f89ee924b037c507491d8a3e050c28d491981ca0bb2484c8670c9214b629682e291ff066457348f9859a0b2c12481b691ef0a741858199057123be0cb8ae091d31954577401d92a20072473c94111cd239649e88e491c724e447148e19262238246ec95911b9236e4aa88da91ab257446a48b1929a22c2456c92d1159228e4a488a2913f24a444f489d926a227244cc94511310226492808891032494440487d924621f201dc029007500c648d803090c7007c43140478052011a022c08d00660112044c91d0111005600a80888027004c04440118022022200ec98f0039239e4bf801c91cb25ec00e48e392ee0072470c96f003923764cb801c91b7264c00e48d593360072458c98b003922b64b5801c9147261c00e489f92ce007244ec973003922664c1801c9103258c00e487d92c2007203fc07f003901f603e801c8083010400e403f807e007201dc03b0039) (ReplayFast.packedGroup 6 0xe046a188dc870300ac0168381059d17762ee877c9a93160c2f7477d81da24b4031893900c2017c015800f001a002c01682cf0efa23741cb8d438f121d544ae4bc78ba6350a3bec00f0016003403189390efa00743c78d728efb35244aa80ed125a00ac0168d6f001e002c00682cd065a227c498877d038e0b7c4238ac10e9225744cb8bc69aeb152c5c74d4980c635226b9c74912b935be076892d05ea25da6b6c4eb0b0e142a6b2c7c71abb20340cf4c6f803a1e2c46d4195832a31ba6a8c4290f49352649c800f001a002c693c78d0f262e2644a895c92831d3446e45dd80c624e449883a512ba002c007800d073a0cc63aa889c81db003c006800b01da236c03189391a92003c006800b01da236c0318939023f1d246a840ed92620a6c031893905ee0cc44a080df01da1774061854b023e219469b82bb0b66160c41e8b9d0ac62e2208fc063023e24e2076c56300c624e4005800d001e23741b489310662250414d82f7005e00ac693858301da34de061854b18c1349e031893906d224c4198894101be0a6c17b802f0056148c49e80c30a96219415d85b3107a2e745c4c10102de17ca08fc00f001a002c1b48353023e2372198c559066125be2758d2690b719c44b7433180c60ab43a0873d0cee0cc208fc74f1139018e007800d0016047c031885a928b13ac2a588af0b6e2e2240cc8190579018e006800b001e25144aa8d37128a25540318d4d1291342e0e38d0a9a9b00bc016866b0c6534d6338874680c724c4006800b001e00b408f894512aa2b3c456806312ba1e1c4a88d3512520cbc6a5c6731a8d34d62fd80c305f60a6c0cc81c70caa0af441d883515822a7c323877705bd34a637387ce9a0f0284088494580c625743c2894499730ecc06d82e092df00bc01484e70aae11da4a2c11f001e0034005885b8e9e23721b9c8030e66219c5a5883f11da143415e86190e7504c6061854f1246007c42c850d0262127413fc3730f5a216a08fc93100c624d408f894504fd1df601780290c9e352a13fc00f001a002c46e827f1a9a239213fc95d0016003400788dd11b60c246b888ad07560a8c017802d0a9e030c13f82df12de1df44a486bd0c6e19a469a496f801e003400588db12ba25363c5801c84ff003c006800b10862cf431f82bb06a21e2c4a88d5d0e9a1dc444c874b0d7a13ac4a6827f12911df6014802d037a25bc15e863f11da1cec32786610ef925be0de8029005a066449482950cea081a4a2c00b001a003c08f88dd00c62574498800d0016003c6b888ad126a0eac15182fb128a32e44b78d2699730034005800f1ae222b417d8cb910ce210c16f8741065e34d265cc00d0016003c3018bc78e9622c24b7c93507560a8c2a38559128216dc69449458bba13ac4a245dd801e003400588e50abe32e208fc93500c624c42ee892d12de047c4aa496f80c61e144ae45dd92ba003c006800b0bba22de3c288da8bbb0bec1af895d07560a8c2ee85590abe250449e80df0186341a2eec95d001e00340058b971a5d03b628f88e480c7018c5e380ec87e30b341f882ce89031fe445b4225882a1202076c931001e003400580ed00c61d246b288db1ade16cc030802b005a1d543a88753126a089444c82a30bba24b416682cf07fa174c2e785d50112250413d84f101be2c2c0de896e9ad7212c17145dd8eaa1d2449a800b001a003c46e835f12620a8c0318d6511b635bc2d985cf12821774432893c8bbb00bc01585dc9acb002c006800f11ba16cc08f8755115a24d414d835f05f6173c4a088651a6f34dc472483381be20cc5c74bc787920f2c2e9808880c703b4498800f001a002c03188958e922372031c00d0016003c44a88ad05f61e0c1e08935001a002c0078895115a0a6c3a9889900c6236c14d8bc7127a153c3684bc78aba2f1a368c4eb0da1018e005800f001a22643af83c1126a018c2a38d6480c7017c017802b00c6147c3a085b107f217ca6b2c5590abe250449e84f10da12256015802d059a0b3c1f887828efb24a414a82068df7197c44a46d1818633d208fc02b005a35b2076c75300be002c3aa811f0efa1b441e5817902da03b43a987490efa017c0318d690b62155c2f946d192621b4437d45dd978e17742904d5f8cb2357a6a9c7f711d51b46007800b001a1bf44a686f9003a021c030802f00c600b43a487530efa1b4444c86351292354c6b284eb08b223946b4c551178d354e005800d001e1d2446e8d690f22236a37dc061005e018c01680890dee1bec6a987491ad535c6015802d070e0b3a6b7c2f505fa25dc4964d6d86560b326b5c6d10c69354e04486fb129a0034007800b0dee007426884d3126225246a989551aca35a63288755126a0a8c6af89291acf19dc5ad4d538112003c006800b0dee00743a48d529acb003c006800b0ea6226427884eb11ce23946b1c5510a7935862a3873a9abf1b5c3018b669a9b00bc0158d4c9abb003c006800b0b06167444c8d5b89d6142a6acc54916ed355e098812d16ed355627588589aa71e4446e4d518f2623726a7cb3d10ce183c2844d4d8b4a14826a3c029005a351a6a5c4e708ed35263c6895c9a8f0a541054d458df21bdc0444d438baa02226a0c559175534fe0cc8ce49a7b1fbc0834d3b8ab22c5a69cc5630e7934de2af8bc690cb13a42a580c310ca2e3a420c54b1081)) (q (ReplayFast.packedGroup 6 0x124e005868f0b06020444088dd0b2a15943b8874b1a32124c27084b28fcb163c2c28916846b00c443e8863029231fa015c55711ce158c46d85470636157447288a30cc21cec4798b9d11d607944788ac116e223b459e88b509d200c443e8863085610a442d8b770fca160c015801d09ce0e042fd8b0f01b208d42c48591122f250444c42358bf6052409582590469216e18d86610e7623ac0f288f115822dc447688b510c621f4018842b085202ec060814909d217ec587812b04b2216a457c533097614c2095cae111de04aa42dc0c1017610a421584e9006221f4431861b046a03741cf8531113217043a988d4846b30f454b81e7046a1f1212cc1c504b2191a3f2c0dd0a62052c08043818a620e040804149832e04ae0c88aa281db155c473855d11ca158c46d85470256227c00580c3062a13a4020803b006221f4431865b10b21cec47688b5167a18fc2868423093a052423882031146199c07646138f1600a2101c4e90a1a06640178429057a0b0439782a11aae187c3d2823b0f8d052627380ec8257002c2ae88e50186158c46d83150aae239c27480410076151c101812b11460524270843f08e10526005803f008200ec015801d09ce11c4211850d111e20fc0a488dd0f261e1447188d5052a018c103818d05790526005802b003a22046718749029104ae101855d11ca030c2b188db062a155c47384e90a8e04ac3f288ed167a18fc28682bd0c26219a3f2c56311b60c542a388be8293238c3c688d48257077418a812b11da22fa095c00b053e0a84061831509d2010401d803110fa218c59e863f0a1a22bc211842b085211c43cf84e70f7a1fec00e80450cba1cec4798b9d020e040c095814902ea0d943e142038ac6236c33a80ed80560072031c00b007e00f414d829d11c22cfc44e402f83260a7c15e402b8f221e2c46e80298e92235200fc3c7001f0c8c178400d81be0402005c00b001a003c0318029005e257410188db1ae61e344a888e3003e0c8c6be401f801a002c0078029005e257410188db0f1a238c6b888ad1ae6254427380ed1292194c2fd802b0a4a33ac44f83130e7623c44758ac103ca007c6c38447133619142f787750b4a1674297893d09d6226200fc00d0016003c014802f12ba080c46d878d11c635c445680ed1292194c67583130e7623b445a8891033231fc24f863f167a00ac491801f0aba24f40618429057a0b0448d8d5704761f0a101c063001e0034005820311c617762b18b16840700bc4ae878f12a202263388d38805f1d24014402d978e0bb2014c00f001a002c46e802d12721e4c4aa85630016003400788dd005a24e43c989550f2a254401780291b1100b6005800d001e2374031802d12ba1e143c3895512a20186192805f8ac634d2016c063001e00340058061003a00b44aa832512ee017a030c063078e002c006800f11ba33ac0768949122e22b404488db00be0bd4191889f0cc2066439d88ed0c7e2b9c198405f80c60f1c015852500c2017c00582ed0eaa0e64204815d01d50226015852500c60c946a582eb1a4e0bb2015c00f001a002c473800d0016003c031802b003a00b44aa8559162e2e2449c402d801e003400587911ae62372015cceb01da25240318029001e0034005802d1ad2238c015892906460a546a58d470406236c32781d30bf6216c04485cd0bba0eec1e3893512ba1e1446e8d710fca22b449e83150e760a74476896f10cd1776006800f001635a44718063005624a4191885b005200b414a820303a6352c46d893111ba1e144ae8d450bb924c6006800f001635a44718063005624a41918295081a05bc17680d5005200b410181d310b602242e68d4b11b6351c3278ceb1ae21f94456893d062a1cec0618b9e90b7018c1e2813181ce0bb2015c00f001600346b481dd10b6236c098895d0aae00aa098c00d001e002c6b488e300c6173c1e389311a8a1e0a015c00f00160034471831b01da25243308ceb00561e1446e873b1ae232dc47688ad127a22d459e863f0332030c15e82c10e5e1cc414e861f047604c26b4c00f001a002c6c788dd0f2635a26c8c6730e8d363e3a4895d0f1a35a642d895499d7151c031800f001a002c675893d0a96153c473895510b62e2458b88e29713003c006800b003a1e543c78b8899d7151c031800f001a002c67588dd1ad22554674873d12721e5433889509ad3002c006800f0a9a35a44734ceb8a8e16946754d8d82c603aa6c5c7130be90d961b28c5983360b021cfc0dd18b10566086839f02b131662dc8c589b0f03b401780291b0d36262738d1c9b0f11bc23984e70cf136161a98d83853a23a2498c063001a020c07389309b03039c1794d7f86e202fc1604d7d8cea351a6bdc26b081935e62788d789a4f00340058d269237246c00f82a1053e1e7a6bcc5b70a6135de06a839b05d93536274853281db003c006800b1a9a236c07688dd0f222544017802d0cce18ca076c00f001a002c6a688db005e00b46b980ed12a135ce3c58d729adf05f42fb4d438cd61cfa693c1d7010603aa5e3c27503ad24c60eb82f2925b14e44b9491780c600ac016831d059917c60bc85f081db1af431a40638016003400780ed11b6018c69389388efb0a9c27788668bbb2f1c3c140ed8ac603b21c0c16f122d03b6076892d00c624e4498800f001a002c2ee82a3113a) (q (ReplayFast.packedGroup 6 0x1422680c0530ce2139c2b18d350bde0cbc0238d1d08ea10743ec4cff93e20a8c4f74b3385ee2cca67eca29144a27644d48a0712e200aa67aca25033227624acc95913ad33c605981189133014c008889899db17ec67648ad915a27fa676c6450caa19444f34ceb98ce2ec2671c1d305d5212614d84e901be030c2a582fb156e210c4248b3d173a2014285858307012ac65588ab69967014c009801500222372652c277110131be073853e9103014c4404b2d89d631ba432c30116591ece14d88648e031a743d946ff8dfe021c3804c9189d632ca0a4c025029103b601280ec990300e468d4c6f853a33d261ec03718791b4614e86d090cb0bec43249a78bfa269a628c30b1b090e7e2a5839e8d4b197c35248ef8caa23ba5b1c60316c5268e32a89a2988f154465b4c07882a33f2600c0b319e1238e0298013002200544714bf78166363216bc05305ad220600988808fdf1fbc4474bd9831a108c31b4bc785460b8a5e2c31d078e0baa5e0c3ab18352ebe190873e96af005c0d5861295f70da44e9c2f7175d273e05c82bc9397005c06649c78c262f5c00b802c9387030c17d82ba846f06c419482c8846708dc11981e6937f14b45c749b39ad623224d7c2f90332189459b8bb2923f2cf445a891e93570744175499f873a2d5a4afc8b50c7e3402015c6a30055248600b81870c25247e5fb8508918b006c22247d585360b8a3dac3c70fd51e0614d8c0681370064066409981d600b204bcd1d1a1e11d204ac5fb0c8d022e0c381b680f7082c1048187037101e654f8ab680b7098c54b405380a626cc2ae805a80ef054c2984053918a273c5ec89cb0f0a274c3c989af0f6a1e444e387d50a9601e403b807b0116193c3338bc10cea1cec4df899f11da025445a8b3d15c218744778191085210ac57d8d6d16ee26ec2c18052811723144e78bd913961e144e9809b012e022c48f85f4811723144e78bd913961e444e3878513a602643ea8793135e2f7c37889c301361cac3478bc50daa13a44af8097011601e403b892100f616cc2e48bc70f0226ec20583510ece23ec61189aa970f03742e08530936f06ac167485f884618ba3eac9b70faa2e1c4e547d5918a273c3ea885e965b0e9455b48c580b623142ab89b6918b026c04b88c50bea1d2403d80770a4a2cb25ecc56300b52f5e16680af0c2507f617981fd05d92f3e34c861e978f01e403b807b0b0e17244dd409581360264347869901292e7e17c88e897130a7418888e8970f156402d47d5936e173c3ea4b738cb62d662c38858967f219c4218ab696530a7c6404b218c421cbc15e4b0788ea343c23b426987760c740328adb026e04ec1a784050eb209a45b982c895b70c741654ad786b2281a551c2950e492a8633983270e7d269e34886868a5b1cc4296402d805a0bba4bbc019019d254616682c9028225424b7c2c912bb0df41bf806a92ab0b3416486310c6605042578951849a01aa29acae303ca252429785350dd61cb427984f51a65252657181e5194925061968046927b155428d493989620514035415b89ee311a09ac5810eb6056c09a8118926b148431682ce9263139c2ae85ee92530a4c2034923934e004c008801511c1246e48b8a3f0f1a2a2248bc7850f262902355c05711a61aaa308c61119fd236e14d82f705bd22b636b89fc91532d64510489f88263242005c00b1a3122660058cec87cf002c1f346b980161ae2440c00b18a1218e0058bce80ff002c03f407d801601f201ec00b007902060058080807f002c01f485b80162ca2020c00b00811fb60058bd885bb002c16e47df80162c1a38ec00b1801184e0058bd68bff002c3ef449380162b6a11ac00b0fd907fe0058ad680d7002c03540538136025c5c3402b85f2014a014c02b003a00a4195861311b500a6014838703fe002c44082c904862c1a0ffc00b005200ac1c3807f1a4a1d2414c82c911aa07fc5ad8c6e8053002c03e803f007a01fc0148b210bfd04861c383f9092500a61c384070656236c015894d005100ae005838700fa01fc3a6823502422264195831d11b61c74362874b0ee217fc458874f0b06102c113824f0bd616940c681b30e562394451864f09d6153c01585fd17511c760058235063a0ca4090838700fa01fc440871d0ee22b6c35e87490e9e06dc1ef82cf0fcb04ec205471d8016220458345ff8e921d3c1ef4121846a1d341c3829308061d3c005807d008200ec44081210bfe2b6c35e86c30e3a1c7c3b481470196111423845ff801622043f24235801622041c3807d007e00f403f8235052a0a4c2ff87e5960e1dc22ffc6bd036e0b2211ac3870e9e08d4203449382760b2a11ac74905de0f7a076c42b08522a82015c00b008200ec21184e708de11c40158675113d00ae00588a301da22b42ab88e70aba2394274856311b601f4040887d10c6151c18d86610e7623b447888eb11e622d459e8ac103ca00ac21187d9088a129c257850d16f6019c24a80bb018208d42ff861d0c4208e43e187ad102222a424988dd0b2a15943b88749070e176c0be85f4892717fc274885a8057155c473856311b6151c18d855d11ca228c330873b11d607944788ac111da2cf445a88f301da22b4274887d10c600ac2868b7b017603043f282350bfe187431082390f861eb440888a90926216e2c38699090b2c3c22584850fb5) (ReplayFast.packedGroup 6 0x157c3a084671c7d22de67a89f0915b154472641658ea6059445b88ad07bd394653d8a1914062974370878115e61dea45bce490ea604640b283c319d222dc49881189c9f0c7447c4e4d8a7e392e29e889901ca115c0204e498ea60b143388da29c8f28dc3c48a7482cb02140b24e45816603aa710c7851c4138e63708a7a951f27fc3ca89f2951b004400e48b78b8e23540088cb30f0a31ea2bfc1c7154d04663ad811885ef15fc50b82f7147915fe5468a8e82331d34233811908d215fc2f741198ea638e41ca81190b0205ac1ef83dd116e11a458b4e438b8e005245bc75302d6171c00a801111aa22dc6594ae994ea29f45418ae9150d390627486fa9a371e1c4d78d1a9c7b13a46af4e3988ce38f44568e3908d21d0471fc3f90bf138e63a687530846193c33b8e390cf132c65398a7b19622a0271ec74d1c771d4c4568e1b9c3606860d08a871be71e1c53f4da38ea63682456c27904da119c39344c1930e2a221ecc06700d20e5a162c2751b462a2213ace1d115904662608165002609c416b81190c56062a0d0c7851be505960b5816507b2160208cc27104ea046400b84690316068433b851d0e820b140dd8065019919e670c83c31c61068608c827504e211a40c5843d08ce1d4c13682790e9a36843938679034217e40bd806a9c6725847198a7282331d6c08c4e399c3a368e6d18a809c3b1e1c70e4e3394f61a445404e3193da2a2453e8a831436261c0e388b315c62a9a08cc4c1023218ac71883d98eae124208cc4c108ce11a400d8423088a0e5471980671c6201a400b81190b021d5c71c83d89c332a24456ca410f2a2a0a1ecc01304da09e41cd874d1c760f644568677175606ea456cc31031a193c2e287270cf238640d188ad14e629d43c28a70915b16cc31088b3165638f43bd88ad177e1fdc71384e90f16296a71eca891be62a1a707ce0f14a138ee13c874d04da0f0c71d81bb0cee368271dc1a316de1c9c33c4e39802e04642e485809c6338c4719c16b02ca1602718c01305ae09c40c544c18eb613043a9846908ba1104042808707be0f7404285c70a7a38c458b8e329c6f28bc71ac787145138ce49886789c63005c0e8832301d60bba711ce2d0196069c0354e15899a1c9a1f2c29d07c926be53b8a2914de2a044f38a150d32132e1af89ae8983388c26084cb1c2938be30186469c4f292c2748a589c471d4c71185c71c4d38b66eb8e2b863a0b22714ca2109d2287a713c7570dfe117423384d49c4b11a422e853c9c47199c3ad8085072a005c00d844500ce04642e385809b43245c6d04e2194f2260c5384e1f93a226644f68a75140a00ac50d4c318bf630c270eca830f1228ea70dca8115121e2c5424e1994a2292c3c58a4c9c2f119c70ac4690bdd384e0338069073138463338ca29c1f15242e28a5e9c1b0bd4705c54f0e7538261d383a9152d381e0e286e50c8d38162e885cd11ab004c46a4ceb8c0633aa701c3c3081926fe4498843137d245e48b8a3d0f122a1a700cb7b0a1213ac5294dff810602143814dfd963e1cea6fdc54d141937e615587f690c306b416843b980ea21841dc4c2b821630aa6fbc5531b2d2cb60618a1d165a28fa6fac2350ee137ce3c88a829be309b439348d58022005446a4def878a0b5c18e83c311320bba6f6ca410f2e2a0a6f5c7290e46091c14b4de9901a1f1a6f3c13d02f9239e00a80110026239a6f2c6f71949378e3de80449bc3050c0674ce3863e338a309c613019e01940db4ddf84860a626eec4e91771376e13582989a531ba46944dd98b0e15e26ebc385070601aa6eac31f12a1374e18c83091411374618c8a3882c317e40b085ee9b9f170c59b88fe9b9b0cac5de4dcb8b4e1c726e4c1a30591371e47b85fb163922a650688a913bd3716023846e9b870de41bb806a9b8311ec5544dbf87760baa49cc6530cb6278a029c05312712506029894092a3014c4a8496f80a625ba4aac05312a9002e029800a87cf014c1f346b980a61ae2431c05310c5004e02980128023014c008401580a600523f6c0530fd90b7602982dc8fbf014c3ef471d80a61c722ffc0530bfd124e0298492846b014c11a4add80a62b720ffc05303fd011e02980468947014c251406b80a601aa6dec5fb0ca618726ddc7490e9a29aa5e7c5fd179d36e612481b898f7014c00a8c7a9a0b014c0d88d050c6612bc4a84db797622b0c170495d80a625726dac2491b6705141cb4db1849a092c1684c7d80a6005463e4daf80a6002c35e8bdc9b5b1e443c98a3a9b5714fc6d4c0af01d1369e2ae851c9b4b014c2d185a700d5368e3c78a3e9b43246c5424d9f943a1e345154d9d8cee1d1a6cdc053088231c43178633123a12c4125806a9b230cbc6c84cf1803203aa0b1c16319e1366609d817c9b2f115429e4d9589fe18826c9c30913dd363e1518bd09a0f15e42b981511a0d363633a872a9b130a1c3934d878bfa2a4a6c2c293081d35f61518a929aa70a8c6a94d7380a61c94391829309ca1f7c11a8770812f025c100c0530402011a6b8c1790be535ae37e86f51a3135a63c389fe9aaf014c2f3817b0e3a1c9a6a5c1d30fd502ae05581109a8f156429e4d458f1227ca699c3ab1a4f219c692c90b0ef5346e02985630f121e1c4f989ff0ce234d45ef832f051a011c60c81129a3327fc3c38a049a1f22d459e861d0ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x2d8c53c4079813e16743a9857d026a3a8403c8e250cee19c423484230c9e1d6c3ab82c5162e2eac10e40798ea6386c3a9809f095a04d475084450afa38943ad87570036006423484670b060264211864f0cea368c2fb859f02f23a4c06780eb07d6393c03c84c087d70fac72182f505da30721f5cc311b5a29344f48a7114b628040cc83ea9b5b38ec6d64369947a0da450049939326318a750c75b086a3a82756c1c71c5d3aae2f5840a9b5b293c6d68a5c9d531e2451c4e739ce628b2753c6f70f0539be30186489ccb010401e85429cc70a4c6e1824e8afb15f404f4e4993da29f45208a1b145e15fc265cac305fd107e37c8d88826b166404f40cd9cc62a1a04fc0cd0032107c3a6809f026a119c2fa409f8ea61d6c72480cd0eae027c21984230c9e171421a84690cee0b147538b17043b132c10e8cff1cc91ece5258a590f662852732c7871c8329ec52789eb14ba29cc7208a028c4b18944bf89fc8c4b25fc31289e49cbb0a342054e498ce2027e04f8e169c630c7c165409f8e9a1d6c2d980cd00320264211864f1d0a1d4c3ab8da10b8e17142e58015051a10d42348467086619d43938ca512e60bcc260809f18cd37b66b58a8714fe1e3c51e4d6b9cba37b268dc9f503322772066c75b0199131626284d30e4d33f614d8a150b86275a5d6ca8313da286c14d8d5e935f39bc4f545f1946e1a6451c452d95822c0a066c74d019908764d789fe819b14b4338852d1c62157c6648ea11cca1d4c04c84230c9e119c33b843d1d523a8c7248ce90be2385c2fc85b30b8e05ec697806b019a0a1400b81d90996346c67f821d04f61b546b58cfd14e627ac50c8e750bf6066417c877b175a242a67ec78719fa29bc4f38a59142a17ec0cc82f907562adc5d68842899729d45178a89150627b450284cb14353aa6718852d0abe2eac7514e319d5214b475086770ce211a423387d90ea6108c3278eab1c9217c470b8b171c621d5c2d98d1b8dfe346c73a8e509d5714b43388ea29d5314b43388753058a3a9e2348baa9c631d5c7184ea58db6192a751c75305893a86335852c9d3f33f44f844cb8d46132a74ecb3d16f50bfe0e382fe8a5b1d342964e9b81be0532633ca2b14f227a45268a1714b60a8c581860309d2319a74cc88111320bc2724c5c51c4902ce059803c8a5b39242964c6398c628ba632cc6514a100fe2f3840a801f00f401f800e9d2f28141878a409d2b0c7c16445f18b9617c2749ce9314b6152c5264e938a9e15345214e918de21e0a3f2c1410fc937a66f4819c9d1f28ec1ce8a149d1b0a8c50b4e8b815e00f2296c74d0a593a2619482cc9a5f004465980131a5e23526b5cd6b14053a1e50a89ff05fa0aea552ca5d149e2a945014e858b92386a296c52d0ea6386a741c1ad05913a063c38a1489231334248452d8eae14b273fca1d074a281a73ec1791a1939ee1af834a9cf31504057885a9ce70e7450c4cff977e33fa0eac2ed05d600f40ea88989c430eac505452d8e9a1d4c3278e7308d2119c33a8e20813f13042fc816f013d13066188a75145e2a1c52f8a890982263c4f68a1b054622cc0e3830719f62b8c54f852d0c91388661885c51cca16cc2118e790bf205bc04f8953132227245158a7114f227a45428a5b1c421a6437088b3171a2cac5718ad1089611343bd8c9f0d1230cc19f87a109ea33ea04fcc310f0a28b45398957132a273453d89eb14ba1b8418d854d0e7623b447888eb11e622d45608b2b03ca14d45ce8621012a1dec225844d03be0ebc61e809f020d39e65438a5f098227b455c88f1063639de2a6873a920f241c3bd4e75945a0eac50c4e739cca385a03cce730f0a388451589e914b6285c45982a307560c1403c4e73945a2a1450c8a5d05460eac60987bb156d39c65088a13182225fa737c199140539b637c8e6b851a1c9a734c017036d02663ad80989ccf1b6c3708a769ccb12b42cc844484e309c4136824e9cc7294452f854f1b59398652e8a030f02286272fc9ed192a281272ec78d0f1628ea72dc59f00d5396652784e914b9390e5268a2b14f2296c50084e916f6180c14e8cca9c771e1452f8a0513da29441898dac8cf3021433c4c97863e0b3208cc0df1441026604c862b0232325c33387530b3a386a6f8c3f90bed36b63d38b7a99630a8c6af4849949a296c50b884914011e5e3cb8a8514fe1e5451e47979b5a28fc3cb8a8081331d5c08c859901312ea613c8df08cf3021c1ef40998232167404c43eb89d22ea204cc1190fb2119c2118753013205ac72185b30736193c72c86710cee19e46188e3b15020fac6584e3b986238cc13a8787078617145148a6f1c4e28541518cfa813304641ca845d08ce1f6423487531c76026433886ff1cb5026629e87531c36006c00c86751cb61c1404283dd07be17dc1fc80989cb7135400a815f0bed38ee234842308ce1d4c3278c311c7619c433b8e5b15122a0465888b30f1e2b8c51f83c31ca9396e13a85f707f21d0208cc7570231387e70f8a829cb309b413c87271c3537ce5438df3150904663a681189caf335c0354e5594f6286458189ea9c7b28bc53e8a51150627b45028a5f14360a7471e4e498ea6394a08cc1190cd63922729c6671c3539263a98e1b0cce046267acdd7059d04663ad8118876b1b841da41658dc21dea08cc74d02321d4c72481651c36) (ReplayFast.packedGroup 6 0x235426e831b0256153439d88ed116a3b24234412b94be26644ad89d10aca29447078c650e7617ec47688f111d623cc45a88fd10ce2b040f289a31d8e36f4155847908521d9c1b1812a89bb0a34347898f0dea1c9a066c74d1d76137404c875b145e2a2472985650cea0332242c06b035a38b2066ca5114ea17ec543899912b6274432789ed09ce17bc2a785570636297c632873b11da23c447588f3116a2cf44338ac103ca3b1c4d182a908f203346ac8429018214d43e144798bf6219c15482ab116a3b1c2c887c3102211e43cf89830909137604c8a510eb628bc5448e5314ea17ec543864f09ba28141af829d1b2a19d44f64535989237e43cf44dd8cea123c2be82930b36375c2c1809914a21d6c5178e5314ea17ec543864f13da139c2a784dd02f217a4023831b0e7623b447888b5167a2b04764846f088e25ec322831d03aa1b5452f87271ab202dc6d844dd94a217dc59c840f0aae286c7068c651aa5123e3a68da088f310a4280886705560aa43cf40998e9a0262235c16b18a50b6614d85fb03320be45818c4d11810266729853514e23684542809905b2172c2e387cd0b8a16cc1a8864f0cea139c4f4846b14f21a6423c8a2b091e13745c48a0089bb375c21e8468891f1b8434c8a5b0bf627244c88953149a3a4c274848f1172233c480890d089a1a243b3877b041e333a245c29d0fed11e6370828d0bf6193c1bb8dc306ea13742be8a01112222cc5718ad1132e1a1c34481bd08f2083413d871100f212ca235c67513d2139c2e585c70f9a0a341a8848b0dea370c6eb8727145628043478b8885b3026429a8da11ca60b64538446395a21a1a16cc351150a17ec4e489530c9e19d475d89e9149a118c53c86990dc20b645158ef114b6319c235817907fe0fd4749848f119e2404569876708f2160c2c08e4505d9123e27485fb10ba07a446187f912fe2c3c5c38997055610a461e446b9d76293433a89e906a211ac417858307062804188829d1a6d0b661a883751402066444888bd01860c4416c44639d7629342458dc31bae3b4c5158a010e221bcc37a829d091e1f3452d817909d211ac3fb8583110a342204ccda11ca614d4538809908c6172c2e387cd051a1664542864f0cea139c2ae89e90bf2135453c86990eb628ac75c8dad063a0f0c20344d5851a1bd46ab44639d76026629a8a851b42394c538864f0eae29e434c80990b8a171c2e587cd0cea0a344f4875b1456319c1e1840705ea0c7477940999ca614d45388a850eae29e434c867513d21d6c5158eb90a6a36842738e53150a1d5c538875b1456193c33a8ef118ce0264235817b02f217bc23184d5063a3ba420344d58e320a3414987cd00d6121c26a4ee989ce394c29a8da1150a1d5c538875b1456193c33a8ef118ce02642f7846308d605e40bd83fb07861f3477a806b1dd2121c77c4ef5863a01a41658e2d019e0e5605781a70059026652d867513d229c453c86990b0615f41498ef50bd205e40238e931d720a4c2738a4d0c9e0c7420383c30f9a02642378079072a3be638884d481330a4c22384d101321c9c4608db1167a3bde05b8b769deb103c59c82f51de728041af8d829de328ac4f484e7150a29e434c85570bee05e475c85571b5a075429e4b9990860b7a29ac74d17321e147298a730bf616644e6899512ae193c33a8ebb09ce15744f585b30b8a17e452e831b0a9a1cec47688eb116a14d476484471ddd36560cc83130572313441d883511da2ae43fb8d950e752be657c8bb29ddf17946e24eed95a222ca775c6c507121dc25ccc74d17313ba6272807909661c9c5d484870e092e663c2875714f619d43c2875b145a394c53985fb149e27344ab864f13d62e642a3855714ba0c6c274873b11da23c447588671582079415482ab038a2d8c5c38c809dcf370c1de840a989b22d431f8c4d10cd3b9600b80ce9733139c33a89eb0c9e011c18d854f0e7623b447888b515823b245cc8b62801f0c8c4d58919001d0ad615a850c9dc30a447704ee3852a0ca46eb8406891713942454ee186520e0c203437d86fa3a0a76fc13d0be93b760a182d09d7328041af8b88891f139c2e285571d72123c2fb86f502f21f3276dc6eb089a191226ec3bd077e1f32247c6f309ba11542474c7d802231f276cc4e309653b5e0c881ee9dab091414b46b58dea0a341de8d570815122e35a80790915075618e845508a637bc48c81d4838b071437680949da7139c7678ed18d6e335a767c06b02f620ba766c68f0c3d122e35a848b0b3612ca765c039006e1922234c55d08d13b263278423173601e2763c42b0d4e1872762c4b904493b0e1bd87709d83139c75fc5570bdd3af6438842c9d7716644984eb989ce155c2e28cd70afa17ba75bc199179d3ad628382c09ca71d347294eb3932e29da758cdef05d93abe6ea83d91d291e763ce88669cbb181432241558a8a118c29f414b82aa052a72dc175020d393e50c8e751569390e1af829d0689095e0e282568297052c0824e3b8b821dea6d6ca2b13d229e450b82a31606071c1d588c910960c1416f46cd87361b326d1cac1154d31ee37b87269763111c5d84c1d94f62ec4540482f8afa11ae2fa846b0be51f360088c7a8afb166c72d44c1877a3972234c5990a350fae3e7882f0505087637088b8826b063c14f81c10f99027e3c28a028133)) (q (ReplayFast.packedGroup 6 0x5469841c58caa07126f1c0691cc52cce3018e068c0f0a6c59941358c0e04d26a4c6c519ad346614e8e7a96530c4c5944993866a264a68bc4971d890bde15682f69a030c743d44c618ee6387261cc5cf1c09089624b822480a70934029405b961e27244c889530326066c3e287c30f3e112c32486450a66037402d4be98dca07347174b5b9c9219644f64b3594be28bc5208c6514360a8c68a8b34812f1d3404b4ab1857625562458834915f0d4c39fc48b106a207a04bc0791622025a17fcac3160509ee50c82ff13d5025e03c809715e209ea35cc1b11d2915f60d5895484f7025c03c8b25012e09ec2b28cff0afa28b44ab89cd149e29745018a190a960bec06f8753151239d40a68ab110860d6c1ae8b3d1a122a9424e85948afb1cfc2be8a590ea61e1c52f457d8e7e1d4c4578e371a3201e45f48cff06be2d6c1af8a1b0afa108c2a580c305f618bc63086b90b0605ec2b185f297d329445eac787149522be3a9873f1c6e1d4c39f8079115222bc6b48cff06be2d6e3c38c39142922be5ad8e3c91532f54528473f99fe1d4c3ab873f1486288450689f714be0eac1af80c305f60aec41a8a9f17d222a239fc75319fe1cfc68089a9143e25c471489f1140e289c46f854b01860bec06f87e91086224c0818cb904c21f5445787cf038e378a680c0790ea61cfc5ea84e919fe34044f789fd0756237c06f884305c22fbe17a8bee9a0313a41af8d011426180c399883f192a2fa44eb4d0186be30e61d58ab181860bec5584bd599fe24ec4d8897913ea282c7108a491e0a0d7c3c082fb1086211431f884f11be24346778ae71c8613cc3bd817f042216fc2e08a988e7f33fc5178a51140a286c1af856309ce0bec6a48d368afb29445028d17143509ee2be827b00f2025c3a98a730bf628b4680856315021d1c32882f5064a0cac1978df914063c644f588351871025e03c8753058a158c04b874684f709ec2bec5590af909ee39f827b14de1d4c787427b8e7e09ec5ea4d1785460d7c17d888c84f7389c03c8b250bf6389c39f80790ac61d1c17a832b065e33fc3a98d171a321ccc13d883f1c8323fc4f34bd59c6a2f52713c73f1d452cd615183011669345e713878718c91cfe680807916221cfc03c85630ea6025a2bec0790e79025e27385f70bde04fc2be817d010a020c04b872b0e521adc3824d0b8756037c1828d169797186c15f46438c8614ca39fc0790e7d2e9e1518d1505fd219615188671086219209bc0b1026e033a45bc655179d1bfe3988abf05951b2e32a82d8895312c4254872a80f31d3403c41d99996142203ccf030cd63c0c03c87531e0619dc0ec44798f0e29ba13dce370f0e29d44f68e0f143507667208f031a163c1c2b18ba70d960b146a384610bee05e4074801703b211e4767845508a634bc142844719fe193c3a0875705ea0fe46188e330dfe2f2c13d8ea1041a3c5432288c1116a18fc4668ae115aa26bc45b89fd11fe2792685ce410d963c1c32787571a153c665168957132a27345408a73149e27ac5448a5d135e3c4414e85fb09d2309439987f71182242c41f88b3038a3b6c63586a5185a1f0c3bd85c10f9d3c5e47d876699830a7478785fb0f0e1a8c4f68c6519822242720cf07058a17747814d0b99fe38f47338d0b1c822a02788ca810db62a22750ca4b13ce29bc50a89ff03322b960618ae49c1f1a8c5cf43df84f20f7a365c6cb1c1e3a847884f159cce1b5c53e4f119e223c0a365cf031c1e01e678387570d9601e4788c5990abe146a546c0131519383e781866b1c1d342e3c38a2914ee180c6854e0f8ea6383a786ce8b11f1383e7078f071e0635041624e0f9e1a293c7078a5c8997132c5594e0f89d23c1c5408a2d1e0619dc2b189eb0eae29ec5b78e0e9e1b1d4c78186771e0e38dc3ab8c311e063c447898f0d1c313c4e2b18baa9e232e047814f0f8f0e29d2786c7871e19383e6588a189a17279c50a8e0f1a15319e0088c669e1b279c50a8e0f1476210c17f4b01831a2c02785c805100530be5278a310f1229425e5cc3114ea284451289e3185e0eac5e54f09943e29245058a4713ba27d434c8b9e9e0f19c47814929870624a2710ce21143d30be6178a749e0b29243708a509e071d4c04c42498486092420547a78a921e9c6ac4f018f2628c277fca290f2228b277eca770f2229ea77dc2a313653be606f830505c53bd614e8cea9de721441a34c5798ae296a778c1b30c693ba65188b9313e53b4e51d8a1505fe279a75cc1b1192d0f5e13883d69ca706b474a4e4589a2133421080809317180c4c54d318022004c69888a29c1f389c6a98a149c1b0f241e58cb29bf328b45278a5d143213a415187f69b63293c52e8d09140536b637c83c90f05365645489df060e28325cfc2a306be2e7a6abc2ff142d354e1518866921323ac54f88f1158223b418381c7054624226a5c31311fd333e527854914b9319e0098015114523be34e88ee85b7192416d87f698a7021404386f707ae1e0a5f2c17b0be902663a68098971317ec57080ed0c392b1e1a8877091570c544f840998132386a2cac05711561652417c2fd158d137609d813d059511e62cd84e10bdd11a65f28a4a825729643c38a5c81331d3433a8098819b0f0c6a5409981322a240668e53150e27b43ad8a2f1b4229d42fd864f0b8a171c2e584e714be) (q (ReplayFast.packedGroup 6 0x25be165896f01963c76125806a9e3713ec04b4f198b0e34da78ac2150d153c3e123824d08153c260d986309e0f1e446594a8d802a2a325ccc8df17313a863498b1b1d4225fa782c79314713bbe34f86a10f8d22c600a8011002622c2767ca3314722adc2fe8d149cf72014299403d802200f236fc6df1cf53b1653d8a810cae38ba11fc23f04453aa64548a9a9cf7073404a4d4d807200d46a6897c99a3198c53f8e7b14dd198e3318cd113d13a8e0ff81af00d50d561aa87c48733101c2068dc31bae093409e83989d4310a432f8149179d3a6650e848b13e53a162fe848a963f194c103820b037a0bd43238b1f117d3a0642187d4997b268465e899c9cf719844f34e7594e631fc4f54e63909a29ca6c9c3151b2539760d586349c9f2a044ff835f1451392602384708fcf18143f341a9835218c2714ca7914e21a645424e278ac235d633b873c9a8719ac5894841943a28a43ca8a2c8c27184c47c45c99442287c7148d75140d123e2f1873c867b29446848a5e807b0054009803c814f27ec14d8a10812f1d4c05385c50eb6025a053c7350eb6029c04b833d091e171c195874d1082350c2e48e269773158c6ce8bb89c8f180c3444e3589d235d20dcc24b0371389e5178a290f0e28b2710c2851dcd2eb653e8bad1409270e14d89c29c0f2bcc50d4d69940a35a450149c1929626244e08aa89af7251c4c289bd155100f6020803d0a89359617d8b9284f728b413d8a3e9aa31cac391826f052d351634c89fc985f039c44c4be7864e2f9a5d7ca1114261a4450a4b7791121fe428482a7054a354259ac2a70f49250635f8bdc915f01940d981fe9153112c72e48138b222dda2e4c0970b96171c45485c90b66204c3a6894102562bcc1d582a308d213a44578a731e2217ec69348af89d20a8c3c38a6f0bf622ba579ce81143125063a6846914be319453a8a1b0bf62bca457c867112635d2234c46914a122a61958b171bde0bac2f28d7b1d31204e04b85c71081123e04b85c9140a0cf42e38e0713fe1e1c409433d891e287404b85c90e9a0cf451748418ce22102247c8a9091e1d3404b85c9058a025c2e386651083158c273874712822c1a247c8a90e9a025c2e48d65012e172442085fb091d210604b85c9058a22bc04b85c90b6621043388bae90832cd46178a3f14320a8c4204c2f89d21e245048af38a961ec2457c74d012e172461748a9812e17245028d4510271d3450147e18f1e27fa3d9c66f1a09123e7238a7288f30cb43f041e183ae02660d88bd680b7159402d80a7149a28ac2e585c70b921f3404c847903c217ec3018a7114f232ec742828d0d621bd439241e18b92026414e8a5b18ae233c480874d0b922a1c2e585c70f9a16cc5428e8506be13a4612829d0fee20d448588c104a226444e48953051a139c5ef872b0daa1bd4347877b14f21d9c34483ab0b1e164410782130f9630b4409844d1db6030c32682bf03c2073a23cc0a700b6172424740a780b6029c23c86030eae289a23cc5c90b8e16cc454874d0e5e17ec45785631c0e367423c866b162e1d1c17a87b31cea3c444f5877b15e6393a3d9c35f0f0e1eca23cc47914e536761978d9c915f180c45748a98e9a22a2660c78f147122a62e48603115e1d5c45448af8eae29f2454cea914f5029e02d85c90b8e029c51788a90e9a28b47038e34915328bc3a68a1d067b1e2451640a78e9a0a7402d85c90b8e172c2d982ad115e22a40538a5d151213a4433890b0ac6381c788877b162e39d2053c2ad0b96171c2e485b3115e22a42b28e27053a38f427487dd15821ccc41587f7106a22cc401880506be158c710864f0cd619dc19e8ecb1982271454189e714de3b6c0cc89a31d8e188415f8c6b0f8630b42828b6d014e0d1a710ce210e8d38f652f878714b13886156832f064a1ecc3c38e209c4f22bc703c6711c0d38866328b1d1cbd381e2b184e71b222ee60238b069153290c5288a4f17721e1c52588a914a21e1c525860d1c0d22a65238c790eae22a2703c28d0ce2158c5ef87471b221bd41928f08915f30bc4578d6594be28cc3c48a5c9a6b199469c48af858a13a414e8d35115e28fa69ac4e9053a0d7c3fb88350ac6030c15d82f51a692f6640f8a409773004400a801311c91f9e279844b1771016e04b8e2100b501e63ea86410a65016e3a6809700b628ac14e8a5b149a13a454287f70ff2221441a88cf00f21d5c53f8a2b150a27244a98a790dae1f9a03cc097149a28ac14e8a5b09d21fdc41a888506be016c53880791aca1ac40618ca717b20afa6b2c097149a28ac14e8a5b09d21fe446787f7106a221402d89c912a629e43a98a870dc21f9e1af829d0186342464a82bf0ec2163c2c88689045a084c6b2405b9c0e025c51580790e9a016a07fc8d10fb9016e14e8a8506be016c3a98df280b7293452d84e910ce224c3ee8ac10fee1f9c41a888509ce3a4c0618c95194e342415d82bf13d210ac2c1859105ea063430c805b052a17d406c820b02de010c07f4e07812e381c710c6030eae29e270ec43f00d5381e04b8a2b14b6293414e84e90fee20d451e8a4d1c0b0a74575c353103d138e2718aea9bb303142854daf8cce36ba2bfc6590afd2e0e2758dd886ff1c1c78a426986fe09a2101cb830405242632d89089bf3179c77743eb81220faa697c0151a5d210627488409a63) (ReplayFast.packedGroup 6 0x287451c867509ce0a8c5e48895146615342788899146e06c43198423088228c47a3860303b122663a98a35146613c42a682a3147217f45b4489589ce1d542ab85cf18a6220629f85f702ba004a198cdd3141235ac48d874d0e9e139c3a5887d146a28744c98a39146e0a8c2fe833111022254518854f09d62da244ac5a5188e032c0b04881946613c476743318aae0cc4767487d8d7a014242dc73b11d62a7c47682a30ea628d430188df1212071c2758a3305c61f3451847e18cb6276a3e6c0d516bd1c2627588de8a870b1c3b8452996062b0c17e433189e213ac519855314610c8601a80370faa25b216cc1990b4a32dc28d80b70846339210ec5b7043909fe1ea8012825b2c74774411f8fc227ca089cb5b15050106257851a80570c8450d40298cc23ada00ac2bd057204b411d827e802700ac3e6801111c600ec3c688d4802300a4009801500220cc43a588dc8053005400880130a52227401587cd008231f432d82d906622374014811306261cec4788ac10076235444c888111622c0c08f88e08a5300ac3e6804118fa196c16c8011002a004c19888dd0052044c189873b11d62a7c59588f1158223b401d88d51132220417e88e10e9622c43018b63184a2c9c01d88d50dc21dec29485b3007a239a198c03b0e12235217ec307038e2f02104c72f053e0a843d28c3d0ede1bb4323411f87760bca031c8eb153e071c18388f11582196c323872f159500ee03188e30662248c01d87531376226400888810026005401587cd008231f403188e305fa047c5af88e709e20822198c88111320f1c17942fd85ea0c1c69788e0823f004c00a801111ca1d246598753137613ac03188e31132047c0898aad124600ec104c04118fa00ac3e6865b05b21cec47688df15fd047e0098015002223943a989bb0b0e13ac0208c7d00561f3403cc65b10b1018e01587cd00260054008811e8083004c00a801100c62374020874911a9018e00e88e300561e4c3e64041803a238c015878d0f9900ee00a801300220a8c198401f83623a2200ec01d11ce00ac3e68013002a0044020803b1132155c2a18c39129a139c33a8474803b216c46a820910fa044c01587cd1132220400f892305fa0b640098011002a007432b873b11da018c3a989bb09e2219c01587cd05fa0b6432b873b11d6079454f84f101be01e243ec0130022005400e802b0f9a00a478342098cea0a544408013002a0044020803b0412081c19484e708e21cac31681b890b71dcc01587cd002a004c008870911ba1d2c3828ba512991c2601587850f9900ae00a801300222a3400e802b11aa1e3c4718d67002600540088a8d003a00ac46a878f11c631f438485dd11c11c260098011002a2a3400e8659005623543c388dd0f1e238c3a588b10052044c42d88e71606071c17c8942805734e40098011002a22644408f6702263d9473289230cee19ac63e802b112900c640b88c103ce1c2404a402b802a004c00888a3151a007443e80311a6200aa7b2c8e3002600540088a8d1eca00727b3c01300220054546801d1e26238c7b2c795112933be14e84f1021e036405c8cef0f9220f26e3c29d1b8d216e2ac885a9ccb0c94697c3c705e1216e00a80110026216a5cfc66516252bfe3a888b0951b004c00a8011008200ec239c56308e50b6616c8a8d0022004c00a8547091e010401d847285b31c1c697848f05b2005400980111a86389c4518c7d15fe32cc6988e65091e151c00a8013002221f40188bab064a044c491802b973e00aa732c79511c52bfe3a4854705b2123c3a680150026004439e889900822bfc2ed85a51c2e146a697c48f0a8e1d0216cc013002a004447282d90a96239a688c505057911ce3388d1085b3123c00a85470022004c3a0873d1cca11cc61c85cf0ce219ac33b801d114634bc63e878f11c62eac192874b0226248c16c88b092d713844b5448f891e1f32633c4e708dd123e2a38013002a00442a6885b11cd11ce2a38013002a0044020803b0c9e11cc3e686571ec911ce327854700260054008804100763d9c00e865118ce11cc23a844111ca152c473848f1cc93d9e2a38013002a0044020864f007634427b2cd1115193d8e1958746995315746544f6189e618244334adf82d22b7c0754f5f94061e444ff4f5d828a16c27adc4a7095a17d27acc4930196311a7abc0c10a153d563988f53862a0aea60ccb07010a30647a8c5ef0bee3d3e09f817c9e9b134423a4f2388fa1b8c3434e7f8cc21cec5648bce86fb0ca41be4c6593721d4c4e84c6384220d121aac35706a9184e47c80af0c252f86632875314852b5e5048ad71431290e5f08f231485264e63189931cfd30466088a188233306c08c82e4931f263c5444f4b94c229a434c8a62924b24945294f4989ca35425f0cf2317c13d1e51f858714611fbe3f781069e8b173c2f74f4383a61ed27a0ce8300d53cfe18a873a9e7b025c5354f3b8e9e28ba79cca1b038e1f5279bc1b300d53cd60c682c096a719ac53a819916a53cce209844e86cf1e7c1b387c29e63182c4334f2f82b61dba580cb010a192f7603583e717b93cb62e7853c9e57175c29e4f2994fe2a9c53c4f2788a211ba792c79114953c8e27584e914a521866eb886100d504ae0958a5e9e430f2420648ad987222b24e7c3150542273a263c4c709a617da78fc4eb14d5)))) (q (q (ReplayFast.packedGroup 6 0x1f2068c0e500f902c6058807c813b027403e40198032046a00bc01701a10f4600b811a81d3005c07440eb802e03aa0f0c5cf03c20f4417680e7194a1e0a1e8c3d505ad07860438b5703c20f421eccf4714690f460428b5705da2ab42a283d1098600b475c8d9903620b243a9874907b23d742fa4e4591be29da6efc4db08aa11b26b7c7511c3503862dc80e119a52b7e5328a690f0e29aa4b1c0b71ad924662c38944915b28d42758a3090031e5452c457d92c6276c1828a0887df103c7bc8408848724644d5807c822f045c03e40cf8afa35bc16540af819e02bc4ff40cf853a2002057c3ef115a285453f8d01070e0b2405b874b0e922a0c12187710496033c36780af095e038e2ae851a819f0e1c36383e7036205ec451840f0786377a057c2c914ee0f6c0678a6f0d1e063400b80af12362d3c54581bd132e038c5704243870e0b242c185a50fbe292c12181ad0366069c20789e714de17a42f086610c260c6c29f87a714b122b615188018e9e28a21f7ca7f1c360fbc50a82a310010fbe70d8a7f15021e141f789ff053a20063aa8efe87df3dec17582ed14fe3df46ed8375070a10345148179115a279c18d865b07de1e0c13b880087df035453f85b30bca17842e78adf14b23a4c52583ef19a520066b2801303ae1e0c26880171002033c6b180ea915b3dec1518a1505d60a744ff8ddb081a05e40de8aad19c626ac6b287830ea21b5453b88ad031a06c45378a8b179e038c71748ad859a2f5c05788ad01d5376e7be8dd707060bac556840104d6376c6b289ab03e21e0c7ad87511bfe329472280af05993df6175840704d60b240f88dde9ef70f1c1e08a15054628a209fc4b10812101c09f824700d5361e3308d869ef309b46ef4f7781aa1f527bac29b0bf60be432a8c429ee713ac5254aa9821a2aa27b8c4f10bfa3dbe14d819918bd2d065a08d0896a719dc5418d6916a627b27b6c6730e793d9e7b389ef061a28227b5c9d51abe27f2596ca3113e62cb451a4f69949627745248d5f14153d9e18082fb13e5370623e8dc09ecb1d245284e69853a200a701ce69019d25ce17682eb1c0625ca1c4c5e907113d3e2d482349e830e7463e418583820612790ca6109d6291a78fc9e109d62772783c6f50e4d3ba661888669d9f1d2453a4e0593f213ac4fa4de1810a020c382495592aa381266fc835176502d605a807c928327dc4ef8c51146524b61e5840a90d728bc14e8a048f533c7c52841658756059225cccdf14c101d625c8215105221ac03a85bd1a2d0e563338940824312c4125871d05ba1b4a063c31913b6361460982f51d9e27b43c2878b13d6279c1c387a90592048414987df1c76124c35e871f09ba2f94063808b0bf224b41774121870e0b243d48b39080e04842498e3b1cca1f7c1ca8de09d9f0c644ed8c131b0a0bd409e89e70f221d244f5413d878e0bac09e8d650f061bdc65281d702f2061c2068e2d138e1c6c2d185f4827b0f1c556828d1b5a0d9c64284070b9e179c2f2813d0bc239b456f82dd12362f5a744c28d1e4139ee4f2869913c50e261c487de9c07005c0eb4d85862a27521c4c3891b090d9e1468e0286cb00bc1b28367058139962d2877090a70d3442985789c770e1c3b84da9915e1f7c6a8877109ca002a6b7c0c700f91b263648f089acb174c6b24d6b8d6230d214cc409081e09b414c4d658baa004a429c80710a534c673d88028deb1bcc37a80129a5f15742ab8be099cb057c0ae82f299671e2451a433985f20ce2213c7a1084e1f1219cc29b11220ce455a4c7d8546345460d4c5380a6362a61fc3230fa10f76042808707b92da633b8d388bb317640094b2785363592302c605187d00461e583c900212bfe1fa8de6959710cc2364a8d8a9a29624ddc6310c5e06cc221806a929b032c2d3851c9287153c525492389561b3a48dc24b036d215e6b6858710ad0efe1df801292130c2450d48e78612285203fc6d914fd01f603e807e81030ca460b8dd71e8101fe040807f002523966e183bf0815238e526858714cd238627385f491bb16dc53448d5986638ec54b48a3846a102244eca730cbe27aa1e6c54d0799226651082a31419216e7a28b5f0b9e169c0738d6e8fc3146c28e843d0f6f032c035478182ba36a2199c8df11d90cc62e7878280bb01743aa8a1d0e6a1d243cb8a3f0ea628d43a8833113e6374c50483330da228c42ae8633113228dc3338d9a8c67139c3f0433389ce151c2a687e11465017619889f3141229046b5891b0e9e1d344c98a35066628cc31985470a9e28c42d28c4709ce01740b0463394120cc44f98a4112361d3c4c9874d146a0ccc519874b1472287414d8dd30f02053406a85570a7e15042d984470dc21dec486890b118618cc5b147819086212c47a873b0c671d3451a874b1472194c46f8a3709d632ac51843338a9a037c3db87808663374c50487350662276c1998633148235ac48d874d0e9e28d450e89930546216c519854d01be2adc3dbc7b71af1216e273855710b622542e885f702ba14fa44ac0130b9a3d4242dc74b14721d3c50e808302fa17e43ef8769050e1cac327852882fb13740be46338e6a0cc43a4879709ce18cc2ab87e18b9e22547a285f701063d3a319c7e10ea228e43aa8a1d13b6374c5048a330a9a216a198cdd314121cd419887530e921d543a88a350f2e) (q (ReplayFast.packedGroup 6 0x29ec6db8a1897732da42b1873d0ce21d0417a864f0d9615a43a98f8d177238cc61884f10fee1fe43ee8cfb116620544678ac1004e187c65e8199135e275c4f389e506be2cfc36b8aa7023633bc1d48ea89f1b27e44f789ff09e23daa7c4ce3318623e227c3cf850eaa1b2c2b485630ea61d443a48c310e7a1d0458b864f05ea0c9c7c383d30f06173c34c86711c663e267c48a8f951e280a7c4cf8909e22ee65dc89e09f1325043fb88b30c3e22444d7879513b5250651d8dc713cd1a6652b8a5d0d3225027c3cd651efa0f5400984db1ea13e163aa8cff0e92158c3aa86cb053a280c58b8089151d3a0652e8a591b9e295a5dcca6914ca373c53145698ac61d4c5308f8513f63e1c7c487510ad21d543c186cb0b9e0a7452a8741162e13c417a832f1422278c06f8ee9038e3a024d9c1c713662aca2b4cf870ac61d0419789e3162e28447c280a70e7a193c36a87510ea629844fd87550e921b2c5398bb906be15a27c5c179002515a65368c311566230447e88cd11be1d9c2b486869f133e1c1e48d650796004c2b1874109b637c27c3ca370e9229cc3ca808914dd3e163a48a730ac62eac51b873d0ce21e545374f4d853a0d4c1868d369e970a8c7a0c30515693cc63a88ee89e430c4418289ee9cf727544f086d113b938061b087669bdf1a647008b4312fd37960618a449b1b071c7a04d558ac61e0c37c89ff13de1d5467f87510ea627e439e86771ed63814278852b13ed25867a6870487e325843af85f11c5219c41f8868f09ce158c588872b0e8e08061008c188be30fc43c985f09a8b13c42dc80dd0a612b2e2298aca98f717346fb4c6f8ba231ba608c4d10e09098e32482630c892bc603384e5095a05822ecc5d70bb12bb614a8928931f3694498492989ce363228accd71b490fc63af8af11c521e144c7896118220a346b2829315da24e41f885150ea63d2c3b084e718f617bc6d28d55125130463af8af11c522bb449c83f10a2a1e144c7876112c21a3c5bf8b991aca004c0bc8c110bee31ee697855d10b224a2608c4e712c12e662738e6c95db25842738961052a1a3c6c643f18ebe2bc47148785131e258434783f11cf60a5457683c907962e165bf801295db0a543f18ee302f213947368c7b0025149e1948295078e033441b8f7d05d605e46f243f18ebe2bc47148785131e25840ee83f1182204f618e813c87e31d7c5788e290f0a263c6f78d45038e29b40ee89390ebe0fc43a98f4b18622e1457684f110ce210c46088ed05c61924293873a970b071c5c28867173223041cd8ab30daa0cc25c2c5cf0ea62e147904def8ebe2bc471481dd12720fc43c2898f0ea63d2c61881c71bde3cc443384eb09e224a457685cf170b2d7c2a880d50a7a0b8c2238b85108d3cc60e381dd12721d7c1f88c311086230447682e3156a2acc413873b07361b54293833115d937be3af8af11c521e144c78d4585461d546a24af19bde2bc23bbc6550536066415c883b106a2b0454f8ab30eee2ad2578c9610ce23cc457885149e6324a43af80971e9613ac3b18c3112c238540308c109c2b0a6c58e89c29a8b289c34c8a249a3b1c946058704977325843af8c31177224a404b8f4b1e42161c70a85150186351405387f7110a35b428785470846364427380471a3938567c18960977325842af8d91008e1a3c5e1867109ce11cc5dc84d10e4537be5db89609a8b01844b04cf7852636925aac2a51e612bb652b869914a924a65248699148d15561e183c50025136604386f71ef90fc626c8e7b062e17c47c28c1109b239ec1888515063638a417a8e330d1e0fc47c38cf68a2b35144fd43f187860f1400983bb078e0fc458b44d99f0a304417a8e330d1e27ac18883170636280c51f8e2916de24a41e38def078a0eec1f8cf870aaa2d541f88e2d138e0fcc26c85150a2e38542594555836e022c57680eb0aaa025c3ae4f8780d238b40d3802d19d2184a494c9eb062e28fc719831114060bd44948f85182227ac18d8e290622280c18b8a3f05ea33da7c2cf85060a27aa7c2c3051cf533de6748cf70116271a7bfcdd70812101c0bd829300d53df66b287829e470a8c1838d86925b05e44964e9f8522363271bc7931439318e0b380ea976b2ed445e4bbd956a1cbc55946cb99861b2a420c32f17791b2e365855f18c638dc3a48a2d1d3e210271bcbb70d95318e0448a2f1c6e28b43658f230abe289458b8bab13e233fc3a082f5065e0b644ec46cb8d96281c2ee8f7f1ef91b2e7bf8a2f143e28946318a1d011238dc516874b144e3c4c4f886cb1ace27627c1c32b00bd3e06442850a9eff1d245168f7f0ac63a7e5d58b171b3a2e5c74f4f7f8e9202244204f7d9e4628ba7bdc72f0c820b8a67cc193189a33e27bcc67517913c8e6318a1c9c4b1e2c51447818f1628ba295c55b162214ac2e78d471c4a118428f87810bed3ae61e383cb0aa217dc6f88dab1c430fd4165446b8646101a00ec29509ce19d45d2872b0d661af436284930bfe2f940bd84d308d6102c13c801c9b3f0a8405e82bc989b1cb43988c4c98c70f846cf878f011228a25f5c5531b352c7e15187a50f421dbc7048c628fdf173429e46df888e2faa328c5a31b4a178471045458fde142a294c5fb163d00c63288030843b180c10e44c38cb614a208dc6031e4503962d289308193194436f407d8192) (ReplayFast.packedGroup 6 0x108c0c685091766151c17a87468a071e241af829d0f0e17ec4338a43115a25145228a650a063c7c2ac8d908a0718fc45a81990caa140c15f4945948618fc1af82ad09d6292c2ac8d911a3627741888bb28c230bd45f845f18be2272430889ad0feb1e2448c46118c2226c42f889c90c7e25143fa8ae7134e26740cc8d431379269e2b08d90928b17c44e48941938a1e1c48cc27b13a11fd667482fb134917c631f835f053a17c405b8f528be30d7c47e891913720134024806f00e2012c03687f51af618444d8829d0bf6219c27889b51a42160c3b385f10f0a1d444e849198aca24623fac611136218fc1af829d062a1ce615d80b70fa9184647e835f053a25043b3894513921e143c88c6509d6219c30889bd0fea26f433389c48c2318fc6a787390c211fd64a289c911fa25041af87670d1e18fc318862f031a108c5d987390fe9251678d89b909d6250414e827b13a21e243c389ad138a219c2fd89bd0cca31e458889a5128a26d24a0c4fb0b0e26e44a08097139125062c389198f0a31923facb3d0a121e142758c648fab11042ae851e893b127c24e8766826b084c09a47ad80d201942d847a98866026c28f4795960a1f5232fc65b13d9180601589ed06262a1a25bc44f096e12ec2b944798c020aa43fb44738f5a1f1c3fa87a5082a341a233ca4b14ca285448c8a58888b298c2c38a48883b138421f8476865b19ac588430b9eea2302015c30b140a34e4338802b0e9604aa185cd390ce20c2c69c86710056158c3a58b1714362a0c6618a7513da2a247078a89055a330c70f430b80561d2c70c412d8ac616943b88cb70a36050423381608227044c69c866b0d960c2c17a812c8617299453789ff1ee62502096c78f115a28dc4ed89f30bf6066414e812c8227139c3388563008e11cc23b841d15e234d42228c45183100ae5418a7d0056240442e8113140a2da44f68cc30b8629d2089c11302573c4c16241138e9e11e45c08563022500ae095802b061504ae661802b151229f453a8a83025629442af8a050f2a29046748a1b05f61d0419789ed1b9e387a015ca7d1506330c53a8691025629441968a050abe1cf432785a50e821d3c17a802b0d9632dc28d80b7084625fc45e883f05760af41a9819914820cbc4f6432d825629442af8b6f17561d3c5418741065a2d6a089cbab02250c2e0958a510abe2a245d585b4850b037406c8a98825713ec0958b75151229ac3d48d390cd629d45478a83050a197c5028a7d0d2229044e8895b133219dc4f688910616066445988bd15a220fc06189a71b3e11fc23d83648cbf1d3c33b8b8116b500ae36582a3005621aa142ca7d1506197c6618a750d220a1232fc64f198619dc53e8a750bfa2a0c34889ed0bba286c7b7856317562812095ca7d15061a4c5dc8767198613ec2d780970f5229f4541869314ea04ac142c5fd1ace158c4f68f630e8e197c50283251ede286a095c4fb0b5e025c3d4867702560c941958bac825716bc1a884fb012e1ea433b85630ebe011c61c812b080e2eac5028bad06be0eec365412b8ac619dc4f68a8314fa16bc5dc84fb0f52193c53a8a6b0ebe27444cc8a8f07f60a140958d41140a2eb45a9819906220bac45a81bd006104ae3af812b0a9637bc211846f088e33b446088b5167a2b0a142c17b02f2138426d806b050a004a61cc40f08120a64136806900ca16c42f985f9187205ac26d85da977313ec2c38f3c96eb1d4c3a68a889603323c74e889295cb22d459e8b010c41056606e8158958735b405d80c11d412a3e7338a8f04f62a0a547ce670dae09ec53e49cb95021b5c53d437f86fe2a0a49ac35f1385220636c89a69003196c46f8b748fdb0e1c1f782c88b6b1e5c2d7c75f0ad1150e2da85b90edd0e3e1c787ed071a16ba1c7c54307ce032c1c789348a87220440085430c69220629088018886002c3b845af8fda06cc16787ed036616bc1f385190c691bf65618ab48d33026c4e58e788ad309ec162452b8b32025a13dc56318ba09ea253c06b1b4a17bc253851a89970d7c240446190ba1fe467e829b142509ee23085690ac609ec5d587550ea23674365874101122c5c17a8cff0e922ee44fb8e8113bd09ee230827b0daa15a42b187530ea21d543a4873d0e8202245b486cb0c9e0bd4618852b16de200451f8a19099627aa295c6991f120a7454744618ac6173c6cb8b691622158c13d88810e820bd432785cf0daa15a4677801304f21bf43a48c310eaa38cc6a386cb088e11842f785831ea2350458b852b1aaa36346d189af13d62b945274da386be1d9c48088c319d936364eb8a191426373c50a4cef8ea237fa440c5cf0df21bdc38b888084f71d542b18cef17562dbc39e864f0e820cb40448d8d0ad20bd4400827a967f13c459f427b8e9227ac5408a190ea209ec0e38a7b1b46211a6c6c5630b9e1e0c6a3853f08c2059c7a848018ea61b2c4008e8f0ea21e544ed8a35141228cc51c84f11961200640089db146a282451981c709e217ec63e480190021e545328a1513ce13c42fd8d8c99df1d243a88b690ac61cf4338874105ea193c7c38f850eaa1b2c2b48753186238cc5dc8ea919de27bc4ff89f71ed614ac7024ea993ae279c4f289df0b9e14fc3c180d5073614f42238db699df1d540cc8e810c3e173c45e8783107e0e6c29f853d05722b9c06a84471c9e))) (q (ReplayFast.packedGroup 6 0x23f41af829d042e19cc0c5425b85f6285a10bca7f0ea6173c3a88a790d261d9c2c188e30aa214f47a2845b0a35062e3a88a78825300f409487910ea229da094c3150ea600f41af88fd0f2229944a785f1109e18fc14e8ae7057604a43b3858b0b1a062c3e3822d069615ac46f418b807a1d4c532894f131a0a74620884f04b6219c30580b90f4904a601e835f0f22253c4c6875314ca18fc14e82bb016e19ec2f8875f0d3e38cc094886709d61f5452541298c161a8410b403d8ea6018447e835f007a1a3c3b38583031604a41ec81db09e20e4c38c877e82cf059c4c843d98252062c47e835f007a1a3c3b385830ee61d7c14e82ad066a0f646b283c9051a12ac17a84448957101c7098398888b18fc15d80b71a5e14721ecc12911fa0d7c01e868f0ece160c498425f9b5a097a094c18b11fa0d7c01e868f0ece160c3a9877300c21d7c5f088e30b9e1e4c1ec8dad0252097e37b8f8b1b1504a63a988fd06be00f4347876700c2238c3c9877303162f84427863f06621d441cd812907ca15ac50789c31489062e14e803d10ce23f41af868f0ece1d4c0c586030bf611143588a470b0e29820c5c29d007a14ac4338793066a018447e835f0d1e1d9c12f85830c2224c43af82ad1aca0f240c5828d0e5212ac2058f0f1c2601ac3f285210c4e3cc2255c4d502f60b74618418b9aca0f24255871f0bc6179c0c546118c0617ec33286b1146d062e787806b0fca1472094c84f07360f94094875300c20f1c0ed89370cca162c0c5452b853a018447e835f0d1e1d9c2c1875311c60e4c289c66d14f2219c35885fb14e10e4e2e7893084bf160c37886f70df21c4c6b280130bea05dc16e8ee8807b1d4c030829d0a5600f412f866d11be1d4c53386f70df2004c6b284eb149a2d7c2a8815d16c1097e3c9803d0dee1be4009852b0ea60a74289825f0c220e4c02e855118dd184637c86f7002605e43dc45138a560a7446f42f78df2359437b85130025097e3c9803d0a561d4c030877f0cf61bdc37c801302f21dcc5f08d650c7e23f41af83151eaa2b9c05b818d1a5e17dc28e87170b0618c41f88766807b14ac3a9877300c218fc1af829d007a0bdc198825f11be2f84308877f83b613c4519425f87c21e4c12f81da85ef1d4c03085f1109e0a741cd83c707a60f543bf8e4307ca004c1088213096a137c0ed810d021e0bdc1ebc5571ea10e4e45688de85ef31041388793014228ca138c99112a62a620edca670f2628d20c5c5f1109e0e6c1e383d307aa390c1f280130422083c08684b50f8a12e454b81678f2625d201ec52b109e059c198839b1c86083c10983e50ea601842f8835f053a00f4466884f1322254c5338a17188204340878c2b163e1a7c08d403d82ce0cc42e7879300ba36b41e5803d16fe137c1fd8afc82cf14ac14e88df0ee62f8431f835f053a18443b98be10a5619ec030884f0c7e23f41af875f053a0ab419a839305ee2b9c15d818d016e20243c1839b1c860f9410681091262160c6d2876707ae093c13883f102ce0a4431a843b03b6062c05a48098ee62f846b2855d0a3a177c6c48da48e331e4c52d46118e32359473685df0bc6179c28e86111d111c663c1801116fe137c14983fb1b4a17d2339c7530cdb097c533452b80c214ac3a886659e0a29e2295c75300c217c4427863f11fa0d7c14e852b0ea20fc45318989129629b4332876715ce162c2c6819b0f8e096c774452b80c218fc1af852b031a2ecc3a88665862a29e2295c52b07960f2400984df0dee16be33387228a571d7c2958dad1d221e0c37b88b10a2718d431881791eb61d4c38c8717125a17d42fb85131eb914ae5cc8d648a0719a455144b980c2254c4c885f1109e390c1f2821102162aa212fc0a114b5085e4278c410d06085a12dc56b02b605fc68c421798560d2a030c27b00c1028627888de80c30284030855f1aea00aa050c25b0142018447e835f042e09ec53a802b14d629442c387670d463db45414217842e096e05080610ea629d429588b5012e17ec2af851b1d921cf2050c0a104b6157c04b425b8142085e030827b167a29ac2af855914a2161c19e40a18e7a028433285ae81430184050827b00550286197866c80c301846a1825b042e0184050855f0c7e1d0419787871c8229ba12dc21700c233a405087730ebe0bec70342178b5e028603087890142085c5cf8a36842f01843c480a10c7e0d7c14e85fb10ce085c4ed831111fd085e2af82ad0ce62a846228f6714660aec27880b7199228d2050c0610abe17c4427863f06be0a741568ce91b22140c57382bb016e332440488ff173e2984302898512b22f6c1d58e430c7e33a42af8d910a060aec0508125031e02dc0c68b1911fa06543d2858b104a1d9c347869f042e096c12f82df108a24343bd8c350abe33245e184b8901318fc1af829d0a060aec5738b190be2213c47e89d712ca27845ed83ab01721814721822d02fe30ac3cf858b10121d9c353819e8a070ab479082fb13ad018604b863f06be0a742818061148a298449a8c95141e2f9c4f040618a061e2431f829d00c228c45238bd50cca31e45058b1114860bec46f8ae7149206346b540618f121dcc31f8b3d0b0e1e1c03085af126a342450a8d3b1c7901861af84eb0b0e251451b863f13860184508494591fa0d7c3b3868f0c7e2cf4332862f0c62) (q (ReplayFast.packedGroup 6 0x1d2c5608ad91311144e28985e38e922652289c7350b1e2604278879102ce263404789650a9a0c6c289458f8b1e1d344ca458f8b1e26443a987851331163e2b58b13012d15ae2b589910b1e19c44c645938b6e09ec015458f807200dc3278593130a209c46388050ad6264401a827b13321e1c4ca874d0b1d164e2b5866b1321163e4c084f10b6e14da2c5c965062232fa2b5c54d0ad625a439a8f03130213c43278037006a00e444385130bf60c4c4c2866f12c915ae2a687351e062604278864f006e00d401c88870a26180c2fd8989130a1d2c4ca87910f0a059c4c689990cd204f44b2830712d9144e39d8b95196913b61528b348973184c016448f94ca022453344678f0e119a22dc8dd14b903f62c78c20811b037c17182e50e62055c5c74021807a00843e08044807b02344e48089138a144c4d6803d1ace2672049c4df181a17ba048c5a319b9023604689d1012227143c8848e812302344e8803d133a023c4d68793091d023e33a84e7179235945d28aed052a1bdc0098179125a014c2fa408d807a26743c687850f1626b44e689c5003b2bb400e86c3046901c62ab853c80df06c424e406d8d8e38ea026c6690fe1012e3ef817b092638ea024c3c71e863df201ec09313920c6c01e80931392012c024845a809700f404989c90f162712024c03d01262724024878d1359012601e804b00e20134037804900da02444d0874b1382024c4e4874f1352130c4d2865b011a023c680831d093a02dc0c684ed102a20745718b9d132e06f407e82ee893b0e1c71540918126272432d81dd01220234156849d11da23c447588f316e207945ce81ed197a024c4e4803d0e9a1d3c4dc89a90ad6162c4da84b9016e030c62389b08b1713c45fd8641184915ae04989c90a9a153c4da8cab1361127604989c9055a01b4037804b00e20124026865b03ba1cec2a3874d0e961d3c4dc89c113520a7424e84ed197a063435e852b8cce18c224ec03d0126272432d808d011e205c40a881d11be2b8c5ce84f109d62d8c4da89b1088e311c2a080b701fb035407e448f8e92273201ec49d0a5627144e880931392196c3c989ad0ad62684189848f0ad6268429589c513a223b401e8755135115ae04989c90f2626b429589c513a2196c0ee8091011a04f44d28307038e07b45b888f1091f1cec4e4854d0a9e26d44d884e716be173c6fb8afd1b5a0574247452b812614ac4e440938112271413d856313a2024c4d08bab0f1e26b2049c5630ad62734661874105ea012c026806d00de01c40248d7b0112271432c81990e96024a2b5c9410fea26b42b589a10b160234047867117862c9418889b5134a037c0e387948b17151c5cb456b8fea3e0c4d642818866146a049c04b00e20134037804900da2704048809309da0a0446c8089138a2a3c348870e8a571e443c5849d893a2732289c78f123112e6046808f0636041a255c6610e7512763a489d088b71e144e64445951238e473143d98ca629d2174cc9f0382209c25e844e851f05e42f58f06842f0ca431c418b851e01aa030c06b1b4a2e2a015cb690055016e31f835f053a062c02d821700c22a1c4f68d4b14ea180415d80b7055a1f5472f8a50842f062c03089170316016c0308a87062a085a12dc4231b79085e31f835f053a0aec05b818b042e016c5418061150e23f445a80c314a22bb43ea855d0d1e29d43b385831b7a108c291422d8aba343202dc18b00c2016c48b41a18ba2004a02dc18b00c21d7c70d81a100c20d7c14e878500b60664538863f192a2934188873880b701843c2805b0ebe0ab419a89e904b6285c17d822c84b70c8c222422d91fa0d7c14e80610f0a18fc15d80c3149a08b43b38583016e369a116c9e902ff1a3c576405b80c223f41af84b500b61e140bf8767045a3c0c533422d80c226440d080250be2213c1af829d0b1a162c12d83471a3208b4616425b8b1616340308991034217c414e856b021e096c4f4866914e2066c3ce425b93220094302819482ff137c02d878500c2264425a80850ec23c0c533817f0216096c353866714e105fe0d080250be22154427835f053a0d1c68c8779075e0eb40bf8f2f0ae9096e0d082390d1e01844c88025042e17c461684b914f21aac37a81990e4e0a544f4405b8f0a137c0d0818d00c218fc47e835f0ebe0a74156833504b629340618c95126a0aec4f48a1705ea0a54102872b0d1e12ac3b382e911c60d0402d425b80c2068414e84df031a096c4f4819914e20f642e384d30b9a299c3918a5b09e2144a1ecc4df07b2302c31b8293088636945f2806a84b7137c14a8c0d0e521bcc63d8ebb0cda29e20d0c18b00c218fc1af875f053a0ab419a8bb3057e0bd40d08917062a096c17d80c30622285c52689e9052a19a42228c0b181a137c1ecc6c105ba36945f2425b80c20d7c31f8bb3062a096c030835f0c7e2ecc18a8a7107b20c444f443d98316018414e835f0c7e2ecc15f80b703420c543af891700460bd42f8884f11fa22d41568335052a030c05f8a4d07b2111426f8c0b0e521a3c25586f30bf61d9c311839b14f2219c24e8e4307ca083c2b58592888b0a542aa84ab15d90f6645a864f1e06299c2fd88670c4213c42118a5b0aa2147a1c9c4df18161ca46068c52816b034405a41a1831601840d04217831601843af87071c35062e030803d0252) (ReplayFast.packedGroup 6 0x10f4035499194ce28d40ed878d14d21d24535473584f6017a247c8ff166e3ada02fc735091e00ac383878f15be28d4789874b14c6017c365899113c2330c53089f9053a170c37d88bd107e26542af8559148526564c889e1198629840cc874105ea0af405b8cb71bc91dde2fd82f985f21dda02fc7590e9e26544fc899900be28d24ccc74f0f9e29a24cac74f14c629a40158cb3198629843a78a69132227844ca8eb711662b8c0158b03132e283c0de83251b7d26564c889e11986195453049919ace28d439a848f04f61e3c015480f8ce6206a0e7c66d101e073a16dc73115c6079416d498d8cce2faa4c4c211041e1ee2438c871180d26166cc815f02ba0bb2202c15d0809260643b866c92fb133c6d5497980ae21c24bac0d100591bf637e857e92e3189c32088750d56113c06b8db68baf175c6fb496d80fa14724b4c2c70a412596109877892b316b4361843d1db1254618f8d0492973cdc716427f87a609fa42dc55110b525163bc834c928306f45e2491981963bc403548dd8882326246cc66718e5235621e8c98918b154452e407f951e01fa458c1a3042d22b62a68a5480ff01fc53c480985de0bb40de8808910f0f1c3c1481d85b21fda40dc6a10d3e184216dc2db0a650b0e355866c84170b1c161820a90130e6c3e147f595c62a7c5de405f8656017c09547cf8f1200aa3e5c6730c211f1e33186108f8b1e3c51b47c3920e0252276c9e70f0e27aa138c0df060a0b92019c03309d900f601e827088e700cc01e84728a8700cc01e8542850b00cc01e82848f8300cc01e8b1e8f7300f40198dc081e700cc01e80f280eb00cc01e807486ab00f41aa4427807a00cc21347b7807a00cc46a4365807a00cc1b24195807a00cc0ca4209807a00cc10447ab806600f46964015807a00523d2c03d1bd11e8601e8eee8f3f00cc61346ad807a1ab23cec03316ed14d601985348b2b00f42ca4795807a00cc5c443eb80660faa1f6c03d00660fb21dcc03d00660ee23bfc03d006638223bcc033007a30aa3b7c033007a34a23a3c033007a308a0adc03302b5080e019803d04050526019803d029103b6019803d01d91d16019803d19211ce601e8c808e3300cc6244717806600f4619470f807a00cc6164425806600f421246f380661eaa004c03300111b1e01987a08d7f00f40198c368d5700cc3d2467380661e7a338c033007a2a5a336c033007a1dba331c03d00661f3a16ac033007a0b52325c03d0f95015e01e80568c8300f43e34627807a1f12308c03d0f8517c601e8c3c8bc700cc01e881a8b2700f454d458f85ba26ea190ca71149a17ec2758320818f0c6c063458b8bfe17d2289c2ef18c60baa236cda50f6e369a1d2cda50aba1f82193cda51a410c865158a3d13d22e9c50b42d99d1a28aa129c67508d9080677281a192ee3a2a0b3c8c5036d040e39a873b0cc6279c2558a6e807317340d040378b0638ea01ac2930fbd00ce01c820112fa00cc08189850caa2d344b24033806617ec081898480673b2c46480f9020600cc2c580331d9623244258039040225f43a282f5064e0c82019c20112fa00e45a6803912d23b2c464820112fa2594019825312d900ce01c884b01f200dc0198035060a0b8c17281eb054606343658acf12ea0e943aa8998820700e4100832d12f900e64c88103133200e40b385e28073040c4cc82d90a261d4c4c0820112fa00dc01a87511312180c2e7875512e200e41cd83c7002225b43a484df05ca31f44ca884309d6016c4bc8eb912d100e6100897d0eaa25c42e78dad0ea226243018037006a00e42b583310e92004c36a899502f2193446088c900b6212c4b487e3027a2f1c4b6456b8bae3a9a289c309062a0c6418d896d12d225d4293896485b3040c4cc898d0f22178a13ec4e70cce344a081c20112fa15ac4b2831b020625a413e854f12f21e2c3c2878d131a26544ba85a51eb238ea13ec65b006e00cc01c873b11e22dc456081ed0a262b64413864b04fa26344c489850daa1ac415bc6670e49040e18d865b006e00cc01a803905b21cec15b88f111e606645608b9d130a144c56c8103131a262406186b11c2225e216cc31b040225f42a3854f12f21e144ca8cab0e9e26144b8829d05b115ae3c587850f1a26344ca801d12e914de1948b150cd206c46eb86bf087e18da289c0370072195c75242018a26080413d89988a27144c2c7898109e200d401c89910cae194c4c689850ad61b042c98cb50a6e15242d9898f12f1164e28989910ca6261432b898d0402266432d89650b2626542b586bf112617c44b4805b0eaa25c22f8c1b112a20ca40b3456b8b2626542898653130a196c4b2858f130215ac2f88ca312f117c629285491a9a161c4498b3d16f6108c31b81b11a1225a22c9c2010e922662100c58f130213c401b8035007216dc29b889715822b644c4820113221e142f84201807200dc2c7898109e200d42db8537112e2b0456c8989040219342c985f08403144c2b585250daa1b6c4c68cc3130a19544b2856309ce36743a382010e51164e01c80370b1e260427880350b6e14dc44d884b0ad61cbc2fd89850f0e1e244c6897518f225b45f782e28a27163c4c084f1006e00d401c85131322164c29b88971582209c66189848be31d2c4ca45138b1e26042788037006a00e428989990b6e1e1429b8995112e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fd639a8a6700961e1453583c91aca12e453283cb007e076c3af88e30e4e1cec2a387f50bde37c452285a700a6048416449718972299439a8a6700961e14535813d12e2283a4acc4b914ca1cd4533804b0f0a29ac09e8a0f03b61e0c7be83310b660a3452988e30a9a1cec4758a9f03ca25644b8c1c7011e27824acca53141e1cd4533892517fa2c2a49ec39b0782306c511403f89be13940098dd71b5a0f24146803e922f0a54194840691c7193c25c8bdf14c912e639a8a670f22012a1b3c7350f16299a025ca6900961274507874b14c61cd453383870e9e36ec51189170591012e534893d070e1cd45338dbb00961dc466a87df035a069c3c58a6511c6283c18e84b8809736ec39a8a6712b2092c49e87690096238c249891b0116283c0bd831d0ada0d9c289803917c9238e3a58a630e6a299c3a78dbb1446238c025c3870c7606b4025493d8e96298c39a8a671b7624f40d987df1c761af44acc78b14c924f63a78a23070e1cd4533849d0592283c48bc32911c7130c4f0406d80d61f7c03648158102168c2b68cdd0bde20541fa89ab086f10dc4b6489d858e147240ac081052a101c2aa80410989076e40a873514ce1e443c281db14ca29ac09e8309141d22064f087350cb6299a40ac9f90e6a0c545334743866a1d0a3fac7350a9e299a3e7c7350f22299a3e2c8670556047a3e1c5fb104e098c0e7478f8f1e017c3af808915e51f063af805e8f1f09ec50d473d92a628041af8767120223ec3fc83e909ee13e41a38e43021a084c3e046bf8ff21afa384cb5d1aad10be3848a4c800b1d9c48b875311c500060028001085d1bee57a815a8db33574320455f8abe017a352c28d0e2a3df209ec527027919de047893881cb139c2ae85a50bf203943a58eeb0a3a05ec04d806b15de2562335c4e70aba39b46b2898f0bee0a4c0bc8b848c4b199c220855d09ce183c23b81af008d183e2ae8da518e116d623d85850ae515b618e84e509be15547bf456989ce34342b3cd490fbd158e464853f10963dda2afc27b0f9d14b671a852d112d156e355887e88cf01a47a4445b857a20d441e87f71696183c287412b998609ec01584fb0ebe025c22d8089025611842a585dd08cd152e13d8d68896f0664593446184f60224630802a88b72f0c13d802b08b6359c630445b84f600ac22d8d3b18c1116e3af84fb08b609ec6b480970e6a13ac0158e070f0e0a6c53789e7033217ec58e8b2688b709ec5e1812a885f25e421743398ebe16d217fcb0d1c690b160d987de84071a1c344847d08fe11ec1088213041e04b43fb88850406189c2c48f5684071c5c33885bd1a4d04b6155833f0d8e1dec2de8670823f2b443fb86870d120aa4089c47f08f6083c3e540f58d8e1c5c3bd405f8062158c39e867704f600ac04480a7162e017c4f3878f13b5017e2b18031014e2c5c5c0873d0cee19ac3a0874d04f600ac044805f14de28ec4ff874f0d96044c628868f0259017e3a58563014e2c5c13d802b1982158c58b8b8104f600ac044811f00be0a743a786ca80bf09ec01586d90ac61d0417a80f5162e1cf4335864f0e9a017c3e286910b861bec45984f109ee13e45718ad1109a327c08d89ac814f158c3a082f50e7a19dc335827b005602241018bab0e962a3c053874f0d9633fc1d58a1514262ebc4f78a1113ae224466288e8814f02242b1827b0e7a19dc3a082f504062eac3a5864f0056029c53b89e7142a27fc58181c705362c8a053c0890ac61cf433586770e820bd41018bab0e962a3c32780a713ca284c53689fd0fea071c0cc8339102a1c340f340a78112158c3a6827b0e7a19ac33b874105ea080c5d5874b151e30c4327805f0056029c49389d713aa278c14d8691058a1dec69387c3121a242c27b84f9039a072c42288cd0d8e32e408d8670858b158c39e866b0cee278c34889d713aa0a6c49380890e9a09ec3a082f5151e30c4327805f005616dc2dd89df058a22cc41a87010c4a2b84211819305fe346c78f8b1b085211844338971119e230462a888115aa2fa403a42ff8b4a24f2162cad10fee15b444040a78ac61cf4335874105ea2eac16280a70dfa2842162c0890ac61d3413d873d0cd61d0417a8bab0e962a3c618864f00be00ac34882c513de170c0cc88b3117a2cac5718ad1105a03e43bd884d04b2220408d85b70b7a0b542b6856708fe21e425b42c58ac61d0417a8bab0dfa1d3c67f4289907e2af465b420384f6158c3a082f50e7a19dc327802b01121d3c3a586cb1326080c3c78a771da6279c17f8a14840728e451d8a0913b60a8c37e40318112157c527827b0406025c02f84eb0ab62a046618a73058a36746a089eb135e280c0188b17143100c62fd81c705120a6c43380308407157c04b85691ace15a413d8a8908b6017c52e8a810abe293c6618a7313d604ac44e8a030a96030c1888f1113622864192880901aa35e444988b5167a18fc352820293630c4406f829b136126ce4858855121a22242c4850b024a15d22afcbb70abd26c678885fb1365157e13d82c50abe1d0419789eb1626193c6e68a0319d228646618a731e220c2e2fd830b156526b63638c8c830f061c0eb4823904619c24d4c0bd018a1f2a4d3c663103526965f4873880c7196c031873a9343064c15c448d88ae12324cec72f053e0a8431080091d79266636a884c932b) (ReplayFast.packedGroup 6 0xac542815d02ee339417681f303ee07ec0ff852914e509ee60c85f702ba33940fd82ec847f0cc42b586f9002504ae2e78323052a0f1c41b8dad0ad63e2a053ca19014e0cc41e983d504fe137c2ab8894814f28fc50c875114f6180c3aa8a2d0ea6012c52e84f109ce3de439487231aca3df414883d5131e293c05389551405029e18f87b302fa162a04bc54f0a12142c06087aa811300ac4a98a2b14f2043c08586b280bf0a8c68a899e806327fc2478a76805709ec01585dd005602240538031025611a2015cd4304f608fc5db85610e820c9404b832b0f1e0cbc365802b00be029c2a584ed0f0e0d7c3bb8a6e88c31d4c025432d8d1226243434275821a0d2204bc05f08c204ac04b884117c5025e3ad805f065a025c589864f04f600ac38d878f055a09d43ac8559176e0fc4025875f0f9d15666a1809780be04ac196871b0f1e0a6c13a8759012e290c0448f68865b09ec015805f0f0e08fc789808913fd08fe13d802b00be1e1c2af8089147506260c4823e8617208c10a427597860c2c13d827500bd0c2e2ac87c1006204ac185827b08d10c2e196875900622a3c38a871b0f1e09ec5898dcd0056152c32784ed0f0e0c2c53747159c4e1c523e7c7871c7a13b453b89ff1ee229ba3a1c1930d65010625880408e6b13c478585308e371c6c02f471f92ba25ba38dc71b19d2118238dc27b0bbb00ac3e0803102561e242ee8a308e2b1f04018812b17c6157c5184713853a04343fc8ef28de31b2c51546b580562a1a359c47f08f61f2a2f3c291049d16be17789210059140e2a98c928973115400943f79ef614ca1ebc2a10d550f2e1ba82cf05960ca40db43bf863a0baa140c15302ae334a12fc4e707ad076e405819e82531a6469040e5850225b2025c04b0e6a2642025c0e514d6012c39a893d14cd03963fa804b8252012c0b580e514d105ae38987150d86124c11a85ab02f6102c2fa827902d6134c00940e58252012c38a873514ce1e1453586f90dee3594009825f00a624b2025c0e514d21cd4533804b13f22bb44f08313077e076c3c2873b14d6153c3358a4483b70394534804b13f223b402d8a2301ca29a439a81db14cd0efe576888081cb1cd4533804b13f22bb44f08313077e3bac3b8835106f60e2c0728a23148a0a742a78c950c7e23b439d84ab0c9e2f7453043bf8e6a299c02589f915da278418984e70b0616943ef8a4505261cac327866714c2382c02589f903321cd4533831311da313442c426d980637d2026c295009905360a68cb901ae164a0edc7850e8504a61368a6503b604a41dac4e70b5d04a639a8a67076a29a4094826d14ca0efc0ed82dd02f6102c35286f083b729841e583bf04da29941da8a6902521cd4533804b13f22e944f081db11da22d402d8eb71446298c37887830d6a3df20edc3b514d2076c094873514ce12ac3c28a6b0662153452943cb84da299439a8a670cc20fda1dfc26d14ca139c1a883b514d2076c1368a6502521cd4533804b13f20efc34780530796298416e817b06f217e4511854700b623b43c2873b14d6193c3528728879709b453283cb07ef2e944f043cb876a29a40ed81290e6a299c02589f90cc206643c28a6b0662294c4af88ed1ced0efe1368a65076a29a4094873514ce1c9c1468f7d0de10ed61368a6502520ef41df8a6119761af43a7850314460ed411a84e50e4e0ff41468dbb0072278439a8a67098625cc50743b58d7a0ed438d43bf825209b453283bd077e0f2c1da85e70e3e102a1e5c3bf04da2994094873514ce012c4fc85670ee21a3c359849314c605ec2fe8409081617e417a82950a8e2784255866103322daa1dfc26d14ca1cd4533804b13f20d441bd8235144616a427286c30e461c9c3278295080227842fc83130332151c57c43bd877a08d42d484e50d8617d42008726877b0d9c1da84930e3e2fd21dac4e51ae637d43908eaa86cf159c3b88be5092509b63e78a690e6a299c3c58dba831708d4451840702f6062a094c73514ce012c4fc83150e6a299c0948a6b07ee04a4535826d07361cd453383bd06ce299439387290ace1acc249864f14c605ec5f285f90b66151c39d83b511d50d9e094836714d50ef60948a6b06ce139c5324389877a0efa094c26d07360f1c1e083cb0792359451180130e92283c39a8a67009627e45348129108623b441780d5071212e45bf87290c9e1cec2a385f70bde05ec49284b116be16c21c4c73514ce137c3c88a6484db1cd4533826d0712238c1e5801309be24f653287491279238e53583890e6a299c3fa87210e3e35cc1fb43898e6a299c1c48a6511c624f63c88a6891c736ec3fac36714c912e63e78a6487130fec1f9826d0e6a299c14a89e10712359453584b914c20fdc38dc5670d7a1dc225cc73514ce012c4fc81990cc21e1453485670ee217e434786b30a8e298c25585fd16d50fde3c28a6887130a544f083fb07ee1cd4533804b13f217dc2fa838914d212e4378c78514d512e61cd88870782283c5118bbf00b6210c55a404b8972299439a8a6700961e14535813d141e076c3fa86d50df21bc437b8d6514c60044009860302f21f8c4f0865b15662b04478873b0a8e17dc272871b1bae24b23fac4b914ca1cd4533804b0f0a29ac09e8a0f03b625641e583c9007e35944b8893d109623d43fa829507f627842fb865b1ac1)) (q (ReplayFast.packedGroup 6 0x236c39486030396122c3ae8835018a067c57d404f8e9a1bc429481fb064a0d4c7b3848f073a0b640a0832b09da152c34784eb101a180c21787970e261d743fc8c7d118220d40628851039a072c4e98345031a08e433f804f0d36185c14286110c8a1124331404f809e0c82406c141065613ac3788529091e13b42ac875b8c062e9a0fdc48f0de214a41ce82d902820cac276854b0d1e1d6c3a083210f0e0d0c3a4874d0d361a7435a84eb0ff22144486834706a21dc43ef81fb052224a21a3c347068a0434085867f042218443bd85bb0cc51d6e3788141065613b434789690eb601442ac475b891e14a43018ba709d61d6a3d0c60b0ce5067e0cf880d0f4125a611383a30e921e3a465c17b0b4e102c2f9839b11951c2614987211b4a218c0bd85f882831a3c2ae89690e820c841a185a51cca1d3c273851b0a3a0504378843d00c237d40058e9f0a520c94384855892d3157426c8441044e0e8c2d2851a92cb1b44192495f821604344d34959891e0c142ac495587562f32185c1c71df1097612e830a91a71d5437846af8d2e1a54308405780ae234c35748d98c9e2c0a427c44312d2218a3e3c77b1a4e242c27b884f068e25941a247c585b234ca360c15b0c811a4e3d986b48aef1b9c374867d0aee0434312c10b0f8d09d633f82750edd179e42a85e708fe15ca307c44b08522c022f3c85510ce336c15487788a5f1ee4346434389da11a43488320844f13b4349846881b3233442a87310e5e1a2c1a1857880f301e44f983250e9203620d7c669052206a43928227035e179a113c273044d1366312860f0d822362055c85516aa237c15386b3015503663c98a02814323b43e288ea80f3255405080d90baa01e40738b3080f302841e380d901063df436a832502f217543a48a0307c21d543a889f70a9a01e206cc95901420f1c26c87cf13aa1d544f8875113fa0c944958461047e004c4fb82511b5a13c42d9831b0a9a1cec47688eb03ca3514298852f01b2237c154873892b302841e384d90f9e275432d83248f9f0c8c14a80cd1f161032050c7cf0142023c4ea40a1864a364c32d80a08f9f1f3c4ac80a192aa27bc04789d512be23b447888eb15822a7c050875519fd0286230875113fa275455a839b12d602844fb496b8ea227f419886d51d59257e192873b064a151c4f7895f0a9a27da4afc75113fa1d542e7853f13e214f406a844712bb071c77d8e6e92b3364c19249558e92228a26cc3c709b1254e37b88868bb317640738e4a8fdf151c3f7475d853a2ac23adc4610e9a15823abc5570072365c0094633862a27ca003c655000d176e18e8dda85b7155c31940ab8e6202aa0b8c72f05b505660b881588acb15942ed45b18aca1d721e8c5650b6104762b283d08033159400c41178aca0472025c117009516862d0804a8913122402545cb8b96012a2e3c5c7009517162e2804a8b3f167c025459d8b3a012a2cdc59b009516662cc804a890f121c025474d8e9a012a239c75b00950c1e3ab804a85d3008c2394007800e0ba2031c30700c50bde3a482f692873a1c234481589d626ca2dcc329102905662dc8158843b13c410e493d849a348a492cec5074524866ca832e8feb1fd44bd40618aba0182471c6691d4516d627585b4850b008c4d4400380060a12213c027084d065601281948f57009c3d547a5804a1e923cfc0270f3d154e2a98aca827f0c74758405380a604fa46bc5571bbd2186194886091ab15744b548ad915a0c822d6c5ad11a91aee35d8f089157250c234412189260482451cf5f0649220645586f09093333c1d148419dfe1bc2411cefd09d9207674b86b4901f374427647f597a61ad23e7ca910649017602e852882bf057c57f47c19b0a15622cbc5970a9516062c0804a8057280c1d1830f147d001601580048f6700ac63b470980561c2239ec02b0e7910be015842e8f5b00ac66847978056207216cc02b05b100f6015803c8ccb00ac332478f805637b23c3c02b19111dde0158d6e815f00ac057475380563ca23a0c02b1c511ca60158d568e3700ac62b436980560da238ac02b0f2d1bbe0158e1a8d9700ac6f945dd80562ba22c5c02b1d2515ae01588488ac300ac6d0455f805632b22acc02b13d1152e01589528a5300ac51e44ed805629e2247c02b142d11a60158a7e874700ac542432f8056296a195c02b14990c960158a00864300ac538430180562a2a055c5730af20544055427b8b260e8c17240a9983e13c40548c6d1006201c2ba41fb80560c820fbc793146d07ce0858610834300ac6e98a17060228f20bbc02b142e296c3d88a2a82db28945088f4b13c501e63a9804b0ee6139c2fa85f70b0615746978079144e27f452483150da101e63a9804b00f224ac4f889f313ee27d4301808f13aa0c6c32d88010e761e9c15582a911e223ac0608ac1023e22a440740798ea60c54596808f02da276403c8a1e82db0c5414e8753165a023c4008e7a82871384238413985421aca053c6ef05aa235a01dc2d30cea139c09c80a71ef21bdc01d413981060f547be86d50baa19d404784e7027205dc2a38c6f04f504e60158a85011e28fc18c84e70cea1d5451685d50ea617dc2fa85570aba160c3d6813914ba293c6d9816d14063a547188143034606820b6c29d06a634da09cc3d50ea60bb4179816d03ee04e425485b082ef) (q (ReplayFast.packedGroup 6 0x88c3a042318bea10043e942238cce1fc4391828d0e0907ee19783510d1e05a43788dc306f61d040268559002e030c1888583095a34244478667107e3cd431b41698d1e0a74245883506a22bb464a85588157013c34780ab0e821e1c0b441d78aaa102a0b4c16900720f0c14681d71bea1dc427280b305d6155c1ff8d0c82d31d243a786f10e9a0c8419784f103f615543e785650ab205e40b48b9105da0c9417a829d0916066441a82b917260d44732832a83f71d3c37884df098a134c14a85670ab238ec3b8832506a2122c0cc831119bd075e2f0876d081500d62738667072a1cac01a8df4836b37842b240ab8cce1a3c0aa80ab0026062614684e70e55055626f84d30e4502ae2ea8de10769005e239868f1d86013c3a080170eaa02ac3348115852a033468e40ab9b86139405580b1016600e475f40b3851a09dc39340b19b8613941dd8dbf05e60ffc66e85390be902ae6e180ab051a199c3f840ab9b8613943aa80b10bea05e420080aa8163370c1dd80b107fa25ca058c4e50e4e13143824019851a09cc3934017809e1a3c76187410776005c205817b02f2006408e834f043e02c200cc3bb081605e40bd80ab056e021c652827305e60d3c00c80b28157004c3338c0a802f013c3478ec30e8202ac1dd829505260a340aa8017036a088c318834f0e42075c5f282f300722fda00bc15502f60a3405583bb03f6004c08a834f028e062400b86310c6a145c38441fb89be2f9426983b482ab0a4c058c39500d502ae1dd831d06ea09a431c8409080e0b2c0d981ab02f20a34111834f08e60064058404f809e02ac239415189be171c2fa41418f1214a2093c251042902ae02780ab0e9e0e8a055c141065613ac0278335091e13b42a5868f07e2089c3508587024e1ad40aa855902a207ec40d8b6d046208e40bd81c70156230456c844709ce1cac72482931c3908e62768141009e0cac1f882270d42049c0aa81fb0a96206c5b681510d1e13b4247833509d6161c35a85590462152c11c81c70156370c46084c115b225641da8705098e151c2ab832f0b6e26fa118c54b11b202ac46041fb824e0544113815507e21a3c09181fb00d608c4333823989ca1cac391828d1bc2004c26984d11eb63922118c4e502f2011c333843f076a1cac0a1828d09a2004a0fdc293039b139c3e94151824e05420d7c669052a05e43f888e482ab089c093868f15da05463af8560824f1d5402740f1915e139c6a8404f82820cac24784ed0a961a3c37882d9009e055407887410746049c230858709d6180c21787f71006230441a880702a206bc29b8935064906be195846109d615640e38b670c9a193c22384e7076a392473686f70846004c0ec817915fa162a0a8c6e30dca19f44af8b82824f13b407883a30d3e1a8416c86f102820cac247854b0d6a0eac093858703f61d8c0cf4127824e1bc424786b5075613b407883a30d3e1a840aa804f05b2050434787b30c06237c69387f70e661d8c3b088c1121622144158bdb068a054410881af0a4a0fb425d864d038e2bb42ac41af8656152c19785bf0f6e189c092858b0a15049e35a80f107461d04027815505b21bc40a0832b091e13b434784e9065e08c43d981af0cce0ed42488126835f1a3c0e6862e824f171437886b507560cac2768631047206bc2cd87f10b0210042018137024e0b2c19241af875601ac4718559035e3d0211ccf5b00d60a4c124872504f23472118c141065613a419785c5009e05542cf84e717c9073632786690ab20c144aa41af9086211c02d8ac1064a236445741278de204241f28851107224d2078c04f02aa0b6437881410656123c27680f106421e1c3a681af09d6049a0d7c3ab0391049e399882b0d3a1a6c3af870707c2152c0d7834d068a049c31389130f3506be3af870707c206bc0e4c7490d6906be33f8d270b7a16ec0e440f18de2123c02787490d6a0eac34781550ebe1d34306870705b2050419584ed0a9603c402b8229047608c43ef83451c7621441928839138503c6347804f02aa0734378848f0e921ad41d5814106561d7c3a684eb0e0e0f8416c84ed092a128424f8df5046a1f7c0d78559060a08e44868889108a143c28480f105c108e618283ab09d6152c3bd85bd0b761e6c48889150cc6070c60d8c7d108618243058b3d0de602ec28741cd8e921a4a0e4c2110cc624443cd405789d6015c2c4810b03f62144450834d0d0a15e20aac04f05b21bc40a0832b091e13b42a5868f0686089c23483a30d2e1a543a4874d0d6a01fc1d581c91c76160c3ef85a90b5607ec0d986c919ea24343bd85b30b6e3b944bb832f1d1605520e4c6f1091e089c1d187490d6a0eac03f814106561d3427584ed08d21a5434b82d90a960c940e6883505f607220e6c3e9091618243058683128907261d586950d2e1a3c62a86af039a0d443b8858303f62144467890d0ef61c342de85bb0cc608441a682670ade072434686090ef107ee2758c5b0ff2182c34186810ef2214a0e6c4eb057602f40cf8c5b0f421fe20cfc851121a0d1a027c14109da14a40fd8f67009e0d0c23486970d2a1e3c30686f1064a0d4c247839d0656152c23084eb0c062e9c245875d18fa20d406281cb0db2274a027c1fb1ece0c94378852902820cac276804f0e820e8c2b0846109d6016c42186a10c1a0d4c247839d0a96) (ReplayFast.packedGroup 6 0x342005c04f00ae020c005855718de3d1411f84df04fd002e347804f002e015c08a800b0ac1020e19784ed0d1e013c00b8057022a002c1d186030a52020c378835902821ad423084f101e219a40288631064a063414e848b106a0c3415c40f1809e1a3c00b8057022a002c1d184ed01061bc40a086b5065e1184278852906b2180c2ac80f1064a0a742af848b106a0ae40c6852a8107002c3aa8560801713b430185290e921dc43a786b50de21ecc3a683a109b20cac275800b065e16dc0988d2680171d3427686030ee21d3c3a486b50f66067c26c832b09d61bc41a88529036e020c2fa84e500160c9414e873e81071d242f68de702be020c6f080e718761c9c0fe8ed4836f31bc6f385f2833f1d2435a85290e9e1bc41d085b30ef6242c26c874d0e9e1bc43b8842f02630a746d78324822b1a3c027801700ae1d040988155064a137c3a486b50f661dc41a884ed06421a7434d86030a52152c3a7874d0de20e8414e81150f8e13ac27885b306560cbc2a885ee82ab137c04387710e921d3c005838d07ba05542338297098a088c393415589be021c18f82eb02aa347426281f5033d055618f84df03f207c40aa819f992e26142fa41318d1e005c3a080570ee204c43a4870509ce1c9c39182450cea0a5a098c7410d1e015c00b80a989ce020c3b8874901521d342b285571bce17e2095c08b0a2606da08ac325053a13b42a583210f0e1a6c34e87f9033d02a66f385f480af04ac2ce85a506561f7c27681150d6a02a42c180170a521ecc02b81d70b6e04c419741d78c0608a42a58189015713ac1d0877b121621542da85e680af13b430181150d6a1ecc095859d0b4a0cac3ef82290152160c00b85290b66173402b83210d36075c48580ab0ef5075e275854b0bce0622095c115025504c6042825e822b02a434787490dee0ed43a040a9802e1a3c05485df022a16946d28561083e359208ac0a90bbe16cc2c180170a5213b42a5868f065604542e285cf007213ac35a812b0fbe08a414387270e561b54301866706421a6c098412b802e158208ac0a90bbe160c00b8529025611842ce81150d6904ae276860306560cbc27485b3002e14a42a5868f02561ad42b287b31bc21c8c333874106421a6c34e81318e9e1bc41d085e71a4904ae34787491aca1d0437c83b4815307ec054812b02621ad43aa80170de20cac19785830a521a3c7a6832501e3014433380f082d301a403283d0826307ec054812b00ae0e8c00b8140822b1e241d140578c1a0cac19784e90b06005c294870709da152c3af87490b3a1f7c2d5874f0d6a08a437885b7074204c41928353053a015c08a85b50d0622944158344826306cc33381fe825707ec19580a9065e13a42c180170a5213b42a5874106421e1c3a4859d0d361a7435a85b70e9e1bc41d085e712161dec33f86e90dce15dc452882b02560d2413a81f282570d540ac8670822b1fe445085730cfa349c055c3a1031102a600b804f00b3097c2ab8c6e802f005c19581fb002e0cac0558930802f02ac05488e100b21a3c05487710e8202ac02780170de204541e383c307f6199c68e411589f6045419289170491045627686030ee20e8c1af8aed0ab2045419784e9047102a602c80ab009e13b43478583015216743ef85a90b5613ac149812b026217ac1b38169080e0bd4191831d0ab20c9406186670642066422d829d03131d3c378416982f2180c3a486d50d6a13ec1cd83bb078615541fc84a30de205a41928d01093a06b44a58ee5030e184c177416989d60a74061848b1a4e22142db850b0fde0cba098c0a90fbe0a4c2ce84eb009e160c02c80ab09da102c59c83bb0aaa0c9437884df0bee030c2a3860309163e02095c72b181617ac0eb41118b36167c03540a987461d0402c84fb0156013c276868f09ce199c57683b50e56011c1468115065e162c09585e901521554382840908c21d5409e82f512ca1bc2054c6d50d1e2bb4273860307461a7c35085830a9612d44a984d10d6a39240b484230246167c5bd881b0c4e16dc4428b6d16560794416877b1a8a02a466d8717022104ae23a84d1160d045633384e70e560a345768047076a04ac2ab896080b302ac3478059022a3d3c3a084e70cce155c39584010bed0456133823100b202ac027868f0256062408a813083130f0c1f98d1c8263099c02780590d1e0624391872509be0a341fe813100250626347804f00b208c4055812b04ce37840c480ab009e1a3c0098017047504ae1e38783047e36b409582f7030e3602133c66704610926192831d0ada271c1df80b3030d08ee37884ed0c0615641a8895309be2f942fa815f07fe1004176872702c613342c084eb04720c941c385b08473030c188875c846301640558741046a139475f414589d61d3202cc0ab0d1e016426f8145046217d43a0815f080208d427183bd0447385c26684b2828b1a3c02c814502d2199c7a7874082d3137c6058723052a0a4c268806b095a392202cc4ed0c060cbc02c84e902d101661958059070e375c1c283830e82168c4274059865601640fdc5a503f5016619582230d1e013c055866b00b237d40fd405980b2384a111cdc30b46005a02cc55507c20ef411a80590e0a139413680b307fe0baa0fdc4d90e8105a602781fb0eaa04f43788169064907ee027868f03f60c941c3856d1bae)))) (q (q (ReplayFast.packedGroup 6 0x29044ad805111da23c447588f3116a2cf442a8867158211e415584e705de05544f688ef166604bc52f855718de3d4444a85cd012e160c054412f91de194c58d84eb0bfa0bdc310850d0a1204bc2fe81490d66112c3ed42f788521eac35587790b12150c66d41558f1e139c028867512523a7c391826f0fbe055438242ef8bfa1a3c3b582c50c3e08f40c68e9513d90bb651786530bfa256c40e886b140a22fc47688b50c7e219c67c82e796361c0462a87190c210b1634784930c3a048c3d5428b833213ac2fe873b1b0e23b414f82a1116a2cf43808621058a1eaa038c2230f1a28c42a7878d0f1e01c43a786bd0e9a088c51884eb147205f450e89f3053a18cc40089db12520a4414584e7076a1f7c382877109a63b7c1c8417d8cce21f435e8da880e301443c7822318621d343a7878d146228dc50e84eb0ca601c43198e9911d6382a038c2231462153c51c8223146213ac51b8937186203d45198071117e0bd4273855718de05f444a82e7018d01c632986e109d624dc47881fd158216cc5b1844700e103d632986e10b6e0874226844b03fa22fc17a880901aa35e439a81e905520aac48680f483fb23b447588cd10ce2cac23c877b075a0ebc0fe42e78bf2338c3b48ba883071b8432984eb0e7623b447888b5167a23344338cf915821c0416282e70542265c359882103062b32173c2c504da1c0430842c589d616246ec412d8b8e1c12028c74b058a123c111832b0d6a14a42a5878f001613b409686bd0e9e0b9c37882d90e9a13ac3d986030eb605dc3cb87f90ab216f441a88cf00a20cb462a8324825b0b14276848f04460cac35a85290f1e1e1c3a786f105b20bb4197874d085e242c09642ed8de2123c2748864858b1d2c3c782230e9e1d341628a4114a2286c53e8a2f060613ac151875b0c06237c3fb89ed11da20d4176887d15d62812176c22314a229d4175c54f117d0b9e078887d0af90b163c6805c8587171429e42b7831a325a14bc32b065e13a42c58b86850f17f454e42758b96004a136c4eb085632ba135c42f0e99088e3a482230f1d099e2788a9284930a7c1eb42458a96002c27686d7065908ee2238998846328a47428a768447169409dc55d027507fe18786328277139c0b085f9027614720fec2ab067e2b3423f847d058507ee7598a8283f329bc5148a77142a296415185fd167d07d62238e6e83e7056c33641f1886e01aa0abc6b511d639da03bc15700ed075e03381b780d201820d4c74914f90216042897c822719ec005854b0d0e044c34441a5865613ac33d800b0a961f743fc8d2711a222841d78689065a16242f14177891e1f14378412d825605942d98ec081570e843bd80ab1216083c4668e4682571f7c2d2832b0b3a160c30186e10106139c095874f0a5208a42a586f105b202ac2d985b7065e155c6378f508257020c29487df0dc2180c2ce85a5065613ac11485830cf6002c3fc8851119e391c3a7867b00161a1c23f854b0de20e8405582130b7a0692041c3e10ebe1c1c370867b0016180c00e84e70ab204b404186bd092605ac190817b17ca15a432a822d0b66151c2ab832b065e13a445c844d0256219c3cd8893118224445c381c50cc504ae33d800b0106124c0bd822d065605ac2b48557065e13a42a384e717ca16cc35e86c31dd60074301874f0de205dc14e8325063a04ac7164083803a156471d87711d8600d4041832506a21bc46c18320825b0074023855909ce1b843b9867b0016180c2a585830b3a16943ef8f4f0ace0cac11482930d8a3784275872b006a193c19081a90bd206dc382825104e6093c0c68ae111662cac5718ad10fee2d8c64f86871c8e046c20c812c836f0c8419584eb0dc219ec00586030a9612d4268846f08461f644bf8cfb082222cc5958ae315a2071464f8e47025b04b40c441a9865613ac273867b0016152c205839b1752004c26385470aae0cbc0d485b70de21dec69382ab0552242c40a86b301b106a619784e707360eec1e0856b091e1ad41ba863b01be15646bc83051136212c0e382e4834b1bc4276800b0d120844343854b065a11f40448357194200f20cfc375069e0474239415f8b3604446eb82930d6e0a3c20741318cea081208bcdc900f9027e04f8a0481e303c46c982fb064904562ad822481e3364c24740d38cb2195c2ac40b5855a0c4c3e0404f8eaa28b200bc66f0aba366a005c00b0686089c1d1801719520caa00bc4ed001611a434a86970686089c1d1804f0a961a3c00b832f0e921ad43a7874d0de21e3c38580b5064a38ec162849c816b16dc36b860309d20a7477a87f91a4e1134450870f0b12042c66d4017802e11542e6807081070c5c18885291c760c9202bc5831ab6167200bc00b0686089c1d1804f0d1e005c3a484fb09da114c02b86030aae111c35a864f16c623043c7874d0e9e13ac3788c6f184a075419240578aae18bc21f878f0e9a37d43a787df0b5631bc36481a9022e034c05a40178d1e013c0058343044e155c00b855900ae0e8c3a486b500fe13b423486970a96180c078874d0e9e13ac378853d0b6600e41288083077e0c9414e82391a4e1f741ae8337075e234429740838aae14f401c854105ce09ac0418df9081903c6005896881073214175897504d610e411a840680af002c027822707461d242aa878e802f19bc0d2854117da) (q (ReplayFast.packedGroup 6 0x13ac30187f90e66069407f88cf107e16ec2de82130422083c122867103b631aa03ac74b00ea155c087407580ae07e419583010e921ad4276878700fe002c190832508d2152c078848f053609ac42188c101921e8c1db8cb90e9a13ac07f87f919f638544678429045e046c4c5814d00ea097469341f98602015c3a486b500fe002c19080510b4a1544623851b08462e342d684471bea0f6c34c40ef812e282a02bc74900ad012e21d804a815f0c544fa405780ae02bc0778ca9031503be057805701de062e2a78a5081df02bc53a8a8300ae151c614874f01de27b40c58267140a21ac30085c303320a2445e418b815e286c07789ed185216943a58a8300ae151c28d84230bba22cc571857e81df01440578c290b4a1d2c5418a750cba015c2a3854d14be147428d81030b5a108c6fa85dd07b622cc34c8ae3176102be0578057195203ba057c74b00ae02bc077410f83f20144191810f0bde16a40c58d970aa907e602880cd0071043e028832309b613840fc40d780a20e1c72980cd0fbe00e471d89230bdd02be057805701ae1eb413380510b4a151c0878c470a36399c211843d1bea1a3c1ed8699088e1e2c5c68a6e83f70c6c3e040d780ae02bc2a3805101ae31bc63d80cd002507e62aa818a815f1d2c02b80af01df1e2c45540af8e9e03bc02b854701ae169428d8423188e02dc618830100a2040c2d68df507b61b3c34c824b048e117c22e8207037a1e2c0fd8a6f015e2302081c5a5020506ce0208080821f1e2c546410380a20e1c1948e830fc1035e3c58a8d00ad02be50a89ff053622d431f82fb0c39015e0fc81030e961d3c3a6805714a22a0c53e8a2f09d6195c30180af00da281424588eb1e7d02be301865714360a8c658886713da23b408780f10e75015e081874b0e9a1d3c0fc80d700da015c3c58a4b14ee28a44ff89e709d60a7405a880080af01b43a5874d0e9e38943c580510646399c4a78a4b14ee27fc05784eb0c061f74401886711a22d2c48583150186080c3ae805705dd05262db8d791aee1dea036c10f00d9035e081874b0e9a1d3c0fc814909d6035c077810f01e233fc712878b1cce285453b8e450756180c42182e11a4e03542d98b30821f01441c3823681df38943c58a1514ee130c4f340d78e9a07e43a5874f029213ac733878b142a296453b8a2905460eac07740ad854613ac08780d7017602b2036c051070e127418e81b307de05ec03641038e96040a0a4c78b1495040e0fc8149020629445418a7514fa17f41bf8287140a0c5445f814505d90a1e34885fd14a2256c02883870e9a1d3c24e831d09d628bc0c68287116622ec3fb8b4b05561bfc2c4811e8207040c3c58a6e82071e2c0a481f9149629dc2fe8301062e27fc18a814502050c5e028874d1a02127418e84eb016e063405787dd10062ae45a5861f00ae1a3c71d414983f2052453a8a7d143629443a6874f09d628bc15188df11da242445f41498f1629bc50a81f914961d343a784eb145205244768309117d0c4e59e88b500a20e1c43386ff0592160c0c68ecd1c750bb6475848b1e75040e0288a4b13fe29dc081858305da02bc19187ad10b1040e02885fd05da02bc14e832314521eb408189e706f623b40cc8771116a3b32181c4eb18090bb62fe823581860dca0fccca903f201443a585a50e9e0bb42a88c6f0a36108c18785ad18f608d46fa86cf0aaa004c12380cd080e0c0c17a810311da22d43c585dc861f154462385a500a238ec24e80cb00823c72181c7ad14de29dc51489ff0bfa0a7418a89e70206310c47642ed8e9a1d2c2d2874f05da0c0461883030aba1e2c614886b14be29d4278869119ce33ea181c74b186207e43a6874f1506253c5378a771452296427880f485db07e4133c0510b4a38ec24e824b074907e665485a503f2154428d84230e96099c078830306020bb2181c5a50e9e33fc07885510a36108c62380b714de0c0439d88ed116a18fc6de82fb92860bbe3478ac684cf16940fc85510a36108c028874b1c761a3c02080810f5a304c13382ed8f160f3c2ee42678f5a29bc53b89e70bfa187456484aa83f332a43a58c3106021d343a781f90f020bb4133878b1211099e0fc878b04ce297a176c2a30f16286a0fcca1506122a0c50a8a29075607e207fc0ff0d110ad65f988668447111c7244125863e0b2c0928e9482fb174c6b2827f19c505c65da861e824b02dc0c6850b16862b82013c603004d02862fe88ed11d62cf442a886703ca11e4136850b0aea0aac5fc85e7024a043434e80a10dca1ce2028c74900a1055627588b5167a233443382870d0e1a2415582a9031a083c35982cd0b122afa0a4ca77142a17f46a940a7897e029a095c8f11582184443980070e3102ae22587390d560844372887f0935009e476886711e22b0447581710efa2d544d240258bfa1a740cb861e8047009c0118025164224aa054c597127d01463a580510d6a13b43c7812b04460cac294874f0de21ecc3a680a90b6616dc760832e815313ac27686030742002c2a580ab1a4e1dec2c482a90556242c466811280e322d459e8867056a188a028c74b044601c4528874d09d61d3c5178a7d148201444358a0506a6180c3fb883517b101463c7817d00e2088c528854f00e229d45208b51044601c4528878f14fa29d43a782ed0e9a13ac51786530bfa) (ReplayFast.packedGroup 6 0x8c3a6874b003a015c3a78749006e00945368a4714ea28940508a1103e6022a050c54f13c60c6c275894705460eac49c873b11da23ac5aa80ad18822cac54f86ab04422f0465c81c30cd9022e0288e3b02d63bac00e849d063a0284037c91b0116144a01bc051070e16947328eeb0d8611b2012c0230e96015c3a7874d003a01bc49c8037182600944f289dd13b2275c2fe84eb0a9e35f201bc05103e602840b58e3a804b00740118057127201443a5874f0e9a03bc5138a1f126617f4275854f095623b445a8b3d0626009418e8a0716aa1df404b82c5006d03be011874b0e921d3407a85830fbe07cc11481bf01de13ac0d48a48837f06fc2a78a48837f153c0d4ca510986282a077c4ab11da23ac4798b3d08f22e7463a80ef1492284c056809681df12ac4798b9d18ea23b459e8d871e460aac07740f5803a008c02b806f127201443a487070e9a1d2c1f08e3b0d1e05ac249817b014206a425580f511da23ac39684eb116a2a7c30f893b1492294450581bf03be2f020d4c5471a1903d601180570926048c347801d12721d2c25588ed11d622d40d440a180a20e1c0e4856d078600e41b3406f81420c6c03740a18e9a0c0c2c5874b0e9e1d2400e89ed13ca249c4ec89df0bfa16dc3d880f513ad01be011858b0e921d3c3a6874b095623ac0f281cf0b0607cc0378a07145e288406f8d7880df162c25588f3173a31d418180a11b0e29f452b85b700dd028618182a31132282c50d8a130b6e02820f9c5ab00a20074680831d005b3b944bb8f0d0059073e011805100ae162c25588eb03ca23b4330874d06061d2c3a78e3b092605ec47085b3039e289c50f85c90bfa0c7418941cf80ae008c0288e3b0926048c347858b095623b445a88eb0cc21d34181874b003a06a623c81db00a21cbc15182ab0c3e18740c681970f561274505402380461d2c0d4832506421e1c2d2874f0de20a7400e855903321d2c005874d0622073c278832f1a42195405b8818839f0a74399848b107e22cc15e8ce10c4506a6011805700a216940d480510b4a3bac3b8838b00c106a6249817b0459008e3a58022828b2d045c940238046015c190832b064a1e1c0a241898916234a0a2c05708d213b40a2801d0ab2170c459848b0311008e3a5802301071d2404186b48047008c3a641958bfa1cec47688b50c7e33e41738c248047007401181a9032a1d244f641a980463b3a0cac023003a065405a8f65035219840ca854f0515065603c8a048047007401182d301e206544f189e513aa27742fe829b09d606ee2a78234832b008c0ca8a6d09861d3c5124195804606ec3a7819483770b4c0788a4913fa12dc2a7863f11da12aa0cac2d319fe03c40ca81cf0986287a0cac9f513e213ac2a78f22804700740fd802313c6279449389d513ba17f4275854f01860dcc14e8182804700740fd874f004629b452489fd144e19842a78199053a1cec57b8b9280471d3c00e81fb004627ec5238a2509d6153c14e81da80030a74061854f09d6216439d85890b0a23b459e863f1882143462782bd00020652011c01d03f6011c383805107c2198401185470a9e24ec4fa8a1f1a360a740dd84f909ee07cc45988bd026a03e441f86fb189e0af441880fb04a907ce14e85fd0c42187c211869b18ce10b4223886d16c619cc464821303821f5a0ddca1f053a17f415a87f7118222cc5b18621088e108c63340238bfa1984028801d095623b447588b5167a18fc012802303e627d44f884eb1636361c23c82ab058a025c2c185891dd6190430887ab0d6606ec35584110836111c0fe89ef04ce27da0fec8eb03ca17f42db8d450ede07f2133c4e700a2155c7608541007203445a48e6a83e7198425588ed116a009431f85fd03320a2c310861f143e1a6c14e8aab188221bc32041bf875623b447888eb116a2dc45958a9f004a088406dc4f709f20a8c11782df05c2070c0df80db03e508be1d483a70efe0fac76b86c6840f123c2758d5e83b724e46188a92839f13ac0cc86610bfa2abc14541c980a20c7424e8387003a0efc20382930115052627687b30c06069203ac4eb100101be0e78a12803b014400e8057039201d402b832f03b60cac274874b09da01fc037807500ae0cbc301874f0e9a16dc0bb406f80ae01440a4806f064a1d2c03f84ed03b601d419786030e9a16dc3a786f1053a06920edc0170291073e1d588328293015c0e480570e96052402881db06460b4c19085fb060201d419781dd0e9a13c42db874f0de2073c19283871ca607e660b8060839f13b400584690db60a746128ceb01fe349c460844d042608441d781ce8293015c19084690db61d2c27681db0bf60c043a786f102921d320e7c1cf0ea5052603a832f065613a40288323064216dc0d2829d064a162c1898893121605220edc0570392015c3a584ed064201d4197805708d21b5c2fd874d09e216dc3a78176829b16dc39a407580a2007403a410f831a06f4098408380a2020c276410396fa004a06bc179078a1032064c389081501d60288075070e035c11b80c881af154408140c980ea0c0402b874b0f0e0c843a486b50e9a01fc276800b08d21494195874f09d61bc42ab80d705b205dc67d80ff19d616ec2de8f330422260203ac05708d2077419287490d6a01d4306874b0e9e1d3400584ed00fe1bc414e8ca90656))) (q (ReplayFast.packedGroup 6 0xcac2fd80c30d6a007414d848f0e620cac1d1858b0192143c4458ab90c421e24294800b0d1e06340cc806f0ab10086015832106560c9401085fb01860074016846109d60e8c6658d6c805b0a74469402180560cac19283210d6a008417a80f1005a010c27484eb065e155c63782c3006e114c22a80d100260c3464283c30a51010e07882f506560c94021801d0bf61fdc41a83a30caa15640618ccd0c321e2415f852906a20d7c14a840707761bc2021c01d07460cac2fd87f7106a23ec459886711820c940618ccd00860da45e5800480870bd42fd83110ab219d45768ba5052a1a3c36a861f0dba0252016c01d06560e8c398829d053e0a8415882b3055e010c01686a910ae01c203dc30d0a5101c623986f0805b007432a85590bf60e8c016868f15da1582016c02d12021d9c2c887ab168900b642e88890c4600b42854043803a0a7437882b305620a8414f87310bf60cac1d18b4700861eac354879511762d2c6b684728087007439882b105660e8c2c8850b11162ae4570868f0ac22bb4017c3110ab1008600e802b064217ec19583250746010c01086a906de066c15c883b106a20e455c87f71202188c280876680430074021802b06420cac05786550ab21ad427385fb064a0e8c2a585610f122bb45d286d5018601c42ab80c500f613ac2e28ec10bee160c088816f0d6e13b4017883b107a23445a58b9d15a614440838497004100be0618b93005e186438c85110f7a223c0228d3c80f7030c3fb8ccd106a18645c94071803a0cac06183a30a960cbc27488670fee040c3f48893110a03f431380210ffa0a5c72d4043803a00ac190832b015e19542ac864f0bf60c941d18731053a0a6c378848f0ac22bb414a83bb06460e64203840d00d20d440b780c300f6010c2a281070b221fa4038863f18b101c600e829f05421eac14d848f053a1bc4398855915da0a541dd83230d1e0e642068071092a05bc3f480c30042041a057c01d064a0c841d180bd015e158406280f50d520dbc0cd82b9166e2b82062c01d0aae139c1d183710b22031408182bb09d620e42e289011d8217dc3b381110d1e002c149828e81eb00742ab852509ce17ec1d1854b01ea13ac2e28ec10bee160c0b780c3020233e401787e9118220ec0838ab91d8e189c0108875000d040627787190f5618442888b431d8d02be00e8321064a17ec1d18731053e0a842b080c3015e04043d580ed0d520dbc1608b370f2904061b885910202142a064c5830b0e022a057c0af0a1902f600e85fb07460cbc274856101921fdc4598885106a02f408187950d5203d2081c3710b22031467940f58bf61fdc4428835017a22cc3ca80f50ec6268205ec0bd18d21d9415d40f58bf61fdc45987950f561d840ec40c9803a17ec1d1854b053e0a840648429049203d402a86a906de066c3ca8d03117a240441f8eb50ecd03d621584290c820a1407a83710b2204064478889107e2404160861b0ecd03d632082851025032627480c3194e02be43d888b0d1e2ae4576862103321562015c01d0056291c52789f5015e01b4528875107e21d5450f829d06be1e4c47489dd011e28c2036c01d0f0a293a015c01d005629cc03684610ea20fc461880ef00f2161c27587f912021d9c1af80c881df01e414e80c98eaa2892015c65300da00ac230858709d6216403c402b80da118427580790ca600ac2e78ec10b062162015c01d00da00ac3a88c3108c213ac03c88490e7602d6475848b009d00ae00e80790056023c05a406d803a01b4056ca73013f1e1453a408b8b8a3b02036c083011600742ab84e700da2a2418a854f018622fc47688f3167a2e746b685c5006e17dc06a816f020101b63c2801d0aae0c542a786530ac2027c050858300da2162050c55709ce3b042fc84d50071027e00e88bf11e22b042fd865312ae111453d8447032a060c161408b803a162c0458a8917c2194c2fd8315018621640dd88bf0b220a8447687651a1e18fc07682c081171e1400e858b12ae396452e83150186194c2fd88bf03761e9c47688f111d623cc14f82a1167a2b040f28b9d154a3b6c5c384290412092436387ff0f7e1e340228cc7020d020e00e809e80ff1e14502406f852a0c8c06b81310dea074c081406d89d60c1a02bc7f7116620d4688862280a3122c78b40378b8a14fa01ac379019100b62c887aa804700745448a7513da29f40cc8e7e803b008c01a838f003a00b402b874b09da1564234874f00da0b643a68207065500d60118ca9005a015c192803500ae1d2c3a486b500fe11a43ef82290b061d3419584eb0e9e1bc414e87490d6a1d2c276801d0ab200dc19785570292034c36f8ef4806f0c44378829d065613b42a585b7028a34240d2818f110a182441687450112336a01ac02d00ae0c94011874d00ae0cac275874f0de20a743a486b50e9613b4234803507ce048c0a486030b7a1fe44678244806b0cac00e85590e9a13ac3a786f10e9613b43b883510c0608e2012c0c3004900b601180510d7a00d2012c6030eb9008e00e80230e9600942ac84ed006e11a43a486b5005a1d3c378806f091e0b641d583050df901be02885a51c760074187849d063a092c037402d804a00dc3a5801d08d21d3427685590e9e0cac37884eb005a32c4247402d804600dc028801d1a020c743f6817b005900de3a58083004b) (q (ReplayFast.packedGroup 6 0x1fdc14d829f0a9a351445f87c311da111c45a855d0311042600e801500422a243778561028a034400e8a5d0212153445f88eb03ca2fec1834145803a15843778015004205ac4608ac1116a23c448788bf0a8e153452e808b028a09445d28c110311051646688b509f6007453d8a891c7217ec5d28aed031237842688ca50d1e05146de811b0d0e0b54438416b803a29ec5448e390ac21bbc32980150042111422381090aa205ac0c28183121a21740c4c4e715da094c347825a830b154412880bc8307194c04a81bd028a111c2a8818309ce2bb4129868f084636f4776811a8307149432985fb05aa21e4094caed0252113c34788b308fe118a0b5c5510585051600e85bd0ef60e6c1d987eb143104a65768f331735042600e84470bf6194c0108a5d0aba139c57682530d1e108c2a6861d159222fa068c0a10053372c57640198aba2e9473e86f4802b00740108939002a006401486ef0ac21e144f685fb01a2230447688bf0a8e153452f81010daa1bd45598c6f143503463c289ed033222d431f885500b622444d18c7f145e1d843b186a708e60ae45d18731053e0a846bf82e880ff1bd4391872509be00aa014c07f0029008e2d989308033007400a8939004230c41f8807f0dde15843c287930f2229f44f680230052066445988bd15c62a7c07c883f1a96153452f801904b2286c79c829b038e2ad455981530572079c11986e307d500665178ae304b220b4568854712b635fc4e7801905720af43fb80fb03d60704045836f04aa056c418408b8b32022a00ccc6f18f6004c14683bb0e620a7c00c84951b863b9c0bd806b04360d3c0848473190e1ea408e85b301a22cc200cc1290b3236941148018825324c468685c502f60064114836f058202dc4ca85228033184435988211e29005600e8021140626bc54486ef0ac2006400a40a5814236942d186b70526029414788e50de9006600e878b00321d645164019803a19ec4f58019108623b417e88bf1432151c2a68a5d024731bc37a81018142372c052c4e70a2a028200cc01d12ae22d431f889118fe313c5d9849f06ba1ab200ac01d15121e2c3c685610dde26bc5018939004238e40528a2d0202154400a88c11216111472a8095088e06f429e80390ca20a3405888cb0251005600e80a5020215445168a7b151238e44f58957127213ec45a863f119a224463f88ef0d1e1a6c211801505360a7c50c83bb18de011c4ce84e718f6319c208841500262b3412880b30032085417988290a7603443258931131e048c2cc8377023a0d3a080c01d14f62a2471c89eb127229740a0801d12ae13ec45a863f11221a6c00a8101158223c4081410191522672052c01d14f62a2471c85fb13d6255c49c829d020215440528817118223b412c8445193e22fc22382c3008e319c2118e751a7e22cc45e80fb091620fc0f7815b189e03d64188282814b0a742fd88b50c7e30944488c7f11de2ecc15e84170d360d7405280f48203007453d895714ba04040a0c8ed0207153445f4101853a17ec45a863f1ec2309444888ef176613d434d835d01eb19040c286aa81db277c5108a5711fe2cdc01440b5803a02d205ec0390a79015e2db83cc806b05ec01a402b851a004a010c01d004200ac1d18321064a0cac23486a30d9611842fd84eb0b0e00b43aa84cb0de1010e3aa8840806f1e1c0c4402b803a00840158f25149d00ae00e8021005629cc017c79114dd00ae0158079062a0084015846109d601e401785870f22007403c87770eaa38cc1188e4f1e2d00be00e85fb08c213ac3aa8a2d053a06ea015c01d0dde008601b802b064a01ec01b802b064a00bc01b80f105ea00842a3867515da2e9414a858b015e035c0dc824b0dea26ac2ff80930aa900de010802b06560c9419080370086156400e83250ea200b400583a30656118427585fb011e0da4695800480871d44016800b08c213ac2fd819900ad00de010802b064217ec1958325006e010c32a8559018a2bb405e868f09fe186402b40c5803a158205ec01d00560c8432a85590042151c2fd832b064a0e8c576868f0b16030c05e818d015e123c06284eb09fa03241af807081930aec3f98766818b00741958325018617ec1d187f71c2a22143b2850e815f0a545d2832301ae02bc09840bd857a2cdc31140af83a6329401c8d968087007401b84e700561ad40108547064217ec19583250746010c21184ff0a0a219c3fb88c1106a1e2415e8529033215645d2823b04a5010e00e8037005600842a3832106560c942c580c31a7e15642b085fb15da2e9434786d519f62e342758447058500de00e80210a8e00ac195832506420e8c2a5829d05360a84378848f006e193c32a8559008610a421585050c2a1864037852906d200143f98364808700ac1908021006e19542ac864f064a0a6c247829d0de21cc435a8043003a151c19583250746162c061806f06d2001448088890192143a037c3bb15da2e9414a83230fd6014c06b80931949010e00e86550ab20e8c3478aed028100de1928037003a010c19585050746162c057806f0ac102be150829f15c222f441f82c11afe0dbc3d5406f8536123c21182a1033203b42ac81230cea2bb45d280cd11ae1c743824043853a1bc43ac800a806f007419287310bf60cac1d180c3006e187445d8b4b0a1e03242c54037864a) (ReplayFast.packedGroup 6 0x1bc402d890b174a0c8c14a80d70dea13b42ae8029012601c665280ea80df15740374019818a005435a81cf00e20f841928321030a152c01085fb0032002c27687b3017a15640cc8eb7116622f45958ae315a20794416883f132e2d8c5818b33193e046c723868715ce06f4223848f041a11fc37880b1065e16dc278877b18be03cc1248077029e20942ba822b0eca05c407d82c081630eec2a8853d00721944058819a817b005435a80190f6613b40058321039e01c41928021017a0cbc2db84f102461bc40c9848f0aba19d40374123802a0cbc27885b70f6613b400583210bf60c942a5829d051e39a407f8583100e178a05ec0150d6a00643d984ed0016073c19280210aa2048c37880bd091e0a6c0b48da50b4e0a542738aed0cea0484018839b07122b142e681bd1be20812018c24106ee3c3c2f0803082d309cc01040bd817a0eec0b48457001d09ce2a88295174a2bb433a8ec1012600e41c48273033601046e1419b869e320c6904193853617ec62f8d2701fe1f740cd819307660974468811a824700842a88015064217ec192818500b60d7c460890b028a00a42118583152a25fa014cec109ce2e9433a85b30072154c0b28279050d006600a83210bf61ad40e78071030a0c9401080190ab200a419784f102461d64378422d8aba139c1168e7d126205ec0238565099e1c744b3828882470a7458e88fe805300a405286f0805315442ac83210bf606141af82f90246123a00cc1cf004200a400c802080e30054183800b064a0c840c2828b0ab2066444888bd107e2b9c038428b860e005414580210b3201c4147c295002a0cbc2768325030a008402d88431182265c0de855d0cea024c0758e9b091d0a2e045802081d70a54191855502620bc420380d701d636e2144c55d1262139c1168e7d133605ec37a804711aa395a143c00f091d05a661f80cd185d007600e8168850b00742d84283803a0f4213fc01d1ce500ee00e803a84d700744624267803a36d212dc01d1395096600e877684ab00744514251803a3d1a11dc01d1cb108e600e8ad6846b007460e4233803a2492118c01d0731088600e8e74843700747304215803a1d02103c01d1b6107f600e884883f7007442041f3803a38320f7c01d1045079e00e871483bf007475741d3803a38e20e7c01d0ddd072600e86ca8387007472a41c1803a38ca0ddc01d1ca106e600e8aa48353007468f41a5803a255a0cac01d14f5063e00e8a18830b00741d14183803a28fa0b5c01d1405055e00e8a4e828300745404109803a2a22081c01d14b903be00e839681db007436940ad803a29ca04dc01d13d500be00e8a2c802b007400a8a73005e007400a8a7303ee005404d8751186203bc056867708c22954278886711da22b439d40ad803a026c3a88c31002a27ec53980210eaa289402d88431182173c2a88b5f0a7a035422380ad0daa19dc32240ad8f06221c1cd882f1421026e00e80150159010e5768dcb003100c61a78c010a7d005600e809b0e2a026c010801500f2194c07680310086173c2a88b5f0a7a1d5406a84470206210c4608827109a06f436a87910f6a1e0c50a839b105d040e02d87911451010e076809b020603b400a809b003a01e402d80428063007407680150136194c3a8875510821e4401889e6820723b445f8791151903b600e80150136008403c8653009e03b42e787510aa22d7c29e8e331396111c5c684230a3e247466c40ed803a17ec2308a5d09e2219c0a0404f803a0a74027409b8042005403c8653013603b408485cf0aa21d5429e84470206230442686d50f261e0c02e827f09be216a084c0790eaa040c47688bf0f261534519410380b638da076c01d013600543a8802100f2194c53d8a3f01da040c2e7855116be1d5406a8a2d053a0d4c0848843133e286409acc6f04bd04262a888b50c7e0aec05b851f064e108c148897f0d1e24a2081c01d0bf6118452e84f1016a040a076c01d147e1d4453d89570bf6194c03c846113d603b439884f109ee297446285cf0eaa14f45168447188623dc1a98c51118220d434d869d109a0fa409a87790cfe0d2a076c01d13d628fc03c8dc7009d026e00a802100f2026c047875107e2194c08488c111da22fc2a380ed0253173c29e8447109a1b543c18df7002103b63a881290eaa03b2094c141021322d402d88910eaa276204dc015011e007400a875114f6008403c865313d6026c46088ed117e151c2a68a5d0b9e2d7c3aa853d01aa28b4223895d1cc6286436a8886813700744f588b511221a3c3354015803a1bbc00e856101360c1c0848a0501360054010812901a2297a094c54d117e23ac2fd829509e21fdc14d8a1b0646035c37a8ba482131e14084409b8042026c0458021013604243c2865314fa28141f88c31002a055c460801d004215442928a7d140a256c1f88ba515da051436a8423087a19144c386d3116622f4114824b15a220fc057811b15a6286c094847b053621d45ff862682af1544329895b116a23345708701031a064c5d280af0daa286c569829b08f618fc46f8bff0d8102f62a880cd017905162738ba516f2094a04dc1090f0a29f450283f1186200540108a5f028a0504010859907e222d46de8423003a00842ae84e7174a2bb4129852309a2347c04d8458828b194c0ab81e515a22b8c0ee84f10236))))) (q (q (q (ReplayFast.packedGroup 6 0x1e401684610032180c03f832f09e21fdc47d84d9000901fe0128751009e13b40c2807706d2002c03c802d08c21d5405c81390b0e01fc19540b9804a118403b804f0eaa173c03f80eb0171013e064802500ee01e43a884610032048c0c18103032a013c278860311be1fdc421883509b207f40ab8801013600ec40f83e30435048e0648077004a01e4230807f0b161d5409140c9804a01e403b813503061d5401783530ea20654230860300fe055c27580c8826b009403b82db004a1d542e7807908c201fc07581238f2628c43688a1c81d7151c09a40bd88c2040c0ca84f10c0602d203bc02500f202f4091819b065e123c23084f10ea213b401688df108603ac03b419b824602f401280790336040c0c7846109e2013c3a8819511be210c04780eb0135066e09180bd004a01e43a8846100fe06bc2c583030372180c0cd81bb0536200440189dd01862d2c2c38d588377282c5b989d6833728340cd89de837329245b989e4835f023c012419b85362002091c123004a0064079c46109ce03cc1ca8afd02f60a0a0ccc5cf1b5a151c29e814f097104e60c2876711f60fa448188d10de2123c2a5860302361e5c39e84f909ee1dfc3638213069615c43454123931a006205ec02500f211843aa807f017a048c0c2832f005a1bc4195835f1e31048e012846100fe02f418187510eaa01e4091802f03fa065414e88010052026a091c46106061d443aa80290b16048c14e86d1149220044ee4123943e2dcc4ec40bd804a0f1c0a7823e8173061437883250da20caa012c0c50172009405e812300fe0cac35a83250b16030c3ac81851ada221456884eb0a9613b400587b30c06215c3fb868706de0dc414f8138817302e4062419388262b6205cc025017a006405c8a050246297c0c981af13da196c278810909b22d64528419394be13c4084866709b200dc5288a7d0b0e180c19e8859110a196c3fb89ed0536013414a8a1b1b860eec2354123804a02f401a80188173048c05c41718ba205e42a880910be633dc4724169888e358a091c025017a0064273866709b21e1401a810303fa16dc09186b115da0ed404d86d50cb61cec47688eb167a25242238e49084606e2091c019006a040c2db84d903fa055c27581a503a60654091809b0cb6200439d821d11e223ac226844b15822cac0f2820905021dea091c04d15da0a546e182dd02f6103c2058323073606ea01ac14f0246011c079855709b2199c2738475083a11541418013051a00d2091c0f30aae13640268295174a0a0c0bd84c7006900960628123004a02f43788185064a0d7c14e801909b2053c1958f19065d048e0628025017a00640918109140a28bc435835f021213640a78a511e32297a091c1230171053e0bc84e701f5048e01280bd0032048c26c878502f2139c07d81030b6e0a740b4835b06ba05e427380fb020607f43f38157034a053c33d86b101862bb404d865b0f4e1cec2c288ed11d6184431f885503ca204459487451612120a0b4c17909ce03ec081866702ae053c358885f111903ee2e885570bed009601286f1003202f4192818506be0a7435a866709b20cac2c380c5006e13b400587b30292180c3d740258032136405e80fb140a28bc52884eb018a04241af84d914a2199c01b802481f7006407d8583017a1e140b5802f018a13640ab84eb0cce00dc0ca86030916221442c8737114d03ee06280fb0032136433380bd006e020c0a7c58b029e042451786d114a1053e2c5830302460a743c281a50206055c0e981950b6e030c3018ddd0eba1fe4693844d06ba0d6c45085b50e1d048e3c2802e81f7006406280f38aae139c68685ef02f600e416e828d039903ae14d830a817b11cc03f8019017a281451780c514a204241af80b1017e2f84012c02514f902f603f8019017a0c9419586f1018a06141af80b1017e0cbc27684e900490326061875c817b02f403f80c500321e140d2816b02ae08ec01781fd053a02fc0e981950c06122c3ee8885106a23ac4688c550e76196c04d8aed0d1e1a24343820f040e12642ca40bf8cce139c3588037039a05e42e58293022217d205ec0c5003202c62e28ec10162167c16e40b98f0a05aa058c5c51d820734149811080ff136400c404982a2155420640378d6201fa00cc0150032234c00a8185016214a400c87510f0e0c9401684610042016c4218037091e181c1ce80d516be2cfc1974037802a0614192832100321d4410a80490ab202c41b480210ea2085423081850cea139c2ae8bc910b6359419785ef09e2160c01b8f168163005400c8751042a0c94190804900ef023c2ac4049805a0614474835f11a500a61e387cf0dee012200cc0190c9e005435a8325064206142a580210bf619542ac80c5174a2bb436a868f0052123c14d80770de2010c27684731bc202c42c18da5045202e41b880bd065e16dc2788b3f0ff20ecc1d888a10f7215ca05ecda50aba00c463d838881731d9c0648901120602e405f883911a20ae43a18ad281630a54273855d04e617bc049856480ef0c9414d8aed0d1e2e9436a818500b60d7c1d5884312161dec55b85b3065e24c404580d10b061ebc276402995da1a3c5d286d5052a005419085fb064a0614010832300de035c37886f5053a016c1af84ed121600a42c1859900a61ebc4974029802a0614192802100de) (ReplayFast.packedGroup 6 0xd840ba80450ece141c083407b8c22164404b407988521524001867119a60e040a580c1008a268c3d540218002073c2b6831d0f0a29d432985fb145e001c52f895b0a9a1cec47688eb11e622d447e81e5173a01e427880211612219c23c83f114fa261c1558ae1031a38ac71682cd06a2168c05b87670702163408f86e50006008c44f40798f0a29d4329800714be153439d88ed116a166418389870846038a03bc0010aba0392037c55d0b710086000831d182e15b438e802101ae3c1a010c295052636941164007800e01bc06281cf004200bc0568157031e17ec15182eb11da2f440c7810911d62a7c17e809b00020ca42e28ec115da01c649e8110804301bc003878514a228bc53a8a1b0bf60a8c17588ed17a21e14517806f14360a8c53a8653000e29440e780c511d62a7c0388ab513da29d42fd8a2f14360a8c4768867029e00841ef8ba480e329d42fd8a5111da0a8c4338653073600860008a750bf623b445a8ec711fa17144ad852500423b042c181110ece08a47708363025627b2010c0010b8a0fc42ab84e7029e02842fb80210806057a037c001000e01bc05681570ca603140e7856d0a9e1cec47688b500e236f45708423031a155c0a780af03aa3712038c0ad0032000447684eb0d1e0c742b685fb0aae053c57681d5008e11bc2118ae480df031404f800700de073c3c28a5112b628bc2a7873b11da23c447588b5167a2b0403889ed1346014c00c40718bf60a540288dbd0846155c0a2406f860224e402dc0cd029e1d5a029c54f09d6161c6b684790176025a028c0010ada0c7406b80218d1e3c1c1f840198002155c63781d50585001e0108939000e00bc08480ad013617ec00c818f05fa130c3c58847032a05040628ac11566013e36a81008033031402681ce800f000401089390aa2253429280c5039e1e4c3c287910032256c5178a7513da17ec0268a1b0546071c00388bf00c208a402887f51566013c25e88b3117a2a7c3fb80f905c603dc06d4051838e17ec46088c910ce03e442582e301ee07b40f5819102b62ad412b80f4809f286c53a85fb008e27b42a887f51566111c36a8c670202108c4c3400794360a8c53a85fb13da256c47688f111d618144338ac1153e13e43fa8ab3156a099425e83a90ce219b43638877000d01360008551129a31bc02685550786173431e8e4d094e168c0d38e2c809b00042b6831d0aa225341df8f7f00d2010425380b3007100860008551129a00b401080c5039e0ca414a80250cf204c40a782d6805b00040d681a31b4a07c2012c001052a0ca42a88ee3122e1f8c27285a3008222740bc863d0e4e32940984021818a00042a88c6f019a020401c80130b46135c2f740198b32171449881ce802b0ab4000c01903ce00640008469064a0614027801508c21d443aa822709da00b437886030dae0d7c010832f09e2122c39987f9100603fc47d882b119e083c1098767131602242c185870b1a0f94195824502261574220852302a602dc3e4402180020614192802101e200543aa86f106be00643a88227078e118402782f50b9e1e0c012804d1bfe15643da832b194a090c06184570fde215a027c02101e2000400c81c9004a15640c283250eaa1bc402d88c10ea213b42348301154e06f43da400f8b9e003a026c5cf0f0600645af85510a7a1344381850304de1f9466c402180421d5400a4021802a11840008021009a0cbc2788019064a0614378835f00a6089c27686030eba122c05b88fb0ece161c3ea832a809b118400c800108d20c940c287550ea21bc411384ed00b60d7c30188c1009a0cac275858700a10136026864f17d500860008015003211a4192802106420c0402788d280a71d4400a404f830a1a8c2fd8461053a016c1af88c1009a0cbc27887f919f61ccc4808423107e1d9c15d8583193501362e787510aa214f45d884ec8053087c1a740158032073a000c0290002040c00c81cf0282195c0b58259017a0c5473b40018032073c014816b0282195c2e7875103de180c00080f1031e013439d8547002a026c2bf81c70ac5005600c80290282195c00080f1039e1d440f78603009a1cec00a854f002e055a026c5cf08c205ac00c88f1016a2b04275823502d2055a000c0290032073c3a881ef0eaa07ec2e7846102d6050432b8315002a1834007809b000201340ab400f8aae003c29e40298032073c3c882550052279c32d805311da016c027405380320c5400a873b151a22ac026c8dd0a062d7c2d38cd88053006412a8791062a00540e7846100520134027c75503f5013618a86d1002e292a014c0171155009618d83110649006600c802500f200a40ff807a8053009403c801901e200a418887c0804b006407882f5009e0c94188830d0ab214a414a8025009a19a457682dd046205ec2aa8393081d009602780250d6a0c842fd8021064a006418685290622156414a832f0a96061407882f500862e94576855d0cea01bc2768881053a0d7c03880930b06166402984f10b6e0e6c35f407180320bd4078829501ae01c2012c04f018a0c9400c80f1062215640128325003203c4188855900ee0082027c04f010501de2a884e701a22bb400780af04a612bc12580ec809f0c5400c402589ce155c576800f015e18b4129400f88a611542aa800e8033013c0c2807706d200943a8800b09da)) (q (ReplayFast.packedGroup 6 0xc0c2c5873b11da23c44758b3d11fa2b0454f81e500e6014c04f860311be226415182a905562c3c6a28a0b13ae161c6ac8b330182029e33184251036380204fca1313ca295c151830a80a723b459e80730606027c51040118022014c041c65303ed014e003875100220fc4041805300b3016416d4053800e11842c5873b11da23ac45a8b3d11fa078c71b8793146e28c41288e0100a501662e7805881132ccc0974083800e004405380070022020c16d8011010623b445a81e3000e1d4461887070ee6022471b408391da22d40f188eb03ca23c45608083000e1d440088c3107e2000447e875108c2139c2ae885b129a01840b082290b061d9c3328793143a276c5198363166613c42a68d450f7203644334083800e004404180a78e761e4c2a68a330b9e2d7c12f84e702ba03ea041c0070ea20fc4618801111da22d447e81e3010502263c9804180822822041c0010e0e1dcc273855d1ef23594498898f1ea217dc2c181ad1d3e05743b381df16be1e4c11c8a1d008301145194011800e19dc008800700821cec0cc858a8083000400387510022020c09e8c3108c223b447588b5167a01040f180890606162c3fb8899013e0a8c50589d71346014a04fc8eb03ca281c5138a1f01c2009a044c00700ff00042e7813d09ce155c0a78afd1b5608fc1fc8e20808328945088d8f148d00fe2a8803e80230004003875118620fc423080831272004439d8547027a011c01f88ad008237ec151808900fe108c6de8cfb116613c454f892080ff00044a68061070619ac12584e700fe0f246b28df1059101fe000894d00c20e0c335824700fe102a044c001027a37ec1518547129a01841c182290cd6091c02383e10ea21c1c230839b081601fc2118dbd19f622cc45e84f109f213dc5688a9f01f224fc4ef8a57023608bc0e380f7178d01fe273851b08ee1784388878280831534510403f8002253409e85cf16be129c1c18293125a00fc11f8dab01d237c447c40118002020c49c80070ea230c41f8846111da23c447588b511fa23345608a9f03ca04f4044804102da36f42118011124213c423c87f705460aac50989d700fe1534599811b1346160c6a28671084e02161b187668023000409e85cf0aa2027c29e851f010a0042020c9390ea230c4020409f8b9e15441988b790a790106000839b008e04f446688b507c21d4423084e70aba19ac35280411bae24b411f809f0546219c27889df14aa071c5d08dbc813f11843b98a1313ae2834599811b0a9a35141dc4089800204f450389d91566071c36a8649088e02241cd801102321544795408988c20cc43c18a210b660f32041c08f000d01fe2ae8ce71ce1002609e8000800f03140e780010012042401780070a6e026c32d807f0106063c17e84c31096065447a873b006e07f2004c009039d018e0008adb016e153c6b64009800200243c28a2f000e14dc4f6807f14a213ac0418a1b0546022452f854900c6200436a827d14f902264f68a1b05462944275803714fa06fc400408380ce001a03fc4d9000d00260e780010f0a28bc003853713da196c03f8a1b0546002452880b114be2f842a4873b11da237c05f8a7c80ff012c0034073815224ea033c0010ada0c7429b8667008e01cc0338385019e3dfc21a855508a211c2039c0010a6e011c333856d05ba252c1da81cd087e0a342388c8b1821012e03c8072801300042cc830700960b740048e5d0356110c4318add1bae0a4c127821900fe137c00985cb1ae101fe66b812d0bdd0026025807f05ba020c0008443087618ac00440838002166431a8521123201f427284890c51012e000859902f60e1406581470a4226dc025407f8b1e000203cc001063a019c0bd859f1efe05442aa4073800214dc02383070cce15b416e894b039a0ed42cd843f051a050c25984c90e0900de333814f006d00ae0008537063a15b45ab85af138e25d407382850d6200dc37a862b0e4e1234015406580020c74032838509ba1ae414c40218002196c32b89d90a6e28a2004c07d19e9001e0628007004200bc08480ad0206194c004818f0a9a1eec74d40098002008405686530bf6001c0818109005e069418e807302ae08ec0fe873b11da23c44758b3d10aa23344338ac11656079423c82ab1db6073c2b6807900121aac36388830e2e01fc2db826d0ef61bb4370866d090604342bd407f8002040c2fd8edb034a1b1c38b800911061aac0fe823b0106057c03f408383a606543db8211093501fe2fd8edb034a2e1c33686ed038a098c3bd809b015616cc576819517ca1c7203cc44b11521dd464740738002008405686530bf6001c0818109005e073c2a6873b11e223ac56081e51db601542788bfb1af2157423c844b000616e40e2809a80ab000418e8c170b32157403080770a3a01a47114021800e1e143c8895b14be28bc53a85fb0ca6008450d80458546153406f873b11da23c4475886715822a7c0f284f509e62adc5e382610752072c2c987390c8a305437180a6804300043c28a750ca617ec517800714be073c2b6802117c229442a4873b11da23ac47e8d0f08f201142c180550d52380202ac86705562cf44ad8096808b194c2a4873b11d617ec23c895b085214d43fd87bd11da219c15586c703ca23c45608b0f116a3b1c4798b9d11fa2cf41f0807900e601ec02a89a30d52) (q (ReplayFast.packedGroup 6 0x1a400382f503f1024618d89e6807300e40e740898612063a042c31b013500e601c80c480eb0c6451b406580021574072894d03a2068c0308291026100e60008039000e0c6c04d8537015a17ec3298309031e0a54084802f034a0bd406b8aed174a1a3c36a86f5032a06a402081570a9e0194081823b010a08742db844b127a01ac24a80891126230448580751af1022646688df1c8e080c15582a9041e20543e540858bf601dc2df85c1007623044268095037a04c40c68c5f15c20aac15488b315a202aa01dc8b5157600ea03bc5fb11721134225803b11262304485853100eb0254366877a807722d446688670c3a1a1c15582a9022900e601d8038803700042b6855d003636942d183831efe38b456d8555034e1464793807c8037000449880770036266c46a8dd71c462b6a038c5c704e900ee003803b0109010e14a84e7174a19d42ae804300de12a404981b50bdd01be0008dd71dc618ec33c82791f150126000855d03662bb201dc0010a6e0a5403a800705ea014406b803b0f0a256c5178a5f14ea17ec27886530a9a01045288ba515da1b5437a8a7d03520124430849500f6224c4608d450c8a191c0de8131031a317c30f82ab055222cc39c8ad104221a22024c0b712ee3b946b68857013a22141b1811e808301bc000403b8002001c17a8aed00e2000403a8785052a001c17a80d7174a1bd453e86d515da14dc0288a5f14ea00ec5288be10a9a194c2fd8a2f12b601240208495095e129403d88c1028a191c2f281bd0b022fdc5a7407b967a233468788670d1210a415582a9041e19cc03d403b800e0bd401d40798bf623b447888b515822b840878648808301e4020407580ea00e60038785010d00760008047009a155c0a781d518ce00e400e84ad1bae0a0c0b38edc807300042ab814f03aa011c6338ec10c7a00e42aa8c851efe10c44ba4087863627b203ac00700ea0212012c001052a15444a6802d004a04c433c82d702f2024404040858f0a242203ac295000e0bd406b8065819a1d5a02ec00100f20a540248041090e160409b816315b60fd45b24041890a000201dc0010102168414a8675087a148428d803b058e082c098846503a201f424484208077000404085a1087a148408b8489019a1084228813f0aaa1014009401f8cce2fb2008c58d0109001e00f803b0206001c008802f0082079a010c001178a1d4401040418a9a118427881410cae01040c780df05461cec47688eb00ca219a020c0010282195c5e28751037a096c6fe82328077007c008802f000e079c00081410cae11843a8825b032a00ec0ab854f0e76017447882a31582063c4a08232807700043a885cf0aae2d7c2eb853d01aa07cc22383a50f0608d40348dff119202040ea884b0136063c0e38bc6803f004419c8791000e004401d8041008a28a452588ab142a0a8c00f4065953e07941fb401f80021184275875114ee180c40087f713ce22144b1801e808b000418e83c7178a2ab403285db03c22f5c4a5883701ae06c40c3843f19e2021c13b84591bf21e0a020c01106720044180803b000e01043c88011060200ec003846114de28a452588ab142a17ec2758d7c80830004230831d078e1d442ed81c1080e0d443c88a4b1156161c39d8b3b0ecd00ee0088339000200443c8894f00762eec0fd80070ee6005c2ae875113ce07bc3018073142a01040e38045108e296456085cf03ea14f2039c00100ca06dc4a54041945228544f382a3038e0c2c5e387cd14b100ee000800700220c0401d81fb0f2228542ae80410e762a342e78b5f0ea2253429e84a701aa29dc223806912ba02044f340418aba004418088ed116a078c4788ac1000e1dcc5378a29142a17ec022812914b100ee000831d078e305c2ed840707060182010c1bd04b608ca008c007002200bc020803b00e6026c32d81830ea2065430181a50e0e11843b984e700b2199c26c81030b162f8401080450e760aa4155818f11e223ac47a8ac103ca056459987390c92191429981bd0daa035417983d31bd501ce008803b0082001c01780ad0136196c0c18751032a180c0d2870708c21dcc2738059020613c42a6804503b622fc0c782a9055623b447888eb11e623d445a8b3d10aa2b040f281591666022439c8157104e14cc5fc855d037a03542d982f307aa3d4201dc0110082060c0038751032a180c017803b00a6063c13f82a300e501760ab805d0e7501ce2308059167e040a01dc059015a194c3a881950c0606943838773020600ec022818e80bb13ac199404180020044003802f027a063c151808f013601043a8819508c21364079858b00410106000809b0cb604f40c782a30ea2065430181a50e0e11843b98045020600fc0cc802180ea055a008c041004201cc010801100a61e4c02e40738cb61e4c4ed40538cd202a2020c0070ea2008404f80110e0e11843b9866709b2162c39d88ed167a01cc05380a900a61e4c51c86030081029e00384611c6e162c39d88ed167a01cc47581e511e22b0447e83031e02161c28587931472276c51988df16662c246a280c101760aa405340a992a2000204fc02100b2001a010c0010022001c3a884610a6e027c010813d09b2139c079858b0606193c32d89e513ae27744ef86030546161c0ec80df0846088c698409f8002001c09e80110a6e1d4423084d901e6) (ReplayFast.packedGroup 6 0xe414a8029065e16dc013805101ae2e942c586d50dea183c27681490e8e0aac154888511f61aac07e876700220d84320402980020cac35a805b004e16cc5d28aed1d8212c40374027800213ac19085fb02ee1b545d2402580021bc400c83210bf61ad4012832f09e2009c2ac801b091e0b64685401b808e006a013c019004a0104021402580021bc419085fb0d6a013424782d9075600942ac86551e82211c5608b031566013c2764025809a00e4012401988e60004011832b064217ec35a86f10032123c16c83ab004e15640e38029065e13a4016c30518f900a600081c7064219541d5802909da1ecc1828ac4805300041908655075617ec7a0884715822acc36a84e701423b44088402780021ad43788019091e0eac16c802306560c842fd81dd060e13b400587b3004e0cbc38d84e9119e24343cb80ff1a4e1a1c459820f042608442df87b7101621a403d82250c45009e00c85c5174a3b042cd806e8033003400080070de2008c19583210bf61ad4048830709da002c3d980270ab2195400c832f0b1613a403b85c10b7e00ec460890b038a265c45487b70be221a4155871b19f6233c68b8ad2804f009c0668091052a035c038805d0025009e576809101860442011c4730002022c19785990d6a1bc402a848f05b20c1c276802302ca2434422830b00921562006c0010a95001e0c2800181f200340008007004e196c04d809d0189009e062800d0002001c04e87850cbd0036000800d0106000449c8301011e00343c283d9000100360008653015900060038755018a003401381570a9e00a4044873b11e22b040848001000e02743ac81c28053009c00080c5000e014c04880a701d202bc4bb8e8b0fa1009e00084d9039d00363c28001000e031404e8087039e13640c5873b11da2cf452889ed00a603cc2c384eb00c6142450d8423038e199c01a8c8b14fa23ac0f28a9f14a2256c52f8be1011a009a000c0070eaa03140038053001a073c00080910776029c06580f100e601a470180aa800300040e780f50212074c0068157015a022417588ed11e222d45608095038606f401c8295026206340bf8ae0801b001c3aa81cf000e00343aa80c4801b001c3aa800700a603cc00080f5015a04240068047005a063c0e188c1118e22d44028057020609ac064806100520a4c2118433044236f40c6868f00ea093c10f807c805b0034023804d0037024400d400d800e00e4063809f00c1000607c81cf005a000407980f5001a01b42c384eb0f0a27b453a895b010e29f425581db1cfe23b40c08197167a025c0518d6c805b00b4000c0c5000203d40068047000e014c3c289ed14ea021c53e84ab1cfe23b4478818d116a2b0406c89870fea108c223855d18cd0006062854701e603d4618800d008e001c029878513da153452f80c9009a05c42738061143601a41498029084610cc4c388b315c62acc36a8727048202fc12580750a3201f471f800080530324030817100a6319c28f845308aa01f41c4811d005101b60368a50805b1e140c5400d81f20314006800700a600e45f1802d0b1603d43c281cf012603c45f08a7512b6297c53e829502de0eec50d890901be0bac47588f3004e2a7c0f28b9d011a19d408281bd181100b6003800d17c600e402980f507e21e140e780f114ea0a541dd854f12121cec4768079116a111c2ab8188801b001c3aa80c5000e1d5407a8c31000e03ac07680b701b60634029802d01ee1e140e780f1012629d452f83bb02de187c2a68a1b121222ec5ce800c805b001c3aa8007018a00e406d809f005903e63aa800681db031c076402d8aa200b207bc3f101eb1d6400340f388e6001a000c19f000103c648b800081db0f2c00040eb91620002074cadb0001039611b800081c72f1400040cf819e0002070c5370001036e10b800081b338ac00040d18d760002065cf7f000101f603e800081932534000408181020002063c37d0001030e49e8000817f1c7c0004015802a1e9205ec1d5000102e664b8000816b375400040b39bae0002057cb57000102ae4e3800081532f5c00040a784d2000204fcc1700010276597800081332ab400040938c760002048c31d00010216164800080f700540ce4075859e0002039c2cb0001014e1ba8000808b06b4000403986520002010c31f0001001e0038021018e068401c805303cd00e602280210072079a022c021000e0c640c14039800200e4010807300f61d441f8800700ea203c2fe81a1018e118417a865300b20c0c71b8793126e28c41288a33024a01141a8890110ae217405b82b7179d01ee02c858a80e70004003802100720684063817d09ce263c729824d1d3d01162c384eb00221d9c1a8836100e60aac15480450f56312c45040738002317c3fb818d110a3bdc168404586c20aac154833b0d662e0a017c0730089008600080390042001c6098085027a1e4404840218042001c01780890f22239a017c08f007100860008039000e0bd455680930132000404980390a4e118400382f5013a162c03d81a5005e02b40ab81410bf609640f780210382096c0aa88c080f70004049803908c20274181858b0a4e0c045e281bd1e860f1c0fd879104b23df40f7894f14de292c0e08c310daa38bc2c388c1123e10ac03d409d800200e47a18aad000e0bd41e389ab0aae1762049c0010102)))) (q (q (ReplayFast.packedGroup 5 0xc004801300331d5416c40138002004c0708559000600242478019065e118426c875109da10bc421830a803301fc00140138002000c3a884ed0c061184009832f09e20024247808f0ab2037c0e383050eaa000424786f105b234545e34013800e0004006832107c2000c3a884ed0c06002c23087730e0e1d5400486f100260cac27585870f2e221447d80110ece0d840cc879904da189c4894013800600fc2a885cf0102032403484a680070314003800100261ad400d832f0b6e00742768603000603842ac80190656161c275860d00ce123c0e3858b1c6a224c44b8b3d10aa2d543be8ac10a1216d40c9879e8037004c0018035003500763ac801b818a000400c86f10026000c35a801b065e16dc00e814900ce0b6200ec0010006004c00c801b0d621ad419785b7065613ac378866700ce0e5400f80d1091e0b64059806b0756033c17a858b1065006e0008007001a004c00c832b09d61bc400186b5003613b400587b30c0600ac16c879702ee1fe447d85bd119e0044196401b806e000a00cc4d90005004e23980c500021bc4009832f00061ad40708559060e13b43018023065613a4014804b0005004e06280b10007031400083210d6a006400180250ab2195400d832b00260cbc2db875909da0074296848e803b014c04880a700e608043e840138002006400d8003004a1ad40008007001a0cac27583210ab2195419a85fb09ce053c2ab80470eb213b400587b3003a123c5818b6711820a9445a88cd1346260c3448423085211bc0198455104a049c009401b8002001c1908019000600942ac8655066a17ec35a8027065e13c400d848f038e1d64276800b0f662c0c5b388c111920a9445a88cd1096268c344811b04e20ecc12e40278002001c19085590caa014c2fd80a5009a1544276800b0f66123c58188c1116a233445b89830d120634211820d010a146c6d28de300620e241fc84df181d009600080530d6a1d6404980f10f6605ec1cd83bb0712123c012832b004e0cbc2db82ff0ef5009e2e6803915da0d0476081210151009606380608007000400c86f1004a009c2ac802d000e000435a832f0b6e0c8432a832b09d6161c2fd858b0c1e010445c844d008600ec3ee814d1582327c0014043875a241c0e240418002001c006832f0d6a16dc19085870c1e13ac2fd86eb0dda00ec38d87f7029a076445088b301ba10ac66d89a30c4900ee00380010b6e161c15582a9000600f46bc810d1126215466d402d8002009c2ac8019004a0cac27586f1064217ec35a801d0053123c1d581c700590076048801c804f000400680070032009419584eb0b0e1bc419085fb0d6a) (q (ReplayFast.packedGroup 4 0x6c2c588d3000e0034000832b0b0e13c4294860306b2001442b8901120623ec48280c1017622240f487f911a2047c0ac8b0905521b94212803d041e11fc345401b89b2001c000800d00061184009832f09e20024294875109da180c005832100360cac2c3858b003a123c0d080df003e0a9c15280211202222442281e90f3a142471a839f1612150c214827a8043000400680070656161c2788529000a0dac1b683e30d661eac64e888515a22a7c0f28ad30c860b9200fc001000e0cac19785290e362cfc48083e30009007600080070006006c0098751001611841958009065e0c8400e867509ce2f246b2858b0a521d5401086f106b2215c05b80b900e601141338edf01dd00760008461065614a4276800b0ab2234c003800d0caa161c278860306b21d9c480890311f6217446187f9047a20b423c897f16362ccc15582f680370004001801b091e1d44276860308c2004c19784f1001214a40d080df00be234a00dc00700020c84001846100260cbc27880090a521d44276860300161d543788359003a1d9c480890311f6241442e88c30ff2234423c81590556046c00d85590caa08f44bf8b33084619c42ae851f084e02dc08581730265006e00d8da50b46011414880b5125100762c180090275006e01080648027000c02c80098002) (ReplayFast.packedGroup 3 0x262c23d8014801f0014001800700020024230800d065e13c4180800b09da1b5c30182270eaa038c37881bd0ea6230447e88cd11be004415582a9022500360018007000a0004006855906020c8400584ed0dae180c113800908c2003c2478ab311821d5445a88fd119a1bc445b80111962064427c8112801f002404c80e7017a155c796400d800a000c000800703ba0c04190800b09da1b5c301822700121184007848f0eaa1bc416c800d065610bc27588c10f2e03fc62f8cfb076e23ec107842b00220052006c1d70101002e00182588013000c0e740058006000423440038002000c230875109da002c0048013065e))) (q (ReplayFast.packedGroup 2 0xc0008007044e0274072801705b20d4419584eb0b0e1202007c003001200bc006c001001613b40048461001a0cbc278800f0022004e0028001091e00646af40118eaa000c0008007000a003c0048461001a0cbc27883010642002c27686d70c06089c37882d90f2e1fe407f8c5f11f6233c109820f0022) (q (ReplayFast.packedGroup 1 0x79c004800b001a003c0028001091e13b436b860308c2001c2ac80d31566071c46088c91096004c39884f1085e0cbc5af875501aa1bc41828bc6800f) (ReplayFast.packedGroup 0 0x6)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1799 100)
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
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z994,Z4060,Z994,Z994⟩,Z1627,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z310 71),Z3668,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1181,Z4163,Z1181,Z1181⟩,(R Z1874 u5 5),Z2706⟩,⟨⟨(R u12 Z550 12),Z3876,(R u12 Z550 12),(R u12 Z550 12)⟩,(R u12 Z1381 12),Z2122,(R Z2854 u115 115)⟩,⟨⟨(R u1 Z800 1),Z3961,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1514,(R Z2324 u105 105),Z3257⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3517,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1041,Z4080,Z1041,Z1041⟩,(R (R Z1687 u105 105) u113 113),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z373 1),Z3737,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1226 57),(R u6 Z1925 6),Z2762⟩,⟨⟨(R Z632 u69 69),Z3900,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1405,(R (R Z2168 u105 105) u122 122),Z2904⟩,⟨⟨Z872,Z3983,Z872,Z872⟩,Z1538,Z2360,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3572,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1093 70),Z4101,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1733 100),(R u51 Z2610 51)⟩,⟨⟨(R u12 Z434 12),Z3786,(R u12 Z434 12),(R u12 Z434 12)⟩,(R Z1295 u58 58),(R u71 Z1988 71),Z2792⟩,⟨⟨(R u70 Z676 70),Z3920,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1440,(R (R Z2220 u105 105) u123 123),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u51 Z902 51),Z4005,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1564,Z2401,Z3353⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3611,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1127 7),Z4133,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1831 100),Z2662⟩,⟨⟨Z493,Z3837,Z493,Z493⟩,(R Z1345 u59 59),(R u112 (R u100 Z2048 100) 112),(R u51 Z2817 51)⟩,⟨⟨(R u71 Z721 71),Z3941,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,(R u100 Z2263 100),(R u64 Z3172 64)⟩,⟨⟨Z955,Z4039,Z955,Z955⟩,Z1587,(R u112 Z2465 112),Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3488,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1002,Z4064,Z1002,Z1002⟩,(R Z1636 u128 128),(R u57 Z2505 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3710,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1194,Z4167,Z1194,Z1194⟩,Z1883,(R Z2722 u61 61)⟩,⟨⟨Z580,Z3881,Z580,Z580⟩,(R u12 Z1385 12),(R Z2138 u58 58),(R u64 Z2868 64)⟩,⟨⟨(R u65 Z824 65),Z3969,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,Z2336,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3524,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1057,Z4086,Z1057,Z1057⟩,Z1701,Z2580⟩,⟨⟨(R u1 Z382 1),Z3746,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1234 57),(R u70 Z1946 70),Z2771⟩,⟨⟨(R u6 Z642 6),Z3906,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1412,Z2181,(R Z2910 u128 128)⟩,⟨⟨Z878,Z3987,Z878,Z878⟩,Z1546,(R u112 Z2369 112),Z3324⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3578,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1100 70),Z4118,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u51 Z1758 51),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z457,Z3792,Z457,Z457⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1997 71),Z2797⟩,⟨⟨(R u7 Z691 7),Z3926,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1452 u61 61),Z2226,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z909,Z4009,Z909,Z909⟩,Z1569,(R u112 Z2411 112),Z3376⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3623,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1139 71),Z4138,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1839 100),Z2686⟩,⟨⟨(R Z521 u76 76),Z3854,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1365,(R u57 Z2067 57),Z2821⟩,⟨⟨(R u71 Z730 71),Z3947,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1494,Z2281,(R u125 Z3192 125)⟩,⟨⟨Z974,Z4045,Z974,Z974⟩,Z1601,(R u112 Z2474 112),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,Z4070,Z1019,Z1019⟩,Z1640,Z2548⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3716,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1202,(R Z1901 u69 69),Z2754⟩,⟨⟨(R Z601 u5 5),Z3887,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u12 Z1389 12),(R Z2143 u58 58),Z2886⟩,⟨⟨Z849,Z3973,Z849,Z849⟩,Z1528,Z2348,(R u64 Z3275 64)⟩⟩,⟨⟨⟨Z88,Z3547,Z88,Z88⟩,⟨(R u6 Z1067 6),Z4091,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1720 100),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u65 Z399 65),Z3763,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1271,(R u70 Z1951 70),Z2780⟩,⟨⟨(R u6 Z653 6),Z3910,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1422 u76 76),(R Z2193 u59 59),(R u57 Z2928 57)⟩,⟨⟨Z886,Z3993,Z886,Z886⟩,Z1552,Z2380,Z3331⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3593,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1110,Z4122,Z1110,Z1110⟩,(R u100 Z1773 100),(R u51 Z2648 51)⟩,⟨⟨(R Z471 u76 76),Z3806,(R Z471 u76 76),(R Z471 u76 76)⟩,(R Z1321 u122 122),(R u71 Z2003 71),Z2803⟩,⟨⟨(R u7 Z701 7),Z3932,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,(R u112 Z2250 112),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z926,Z4013,Z926,Z926⟩,Z1573,(R u112 Z2415 112),Z3384⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3641,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1150 71),Z4150,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1848 100),(R u100 Z2690 100)⟩,⟨⟨(R u12 Z531 12),Z3862,(R u12 Z531 12),(R u12 Z531 12)⟩,(R Z1373 u123 123),(R u57 Z2076 57),Z2834⟩,⟨⟨(R u12 Z745 12),Z3951,(R u12 Z745 12),(R u12 Z745 12)⟩,Z1500,Z2294,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z978,Z4049,Z978,Z978⟩,Z1614,(R u112 Z2483 112),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3510,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,Z4075,Z1031,Z1031⟩,(R u1 Z1653 1),Z2557⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3722,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1212,(R u6 Z1914 6),Z2758⟩,⟨⟨(R Z627 u69 69),Z3896,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u12 Z1394 12),Z2161,Z2892⟩,⟨⟨Z860,Z3977,Z860,Z860⟩,Z1532,(R u112 Z2356 112),(R u64 (R Z3289 u48 48) 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3566,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1076 6),Z4097,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,(R u51 Z2597 51)⟩,⟨⟨(R u12 Z424 12),Z3780,(R u12 Z424 12),(R u12 Z424 12)⟩,(R Z1291 u58 58),(R u7 Z1973 7),Z2785⟩,⟨⟨(R u70 Z668 70),Z3914,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1431,Z2203,(R u64 Z3071 64)⟩,⟨⟨Z896,Z3997,Z896,Z896⟩,Z1559,Z2395,Z3339⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3599,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1120 7),Z4128,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1798 u115 115),(R u51 Z2654 51)⟩,⟨⟨(R u12 Z478 12),Z3828,(R u12 Z478 12),(R u12 Z478 12)⟩,Z1334,Z2040,Z2808⟩,⟨⟨Z709,Z3936,Z709,Z709⟩,Z1485,(R u112 Z2255 112),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R Z948 u115 115),Z4034,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1582,Z2427,Z3390⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3651,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1156 71),Z4159,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1852,(R Z2695 u115 115)⟩,⟨⟨(R u12 Z537 12),Z3868,(R u12 Z537 12),(R u12 Z537 12)⟩,Z1377,(R u57 Z2083 57),Z2841⟩,⟨⟨(R u112 Z775 112),Z3957,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1510,(R Z2301 u61 61),(R u64 Z3221 64)⟩,⟨⟨Z984,Z4054,Z984,Z984⟩,Z1619,(R (R u112 Z2487 112) u128 128),Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3477,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z998,Z4061,Z998,Z998⟩,Z1630,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u71 Z311 71),Z3670,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1187,Z4164,Z1187,Z1187⟩,(R Z1875 u5 5),Z2707⟩,⟨⟨(R u12 Z551 12),Z3877,(R u12 Z551 12),(R u12 Z551 12)⟩,Z1382,Z2126,(R Z2855 u115 115)⟩,⟨⟨(R u1 Z804 1),Z3962,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1518,Z2329,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3519,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1053 u69 69),Z4081,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1693,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z376 1),Z3739,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1229 57),(R u70 Z1938 70),Z2764⟩,⟨⟨Z633,Z3901,Z633,Z633⟩,Z1406,(R Z2169 u122 122),(R Z2906 u128 128)⟩,⟨⟨Z873,Z3984,Z873,Z873⟩,Z1539,(R u112 Z2366 112),Z3320⟩⟩,⟨⟨⟨Z141,Z3574,Z141,Z141⟩,⟨(R u70 Z1095 70),Z4113,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1736,(R u51 Z2613 51)⟩,⟨⟨(R u12 Z437 12),Z3787,(R u12 Z437 12),(R u12 Z437 12)⟩,Z1307,(R u71 Z1991 71),Z2793⟩,⟨⟨(R u70 Z677 70),Z3921,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1445,(R Z2221 u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z903,Z4006,Z903,Z903⟩,Z1565,(R Z2404 u48 48),Z3372⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3613,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1129 7),Z4135,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1833 100),Z2665⟩,⟨⟨Z500,Z3839,Z500,Z500⟩,(R Z1346 u59 59),(R u100 Z2049 100),(R u51 Z2818 51)⟩,⟨⟨(R u71 Z723 71),Z3942,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,(R u112 (R u100 Z2266 100) 112),(R u64 Z3173 64)⟩,⟨⟨Z958,Z4041,Z958,Z958⟩,(R u64 Z1591 64),(R u112 Z2466 112),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,Z4066,Z1003,Z1003⟩,(R Z1637 u128 128),(R u57 Z2506 57)⟩,⟨⟨Z315,Z3712,Z315,Z315⟩,Z1196,Z1886,(R Z2725 u61 61)⟩,⟨⟨Z590,Z3882,Z590,Z590⟩,Z1386,(R Z2140 u58 58),(R u64 Z2870 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3970,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1523,Z2337,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3531,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1060 6),Z4087,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1710,Z2583⟩,⟨⟨(R u1 Z385 1),Z3749,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1235 57),(R u70 Z1947 70),Z2776⟩,⟨⟨(R u6 Z648 6),Z3907,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1414,Z2183,(R Z2911 u128 128)⟩,⟨⟨Z880,Z3988,Z880,Z880⟩,Z1547,(R u112 Z2371 112),Z3325⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3579,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1102 70),Z4119,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u51 Z1760 51),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z466,Z3801,Z466,Z466⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1999 71),Z2800⟩,⟨⟨(R u7 Z695 7),Z3929,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1453 u61 61),(R u12 Z2227 12),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u51 Z913 51),Z4010,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1570,(R u112 Z2412 112),Z3378⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3629,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1142 71),Z4139,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1842 100),(R u100 Z2687 100)⟩,⟨⟨(R Z522 u76 76),Z3858,(R Z522 u76 76),(R Z522 u76 76)⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2070 57),(R u51 Z2823 51)⟩,⟨⟨(R u71 Z732 71),Z3948,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1496,Z2283,(R u125 Z3193 125)⟩,⟨⟨Z975,Z4046,Z975,Z975⟩,(R u64 Z1603 64),(R u112 Z2476 112),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,Z4072,Z1022,Z1022⟩,(R u1 Z1644 1),Z2551⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3718,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1204,(R Z1904 u69 69),Z2755⟩,⟨⟨(R Z602 u5 5),Z3888,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1390,Z2154,Z2888⟩,⟨⟨Z854,Z3974,Z854,Z854⟩,Z1529,(R Z2351 u48 48),(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3548,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1071 6),Z4092,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1721 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3775,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1272,Z1952,Z2781⟩,⟨⟨Z656,Z3911,Z656,Z656⟩,(R Z1426 u76 76),(R Z2194 u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z889,Z3994,Z889,Z889⟩,Z1553,Z2382,Z3333⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3595,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u7 Z1113 7),Z4123,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1774 100),(R u51 Z2649 51)⟩,⟨⟨(R Z473 u76 76),Z3817,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1322,(R u71 Z2004 71),Z2804⟩,⟨⟨(R u7 Z703 7),Z3933,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1482,(R u100 Z2251 100),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z929,Z4014,Z929,Z929⟩,Z1578,(R u112 Z2416 112),Z3385⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3642,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1152 71),Z4151,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1849 100),Z2691⟩,⟨⟨(R u12 Z533 12),Z3863,(R u12 Z533 12),(R u12 Z533 12)⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2078 57),Z2835⟩,⟨⟨(R u12 Z751 12),Z3952,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1505,(R Z2297 u61 61),Z3211⟩,⟨⟨Z979,Z4050,Z979,Z979⟩,Z1615,(R (R u112 Z2484 112) u128 128),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3512,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z4076,Z1032,Z1032⟩,Z1661,Z2560⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3724,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1220 57),(R u6 Z1915 6),Z2759⟩,⟨⟨(R Z628 u69 69),Z3897,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u12 Z1395 12),(R (R Z2164 u105 105) u122 122),Z2895⟩,⟨⟨Z863,Z3978,Z863,Z863⟩,Z1534,(R u112 Z2357 112),(R u64 (R Z3290 u48 48) 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3568,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1077 6),Z4098,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1727,(R u51 Z2598 51)⟩,⟨⟨(R u12 Z425 12),Z3782,(R u12 Z425 12),(R u12 Z425 12)⟩,(R Z1292 u58 58),(R u7 Z1976 7),Z2786⟩,⟨⟨(R u70 Z670 70),Z3917,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1434,Z2214,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z897,Z3998,Z897,Z897⟩,Z1561,Z2396,Z3341⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3602,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1122 7),Z4129,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1826 100),(R u51 Z2656 51)⟩,⟨⟨(R u12 Z480 12),Z3830,(R u12 Z480 12),(R u12 Z480 12)⟩,Z1336,(R u112 (R u100 Z2042 100) 112),(R u51 Z2811 51)⟩,⟨⟨(R u71 Z714 71),Z3937,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,(R u100 Z2257 100),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R Z949 u115 115),Z4035,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1583,Z2434,Z3403⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3661,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1158,Z4160,Z1158,Z1158⟩,Z1860,Z2700⟩,⟨⟨(R u12 Z542 12),Z3873,(R u12 Z542 12),(R u12 Z542 12)⟩,(R u12 Z1378 12),Z2117,Z2846⟩,⟨⟨(R u112 Z781 112),Z3958,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1511,(R Z2302 u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z985,Z4056,Z985,Z985⟩,Z1621,(R u57 (R u51 Z2490 51) 57),Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3479,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z999,Z4062,Z999,Z999⟩,Z1634,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 Z312 71),Z3707,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1191,Z4165,Z1191,Z1191⟩,(R Z1876 u5 5),Z2710⟩,⟨⟨(R u12 Z552 12),Z3879,(R u12 Z552 12),(R u12 Z552 12)⟩,(R u12 Z1383 12),Z2132,(R Z2858 u115 115)⟩,⟨⟨Z814,Z3965,Z814,Z814⟩,Z1519,Z2334,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3521,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1055 u69 69),Z4083,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1698,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z377 1),Z3741,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1231 57),(R u70 Z1941 70),Z2765⟩,⟨⟨(R u6 Z638 6),Z3902,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1408,Z2170,(R Z2907 u128 128)⟩,⟨⟨Z875,Z3985,Z875,Z875⟩,Z1541,(R u112 Z2367 112),Z3321⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3575,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u70 Z1097 70),Z4114,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1744,(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z440,Z3789,Z440,Z440⟩,Z1309,(R u71 Z1993 71),Z2794⟩,⟨⟨(R u70 Z679 70),Z3922,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1450 u61 61),(R (R Z2222 u105 105) u123 123),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u51 Z905 51),Z4007,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1566,(R u112 Z2409 112),Z3373⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3615,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1130 7),Z4136,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1834 100),Z2684⟩,⟨⟨Z516,Z3840,Z516,Z516⟩,(R Z1347 u59 59),(R u112 Z2051 112),(R u51 Z2819 51)⟩,⟨⟨(R u71 Z726 71),Z3945,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1492,Z2276,(R u64 Z3174 64)⟩,⟨⟨Z972,Z4043,Z972,Z972⟩,Z1595,(R u112 Z2468 112),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,Z4067,Z1004,Z1004⟩,(R Z1638 u128 128),Z2541⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3713,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1198,Z1890,(R Z2726 u61 61)⟩,⟨⟨Z596,Z3883,Z596,Z596⟩,(R u12 Z1387 12),(R Z2141 u58 58),(R u64 Z2874 64)⟩,⟨⟨Z845,Z3971,Z845,Z845⟩,Z1525,Z2339,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3539,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1063 6),Z4088,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1715 u36 36),Z2586⟩,⟨⟨Z391,Z3756,Z391,Z391⟩,Z1269,(R u70 Z1949 70),Z2777⟩,⟨⟨(R u6 Z650 6),Z3908,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,Z2185,(R u57 Z2926 57)⟩,⟨⟨Z882,Z3989,Z882,Z882⟩,Z1549,Z2372,Z3327⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3589,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1103 70),Z4120,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u51 Z1763 51),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z468 u76 76),Z3803,(R Z468 u76 76),(R Z468 u76 76)⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2000 71),Z2801⟩,⟨⟨(R u7 Z697 7),Z3930,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1454 u61 61),(R u12 Z2233 12),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u51 Z916 51),Z4011,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1571,(R u112 Z2413 112),Z3380⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3632,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1144 71),Z4148,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1846 100),Z2688⟩,⟨⟨(R Z524 u76 76),Z3859,(R Z524 u76 76),(R Z524 u76 76)⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2072 57),(R u51 Z2824 51)⟩,⟨⟨Z735,Z3949,Z735,Z735⟩,Z1497,Z2287,(R u125 Z3194 125)⟩,⟨⟨Z976,Z4047,Z976,Z976⟩,(R u64 Z1607 64),(R u112 Z2479 112),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3508,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1025 u5 5),Z4073,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1647 1),Z2553⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3719,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1207,Z1905,Z2756⟩,⟨⟨Z609,Z3891,Z609,Z609⟩,(R u12 Z1391 12),Z2156,Z2889⟩,⟨⟨Z856,Z3975,Z856,Z856⟩,Z1530,(R Z2353 u48 48),(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3563,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1073 6),Z4093,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1722 100),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3776,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1277,Z1958,Z2782⟩,⟨⟨(R u70 Z661 70),Z3912,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R Z2195 u59 59),Z3052⟩,⟨⟨Z892,Z3995,Z892,Z892⟩,Z1555,Z2393,Z3335⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3596,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1116 7),Z4125,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1777 100),(R u51 Z2651 51)⟩,⟨⟨Z474,Z3823,Z474,Z474⟩,Z1328,Z2005,Z2806⟩,⟨⟨(R u7 Z704 7),Z3934,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1483,Z2252,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z935,Z4032,Z935,Z935⟩,Z1579,(R u112 Z2418 112),Z3386⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3644,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1153 71),Z4152,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1850 100),(R u100 Z2692 100)⟩,⟨⟨(R u12 Z534 12),Z3864,(R u12 Z534 12),(R u12 Z534 12)⟩,Z1375,(R u57 Z2080 57),Z2836⟩,⟨⟨(R Z763 u48 48),Z3953,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1508,(R Z2299 u61 61),(R u64 Z3219 64)⟩,⟨⟨Z981,Z4052,Z981,Z981⟩,Z1616,(R (R u112 Z2485 112) u128 128),Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3514,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1034,Z4077,Z1034,Z1034⟩,(R u65 Z1670 65),(R Z2562 u58 58)⟩,⟨⟨Z368,Z3733,Z368,Z368⟩,(R u57 Z1223 57),(R u6 Z1923 6),Z2760⟩,⟨⟨(R Z630 u69 69),Z3898,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1402,(R (R Z2166 u105 105) u122 122),Z2898⟩,⟨⟨Z866,Z3981,Z866,Z866⟩,Z1535,(R u112 Z2358 112),Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3569,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z4099,Z1079,Z1079⟩,(R u100 Z1730 100),(R u51 Z2601 51)⟩,⟨⟨Z431,Z3783,Z431,Z431⟩,(R Z1293 u58 58),(R u7 Z1977 7),Z2790⟩,⟨⟨(R u70 Z673 70),Z3918,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1436,(R (R Z2217 u105 105) u123 123),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z898,Z4001,Z898,Z898⟩,Z1562,Z2398,Z3351⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3606,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1124 7),Z4130,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1828 100),Z2658⟩,⟨⟨(R u12 Z481 12),Z3833,(R u12 Z481 12),(R u12 Z481 12)⟩,Z1339,(R u100 Z2043 100),(R u51 Z2812 51)⟩,⟨⟨(R u71 Z717 71),Z3938,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,(R u112 (R u100 Z2260 100) 112),(R u125 Z3155 125)⟩,⟨⟨Z951,Z4037,Z951,Z951⟩,Z1584,(R u112 Z2462 112),Z3408⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3663,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1163,Z4161,Z1163,Z1163⟩,Z1866,Z2703⟩,⟨⟨(R u12 Z548 12),Z3874,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1379,Z2118,Z2847⟩,⟨⟨(R Z786 u76 76),Z3959,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1512,(R u125 Z2305 125),(R u125 Z3251 125)⟩,⟨⟨Z986,Z4058,Z986,Z986⟩,Z1624,(R u57 Z2493 57),Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3486,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1000,Z4063,Z1000,Z1000⟩,(R Z1635 u128 128),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z313 71),Z3708,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1193,Z4166,Z1193,Z1193⟩,Z1880,(R Z2721 u61 61)⟩,⟨⟨(R u12 Z553 12),Z3880,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1384,Z2135,Z2859⟩,⟨⟨(R u65 Z821 65),Z3966,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1520,Z2335,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3522,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1056 u69 69),Z4085,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1699,Z2579⟩,⟨⟨(R u1 Z379 1),Z3743,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1232 57),(R u70 Z1944 70),Z2770⟩,⟨⟨(R u6 Z641 6),Z3905,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1410,Z2179,(R Z2909 u128 128)⟩,⟨⟨Z876,Z3986,Z876,Z876⟩,Z1545,(R u112 Z2368 112),Z3322⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3577,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u70 Z1099 70),Z4116,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z453,Z3791,Z453,Z453⟩,Z1312,(R u71 Z1994 71),Z2796⟩,⟨⟨Z682,Z3925,Z682,Z682⟩,(R Z1451 u61 61),Z2223,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u51 Z907 51),Z4008,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1567,(R u112 Z2410 112),Z3375⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3620,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1132,Z4137,Z1132,Z1132⟩,(R u100 Z1837 100),(R u100 Z2685 100)⟩,⟨⟨Z519,Z3841,Z519,Z519⟩,Z1356,(R u112 (R u100 Z2054 100) 112),Z2820⟩,⟨⟨(R u71 Z729 71),Z3946,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1493,Z2278,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z973,Z4044,Z973,Z973⟩,(R u64 Z1597 64),(R u112 Z2470 112),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1013,Z4068,Z1013,Z1013⟩,(R Z1639 u128 128),Z2547⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3715,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1200,Z1892,Z2753⟩,⟨⟨Z599,Z3884,Z599,Z599⟩,Z1388,(R Z2142 u58 58),Z2882⟩,⟨⟨Z847,Z3972,Z847,Z847⟩,Z1526,Z2346,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3545,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1065 6),Z4089,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1716 u36 36),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z396 65),Z3757,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1270,(R u70 Z1950 70),Z2779⟩,⟨⟨(R u6 Z651 6),Z3909,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1419,(R Z2191 u59 59),(R u57 Z2927 57)⟩,⟨⟨Z884,Z3990,Z884,Z884⟩,Z1550,Z2374,Z3328⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3591,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1105,Z4121,Z1105,Z1105⟩,(R Z1768 u36 36),Z2647⟩,⟨⟨(R Z469 u76 76),Z3805,(R Z469 u76 76),(R Z469 u76 76)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2002 71),Z2802⟩,⟨⟨(R u7 Z700 7),Z3931,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1475 u89 89),(R u12 Z2239 12),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z919,Z4012,Z919,Z919⟩,Z1572,(R u112 Z2414 112),Z3382⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3635,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1146 71),Z4149,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1847 100),(R u100 Z2689 100)⟩,⟨⟨(R Z525 u76 76),Z3861,(R Z525 u76 76),(R Z525 u76 76)⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2074 57),Z2830⟩,⟨⟨Z739,Z3950,Z739,Z739⟩,Z1499,Z2291,Z3204⟩,⟨⟨Z977,Z4048,Z977,Z977⟩,Z1608,(R (R u112 Z2482 112) u128 128),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3509,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1027 u5 5),Z4074,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1649 1),Z2554⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3721,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1210,(R u6 Z1912 6),Z2757⟩,⟨⟨Z613,Z3895,Z613,Z613⟩,(R u12 Z1392 12),Z2158,Z2891⟩,⟨⟨Z858,Z3976,Z858,Z858⟩,Z1531,(R Z2355 u48 48),(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3564,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1074 6),Z4095,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1724,(R Z2593 u122 122)⟩,⟨⟨Z421,Z3778,Z421,Z421⟩,Z1290,(R u7 Z1971 7),Z2783⟩,⟨⟨(R u70 Z664 70),Z3913,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1430,(R Z2196 u59 59),(R u64 Z3069 64)⟩,⟨⟨Z894,Z3996,Z894,Z894⟩,Z1558,Z2394,Z3337⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3598,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1118 7),Z4127,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1783,(R u51 Z2652 51)⟩,⟨⟨(R u12 Z477 12),Z3825,(R u12 Z477 12),(R u12 Z477 12)⟩,Z1330,(R u112 Z2039 112),(R u51 Z2807 51)⟩,⟨⟨(R u7 Z706 7),Z3935,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1484,(R u112 (R u100 Z2254 100) 112),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R Z947 u115 115),Z4033,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1581,Z2425,Z3388⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3645,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1155 71),Z4158,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1851 100),(R u100 Z2693 100)⟩,⟨⟨(R u12 Z536 12),Z3866,(R u12 Z536 12),(R u12 Z536 12)⟩,Z1376,(R u57 Z2081 57),Z2840⟩,⟨⟨(R u112 Z769 112),Z3954,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1509,(R Z2300 u61 61),(R u64 Z3220 64)⟩,⟨⟨Z982,Z4053,Z982,Z982⟩,Z1618,(R (R u112 Z2486 112) u128 128),Z3458⟩⟩⟩,⟨⟨⟨⟨Z35,Z3515,Z35,Z35⟩,⟨Z1035,Z4079,Z1035,Z1035⟩,(R u65 Z1673 65),(R Z2563 u58 58)⟩,⟨⟨(R u1 Z370 1),Z3735,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1225 57),(R u6 Z1924 6),Z2761⟩,⟨⟨(R Z631 u69 69),Z3899,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1403,(R (R Z2167 u105 105) u122 122),Z2901⟩,⟨⟨Z868,Z3982,Z868,Z868⟩,Z1537,(R u112 Z2359 112),Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3570,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1089 70),Z4100,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1731 100),(R u51 Z2604 51)⟩,⟨⟨(R u12 Z433 12),Z3784,(R u12 Z433 12),(R u12 Z433 12)⟩,(R Z1294 u58 58),(R u7 Z1978 7),Z2791⟩,⟨⟨(R u70 Z674 70),Z3919,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1439,(R (R Z2219 u105 105) u123 123),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z900,Z4002,Z900,Z900⟩,Z1563,Z2399,Z3352⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3610,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1126 7),Z4131,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1829 100),Z2660⟩,⟨⟨(R u12 Z484 12),Z3835,(R u12 Z484 12),(R u12 Z484 12)⟩,(R Z1344 u59 59),(R u112 Z2045 112),(R u51 Z2813 51)⟩,⟨⟨(R u71 Z720 71),Z3940,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,(R u112 Z2261 112),Z3158⟩,⟨⟨Z954,Z4038,Z954,Z954⟩,Z1586,(R u112 Z2463 112),Z3422⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3665,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1174,Z4162,Z1174,Z1174⟩,Z1869,Z2704⟩,⟨⟨(R u12 Z549 12),Z3875,(R u12 Z549 12),(R u12 Z549 12)⟩,Z1380,Z2119,(R Z2853 u115 115)⟩,⟨⟨(R u1 Z798 1),Z3960,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,(R u125 Z2318 125),(R u125 Z3253 125)⟩,⟨⟨Z990,Z4059,Z990,Z990⟩,Z1625,(R u57 Z2496 57),Z3471⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
