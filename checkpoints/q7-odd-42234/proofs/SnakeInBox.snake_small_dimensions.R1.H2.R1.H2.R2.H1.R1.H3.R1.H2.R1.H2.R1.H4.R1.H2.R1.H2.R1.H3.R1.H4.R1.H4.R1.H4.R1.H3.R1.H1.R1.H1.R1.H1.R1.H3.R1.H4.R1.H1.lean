import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3227943) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 126454038577176) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372719) (lf 140202833862815)) (node (node (lf 1433735) (lf 3359063) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 125357211287616) (lf 11879686315) (lf 11879686315)) (lf 8412670172895966150788) (lf 66527500754985)) (node (node (lf 18143619768341) (lf 3359103) (lf 18143619768341) (lf 18143619768341)) (lf 101167217803412) (lf 13893198023) (lf 140203773485231)) (node (node (lf 10805829783) (lf 704519) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051498) (lf 51133398278171) (lf 141304358772929))) (node (node (node (lf 873787397950718084) (lf 3375413) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 128654135607336) (lf 127005875298467) (lf 127005875298467)) (lf 35738221944865) (lf 141302345474257)) (node (node (lf 1812111379) (lf 3318163) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 139652204838996) (lf 7449600047) (lf 7449600047)) (lf 15637979273) (lf 1117020816129425576)) (node (node (lf 1269787) (lf 11275378728) (lf 1269787) (lf 1269787)) (lf 855785096552431766) (lf 1008921229322190992) (lf 13577312605488242360368)) (node (node (lf 87045020344130017658339344) (lf 16912449543) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738221977645) (lf 51133398294557) (lf 3326211))) (node (node (node (lf 1368199) (lf 3522875) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582280) (lf 136351522422836) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197728433) (lf 7181459491)) (node (node (lf 83418980732527781374738436) (lf 3539303) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695672361) (lf 138553095848026) (lf 62125695672361) (lf 62125695672361)) (lf 129206375243971) (lf 7181475917)) (node (node (lf 1946378261) (lf 15033475168) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 5704818709) (lf 2072811)) (node (node (lf 2886000675) (lf 14227767313) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 123709890977949) (lf 3326221))) (node (node (node (lf 1417373) (lf 3342661) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 105565599039546) (lf 58827831861283) (lf 58827831861283)) (lf 13624713411) (lf 61029808365607)) (node (node (lf 30238650343447) (lf 3375481) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405331) (lf 15435956326) (lf 3691405331) (lf 3691405331)) (lf 14832738501) (lf 69826572574827)) (node (node (lf 12684861589) (lf 1105937) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 47834326425623) (lf 69826438225983)) (node (node (lf 95119098552483) (lf 16643981329) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211759) (lf 69825498701915) (lf 3162395)))) (node (node (node (node (lf 548883) (lf 3424553) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 138548666662936) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117023) (lf 1843297)) (node (node (lf 1695919) (lf 3490135) (lf 1695919) (lf 1695919)) (node (lf 12684992677) (lf 136352327729216) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 66528037642281)) (node (node (lf 2214797333) (lf 3473791) (lf 2214797333) (lf 2214797333)) (lf 34638307581975) (lf 16040714439) (lf 1144045712696983726)) (node (node (lf 12819095707) (lf 15033171975) (lf 12819095707) (lf 12819095707)) (lf 11584834533905444192282) (lf 12765561280206010400794) (lf 141303956119745))) (node (node (node (lf 303109) (lf 3506485) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 139649252048936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11806208975238779502624) (lf 1153045214564941984)) (node (node (lf 5570256915) (lf 3162467) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 15435874390) (lf 12819243183) (lf 12819243183)) (lf 127556637982856) (lf 7181459531)) (node (node (lf 32437673615379) (lf 12214902838) (lf 32437673615379) (lf 32437673615379)) (lf 31339772813353) (lf 5704933395) (lf 203416228479026)) (node (node (lf 123708011454623) (lf 10200743953) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311901) (lf 68725987057749) (lf 3482023))) (node (node (node (lf 6198790635083801870468) (lf 3244351) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222823) (lf 105565330604086) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595545776) (lf 57731139264549)) (node (node (lf 99516339626131) (lf 3342701) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494582086001678942224) (lf 128657893703776) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1053955576194228418) (lf 8389533797)) (node (node (lf 4093911069) (lf 15436128358) (lf 4093911069) (lf 4093911069)) (lf 66524816023593) (lf 14765695124) (lf 2089179)) (node (node (lf 11208532131) (lf 14630469649) (lf 11208532131) (lf 11208532131)) (lf 139101174472877) (lf 123709890928845) (lf 3260687))) (node (node (node (lf 253969) (lf 3342663) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 123157785346106) (lf 129204227498147) (lf 129204227498147)) (lf 55531042021443) (lf 13208337187768711561254)) (node (node (lf 47832446984211) (lf 3473785) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638579237) (lf 15704391786) (lf 31339638579237) (lf 31339638579237)) (lf 5436465223) (lf 69826572574799)) (node (node (lf 1302559) (lf 11274616839) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 5839167513) (lf 1720444884026638398)) (node (node (lf 125905692565667) (lf 17046683665) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956063) (lf 52232909938767) (lf 3490077)))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 102265856147496) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833759) (lf 6510338081)) (node (node (lf 401425) (lf 3293529) (lf 401425) (lf 401425)) (node (lf 3288719399) (lf 119860995244116) (lf 3288719399) (lf 3288719399)) (lf 13893165251) (lf 128108608659625)) (node (node (lf 88520954929301) (lf 1105925) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579666835849238) (lf 62128917192783) (lf 7584211049)) (node (node (lf 8191210140627843104918) (lf 15435874311) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026797) (lf 999920078253801626) (lf 1157564758855778496))) (node (node (node (lf 1351813) (lf 3424567) (lf 1351813) (lf 1351813)) (node (lf 31339370061863) (lf 116560312827956) (lf 31339370061863) (lf 31339370061863)) (lf 141300197744829) (lf 6913040483)) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 16912449622) (lf 16040452267) (lf 16040452267)) (lf 50032947060803) (lf 58830516477995)) (node (node (lf 10404224882845128286226) (lf 12885991488) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953558553) (lf 6107586627) (lf 141303956185273)) (node (node (lf 123708011454617) (lf 12080021521) (lf 123708011454617) (lf 123708011454617)) (lf 95509714830349899919622172) (lf 68725718556749) (lf 3178761))) (node (node (node (lf 368669) (lf 3408193) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 123157516910646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602263833815416992) (lf 15571132612)) (node (node (lf 117108525703317) (lf 3441009) (lf 117108525703317) (lf 117108525703317)) (node (lf 797232803100295312) (lf 139653010145376) (lf 797232803100295312) (lf 797232803100295312)) (lf 5436448837) (lf 8389533741)) (node (node (lf 6241624093) (lf 1089648) (lf 6241624093) (lf 6241624093)) (lf 101717107974313) (lf 6376054867) (lf 1794235)) (node (node (lf 1351717) (lf 15301640209) (lf 1351717) (lf 1351717)) (lf 9298023808194401697964) (lf 139103322218653) (lf 3178773))) (node (node (node (lf 385055) (lf 3457359) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 12483166266) (lf 1417261) (lf 1417261)) (lf 14295802051) (lf 127558852591782)) (node (node (lf 87421443301523) (lf 3219847) (lf 87421443301523) (lf 87421443301523)) (node (lf 11363446580124630417428) (lf 16643981424) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6375989319) (lf 69826438324303)) (node (node (lf 6375612447) (lf 12214255623) (lf 6375612447) (lf 6375612447)) (lf 136902151184553) (lf 8120967253) (lf 17114718431)) (node (node (lf 125906229469349) (lf 100065759117336) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705567) (lf 69825364451359) (lf 3211553)))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 119858042454056) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588483047582) (lf 141302345490653)) (node (node (lf 1450129) (lf 3178845) (lf 1450129) (lf 1450129)) (node (lf 4228243499) (lf 128657088397396) (lf 4228243499) (lf 4228243499)) (lf 15637995717) (lf 16712016101)) (node (node (lf 828750302635278484) (lf 1187973) (lf 828750302635278484) (lf 828750302635278484)) (lf 105015642742935) (lf 14027448525) (lf 62129856913457)) (node (node (lf 53330676293663) (lf 917511) (lf 53330676293663) (lf 53330676293663)) (lf 33539064504349) (lf 68725987057755) (lf 3219847))) (node (node (node (lf 319495) (lf 3359035) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 125356405981236) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744817) (lf 7181492323)) (node (node (lf 46732801122323) (lf 3408231) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 126458467762266) (lf 1450033) (lf 1450033)) (lf 58829979607107) (lf 8389533803)) (node (node (lf 837756402579759250) (lf 1089622) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136281) (lf 5704933397) (lf 16712007864)) (node (node (lf 1335331) (lf 12482723857) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 105181121531399715324264476) (lf 3195149))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 12214730806) (lf 1400875) (lf 1400875)) (lf 6644342851) (lf 15369535652)) (node (node (lf 7822230220957683957892) (lf 3391859) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187619) (lf 136354743648356) (lf 3557187619) (lf 3557187619)) (lf 14027432139) (lf 13429788193594112835628)) (node (node (lf 12684861595) (lf 16912523388) (lf 12684861595) (lf 12684861595)) (lf 106115288719513) (lf 6376054807) (lf 17249050845)) (node (node (lf 55528894308389) (lf 15704342545) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 9298167940976811278492) (lf 3211543))) (node (node (node (lf 1302673) (lf 3342673) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 116561118134336) (lf 3288703013) (lf 3288703013)) (lf 14295867589) (lf 66527500755045)) (node (node (lf 711652314142883974) (lf 3441021) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973625493) (lf 139654620758136) (lf 101716973625493) (lf 101716973625493)) (lf 14027448523) (lf 110620845065368920025317422)) (node (node (lf 4228112407) (lf 12885426183) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 1549304248285167640) (lf 141304359002337)) (node (node (lf 8412526040113556504708) (lf 10201251864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96114251527134608856891422) (lf 123710025195727) (lf 3227941))))) (node (node (node (node (node (lf 286727) (lf 3309863) (lf 286727) (lf 286727)) (node (lf 56628003282983) (lf 128653061865496) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372703) (lf 1008928926708908190)) (node (node (lf 1695879) (lf 3408215) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 126456722931776) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 66528037642341)) (node (node (lf 1677910037) (lf 3383707) (lf 1677910037) (lf 1677910037)) (lf 103366241058964) (lf 14966972619) (lf 140203773452495)) (node (node (lf 12819112095) (lf 1106006) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051482) (lf 52232909905947) (lf 141304224751841))) (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 11275206696) (lf 127005875364007) (lf 127005875364007)) (lf 96716463925156082222497824) (lf 123709890896033)) (node (node (lf 3422724115) (lf 3342687) (lf 3422724115) (lf 3422724115)) (node (lf 91277957943850287122169894) (lf 14630469718) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127557309087940) (lf 1925227)) (node (node (lf 50029859676187) (lf 12080021509) (lf 50029859676187) (lf 50029859676187)) (lf 104465886920854) (lf 5839167571) (lf 811091)) (node (node (lf 87046200935750735069642768) (lf 16912539772) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738221977629) (lf 68725718605901) (lf 3350935))) (node (node (node (lf 1630343) (lf 3277117) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678565896) (lf 138550545711156) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197728417) (lf 106993846205060452603936802)) (node (node (lf 86321931657363) (lf 3178857) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446957) (lf 139652607492186) (lf 62126769446957) (lf 62126769446957)) (lf 129207314784459) (lf 7181475885)) (node (node (lf 4093878299) (lf 15301640197) (lf 4093878299) (lf 4093878299)) (lf 66524279119913) (lf 12544200348022960848916) (lf 2072795)) (node (node (lf 3422871587) (lf 14228267092) (lf 3422871587) (lf 3422871587)) (lf 106115557138605) (lf 121510733455565) (lf 3162383))) (node (node (node (lf 1679517) (lf 3162439) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 116560715481146) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624729795) (lf 56631493189671)) (node (node (lf 47830836387863) (lf 3408249) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840803) (lf 136354877866086) (lf 3959840803) (lf 3959840803)) (lf 990906280989769924) (lf 69826572574823)) (node (node (lf 14832345237) (lf 1187975) (lf 14832345237) (lf 14832345237)) (lf 106115288703145) (lf 12617996332616565440534) (lf 210015244632158)) (node (node (lf 99517145063587) (lf 16644186232) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211743) (lf 69825498701911) (lf 3195163)))) (node (node (node (node (lf 548899) (lf 3457321) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 139648178307096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309471) (lf 6510338141)) (node (node (lf 927837191354318982) (lf 3211609) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 846773498580123812) (lf 138551351017536) (lf 846773498580123812) (lf 846773498580123812)) (lf 12027664488512300269574) (lf 13282196222757368004648)) (node (node (lf 1677893641) (lf 3506559) (lf 1677893641) (lf 1677893641)) (lf 11437260579666835947558) (lf 16040845519) (lf 1076488969238724782)) (node (node (lf 12819095703) (lf 15033491552) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 12765570287405265141786) (lf 1157564759124410592))) (node (node (node (lf 565253) (lf 3522869) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 100067638165556) (lf 1384489) (lf 1384489)) (lf 11806208975238511067168) (lf 9445746397716005126304)) (node (node (lf 82814444134824463330082835) (lf 3195235) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040468655) (lf 15704342614) (lf 16040468655) (lf 16040468655)) (lf 127557309087880) (lf 7181459499)) (node (node (lf 50029859659795) (lf 12482723845) (lf 50029859659795) (lf 50029859659795)) (lf 31339772813337) (lf 6107619411) (lf 2039929)) (node (node (lf 106113677893785) (lf 10201735192) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810925) (lf 53332555767837) (lf 3514795))) (node (node (node (lf 237585) (lf 3277119) (lf 237585) (lf 237585)) (node (lf 128104984289445) (lf 116560447045686) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595545760) (lf 6778806309)) (node (node (lf 117108525670547) (lf 3285391) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494649641645491191824) (lf 15033303136) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1679437) (lf 7584129101)) (node (node (lf 6241394717) (lf 15704342533) (lf 6241394717) (lf 6241394717)) (lf 66524816023577) (lf 14295793812) (lf 2089147)) (node (node (lf 11476967587) (lf 14630920282) (lf 11476967587) (lf 11476967587)) (lf 139101174472861) (lf 139103322218709) (lf 3293455))) (node (node (node (lf 385041) (lf 3162443) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 125356808634426) (lf 837765199746654370) (lf 837765199746654370)) (lf 11953868503918561476612) (lf 13208364209916567142438)) (node (node (lf 47832447049751) (lf 3506553) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538930286613) (lf 136355146301546) (lf 33538930286613) (lf 33538930286613)) (lf 6376005711) (lf 69826572574767)) (node (node (lf 2214846491) (lf 11275395112) (lf 2214846491) (lf 2214846491)) (lf 136901614280873) (lf 8120967255) (lf 1720444884026638398)) (node (node (lf 125906229436579) (lf 17046839422) (lf 125906229436579) (lf 125906229436579)) (lf 34638576148511) (lf 69825364451415) (lf 3490079)))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 105564391079976) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751548590) (lf 6510321745)) (node (node (lf 663569) (lf 3359067) (lf 663569) (lf 663569)) (node (lf 4228259887) (lf 123159530176596) (lf 4228259887) (lf 4228259887)) (lf 15503777987) (lf 16712016103)) (node (node (lf 101715094462613) (lf 1089543) (lf 101715094462613) (lf 101715094462613)) (lf 11437260579116744491030) (lf 62128917192781) (lf 7584211025)) (node (node (lf 1318945) (lf 15436144742) (lf 1318945) (lf 1318945)) (lf 35738222026781) (lf 1810525) (lf 3162371))) (node (node (node (lf 1613957) (lf 3473719) (lf 1613957) (lf 1613957)) (node (lf 31339370061861) (lf 12080300084) (lf 31339370061861) (lf 31339370061861)) (lf 106115691389089) (lf 7181475939)) (node (node (lf 84672462880915) (lf 3424613) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226791) (lf 17046683734) (lf 12819226791) (lf 12819226791)) (lf 58829979623499) (lf 131407411765419)) (node (node (lf 10404368998033204142098) (lf 14227767301) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023607) (lf 6107586579) (lf 17181909224)) (node (node (lf 7084274890716363292816) (lf 12080783412) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95509714816837451367415836) (lf 68725718556701) (lf 3211529))) (node (node (node (lf 630813) (lf 3440961) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 125356540198966) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 15571132580)) (node (node (lf 117110136316053) (lf 3457393) (lf 117110136316053) (lf 117110136316053)) (node (lf 864788446912544912) (lf 126459138850916) (lf 864788446912544912) (lf 864788446912544912)) (lf 663629) (lf 8389435469)) (node (node (lf 85837127663781805736280084) (lf 16643981317) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107974297) (lf 5839151175) (lf 2072701)) (node (node (lf 29139809902627) (lf 15302008932) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697948) (lf 139103053717709) (lf 3195157))) (node (node (node (lf 647199) (lf 3490127) (lf 647199) (lf 647199)) (node (lf 3288703019) (lf 136351925076026) (lf 3288703019) (lf 3288703019)) (lf 15369543875) (lf 130857387475110)) (node (node (lf 100615582834835) (lf 3375485) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363464594523139899412) (lf 16912449648) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449731143) (lf 69826438324271)) (node (node (lf 2080595991) (lf 12214919222) (lf 2080595991) (lf 2080595991)) (lf 136902151184537) (lf 6510256153) (lf 17114718399)) (node (node (lf 125906229502117) (lf 102264782405656) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672815) (lf 69825364418639) (lf 3244321)))) (node (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 123156577386536) (lf 127005875314855) (lf 127005875314855)) (lf 9371806279240076607646) (lf 141302345490641)) (node (node (lf 1712273) (lf 3277149) (lf 1712273) (lf 1712273)) (node (lf 7449468971) (lf 14227996756) (lf 7449468971) (lf 7449468971)) (lf 13356277897) (lf 136904835899561)) (node (node (lf 828746454143238280) (lf 10200743941) (lf 828746454143238280) (lf 828746454143238280)) (lf 104465954168998) (lf 123709085573325) (lf 7584161873)) (node (node (lf 35736342732825) (lf 1106032) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860085) (lf 53332555816989) (lf 3227907))) (node (node (node (lf 581639) (lf 3391803) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 126455917625396) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197744801) (lf 6913024067)) (node (node (lf 29139004497941) (lf 3424615) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622121) (lf 128657491050586) (lf 35737416622121) (lf 35737416622121)) (lf 12175328513094859710530) (lf 7584178253)) (node (node (lf 981871590655615122) (lf 14630469637) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542185) (lf 51132995624981) (lf 140754200363192)) (node (node (lf 2617548835) (lf 12483436602) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 123709890978005) (lf 3244301))) (node (node (node (lf 1679505) (lf 3178821) (lf 1679505) (lf 1679505)) (node (lf 32438613270563) (lf 136351656640566) (lf 32438613270563) (lf 32438613270563)) (lf 6644359235) (lf 127558718357668)) (node (node (lf 1237015) (lf 3424627) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 138553766936676) (lf 3557187603) (lf 3557187603)) (lf 13758980293) (lf 13429788190295175299116)) (node (node (lf 10805813397) (lf 17046683653) (lf 10805813397) (lf 10805813397)) (lf 136902151184567) (lf 5839052823) (lf 141304224522429)) (node (node (lf 55528894341157) (lf 15704662122) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244535) (lf 9298154428528259072156) (lf 3227927))) (node (node (node (lf 1433745) (lf 3227987) (lf 1433745) (lf 1433745)) (node (lf 401453) (lf 12885606464) (lf 401453) (lf 401453)) (lf 15369609413) (lf 57731273498665)) (node (node (lf 819742003801809030) (lf 3473789) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 103915996881045) (lf 139654889193596) (lf 103915996881045) (lf 103915996881045)) (lf 14027448519) (lf 140203773485287)) (node (node (lf 6375596055) (lf 12886007872) (lf 6375596055) (lf 6375596055)) (lf 34638710399003) (lf 1549304248956256280) (lf 141304359002305)) (node (node (lf 1368103) (lf 119856968712216) (lf 1368103) (lf 1368103)) (lf 96114251527134608856825886) (lf 140202833862875) (lf 3309861))))) (node (node (node (node (node (lf 548871) (lf 3375401) (lf 548871) (lf 548871)) (node (lf 56628540153895) (lf 10201464856) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117047) (lf 1144037465621381278)) (node (node (lf 1433759) (lf 3424599) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 128655746220096) (lf 11879686309) (lf 11879686309)) (lf 56630151012419) (lf 62129454227497)) (node (node (lf 2214797335) (lf 3408255) (lf 2214797335) (lf 2214797335)) (lf 846777897163456660) (lf 16040714443) (lf 140203773452463)) (node (node (lf 14966595743) (lf 14630469639) (lf 14966595743) (lf 14966595743)) (lf 11584834534455803985946) (lf 12765570287955625001034) (lf 141304224751809))) (node (node (node (lf 73733) (lf 3424565) (lf 73733) (lf 73733)) (node (lf 6715398561535624495238) (lf 136350717116456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11806208975238779568176) (lf 1153045214564942032)) (node (node (lf 5570207763) (lf 3490145) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 15033172054) (lf 11879702699) (lf 11879702699)) (lf 114362498449544) (lf 7449960547)) (node (node (lf 32437539397651) (lf 12080685108) (lf 32437539397651) (lf 32437539397651)) (lf 1515577) (lf 6107603027) (lf 811059)) (node (node (lf 106113677910169) (lf 17046683655) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311925) (lf 68725718605853) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 3309885) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318121824421) (lf 139650057355316) (lf 97318121824421) (lf 97318121824421)) (lf 141300197630113) (lf 1876069)) (node (node (lf 99516071190675) (lf 3195245) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446953) (lf 125359358771296) (lf 62126769446953) (lf 62126769446953)) (lf 129207314800843) (lf 8389484621)) (node (node (lf 6241361947) (lf 15301910628) (lf 6241361947) (lf 6241361947)) (lf 66524279119897) (lf 121510330671253) (lf 2072763)) (node (node (lf 6644097059) (lf 704529) (lf 6644097059) (lf 6644097059)) (lf 106115557138589) (lf 139103053766869) (lf 3211535))) (node (node (node (lf 1679533) (lf 3211591) (lf 1679533) (lf 1679533)) (node (lf 10994736881380184383522) (lf 12482953274) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 111063963566275) (lf 13208364209916567371846)) (node (node (lf 47832447000599) (lf 3424633) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840787) (lf 138553901154406) (lf 3959840787) (lf 3959840787)) (lf 1695823) (lf 62129856897103)) (node (node (lf 14832607389) (lf 10200743943) (lf 14832607389) (lf 14832607389)) (lf 106115288703129) (lf 6510272597) (lf 210015244632126)) (node (node (lf 125905424130211) (lf 16912449553) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956087) (lf 69825498701903) (lf 3244315)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522857) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 98967321215016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866551) (lf 53332690051105)) (node (node (lf 139273) (lf 3227993) (lf 139273) (lf 139273)) (node (lf 1433647) (lf 139650862661696) (lf 1433647) (lf 1433647)) (lf 12027736546106338197510) (lf 136904835916005)) (node (node (lf 3825410069) (lf 3539327) (lf 3825410069) (lf 3825410069)) (lf 11437260579666835947542) (lf 8781650092566125297862) (lf 1144045712696787118)) (node (node (lf 14966579351) (lf 15301640199) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 122610245001371) (lf 1157564759124410560))) (node (node (node (lf 1122437) (lf 3359031) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 102266661453876) (lf 26940786663461) (lf 26940786663461)) (lf 11806208974138999439392) (lf 1153045214564843680)) (node (node (lf 10134659219) (lf 3309923) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 917590) (lf 11745452199) (lf 11745452199)) (lf 127557309071496) (lf 61030076801099)) (node (node (lf 50031738740763) (lf 12483338298) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136309) (lf 5839151171) (lf 8121032761)) (node (node (lf 123705863938201) (lf 11274616849) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810909) (lf 68725987057741) (lf 3547567))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 12214517814) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595480224) (lf 13134550210374361710628)) (node (node (lf 117110136283283) (lf 3309935) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783081) (lf 136354475212896) (lf 106114751783081) (lf 106114751783081)) (lf 5436448843) (lf 7584129069)) (node (node (lf 4093878293) (lf 15704563818) (lf 4093878293) (lf 4093878293)) (lf 66524279021593) (lf 120960574849172) (lf 1925339)) (node (node (lf 11476983971) (lf 15033171985) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 123709890928797) (lf 3326223))) (node (node (node (lf 647185) (lf 3195211) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 126456320278586) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11953940561512599404548) (lf 130857454854342)) (node (node (lf 84022336846697872777953286) (lf 3539321) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11363464596172608782372) (lf 138554169589866) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449747535) (lf 69826438324327)) (node (node (lf 2214846487) (lf 12080021511) (lf 2214846487) (lf 2214846487)) (lf 136901614280857) (lf 6510272537) (lf 1720444884026638398)) (node (node (lf 99517413531813) (lf 92369177608216) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705591) (lf 52232909938719) (lf 3522847)))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 116559507521576) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751548574) (lf 6510321697)) (node (node (lf 1187977) (lf 3391835) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 125358553464916) (lf 7449485359) (lf 7449485359)) (lf 15503843527) (lf 136904835915945)) (node (node (lf 101715631349909) (lf 139269) (lf 101715631349909) (lf 101715631349909)) (lf 105015777091735) (lf 12396644407632502292496) (lf 7584210993)) (node (node (lf 35736342749213) (lf 15704342535) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311931) (lf 53332555817045) (lf 3187075))) (node (node (node (lf 73735) (lf 3506487) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 119858847760436) (lf 57727649128485) (lf 57727649128485)) (lf 141300197744825) (lf 6778806339)) (node (node (lf 1220629) (lf 3457381) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 123159932829786) (lf 16040452263) (lf 16040452263)) (lf 50033081278531) (lf 130857655943338)) (node (node (lf 87421711769747) (lf 14228168788) (lf 87421711769747) (lf 87421711769747)) (lf 31339772715033) (lf 102157552558725185994768402) (lf 140754200363192)) (node (node (lf 8264866511433774596240) (lf 12214255633) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187765) (lf 105180088500219139439820828) (lf 3227913))) (node (node (node (lf 630829) (lf 3473729) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 126456051843126) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 127558718357668)) (node (node (lf 117110136348821) (lf 3482023) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 128658162139236) (lf 3691421747) (lf 3691421747)) (lf 630853) (lf 8389435437)) (node (node (lf 10805813403) (lf 16644087928) (lf 10805813403) (lf 10805813403)) (lf 136901614297269) (lf 5839151127) (lf 8389369917)) (node (node (lf 55528894275619) (lf 15435874321) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401632412) (lf 139103053717661) (lf 3227925))) (node (node (node (lf 647215) (lf 3178833) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 138550948364346) (lf 3020251173) (lf 3020251173)) (lf 117111747289283) (lf 1908841)) (node (node (lf 100615985504407) (lf 3391869) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363464596172608667668) (lf 17046683760) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449862223) (lf 69826438291535)) (node (node (lf 4228112411) (lf 12482723847) (lf 4228112411) (lf 4228112411)) (lf 136901614182553) (lf 8120868889) (lf 1153061708313116862)) (node (node (lf 6641602578041397330052) (lf 105563317338136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216672799) (lf 69825364418591) (lf 3277089)))) (node (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 125355600674856) (lf 100617059360931) (lf 100617059360931)) (lf 1581121) (lf 123710025113761)) (node (node (lf 1204243) (lf 3342685) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 136353669906516) (lf 4228243495) (lf 4228243495)) (lf 15638077639) (lf 15638241449)) (node (node (lf 828750302635278472) (lf 10201636888) (lf 828750302635278472) (lf 828750302635278472)) (lf 104465954168982) (lf 15101206735) (lf 7584161841)) (node (node (lf 53330676293661) (lf 16643981319) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860077) (lf 51133398294605) (lf 3260675))) (node (node (node (lf 1122439) (lf 3440955) (lf 1122439) (lf 1122439)) (node (lf 89464347790445215167578120) (lf 128654940913716) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197728441) (lf 6913024035)) (node (node (lf 46732801155093) (lf 3457383) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688745) (lf 14630649946) (lf 62125695688745) (lf 62125695688745)) (lf 129206509478091) (lf 7584178221)) (node (node (lf 1286173) (lf 14630821978) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 46734814781461) (lf 140754200363192)) (node (node (lf 2885984291) (lf 12885426193) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 123709890977997) (lf 3260685))) (node (node (node (lf 1286277) (lf 3195205) (lf 1286277) (lf 1286277)) (node (lf 58827831877675) (lf 138550679928886) (lf 58827831877675) (lf 58827831877675)) (lf 6644392003) (lf 1892455)) (node (node (lf 30238247673875) (lf 3539315) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959873587) (lf 139653278580836) (lf 3959873587) (lf 3959873587)) (lf 14027432133) (lf 1957999)) (node (node (lf 12684894365) (lf 17046741118) (lf 12684894365) (lf 12684894365)) (lf 101717107875993) (lf 52232641470535) (lf 140754468700348)) (node (node (lf 88255274378863047984037892) (lf 917521) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244511) (lf 1826911) (lf 3277079))) (node (node (node (lf 1695889) (lf 3391829) (lf 1695889) (lf 1695889)) (node (lf 368677) (lf 119859653066816) (lf 368677) (lf 368677)) (lf 15369674949) (lf 66528037642343)) (node (node (lf 819742003734659206) (lf 3506557) (lf 819742003734659206) (lf 819742003734659206)) (lf 103366442524836) (lf 14966989007) (lf 131407411994831)) (node (node (lf 6375858207) (lf 14227767303) (lf 6375858207) (lf 6375858207)) (lf 33539064487963) (lf 1794139) (lf 141304358969569)) (node (node (lf 30239321546787) (lf 123155503644696) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405495) (lf 123710025195679) (lf 3162407))))) (node (node (node (node (node (lf 286739) (lf 3408169) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 136349643374616) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117039) (lf 1144036915530023070)) (node (node (lf 1695903) (lf 3473751) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 12885819456) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 66527500738601)) (node (node (lf 3825410071) (lf 3441023) (lf 3825410071) (lf 3825410071)) (lf 1499191) (lf 14966972615) (lf 1144045712696983758)) (node (node (lf 10671579287) (lf 14630838362) (lf 10671579287) (lf 10671579287)) (lf 11584825526706189451290) (lf 12765570287955625000986) (lf 141304224555201))) (node (node (node (lf 172037) (lf 3473717) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 138549740404776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11806208975238779568160) (lf 1013431976714698912)) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 15301640278) (lf 11879702695) (lf 11879702695)) (lf 1044949476048404616) (lf 7449960491)) (node (node (lf 50031738724379) (lf 12214255621) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558581) (lf 5704933443) (lf 679987)) (node (node (lf 123705863954585) (lf 17046757502) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311917) (lf 53332555767885) (lf 3449251))) (node (node (node (lf 11342651529) (lf 3211583) (lf 11342651529) (lf 11342651529)) (node (lf 101716168335525) (lf 102266795671606) (lf 101716168335525) (lf 101716168335525)) (lf 7121298999747529801888) (lf 7047258211)) (node (node (lf 117108257235091) (lf 3309933) (lf 117108257235091) (lf 117108257235091)) (node (lf 91880723694654925561987088) (lf 126458870415456) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 981897982156300482) (lf 8389484589)) (node (node (lf 2214830101) (lf 15435874309) (lf 2214830101) (lf 2214830101)) (lf 35737953443865) (lf 14765695172) (lf 2089195)) (node (node (lf 6644129827) (lf 1187926) (lf 6644129827) (lf 6644129827)) (lf 139101174472885) (lf 121510733455517) (lf 3244303))) (node (node (node (lf 918828892453732484) (lf 3227975) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 96218878664867) (lf 119859250413626) (lf 96218878664867) (lf 96218878664867)) (lf 1613893) (lf 13208364209916567371814)) (node (node (lf 47830836371475) (lf 3449251) (lf 47830836371475) (lf 47830836371475)) (node (lf 1482805) (lf 139653412798566) (lf 1482805) (lf 1482805)) (lf 5436465227) (lf 62129856897071)) (node (node (lf 8117414157133615939732) (lf 10201653272) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184565) (lf 8120885333) (lf 210015244501054)) (node (node (lf 99517413499043) (lf 16912621692) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956079) (lf 69825498701855) (lf 3277083)))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 100066832859176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551833775) (lf 6510338129)) (node (node (lf 270353) (lf 3277145) (lf 270353) (lf 270353)) (node (lf 3288719403) (lf 14227783764) (lf 3288719403) (lf 3288719403)) (lf 12027736550504384708614) (lf 15638257893)) (node (node (lf 84626873552489231146975240) (lf 57349) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11437233557518980268054) (lf 1712209) (lf 1144045712428351662)) (node (node (lf 14966841503) (lf 15301927012) (lf 14966841503) (lf 14966841503)) (lf 35738222026805) (lf 14967070875) (lf 1157564759124213952))) (node (node (node (lf 1220741) (lf 3408183) (lf 1220741) (lf 1220741)) (node (lf 31338833174565) (lf 105565196386356) (lf 31338833174565) (lf 31338833174565)) (lf 106115691421857) (lf 1153045214430625952)) (node (node (lf 10403094675) (lf 3375461) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 16643981398) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 61030076801067)) (node (node (lf 50031738707987) (lf 12885426181) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558569) (lf 5839151123) (lf 206716307046456)) (node (node (lf 123708011454621) (lf 11275477032) (lf 123708011454621) (lf 123708011454621)) (lf 95507501207548606221221916) (lf 68725987057693) (lf 3383707))) (node (node (node (lf 630801) (lf 3375425) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 119858981978166) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933327044768) (lf 128108474179749)) (node (node (lf 99516339658901) (lf 3375473) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766697) (lf 138553498501216) (lf 106114751766697) (lf 106114751766697)) (lf 630859) (lf 8389533773)) (node (node (lf 6241361941) (lf 917509) (lf 6241361941) (lf 6241361941)) (lf 106115288719541) (lf 120960574849172) (lf 1925307)) (node (node (lf 93469629776035) (lf 15033573472) (lf 93469629776035) (lf 93469629776035)) (lf 139100905971869) (lf 139103322218701) (lf 3490067))) (node (node (node (lf 647175) (lf 3342667) (lf 647175) (lf 647175)) (node (lf 1053944579064430763) (lf 128655343566906) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13758931139) (lf 130857454854310)) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363464596172608782356) (lf 139653681234026) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449731147) (lf 61030076833839)) (node (node (lf 4228128799) (lf 12080701492) (lf 4228128799) (lf 4228128799)) (lf 106115288604825) (lf 8120885273) (lf 17249067231)) (node (node (lf 125905692598437) (lf 98966247473176) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705583) (lf 69825364451407) (lf 3178785)))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 11274993704) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751483038) (lf 12986944728738600452128)) (node (node (lf 1319057) (lf 3490139) (lf 1319057) (lf 1319057)) (node (lf 3154468903) (lf 126458065109076) (lf 3154468903) (lf 3154468903)) (lf 1035941177349128326) (lf 15638257833)) (node (node (lf 720660063086346376) (lf 1089553) (lf 720660063086346376) (lf 720660063086346376)) (lf 101717107859607) (lf 12396716465226540220432) (lf 62129856913489)) (node (node (lf 35736342749209) (lf 15704580202) (lf 35736342749209) (lf 35736342749209)) (lf 33539064504365) (lf 53332555817037) (lf 3195139))) (node (node (node (lf 188423) (lf 3522871) (lf 188423) (lf 188423)) (node (lf 57728185999397) (lf 123157382692916) (lf 57728185999397) (lf 57728185999397)) (lf 106115691323553) (lf 6778806307)) (node (node (lf 29138736029715) (lf 3359079) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 125358956118106) (lf 16040583343) (lf 16040583343)) (lf 58829979639883) (lf 7584178277)) (node (node (lf 120407060603027) (lf 704517) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136297) (lf 1744981) (lf 17181909176)) (node (node (lf 8265006124671624773776) (lf 12215001142) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187757) (lf 105181121517887267174711324) (lf 3178765))) (node (node (node (lf 9887797121271134814212) (lf 3522881) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 128655075131446) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 127558718357668)) (node (node (lf 7822122132367603810436) (lf 3359091) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 15301738596) (lf 3959857203) (lf 3959857203)) (lf 761933) (lf 13429734147099646853164)) (node (node (lf 10537361557) (lf 16912449541) (lf 10537361557) (lf 10537361557)) (lf 106115288719529) (lf 6376054855) (lf 208915598639164)) (node (node (lf 29140078370853) (lf 15436226662) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 8265136760400524181660) (lf 3277077))) (node (node (node (lf 9961593105864873607174) (lf 3211601) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 368683) (lf 139650460008506) (lf 368683) (lf 368683)) (lf 125908377182403) (lf 62129454243941)) (node (node (lf 100615985488019) (lf 3416479) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916265447589) (lf 138555109113976) (lf 103916265447589) (lf 103916265447589)) (lf 100949364644900102929465414) (lf 69826438291503)) (node (node (lf 6375596059) (lf 12483354682) (lf 6375596059) (lf 6375596059)) (lf 7084382990303170461848) (lf 8120967193) (lf 141304359002361)) (node (node (lf 8412490009117514285188) (lf 116558433779736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 96111964126363120197550110) (lf 105784551419033653416149022) (lf 3178789)))) (node (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 126455112319016) (lf 127005338427555) (lf 127005338427555)) (lf 35738356228145) (lf 141302345490593)) (node (node (lf 1543675923) (lf 3211615) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 138552693194836) (lf 7449468967) (lf 7449468967)) (lf 15638077637) (lf 16712016041)) (node (node (lf 828750302635262088) (lf 11274616837) (lf 828750302635262088) (lf 828750302635262088)) (lf 101167352037526) (lf 15101206733) (lf 7583965233)) (node (node (lf 53330676293657) (lf 16644104312) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860061) (lf 68725718605909) (lf 3293443))) (node (node (node (lf 1237127) (lf 3506491) (lf 1237127) (lf 1237127)) (node (lf 89464347826474012186542088) (lf 12080513076) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557105825) (lf 7181459523)) (node (node (lf 46732801187861) (lf 3506535) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446959) (lf 136354072559706) (lf 62126769446959) (lf 62126769446959)) (lf 120410282221763) (lf 8389484645)) (node (node (lf 2214830107) (lf 15033171973) (lf 2214830107) (lf 2214830107)) (lf 66524816023605) (lf 6241820693) (lf 2089213)) (node (node (lf 6644080675) (lf 12886089792) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 139103322218715) (lf 3293453))) (node (node (node (lf 1679493) (lf 3227973) (lf 1679493) (lf 1679493)) (node (lf 58827831894059) (lf 139650191573046) (lf 58827831894059) (lf 58827831894059)) (lf 13356277955) (lf 61029942616163)) (node (node (lf 47830433718291) (lf 3252619) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405347) (lf 128658296356966) (lf 3691405347) (lf 3691405347)) (lf 14832771277) (lf 62129856929895)) (node (node (lf 14832378013) (lf 139271) (lf 14832378013) (lf 14832378013)) (lf 136901614297257) (lf 52232641470487) (lf 2089087)) (node (node (lf 88255274414894044026257412) (lf 1187952) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823350956091) (lf 53332690034775) (lf 3490073))) (node (node (node (lf 1302663) (lf 3424597) (lf 1302663) (lf 1302663)) (node (lf 499757) (lf 123158187999296) (lf 499757) (lf 499757)) (lf 125908377247941) (lf 62129454243881)) (node (node (lf 1253401) (lf 3539325) (lf 1253401) (lf 1253401)) (lf 103366442524820) (lf 16040730831) (lf 131407411994799)) (node (node (lf 86441664369572614550798358) (lf 14228185172) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638576115739) (lf 52233044189211) (lf 141304358969537)) (node (node (lf 56627600613411) (lf 125354526933016) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117051) (lf 140202833862863) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2afa61bc36f0362047261ac4950cd930c661882f0984b23a43974c2181a60462415c82b18421cba60ac1e50ca5304e2b38932981b24cc2b3893697fb07ac3294bdd88fa153a5eac3ed17f52ea60fd866e916b11f42a547a986da1cd2184c95306121ea4458c3250e6d1ea6184895311620c9406d8029004e2f3c5ea892f0f0a1dfc4ab895b129e2ea44938c0112560b5c1cd82f3104e1ea445a882297530ca45d4891e97ab0cec34f891e979f0c9439c4bcd970e23ca458c92306120c944a98937116224bc3c4877f17fa24fa458c3250e7219d406d8029004a2f344938b6b03f6253c5ed891f058a08f440387a51162208a5e6c32f17b92eb63718b9a904719d434c869318510c264a98309020e246c5e789230e6e00a4013836106e60dd4493892f123e0b5417888230f4a201c5ea87328613254c5e7892301b624dc1848bad127e1e243c1877d125e255c4a7895b179a0f641f2831d124d2eb61848bad125e1dfc5fec95b129e178c39c86750d321a4c4a18c13128d2eb618487390cea1a7c34c8693123e253c4a18947181a2ff460a4309979e248c083891b0052009c1b0837306ea1cc4493892f123e0b54178882110461ebc3d28901100e2144184895b07ca2eb43b281fb040a1b743378946861300a4012894f058a08e41848777184a1092619c5e3185d30c616a8926985f0f943b3488591ce2212440c90311012f3e083891b06da036c39c8bdb0d262f3c48f894703f608145b58926985b0db439b4c2b86da1ce260ac029004a19fc1628242975319d434d86951856250c4a383090c621b8c5d48c0c979f19d434c8693182a2f3a614cc29128d30ae33a869b0d2a250c4a38c0d0dc622d43b287a9121130564a38c15128530a66068942984f01dc1fb884b8f92232c4254c25874a255a611c39507052fc62758bf098431eb44764c1f876a0bf23e6c8a30f4701dc3d187cc983b0e6c1c14c138dc63034609876298371bd43b14c1985aa0bc260bc3550e71041e0828107126d30565fe8c0c901b1eb4406480991ce2022609cb87115d30465948756981f17943b54c0d805600a45c04c0b880a2e8a594cb29104930263718c078c621992602c6310cd1300e31886e30cee199a600c3fd06392ffe10d866e97f7178c3b3410781ca249c06d8029004e15bc2b68559020e254c49f8bff0f121e0c5fd892f12ae253c1ec8bc312460e9418e82f506be208c48f87a5058a21442164bff805600a401287370e660d7c1ad86750d261a6448f892f129e251c4a182c50c62090c3268bfd97d6201a5fdc7890f061df44978957129e256c3b389010f5e213c213842b074a0b145ee892297f30acc0454bf790a2109a5fac3550e6d2fce5f6885097e313b43b14bcf8052009433a869f179d2fbe1b3873697db23dc4114be397c61d8a5f5c8f711612fa61e3875c8fbf229c3ef4be796461b8c5c54be588f2151a416c82d1206213a3d3c7a711c92f8e5c48b2297c3206c3f0c8ef0fc12f7e47288e710a52f7648f8bdb8d3e2e4a5ecc76709ea1d925ebc07702661f143f1c8f10fc52f5633a8029004a090c162894e97a32f444104bd38dd21d8a5e8c7af12021d9a17bc2f70ca50bee17d8658979f08fc48f4bcd8052009c1d282f51042208c3d787a5120221443b2871508492f2e0f88bc98d3a194a5e3c8e9117a199a5e2c47f00cd2f0e1aa831c97830e543ab480b8f52202a5dfc7291042240c46b447588ea151a5dec69517770dc439a4bb9839609b25dbc757176b238c5d9c8f711e92ec63c48732975f2e1c4104bad8052009c16a82f106162eae59a8820975322c43338ba78f4a22e25d2c5e10ecd2e8e1a7831c96ff2dfc4054ba183e2194a5cfc6dd0cdd2e763d6882a97371ebc480876497330f240334b9791c623dc41182f0972b1e1439b487d91ee21f25c9c36b0e712e463268b59104d2e3e23e865a971b172c2a34b8b8eca2e264708b879206240245bc8b711c12e1647288e711a12e0e2cc8756970318c43264b7f91aa23a2400c8df10012df61ad873496f70e0441cc7af10712de616b8b778052009c1784b7586b61cda5b9c47d09592dc6346873296df1f1c433c8df10cd2db631c872896bb2d744114b6b86aa0c7a5b4c7e7102b232c40a4b6785ae0e6c17648b7920622da5b2c77d0e6d2d862848b6096c71c14284808a96c30adc0454b5f8dbe2b1a5aec8f711c52d6e41988bd91aa22f25a9c7b716a52d663d488b496af03941864b55840a0c2a5a9c6cd00ad2d463d2882305dd2d3e23c8afc969b1a7c3994b4b88ce152a5a4c7c5168f015c3ccc7990f712d1636f866696871adc5644b418f2a02e459fc79300192cf600680570f2623bc3db4b3b91de1e4a59cc30b166f238459ac90310592cce1f687649663081c1048b2f801a01dc3cb88f10f892cb63e2807696571b245654b298f4e23e2593c729163a235c48188e0964b0d7408e4b238cfa1cba590c21b0ce12c7e0e88658963b1a0c3974b1b808e094a58cc47d0ca12c5e069854a962b28ec33e8a3e96270cfc5244b1194922c3e1a48a0e961b2a5c33e8a9a96172bf4584c47d0a8d2c1e5828a49067e28aa582c32d066628ba581cb0315b22b8c33b8af096072c0c569867d15ad2c0e33c868315c12c06553856b15892bf657e8aff95fe2a3c2b58a9295ff15c42b38aa495fb2a7455785651599) (ReplayFast.packedGroup 6 0x11ec32d465583ca195268fc51f0c4d212e37286e700ee212c1fd4d1d8dda1d8a68dc1f1183d343e6878a9a9a33011c61b4d17951e34562b789f69a271adc54c4d118d361cd2687c6c9153d343635c8a988e771a7c39d4d0b8d3e1ce2684ca9b1a062a7a683c52b1521341623d865090c723bc4314d038d922a52680c6c9153533fe10d831a9177239c45d866699fb0b741f6838299f72ccc3b28cf987be292220ac4950ce1104e20a8085082533de1fa8cf58bea1d9a65bc725196e1d92679c8bb11ce241c3b24cf194362b2c5688a69058a0f7c212440b88162d82677cb5d05d917562ea85d300cd33b62e785d100cd33ae21e8431063533a60c7841699cf19e439788b70cd1339618082fd02c2035a671c40301ea0c72670c7490ea229da66fcac319bb1d2c5334cdb94de0e545424cd9865e335e16e83db0615335646c872897f301045fc4cd3805e00cc2a54cd185ae0b545234ccf8c6218cc56f47c391de1f0a264c4610991333601780330a99324e2df8c928fbb01dc07687c911961f72665c2d705d933265ad830a998b33144e34cc399861d3402d487f91ce21fa663c6c913cd330e4ed8cc3138e016c2df85c5139e33162b289c29987277c35c89e69167239c4594cb7996e2422660c77f0e6d32fe1f28cb8997b0b142154cb985aa31141938cb8991f18c433d8c8e997718e43768c8a997323e4418830c906f216441b4cb7917a199265ac1f10cb131e663c89e2994f2e243b14c77994e1d9a02dcc7700b6274c59fc741167e276a659c6771812320c3b34cab99061d8a63bc9e700b623d664c89d291cb0854337483597822ed439747a58d1a19ba02dc6030136025c02c805b0f4a176431685db13ce164c47a89eb0efa1e043a589e3137e26ec63b8bc111f2239c472872f067e20d247ac7a500b601642ed89cb0c06026c04b85d90c5a271c2f5875f16e632ac33a86990d3a1d8c4f189af0f1a241c47388e50e5e23d41a189b2995b1a645b94cab96e61a3c4eb86e313bd1e964ef8cad13c61e942e58caa994f2e2439747a58f4a27ac4e5805900b6273c2eb8b730cea1a3c65989d68f4b32b44f186030136025c65387a499671b8c04d80950bc21d8c48388e7117611f425284830cca18e43a089da995b1a646564cb1921232be39088d391aa234a656c05900b61ccc3c18b730bad32ae63c89c299531a3c58c4835906a26ca653c7790c5932960f886910cad328e1ef8764993b1c9418547c78f8e01da452c8a711491e963d289ce9927171457e4c7b91c62c8a638c5bb1893159c4e147a58ad6271a301cc9d0ede180c4f387a513c6277c64987328f571a3432947a5938e1eac63d89bf0f4a23d604b80950ade26ac0698365023d1e964e389b3193e31ec4df8c9d0b26180c4f38c4911c61e9447a8ca113760ffc04c80970c3231c42264ca187361d5a624c9c713be32743d58ca1064a312430c8c9e98f7277c3d58c7b11ea1e944718ca313660cfc650cb1d1941328e63d88f50f4a238c30189e713be1eac41a86c919431cbc4e98c778cea2dca41ac333069620d44db89ab01e6034c63b4c7b8c06279c64e8593178231ea5b9c09b012a2dca64fc56b139d180e3d5807d00f217142e5860299271a646494b3b801a2cec3f74c9d8f5601f403c86050b76181a64dc6e30ec5326636489de992f23fc5ce82ec9203240448188ce992b2f343ab4c938d92274a648c2d505d92d2e05a8b4a991f07643264b6f96de01da646c0bd05e1322e1028666974f08143948667174e2362644c3e5185e321e1858c85920e20c647388309907241c637c8e7117520d604b8095064a0d2c08e89aa8f57270c4e38c6f138602543d58097106a0474640c9ab0ad2271a638c38d0ead20d63d589c71386025c04a8059123220d430c8c710ad226ac08b80d9003a1ccc04d809500fa258c02d89190d3212043498497094931fe0ec82f498e30db46384c7d840a31d61628240906b270c41a89c68f57271c4e187ab106b15944e747ab9386271c63789c30bba186463a89c718e226cc04b809500b224643d580f306c2036408f47ab81b6270c4e385230136025c04a807912c6016c48c89b701fa0b5400e80ad023e0c941b989bf18fa20d43d588890ac6120c25586990902129263ec30d07ca0f6c4f58c7b8e9626ea63ac097012a01e44b18c7518f2278c5fa80fb06da047a63cc567138d31de04b809500f2258c07c80fd06a6047a63ac9c700f2258c05680fd17ea31ba639c88111c131c62b489aa98df159c4f14c6d97560c32635c6e10ec531a61b5873498cf08843394ba587be2e9242bc4270f5b1eb442b4c658dda1992631c5e30ec5318616e830c98bf0d5417e4c5d8dda199a62dc52d0f2931660728c5787b60c323cbc8f10f2d2d265a4807698ab0b541864c5383320f8c2154c498132025c19f832d189226fa628c0bb05dd313e1c78426989b0cfc625c2d7071e0bb23dbc7b700ad2cfe35b89de8f2b1e5459f4c49936e311e202844e988b0e943ab4c43817a0bba130c0770df21f2c45088cc84bb097413085870b0a049c09784b909662cf23b4c3df0ed121ae477886a87a7118426d848087a30f4c03083d0862f072418b83008f5f1d5c47987af12022cca620c3571733086c12a43cb87962e6261fc357063530f60d785d10c5130ee270848098731cfc3a18af90bc2)) (q (ReplayFast.packedGroup 6 0x18c46d2cd6f1b4721cc4824da1946a177c5194d9d8c6a36725e8c3df17a225626cfc7e31659367631b8b2e9b3721b425d4d999b320d2419f8a0c9b33284c1a18a2e9b2f365c19b83431455365e506832d141d25661c789589b27364c6ca8ab50bd62a926cac5e10bc62a8a6c9cad11566177c5614c3998722b326c8c2dd0615363e5668599157d13f627e8507095536363978b010d0e362e50d8d898ad6285a6c3c5130a222d226c2c0d5078a0bfa6bdcd7b1415360e6c18a0f069a27c26c1c339066e27b26c0cad10b322b0a6bfcadd0d0e28a210fc21f0ce535f656c86bf15d535ee4f98d6f13e135e6283849698bb18e462e4d719592166455d4cf999f235c26bbc3df07da292267cc7671ade33e26bacd6f14b231ac52b4d7395de1afc56e4d7194c230bc5234c0998122ba435f8ad69adf0fb43b34d6d810a18126b5c031005e0c024c9c4790949260e4c989829a4f063407e4b5f96be2b2268dc6850d122b6266accd5141e0cc44f64cd5868e0cbc4f84c098d721b2456a49a78d922b624d1c98b0d92267e5628599156d266e529896f1455265e55185991549264e4c98aa50ade27f24c9c56b0aee27e24c7c8d70ad623ba4c5cca1130f1b2451c4983959a2abc2b68a0692ff28dc519856b148125ee02180410ce5158643986690ac20c3a0fac1cb03e925de344872e92e727bc1b08a2a92df07645b3496b8cee287a4b3ca5306c227fa4b1c30105fe0a240fb49618d261ce24acc2d706760764176493d87b60cbc21249198d321ce2488c19f068e10b20fac28303e9240e16e83db065e0814185882d084923de33b8c088043254401048ef927223ba473c93511cd237e49888de91bb24a446e48db92b2236a46bc94111ad23564aa88d49197257446548c5929a2312456c925115922ae48e88aa9153252445448a7928a229a450c9211141225e4968896912b24f444a48939232224a448c917112100f6016803c909b008c42648f18062349a045c2a51a3501260168048808b023401a8044803300640454017802e022a00ac015011500864cd802091df260c01048e792fe008246fc97b004123764b9802091b7268c01048d79316008246ac99f0041232e4d38020918b265c01048ad92de0082455c967004122a64c98020914f263c01048a192d6008244bc977004122564c380209127258c010489192c20082040c081004101fe03f80208087010c01040418082008201ec03d0041213648880208107020c010403f807e008202bc84d00ad0036426800c80ef228403b479f91421e7a446c8a111211ef646587bc8f43232c3d0479d91961e7229ac8df0a691e6e46f879a9113237c44647f991be1fe23edc8df0fb51f5646f87d48f6b237c3da464391e2190a43dc8f1118921b6478886c902323c440847d391e21f4a3e7c8ef0f9d203e477880e8ffb23bc3fe47eb91ce1faa439c8f719a921c647b8894907723dc41d47e992061fa242cc903112505fe42c817e9083216442047c9914e1f223e0c8a70f81054e45381528157229c0554819914e225a3f6c8a7111113de46a84f685472354151472991ba1ca23f5c8db0e511fa646b87288c8722ac32147cf9152190a3e5c8ad0c8514d643d853489ef21c427b47c990e613da151c819054505fe3f6817e8f831fac0bf41538fd2054a055c7cf015501de3e580768f7b1f2403b40578f82015a3ddc7bb00ad1e863de8056801b1e84006479f8f3e00323cec79d00191e6e3cd800c9ad319f433a8681144607c45c7484b8dc6212a598c03916612c2e3958b0a8f2700a43c94ce78c62339a6b3c3750e75102e021840a9acb1a6c5dd4d6386ea3492671c35919c530f63c38c3c96c7010c5b140ef806e03ba165c09105950b2604882c88343023c0d041a3811e068a060c02701810b1e04882c683bf00a40ef41dd80520772076c03701d9083601c820c841700e4105420f8072083a245c03b0915123e01d848e891b00ec246446d805611b2235c02b08d514560498514808b009402245178126145a693c2831a4d346e04c8d6299c30d8c68d4c3b806630ea24bc043092d148604d852081af00bc06b40d9805e0362168c09905a106ce04b81b2809300f402441b5812e06d25b0c04316c103e601f80f881f700fc07d42258082089207ec03f01f90b4e04c82d2836f025c0db4229808208a2113c041044d1206019848083f300c40fc41f7806207da0fac03103e9132626d84c899bf338466f43d380660f4a3c9c6310c7618f400681dd0f2623bc3fb4d6385020b4a6b0c19f067a109a6afc519094935760d8862e96db24043b248d991ee23645b64d5b8616356664287649aaf1a5439c4d5597f62a3a6a9c5e3151d35461958b569a9f19d439c4d4d9a1a2a6a6a5c68315353526023811e9a671d1454f8d331535351e176882591ce20926a2c5eb15211f160f7865282ab055422547b99a7e1bc403b87c511e21ee436386c500ad350e2958a8e8f871f0c03b4d418bfe1dd269fc5af1a7b0eb43ab4d3b85420a7c1854d3981760eb41774d37829e0bba3dfc05711421efa69ac599152134066808a949a671d3c6864d31953234be35c8a9e8f2f1e5c0064799858e015c3cc881c90bf237c42f4d2d816a0bba42ec8f110b934ae0d88afc9a531a7c57e4d27839607e2692c0470239348e34e87389a43081c31e86668cb7) (q (ReplayFast.packedGroup 6 0x285a73acbf305dd39ce07289ec9ce30b5c1cc8e6f817e0bba70ac9671c2a37563a18dd49cdb006400a80409cd70bbc0a083829cd31f8c4088263070e02840994e6790222cb2732cbfb1561398e0d0861690570764343882b199539864128e5f85de397605a85489c2b259c2be874315f6385472dc5e3156138565138e5f1cba2b6c72d8e149cbf0ca419d8e5e9c2b1d8c70a868d15e61b8c5724e5b9562396c6fbc90d0f5a241441d8907104a0b5c1ef838f1bed397e1a08dd314b939765138bd11562396e2b68dd314ba2dbc7038ae4913b015c44e85b69cb30a6c5eb4e578c7618f45974e558be217bc71586410f2e2cb41f786f30ec9394e3708b329ca31a34727cac70dc62b2a2d5c5731415169e2d585a7168d39361a18e1d85ae387229ec2f10e4614f43264e4b8dc62cca724c45908d92eae5d589589c8f11745e886330c6e1e5c00687f110de068430b84cd09ce12ea722c5270a521e52721c7330e6e374c721837313fe27c43468e071401390e71f8e071491390659d81a09c7f2a043468a829c7b02f44f64e3b9c5621cc299c5330f3538e61ef834918ed38de3a08a849c6b1d0455d4b4b83b218c45a546d98db2015c4644e338d6e288a718c9d513222d226e4cdc9149d38be0ec8b4a9c5b244449e8a0b06c2297a5a5cbeb17da19345a582f09c5718fc714c53110e5389e10181ff165d329e653872e9c4b313411a84249c47119c3284e21944a37f45784e1f858a109270ec39703ae0bb270dc243048206ec1074e19858a244270bc5330a6204b45974da78fd616142c38df30c7613342738127097621ac3db496792ce369c6e04e158ece35bc1ef8a5d16fa2a2a6d3cafd1b4e384e5688e0d956615945504da79b2638345478aa314662a9429282d70b2a1d045558da7120e24143f588710d521612708c3df14f538367068a311c1f159451b4e0d8e82364c16b8b6f1c1a148c2b28ac91be62b1a706ca91152e2a642958df29bb3119c0e8865692cf259c6fd8dd89c172fec6b08e098f5a2432703cd6f07da0ca4702c2051c01380e0e886529c0332146c84dff9ba629326fec2c5067610926fdc6990e6537e61b9873c9bef0bbc1c18d61084e04fc050816b026603043ea87e49beb0fb41864df38c721bb46f8c8731bdf24143b14ded8fa203026f5c47d0d3219426f4c74115bd376e346866c9bb3259c6ec897f1bb6378e57c8de195a2377e2b58ab29bb7364c6ed8aaf142e0d0c6ef89070f4e36326efc7411b4e2aaa6edcddb1b26378c6f089070f4e37a46ef8acc9bd315ac6e8863919522b8a6f3c68f0ca1379659686bd168d37866f0887117da375c6f2856b156937961a18b790ece0fbc1f887630e4615ac4c489cd0e822b2431f86410d5a1bc42c587c7025e1e6a6f1cde31bb7376c50d4de385ae3784439852b156a15ac55f4de191c624146eb8ddf868636363978d7b8cea2c624b3cd931af62b6c50e8ac514722b7455382d716022b646c68907121a209441887ad1bbe2a041ef833b071e35846658425045a0c2c4b387369bbf36a46d5c56d13fd36363a08ad518d62b5a6bdc3791b5635ec6c68dd9959e375657b8dcb8ad62ac26c6cd931b962abc5598a17126e27144c08a33068636340ec82d711c623845f68b870e820bb43b387631bbe2aaa6e5c97f1b260b5c6e58dd51bb22b0c49d89851392286455f81d90686363447188e10e822fb45c38abb05da1d9c3b18ddf8de21b0436183991bbb0fc41f78b489bb30b5c29587e911c2376457c8d8d145137666ec8ddb8ad628926ecc2d70a5621cc48287e911c236346ebcdd118d62bc26c6c3431b1937566e586330ad637463a08aea9b970b5c50d8ab5159a14ac1a18d8d0e82238c564863310e535ee29b8d931af62acc5588a17126e26045518a3317a2076416b8741155618cc6d38907104a20c43f585330a62372c52683ed06520c2c1868ccb05e207f41cc87950fa2040c0604dcb96ea29ea6d3cc6b155935ee29b8d7b158624ec4c28a19146a2b045e881d905ae1d0455d86331b4e241c41288310fd614b42978dc9149e0fb4194830b061a332c17881fd01ca0e643cec0c10f3a1f5a6e4cb7514f9369e6358abc9af714ac6bd8acf1486289c57d856d05ae2f446e98b6f14ba369c5724d7b8a56372451b856d13de2dbc51d86311b9e29145158d7b05ba368a6e4c52b05ae37442b68dc91452372c43989050ece35ec1ef8dd29b930b5c6e48dd5151a256441087e90c622dbc5734dd59b52282a6e4c2d717a2374c6bd89070fd618c46e48b6f150535ee1bc8cf91b5235ea6e9c73706b60d844fa4dd185ae2b443a08ac90c6621cc4828c6b1595373e1b087369b9318cc6d48dc89b9b04bc59e4dcb8c661d045104dc98e82280a6e3c7d50f752dbe349873289e700ec1f7876309e62dbc2464dc5958a2a9c2ef8ab69397272c00c8015002e2252481c2c51205370e16b88729b572bf46d5873f1b832a7c6dfcacf1b7b15945584dbb8d6e2bca6d5cdab1b7329a45318db78aca29926d5cdab1b6b28c451b8db38aca28ca6d5cd931b562a8454a8a1515262a3c5e88a790ada36a44fb4dab9b562b146d8c565154d36be31e848c8fbb0fbc3ee47db8fb61f1a6d5cdab143636b62b28a169b57364c6d58ab3154a2f442b98a7b1b5227e26d5c5690aca27f45688bd114fe36a61b987369b4f) (ReplayFast.packedGroup 6 0x92002c10f0afa0b5c1cd8e6b1cc223e4479882510722e1c5bb8ccb1c3a0bbc1c1838117f61d943b381d301420a6c2f381330fca1f9c3ea88150182098c35787eb0a6a00144e28d7c9cc30b5c1cd8ca10b2635543b38e61120d31b61848b7718da249a735c2d7073639aa6aac60b1941043e57e8d5506520cec1a0810e9aab0b5c1cd8d5514963af4735cd3f11f223cc41288391cd53af64e089330afa0b5c1cd8d530ece241c482882510622ecc41d830d19420e0c0b985ad1d2535562be8d551bee2dd453c4dc79a7e2ca469c4d7d8bca179c16b839b1afa23e4479882510722e1c177838307021d9405b8e589afb17942f382d7073632842d68b7b168e1efc59688c71afa1d944838905104a20ec74983829afb0b5c1cd86f305361bac1c086d7107a20944b74b7b85ae2dea414cdc7018100061f683df0002283c5098d890f972dd451240019ca2259c00083250e6e259c728800106860fbc1f882d707362a744ce89e1004a20a447c88f311fa20945c388a51da2164c75e80531afa1e8c43c87cb03b20bcc0a386170d92145a3e5ca9d15b21f2c23e80b5163e0bca75ec59306862a741f783f11d7a3b32768cb0915b20764767ce5d05e53b3601289e1133a278c4aa89530b86171c0338271168e35f45964ebd86860d0401283df13c226741f783f11afa1ef43fa81a109a6185a6bec7630de2266e3a68aea90532a74650859316121d346be465f83ae0bca012c5e3155d00061ef83ed000200944de8b751369009600083df07de0fb41f8857d05ae0e6c012882516ee332c70e82ef12de074c05a865f1a7215b40848a8f0a92164c65088f311fa20e445287b90472185c3efcd8715591ee64bc8971131a0d6c48c465f87360b5c41282ef016a0f7c1f6810f0a96374c23e899a821f374c52540258afa20f447c89071d7a328441388211052182c30a880b0fbe1ee42b680251302197a012c027004a041c087465f8ec615f432f8ecb8dd22ab23dcc3df0f720fb41ef8ec70ec615f432f86e91ba6296211cc3ef07e20b5c1cd85e504713b2635582628cbf0fbc1f887bd165a1f9c32f4ec792f236a44b247b9923636a4497465f994216b41cd8d3f07de0fc416b8b470f72075c13b86d504f60e1c09980a9000e00243f486430cbe198411d4ebd91f232842d6839b1a7e241c41e83ef07e20b5c5bb8ccb1c3a3af474981d30f6e0e1c407826313021a9c63148658ad62712000c39b05ae000447c882505de02d466581d112de1f2c3d3872f0cea15ac57e8b8f154d1f2e54e848f916a2b6211ccb2d168e1b14734400187de0fc416b839b194234fc2c985ad1d8e08e441287a716ee332c70e82ef12de074c5a387bf0f4202d443287d70c16184c3e485770182002405287eb0002123c59647c98a922a72247c72f0ad61a0424787cb0f721aa43b187c912153b1e1cd89e1138220ac762cb0913a108e611c8ec381fe260a75ec907107a32842d68d3f07de0fc416b839b1996387474981d3168e1efc1c38b2d102e179413187b90ec508e675e8ec3047215ac4a94ec38ad6267211cc90718c61b742f18ca10b5a164c69f83df07de0fc457e856b16122b644d381d912de1b544138b4710161ecc40e8b2d008a0b2c60d824304722b8c33a8ba89d83332c70e81d316793af6650859307362abc4158b0b154d3ad623b85469d270b5c70e82ef0f4202843f381329ca3394473fce9315a1394616b8967073639fc75a893f139a39440388aa50a4617d475e87669ca30b5c1cd8e51154a148c7478765120e24143f5883b07021aac75fc74d15913a3e3758aca9ca33a3c50d89cd127e15f416b839b154a148c7288ebd920e24143f58bb3107632841c085b10b661aac0e382770f7e205c1314e51931224fc4e68eaf067629fc1948a5107361d945ec87bd00ee1f0c3f388171d7632842d885b30f6e1b545628e5116f93aee16b88f911e620943f5883907060e040e386af04c601440eb81331d7302e41794eaf85ae0e6c75b8bd9120e24144128bb3107639c470e8ca1070616c475787e10f6d3ade16b839b0f7a1f0c3f38eb7194216c42d987b716f7387413b8b7b10413ade16b88f911e6209441c8eaf07053ad616b839b0b5232844798839170e0e0c1c087650ece2fec2f38e8f0ae6285c47c857d07363ad4194833b1bfd3ad614d882505ae332c70e82ef1d5e074c29c87e70fd62054759c6af04c53ac605f82f29d5f0b5c73882ef017204ca73fc96707da0f7c7478e7f14a22dd453f4e7f87be0fb47578e7f141d3abe758834107be0fb47574eb18b52328447c882507be0fb416b839b05de02f4757c5651bfd3ab66e989f09c2b098c1c3496792ce3854755c74314853aa62f18a329d4f28fc3718a3a9d4b28f43708a3e9d4718dc31a87969c2b259c70a8743159d3a5e56586e11591385670a8e971b793a8629385290f2d3a7e15c844e9d3b178c64d4e9b8dc638061028e010ec93a660e6826a8fbb0fc43ee4e978e86259a74ac52315653a4e2b28ab29d232a341ed8a5e8fb702340488242853f0a5414f823a8c23184421340ef861a34ec3ed80ee9d1f14dc57e4e8d9cf6098a745c6e315052da60998b6904c53a2671f86e3150d3a1e56b86e115a93a1654286e1150d3a0e3198aaa9d030dcc1ad89f09cff15cc6e94e7d8aca29ea73dc5271cf318fc3f54e778bc6)))) (q (q (ReplayFast.packedGroup 6 0x1d045554eef8ad62ab2776c2d7071e35841c18eeb90762142772c5e31db22ac259bc681040a1cbc59b8d909db31d0c6c94d3785ae0e6469b4e599dd237d626b8b469b1b2cb4628c81104c5308e2b88a4a92cf0b5c1cc8c508003259c0008a45146e308c51a859912fe363476c89049b1b28dc51a85e11be9308e0008967148a26c44918a37141a15f46c68e59120e2414486883110763b642d685af1dca28ac16e83ed073a1edc3f08c23066a3bac1864c2385ba0fb4611839d873a09dc1c04c2393de0fb42d785ad1362248c3db87e10e6e0b741928373061a28bc7698c229dd73b4c3aa83829dcb1eb46e789ef1dca1cda774c3f107de2cb2772c32506b636745174ed997662f0476c856d14653b665178da913dd39660008a451b1a28dc7548df59ade1d9c51583df16ea28ba6efc6d5168d36be16e8df49b3b0f7c3ef4d8d800225fa647c381070a0b940994b398d02081459c872e86ff23e447988590b0e1614097837f09de36743f547df872a067c21347cb9366005400c80171159123e6c88a2a8003259c000848f14523b64514839b1b023284479883905ae323c5618383024e04bc73f8aa111fe1eb442c88f90f4e20c44128ad119963874177896f03a2074c56e87df15f2364c6c687cb14be040c1864d8d93d226944ad80c10fa21f5c55987950f4214ac69ac4b10b09323e5688ddf15f2323c50588158ada2aca3e5cb75151a24441628af4891f123c19287cb1b1639623e5c48f0002259c194834306821f2c69a8edf102a2afa3e5c48f06820d0c19487cb1a6b29445668dcf13f91f2e24783250e6e1f2a40aca4f1b9e27ea3e5c48f06760ca41a1834112ce000440a83ef07e20b5c55f8d8f12a626744f08ca111f223cc4428859170e1d8c557852b0fd616142c384ef08ba04bc59687c70fba1e5c4338daf0ac51ee62d48d34891f00044b3848f1436286476f83ed07be283c5098d8b0f95123e00082d712ce0e6c2478ab50f7236344108b9d10722e1c47f83830ece15fc6504d8d8f7236341cd8ccb1c3a25bc0e881d3158a3b9455a89cd127e262416b839b1942135c2d287bb1b262a943b3852b120e24143f5883b0706194c097868d0f3618ec5634d8d956a0b5c1cd8afd1dca3284768882110723632772c8f3170e3b8e6c987669b93238c470883b1b1b2e1c1c1857f0ecd1ee61f683df14a229fc5ba839b159a20ac5628afd0f722e744768d8c8f730e6c566882b158a2bf466581d10f7223e43d387df8e5e19d45c747b98736332c0e981d105ae0bbc70e8acd10562b1455a83ef07e2273449f89891942135c2d28b470f7e2cb440b88c70bde1ee42668ec11c561b5c34486e9194d1ee64718ee10e5d133641d80a4891f00044b3848f099a3b7c73088f3170e2fec551448f87da0f7c24787b9173a23fc65085991b911ee624783df07de0fb41f882d707362ddc70e82ef12de3b8c2cc85e1194223f44528ee51b8e15b408487b90c2e024c3ef4ee592de390a771c3df07da3722247c4cd05ae0e6c7718599194223e441282ef12de02d4772848e9dcf057c08f4ee58ad622d45534ee3957e15ac5514ee18cea194a266c2d70736133476f893b130a272454885a9194223cc41c8b8707021d943b38bd90536179c75b4edf8b3217846508edd979a1d9a266c3ed07be2bf42668a91149629e42cc85e1194223e44798825170e25bc3b18a9516fa1a345ebca970dc62a6a266c3df07de0fc416b839b0b52328447c88f311fa209442c8b87114a2ddc6658e711c3a0bbc4b781d3017202f45eb85e10a4a1d8c2c287eb09de1ab422e84cd1db712ec437805712be0032266c04f099a185c2b281a10fde26043e14bd7817a16a465088f310720f7c4c289c90472390a000c00114522f5c76cc32906860d0452f8af91b9e282a769c173014e04ca768c39b05ae3a3e17780b51ca332842c9854897af39440008a2905ae259c1cd8bd711f22094177896f15ba02d445a8aa0991f373c52f83db1b522a325ebcaa11452043c57c839b19422f5c4138b590b262a842a3846716122dbc56e8c8f15cd39ae318867b0c992f5e2c98bd69cbf05d4749410f95420b5c1cd882b15ba3b441cd882b15ba043c5504bd785ae397a052c0a1014a0e1c43982991d910006728857d12ce000450d8e6b17ae0d0c19d8341159a3b4c53f4bd7939a24fc4c482d707363b5c47c88f3104a20e45c382ef07061d943b38bd902820284747817717ad3b5e16b839b1942135c5bd85b5028a053c1c182ef1dab209441e4e6b87be29fc735834306822b34769cda913f939ae1ef8a7f07da29447358b75159916d62da87a1113539ae54982d7073620ac5628e6b1da323e44128ecd85de3af605a88b49cd72a4c1cd882b158a043e65080058b262c22000ce510afa259c0008005021e0c946c48e598e6e28926aac0171141043e48f89ad05ae0e6c735810f0ece241c4828825176620ec66582ef19420e0c1c08275037a02842d687bb0f7e1e843fc88170fce077409986bf00e2098a087ce6b12d226b416b839b0bce17946aa88f911e6209441c8b8705de0e0c1c0876501423962002c2d70736043c002832506520d0c19d8341102a1d9c4838905104a20ec1c1838117660b5c1cd8ca11a7e164c2d682770e6e254c4f087bb0faa2c2456c81d905e602840604d7d802e235240ac5e31bfe) (q (ReplayFast.packedGroup 6 0x35bc7408e5b0ec63bb63718ec29dc7250c34689469d87258448c8e8f8d922b4a72dcaad0e7219d44ee894f0ece0fbc1f8853705ae258448c8ae115ae306c0ec86311dd21f0c42e8e5b11f222cc3f5864d0a5a3996369846a9cb7328469f85ad0daa1eda6d6c25d07360b5c1a08dad1bbf241c482882517663a3a6d6c02504ba15b46b78a4d0ec60d043b382d71b8e0d6c32fc96112321f444cc865e8fa31b243718ad28cbf253c4ee8ae115ae306c77486d31bbd097612e865f1b5a285232fc25d1cee14dc12e8001004a289c3c28a1307be25a448f82d70ece241c482890d104a1eb478189ed0e8628643e8865f141d1f4616b838f07be20ec1c1812f024e0e041938c8919960bbc14b81c104ea1f4232fc36112c2246450f8a1d142e18c4295887284bb0094000865f04ba36f454f4e478a462ac26eac37312c1097616b87850e8609746ea83df071e0cec162842510a62144427882510762e1c1778ccb1c3a0e0c3b3876517b205040e981770bc21bac3708985139239a45964dd585ae29e453e85e10a4a16546ea8907120a1fac43885850d5238da6eac5e106f21d8c67c85730dc6396c4fa4b8186c2258212ec2d715362af44cc894f13ba2a1c72385e10a4a16541ef838f120a20ec438838104ba22763a08ae88b4f2cb43de85a70fea398a32fc2d70a6e197c44e89a112ae2b042f08b8115160f7c1c7833b0ece241c482890d104a20ec3d68ccb05de38741c083831e0610940e98127025e0aec3e84b819baa241c012865f113a00045608b8114120dcc16b8ac112c224645588ae51dda2b6a6eac0250cbe22740008ac1170228241b98af30bc23b0c3b14b819cca241c482883106820b5c5c083ed1e152e066ea8b809ccb2bcc2f08d6f0ec637547614b3b8682259c70e8b46913b14dc01280010f0a22747328907120a243441287ad1dc62cec786c3df1bfb0e3c6fe4b3b8a6e1e144828907104a24343d68ee310620b5c53e89f51e1a35dc5248329061638740fe85e112f226f4497890510e2241c53d852b0fd6375c59d4f0d8f0a0d8439c89610d322a0c53d8a811ddb14ac31887ea9dc720ec16b8abd1332253c54383df071e0cec213842505de332c1c183811c3a067415d80a103a61f4606087d1101e1e5471582629ccb39941ef8ee29ccb000401287851c8e22741bc8a7d13ea17843b18cf90dc6396e1b089611505391e55e8ba5150d37de1ef8766913b00040128785113a24343d68f030ada29ea5a5c4fb0a4122761a08785113a0b5c3b3876517b217842f38985139229f455e838f1e063bb437588530f7a20943f3896705de02dc099489d8f0a0f7c53e8a870bc2218e6358e368cbf009429b857d0cbe1d0c7328907120a24246fb88b3106231bc4698a8b1c8e28241b98af305ae353c72d8b4b1e1a22744ab89a10a6e258448c8ae515b618c465986cb180621cc3268455046207fc235872110b6144443187950a5e122a786cec315e52d2e6a782d71695391e16b83411c8e2974785c30d1e0b03945584e4786b62e066a783411697258448c8ae516962b6a32fc02500020fc41f783df1c8e241c48588b3104a229478283250e862bcc6a78e5b113a0c9416b865f07320bcc05a854b08ce258448c8ae517022b6a44ec3251e21197e1928f0b12ae279432f889c9e171b34787489d8682255c4f289a1064a398c3f88b470d963c3a32fc57d0a6e164c44e8549016a0e5e16b83970cbd3c1600080251c8e242c452890911a6241441d8907104a0f7c1f68743151637545798d4f1cb60f7c54589e513420fbc1f883d90afa14dc7828ec31e163c341cc8ccb1e230764787c91915b53c3670e82d716ee361c73187210c2e1fc415c8193168e111c35d838d05de332c0e98e689e17387416b8b771a6e2272782c3df151627944d08e1d05ae2ddc1f783f107b214dc4b38d871d861c8415c889d0c2e064c08484471dff0e341774ec38dc625845724e4787be391c2f18a7b0f0a2ac2723ce470e862a2a723c78515e631ac3a68aec9bab0d6c3c28a5c804b009400087530f15372e5c78a1c9b132ed465040259b96241c3d3802514362b341a1872f0b2f1a24565402595fa165c01285971dfe39da2cbcdcb120e209416b80011baa36245128af712aa278c55f8ec31c8e2b8c578859704e20e5c0eb85d505e602d43668bdd15b1369e40782628b2f27844ce8953120a21c43c8841d1c8237cc4398dd71b4e18c42cb87bf0db7231c36d4e418a562aba6d3c90b114a2414438890710e6375c2c38da70c7a18ec097812d1c82185a723cec3144a2bc45578abf133a254c48588a5120a21c416b852b10e6375c78285930b0e391c2c24dd78b36375a59dc52b121622944828871120e20c448483ed06160c34100855b01d203ac6c38f090b2e1614731845d16753c265a387b7165a1e5437484b509ed391e097812d1c8e3c1e6548ad89e0b2c2456c87410d6e2baa781c3df1e030e3c6b04d899b123bfe6e589070f4e0d0c397856b1dfb1a245564e25871e38926fbc33b1bed227626b889c9b97372c5678efd1db22b3a77ecacb18d63b963a08ac89baf049c2c34dcb9dca372c6eb8af69df731ac6e8448d8182002404f848d0ac53be616b8bed10e20bcc0608009025e3bce25d858a9b973bcc6e54e639b0e398a77bc1a11deb1ef43fa4ef39dca3bbc635856b1de3) (ReplayFast.packedGroup 6 0x354e7068a290f0a2a3457a82c5071e371c5f688511aa5371e5148785151a0cec1c78d9b85ae3b326a9ce2d123133c631f879a8b5b00942d68af898a30a4c120465f8b8a1522307c5c5161116b60128de083433bd40d140258342000401285ad159e0e6c50d89cd13120b5c565860f0cbe2a4c678876717b21d946a988f310720e0c0bb8c510b4d354e3708ac91942167c3a68ab499e32a4c4828bb31942167c35c8ebf156921be0e38ec88cbf197c4374c518afa364a594c82505dd21be29b839b139a24fc4c482d70ece241c4828825176620ec650839d07060e0436786b90d9205142da87bb0f7e015c56287b7025e16043ea881710de1fac0e382630f2a01d431d8ac70d1a194c0e88b6706823be2447c1d91d723a8a434c5b10b66377429f839690bb1efc40b839b05ae397a38bc821173a2e1c47f876319421ba4356c5b10b66223a32fcd930c271ae475f460f804a00040d085ad0f1e0fb4528835b15962b3c36489191589179e3648ac48b5b286c4e6898905ae0de43c28a7f15960f7c1c7833b19e2214c428884f104a20ec5c38e1d19960e0c1c0876704bb2f643b281d302ee0a6c59686e118a106860d0825d0b5a288c76f85788b5b00940d0825d07da0f7c5078a1306b6288c73b87390b5a32844798b870ec61b8c50f868d0bcb1b2450e45ad944616642bcca1909db1ae43a68a208343097401280010c26068476f839b09da179c2f285e30af216a465088f3170e1d944c089c50b4f0b5c479883907020a6c1c188f9104a265c03b87bd165a205c3f38ebb0a523a8409981d31d6115e66a984ed8ece24145d98ca10b521ee454d86b90e9a2a62246c6990ca5096e5948ca083431d4c0d0878e84730d0462141a187da06842f1825b1d020b0454789c51302178c55682d70736328447c882511e620e447d88d30ec2123427686d105ae3284479883907360fc405f85e51dd21f8c2f080b902660e1c47c8825132e08e40e385390fd513b617982370466076430787211e41123616b839b132e17845b382ef1c3a39c432f42c18b522a3a12dc39b05ae0d04160825b12fa16a405e8ca106ff2ca417742c18ae6270212dc2d70682371c2f0839b04b6328447c88f3104a20e44cb8b6705de387432f425b85ae0d046e385e50b5a16a4499888f153506861f6839b1d863a0478e88f311fa2e1c45287631bbe06842cc8f1311e62e1c3b182d711f220944cb88fd114a216441c83df07de0fc4395825b0a4a375c1bf87eb0b0a169c791845d0d5a01546cd8ee884b71d8c41283df07de0fc416b8a9b18d61ba42bc41a19e3a23cc5c387631e263c7447e88a51bbe23cc5c38763107223e4442882510120f7c1f783ed07e20e6c16b81a100a201540eb839709da123405c85651d963ba43d187c71dee1f8c43c87b51002185c09980450a2e0e1c37182c10e2e096c107823c891b0fbc1f8848c89db0fbc1f885a9091b2a6c37486e31dd21e8c3e9886901822a3c297848c83433c7447e88a51bbe23cc5c3876305ae0e6c47c8825132e20e478f8e630342014c05f82f303a607642768f231dd113b643f885d1d421fac724854283431d8c16b839b104a265c1ef83ef07e2169c0ec82f3017214e43f58ea30fe23ba40d084ed0c2d169e79185a71e41398e3b182d7132e0f7c1f783f1153631ac3748ee90f7a20443fa8e631e221c4c30b4f1f8b5e3c7a6efc9c10b52377a791c6e91e43246456b4f1f8b5a16a46ee86e915353c7665085a915361b2448c8a949d870fb41cd82d706823b0c47c88f3104a2e1c4b782ef0ec602f45258a9b152a0d6c3718a971e1f1a3439c4ec385ae0d046e383ef073632842d685a90b3224cc4e0897d15361ae43688ddd0f7e1ba440b8763120e2414412883b1cbf2d9c72f8f0e8c2709743a980010f1e09743098ec31b253c5e3678b3a9e2b001c050839704c53c2e11987209dc71b443648ee3168d3b0e2f18e5b955a1ae46d6c74d1555268e36489fe932f009c01482f2911f1b446ee465f83a608e2309c25d004a0004309865f132e36b44478905176624644d1488f932e1d8c371802504ba184c000865f1b5a3b0a2bcc7bd1dd2223c408886d0af23c4477b45798c2e144c2bc852b0fd6161422e84ba9bbf024c047861689e71d9c1f88d6f09e61f742b14dad9d020dcc1f68edf13f5265e000802504ba184c32f8999140a2af41b98599194223cc5c38e5a8cbf0d046d686c91bbe197c4828bb3194215b44cb465f86820b5c6e3865f0ecd3bb62cc8ca09bbf0e6c16b873106b6377c6b78a4f14a6166465088f9104a2d9c0e88b8e9b5b0b5c1a08dc7157a166476f8ca107da23cc52c8b8706b6197e32f87628c27009412e839b1b5a3c2c4838905121220946378bb31076234c6508d3f0b2616b478a86c91e2e184c730cb091319184e1cd86d10d7232842d685931a7e0b5c7768e610702152405a82f3046e08cc2c98549016a0bcc0e980291e36184c3904f1b8dd6098c40b87bf1e331d344ec4eed8da232842c98d3f07de0fc41cd82d70a9202d417782f3005208cc78c82371dda1c8278cc0931b0d3c5e1928e8107da398278ac2d7129e277450283730a9202d41cb82ef05e61efc11b822f03b2231c56b86d718ba1ce43468ae09e1735bc3b18e811e163c4e4cc86e312c22642788c05105ae051c09f82f31e1f0e1c0e982629e17))) (q (ReplayFast.packedGroup 6 0x28947268e5d142d3b2643a85149cbb289c2f58743143139365118a1705ae393472cc567142939363a18741143228842958c6b1be6241c50f87eb0c6632a450e425d84ba397a71cc50f0c5938b670e8e711c592cee59686bb1675374635b8aa69b0f00d401c898d17bf076411f48638126024439046b187de185637587648c070e24358858a8a27144c77a45ad805e00cc49a85cb0a9d144e04b809b0c0618ba11ec001047a38942d68af31516144c1ef8bdf1cbd16b671286151c4a16b45788db3151116b671285ad1b6625dc4708b8710c516b67128a8707be38e43b38907121a20942d6423d847a37446c38af7155e17ac3a18abe9b0f00041a1897711d223845c38d87000239747264e55806200cc32c4e4d80020b5c1a1897711c623845c38bed16ee39347648e711dbe149472a40ab8a4a0b5c05c812f0155395643985ef10e227144c0874115561b8472a8765025e39646ee84b30b113bd604b809b0c593b7e3a18aa29d930d0c4bb88e317da0b5c76481d905e202d476587411a253b2e2e585489d932a9c6f48a8e9cbb17ac2b38e5c9d731d0c4e44e9f8f861ec63d880449cbb0d0c4bb88e317da0b5c75c8e9f0b961d0c72e8ab69d7337a474fc743152137a62e58b089ba32bcc247caad0bd6398a11ec48f00023ae46e889a113ca2bdc28983430d1223a4470880b170e1d9c6b7876307b20fc41f78a5d0dc61ba43e387b5100208f4504804503620d6474f8e1a9ba300046f48efb120a2abc0008de905ae374454e852313c226744a9887110e63bec48387410e862bac55f8e7b0c821af43548e269d63145402b88789c4f162c2c2812f024e167459e439985ae0e647584b4196821eda6e8cdd11d9224146354de9868625dc47188e117da2e1c3b18c6b0dc637a471385671de13b266e88743157e14ac4398df30c663c1c5714de985ae172c6f48ca91d9239760ec8e5d05e13b263a08ad49d732bc457983431d721d9c48387a70e5e19d43438ad716323b0e54d8ebb8ace2ab275cc95113be0f641f68a591bbe28140d8835908960f241e58ced0a3e18ba740c52b1cc71d0c55e4db387be397c7048766891f00042478db30f1a1854712c34306762a2230ace251cc63ae430a86e11d0223b43d68e5f14f53ae67128e631d7218563b28907121a1e9c3d689770c293ae62f58e251d531b84750c7431c693a064bb8dd09cef159c53c4e6387be29ec1ef85eb0e8629f212ec85310a2213c412883b170e3874665838304ba0e0272fc38f1c3d392653e8959156d389e3a08a989c4b2bc41a18a87071e38864158ad7155a17ac2b38abd12e62a6a6efc56f155916b63d685ac9b671e1c57b8af30a2623a44708b871b0f361c3b286e115622bb42f58d9d8e9a2b026c3c8d3047a2ac41f68a5d14120d640d8876107b21a241a185dd0bd62b042b38a9f0b7625cc3138adb0a1e20ac390838d0572111a4b9c5bb1611123e2478767120e243441287a70f5a144c3c3861506861cbc1a186890b591856544838f1c4116b65788e25150d123e1ef848f120e1e9c2898787151236644bb8a868a272bdc579834312ed123e1ef848f1516218c543448f8ec61b741f783ed07e20f6416b87871342279457b8af314ba0d0c34486e30dd21cbc57287c711c623a43da880117da202c11e8a09008a06c41ac8e1b0572111c1c6882b05de2b6c05a868f023219bc33680f30442124c46d423d8ade2ac20efc615084d04a61a38d9c821f1d3451e4001821e291451b8ea90001049637582bd0249039e36880e70d9e1eda073c5af073e1d5a000c10f148a283407385ad00021d4c3c78a3f136225b449189730ece241c404883118de123c28986d1025228ac16e8d871476378410286c90cd6199c6c8831308b60cd451980eb01d212243cf87970ff61ecc59681df008a0af411e4d8785ba25841928373061a361c4f7451392e61d9c48388310a260c941b9835b13de28ac16e830d1b0f0394519448f8dba1b8c51d86930cde07ec4b0832506b6123a4b9c3ed145604a61ad86c90251144e3428129923228e2073c10f148a28dc0008a430b5a1e1451f8ea901cd0496658876481cf28345178a370a2628bc1928a3707be0b143b3890d0f5a242446989051076241c63788b3121626c44b6892312c224646a78a3b14721b8c6f08cb30c621b2c6018721045e080c36685111cd611540738a31024a066421483930f6e39143ca82e50fd5049628882031b0e389c1c9812505ca0e0a073ca2f136225b44918a370a6e11ac519885b0f861e540cc812901ce1f02289c3df0ece24343d68a0d058a10ac0cc842507220e4c0cf890911a6241c4048ddf0a2636cc5184513858a26c44b689231c921c842898d87168e1ecc02282410402080c4b989611475392633f8685147632a451c4e2d8d962d1a0cfc347033e10aa706c2051b21378631e81ff0ccd377e3708741147916b64bf810f804a16b457a810f1b031b2456e410f9452043c57c8d811b8f0c9448c4d819452371c56e896f173a23fc6508d730e9a36026e3cad11b8e2e7447f8ca10b2616a45848aa09b8f2b447068a29021e2be45b38d5383a21a645c7410f95a20d0c2b8810e8b5b00940008afb0b5a2b445148785151a2bd4162833b071e27a44ad8d5315ba07644ac8685104e2fb4405885104862444216819d008a1b2c36687b50f75) (q (ReplayFast.packedGroup 6 0x24244428bb31076234c65086d108b216cc2d886b90dd21e843df87e7102e14fc2cf82f305ae08dc0e9823304c61c841c384e91da6158a1cbc52305ae1d8c63586e30dd20e5c05c87dd08b223e444287eb0ac6116c27944598d5a32821cbcee907360b5c1cb82f303a607643898ca111f221fc3f5854308b2190a389c5b30b623772052c45d06860d044f0899d12a60e6c16b86090a6e1c4c55f8869120a2ecc41d8ca10da2168c2d286c90f6e1e8456c880f0fae222417980c1000e0292444c1d108fa1962434c3ef07e21d8c37487c7111215ea3e9c5a30b4a3772389c34309631ae44cd445d87360b5c65782ef08ba12c43b38907120a1e9c5d98977194214fc54e44b19b361f4c29587130962241c48287a7176625dc650859f15391c4e4f089c112ee167c6c444b18ec61ba45b381d31c3a0b5c1cd82ef16ee1b24774871312ee2a7473880b90b3e37743cb8ca1096223cc42c85848e271d8c3748ee910221b8c63583ef07e20b5c1cd82ef16ee238c4748bb310e63284321845b1a6e168c38984cd1e111f4e1f78e1d05ae2ddc3e98907120a1e9c5d9883b12ee32844f08a9d0b6616c435c885c8fa70fbc1f683f11b361d8c63588690dc61f4a6cdc99d0ace25f23e9cb6703a638744f087d312ee083c4718d9b0ffd21a63b186e918d60fbc1f88b6703a6387416b839b05de2ddc7748d9b11c625dc54e8e7110d239a4650884111fd366e16b839b05de2ecc41d8ca11a6e39a2657c821173a2e1c47f88ed0ece1d8c6358ca10da225dc3748aeb0d9e254c4ce89e11bba1694639c74d157d11761cd82d705de02d4754845d0ece2414247cbb31ca1117616b839b05de02d422e8907120a1e9c5d989771942269c2c98bdc88bb0fbc1f68b6703a6387416b839b05de14dc364876318d61b8c3748caf091e14ac22e87ff041e1f4c774803b006e26742b18c7312ed1f4e046809113c21a244bb8b7f048111763e9881104c633c41c3883d107e1fac40c864308ba162a678c12f024e0302247cb6703a6387416b839b05de2afc24789771a6e3622657c7630dd231ac1f783f116ce074c70e82d707360bbc5bb8d39016e123c2958ed111f223cc3d3885912ee26744f087c71bba1e6c2d18d34891f0fbc1f88abf130a27244bb8ee911c620ec734425d95e22ab412e8567153509761a1839b10562b5c12e8343173a23b4397868119522b8212ec343073620ac6cd8ad6847b000411e825d144e123c3a18a19188717ac50b4b9b8c661faa458c1b10c51227619e8c42891f1e0c4588a171446123c509838f07be0b5c3b3890510760e0c1c0890d0f5a241c412878312d218241778ccb084e109405a8141014206f413a816b057e3b2c50a8523017a1fac4f681a30f26373c3f78a0f0ffa0834644448f8f060b5c5ba8a0f07da123c50b46af8d6e2872247c78316ea283c3a08a2118d6241c418848f11620c32247c78316ea283c0728da913d9097611e82d700022274678848f134227945798a8b07be0e3c19d825c891f123c3c187431c5a2e6c3578bed10a229ec5d6c3df1cbd2e6e19d8341065237fa357ce2d0f062eb43578a7b1677256455346af8be217bc70e87830bba0b5c5b88caf1736149459d83df071e397c665885310a2213c0e987eb10762e1c1c086b10eca1abc3718263132227547334b3b96e22a0c3718b3b1ba635dc5248e0519f52cee4bc89bd05ae2ddc3a08a850c722cec3f589070d612e6e53c8a9707be397c3718b9b109d32be3c18b710b9618942878a7b15520f7c1628e5f0cfe1b8c6578854975b29f472483df1cbe2dc44278bad157138b616b85f50be617ac53e898513920f7c1c7833b1cbe214c428884f104a20ec5c38ccb05de38741c186b10eca074c0a08b2d0dc239a2678ccf115e638b45584e39965a3ba40924e2d8bd62b042f985f50f123a6c56d895713ca26842ee82d716ea29741f683291c5a208459a8b87061a1ac47514e2d8d0a07644ab89e513420b5c17880b51d522a7c05e8e2d14122cb40d88e3902493aa62dd85489d372dd45b88a5d15ca0fb41948e9a99e333c42474dd18d6e2aaa678c78916ea33c476f83290f122dd4678872b1d52374477847cd8f9a17da76fca530e821adc52b4ea985ae17d42f985eb1dbe0fb46368ea9120e20c41868d91006e157c074820103fa1fac75086330c7e27445974ea98bd63aa45994ea3965a157c0748ea30fd133c63c48b75083a33c41a083291bfe17ac76f4cf18f122dc45ba82d71dea241c412883116ee33c477b83ed1b2208145544ef78f122dd45264cf1906217d42f985eb1d723a8476f83ed061a364401b855f01d208040fe87c719e21faa77ac7410f122dd477a85eb15561b845998a4c9deb3a843708b331dbf1d0c5274e4d8bd62ab244ec23d0002393444e8af31b662a2a44ec89d1b662f4472eca810d6e38da6d9c33b1b652f463c18dfa913b1e0c54383df071e0cec5e8876715ae241c486882518de1eb46658425046a08b4399868d15c2317444e4e4d847a00047268e5d0f120b5c5ba8a5d07da0ca46b7890710620c3439b83731e0a2822740cdd1155539763c48b6f1cba2dd474087410d6e2b7c7038a569d032b4c7038a529cbb1e246fd4e4d95e62ab43c4874115d20b5c7408e4d15ae18cc439890516ea35d2726c7891d021d045748df316e22b8211ec23d144e) (ReplayFast.packedGroup 6 0x21fc2fb85230fd621a426885830a8639ec32080b90f35160e02a87dc88bb0f7c1f783ed1b1232bc1cb845911f223cc41288391ce2387436786b91bba17bc42e445987be0fb41cb8caf1b1211642f98ef71c2108ce1ef83ed045e042c38f8341046626f44d4845b136908ce1ef83ed0682133419287610bba0e6c16b87130b06353c22e88f911f62094469888d0bd6210475485bb016a0bcc11987210d72143c4d387890c4911761f683df1b1217743048ca10da2164c36786b908ba169442089a716f71e2445849a787be231e3a68a848e3f042c1ef83ed045e0e6c16b8d89195e0e5c2c1871f11f2209417780b51d5221042f785eb1dd23c5c446ca7b0f1237fa420ca7d024a293a38fc3ed07be0e5c6578d8907de0e6c16b860919421b4436786b908ba169469b8145104220e41c384b50be63ba44088263038e15443f4471b8f1236a2389c9f50f123ab22c1ca79024a292a25acdad154511762da85ef1bb908be08589a713ba253c4cc822f10820e6c16b845d11f223cc4128839170e2d9c1778e1d07020e0c3b28bd903a602e40bb829b0f8e01dc3cd88171d1911761cd82d7194216c42d98b7b0f7e2d1c463845d0dae25bc4108839170e0e041c1876517b205dc14d8b2c88bb0b5c22e88251cf60bbc05c8ec088bb20f4483845c845f2104117445b8f12373a117ca9b13ba253c4cc839b05ae182411788f911e6209441c8b8716ce0bbc70e838107061d945ec81d3016a02840bb829b0f8e01dc3cd8ea9102e2af413185831cf108be4ee894f1c9a3b5a085c39b05ae18246398db302161d9c4838905121220945d9883b11a6265c65086d107020e0c36786c90d72051438987a10f7e2d1c3db822f0fce205c43b8329195e116c2cf84b50e2e098c72280710fd604cc00487cf0cfe145471c4717904a074c0e382f30a761faa25ac07300ea3c54099445b9b660ca465781450e261edc63782d70c12116c2da867f0dc6378425a471380d201ac03689bd072e27443c48e0716e238c2117c82505ae0e6c5b381d303a205144cb86090f7e2d1c40b887704c601d437582bd045e19d427bc5150e4108be32987330f122a02085cc73045e23cc5c387630dc6042c6d986c908b513364bc87891d8d08be085832507de0fb46d9839b05ae328436886cf0d921ae46578d89072e08bc2d287d30f7e1edc37488170ec6353c22d8907120a31bc41d8de104c60e1c25ac12f0b021e5431d87ea845f36cc1f6839b0d920e5c6c48caf0d721b3c3688ca102160fbc1f884b50b661c4c38b87a10f7e1f9c40b86e90ec6242446989051076241c63783251b660b5c6a7845b1bc2098c1c3813301720bcc11782330cd613a439044b59b660e5c6c48caf064a0b5c30485b5029e05146a7845b0dc61d8c4838905104a31bc41d82f31bc20e1c25a8d8c88b70d04192845b1c8512d60e983410e560b5c30486e90ec6241441d838704c6205c446857a88b71ce43c48e3e82170fbc1f683f11b660e6c16b8caf1b120e5c08588f911e6209441c8859170e2d9c1778e1d0ec631ac0e986e9165a20441318387028202845a38e690f2e168c70b8d34872f26f409289b482170e6c35c86cf19421b446d983ed1b1232bc1f782d7072e37743d087bb0f7e1ba43eb8801102e1d8c483890512122024412883b16ce0bbc42e81d3099a167c3cd80c10a6212d43f5845b0c7613dc107871b0e3e042c1204d89924e04944974caf92f204944b8439787de0fb41f882d71a6e05144138821101620e45c383870ec61b8c37487150e2232bc131881710260e5c03b4caf83a6070411d4c7387360b5c3048999129e27744d38767120e24145d9883b19420e741c0838318e6210619d8329108131ce0a284d70f7e231c3dd882507360b5c4b78b6705de1b5c0e980a10d561e6c71d8e7b0b69269e1f683df1083296454381258f122dd2052c23d0002049405244f38be217bc1cd82d719421b442bf85a30b4a0e0c5a38841165a243435844b187360b5c41c8b8707061ac45ec81771d6d049609284f3155e17ac09284f309622afa11bcddd073208dc785486987de0fc43e18ec88fbb1f8c16b805309a2150c05c8e690266071c1c346438d722baa279c39b05ae0d0c344897711c623a44708bb317da20ec4698b8719421b444cb82ed0d6234dc36786b903a613cc1c083830eca37240bb8e931e362722279cd3705ae0e6c4cb876110c61edc42e880f0afe385222ec3810d4e1d92092c12515e1097616b839b0a7e0bba092c34307363882052c23d07360b5c000860904ba029422e8767120e241441287a7176620ec65086d107020e0c36786b909e6051416b839b132e2d9c4bb81d103a627844d38b470f6e21dc407865304c619d403a85150249117622e84f386862aba22ec45d120e1e9c4bb8aae88bb32bc3b189c5155e1ba43718e1d05ae2ddc1f783ed0d1225dc47188e91766202c6508d370d9e1c543dd8ddd072f200401a8e1a814b000411e825d07360b5c22e834306820ca44a9899d13c202943b38907120a2ecc41d8ca10da20e041c186cf0d7205145a387b715d61f6463988850a5604b409787eb01da071c2b1845b0f29029622e834313c226744a980a510422e745c388ff0ec631ac65086d10dd22bac3e98c72814b0fbc22e8343068227844ce895306520e6c16b80a5153a148c1cb8907120a))))) (q (q (q (ReplayFast.packedGroup 6 0x23e44798831170e20e41868d6f17b20e0c04f810302e615640774ccd8026004400785930a7e3332279c02f005a13ca722c02f005a0c9419584f3123937fe4a6895d125a24a41f680130022003c4a08e45115a37fc65088f3170e2fec4774e45805e004c008800f0062385c18088d506ca15dc4554e3b86020d9471d88aa9c8715a46cd4e3f8e7e236a702c8d51c0a24e271dccd30aea24d271cc56512710ebe3d08843075d3816019802f0026004400785671c09385e01780311c2d2536007801300221d1c4a6873f11b600cc01886590d7e2512716c7e911c138860098011001e148c4774bc7840a0cdc5e389769c3700bc01883c70605385e1b38300974f1b7c31c8ba685570aac1684c0f8dd2303a082c105084d052621581490849385610b8401064138460d8898e978b00cc0188bc49c0f0fcc69d87649c0b152c4734dff8026004400785930b52333666688e69ba7263c46a4dcb9156372607288ee820b064c06d802f005a041408b891c9b670f941854dad91aa159c4774d9b99a6239a6c6c0130022003c6214d8983b231b269ac2c5127932be3c48bee836f047c08d8181036d31ce0098011001e1a344a286b700412d2e2548b4b095931b6246894498871b240104bc58d9219644a24bad8eee1cda5bdc5e319f12db6102863b061e03a43cd4b5d86da2d4606982fe968b121c2448b2e96630f341e78066934f117c24b4997861a228e5a8882e911f0e54481488d858a1a2439048698752066c216485d8e4a0bb2420c185036520ae1aa8353130520764e78017002a235a408c63705b221ca3eec35506351f3e01d8b470f9d1f6659a87e9061a0c2c31d80dd01c22cc23e7c4f10e3f05f45964717861a0a741874713816e0b6c17746ad8a92152c0b28bc48b4f1a7402384a88b0718e45a245798d0e1cba27bc017003200fa279c1b1023d13b62f78c1a89a30d0c41544cd8ade2a9a258c5ef0ec5116655b85eb154d0e5e2928586847b2b0411bc5eb1561071e471872e82a7172c2dd8ac08013000411e8003144600244b489ad07360b5c0e383970ece1ac43b28bd90dc228840a988f911e6209441c8381070605dc11b4397920a2ecc650859f0af108de59687e310220b1c17983990172310c099422f96ba0bba0e3c969123e26b41cd82d70c1208bc51281c7046e2414358876517b21b84510815311f223cc412883907020e0c0bb87bd00ee1f5c40b82c716ce0bcc19280a10282030439b833d0f12284a163c1bd04ea098a0a9c969123e26b42798152838f247c4d6839b05ae1d9c4838905104a2ecc41d8ca10da20e041c181450d9e1b242da87a10f7e16043eb87fb0fd6071c0ee8b6705e60434678422f923e26b4304822f0ece1d943708a21142e17ac0a9422f87360b5c4838905104a2ecc41d8ca10da20e041c186cf0d9205143d087bf0b6a1f5c3fd85810fd6071c0ee82ed05e60d14678400987da0f7c5078a13024a002450b85eb045e286212ec683143908be2768a22801328940528008837f06fc0ee40099446285400488f3170e1d8c3718a1f195203b62f28a22801328945118009068a328436886cf0d7228841178a1702a61d8c48488d3120a21c4483888507be0fbc1f683f112d2247c4d685a5168e1f6440e82c70fa614ac396872109d2139c2b1858b025e03b2117c969123e26b437487d302a71d3450c40098012042e50a80a58ace285a004c39b05ae002447c88250f4e0bb43978b1d03a219d46e5400992d2247c4d6839b05ae328436886c9143a00243b18907104a1e9c176872f03a23b82004c6cf0dd21c446ee872f16ba34da001c23d00020294085822f02a6000c19d83291b120e5c364800880df223c596400980060c9419d8341065201bc1cd82d7195e002447c88f310722e1c1c083830d621d945ec81770dc2169c596852510221fac0e386d104c50026001833b065232bc192834100de0e6c16b860919421b4427985b10b661ae43d08057168e1edc3f38879111a17d42f98523165a1bac15e86b1120e241448487eb1076234c1c083830e2e04cc00487cf0cfe13da037c25d00de26f438d89a884bb24bc48d845b124d01be2668609046e24143b286c900de1c4a11bc39b05ae2ecc41d8ca10da213cc1c186cf046705142da406f8e363a2439c4003846e08cc268839b05ae01bc22c823309a2000c410825c800732842d986d10b621efc40b839b0d72167c16b8839170e12c41c086b10006098a12ec23304ba3282037c07300de01d42f78eae8467134411b823289a31cac16b8c6d16ee0c1c5f68d8910a22eb211bc6c913a208dc4ea8b710d1a1e244de8bad10a6209422ece0316cd08de33f86e316da218a119c39b05ae1824119823708b323e447988ff104a20c441c8b870f5a2d9c70e838107061ac43b28bad03a605dc3708263102e01dc01b830d195d08de76b85eb130213ca119c5ef17b22f3476b4153821608bc11982d70736116447c8825132e23cc41c88fd08ba0d041ef83ef07da32bc1cb87130d9e1b4435c8583046e17bc7748ddd102202fc788812702a508de304845d08b223e447d88d311e620e41ef83ed195e0e5c36886cf05ae0e6c412899706821d8435685f309a208da356c3ed07be22322c1c3df07da0e5c65785dd0b261ab42f98b7b1c2113461f883ef0f46228c3e382d7073620944cb86ad1dd2) (q (ReplayFast.packedGroup 6 0x28b2598caa91c1a2992007c00f166113de00784f68d5b003c3564bc5801e39b2040c00f010101fe007807e807f003c01f4083801e020a020c00f0081010e007804292f7003c4bd45d5801e175259ec00f19d925760078ce48797003c1e54067801e019a4a0c38d05e524a62f5876289b7136c26348d78c721faa253c4a70f0a1e1c6e948d5850609aa253c00f078e020449484a706ce0d8c1b288d505a222ac03082850eba0c0c06b85cb11ad129e49483c717d2003c0218081007a224c17e82ff050a058c16885d500ce092c0f88c3b09be129a494c00f008200fc4ae831f001e250403f808112512576007894100fe02041a78928928b0f1c219815b05fd25061e38449089a0d9c1b288d5115625040d788d69283003c45583c700fe06d43ae85cb0aea239a494c73f0e8a106a46bc57711ad1c7e19682d519de1cba275c4eb0e3d13ce2fa83e90ed5008e101829f0ccd004e1ab83fd19fd00460ea82d905e1003e0098011001e13cc6d684f31c7225040118e55128a004c008800f0e6e1e0c494402389e6008c0098011001e0d84455856911dd096e12d8b6692ab17ac63549518f061cca0edc3a103b60bd24a6c5f10ecd25262f98c1a92731bb43b2493585721092498c48319cd24a66c688da924b0fa45a449218bd61d9a48ec40519fd245e31d863d0f3505c60b781710ecd244e15482d2919b0acc113483786b62e523ffcbb310a10a461ac81b1088d05ce0d48626820b1ffc1054031853a00c2019c1c303760bb2018c291084900be04f8b3c8047003c008801300462494494803305ba225c017810511b500be017803107820c0a082cbc5004100ce0098011001e00cc49481731c3624c2019c033004624941928d6a8067008c4928173126200bc0098011001e00c40828831106e214c476803312aa0c04181836b071a228421282c512a100ce01780310046249418080130022003c397803312420da44a688aa820b24a40098011001e0c3408288530f4e233446a8023124a00bc0098011001e00c41808913123a0da4450872f00671a1c0198944922724a40098011001e3722466c929061a008c492802f00260044007803106020db46e548ad8b3e1d5a082c929061a008c4928173126200bc0188303071a041213cc3a105da09e42124023801e004c00880231b351be62b588d4804724e4011856512811a962d48ca08b5b1fe40ee405d89e21992016c85117663112011c00f00260044477802312ba1cfc011895d0026004400788db005a05cc49889290026004400783db0e96225a016c17312620e94724802312ba1df40098011001e22b448e8e1706ea228449482d5064e00bc016805d084e064c08b80db1a4e32e4037c5930c5101761d2803110a620946c482ec804701740098011001e22b448e8e491c2e0dd44508cd3126a148c49482d502e624c419383e50b5a236c6ff876517b233dc01186f90615008e48b8913165a21ec1d28023105e20c45d98bed10e6214c3ab82ed0d4a01bc02f871504fa16c436b46f98026004400788ad123a385c1ba88a1125208144a481fd03f6245c489817312620f946ff8bd919ee01dc4668b2d0eca1b741d282d5064e00bc0168023061a388407481170f2e064c2138853104a39ec72186f90cde1b3c7714dff874a0f9416a8327120e2434639c82510621eb4176830b045a017a636c59f0bd63b7462245ad82e624c449483e50026004400788ad123a392470b83751142334c49a852305aa0c9c01887830b5a22a4102830b105e21cc3188c6c8b5b004c008800f0e6631cc6ff405d8026004400788ad123a392470b8375114224a416a817312620c9c1f082bb04020c2c418885300ba257402f88db0b5a003c008801302e624c44948327115a247470b837511420b5410084238bd6322202fc3a508490176494817312620f8419382d50026004400788ad123a392470b837511420804185883110a60aec669805d005e00b402f877d0846045c69386290e7e1d242ed442380260044007819308460e9471f4e4999a624d40098011001e159c46a4e4585aa0c9c1f180eb0619390e1d18e6e989f0c9c1ed8c4e9c771b843b24e2192520b540b98931064e004c008800f01b60c3470dc3db07ca225c3a5895c9c2f00bc016800f0236047c0c080fc9c0b1d9c5ec87cc929b15bc47748ad801e00440098e4312711bc639b87330d360dda0b9c173115a39544a246578de21f0a019c033006219d432b48ad80260044007894d11590fd61fa830d02f61d9a666c0a1026125360098011001e1afc3a788c4925b0fd4070830c915b1d1446d48958762210e3d0884282e705cc0098011001e38122d6c743112913ce008800f0026366a0b9c00f0022004c0b988db129a257449484f3128216b42b688ee8b5b2474017802d001e0dcc08f811b034a03f2279c92d07da0b742d68011001e004c70d88ad1c8a13cc4558ccd10e620bc6e4830c999b004400780130f0a33346ffc741118933363198639128a2dc44a444f386e613ca2d6ce210b5905ce496894d125237fc0b98925199a385c4aa4ccd925225340b98925005e004c008800f006238ea0b9c95d07da0b7448b891300460e6c722817305de20844128b87166a20e447c87651ade2f641868d3b07060e74650817b0f86135c0a287b682e70e6c1f682dd122e244c6668ca10f5e) (ReplayFast.packedGroup 6 0xef602c83bc9e870a240b283d49e83033c1b282fe9e7f0f6c0e04d5580b200646aa4b6180b20c7c3388b610cdd3cf635c8ade9e770ad41124f3980b217242e680669e6f1dac64189b293af1b8c4eb8c028a03016400b80150032225a135c2af04d5131e2808463098d3cd600e80f89e67056c0d94f318d1e19ba789cf13147d3cbe3768a3c9e5b011c4d54f139e2628e2788c18f1e213cae1ca88ac8fef1ff43fb43a78d6e28e2161c3a705861092794c1b10c593c9e35c8a3c9b4f203c3db41c191da1eb44708b3511c620ec5d9839505ba2f043688d9107060e0426b81450d721edc01881c11b4d33362c4858502ee3332792c90516653c8e1f682dd06253c7e078807e9e3b085c61f4f1b842a094a78bc2230cdd3c5643989050ed93c4e3648a429e2317e43e54f0b979a37da130cb8710b21d9c3b18585054213bc1304f09945a0b745154c57864e315a783ca871e0b1b245404be9945e28b41ca8be89df729c43648a6a9df30cc41ed87de9def1b2451f44f780b2005427b4c7198e22b1a3dcc7b91526167c55a44d989f213642904ef5842e0c6a72fc95917e6397a451c8a316ad3bae5df89589dc7016400b8019002a236a770c4971dbb12a425584dd09012d860c58b609daf2a9c768c6c915593b1e02382569d83011c12a4eb7856a274a74cc57313e138c62b989f893a701644e94bf997f22b6a638c57314012e9e33f8ba6800708ac0014b7b883a2dea004c75f0011009617380248e130cc463847078e0e02243844e278a4a389a001c75f00052f1e3408bc6968b00ec5a2400985ce0022012c75f004938564a38e3098cb18e463244eb812613aa437c3571c2909de13b886e91ab0ab474c41cb83962352757cadf0d722b82756c4a909f612b26ddc6c915c1331602c8017002a00644544cad930e28fa61ac6c91445237e02c8017002a006446f4bf99b762bb24bdcc3500b2005400c801712f52f16512821b15c5278e02c8bf893a7005c5e249cf86c22462289c34f080a0c6a02dc3ed1b21016628989d300b2273c02d89e3195a33124aec01b03d62572751c3a519230c9c6484e9b8efe2fba05bc0b705e11036206831a9d2702f419582ee9d1b0e5469a4e8981a60da41804c97874a325a73cc36305f939be1f28ce49aa307ec5cf48438efe36a23ffc7ff1a690ece42183b29987084c18d4c9f80360362630c3db18c132661b480d31a913206213842d05260b2263cc01b0392257259fc2d5061d27ae2028c3e93cf1bdc3b2829d1365277e16a8d5093af320c3b549c7992a1d924e1cbed05e926fe13d827f085926de5a387b38f6601124d9c6310ccd07de0e481f691eb0d242bc47798d961f0c0a48b528edf0f94318867b040a33cc3334513967e326204dc2051175025e2f08c2e80b7271c64f805980b2270c02d89e30ef2279c65688f480b7275c289809700b6026c3b78626935f052c2134099874a0b5417740798b4a168c5a3405b80b2270c2dd805a80b301644df8c7913d6144c3c48078812b0ea403ec5b30ead01ee3d6842c80b331e44f5805900f302644f14059812e32043bc89e70a6e31e44f58cc30136189c2ee805906da144c4ef89b31232274a02cc07b00f201f43e5805906c20dd44db89af1bfe30ba02cc097012a016408f811d015a0362736c3610e7131e6289877d18f139a634687349ccf0cc405e83a505aa228c6384e558dd60fcc3b24e51817a0bd2726c35719fd38fe37b87649c730fa40bf47798a261e0c3bc89d713c5331e3708ca298e30f945ab4b218d222c82620c2c508592dce18080ad12b9276e13d842493af27ac04cc099138d26ee3ff842693671e0c663465f8a56368c49042f985f2194a04cc65f13ae159c2b589c3139e144c4d989d31986026434189de93671a3c5b949ab823e047405680fc91270764624465f8ebe026c04b807900fa159c2b589c3139e197c4e989730c0e016c313465f9376144a04ccc410ace15bc4e189ab1c7e02644d9825181a6152204cc9bf0ebe01f403c80970136189c30388e317da2fac04c8095067e276c4f3865f0a8e02d4063846708e2224c62481d103b226bc34b821504a13126326872505e1310604c8097012a01ec03c807d0e5e0c942b3856f138626ac08f811d01a6031c3e580fd067e0d0c4df89af0d2e31024ddc9bb1c7231224ddc9bb18e2016a4ddc8e1170e38fc3af89bf0136025c03c807d0c4e1774303876707be1d444dd4e498956269c25649db91c62ecc4df875f0136025c03c807d188a1afc2c989db0c4e1d343034e3f8f0e326664c89e69c7319e404b809500f601e403e872f064a15ac4e7851313be1b242b789e713561e1c08f89bf01a60cfc3e54bb987fa0d3c0308e2102ae056c1c584470e9e0a945dc82fc9c430d3c17f4e1b872a291a70bca4714ee32ec5374e0d921a1eb421248cd863e233418e4dd3803a035a6e5c3db05ba24f477583809b930bf41dec3bd077e019a30ac2930c2936b634a8b929b371d5c367839f0f6d36361b5836d009136263648a528a6714c42994d6b94ae1ae452c4bbd8efe2ef2693c9b7002e005400c88dc8c23184430587568c2323fc3d6861099df1d945ec8171052a2cb2676c05711921b5a673c64b10b922ae4d58017003200544554ce585aa0c9c1854cd396620c2c186820501ca28025f4ca0d147628ac51f8a2f1206))) (q (ReplayFast.packedGroup 6 0x159c558422d9bea2a5210fc06300ca0f5209cc7510271062648387a71ff904e61168189002e0abc4f181390c9e073a0c4c18f031222bc2c841398e9a1d2415782b3010a04e4116801b08ce19d4264821f0a0e073c0e887432056177466783d9204540d61628a808a0f141c2c850339c1204a210fc2b70932087a09cc751027140c6557902f8ad2281a816cf7b0e5d3fd650e8ad315aa294c49c8c8319753fbe7f78ae0898b285c47a8a7a827308b409c864f098a22be3a684c889031d9c3b28ff30dc63fd21e9ca2915f229141a18a2915ce2be459c8a5e827308b424c801f08ce12041e9902100c6131400d81390b221d343a488aea0471d9c48388b3204540ae57d9029a04e2b72457c8af002d409e3648af4a04b3d2455048af856e087c1ec8ccf0e8617740e88675115e408e3268d7395aa2b6c35c8ad6915f1d0c4578b870ece35ca262c4c52043063c0c48590898b005c4f182af039d08b63a884c50e92128424c847d08f21d340438089083608b420b450782ae1522116c089010e006c2a481570a0e15248108743045a1a840928c1d983a09be0008efa845b006c1098357063e09bc0f0822d01f1408680580d503ce019a283cc670a0e14142c8415782ae04e2137c1cf04de093260ec00114e9143616b8c1c8a072ba456b86bf15e513163a88089010e4004327850d098a13e4281848d2042105c57e843b8c4a10ec31350218e7e407280fc6b915093cce17e830306a63cca80ed0191a5f2a646978a9aa033406480d85671ed62ac280dcaeb0d722bda80ccebb15e1405e08d811d02b6036280aca9b0a462ab2809caf715e62bb45138a5d15ca2f1e36f8639178d404635c8ac89e8b3d1450d450da002193c246850ca01f1ae42918aaaa01b2a647ba8a968a1b40043a48fed0a19402e3fb9009869e0bf2803ca650a46298a286c68f0e9a1c1c24c849f0a19401657d8aed1eea2b92801c49f0c4e2bf2800c74d1fff1d0c7ea4ffd9b2e1cba7fdc36516a13fe6558856b159d35ce6b98afa9ee30dac7b84ff795f62ac42f18ace9feb2b1c2f18aa89fe72bd455685e315953fc657a8ae11eea2ba27f7c6b715bd333e6678ad50c722b4a7f6c5f915f93fae5588a9f1fd315a45044fe78c862bc27f2caaf0bc62b327f1cb0115b13f8617e830306d2035a7efcb43158937465538dd115593f7635b89fe9c6338c47ee89f70ada2a4a7eec5651fb715a44fe4e31954a38c45474fd994863c9e7938a3e9faf0b5459c4fd598122fe27e9caed0d6e2b6a1d3ca3f074e28f27e8cad915e21b2457b4fcf87b21d9272bc6c9114d1f663ec87e907e6395a621cc43114d3f36572859f15713f2e0ec833b047d1bbe10186ef0ccd3e8e00b8fa29f931374270862e9f8f0b34200844e9f07019c3fb8f829f8b078c78d4fc38ad629327e0c1f10d22194a182c1ed06093efe35b8a589f7b29643648a5c9f771a443374dcd824e37327dcc6b914ad3ede1a48e1e8b2f165c50d4fb594de1ae45384fb386b20c827d7c35d1f5d3ec6166824c9f5f10447d6c0f506413eae5568f63154d3ea61d284269f4f2b747d2c6c915f53e867d08af49f47005400c88ca9f433e7c577426f859e09ba7cfc6b715b93e7620189e3069e100427b831e9f371bfc37e84f69f331fe43dd4f978d7228827cac35119fd23be00c8015002e23ba6a0c22313a61c0c6a04f738d12287a3efc3950fbe3dcc4284f938d922b92169c25504a60a141694ef586a23bd27c8c0671f1f11fc2a3497b8cde088c4bd4f8d850a0b427c5cf7715613e2679c8548976b2ed45e04f779eee2aaa330c40f06350a5e0f9865884eb06ec14b82750cc13e1e15382d08caf1bcc32b4f8586b230027c1c0cf05fd37d62b38aa68fef0f141e18066845b03440334031874a00c421282ed04f208b4330c20d0fee0772017c3e50cc218ec017427b874a214c47c890700be109c622827b19de052c6fa406f874a214c47c8427188a064c0374f81884a2fcc1764f7f8d3e3df61af87389ef73dec4fa833313e13dee1a5833914913de6501834b1509210631788410c4900be1d2832705aa1d944838905121a20944188bb30f5a0c2c1868c4504f20bbc019814f09ae00ba7bbc6b9155906460d3841101ea06427bac6ed195631727b9cbb317053dc60f182fc8fa725643188bbe80f3238c4708bb3170e1ac403c87d30dd212c23e9c3f10da21f4c3e18d9a80f323845c386b111c62ecc368876717b217c43e18b2d00f2366a7b7c6c9154d3db602484a483830f6c0e04e2d8c7238b27b5c6b915553da61dc83b700cd3d9e347897a9ecb12cc5a44f638d922ac27b0c3fd06353d7e50b834914f5276e13f89da9ebb0cbc16f81fd1b653d6e7ad8a1d0d022b4a7adc6790d0e287a6c6cadb0d0e289a02cc0591b19372602c8dc8801f016400746ad80b21ab200bc059002d005602c80148033016400c45d580b21752205c05908152cf602c8b3c879701641e54b6380b22d8a024c0590091019e02c80669eb309fc1d74f5784fe0bb22e3cac112422bea2e1c0590b8e170c0334f5582ba2d427a9c33f16453d4602c83691932034c2a581ad0602152427081ed00cd38b67168b229e9f1cfc3a18ac29e9b0a240fc4f4b867a1c4a6bec059003235f2283c5070a16319a7a4c56715653d1e57a83e5150d3d165288205158d070619981c10e5d) (q (ReplayFast.packedGroup 6 0x37dc74587628863159c532417381ca36ba094ca6f15da2b245428a210252280a089c31b02260c8a0acc14b085902be0b9874d0e924004057815884cf35d48418a6e835b411c0d941598d1e1a7423e81ad08f6193c0ac81890fee099c82980fa84cf11f4347869d15fa06b40c484a1203a06c483b41ad95ea2be45778ae714522f1c52f41598d1e11f434e901308f6127c32786750f1a2bf485190710c5e0f4c82b8189064a360c0d6806706020f4c2ee8cf9120e31bc2c88d772026428c82b8d8303122bf42fc80c502b210c413381cf03f6406480650578bba0f4c8328ca7204539de73b8a7a9e6729c40048a3e843b29bc0048a3c816302c401f40af8e9205cc800864f015e127c23e869d08f60874805905685170ab4145421d8f1a2bf4312862f0bf2415c799815d108241340888353018a0c84020821d13a53a467488a76a15f29b41ef8a8282e740043a4847d02e541ee1f28a609fcb3f9457c4e959d2a2a820b9c49f20f605cc57e508398d629c283dc78d2105417e83d8ca320be29a2856ca45067e2a32745ce8b150d42ae1a882fca1530a1c1eb5061a0c2413a0b9c5fd02e5429e1c08175026540c65d389ec80f70b1403d88eca03b40c468bd01d1a2d31065418c41143d22461c383830532098a426c3a514c105666be80170a023b8c46f8d270042213444881c082ab05640aa50a594ca293453d83db0271428e5398a2515c62bc4544888f14b50b061608aa4a1432a1c1ed8a58a13342645255035a06a287284fc2dd14b542760748b44845f08bc397509b815a00fa84cc3db14f1344e6898a94a12f294c7dfcfbf14ad42563a68fd4a1234244519856f13dd424e7de8a52a1230cb41a289f0a11f29ac5998a52a11b07841264fc39f862942845ca71194228fa844c1ed05f9421e5958ac4a10b29841f28a46a1072bf42fe9070a1030e6c1c3507f8ede349a83ecc83194541ee5468a7b18c629fa784ccd11e1141e65558ac920d62fea83bc365023941d61f68a4aa0e729d41f68a5ca0e3127c312506f94d60f7c540506d94ea0f7c545506b94de0f7c542506983b2290a59bca7515ee289c52e8a8b066e0f6c59b506787b62a02832d0650dc61b8456f506595c21bb457442af855e0aa41454e839d062a9a37cc8ef0df22072057c74d015d418e2b380c8a0c3159c0648ab2a0bf318c532505d97d2290a82dca731942290259cc337167141665148a450472282a2e0c5c100cd3ed682a8fb4a0af413c18a856701924092723ce47153d41566508f2681af0c0c17e835301ad414e1b282fc815f400423e80ae891b0d4418040afa002193c24680aea09f298c5508009146140762ba856713f11236246901d0b7e2bf280ec48d20393ca63c08f28a06340c454e504d86a60c02825cefb14e9310e00b8c42a01f0e3c807504187360e545174c439dc600546214b3794ea29745728af7166e289a81bca6b17822a02810c7f705fd179e2f38acea01f29d452e8a8b15ca2bcc4818a269fdb3fbc5694f2f95323c462b38aaa9c2f2a7c558856715ed02be3a680ae97df0ef418148dd94b2288c5438dff147d232e559856f141522a6199872e8b1f2ca448340af8ea202ba218c8dd1196231401088a111522c1420dcc831271055e0198030815f1d0c7ff847d0e9202bc7ff864f0b1e055c346869b08360d9c17e843117dd2cc6807901488771d5c2d48d4c88370f4c0c4c41b031228ca20dccd1001229bc8038a4714da28445d38a70831328fc5168a2b147a28c450690371475055e3a4858f015e3ffc1ec8675087617740ab868f0d3a06221e9d04315f506261e9904b03121d9a0abcfff015e1d242c7843b1e5e106c044864f093e11ec3fb860502ae0bf22c8ca6d1c2e28421e9ca7714be0b741e9458f9ffe1a6405784010e923cbc7ff858f0b221a745984ea58ace239a598cafd0bf23c447d180090a0116467f68f9c8b1f02bc21dcafd093e10ea264cea51489104e53686e314e10c5653982b395f200245204139949a2cc450b40af8e863cbc3a4841702720aa41578fff0c9e02bc23b847f0102152406680cb07a20a2c03340af9ffe1a6405741b394ea2bec0048a42819329940048a32815f02bc2ee8f2f0e92105c15982b71ffe0f6433a80c9093219cc824904b0ece241c3d3872f0d3a3662064c749015e04e4797841708263ffc32780c906a60c04062904c81933cbc20b82b301121814209858f0c9e06cc18a849f08e61e340408841019202ca0d9cb73063d02be7978749082e022426485910e8602bc2a481b2a00729942b789f29e5f021c264902083671d242098fff02720f6420b8089056e0acc26485910242413c0588137063e12643398699064a19d479783530366400a797d04920961cbc47188e10f4e20ec5c3876520823cbc828892b12ea26e413d8a74a0a30b5c1c78382a09f105c826c4730101412e54e8a7315d62abc5718a4105ae148c31c8da3127141265508ab30ace2be2823cf2700123ed2822c00114ed410e57786b915e92de65bc892aa0832a1449c8a829e5f3cbc51d503f94be0cb4522503d869e258a819d0331bed40ee1b482fea07300540104b139886236a582c2050b0510d621a8a5b064e2a2221acb05162510ce5378a6b0d6e29c20abc435086502be0578156a06f0b742918ba6a0473f9c57b4433886618ba457ca9f0a0f) (ReplayFast.packedGroup 6 0x469e36480091471469657986e315f5468e56b86e315b94686550919f956646762b48a0aa01f403c5354eef8086020c777519ba0ca1b7c5775199844e1f728cbc1eb0cb146568ca8a62a073005c81c4cdb99b629ba8b5c01522d545be3648a2314b245bc543882f19b1465654d8a151496223c53c51938aca2b2a8c8c1c9008141d683a8a62a31f2acc3768aaaa31b0a14144844ca3170ca4520518981ca0cd4187499781d202e44cb518794f228bc64689f4a30b2b848c1ca8714b23364511518195be2a1452b8cd9144112360f8848ca1070f3484145018f96237c626850096d31094213828f02d62da2841c1ed2155336e66d90828a0b1424282846501051c2e04380850e151ace35981cea2ff290c58b8a08a2fb0e3c117517b9286274456b8a6b1502070452951798306062c08e5037a06e1d5c77d86c9072a2a1a810c363204145be80a916f14b145de1678446a2eb29d454f8ab114ba148c16e87e8a2e71d240d6517194c643c46c88a4aa2df0b74439456191c22cd447488bd11c60cdc10282dd0ac145b60758b44a2d7005c00c88a6a17f42fc5765169943a2a0466c8a52a2cf0dbc2274be182662f841645165978229928b1c16d034545862918deea2bf28042b78aa8a2bb28b41a289f29bdf370c6f7515b8d6e29ba8abc7eb0a462aba8aac289050e09327d8ca310ace28ca7c9ca83067e28ea0d6c74303590a2e14582289ddf14842524b01a2ae2a6a0d6c1ad1fa23e4c5808f93035a3f4477786c922a93bbe7778aca842308447d85159865a31528abc57514094556567856b1ec53e4e87d91549a1f3f44116cd0f0459345e5708f9315a505765798a8b1a2e29d20adc15b02ba0bfa8aac1ad1fa208b40d68fd11a1f343c2b38f62895f12bc27151538e9a2bba8a8c2d71e29453e16b87e89edb06c47b6481d8032207229ecbeb17da14f4439514d86c607b4126514b871e0cfc212514994ca0b5c519514794d20b5c51b5145947a0e6c537514386de06c4228514191f209ec492c3e7124944fe37a84890cc9090e02282429aab00546aa513d983637743b3451790ea145a89dc9c1053f159c4e24293853e1d94149829d047544e610186f7136544de2ba8a08935f23b43d688e317660ea44d78756a26b159c54a407d875a01f2492c095124944ce3a18ae4a2631d144dc512f8d7e2792896c0af162d447e430846a835b1d343a183d30e861d34811869d035944767578ae4835b02bc3a187510e9a06b488f89732239447e3a187510e9a06b405788af223a1d3488f512b95c2317457451299f3a0c72893c349069627b2892ca63194629e2891c5b30b621eda890c0f3007d447e4b9911b1d85447657e8b171305446e35c8f2e8f9b27144c087cca233159c53151178dc6295288ac63b0cc9444e2b3904ea2231b3c5a34b1f97da2c7a887ca31065a292a58fcb1f16cd44361cd82d707012db631e8b6c98a3080c628510b963e0bc20cdc19b169144262dd8250a20f0e6c3d751058ece1d8c86286e32185440e8328764a1b3436457c51018d72432287fc6250886189a7c1c3651f0535f600a8d7c8b8316f42e04fb387fa3eca87ec7c310360b2a87dc0af0b76151a7ebc3371fad43e65268567149502be3a180aea1ef15d44fc40af815e425287aca89074a29026bbcd771d2102be3a88473015d43ce57c8a73179a2a22878ca15040a292a877ca3d188a2a12876c567152d439e8738ac49fb73f6c55250eb94462bcc56b8a71147e28140ec834104b543a63648bb5150d3d8e7b18aaca1cf1afc56450e58a161c32871ca510b52292a85fd0bf1591438654d8aad0ad2281286fca81150a1adc5435067a0ce29aa86eca3103b2285286dc76721a631ac86250d994b60f9454450d7950230bc5294b119622435619983371425434e5428c2f14ad43462b38aa0a19f159454d4cb199621d8a866caab0ad2280a865d0650ec52d3e5a78066a193295c1f28a84984b19345ac8c24a18f0b545d35069a0d2289a862cf4714b1430e54183e514a9193e3278a9aa1830ed47fd50bf8b522a6285eca970ace2aa285dc565155135b60448d6ca1732b9456d8af3144e2a2c52e90b78dc61dba85ad07715f5088e111831a990f3c2464390b11df53fd652983ed1fe942ce6428ce4815f1a640574c879e1229d45728af3144e290c52e9073040a1b8c5998329190d42c60048a3f147628344f78a2b040a1b8c19a83ed190e2cca189cc850625428e51d8a0d145e240c5155083950a295c56f8903144141de53b8ae715ea28a4546888f14bd41865678ab120a715b4504504795a6287c54189591475403e50e8a81111e294a785ca8307b629526decd090bce36f476bc5651dad179e2f38aca972307645c8895885830b045584c93a01e2a2a327caf30b522b2a057c0af1926193c3479000976b3c2c5e0464f8e9202bc270859320022ed45718af915e21b8c57b8a730c9e19d434e8a25062a2f34544900b14b608145998907106231bc791866b0ab62aba5e6cbc1179a328a5dac749015e2ed48004d178dc6328a5dac4e10b26193c33a847d0d3a22bc8309057176a39dc3fb90531a2d2ed65da9046a0af10c453150478e5e0d240854cd9840a336280cc757208228b46228a60909b41044268a2ca02703d427b500d8eae336c35c8a7117822a1a057c743015d35d67048ca28b23)))) (q (q (ReplayFast.packedGroup 6 0x477226dc4011e3910d6173843488c3118426d4ec786de3b1a8f9c08f012210b28f8c6e5165947be0508890975f2ebc44e51ed906229e45258cd91742285232dc65b001d47ae5658aad0ada28128f4c1f30ca501be3a1806ea3cf15b44f751df8eee1cca8eccd6b14b947465ad8cbaa35b2ff40f8825704a60b34114518f94ba336451350bf94a2336450d45ab8b562b420c4c7890e7901be84a806f031241561b38738a01f0d9c48c4f7d83e242aa6ddc67f1915316e2978c5a831301bc84a818917270d6c39c418980de2e4c0c44d59952e2a845188a4b153641d44fb86e31ab2277a5c9d0951761228e05e832b114506266e08b930e9a06224cbc6e307da1d94482883b120e0e6c3d785b30b62403a0c4cf090312265c53641899b7606245544dbb9b762a5c2b28ac69b773534291904320ca36ec4828bb311b242fc82a4dbb98c62ccc5284b9380de42548ec4b318ae629a24cbca6914ca401c53b8a6f0bc637ca0c4c2c1149a28cc559918f220d01be84a91ad00de29d45728a8b031236ec57d91a51946241c4188997182e29724cbccd91726289a0c4c06f15ca2ac45458a9f14ea46b484a8a4305ae0e3c0c48e6d141222744108b87190e057457d4189951629d4521838f05ae2a7c2918ae5134229746dd83db064e265c57d815d0006241c48688250fd61eb466582790f2501be84a8189182e01bc8d681891b7642545988a6d14c229dc5388a470dc60f943b28907106231bc5d08a11193b19fc102832f193a322a598d09500de46b40c48dbb16622a0c5438a7b14922a347458b33120e20c46378ba1142619fc1028f230ab619aa598d09500de46b40c48dbb0e9a35345988eaf9d5e0f4c8328ca3120e35ac16e8ba123a1062684a91eb031239b48f38f7d13e615a45314f7da3d642540c48e6d23ce3df4518919d8ad227ba7bece6d1efa42668ce8aa09efb3df400441898e9a0622807c6d10f6e1f84407900ea0ef380c64848d791ae0f7c00491c51ccf27c448d896513520c9c13d88310fd600bc67248d7a0ee471450541899e1247ac0c4892b137229b44ba900714c229dc5168a4714de0f9419388d683133c248f58189150629e453d8a49151a3a2c542852323be2cca0c4d1eb03123ddc84a91c51ccd06260c490b49ccf399c84c8947132227548f451eb9b7646b28f4ca3b15ce45bc50051e7951e299449b89c5130229ec5198ab322de27e209ccf09151e299449b89c51302293453d8a33156641041ed91cd064e09ec4fc883102720dd439e51d3a3a629e2733ce6723ba292c49389b512e2291c52f8a2b13e245be1ef916ea3bb476c19889ee9ccf3c248ee8a6314ee28b45238e6713e54776820909923ce249c4da897114be28ac8ee89f0a3cf0f6c29191e718b220bc5f688d9113a28f28f3c9ef1416246c4b289a91406235e46b827aa13324cc4e0897d154228c4525909913ee039462b51df91b224128e8c8310fd618e48c051ada12a46b46158e30a35b36e43a490950002471471851ab86da24628bac355123141f61ba89189dd720b462c4e1d95162bec57991a520fa23da037c06f15ca36f484a8eeb0e921e2456d863114ea2bcc39e8677064a0d6c1b3837122ea290c8d68a2710423872775c06f153e2ac42918ae515b618c453a90951dd62bec0ae89051b86290c8e887389dd736f46ddd095190f1df43994c5785ba0c9c62b406f9b7a42540378c8714d62b5c3c487490e7a2b741b38371234d321e77d8c871b7537e63c48df8990f36f40378789212a2df43188dbd00de1e2484a873d064a0d9c1b883731e121d248ea91af0e52321c5ce896f144501be6808eeb154e148c5698a6b15020e5456b89d1128636f484a857d00de1df456e91a320de1d945e68907120a1b3c36885b310761e843df87e7102e403c8ef8a52a01f20c416e8cfd0fd60e04769827704123c8a037cad715a636f484a873d00de1d248d5406f864a2a045358a53201e0b74833837506d627fc51c8b57106201ba775ceeb1df5475e1aa87349dd736ec77590951cda3bac84a91c523ad3bae7758dbaa2df0e5416b91cc98b30b741988c589dd736f484a916f1dd61df48efc73923570d7c1aa91aa9dd7425439e8bf506be3baa8b7ced10c6236f4680909523be1df48f38b9322dd479e3648af5150e281452c8e67147d479653291e38ad227ca8f0caa70ad227fa8efd0950e6547761ef91cca3b70c9c19589f484670e741198382a3b31dfc39951d78c6245ba8eac6c92029474e2b489f4a3a30d541b590b8a39f1fac13d4c5784f620c462b51cd867a02f4594cb2904f5472e29191c99bee471e6e18904a38b0dd439c51c3a12a1ce20fcc01f03f146fe5198a43237e28ba8e0c565149946fe2f18bb497e72fcc82351bd83b23e025d5ca2314e22b8456b8a3f150e2eac8c150958e8642528ddc00915b946e6532856514d142ee54b90bb158d46de3c18bf4a2b7456c53550b7958a2b4450d8a51216e29fa8dac32f191146ce194834113e146c627b8015202d42568b98699212946be7848a2d21622912649cc9314e93bae364863114e240545118a3f150e0b5c77551ad94ea255c4d089e515e62b6c54f8a2715f62ac483491a505ae18c42918dc30e5222e44828b9d227244fc1cc86cb1bba1edc3b685f50f85321e6438d80a35746a40d98efb234e36028d4cf3315e9) (q (ReplayFast.packedGroup 6 0x1a7c8e245fb85aa0f9419391ce8bf31a6439e406f80de17f42fc81250e8617ec2ee8c431a2e0a343a183670c363eac8498d090a461e241e8873d0cea0b046b786310c7a241c4e88943143a468c418888518de0814331866b01d6427230dc7432055149e087878900de17ec293869907a204946fc91ae821f01bc2fd85fd021e29b45168a6314ee186c8ba85dd14ca298453886e30ec6241c34c8831148e15a44f9836d0f52187c4d588d7008e1c945088205065e36ca46bcc6f174236ec508461b8e86412a087c10f0c361d0c46b9175133601bc2fd86390e461d345dd46638e46158c3318f2297772a1457686991d5d266e8ba806f0bba2eec2c88907106235646b68a7b149a33644cd4d6d8e9a148c16091d89ab32a7c39d9194977701bc2fd91750e7642d230dcbbb22662b4c35f861a9777043c3a18fab17761d346674bbb9776148c03785fb0bba18246ac8591120e24243f588d305ca0b8c6b1895713422a2c56d8af3234a387433b8489090e2f6c3cb8a2710ee0b1439086cb0a29358e3a68c089ab301bc2fd902a97771d0c684410f94762eec31c810e977701bc2fd8a45146617742938a310a460b0451589cf2339149e51c8ef71d5504e609c8afc85830b746d241ad83e22ff40c2c25704a60a9c1144139827206146da87431b82396c80781ad0e8615942f3423383961ad20d6c743201e34220c2d0bb1b72061409c874904661d0c03785dd035a149c160499b942e1cee1b58d228a4f18e42b28ebe85830b04558423394621d0c2934185a17636e403785dd027208cc3a48d6d19d2061439d8a33156629ec55687dd1bee1b8c0fd890718de199c33a899b23ad1cee3a4873b00022fd44cdc7430f1d1cee3a4806f1ada33a48c985dd06be383c3ee81fb0aca2b4453f83df13ae348c56241858e9201bc2ee873b156629ec5269105120e20c466c8185142d1cee3a4806f0bba266c39d8ad114fe294450d8f4505ba46d24cdc06f0e92061239dc565046518161b5873a8a4f291451b8a430b5246fa119c13914621d243a181ad94f22a8403785dd1bee241c3c78d090d32475c8f641398afa0b9c8fb85dd026e2a74557895313c22b8c539852305ae08cc2fe85f90bf635f457c81ad0a4e181431c8ea115ee0e6c57886e3132e00243b18a5b059a0d5c4838905042e093c4128bb303a204e482d4605955e2b8c2fd8af90a46177486d8af08a4f04dc8fb82330bf629cc54e8aaf0a462b8c2ee899b15f24724544423395fa04de8fb86050a4e04dc53686390e9a29ba09bc5fb026e1d0c11988d795ca2b8435c861b8e9a2b7a119c2330c331e2400483d186e21cea119c6310f1237ec56e41378e861c942fd85f90bfa18242ee857d046604dc4a389d5198a2b9c5418ae5051a42bc5da87670b6216cc482883b073a44343df881704ed04e629f82f2826f18c42be85dd0c1217ec11982e707a21c9439185f90bfa235c2c88009120e241434f8825176620ec09c861f0c32186c5dd813715160e3c44e8a09139e0dd4796413787361944329847b134e11cc0e881ef03ca12ac1798067007a02d409b8166977718f431d86310e4a0b9c56d906f150227444c6894315ae262c1cd807d073a16c48e641398d3e0b9c39e8d6706be35dc5dd813915612eee7f485691cce27d246bcab3151a2bec56e8699213215a44e788d6805f00bc6d94527a3ee18142fd85dd0a4e44cc54b8aa90a4629b41cd8ae705ae1fa44798dc3120a27544a3899115c237bc3ab807d0da21d9c26b86e91bb9149e8fb86050bf617742938a65200e29dc531874314ea0b9c5388efb0dc61a643b189070fd63c24294ce6d23c5149e3a182d723ee18142fd85dd05ce149c2948bbb15622bec2918873120a46943b6812520e52eee17385fb0bba149c29487891ab22eec6b18d670d3246ea6b1c69f1ac52eee3c48df91776358e1cd82d705ce002474a8bbf20b1356616b91d50fd221cc4798905194201f436a85b10d9226644a789dd227a2bd2294ca8f0f123424827869b16fa37e46ac452785ae18242be82331ac627145598937130229ec5588bb507be0e3c2d885b31bee241c48288250fd620ec29485270a760e741c082f30f7606f43cd4d638a460b5c8e5839b0fd220848e38af5151a1b2444e8add1416273c34c907714bd08ce16b8a79138224cc5508a9f071e2ed41ef8df709ae241441d82328c0b47dc6dc874905ce00040c2c1851c6110ee3a6843a830b011c34f84fd0c0a06340c28d62a38f471c2c851fb8eee373a3cec32719220bbc0ea879ca3972a2c55891cb15f50b063a982c115662ed453d51f780de2b8c4cd874300de47dc57b51f9859e07bc76351f78e9a01bc54e8a7305ae2abc29187eb120e1fa44798ae3133a27844a98aeb0e922be403e893912921b1c3628ddca3eb2414651499b8c72266a8e6c7b70f761e543fc80b905de0bcc19d81dca1b71b8c6f74f41874a47326cdc6d11b3512063af848091470b544514bb9878a3d02582c67f16090efe1df8bb898af0f9462b45618d02158282fc75f21b53db63af905e805f00e40174cef812233ba777c03d1ddd187630e8f6ca1fb024487e4c438032310a8eec67913cd000e1738002a27319ec89c46ef8c721bba5bdc37916f54536167914ca33719748cd508185ae42020c8c60103213f1e1ab8fc69aef0de46bb4f1d883a) (ReplayFast.packedGroup 6 0x78c10880168223044406b804706de046c06280d301fa06142538d25034a124400c82cd186e06ac4f1813715f906ae06b8d25008e0dbc08d80c501a603f40c284a7034a124400c82cd078e30dc8ea878515f90446023836f01ae046c06280d301fa061425383c7186e044403381ed229a0b3c8058ec70d2e0a2a088c46f094a136423240fd86de033c078c1ab1a91035e023836f01fa03c4079830508c6033c08880d70d3e1a7468740d7878e061406b909b03da092c033844708de3e742488d5e89f712442524463860a03f434f836f1a563522078c0f1060b034c2a5825109c24082078c0fd0d3e0dbc02380f11a5626aa078c0fd0d3e1a74078836f008e021c0c581a51a92033c9148065060a126424e849708c613ec57e8b3d1a1d13ee0c584e324510c160c592290d3e0c1484d846f094a147c57e4305831648a40c6869f0d3a007c1828afc863314942918aa2860b147c2528c3b0c4d06160f183c71fc103f6078836f008e03f404380f5034a46b464c8185003e3b820c2c0fd06de06946a4804701e2033c0438e4901ea06140f680670a3e32645ed8afc81fb03c41b7804701fa352418281b103562f6c18c84f7092213ec91184ad003603cc0c281ed169d0c6618280f106de011c1668ec704aa078c10b921e81fb03c41b78047018a033c088922121360c64254849109ee03f41668e1c8633426c23787f700ce0b3c18c40f186de011c34b922701e213dc24a83050956031427f8bff01f903c634b836f008e3f14078818b034a01fc6a48493019e12ac25484dd24531fdc8bb8066a44f086416682548633489412a8447063208a2912c089010a0b3412a89e3088d0c161b780471a9212ac25481ab09ba1fdc1828066a43f08a40448085243d488e01f922181fa078c1098252a43f125c00e80fca43b33fc10d8b60816f0d1416d80b6a43713fc285862c9eab03541b68f55023d48662928ac2a42f48546ab806ea42b0dd48d052138ada282a908c3a5058a00b42124c73874a0f94622827b18e623fa8bfc83104f52e2e1f28b8b11512c2e58592129cf307c473c4b0ba422485458589730e8622ba585cb0b15f905b60b7816d06192c2e90a85dd16162bb452e917f0cfa32a4572517f8e922bec3708ca7065a0ce423e917e961748542e28b0aa42b1d0c5fc52138e862bda908c74315e5482e1628149241540e65b88fd486630cc450341a1803240e209fc16b027e0682362c6c50d8e1eea907c56716462aa2462c019002a005c462520d94260d344fa520b834610aa5d4cba9061548262b39202a2cf06948b3520780623392634c69518d137266e48ac6a2471b448918d9aa40b3b1c0e48228a40729341968a32a15704cc1c3465b83e2196c855426d850609b2900c1f106d20bf27d7cb21043647fc7d78b62a3ff086c7dd51bb81ea46ea13ac275070147f62b38980a0cf419c52951cb82661f9435b85ac9a37097457891cb15ad097668d825d144947de5348a5107b629fa8f6cba11445478e1998a80961f0ccc58751d987222d1a121c2c504851ffe1ca87fe89a30e3c26851d5889a045422451cf9eb61cba8b4d16914d5472e3438a22986b30d4513491195ae2b144ff8a1d206a244454051c995b639ac5134c0795b6301c5724435886a2c1c52046558d3a1952692c36f1a492e5e5cb872ea38f2bcc51f839b14e14716576863315b546fe51f86831471110e21e84431355316e62d8872a3770d4c18e51b5867e46520f4c1e90ca546be579868315b546561d2822ea32706742134ef995e63be45434e5f9516289c56d8a751cbe290a4d3c9a71b49463e19d89ec9d7f0e9475f518586da2c5c0578738a3032a1c7828a8aa27b29942b689f29df3281452c8acb155a29c4775ceeb1df144ce186882d1f51411e8238a6ca22b086c1af8b6119fd44163bb8fd4a1e30db44b050db8e7e3f52290c4df0a4143364188bba992b32543b150bf95160f9452e42b1855a0ac43374ec19d822a6a85dce8715b942766ff8764a1331e3c399508b856e1c32020c041008619c283dcd0500cd41be2b28aaaa02f28e416a8a529d831b8454c4e979d2e2b42293c3e51ab504e61b68b64826f1a7c1ba8ec0821f011c1ba901680df04e43958751026e043c293878906ce1d0c2fc806f2095416677b8a08a00f2b9457d8a8b14ba290c51391a518aa3fd616a82051ab53d167a286b921c13d168668a989b470b546d14f2d840a1b8c6ad48a391462822749c2d51d253bde4d18a0482e305c42134ebf85aa0c9c1bf498b9316422a757cff514d53aae4a5899513b22d22750c943131a27445a44e6786e2348a72dc22904a9387610b82549c1f321467c4dc994d242fc53f4dbb94ea463c5454db595322b242b98a029b4b12ac25484dd0a4135b68c28a709ab31adc8c049d7a0ea2a5487889d69a2f0c346d7907a835b1a6c1b581ac97872dac4f18bc29a230d7c688441b8836319262ac327065e28325ddc32718a90dfe1bf875693370dcc48c48d786d61a7c1694861960a27b242dc36d077b0ef46e482ff03e6033c03347a98cb202bc32941398e561d4409c466387c20afc215461f939e297230dc487222911561af8d22805f0b54193802f0bf5008e37186cd0d960b1419d86770c6222cc4048c6f0c9a008c47b913f1bc21154235885b10c21f0c3ca805707d20b6c1d18f808bfb))) (q (ReplayFast.packedGroup 6 0x113c0aa90a891b72b143428a1a91af2b6c3428a26918b352c54a48ab85020b42453ca6505ba29322afcb87166a35bc2af8dae9143034c765442399762d6c211482983aa001c00882ed029a20a244bca8d0e9229f2150c76305421d9a44ac69d1631224e52f89291499207652f8a4916522d7470686a283130d9c0c440598d32246423e8dfb00b212b43108b088fa728841af8a568f9728146b38a228f631c5421647618822005237ccbbf230d140641887eb0c6245a227bc3671729020e1aa82fe8103484c568407f8106020403f801489e30bc4176814d04fe2252211c337040a016a190cc1b0dea13c433542bb8e4e1c8c3408c8b0ec22ce20d0c8e1166a081419b88e9117a1a043338725061e0c2c0bc863b0cd6378440580e501d22d143ca87b118a1043e0ea853310e5026e19f827a80872cf43ae40418f0e1d7201ec2050eca356c010c9070e4a026a00cc2d70fa5005600a81a0802f0f9419382d505750056010810f002e006400a8043007a01041908731095236944a8847d18850c860878019002e00546fd8b130e7e0084087874316de33145a68d550032005c00a8dfb114e1ccc4778fa30c0e1b8c190881d0ada22ac6d48dcf20fe237a190c5cb20e2151a020c10f0032005c00a8919114e310c3a086b71189008608780170032005401e84f713a6239c47785650ad220744558021008204748d8819303622f0c46b90f111be349c03781391aaa0b144e58fa3065e17ac1f28c2f1c1210aa020c017002a006408788e711de00842b488ab00820c941b9836106da0dd446f8d270f96355416a82c506421a6434988a7198a07641028631047614f44034321821e005c00c801511ce23bc2b488ab06c2349c1b687cb05aa0dd46aa837311be0c9401e80430aca207476e8ddb00de33144e5820508463e8c0d6c77d1bf5045e28f8992821f35f40878017002a00640108041007a13dc477898f0ace15bc47388ab0a021f2c190872f035a06c44718d55023a045c5f58bed06b202d4693889305aa0bc40e881d90cb245aa280c019002e005412880d30b96152c771847d1cad0c861908d2711be35f44778017003200542b388e7131e043c010804105aa1cbc4718bb30df2229c2808ecb0d923b8a280c0b5045e465444b432191be35f4477856f1156005c00c80150ace239c087802100820c841ae83531aaa1f2c39788e317662fb437c88a703b21adc280874f11891be600c8017002a1be45848ee30b263112449c46708fa224c45343219afa23bc2b788ab002e006400a856711ce043c020803d09ee274c08e811b0642064c06983d90f961cbc47687ad084e3ea444bc38f11b61d1444b410f802e006400a803d09ee0c9408788df067e0d2c3e588ab023623bc0698ea4821f005c00c8015021e22840d6c019002e005401e84f711de263c2b78c371155043e19280170032005401e84f7069a22ac708811c80830104662810f1afa19f40d0410f8082331433a801700320054021803d09ee008433b867f22d622842548f7f08fa06b4473810f115615a447740418cea006400a801700811be66f486f8996317ac3718cb08df3020c03f80811cea018c032907b0d321be273ac47d1ddd23c6296863f10e513863c78736849b1374270862a811723c4045824c9a3f172468f4e5b954216a457d4b4186760b140ec83e5185e0b5464489071f0207f441287eb07420e8c36582f10c6a2d0270ec6c91581376e6ed8f3b0ce10f463c483d0976f2edc3974e1b93921d244f44d778bc6177c52f8749149d357e4f8856d1499176603085d89a572aac2b68a0299f323cc5c38cf887270e4c8ec4d2995f617845604d0f94fe29444fe8c5914d1341e5528ab10b322a8a67dd0e314b9326674a874906312ca65248e1b14b90c665948319151d2d767488d7721092d4e55b8ac10d7e2aea5a7ca4f07ca29f2594c3191a0d278e545859f14f11cd616a873490df2bec8d287628f73085c4f5475b985e0f9486689068e6b0e3c73a8c4e8d8329c453588f714d91a8e67d90850ec91656844806689b3382478044a78d962d4a248c1f300cd11be07f91a088c72b2c5638c9b15a111163dc8ac1159e165454f444397da21cc40882f505b61e541d187b6860b190443942bb874a2ca2145c6950e6904de2fe828b026e2ba41b086090576006c00f90cf16ba373c0698301232233ac3a3878e857719141b0896301a6433a145cc2d0423433c0ffcb5d01a61d6c0d5c00f033711e42a741998d2a445209bc13702ff17f4511413782fe0d8439c8675026d05fe0bf8af523f61a8c3228fd482ff241435185df21e2432a09bc6450d463f5436086c30a56177c3198871185a1e143bb81371bae1d145384137950e0d544a789dd0d461edc3dd90f115ea177c4a7899913ba432c8328ff115c2241c48681fb03fe080c637831b063e44fc30d83d901b61f0c3cd8199025605fa088c425084e0aec0cd40fd86de011c902825481af035c1b78047023630dc06980fd022234a46d2411181ae011c1b7811b01a630dc69480d71a4a011c1b7811b018a30dc069811101fa069409b80430926006443791ad1b7903f60d580fd008e1a5c24a84ab0a32019c0f682cf1d8d06ae04480d71a4a06941b7804703561a7c7bf8d67088611147b88e5a8357035c023836f0236034c61b8afc830b2adc3648abc826f) (q (ReplayFast.packedGroup 6 0xb741f6865f155908462928a9a826f04e44e78ad71086084451f8125026d08464e78ad719222b847bf8a230cf60b9c09c8373172a2bcc57a8aad0bd6084413783fd063607ec3a78ff08423116c09cc5fd027104fe3a4877d157a16645654139827e1d2c09c413f94463244570813f14b20814543832f042227744cc894f15ea43141708311235628fa188d17f19c90b8609f90c504221d4c57a8a2319222b8452c8205150e0cbc4ee8999129e2b5c33d876f0dee2d9451f836d0622395c55e82e11f550c464a7899913ba2a1c1088a23027e296457a90c515ae1d4c5b28a3f19222b843b786f70cf60814197873d0f1e2ab41708abd221201ba170c6311242197c48382df05c220c4637831122da30125b2c32f05aa475209fc2110272273c56b86bf0e9e2ba209cc13f15ea1d2455e813906c2273c56b8b7b147e2d9409bcacb026e2ab25bdca2314e204fc57a8139139e2b5c3a48abd150e324457080190a562ab209ccc91027e2bd45bd8acb0272321c34c8baa96f732446b6882f176604fc57a8749157a08445438a71072a2e0a09fc211150e29c41ca8c9101fe2ab46f68d6d027e32145bd4ded94e2002451f8c91182e37b455e8e57a25a01ba6f6c2110ea6273c5388009147e305c556836d150e17ac5da85930b3e2a6c0698e570a9e12847aa413f94e22a1c1ef8a2315c227744cc8a591ada0b7419782051ab620bc41886f50dee20ec4298383027e109a108caad15e637b451f8c2d0f0608445654ded85ce37b46e78f7f0eee2bd43a28f329bdb37b41738c911cc6359c3a28baa9cc7296416a8c9115c237b456b86310eee2bd4862865f1cc537b65438c9115c21a6483e89cf1f5a25445118a59218a2bd47f9820521661d9a648caad16de37540e98af30f062b2c2b28a9b12c246b41b08a59192232a456b48dd8ab21d9a0e9ce9103a6375457a8aad0d2643c47368f33218a23743a88921157932460e98b6f23f62bcc3c18ff315962a1c7488a230676076457a8aad01fe26644a782d51e8e32441d18743157a025c32f875b120e18d431b80e9104a1e546f682f0992307646488821170e30ba8fdce9103a62bd41738f3323b719148ecc74f181147560ec8d4683a7074c39f8af283a71d4c0e98747207146c6349873c83a71d2c3bb8af30efe2a1c5388749157a1df456585990cba46b416b8c4511f223fc41288310f5a46c456b8f0f20fa0c941b08a2304b6296485081d3240d46c63a48abd0eee2bcc3bf8a870efa2b2c2cc8a71235a311447c882512b23a4451151ada1e228fa608cc1105d9351e13d83a51a8d325e64b8c44a3330f14223519599523f528c8c56d1559463e06981b6a30f15b4555516b86e21e3a78ecf1d13e228ac19e8a48a2d328bc1f28a449aef29446bb8a4ca29b1d2490b50799c7641e288ac375051543ce51782d521e5444635c8abaa1e7284c5d38a848a4f1b8c293403d8cba28bc5068a451d4e0f9401e4c73867631ca0aec15d15c9438e87189f5231e27ba871d0e306820cf450950e3945e0d1c50650c794a2286c56490c715952dd63bf8b74a063280c8188a009ecb2a6c50a8a99152e2e9c5254f1d9e3a476c51744b7896e3d92867c5cf0795433655c8525152d42a655b8525152941d683a8aa0a113291456e8a77151a28a400c8ae6a10b2a9c5328a3314f6285c00c8aa8a0e32a545318a15152e28c400c8a7889b32d745328aa513f228cc53d8a4d09b230ba823c5330f75408653e83df14cd02ce059807e81ef29dc16b8a44807f03dc01f4f97a4322a827c2ca57150a2b2404b8aba8a033c244128501208d362e5d988710eae161c1c6812107150a066c58a0d1b320c946cb834520421e1c5138a230f0228a40048a110e9e3e5a079c44720e20184140838b0ea2338c7c280f3027540864f681b1141a4084227844b204241fe14390719f0e0c6a810c40507fa28a47f0c00914213f1659e883e838718f443981c30cd13ac62f58df6833f0f7c5d28e09033d20661c488190b11139e2738eb09b4328cc6d085e30e9229127d6c7771bf53ea66418c8a9dcf033c7734b5b96b62d527d1c0cf06a60bfa41fc3c7008117fe2ff883e9f3b0db47874f9189220bf27b8c44b08a20aa4168483f8c02005240cc819107d11a60c6801488870d747d641db8676076433d863117d62fb432681db05e21354234872708853cee42988f9058602548884da39b4630ba780c18f002939461d28e509ddf0b14342823a9dc70dcc5ca4417810e022420b48158d3e1ce434f895106ea282c40a8ad09dc31b2455b4ea59c3a2af274ace1d156d392635b8ab68a4314847244e9186ea355a73ac6e31251032e69385491d6a032c03f486f90de2b9272bd04d05fe258c0f383d49c530d54466808503164662708c15b0369383637b83ef0ec9377e5288d6f14d1131e3a684c70d69369631d8e289afb11f432a4d55a1e62bda6a5cddf1409349e79c8f90998b32a480e4c5194161b845014b1396262ada621cadd158a178455b4bc3831a26aa5dfc6fd0dfe0052594c59f1545092e12584508baf019c2eb82cf2285105633784150e192c4e3418abc93a71b84578459586c636143fb8594939726044e2893715622acc5328aad00f22a8a4c9caa10b3e2b0a4c7ca9d0b3e2afa477c7870796112a473c59d0f6d237e5368a8314aa316450041558896) (ReplayFast.packedGroup 6 0x149c87891e48a4f00842938b1b8d1a2262293ca690042149c53085298f122dba293c95114ea29942948526934f17cc5e945278b3e299c3a48a77083a28b4010892b137225d45238b5d1e120c9c1888d471e8207ec0e889f30cde1b743b28dff14220dd458d40218ffa22644cd88990d3223f40378a6700420b4c6438a770bd62992169c8fd1b71008647e8a63237222644e78a4714c229c41698a11065e29b4102867f0d32321c53b86e3185e008429347fd93e61ff447ecdeb1131230e3a18a6691333bec53a874108651ff6531856914c90b4e1ba88fd175a0b4a360c69b0ca50b4e1ba891914da29dc44c8a67118629a43fe890718de29c453586c11806120c0fd88c306ea011c34f84a9134e022416948c3918629d43c18d6691fb29d4461d07d1df522661ba874314ea246477d47fd8bc2104a3d7c1b106b2113a2dbc7c3113216da3bcc21b064513d627a82950f851c36202835708911a2e37b86028ce31b4c8ee8b488cab0fa467a46438dd6180e1f387648937200c1064391858a314c3bc41e994a61a0c52c413d81a2194423f847703d2019a04ecaf1013a2be439f8af70e8e190a055c7811ab9027633a8eb715e23c8454e809d15b22c0c12e8aaf0156296c5ff921d1e5a1b741ae83511512281c5208ca3071e0b5c5d740ab85ba0fb40558abf0e9a1d0c80d40ab8c8e197a04ecf21153a1d7c33a8eb715e20274512867f15c602ac24d87410e8647a45758abf20f61b842928063027a195452d82dd07da2ccc48389050fd639ec41d88710c82180c55786e1166624343d6890510e2241c4188953133a27842f58569140e3e0c5448d35065e335c1c88201096e389a32ad1e920f60f3c7d18cc489371d7c04e8af11e4202ac75b8af720461d344c7875f0cea0de43888d55203a194c32882b383e611ec7c140ab85663ada04ecf21153a1d7c33a8eb706f2254c4ce8af113c2027457186e30caa1d043a68af7157e263c2928d551796290424d82d7073623e447e87af192a271c3f58a5b0bde0f6431d863d06ae3ba418e879701b602aa32acbcb15c62bac31c8af10dc63adc520902305ae1d0c55f85250fd637bc48385dd1872328c544876f187a41ea04ec22b0c8a3c8454e86751d6e0de44a9899d0cba0274338866d164207ec36e8a5b16660b741f68907120a20c45d98f231742126c57590231cf61d0c5578abf0cbe03a4320879511861a2a24dc7410e9a2bdc4c7905a813b3c8433a8eb706f202743a0874d15ee2afc4c7849b14b60fb45d0905b11e62e1c4908aae893748741ae901c813b197411586451e422a7433a8eb712a626745788aeb0dc21a2c55788c30a46027452d921d06ba40ba04ec7fd0926125411582dd07da2ccc48388311cf61fac32087950e1a0274192865503ca085424d82528c0717c409686028e1b19743af8ba91ab61c34146820c83d307a40634f218cea2c647908aeb0e823f42796c35724393c8657886750d6e2c6456c4eb795e229cc3a2874f203504461a3811086230c9c18844d98ebe136274fc2d522652db63928b6c9ca314dc718473586764842211c3270e6904d63408422819b0cf4728407f819a01fa06cc13500fd030e061807e818f031c03f40c5818a01fa04ec09d00fd007600e80d88277007409d401b803604ea07cc01b01f1398e50c859f1429396e4f18a7c9c5f28144fa89ed1bfa27ca6f6c1e50d3a093a5eecb230e5e1a0451145cd81a217345ee4b25808e2c9264bcac314be2a84546859f05aa0c9c64b4dbb826e47aa437cd2910dd339634d8b1888271d8c2c88412998704dc5024c9194323cb455c4bdfa17e2bea5e4d16914552eae53e852514f1007e00f84968197173406547df87b61f7a5ceccd513ea284c19a8a4896f72bcc5658a71140a2a1c85087df1579223e5268ab11552299450b888f14f52d960f581ce905317ac52683e514f51f2e7e68a968e7b114439e844a8efb04dc870415d95ca36ec642815c8e17396c56845059aae45ac5b842a78e920a9c21fcb6f1baa1e3a153c74906290936274866a848b06c431340ad8efa1fdc1e1831b181610fc1538f870bfe3e5466182450eea09343a3870b1d6e141405683008efb0c6c22482a705fa09147c6476f83de2f2229ec6090bbe14f47f9473d85523e32394c1370ad62bc22fcc3730e7114f63a48abc85c33d54033417f81a6413209cc74d157904de648813906e604dc55e874900de24648c2817f14b204947bf8b950ea230720bfc139026e2af4648806f06e6246456b9185147e2b84170817f08b70b5431883290cf638ba170c137157a32440379185147e0b5409c8373192204dc55e891915ae1d2457a8ae101fe27744cc817f120a22e44178807040a0ca433d845b22720c841fa8e9e826f04e41b9841d19222b8407f8999026e296417082d519822bd429e87cb0bf20ca456b8aad0c620764295872910e62e747ab873c8a7b04e41b98f2102721e14579878915961664170837301fe3244570813714b2330457a82d5083a27744cc894f0c6217f451183290cf6076460883ab075a1cf45f688730a7a1b4c41490468e7b19ec1028807105e22e4482823b07ea44e419090fc88b70814194867b17bd0b8609c8373123204e41b98cc115ea2ab42f5813714b232445708a3f01ae288c1028ad70c6219ec7f8874115e60b843a78efa85c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0e35c821d81c22bd40d68dba81c3038410e8af319861d7c7c289510585087610e80e10ef90dde5d988ac843b0384661875f1f0a08747428bb10587464474b421d8ebe1d4c20e8f850e661e3c070821d09922ba435f80591d0d08760708cc3067a0e9420e8ae90de61d7c4ee894f1332419432e8f850e720874115835f14b2431400b827b062202ec4128033041a2004362421d883a03847c290650e721d7c3a987330f1e0b9c09b83771952140a070c75f1f0a1b841c88aed01c21ce439983730f1e1b2474380e11f0a37e474286e107222bb44ec894b132a41943af86dd1f3a1e9473684c903f6295c864831081c31b841c88aed20ca1d7c10e80e114423f0485d40e19f0a087460b8f850dc241fc564821d03123a143af8c51068e16dc760839115da27644a589950dd21bac52b90c90fa620c41618851109e2ecc5c380950d9e434c6ff85f101c22aec6d78f2085873e14370907f159208740c48e8514ae1bac374839115da1d7c62890c9068e0b142cd8869058630aa3e9c347058a214c79d859b165908762db8ec10dc241fc564875f18a20e4457686e90dd613243e9859f15761d4401091451c463a147ea87891aca0872711c2d7067a22745f6885121d51f4e2db8ec10ebe314426480bd0dc20e445768f850fa60d0481c8e8521de0e9436488f906fe3a1c43f87271c46150a81cc6e120fe2b241c890650f1240e23e9c5b71d821d7c62880bd0dc241fc564839115da419451087d321f63a143c48e69217543ee05e89d91296265400b819914ad1f4e3708a2107222bb44ec894b132a0dc43e980171d0942ee36490baa1d71c5436786d10f6221a40cb8eaaa0ff1d7c62885b70ae63b02615c6cf1d5516de1c88fd50b6e41921c8cf850dc225443af8e970722461c62843918e8642fc3af90651f0a254474b85e120fe3a1437486eb0dc21b7439c8e91064a0d841b68a2114ae13241c882d51d0e30ac644507f9f0a1e143994f85a0fe1a4c8324391867618244ec894b132a10747c28a57219224343d68390a17f2af43708abaa0ff41fc39f90be9a5734ac35b8daa9c93392455d50db871e3e0285fcaf515de428c34686b7217542ce53e859915153d561b68f55231d428e8cd8ae6a0ff1a647ea507b95ca2bcc36f8aeca0b743ec39c5047a34a2b92817c9510d322b4c3a08fee9d270e6c749501b839a00548bb821722a92e6634b8b989b3f10141ac81b10f5e41fc2254b91878e1cf417e44b1812e1f0c32b84b0896f12dc2c48585026217bc6cf450395d22b5c3198503024a2a1c4a885cb0f0619d439b874506be151c0108a2308ce2e42803d0070e92330c0109007035a2b2c2b98a9b05ce1d4c09b8325157a2dec2cc835f04b6354c875500780422a1c4ee894f1332330c1928af507be002413d835f106229640b98aac8d5b0c040f986ad05fd225e2ef85e3112d3fce060800723dd3fc673a8c8318053f3634b8bfe9eaf1ba42f78ca69e8f15b44fa4f418baa0f342ea81f3060617540f985450cb13c863a88020807b28ec506875f147e19fc01e4eb78ae6330a6ffc6d11d5536de0108db7205537664e388ad1cc6396c7468a4e993b0f4c6b5910120ca440c48386b9106231bc5428adf193a28826dcc6c9151536de0048f12807b28bc51d8a2b18aa00f269ecbdf200d33d601090b50366002482090a2991b16943dd41ad835a311a373c6e723e1321e0ec82e7199e1fa435b9071104232345014c858e8e3f52629ca87144600645704c478e8e436a61ec747181130e68d989ef066a28aa615c1fb0f49307e0d4844b089e0f0c1684c1b915a2aea607c9fb017a2a425e9cf3300421d7c8d381b2975f00245174901920224a21f4c369231d05c61f48170975b0d4c5a849bb93761d5a5d4c0c702352d262d28d3c90af3ce4458440187521d944e3890d0296215a182cc8517a90b7e0008020855b0b7c182426d88f2152a0e6c401080600520c3c5ff0ee902c61da83bf069e0ff4600831b01620e2c15681cd04da307a058c0b1030e006a058c0b1030e04ea598c781188d017660d86f500b92c6e5b0831a93e70cb416a83f491fb0f9404d42d39712248204bc5f107d21d9a010c0972096008416987fd8f062dba04bc7fd148e23f453189cf13e6025c58d87831661025e3fe8a47139e27cc47e8a63166229d43fe8a47139e27cc010869311fa298c04b8919182e04941928a2d109a406453080bd11f20dfc43f88250e4e150c066cdd901992c6e5b780208ffb1ff458d80208ffb1ff45a48c2b14592d265a48a7512a20b4a5a4cefb0042375416a82e7012e298442683271187380c60845b78d1a2c622cdc3e3032e10aa293c35512c114461aa831b16d6062c79a43a1831603e204bc3a10042025c538878316e21d048ad43a1874229d204bca7114d2144453b852709ae025a293c5af0b36230c53a451194d21d2453385990e7e29d204bc021012e29841d08a750f0a2dba1d0c52714c6164c5848efa812f1d7c5348021083a1a4c399878f227a00842938a6312c20c9420e875f1d2243c41b08a11145a3c245238b5d058a2d2404b85110dd2303c48488d30e421a146548a6a812f00842938e9114220b143a9892b137225d404b842b084a18341d08b47165a0804644409790a6213c4188b871b66025c10085b69693314c42988311c8a2992293cdb70042) (q (ReplayFast.packedGroup 6 0x1d8c0ae876483071b248f041238c12060c070808100de460468482c30efa0be43b18907120a24246378bb310e2234c1bb8957134227945138adb15822b9446b8c07058a0bdc39086cb0d9a13a428a887510ee1f0c5a385a102460e5a1bbc0950d9e1b244e88ab715a628744a190352152167c33f86d10e42139c2c242f98fa2411a161c0e1010201bc1618ad7157a17ac7b142f7a2721bdc1f38cf285870384040806f044b3eac2cd8458830732bc0c1418988b217ac752418383020d9c3c28ee303060f1c5c882fd1c2202147c641819b7a038634c80e3019a03841618181031238c20c0c0cd0302038c07082c3019a08947f5852905ed089607180e105863fac07180cd044a1e2407082c305ef35346da86b91d6e2b2a112c0e301c20b0c066869916fa3fac793877d044a292c4f882b18ad22932112c31905aa3d948188569142e2aa45d38aaa830301bc3a8818100410386066900f019a0384066884103031ba45b740e181021d3c4cd802101c23c2485840e18d321ba45be40cd88de036487180e30d32020411280e105621d447f58f27019a060454d8abd0c3e2a1a0c0d1d31a1a06044798b870ad224a44fd4181874a1ae460d40cd86322a3c53d8aa313f20e9445688f9104a03340c042b18102038401081b3093e3cca112c74d01b2038c040874f004206cc5d7904f0192002451a859f0bd62ed20c0c87f017a15a4594854282cf28145438a5918b22ab206cc0e308de03647f5415d90522d3a06cc0d908de3d1207dcabb0b3e2a6206cc69901c6426434c8bfd0d32038c60b874f004211bc024826b02ba24640408ddb0926125417b82f9060603ec0f9806701b2005437f82b1098d03ee024826b173a0c0c0f980670166036c07d8181010a059c11285931e621b743518907120a20c45d98feb1b5e2f04524426b8a3e11ec25642339a8a2a3a0aec74f08de038c34c86530ca207cc0f5815d08f6012413582330d6a131c27c84aa8467142427f84aa82bb01bc04084610e9e0084119826b0d6a1b7415a82b70fba2e740ae8b5d0d461be44838905121a0e545e6883117661eb43e58d6d1bb245c2135c02100de020412c88d504d61f745ce815d16ba1be41ca86ef1ada2a6c55e8377105d1be65098a4915063a2c70046ef872a1bbc50f8e630dc62f32377c2c51b96445c40e42338e1e08ca237d1ab08de258419289cf01c60b0c09b80810dde1e940fd874f004206cc0048baf2082283451582c5127a20b466b46ef88de038c1618961064a04dc36e874f010200840d9849f975e410437c446f81c60b0c09b89cf0e9e33d2153c67f120e31bc3778de481c71d14071802117a20002071c69923562544718408181c61d0424f869901c6194c0e8846f1bd628a457d870b010229141538a0b0682096c420c74f00410a9e6f58afb0d32194c0e889cf054e266c64b4081893e1a64328847b0ca607cc04089cf21e2216c7c190b481032acc23780808d5b034c35647d38cb211dc03f46f383f60c6a237c49f0d321ccc34c846f0f061e2457d86511bd6194c23d806f1542074437990b5192e291442d919e8de7273c8d0446f8de611bc5b846f395ea2b7434989511f4911be2378a4500b22a848d5919e88df1bcc4e78a0b1bd611ba379c69312a22bec3c48a8d074a3c3c1928a2915ea0b1452f86f305aa2d747018f808de71d3c07146e98f12000224fc0e30e8240aa08ac5cb0eba3b2c2a38161093e210408a862e88a31ccc34c8693004206b4379832508a2373c374902e8de72af456b8a3f0422314a374c6f30dc61ba437c46f397561bca37cc3df194600244868a0d0f5a387a379ca81142628bc31881d905ae1be2374c7410de62eac37446f3871e0e9a374ca81142628bc16b8c8688a311447cb90888c3f0e942d5c59f0bd632522cdc5eb1c391416480872088a3002401e443f8112021430342c3887e14dc161859b087e0b0c22885370d3237546fc806f0a0a2ad2228c0e3026e08744e7907d193a43c435c84508b372b04037875121e217f40d9445194ae2a148648a3d213a288221fc1371bd634c2161c0e30a4a114430485e1058610fc282861f15da2b9416a8df28a0b04dc25bc6b920dd1146071813708a21ae48d580e308a2149410e89cf0d32187c5678957134227945218df905aa2a2c5ef83270eca356c4838905121a07ec41288311cf61fac43888d90f5a09e47218bbb0c82447420a8ab10bfa0a3472280e900121e5447384b688a308744e7869915922bb46fc859f150a43244e383a5235628f2161d1ab1fb10a9e395806f0ea243c428282a6836b431c56340e385862a845778af51bd63e7a06fc0e301be2cba0c1c78506ce0f1c2248451030625140da42c39cfe410c57d89510d323e8210ec0e1043a0b0c0d68aef0d72140e16181ad01c22bec7c28950858703847c2850315660b0c8ef8ab08587140c1618aaa8a07166c10e90110b36087428186b90aca2a62281c59b0ea64654281459b9f0a1ba48ef859b0a060384654873f154220542d582e70e8a41122d5c5ab23562912374c5031faa32a46e045b7a2222b022cdc0e11f41140e070821d2146140c83d8f8523bd140e28185b7043a1b7c7c280e12146166c39c884306ea0d8466d45b7843a03843a590a28b37087436f8a0301c2087485181ad230e2d7a281cf3d04390e4662286b91ae1) (ReplayFast.packedGroup 6 0xd145118a59140a10140d887af02aa112c7e382cf03220f5c2ff8015030e059427f862a87631ae44a789990e922af45f68b670473074c5d9839b0eae169436284d703a620ec1cd82d704720a2c43942398c821b1c11c4399840e18243a4813f07322ecc1cd875709ae074c41d8bed05ae0cfc6268b771a6e09f42da87bb0a56260414543999c822afa1c3c631154d0a7e4ce8953165d081e3a4813f17660e6c3ab8d8f040e267c3a9844505ce108c1a18895050108e641d8e2b0d5608e2145c5810a6606f484042399b9a0e1a103c6451879043e5f6839b05ae0cfc6268ce7021d04fe103813f1879084613e8f99037d081e09f8025205102be057802517660e6c1038ac3115a2a82103c0af17661d4c0d6857e815f00943a48081229a00943a48081015e1a542638bed07360b5c1ce40af804a131c5f6839b05ae01bc2a380af073904fe0128bb3027e11540408749035a081c5658eed1579081e09f8bb30736009422a80810eae06b43a48210827f2fb409f8739064a117209fc02517660e6c34d808108de1d5c0d68207027e084635c87471ae1081e012846f0ea61a6c04081ad17660e6c1038757088a14dc26b81d310762fb416b82e706f21cdc3788325200e03fc5bb82ef1a6e1ae436887bf0f42205c3eb8ff2840f2fb41cd82d7004a399c0408cc1064a0bbc05a81ad0e922ecc3a987570b2615242224025804a186414f8bed150e1b245408207064a348c004420785ce2d9c0e886530d362eba09cc2e71872283c19589ec804b2ecc1cd80250c8a1b246048acb170604e2073c071026500965d9875307361d5c14f802514fe2a1c11c90b2804b2ecc1cd87570b2608445f682d701ce2b14012869b0ca6074476740e78516039c6f5821081cf2ecc1cd875f0eae16bc5c181d310762b4c4a18ad723461ae436880e7004a1f844078f7f07360de4529908f19fa0fb44838ed3221a20c479182070412098a145cbb307360a2c5c183991ac62ada1ccc39b17da1a3432981d119960c94787428b97da0e6c562868d0ca617e40e889fd19960d041958a1b03322942108cbb304220a2c1cc86a50c262b2a1ccc28b04222a4c5d9839b08750a2e14582110a5201ba145c211053e2a1c11cc6b9118d084614f8bb30ea6084472d8ca084232ecc36083b117da0e6c11c871b04220c941b88b6703a20e643d5828a87330e6c16b82ef16ce0b9c4b78e3d21b908461d882390f120e6c734828b0d922a6c108894f13320e62145cbb3115a2a5211cc78917da08e41b98e69030908e6548839b05ae27ec607823905de2864192828a87630a7c0e98bed17660e6c16b83b1091e2a4455b8ab914fa1b043c486ef13f63a4c11c8a4f1a222862377c78912762a446e78a4f0632265c55e46c18ea615fe2228ca0891f0a7c5d9839b05ce0de42478a790ebe1d4c3ab904f07a21112247cbb3073622b21d8c3b1128e2a5c4c88ab9219a0e6635f86d30daa074c41d8bed07360b5c6e188110c6a192c6e688910732369a1d8c2d70d9218c4439821115790e7639c8549064a34b214fcbb3188a20ec1ef850d028a135c88682d7073a074c5f6839b053e009c05087bf0f761edc3fd88170faa1f841d8857f0d92123c665833d01823cac29d813300e209dc439448f837a123c0ee457f95362274661448f988a05141ef82e706f208ac79986b91bfa0b1c42780710dd62e1c099857f0ed10ec65d98c4509ae20ec1ef850d028a0b5c1ce81d307362fb4886829f004e1eec3ea87bf0ff61edc050853701820cf45b381bd00060ca60ee81bf0d92266462d8aac853f0bbc179833b067a00a40de8cc30f7e1b241d841d397da2ecc1cd82d7011e02440e989c1053e278419489bd0dde0f7c21489dd109e1b245c389d1091e02d417782f30676074436089ac8ddf27a470d81ad1dda2732247c9c517f624844e68ea913910ca614f89e11766277424789b513ba0a7c4f08bed17660e6c36489d106522d9c0e886530f521a6c4e48009170627a40d689cc86530ca419589ad20fa26a2247c39b024a27345c186b91e32272214fcbed07360b5c24780b5009e012c035806d009a01a414f8ea105e607544af891510762ecc3ab86bf1812192c439874d13921604299881311211ba636489dc891f074c24789c08c3f02d417981d10f510a7e0e989c1053e074c4e0842388fa2c7a14fc343112a26b20e9cbb3194214dc5f685a90b3e27344e48e1b053e27840378423017a26a40e989d120fa00220e9c6c903a5108e29b806f00da01ac034804f011e012c026839b05ae0bbc17983250c3e26a47878ea103b226b434a81991bf226d421189bc8c3f14dc03783411d2626b40cc89b4837f192c0df45c18b4a2eda2cdc06500c2176a274cb47099e1354666854289cf1b3c4db8c74898f1d242308add15ea131c3a4914d0101131e2e28fa488df1d248b9846f0101127e57a86b922a511863a484611bc61d242308af90b764092230c7490102127c3a480810d3611843e285c2893f17040f787a888df1a6c8b944618e92384a22cc08114520d0c57c42fb88fa3d042a682fb0eb90ec63fd81dc84871efc3dd88450f6a090c1d842238446404c18e4377943228d40018a6685f307341484181851205840334123824606020c1ccf9206d048e09190f103064382161c3e51241060e09180e121e23fac0c18d0282bb))) (q (ReplayFast.packedGroup 6 0x11861d291f281cf277436489d10d3201a4035804d00da012c027808d1c2a19fc048809308c2201c40480e711a226e4390874f043911be3a589e8884711c42a3408d811a0134027806900d601b402584231d420134036804f00d6012c0348eab0d6e2772230cbcf0fb511762cc8c44884708ac4e28ca91382108c2b389e0884727044e280e1035a15944e643d7995244ea1cccf410eb902361eb8423011a41544f083dd13c20e644e283290ade26a422cc36516a2101e3fb85c903350e6689d89e0811b0f5c4de808d13c20d241cc89d113ba380c203408d811a108c4e690f101b303644d4443b939a03662b689c4811b108c1eb822b035a27745e7808d0d0a274402c80d8811b27744de874113ca02348f983950875108e3a089e500da01ac034804f009601344ee84230d923a82211c42307ae194a1ccc39913b910ee3a789b8884726c40e889dd0846278411587470e9e020400489b888470d0c203c68912ee2dfc3ed408d87ae0244046885310aa202446982411aa2218a1ebc74107ad0fbe2b289c087bb21944e643d793ca0134027806900d601b4025868f07631ba475043998d921d044f243298ace15bc4e080d313510b1e3398f9b063d0a664c2892913010a2e2f985ef154509de040904884731a0c57a4207a24202ca0e3c0710686071a0e9c07f0a9106460408de282eb11848144145a2e62c62087c10f0b4a168c3df410f8eae0ea436987be821b0b3c033410980ce3ce45f240818102042440a8afb15ea485448c8d808213020440a8afb15ea33946c040cb8ca2194c23f81e503de032c033407b8f1e31a2038c07101522bd4001cbb307361d5c26b80e7005202a40e982d71332000c03d8109021a14dc03e8211202a21ca086c0a915962af44cc8bb307361d5c26b80e704fa00a40e9883b17da0b5c54d85b5028a420455681bd021a2b5c30f8ea8821b09f4014883b0d7e192c4488873102e14bc296879e821302a4001899900f62ecc1cd875709ae039c13e81090052074c16b86a51a7e1eec3db82110ff221cc08681d5065104363fc827d03ba001c00587290a690426054813f15e22664502800300f615d45d9839b0eae135c073827d0052074c5f682d7068a34e42bb85b480f7039c5d9827d07361d5c26b802903a601ec64640e781520e6c5f68ccb027e2bc41a28a05189a2a1c16b82f3176601c43a987570b260de417391a9016a0c942a4864f03623522054c1d310762fb45d9839b05ae1d5c35c86d109ae02a429b80e70b4a042466582f3004e1e843df87d7102e04347f9410981ce20ec5d9839b00e21ae4368875709ae074c2d280290f7e205c14c85810ff602a43648bed05ae21cc0df822b000611647668adc81cf02a429b8bb3073601c43ab84d70da2074c5f682e701ce0644014810904560d0c0008d370c1216d2084c0e703222ecc364839b0eae1b4435c883b02e9039e5d9813f0d920e6c3ab8593015214dc5f682d7157e2b6430f87c881532ecc0e9813f040e254c0388a9d2246203c3f0807d15f204241cd875710762fb416b800301520bcc29d80b901ce21cc0878382840f04245d980710d921b441cd86b90eae20ec0c882071542000c0bac0a9028a420414c81bd0b5a204a054c02917661b241cd875709ae1b4435c81d310760b5c3d087bf04221f9c3fd881710e6077414c80a902e9081e0c8802917661b241cd875709ae1b4435c81d310762fb416b807d22461efc3f0880f0ff60a6407382ef068607740038175837a429a073cbb300fa0e6c3ab883b05ae14ec05c8873026605d4073419197660e6c038875709ae1b4435c81d310762fb416b82e719960bcc1928343068a009c0a782810f421efc3dd87e70fae205c7f9853b017221cc07383d9021e269481f8cff122e2b9a087c3ef07e209dc85540e7a21a1434073827682132ecc1cd813f00e21d5c26b86d10d72074c41d8bed05ae15f445685a5131e2a84499897d0f421efc3dd87d7102e000c03d8ccb05e60d147f9407b97660e6c3ab85a509ae074c41d82d705160ec2038c1d310762fb45d9839b0ea60b5c3a481910eae135c1cc83d716ee2d9c1778d3704fa1e843df87e70fae205c03d8e5b02121ae414c80a100e204cc4568cf1080e2a3a038c07107ba0b1c8864109957a22b454d407b97da0b5c5d98749040e06441cc83d716ee0e6c3ab8d3703a6135c5b3827d00ae23243dd86090a6e16d403d8999150e08e408786d680f72ecc1cd81910eae2fb43a4820707320f5c69b81d305ae2ddc26b8b6704fa182429b85b50f7e205c3fd87a10fae0bbc05a883b0d721b247f982990b0221cc08481bf084601ec4bb429987360b5c1c1908105320b1a211c8b51501101e2b7839887af0e6c3ab875305ce0cfc6cc8a871cb61b2444a8a8087330e645d9839b027e1d5c3a48af1131e1b242118ad8873304fc0c88a8917660e6c3ab8749157e169426b81d312a62bc436887bf102e1e843eb86b9115a20ec5f682d71c4a0cf47f982f307320ec61088872859b17fc3144191827e03ec57886b901f604fc3a38aea82ab159c55140fb97da0e6c16b8bb3040e05540c882ef016a1d243a38c090eae22d407d41918f020b9c1928343068a0a043ab81910bfe101c166844f03621d1c5014191868a1e043a385931162280a0aac2070f021d4c17383790d720ec41928343065a) (q (ReplayFast.packedGroup 6 0x14ac01b803b23fa25f412b88bf0fda158c2f589a506260d0439f89a08683263436489988627039c58c425781ce00e401d8c05163226320aec15d133a095c2b5898884af095c3a189a084af26640ae899d0d9247f44c6897312f9057632e806f02ba16ec4cc874313421b24730415d8e9226944c485e302ba22144838c9b133108fe2b6896482bb1d244d289890bc6039c01b803b0ac61c9c2b689651cda25c40ae83730e86266448c89a1036b1b244c6415d934a00e401b8979185e0f9418940e7933200ec01c8675047e263460288bf0fda039c4ce8037036a00ec01c8675047e263460288bd121222fc3f6815d12da039c4ce865d006e095c2b1856d0bbe259472b898484af14ac4c287491d3a269211fc0e70d3226720aec0e7133a19d401c803b131a3014460880d0d3e05720dac989035a269436489a10e86261429585eb0ac505764cc898d0cea00e401a89691f96361c1a089790d92259477189a081cf19d401c803700761cac8b989850a5605744b685670ad615bc4be898912ca039c4c68c05117e22f43f688e90ac617742f589a50e5619744cc86a11ea625e40d8878106de131c42b82cf1661057632e872b0ace15ac2b7897d131225940738f510d41039e2b3897d0ade259434e847d0cb219d40e880e7162e25b2073c969007200d41a183ef047d036601685ef0be21cbc4718bb3115a09fc2cf852510e221f43e38b2d10be21b406c8053029a050c2a1858908ae12ec35f846c81b300b43f1852510e221f42744093836a28da048c21b011b3e541a88b6080db368451b406b834a3c7c69240698882095412b82151e99013e0ae87510d4501362b68ace80972f6c789402d809a012c027806900d601b407389e1005a02444f2808d139201bc04989730761024e21d8460811b11844e283d70122279404685930b3e27044ee86c91d8902364ee80e713c206b44f4809113ca2714034806b009a01b4025804f005a385404689ad1cea024c06c890506d626f45d98c45136111864d480e713c202344d6837513ba024e04889e501ce2784364891913a1024675c89c501ce278404989a9012227a40d683d68123024c4d480e713c227744e2806900d60134036804b009e00b470a808d135a17ac04886771efe27444da8e670e7603944de875b1361024e07389e113ba02344d68375012627a46a780908127039c4f0808d135a1ddc6b34091938a01a4035804d00da012c027802d1c2a02440498cb087af15b44e640d981ce278404683d11359023e1938e9e805b02344d680e713c2355c016808d135a039c4f08091011e0c941b5837506e20d7c4d889a9137a26d41f282d50856214c4188709138900b604689ad01ce27844f481ad139a00b44f28777222a0362016c3d7137a27a407389e1035a273470d859908de039c4f0808d135a0c941b589b1005a1182237c0e713c202346ab89ac87af27a407389e1011a2ef44d640e7809a013c034806b00da012c1eb8ea101ce1a0c4ee44078b9e1d72073c3d701ce1cbc4708b3508de101c3a28c0913c9101e026804f00d201ac036804b07ae3a84755840703f6123c4da80e71372016c4f4873f225d11be073872f11c22cd420381fb091e26d43a787471372016c4f4440793ba11bc36e84fb13a20f5e20383d713a913ee0738683163a2e14431446f811a26b420389d50d2e19ba203c0e70122024c20389b913ba19f459188e911a61c84371846e880f13ec4f289dd01ce02344d68b2311c601c44d886c9080d13ee24789b501ce1cfc4f483ed09f514360f882fc898f011c1b781b11a3226ac0c6818b10ae0b3c8b3448f891e26f426389b101ce143447687ad23e611841c7913113c9143604689ad138a15bc4d4835d01ce1cbc33a850d243a2752286c48f137a131c4d88f5313b913f60d883570d3a34640238d4923f203d4135806702c2058c91280150a3a13f4122448f938a123c04689ad10ca15bc2b389cd135227042e6869d23f2349a247c04d009e01a4035806d00963a8404689ad06ae21944e689dd138a15bc2b389a913821b244f285cb091d13ee5f389dc898f13ec26389a889f702344d689c50ad6159c4e68f511381101e5e589d087bb07c428640e781ce0f72194c781080a1ee40c340e7811a26b407389bd06960cfc4d489b1138a159c19489c11d1207b47c440e7938a0c9404689ad0ade159c4d489c101ae011c0d88d191362047c19680d1136a03d40738407091e3ce480d851d09f5123e04689ad008e34640d8811f01a2039c2a3440781ce426c109840700ce347c28f8117095a1a5c6bc4407859e4232073c47908e2019c84d82cf04264232046c0e713c202341a1833706920d344d889b5137a26a44e285670ad60ca44e089cd080e2eb2046c48f00d201ac026806d0096013c0468e1501ce2784340822b13ba1b8c43188d10f4e2f72286c3c72011131e2b789c4891f277424789e513d21ae43a389d887df202c4748bdc81cf039c4f283ef091f1cfc4f443ef84561d7c1f789d108a337ac07043ef80d201ac026806d0096013c0468e1501ce27944ee86e30cfe218c4678b8711a231bc11586311806322c0fd89b507de26c4004913087df3f3c3ee4115822a1142073c22b0ea6277407389b1138a0fbc0d681230d9201644e843ef93ba273436489d11bd60fba073c9dd0d92274434c8e0301cd) (ReplayFast.packedGroup 6 0xd401680de8ce300d40168e04896300d401684b08cd300d401686e689eb00b401a84f48caf00d40168c268c9f00b401a8670862300d401683108c5700b401a8d46872700b41c944a7805a129a0edc035005a076a0d0c035005a068204dc02d006a026a00bc035005a005a088c035005a0442278c02d09e1187e01680351681186601691228c2700d401691cc8bf700d43ce45cd805a1e622dac02d0db116be01689968b5b00d40168c56804700b401a80228b3700b401a85fa805f00d4016802e8b0300d4016916e875f00b41d7457f806a43f22bbc035005a45022b8c035005a24922afc035005a373213dc02d006a09ea29dc035005a195a29ac035005a1f620e0c02d038101e6016803500f114ce0168f3e84c300d40168260876700b41d944fb806a14ca275c02d1b3513a601a8cee897700d4275449f806a2db2247c035005a389a237c02d168911b601687ce88c300d40168ee888bb00b401a8ddc88b300b42da40ef806a00b4077444b806a1e7a006c0350019111e01a8796888300d43cd443b806a1e521f7c035005a2cb21ebc035005a1f1a1d0c02d006a1f0a1b5c035005a1e8a1a0c035005a1ef203bc035005a01da19ac02d0f410c4e01687be80af00b402b42d1805a1eea166c02d168d0abe01687b6854b00d43c94299806a00b4425428d866a03b2138ca7f112e29ea136c367000108fe2858606846700b401a8a3914a6405c4a18a81143a31cc56d4169961e20d20aec31f07420c6a073d09f14e502ae6e9909a811f1a04570403b80761cfc047803b00721cac0558afc81b3031417f40cf854a22aa055c03901ae0d940d8878104ae033c471838d0fee2ecc28f80ab0b261d5c45740cf8e923dc439e844b0b360abc166405b8e5615e47f1403b8076016c1e18ffb15fd016e01d872b15fa034c1368f828077057404780d70362016c01d816900ca132c28f8233048a177421f82d101ce0d94173841d04ae23840678b8706f20ed4457844701b20f643b3899281b3095c4708b8711c621c406c4233807605a4265805b02ba023c06b82e7083a1cac2c985c904ae238c47080cf10e22e1c1bc8e1701b303640dac1750ace08fa0bacefd142d0366812802d06322edc06c893304662a447ac81430b0d03660168035176e159c49b8aa3155a3d6472a814301b20e5a0b4c7f71ff6016c04780d706ca095c06783bd0459033e4708b87139643442b3907512422a4202dc1b1053206d43a191090c12057404780d704ae23845c38b3504e2033c00a851d0c4e1d4402d817519ee229c1fa40cf82d21d4402dc25711c2238c82b802d006a2cd45c3883b0afa0d9416e828d1b5e381c1f6805b019e2cca146c49f15f505d60ba8afa84e30a640ae808f036206d4884860901ae4094016803506ca1d44146825711c22cd45c388e3107615f482b82dd1b5e016c1f68b3307ea033e06d8bd91c0a04643de80770abe033c3f388170fd2019c0e282711d660e041c481431da50a66884872b05322c2c3a088ae85331774884815d011e035c24f825711c22e1c6b7875120ad095e12b8a1712ee2ab212bc5670e5e08fe50a86891535057612b8a5d02ba023c11f8bb7071a3fec87c423f847e095c52e8299149e167c0738a4a853308fc88490f8847f095c11f859304a233ea11fc25714ba023c0ae8bb7071a08fa0aec0d702ba283a11fc23f14a1095e1e38ffb149615c401d8a50847f3fec611415d8d122962047c08f066e05747e141b58a3e16f4313415d811e0cdc87c80e781a61162047c0d70072042a01dc1b101ae0d943c38b908073034c7fd826d0fed00d601a89a1133200ec0da403581ce264401c8ca9006900e64c687410072265201dc03501ce32a44c840398d6e266201ac97d006a47f44ce40378f02367a01ac0351102260401b803b007226943a489850a560c4c2b1403981ce26444b08325011e262401a8881166a1a4c4c08039006e00ec2f185630ada1c9c4b2830f1cda25c2047c0e713221a4c4a889a1133206d40738991195226040d689a501ce2644349803511022cd401c8037007625f429185630ad217ac4b2898521e237e43a8896d12f225d473789710332002201ac0e713221a4c01a8979176200d44bc89811312039c4c886930bf208fa01ac8f31302039c4c88039006e05744b88035131215b44b290f112da0b54193830f1062241c5b7808f18662692047c7490eee261422e89a0806b05744b8880501ce26443498039006a18240d68951134a2684047896d21e22f6c66a899912d2048c63a80590d0a2632047c02d07ca2604410884f11e600dc487875b188a0b5419383a5011e17ac0a589db09ae0bbc29f85b482bb039c4c8869302ba095c0d6895103322684070834084af05744be89810aca26220aec0e713221a4c4c08e6d182e25944b6815d0ada26220aec0e7132223cc3fe899913421b2462280051319039e4c08037007605744c2852b04ae0a644d2836b062606b42b1898911062ecc07387770efe26844cc89790b3219fc622896917b625b2073c0e706d726741b5825687632e3c0f785d486d719f44cc4299807605744c2852b006e17ac2b18885120e0dac14c425782ba26142958039006e00ec12b899d0626158c44388bd0cd219ac31c89950e8e26941b5c6e313310c4e2f585df010206b44c440e781ce1cca12bc15d130a)))) (q (q (ReplayFast.packedGroup 6 0xf7c32f411b807215ac55a852b0e5603f457e805b07922b2c3a08ac90eba1dec6f18955120e1d14584914717362b1207ec0390ad61cac57e898301fa0dbc1ae8a5102be05a42e28ab50a560ec4562805b12fe0b54192811b0fd223841784169807215ac53f85930e56016c4bf8ff90bb21d246228de311e60f9465f8b8711b9057e395805b12fe00e42b5898301fa0d7452882d506de29fc192859315fa170c2ea8ab51ff214ac1d28c45176e304447c86750fd6192458c8ac481fb1cac4c18047007215ac57e815f01fa17540338ff908f2137c256869d210d03f60b4872b15fa260c0af805b12fe00e42b582cf159606dc56380fd0d3a45cc5628ab50bb214ac181828314a10c0e1e480390ad62ad4295863115960b3c395805b12fe0c0c6f18d930dc637bc3a28a6886071dec3864283958e18c416a832d164d03f602385210112146407e41b795960b3c03280470d2e32a49138ec716962b1414181e108e201ac00a8495095613e427f86b5168505a63958983008e2bf40af81b70a8a05a4032805b12fe00e42b58a7f067e2d2c33a869d0d2e45cc3978ac5158e2ad42ec88e30c6214ac4398745228d0bc658e8aca82d31cac02d897f007215ac53f833f0b262bf42ea80671ff2137c1d28bb70cea12b20afc0d102be352202dc0390ad61cac4c18afd00b6286c0b2c04706d2035c1f4825080b71cac57e8983045605943958afd13060944395898315fa034c2a58593007215ac3958983007629fc1158b1115fa034c233847d08f22b14343805b1ff2003c18181d1184a046e3198ee480b72b14343822b02d2439c3a78a6880731cac4c18afd0072046c4bf82510076034c2a5859314f6119c23e8479154e0bc455887cb142e131402d88e303a22ecc5f791648f97011c1b483e99dce0fa202dcaa7149a29ec199868700b6238c5f58bb30c9a2f043e58e8285e32a9c069854b08ce003c181903b03a2285c262868711c62fac32687411d05046e52682d5065a046c3e442438d0e07645cb411b88fa152c05a8b190d3a285c556897711c62fb48854039955a046c50b803914f60d243958afd130605944bf897711c62fb40ba893705e2152c1218aa70faa1f3a178caad0236285c01c8a7b06921cac57e898302ca25fc4bb88e317da11f46e88aa712b21f2a0b2c25110561ab40698b51209a258c2a5816503ce11e403340398e562bf44c182f1007225fa178c7d9154e1cac556811b02ea2bf450b83430af2238c5f586b715562fb40ec82e7083a24dc17884670c9a1c9436586c90e8e000427842f185ce152c05a82f10e9e45223ecc72b13060d64556811b142e2bf423e86ad0a9625fc05a834312ee238c5f687cf0cb21d140e8914905e11f3e55880a90d721f3a3eac65903a231343a28a648f9f2aac3e5c74f14c9090e47a88e91016238c5f683490e56260c07f8afd016a034c4bf86c903b2256436682f507461b2c121411b82361a743e4caa7155a1b245588aad0f8f1adc778408b8426078404581ce82371f1c3958afd1306046c3bc47c78e56260c57e80d10f7e057c2a44779808e0d7428c8015042e0a140338479095a137c2a3411b8e56260c023835d15fa45e407a87790886047408d8aa9163207ec10981a501a62a9c0638a7b12fe11c419f893109511f0e07a8b248a33011c1ae851900ce3ab42388285042644845d4428584a60a1412a451988f2146425647bf86ba35223dec73f158106260c48abc8f772adc3dd8abc8313062455b8e1d03122adc3ddc6b71c691ee65c38c328313062453e8e671bd637ec0c48a7d0efe03820c4cdfb0312020455e87770f572b04315c6b90e8e2aea0c4cabd0c56371c0c4462b883a1eac3dc8ac112761b743718ab90d1a3e743378e6d146a07ec5278b4f0621062620e87b90c561eec4e781888f771ee43158a190f562b0420e868d1f3a39b451a8a4f169e42723dcc41d0f5618ac50c89fb068e2af43dc818915821ae455d87bb05ce1d3c1bb47bba2ea28d20c4cab90dc6286433f8a4f169e081464881890ec91ee63af8ca90c5603823dbc74f222118ae3d58ac1083a24ec2fe89fb0e7628d419e8455149e2d3c16a80170c56354c60747ab8ebe10743d587af9bd603323d5cdfb0f062a8c55a856d20fa27ea3d2c6b915811e8e1eb880104151e8665a847f0b2901061e580408f3f20c40b9479d87da1e523cdca431a7a1d2c649479980fe38a479a479786da1ab2170c36d0e7211e425082e08db70c4c36d479596b62c120ffc1ff18590ec634e83b08bb301942ec453d8a7a2ab23c9c55f0b0d1df68f38a328ec300841ef8f031c5d1a161e3875d0ba6165233dc67b0d0a25aa33dca230cf62b820f7c1ef171d1246248900a8dcf103c3b043898abe0e221d5c21d0dcd075e0eb83ab0e3d133626689fe8ed32bac51e832d14ad1b9e4e98aea863b0c7c18e81fb0dcd1ca65668aaf1fca177c3a48abe8e17365c512918b14b51c2639288e1166a0cdc0d0849f1a760f5a37cc56d15891bc622083d68ddf237c55446e98746464a1c3c38715511b9e1ec8f36805f0c9c13d8831005d1b6621d82ae8d8b0e8415746c1926e2ac400b8a328d4b18c432f4189920e1c9445d410f83123eaa016c02d021d0a7e016829e842300b410846a1805a33b2273c02d09cd090e0168242806b00d401688fc854f00d401682a681bf) (q (ReplayFast.packedGroup 6 0x288452b8ff5147907e64a886990d3e076c35787fd12a21a643c18737064a13dc3a08fed0d6e405c3ca8a5283b706b43fe87830e6e0c944a8869f0d3219d404087450e82008410e8fed16ba076c0fc8ae92306288c8e88a5883f3328c4838eaf106235620edca85150e29245418a1305ba1e52011c2010046076c3a883e915f62ac41af81f9047a048c0d9423d80461d441f48afb20e629740108a9f07a22f6c54585fd14860e3c4514201804637020fcc7510402048c5e941db80462a7c0ed81f907a236fa0fccab100462a7c7f481f903b60fa4579835f15f606245588adb1baa3fc457241f983b6008c54f81f90f1236fa0fcc1fb03b60dcc01183e90246290c5138afb047a391c1af8adb23622b948238631040a297418d8f6107b2454401041db87d22bec11e818915622bcc0118a9f06be2b6c4ab8a8b0682241c48288b318de15a4504830515ca3fc447b81fb090607e4513812320d2290c735854103b507e634f8bdb008e0dd4129828503f23b72182c3e915f608f45588341120e008c54f85691412202418290f114861a4c54583e915f6008c7238af3153e0d7c56d8957144e41a430f833b14ba3bbc1b081fb16350d0654583e903122bec6fb892914ea1d3c2814305804617f47f54225812e0a841f74201833201ba092c1250345079e37582011ab5012e5f883a10a2d008e025845b0a52008a092c3410fe9008e092804b0046149c24d402386be2fe4558874f07d22f7c52e8a8b004628240108c591062241c3a685c6824b116c558804b004628241af83e915f61a546d681991762290c52e8bdf15160b544ef882f10622fb448389210b8e054c7ff839d0e9e10ca06fc3051b5d0136235864c80972bcc0118a0906be2b6c1f48afb15ca079c0c4804b144e037c5588ff1040a2974092804c81bf012c51383e906be2b6c57d8ae503ce2a2c17b8af3058a062433b8631208e008c504895709be378455882251cea141489f861b121a134c06f856d0a2a21d41d0843b0256065c71c44df95f62b9417b8af3058a19dc82388bd18de2424468886f09da025c39083a10d963b2202bc51500ae21e2025c3e903ce06241af8adb15ca18c457d84c51efe012c52e8bdf05aa197c55844c586e2342a22dc02320c1079e1af9000804717f41f4845b06c2373c262802320b61e3a011c35f15b6079c8348a4309be1314545853703122b945138ab106be2b6c1f48afb12ae2bcc73a8023120d079e1f484c508b60d841af80d302fe258c0f384e105c213e679c854e89bf2e0422d449b86be0fa457d849b17a5131622d8e6d0d26116c0928acf1cda19d46e7836106be2b6c1f48afb15ca411c2628c1d230a034c5a88d2912c633ac18b831c898b2b9457981251cda19d41b0835f15b60fa457d8f6103f62ac47fb8ff11b3a401222dca2706be2b6c1f48afb14ba1314572820509be1c6c5678af3180622e445e890910de461422d8a4289bf13141af83e921722bea262c6930e720db42fc832515e60d7c1f48bdf1cbe126e3a78bf888c71a34065435f87d20d7c070907d1fd510ce1c7802086bf32a41f4845108660fa448c835f0f5d10ce1f484330bfa46ac4cd8d3c88670fa421984519cce1142219ca5d1562282407283e915f62a2c8308feb00b225cc521823d0eb50fa60d68acf09362ac41f4907d20a50fa60d683e9093610cc231877f20c246ac3cd449b8e8e2fe2219c433035a2b3c5588e6d20a50fa63a383e919522fe2231c73308671a6464242278392089a1f4c1ad1b810e46588825686071dfc6fd428385061d1c3a68d9284e31b3c1664243868e068a0f0c4a10a9d01b612183031b8a1a6c0f08ba100d907861218d9303120e442ef8acb04e20fa447c81e087d309c41d282430606371434d882507d241dc6bb43e984860c0c22a8dc48723090c1818dc50d3609c43a98d0707222e840368c4511f2209475184551aed0e4612183031b8a1a6c70143698d9236ea181c24303123b442ef8b2a85070a0c35c8dba85e302e405f86d88487090c3a987490f1d0b4e225849a85072b241348aaa8487090c39942698bc6177c04087490311090e12182690e9206242ef853d0e8e3daa134c1cf048742546c941e18e8e0e420e7cacb0d721d1c56441b7950e0ccc52c40f181a203c20afc05b016a00e439f85cb0e861d743a087450f0e051421988a11f42057c5568a8715d228fc55e8ad707be18cc16b865e82bf057c51c8aa715aa2adc54082d712aa0e3c2c7415f8d6e2c745558abb20d60b4a0a2c4cd1a961adc555856f1405046e753892880b737a401cc72b15fa00e42b5805b12fe03f411583430b2e2b2c08d8ac5028a1cbc4708b870c1e2ad46548ac71cea1cfc56841458e562bf401c856b02362b1407e822b0b2e016c4bf83431ff2071c3978a6911c22e1c654874b028a057a08dc0390ad62b2c3228fdf0d92046a006c72505b20b6c326800d223d05a61a1824282bf364c23140f186de03c208dc7411ff103f601c856b0e562bf450d80fd0a8e1cac4c18afd023611e403380d1007215ac50d80fd0a91046e3958afd007215ac50d80fd1612260c02d897f02363fe42a4854708e2031c0f08c090e9a1d3c3a3826914d2378c6c981cf00e2084c4828dde82371d0c39580fd15fa00e42b58b09158a016c55a811b14fe1d0439f87451592378c8a38a690c66) (ReplayFast.packedGroup 6 0x2ae4182872f11c22e1c0e48767030a17d455141858b3a2b0c1cc8189157e0a2c55c81c9066e0c1439788e1170e0a6c4718bb312760612182c189157e0c14589429b869e0cdc2728bd9039a088c48387a7053507260c48abf066e24ec1ec83f11f2a28640e489771522238c4708bb3170e15ac4d38aa285170e642ce8ac303122afc19b893b16462f9c371867d11c623846538bb3170e05f42238a4f0162299c14581858ad60614548444783122afc2ce8ac307320cdc59188e1170e1b2455b8e4b088e299a2cec62b07310c160c48abf0d1228641b1830487332b043dd8787073207cc7e24399878e062455f82fd07320d942c7429b83122afc3978cc5162505ce5338b35170e062455f817305ba381a058c74f016107260de8185869e361414d8b5105fa07242488184839317241a784750392057214dc59d053627ea2d4c14b08b116761e18f390fee1436069819a866f062455f832509ce06f40aa8a910b2e29f42868a19069a0cdc4fd8a4f01a61ab40bf8e21051207dc3fb8f3919d6147c6ae450d957a139c0de81551522165c286447588ea074a2cbc189157e0d241a58a191ea227ea2b5c6b107421862286ca7d0d921e8455b44e783122afc51a833f06860cb41a28a1913f6139c5278a7d157a143434e8ee08a1b03c43bc81a50f85139e54881558312055455f446983122afc551856700720f44548444799c20a6c4fd90c109be15ac548429b83122afc2b78aa28377081427341058c360a943338665037611bc2238e4502090a3e285821b0dfe11a4191416b883a0de414788e300e22b040b590211e9d06f60c48039157d05ae1c78189157e0cfc14788ed0f5a109c16b88e317da0bbc0a38abd1bfa09e4626883b070241440de816b0142472c5b4428f957a062455f833f163a3d4c55b8177957232a42864133871e0b5c4298851104a20ec177838120a20a6c0bb80a1028204ca11ac38f05ae0cfc4838905121a20943d3883b0f5a3134177872f070241442138279084a08d40a3828f02d602845f0458f952215d44fd45738c7a11022b5c189157e15d401d89fa8a97068437287088a87159c54845418ebe337a29ecab70e922b72294caaf21ee2a3a293c1e50d223c6a231c52714ba29642318ede8a4f118c3a9909288c737ac294413d822a29646c4813d022a013c2318a4a827b04f452881150ea6424c733873b027e28aa09ec13d1abd14861b88b94827b149c09e87311232294c2908fbc827b04f429445279bf6296452986c914ba1d146fd8a53185a28ac6b38a0f03b236a45248a59058a1cdc192873f0a4d14a6525804f022a47045284527949228ac5238b5d1e12436a09ec13d14ba29643648deb14a504f609e852194a61d047df413d8e661d6409e854887c72a7429288d887c3449c906420984120f84185416d91da1eb44708b3507c605b4213442d8e2a19a40b7c42502de10b228bc575152105661d481588a1b055454844ff834610b226fc1b106a60ed41fe80f28673238c0548079146905ce4fd8a67067205cc1f682dd125a19c225bc33307ca077c3058c2e83bf24343d681de896704fc08a449b9bd62a5c0278fad15c911ae2ff862c87a33ce458442b1896616742c242339e0e013c6f58a78834f11540d687ae827f06b40408233034e1d4c3a6810f0e9e0084209813f120908ce0d38c0881971a6c06541a79bd6013c0378a970466069a123c3e5062108ce0278a79046606b40704233809e06b4040823308aa292a119c04f12660f9418c802e834f013c6804123812e13b41d040bd813e0c32057c1a701ea0472027c7530a6e08cc0d6808107a2246407084511efe17f409180bd031201bc3a88021048e013c4838905106202bc5178a3313de316451542478dba3eec12387a8817b1d4c11981ad07a2114429b812301c23dfc04085fd017a467451940bd817a27e44fa89f107ca31b205ec59f017a11ac75f82b088d715a453d43d18ea614dc11981ad02463c4c3a98537046606b409191d907a200846db85fd1dee08cc0d680811e0e16042b4893687a31d4c29b8233035a048c8ec83d11b6d048e5ed812288b71b2447f87ad122110ce01580270a850fa64f687df14250e7634c813720fa1d1c6b582d521e60e94461423d8e8e2aaa119ce51047a08cc09b8747096d0e1e4e789f886d315941c34233846608f429b8ed7073a0da475b86b9139e1d3c6da439d847a08cc141839d1dae02043b18eb70dc6273c6384369920a2ecc1b4823d0b52008480c8e6700010e76349875321322e4c11943698ea614dc091823308aa3b5c11e435f8142050409843418d92330a099c1330fc60fba025c04b0c2d08ce11e82331ca204dc3648db0846711441a0853701c20d0411e80810ea614dc2d4812306d208ca1a0c23d1dae41f43a98081047a16a4228878f0c0a1df473e8c450ae63a6447987b913f10c162868ca508f61fda11ed0870a6e073c070907d1fb508066fb8a7e83f31d14011413994662aac5568a4d142e2aa409c879c822b008c0ed8837236e254434f87830e6e1d0c0d680810e8a04520edc9510d3206b4040874103b61d1401083ed212d076e3fe81ad12a21a6434f87830e6e0c940ed84f70e823fb433a808103f22ba45118a59147e32ec10282d5199107e63fe81ad12a21a6434f87830e6e0c940ed84f70e823fb410e808103f2))) (q (ReplayFast.packedGroup 6 0x29f4527833300b62b0c2ff8abd01f624ec0a98ac1043214cc66f415382ee016e0c48abf00b62ae45518abd0dc619f40c7854303122afc0588a7d0bba054c5848ab70d6e2aec3a78a6702d6329c2cb8a3480b702c453e8187047e063c560805b157908fe0c48abf06660d2419f8a4f14323e5451a405b80b623840588a7d0bba2e1c6fb874514cd016e0c48abf1546159c58e8a9100b62ada0c7c189157e2af45518337067202c453e8abd0bba23845c38df718d605ca0c3c18f030e02243038abd0e7e1eaa0c3c18f07b202c42ff8ce908322af40c48abf01f6177411f81870d122c4c33e8a1923fe2ae211fc0b114fa062455f8325066e0d2419f8ac1143228d41e082fd03e21eea0c3c189157e31dc56140fb8a1608fc07d8ac30bfe1c0455e8abb0e7e1e9207dc0fb143202c453e8189157e0d2436e85dd194e1a2455e40fb816229f40c48abf0dba177407d8a670ec64084483890d0f4e1eb40c38ac1066e1cbc1ca84250e3a2af20c3c0b114fa03ec533816b146a1d7c0c387411f821c1a0c3c6dd03122afc2ee80b114fa03ec3b189070f4e31bc533816b146a2adc0c38a4f1f2a0d4455c86790de626ca0c3c189157e02c453e8b13115103ee05886dd0bba03ec5278b4f0ed6241c3d3828b04920e6433a85dd0dba02c453e8189157e1dac48687ad120e1e9c412818715720a3c589424981f6293c2ee86dd016229f45a7876b120e1e9c1458675121a1eb441282490e8a2b045a9828f83122afc32e8333127619140ab8ba11469055e1d2831105aa055a145c189157e02c44548a7c84931d7c38340fb8ebe1b742ee874515821d8c48387a701f6061c1478ab8830f0cdc0c48abf16462af207dc43f21c902c607d828b030e02c211fc2b71e0102c655e8189157e0c1456180fb0516142c2ee86dd016228d4551843f047e1c3c3b189070f4e092419ccb1d12ee159c55b8a19112a2a42124c189157e0cb41a18345149e286412489fa860b0a2c3b880fa851702c41458ac3060a139c3de430b8a5e21ca182c189157e2af41828ab91646238c1458ac3016228d439f8ac100e21502182c28b15862af407d86fb1e9e16da145c28b158202c407d8abd0d722aec36e8337157a062455f8a3512761d3c533837700e20ce4482872f16462ccc33a8ab91e5a293a145cabd03122afc14581b113f60c14020857515221d047c78e48860b062455f828b036227ec2e58516851702c42178189157e0a2c2e583c90b1d0a2e3c386288493086c2214187856e063c2858014830b0b5470340fb81f62af20b9c18714cd03ee0c28ac10e8a05cc0c28ac10f0e03ec0588a3503122afc1a18345143227ec1e48d5c82e7299c0c28ac1016228d40b9800902ed05ce0c28ac102e605de39f8ac282e705dc1ab8a4f04560a2c533818515821e1c0c48abf016228d4304817306160fb433e8b1307960c1455c82491f7505de11580b1146a0a2c0c28ac10f0e05dc08683ff0616293c724828b157605dc0c48abf23fe30fc55c81fb0cfa2c8c45b8c5c87ff06147a78ac08617299c16b8abb03122afc85f83ed1ca6356c5f38407120e24141c688250f4e20ec1768b1d04e90a2e0c2839882e7062455f832506ae0dbc3978a4f02e623820c2c62b15864444058893b030a0a2a07dc3ff158203ec145c189157e0cdc591830a830b0ce43a78a6681f703ec56183ff158202c449d83390309061e3a78aba81f7062455f83ff158205dc0588a350f02061c10c88e301f6337210cc189157e0cdc591828b12ee2ae410c8a1887ff1cfc0c48abf02ee2b0c1ff89fb086e111c1e585750b9e13742a38a90888f1e1c22686230eb910de21b8787059e2cf4204875c87ff10dc0bb836f07fd10de058842f8e8a0dda1ffc51f021b1e1c1e588ef089206bc086417783122afc0588a3502ee139c1968343068a2b045278a1913f61e1c0e683c91aba146c02043c98f0e172c2e88b3d0b9e0f242eb430b87fe2ae20bbc189157e0c2c561817715820f640588a350c1224ec55e8be715720ffc4708339170e2cd453387650ece0ff43758a4f05aa0fd48ac85590ce10ffe55e8189157e1cbc4bb8675162628642348ca923f240720bbcabd07fe0c2c561817707b210bc182c189157e1e1c5f38ab9060a23843978977162628648a18cc4885f1e1c1e5842f0b9e18ba1ffc30b15860f6428e81cd07fe293a204c51f07950ffe55e8189157e2f9c55c80b1146a0b5471a86e10d6e356c55b81fb1e610c2e1ec80b1146a10141ff8cd114ce1cfc5278189157e02c451a8ac101f620bc471830b03f60a2e0c48abf157a25dc591872f14322ae47dd8b1282ef0aa414581770812147400a41779586062455f8abd086e0f645f3817688731b3c36244378516143c55b82b903122afc55e8b130e5e23a446987210d9242fc1ccc74115810a2e1ec8189157e2af41458ab7162638747a78abd03122afc39788e1060b2e1c14dce3b1c690a2e21b82a9087211ac1ec80b115860a2c16784688517062455f8abd14320ddc4bb88e1170e1d943a790be816302c455e41c98da60b32058c1c90162293c0c48abf07321674561833705162ae4182872f11c22cd45c388e31766182449d837907da0b746d7817317b20fd406d8365036230842b58a9083930e640c2c7b714cd02c60c280b114cd06160c48abf0732167456183370516) (q (ReplayFast.packedGroup 6 0x20c3b382831db2008a041c07b027a009446d8a7f143607e4010811501020b145628aa507be00f41a380ff120e2434404882510621eb44ac8d0f084a28dc1c6808318be074411d81fb16d614440ae909a827b04540408025154a07e40108a7f07be00f403d8a1b068e24fc3228f0f158e2b2c7278481058a19fc4838909121a31bc46987ad0e421094215814913b6134c1ca81970db618e489f82a6822b009439f81cf0045043e4b18799119902363a086c9004501ee7bf807b004a2a9401e80ff03f247dc6878831120e02342408080811b00f407f81f9004a2a94687882f067207e4010807117b628da03dc69500f6477c0128023039e01ee01281f900420204046802305060804482807100f628da046c025154a02040fc802114fe0f7c01e80ff15961d0483c890710620664687403d804a27f42fe808d0e7e009401e81f905bd038e4298907029210ac5ec8097024900f601289fd21e200f404680e3004a00f4549806f00b614940fc8021011a330c50d8ac70cfe27f41b68a7f058a24fc6168ac50eee18c404090b707be1b8c65186b705ee241c482890b154a364c63787eb10e21414659831d0c36378489f82e509a61b3406d855f091e11bc76d81950f8100f6046802513fa07fc0128a1b011a330c53f81f900421cac51b810f158e00f4088c73f02d100f601e8f0c821f07e401289fd011a043c8fb80251436023466181f900420444562868d23be0002088c02514fe28dc19d81f900420e3c8a382c52379043e0fc80211b9e032e3bb8000811b00944fe8a7f00460444065810f10a22b1c08a846306c23c3c0464115943607e40108e8d1595044601289fd004641f4046410f804a27f4011865d03f2032c4178dc906c2009448c808c820339b401281f91eaa034c0bf80831e860782065c02513fa013c54981f9004201c451b8797011b0d04562402d95022b1450e89ff188640ca012c115009e00b404680251462045402787530e763422012c08d022a013c016893314f212cc54d802513ee41f46814025822a07e401081ad01020094428882f072a0f7c19e84270196066409e40cb867a36bc0808016811b00b408a804f14f206b43a9828e80b307e4010846305ba334c6d78e73214900b6016808d019607e40d6805908aa2d74231907d1e3a043a02cc02d011a032c0fc81ad00b206646ab8e9108c62d74192810f822a07e44268753035a02040108a7b126e28cc4fc8305004a16b40808bf6819704543a9873b1f5502360168bdb005a06b4040811503f2008406580590332355c748846316ba3c2419290010119032e065802c811b016c4908907120a20c40128b5713dd00f63718d74805b04543a981f9007a04fc0169181011a1794197834708c641640bf8bad01a63d0c14482e10a9d02366618347144500b601e81f9004204543a981ad0102069c39c918107be00b43b39095021d00b608a8753035a020401e81a712c246040fc802106a2288c56b8ae10daa0bdc318894f19860e541ef87390cea04fc4838905121a31bc5d9883b0f5a1afc6049037084e1d3404684d70b26065c01680fb0222205c0dc86f504c619941c284850abd0d461ca83df0bca1b241628ad3084a468c6ba41a7834e04fc1aa836d007a288c0fc8021022a2a1c1ca894f035a02042318b5d155a059c4178831176620ec4298907206e24f421386551242135c0a581de834f06b40fc813f06aa118c1b6803d004204540408f6f1e0a17943648e8d13fe1e7c429413f807a04543a981ad03f236da02cc1150ea604fc789403d822a06b40408059195204fc0d3803c86731cfc01143378bd60c7e3a8805a8497092c39e40e39f5a038a188cca918110c2e4f6856d142d0c163608a7a856f32e4119428b8e86302401141f9851607e214dc67b15ae2b4c33f8a1c851747646f5828a851f008c027841d019a3422145c74f0e8a008c0278d4c84e72e047184249804e00a417a423f804229ca0b4c08115f105360ec816905da05342534219863e31e446641ef88de0b6c18540bd814602f20efc3df09d210843f182cd04e6323a0e9c353001e3e8c7c841bd87be077c3058df6831f4484466418985b611020c3c1d9052505de333866b0c76122a0b9c6bb055d05ae14e865682ab0fcc71f4153869e0c6a054c0a918f5016e0de815500b502c61a986ac80b72af402d8e49011b2adc0a98abc80b7016c55e8a9107a211f455c80b114fa062455f808d14320d2432c80b114fa062455f81d103e628d46f488b51ea62b0405a88e3074a270a046c69d03dd016e0bb8a9119522adc02d80b114fa062455f8abd030e063c2e5808d14320d242bc82c511c223b45c387ad02e605ac3a28a672042328c21586dd032619cc24e862682e7062455f834919522adc2bc88e9101607ec1108eef01f6076451a416b83122afc0588a7d157a0d242bc88e1170e2e7c65186b702e502360588a7d0d2e086c3a28a6702d6023451a418f957a32a474a41879e9e38720bbca9119522adc7528189157e02c453e8a4f066632a455b8abd163a23845c38f4f01622d3c14d41538d920e6207dc42303a5016e551818703122afc02d8ac30bfe03ec2b3856f152227ec0a981771469054e0a98abb016229f455e816b14ce1d143d241779dea034c8268353175a0a2418d86ad03ed054e02d8747158503ee0c48abf0162) (ReplayFast.packedGroup 6 0x3a404f80cb14021a7c8ef80230b321b4412d82a50fd5032e2fe806e813f01bc748872b00da05a403787470d2a07e4010801908c60f6c03d80831062277c0128dbb14061ae48ef8022810700f40fc80210e5601b40b4874900b601ec1c788f917060ce2036c01908c601ec0fc8021071e00f4036885311f2241c6278ba51bee18343ab80cd00b501b60378025010601b4011875f1db1020e041801908c601ec193802d03f23c2441880211b5e036c1c7882505de02d403780251ade136448683750f5a313c0c98118810701ec04f801908c60c9c0fc8021071e20941ed8831005a3c2417780bd049200f4012808317aa241448687ad0dd2032c71885370bf614b431a8dc281970064231807b064e07e4010803d071e2f5448687ad189e064c4128831005a3c246d780db05de02d403783750231027e04f806f004a2a9c37c85fd13fd027e00c846303f200840658d6f013e241a065c0f900dd027e00c846300f60c9c01681f91e1220c46d981fb104a032c010838f07b601bc0128d6f09b2243404f87ad1269032e00c8463007a01ec19381f900420e3c1ed806f005a3c24012826917aa241c482890d1912209403887ad03f6008c21282b9013e38c41d88b08813f1a6c0fc802106ea093c0e88cca80f700b4037803d0bfa1df2037c10100de01ec65480251b76027c0658a80813f00b40128dbb013e28e4065c6c90671027e0fc8021003200946dd8463071e027c69a8a1d0e7e30d204fc1f900422144038833880f701ec01681f9004200640128dbb14762a0c7858a1f1bfa126c5f9407b805a07e40108019004a1d246dd805b00de14dc231803d0cba1cfc011905d111e1664119852b1dd6315408a839d00f501be037809f004501be080874900de016a04fc73f020101be027806f14f101ee00c8463007a00b462a81f900420f6c784872b109a16645c18be9056e26ec4818ebf11f20c2404f819d143a209428085310bf501be00c846303f200841ed802d007a013c2cc8a9b14621cd450a4019805a07e400c810f00de0c6403d80cb139e17f483840cb819601ec07f81f90032043c0378319005a0e1c2fe908480f7006403d410f8032009413940cb8aca00f200ccf7f0031020e1ef8e0a8033020c00c8e6d1b9e04dc06581010e92016c3bb8023021e126c747410f80460094141813706c2043c48c8f6e821f00f42cc81f900422f04479885911f222cc2958dd70b0e208c097810f05ae1fac31d863d08821b3c36882d0821f00b434c8986819700b401281f9004208cc0658022803300645438233004637ac72e4019821e00f401691e7007a043c1348083022200642b689ec822300f40fc80210102164470487608033043c04181f900421d2402d852b1bd60444500801913fd04462b6803c821f00b401e81f9004228cc4fc8a7b142e2ab41c78e1910a637ac4128b3a8107020c080c1f9004200940168000810700b401e802503f200843a4805b17022dbc6548777004636ec426859908b6262a016c02d010607fc0804083805a0db448c8083026e00f408785651d01043e016836d1232020c689813681f300f4012806d1b2a03363a1802280b31d2402d402d805a2f6c8ba802d010601646f5873f019901665ce802503f2008c3d7874900b62dec08a901e805b01640168ad3005a020c7f7405981f2016402d40f981060a2a02cc08300b22f6c03d8bf5182e19d48828083043a0d540168ccf007a07e404085e10826241c637866703f62dac3ee818b01f2043a02ccbdb0106016450e8e331441016623181f90042020c02c83db20ce2a1435b90a080b32e740fc802108c60b74041802d16aa20cc45e8059199e1d4c281829b1915020e088808300f50446088802d01062f6c6f5874100b300f401281f9004601643a4805b0b323be4447813d11f240da09ec463007a07e401088310dde0c2c2b68cd913e90166012828300b1044601283550e8e1d042704059810207e45ae8b9d1c1e0162041c74701050406069836d0e7200947aa81f909422d441808f430a9d020e01e802503f2008404080830f2e1d3402d85e10e820402041c5fd0105040608880228107020401280830e9a364c3a0802503f200840118101022311140278bb514f1020e04180250f1e30b2041c1f908c600b40108081004a00f40ff813700de0c646c982c106d2275c54b402d81061cac088802d010636b450b813d21e227e209eca7b007a2ab40fc8021058a067c094c74300b50456011803d0b322e74231802503f200845bd83e90ffe2f02041d0f1004600b401e802503f2008453d89f912c22dbc19283550f1e118c3a487df00b500b6878802d00f70094718402d80f64004016407b805a1d2404081f921e200946d6874d0d1a08743a18f6d00461e3c48691d70f5a3be435c8128805b32a403d874100f61d1c02d803d0046166401681f904d2060c040402d80f6016c0fc90f1007a09a4012802106aa06643a387410102008c3c785991cd243a4016407ba1e200f42b68a0319523f74661403d804a07e40108a7f007a03fc03d8a1b01062b2c552811506aa118c687883110a63a34011873f010604541aa8463004a2b2c0fc802114fe01ec50d803d01fe2a94687883110a63a34011890723ee02043a09078822b009403d81f9004204540004083804a2b2c0128115010207e40108a7f07be))))) (q (q (q (ReplayFast.packedGroup 6 0x332191c355021e00b46f480de821f043c17d816884371a4460a91ff04362c84328870308be2d8c373803f06450d9e654807a821f043c03d423184621c820cbc21b0829043e087819686c308148c4410f86da043c1b0808c821f04a40878101023217841b38df286eb1a443e243619952020a087c10f05f71cfc0cb410f86c2032c1ba836d010600b408780df0e8a225417d819282e71af40b9437580f604f41b6808306e608fc07382d706b21ab404f43738e8a065a1b8c56501990db6322835486d31d1411f43678a5603321b0c53700f50d6e438835b097216121adc87110e60e5c171855e810f1cfc3a38361010e0224381835a86c31d1c39f8fd504c60d841b4870506cd0da6131836106d10d9e1b3801486d30d9c00a868f1e2d0d9e8dd81ce86c310443b9840f0e7e1d1c1adcf671fa90d5608080e50d6e020a1a8c8e3176640342cf8d4c86831a44192921d043907d632886590d3a07d219cc5671461098e39f8262865303ac38442a585ce0d141528071141108ce3a382e71172238c3978f53015e0d0c1a28273046627ac19481fb0b06280a119c8e30e5e0cb439f8a5d0e8e0b9c471872f0d7208ca194c4db19c6005401c81b10f02486c194432f961e03e4197813684db088458d421789a61c82057ca2f068a27d46cc821d04da00e41928339042e29ec02380af002a0d441aa834108fa0aa21abc8f7190639d21aac52b055211f4094918086a31474256869d068214ac15483190a8d0d065408a8706822a3439f8db886832a0c5408631150e460447b88b91b861d145304339807228bc1a289f51b32120c15483410b4e0ce21a0c2a908fa2a0454386c90d6e38dc12e4339971a4602056c34f015903ce1fe80f282cb3d440b243318afa176a00dc57d003504ee2be813a80b7163402d4327897e016a18ec5bf00b50c6e2de805a863316ec02d43158986016a186c74d00b500be1f2802e830b0cb40c241e787e6079a034c43d00d10c2e0428c1e81e70d640794309a2f6020a182cc0d02290ac629282b085e3009c17843038d2e3cb204cc32701310846014821086030d3c894406f80de01ea17bc4cd010506de0db80e485c3457c046417582ea033213ed0f901f106fe13e81be847308e40b441e983d203e216fc8c501950b068df809e856f480c06642a99cee0442153d1af01bd0a968ae823e853f304c08a429ba21e032a14cd0ad02d10a3e7bc8100851b363406f428b9afe05a2141cb0d01950a0658a809e84e70a0409b426f88e6169a10bc21d1b3228bc1a289f5150e29ec10b804704da3e4c33e83250cc242b4745831b07b20aa465b8255212a1a7402d86a5150109b6517834513ea366410e832504d3011c34b821b17320a144898cfe84c71d1c7ec425d9486037c19f8a8a84b719f433340039ade000c4824001800214a2127c00107c508ce0008768843b000421a420180021c2a0ffc0011a3507e6000872881cf000407341e180020a7a04ec0010139076e0008d54839f000466241b9800209720d6c00122ad069e00090d8833f000487a419980023f420cbc001204506560008b368327000418a418380022f1209fc0011c4904f60008982827300043c641378002289208cc00115990456000895282230004544410f80021e42080c00115d503e60008a5a81cb000457840e180021e2a06fc00115ed03360008aae8197000454e409f80022902049c001140d02360008ae28107000456c408180022c0a03dc00115f901be0008165130501b60008af714ea2b6c2688a26809f00047bd8a5b06622a2201ec001203900b60008fe6804b05e414c40238002385a010c001151a2a0c5438a49151246045f38b071796435200cc905219500060128001004200640d680231dc638c2010c01906060006012800101c2399c00c4001804a006401681f90042008c29084f703b60002016c019106e008e011804f1a110096012802d010200640fc803d19522dbc4b0878506e20d9c5e9403d805a020400c806d09ee00f2036c01908a23eaa01ec1f92292006401087411dc620dc2908138805b00643bf8dfb155a2a9c36487c700450096012801903f200b46548b6f12c21e143bf837106ce36da016c019005a0d6c1b883671bd600f43a4805b035a14ac5658ac5011a024a01ec019005a0d6c0fc83671e120dcc1b8802121620202016c01912321cdc5ca87890bcd009600c802506b6342c48c8961106e2dd439c8023010219d401e805b00da04dc01685e480db006441b835b1232008c2b68ef6807b00641ad91c2805b008c3e88c63120e241436486d10d9e31bc438894315a6186c6f0826903f2008429585990f250096134801903f200842318025108602041f68767120a2ecc00c85f91dc6008c421860903f21a7c4cd826f1ff646141c68b8300b50096012802d0e8237ac3048d2b1b7500b600c846303f2008416e8609004600b46f5803d0e92016c74d852b0b32262c47c87eb0ada36ac3188a00807b008c0fc802101024164072828d01bd00b600c81f900422dbc4b0877f04d900962628019807a006453d80cb1e8d006603785fd004a00f40fc802100321cac036816900f60e3c23183db00de27e46b0885100e2008c3bb8b4c804b0064231807b064e07e40108083106200f401680250e5601b40b487491b76016c1ed806f04563c244ef852b061a) (q (ReplayFast.packedGroup 6 0x1d04080419b847245f2031d02d05ee1a0c6a5400f80c6003c2e9850d033509be57a83df14e109ae8958af484ab2bd44908aac84532a34505822914bd066e09e819b00c508a653b8c591565066e1e783cd0211018e12a806301a63b2c01c406380c63b2c09e418d8336063453d406384aa018c0af42018e4e16220d5c1ab150a29ec4aa8a86835706ac5558aad198e29920d5c5eb124237dc835895514e1059e0b38a70833717ac82f418d9556293455683e51c7501be23a806680c7063401c806f00c60356032810880df06340378325001e2eb417f82fd01aa019c0f683e0831b0444037818d026e0d1c049817f01a62eb4144800f0baa066a0c6c32500de420c2ea8251031a0354084813c831b06ac17f406f809e062c450806e83170cbc588811082bb08840ae40c1817a030208ec3351135006e1da838b00360c7a07ec0711e4900761148325043a080408e80fd003a05a40c5807b02c7016402381b10f02352400f89ab02c60cc4300851f1e51062e10088950315007607e801d003101a60788697008e06c40348d18831703f41148198803b03f411480cd04d606340cc811d01fa08a406f80e5013e045400e8201043a0c940618895011a0a6c291859f0b5e062a0c6c11d04d60804192821d01fa08a406f80e5013e0074364808301860234371818c84d703f4114820100f622540cc42558e820062129c7870086433c2048d5c84531d04114424f9caa1d8c25d8764845303f400c418d8032441c0c5c74f047d047e03a85f6818706c406140fd823e0074196818b01fa3c4a0c5c11f112a0802034c9ab031a062c68f8067098e01a48bb41e58a8e3f2402040fd84020474115821d01fa1e1c263412d87761e1c18e875c823f482414d411d803a4244096809e821b18c43718df08187011c6a48d250a4e426c249826e810b0edc1dc8d2680871e1c8a182cf008501ae2ee8266803f04745e18628803b03e4848801d007203e200ec01f01f2080410e8325049e007428f810d008e06c408f8c3700d6424c34e826f04a6079484d406b8402011c192821d03620adc07c801d0a3e047c24e828500ce03442b3829a803f080410e832501f2007428e81b1010a01ac12a801f045101ae1008047043a03e400e851d064a06c4042801501861a5c10a84a900d611c413e40c38402087407c801d064a06c4127851f021a021411490931afa09f2042c04701090076848824f0402011c10e81b1064a030c00e8085810a26aa00ec047186e06c45e180470362047c00e82450c5a058c3c382550452424c6be8c9e84ab06c40238215092601ac4d540c3808e06c408f8255059e09cc849869d04d612ac12984ad00ce079422f80c284e71e1c59e862e84ab0954227869d0f0e424a127c3250402011c10e81b1186e062c4d5401d808e091425584a502c6151434e801d1875086e33f867d026d074e18c8b08832f0b9c1a1827281532ba40548a6e82e703341a289f8824f1d2c53a410f81be2b94579825d17c500660878355005a037c00c8de9019500660808355005a037c09380cd0a4600640cb808d0e7e05a43a28129047e17ac0b981cd047e05a407286df0c720db46f783dd013d05ce0b485eb01ca1b7c31c85230d7a045408883df056202740b94197821e049c1aa802d01be006439f868f1bce05a4329847b07561d140e8873f0a6e065c3c381cd00822cf48c681b10079065e11f81690222328c4838825007a074c04f81930682312a00cc355005a037c093808905f600646f3819708f60da406683790326074c1274019805a037c1b48101011a0bec0b483ab021e033401680df06aa006431c81690a46039435e8115025217ac10d809f179620fc09b81110cfe0f7c15881739be6106c2d082e505c6121c21d8172843705a42f5916080330404046863905f605a4066852301ca1aec35e802d01be043c08a8593063a17ac1ad8018832f086c348819686db039409b867f02d2064c7ba81fb02a50cae2d5831e864724a418f42f180e247d2158c52507be1db4482887105620d6a175c3530779097e18f823e824f0dcc093424f8ad2024a096c32b0125049e09680e7047e0c8c06580f9021e040408a802d01ca037c35e86bb0e7e04a40b483ab07da049c41f859306ee241c1b6876c824f08fc07c812d06aa043c01680df0e7e05a41f68323019604a429287870202039435d86bd01ce045404f83811042097c100824f06ea0bac09387eb1cf61904178424f847e03e401680df0e7e05a4191812901ca039c080808d049e2414729437586ea1a4459e86530eba07444a043819072453c31f86410d560e2212fc3ed0d761af4738817304be0e343ae859306ee241c72943778a4a39ec3f586410d561aa42af881884bf149417780b9024e39ec1bb87ea824f20f44838126825b039c11f8323019603e4080811502220f6c096809f043a0e3c1aa802d01ca191406f86bd0d761cfc0b483ab1c76356c48388251cf639c40198612825b0e141aa412787060e0409681270d4e097c157876d0bde0e821c2c0f9047e04441ed80e70646032c0878609020200b407280df0d7a1aec39f81691c76241c48688311cf61eb41c28fc1011a18e40d6438581f208fc08883db01ce045409b832f058a3d7468b893d029210ac1c982af0fe210ec06e916286ef190421d41818512060427c436d8bd6) (ReplayFast.packedGroup 6 0x9ec622809707ce16641f785ef194e13bc0298c8103461c4c098858b0a56285a029c1d918fe0bb41af87270b15013636a86d30e5e238c5d98b4905a2217c189881f1006238459a8b8711d2202c5f58a13009a06140fe404b801e057c15082850a6e255c1468a2720d22a2c397806d11c62384475837917d62fb44388b87114a025c0298141041e028c0ce81510bc2012a029c05309aa135c267864d18921c8c31b8635199a16243f280a10881050600786c30e9e2bb2051c00f0e5e23845c3809711da1eb4471887117da2fac4ab811d041e0e8c6738c7f05da19340518141028e1c9c16c8201084e161c22b83e70bde1bc2107c00f012e255c2da82af0a76180c258411d801e255c0a8811c82bf0a8432e82850a6e10740ff872f041e238c47488e117d62fb44058b87166a00ac158815f144607f636a872f11c62ecc5a486d30626207c16582d110be200c16686bf11c22cd45c388e910162fac0ec804d04761c7c4f981fd0eaa0fbc27d85ef04c1083e183841d0542197414285370e5e238c47488e117d62ecc5f6880b170e00ac1588b490daa1b4c18982d11006207c42f8a23009b076414982cb0476083c005863700990ac60078af2846f08dc2c24151829e054417a411d823a16e2150c00f1e25012e150804a850b003c0cc822d801e08b2105c63d111a082a133c325003a24740cb407580ea185402b425380e23bea117c01d0606065a111c00f0a0d07961868c08817f0eb42d980bf06fd07366328c5d12720a7423741a9875a2edc0a7822e830f14e400b4023801e008a0afc185030e283a0a2c00f226d04a601d8e3080d706a4201844e801f1d0400c873f001d010e5018861140101060e68222803f036c0fd8fb2801f00e4007801f1bd2409200fc7411f42003e0208de900d601046f4800f02521d143a0801f00863b0c01d8267003a04b65c48256803f0104021800f06de06c43c3876f008e007a021c0411bd200f2020c7410082010c035c15f001e1e1c01e81b106b22e443a29063209d010e0a285cb001e1e1c0d881e480831d0402181ff001e1e1c020827d007a06c401d8ffd11c623845c38253063a04b4035862884a70adc0c482850ace0b547418872808307fc00785cb02521d140208267120e1e9c7fe872f078e3fec6c14041801e1e1c6a581b10c5e147c02040438e82010c0afc00f04a600f2021c15f0086003c3c381290e8a007413389070f4e131c045415f9d86010c00e85cb0a8e3b2c00787871a96057c0d88fc90795010e0078787078e1a14021803c826b29645748ae1026a288a061c36f0185099e13385eb15560ac4532412d825a003a15bc5251a850ac63708e53112503ae6d2857310e5003e39f800e805700ac01380291892248a007c00f01d601ea156cec12249007e59e801e84e72bd45438a7114462b848328ca306922e245ee419ba0ca1d9448387a70e5e0a0c2ba90e117ce2802089d0c514b2288c7eb8ae081d7066c07581130e8200640078239001e09cc14dcf5f05520d2472c42738d3a196a11cc0af1f61044e3a08019001e044c812420d818e095a089c741001e0aa40758745001e044c75d820d1556299437083df19462f9c4838aa90f4e095c0638000841b03ac3a2800f0ace044e54d8ec114f2298c89283df120e2f9c3d38a970356095a075c19b01d600745e5818a81d7066c304800f022604440b480e5019603340d380f90e8a08fc07380eb047107be28f847b03dd03ae29181151c7608344838905121a027c4188e7b055a1eb46308c5901d603a421d8bcb0fde482c09b420d9c7624343d68523120a0ab44838831104a0b547228bbb1cde277c47887eb1c8603a421d844b0c721fbc4018273034632f410641138e82044a13acaa907ca2f9a089c00f1cee066c304800f0e8a40945ae800f05363aec5f3811304ea1a8a089c645120e2414486882510621e9c41d87ad04ae159c4538113179628ca13ac00f16ba0a6c13a8eba85372a6c7608a4b17ce2e2c14d86891796285214dc93315322a3c5188a4b05aa0f945c58d5b0eca1a244838905121a20c447887ad13be45640748555055a0b4c22087f304e509d676086e11e2105ae0be816a84e70afc331814922c5015e10b805684430cec0ec88e311d22044405820f1ddd07be18a84e281a31574068419b8e82066a0d5c0c70079066e1aa800f03363a042b38d128337003c761405780ae1c820c4ca9915362554547400f8e82003a0c1ca6d14de28445e38a4682272994526838f189a0f6c6c88d3504e9042616c818881ef098c192801d0676060c206400f801e0062068c81103dd003e01c873f001d031e1ae82688117352c58e82f6801f172c139800f1bd23b2c2a384710e8a03dc11f8193022205a404f80cd05ae0e3c1ef811301a2031c023835d01160422089c09f016a024c19e82ef10422e1c490812881ef1d042e5854708e23b2c1398de9001e1d1405a80f70536031c09481ab120e1e9c1d3811301021cbc19f90de8227088408984172116319c24c866e81ef2914546829915ba03dc0cd8a7685371d040a2425584aa24845f38aa88237291408d8a32815f0cfc05742859466291451e8955147d09ce39f8741003209cc6f487411f4109ce6f48741001e00742e582730e8a3c2409481ab120e20942a480b51dfe057a139c4c9145e28ac1608b8a8473))) (q (ReplayFast.packedGroup 6 0x75e050800b03862c8c471807114ca159c0eac8950289070e0508aa902f3159c44a8a9682ab13f417040c78cfa2c8c47188e911c22fb403888d3117a2e1c3688b7914ca29dc4d386e317ce329c2fa86570c2a0a7412d87250352015a03ac67d0dc62f9c65385f100ea0fda05ac9771646287a054c67d0dc6395412740858e8e1ae405440458bfe215a005cd4b15c228fc005819717ba238459a88e9117a071c1bc8a230d02238c4a78039083a011457a8059006e296416a820516722ab46d28b3f0342156c074855502f234ec0e1844110920fea022c0ff15c228fc005819717ba238459a8b8711d222f440581c714461a040508039083a021452c820503ae05544f9832107ae15fc3da8045048102160d880f3010a3b0a005ca3f00720a9400e8345140a13f46238039054a007451f8345140a13f45568ae115ae253c57a800b016a476477d40b58a5617ac31882d71bde197c3f586f508c223e45a480c6801700e451f82a5068a28140d8801d09fa2ab43df80b50e5a0cb418f8af515c22b5c31882850a6e28fc44c820105ae01c445c8905227e477415383d710be09ac00581d505e6209c5ac8e650c9909ae11587a3061a09aa153c5f507e21d9a152c0a1112a3b0a05bc31305a21fec0ee80b70881071e5708a7114461a040e3424f859a17341278720852b048c149cbe70561084e1098dec851b2ecc45681448027016402a814d024614ac31c801284470adc5188a8f14f224cc525822305aa17ac123859b07ca209461781c51c1200c2145cbff16420d742058cfe84f306140b5c92100a905160b58a30824f0514093422394f224cc01a8a4a839b32a47d841258ade04c203bc3a511c623a447088ed17662fb445e8b870f5a311436389490d16195426b807708b2207c0a7814b05de320416c82db0d020732028c05111c502fe06f8071120a21441cd82d7022a044405f858107be328c0b8842717b21bdc09241878446049a017c187005d05ae093807114c5026e51e90c901362a12087c9391a3a05ac62e4107820e246a007c00f021d058e007816284e3003c1524261801e3e2a12ec00f04b908ee00790608043003c0104237801e3d0a11ac00f208d089600790588443003c5ef421f801e46020edc00f03b5083e00789e28403003c8e341fd801e47120efc00f239107660078c068393003c69741b9801e0a9a0d9c00f1a1106660078198832b003c0ca41a3801e0f4a0cec00f20e50616007906c82f7003c10f416f801e06ca0afc00f12ad04e60078138829b003c57640e1801e03820a3c00f14b9037e00780de8283003c5454133801e290a098c00f1411049e0078a9e8247003c572411d801e2bea07ac00f07a903c60078ada81df003c51340d1801e29d2063c6d5039102ee0b784fe8143003c0508adb147200445698ad71646238c0388a6b0d721d3c56a40519766311426b88e111da2e1c3d689490caa1a2c1f783a110f61fbc36b8051137e15bc0d140a1988e003c00880a11e26003c040872f11c601c48ed904a814719e439788e1170e23a445e80a3073e1702051c6d50cf218c402e86d30c9e11744a640a1801e0044521800f15ca19e4318872f11c22e1c57d88e9117a279c471895715622bcc82388f717ce329c0be80d081171cbc4708b8702460abc1d485c080db1d3c516401180221d1c0078d7300da1b24036808b0021004e00780128117003c35b874715d901b61588c3d0021004e470914f024d004600780131f4e0044186805280ab003c5584015861a0052008c011007100560078fd28023004c02a80110d920054540894300260a8432e8aa70bd600ac04580c714a6435c01a83e5121a20943d68156805717ac47188e117662e1c5a486d1134e09c411240158026004436480550d2e00542664011801e01540098adb163a23845c380111562003c49489210dba3f345ef4011801e0a140098adb163a23845c38b3511c60a9c7ab80550d2e0a8429b841d002a28241818a5d05aa39544f983d70742003c4388bed17d6255c2538967017600ac008864b09f621ca02ac0130542002402a86c914d601a63a7805280ab003c00981b90e5e23845c388e317da3d5c150865d12ae2b6c51380550c86025c1eb83a11002053439382d5044101560078adb002606e439788e317d60a84834887117da002414285370057003c4ab86090d961b34278811d0e4a1c9c006864d08ae08da009c00f002600ac0f28afa80a7003c7ea402b80260794015404b970e0f94617876517b205ec2ac80ee80570a84009804b005608ac18f800f1516255c53a906d05ae0e3c11a8ca31bee2f64099914b02e2109c14a84f510360b24028805504f23b540ef404d87ca055a025c02b00260a8401c82b10096238c038831f14e100ae009831f2351004e56b8af5009a004c397802b05422a1c5568d4b0a5617ac0638a590c8e368a026c013005600e4025c72f0cea022c00ac28506de03c468c804700d2489c07a85190029004e158802b05421e9c009894f150e09ec1ec90c519fe0d746a5401385620a84015803911c601c45388013050a352c1b7806880572b5c150802b0516003c57d8a290d7e2bbc0e3874f14ed00ae15082850a6e057c02581ff0da61b5432e872f11c6238447687a717d62ecc5f6887100e22e1c3d68b4900560c4c16682af103e1fc43f0804d074a) (q (ReplayFast.packedGroup 6 0x43401e80b711c6030c12b40b7976605142cf8fb48053001c0148133045e00a4054c10d004500a60148a330672001c6548cac805300a41178006808b0fc44a64029815201140608029124628fc5228a33141a17ac4bb8689194e01e403684c8805303240608045000e004406e80b71952095c4708b8704fa00940148174816f011406080390362001c086825711c623845d98b87016e03cc1c688ad0e9e0622086c00701d332a400840dd800e00446548ec281830304064c007002232a481240c1808a001c18f80b7819200446549112808b0114054c007039e0042022c0070022030c01c40298e2224a2012c2d50e5e06a447188e117da2e1c59a86d1004e39544f98012803f167c292872f1eae238c470887d17662e1c59a8433018e39544f983ee80273d5c21c400b840a238c47081a110e62cd43728329061d001e009874b0026001c01280ef0562048c099800b02620d1459188e1170e23a445e867d02be08d408e8ca70eca05f4014814700aa269c00f4029966a2e1c1a282d5040a0aec1908b3f01ba14d2009c007004a0ac40918133001604c41a28b2302de1d1c009401f823a0de44708b8711d222f415881230cfa1074183801e804b001c099800b02620d140508895024d00362b78054801700343a5800d06f2001c15881330016065c05a88e1170e23a445e80ef024619f40af841d046a047402a89a70342007e087801e801b001c15881330016065c05a80ef0246057c01c80d102de0b5c01b814716720fac02a854b0ac1002e005874b0016001c15881230cfa04cc0af8235023a0154006801d028e2c8c5f38ca705aa23a40be83f30be622f41eb874f0c363484220814d0a5e38b2006c00d09fa00e200fc74f0299003600382b10266028402a800b0e9608d408e801f01e2048c33e815f001a22e448281d90aae1d8a006c631050a14dc5f5887305d21b2c18f800d090e0d5a005c007007203440128029023a13f40054029800e034401282b1024600e427e801d033a2f9a012c00700aa0dbc01c81b1050a028400e80250f022cc47e382cf0089009609180f10c6204cc16b82b1046a047400f810d1b86155c45c88f6803f03c409185530aa232ac47b400b86de22540b14007803e00e4003801d1476065c0aa801f1d1e002a00fc00b004a1ae451e874f0072009413182a10016291475389230cfa001c5168a33003e28347d88029023617ac2958907120a31bc5d988710c363784002804789d6161c097843a8053074c150401f803e0072012c00b000e007401c8197068a00a4012874b0d92075c56e4025800e00740cb8039004a007e27e801e804b002c33e8007032e0d1401280290d921b8c00e83fd007218241428ef70f92250c49485eb0a56241c4828909110a2ecc4698d19008e1b445a480db0ac6120c244811700ae3da415c82908053001c1a28197001619f400e8039005202a405b823303ad02de0cb801d016e00e2054c00b005219f412982331b0100a60128007032e002c00e8039005202a44828e7509fa05ca054c0b7032d00a61a1801d060e00a2012c31f00b2001c0cb800b004a2acc2b38aa1112a1b2429e4025800e0d0c0cb800b0cfa007418380390d721b8c01484b5015217d42f98557018222e4482866b0cca1d9414e80248183065c00e80b789fa09c2054c6e30ec6159c0ea890480531b8c33e8efb0f9201c445c89050ec6383415389a70aae19ac3328025838a1e8a003c00700161ae40148a3c803f225401e4007800e009400f874b15cd007e05480071552002c2f580b7003e3dcc65340b7a0ca00a63a78024803f05e40504007804a0de40508645001600e4304841d0cfa2c8c47188e911c22ecc5f68871117a2e1c59a86d101521b3c5a48075003e009c15782d1023e21ac060852b0c3604240758e2d10e604ac1008007093e224c3a38a56800f001c01382d102120cd43eb83130ff60b344238a0f03ba159c05b80e900523062100c567112a34ca060cb2311c62ecc368867d0d9e2d245f6802705a21074304837900ea23a445e8a4d05aa348427d8e2d040100a6060871707f5009e01380291861047e00580250e96047a100c23d1565007e20e860906f201d459188e317662d2433e86cf0da2238444088e9117a234c43883070e962acc4ad852b059a0abc1688847101e21ac1008a29023e186c6f08109088238b4132812b07f2007c2f483ef057a080c151401f8a56256c33e822b091215bc3358563003e282a115c3ef057a015a095c52b00e617b40958ef284032c8c4718bb316921b4433e86cf01421d2c4ad82d10a5623a445e8bed0c8a08ac08f861b021203ac00380b703af13f4505411f8e9e466a03acb2311c62ecc5a4867d0d9e1b444708b8711d2234c3718be71cea3d5c3b1817d126e0b3442383ef1caa01d2054c31f0049021655990d103a600e203ecbe70cfa1b8c653817d1646238c5d986d111c22e1c47488bd11a62fb4367807d010a0b541f98b770f9a02a41028320810b249c04280c78da21b3c03e82cc810b05f4423889f023e0fda012c0a1001600e4012892304c60a0451d8a45145a1cbc7538be700f2238c4708ca707e22ecc5c38a330be615ac0e98a30804b002c01c841d03ae02d447188e117da01c459a8b7914da284453280851e12291c1028b390342009459f40858c1210741838085018d) (ReplayFast.packedGroup 6 0x866548004803f001c1d28003015e1cbc5db88e311c223b42d28bed170e1eb4368824902e2190c009400f8012007c0078ec30d120294012401f803e003c33a8009000a000c05780210141009600780091d861a2400f8675000602bc0508005142a0086145803c803f003c00480590006001413b8ec30d1200460d58fe0801f002418f8003015e1cbc471807108620512004c005000602bc0744007800602bc050800519520aa2002c0050e8e006400480230012001c85e800500b2098c761875f19320e9400180af0cfa3d4c3678bb711c623a447685990b3e16945f68871117a1eb454789330da21ae416682af05a2003c3f8886b0c36042443982ed01d608447a5812b058a13fa004c0070006001413180af014201643a5800902460ac406880551ea60e3c16b852b11c621cc5f6888910b90026002800304c602bc3a580070012004453681c300e2238c05a4011800a098c1d28003015e028402c867d1ea61b3c5db88e311d223b42d28bed00e222f43d686d10492299400782d10c360142004c0050006098c05780a10e9622540e340078006001413180af02822a0c5438b2311c601c43a58a60800b001c04e8007019a0024065801f02d2039404686e3000604440028609002223ec47988d3170e190c2798765134e107c1d082171d921c8200fc00702d2039404686e301be000c0cf809f000a182400480cb017e08fc19580cc8023001c06f80030222023407281690da2033437186c9033e027c08a80950d9e031c1688011120e2094637861b021206b431e86128023190c27989a707dd0026003816901ca02343718199000a03340088323120a002444a821a801314dc04f80df0c122ecc016800916920c32004c0df01ca000c088809f17661b3c6228bed0da21b8c0cf811508b20b34168852b1cea222c4838c6f0c3604240758f4b0af5001e0018009043a02843228007023a29145738af512b62a3452f867d1ea60e9416a88e911c223b40b68bb70e3e06a446988bd166a1eb436882090d9e003c16882cd1a421fe41f781dd040a093444640078006002410e80050c12001c05b8021004a00bc53c8567003d00be01280210012000c10e80b7000e028432280050c1200bc4a38a9714aa430c16a8035002e15d44128831017201345dd804b109d00be1d28003043a1b8c33e8f530da22f9c02e8ca7176e238c47483e507ce16c42d98bed11a622f449382d1059a11b43fc84bb0cca22340df885c803f000c10e8a8314923a2c53c867d01fa007c03e402580420024001821d016e001c570894f150e2a6c0178a5880430024001821d016e001c05080050c1214dc012802100ba251c52a80350f4e225405a405d874a000c10e867d1ea61b445f38bb711d2238447683e5117a2e1c3d689270d9e01d2012c0090006087400380a1112a044a010c0090006087405b800715062a1c52480210d7219f48648025061900260048ae7204a000c14c8af512b62a34522811d074a19f45db8f5311da1eb447186d10d9e003c4708b3511d222f45f68ab300ba06a40ac815105b60b1415f810480bb000c5468a4515ea3d4c47488bd0cfa0a644ad811d074a2edc47687ad0da21b3c007861b01420b44028c1091d7a46d2007c7b1085a052c16640098012008c0048003047200241838ec3001e1cbc9078282801f014476180050c1242f44718bb30da223b43d688e1170e23a445e88d317da1e9c371867d17ce1d8c02e83a5188a1a2c12484d700ea025406385770976003a02ec003055101460018923050228ec5178a3f1d4e28c439786d117ce0f9c47188e911c22ecc46988bd170e1b3c04a857105a22fc402e83211002082a007c05d111a084442e40098006002412e8123056208d45f3800f030a0cdc02a4009800600241508051112a3662028c009147e28ec35c8a3d000628bc5f383df00d9002629b8307000a182400180af01ba00241d28051016a238c47488e111da2ecc5f688bd170e1eb43688c450492135c03a8aa9188200ac2d44075874a05c432186e30cfa022c0608459058a0562028c003015e02843228ae1129e2ab45118bdd00a21a043768ca70bd601da004c00301ba002405780a1000a18245418a8700ea074a06ec003015e225405040c1811611640d4872505b2096c02e87a2800b064401c819900f6023407286e301be000c0cf81f9000a325205bc00304420a52003c00314762f245f38a3e8007001c06f810d000602dc01e4003821e001c06e8003003a13f40608192821f03741b38007021e04663a38018821f001c04681190332043c1b880ca821f001c07281690dc60464001801d013e037c06681f918c6241423e8071047e0ff408785990a5607d46c5410f800e037c04f8169019a318c482807104bd04363a3802c815310147264003800e037c0168747000500a606180de8007001c054810d01ba00a40038169013e037c0c9823f00e2241406685eb1252000c36e91ff01f104360038101861a006206ec0070331030e36480828053001c0b480e5013e037c05b80cb018600a411f40c9863607ba061c0cd011a045406f82d700e20e6c48282a70d62269c2b588f9104a06b4177863b0c7a02e40f040c1800e02a205bc007002202a607280df00531d3c35c81008023066444a8192800f001c014826304ce02a40038011005200e43a5874700b2)))) (q (q (ReplayFast.packedGroup 6 0x1427182150d66239203bc071007a0004003830300920d3c654803900ee0574007903d1e72172403f85450786402c24984a50c42188c1254077800232a41a7826d001e40f403f8545092612a2038c001000e00ec1b280d719c60104038807700fa3022042c079153501f6000868f1bce0acc32940778112001c5df82571ece0c141868ec31df61b2403c8adc80e300041b28041092a338c06b8ca91ff605fc1e181f7058e3022035d1e90001019e0008f390a1a019a008c20f0b3e2a845318eb1151d002e1888007801600340058023000200e4003800b024601c402681650022473c0bf8bad11c607440bd8beb03be119c0c0401180023d440ca400b800201ac0058011000e2f2c12b88e31766016482b80771e560aa203bc747039101d616687b280d701d4008803c804300043c0834f080a144c6058021015a2dcc2488b3100d607c4113847b1e6a022415a84970c3a1dd203ac007007201c6000803b01ae00da008c011007201be23e806d9612000414b8f3880bf1b240b340118022020402ec72f11c62ecc81b85930086352c4d1856f1edd010e1288000802301746bd8001000e00e402e8747112a009401d872f11d2238445e8b3500be060c0218f3d11c22cd435c80108087010c4f8405f95c229c452c8a0514460b741b08aac804b00043c0802100490176623800680a32f2c000404d8002034c45a404b8002034c18b903c806b00041a9817f175a034c0f58237119a153423b91208023295c5108aab05ba0d82005cc3d000d002600080d302fe2eb41448f88800f001c0048123023a061414940098002001c004800b00222b9c4ad8a77151a2bd433e81c1106a297c2cf8aa10162232a008c00100160024008894714da2b8403c8bcb01690046000800b000e0024322803500960f7c5f3894f00221a045e58a22809724ac538867d17ce1b3c36883e7011500d6530892f150e01e4591401f97420002005c009010a001c004801f00162aa40e990ec803f00040038009061a007c5f38bcb04e5007e83586b904de2a1a00ec0010cea1a0433e91ec80230f7c008400b94da2a0c8578ac7072a06f43088bb4800f001c091811d001608d4158867d194e17ac02a400d801a04c2005c007004600240e980070012005c11d40078012001c53b801d204a2b9c57a8b230322256c00f8a290062297c16e8ab30a56002a00ec007010a0022003c00100120074003803500961cbc01d82e11ad200f2025c8e1004e2e1c1f68254806b001c01c801d001200c401a872f04ae055433e8ec2806b0c1403c8ec2806300041a78d85004b035424840078072182400e80090062074c0038025005f11ec017402580021fdc1868034800f095c4708b35004a001a01ac009003a00e401881d3000200ec73c819b026a0fb47dc4031800200e400481d3006206bc1e28f7d04ae23845c3830d000201841a7910307b246647c3815280630004004803900621242019c56704c100c628f847b01920c6c0e9802f025a432c2ee8245007900be65a8000804b159c012402b811e288a013c92700f22962012ca9720ea45c2010c001069e01841e2815b1efa3dc200fc7a1000100760048a65003a1cbc88c8a6514da23845c3803903a639d4538401d94da19f4538401780020d94356401197ce1cbc41a88e111da00445c387ad1272276c26b86a080230f7c4d740098012008c00480f1024619e402a811d0e5e23845c38011046a24a2008c001001200e402a831904a20492003c0071499003e07d80008013002455391350012003c0408add15a62a9c2f591a3194d003e000800900720c6412882f6801322640048ae7155243b4000800f00223d6c0b282e08023251c397807915c1003e35f830d15bd002681388990cf21cbc4718beb1852028c0f2400787da0b745c38b351ade381c5ec83f50f99001600081ed03c63ce4037400385ce000600180050cba000406f809f02220394003801d027e04dc00480f702d2004406140098002000c04f8007027e04dc00e800502220cf404980e501be08fc0048faf01850026000809f01be01c44828003022203340b483df1946248418683aa800f0004003811902d1001e00480070c8a0004066875f01ca000c088809f022a037c002865d01f2069c00b827b104a20c40ab8e4510a2213c5d98b87188a1b444d38643001d0026000875f000e0044004874f0325004600280010d222ffc36e8011047e0a2c010803c8023000c0008111013e0bc406f400f8d9e053c362400980020062003c1990003000400281cd0541000600080090045000600480011d8640943a3911a800300240008007000602bc761800f00222144482827d07ca1d9438c805e8023003c0048ec30002001c00180af01421914002865d17662fb462286d10d9e1c44008859f0445004601383a504fa0f9404c84b7080214fc22c400f801e000400180af0e5e007c47187a717da1ae4013830d0135003e3af8001000e0e9400180af01421914002865d129e431452c827b05aa005c1238825106200cc0188bbb017a213c081804a80030024000800f0e964092007c009001e001c1d28003015e0014146803d11c60832000c00f000e002476183a5000602bc00f86750d120044000825702ea247c0154001814200148ff828b0dba00042d58d148023003c0048ec3003e1a2400180110009) (q (ReplayFast.packedGroup 6 0x6c000800b0ebe00cc02d8075053e17ac040806316220e4465388e300b21bac5d980950025020603a80330ace340203ac03300b6002402a86c90036000401c8609001603fc5538a4d00c6435445488e10f4e2e1c03a40338012006c01c800b000a00cc588872f11c22e1c3a7818c80eb29ec50b8a4d0c860b141f280e280e32a9c2f590d68013002400280550d721d3c797405b80160aa202ac01b0072002c0028a87155a3b0c01980550e5e23845c3800914b20b0c3a58af480b31b44367830511c22e1c53c8a8f1542292c1f28643134e19544d786c480030004008c01d0101000600580ff00d2024c0008b110722238c4748bb310160c1476186cf0da2042c008827d055242f404a80748023002c03480011622024c008808f176e0e44474880b01fe0242008c093001601a4000839116220164761810b204a002c0088567149a09d453d4011860a292c5478a9717ae0682000c09300d200ac002808b0996000476186d10e9600447a4800b05360044761800b04ae3d5c47188e117662e1c18282550ae20aa2008cec3001600445478a97154217ac3718ca680030014015808b0072002c02c831b027211ec28f800109c61894193805b00e2081a049c04d005501a6028802b80d20012004c00900710076028801d0055004e39788e1170e004a048c27f14f224cc54d8a4b142a2a5c1d481ba80eb01d463e408f80162c4401c860901fe167c2d185a5041e1d544998a9b1496285414188a90da20b1447683350f5a1fd405d4001a32e0002045c2eb0001022610c8000810f02c400040858922000203fce21000101f6180800080f301fc000407796ca0002038c0c50001000e00183ae80db2fbc00040679f060002030c95d0001017600183b2809f0efc000404b97fa0002023cd850001010e670800080770d3c000403781a6000201ac2ff000100be1da8000804f07cc000402586a60002010c04d030d006e18f8004801700143a58001000a0ed400592010036137c01d401b800200141da800b24024304070812900020d941da83fd077e03cc22481a5019e0e2c00d831f05fe04ec062400b800e000400283b5009600ea003d1d9000b000400283250016001c01083e1009e009401781f1091a3df40b080f5050e084c3a3828f004e1ae458040278fa60002012c021000e00140a0834b026100860128005000e0a6c0018005000e009458880210016021c01a402580022f2c010c007000a009c14d8001004e001402180078016001402380371b0600bc01c8007004a008201bc0010076011c00580370071011e0008bcb005f311c005c005001600bc023829a8023004453c4055950e0d24511404780020014005802f07c2010e588817f175a08dc021402f80022f2c002800b005e087c1a58224808b06dc0f4868323c500be0008bcb004f08b40008f510071007633e8f728017002c013803c8017000401d800b004e008a005c05500ba0014192800b008200e428d868f092a11ec251400b804e4094000802f00aa018400e805d0072009c28f847b0c12132c0328005064a415c85e86b91e5e0c3432c919700ce011c2b38a17126e01144828bb3115a0e3417c80d9019e0aac00540458dc6383427680450ad60f5c1b588f911f6219c43c8c6f11a605dc28a8230808f0adc37184cb1266285454789290bd6241c4828c6f176621c430d8de10da2157c023858b0b2612ba033c089097a072c35a850908ca063a030c0271d850176000849100c23e0a00ec01d1ee501561168027800200bc002832500aa360c6c28027092211fc0368038801f00042e48ca90a3e045c0078eb51af207ac87f9008804f00bc0028055004e3bdc1a680ec80ab00047fd8bb90786019c01c402f805e0154112805d0aea06ca02ec001000a00e41928d8501aa165202ac0d7000100be0008e79005e1fda019cf510001009e077834d026100560a08333028d00461a48a14800f02a40084005800a00cc00280f105622c7447180d1000e0054013814705ba016402a852b10e61d1c0fe404b80020154011856f175a04c200ac005000e00546548186802b0014158811d01e22c744708b87002a012c0ce816a809700140118001000e005400282b101e22c744708b87023a01c402a827912420f645d181530096049200ac005002a0ac2019c0071952008a009c097002500460008781069e1014289830b1a81002e26086b4800b001c00280111952002c02c874700ba0d4412b400b800e0044654800500ba095c4708b870016068c01982ac8017001c0088ca9000a0c3402e825711c62ecc182800b05523cac82b40639f82000202ec001000e3f04008cc090e8e3024002805d00be238c4708bb3170e40dc008830c80bf1cbc76182df163a37d202ec00100ba001403181ff06121cbc47188e117662cd481b859304a2017a031c001000e0174002816500c6238c4708bb3170e2cd481b82290b261a8c36e869711ca003a02ec1e500ba0014003807103fe1cbc47188e117662e1c008903680bb001c002807103fe0172038c0010d2e0242002c00100e2001c00280270076073a038cc3d0009009e0018086800b01c4002803c80172a840428a62800b002c038803d061a01dc0388007195200140ff872f11c22cd48148d4b2006009c03c81071b5d0016003803900021a5c1b185951b0a172423c851f08ea) (ReplayFast.packedGroup 4 0xe5c0a1800306f6157c1be863b1e29005600a807a803301ac328847b00cd00560008199009a04f2009c00101c900463a38008801f001400385b10b660b32006cfa90ec5002e00081008013000400c400780020452002c0df0003002c0028001039e001a002c009003a0012004c007000a03c433c8122800b00143a5800b00560004004800f0022018c6c1800d07c10046007800900560004008806907c10046192800100c200140178043006a360c0278dd321360222007c00900560004007805107c1003e0048325005600040028043008e01246c18085001e00e2004c02b0002073c004400d800a00bc000803b009e01fc03080ab18010026004904300123ddc39788e1170e0014832832280170034000c0010562002c0dc80110d12018c077400b80020084000806901de002c00980150e5e23b43d680f10562014c36586cd00361d1c110401b801600040a082b1058a057c00283791f6e052402e4013800200ac043802280131d3c00240018126002433a8001003e06d2000c0010126002400d800b00a601143a3805f1d8640a436488e1170e01c2000c0090cea00040058005002634140454013804a09a40ff40098072001402a86b90012004c01390250e8e3cba013c0371f120194013806c80270014004874b2051002600480550da2))) (q (ReplayFast.packedGroup 3 0x4c002800300021b2403180828007004400080050026003406580150c1202340b486e30016000c01686d100a204dc10d874f00020014003801302220b140b4823f03b60e541ef8ca30b66003c484890d0fe2234c3d68057084a10a40398242801b0054037800a80070014000802d0e8e000a005c013000200a2001c001000a004c00d80f90016005404681690dc6066420e806f0196167c0288137043603342f58929001a325448286d10d9e18f443880028037000400280130016005404681690dc6066420e803100a2032c09b821b0b3e03342f58929192a241c48286d10d9e31bc4388de10007004c00386e30a4a) (q (ReplayFast.packedGroup 2 0x2ecc41d8b871eba31846d98cfd17b20fd406d81fb0242029c2b5807703c2032c22980790165000e008800300161a3c00c803c8023000c0058017039d003e000823f00020014001816900161a3c654830d0196167c06685eb176a044401d804b001e1bf402081ce801f000c336897b092a124c01f807c801b) (ReplayFast.packedGroup 1 0x121d3c3a38013000a001c000823f0016003409b8169001e03e407383ed000604440c58395058a3a340f38dcb10a6214442782591062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h54 h58 h59 h64 h100 h107 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3501,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z903,Z4026,Z903,Z903⟩,Z1565,Z2418⟩,⟨⟨(R u71 Z309 71),Z3716,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),Z4095,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1744,Z2656⟩,⟨⟨Z528,Z3880,Z528,Z528⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1997 71),Z2847⟩,⟨⟨(R u71 Z717 71),(R Z3959 u107 107),(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1450 u61 61),Z2283,Z3300⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3563,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z4043,Z939,Z939⟩,Z1601,Z2475⟩,⟨⟨(R u1 Z373 1),Z3756,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1130 7),Z4122,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1841 100),(R Z2695 u120 120)⟩,⟨⟨Z580,Z3906,Z580,Z580⟩,(R Z1373 u123 123),(R Z2061 u120 120),(R Z2884 u64 64)⟩,⟨⟨Z760,Z3975,Z760,Z760⟩,Z1492,Z2336,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3596,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z4060,Z976,Z976⟩,Z1628,(R u57 Z2506 57)⟩,⟨⟨Z443,Z3792,Z443,Z443⟩,⟨Z1176,Z4138,Z1176,Z1176⟩,Z1884,(R u54 Z2759 54)⟩,⟨⟨(R u6 Z638 6),Z3924,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,(R u44 Z2132 44),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u1 Z804 1),Z3993,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,Z2359,Z3380⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3641,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z4077,Z1022,Z1022⟩,(R u65 Z1673 65),Z2607⟩,⟨⟨Z480,Z3858,Z480,Z480⟩,⟨(R u57 Z1232 57),(R Z4154 u120 120),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1949 70),Z2808⟩,⟨⟨(R u70 Z676 70),Z3941,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1411,Z2185,Z3231⟩,⟨⟨Z872,Z4009,Z872,Z872⟩,Z1539,Z2385,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3510,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,Z4030,Z916,Z916⟩,Z1570,Z2435⟩,⟨⟨(R u71 Z313 71),Z3722,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1100 70),Z4099,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,Z2665⟩,⟨⟨(R u44 Z540 44),Z3884,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1339,(R u71 Z2003 71),(R Z2854 u120 120)⟩,⟨⟨(R u71 Z726 71),Z3963,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1454 u61 61),(R Z2301 u61 61),Z3309⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3569,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z950,Z4047,Z950,Z950⟩,(R Z1611 u64 64),(R Z2484 u108 108)⟩,⟨⟨(R u1 Z386 1),Z3765,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1144 71),(R Z4126 u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R u100 Z1849 100) u108 108),(R u54 Z2706 54)⟩,⟨⟨Z592,Z3910,Z592,Z592⟩,Z1377,(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z775,Z3979,Z775,Z775⟩,Z1497,Z2341,Z3335⟩⟩,⟨⟨⟨Z188,Z3609,Z188,Z188⟩,⟨Z982,Z4064,Z982,Z982⟩,Z1635,Z2545⟩,⟨⟨Z453,Z3817,Z453,Z453⟩,⟨Z1186,Z4142,Z1186,Z1186⟩,(R Z1901 u69 69),(R u54 Z2764 54)⟩,⟨⟨(R u6 Z647 6),Z3928,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1393,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u65 Z821 65),Z3997,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1522,Z2366,Z3386⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3651,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z4082,Z1037,Z1037⟩,Z1701,(R Z2618 u59 59)⟩,⟨⟨Z490,Z3862,Z490,Z490⟩,⟨Z1271,(R Z4158 u120 120),Z1271,Z1271⟩,(R u7 Z1965 7),Z2814⟩,⟨⟨Z686,Z3945,Z686,Z686⟩,Z1415,(R u44 Z2227 44),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z878,Z4013,Z878,Z878⟩,Z1544,Z2393,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z4034,Z925,Z925⟩,Z1579,(R u44 Z2442 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3730,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1116 7),Z4114,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1773 100),Z2677⟩,⟨⟨Z554,Z3896,Z554,Z554⟩,(R Z1347 u59 59),Z2019,(R u54 Z2860 54)⟩,⟨⟨Z735,Z3967,Z735,Z735⟩,Z1483,(R Z2324 u105 105),(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3575,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z956,Z4052,Z956,Z956⟩,Z1617,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z405 65),Z3776,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),(R Z4130 u107 107),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1857,Z2719⟩,⟨⟨(R Z601 u5 5),Z3914,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1381,(R u57 Z2081 57),Z3096⟩,⟨⟨Z784,Z3983,Z784,Z784⟩,Z1505,Z2346,Z3351⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3615,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z4069,Z1000,Z1000⟩,Z1639,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z460,Z3828,Z460,Z460⟩,⟨(R Z1212 u120 120),Z4146,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u6 Z1918 6),(R u54 Z2768 54)⟩,⟨⟨(R u6 Z653 6),(R Z3932 u120 120),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1403,(R u44 Z2171 44),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z845,Z4001,Z845,Z845⟩,Z1529,Z2371,Z3412⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3684,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,(R Z4086 u120 120),Z1057,Z1057⟩,(R u100 Z1721 100),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z501,Z3868,Z501,Z501⟩,⟨(R Z1293 u58 58),(R Z4162 u120 120),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1976 7),Z2820⟩,⟨⟨(R u7 Z695 7),Z3949,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1419,(R u44 Z2235 44),(R u125 Z3251 125)⟩,⟨⟨Z886,Z4017,Z886,Z886⟩,Z1550,Z2398,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,Z4039,Z931,Z931⟩,Z1585,Z2464⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3742,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1124 7),Z4118,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1828 100),(R u100 Z2687 100)⟩,⟨⟨(R Z576 u108 108),Z3902,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1365,(R u100 Z2038 100),Z2866⟩,⟨⟨Z749,(R Z3971 u120 120),Z749,Z749⟩,Z1487,Z2332,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3589,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z4056,Z972,Z972⟩,Z1622,(R u57 Z2499 57)⟩,⟨⟨Z431,Z3786,Z431,Z431⟩,⟨Z1163,Z4134,Z1163,Z1163⟩,Z1869,(R u54 Z2755 54)⟩,⟨⟨(R Z627 u69 69),(R Z3920 u107 107),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1385,(R u44 Z2121 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z792,Z3987,Z792,Z792⟩,Z1510,Z2355,Z3373⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3620,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,(R Z4073 u120 120),Z1004,Z1004⟩,(R u1 Z1650 1),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z472,Z3835,Z472,Z472⟩,⟨(R u57 Z1225 57),Z4150,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1935 70),(R u54 Z2777 54)⟩,⟨⟨(R u70 Z667 70),Z3936,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1407,(R u44 Z2177 44),(R u125 Z3187 125)⟩,⟨⟨Z860,Z4005,Z860,Z860⟩,Z1534,Z2379,Z3424⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3696,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z4091,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1730 100),Z2649⟩,⟨⟨(R Z522 u107 107),Z3876,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1309,Z4166,Z1309,Z1309⟩,(R u71 Z1988 71),Z2829⟩,⟨⟨(R u7 Z703 7),Z3953,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,(R u44 (R Z2247 u36 36) 44),Z3293⟩,⟨⟨Z896,(R Z4022 u107 107),Z896,Z896⟩,Z1557,Z2410,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3505,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z905,Z4027,Z905,Z905⟩,Z1566,(R Z2430 u107 107)⟩,⟨⟨(R u71 Z310 71),Z3718,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z4096,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,Z2658⟩,⟨⟨(R u44 Z531 44),Z3881,(R u44 Z531 44),(R u44 Z531 44)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1999 71),Z2849⟩,⟨⟨(R u71 Z720 71),(R Z3960 u107 107),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1451 u61 61),Z2289,Z3302⟩⟩,⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨Z942,(R Z4044 u120 120),Z942,Z942⟩,Z1608,Z2476⟩,⟨⟨(R u1 Z376 1),Z3757,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1132,(R Z4123 u107 107),Z1132,Z1132⟩,(R (R u100 Z1846 100) u108 108),Z2700⟩,⟨⟨Z584,Z3907,Z584,Z584⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨Z761,Z3976,Z761,Z761⟩,Z1493,Z2337,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3602,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,Z4061,Z977,Z977⟩,Z1629,Z2511⟩,⟨⟨Z448,Z3793,Z448,Z448⟩,⟨Z1178,Z4139,Z1178,Z1178⟩,Z1886,(R u54 Z2760 54)⟩,⟨⟨(R u6 Z641 6),Z3925,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1390,(R Z2142 u58 58),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u1 Z806 1),Z3994,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1518,Z2360,Z3382⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3642,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z4079,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1679 65),Z2610⟩,⟨⟨Z481,Z3859,Z481,Z481⟩,⟨(R u57 Z1234 57),Z4155,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1952 u118 118),Z2811⟩,⟨⟨(R u70 Z677 70),Z3942,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1412,(R Z2196 u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z873,Z4010,Z873,Z873⟩,Z1540,Z2388,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3512,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,Z4031,Z919,Z919⟩,Z1572,(R u44 Z2436 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3726,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1105 u118 118),Z4100,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R Z1768 u36 36),(R Z2671 u36 36)⟩,⟨⟨(R u44 Z542 44),Z3885,(R u44 Z542 44),(R u44 Z542 44)⟩,(R Z1344 u59 59),(R u71 Z2004 71),(R Z2855 u120 120)⟩,⟨⟨(R u71 Z729 71),Z3964,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1475 u89 89),(R Z2302 u61 61),(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3570,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,Z4048,Z951,Z951⟩,(R Z1612 u64 64),Z2485⟩,⟨⟨Z391,Z3767,Z391,Z391⟩,⟨(R u71 Z1146 71),(R Z4127 u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R u100 Z1850 100) u108 108),(R u54 Z2707 54)⟩,⟨⟨Z593,Z3911,Z593,Z593⟩,Z1378,(R u57 Z2076 57),Z3052⟩,⟨⟨Z777,Z3980,Z777,Z777⟩,Z1499,Z2342,Z3337⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3610,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z990,Z4066,Z990,Z990⟩,Z1636,(R u54 Z2548 54)⟩,⟨⟨Z454,Z3823,Z454,Z454⟩,⟨Z1187,(R Z4143 u120 120),Z1187,Z1187⟩,Z1905,(R u54 Z2765 54)⟩,⟨⟨(R u6 Z648 6),Z3929,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1394,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u65 Z824 65),Z3998,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1523,Z2367,Z3388⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3661,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),Z4083,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1715 u36 36),(R Z2619 u59 59)⟩,⟨⟨Z493,Z3863,Z493,Z493⟩,⟨Z1281,Z4159,Z1281,Z1281⟩,(R u7 Z1967 7),Z2815⟩,⟨⟨(R u7 Z688 7),Z3946,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1416,(R u44 Z2229 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z880,Z4014,Z880,Z880⟩,Z1546,Z2394,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z4035,Z926,Z926⟩,Z1582,(R u44 Z2446 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3733,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1118 7),Z4115,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1775 100),(R u100 Z2681 100)⟩,⟨⟨Z556,Z3897,Z556,Z556⟩,(R Z1348 u59 59),Z2025,(R u54 Z2862 54)⟩,⟨⟨Z739,Z3968,Z739,Z739⟩,Z1484,Z2329,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3577,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z962,(R Z4053 u107 107),Z962,Z962⟩,Z1619,(R u57 Z2493 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3778,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1153 71),(R Z4131 u107 107),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1860,Z2742⟩,⟨⟨(R Z602 u5 5),Z3917,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1382,(R u57 Z2083 57),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z786,Z3984,Z786,Z786⟩,Z1506,Z2348,Z3352⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3616,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,Z4070,Z1001,Z1001⟩,Z1640,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z463,Z3829,Z463,Z463⟩,⟨(R Z1213 u120 120),Z4147,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u54 (R u6 Z1921 6) 54),(R u54 Z2770 54)⟩,⟨⟨Z656,Z3933,Z656,Z656⟩,Z1404,(R u44 Z2172 44),Z3158⟩,⟨⟨Z847,Z4002,Z847,Z847⟩,Z1530,Z2372,Z3413⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3686,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1060 6),Z4087,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1722 100),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z503,Z3873,Z503,Z503⟩,⟨(R Z1294 u58 58),(R Z4163 u120 120),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1977 7),Z2821⟩,⟨⟨(R u7 Z697 7),Z3950,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1420,(R u44 Z2236 44),(R u125 Z3252 125)⟩,⟨⟨Z889,Z4018,Z889,Z889⟩,Z1552,Z2399,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z4040,Z933,Z933⟩,Z1586,Z2469⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3746,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1126 7),(R Z4119 u120 120),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1829 100),Z2688⟩,⟨⟨(R Z577 u108 108),Z3903,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R Z1370 u89 89) u123 123),Z2039,(R u54 Z2871 54)⟩,⟨⟨Z751,(R Z3972 u120 120),Z751,Z751⟩,Z1488,Z2333,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3591,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z4057,Z973,Z973⟩,Z1623,(R u57 Z2502 57)⟩,⟨⟨Z433,Z3787,Z433,Z433⟩,⟨Z1168,Z4135,Z1168,Z1168⟩,(R Z1875 u5 5),(R u54 Z2756 54)⟩,⟨⟨(R Z628 u69 69),Z3921,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1386,Z2124,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3988,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,Z2356,Z3375⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3632,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1009,Z4074,Z1009,Z1009⟩,(R u1 Z1656 1),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z474,Z3837,Z474,Z474⟩,⟨(R u57 Z1226 57),Z4151,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1938 70),(R u54 Z2778 54)⟩,⟨⟨(R u70 Z670 70),Z3937,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1408,(R u44 Z2179 44),Z3200⟩,⟨⟨Z863,Z4006,Z863,Z863⟩,Z1535,Z2380,Z3425⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3701,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),(R Z4092 u107 107),(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u100 Z1731 100),Z2651⟩,⟨⟨(R Z525 u107 107),Z3877,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1312,Z4167,Z1312,Z1312⟩,(R u71 Z1991 71),Z2843⟩,⟨⟨(R u7 Z704 7),Z3954,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1431,(R u44 (R Z2249 u36 36) 44),Z3294⟩,⟨⟨Z898,Z4023,Z898,Z898⟩,Z1558,Z2411,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3508,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z907,(R Z4028 u120 120),Z907,Z907⟩,Z1567,(R Z2433 u107 107)⟩,⟨⟨(R u71 Z311 71),Z3719,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z4097,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1758,Z2660⟩,⟨⟨(R u44 Z534 44),Z3882,(R u44 Z534 44),(R u44 Z534 44)⟩,(R Z1321 u122 122),(R u71 Z2000 71),Z2850⟩,⟨⟨(R u71 Z721 71),Z3961,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1452 u61 61),(R Z2297 u61 61),Z3303⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3566,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z945,Z4045,Z945,Z945⟩,(R Z1609 u64 64),(R Z2482 u108 108)⟩,⟨⟨(R u1 Z377 1),Z3762,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1139 71),(R Z4124 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R u100 Z1847 100) u108 108),(R u54 Z2701 54)⟩,⟨⟨Z586,Z3908,Z586,Z586⟩,Z1375,(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨Z771,Z3977,Z771,Z771⟩,Z1494,Z2339,Z3331⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3603,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z978,Z4062,Z978,Z978⟩,Z1633,Z2541⟩,⟨⟨Z450,Z3811,Z450,Z450⟩,⟨Z1181,Z4140,Z1181,Z1181⟩,Z1892,(R u54 Z2761 54)⟩,⟨⟨(R u6 Z642 6),Z3926,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1391,Z2161,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u1 Z808 1),(R Z3995 u107 107),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1519,Z2361,Z3384⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3644,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1029 u5 5),(R Z4080 u107 107),(R Z1029 u5 5),(R Z1029 u5 5)⟩,(R (R Z1687 u105 105) u113 113),(R Z2615 u59 59)⟩,⟨⟨Z484,Z3860,Z484,Z484⟩,⟨(R u57 Z1235 57),Z4156,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1958,Z2812⟩,⟨⟨(R u70 Z679 70),Z3943,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1413,(R u44 Z2224 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z875,Z4011,Z875,Z875⟩,Z1541,Z2390,Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3515,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z4032,Z921,Z921⟩,Z1573,Z2439⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3727,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1110,Z4101,Z1110,Z1110⟩,(R Z1769 u36 36),Z2675⟩,⟨⟨(R u44 Z543 44),Z3886,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1345 u59 59),Z2005,(R Z2856 u120 120)⟩,⟨⟨(R u71 Z730 71),Z3965,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,Z2317,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3572,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,Z4049,Z952,Z952⟩,(R Z1613 u64 64),(R Z2486 u108 108)⟩,⟨⟨(R u65 Z396 65),Z3773,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1148 71),(R (R Z4128 u107 107) u120 120),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R u100 Z1851 100) u108 108),Z2712⟩,⟨⟨Z596,Z3912,Z596,Z596⟩,Z1379,(R u57 Z2078 57),(R u44 Z3072 44)⟩,⟨⟨Z778,Z3981,Z778,Z778⟩,Z1500,Z2343,Z3339⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3613,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,(R Z4067 u107 107),Z998,Z998⟩,Z1637,(R Z2565 u58 58)⟩,⟨⟨Z457,Z3824,Z457,Z457⟩,⟨Z1194,Z4144,Z1194,Z1194⟩,(R u6 Z1909 6),(R u54 Z2766 54)⟩,⟨⟨(R u6 Z650 6),Z3930,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1395,(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u65 Z830 65),Z3999,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,Z2368,Z3390⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3663,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),Z4084,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1716 u36 36),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z495,Z3864,Z495,Z495⟩,⟨(R Z1291 u58 58),Z4160,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1968 7),Z2817⟩,⟨⟨(R u7 Z691 7),Z3947,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1417,(R u44 Z2230 44),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z882,Z4015,Z882,Z882⟩,Z1547,Z2395,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z4037,Z928,Z928⟩,Z1583,(R u44 Z2448 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3735,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1120 7),Z4116,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1778 100),Z2682⟩,⟨⟨Z565,Z3899,Z565,Z565⟩,Z1354,(R Z2033 u36 36),(R u54 Z2863 54)⟩,⟨⟨Z742,Z3969,Z742,Z742⟩,Z1485,Z2330,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3578,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,Z4054,Z964,Z964⟩,Z1620,(R u57 Z2496 57)⟩,⟨⟨Z421,Z3780,Z421,Z421⟩,⟨(R u71 Z1155 71),Z4132,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1863,(R (R Z2749 u113 113) u118 118)⟩,⟨⟨Z607,Z3918,Z607,Z607⟩,Z1383,Z2086,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z787,Z3985,Z787,Z787⟩,Z1508,Z2351,Z3353⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3617,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,Z4071,Z1002,Z1002⟩,(R u1 Z1644 1),(R (R Z2590 u113 113) u118 118)⟩,⟨⟨Z466,Z3830,Z466,Z466⟩,⟨(R u57 Z1220 57),Z4148,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2771 54)⟩,⟨⟨(R u70 Z661 70),Z3934,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1405,(R u44 Z2174 44),(R u54 Z3178 54)⟩,⟨⟨Z854,Z4003,Z854,Z854⟩,Z1531,Z2374,Z3415⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3689,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z4088,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1724,Z2647⟩,⟨⟨Z506,Z3874,Z506,Z506⟩,⟨(R Z1295 u58 58),(R Z4164 u120 120),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1978 7),Z2823⟩,⟨⟨(R u7 Z700 7),Z3951,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1421,(R u44 Z2239 44),(R Z3262 u123 123)⟩,⟨⟨Z892,Z4019,Z892,Z892⟩,Z1553,Z2401,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z4041,Z935,Z935⟩,Z1587,Z2470⟩,⟨⟨Z368,Z3749,Z368,Z368⟩,⟨(R u7 Z1127 7),Z4120,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1831 100),(R u100 Z2689 100)⟩,⟨⟨(R Z578 u108 108),Z3904,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R Z1371 u89 89) u123 123),(R u100 Z2042 100),(R u54 Z2872 54)⟩,⟨⟨Z755,Z3973,Z755,Z755⟩,Z1490,Z2334,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3593,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,Z4058,Z974,Z974⟩,Z1626,(R u57 Z2503 57)⟩,⟨⟨Z437,Z3789,Z437,Z437⟩,⟨Z1170,(R Z4136 u120 120),Z1170,Z1170⟩,Z1881,(R u54 Z2757 54)⟩,⟨⟨Z633,Z3922,Z633,Z633⟩,Z1387,Z2126,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u1 Z798 1),Z3989,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,Z2357,Z3376⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3633,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1013,Z4075,Z1013,Z1013⟩,(R u1 Z1659 1),Z2594⟩,⟨⟨Z477,Z3841,Z477,Z477⟩,⟨(R u57 Z1229 57),Z4152,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1944 70),Z2806⟩,⟨⟨(R u70 Z673 70),Z3938,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1409,Z2181,(R (R Z3210 u118 118) u122 122)⟩,⟨⟨Z868,(R Z4007 u120 120),Z868,Z868⟩,Z1537,Z2382,Z3427⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3708,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4093,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u100 Z1733 100),Z2652⟩,⟨⟨(R Z526 u107 107),Z3878,(R Z526 u107 107),(R Z526 u107 107)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1993 71),Z2844⟩,⟨⟨(R u7 Z706 7),Z3957,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1434,Z2276,Z3296⟩,⟨⟨Z900,Z4024,Z900,Z900⟩,Z1561,Z2412,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3509,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,Z4029,Z913,Z913⟩,Z1569,(R Z2434 u107 107)⟩,⟨⟨(R u71 Z312 71),Z3721,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),(R Z4098 u120 120),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,Z2662⟩,⟨⟨(R u44 Z537 44),Z3883,(R u44 Z537 44),(R u44 Z537 44)⟩,Z1322,(R u71 Z2002 71),(R Z2853 u120 120)⟩,⟨⟨(R u71 Z723 71),Z3962,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1453 u61 61),(R Z2299 u61 61),Z3306⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3568,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,Z4046,Z947,Z947⟩,(R Z1610 u64 64),(R Z2483 u108 108)⟩,⟨⟨(R u1 Z379 1),Z3763,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1142 71),(R Z4125 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1848 100),(R u54 Z2704 54)⟩,⟨⟨Z590,Z3909,Z590,Z590⟩,Z1376,(R u57 Z2072 57),(R u57 Z2928 57)⟩,⟨⟨Z772,Z3978,Z772,Z772⟩,Z1496,Z2340,Z3333⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3608,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z979,Z4063,Z979,Z979⟩,Z1634,(R u54 Z2542 54)⟩,⟨⟨Z451,Z3816,Z451,Z451⟩,⟨Z1184,Z4141,Z1184,Z1184⟩,(R Z1900 u69 69),(R u54 Z2762 54)⟩,⟨⟨(R u6 Z644 6),Z3927,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1392,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u1 Z811 1),(R Z3996 u107 107),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1520,Z2362,Z3385⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3645,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1031,Z4081,Z1031,Z1031⟩,Z1693,(R Z2616 u59 59)⟩,⟨⟨Z487,Z3861,Z487,Z487⟩,⟨Z1269,Z4157,Z1269,Z1269⟩,(R u7 Z1962 7),Z2813⟩,⟨⟨Z682,Z3944,Z682,Z682⟩,Z1414,(R u44 Z2226 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z876,Z4012,Z876,Z876⟩,Z1543,Z2392,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z4033,Z924,Z924⟩,Z1578,(R u44 Z2440 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3729,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1113 7),(R Z4113 u107 107),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1770 u36 36),(R u100 Z2676 100)⟩,⟨⟨Z548,Z3895,Z548,Z548⟩,(R Z1346 u59 59),Z2011,(R Z2857 u120 120)⟩,⟨⟨(R u71 Z732 71),Z3966,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1482,(R u125 Z2318 125),(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3574,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z953,Z4050,Z953,Z953⟩,Z1616,(R Z2487 u108 108)⟩,⟨⟨(R u65 Z399 65),Z3775,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1150 71),(R Z4129 u107 107),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,Z2713⟩,⟨⟨Z599,Z3913,Z599,Z599⟩,Z1380,(R u57 Z2080 57),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z781,Z3982,Z781,Z781⟩,Z1502,Z2345,Z3341⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3614,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,Z4068,Z999,Z999⟩,Z1638,Z2583⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,⟨Z1200,Z4145,Z1200,Z1200⟩,(R u54 (R u6 Z1915 6) 54),(R u54 Z2767 54)⟩,⟨⟨(R u6 Z651 6),(R Z3931 u120 120),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1402,(R (R Z2169 u108 108) u122 122),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4000,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1526,Z2369,Z3408⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3670,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1054 u69 69),Z4085,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1720 100),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z496,Z3866,Z496,Z496⟩,⟨(R Z1292 u58 58),Z4161,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1974 7),Z2819⟩,⟨⟨(R u7 Z694 7),Z3948,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1418,(R u44 Z2233 44),(R u125 Z3240 125)⟩,⟨⟨Z884,Z4016,Z884,Z884⟩,Z1549,Z2396,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,(R Z4038 u107 107),Z929,Z929⟩,Z1584,(R Z2459 u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3739,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1122 7),Z4117,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1798 u107 107),(R u100 Z2683 100)⟩,⟨⟨(R Z575 u108 108),Z3901,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1356,(R Z2034 u36 36),Z2865⟩,⟨⟨Z745,Z3970,Z745,Z745⟩,Z1486,Z2331,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3579,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z966,Z4055,Z966,Z966⟩,Z1621,(R u57 Z2497 57)⟩,⟨⟨Z424,Z3784,Z424,Z424⟩,⟨(R u71 Z1156 71),Z4133,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1866,(R u54 Z2754 54)⟩,⟨⟨Z613,(R Z3919 u107 107),Z613,Z613⟩,Z1384,Z2117,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z789,Z3986,Z789,Z789⟩,Z1509,Z2354,Z3372⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3619,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,Z4072,Z1003,Z1003⟩,(R u1 Z1647 1),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z469,Z3833,Z469,Z469⟩,⟨(R u57 Z1223 57),(R Z4149 u120 120),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u54 (R u6 Z1925 6) 54),(R u54 Z2776 54)⟩,⟨⟨(R u70 Z664 70),Z3935,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1406,(R u44 Z2175 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z856,Z4004,Z856,Z856⟩,Z1532,Z2377,Z3417⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3690,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4089,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1727,Z2648⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,⟨Z1306,Z4165,Z1306,Z1306⟩,Z1979,Z2824⟩,⟨⟨(R u7 Z701 7),Z3952,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1422,(R u44 Z2242 44),Z3291⟩,⟨⟨Z894,Z4021,Z894,Z894⟩,Z1555,Z2404,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z4042,Z937,Z937⟩,Z1592,Z2471⟩,⟨⟨(R u1 Z370 1),Z3752,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1129 7),Z4121,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1837 100),(R u100 Z2693 100)⟩,⟨⟨(R Z579 u108 108),Z3905,(R Z579 u108 108),(R Z579 u108 108)⟩,(R (R Z1372 u89 89) u123 123),(R u100 Z2048 100),(R u54 Z2875 54)⟩,⟨⟨Z758,Z3974,Z758,Z758⟩,Z1491,Z2335,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3595,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z975,(R Z4059 u120 120),Z975,Z975⟩,Z1627,(R u57 Z2505 57)⟩,⟨⟨Z440,Z3791,Z440,Z440⟩,⟨Z1172,Z4137,Z1172,Z1172⟩,Z1883,(R u54 Z2758 54)⟩,⟨⟨(R u6 Z635 6),Z3923,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1388,(R u44 Z2130 44),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R u1 Z802 1),Z3990,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,Z2358,Z3378⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3635,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1019,Z4076,Z1019,Z1019⟩,(R u65 Z1670 65),Z2595⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,⟨(R u57 Z1231 57),Z4153,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1946 70),Z2807⟩,⟨⟨(R u70 Z674 70),Z3939,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1410,Z2183,Z3211⟩,⟨⟨Z870,(R Z4008 u120 120),Z870,Z870⟩,Z1538,Z2383,Z3437⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3710,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4094,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1736,Z2654⟩,⟨⟨Z527,Z3879,Z527,Z527⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1994 71),Z2845⟩,⟨⟨Z709,Z3958,Z709,Z709⟩,Z1440,Z2280,Z3297⟩,⟨⟨Z902,Z4025,Z902,Z902⟩,Z1564,Z2416,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
