import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2457712 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260685) (lf 155653) (lf 155653)) (node (lf 87650737709102135901454371) (lf 15704580202) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 532543) (lf 52232909905947)) (node (node (lf 253969) (lf 3375413) (lf 253969) (lf 253969)) (node (lf 10994736874783114616866) (lf 109963242962996) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412161093) (lf 123710025195679)) (node (node (lf 6641530511650192507012) (lf 3539287) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187619) (lf 136354475212896) (lf 3557187619) (lf 3557187619)) (lf 120410416455883) (lf 130857387475110)) (node (node (lf 10805813403) (lf 1105925) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 102157552558725185994768402) (lf 140753461969072))) (node (node (node (lf 1597587) (lf 3162391) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608580) (lf 13422960712) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 35738356260913) (lf 68725718605901)) (node (node (lf 1695903) (lf 3522875) (lf 1695903) (lf 1695903)) (node (lf 368683) (lf 125356808634426) (lf 368683) (lf 368683)) (lf 8412634141899923931268) (lf 1585320401323032608)) (node (node (lf 118208171532435) (lf 3309923) (lf 118208171532435) (lf 118208171532435)) (lf 103916265447573) (lf 6241755205) (lf 15369576617)) (node (node (lf 2080595991) (lf 13422362629) (lf 2080595991) (lf 2080595991)) (lf 11584834533905444192282) (lf 990910679573102740) (lf 2072763))) (node (node (node (lf 581639) (lf 3211553) (lf 581639) (lf 581639)) (node (lf 6912548903) (lf 16644186232) (lf 6912548903) (lf 6912548903)) (lf 141300197744801) (lf 121510733455565)) (node (node (lf 5570207763) (lf 3211591) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 117661166649416) (lf 3288719399) (lf 3288719399)) (lf 118211393167559) (lf 9445746397716005191840)) (node (node (lf 101715631349909) (lf 3309933) (lf 101715631349909) (lf 101715631349909)) (lf 1396149973103820822) (lf 7449731143) (lf 130857655943338)) (node (node (lf 14966841503) (lf 16643981317) (lf 14966841503) (lf 14966841503)) (lf 68723839311917) (lf 122060287959190) (lf 7382745150))) (node (node (node (lf 630801) (lf 3375401) (lf 630801) (lf 630801)) (node (lf 26940786647049) (lf 138548666662936) (lf 26940786647049) (lf 26940786647049)) (lf 6644342851) (lf 6510338139)) (node (node (lf 29139004497941) (lf 3342673) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 119861129461846) (lf 16040583343) (lf 16040583343)) (lf 110514274869385) (lf 6778806309)) (node (node (lf 120407060603027) (lf 3408249) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542169) (lf 12396644407632502292496) (lf 7449927759)) (node (node (lf 106113677893785) (lf 12886007872) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472885) (lf 123709622493337) (lf 3227907)))) (node (node (node (node (lf 548871) (lf 3211535) (lf 548871) (lf 548871)) (node (lf 93469629776035) (lf 16912539772) (lf 93469629776035) (lf 93469629776035)) (lf 4228341791) (lf 12765561280206010400794)) (node (node (lf 385031) (lf 3506485) (lf 385031) (lf 385031)) (node (lf 102815948431523) (lf 123157382692916) (lf 102815948431523) (lf 102815948431523)) (lf 97926090784102505085681668) (lf 122610245099679)) (node (node (lf 17044108140563) (lf 3490139) (lf 17044108140563) (lf 17044108140563)) (node (lf 417811) (lf 136354743648356) (lf 417811) (lf 417811)) (lf 129207314784459) (lf 15504023721)) (node (node (lf 10805813397) (lf 1089553) (lf 10805813397) (lf 10805813397)) (lf 1116998273120764072) (lf 46734814781461) (lf 203416228479026))) (node (node (node (lf 73733) (lf 3375385) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 14362484822) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779568176) (lf 53332555767837)) (node (node (lf 139273) (lf 3350935) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 138550948364346) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 123710025212065)) (node (node (lf 18143619768341) (lf 3457381) (lf 18143619768341) (lf 18143619768341)) (lf 103366442524820) (lf 13758980293) (lf 16711753897)) (node (node (lf 6375596055) (lf 14362001413) (lf 6375596055) (lf 6375596055)) (lf 35738222026805) (lf 990910679573102740) (lf 138554170359994))) (node (node (node (lf 1630343) (lf 3359011) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 98966247473176) (lf 96218610196643) (lf 96218610196643)) (lf 106115288670369) (lf 139103322218709)) (node (node (lf 3422773267) (lf 3408201) (lf 3422773267) (lf 3422773267)) (node (lf 4228243499) (lf 126457259802696) (lf 4228243499) (lf 4228243499)) (lf 7896134315035445444742) (lf 6913040483)) (node (node (lf 7969822190145161576596) (lf 3285391) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 14966989007) (lf 8389484621)) (node (node (lf 53328528793625) (lf 1187847) (lf 53328528793625) (lf 53328528793625)) (lf 95507501207548606221221916) (lf 123709622509781) (lf 17249050849))) (node (node (node (lf 630813) (lf 3506473) (lf 630813) (lf 630813)) (node (lf 10920724715757726105608) (lf 109962437656616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6644392003) (lf 6510338127)) (node (node (lf 83417800140907063963435012) (lf 3342675) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416605737) (lf 128657222615126) (lf 35737416605737) (lf 35737416605737)) (lf 13490495625) (lf 15369543845)) (node (node (lf 981871590655615122) (lf 3506553) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 15101206733) (lf 16040943823)) (node (node (lf 7084274890716363292816) (lf 14228185172) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100905971869) (lf 136904298930377) (lf 3416479)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326223) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 11275477032) (lf 55528894275619) (lf 55528894275619)) (lf 516143) (lf 1810525)) (node (node (lf 9961593105864873607174) (lf 3424567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 136351522422836) (lf 129205167055019) (lf 129205167055019)) (lf 117111747289283) (lf 53332690051153)) (node (node (lf 47830836387863) (lf 3244383) (lf 47830836387863) (lf 47830836387863)) (node (lf 33538661834773) (lf 138553901154406) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173398212802) (lf 16711999689)) (node (node (lf 14832345237) (lf 11274616837) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 1531270608053633044) (lf 25233924152))) (node (node (node (lf 1122437) (lf 3490073) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 15033573472) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691421881) (lf 68725718556701)) (node (node (lf 1187977) (lf 3522881) (lf 1187977) (lf 1187977)) (node (lf 11611234469) (lf 119859653066816) (lf 11611234469) (lf 11611234469)) (lf 56630151028807) (lf 123709890961617)) (node (node (lf 10330428900450345598996) (lf 3408231) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 4228325415) (lf 14832738501) (lf 7449960523)) (node (node (lf 10805829783) (lf 15033171973) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 47834326425623) (lf 17249050845))) (node (node (node (lf 79791760533807327459983364) (lf 3522851) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035923583082487942) (lf 116558433779736) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9445602264933595545760) (lf 139103053717709)) (node (node (lf 10403094675) (lf 3539273) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 117661971955796) (lf 7449600047) (lf 7449600047)) (lf 40136939708425) (lf 7181492323)) (node (node (lf 1269787) (lf 3359091) (lf 1269787) (lf 1269787)) (lf 8120639541) (lf 14966972615) (lf 1639368545190641708)) (node (node (lf 53330676293661) (lf 10201653272) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187757) (lf 123709622509769) (lf 17249018049))) (node (node (node (lf 1417361) (lf 3244331) (lf 1417361) (lf 1417361)) (node (lf 11879653541) (lf 123156577386536) (lf 11879653541) (lf 11879653541)) (lf 13624729795) (lf 52232909938719)) (node (node (lf 86321931657363) (lf 3473749) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460911) (lf 125358956118106) (lf 12953460911) (lf 12953460911)) (lf 1663051) (lf 61029808136231)) (node (node (lf 4093878299) (lf 3375485) (lf 4093878299) (lf 4093878299)) (lf 66524279021593) (lf 6107603027) (lf 131407411994831)) (node (node (lf 2885984291) (lf 14630838362) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401632412) (lf 9150593986187843240136) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 12483436602) (lf 55528894341157) (lf 55528894341157)) (lf 105565935583406) (lf 53332555816989)) (node (node (lf 1302663) (lf 3359035) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 116560715481146) (lf 1417261) (lf 1417261)) (lf 125907840344261) (lf 1585320401457348688)) (node (node (lf 5838725143) (lf 3408225) (lf 5838725143) (lf 5838725143)) (lf 11363464596172608782356) (lf 630859) (lf 1876169)) (node (node (lf 2214846491) (lf 12482723845) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 121510599237781) (lf 16711884985))) (node (node (node (lf 1105927) (lf 3244315) (lf 1105927) (lf 1105927)) (node (lf 2751782947) (lf 15436226662) (lf 2751782947) (lf 2751782947)) (lf 106115691389089) (lf 123709890978005)) (node (node (lf 1204243) (lf 3195205) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 128655746220096) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 141302345474209)) (node (node (lf 88520954929301) (lf 3539303) (lf 88520954929301) (lf 88520954929301)) (lf 4228276247) (lf 6376005711) (lf 61030076801099)) (node (node (lf 12819095707) (lf 15435874309) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 1540278906820018198) (lf 901214))) (node (node (node (lf 7379382255801213173892) (lf 3309861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833174565) (lf 125354526933016) (lf 31338833174565) (lf 31338833174565)) (lf 1597507) (lf 9298154428528259072156)) (node (node (lf 29138736029715) (lf 3359055) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 126458065109076) (lf 12819226795) (lf 12819226795)) (lf 1477220814650114056) (lf 7181459491)) (node (node (lf 10404224882845128286226) (lf 3506547) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825541145) (lf 1712209) (lf 61030076833871)) (node (node (lf 87046201075363972919820304) (lf 12080701492) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 103916399665309) (lf 119311441666201) (lf 3162371))) (node (node (node (lf 1417373) (lf 3211569) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 136350717116456) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 6376054815)) (node (node (lf 99516339658901) (lf 3408215) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460905) (lf 138553095848026) (lf 12953460905) (lf 12953460905)) (lf 58829979607107) (lf 1612349146650951718)) (node (node (lf 6241394717) (lf 3506557) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 5839151171) (lf 1958065)) (node (node (lf 3422871587) (lf 15301927012) (lf 3422871587) (lf 3422871587)) (lf 35738356244511) (lf 1794139) (lf 3227913))))) (node (node (node (node (node (lf 286725) (lf 3293453) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 16643981319) (lf 11208532131) (lf 11208532131)) (lf 4362592303) (lf 12765570287955625001034)) (node (node (lf 385041) (lf 3391797) (lf 385041) (lf 385041)) (node (lf 10994736881380318609451) (lf 116560312827956) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55530505183301) (lf 123710025162959)) (node (node (lf 7822122132367603810436) (lf 3359067) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187603) (lf 138553498501216) (lf 3557187603) (lf 3557187603)) (lf 129206509478091) (lf 1892581)) (node (node (lf 10537361557) (lf 1089543) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 1744981) (lf 811091))) (node (node (node (lf 1597603) (lf 3211543) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 14227767313) (lf 99517145063587) (lf 99517145063587)) (lf 35738356260897) (lf 68725718605853)) (node (node (lf 1695919) (lf 3178813) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 126456320278586) (lf 3288703013) (lf 3288703013)) (lf 8412670170696942895236) (lf 123710025212121)) (node (node (lf 711652314142883974) (lf 3375461) (lf 711652314142883974) (lf 711652314142883974)) (lf 101716973625493) (lf 630853) (lf 2040009)) (node (node (lf 4228112411) (lf 13422862408) (lf 4228112411) (lf 4228112411)) (lf 12819341499) (lf 120960776315028) (lf 1925339))) (node (node (node (lf 1122439) (lf 3244321) (lf 1122439) (lf 1122439)) (node (lf 6912532515) (lf 16912449553) (lf 6912532515) (lf 6912532515)) (lf 106115557171361) (lf 139103053766869)) (node (node (lf 1812127763) (lf 3227975) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 119860189937736) (lf 4228259887) (lf 4228259887)) (lf 127008023060679) (lf 9445746397716005126304)) (node (node (lf 119309428007061) (lf 3342701) (lf 119309428007061) (lf 119309428007061)) (lf 1396146674166186006) (lf 7449862223) (lf 8389484645)) (node (node (lf 8191210140627843104918) (lf 16644087928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311901) (lf 118761685827734) (lf 17249050873))) (node (node (node (lf 237573) (lf 3408169) (lf 237573) (lf 237573)) (node (lf 31338833158153) (lf 98967321215016) (lf 31338833158153) (lf 31338833158153)) (lf 5033746499) (lf 53332690001999)) (node (node (lf 46731190542357) (lf 3162451) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715651750) (lf 123159664394326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13490512009) (lf 55531981545509)) (node (node (lf 102815008776339) (lf 3424633) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023605) (lf 15101206735) (lf 7449927727)) (node (node (lf 123705863938201) (lf 13422362631) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472877) (lf 136903762026697) (lf 3260675)))) (node (node (node (node (lf 286739) (lf 3244303) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 10200743953) (lf 1351717) (lf 1351717)) (lf 516155) (lf 12765570287405265141786)) (node (node (lf 647175) (lf 3522869) (lf 647175) (lf 647175)) (node (lf 129204227498147) (lf 125356405981236) (lf 129204227498147) (lf 129204227498147)) (lf 97926681079912863791333380) (lf 1008928926708908190)) (node (node (lf 1677910035) (lf 3277149) (lf 1677910035) (lf 1677910035)) (node (lf 3959840803) (lf 138553766936676) (lf 3959840803) (lf 3959840803)) (lf 981897982156300482) (lf 2040039)) (node (node (lf 12684894365) (lf 1187973) (lf 12684894365) (lf 12684894365)) (lf 1116998273120764056) (lf 51132995510293) (lf 2039929))) (node (node (node (lf 172037) (lf 3408153) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 14630469649) (lf 125906229469349) (lf 125906229469349)) (lf 11806208975238779568160) (lf 68725987057741)) (node (node (lf 270353) (lf 3375425) (lf 270353) (lf 270353)) (node (lf 368677) (lf 109964048269376) (lf 368677) (lf 368677)) (lf 47833655337027) (lf 123710025179297)) (node (node (lf 13745439023113) (lf 3506533) (lf 13745439023113) (lf 13745439023113)) (lf 101167217803412) (lf 14832738507) (lf 1117019166727536808)) (node (node (lf 6375858207) (lf 14362386518) (lf 6375858207) (lf 6375858207)) (lf 35738222026797) (lf 1761367) (lf 2072701))) (node (node (node (lf 1122313) (lf 3391779) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 102264782405656) (lf 127005338427555) (lf 127005338427555)) (lf 141300197630113) (lf 123709890928797)) (node (node (lf 5570256915) (lf 3424585) (lf 5570256915) (lf 5570256915)) (node (lf 7449468971) (lf 128656283091016) (lf 7449468971) (lf 7449468971)) (lf 8486430125394151096454) (lf 7181475939)) (node (node (lf 7969822186296669536392) (lf 3309935) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4362543157) (lf 16040730831) (lf 8389484589)) (node (node (lf 53330676293663) (lf 1105937) (lf 53330676293663) (lf 53330676293663)) (lf 95509714830349899919622172) (lf 119311441764553) (lf 17249050817))) (node (node (node (lf 630829) (lf 3522857) (lf 630829) (lf 630829)) (node (lf 10920724719606218145800) (lf 116559507521576) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 97322144410151951708749891) (lf 6510338079)) (node (node (lf 83418980732527781374738436) (lf 3375445) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215841098488869093392) (lf 136353804124246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14564335817) (lf 15369535652)) (node (node (lf 1286173) (lf 3539321) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 15101206729) (lf 16040943791)) (node (node (lf 8264866511433774596240) (lf 14362001415) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7084401006900703232156) (lf 123709622395033) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 3391763) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 12080021521) (lf 29140078370853) (lf 29140078370853)) (lf 516127) (lf 53332555817045)) (node (node (lf 1302673) (lf 3473719) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 138550545711156) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840311491) (lf 53332690051105)) (node (node (lf 5838675991) (lf 3277151) (lf 5838675991) (lf 5838675991)) (node (lf 29140480991253) (lf 136355146301546) (lf 29140480991253) (lf 29140480991253)) (lf 1679437) (lf 16711999657)) (node (node (lf 14832607389) (lf 11275378728) (lf 14832607389) (lf 14832607389)) (lf 34638710399019) (lf 12544200348022960848916) (lf 25233924152))) (node (node (node (lf 1220741) (lf 3522841) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 15301640209) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691421857) (lf 105180088500219139439820828)) (node (node (lf 1319057) (lf 3547567) (lf 1319057) (lf 1319057)) (node (lf 12684992683) (lf 123158187999296) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 141302345474265)) (node (node (lf 10330428896601853558792) (lf 3424615) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4228325399) (lf 990906280989769924) (lf 7449960491)) (node (node (lf 12819112095) (lf 15033475168) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 52232641372183) (lf 16980353213))) (node (node (node (lf 79791760605864921497911300) (lf 3178789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 117657945423896) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9445602264933595480224) (lf 139103053717661)) (node (node (lf 10403111059) (lf 3162443) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 119860995244116) (lf 11879702699) (lf 11879702699)) (lf 1477224663142154308) (lf 6913024067)) (node (node (lf 50031738724379) (lf 3391859) (lf 50031738724379) (lf 50031738724379)) (lf 4362543145) (lf 16040714439) (lf 1639378441197944876)) (node (node (lf 53330676293657) (lf 11274616839) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187741) (lf 136904298930391) (lf 141303956119745))) (node (node (node (lf 1679505) (lf 3260715) (lf 1679505) (lf 1679505)) (node (lf 12416524453) (lf 125355600674856) (lf 12416524453) (lf 12416524453)) (lf 111063963566275) (lf 6376087631)) (node (node (lf 99516071190675) (lf 3490133) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766697) (lf 126458467762266) (lf 106114751766697) (lf 106114751766697)) (lf 50032947060803) (lf 1612349146651181126)) (node (node (lf 6241361947) (lf 3391869) (lf 6241361947) (lf 6241361947)) (lf 106115288703145) (lf 5704933443) (lf 1076488969238724782)) (node (node (lf 3422855203) (lf 15033171975) (lf 3422855203) (lf 3422855203)) (lf 9298010295745849426076) (lf 9150562459341049888920) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 12885426193) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105565935583390) (lf 51133398294605)) (node (node (lf 1433735) (lf 3391803) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 117660227125306) (lf 3288703019) (lf 3288703019)) (lf 125908377215173) (lf 1585320401457348640)) (node (node (lf 84023517438318590189256710) (lf 3440993) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363446580124630417428) (lf 5436448837) (lf 1876137)) (node (node (lf 2214846487) (lf 12483338298) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 119311307415701) (lf 140754200232120))) (node (node (node (lf 73735) (lf 3277083) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 15704342545) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744825) (lf 123709890977997)) (node (node (lf 1543675923) (lf 3227973) (lf 1543675923) (lf 1543675923)) (node (lf 846773498580123812) (lf 136352327729216) (lf 846773498580123812) (lf 846773498580123812)) (lf 98530627489893313900199942) (lf 123709622460577)) (node (node (lf 84122774184073) (lf 3391851) (lf 84122774184073) (lf 84122774184073)) (lf 3422871575) (lf 7449747535) (lf 61030076801067)) (node (node (lf 14966579355) (lf 15436128358) (lf 14966579355) (lf 14966579355)) (lf 35738221977645) (lf 1540282755446259734) (lf 901182))) (node (node (node (lf 7379454313395251101828) (lf 3162407) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 126454038577176) (lf 22542605918217) (lf 22542605918217)) (lf 4765294659) (lf 9298167940976408625308)) (node (node (lf 46730922074131) (lf 3178833) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452267) (lf 128657088397396) (lf 16040452267) (lf 16040452267)) (lf 1477224663142154248) (lf 106993846205060452603936802)) (node (node (lf 10404368998033204142098) (lf 3539315) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639529) (lf 53331750412361) (lf 61030076833839)) (node (node (lf 106113677910169) (lf 12482723847) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021045) (lf 136903762043033) (lf 3187075))) (node (node (node (lf 1679517) (lf 3244337) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 138549740404776) (lf 58827831894059) (lf 58827831894059)) (lf 55530236715075) (lf 105784551419033653416149022)) (node (node (lf 117108525703317) (lf 3424599) (lf 117108525703317) (lf 117108525703317)) (node (lf 7084346957107568115856) (lf 125359358771296) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12175256455500821782594) (lf 13208364209366475784230)) (node (node (lf 4093878293) (lf 3539325) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 5839151123) (lf 2105553)) (node (node (lf 6644097059) (lf 15435874311) (lf 6644097059) (lf 6644097059)) (lf 4362592315) (lf 52233044189267) (lf 3178765))))) (node (node (node (node (node (lf 155655) (lf 3326221) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 16644104312) (lf 11476967587) (lf 11476967587)) (lf 4362592287) (lf 12765570287955625000986)) (node (node (lf 647185) (lf 3424565) (lf 647185) (lf 647185)) (node (lf 96218878664867) (lf 117659824472116) (lf 96218878664867) (lf 96218878664867)) (lf 55531042054213) (lf 123710025162911)) (node (node (lf 7822230220957683957892) (lf 3391835) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 483379) (lf 126459138850916) (lf 483379) (lf 483379)) (lf 120410282221763) (lf 16711999717)) (node (node (lf 12684861595) (lf 139269) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 51132995625029) (lf 811059))) (node (node (node (lf 873787397950718084) (lf 3227927) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 14228267092) (lf 99517413499043) (lf 99517413499043)) (lf 35738356162593) (lf 53332555767885)) (node (node (lf 927837191354318982) (lf 3195197) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 128655343566906) (lf 4094042157) (lf 4094042157)) (lf 8412670172895966150788) (lf 123710025212113)) (node (node (lf 963857191810515078) (lf 3391845) (lf 963857191810515078) (lf 963857191810515078)) (lf 103915996881045) (lf 761933) (lf 2039977)) (node (node (lf 6375596059) (lf 14227767301) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 118761551593620) (lf 1925307))) (node (node (node (lf 1237127) (lf 3277089) (lf 1237127) (lf 1237127)) (node (lf 6912598055) (lf 16912621692) (lf 6912598055) (lf 6912598055)) (lf 106115557105825) (lf 121510733455517)) (node (node (lf 3422740499) (lf 3342663) (lf 3422740499) (lf 3422740499)) (node (lf 7449485359) (lf 123158724870216) (lf 7449485359) (lf 7449485359)) (lf 127008023044291) (lf 9445746397715736690848)) (node (node (lf 6789122479188201341064) (lf 3162479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396149973103722518) (lf 100949364644900102929465414) (lf 7181475917)) (node (node (lf 1318945) (lf 16912449541) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 999917878962077846) (lf 141304224751841))) (node (node (node (lf 368645) (lf 3424553) (lf 368645) (lf 368645)) (node (lf 89462576903014139050622984) (lf 102265856147496) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5570617411) (lf 6510338135)) (node (node (lf 46732801155093) (lf 3227987) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 125358687682646) (lf 1450033) (lf 1450033)) (lf 14027399365) (lf 6778560549)) (node (node (lf 120407194820755) (lf 3449251) (lf 120407194820755) (lf 120407194820755)) (lf 31339638497305) (lf 123709085556937) (lf 13503516619794991923246)) (node (node (lf 123708011454621) (lf 13422878792) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472861) (lf 119311307448473) (lf 3326211)))) (node (node (node (node (lf 548883) (lf 3260687) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 10201735192) (lf 29139809902627) (lf 29139809902627)) (lf 4228341807) (lf 14967087323)) (node (node (lf 385055) (lf 3359031) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 126455917625396) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853827) (lf 1004422578034032798)) (node (node (lf 47830433718291) (lf 3342685) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840787) (lf 128658296356966) (lf 3959840787) (lf 3959840787)) (lf 1053955576194228418) (lf 1892553)) (node (node (lf 14832378013) (lf 10200743941) (lf 14832378013) (lf 14832378013)) (lf 1116994424494424216) (lf 1531274456545771588) (lf 3080313))) (node (node (node (lf 303109) (lf 3424537) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 14630920282) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238511067168) (lf 68725987057693)) (node (node (lf 401425) (lf 3408193) (lf 401425) (lf 401425)) (node (lf 499757) (lf 116561118134336) (lf 499757) (lf 499757)) (lf 56629748359235) (lf 123710025113761)) (node (node (lf 18143619768329) (lf 3539301) (lf 18143619768329) (lf 18143619768329)) (lf 103366241058964) (lf 14027432133) (lf 1925227)) (node (node (lf 86441664369572614550798358) (lf 14630469637) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738222026781) (lf 52232641470535) (lf 8389369917))) (node (node (node (lf 40134926082057) (lf 3424547) (lf 40134926082057) (lf 40134926082057)) (node (lf 783718705347707014) (lf 105563317338136) (lf 783718705347707014) (lf 783718705347707014)) (lf 7121298999747529801888) (lf 139103322218701)) (node (node (lf 82814444134824463330082835) (lf 3457353) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243495) (lf 136352864600136) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 6778806339)) (node (node (lf 7969822190145161576584) (lf 3342703) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825639465) (lf 13893198023) (lf 8389435469)) (node (node (lf 35736342732825) (lf 1187975) (lf 35736342732825) (lf 35736342732825)) (lf 95509714816837451367415836) (lf 136903762043093) (lf 141304224555201))) (node (node (node (lf 9887797121271134814212) (lf 3162411) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724719606218129416) (lf 117659019165736) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13356277955) (lf 52232909938767)) (node (node (lf 83418980840616371454885892) (lf 3391829) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11215908654132681342992) (lf 138552827412566) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14027399305) (lf 1892455)) (node (node (lf 2214830107) (lf 3187075) (lf 2214830107) (lf 2214830107)) (lf 66524816023593) (lf 8265082710607389065360) (lf 16040911055)) (node (node (lf 8265006124671624773776) (lf 14362402902) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808194401697964) (lf 136904298930329) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3490067) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 12080783412) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405487) (lf 53332555817037)) (node (node (lf 1433745) (lf 3506487) (lf 1433745) (lf 1433745)) (node (lf 1053944578930204834) (lf 105565599039546) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377182403) (lf 53332689952801)) (node (node (lf 2080563219) (lf 3318163) (lf 2080563219) (lf 2080563219)) (node (lf 33538661720085) (lf 138554169589866) (lf 33538661720085) (lf 33538661720085)) (lf 5436448843) (lf 15503794345)) (node (node (lf 8117414157133615939732) (lf 12080021509) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399003) (lf 1531274456545656852) (lf 25233924152))) (node (node (node (lf 1351813) (lf 3162395) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 15302008932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744829) (lf 105181121531399715726917660)) (node (node (lf 1450129) (lf 3359043) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 125357211287616) (lf 11879686309) (lf 11879686309)) (lf 56630151012419) (lf 123709890961569)) (node (node (lf 10330428900450345598984) (lf 3457383) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3825524759) (lf 1695823) (lf 7181459531)) (node (node (lf 14966595743) (lf 15301640197) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 1540282755446358086) (lf 140754468700348))) (node (node (node (lf 110512261243017) (lf 3195173) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 119856968712216) (lf 1384489) (lf 1384489)) (lf 9445602264933327044768) (lf 8265136760400524181660)) (node (node (lf 84672462880915) (lf 3195211) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819243183) (lf 123159530176596) (lf 12819243183) (lf 12819243183)) (lf 12101424440460528091144) (lf 6913024035)) (node (node (lf 50031738740763) (lf 3424627) (lf 50031738740763) (lf 50031738740763)) (lf 4362543129) (lf 16040845519) (lf 1957999)) (node (node (lf 87045020344130017658339344) (lf 11275395112) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472891) (lf 123709622509721) (lf 17248821441))) (node (node (node (lf 1286277) (lf 3309867) (lf 1286277) (lf 1286277)) (node (lf 12416589993) (lf 126455112319016) (lf 12416589993) (lf 12416589993)) (lf 1613893) (lf 6376087583)) (node (node (lf 117108257235091) (lf 3539285) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686313) (lf 128657491050586) (lf 11879686313) (lf 11879686313)) (lf 58829979623499) (lf 1612349146651181094)) (node (node (lf 2214830101) (lf 3416479) (lf 2214830101) (lf 2214830101)) (lf 106115288703129) (lf 5704933395) (lf 2105583)) (node (node (lf 6644080675) (lf 15033491552) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 9150593986187843141784) (lf 3178761)))) (node (node (node (node (lf 1597575) (lf 3227925) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 12886089792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015844126878) (lf 68725718605909)) (node (node (lf 1695879) (lf 3440955) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 119859250413626) (lf 3020251173) (lf 3020251173)) (lf 125908377247941) (lf 12986944728738600452128)) (node (node (lf 118207768879251) (lf 3490145) (lf 118207768879251) (lf 118207768879251)) (lf 11363464594523139899412) (lf 6241787981) (lf 16711983305)) (node (node (lf 4228128799) (lf 12885426181) (lf 4228128799) (lf 4228128799)) (lf 11584834534455803985946) (lf 121510330671253) (lf 2072811))) (node (node (node (lf 188423) (lf 3522847) (lf 188423) (lf 188423)) (node (lf 3154452519) (lf 15704662122) (lf 3154452519) (lf 3154452519)) (lf 106115691323553) (lf 139103322218715)) (node (node (lf 1812111379) (lf 3342661) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 138551351017536) (lf 1433647) (lf 1433647)) (lf 98531217821735768159698950) (lf 9445746397716005191888)) (node (node (lf 101715094462613) (lf 3178861) (lf 101715094462613) (lf 101715094462613)) (lf 4228177943) (lf 7449731147) (lf 58830516477995)) (node (node (lf 12819095703) (lf 15704342533) (lf 12819095703) (lf 12819095703)) (lf 35738221977629) (lf 12617996332616565440534) (lf 770110))) (node (node (node (lf 237585) (lf 3211559) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 128653061865496) (lf 26940786663433) (lf 26940786663433)) (lf 5033730115) (lf 1826911)) (node (node (lf 46731190509587) (lf 3211601) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226791) (lf 136353669906516) (lf 12819226791) (lf 12819226791)) (lf 1477224663142137864) (lf 1876069)) (node (node (lf 10404369013426366930962) (lf 3252619) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8120639513) (lf 53331750395977) (lf 7449960527)) (node (node (lf 123705863954585) (lf 12483354682) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138605) (lf 123709622493385) (lf 3195139))) (node (node (node (lf 1679533) (lf 3260721) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 102266661453876) (lf 58827831861283) (lf 58827831861283)) (lf 46734412128323) (lf 123710025195735)) (node (node (lf 117110136316053) (lf 3473751) (lf 117110136316053) (lf 117110136316053)) (node (lf 434227) (lf 126458870415456) (lf 434227) (lf 434227)) (lf 12175328513094859710530) (lf 16040911015)) (node (node (lf 6241361941) (lf 3383707) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 6107586627) (lf 2105521)) (node (node (lf 3422904355) (lf 15436144742) (lf 3422904355) (lf 3422904355)) (lf 4362592303) (lf 52233044189211) (lf 3195149))))) (node (node (node (node (node (lf 286727) (lf 3162383) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 16912449543) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 12765570287955624935450)) (node (node (lf 253959) (lf 3473717) (lf 253959) (lf 253959)) (node (lf 102816082665643) (lf 119858847760436) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 122610245099727)) (node (node (lf 1237015) (lf 3440987) (lf 1237015) (lf 1237015)) (node (lf 417827) (lf 128658162139236) (lf 417827) (lf 417827)) (lf 129206375243971) (lf 15504023753)) (node (node (lf 14832345243) (lf 1187845) (lf 14832345243) (lf 14832345243)) (lf 864792845361676440) (lf 51132995624981) (lf 679987))) (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 14362001425) (lf 125906229436579) (lf 125906229436579)) (lf 35738221944865) (lf 68725987057749)) (node (node (lf 1187857) (lf 3277117) (lf 1187857) (lf 1187857)) (node (lf 401453) (lf 136351925076026) (lf 401453) (lf 401453)) (lf 8412670172896167501956) (lf 141302345490653)) (node (node (lf 1253401) (lf 3424613) (lf 1253401) (lf 1253401)) (lf 103366442524836) (lf 14027432139) (lf 1646761)) (node (node (lf 4228112407) (lf 14228168788) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 120960574849172) (lf 1794235))) (node (node (node (lf 1368199) (lf 3326241) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 92369177608216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197728417) (lf 123709890928845)) (node (node (lf 5570224147) (lf 3375433) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 125357748158536) (lf 3154468903) (lf 3154468903)) (lf 127008023109831) (lf 9445746396616225063072)) (node (node (lf 7969714099905612644488) (lf 3211631) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396149972701069334) (lf 14027448523) (lf 7181475885)) (node (node (lf 35736342749209) (lf 16912523388) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810909) (lf 122060220711062) (lf 141304224751809))) (node (node (node (lf 368669) (lf 3457321) (lf 368669) (lf 368669)) (node (lf 10920724719606218145828) (lf 105564391079976) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5570650179) (lf 53332690001951)) (node (node (lf 46732801187861) (lf 3277139) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622121) (lf 126458199326806) (lf 35737416622121) (lf 35737416622121)) (lf 14564270277) (lf 1603336999258325028)) (node (node (lf 837756402579759250) (lf 3473785) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119913) (lf 14027432137) (lf 16040943847)) (node (node (lf 123708011454617) (lf 14227767303) (lf 123708011454617) (lf 123708011454617)) (lf 139100905971885) (lf 136903762026649) (lf 3350935)))) (node (node (node (node (lf 548899) (lf 3293455) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 11274616849) (lf 55528088969251) (lf 55528088969251)) (lf 4228341791) (lf 999920078253801626)) (node (node (lf 647199) (lf 3408183) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 128654940913716) (lf 129204361715875) (lf 129204361715875)) (lf 125907571876035) (lf 1843297)) (node (node (lf 2080579607) (lf 3162463) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 136354877866086) (lf 1482805) (lf 1482805)) (lf 1053962173263995074) (lf 1892521)) (node (node (lf 12684861589) (lf 10201636888) (lf 12684861589) (lf 12684861589)) (lf 1116998273120665752) (lf 1531274456545771540) (lf 25233924152))) (node (node (node (lf 565253) (lf 3473689) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 15033171985) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11806208974138999439392) (lf 68725718556749)) (node (node (lf 663569) (lf 3440961) (lf 663569) (lf 663569)) (node (lf 11879686315) (lf 117660629778496) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 141302345490593)) (node (node (lf 18143619751945) (lf 3359079) (lf 18143619751945) (lf 18143619751945)) (lf 846777897163456660) (lf 14832771277) (lf 7449960547)) (node (node (lf 10805829787) (lf 14630821978) (lf 10805829787) (lf 10805829787)) (lf 68723839311931) (lf 52232641470487) (lf 208915598639164))) (node (node (node (lf 79790579942186610048679940) (lf 3457315) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035920284480454790) (lf 109961363914776) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 9445602264933595545776) (lf 139103322218653)) (node (node (lf 10134659219) (lf 3490121) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 138551887888456) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 6778806307)) (node (node (lf 7969822190145161560200) (lf 3482023) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825639449) (lf 14966972619) (lf 8389435437)) (node (node (lf 53328528777241) (lf 10200743943) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187765) (lf 119311441764505) (lf 17249018081))) (node (node (node (lf 1286289) (lf 3195179) (lf 1286289) (lf 1286289)) (node (lf 12416524455) (lf 119858042454056) (lf 12416524455) (lf 12416524455)) (lf 13624713411) (lf 6376087639)) (node (node (lf 83418980840616371656237060) (lf 3424597) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106114751783085) (lf 123159932829786) (lf 106114751783085) (lf 106114751783085)) (lf 7969930299079227113608) (lf 61029808365607)) (node (node (lf 1946378261) (lf 3219847) (lf 1946378261) (lf 1946378261)) (lf 66524816023577) (lf 5839167571) (lf 16040911023)) (node (node (lf 2617548835) (lf 14630469639) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401697948) (lf 136903761928345) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3522835) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 12482723857) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405471) (lf 68725987057755)) (node (node (lf 1695889) (lf 3522871) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 109963645616186) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111747322053) (lf 53332555735073)) (node (node (lf 5838659603) (lf 3342687) (lf 5838659603) (lf 5838659603)) (node (lf 11363464596172608782372) (lf 138555109113976) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5167996997) (lf 2040037)) (node (node (lf 1302559) (lf 12080685108) (lf 1302559) (lf 1302559)) (lf 94902964506261946789871642) (lf 121510599237829) (lf 17249018073))) (node (node (node (lf 1613957) (lf 3195163) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 15435874321) (lf 1368103) (lf 1368103)) (lf 106115691389105) (lf 105181121531399715324264476)) (node (node (lf 1712273) (lf 3490115) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 126456722931776) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 123709890896033)) (node (node (lf 10330428900450345582600) (lf 3506535) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4228276263) (lf 5436465223) (lf 7181459499)) (node (node (lf 10671579287) (lf 15301910628) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 1540282755446358038) (lf 7449862207))) (node (node (node (lf 6198790635083801870468) (lf 3227941) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 123155503644696) (lf 26940786663461) (lf 26940786663461)) (lf 9445602263833815416992) (lf 9298167940976811278492)) (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 125358553464916) (lf 11745452199) (lf 11745452199)) (lf 12101424440460528091144) (lf 7181459523)) (node (node (lf 50031738707987) (lf 3473779) (lf 50031738707987) (lf 50031738707987)) (lf 8120705081) (lf 8781650092566125297862) (lf 7449960551)) (node (node (lf 87046200935750735069642768) (lf 12080021511) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399665325) (lf 136903762043081) (lf 1157563659344150720))) (node (node (node (lf 1679493) (lf 3178801) (lf 1679493) (lf 1679493)) (node (lf 6789194545579406164104) (lf 128654135607336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 42336097181763) (lf 6376054863)) (node (node (lf 117110136283283) (lf 3359063) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 136354072559706) (lf 12953460909) (lf 12953460909)) (lf 50033081278531) (lf 1612345298024710182)) (node (node (lf 4093911069) (lf 3441021) (lf 4093911069) (lf 4093911069)) (lf 136902151184565) (lf 6107619411) (lf 1958097)) (node (node (lf 2886000675) (lf 15301640199) (lf 2886000675) (lf 2886000675)) (lf 4362592315) (lf 9150593986187708924056) (lf 3211529)))) (node (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 13422362641) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1581121) (lf 51133398294557)) (node (node (lf 1433759) (lf 3506491) (lf 1433759) (lf 1433759)) (node (lf 4094009387) (lf 123157785346106) (lf 4094009387) (lf 4094009387)) (lf 7822338331541218279556) (lf 1585320401457250336)) (node (node (lf 118208171548823) (lf 3514795) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608667668) (lf 663629) (lf 16711983273)) (node (node (lf 6375612447) (lf 12885991488) (lf 6375612447) (lf 6375612447)) (lf 11584825526706189451290) (lf 120960776315076) (lf 2072795))) (node (node (node (lf 319495) (lf 3178785) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 16643981329) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744817) (lf 123709890977949)) (node (node (lf 3422724115) (lf 3162439) (lf 3422724115) (lf 3422724115)) (node (lf 3288719403) (lf 116561655005256) (lf 3288719403) (lf 3288719403)) (lf 118210990497987) (lf 8302034753247350751392)) (node (node (lf 88520954912905) (lf 3195245) (lf 88520954912905) (lf 88520954912905)) (lf 1396149973103820838) (lf 6375989319) (lf 13355938164155175485482)) (node (node (lf 14966579351) (lf 15704563818) (lf 14966579351) (lf 14966579351)) (lf 68723839311925) (lf 122060287959238) (lf 7382745150))) (node (node (node (lf 368657) (lf 3227943) (lf 368657) (lf 368657)) (node (lf 31338833174537) (lf 136349643374616) (lf 31338833174537) (lf 31338833174537)) (lf 5570601027) (lf 53332690034775)) (node (node (lf 46732801122323) (lf 3244369) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 138552693194836) (lf 16040452263) (lf 16040452263)) (lf 13490512069) (lf 6778806341)) (node (node (lf 120407194837147) (lf 3375481) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542185) (lf 12396576851988690042896) (lf 7449960495)) (node (node (lf 123708011454623) (lf 12885426183) (lf 123708011454623) (lf 123708011454623)) (lf 106115557138589) (lf 136904298930389) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 3309873) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 105565196386356) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 123710025195727)) (node (node (lf 117110136348821) (lf 3490135) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 128657893703776) (lf 3959857203) (lf 3959857203)) (lf 12175328519692063703115) (lf 15503777959)) (node (node (lf 6241624093) (lf 57349) (lf 6241624093) (lf 6241624093)) (lf 106115288604825) (lf 6107586579) (lf 1712305)) (node (node (lf 6644129827) (lf 15704342535) (lf 6644129827) (lf 6644129827)) (lf 4362592287) (lf 51133398278171) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p2457712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f2a26ac4a909a92f7e29c8c4097bb0dcc6094063932a303c031490f86e62f5a031c02900562dec4e0835d1352041c0878bdd133a311409b81c500c626143c8896112ce1fa43f688ed10ce233460887bb0f7a150c62789b103b220fc3ed890f0cf62e145ef4c11805a00a41fa833d081626641e7845308a20b941b98c1098e319243da4be192da243a5eec02900560d743c889690fde20c409b81d3136225843f488ed12be1fcc44689a908022f845ee8787134a2e146394c0f935231c46074bff805e00ac5ff4c79879e0c9a63bc24117c9303e4ca899d181e1f544d84c0f805200ac5bd89c106ba1e444b487ef106204dc0e289670fda233443389610fd223b4083802d189e1ef41fa833d081626641e78c0f18eb0dcc17c844c989f00bc01580290cba1a543498595134a17042e385cb0952313a638cb7b021e041c4e0835d135200bc01580290f22257c4b089690fe61fa43f7888d11da20c409b81d3136231c42e489a50b222e143c38c73930a25fc20087bb0f7a0cfc2a1867b059e204648b87e781221f9c4084c71805200ac4e0835d0f2225a43f78831026e25843f488ed135210040e989b1186a2f744d24b7b82262dea5e1c3b507352dee5bd8725178531961a4879a97870d644c84b7b93522f0c5bd4c1f8f0e16425e1c5cd134a174c4d8802f00562fbc2ca88ed0fd2218c0168029183a09a4392899096f731944d481071786267461d899505fa307c3f6888716f52f0e08389a918e2269439189a118e626c461a802f00522f0c4764c73805e00ac01481d3026e20ac5f8c7e911da2fc2638cb6118df197461ec4010f79307e2e184a9005e00a443388cd09b2268460f8c3c98db11b42654c6598d210046324c6b8ec21ee2632cc6518d31f444ce4c6785fa0c6a632c9a9005e00ac0148c650ba617344d889a503a604dc41587e911da165431387c3138931964d48bdb820e2f6a631cc5118b921ae3f8886a90cb25944324c61977e2da262fc07f093a1baa62ec02f005a2e6a592cb251109316e59288ee98b31b243794c578966315636486f698a71d0c4da4c51985e218a627c4d51341313616e80a498971fac48d4c498ce61d743e04c47986e22b2622c83118731fbc61c4c438cd21a7c620c53b0f7130fe45183ca987b00b40148729181d30ee1bb879a987325a43c84c3792ea220a61acb85135a30ce33e85c096f700b40158b7b0f3530c64648c2f92ea2492616cb3310c130ae4b48c29923e20c2613c4c30b891bee3ab86fa984b125c2cf4c1f8e22307a611c7eb12c520d64b688349843258c4b288ae983b1c2c3928c1d1371307e4dc8729183b09044c84c1b8f7a150c3dd4c198122056c404883792de20da60bc6650f7930562da85410f71304e17c8454982309944c84c0f84d22642606cb510ded3026017802b1811302e24e807e981315bc2c84c07875e1eba602c7ed10cd300e3c4888112fa2542600c4910b3d2ffe313859497fb19743dc4bfb8f261ebc5fcc96117ef25d44b94bf58b9a1e6a5c2c02f00562e125f9cb3311012fc62ca8bef8c26189c4d6879f13892fb63f48930978b1b245e24beb8cc21ef25eec1d317ba26c25f4c65d0b812f9e3aa87ba97cb00b40148b8d971a09a25cbcb9710cd2f8e34485c697c300bc01589610fd223b42c88bdf934a2f762e48bdb8b822f6632e87bc96ff2dfc4464bd785f2115a5eac5c90b812f4e40487630121222e3f8888a97a323b43f48bcf92c21e425e6c3e300fd2f2e3c9896112ea220c18d4bc98fde23ca5e3c7c70f352f16017802d00521b9c4928bc38fd2232426c8bc18952170a5dfc591177b24a44a788f097770c6c5dcc8f3176f247c4444bb591922ece4ba88ec97630c6c3738baf969a221a5d6c4a90b8d2eae1b98ba9879e2e9a5d0c6c917412e9e1158326974b1bcc5d1cb6b12bd2e86017802d0dce2d643c94b9f8c2e1eba5cec4b10de52e6e36486e6973323345cbc94f12cd217e4ae885e972b0e6444cc7f311312e4e17f8b91805a00ac18d4b8f89862e0a5c6cb8110cd2dee1bb831b1329233e3f788ce96eb00bc016802b16ea130c4b08b830fd2269447689250b221e0c3738b7a971712e42da85430de5230e4ae88c296eb1c445ba4b898da21e225c3c4b309b119b62bb866d097216d25c2c5710b212e0e2e585c297031fb44b3879296ff1fcc5bec95f0f252dee38389b496f31e4c5abcb5711052dce017802916e52dde2b889a496eb1e544e04b7389b214dc26e4873929221ca5b8c2ff076a0c5a5b7c2fd069a090418d86f716db22045b5c97d125d2da624286e696cf17b43cd4b65893a166c19683df16c70f7403f4b618b9a17025afc76d01492d764978b5b92fa21825acc92516af25d44b04b55867e1bd45a9c89316a3253c49a4b4f81ae163a5a6c7ed12512d2e0898340969312142c64b4784820cfa59fcb3f11ed2d163f4888306312d0e3f488ed0b1d2d0606f858e967f1fcc4754b398022086459c4b3d90121f7e03687df0ff91f663ec80109677004459cc06d0fb225b43fd4b37867e2cd64af8b3392fa2232598c40b0f752cbe26185be965b12145624b2b84860914594c01101221f744b78808964f20240484b258fd625da591c95112fa257a590c4950dd52c7e07e85a4963b0d5c3c84b1b96322c6c1ad83570456299a58dc349064e2c661a8835714fd) (q (ReplayFast.packedGroup 6 0x2c8e3c48b230f2533c63d0879f143228b4458c3fb17d51fc63f888b099df1d5c3794ced8cca1ee2675c305068133a607e832c99cf15e43ec4ce58226338e1fb834097e3074c5f84ce1998a28f266fc401085533763e587b499b715cc2ba8b3a99b32cd41a04cd79392261c05380db01c62cea66ac3050f11334e2dc84d102651f764b787dc8be303f42f84b3d967a0242668c1130b71333e15482a3085d333617e834099971cfc28c84fa99931d5c60e4cc78eae1bd2662c7431489330e4978cc18fe632fe4af878c997b038418c4cbb875210aa65cc9c9130e029c19f834503e60c240878b28996f27244c380a70216043c5954cb586c60bfc1d4831699671fec0364cb18cba1b0a657c21716d132b632e87c099570efc1b18bfa99532fe43c84ca7992e28f2652c56f194703942c747db86d21e423ecc7db0fb1328625985b4993f1e340728c9d92d22f242c74c9b877e1eba64cc0e50631325e3a18a34992b1eec3de85430cd62f360488765101e24544a548d392da234a1f7c46f0a5212921f6c3ef00f20fb21f2c3e51799324e0af860e97df14c424f4b818a6212925bac0b3016e28a451885d30d8926161b28867809a04da3f6c79f0fd7198457b4065836206f42294055866a01544c8835b00c9112e2f586c484930f841944065866a2de403287eb1329019619a8b81089626a402a89910fda26841248065130a00b4014897f10ce2334134826d16e60b0417688770fb6201c08c80908fdb018c4c68249133a0cd422589a9186a26942f28375020e03f40a481e7136201544c8802d00521e544b387ed10ce09a419e8c1688970cd422589a10f1a018c4c68107005e00ac014896112ce1fa43f688ed119a13642548c8d134a16545c289ad0b8e19f45f789b088970cd402a899106b6112a124c335049201544c88b75134200b41b680290f26259c3f6886704da00bc46684dd0ab20b94622cc450f0132362e785c299131a0c35e4c7789362f962f28b1e96bf1dbc5af4b75866a01544c8836d005a00a43c989670fda219c13482410e1a26e2225c10708962dd44dc444b866a015463b899080ab112c4d4805513420cd45f28c8897e30fdc215444b80c6263422585d51362173c4d28335005e00ac3c68bf112c1112e02a8335020e112a634c2f9089d24961b187908fd700b40158c6689ab2d643c6405580aa265419a835100aa2654607833480ab0cd4031898d09aa26a402a85e50fd5015619a84d51352018c4c6837900aa041c0a580fd0fd7324c4d244e18fd2258458e44d580c6263408385d90b860cd464684c31372249462e87211369092619a84d50fd60cd426a8c69066a13844d282491352324e6048c9191da32363f48c8b92c21e32124c33509c2269426a8063131a09242ea89b106ae1e344ce89610fd223b45ff87cb1389092619a81070492112e2e189a10952322a124c4d50692018c4c6810700aa05340a580f30b86018c4c6805509aa0d2419a89871302009c26084bf004a088c1ab899d0896076c13b82490149138626a83350fd613541998063131a32342f089b109c2305c4d44c8b805e00a46454c8f929e2332646c33509aa3234634c35113292f965f28c68991b0d2419a8063131a041c4c3802701fa05242d285a3031a14c403f8229065e111c1ab899c89c332342708994991b13541a88334991713645f2c8cd0fda259c3c644e180c626342e784e08fd70d6c4c844d5866a1354607899489ab0cd4031898d005e00a43f5879512c2259c3f487ed11da233426a8c09134a17944d08c6909b226e425487750e1e26445f28c81846e1c0226ac4d50fd70cd464589a50fd630d65e88c088fd70cd43ca89610fd223b464089630fd6246c61a4c8b866a018c4c68107130e260401380fd09c226a43c789670fda2334640814b0b4a13a44d0805b18d2322638789b8990f197c34d4c81866a1e3c4b387ed119a018c4c6802f00520de44c88c7717ca26e411b87750e1a268426c84a90e011386031898d01fa041c4c38981004e170c2e085a50b46137c2a8846d0a621a9c26584a10e12138402d8375028e06346404c858816305a629cc53137931a60178029170d1356031898d135217642ea85cf134226c44d28335020e00bc01580290f2225844b387e90fda23b4466859517fe27143e5899d187a197434884d50b8d31965d98960986b041c017802b135231944d28c350b2a26c431385c1138a197461e87cb13393196031898d020e03f40a485a30b82071430886a90cba1a6c4d844e180c6263408389871302009c07e814b0b4a170c270805a988b1d5460ec4010f752f1624d85a48e270df43cd43359382307419a871292532ecc2ca471380c6263463285e70bb626944d4892918110cd660e89c1178a31a419a835313221c7c3898729136a26e44d086c90966317462286f6978b270463489a9138230743cb810706a6264438f87130e5226d44dc8bc51341320e3f9892f0ded24a647887ed12523102640c1b503d931fe3328c3c983b30744e04c7d880210a263dc02d005209041344c7392ca23ea5aecb5d04d1318e59f85b4989f25f447b4c4596d6248a620c70b0e2e304660889b8983b1c944c8802d00523074385871704d226e463189b480c7044c0314c1198ba26d2452c96f11492dee25986f280c7018c5bd89c106d2303e016802b05fa) (ReplayFast.packedGroup 6 0x362e3e88c3a9a770bf464d834b1b2d329e3c3858e9197259446548ed945223ec4764c958b962cba476ca450c2223b464a8791016e02d4059896112ea25cc3d783a70f021d543dd83f5080234ea64ac8ed0d4602dc059806f00e635241ae865b141a17543624b75816e02d43c087670e06329a476ca450d4601bc03986111b36362c64a8a250cb61acc3ea85c10b7e287408384c3080228843c8896112be25d44be88ed111a0d043c3858d0e062dd264ac7910f6218e4518895f12fa22346cc86ed1392029c205830516620cfc1678c95192f1c0c64b4d5187ea35426c5c7b11b16102c6cc4d9f82ee1a6a6cec6d10eae1ce26cdc06f00e635241ab8d7f0cb5362e51c8d8b0f6136663d38a189b171eec3ab8d8a9b2f25dc448834099b30bf41a88cd8912f22cc44b4d95820e171a6c9c22b0dd5364607285949b1f008426281230b8d363624285949b171e8c51e4d8986fe11326c3c74314792dd62428a3491f71e7c3d8c6a3016e02cc037807316ea23ec32a86590f621b126a7cd4f063536162598d838b6a1bcc6abcb5111f923ee6ab88fb0c9228c451687cb143a36063308c3c9aaf23ec3248a31145a19846ab4d7b9aa2170247dcb750d4602dc059806f00e6195c36288fb0faa1f3c50e83571481356e611879491f71a8c05b8b75016601bc03986570d8a35dc3518b7500de01cc32b88fb146a291430880b701661b143c7896112ea1f544b98a1d180e33d63a18cf49a6332a460348fb96ea34c403780730cae196452288fb0d4602dc05986c50c2235ec5208d5b1b0228526adc6a30e0616fc2e08d8308da356a6c1c9cd012e132c24d8d5b9ab616926c0cd8112ee25944b18d490f21360664d8d7f8faa28726bec967009a253c46684d89af702dc05987cf0d8935e62708c0691f71a8c05b8b75016601bc0398d310cae1b1447d8d778f9e290267acd43143123ee03780731a62195c35180b716ea02cc36287d5143a28b451485770cde1ef43dc83fb143235dc4b288fb12c633d26bbca2d145215dc3378611120e180c3988d4299eb33d42db4d738aee3282698c7b11a61358626285be9a6335846984d698f1a31942c64d618eaa2dd451686a3016e02cc6b087c90d8935865188bb78cc21ee25baca2d0d4601bc0398d610d1e1acc6b48a2916ea172452086591a6218442e48a250ba228842ea8a0d0ae20d746b98d77146923ce4798bb7063135de04a80970f3a1c0c3b94d7587f61eea6b9c48517a216326b8c11306aa33dc2008d1b068135be19e86f89017202c0484d69945a19bc6b44d6d896616e25d2cba50f1935ae5fc878c9ad335843598d569acf0d745064d61945a01bc0398a310caa195c6b085cf1452197c6ab87cb1a4d35865188d6114821734514865f0f86355a6b2c5770cbe33da6b0ca0d146219846b0896512c61e326b1c71b1421358605b80b50c22246c34d87b903a61d5450e8d5f8f961e026aec9690d42247648f891c9ab7024c4e680fd01ee048a6acc4ef1441354608383409a9f085c5084d4d8aee33da3f9c8f70fe625c43d74d3f876a1eba270c4e112e53456386871914721b2451a4b5b8f1209a45ad89508d4734543518d4d1a9e34fc5fa8a409a7f353469f8a450d4619743088d491aa1353e6a68d3f148a197430883491a9e35445204d57816e355605a87b91aa71d543c04d51816a02cc3de8c3d07ea287422983a717f5353e65c8c3d1a9e28741bb8a149a9f0bf41a480b501661ef461e83f5143a114c1c083a714221ebc10b897b11160c5a6a6c09701261a9c306868a9a970fd41d3844c9a9302cc058834906a20d7450a8a0d0b9e351e07e814e9a8b0fd43de4d438f4a28f26a0cbf7123134fe35180970126190c324868a9a7b1b443794d3b88a628725e0c107178134e617e83169a67035c6994d37871e0caa69ac38901fa0e3a699c4750b4934c605b80b50f0124be4af87f3125e1ce2351c07300de1a8c30686549a5f085c3734d2d8bb61c4a695c7550f713486625878c8fd3039418d473984821bd2351cd15144a197430886a30d4e19f451685710e7229043cd870b14721fa450a87171a4228441c08d27987a2872690ca39146a1b2410b872314422da449187f312a20bf43c44bed84821e2437a8bed12a522464b288908fd30d243898c3b06f6283450e8a110fd232e638b8a348fd3090420085710d921c8c5108485009a163447588ed12fa1fa44468903125e218c30186f50dee09a429e8763095a32e2499c9651265347610b8317175e2da239ccd150cfa28b451285710cba18446908a1505fa349c4af87f31206254430187891a3a28f439c87b89a3b1e7468e4d2988161f02693cd21142a34961a887909a472f442c74d218d4e347432e80b5016630f43de8a1d07ea0f842294d1f86de1e4268ecd1500e601bc32d867d0cb1346e47f891f1129346647c897512a5345e1208a10967f15bc25984850b6a2cfc2c64d15812e024c306868c9a270dbc0e987910d36312e62589629a230e9c3d74d0f879e10723f7c31b11121fbc4798cf298c7318c6794d0d842e0c7a685c1d30d3534261b887929a0f313c4af4d058ade33da681c2fd063130e661c88fe9a0323ac08987f311ee16da67cccf9063133fe30886c299fb15bc2c64cfb97e60d0267ccc4f110133de08985b689ab13545b44cf586661e42679c56f0b1d))) (q (q (ReplayFast.packedGroup 6 0x205c0664805902a0332048c80f01212006406809080db201403647ff8ffe01b23f2c80100d900463f280108fc71f8c00847e18fc200425b2c03716c92cae01f8b2a9bbf1e445804d8f803a363a6e4c6c91b911bee36886fa981f0d44607411b807a046a176c0ad05d90bae05682ea83ab02ac0ea41d9815607620ebc0ab03ad03ae01580ea81db00ac076421f805a087a10dc02d043508860168220843b00b410e4247807e091a25dc041097512f602084bc891700bc2454489805e1222028c02900a1013e014804e81df00ac0774561815e15822afc0af0abd014e014805281d300ac0744ddd86ee31e2636c04918d92fbe01b8bee970300dc5c044c980921322265c0490995128e01b84a280b7010c02d456d816e15b2080c0330201040e0198102820b00cc08242fb816a0bea0f4c0b303d1015e021805680b3010c02c41eb816607aa091c045024509460238250849b011c1264125808a049224fc037093d07b605981ec849f011c1274253808e094a252c0370949128601b84a0894f00dc2534235806a08d2118c035046108ce01a8232845f00d41174dd9816637726d7c5291b5d0fbe01b83ee9b63074c1b0842a88871c3c2214b89898e1c024b1c6c30d7a079c2f9495392ea254c5c4444388860fd44b187ba96bf0fd43dd4973869e2d2a49dc4110f75221633787b891070c5c418c965110920264ba893a8ffb060422847fb9c161d74048880912de1ff43a5874900d914ee2bb8ad08887377c6d8872515ba1c9c55f888306fe29441b98a830fb625844ba897306921fec51289a70f72197429d8ad510620e9c1e9844307a21ebc03f8611126b15a436148318e4e2afc3928add11060d241bf8a5106e62a0c17c8db10a762b543ed87bb082625a448f883112ce253c49a896112ea254c3fd89e9144a269c22981c503ca077c6ec82fd13d2288c4d289e7144a37ac56d8b5f15b21b445c486f50de6119419e84b1165603640984deb8ed61da40524dd98f0215a42b1827300fe029414382ba9b631c3c4b1cdeb15b1220e3fd872515ba1c9c4f48a25134e258c56a82f9089e11541d383cf07a60f440f38a8300fe016417e83510f1e15a44b0896712ea253c4418935062e082c38d870f0f0209dc56b8ad90eaa08dc37086f49a7b05f43d749638e4a2b743fd8a23134a279c51289a70f1a25844b1897512ca25cc441891b05f2113c22a83a7079e0f541e983d1038a2a0c56f807f05fa0d4470883170a260aac7028e0b0f76310c6ff4ba99b620242466c4b31bb122362598d3c8ff71c9456e8727157e1f2c3ea8adf15aa1fec1a4837f06e62944541853b8f1a25844ba89731c160bf44b189651c0a257c4be888d1236259c4a788cd1106095451189a513ce14ec3dd87b9082219a4048880912de1ff442a8e0d17521ebc1e2806d0a3e148c35084dd025a04bc1a1831b03de087229dc2fd0f1a258c4b28e0512be25f4446891b12ce253c466896112ea220c4b98e111be619a429d85410d32136c3d6812f063137ce17e8e071c16288c4d289e71c1d1fee3ea8ad50ff637ca5d4c62b0f5a01b4403c2ab062d1fee3928add0faa2b543e58adf0e4e2afc3c68e0512be25f44468967129e23344b08975110625cc17c841f144626944f38ba915060bf41a88e071c1638440e2844d074e1ebc18c83170c561a5c155806d0ff620044b68949100e211404881d50a8204bc26d4e118f1a25844ba89731c16257c4be888d05fa0d44703896312ca381448d8a23134a279c6218e0f812220244b787fd1c1a1c6c56b4e0d8e9a1d3c0364e0b8c5a38261e387ae9c0f0b44167833e9c0b104c701c66b0f792ea65d48ad71bc31d0c6f04e0181c20f1c18c4dff88222cf26fec17d0631200e0368915100537ee33785770b6937e630b8ad29bef0bf4089834f0686346c2dd47dd8fba00426fac107095217126f9cbb70f4e2b4a45dc95d117537c616182c1067d37be1d380d7063122e64b788b89bdb044c5284deb8eae37826f4c74315b5379e12186d50de937963308de38eae1ee26f0c7a515b5377e3d08ade9bbb06bc0c081ea9bb337643794ddb8aee2b4a6ecc7830b7122fe4b688be88370c14205839a8833106c04f84189baf12cc3c68d070b75367e4bb891b0c5a367c3d74dd58826374e33c87bc9ba32d5c18b46538ca6194403f4dcf8c9a193c03f4dcd8cc2344a6e5c07b00fa0faa6e4c78f17461bda6e3c32b064e063c0814dc5954a0ebc55c4dc386a6370618283f7067d36fe4a98788986330c426c4da38482368c3794c4d808e31326dec033006e16926ddc571169136e610b8485177936de15b83ea9b6b0b543c04db38b9a168a68cc6c90d962c3266accd51a3233da628cc5104d136c64b688069b5f11bc2864dad8f1234642da4dab806600dc2d349459472366c5208a3511da1ec43088945146218e4512856f1ad21214660c70d1441251647d8a451b36290451a88ed014e261c30886650f1a25844b1897512ca25cc48d87af0d321a6c6768c1702ee0ab43a1874d17be0b4403687650ff625b44a248f7998223da6d4c7550e71369e17f8316977b16345de86e69b4b355c2da4da396a60cfa6c3c7a31b0d356605b80b1095212cc6ac4da18e4a2842477c96511dd249e4b28926905b259441648ed91da29046cdc7b10f461e9c51e8a1916621d5c6cbc70b1471) (ReplayFast.packedGroup 6 0xd241c18e929d4f2fcc4b24ea3842e0d94072831b11122f242ca848517631c8c56145858f06085c2c385851d4629542ed879b06922ec2752cbaf06353a8e10b836517613a86309857105fe0d940728ca311d623d4459888b0c0a0e5418c4e8d86ca2eee0728bbb194539e62b985750fb138c62ed8e309cb315c43098b48909b388473c884d13e62c0c4d88a2f14e22bbc57d8a89042e0bfc7508b0106ce1e3c4b08967186e30146d383b307621e7457f86cb1cb234cc33986750b9e172c3a28a57158a1ffc6598a051d1a0b045d44ea18b9a1e6c71583490b9a0bfc53882170d9634cc44789e108160d0432e8e9f820e2d82426c84d1d3b39bc5434e958afe1f82426c84d1d293a6e3738b270a461f7a74cc75300da250a74bc79d160d3a564f086611ca22be2749c10715620fec67d89649d23116c25e484d909a3a3e7378a6e9d1b1b2c17f88e71cfe15fc3f0821104fa205a426ce79109a388272cc21706ce1e3c4b08c371cb2369a426c2ff109a278432e866115e22bdc36582170b9a16fc3cd84a9069234cc4988cef1d171c2c5794e89946e27ec59e484d85fe160c2d5836713c2198457889ad14561b2c10b878f12c230bc61b88e70dce0c5c18d80c10e8a1d1c22f83b3109a32ca743c2171a6730bc61b86e71a660c6a742c0d70b4939e638b89e11d0a2c0c5388aef15121e74339867515fe2c041b38a2f136227cc3c7896112ce39e43818afc9d0b27843308af90f3a2bd47408e838e062bca740c757166139fe36b8e7d8afa239a73dc1d50d4139e65a882ff0da2239c2bf857d1cee1bd43ad880b0fc209f410682009cef08fc11d8b289ceb173c2cf46158c2a39ce2ae86989ce30ec410983169cdf19844f04e6d89fa234c6594e6b881637fa734c0e51ccf184c2c74e6588162d1a731c15b01d6398640e88389cbf102c1a04e5d8f3a2b2a72dcb270e8a1f7a72cc7bd0f721d743a287470766395e2078e55881a2cf2729c3670f2139463ce8af49c9f25945ab89249c9b0e9c3da4e4b860a22d2724c1571675391e3ce8a769c8b179c7184e43903a1ffa720c525196538fe05780ab0d3d38f617e88e69c772bec572865f15e128b6516801d0032006c4814e39935a27bc5158a6f15ee085c1b387911c4e258271bc897067d38d618288e69c670bfc4734e3187061e6a70dce1b02b138be412880a9c5b1b2c715c79d15fd38a60ea87e51089389e17f8bb3186e239c18d8da70d9a1b3c07380df07621f6465986251c4b121c2c64e238d92239a3f7c0e50fdd388670789e09c3f20fc0ea4e1d87f61ef270dc837164d38662bb85b69c2f1a6c62186251679385670a836d06c6298a70aca6706ce29fa709c7911c230d6c1a88a6292cb0ea44b24e0f9c1a2bbc3378ae29c1b19843328ae08fdb1fb45804dff860a0cfa6f9cb010c2e2bda6f5c3f7075e10a26dfc0ff07be0ca2663c1130b7528261ae835b148d28161b8804d04d928060da81ea8497092c38049fd961227e63a18b1293eb012402285c293e31b4466349ed8246170a4f4c9e113cb30f454a49e188161ef24eec03500660caa4ecc49709dd016e058805a93ab0d4c1aa8a4693a3044c52a49cd8b4a06442cf4975803e25d24e5c07b02cd271e02480470e01262e364824111ce1bdc4c0c5b1068525f610b8b7092eb03dc4b7c32b06520ae4118496d8942167a4b2c2ff06be085c18b495d87ee0d4c2144025935600924adc9a712b925664cf895a92af271c4ac49559366255a4a8c9c312a9253e4df89509293268c4a7493f932e2522490c98f127d247e4dd8920922b26dc48f490993262452482c99b1211240e4d7890491ff262c48148a9931223fa021c031008500e64c18038814b009c454405b8062016a02bc03100ad0166018805880a302a4028404f8152013a029c0a900a5014601d8050809f00ec02740538076014a00ec01d0149006e00d80a480330064052402593da00924aec9e90049256e4f0802492b32824012495793ea00924aaca05004925465008024929f2794012494993b2009249fc9d1004924864fe8024923f27e4012491593aa0092484c9dd004924164f880249207273401248ff9396009204dc09b0049026604c8024809301240124047808e0092021c043004900e601c802491532604012409d813a0092022c045004901b6454806c802322a400848479152211a048c915012120064a488008fcb25243f247e392921f8a43ec94910f921264ae88488fc325743f0485792ba215a412c95d104920764ae881c8ff325743fc48e992de24fa46ac96f11a921be4b7886e90ab25bc42a481b92de206a426c96d109921b64b6886c90b725b442d482192da208245ac965116920564b2881491cf25d46df481792ea205a066c975019923964ba8904913725d444d485192fa21422a2c97d0a8920f64be883c901f25f440748b392fa240a409c8b3102506b645981ac901b22cc40648a191662282419c8b3106511ae48f846a900b247c40248e3923e242246cc91f11fd08064a782008f13256c3c448b792b21e2245ac9550f1121464a88788909f255c3c446db92421b6a2c0c8e70b0121364718580909723a42c0484991ca16022a2c8d90a8911ae45b846a907b22d42354201909e080240bc84b04012056426820090272144100480f909208020d6c83d0359033640980cc901b)) (q (ReplayFast.packedGroup 6 0xfec17f8881111230dc44c8bc9115a0e6c1cc87bb0f7a10ac21481a50596150c0b682e917522c9c3f3883f196620dc48b81d702b619ec072857b19e614842c84e8d8b0a3adc77d8a7b1dfa29847818b1701ca0d944e28a43140e0bfc75d83191102222444c8bc91d1a083410989e10cd619a47858b27081a0e6416587ba9e173ac46518f098ae615d43ee4e8d81ca0bfc1b285f91e062c5c75d8319111230a444088991486281c205839b0732305c3de87bb034a0b2c576865d0cd22c9c41b8e8d130a04c456781070bae1702746c1a5039e1a4c0ad85751d193aee78482171d753c261b280e505fe0c6c4448bc911022ccc1d883b3138a290c503840b0f7a1eec335866906820cfc703810b04722ea4593880b0fc232cc758847c9e0703941b28a43140e0bfc2fc87db12c230dc18d840b1ddd3bf653d834d14f60bfc2fc8efd162e3c0c55e83fb1e0e259475d4f07986e305c5768f058bb62f6a781c5f914f63bf47818b1697b7223c5ed834097d3041c5f44f039c623c066428aec9dfb290c503879112c230dc77e8abd07f63bfe7778cb49dfb2714521841f140e049c775840b04c93bae3c88961186e39c47658969123a08347778eeb081e10343db8e169df71e7c2c24ef987523b5276fc4850b21385e76f81d51c2d099617f879112c230dc18d80e501be39c47658b9112d224744b38c0511361eec3de866b0cd23bcc7748ba9164e1fd441f8877196620dc75881d502b61a841d0855d03ee014417682649def02a4056826c9deb12142c6878316d13bce16282cf04cd1b6e1658b3c88c3239c2c884610db53ba63c8896117663ba2777c7910f7a19a433587bb12c230dc765889b1766083401682ff1dde226c5d98213041a085c01682ff0c4a3ac47138803164e239c3af876305961b6c2308399062a1642777cee71dde15cc2c68ef188c2239a777c7e30fc220ec405815b1ddb0b2c1d04eeb8f22258461b8ecb17661ee43dd866b0cd21034774cba910162c9c6598eb108fa1f84773c57501be348a23ec57308fa1632772cc2311393b8e17f8a03147e3b8c4408b3311320d0471780c307353b8e17f8ecb0632037c5018a3f1c5e3b8c4474e2f8682381c717811a9dc7226c1cd8e6307313b8623a86ea9dbf20fc4208ba91d623b765ef86989db72ba47188a5c9db31b2c5744ed7935638c44c74ed581ca36c4623cc4706313b4e2b785b69da3044c5234ecf8ade22d2766c34b14cd3b2e17f83b301ce0c6275bc5851d6e1e7c7654047803a00640234ecb93c204ae53d8b170cca19a4335865d06ce1e444b08c371d5e257c5998967191e226c17f8b310f6e04ac1d98ec9863205bc1cd412b8eaa2bb461b8a7b162e0d9c4e28a43140e2b7c765831b06820cfc70380bb046e09045938b1110361f7c64a870101d62b3c254812b1d913b2e3aa8a7b162e0d9c4e28a43140e0cfc70382370482096c5938b110fbe32543808acf09523b262ae84da9d8f0134135412f825e09aa762c5190e7d3b0e02684dc9d8325844b58c3711361fc472a4e9b842e1b243b18e9a9cb71d7c72d4e5585fe0fec1d48e549d7f085c75ecb791b4d3ade2c2879f15be29ec4f0865d0cca2bb42e68b61020e3adc75dc71716153ade1a682ff042e102c1a0888f1a661b2474ec70b1621398e1658c189cab0c641cd84291b6210ac05e816d05ce03ac40e880a9c5b02f473145858b0a213674e8a888b0b21342c28b0314e238b4580836716f23952756c75517f9395656a8a7115de0d9c2b88ead1caa348c57786750ce62b5453883670ae2037c75b4eb98da61b545944e938cea19cc73f8e929d6f28bc4d889f305fe1e444b08bb311ce16342308e2b1d271b643ee8e93164d395656a8aef14e23ab47578367145e26c44f982ff1d6e0c641d98e549d6f2b545778a711d5a3abc1b38a2f136227cc0738e558ae21e444b08bb311ca163430286030f7a1ee40aa85170a7a3952756ca711d5e28bc4d889f30c36187c3ef8eb70ce619d47564eb7945e27cc3de87b90f3a103c2068aff0eba2c9a75ac61b1c4938b6426858515aa2bbc2b88b031c4238b4759c71715f53ab63ce8b2715fe3a4e2068e398ebe1eea716ca7105fe38e44408e2d10a138e610b8e3905fe0c6c4b280e5156638c452b4e3986920d943cd85db14ad161617f884d1c423a3c2c2836713c21984335866915a626b44f78a2b15f238e4578879112c225a45d98c37123a3a4c593880b175220fc75688e71d5e3ac4651858d0b1e118407380df0fbe1f8428d81f50d4232d40ea4eb18c5218943ef4eaf86ce39c617f8e709d5b2b4c51589ef135a0d9c17f85730aea1f841068cb50636369c07380e50b0e0ec40ea87df0d42157438c8ac29c730d9c3c88961186e30bc3c582ff042e38e4755c31b0b131e0c2c486e69d5339bc57c458593c219845698af70b0a3a8e38b8af09d2710343dd875f1ca1389e106821319b520be647882e8b0b198451589ef135a19a433582ff042e16147138e8d14aa176c3cd834907062cc4558840b12ca0ea44408b33113221441a08e0707361b343678b2701861f72713c585042e198451589ef135a1a4c7498a550bb61e6c1a483831c4e2ac420588ad19753a4e10b8a2b13de26b417f836501ca389c18d882b110226144288ac30d921c4457945858cc2197417f85851d4629542ed879b0b82) (ReplayFast.packedGroup 6 0xbfc69f87911f0b258444d839b0bfa1ef260ccb0116f22c0465483b51b4e083417f83191ce22c0475f8aef145e26c44f98d3f0a4a188c401887512822f3c60c8f411cfe1d4260cc89b18313d6e004858508163b245f589ad13de28ac79d879115ee3e14445897b1eb61ef27c2cbeb12fa3a8a70fce3f1d1a1a6c5d481751c3d14567b080d90cc23a3434c8b270fbe1f7428a857d0c053d1657b8ca9145627bc4d68b791ab63d123f5c6271a7e25dc61187910fd61ef27c1c53d08d22ca27c0c1a10186056a7bfcca91a7d3df602681349ef7069c0ce81349e3b06ac3318b26983302f4060839f11ce0b247a640099e3a17e42c2800914e2102c1a68b95945e26c44f982ff076a3d945808b9512ee25c4418889906320e6c3dd87bd183605bc05e8f35034a30627bcc83702b52e5617f83b51a7e14945ca8f7302e605f41cd8f7786323dd6418889c9ee718cc3f2890a9ecb32a41da8a2f13620bfc69f8f651ee305f47b4cb7906313d962928633121a3ce403640099e3a17e42c2840b001229ac7b28f690f793dbe1a78a469edb179c3cd4f6b803624227b4c3490cca29b47088bf514f13d963de8ec913a6283c17f83b50cd619a47b2897712e220c444c831907360e643dd80bd1cc53d963328a6d0cd219ac32e8ec913a6264450782ff076a34fc308862b0d221b6c3c88a790b9a36cc2cf85bf01ae11d425484df063229a44438c8f09a51b6e17f8961186e226c6d383990f760aac36d4009869a002267dc01b12a100267b285f905fe0ed47648f49066a25dc4b8883111322e446d38e71063225f41cd8399182e1eec3de820d017a0b2c335815b107220ec40e887301d60a043ab873b116a21240048f5f14661c1451b43358f7a34fc308878b05fe0ed433283351ed2289c2e68db317b6035c5a24335866a33ec5c84f698cd60ed45ca8d3f0c563b2417f8f5b0fca001401e883b0682056c447889b07353b2617f83b51d913d262fc82ff076a3d244bb89711062308c44c8b911b4e39c418c839b0732305c3dd87bd041a02f4165866b02b620e441d881d10e603ac140873b116a21240048f5f0fb628fa7a4c5f91a7e18447a487bd1ed2303c4e04f699e763d6c7b3c79114053d967ac8f05869a0bfc1da8f051d93382c4bb8971106222647644f058f7a279c51189a50bf20bfc3328f5b1ebe2b445fb8f0514a13d8e0268abe9ec3382c5928e009ebf19a433582ff076a3d6c4bb89711062226418c839b07321eec7aec0d91cc53d6e334866b076a34fc3158b950fbe200c59389410f760bfc1da875f05960e643a8889d106225f25cac2ff1729390e72180ea9eb3288c4d285f915ba0d9c3c88f3b85fe0ed44b08bf7186e226c69f8e0b07361ef4315866b1e7539ce3158e729eaf02ec2bd85b69c531f7c7148b269eab035c2d14f538eae2c3a7a8c841164e07542ad869e9e9f076c0a24e298cd23a345ef862b1c521a7a7a6c73705013d2e015802900c604ca34ecbdf0d393d2617f83b5147e288c75f8a33015202bc3c8896112ce30dc647831901ae169c23a849b1e8f137450f4f45913a34fc3158e0b081a103c17f83b51b4e39c479d820d0fbe200c1cf8b2710ea19a414087fb0f713d0e24d859e9e83369c7388f3f841a2cea79ec4950b3d3cee17f8e7106321f9405e883b02b51606005800f0b013ce65bc8eae9e63067434d4f1d8b0a102c78e8a711e5a3cc479c835f06ca2acc52b8e311ba62b8a79cc7bd05fe0ed40d2839b113a20c479bc97d1d653cc67968f310f763cd63b1870b15f93cc653885f913e626c4517834d1e613cce17f897712e220c445a889907360e640ff873b0502019c109815b01be0c72798cc1b1e5f0bfc1da8801175220ec7978d3f0c5e18c46598b959ce20a845ca88809e5f0bfc4bb897110622264794839a9e5b29c417f83b516020d9c6ef896111360e643dd87330f462bfa78ec2ff076a189c69f897111320e6c1cc87bb0f7a0b2c78e8edc9e571cec1404f1d8c4e34fc4b887bd0cd219ac3dd83b505fe22641cc82cb073625e448e8977106223bc5fb85f917fe2d0478e8a0f13a62004593883b02b6039c18e858f03e23c2278ec34d1e393c7e073831c9e3b23bc5a087bd0cd61eec1658c1710620bfc6d38ecb1ce20c6410680e51e3a3c1478f4edd8cd219ac3138d3f12ee308c76e8e1314f13b762fc8edc9e530bfc765831901be056a76ec6271a7e25dc41888ef05fe0ed45ff8edd06ce280c51f8b27106e2d040ad80e7063a163c1068f08968315d45a04edd8c4e34fc4bb88ef17fe25e448e8c2310620bfc1da87911b4e3b2c7388319140628fc10680df1db93c9e5a8884e9e4b1b2468e4c158cee3052791c5410b693c8633b8c6a9e3f27ac5138edc9e3b282c4e78edc9e1f0d9c17f83b512c2257c5fb8c37113634fc7578da71d960c64292820d01be161c65987ff0fc2214441a886d0dae056c140839e9dbb11f4746c6691db911f65d4847d164d16162c28e8d1e1d3c6e07181369e330b3c6ff40dd97522c9c7588f091a461634243847f196603743ee4f17890a136278ac4851e1235a2789c6c916d13c462ec85c1020e33aa787c79f15253c365d48b271d623c347848d229e1b038c06d847d996611f43ee4f0b91aa2c9a781c6cf0d9a1f7277ec6651da53a362c28e8d1df71e7c5814ebb8eae2bfa75bc35f0752)))) (q (q (ReplayFast.packedGroup 6 0x2c041b389e10cba04bc52b8efb1c1e173c6bd412f8cba2c041b3879f15de383c339867508162cc40978e6315f904be5808367145e26c44f982ff192a2b1402687db025e25844b3895f186e323c5998cbd1c0e0d0419f8b27020e042c11c87df0b8e1f74254847709b104ae09589e09ddf013426c4e5b8eba396a776c1d51dd720044224ee38d3e147434d482f809a20ba760c5250d313a860c180d10201389e7138790825704ac3f68b169d270bfc1d48db10736213644d88ac825709942c1812b0cc221345c9c79f14dd21365c983690f2219a4335866104ca160c004879f13de28ac4264e91809a136c74884dc9cc709043c78b351bfd385e7328af297271994334866b04ca0bfc5c98a07148629ec1b38e5312c2257c44d8b3308162cc47038e2f06820cfc04880c7018609044a588e707421cec3b24b938cd219ac330858300121e7c4f78a2b172629ba625c2ff1f412e4e1b38e53109b3b04625426584ca2c0c58089e115aa29c451789b113e60bfc3cf8aef0ce619d4426812f1ca62e4c4b0861b0bfa226c3ef8691164e3bb43dd4b938ae229c41b38a2f136227cc17f8e531dce25844738e931c55118617f831907360e6406f81a51cc509960048b9304ca1ef41fd846114f61f2c53344618f7a0fec70b8ee30f7a3a847cc8af70c5218942304e178f7a0fec70b8ee39e722b7a70bc7bd07f63e747298e171c4f25a448e8e3e84cb19844f78a2b14de2be45698af71dde09941fd8c4b8f962ac25c9c00918963b8c4f0446181ca0d943de840d081e1ee417f87db025e25844b48bb3186e24745c9831b1c7e085c1068eeb1006022c635875d1c4e11827d0c3b31bf93b8e771879f14f53e7e1d0839b053e0b2c7588b269dc73b8c7d08f9e9f4714943ef4fa186ca1a4c0728fa1015228fc09b8c2b1ca53e862fc8eef0f3e2c5a771cee31f3f1e7c56f4ee38d2617e477180ad147e290c1b38e53081625ac3f8842d0f96286a7cbc4a909b53b8e33286690cd63b8a625c00913c20bfc33586690cca312c507899113a629e45358e110f22102c5988ee712c2257c5d98c37166638bc6ff8e0701ca328c593831b03de3c22625c6690cd6312c1b28f9715be288c4f38add1f3e1f6a7cbc3650bf2039479b8eef162e102c7cb4eef8cd219ac775840d1ddd312e334866b18962b7c51189e715ba0d9c3c88f9f9d823ce63e58aac9897312c33286690cd617e4771cf9f162e102c1a68b311dc60ea479c4f9f85fe394c4af8b330816099477fc03d007e0d1a132c3671ca6258461b8b931dfe09927ccc7bd07f610342078f991f3b3ce458b4f9b841a0c6a7ccc36501ca3cdc3ed8eeb12d224747464cbd85fe0ecc65e4f979df23ce63e58aba9df30bfc77c4eef81ca0d94334866b05fe1f6c7758961011230dc777831a9e6f02bc05580a90d4204dc416891a9dd703941b282ff0fb604bc4b08969176630dc6148b9306360834786803d007604ca70bc7bd07f610342078367025e2134729896112d230dc48e8b931c2e281c3e589de989702bc0558a3f0d42312c729426586ce3bac132484d86ce1e445ab8eca825f0d9c79c4009801204bc4264f19876e0a841cc4691881e103459345858ab612bc26d412f801216140978a831e6e2a2478c869113c120be5ef854109b51a46308865d0cca1a4c3488a850b9a2d846d985bf0f36167c08380d709520d2409e847509be29245408131105e134a78cc12f15062a2478c89771122278432e8665150a17345b0879b020e0d2472fc3051cbd3e3e1fd8f8c9e333c644f04f3780122a442c2812f15062a247c78f3713c13e563de840d081e1ebc34c8e8d076e3e4628f8b3c9e6f298c1b8879112ce30144b0889b0bf2284c4eb89950cba19ac3348665150a3cdc315862d08161eec7c88b27106e1f7c1db82a11f270e641ce830d02b53e461b88f909e6f199454286690cd6197453183710f22259c602896117ee284c4eb89950f5e0edc1dc840b0f763cdc7c8c2c50ec60b3c546826b192a01345404f8f94922a440978a831512278432e8665150a173c70883051af7102c3c8895f166635ea7adc1070b8134866908e7a966f090459b878e825f2134531812f06b204bc5318a891eb60d4c53f840b14922a4460b8e3115093d6e708812f9512189c50989d7132a298c0978a9108163d6c4bb8bf711de224460b87bb0f7a306c542866b1f16292418283411bfe2f6c703810b0472175c593880b1e121f8454084790b193e361d781d308553e2e2ed830517b53d6e2058f5b0f793e2650a8019003a006c49f4f5b9512189c78cc7af07720edc20587bb151219a43358a1313ae26547c48f36825f2a243138a1313ae26543c8896112d22fdc48e87af180e3a341db83b91eb61eec3de866b1e3204bc7c4c75f1d1d04be3c88969123a259c60289611766189c5938ba901223c343ef88771296002c00787490a3e148c17687650d42165473b812e9e331e444af896112d224743138bf71d1a1ebc1db83b9180e3d6c3de866b0f762ccc50989d7132a3c6473dce8d175238a441f851f1cf53d6e50989d7132a103c2068f37964e1f7c3a48e8f8f462a3a004c0091d1e0d3479b4df98c4e37e279bc0091e6e3a3e7478a709e6f002417f8585076a3d6c577840b1e6e2204445889912f60e6c3de85fd1a7d3cde2058f371f0f2bbc5808ca9076a) (q (ReplayFast.packedGroup 6 0x2d5e07287db16ae0c627dfc1f1053a0a027dec1f504393eee2b78c390b6d3ee63e98e449f6f22741cc87330f753ed60ab815301d53ece2c88fb1979222da7d7c1e70d813eb66d985a50c8e3eae26f846d09413ea67d28b269f4f18e42d14edf81ca3b7a408c8110cf53e9678188509f432ee42c84f9f969a213a7cec21704d13e6607289849f1b19bc4d74f7f8902134a351c6a31efd3e2e0198037134e19242d446a3816602dc35186c69f0f00d401b86ea900b15c417f80df02ae20127bfc0b3016e1b124d7c79f135d3dde2ee8f658c92168a7b0c041007a16e27afc7f500a13d7610b8f5506353d661368f4d84d20b041764f3380da238278fc60b0c06055c0a9861b16753bfe17f83b31e3d244e4008b27122619ec2b887df0902186c2c64e8f97be14fc26d4c9592ca2bc2597c79f1ca1175e172844c8a2b17445974009872200240958a6315123bfc64a87d114fe0fec799865d0cc219945438a850bae14547a68c068a2b18443138a830b9a36cc5b0859f0b7e033c28a811f01f6059c385860f0a9a31b22ebc7d114fe0fec2eb87bb0b7e130c7474f4d92f62fdc3f88f4514920d4c7c54f338fa23cca7a4c6f30f0616d2747ca8d0eae3a3a7a2c36b1f1d3ce63168f3787721eba788c91b1b3e39cc6594c959dfe1eac0958a1313ae26545448a6300122a443eb841f0816278432e866b0cd219945428c9515021e344b0896712be226c6028c8f16661eec7088305068237fc7038f19020e08e45938ba910ee3ce42e085c709523c445248f2d0b9e2a0a788c855009a281408584d9043e11ec3ee4f0d858a0b3c1354c959522284c4eb89951512298c79b896112be2ecc44d8b330f7638441828dff1c0e3c4478c8241047229245468f0d192a2a0a79cc2a705d93cde3c68a909e6b09ac13482a305d93cce70e8a7e9e5f0dac0e9842c9e5b0c141a08e2f0aea02ec0618f9f1a453c463de8c170cba3c445424f29848237fa77fc12b1dfe2a4a787c6d504761bd277fc12b15123bfc4f04f078b3e3c16237852909413bfe3cf8661150d3bee36b87509df31f7c0e582e7164d3b760e980ea9d9b15c42c64ea989563aa275bc1170fc13ace2e5859e9ce302ec08d4b958b9e168a465c2c304d504ae17f800902560cd44f989b1145e29c43e18b03076a1f4455983fb06be232c56a87bd18361eec79a8e71172a25dc4b8897b106222643f88ecb073610ac0d28e2d9dd6075a5cac9b1145e27cc69f861d1d6e259475948cb86be0fec1da82ff0b06387432e8b950bf2383c2e685bf1c5a12a469f897712f620c446587f112ca0c645b8842915f6035c13085a508ea126c26c8ac49ce30ed417f836519322204445889912f60e6c69f81a50c3a3cba0ffc1ff1e9938b617f86110bfa36cc1cd80d71eed1b6e4188318866b04ac17f80090db60ed419a8a0f13a638b453586271a7e25dc4b888311132102c5f5839b07321ef460d87bb034a0b2c59388371e521f447664e2d866a1b6c1da812b05fe002420587d114ce1ef460b865d14da2d84083834b068234ec5998693115610aa19ac6db02560cd42058beb076a0bfc71687bd0cd619a43328edd0c4e34fc4bb8bf711221eec77f8e711416289c2ed834d17b539c617f897111320e64165839b12ee20c4738809110022c9c43a883b1e6615d4784815b041a3c7a76ecbeb1e0a2b4a764c6eb0e3a127a716c3b505fe1ef4716862719322c965928d3e9c5b0d9471682ff1ec22fac4d289e71ebd32661b28c989d272c9418c4e2d9446189c0728f36866b1b6c1da812b05fe160c74989e10cc219ac2058edd069a3b2419a897712e220c444c83191c5a0e6a76ec66106ca0cd417f83651ec219841da897712f620c43f88e711f1a286c4ef8f5e9d5315e42da4e9382561f440044e71805600b418e451596c236cc06785149a8334fc6a086989cab1d3c6594b9386c23be236dc6db14f639543308b929cab1b6c004812b14f61f1c70e8a668db704ac17f80090db61f0c5038a4315be1f4455e83fb07520d7c77c8a611c3a1984334866515da3c1c2ed8ecb16622f6c44d84609c3f15bc2da4c19809a3b0c26d847909791b6e36d8c191d51377e1b28cbd1ce21f7a60cc0090f8604aa3f5c66113d11b6e095800908161e7c5218a070b060bfc3de8c17183619743358aed0b9a2d8408386db14c20d341a08bdb1e0e2ccc44d88ab1caa1f4455e46db8f7a19ac60d87bb1486281c2fc82ff06ca1f4455e83a904ca3a4c45788ad1062226c65e83191eba0e6228ac5cd1b66167c750810108da183c03d87a30a9a1432095c00902561eac3eb86db14f20d3458083b505fe14542058add0fd6189c69f897111320e6c1cc87bb1dba1ef228aca3f140627045808a79083e0ed417f8efb15ee37cc3308beb1a7e103c206897712e225e441888b3123a2dc418c8e71041a145470f46db82561b6c4f989b1145e29c41b38c190bf23ce456a8ddf1e5a103c2068f0e983330647c34f398b060d9c2fc8f649dbb0b2c76e46db9c2204ac79c89d31322283c20587bd183619ac3c88ec9076a25845fb8d3f0c561b6a79cc12b1e763ce42058beb1eb22b4a79dc6271efd3ce609589e10cc23bec7a28791135a28ac79d4efb88163b242c1840b1e9135ee0cd834088ef2c4c3658b0884cb0fec1d48db0825f102c5a5412b85fe09940958b0314e2) (ReplayFast.packedGroup 6 0x17bc4d7898f002e0054009895112ae41c449f8351066a2eec4d98b7f03ce0054009801720e224fc1a8840b060a26244c180330062009c1a0833f020e0514831814706fe268c2ea8909135608e411e856f0232045c3c9895f189e3e343e085b50a8212ac5944bbb881626244c180270f2225844af889b1666305c83287bb18363cb219ac0150026005c838893f06a2102c18280330062256c5aa89b3066a0dfc5bf8341020e052c2e78c1713552d560098017002a256c2f08f8a935f005c00a801312ae2d544ad89af136619246d54b558026005400b895712a20d74838893f08160c140728b7f067e2d544db8703123e1c6c8104b55979626244c1802703de086410b89930e4e1e4c4d18961090a2ecc61b85910b2a3b2c73c8e40935f00dc0198017002a004c4f0866120f517be0098015002e0b1c4ab899b20e224fc5aa89b3135e17bc1a78ffb004a2eec4ad8ed78b9a36f25ddc34f0cc2102c18289891306009c309857119462eec4758b33116621443e083410c0607d4703810f02163e0a2f7c013002a005c163895716aa26cc4d786610f8e01dc01a898f1dae3c942f785e71346269c30990231d9126be0098015002e0b1c4d78956a02b1b246d64ffb9336102c182866520293c96019803100260e0c718814f0296076c0924b55802a004c00b9071127e266c205830521022d54792901296ab005400980170f8e1e744df879b0e160e0448f89090eae1b445aa4f259336102c1828017002a004c2e985ed13562484337901488c3005c00a801312b6177c7c542c793360b1c23089971e4a41a44e14f2588c2265c835840b060a26244c1879112c2257c611889b16661eec4f08c1b06820cfc70381a9012221d4182840b1e3200cc00b8015002600d4195832d06e60e9c484839904723edc14044618d1e005c00a801321023c944a883b508160c144c48983004e1e444b08bf7186e226c69f8f190f76278460d8f85189614942308f729e4b42041da840b060a005c00a80131e4a174c2ef85ed1356269c490811301ca3fea792d081060a0ed401b8033002e00540098f25210716944ad4fdb806600c47ed5081806600c41a4834f06a2263c4e18f3b8bda3f6a163c99b08160c144c48983002e005400989b3058e24fc5f583b5209a34fc598897712e220c444888991c0a305c60d839b07320b2c59388371e76270c840834f0fa23b5a840c319068205bc7c04f3ba0d63cea163c99b08160c144c489830066005c00a8027002600d4834832b065a25441a483a70f2225844af8bf711362ccc3d78f391e320e647028c1b067e18ac65982c7175141fe1958431065941f644b8342a0f741244814f3b8d1e32a479d4f318cce3cc283cc1190b6d3cee4d98017002a004c79d8d3f20ef256c3088daaa0eb1f9445383c8a0d300cc01a9068a0e717846de506d90a2257a5aac24120da2d52838c033006a41be1f0832ca0d70d241a8906aa0db0d241a6906b93ba265a834c3770655419e2e385cf024541962078e02a0c700cc01881e70bd6051a830c42d02ee10a228ec51b0a3a33f282fd05d085605e40ba8cf2a0bb05fc0bd8cf2a0b7104c593505984320eec18b505785562cf282ac7df20a72c9c828c4111c0e1eea827c989002e005401380130eaa1d9c3dd87b9123e10447f78c58a09b005c00a80130c22189c825cdab12b5412632185a6a08f100419f5045869226244c18017002a009c009837306fe24fc490874f01ca32cc18d82111cf221443718590a087162c18d50419766239c36f858ca07f079c22a503d8ba640ee3e98c3aa07339e4429821aa06f1b241208dff112630146478b5104d6137437a82e50ab2354a81ac11f03d940ce36686cf0fb13e862428b6906361e0c7d0503191e61652817c3850f3540b63a786cd0d9e2cea815c6c30f2e1afa792c7171e4a26da814c8b711b2334267cc56f01ca33e467b502786fa263a812c14f029606c40f65023967e26ee38589ba9d933b244db50218482242280fc2d116793c9600b801500261c2c3928723123e242479289a2a03b121c23f8b3aa0371bac4db501990a225c280bc613038a1a6a80ac017002a004c0898341112a236467b857720271e7c4815011836a07b2807c66513d140362e485a29d6f09043698eb70685402e1be900981fa0ca2803c3a7065940162dc8d579aae1bda212c241022612cc0268cd111fa24046028833112e09ac09a84250689400e25b84b916510fa61f383e900fd40061fb83411fff225c3c44e698ae239a27fec56f01ca23cc2c84ffb86822d165a2888e9ff30b1c0fb827e9fef1e1418b4ff5836a07a2736ca31003600644aa446991ca239c302860908d21cd433985191cd92ce61088b389fe71b3c18088e69fdf01047f74ff18b9a16fa7f7c7df1fcd3fb6599885106820cfc369810b1fd7043c5954bb986322ee42c74fe986ea31e27f3c53f03562c9a7f2c341059a0d0a7f1c579095616e27f0c0d906060c62605c5a30b4a064c6054b639b7e2d8a7efc6e90a653ace24b8eb29fbb006c00e80449fb7079c0a74fd98ce631aa7ebc3671d7d3f5601980370b5132262b18c889fa7170c2a88c6c9fa3154c6364fcf88ea167a7a3c0af01523d1a7e6c6730f713f2e3378ae49f9315a43634fc785ee114a7e2c5710c093f0e17b878098e31f24638472f8e5e239a7e0c2ed04cd))) (q (q (ReplayFast.packedGroup 6 0xd2c4c48983004e0efc3dd8c9b062e306c703862f20ad2e4e00b8015002625441c5898f058e267c1a5803300621e444af896b16661fc46678cd31726051a669c2c7133e005c00a8013038a11a465dc34b07ee32ea667c2c7133e0d2c3c8896b0fe2257c599838b131e00cc0188017002a004c4ab83bf1726051c0e28cde97270bf4163899f0696041c82749af8d9a1f82414c38b20e6263a2f1c0330062004c0a5814f08c306c4092438b8716004c00b8015058e267c1a582fd08c2254441489570bc641da479c47f0fc120a60098017002a0b1c4cf834b08c225441c58611204220a2444c7bd18362042414c2fd002e00540098b5720951f163ee8fe68717005c00a801308c22544163899f06960e2c4d380e50f8a240c2b88d228f8b004c00a8017058e267c1a582fd08c225441c589a70bc61e7c4ab45e3877e2d5a1c5c38b1366005c00a8013006e00cc2f189030c72169a2f1c5e3058e30f44cf45e3871626cc00b8015002619bc01285c91b790e2e00b8015002611844a8830f058e049c1c582fd133e0d2c018803503a61f6c4af896912d62ccc61487f10bc6255c3e2833f085a08dc17282771212097409b80e512b626bc6d589030c2237323e2c013002a005c2f18957058e20a44cf45e3802e0054009846112a20b1c4cf87db12d61fc44b4891d12c230dc0e9868f05fa0d2c1df8e01062e36c466783fd07fe3e2c0e989891306009c68986a10a723e42230c2fd058e267c1a58017002a004c23089b30f8a255c44485e312b522261df80e50c4e408a2f1c2c7133e22241ff83fd0026005400b87c512ae0efc23089b3069636f476b85e31356268c47989771f16326a479c11305fa26244c18027106222446398fe1062e0d0c7f181ef0fba3c7459384af198d2226163899f0026005400b87c512ae0efc23089b303a60bf41a58ed50856256c4578ed711222d2c4d547c58026005c00a87c5004a222423089b31dae269c163899f172611a2444c2c7133e005c00a801310530fdc23447c5858e267c23089b305fa005c00a80130f8a256c4d789030aee197c6b847c582260b1c4cf81d305fa0d2c4c4802701ca15bc098882b10522ecc61b8b33189e329418c83411fca3b4c2dc86250c520eec7f7446185fa0b1c4cf834b002e0054009904d1356044c7fe87c508c203948248cf911e60c64669865d0c2222244a48c290bd204c40e286c0a0930b1c824899e9ffb41344d5811305fa0b1c4cf834b002e00540098957077e41542ef85e9134e268c669c0e50ade3ff418c88811112313c6148cd2a0ab0b1c4cf8013002a005c4ab83bf209a26ac17e834b006e00cc82a861111e6420a82dc725070d23ce07288f319494156163899f077e41344d5811305fa0d2c01b80330b52269c072831911022ccc827c401068141362e98dbd134e039417e82c7133e0d2c8248319186e10045ed5049802e005400983bf208b0ea42348956a0470c644188977193540861d484698f422412163c017002a004c1638469177534062b88ca50cde34027edc4b31bed11a623489c31fb61c5c4db4ffb8cc21e9c4814fdb802a004c00b82c70e861e944a74fa1842e3e82234c2c7006600d42348997079e0cb2634c24d0e0111a61638017002a004c634890908d23e1a406c75d175111a600b801500262eec10b835105fa0e4420f8989004e1e3c4b0896712be25ac6178c37180a2ccc3a7831b062e0f1c3a687df19661ffc43c883511763e3423480e501b2056440687830dce117c2448a051be20bb27c6c41306823cb60d487bc88d30d4410b82fd0f1e258461b8317078e0c6c1c888351e5a11a473dc0bd02b111a61a8878f12c21d3c01382fd186e0c5c1e389890e9a1ffc40e895f063625a448e8b33083e260c23489b31f1a03ac05d8fe51cf53e366178f8c88d330bc2348f8d8b124102234c98f131200dc0198017002a009c009895b01d617840608469120618e42d04f2d86a2085c17e878f12c230dc792c7ad062d31a66348f251e5a3e2e82689b2901b0bf44c1802711ce3fcc36687d9021603644064f2d98d23c947968f8b1f0f3e1c4db4f8b86a21e444af8b3312ce323c4b08c37176630bc39389a304aa0bf44c48983006600c4013874f1f16269c3178631090a41143ef8f8d0fee263c02781e70baa13740a289ab17be041c6ea8fe5164d3e2e39389a306a21e444af8b3312ce2d4417e8017002a004c2e485e11356248408983410e1e247c36484b31bae1edc3794f2d802e00540098f2d1f1624827c6c9891306009c31780e51f42121465982111cf216427c5c2fd06a218447ea89a70f5a2d5a7c1c413021e0d02796c37f1fb5341e3c88d070b713c9663482c70722005c00a801305f23cb44d987d51e4a1c9c4a44f2d86a20bf44c48983004e1e444b0895f12d22fdc599891d0f5e382c7028e8d078a1c6c4db874d20a93c96792871b136d3c961a882fd1312005c00a802700261e3c4b0896712be30bc5fb8c37191e2d4459987af0e9e0f1c3a6874319661f7c4a7904f0f021564387891f0d92239c792831b04221b9426989891306009c25884ad0fb2031c1a08fe520b53c96364886d16660bf44c1802701820c54373847b0fb2090c407833f05920a0a634c2c7002e00540098bbb8f42255a4d7c037006641222f7c3cb09571f9445343358f9631a2163c99b058e) (ReplayFast.packedGroup 6 0x268c0188037132e0b1c01980350bca34da34bc017002a004c4d18951058e267c03b89b70f2225ac3f889c3085610a44af8b3312ce323c4b08c2f006e26244c18027054e264c0bc85250ffe32cc42b8697068a0cfc0cd878506120c1c3f0847b0dce086c13082e709ba136429b8ba88d2f26244c98525004e01dc163899f136e005c00a8013134625443c8896b0fe2270c21482a7085605e43ef88dd10f2259c64782c1137e0bac4d3825d090a137426c8697133714dc2b0499380ee0b1c4cf89b7002e005400989a312a21e444b587f1138610a4153842b12be2ccc4b38c8f006e265c01980351b7a36c4241851f0e9a13744ab825d1b56264c195899b06f20c14490812d068136c600b80150026268c4a889c31b7a0b1c4cf8077136e1e444b587f1085610a44b38c8f1b6226fc4ad4dbd802e005400989a312a201dc3c8895f166625845fb89b7006e265c6ff89050f5e36ac4ab49bf9312009c6de87df10f200cc01a8037132e0cac4d18031058e267c16082eb04aa0e3c2f089bf039626ca6dec031058e267c0e881cd136617844c749bf806600d401b89970656268c16389891306009c65987df1752210443c82eb04aa09741c78127137e075c2c289aa9b63005c00a801313462544163899f00ee26dc3c8896b0fe2270c215895f166625845d98c2f1312260c01384850b2a16340ba87870aea15cc2c487ff067e07bc3f049c3806e265c0198035200d14e635085390abd26ee23c8b3a934700dc4cb8033006a0cac3cc803080eb071465840318026005400b8037132e00c418289051b56255c03b82c7133e00cc01a840100ea26cc195832d1f160e9c3d7897712f6308c3f887910856270c0e9902680eb00dc4cb8033006a0cb41d382c7133e10040098015002e00c418289051b56255c18383090f0a01dc4c48983004e01d43d7897712f624cc61187f10f22306c3dd87bd085610a44e182c50cba067c0e287cf0e1626ec59386c5123e1f742b586f7095a268a03ac037132e004c00a801700620c144828dab12ae18447ea89a70c3a240c00b8013002a0c1403a4dab806600d41ed832c93bb044c1a24031806226de1638401133d00c60188077806e265c1a489dc806300dc4cb82c7133e00cc00b8015002600d4018888f1126224444b8c2f17662d44457896b0f22270c195832d06f60df41d38909124210ac21482e705d2071c0e689bb0e16247c38b89b70d9201dc4c48983004e1bdc37a8541164e1f7c2438b9b041e1494784858c8063005c00a8013006222bc6118dab0f1e25426d5c9bb067d2e4e30e87ae80630cfc01889bb138500c63c58341020e00dc4cb82c7133e00cc0188017002a004c01a832b065a0e9c2158429038a37c40a3879512420e3c08981d304aa00944d98dbd134e005c00a80131866240c2b88b929a7715c430e858e937700dc4cb8033002e0054009803506560dec4848241137501d63d38904806f01d44d5803713660b1c63f899e87170eec18b81ed854610a203bcdbd12b501d600b801500260e2c4c780750bb62544163899f137e269c1a581ed0f2101d6163838b131e00dc03b811f00ea00cc0188147202217025aac5cf0b4907b6163899f080200dc4d985ab07160d2c70287bb183607b4163899f0696257c59982fd1c0e258461b8401006e26cc1c589891306009c7178b2701be3ac41dd831880ef004c00a801700ee255c163899f080200dc4d987bd0cc2404a0f6c5ab131e0bf44c48983002e005400985db12a21e44773895f166638143dd8c1b1c5d01de163899f080200dc03a81ed077e3e2c3d78d3b12f61fc403b49bf8b9e36f242ac85704390e2629f86f280ef00dc4d982c7133e0d2c21581cb085216ac1c5898f05fa0c3c4c180330062005c00a80270026041c0a381450bb617642e7838912a2268c4d382550f223b9c4b0895f023630dc5998823062e0cfc42a82a303de3c5410e4037858e267c0098015002e00dc4ab83bf0716263c03b80250baa0bf41a58989130600cc0188401137e0d040838147038a10ac457883106321eec60d8f8d017638ba4dfc3bf1312260c013888f11222fdc61b88af19360c5c66f842b0f7a1eec60d82ab0a4a05e4162819f16791cf63c482411c6d00de0098017002a01dc01280370cfa240c1c5898f16aa15c432e82c7133e10042ea82fd069626244c180270f421e744cd89bf07522f6c61b889b11ca39fc4738da707321b6414e873d1e3d00de163899f0716263c5aa8013002e005403b80250baa0bf41a58037006a1e843ce879f0b82266c4df8903020e15c480086cb20352e4e4c4898312c2257c4738b330f76306c19f8f8d0dde202c0fd885f048d20a63f88cba8bc720c444887f1062e0cfc12b8cde870b19bc3de4077858e267c2008017002a004c1c5898f172616ac2f685e3070a242441489a70ade0bf41a58077006a1c2c48f8241067e223c47386c91d91344e3378c3c99bf0efc2144ccf84263cfa610c791184210aa5c9c38b131e2e4c2f589a31052269c00b8015002625442b7868f05fa0b1c4cf834b1312260c200879112c2257c4b58bb31666313c3f8834120be04646698ccf085610a40eb8df11dd5333e163899f06961e444af8013002a005c4b08bf7186e2ccc5d9840112d61fc482f82fd06820464667904499a719dc25785b4999f0b1c4cf840105fa)) (q (ReplayFast.packedGroup 6 0x415e50a905581fa168a827c6e70f0a0c6a6ccc78d0faa287405b80b30f9229146cc904d98de1afa6ccc96117ee18443d88c071b3126063c38980a0973674552495d83222fbc0108102909b0fdc182895d109a0e62824c32707b30f5c1ec807e9dfb0b443328efd0ade069c2da854117993d265b58c4f1e9141162e6859e9d2b15f474a41818c1e1e9c0d7818102cd409e3b686830aad408e47286031f8a1ef429e81a3017a05bc168880110162c9c41d87e11e06056418588e69c37182c30181a302e6386a810c5711645406e2b585dd0d7940563e882f7089d404e73986990d36156c0bb8b3ca02318e4806500199521ebc7fec69318413f763dd8c1b006e0b145934fd58ad61f543634fa1806a0c1c3f04f9180da250c3a84f8b8dc23fda7c3c1bd024532062058b31067e1d546404921941a006c00e801912413cfe17e90149e530bf41a5833e9e3f3c7419f83410482044c52d4f1d95ce3ca454d4f1589ce2fba6f8c0b501621e6413b4b6381ae37c2009c01316c50fa600983e89dd7004c7ee4c0b8026302a023c013008d317e0098c5e8137004c04d409980260262022c01300890276009809c93eb004c4fa4049802601224e3c013138d194e00986529b9f004c6e74dc78026371a1f2c01307c901fe009807e9dab356c4574951830a059a49fc4851ad123fe1f0843903120ca203ac01307c2026404d87cb0f3e24fc4a8890306ea23fc03c879d0f6a37444a787a10c22114c14b81eb05761924105822d12b624542b880750d962ef247fc7cb07c21ed4009893f06ea23fc4a887cb07c2026404d8dcf1672114c6e8c7a108392ce60c681ea92a31e7c3e583e105ee1e844818905002623fc3da8dcf1cde255249fc01311fe1e7c48187cb07c2026404d893f05f20bdc3da8dcf0f3a2554193894f0cc208c43818de3123d24fe3e583e10f421074227490986a20bf43e2cdd10f1d1c561d085e983ee091a2c5c48708fe2ce2288c785017e1ee43dd86f30dea116c0fc82cd0f8901d600989150092010c23a8485129215ac27780750e4e242203ac4e70ba200942f489510bd624841b885dd12b624543c9895f189e259c5a88961176630bc4b48715127e15bc45480a500ea164467e80db01c614942c586cd0dce0aac65987e511a6242c288861d0e861c3448f8b8b096e13fc23545118026184404e88ff0d1e255c31a85f90f921ed43ce83e90a221594299458b807222a40528e4117361c3448f44eb8d92390476b84ea80eb17744ad891508fe121c2e880250bd225442f5892106e21e4c4af8c4f1666259c5a88c0512c22ecc2b780391152029403a858f01b6038c720870d123e1b2476b858a9d8316e429f85b68b1715bc3648b8b0e72038c06d847f090e15bc01c88a9014a1b9427581110b7216dc37881ab068913ae73b8b2704ce0a9c3ef40758bba256c48a847f090e174401285e912a217ac49083710f2625a4614895f189e259c5a88c050ade00e445480a50b1613ac386891f0d922e2c76a86e51dae2c9c03a823b1e1e099c3aa82e5054e1e043ef87c90c62255a03ac611007222a40528ec10fba1d3c08689570f9201d276bc23f1de61bd276ac1110b6e3b260cf813080eb16dc03a81309d831f743ef810d02f204c2720c215041e2cea38ac5d1004a17744ad856f0bd225442f58921007222a4052836901ca1c5448487911a4625845d98c370b2214847208915099a029445485eb124217a44a885d1004a17744ad871512121b7417e856f01ca0da4691879112c22ecc2c88521186e2d5c18d905d042601b445e8ef1091539062b78591042e38dc23f831b063e0c0c82e87e1055a1ffa38ac5eb124217744ad85e912a20da42e880250e421c543c98915123e258436482fd0ade239a71bc21106020c6a6f8c1130261319663285909b9b03945df4b25964a2dc26dec66f1c3936c646e8dab809a3b0c4cd84d8977f12145df899687770eec10c831e9a6f12cc2bb865f0b69270e2428eee937f25846178b688cc7013433149b7878626ce31187ae935719d43de49a7878e038418f49a38c3a35a24cfc4510efa11324c4c5771311265e10b8fa10f0a2da24c9c7570f75263e23d86cd0dcd262633785b693072f7c2b046978fea013a331c4ad09b10b1e2028b3c8397189c67e40778ade16e201bc19d033e1ef2019c0e51a7500c65fb88ac804f077c35f4015859a005200bc1f903de0c5a00ac2c10851004e7c38017002a004c34b89490e4e0b1c4cf8077136e005c00a801313462544018879112d61fc44e1842b0d2e25244df89ab12be2ccc4cb8429054e25a448e8c4f12c22ecc4c48983004e242401982e7134e264c69b898f0bd626cc0e5803710161ffc331851f1d8100de00b80150026268c4a880770f2225845d9895f1666313c163899f136e25ac3f889c3085610a415386971292265c4df89ab12120b9c01989a7132634dc2b78967180a00dc4c180270ff2207402880e90b221b9423f826904721f8269bc56f136e01dc163899f1312260c0138113038e33dc1a285b90a7e08e45d48e4108f926fe01882c7133e005c00a80130bb2174449081d31365265e4db8017002a004c018807706120d040858117131e17640124993802e005400989a312a200c403b879112d61fc44b08bb3136e0b1c4cf81d120be26cc2e88024806b0c242ba88e68067) (ReplayFast.packedGroup 6 0x2fdc68a8bb31b0e244a68ac3c316eb18c43d749139e9225ac3f8815d1aee1754514856f0c7a29146b38a4112be305468a81270d1e272405389871d5a3c8c3f287df1752211448981d70f760b145ba4f499ace2c745204f239392029c4af8c1517521d3c2018a350f761c0c3b18a389d5b05746b38a411a2a18f452281270d1e029c4c3883f1966075c1ab83c10f2225ac15387f1085d361e31784810b1935de6b38a41016e02cc6a788ed209934562028d67148234543de4d67816605742f68d9b016e413268ac15d012a024c04b86790cea28a44768a2d0baa41ea5d3c35706892dd61ab842c8be7035c08381468a234104245415d82ba02dc05a80b30a222e9a28bcca116ea28e2288c58302ba1a8c28b85ab1b3617cc2b7851118fb1e34520494587ea2f9a288c611139202dc05a80a7130e25844b38bb316a2163c2c6894514721e0468a87550a22239a4a2c6ed0e0e25120aec15d1aed2d161aa80e5077e0bf45a2908082bb28341ae863d148a057431786310f5a35fc3c8896b0fe2029c4c38c7d054e1f7c4e480a708023f742154d278a863c8a60acc4f1829244e4e480a70806101459341ad844e0cb20aec9130a2e15bc50685ab0c7a29142c180a7130e1f3c3ea8a41143a353c1b78d1f0be6348c4b0896b01b6038c5d98bf70b1a1ebc6038523055a1f943ef883b02ba06b47a489c9014e3c845938cd788061d8c3dd41ad822219e401b84050359244e3ea85171a26287228bc0b7016628a447685171482174c7d286bf0fa619746934517941a145c51a891306de287447680b7016a02cc3ea8ba78d863ab43c04913945218f452289c9014e02540498987012e244c32e867d145a18742b887911a4625845d9858d0f7211fc811491391da28a431e8a45016e02cc04a8093012e1afc2e88a21090a1e544b08bb3122628b430e8ecc922718f46c38a448a2f28346b38ba711da28a431e8a45139202dc05980a7012a024c4c380971226174435f865d0cfa28b430e85710f22348c4b080e317662fdc472858d17263f1430187b90f7a145c80f4913941a359c5d3908714421f545068d67174e024c04a809719ae28b450e863d148a1e444b48c2912c22fdc5d9868f1392029c4c387a70f46286451e8c0707f635d43af875d0c621ef43a590831225335e31e8a450ae218743c88d2312c2259c4af80e517662fdc6028a150b1a2e4c23a848108f20ab43758cd7041608ac508804d04d207ec0fc8850a10f23b4514863d148a272405b80b3014e02540498987012e1a8c36185d10cba19f45108a2d0c3a15c43c88d2312c2038c5d98bf711ca16345c98fc50c061ee43de8481203f0ab40d1853d203d359e4768a290c7a291405b80b3012a024c04b83a71ace1b0c33e8a2d1ad62e4a6b3c3a70c7a291404a809300e201bc04b8d670f2225845fb8b93145a1f543d383f0974f28341a4836906e228545d38a10a10b0f0421450838352067c098813501ae03940268a15142208ac196463d8f9218f2840c401169518f631e8d55816e02cc361865d1aa941ee05b80b320f61afa31ec63d0f6141ee33e8d4f1451307e1b48b5701ca307a83bc1c90d3541ce153842896b31e345ac86e6a0e3071c2154813930e029c3ff89c9102608ec3f04d3d986e2fdc1e38d3d063d204e4e480a7130e1ffc65987e110da0c041418812a0d7258447286030e621ee2799cf330abd41a62b78d84a0c700c42154fcf81ae04da7d2c5d30d453e6e4738da1911e2d2a6ccc2411b4135661808f9a9a9f356451c870320c6041c6ac80b3016202540498097146a25146cc878d12c230dc3de8fa50f0e0ccc0898c3d141a28740a6814706ea0dfc06b8d4f1f113e966ac8a350f1a257c4a28d991f9e28848318c4f0f7a1ee416881a71392029c6698b271392261c08b83391f49418e6ac8a390e063f3c5108d59147225146cc878d0f72257c6278fe30b7616dc76987830af628943de82d120c61c3c50850639ab21e344a28961185e167c51084af146a2724053898708ea1b9c10787dd1baa2c9a7e7cd591e931c3451c4d99816e02cc32e86650d7e28c26b1c14d029e033c0924d599ab21e344b3895f16a236646b187191441358e62789c9014e261c2598ca10b763d243c1857b0af21d843de86f7034e39dc6b14d99946a3f3c6cc861111f628c48318a449ab31e344af8b6b0cca28c40498095012e19bc51680b30cba02dc35f8639144a15bc31e8a450c2219dc33c89c9014e261c3c68d6912c211d45d98bf71ab2163c3d7817b0a460ab43ef8b270ec61be482bc2cd0f753f3e6cc8a310cca28d46cc8a310f1a257c627896716a225845d98c2f20d6283483486c91f9e1b9c82b8a310d92084410b8a1120e212cc3938a20a0e3313c4e480a7130e16d42dd86f71e9215ec2bc82cf0ec2305c3f081a7101536666cc86a2a0d728d43c6895f189e25845d98a3120d23f3c3c68969123a25846178c230d92272405380950126261c04b86e7055641ac516879f148a33b46cf874d1e42305c3b1806d0fbe238459381a7006e375c2af869ea0d71e344af8c4f12c21b244e480a7130e15dc1c28989176e239c2da82d1022204340f99002a0d302540498097144a15bc2da8d5908ea16343138613148a1e7c51650638cca272405389870f1a25a4611891d1b3e33b47908c170e9e1d343b18f311679))))) (q (q (q (ReplayFast.packedGroup 6 0x57451880b1141a0da4616896117ee02cc522874f1c16145c508874d0ffe3fcc10b8c3713920c6c47380d9135d02ce6f58a1d012e025404988fb1f12057428b812b01662862039c097012a024c47d8f8902ba145c0958a1900e61e84522407380e630b44b08c2f012e025404988fb1f12145c50882171736148c36480b1141a05745188969123a259c5a88bf71392029c4c38e0b0e9e3fcc4738cb300da0c0c3ec88e108b6263c37987611d36157c0e4866b0d3d01ce6168961185e025c04a809311f63e2428b8a11042e01bc5208b9b0a46259c6028b51016228341b486c91dae05740958c3712d637ac50e878708be0c5c18d83a7055a038406c881300e6331228bc06f1482145c6168961012e025404988fb1f120bfc38a86c911ce0574518895f11da02c45068c3706d232f48328b3311362724053840b13c22cc41a08dff0cc2381c3ab8cb7164e117c41b886f16b23e047df83a08e2b0574518806f148230b44af851711da02c45068961186e025c04a809311f63e241b48cbd20ca0bfc12a8b3311362724053840b13c22cc41a08dff0cc2381c593880b106e217c7c0871491db0574518866913c1145e0ae8a311432145c3348c6b0e1e28e228bc06f1482025c04a809311f63e240ae8a3101622834616896117ee145c522874f1c16257c59980a7130e1d343ef88ec944b1d8c3dd82cd1e4523b61b489c9014e0bf47c190528a2f37ac50e80b387aa37ac0398a1c816337ac50e8097012a024c47d8f890a2e23b417e8a25024e30b44b4891d12be2ccc4b08c37185e01bc520815d14622724053898706a23814058837f1422085c18d80e701be16244738f031046210408d81d51fca310c59340b180de290404b8095012623ec7c483511bd6287417e8c2d12be2ccc4b08c37016a02cc0588a290416085c5088277046e0cfc1a183f5020e11346f7814491db2894616895f189e057451886651da6305c19c856f02ba28c43328c2d12be313c4b089c9014e305c3dc88e70d921b2c77e4517812e025404988fb1f1201bc520835111da30b44af8b3312c230dc04b8095012623ec7c4806f148237ac50e80b5016602c417e8a290416085c5088277046e0cfc1a183f5020e11340a283a70a2d28a617e80b5016602c4484831b074e035c2268d51028923b60ae8a3111da173c514866500de2904616895f189e17945108ea90b06049c4b4891d1666258461b8097012a024c47d8f891bd628744e480a7130e0dfc508821705fa242418d817b1eae03ac40c881b0fb208e419f841108263d42476cc2d12be2ccc4b08c37012e025404988fb1f1201bc5208deb143a353c51488ed1a920bf4645837f1eba2842645c0b5016602c40a6814f020e145c6a5834091f701bc5208c8b0126025404b88fb148a05745188c970c2e28b43d188fb19c1325e5fb88fb148a057451887af0e861d343a783a7147a30b44af8969166624747468c97069233d40ae8a311c0a272405389871e722cc41828cb31c0e2ea264bcdeb143a057451880b5016602540498097089a0fd43de8c7d8cc2325a616c06f18f92d7e6b587ae92db1d3459e48fb9bd6287411ac3e100e723ec66e4071868630b4134406f8e161c8c5108b5f144a366c6f58a1d0dba05745188095012601c404b80731472365c80f8a290cca12cc4b685e7141a01bc00f80210942169c07b82351f1101be03780b501660254049837708aa343c22b406f8bce407c0498a39145205745188665144212cc50680971b360254038806f00e63e2408085a70942008c11ac235147202541298df71be2345a4b9c2fd12e525b639186dd1bd628745af8a251b2e366c037807312da168c7228c3b020125b6010896ca03f366c03780731b6617348228e31187612846ccc0210201365e6f587d114392d7e6cb901f1bd6287404a8093012e1f445af834906ee0e041c18f891422283417e82171b321fa45b68f2296bf02d40598b5f08a9407e6f58a1d016e02d43aa87d10f013e9615382ad085d3d26292851f0d413c8e36486f49d5b0db43c74deb82ba28c4678815d146202540498097148a1d0c51e8d81192f1e8c5164bfd88e2132a3d8c6651696346c663463d82f210aa0aec7b11e46290464b863d148a2ff450c815d1daa37aa0aecbfd14320c143d883f71e46290464b863d148a0ebc34780a7130e05745148791054e25844af8bf711362ccc603839b169614940b987e5108a30840cc81d68a2f035c18c80fd142905765fe8a190a2e057451280b7016617247564f2397fa286428b815d144a02dc05985df1d5b1afc6bfc65d13c1325e0ae8a25016602c41a4836f06c6283450a85e11a8d2ff664b851702ba289405b80b31afe28a42e48bfd0d7d35fe64b80950126025c3dc866f1aef1e9c5164d5590ce0baa64bc63d148a1e9451e89458eae325c51c49138aee19bc65047b19afe355428bc15d144a18e43d8415d8a2e057405b80b3012a024c04b856f0ae228a44768a2d0baa19f435f4517928a184428b46a3834e16da28bc63d148a244c50e815d0d4617b452085eb14421e344af8c4f0baa28a42c180b70faa258c32e8516928b057435185ed1482244c50e863d148a1f543c680b7016a02cc4b08bf70f5e0e9c3c0894508a51a8e4898a1d0faa1a8a6b3c56f1ad1244e31e8a4502ba35dc2ea85eb145228842b78f4912c2) (q (ReplayFast.packedGroup 6 0x2bca87cc07b00fa0fca87bc21706be09a26f8c7d51be143a68748f22a1eb08ac1b9832ea1e7072434d81a9026943c611f875b0de93f263ea8fc8a1df14b429886c6a1db169c06b8f6885a71e0416982af0e360bea875ccfd0b1a15c457050ab80fe429485550e997461e4a873c5312149112e2b5844aa1cb0c3442850e38b9e4152870c5cf21b603f42d185310ca60fa486fc229065d437608f8cb6a1b703f45aa4e4982a63922848d09115d1436626c804d14c1273643f8714820316944e68100a1af2b7c86acde915ad434e2628048a1a30efc21550cf838a25a448e869ea19b131438050cb87ca1ed2864c6530f69431e0f682e904d93c6e0e68f1aa18b036c51c50c38e862ad2860c8570ffd42fe3a18b04a17b007400c801b0049266e26c899b09b942ee03f849d0b3d371e6e3810300f208c285cc743159530ae1b8804d0f2a30ac09950b78e8629ea5c6c371009a2e3285ac5e11dfa168a859c32b065225bc7ef90a4a163016c0a650af845a1baa7bfc56f1b5920363af880c8a3b14747bf50ad8eae1b446c250ab81f20ca2854c61d0c11429e3be82baa14b0f7c1ee807ea14715c43098d22a14303ec03f509f88021bbc3dd4fa3877e22bc4bb8cdf0856326c1538fdd02f23e8a84ec35d06ae293284dca5d06de2ae27fac6c71fea1af259dc2b305250e761d0839d06160c341dc83b7167542665fb8c06980725943648c02a12f089c3755095875e0fec603842b0852188431190530fbe3f72849c96117ee0ed417f8f851a7d42463a18ae4a11f188c59e428f851e006a846c3511509422e3bd86c0a1131d5c573508787a60f4403f508388022aba840c3271a6a0cb283dc74315d141ce259866f15852f363dd8c1b1799414e156907283db0aa40f6504d86a60c1c11c9046a0930d241958e1080df01bc82443e980de0fa2605c06f1815317e0378c5e803701bc00d401980de006200ec06f0039194e03786529b9f01bc6e743e580de0f925b2c06f16c9015e037805680b301bc02c407f80de01fa813c2ad20e9407e2b78b22a01f15cc2ba8b2aa007086415683169fcf01bc322864100fd062e0c59008802703f40094cfb80de007467d4fa196d62ccc744878506853dae1208afc87b301bc1ec401380de402419580131ebb0ae40c983f09eaf0dd41944f5180de00747b54f4d8b8231460678122987f31445cd492d8962156c26d4421869a090436482170dce248c4968b6b166621ac4458f230dee0cfc1a18ed704ce0c5c18d8541034e0a94210817b175230fa77ec06f0c8e192c03f4eed80de006c00c801d12093bae48d866519da189c7028f210ec61a646cf87af164e147415687de9d13090437b44718a9a11c42854cb9836e32e273dc4c70ac6409a73bc18903d1390624284d29bef1d5c5474df183ce1b126f7c86d196537ae51e88e69b37182430181a51cf5365e3658b229aef0bdc22b4d51860a2c8a6a7c06f1f86373a090c12101310d1e2058305068d352e0ef86c09a93002453e4d438d5a1e02064c0c902b134e62e985be83fb07f41404d178cf21ef40d385bc99f322cc3de87b90c060b4429e8bcc99eb1d0c5474cf1860a29f2671c34b19c533be550821714c932e60698166996f01bc00c8eea990337e456a861d15dd313608f85c0988b01bc00d801d0032255a16fc2df008f01bc0234bfd860a32025abc41f201d29161b48b5682570c3c0954a4186aa4202510c2fd144128f63c28fa0947300b4720458b805a162a212c353084928d60209002946300fc73b4a21869e33e250ec0ab1dd928664dc8e88942b1b4467749c980823f9a4c3c5c91ec907fe15081fe92b315345fe494580de006c00c801d123d20ce037801b003200744ac423580de006400e801b138d08be07a80d482bb01bc62640478036011a049c62717f501be0498a2100de1c6451a40b7845e1baa05ac83311e9029e330869a812f0efc04ac34b1a71024e04980951481024e0498a1d02ba025c3c580b7016a1f5c622409782ba28c40498cf11439024e049809580de32e2049ccb7142a08d4520815d1462272405380950126261c04b8a450f1a25845fb8a39147a1d243a589450f761ee43348661145a1e9c50c8c7d9e72395a51cca4100de28d43818a3902ba28c43c68969123a25845fb89c9014e02540498987012e31f43dc87630f4628b430b87af0d360ab401b901298fb057451880950126025c63e4ceb8cc2185c34c4ce1976633f2662c3510631330606c831a996f32dc187815d025628640378a350e0628e466087571a8533060ae8a31012a024c04b8bb71aed32de037871b1469325e00f810099170bf48234c2d81ca0d3c18c4a298cd231aa508c0fd06f20caa506c4011e5126be83e893891f7081411844ab89560f32476c59501ae0cba409c3f719d51c56215842f05860baa28bc6e5063d038617e83428167043c09a40b181ae0e9c194407391ce23e2037cc2d12ce30144b08c37012e025404988fb1f1201bc5208deb014e261c0588a0d06d2145c508821700e61e0c3c38b59062e0c6c3f482ad0a46117c070806d100622f443f8489009a3d34502407380e628e404b8095012623ec7c485171422085c0ae8a31185a25845fb8c2f1392029c4c380b3148a382c3a7874d1fe61ffc38a83030fc2263c6604715930e029c0378a41012e025404988fb1f12) (ReplayFast.packedGroup 6 0x2c4c5758b0f152215bc67e86d105fe3ec28a0cadd154e29e452f8a9101ca0d9417f9030a267264c56c51298cb6450488fc19103260cb2780c04b1e02167411986390dd20fd438d8703228241fc20c51159536044c5254f018466012c38c8bee88772a6489c8d68887310e421d86c49cc72f4467e42338f4608ca6dacf01160531a61da83af14fd2f665548b11162e398c53d491f9542301c55a44358b7e139c29884a70b2e16fa218c60d00950b761708db48467012c5ec8fe70c86167431c853107ea10d4119848d0e521c448a4841906ee42944ba832f044a247a119c43505ba012c2988bd90b2e3f9c2508023052e1c9420c82f70fa21e6c61d8431046510d65ec843509ca012c29886430c720b742ce870d0e4e10648a490a5083a02843b99129065110d602585311f562f6423a86430c720b747f384a1004610d4899916e886b0a5c20c83f505ee2f9c21a870f18d10b7602585311f562f643218fe70c7211d405182e105ba0b6416a916f0e0210d420c87d11f8510d61fa9115223e3f0c105843497b31e7c5ec518d8f8e38c28b1c2f71abd45764958b4d1792259c3c68add19fa2baa5ecc3f517b211d4025853107de45748af8b81094e139c27491630e4616fc308916707ea1c343938be70aae00740d981bd1a320fd48908419225245440a6874314122a9456d8ae9060a407a8b1c04b0a62129c391804b0a62129c273915d0b7e11d4308916322cf2b7c5768d67162d458e025853105c2457416e870105aa0b64253847522be0fd43938781231a1f548b19166a31b4484308911f0fae082c31f807f057634444bb8c230f1e45d43dd836d223a1d0c53b404b8f46012a8c5c3d9065946261ae8a58a15b2d644f08aa080971e9c025491f929e264c48f402592b600944a78949215a247a025c79f009510d621a82baa2ff2b2c53b8b0d15d245fc52e514b93262a8c17f83b51f6d012e02587172295461e58a8b111b3a29ea8a5c04b0832455c8a550ad8ade42b28a5d14b083a028c6d786e907ea183c0c1907f0e0636bc30781510e3644968bb8e1312c2259c44d8b510f7637dc17e904b17864492825caa320962992294c52908de127a8c2ccb90c1d3c7678e8a6ca30742941965181954e2a4417f839aa2ff12cc777517d9e9626328a5c0a11b5e452a8bdd1770f1e2584611889b0f7645d46fb91791332276c50b8fa3155145e617f83a9073545de5898993161d45d655c8993156d012e3d3879f009533be6778a7ca29f45d43074df79bee2a32025d14f083a455c02551758306168a264c4df09912e1e3868b86a2a742fc586514f8142453a025c0a31b5e012c3074b878e02132623684c88097454c04f81830b46139c16a82dd05c2028c2c183f508ea17e420c804b0d1e177c2e4914d0faa14b435d84a1004211b40b3870102d60614395890f22421e344b0896717ee323c5a88f472262447c01682ab224a1d0c3a68aa5151e3dcc69f404b89ce0fd423a916f0f0244a43cb84350652452438791210f1a259c64787bd0f76447c1058277009601642e7910d0eae2b2c5c38ae8a2e72c543ab8b10a2e30de4194516f89ca14b42b6423384660aea8a9c7a722a545b658c834b157545ae3a18914a2a7454c8b581b9083945ae8a983ef0c1e45a60e0841c9eff12cc7bf51678e1a459a0c1c0d1030545965e188a10f114526004914914f9454e8a982e105aa457c3c087d10831454e8ae82dd05c21c0416a809f22be0fd48a99165229a2f641f7860f1396459e3939140a2cb11d43cf83ef22c21c9c4e58bd90c1d45868908e150f1e25846178c370f7644748968aa915262af44b28a7a9397128c25380211395454e8b291530831457e272852d094d454e32e915f22ba0b7417087010f3e0fd423a912122c20dcc193820b22a61e328b0cd1907ea11d48b051658832457c8ae82dd05c21c043cf809f07de183c8b1872706e6128c19480210305458e23a83f52242457c68c82e122c31cac2729129064e45441058b58a2bf0b5417090a5086a14b43c043f180f601f41f8515d89be11b4251515b844a0aea8a7c1c10372453c30751598e862c328abc65d1a89455684e878ea2a734644b08c2f0dce44743df5151960a264c583514f8f4636ba8a6c7d50f01452e0e081b90c1d45260958aa9228f2a848a2c7431549060e0c18166a2870024554514180122a8c4c98aa4a27f0bfc5e14c6598ca1e32082c14b029a0624082513d8da21bd289dcadb0da22b627b5cf6b14e144e654d856f153144de27384df0b7d44d6051913381421072883d10715ad44b668c912ca2632c1c5728b05158e44be2598a14a25b1b9c3a18a8f042e29da895c78d224144a621d84370f01449e1ba9008a24b2c544c98b10a2471eec88f911d005a1d0c51d89ff15723e8c547512196262c243a18b16a23f34643dd911d16b23d4e7a98b12a23b2c1c3ab8b04a23738543ca51198f1a2c3a88bc78d16110bee17d91158fae1e02889cb0b140e290c5888a7b1526108617e8420a2231d5c3df510f95da19945815109a2122b92886cafd0cca2b9a68ccd19160e1b44582510b95d6199458051098cca2bea883c62715f544163658b58a2070d8c7f6c2fd166d39de31c901b0bba15ac3ea8fa71cee1afa75ccfed10a2104475c510196560cfa87fc74d055a2cf287ec1b701a6049287dcb110c3a))) (q (q (ReplayFast.packedGroup 6 0x100480051db835e1b0a8ccc30506b646628ecca9f0cca2a6a1f9c2b707e5475e1a88f68a3ab42d41c751d395ce33dc52d4397860a0e5a164c39f07360b2414051d1877e2a523fecb91132906160c287fca39f2d4474451cd89663a228e5ca9b155e0fdc78e51c989661b446d6c3051b59471e0728c64a38b38fc51751c395c6189c56851c1a182086a8dfcc6502fa35a24e3d06d0f19092e11a824b138d46f61c7896ea377189c57e51b996622a828dbc9e1154546d6114832687df0fbc89040938f46024a8d9c401152946c6229844f06ea2ce28d7c1df1fa946b61da839ea34f170c06789f4a333102c59b5161848243a2856caaf19da2aca83dc183065933c617e8cf09e2b2ba457f8271182d024e3cf80929dd713243df4e778ede0bc48a640938efa024a69ac35b14ed2e06572907b15d927f677284610f7925d68908d190f1a259c6118c8f1e8e1ef43dc911d16b200b415591730e8627fc5528ae9161a2bfc7908d9f1cad1df632e87bd09cb1184264c40b15511186205914681a3053c4ba84610295024e049847501a214c478a8b810b3a46a47d584a1233216fc3868d192292460c105912116b2442485640d18126012c23a80d10faa0a5478284a10946183c03d85130a5a054465c8e771a6a1784264870f05f244848a6878d17ce259c5a891311dca1d0c2058aa4899313245548b1715da2984182840b0f1a282459a8b4a899327f43c68a0912c2259c4af89691136323c5998c291e8e1df214ac4e709ca1af2068c29501a2139c3868727226e3464890914920aa28243c6896112ce257c5a88b3320960c1420589e11cbe239c2d78f1c81a30a5423a8f050942183c03d851319721324387912101a21e344b0896712be25a444d8c8f16a22ccc6148f471dca3bac2e791310e8643665528ae9190a2bfa775c1511bb20be4289826f21f211341a4877da2fa1df2137cc75074e3bac20d8aa081a3448468c860f00f632e40a8807d0b46453c2e080d1013e06bc04c878d052625844b3889b16a244c45ac820b041209bc4cf83a71dd6106c5544eeb8e8646b2264cf050c1e054423a805b0992166c8a490d90bea44843c6896112ce257c4b4889b191e2ccc6148eeaa1b30dd44ba818102893bae7a385c70b9e12a4504917d0efa2b3c86c8a7a8efb451c26fc3050816106c5988e5f1f1a3c6460d83b91c0e00f459e44c98e563c148a785c1014213248a4905507de12965538aeb190a2c021f7c78d1412257c59984a507de2ff455444a597fa2a821f7cbfd22890a5623a84a30e1a1c9c89b91210f1a25844b38c2317662fdc5a89187052a00b44da910513790a5614a8743146627dc5828ad715ca3bac57d4295947627fc5748adb161a3bac57f40938096024c8d48475234e139c26f84e50e1a1c9c35f86bd17b21dd43be829504ca4584138874309d10a5625283ef00fa183c0c08557035e007c00c824f052a0b8a8d3d1a908ea3c1425084a30c1e01ec29683f102a232e469a8e770b361784895cd2f0e1e445e890878d12c2259c5fb889b16a244c48d78ee595522c447408b149a5f0e3c1948d2f12c244aa697cc2f234e102c88b8ee5162a29ec54986cb1a5d469e5508aa519de1b2c3735117913631a420d4e778c1e1afc0d7914e9a6b172461944e995420fec55a42658b4603dc82a8181234e39da049c47504ca34d427384e90e1a1c9c8908bd9229246c40498611222e2e02049d055012546c6504915512ce257c5a88b33209627a4205910d1e3a305c4c98afe812711d425283ef01260fc43078349213a43f419480f30302053269ac2651e0a1284251807b00fa14b429883f10c1e054469a870f22421e344b0896717ee226c5a89131235e2d5e5818abd16ae2bb28d7d1a30e861eb48d6c41b154934d6782860f08ea45243958d350b360cb410582310406007c0b380a1170e46b45f34d35a292453c2d1809f1a6a0bec1938be7041646b62058271154e4414550512395520fec55e42758eae35d2138caa507f62ae2132c4750fae44dc78284a1094601ec296853107e2183c65c85c10b8e166c25485cf235a1c3c26585530f0209c413a832722421e34891896b15522c0c55e8a6115261fc413251239a321e3484e896718462d444f491230f6e102c3798aa2a35b45241c78328a357085c54951a98c722e0288bc59d222d2f665548b1714f62af41ad83f717b1445e68c91a312ee249c61191170e861b9c589820b20921e3a8d3c0a11b5d3b965508b09156a2a2c8bc8ee50f19024e0498743234b2c2456b8ae5220e359a049cb131b8a2b6c0498afea347247c3d787431b89012e3d3804aa34319fc2ab519f8e2e1c8c25042d585b20b5415d519d86a22a2a8cdca7715963b0c52e51998e361c9c250519795d2199457f4ed99db22b927f6cb0d1fda29da8cac75f1431464e3c3834080971e8c025519180123f6e54f8a6514fa2a5c5518a9b149609043328fda9e2b165c78a514199da2a6a899c0091dd944a65538d3f152141fe1ad8b36886318fc03f404b8862012a7c3cadf0ade2bb2780d11f0cb510668998ada84672a9c54883b52281012e780804b00421e7c119849508da1ba4298861107ea11d438d87030e2e44a431f841920fe46442df85c70baa3e1a8c8d1771c2235ac21d8bd91a7e463e6fb8b30a0ff41fc852810306ea0c9a67ecadd154e) (ReplayFast.packedGroup 6 0x1df63cf87a70f4647a43d1877ca3d31974381871b23d147c68f887b8a4232a0c10b8a6aa4134824565520f88022aea906cc3d1569482e5578aad1a0a2932127c24f05c5482656d8b0d15d2481e2b78ca099eb2a2c67a8a92a40b085c53c520386ae0d6c53352018e862b7a8fcc743220d15262a485550f01479e5748a2114b9478667a8a8aa3a329d43ab8a76a377100455c51aba20a1d0c8d2519996262c1c547919914ed46a62a885550e0146968d58a7aa333085c4844c35986a26928cac7d512c546162008ab6a2ff035c632515d8f4e128a8a8cab5080245428a7c3cf224d452e2009125956a1d0c55c5049987a2ae20a1c32d02860c9a805cb1716222bb458a8acf0f1a1b448fc4f318c4e2b6a6e1cdc30dce2d648ae8add162e189c5804dc3a34a2c2a5f7ccc915d1280656c8aad19922b6a251c79f094527b64ed8a17154229942108aa292570c14825468789d24542251c0250e16370c01284a31a42012c3918725233e3c1403d85310d0e43e449587970bce17343cc8f3114021142495c5a312561f447228bef232124ae3d88251166d1ec60048a9f152a31fc54d46878e46467c39284750d0e1f441bb879b0b36179c2e6832b04161e8c4958aa916222b3c53d84c915da298458184b3060a1ec2495cd190d121b9c3a1892b119e45fa344d11d23711a1e298807b1e0a0fc4343859b0f320ca2343d00b0b4603dc7988b370d121a1c26589ec9e631e8c6ecd0ad1e2a27a43ab910c940328046ec860e9b87009425185df1f4e34848d4919f0f9e01ec29686bd0d8e19743d1879b02823fd4224914d0eaa3bac23087c09a57102c8a844a3804a348439184a29a431c5c0124bef9d422fbc30745478c1e1af42a38dae98d31ce453147b186b21ec25f7c6890d0e314426585c2966f46142e049658bda40ea424cb0514ea2adc4b28a8c817346ec5884093865a0c9c1be8102804b1e7c0498703004a14c430880930dd211d438c871b17de167431c80b9154e2c3c53c8b170012460c55d87d7980e25dc44882fa817318447f386390fae16ac14c85830bf231a420f82f7230600244cc89db142e2a5c5328aa9153e2a8c53e8e5306ce25844b3895f12d22fdc647891d0f5e382c74683a7057633c4294828b1c0a2cdc4828411017221246904cb98b7e12a450a4c698c2231a4004878d155225845fb822e98d31844196832b074e0d243c7896117ee1ebc5ec47d785321e344b0896712d22fdc647891d1e8e1f5c8c180091332276c54b8aa9153e2a8c54d87af19da305c33287631e62404a3ebc78d12c22fdc5ab8d11065a08ba2a9caad1ace2aba17dc2411b8508be3d78c6914fa326c54a416598d2474453e40258f3e024c3d181650e321c0c38d802523b611d417d914f0a52438c1178a0915462c445868ac914ea2bf452d878d08160c144b0896712be2fdc44d8c8f16663ce478c8ec316623e3460d855d232914a600491e11c2508be26f8757045d0bee17d91db093f1e344b38b512096127c15742fba3b60bec8fa8e1312ce308c5a8904b230e127c5868a8d0816452a24fce8109bd0bee504878d12ce257c6478b51166645fc8258e8115ce296c169c1131cbd0096049871b0e061c640b287a30dd200948ed84750a52127c03d851305a614b403e91e70cba183c0c18cb92092171c3c984cb0aa6259c0518b5105f6412c892800889bf2a948cc8a7685a719f43078151030632e461985c70baa12a41698aa7162629e45878a5f0eae1b44205830506b2368a169d0490f2625844b3895f12d2226c6478b51166630a47a3904b230e45f426f402581261c0c38d87a308ea47fc012878d12c2259c5d98b511a560b4c82540258f46024c381871b0e32127c296852902ca1f5c01291ff1c26259c5a8904b1c220944205860f02a245ea8ffcaa7162629e45878add15d60c146ce86d10ade3c9a3ebc7a301261c64381849f0a5a0594012849f0a521ba41f887d6a3fb2bf454f8275156547ee3bf8454a3f31d5c5d18b7aa3ef2a5c1fd8aaaa3eb178482a51f382f210ba695cb1515d22bfc0e58ada804b1f544b1865d0cfe00941788d2b2299009600d8019004947c63de91ef84e21d5c8ef51ed8aa2132a8f5c78d17323b0a8a7c67d0b92453c6d7854d0b7d4496294860f030632e42e0832b06ea17da7edcb3123661eea3ebc9e90cba41ec307429381ae0cb2128c65d13d108be3c6896716a22cc482540d381a601120b2c7a301261ba402584750142027c6d791410e321c0c38d84cb17c60a4c24e825102ca08bc8ed878d12ce323c5a8904b00124294893917f05a73a04157d10d236d08be34087d503be478c15786c10efe42942f0838d08a9059604f80930e361c0c3d180a11b5e450438c84cb17c61ba414982510ee60594307868122de0bec3eb878105a60adc1049081013200241178fda82cb027c128815102ca02641048b3b210244948ed840b1c2a1e3c8f0cba3209545de55391e122ed0a4e0508daf013e127c03e829304a2082404c81650c1e19748f4d1db23cf1e344b38b5113c2412a8f2caa9153e189c54c51e38faa324a8f0c3fb1575477e55183fb156d45060df9140a3b72a9c2059176a28306dc3074c938d02476c30742af8c1e324c0b281af00fe026422982af041121263318eb91092202a856d0ad1aea450454f51dd953e29f454a89e9077e)) (q (ReplayFast.packedGroup 6 0x1d3c58689bd13fe28ec8cc8fed078e1ce42098dd98ec23a6a6e1d0bf1c26259c5a88d190eae1d0c4e5c73914e5137e3d384df0f3e1e8c38d89cb162d137e38d879f0f4e1e8c26f4d8f8ad201fa6c4caa30eae2a9226fc4df1dc9360e07b85a699c72a646ba8aac83430c148bc8ce30342030c5954d6f86ba2922466c4b31ade23326bcc3511505356e182907e8cb703fc32d4d2f820e397a649c7e711c2324a0cfc1a9033d34ae1da82ff0731348636a8eb699fb0d9c1b88a48919708fc4654cfb824e046a0cfc19f0269324e26c84db0a3615825f1c1cd16792d5e31c91f487270edc1dc83931d8a395a4e5d1db09bf137c3c6497586b6299226fc96718462d4482589cb09be2c34182840b1f6e257c18289cb06b62ccc4b0889b08163c641dc897489bf367426f49cb94ea3a0453b4975946e27ec4dc8b0d0e920c147c68b31101a32ca171c2f105c51df656784b315d91afe1208d9d05fa2d4c82346b38f7a44344c991968cb73f9c2d345f589622caa223c6bd088e1afa2a9c3752155129e00c8cfa894715bc6b644318c7610c2249c5d51be1118620a8b56887718e42cf4439878a1eba21ac59f0b4e03f42fa42db845a462a14bcba910ee0bb213ac7571b0509be10683010476203a119ca711b3a2bfa0c2c74b1431060e60a8a1882a32c4453d8b17157a440c54941438ac610e2049c0230e161e7c0118151012614c43d187a7094611b43818435028618e4387826f030645220a1c70d094d00962df85d51b1d008e3cf8025012614c40c28025012614c401184a70e4e1e8c68c8151226e1e9c23a81430cb645246e1820b223d050e23a8023004a1e8c04986110a620544253913722ce050c3d3915f0c7e08cc03f8fc308c22f9a0a1c7a70f46050a119c7d5028710ec890404b95760efc54840238046024c29880250309008e3cf87a3004a1e9c69086e902a2024c025871b08ea18440a18553004614c4249863f00fe08cc1d390a50efa25dc611878d19f908ce17b87d508a60aec35b829705b63f0a0a1c531004211b42df81430c2211d4249863f0d661ac42ea827500fe3f0c1d390a50eaa1eec26487af1ad608ca249c5311e02124a13ac63f0d6a1acc7e3807e828709d40a18b11162a448c4c9427592ee308c3c69119154e2c4c13a8aba828718441178d11223e0cb40a181028f6329b45738ae9048244f23bec7af22cd10ee21d91668aa7459c8bb843b887635e42a9460d8d6e114a2cbc17b196514a61208a6a89232c4c6b38ada804b009404986390b2e054429887170e461c947d58ff10f461e9c6ec87d11c8a362c8c8446f8d922dea1f7c49f15f50096049859702a214c401283ef1f5616fa1f8c049008a1712012c0930c72190c23a83ef0f461e9c012848d2242402c3c6896716a244c43a68743232e25d21f7c49522b9061638b8723094d057e54b8a6915920bec55541518c1a024e025915d02a21e8c3cf852908de008c3d3860f0042060423684750e2e1c8c39281851396129c8af815f228201f45f1823109220fbc1f880930f610fbe38b87250e161f443be83770656035c1f749fda212127e3a18afe87df346477291471a56127c3a18ae915fe19941f7477da1f211443cc877c89231f3c64941858e1611bc01187a70c1e00840c0846d1fe212446978dd90e4a1c5c3e88e4513fa3a842d18799030a114422a82b700fd34be2ef9010978742e45634b879e622bfa5abc2f108a527f68528377202a254611883268efb30ec7728009228d17c63a18aa08a531e7c3d181510f4e1c2c38b865d13f9139e51d8f72893f480456d448f94da367457343ef8ade16444758c4f10a21ef419c8ed282cf1ee43ab904882a345743be879f0f461e9c025848f02a21c6489b870d0e4e27f424f910a82a311bc3cf80230f461e9c3078021030211b429481510e1e016c0b380a1228245bc5f1914904de0fbc1ba90b30be20532137cb571e2a44ac3de87432211060e852912707dd059e0b380790462139c8a441518f3e183c0a881810e56060c8a08be32242402c3c689fd222e2584886889b08c209bc4c98cf1154a2f0c547418392a2060c4e585a320ce44842fa900b0f1a259c5a891310e863c5417c8d888a5311bc3d187a70c1e11b401086e9092a1c0c38d849309ce45045f1849f23fd139e4a8907a892700242948aa6891f4574010846f0efa060480884e70efa4574010846f03021e7c247860f02a2008c3d187a708da012c24980a1013e45045f18d5b0e1e422c697915f0d861dd41268b869a5f404401184750b36178469791bd07d944ae27487432245422e808847523c6484c2ac852d22be42942f091210f1a259c647919b235629cc5638ec314b1356e30781510f3e445c8f1852d1ab5404684586be9ab71cac307815f00fe0bd43cf912102a21f549098455214a0d2467a8d5b20162274230913f228a1a22249c60f02a21e7c3d3818108ea25440c181671396484c8088079216a44aa247d15d08de1df4010846d242a012c8ae8021004611bc3be87a30f4e1ba4247849509261c0c38d879f0c1e05440c0917b013e057c14b807f23fe47a41d3878d12c2259c44d8b510836412a8f4c2bb214e47a28bdc15112a2060c909832d22ee446c70a896722f62d448fb827123de477c446840b153548562e385bf2282175409152138faa114c8f4c77f0d85) (ReplayFast.packedGroup 6 0x332c205821b8e963fe20c0c7a309be346406e87270bf206045218b11162a2b3c8b9878d12c2259c4048b5113e228544c982cd0a7e2724256886f11aa332c2058e128303086c3d184df01ba06043c642f587ae46d20c0cd19030109ce54783b51549060601185f90f4e0bd40c0874312c22fdc2c18727147627fc4de8b0d15962a3c3a784fb05f22ae4842910283033f9c32d807f0e86169c07e896b0fe21d3c0c082e505f22ae4138909b1b8a10a20c0c5a701fa035c6c1865d0e4e095424f822304e60c944a785050a6606043bd845721360e4a17ac72700461e9c2fc829905ea23b43a184fb92ce2d444b08bf7147627fc4de8b0d15962a94547874d144a13ec4b08bf71a7e184417f83b50e9a26f44ff8a3b113630dc2c1868f0e7e440c7b9877b1572312c0b9834906d20e6c52e83f5207d23b614c82290e86127e4b38b5112c22fdc51d89ff137a2c34552874d144a23b424f86690cd63ce459e48ed95962c344b38b5104aa2d5c31c80590b4e167c06b85c915d212cc62a823704ee0d241b983928e7f26f44ff8a3b12ce2d444b08bf70b061974347910315721f548a686bd0eaa17245bd8ae889f7127c334866b21150e4e4b587f112d230a451d89ff137a2c348dd8ab914ba1d3460d901503523b2210dc7a309be346406e87270bf2086c4da8a3313ee2c1488e8ac7160e2c2c56b878d12c2259c5fb880916a227c450a888d13260b3429f84ad03562724408886f11aa189c3d7874b0e920e4c27d873e8437137c3d18d1901ba1c9c2fc87a70f1a259c10d8b51138a281c5218b11162a2b3c56f8aa913e228544c984d5090a1d143a388ec8437346412a896112ce37a45d98c8f16ea25846f4874d12ce2d445fb8bb3061e086c89b849f0cd219ac79c874317fe28ec4ff91411619086e3a1868f1bd2346456584d504160aac10d4b75a2921d0c3138a8f0e9e307a476c2cd03de14fc7f7915b0d21086e1878d1904aa25844768de90c622584617874d12ce2d4444d87430f5a28ec4de8b0d15962a9465987ff16ea28945b4886d10ae3efc10d830b073123b65fb8bb30e8634448d18acb15b60dcc24288eca2b73c248df4c1f8e861d343d68a3b137a2b2c56d84850c62307c3ef87f711ba013c4cd5149985e2ecc5fb87430f5e2b2c56d8a8f16d2121418a8594a283289472acba91ca944de4b08bf723ca1ebc3a6896117662a5c54c8a9f1332276c50b8aa3090a42142ca817b204d44ae3ea890ea2330dfc0f38456a22f2a8c6038ab6a2071b241b18c9b0e9a1e3c7b989670c7a2d443db81ab08061bcc5bd853f102125564ad862712a903763cf80dd09be27e65848b170f4627e285bc0e3026142ce4bb8fa304cb100c13244b98ec212e4379428b8516456a855c9e1153d422e7058b3ca10b25844b38bf70e9a2d443a78a251d6d41ee05580ad0859419e8c287bc9ea300647a85061841e09b2824c76b05e210546a18452a02b1eec3b18b2717521f7c43b82eb20c1402e4b4891d03a63d227f6c8e90ea50b0e77987bb05860b341334509812614227e0c55f0d413cc608381309d6f19a43358b270fbe18b41e187ae81bb1e8c06e423f847e1d8c7914e9b92d637d63f890529b87090413545098a12330e31d85328c7b25ac3f8896117ee0f0c31e87ae97cb010401f86f696eb1b244b08c2f0e9a259c5a88a2518ba2fdc5d987b703563c8c379803f0a7e3adc40848fb85f62ad2248c763127510ee1749084858f0f1c5ba40dd89be1cac6e18cc3160e037416384910f3e10ec58a449194ee1e3c1b88be514b910ee58687b90ec631ac4de89ff147613344b48c23123a1d3c011843b15fe367c3a6806d0fbe2384593855f006e1a7a21dc5dd08750b1e53b8b0d160e34643cf82c6890f0ac447d42c78f1a2b6c58a87bd07ea1ee43b18c6b137a27fc51d830f12c2257c4b48c2317ee313c48e874f0e9a099455c82c715fe1f54243834906e229742f581e71faa114431d90a4890f28ec4ff89bd18d61ef43dc876317ee1d3c3a6826515723a6c5748ed30672407a163c6271b3e3e5481387ae84cb345416340dd99862c3426f8b071b863464395879f0f1a258458a8a7701ba0d6c32e826515fe1994574896716a229dc243849084cb177431c82652021124653b85cb12be2ccc4b38b5104821bdc6fa8344890f1edc39c40dd86b62b6c3a6896716a22894602874f17ee2ecc4de89ff147617e42488ab9090e306c75b8ae91d362bfc33580dd0122083c11d887f1f813ade33c8b271cae1f7a74dc74f1d6d037633580dc890f2b6c3a78bf7176626f44ff8a3b0f6e121c74d8e578c6241743d7449195b6259c5a88a2512be2ccc3a78bf7176626f44ff8a3b0bf234542438c1b0482413437b83450b6606a472b448795b626f44ff8a3b0f6e1bcc74d8fef090e18bc2484cc389be330c58287430f3e2c42661cf3119861e7c85b4fc78a7e16b423284ba9e63137c6618a7297cb008c5f2426584ca167a661ccc31b393c063ea844b83ce112a762c56b0ba21af26e1c79f1b85384e3a38ff88e7f3fe439f4dc389be370c5888b0b14f645cc549836722c1370e26f8dc31c253ade2fc85ab1d6e1d5474d4eb78faa15ac2e8867d1f8610c435e4e9b8f1e259c5a8896117661ee43798f0f0f7614fc0d58e5781ba2042709ca77151e0d9c3c7896716a225846178b071a32)))) (q (q (ReplayFast.packedGroup 6 0x2e685692390f3e1fcc5738ad915fa2a8c3c1865d061e02e458890851a8234fc3948977159223bc63981cb099e16d23f9c6d122be1b24391879f0cba1c5c585910722de0ed43f951e7962a0ed48f35239a15a19746bf91390e46459c71e88f8a46f006400e92369293006400e801b129148de00d895aa46b0fe48bc523381ce163a811c57120451fee3af87faa25b1a3c09550e186f24382854c571215144061a08119022e44027cace3f1f29408e0159022a02738fc8094fdd815a3f7281cc6dd22590a5e05682969a9f00b481c4025898a00926a1c7d51a9d1abe3578d429f4309047d04ec98d5e3b22878c6d121e1336e1798cda84df1b5413751ad85fe46b26acc3671ab139b63e58e6ca2db0c3c8b6495d8b3a2572217c0ab015a10ba918c6c9138d1d6e3ad8245227948be05e82c89e6f0c6479b88809a3b2c1c5658d1d14ed37b66f68ad09f1f2d4c6ce4031980e00c47c751fda3fa2bfa8e7c2fb14e1368e54c8ad915a2294490e8abf14d614a408984b3068e368c4498783239d339e2bd8ce6a45b19946f1522b8eae3c9a914c20b065d3396182835519c9489e4488fa2a44b15bc6e6c3651b993bae2598eeaa4470c147ff82faa44322d47d146db8db63e8a900c30511ce223c52051fb86962f6a8d1c2b900fd2d3e3c38b4f065146463a1915f8f462a9286cc6c9090a40da86bce1d156d1e5e3cb8aa0a17f323c26e50ad8f3e139235fc3530d7d42160048aa2a06f3ec42c64f279e4e2dea0d0c3f703413c5631c85df0b3d3bae1208da29dcb00648c84eaba2122782272c7a309c9034607e837d0bce03426e2cd331261368e668811306b23aac4804c618f9e1c8c392805b0706079c2f6814d0d8a358c0de91fa986712147fc4b81890a0ca419380d7041631823cbca9b15322a5c54f91e51b45139606e8717217e3b94272809301ba1f3c3e887970e2e34643928dc50b3e18445c08f150eae42b25c0cff10952468c4bb8933142a2e02272c0dd0e2e42fc61984e501ba40dc5548b1522e642148878eeaa10b17345b08ff10f36041c2548349142a24e444b8e5ea06f037438b872509ca30cc3448d19206e436406e87170e861a2281bc5cd1fe212a43a18aa50012362c5c04c3381ba1c5c85f84e518663b946e2c0dd0e2e1c8c86b8d1922be25dc493893318822f9481b8dc5159647dc4c94dc58e862a9451d8dc515fe09c48425037960e13a44c94c3389ca037438b8d190e4a1c8c6198aa915be2b3c8b99037221e41a4576503795be2b3c585848514f63fe47188a609867037438b868901ba1c8c85c80dd0e2e1c9427287231866435424285ab0e862a9453b8edb1ff301342058359206d30ce6198bc31a323fe4572911d221241a27fcc74315d22bfc8bb8da38cca2cfa619cad515a2485c67644e581ba1394343c6390bbe151e049859e89cb037438b90bf0a8e037438b8d190e4a1c8c2728d3909521a1c5548a7b23b62af2343c6871a321d0c5c0caa514ee476c55c44e589ca2e022a3c0dd0e2e42fc90080dd0e2e151c39287231702174c81e8d3918661e6c67884a9020e0d246d19221162a2b7c53d8ff9152548866788da321aa48849118a6915963fe45404da39a322a84539911d0816368a911c485225948864918b6b1666397c825521f8042048a900c0dd2402151e31c85df1f72168c81d859f1d42151a900c0dd0e4a1c5c39190bf09cb1394900521d88162a62900cd190f76485c90c8d890eae15bc259920114ed486e3ab8ae8a4331d5c56552178eae2b6a85fcb0d217e2c4215ac2b50572114a5e8cbd119e548562b490a4a4270d345485201860a3c9c7444ecf9d9e2baa8ffcb0d15720bec53b51ef86ae2ae28f4ca8b0d922a328f1c2fb161d476e17d8b531d1146ae54c85291bfd0f5e7c483b51dd90a261eb8288a10b1b2431387af12ee249c3a68971113223bc2428b690b1a16543a787870ae60e6c1cc816f03e242128cdc36712f9465e51b873f143d464600d801d122945be8b78ac6a2f71bdc19d8850a2ef2e1c58a516f960a2b5c9038ae4a2cf2a8c54d8a97227232828b0ca73156a0bec550515fa346441c3a18b8691f723ec539515d833e0134175515b83ca1b0a4c5c7871315452608e80449f8f19ac16687e7118a3f1c873c33711cd094e16b820704a5422e86d908b21ce449a8a0c7a7237118d6036890d0c6944de1a88ccca207292c5268c0714c1439631d85650d79429e06080eaa13715d407445a1993618442d0508b8bca4152842ccb3207f39e487287d8a02b1d548a642898512089485340958dce2ebc04a4ff985fa1b2410b834d1b3a360c4984f3785fe2142764c2f10ed6350a755c89706891cf6182873c9cdb0f8c3da4e13803a39b26f4d087082a114a6c1cc2f186e3aac4734103803e040a494c7db01ca24a44b04cdb86e608a413b40dd8f3e037263ec31318c9307e1d4836308512dd654f82ff151127e605780ab0d41272637385230ea5037606e87a30f4e1ee43de88ed881636223bdc1790e291cfe05780a9144e12cc26d465b8966331a284c3130b2113ee3a78c7c89bf18c479b449f85f20dcc3ea90a5089d0e4e2b4850881bb137c06e89f8830316542c680e719b5037626f80dd0e4e17e43d18d19030228cc582911d158e2c1c585878d12c2259c4048b5113e228544c982cd0a7e2724256886f11aa) (q (ReplayFast.packedGroup 6 0x1ee43aa870099db42f4386870f12923d446768c1705a219943c68969123a259c6478c230032006c00e88a9014a00e463f8e050e9e4a267398d9f1e2238a44178ba8a1ff1a3c00c801b003a22a4052803912aa1ef470284110f1a25844b48c2317ee24746cf87af1d1a43fa91cc70b017142a69558b02a06b1c2c91c8b030f4a27a43d192b2a04716942988db2984f17446134feb88fe408c3dc4efb874e2e4a3e3c5cd06fa062c07e92b90296053c3e3903499731e3c3dc89670cba2d4465c4b418f0e0da418c418d8d7a1b140c681e88e6b0bf45998851226e0cfc2bf857d1fd50bd61b982f48a232fdc5d9857117261634156817b0a4632cc3f2806d103e22f44a187350a2203a41888b411df6239a288c00d017e144239acbb30ae2163429188e5090a11e43a88b4101d202fc05e88e70e6a42a25a0cbb30b1a148c5a092890fb14ae62f3818b163e436c82a85310cad4ade2ef8fa6a56b09ec1cc4cf3875a33ca959c66115f14ac655487a715f1338667088f8a55f241c4bb86030c0a3e548f652ad8f861ed2955cabd1b022be2954cad5165a1632953cae30ade2b526edcddb21a62b42952c7a71fb546ce20591b2a5472bc457c874315e927464e88ae0a54334ec2c8929f959e1214585529d88022ac26edd0d31bb54a6e55e861d15594a6605a8136a52f3f4c63680a118a1311e17e8c46a3db1ebc28c8171204d39563168e548247170c2df81bf024532ee8f68c50988f0ea46238cbaa52b06fc62852918b9a4a42949d1850f7546d68da807e9fa717347e95291819e4a447e9cfd316c14a462e6812323db02840df8c6d1fe1048e62881230b46008432884a0819f169408080cf00422d848f685c2a4ab179c92a5221895a12c459446198c324882947cc8115f22c0c3098adea51b0d44945c2fd20413bee8198efaa5133fcc1808751250f1b6447346db877e1b6a5f1c42908560b9c5f14c8795be2bb457c8613190d4a163c68ba318a94a0e66d807ea1a715c42b78ae09983429486f807e8aab0da41818cc08a97152c2aa86c4831703fc1be85e70316053a08ec11d21a61c02940c5c1023e3bb22f1c3bf0802326c7d185e312f535ee3e4901a833b06746bd526da4da2b7293fc35514bd49f60ad82c8a133184484c4e2d8e122ad20ccc19902da38b293dc7490e961ffa4a7c01d0032006c4a7527983ae10b293bc8d90b71398673080e8a4eb473c57e4eed80323bb2918c15b03e20e7a126c3052461081e103824c925f1d54497527186a249c2760c7ff19661f8476081171fc949ce1158379064d0cee19d85b8a4e30bf480f4077808200f403b89ea9dc3035c77085949d832ea43ec81171d8149be2428c64a4db2b342428b08965b2b545968afaa4d72c745565269953e0fdc559433b86761bda333c66720f133ce1d587de8337189c2b7896112be25a46118bb3189e24746cf8cf31c3e3b4c7b086990d3614dc0cd81291439335666a8a5ea4cf04d4505414188a6050422752658e1a037288dc9612235498e5858c59162135be8b68b19152114861a88d6e8a37148428d8698a4c32c543658b0a98af2b3c5768c571615497e54b8aa108de2a6a92ec6e509a5496e571846f15f53ebe2f08faea4b3496454951cd961a2ba456591cd14ed2e665cc84dc87e711441f98454a4b32aa48bc8abc8d130efc3444dc58d920bf474482171b89495e3649242a4ab03d42d24b1f8bce024c58f52538bce40ba921cdc70f0e1092424c849154548de6e384b30f06334290cc9150d92371e259824106b2044c4d78e8892df371c4b74f3f88022af2776c01d003601126d1c2fd15150e4e2598f3e84a3486456440b9894a02e433e87a7215902e639184a50f9e1e9c05c90ad04a2490c32e867f0d020ddc38b8da315362a8c54c8a971dda2a8436483931b1241a2912c9211ea23b9485e8949246e48947c452439b4629f28acc2ef1bd1358e1c18d62985b0bf461650b9806e10aa344c2fd06963a4a252c7230f4612943d390ad0cba490c3e8879f0e4a38c438b9253249e1a248ac8689248242e43a18485154a3fe453b525395be2c445548a7b16162b3c6198a60a4a3485c56c524f95b2378c56d524d937a27fc51d8b3ca49726d44fb8a331679011602480450b8d49261a787e8a48f387455151cf953e473c559524596223c4c58552438f4e09428fcc23315f945de3d791f922ed490652e874314b1419e0b39066a47f0d0472f91b2a47b0d2c1a98a62999b0d2c6664e939d261eba7d8cfb1194523ce47788b50b1a0c2418388f2a47345cc91c523b82323b4a631c56f18c548e660e8abc894b1e2c3d384a487fb0ff451a508585fa0d2c8428d10991729ac1af8529191548860e7869aa3cf010401e803f2009435e25b84889a230bf4200834b24410e4e1788ec908ae0e4c8524a21a14a115a3cbc353208d129625290ad0cba46dc3cf8da30e2e1c8c3cb425184a242b2267cbb317ee239c6888b4e8397206407440b9a15a02e491c81cb15461b448af41cb8d02197486b879f03962c441da8ae715b2197451041cb8f3e1b440e584cf0f46479a6b1c1e70bda358a86bc65d21ae197436887a304e21ef2842d09f208d28862678a2114b5368e6bf90ac9a83044c52744cf83ce0e0c2f68723099d1fce38b8ad683971c8c0e581e7070617b4267c72500b6358a0e5c7251b45) (ReplayFast.packedGroup 6 0xfc429f87850da61f9c1a187e1122e02ec69d8d231207189c33d43158086129c3c6896716a2006c00e8019115200e448187bb0f7a264c60d8763129e202c33a8314920701147a8801d00360064454803904821044209853f1015233602184a7008a3d443c6895f1666259c5a8801d0036006445480a500720d6c120853f119a1e1417e830506120c1c39c8f89120a1d8c8a7892112061f844058413021e0d12481c01d0032006c4668043094e01147a882410f1a259c5a887850dee012465b84ad096e25245c190bc8a7f31ac3b0853f0df123360228f510086129c3c6896716a236744a7801d0032006c83f840b0f4a2412355c7870f061ce43db907e87e3257c599824106b6259c5a886f50f0a0d0c19f81a70da61be47878c4f180a23340898117146a1f647af88ca83df1b2459140758a321822022c0451066100403a410586c63e8a03ac043094e01144198075188a1eec38789450ec644cc4af8c1b0f7a25ac3f88b3312c2226c5fb8047003a006c00c88a9014a00e41ab8105120a0c141d790951f1a10ac1cd881103de0662082c105046b1e944a741ef989e2ccc5a581130f0e0c241838a350b71041608289930e1e2512082c04512a901d6022883308021c3c4a289930209011e0228047187a20ca023c65d0cca3bb485e4045803a006c00c83f11c2607bc4828ffb003a006c00c804503de24145d58915079e011c1f88e130086129c03a8c4506e61ef487f83f51b7e07ac63a41ef80860fc47098019003a006c598840b0eaa2fac481823501b9011e1f88e130086129c00c801d0036011403a8c450e4e25240f789051662102c3aa804717d63b9448182350046364a0f7c0450e4e252400c801d003601d462283f11c26010c2538bab229e07bc48a40458086129c7c483511f120fc47098043094e007400d80190f2225844af8bf71666011448182fd0d563e0c5dd4c038eaa1d025ddc01d0036006445480a500721e7c3d387a3188a24144a787fb16611aae7c483f11c26010c253879112be0bf400c801b003a01144818b330f4e3e34355840b12091aae02184a70f22257c599833f0682258400e801b003222a401c87bb182e306c3aa8e2f046a031c4a286ef11cd01161f88e130086129c3c8895f1666107c00e801b003200e42fc866117d61a2c3dc82d105fa3e344f08905008a2eec3308969123a25845fb86171c1613ae7468a1d0d35011602184a70f22257c627801b003a00646b2804521790fc600d801d0032300c85e84eb07e217244ad87271292010c253870f128a095445480a50f1a25846178bb301ba1c6c51689150ae21b2424288e716d24a34155858d237e0c1c30d91c089d713ac38d8ee489d7300c85e867d145a1f5439389490086129c00e801b003213ac2ea85c90d5624844ad84850ae2471c7c4912b1a1e2f72275cc0309d642f2929cb3108d1490e6e787b4a44b0bf41a88b22a4331f343da4c038e4e1c3c601513380861e342534c039292010c2538945180628b46d2c8f71225300e0218949128a12cc253878d12ce2d4450a87a3129d27d617f8c0292df369437c43fd86860d14184830707f913ae00e8019003627d2021c0430e462522021c04325750f5e92187830849010e02188330032006c00e83d7256642f427589210e4a3d4492b913289d70f5c0218833003a006c00c85e713ea42f427587cf18fe384a275c70b128a1b2400c801b003a0f5c2f389f5217a1c2c4a284b3008620cc20092530e263d447c482411d122d4c79443d78036007400c895b0e1602e451685710e2e24544a286c90e4a3d44021883307ae255c3d0922312090f5e2b8883306a61b24242801d0036006445480a50072187460e858d21b21d843a688eb11e223bc1848b6b180a25dc61e8e891a2a19d425684ea820b1e744a74043803a006c00c87251ea21f440218f8906ee1c2c39187171292245408290bd1a5a4acc4b74105928a1b24120801d003600642598c55126e23644898903017239144908dc70f0e3342021c3d724321e9c5168723020a42f433792bb217a252400d801d0032256c18780430dba48946b18e130c262cfc89941058e46252400d801d003248644ad83d70f4e28b42b88f51061e010c65b8717122a373449083830bb6041295ec241069a0bf408992371a36038290ccf5105fa1f4400e801b00324acc72290bd12421c8c4a4870b0e2e48644a251338e1625121ebcf51069a0bf418787d10036007400c890508164af49598e45217a24844b98113111e225461b88d91312240c3cf8c4507ae0c6406b92b722654af600d801d00322414385801b003a00644ad840b1ea20d3417e894501720904516833f0ae2223c71986c925771c5c77252b38b9a27d236dc40106960bf436d52ab81f6078c0a34e558ad613ba676c5790dae239a4aac4011065011e3c6896716a2006c00e8019008e33b445480a5007238144aa862b1ca9011e512804699db1d84023c04712892556702801b003a00643c68969123a259c5a8896117ee029401c87430f5e253c1568047128a28948098661062b1e8c48141ef8f1a257c599896117ee2ecc617868f0032006c00e88a9014a00e44ad8955090a1d343d78d690b2a0ab41d387870ae615d406b817b0b1232cc10583150fb23e240f7832f06920dcc8238832808f006400d801d0092011c67680450cba))) (q (q (ReplayFast.packedGroup 6 0x397a5fecb4714dd2fa63ce921697770f8490c479794d614a43cb476ba4ee22da076c135026e02ec07647698ed21dac00c4b89860a3ffc6ff47718ee22e225d7c1c100312e0e07d81930b45052e2f3837d01fa052a058c91b123223bc5fb92a101622e4a189c92711de22d45b483130b252dfe17e924896a72cc454f49bb8ae234ec2c68d8701c6036c4dd4b1b92c2259c5fb874d16a21ebc512874f211d10363b1840d0f752c663ea915a88e31e8c23887408da71b4c73e40278d0a009a51ecefd2175256e07f864b0b45255e3308ad492ab1984562494f95f619845784949882e00622fbc07f0caa0bcc88c409b8b8e170426185f68133026404d409d86e636fc85291b48137027404d8018922b421c20b8452920b039410b834d05fa1fa45d789968edb1dbc3b680188e5f19bc57c46ab848237222faca5314da2b045688dcd15c90cde1828a9a864317747a141ef866e17d40f78ab10f461e9c55c8a9523660c144c98ab70e06365c55a41ef83de2af43ce87a123660c84555870d22e90c860f78abd0f4246cc3ce9175066e1e440f78abd0f422a5418291b30f3a2ae43978aaf066e286c4ef896712be323c5998fdb1f1a27a45fe8c1b17d6397c3af865d09522acc08385c10baa2934387804314cd07be19b8a1b13be1eac3558ab90f4a2a548d9830503de2aac19089050dda39ac3878a67047a3e345e641ef92921aac55c87a5152a0c148d985f5066e41fc533871b03de2ad2355c743156a1aac38c8aaa8d570cdc3d58703064117d619b85f5152a1e843d38ab10e5e1e9455c8abd0d562aac190870321851aae55786ab122a25263868ab6922b1d5c65c4905866e2dfa2fac7870e5e2abc19b8a1b13be2674205890512ce257c6478b331662278460d8e6b1cbe3e34703865d020e031c717880b0b8e170409384a9122a2aac2fa870f14ce08e402687e108be13622fac5f50f3a45d248ac6ab0e1a2ac43d19174920b0cdc3c8472f866e1cbc55887a7152a24145be85af966627842d78e5e920b1cbc55887a7152a0c148d987a3157224144c988e7156e1b2c3818ab48e5f15dc48288e51436277c4ce866f122a0e443d28ab9070a375444285b30eba202c397830706121f8427c8e1a920b0cdc5e748cd97d2397a080c4cb18da00840804337a4062c6484e833701fa284411490b5119a2af43d0879f21c2388454a48cd9632427419b80fd2406284411490b515660d2480483a7119a2ac430b8b5e919b23349014337a4062ab44828abd066e23363d187a723662ae43a18ab50e1245d219bcaad120a2af455883370ae24a6c555878d1ad225842428bf711992416901879d0f421e7c55c8a95156224141828571138d251607e89218bc23d9219bcab1066e2af43d091b30f422a543ce8385155e278432e866122ea14545594337a40642743908ab515621d0c55c87a523661c3419b4915a3660e12482c6d10d9638b455b48cd97262ad41d38b1a866f2a5455b8a1b13be26747ec87bb17d61ef41c287631566197433a8aaf101617542e08107066e32fa009d05521b614c40094337860a2ccc1a386ef04863a5442843218bea1e3c4af8b33064245d45f587bd070a1e94559865d155e2a542ea8f5b1cbd0c8655b878f12ce2d448d987a51572419c4f88661066e0c8455945f5957a2adc50d899d149a42748aa890512c2259c4af8ab111362d4459988cd156a1d34512891523661e9455c85f5066e27c248acab71fb2286c4ef899d22ea264c3de87a50cea2a545d48b27060a39ac3a78cb310de090c1dc8153059124163d187a7236645d2466c8cd15721e9454a91b312070c1483f871b14cd23363ab878f176e259c5598b5113e21eec19b83218f1e25843ab86d106422abc4a98cb90ae2172455648a99b3a2d4c18a45f58da21e4c4b0896712be239c73f8b51166615fc4f88a151f0617d2419c211001638dc18b817b1c851aae2bb8571155e172c55645ef807a00fc07045b38f720b443de44a786ea0f84228446986fe304a190c5771e4d0ba619092ac84eb19bc83442358cde09d2052cab1192a29ba024c385150900e644888b50d92458200ec485149d006e70e8a968033029462280490f4a006400d801d007225144a7870322d5012600e801b00322414205801d0032006c01c8945009208d43dd424b86360c5c0bd82ad0bdd02960528019003a006c92942358eaa092a052c7550032007400d8039128a012412540458a361632021c04d192500e602184a7008a3d4411a883306da1e544b587f112be2ccc4b38b5112c22ecc00d801d0032012445480a5007232dc1208401209a0d1482387850f0e0c2461e853f0f761bdc32e85b303521d8c85e8b27100217143ee8827095a116c08d89490b9617444ad8e130b1a3cbc1748eb0846b006c00e8019046a255c2348019003a006c11a89570f3a3a044a74235808a3d4402184a7003a006c00c878d12be2ccc11a8905062b0d6c1208e6a846b0c5400d801d003223344ad8043094e01147a8878d12be2ccc4b38b5112c22ecc45480a5007208d43dd87bd18361d8c1ad824120fe0d14355878506120c1c51e917b0352116c51a87e70b1a245c30e8902846b24546f18234922b0c5400d801d003223344ad8043094e01147a8878d12be2ccc4b38b5112c22ecc45480a500721edc0d58f0f08220d6c12086ab0e72) (ReplayFast.packedGroup 6 0x6c55540398f3e1f0c01c87a1034238b411a8d2d17d210965708c1715dd08d63cf87a10e161c942c187230e2e1f0c61941a1884a08d401c846b0f420c3c3cb870b0e4a1c5c3e191b31eca27b42e9879d0f360d240d08a5b148e1cf452541a1a36612140d08a7515462c3402683051712239c81b823d111e232430f861b0e8e3e0c76184d90a6e28620d0d1b3034226445078a6514ee0c145c490d910a2090c30f861b12461d1c8e08b6883431214120804d1ff230fc54a8a1713b62a948258745034224da4f6c2350f8611ac24287a10e161c944f68a67156e2a547fc8a4c93db1e843cf8583046a1f0c39187250e2e27543ce8bfc884b08d423587a10e161c5c4fa8f650e4a27543d0870b0f2e1c8c3ce8eb11dca29945518425153508d601c846b0f421e5c3cf87230e161f0c69689f517d2383c4f6823497d31f0c5aec5ed0e2527d655b8aaf152a0c14364866f1efd08d657e8ae30d9212cc11a8e2a93db160c3098dbb11d6313c458916688d71e843cb870b0e4a1c5c5828aa111f60c14858888e88432a3453a8dcd14b506861b5804d090a2f2461488cf0b223c6c33190c480731e5c3cf870b0e4a1c5c67d886100721e8433789f480731c5c392870b0f3e218467d87970f861eac0d089b9151a2c144fd8ab714ea461417e84850f42085c33a866113da00e442483a9113a220404a839b16661b340ab8ccc83431c9438b87ab03422ad44ef8a1b14ce29fc2428241069a3f2c735842083431c5c392870b0f3e218467d81a11516391c53941a18d921e5c392923d0342298c2008241171239720d0c725247a1b24242870b0f2e1c8c38b87ab05fa2d744c88a0f0ce610043c488b7112e22843d0833f13da0ea40d0879d1a3a12b427c846a96bb0bf491e824117d121865788a6f15e62ac454382fd048243fa3cbc79f0e461c2c39287170f861e1c5ae8ddb2266456c8b0916b0f2e15c41208861231a34b45588f2721ff0d4c5f4cffb208d21863cb85710e461e7c5ae870b0e4a1c5c3e187a118651e5e385879f16ba45ac38b915b0e4a1e5c5568861041648441bb83e1064d1e5e89987870f061e5c4498b5117d121865ae87250e161e7c8b585290e4645848998ddb0f061f0c71890ff06b20134134886116d62fa65f4873892af255c569516b95e615c456c5161958615c455f515b95e215c456b513394de15c453550ff94a215c452a465580fa01e432a8e6c9b8b2b9c6f18ae896bb1e843c1879f0e461c9402d870b0e2e2d7487f85e7225e42f4068857719f62bc45378a8715e616b41a68dc4a25f179c38b87c31a5a1e6c67d865d16c216fc09e85a30b4a19447d550ff8f861c8c38587170e4a1e0c3d08b5d0f3e32bc85e92910f3a17343cd8349024612a417490ff15e62adc888cd8115f90ba632482e9130d43fe8d987870f06430c5a390f7932629da861c89316a23a241198a6f1b02299a091c5bf0b86048c0df8c510b4942f65578a6d15ce2a6c17d889316a21ce43ce921a96bb1e7c391870b0e4a1f0c7228b5d195e3a5c54290bb86ee30ec1f083290b324ab274bc7c31c8a1c8c38587170b9a362c9484caf8f0e1e0c2bb8ac314de29546e38af296bb1f0c722879d0e461c2c38b830f25221e1c3cf87230e161c9474b8caf158229b45738ae914a6085c1a6804d04822d746ce4caf8aee2b0c5378a55257a2bca097c70b05fa33ec39187250e2e1f0c657879d0f423464847888f1262391482582fd1d62102c1a7812f1e3932be38582fd20d21c8c39287170f421e7468c908f109e24c45a6904b239a364c5648a75195e2b62858c79d211f346447350698e2e2a2c6d18e978e2e1c2c582872514e60d341208e97067e102c7afc7a115413a5e38b870b160a1c94539889316a2367474b4cfb8e161c9438b8cfb151629cc55a8b051c8f1afc74b4cfb8e16391c55b87a1248d333620085ab209a333493a85d30f361f8c1c3882719f5391e3928e471ebe41a45338241069a39ac3d08a94a0d3391c7af834b05fa1c942008b470f4229943ce8d9314ed3d7e3928a6314fe0bec72ec7a114f9391e364870b0e4a224c5a88e471ebe31a2723c7250e161c8c72e8e471f97224c5a88c05111e30bc3648a6704823a2410b834d1f9609a2723c7251ff610043e087571c8d3fee4498b51180a223c61786c904823a2410b90f71f9713445cd4e5d950229a45558ac90d7e39727c4c4b323b63d963ce8d18872715dc1c94f5f8f3a37da4facae515362a145578a6d13ea2b9a7a8cac715022a5c5348aab13ea2b225fec70b18662ff454a8f439b022a7a5fec5711a3246cc5c483051ed6184c5fe4c3395e22b0c5378a55153a2b4c6198af29e5f2bc45618a6f150e29544828ad29e4f2a1c2b88a829ddb360454e45f58bea2a12772c3052402239c44791ca9d63292c5298a5d149e296c182922a9cfb2a9453b8c1314b9390e53282ff14c538b655883fb1539384e53b8a69225e29b206ac0d501312ff668c91b3116e1e245e48897255227a43308bfd15e5364e20591109aef2b9c3378af29acb3f2c578403999e220c401c88489a172a246858a7e9a1f079c3ea8456997f29dc3a18a72996f32dc6e74cb983ce3f548584cb787c635da64ac1e70f960dd41f0845705ee31d66e78bba988b079c2f586c683f31b5447381f90ded007600e8a509827044c1ac8cf71a36)) (q (ReplayFast.packedGroup 6 0x2aa43898d1114f9279654d8aa3153202e454e866f1df2279232fc65f167d3be654e8aa107061c8c54b8eed1536176c3e8879a9ddb19bc59f8eeb8c3a006c5544ee5842235c47f94edf898e16fa75dc543058a2ea2758c1b118a13a5e54c861d0ae225dc477858d090a1c8c54b4e87883e18742b8830f1332285c3d7874d204e05ec0b8858f11d622cc7e2866f0cc22a6c81e8a9e9cfb18c40718d229cc718bc2918e629cd334543a48cb304ca20343dd4e478e9a289459e4dd3880a374a6d6c4030f75075601b81d49b0b19ac01b869a9af719ac83b45119766144469d4d778606037c18d4d718f061e1c6c14d63834a06ac8c04d5783be1b0a6a3c3050fc21f74405869125691aa62f085a31e7a03d2353c6471dfa1a9c3549158825f1b240974cfba532163a5f1c36b17c51cd61a8873482bf057c5464b5b86962d6a11ac0e30469311e2d58cfa82d30d2c62340f78c9235ea04cc0f70131058e0b1809881e303c404c40f581ea0262079c0f3013100860108168803f007c0b44d4194de18745354d3792a62f3a693c5710c3612046b44d218ce248ea68ecab10ae22ab2685cb03157a074c5304cfba3a616dc6508d4093ab2754526835914cd3336113820899732adc5578a4d14ce3bac5554c618cde420a5fec38523952fa687d8ad882c3058404c48078ade30520cdc5b303351ae61ad896712be0fc45a88b33189e3e8474481190f061e146908d271c0e202a19dc3c5100d052e3c284b30ae223e4498833a824b016c79d40d181fa0df402d818b024a052c068849d2012468c195414b8d7234b2092c14b06fa179c6a381b124aa436c0924bc985fa1b241a68e86847f0904431888f1262099c7c6823f0a7e0a5a5e3c241069a3e724bdc6c904820d4c3d7897712f624cc3f8874f0e72315421584290a82074477c4b5ba44e3ca23e3c35305fa1f1a5a1c1071311023e046808f0ec91f1e10b88828d730df42ed90550f8e1ae46a348839f460efc4414b3981fa40924facebb15f927b62008a7e92ab115c22781b3167121860c782b9064a0faa3e1c2fd0bc70d7c2f14797a51e284c4eb899514fe29245438a8915062a0454986611a16246c48c88ef17ee26ec1e087ae8beb29c46e68afa866f1f3c11942359e36187c5a1882a8467416c3cd415f950a37dc6c2412f8966355c650401b8f2e1c8c392805b0e161c5c097823500361e8411980d11ea208d400d87250e2e08cc3d0815f0e160cdc5398aa1156a3e245724337846a006c39287170e46016c097823301a233ec38587a102be1e7c36490bd0cde2182174c66f14dd006e11a815f025e006c39187250e2e1f0c56b8abf14d62ab436482e915a234b45418ffb19150ba625991db0f422a6211ac15f025e006c3cb879f0e461c2c3928717231a08d456b8abf15a629ac56886c909663a24498893711b234dc56a87a10f3a2fa4678908e846b1f0c722415f825e006c38587c315b2391400d870b15b2057c119d12f025d057e00d870b15b204bc3cf87230e4a016c38b80d11aee33ea097c01b0f2e1e7c385812f0f42057c56c8a5b154617d41828ab704662b9c6bb8d708467057c38587c3025e006c56c85f5156e1e7c57985cd0f360ba4888415f825e08cc2fa870b0f3a1e843918725046a057c5348f8f159508d63d0870b0e2e1e743cb879f0e461c9411a83368beb1f0c85d43379a3217d41208d191d620d6419b84b315361cf62058b88866f34647448931126e423c46c8cd1066d17d65378a6d14ca12cc3378dac846b1c2c38b87c3025e08cc3ce8d190f421e7c39187250b9a3a5c3cd812323660d2417484a92186473c87b82411bfe3bb454a42338f42006c3cb87250e2e2b5c5358a51153214a43648359243a2e22097c7a100361e5c3cf87230e161c5c1198a8d15b24a446bb812e846733c4119801b0f2e1c8c39286c90bea2afc5358a51150648442948365046917d638587230e2e4a4411986c919e21e5c39285f514d229b452384b3205117d638587230e2e4a4411986c919e21e5c12085f515822a045278113069a3ffc1a145f58e461c2c38b929104661b2467885f51492371c54245f58e161c8c38b929104661b2467887970f3e085c097834d0bea29543378a528beb090411ac04d16b508ce00d87230e161c9438b8a8b14e62b1c5828ad714b24a4495e8ae480371e5c3cf87230e161c9438b858300361cf411987a10f3a33c468c908f116e223c4988bc9209608d42108f2f0bea174c5e3834912aa272e88e89ca92ab102c5a38a6914c624ae76f8a468beb10842c185f51c2619bc6ce8e7c846b08cc00d87230e4a016c3e1918d03ce0e0c6b185ed18c232dc0df8cb884671cf4385801b0b061e5c3cf87230e4a1c5c3e187a10f3a33c468c88e7116e24c45e4892b1c6230cc21082330c2641a411a903692571c943d0879d0e161c5c68c87970e7a33c4473893120961e7c3918e0f025e47346c98a8c8e7b1c2c00d87970e4a1c5c3e187a106ee1e741f08d190f6a0ca430880d70b1e23ac5b5892b10a11086582842115911ad635a8cb688d719341f242358b06121400e8ac31cd22a020d0c2f11abd00e61fb8b8880371c94391803914d22aac00d8a4f06d61c2c5648717158e1b243cb87a1152e47dc39e401b8e4600e438587970e4a1c5c00d87a117d23d4200dc7230f3e00e456189550f42) (ReplayFast.packedGroup 6 0xf3c9208375229e0cbc8bf90d48be30fd43878cbf0f56052c0ea878f12be2ccc37691470be227fc51d86771bfe08f45e64677832e10722f8d1471ffe0c141fa878f083a257c611819716663edc60d9051077214020eac7ab0e1e052c3768fff057a07541fa84150f1e257c6118b331836451c1828f8d163201741dc8fb71ef9143660d87bd1ffe19ac58c805d1e7217c47be41d585e2027c05187ab0e1e052c3c7895f1666075484886771c0a104c77c83ef0f7a47843ea8e770cba19d42b480252546429428684530f4e1aec35b81e5166d19de3d5870f02961e3c4b08bf718460af43868bc3197e107c7ff867707de2dcc58c8d9f1e72198495190258f4e451a7bec9ff17992dce3c78969123a259c6478c23010a022c3348b730f724a243ae874f160d19de0ea90910f561c3c0a5878f12d230a44b08c3705e20af404f870d178632fc7ff87d51cee15a433b8b1902d637f403f91e107ba06dc2298375038a1ab435d86b724823d3402685a3026e038c86a46779cee15a43d5870f02961c345e18cbf1836409420587b70ce64a8c3d39145237107563d5870f02960bc415e870d178632fc7ff81d51baa39dc2b48f7d163219dc812c7d50f1e259c64782f113c21ee4417875d24822a940f38de89efb07543ea878f12d230a44b08c3702d637f403f91e107ba06dc2298375038a49040898f7c9fff1d343a48b069f97219c9204fb18f5a10aa7d0c5b3163113ee3a1874d13fe28ec4de84fb15493e763c689610f564a8c5db83ef108b17242ea90d5248218742b88d69090a21124d7c68f00111dae38587ab1a3230c492089af21aa02e4951915b0ed647840728da310a223ac69d476b935e02e48ad87ab254643546189241160a3464583874b146626d44fb903d21221c8c5e184b30c3a044c668876b11f20c1c5d989ba935f30c49208b051a321c9465f8241135e3e3e81e90910e46044c5e18dc709661e1c80249af8f5630c43928cbf029649045828b0723c2368c4d79091257a3db63918bc2935f09042ef8723019e3f4c6ce8107135d38ee0268cfa998723bc45a83071375315e3858c318f161c9465f87ab22422c14618824107060df48f08ab5146626d44fb914b16b5144630e851098632c143d59121186202e48ad92a31a3232fc86a911d22a21f443918bc304ea1ce457289311a5a368c4734c318e163db43e89150969f002427249fd85ee3bf2422d0d517662c1c3a58a33136a27dc3d592a322b618744dd84af860e4a1a21ac52f0ad907564fe83ef0f2225a4611891d1b3e39cc0ea8e8d169d07563d589fd0f2225845fb87ad22ee14943088969123a47144af87b9189e259c6478c370f1613342d5862d169e2f7c3ae8c43095e26f458385bb0e9e1f942c284d3108a04b423a86e503aa10d404b91e0969f16cc3de841316331404583874f249914063a58743249509663ea8563234219fc7e1850104b127f62d5866513f910c63ea8cc31f86096603f84311631052e12c8cbf02960d6c89048b78bd63f52131c7430e9e28ec7238b0c84bf19e483c414b84c609647ce8f8f06921c8c3e8870b1c622f0c68c80d121aa02e4951861d16ba1c2c05c8ddb04be0c1427283cf17022d3c5728b051766052a12fcddb206e22dc24288d904bd098e12c8cbf069a478212fce3b22dd096653d8259069a2a4a12cca7b1f3a3e3c1ad91210e4603443e8870b15be34b45888acf15da12cc585929f04c6315c12c825f18624912131c931126e30bc4678b9b04c613627cecf9d14f60d4c55e4f9d997e3e741a98ab49f3b32fc3a183531571197e6968b5d15d2197c57f4f8f9f1e29ec1ac8a609f1f32fc1ac9240836f1f548528451089e079417b807e81a70c141ad8d96804325dc61187910f7a2bdc3308b00803f00840db801e8043034c0db80209dbf172476f4f898a6212821c4cc6b0ec20e227bfcfd916353d9629285949ea312143c18b59042e08641088e790fea32cc292851f0b2a1374072804e9e8700dc0ec4f2f8e120372794ca7d09ca2a9c67891d697f31e345fc82c69df30d4417e8f8c9ddb1d845ce4dfd85fa0d441e38dfd17f53bae20081049d2f19d420287bc9d0f1d8c82b90e89a23079c3ea846897a70a0c1004b678dc6410a5b0c7d11c891c4638880d089cb1c2c27249e5968e1e1439c466da1e219b2479c38316cd139638b84e48cdb12cc2bb88c911f216e43368111192513963928a650e462a8c55084e51536006c55486c9152e12cc744893711b2244c8c88a9c89cb1c9453284e5153a23cc2e68aa3154209044f2865d0cc23fc45b08a9f0952041c3e78c550f3624c449c83491792225c53e8345207646ca4f2caa3048223cc2e68aa113ca041c2e184a918aa24c45e48a7d1b1627a24f2caa311e609043918a9704aa17344f487d11c6230ec3cd8a4b19e233bc1a4804d00e1139600d8aa309ca19746f1915e91e72a8c05c8a9d13ca2a8454c8a4b11e6266450b89db1a22006c7438aa9152a3a5c68a874f0e9a1f7c7ec89e91fb619d45e94d11954615c43648eeb1a213a1e81e8a9b0e463bb454b4d119a2229f2479ca9f0c2619844f4841f154615c43648999142e276c7028fd90b66202c00d88f31552246c4bb8d9f1d0e4abc688ccf11f61279605c8a99153a15c45518aa11df22a544f285db1e862a5455186c91332285c4ed801b0f9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fbc50a4263804a346427d8be518a63ffc58c826321e22c1a32fc4e721aa1eac0b5807f01c639f42b78d3b21224a8c2e890e489cf3bf480d4311804a1e2c266872a84e70c440ef81e509ce1c9c5e183f505f21eac12c878b09f6009468c8c53099a01643c6896716a22f943dd87bd13261d5488e8a3b229a03742b48563254601fc00c815d0cea105466d82731efd139e17c87ab04b249043ea878b09f6009468c8fff09ce0d241b4844f23c20e9c85283cf0ad2451c8a6875501ba1c9c9518bc30f1a25844b38bf716a21ebc776840d0f76188c2078b1889cf0c440f281df0d1e13ec0128d1918a63ffc27385690ad6158c03f849f1786006414c91e10f2a0af44b0896712be2fdc5a88b3317ca0e2432f8a3b160e19dc1e38ef904c519de4b38b51004a34643d584fb07122f943c58c5301ba4a8c58d89ab09f6314c2098b1a8cbf1d0c6f18757132628545198b7b03563fbc408850d8c46382227dc02522a5139e17c87ab0faa1e2c0128fff229a1e3c3aa80dd0e4e25843dc92a317862fdc33988850cea1eec8488f9d0d7a18443d783a7089e0dcc8f08411078e2c62188c2f90faa0c44229845517ba0e9c1a491e108621b0c225c61117f510c612c9241074e0bf4522868f18a63ffc2b49087228e1e54205909317f624247b48c231f6e0aac0be84e686230c443c883f50f56096492087d50f16009468c8c5312be1ef43dd8c1b223a1d0c06e89ff14762c3495186751efe1cd41d3890f23c10c4612c835d248109663ea831121aa13ec22582591f5e01f417b86110a1a44641d390a508622fea286c0250f161caa27dc0250faa079c32e831121aa17843c584fb0f721d5428686c70a1f3f0c77e450d8ad61caa27dc7d503ce19746a2846888630d448f04311886219740f381270faa1eac27d92a30622119c4b8895f17261e3c1d3834917ae052a233c5710c3a3ffc3d588b30f721ef42d98fc50c06068c29e87271632052c23344fb8f16009406e4431824e1f543c5802508960374188cbc30f5600943c6896117ee2ecc68c8c5325462e4c30e85711a76271c6b4817b017e0c4424280e9160e28cc40e927a84b33bf47d741d5981a224a096cf8f23c1022658684850e460e0c2b8872500b63cec06b859311e22d3432f9038804b1eac012870b22410096012912506ae452c044863d1639022e175842c811300948a58fff18360224040808316310226012914b224a0d5c58e8e9b1ffe0094892808b18a61f7c46e8983108232cc5f08835187a19748a58c1b0f760fbc1ab8b1d12c2259c4af896b11ca323c59987f103aa02340449051059e0b143c3830506120c1c5d38429085a1f640ac81070f5a075c0968113212219ec61386091786117426e41d5804a449458e896b0fe2257c5998967191e30f432e914b1836022c1f783570dda314c7ff8b191ba600dc0d48f8d212210b45d38309060e075428a8bc283ab00fc65987df10b61f6446e82471306097426d845b09b9022e0ea8025224a1a3c1ab808a83ab1eac0129125163a07543d392a283ab198430b8969184624746cf8e8d0a1d022e8a3830508160fbc376879112c2257c5fb8b3320a21432012c7ab0dda1c3c3868cbf029607543c7896112ce257c5fb8c05166600940498677011619742188a3b160e20bc3b680190a6a2cdc12c8f7d07de1e9c27d482f886228ec3d5870d0e1e32fc0a5878f12ce30144af8b33004a19dc37681971efa102c81244318f561c343878cbf02961e3c4b38c0512be2ccc012867718463ffc3a18431032e20bc58c875d228120be3d3914708160c141dc8fb68863022c32e87ab0e1a1c3c65f814b03aa1e3c4b38c0512be2ccc0128677012625845fb8fff0eda006429a8b3704b22c641f78f392049022e01289e12049009621881d5004a00640cb87ab25461c3c65f814b0e1a2f0c3c7895f12ce323c4b088e5186e1e2c3768fff0b661ee44f0914708ce2c64042808b17be1504417875d248226f4583874f1c821ffc86a914f23c2466417e88330f5a3a5467c446780ba188c5fd81710c0e1814233853d0e6213f44ff8f0a886307540128019032e1eac95184310e1e32fc0a5870d17861e3c4b48c2912be2ccc4b38c0512c230dc7ff86610ce60fbc3ea81df0cee2c646fe862323c22fec1d3817702f611441ba8fca8cef414420883050f76451c3af8676804b1eac951802507de198401283ef0f561c3c0a5878f0a6a308c422cd9f0a1f3ffc7028fa0804b14d43d592a30e1e052c3868bc30f1e25844728fff0faa00942d987bd08262c643118bfb02e2181c30284f10aee39ec84840258ac602843d592a30cba19bc84880251cf6143c29588450d7917c62b8854d890a268a218c1d507ea17c420b876d00321ef432e8b730e8610c44a78d650faa158c0128e7b0f02143c21e852b0d8510c638787ab029607543c78961186e17c420b80190a6a2dcc4af876d07ea1ef459b8fff0f761d7c2808dfd23c21d0c32e896918522ccc5d9809304b20fbc884862d098e2fec2e3817702f6041c09883412482329c8a790d484b3158c12c854d08612dce3878cbf0f56052c38681d50f1e257c2f884170eda00641fa87bd166e1eec5998967180a1bb451d86771ef92cde3d58dd50cea381484892a307de131c12c4677960e2f0c828823d05860b143c382fd04d6082c37291e1009a) (q (ReplayFast.packedGroup 6 0x31602689310cd9025e3d580252242025c7b640718aee19c408885b6804b01c4892878b012e2f0c27d80251a321eac062896112ce2fdc5a880dd0e4e0e249518cbf1d2e26dc13144e7880a380a267c03701150fbe1e1812d8c5a2fea062c071163a449204bc7ab025a009404a912100e2449427d8d1918a61e344b0896712d6308c5d98b510fe22f940628081080a00dc3dd810513261ef488e91e10cea19ac95183ef012e49045ab91ef21aa10ac24287ad0b19025e01287ab012a44840389125018a10143dd911d0e9e13ec4c9836f0c7a025a062c4fb00e2449466b80251a32259c5a88eed17ca25845fb80c50b563ffc58c805d07861ebc311862d1022419a062c7ab025a13340128095224201c489284fb1a32314c7ff90910f1a12cc8f3896112ce257c4e38f21191e2d44627873f03f210c48988a151ba635b46fd8b27018a23543ee84ff08f620f2218c6f7059e1bca0b3c405217104b603891250f5602548908025163a25ac3f8895f1666259c5a883570f0e13ec68c8fff22963bb46648f8d20a218f4829924c812f13ec01287ab012a448468c8071224a0dbc3ca896716a23bb45f2896b0fe225a46148c531ffe28ec58387df1c8e3a1c43c8405038e1ef48ae842c812b1c94266812d21221eac0b392a3012a025c2678071224a49041aa8431078607348a584d1a0c61eba267c0250c22185c6d9904507de4a5c7e992951a7110c63d584fb00e244940b392a31ffe10c4583874f183a1d8c3b08e97249910c601280710e86454204bc095248232fc02687ab00e244941aa84fb02ce4a8c0128d1918a63ffc86a85710c3a08d42188b0713ee28cc3a5927b1966025c23c84cf1bd624c2267c7ab02ce4a8c86a861d09f6314c2b8809524823ffc65f804d00e244941aa8235086228cc0128d1913ee2c1c3a58cc3120e3a2439c90f109621cc458c8603034a182204bc097206d10c63a1874f090a43644ff8a3b1966025e2c68307061223c43ec8c8f0cc502563d58167254604b48488071224a176c04a91e10e261f3c6c083ee812b13ec0128c31025a42442ed8071224a346404a8475090a1b9486a80970e4a16944438cbf01ae30145b784d1178d02560389125077e00946188d19012a085c267425980f615a42988ff482cf009405c812d2122024c8228fe705321a1c1f78071224a13ec6298fff229609640b389930f7625dc4ff8a3b0ec63ada12cc72500e21eac8a58933112213ec0969091004a02e42e68d19197e052c1208e8917820d12096c7ab025a4a8c0389125004a02e463f868707dd04b6038914b070901c627d84e717861eac12c9121025a01c42e690910bce490421891e1257a133e3928cbe80e3139c5e1843123c21eac12c9121025a1f4427d80251a32314c7ff8725197e052c12082fd099e42447189241019e01340498fd32546041c0708071111e085c61b88e70da627dc5198e010afe333a267c7ab04b2448409687d10e4a32fc2738bc30862478427d92bd1c8a4902218c7ab04b244847b6843111fa2d443d58259224204b427d8273212212cc0128d190e4a1bdc1208cbe88631eac12c9121025a09cc848808909f63284218857724822c7c951443189f61eac12c9121025a09cc84884b30112331a139c5cd1b1504b604487ab04b2448427d80251ffe435405c92a30c3a09cc1f784e7178610c45838c5724821c9465f814b009a04b441588c9123224c4879892d0c321d6c58c412d8f560964890812d21aa0ddc01280b9254615c430e8d19099d139e3d582590e464482218c74314761d3c13983ef0f56096489090d5004a02e495185710c3a02243e884fb18a63ffc59f84851b763b6c47588f1176623bc4598c8f12323c4439286030d32234c65f855b0cc613f2139c7ab04b2448409690d5004a02e4951861d011213ec3b5903d0e46424459f8bc2825b478486a87ab04b2448401280b9254615c430e808909f634643928cbf0e462f0c6dc827281131eac12c91210fa2009409690d501724a8c330866f0c3a15c41f790910ed61c8c81e8743178647843928089197e3734920412d8f56096489087d1083e13ec0128d1908620fbc3b585df0e861d3c722872513fe490465f814b048204b4233c2fd042e2f2411f44318f56096489087d1004a198433292a3212238c439185cd01260c466c580ce84b30c4412c83ef17861e344b38b51184610c442287ab04b20fbc012878b0cc21cd2218c4fb004a346477643118f1a133412c83ef09f6009468c896112ce25a46118b51123a2f945148311160e28cc6f189f113263f1c50a431184b20fbc27d8a2917ee13346298fff0e861d3c51d8311006e391c31681770f5d0c465128a29062219ac7238ba90c5a236c7e043119b3e3ccc34f42739bc62c1a12cc0250faa0c442b587ab0e4e052c3c7895f04b2015c139865d0f161ee43aa914d1f860bc406e92a308ce435477e85dd0d8e46bc0f2801900fe15444ec431197860c4417c82730cba2f0c3de83f50f721d5418887d5229a15a4356849f08a611548f08349086109ce3ea84fb004a34643d58273197e052c3c7896716a20c445e1856b09ce36a47e144e784e60c445e180250f56052c3c7896716a2346427d895f071225845d98cbf04b249043ea878b09ce435432f8263105e119c39a482f8f1619d439ac0dd254519de3a58de31326) (ReplayFast.packedGroup 6 0x2bec64c8da7069a31fa64cc21718ff1c94538490d8e2e2fdc1da87af0a4a382c0b4889b05fe025c396890d136a3e44630c40b1e3124365fb80970e5a0ed43d785251c162e7c0c981690e9e315c4d688030fca21d440f890d042e1c94537490d8b06226c61b83b505fe369c486831c98af1e8c04b4c53811a056a486c34f07f921ce1a780ea832748e438581928fe71f4c479419383263a8c0c987f317ee0ed45c94193832626e456c89fb15e645ac3a1874d0e9e05a444d8c37076a0bfc7198ff30d9a1b8472482c91dfe37ba0c9c0a5076a0bfc36488e71a3a064c56988730e4a44ca439cc37185e085c2c4831c83272fdc69f87d10ae2376c44d8c37076a1eac17f830f07224a3c2ff84a507361c941fa92111a82064c6d3836514a1029643986dd012e1e8c5fb8c9b11360fec439870b227e107c39286dd186e0bfc1878391014a3184424487397ee326c44d83fb227e05cc29282ff1e3205a461b87ab06962e4440189410ea21cb404b870310e6160c05c899317d121ce5fb82ff11360fec78c8c9b0a4a05a489f8173186e0d2c5c8880312821d445b88d2b0e6e21640f8821d04aa01b4486863397ee326c44d83fb227e05cc29282ff0256239c34785ff0c6505a66298a1b10e6288c62b8a3f01562fdc1fd8c9b0c2231fc06b816898ff36cc5138c17070a28bc95b8a2a98a721cc5118c57147e30dc63f8b710e4a283c10b8c5298ff1f44722834f1415315e61b83b505fe315c06b8cc498c31b242ff88e698af21cc5118bf7076a1ebc30885a30b4e11d41a8879118ae259c5178c8f0bba3d1a62bc79112ce25a4647891d1e8e38fc2e58665144d31464b38c8f1e8d21ce5fb8d3f10e628fc6288c538e2e28ca628cc370e4a283c618c34d12f921ce61b83b505fe21cc2c38cc490e721cc50782ff076a18743c58a2b186e239c61880df063a1b847978a3298630bfc47380830102017444d8c31107221c40ad81ff235930c617f88e700be30dc1da8857135e0d446d349af8dc23ef2439c61d0106020402e889b186e0ed417f836708160c64695913f01be161c0ad88e7107621cc0ff44d986ca0ed417f831901ae32647f0897d197a09541878ddf1e8221044f389f7135e1e4c4f98087007a01041b2896712d2323c614813509b2278c24d81d90bba168222fc45f1de1309e0268ec30a3e266a606c62317f5302e17887d503ce0b7422a407980fa01e432c4bdf9b36164a5ebc70301b92f06729896117660d9c77382170e9e35c45e0904097ab1c3c06e4bc987660b225e1cbf7058d0c2e367830b10a12f063c38301203a16325dac17702f604da33bc7490ced2eb615c818f00fd2ce69528b3894772abc51d920a96731ee459c87ba96e7359452c8d0515c92d5e3de840b09c92ce6630929c887303f421c4b37a08a36cc09ec13d1fa51d6e5da8ec2862317343858310837f17347f885c3037e1d6a58fc7a5012d0e0e2b4838296371e1c6e34b198f4a1392276c1df12290e0e3238ff483270e0c0f3845508a243e415b807f0326063c3638f3b09da016a51dc66f156123fe051809f0d190446088810d165107ae0d988ff03d528de6708e1e93b32fdc5c949bb880a071c86849b78cde304a4c1c5df2075062e1be85e703162ce2496cab713f628dc4dc91850f8d12962e685d319021c2c2524797878a0aac7fb4597880638e2279ce97175220347e64439865608b4605832887fb03ac005922e870f194c1f38653045a0cb4329822d0b3a1baa05bc6170871024e03e80b680e3298c0498a91070e2a345248a7f247a45544af8b3305f629f403887a7150d01c64af8c4f166629fc5488241142626542798a85022615dc683807107f913ce53f8c6f12ce2d444af8b3309e6041c12089ed067e1e145d686f689e709044f68344870f024c5488a4914fe48f45318a13132a275c1c385970f2e2a4c496896112d62ecc5fb88e50fe2260c54289ed209a425461e8d811d2e306c31e843b0cba2a244db810706820d143c38309047a2004593883b0fbe1f740ac862109e618224dbca13132a275c6138a8109f62f5454149a3846e1dc24c1c95f189e253e08989888f2f165c1c38093152229fc91e8a6310b61c0c5458a7f209a27b43768a13132a275c60d8e970f2e0b3c4058bcd1d2a365c459c7a119e11e5e7358e5c8b2f29240498a91112e25ac459438781262a445248a7f247a298c54383870b2e225c4b58d1e8b2f29240898a9110b629fc4f68a13132a275c520904d068a1e1c18482cf125a257c6278c151baa2c9c3ee8fe324ca2a021c3c09314fe2a1c42d89ed14921e8c54886ed247a298c509899513ae2a3c3af875d0e1a2a04026879512ce25a44b58c05191e30a43f887bd218e067c40687e7102223140e98e91026e10ac2ae859681271c2c38b809301722a1c5418a63151a09041c38a4914fe48f45458723150201341eb8485150a30fc10787970ba63604544479781721e6c3e7801b0f2d024e3918a6314fe0e1c5468a4915020f5c54285cd019e1e6c3e7809315123604543492d949222ce68f8a7e90b727b43dd48459b32325c8d3482f8ba63eb23b5c5d31a72170c342875b98a2487c25085a48e6b188c3ff41b18d8a06c42e04731a43e132a34fc5771f3519c60ef80188cdb025c585465f869a0d6452444fb8c3a26ea131ca5501ca2b4a01cc2410071))) (q (q (ReplayFast.packedGroup 6 0x1e2ee8fd4800b001c0438bf7076a00143d78c37061e44b470a812b03fe1362003cbf7076a029400287af186e0954003916d1895001e5fb8005076a1ebc29280d9055600b40b4889b05fe1f940c9883b11ce068c20783fb13be1514003800b2461068e5fb83b50f5e036444d8d2b227e07c42ff8006810f2fdc0528005076a1ebc29280d9055600b40b4889b05fe280c55d83fb1a5644fc0f8817310061f9465989411216021c47385ff1cf2001c12a863281971c0c04b408785561b8439b8750800b02940028a03057e0364016816911362fdc1da87af05561494043840b1a5607c40658255042e3e4439b80d9005a2fdc1da87af0a4a0aac0b48cb305fe0c3c14e88e7001239e45c840cb97ee0ed43d7852501b20aac01681690ffe029450182ff032620bc00388e6810f029444d8c37076a1eac17f830f072205ac316817318962c041cd83490faa079c1fa83f2800b30dc5fb83b50f5e00141a88c4a800b2fdc1da87af0a4a0364155802d02d2226c17f87e50ffe200c41d885710ea135c09582550326239c0028545000e002c0f88399073e103c0ad400781b22fdc15583b50f5e14940b4802d100621d43ff88570fca20ec44d82ff043a1d0c16480cb02b602340d18ca6800b0014043800713e608745cf874324f9135e06c802d17ee0ed43d78525055605a43f2883b19660afc44d82ff061e1a3c3ea81e703fe064c26b88e71c2211a41fa8d2b227e07c406585ff1ee6056c0438e78857f2fdc1da82bf0b0e04ac12a88690e6a2e7c4f985448e6b2fdc1da87ab0f5e4a3c2c1812b04aa149406c82ab005a05a444d8c3705fe295457783691c023f843f287ff0e6a20ec42b8743103121a615f80a517aa04aa40cc21d20ca48c239acbf7076a1ebc29280d9055600b40b4889b186e0bfc1b48e010fca200c7b98f91107621d410882c920ca056a2c3cbf7014a0afc1da87af0a4a0364016816905fe37cc58085f91c16161c0c988e701b200b45fb83b50f5e149415581690fca20ec052889b061e0e4420d80cb02b6358c4f04587861e095400444d99896135e17f816901b200b45fb83b50f5e14940c988e70556200c43a868f113630dc18c85871ee615142ff800713ce136416441ff81b22fdc15583b50f5e14940168169113630dc17f919b08160d9c89f831918963e44439858703fd0afe34780d9005a05a461b8bf7076a0bfc15f87af0a4a0aac26b919b08160d9c625878f1f22308c7db44d7814a135c4e78a470a8a2f5452a454581b22fdc15583b50f5e14940168169105e1cd226bc3b505fe291440c42bf81b200b4052816911360ed417f8a0314be32fc57b82bf14f21c6c3878b09161e086410886d30d92239c3a68e951c9221c43a182c8857f029406c8cbf15ee05a461b83b505fe085c1b28b091c023f8438c870318a62b345878523009a147c28c82bf096219cc3b08545118e135a15fc0a501b232fc61b82ff076a085c5848af702d20d947008fe118a61d24109802d140608343818b0f0da61f84438889b059205543ec88db0fba1c64566804d0a461a3c3488a31135e34ac15f826b10d2233c6134cbf97ae2f549028b0898a7280c0168217199e2c2438186d3161d206606c8bf705560ed43d78525005a05a461b82ff06d238043c78f7308163e121fec145029217ac02d41ff8bfe3dca06cc16917ee0ed43d78525186e0bfc18e802b01b21b740be83fd1f2207fc44d881890e7226c17f881991ce102c39b8d2a87fb0bfc44d8c6083ff30dc17f83b5063a2fdc3d7817d1b4e05a444d8587018207fc1508f19073e068c2ff815b1072207443941ff8182161c0be852500561f9440f887281b330dc17f83b5063a2fdc3d7817d0056369c06c8587018221cc5fb83b50f5e14940b4889b05fe206440f88350fca0a8478c839f081e17fc0ad40d9986e0bfc1da831d17ee1ebc0be85250056369c052816911ce07fc1b480d9140640b458441ff85fe025c3968c37076a0c746d380a5061e07fc8ce8b0883ff2fdc1da87af02fa1494015816911360bfc3a78ff30fca200c41d881f10ea0ff4164861d03fd2e463478f7283ff2fdc16383b50f5e226c17f858701be239c0ad81a31a5644fc62981fe905f2fdc1da87af0c4614940b4889b05fe20bc5c84ca79f7e34aa5c8c19311cd0a760b48bf7076a1ebc311829d24f513665fb85830e960ed43a187af0c2214943478169186e0bfc5c88b710632312c8768f7301ae49ec23a8e7f0b46215c2f0829d000e00ec4e784d904390a76292816911360ed417f829d105e239a14ec6d90e960a7264ccad70c3a2bc2618c6c915c92ca62ea8c4c935f280c4e08b28921b029461b8af714de466c578429d913639fc39b829c905f17fc74a81f123590a76724839e83270aac86089ae814b02940c9829d0e2e2ad214ec0a5032630dc3928c3114cd064e48681930e161f3c2ef8169113630dc1da82ff0e4a391463f8b710632035c7d3829d12fa1c5c5788c9913ee106c205882f1a5532663698717160920be61b87250f9e391463f8319017a05bc10680d71722333c3f0851310e21d247df82cb0f821c5c2ef8fa70f9e39146b28723105e06fa14ecc37076a0bfc63f831916e22e440b4889b148e274c53a8a6f0836102c06c86d31a560a740f88e490fb2214c3a6821c98ff0c3c32f8f6e921b30dc1da890d0e2e) (ReplayFast.packedGroup 6 0x29ac53791331ccd010601f872707c229ec1d38a6b0f1a25845fb87af0c22189c53881e7116d00fe2f280fd224e429424b85a4807b1a0c76f403b88160e12011c02313f600ec38789d280770104501835b0082280c3c7803b007e259c602826912d230a44af8b33007a0d1c070834513ae100410589db13be0f3c01d803d065a3fa42b6404180461c2c4fd4023872a008c364871713ed008e5f2893910d616f41bd84a506f62f942de89f71272225c49b88cf072a151439489e3004627ac1ca8077007601042f7437b97ca16f44fb8937119e008c4f5839500ee00ec02089d70b8e1ca41bd89e30bdf2fd478b89e68b8f275c5f2893913a601dc01189eb072a34b44e7889710d600fc01d803d06b217ba2dec939112e21ac1ca803f007600f42de89d70e3e274c2e385ef84d2082c1a18345060a13946ee840113bd171e03b802313d60e5469689cf0e3e0d644e945bd9272225c1ca85ef069a1c7c4e94545869217ba1caca03007e01041ca835b13a61c6c2a24395872a274c03b803f007601043c98967180a323c5a8826b18aa1be417289f70eaa1e0438c89e30ab2136a1cac03f0082372438d89f680ef01dc501803f00820e542a2d28513ed0e5602386dd00ee280c1ca87cb140e1f544f9897f0e322f5c4f189ef0cc2185c3c68de312c225a46118bf7123a367c3d78615055a3e421cac0771406277c01f803d0a8a0e544af8b3308022e9a2ddc5cb178915b606b8133139d15164ef835714050e567b380778e2e27dc01f80410fa21f3c4ef89f300ee1d5c4ff8c55007e00f449c88970f4a0d1c4ed40779aea1ee427286610f4e27ba011c6ed007e00f40208395140615b44fb8c55126e236403b89e70a8a27bc0118f1513e619942dd4545808200fc2b689f718aa24dc46c803d0a8915b61ca8717140515162bb866f0b7901de2d58076894b27dc01d8bc713a50e56376878b01ba27bc2bb88f71ec102c622e88b911aa13f43a1848a815f18141ca87bc815b011c6278ed3022e201c3de85b306723ea2055ca9915522e4c54e40a996222fa488b408580362bda041c72f15d902063178e248053011c014803b1679011e0568a0f008e1c9451f406187ca31c202fc00517b501763238fc8808f0204041805f010a01740308633143e02bc05480470f2a259c64784db095225a4614856d144e151451780ad141e02ac38d924b094a02c4511865d0b92170c0838c3d0f7a04d450d83f51a22282a2b6c6330b56011c0568a0f0f22259c647870f232d15162b68633143e011c05480af0f22259c6478f970c66151432e80470f22259c6478969185202bc055891d0d4218447a384750b8e288c309862714561e7c52145c7944e011c05480ab0b7e173c2d38fcf141502c65138633143e011c05480ab015e129426d8a23095216fc2e780b10b8d18ce0568727141d161e0028bce8adb19942a2c0471c4d129602380a9015e12145cc8792808f011c1ab8a1a808f011c1a88a12808f011c1ae8a0a808f151451784a5142e02b450787270692102c31990a5008e161c521404785f21f2c19a8457226a076c2b680468c67151451784a5142e102c0568a0f0e4e0be41a4858714860f843e5844f08ae337489a81db0a5e011e16e80468b0f02ac057878d12ce25a4647891d1e8e305c3508475144e189c86d8a22894b02b45078727143e0214041808100c2017402f8bab229e492c2528a228a8b02b4507835106ba0d5c5098a0b14360be43ea8d1103260fd4852856909b1140616e841c89b3354c3dd40898faa1eec3dc83f517ba077c3b4871b0111135e1148c74894b1e342428c5087e703f45088229216902d665b8fd4815b02b451f878d015a28fc1ad8967180a1402058c10724cd02b626b84d914361f441f980ab0162284c3918a1f015a3d1c8cb84751c620c445058a23017203945158985016a34ea056c0b11426234443580810106017c042805d00c20fcc50c80ad01520d346e140b18e461c5c040808300be021402e806107e6286492586c90482136450d87d1143e151461d83770f5640f413984a5145e288c05c89f9145615c40584545944e1cfc2598c83118d13661a984d9115e2194280c0810106017c042805d00c20fcc50c80ad0152370a217c48d0b3d0fce1f9842f147d12ee3c686130ae23272217c42f04161e344b38c0506b63bda217c42f14260fcc51f836700be0214030808300ba0204381924b042e12ea1f9c3f309af006c52143f380be0214030808300ba02041f9924d010a020c040806100ba1c14280442f89ae0fcc21780cb148514e61c387b4885f151429c80d7015202ac3c6896912d630a43f88137141610bc193837509b2286a217c3a707c210bc50d454586920db419383e1143514e62a28a0b06e214e4521906f065a286c1d38ed5085d14e61f985388a8b151450d836d0f2225ac3f89007085d15161ba832a8a73017c042806101060174040924d0e861c0c51944d9880241ea25dc78f172e3bda1f9c4bb0e160fca25dc4bb09af1c2c51f44bb8f1e259c60280ad015209ac11b879312ce323c05480af0ece1c343808f97143d0fce1ad8a3e857f45cc931429d800a0d9c5e7423b9e1e08ec62a8541097507fe29c869a8347077c35b87692299064e1ba8d0e82d30dcc63c40d981b2188c310880281b31ebc1e1874d1005021e03f8efd1849)) (q (ReplayFast.packedGroup 6 0x8c0238bc0939f008c0238f50936f008c0238eea8a23008c02385108223008c02381108cef011c33b48898046011c44440c58046011c06244f38046011c27944678046119a4cfc023008e351a4bfc04700463aea11fc023047d25ee02380231c8d1f1e02380230f8d25e6011804716b5220e0238023110525b6023802312f51ae601180470d71255e01180471cd125060238cf29067011c419492d808e008c66748d18046011c91048cf8046011c4b644fb8046011c27d43f18046011c1f84105808e008c08248b98046011c80e46db8046011c36d48b78046011c5f14873808e47b2125c0470495010e0118047008506660118047033121ae02391c090d3008c0238ec090cb011c88048578046339a417c0471d312066011804721092046011903e8c6b011c31a480d808e41d214bc023052d202e01180472165200e0118d4e9003011c011881084cb008c02382648fff011c0118eb68ff7011c0118c928303011c01181808fcf011c0118bcc873b011c011839c8fcb008c0238e488fc7011c0118fa28fc3008c81947df8046011c40647dd8046011c75c47d9808e409a3e1c047201d1de6011804719f112ae02384aa8eeb008c0238e1a8e7f008c74a47378046404a39ac0231fb91cbe01180471471162e01180470b151ca60238a348e0b011c7f746f980463c22355c0231cf11a6e0238dde8d23008c781468d808e008c6ec46338046011c77445ef8046011c34845e3808e3dca2ecc023008e38a22dbc023143911f6011804708f915b60118f948acf008c0238e2e8acb011c0118e5a8023008c008455380461f8a2a2c0230fb914ae01187e08a4f008c3ec44ef8046011c59344e38046011c40544bf808e008c5d444a78046011c3f344a58046011c40040918046011c0484499808e1f92239c047100501b6023806c889b011c3ff4441808e1f7a1d2c04719650e560238a3085df011c01187fa85ab011c59542b195661994557429f9bee1eea144c04700463c84337861d0f7a378c2d98e970fce235c1448c631c3e28dc7f588f88513011c011866f0c3a12dc3a684fd0c061d3c471897904c90966023802313522a145368aaf0f862bb2127c04700462a0456789a114d21f0c5554231808e008c5458da3136a2ad453985e3161508165468a75040724b458841e18e862c2c56f9261253e1b9a09dc13b1611076e46d899a8377152435e413b961e1b2409d8b0e829305242cf414f9dfa40320a4c259094104fe2bb89b682772a9c55d922314f102ae1828aa680f3255c4f0403f96a62edc5988a9c803f0dd401f801f008317641ca401f803e010401f908b027e01e41e78719074e1c34947878f12c22fdc3d780ab15f22b7c5888b0b060a15c4711401f86ea0c9c0a4807d007e17643938375003e08c424c84a5097e11cc29384ef02760ca200fc03f00f216ac020872706ea049c11382050406007c7ab814f03b612a4260829f0d16105c0dd83a483b719742ec85c3027215120a7c5d90986170c8d4811f0d15007e1028227029201ec03c803f0bb216ac0208727024e170462685bf003e12a426184c1053e006420a83a4829305240f0807f03b601e401f85ab00821c9c1ba81270e1a1c6417b814f089e093c3458019094e1054254829e849f13042a484a6829f0bdc3868041007e1e3c4b38b5100f2076c0f085d90e4e0dd409384410eea053c253865d0d16153c14482b10e822784127904a851314ac197424f874a007c2e1414f8eea1c6438685ab0952130414f801905120a1c1274149807e17641ba8553097e13042718149029a053c08f80f9003201fc177822505aa11322a9c03f0bb216fc1ba865d0a8b35144cf414981e645240a4413b8276170a14fc04700461e3c4b0895f16660a7c1828b3113c2102c0618f8d0a86002c717429f95462a843558a648187011c011889b060a2cc44f0840b1cbe41447c685431c5e024406380c310ea239c20d83a1053e3caa295c1390b85129e2ec85c502720ca209fc79f07c200fc2ec908b06ea1f2c32a83290aa6159c3da8531027e129c16e8dd109d70704626413f8bb2076c09f813909de1704260868a894b03cc194403f80f200fa19cc7870cca305c19c85b680f31e2c932403f80f2010401f8e0f024e107c25287cb0f2227844b4891d0f7a0fd43d084a7153a2a6480b8a9e894b008c6ed8e0f251e1e444b0895f12d2308c472891d0f7a16cc20984a515f22bb456f8b031f8a30548518c8702de2872252c0470046121c56a8aef13621442243c0230b66367c27540798faa01e205ac0471812151203cc0b500f21594622852b0c8e18442f581e70d8a15b4020872706ea17bc25283a70f521c643198741090e0cac06b8bfb15da2f4456f46338ed21de40e084548bdf0dd405a80790aca079c2f586c50cba3114323861100820f3c386832901ae1e946e28bd1249d01e62f590a5224e15b40f38fd500f2154a2e3cc4f1666397c4c48a9c8adb15b478045bd87320e840b88f808adb0dd433f8681003215ac6054545a0ba409a05ac5eb016901061ad8040894b17ac0f387d51be211441ca913503821a321cac56b1be2302c0a5c6830d0a006205ac1e706ea1f3405a407793120ccc1c2404180820dd419480d70e4e1c6401f814b192244cc5378a6b00ee34ec2c78a7114f60dee3088bba82971e7c3d1814a80ef) (ReplayFast.packedGroup 6 0xb5c56f929f159e2c2c5308311157a3cfc1aa870b162202e436480850ae21efc184896d009a090461f88c7046a1cbc30d858d11e2147c85f48c78cc612b44638b6b1d1125b63928a7a8f7f1c5c16b8adf253e2b3c4b680b9010a15c45858b110d920d544e287bf11ce436442880e3111e186c49190471486090c4f1496d85ae2b7c07282fd0f7d258e6898abc86230c4456747bf85ae2b7c38b8b0b162202e436480850ae23eca188c2d715be1c5c58587251b1629ec4828a9285af1c8c3928717159e258c16b870b146a0c4481a86470ed612a479f8b1116161b245308a7b06b209044b6830515521e94744917312721efc44b865d1d3e0d12188ca2f062125b63858b1104820b5c5308359159e258c51a871716161b2455e9035208e191c449876b16a212a474449638e2e2c2c3858b110d920b5c5308aed0e4a29ec58d8900926f1f84373491780da238216bc72505ad243677e85a885af2d8438582d70e46034216bcabd14f62c44120871716162a4c50687231ff62b3a103c2d7040d211e3d28aa88bcf01fc852819106510ff61fe85c78e2e025a2d0c0df01ce27aa1fec7a31c1d0fb61f8879286cb2b1492d8afc85cf0d9c173431d88e621fa173c2171795075e1df831f1fee035c37384750b4104be097808515ee0db43c8896b0fe2101401b8fb1010a2bdc1b6879112d61fc4202843b135a25845fb8d1518461f8c3de81a9006e075c24c881f074a0db43c8896b0fe210b44b48c2912be2ccc826834506821aac12e83091a4604d407441d7810a2bdc3c8895f166625845d9862f0a46464c2c6412f810a2bdc1b6879112c22fdc68a868f12d61fc44b38c8f135a30f433d8801122e24441738cd70806211c4618af3087610b403681d70e1a2b0c28f8c18824b2b4c0428af715861214537835b012a257c4b08bb303ce0dd44d68ae11bb643ac6ea8c650c22008c06b865d07fa258c08385630ad2171c85281b708c2252204ac0850f1a2bda042c12f09ca1c94537871715e21e2c4d6808515f204945588e2d012a2a1c10b82ff06be220a04ac09515de1c94092872315621f3c09784e514de1c5c5788b5d0e162bcc364831d15a6179c8ed8a350952191c3b5431d812a2bbc38587cf16ba1c94391812f0e2e160c6194125824a0254577871715e20c745698365150e40f41bb870b0e46376c5798ac30d922e021b2ce8b025e13943c5808515f20ed43928a6f0e2e2bc420f88d4863b107c3c5808515f204bc272809515de1c94537871715e21c2c4c18af3150e0ed446a41258e2e025457783ed024a260c39187d316ba04bc392870b1865049659e8af9012a2bbc1f6812f09ca1c94537871715e22a1c10b890d05fe223c0928887169a0c7452a8365025e13943928a6f0e16385a18ec71715e23ee43918ad30e162b0c7898af2824b2cf457c812f09ca0bfc3928a6f0e2e2bc410b83ed074e02545778b71063a0d241b280d70e46049452a43ed8f1602143928a6f156204bc272809515de1c5c57883ed0f9e1c2c5ae8af30bce1b248ed84a918de34e246ac21705fa0d3418b8c370e9e08fa276d14d0ac615a427680188bcf2b843928a6f0e2e2bc4385872315e624dc56140958d1e1c9409784e500120254569868f0e4a25b452a85e711a925b638b8af10f16021457c870b15e604bc272872514de26b44b68ab11c3a1d3c66b836b006219a4335862b0c5a276a4b6c12f09ca0254569868f04e63882097c78b010a2be459387170e862bc204acb3d012a2b843478e0f0b06376c3928a6f0e2e2bc43858af3048204bc5d8409595f2160c347928f0e2e2bc43928a6f135a0254558929d0e162bcc60e874d0eae25b457a83af1631025657c85830e4a1c5c39187d1158638c43858c330f4a025251ad045146a36ca5c8ccd7097d2d6e6428ae096a732145774b458e122bca59ec78b01092cae25f8a06964f1e9457a45b98f0e2dac62785b894870d645a3409380f612740498c970b4d28fe4bf83a494730f9490c4a3599763f4a519c5511e9928c603688bc945f14c40dfcfab037d28ae6d9904501ae3cc47e9484d875e213246acd8b03171c8c02d818a89fb235427e437986f2437a513c0990b4525563da865305ee255246ac8d509dd288e40e844c833306642154a1f81fe42bc03f45c39a5e170a430c8610dd5287607d819494371e8454e4a1795da1724581421384260f144844a1393721d5c4de49cb93962c12507cb1306a22a3a505c7450495281e3a587490749280e708921314f127fe3a78d15074916e68bd85b8890f246c24344678e9e119a4fdc52b09c527e65798ca1158527de5428577150d27ce6188ae681b309040898359015a0d0c20984110f0a0c1c18480d893cb2dac59989e493df09a413582a385460a5a439c17701c633ea40cc90712ee181430189e110e50d2e1a587e3112220624f5c5270749279e3a683a493c72da4155886a93bf10045a28385150d276e25f83a492df0904259896e92e746141c24231993208c2102c20516090ba653682e914c6291c53489731a36196a480c4b30482044c1ac8cd1200a24043c2907c926f1b2465784b31d1224dc46c8cd1149a344c52a40d98e524012041c01b01b230f4041866f135a1b6c54340d993522bb436d8a84815b044c1ac83448047008c0564047808e03624d7c047135d275e0238f9093a7)))) (q (q (ReplayFast.packedGroup 6 0x1e4c4b0895f186e38cc6278da706323abc0fa913b24121b5c2d0425985f24462127c1e70c92178402e8e6d2142168a119c95f166625847358239018506de3e5878b0b061a3c3da83e107aa37dc6c4800905fe1c6c06e878d1a3245ac83641b194ea378c53b40a981062adc05485df0e4a299c1a6871708ce2ad2041c7230152177c3e7879b061e0cdc04181b10c222cda0d8cc9b17ee28c2041c0a9061e1a1c04287250f5610040418611070a0962041c5df061e06340158082832325dc64d80af0c46281a0c6cf550db502a600e8aad134a2b64054871f0a52040e20089788153007456b80b915a602a4310862315b22ab44d28cd70e9e0e94057ce971fb212fa054c01d15b22ab464d8977112200743928c8a814b2a3c0728a5c807302ec1a0401d8e2e160c01c80a50e1602e4042861d0ae21f3c5ae872501520ddc6c5903d012e0074483897717260e9c0818329015e2542081c07d05ee06dc12783f517ce4532057c3a70f9e1e9408184e503ca064405784570cba1dfc81540a98152029401c870b0ba6160c05c80850c3a15c43e78b5d0e4a1c8c4ea80970f4a13948d98cb9180e38744bb866f1122472a054c233014a06342b18019032e025c3d291b318363f6c27287250e1602a43b182c5059629d44268ab68153025c39680a90e4a1c2c253894d0eca22442c180b9010a15c427288fb0d92392a054c70b0b0602e4042861d0f5625dc5c98097055a1e9427291b30152247c7ed83af0772306c3a68763133a276a0c6c2330072029438587cf0b0602e4042857116ba1c94391818d012e00744bb87a5172613948d983af197106360c686850361063600c8683031908ce04f82330ed2025a119c039014a1f3c11983771b160bc43c0824f8d7615a45104233813e028c01c80a50e161f3c5ae87230466174c408865d1a721cc42e04233814a00e43e78b5d0b061c2c05c88ff057a027c119824f0ab20632119c0a500721c2c39187cf0b0602e4042861d16ba00744bb8b9316720ab4144874d0466121487588eb11e2313c6478a3b09a6137468a8e970a8200a2127c0a500721c2c39187cf0b0602e40428b5d0f3200744bb8b93074e093c144cd652419093e2b8823317021b244b989f2846715c44d08ac915560a24560401d810a18742b887230b06249c4778c731882163c2c68b73003a1b7c3a780db01c622d418388b8846300642b186830925081610b8ef48073029401c87d311e61c94102865f18fe298a102c205010a18742b887230e2e1c941198977124e23bc189824f0462328c52c42318ae21b24118424f8c3a15c44ff8a8b1502292453186cf049e3bd2189c61d0ae223bc4ff8927116a368c17e8307150229245318b69049f085427d42338e2e00e420f87230e4a08141198391010a18742b88b93055a093c3858313132a2a2c5408a4914c61d34026887310190c4e04b872d058e0c4c17e8851109e1e2449188eb16a2225c7c6872f084231743468738862726d46d189d70a4640da127c205010a2e4c1568717012e1cb42b887230e4a1c2c8f48421058e1b2436a89b5158e296453989d709f6148c28f875a8467021430e85710e46139467882331a7e1ebc4ca8a8b1502292453183b9076e1d34242804d08e640dc820887f0dc2218c7ac423399e2139439189771662224445a8e6b0dde08c63858420840b1c5c62b4039814a171c3e78233014a1f3c01c87170e461eac2c185ed0e1640bc05c82050462021436485710c3a1efc3d7824f12ee12141894039814a29fc38b85c70b061f3c2fa85ed0e1640bc05c8a8d23d2298c91e8f2700722c622fac0a50f9e171c119c2330ba617d42fc868914fe2a144ef8a488d131a245298d1314991a2630e80e50d1234045574b1b842e2dfa518c2fd080247ea2a9c553103d27fe017802b0b25122e518848a930b1d9c04b473d8e9e0e92052c717014a315c39e415b82b625b641b84ee92570394288481193d21e94833473d810a19844f0873c8f7f1b241df83c514ce0bf41a68217047f239c11f473d963e13920b6c66116ad029639187bf0fa20294718871715f62b14385816c8beb1e8c042416d8b0602e457e8c810e7902963df80a51512160c52b8ac513621c5c385872515f62cb405c8afd14e2021464086c9009a15c49548bbd11d623c4105820f0e9a323c6ee899b0cc6139440888da814b295c3df8ac50bea02143d384e5076a0294415888f061e02143d38b7509ca039420f834f185a3e0c72f888111321c9420d8a71130a05b47c081d9106e21022fac5710e2e295c56287250be91efe38b87be918f264c4eb47bf9566160c38580b915fa02146408afb0e9a15c42c189b1255223bc4bb8fd91d2e2e444ff473d95c60ff459f472f925629a2389c7a10469176e00d82358e4608d2188ce970b6613ba16bcadf251e36ea11ac235062217b42ed82d70f4e36d427242d7846a0c442f685db221e0b5c576871716162b3c56f928f167e3a72188cacf0e4a29ec11a82d714c20c442e98aed1f0e240474e431185ae48e438b8b0b159e0b5c56f872514f629844828a93253e0214854928f06ee36ec4788b4d0e161f4458892451ff2082c63c8aa8846b1c2c4b682d715be02e404285710e2e2c2c58886c9046a4a7c12a824106222a4c889834d0e790c4616b80b9010a1c4c3e887cf157a360458142358e2e) (q (ReplayFast.packedGroup 6 0x2ccc0428af706260c14828412d8f2225a46148bb5025912de6008a26864b0c942d1447d83ce178402e90a5224d11162228257010a2bdc1ab835d06b62ac452a8a6f03ce44ac852856914de0be422287d504ae1e04044c755011111160428af7088a0d6c5374445810a095c57b87ab088a2b4c947847d15e208ac1ab8ab1012a25845d98bf70f5e0e9c77090f488fb02142228ad315ee1e344b08bf7176630bc3d5928f04ae0d243d783a708fa12d62428727158511f62c6859501ae48a42c44445810a095c57b835706ba2ac452a80fd0f1a25845fb84450f5e0e9c8b84445a29e2a74577861121c62d6a14ac6c9071225ea12bc08515ee0d4454341f385f2343a0adc17b101903a61d482ff115e22b4418889b06320e648bc82cb034a02f40b7815a802b0ea417f8391010a2bdc1b1829507ee11144b0895f12d607cc0ce8c3716661fc465a83191b82204c1c58429002a095c05d812901d11116042892515ed0a560428af706c61e44414896a83e70a540f9432f90ee0baa14ac08515ee0d8c54e82ff0752258461b831912d61fc444d841f1c5a19e4214842b22f205d439a80bd1ef107ce70e8a9c81d3046c175887d104d015e4d682ab0932207c22088dd074a234c0428af70dca1b743d592a30dc21d0c2c1879112ce323c4b08bb3150e082c43586ab04aa16342c888e70c22189c64080d7017e07cc074852715c2049c6d58057158617443868af308fa12a425a8e55096e1f547ea91af052a0cbc3b486ae865f1114224832e896f04bc558447d92ce2d444af883d18b214f427f41f3810a2bdc15589ad0932207c22088dd074a234c3c88967191e25845d9868f0ade18cc23e87430dc216444e381f3017e21ac29380e9096e2bcc6d5870d158512de4af8c4f12ce2d445c584b709fe20f2319c2ab08e621644eb821f03e61b6480f447d810a2bdc4d682ab0dca11cc4eb8859043e07cc36c89c684df1b54295413395e6258461b82fd0676021457b895f16660bf48288ef912c22fdc1638bb30b0626b43468243026613bc1ff8ee708f904ce558868d135a021457b826f14de257c59982fd20a23be44b08bf7058e259c5a883891452306c3c1863315de0fd40998d1114a91a364d6808515ee257c59982fd20a23be44b08bf7058e259c5a88bb301c214fc2c184bf09de12941d283ff104e398c77385231b22046a137c95f16660bf48288ef912c22fdc163896716a200145d98583042609046ce853f09de21bc1ff82831dce09bc23e4689810a1e4457b44e1810a2bdc270862f180e2a74341c749164d197e08c834103563eea074c591237e03a232ac79112be305473189da8c670cf40fd87bd183612fc31983a51cc620022f3c2fd0f22257c599905112c230dc5fb88e70f2e0b1c1a183410266294c7318d070e0a3eea099c79112d230a44b08c3705fa03945bf8d230266096c2f345f5984606dc24340758c4201d22b6c91b12ee367c34c87af0ada147c3ec448b84f6276a006cea723c500060068001091501d648380748bdb2ddc39f43ff87fe188430e89a508810ffe4d68ad30c5e11020cec96b0fe2257c59983ff033a10aa2f5c7a51539179e318862f186e2ecc2c8831b06322d9c0fa83c510aa11322a0c5630ad21f5424f90a5121e06cc0f2815d250514a652a82630ad615a451c86110fb625845618ad31766363438d8af089bb25ac3f8896117ee09941d284410f7625fc420927888d30db4120878f166a2e9a233c3c323e50d7e1b88ec68627295454e835d05a6102c1828f831111080e1ab84011ffa30f2075c0eb04062c3a075c255061e107c0758c37223503ae12a8b05061e107c42484670a4a0d7c3c78961186e30bc10b89b9077e1d3c18b8ff7063e0c0418186e702fa22e42268ad9103a14ac075847b06262b22101cb05083e006c10144678f422c42041c0830bb5108617b891486ef0bf47f24337812221fa189c719160a085c266858306d226e43c78961185e30dc3a7874d134e155403683a50fc222f4373848905130bf422f425189ea186c30141b792d224746c240dd8eaa006c3e58f53036e184406e83770842079c127828904b2373c65b833723a20a6417b834906ea09442298df70f260fd417e8312884306dc1bb861100363d4c3e5875513ea108417c837f0f02115c2ac81c51aba1e32210c01b036e0ddc06e846708420dd42f391270ca9119e00d8f53036e0ddc06e86110ca249443c68961176610841ba832901ae163c8b585710eae2bd2210c0090f4236221bbc75507c20f941ea8df70a5e19346c48d5f13ea0be489641b780363d4c3e58755036e1d5c3da83e508420be43c080dd0ab215a457a89f506ee1984867878c836f1f2c0db90cb08431f2c3da83e107aa37dc6c4912d13ea079c1448fc8836f006c7a987cb0eaa0be466e83e107ca0f546fb8d890f02037438d82ff0ad214b45798d1913ea06dc56c89c70b3e15dc2e78ae686ef006c4fa87cb06ee474423483f501ba2fac57a43778f9609543da83e107aa37dc0958d88869b3f2451c43378ad6350c7ea4313942625844af8b33168e2b64579902117661e0c89d858d0b1e117c24085a10db21b5458642898eaa0a246e786b122c50a262ea85eb049e079c00d8f530f96284c3aa8a390a2615a43da8bbb1abe1b0c1d383d501ba37dc17c865d1b12376c8e882ff06ce) (ReplayFast.packedGroup 6 0x1a3c4d68a9d067a0c143c789610a52226c78c442f885e0a640428af701122ac420083570d1e26b43c885298c7a10fe29285e2885f02140448ab115a60cf41f183a7077e2a1c21780258f4a0092217c22d0e3642021f1c08515ee0d5c5fd433d810a2bdc0448ab106ae34c454e4025810a009457b42e1888a021457b8ae1135a434c68a865484c710bc51341338af6239a05acf5b026102260428af701122a1c0998ac30e4e29bc1b387190e1a2bc457987930d9224bc05a413381122a1c0428af707c62bc421f8af90aae2bcc364833d026629bc10b82630c921624569426381122a1c1f18af1026629bc10b8085087e2be419e8af70faa1ed41d383d51d7a2a72099c3e3087e2be419e8af10aae2bcc364808515ee1f5405a875501122a1c09987b5074e0f5454e82e105fe344452a87db12c2259c61b8b5106322dec06b8263130e2b82170c3e3087e2be43ea8af102661ed41ea80b505c214a48b484fe82670224543808515ee1844324813315a6295424289288a5302d41f1843f15f20cf457887d501122a1c0ef84330ed21ed42948af48aaf0224543808515ee0d4405a876715ea0f8c21f8af9010a2bdc57887d501122a1c29487b5074e0f5454e870f1d7e29ba294c08515ee26b430886491b9e2b4c14c84850f2625845d98ee50e8a060227fc7d5126a28e221fc08515ee2bc405a87550d1e11143c787b912ce2d4421f898515e510fe3dd81ab0d9211bc512838910010f8e1f18af5010a2bdc0448a87087e2be43d08a9d0e062bcc27f879306ce1c6c53744ff8da202d43aa8089150e021457b896712be2d44599888d227a28547768ae1095212b41a88089150e0bfc4d684ff14aa140e72f8f8302160b5227fc5d50b8510fe1f18af5087e3a0a260c2fd20a110fe222808515ee1e3c36880b50eaa1a3c4b38b51111a44f437984b10f721eec21bc1ab059a20021f1c08515ee0224543879d15f211141f1878e816b022454380b515f210fc21b8af4887f02d457c820509822bcc21f871b14de135e4b38b511b391306381843f816a2be404b8089150e02d421ecaf9086f08141f1c961000a17aa1afc24115e5036654e800512c2081205ac0b515e22cbc3d0871b153a1c0c5798a6f010a22a457b40b5816a0f8c1af80d907c71f540428af701122a1c1d383d507ca2a742b4878105f23f5c537435f8ad21f5451c877f0c1903663ea80d8867b022412b42e3810a3be457b4205888a1a2205ac08515ee02245438351016904ce3e686490c9e373c32683e30bed02d60448a87010a2bdc0998af9016a158c0928587153902d605a914c826702d48a683f5026615a41f2413398e204ca0edc10b109504ce5698089150e0bf43e6808515ee15ac56187b50c221e4c4b0895f185e2ecc599813315e62d1c53782590a5104ce381870f15e208145374125882a252205ac77f22ae02d206ccd430f6902d617c8a6f05ee10f421b843f010a2bdc0448a87083e26b436286c30d6a184477e8af915a6394c4b08bf7058e274c5788703026502260428af703b611143c7896117ee0222051c2f906e6113a044c0d90eaa2cc454e83cf010a2bdc0ed87bb07ea1f54222878f12ce2d440448a6f05c6028c0ef8a5506ea1142051c08515ee076c222878f12ce2d446478c0512c22ecc4af80d90eaa1eec20887b90cba2cc405187d5061e107c3478125158615ac17181df0d861b1430885d10bba1ebc5708ad31cc602d2171c7690eda0b8a149cd9d15e504960268e8f083e200414982a7052d03663ea81db088a021457b868f0f1e259c4af8969191e30a406c812503262954189914d0ab215ac56180590a8229bc02684db095213b423081c50d761ab409a81070b8a2742171caf31b3a2bd2092d0a50ad2453206cc08515ee076c222878f12be313c4b38c050faa1a3c4d682e505f229bc06c8ac30efe0b8c570829314aa11f40928ddb15e21c0c57989f920e61ae2149c08515ee049c50281130626082c61583cf05250b8e178814b0b56036456182f914de0b940428af703b611143c789691852259c60280a3083e1a3c4d6849314aa2814026835f047a09044448af3067a04d4615870302ea2bc40ec821510820a463a6844081b30be453782f105ee021457b81db088a1e3c4b38b510faa15ac06c814b0ba21c343628af303ca077c6ce807f00322bd428184c10aad03660428af703b611143c7895f003e295417c8a6f1666259c5a88961135a2b84386871915e62bc44c580d88147021457b81db08261ef40d487bb0eaa065c222878f12be2ccc72f8345153a08dc26b80a30032105414882e289af2bd44c980cb15e5028e0ed84130f7a19746ea8ae10ac6124c52a80a30352111472f8a9d068a1eec3aa87d509ae2bcc1208a6f05f213b226bcdd5021e2b844d1834484b7035c61541db95f2135c3ce8af509fe2bc4365808515ee0f8464a87a114aa2a74193837314de22a45798633041e1e8454e808515ee22a4579835d0d1e26b4069878f12ce257c6478b331cd6096c638870d15a62b0c3558745090a076a319c08515ee29541ae863289af2be4105879d15ea13fc57886cb07c2021457b8c950f42295454e835d09ae29bc4548af30c6731c43868ad3158616264df878e89ff1a3c27f822d18e913fe3d083e1010a2bdc193834906e60dd45378a550626257c6844313953a))) (q (q (ReplayFast.packedGroup 6 0x11143c8896117ee00fc54381db1c1626b457a87490e96110470281630cd213ba0f5c66b011e1ee20edc03f150e036421e416392c22fdc17787b881b303644f08a1a81b3076c0428af7007e2a1c06c879112be2ccc4b0889b002a2bbc334866b05fa1e8454e812b081639ac72f905104aa13bc271883710be17a42de40d981b22be43d0816283b700fc12b4163953a036457c879d1d022bd206cc03f150e036400a803f150e2bbc4d6820512c2259c5fb8b511c1628a40b18af10e9e38144bd4163802a2bbc0b1866b040a28a401f8a8712c22fdc70589ad092213bc3d28af503731d243a58440835f16dc3504163802a08144af871915862bbc514803f150e25845fb8e0b12d224745998c37088a26b42d98e7305c60bf4277833b088103ce08587dc813f0ab445188db127a0f24034817b02ee04843a8403f81e62bcc01f8af5002a2bbc3d28a9d1c0a28a40798af3013e2be40428af7088a1e444af8b3312ce2d444b08bf7002a2bbc4d68f39099d04862ca848503fd03ce01f8af50dda027c1ff40bb8176151204fce51007f1cb404f92a3002a00fc5708aef0f4203ca04fc015007e2b84577809f01e7321454e409f87c61b7400a803f15c20c3c57789ad088a08144b0896712be2fdc5998c4f0e92027c12a8bab153a0c1479c874b19da11cc42c822101e61b6413e820104862d12079cf390e960e94182885702c5027e0428af7088a08144af8b33007e29bc04f8ac3003e2744079878706861c1c1af40f3807e021457b809f1586007c52a8015040a257c6278ae11c1e33da04fca6f002a08144af8c4f12c2111401f8ae115de027c079812106720054102895f189e00fc5778ae1088a1d24599896117ee26b46768163153a06bc52a8e0d19ed06be1e784450f5600540428af706ea453c1948ad3251e035c5e841638cce3ce43a58868824300545778749040a25845fb803f15c226b43c38ddb0af215ec42b85450242453c54e8f390e960e92090c015040a25a4614895f1666259c647844515c22bbc52a89d1169601347f285851ef613ba079cb33007e0c1c11c86d9101e0d0c473827d02c5027e537820512be2ccc4b08445007e2b84187820b024203cc11c81f50686239c04f816393a2376c8a78a9c81e71d2c36e89ad01e6087c42b88528243021457b8305153a0f3c7f4832d14aa274412d40f3840a25844a98e82813f005401f8b5315c100fe01f8af90aae1c0c01f8af90aae08144b38b5115e61c6c6ce8a6e812b1f7c598403f810a2bdc3c6895f16661cb43d08a9d007e0254537835b1afe365472f4095802a1f2c1f08373066a243c1fa81eb0f761c3c06e403f807e2be4102896716a21cb42548a15035e2bca01fc09501e6027c20a8a9d07ea005457784a90b56021457b8967191e381460d899315e6130c3818ac315e21c3c537835b046600fc777409f81e60bc43e5801507c2027c8d887b481e712a40428af701e6130c00f8af314aa0d74090879481e703cc57984a9010a2bdc3c6812192ce2d4450a40f3958613742638a2d01e6058c53783730241058e2638a2d032e0054577808515ee1374254872d06b61e544b38c8f02420dd452a804d1dde136c2ad8163035f1c0c9514163807e1c0c578403f810a2bdc00a835b0f2a257c59985ab090a11ec3d0803f153a1d7c72f80d3094e076a090c08515ee1cb40908af10b121b2c1f083270416089426a8ad30f964322090c227199a0c9c63c8b3a81e71314561872d010a2bdc090852914de016c1ad816306ea03cc7a74163810a2bdc25484c50f2a259c6028c8f035e048420f8a55009a136c0dc80d502c61ea20dcca55010a2bdc57c801515de1e544b48c2918460c3c4d680d70132219c94786950ad906be0428af702420f84124837514aa3bbc3e581af20de1c0c04c8af1090a2b4a0d7c20b0646281406a82e5037206bc229424987c2048400a808515ee0924193809901e6082c04d8a55140a07040da85d68a530dcc3848af10b121b2c294458995f2155e396809689bb1bfc26e4529810a2bdc1f08249064e026410584d515a5137611b84a915e61bec5a88967040a2be47408a1a884b005421244cf885e2bc438d831514dd10be3a7897a87ff1e9457c8a9d060a102c222808515ee005457789e10f2219ac4af82e1966604be82887e68113071c0878130802b021457b801501122ac434783570f22257c5998401025e2be43d0879d153a3f6c57a830519921d7c7c68af311121c0c80f86cb15e104be0448ab10802021457b8357002a1e444b587f112be2ccc4b08bf70b061a3c4d68d150f7630f460d83ff078204bc2d58dd51cc60b8426e82cf13b904be0448ab1010a2bdc00a858306ae1e444b08bf712d61fc42008d1507fe0f0460d8c3d0d1e26b409784e1074a11045f088790cf6023426743ff885610a43d7905307fe1cd21f1c7a115f10cf62e48a3c862712cc25f86970ff50a4e28f852323d5009646886f6802b021457b808915620d5c569868f004a2be43d08a9d002a2a1c4a2831316f900960448ab1010a2bdc5698357085e0cf434484010c7a259c4d68c23020a2a1c1f183c1074e2d440128089010a26b436e852901fe01fc38d85130e0629bc14989d68a530cb4194822b23a90f8e0428af701122ac420083570d1e26b41f1896b1bea14a219ec08515ee0224558840106ae) (ReplayFast.packedGroup 6 0x1c2c56c40838e16020c05c8725054a139406280a90c720022062c08301721c9415284e50bbe0022054c0830a8e02e2041c2a5010605b400a408383aa020c0548ad5018a2d8401840c5854a139420585cd16ea2a2402f84cd14ae033c51a834f1fa6167408381bf06821c7c4478893000a2d4411a879d23f102a60ea80c501522b62062c0a903aa0a9427285db15060ed4018841f0e2e1c9456b88d514d502a62e980310fa6017c2668bf51c8a04f40678647145e12548cf4083802a017c12b8083018a02a45428a8d151e27dc33786d102bd031600a8257010607540188ad515122bf45718aff1c8a295c02f82a509ca1c9400d8a71046a001406242578fa200c2041c01500be133401882a509ca020c0548a85151a27dc3f9866f14921c942058c1305d102a62ed81d5002a017c2668031054a139400288f9015215dc337825715b239146234257802a075405482a509ca176c00288f91226017a054c2a509ca176c002888f00622b4472285df14a61e6c205834f07023c72041c01500be0a942728a8915fa2b8c3ce8577046a0ff400288f91941017e02f872303aa2afa02fc72301062b04018827300621f4415284e51502017c0418ac100622fd41c0812a80bf020c56085cd00620a9427285db207a3ee46788a81149e102c1a7805e810700c415284e504d21c8c56285db0fa63ee44c185df0f36293c6788a8108160d240028da08063176c018871f066a025a018c01b046a1c2c0548031010502a638e80a904ae0cd63d180a88107020c1fe82a513d10a8e458818a81530a9405487eb002909a633282a516ad02a6041870b15fa1c9453880a915661c8c562803107ae2b8a0eac01d0bb5062e3cf80148153006c05440d18f3e0752054c08314ae08d400e8ad50e4a034457e87110151034604182350dda0a94068888f24e903460418a57003a2b5415284e5000a062c5444031803608d400e8083054a13940188aad15aa29ac05c8ad91bf21f5a018c01b046a016c04180d1257209a455b8afd14ea296c0e9836b054a13947a28031115e18444168a2a84d3020c13440d1810602a61528b4e81071c942ed801d01522ab40688a830e16020a068c0a90bb600745358aad01a229441b582a509ca0ebc1fd89a50e161c5c05c8ad915ae00548d58c1d0e9e22443b088af0e9a3a5c45b40d18f9e2d72054c2a509ca176c2ef870b0e2e1f3c392879b069202a41be91b301a20a8c44888af13c2306c32e90ad002a359433786750e9e29b455789a914a61d341d788b685470a9427283051e3e397c76891ca81530a9427285db0e1602a453f83fb0f9e177c3cd83490d0e0344024801483ab0e1400a40d18f9e2fd439287170e461c2c15284e50bb6174c182840b17b604f45fb86110c8e08bc068876b0952445c15284e5060a1eac603891f2206299c364824103aa290a134c2a509ca09a415189d484d30a94272826905470344004426980360a9427283050b9a102c5ed8bf7146a184488182a509ca102c182833515662aac5338241148601343dd8893112a1d8c3b08c05123a09a41358d7b05450cd600d8235054a301c272413d8b9a168c822813d14690c8e0268f3485c719bc12dc7a7002906fe2e6825b037e1692152c7130f4a171a14dc38515a1096e2e6902284af1e7c04b8234849300ac016831e810b1394553405789f213d44f5403f86c6416200ac015150e015c57c8085007e2bdc5588363135a1a24611929d0fc504ce394830302650886291882e8187031c2b340578186286a010cd9f1dc60e9200ac03f253a0054577803f1562139c02b8a5501861ef43dd8c1b0042088457c4021807e2ac400a8aef03a6021457b836f135a1e44800802112d225ac1e0891d0fe210b41628f490ffd088601f8ab1002a2bbc0e9808515ee0dbc18787ab0f2225a44b58c29123a1fc4216842b058a25fc15288771146236c1e6806902f605fc3508d550abd015e0618a9d0f42015a01cc0bf0071081641084bf1ce20b3c1a24057810a2bdc01f8ab106ae4a74187801515de26b457c820515a64a3c58e802109c206dc31e80570f5e0f0460d8220840b021457b801515de00fc558929d15f210941ab80c3153a26b407e90e321b6184429883d92316076c1058a6f040a1ef45fd896112ce0f045fb8c0505861a0c3ff422192ae275a02bcaf9002a4a3c02b87ae8187021457b803f15620d5c061421f87f61cd4213883708820a6c7c940c3810a2bdc01f8ab1002a2bbc3c88e1d1aea25ac3f88969123a087c0db83fb135a030c0e98bf1085a0eac1d6897f1e920e92061c015010a2bdc01f8ab115de1e444af83fb182e35d4599821f036e2584005cc1b060a030c0058566843f00fc55883fb0f7a00fc558808515ee0054577821f075a0eac1fd89ad0cd61a4c3c8896b0fe235d4216897f0a4a0e9210fc3fb1ffa3872100c7830dc631920fac2810b79015e093808515ee0054569803f156226b42228c810f220f041e1896117661d34226881d00ae163484d859480af049c02b84b514dd015e01f8ab1078226b41e1874d00da238422687f9010a2bdc222801515de1e444b4891d12ce30144b08bb3185e07d4107805683eb3bd40ff8051084e09b20edc0fd22e10046008884a81b30c0c295403f81b22be401f8a87010a2bdc222879112be2ccc260801515de021406c8af915ee)) (q (ReplayFast.packedGroup 6 0xf5c0dd83a1073205c40aa81e9812a0e920ddc7331661054e44e839b073205540a9873304f60e943e08673097d0686386839280f718fc2e0400d8782068400686ee80c30f343248c710f42062c04281e90b3e12741f4871b0e060d8c1f186bf067500360d083fd0376003403d807d147900360dd81a100c200341fe82870dd60ae45d6890c850f1c0c1e0833b0da21f541c9828706be11f412c86eb06c60f8c26e820b07060e042598e8516dd0e0e17e820b03ce39d45aa8efd01ae0ad418d83f511022ccc5a342878e060cec1e085a501ae287c1b182fd069e1bac38d820b07c60c6c5b68d9c83770684381800d07260ff42e485e107020d7c0dd87870f0617841af85c907021c0c19d8dc70e0d06ee19d89010e0d01860d0800d07fa01842f0835f0b920e042cd849d07261ba4381918306760d8c95e870680c306841fe8061093a1c0c19d87d50782006c374871b07c609046ce8939112e0e0c24b807f057606ec2ce918306c6137417e8b4707ea114c22781e7071906ee3ea844703be079c1af83591cd6021414384ed00321ddc0dd449783ca192c223c4530d820fd465643838faa0bdc3bf8efd18be0794363406187fa0684030849d214a421c04287d5078218cc2d187030676364c32e84471f5e158c7508daf0a71018624e8061075642941b19087010a001444789e10cba19bc1c08f5b1cbe0ade38d84dc834300341fe80d508ee192463887a103160214055840b056e093c51c83e106be15a41b1834f0d3e0e042e481230b3e111c2a8814b18da1dbc0d042b78f4202140c58c710c920f340f481b50b3d07a62e48dbd070106d63d086490f92168c06b81b501fa0e0c1f441b5810a0e9c1b184e11b961ac434384a1110215dc2368b330b860e02006c3fd0bba1c6406a833901ee1f243248c710f4215ac2cf86c70b46063c0428497091a06d40438a3907d22eb40f4872705660adc1e6836301ea0f8c10487810dfa0032062d0db092a173c86d90550a6217e488f8187044e0312115c329065a08ac1c743fd87fa0ce435d870b810a1c0c00d8b308d770ff419c87030782096c35d833a8e132edc0c547078e360f8a37fc7a107551bbe38186ef06751bee381801b087a1eea377c43d13251b96381801a8dc70bf41b146df8e061b7a356c6610ad90ff636e80d507fa1ab236fcd9d06751aee6f283d887fb1b7406a83fd13c11ae66f388028d6b1c3c1f146b186c6138468146af8e7e1132356c7a101091a5e1cc83a112821a5a350c15502a6276a34bc15509dd1a561e680850d2722c41ec454f8a9e0582346c6d10eb22e7202bc8e5095e254c184805701911a2e2908d1109b91a262b8901917250d4e1ab835307c51a1e17f8f368d0718cc2cf4681955e2ab42b789c6837f1e0c0df41e18e5a0782001c301000503263c380c88b731e142dc419b8cca066a33fc78516cd19f625986b88caf15c495045f98bf2195a333c5f90f5119662fc868a8a1717e432c41618bf2142a00ac1610029190632080148c8b191400a46438c860052282c5050029193e34080148c9b19fc00a463f8cfa005231dc63f002918e631d80148c6718e400a41bf8f0a06fa297c52f09b10d2e200834a8477003c11d41e18dba0782001c0031065183e5b5917a83ab07541d544c186a213021f6c35b07d90ba6174808485af17e416b438380f60e0a1b0c3611375004e2e780128c1b49ac1be45a1a13e040a134c26907ad021e2ee808684a315c4128435586e2219a044c3550111044601585a08163148c058406380c604422fbc02d125917ae3e68cb68bd300bc45c45df86e633022edc5e12555175e3288eb28ba71a1459445cda11a0e022e3cc3507ad16268ce83388b0b35e41be455f92ea02122adcc0f07ad155e5d083d683df07bc1e645479c220f8a29cc60f002914a6155882e818b452406244f586ba296a00dc01b1ea5003600d800c89cb006c50744e1803635ba26ec01b1405136e00d910a899f006c8de40ab803602aa04dc01b0135131e00d89ae88ef006c23b44c3803649b225ac01b23c5111600d8ece82a3006c0a8443d8036483a025c01b009510b600d9194884f006c8c0442580362f6220ac01b22510ffe00d908087fb006c3f6438f80360e3a1f1c01b14f10f6600d8b0087af006c4e043cd80362aea1e0c01b16250e3600d838c8757006c58b439380362b321c0c01b15d50df600d8adc86c7006c548435f8036297a19dc01b161d0ce600d8b08866b006c39542e99546372455042a580362c0461e866104e71e8c00a4269805e26946b389a88193180c30481a50191095e54986171511093604c8a271f121692045d053011508d600d8b1715522c2c7278a7a8277006c09d41db82b2181a02fc05f21c50756588824d161506fe36686cf10d105b625f874f02a60e920afc01b213a49fc55d413d80362bac66a8aa681e3006c5758acd15220e4c58440d580364482067c01b0f1a2c5a062c0f101a902e6253894c81531e3c0838cd88107006c58b8aed221e23dc2da40798b1a163c07188b880bf436c29881db142243841ec8f5c80633c1c3a0401d87c214e200dc01d054a13942058031010609cc4c1801b046a0ff43de401d83aa007415284e50e1602e403c401d8062020c02f82a509ca176c81e8965003a2b44528872514d648741828ded06b20d0444a88d9246e) (ReplayFast.packedGroup 6 0xb9426c42258f3a0de413180fd0bca3ddc67484b70c86194c11285a5091a0cb42a59149171e2fac31d432d8f4246ca131c37904c61c6425b832d0ca5133e44287b90cc22b8a131c2630c860de4638870d0f4214a2131c0ff06f2133c2eb807f0b96098c112872707fd133e6388588898b152c0c543878f0e18221bcc79d0b36194c32186490aa2136c1c3812701fa0de42c285ab0f421fac5598a71153e08cc75643878b360e1c32984c5065b0cb411284ce898b166c3248643070e181c32985990f4214a409184c50132089438783fe8c772acc4fa8c1c899f133c196427d84fa2aca267c229099d181e2cd86490c8616163d085848b371e7425bcc71096e16263d0818b0b0b46cc2a5cbeb070a2b8a25bcc710aa2438c0f784b70f42062c13ed1b30fd626c457d8aff153e1b2c182915513c230744e389610cea19cc300875f11360e84271827d0e7d14e639f84e28a5346cc5f591fc896f154426d87a12366062c38d87030f2a257c5998beb24e90fde1f483db093a21842d343e7896e01fa068c3cd070202141fb80d086f30f9c1bc44db82be0d4c8708945069214a4158d1b30f7a136c1ab82b08a530f6c804435386a6480c1e644f183ce178402e44dd83561a8a1d1c6490f5600344de87cd0f4228e43da8aa50a260e9c1d18a5d16f2369c65e85288977028451944879a52021222cc6eb12ba0cb2208c0770f210e8e32887cd03ce16121a7c49912150b661d584bb160509de31c81bb214a0bdc0d18456848b09dc393805882db09f41d0414f84e6006a03bc077029e0f4a046c7d50c7243e4065812480ef053c03b859b075501de04684e1029e0d3c093841f02da021416c8381048a31cc03b42d9869e1374270834903e60e8c6884245870219bc1ec86171c0a121a0b6c14f011a00ec1c0408d8d3e137427082f9029e0d3c1a485390f3a0eac387833b082207cc68883a70e3616242a5914d0ad2158c843827307261b241b18085000a24c4776888f07ea16ac17e83d7024e18ec22c889d113e22d4471874d0ae20df40b6808d0ec609120b6c57d0b56049c0b686b1032e19d400c82d90e8213c478286070c2239d2358c2d509c60d1c412811a82db05540b6445986c6021400289311dda223c1eb84271a56055413c82450e821d8c0b084e308b2209416a811b068d18ee2bf815722c9152e3b486850eee124a208c14f082214e221ac6c914520eac17e83d70cc239bc21a80670a1a1ee44bb89710ec622d42bf857d1c0a131c27782d50422203c4378282886b19843a68a29086a25dc05b8e050b66276a21ac74d0e9e0bf436488b51cde11cc2268bb710ea1cfc3b182830422090c40a44118c760f62179c1e705e6104468844338f9610cc89a841d0f6a10d416e44ed8a9613b234fc4e1029e0d3c1a480410d170f64006863b8f4a02142fcce6f04e5173630e82728b8717942cf459b829e15422c2c5e121de167a2a8c79d001909166f386f50de6091446843d58baa0f5229cc14f001913963d2800c892f1e9404243d384e600320a7c4dd0e1e053a15bc7a514f9053e1a88a8d029e13946fb878d12ce2d4415b913c8663129c4a184bf0c4e0ab404f87511e7216dc7a4414f89ba0d440a783a706920d3c27082f91a1e2a24093841f0f3a1e34549844704e50ade19887ba829f0adc2c483d3029e0d444ca84dd069e13843878a8d1bee1d843ce8a930a422a240f385e10d161f5424b83f50f7a0e1432e86330d8114863c6896112ce2fdc5a887af1c0a1d3c316897a892f053c1a785cd0b9e0f4c26e83510e1e37dc39384e105f20adc3aa834903ce4534687805d170601fc15987411e0a256473a86a50b7d0f560a5928087a70f4c27087bb07ea1a2a1e9c351166229f41e987a115250f4e1a8878d166229f44b08bf70f561ebc12b825a859719242f0859f093a28e20a7c58509ba0d441a784e106920be40a78d0f15120f4c1658a9287a70be46878a890f42125a0a7c35109c2053c54483d315260f5424bca7d08161ef4330818a87a716141a8814f15120b2e3138b5e829f16141a88995069e138434587d503ce0fd42088a931ad62e4c3d786110a4a18c4065812519e229f43c687bd12c2226c20d83991e321eec60d81a50596276a07dca3d01f6053a1e8c3d107a628f2179c7cd22320bcc92144478cc2185c2fa44118faa0f941ea846b0ad244d416e8baf09fd0c86319832087fb0c3c1b38546869f14841b1834f06bd0e0e04c895b199a0a1451e42878a56237a13ac66f240d09ae2658c6d164216941168d98837718e431d807e81ab01341ac826a8197158c32686c280af0e34228400d81aa096c06a86ff001a0df42b880d507220f041eb80970e9618740dd83e30196281c41a805682d7104425f405787ae1c0c36f833b00ae24c2065c28707060ff43ea81bb07c600341be861d07821d2c04b87ab0ae203541eb816b01960cec368844700fe15a424b87190dbe2fb41c9893105fa0c1c13a8bb306c60e0427d83cf06be11840a58492892f0f8c24b837c888f05ac1be857100fa0bdc2858447092f07140f3835f06b2038c38c835f06fa38ec1c944478faa37a448a84ed00321ddc2a486c287071b9404b42878df6025a0ddc71b012d03560dd870b01a909ee8528569092506ee0558085001a0df41e0870b067211dc0c5840b0ae21e2445087470e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e0c2454529802e14a43ce834d0e1e0374312870915a918961a685290aa21c3c3ce801701ba062c5db8afb15122bf4364928c8a531c9c0c5879d069a1c3c00b800d0a5201dc3c98961176615c431288e71b46190c5448e59150118968f486350d9218921a6c70f0e4e0d3432886490b92261c2cf8123097631b21a6c01703ce0dfc2ea85eb0699194638780170f3a003468c818b00ee1e4c4b0895f185e2ccc608865100ee110c56d921d15b2294454c8cf11cfe0cfc62485028ca315c445988e6891701dc67886530ca2197c2458bb71511122e5db89b1153e295c205879312c230dc44d88e70e8e32f462487c10c021d1424583a08cbf1b2c328465395f639bc5504651976e2bfa321c0772515189657d8ad70c4a296231acafd15b2296c312c613193d005624a80148c1b08e44f5460789c61cfc40045ed860a1b2420689c7006a15cc35845e580162cc22a3c2111a65026e2d589e11662102c32e809a8a532b54221852887632b9c2bb91d286a333f42a342518d96393434340cd860a15c40ab810b01b6033208bc3510cde102c17e896112be2ecc44d88e5095e33b45998c4f073609443e08d21022e21a43ae83b1133d175e0d584b68b870bf471145a59492298c4e18a808b3705fc31a4599950615bc542453b8ae214ea08bc1171311008e5418a850cde008a2c4cbbb002d0b2e1658016803b007400b44fd8aee365a1bbc82309de046c1bb428384860a0c40b426f8da609bc47342018222080418d40458c2619842b8896112be25a40db8bb311ca1de448e80450b1a180c2d98fd908ba13f22c2c82702350eb60e883ad0855136e364879112c228a477289c70df213ba17dcad5155a2b64306840106ae25844af896b16661fc454c8ce313c20bec642840d20ca150c00584bf09b5011631280448a932b54294ce6f1531142656a8d811559136e0e98877011513665598aaf245a2ada26bc4d70f2112ae25584731399131617e8b22896f1f0c87344a18e1e480a04dc96112be2ccc72f800b020e049c04d448d8a4635a2016c02f005600b4827899488ff156c4ca4477981226a208ac115097d11b63a287471d961aac1d24419860617a428486e687ef085c2b886cb0f26365c4b08301060630bc5d987470dce17a41cdc5710c3e48ca186c64d0ee507ee071891683db158460c416d8ae21e4c74b8961176607743c9895f0616306c3dd896b0fe21b2c3af87df138e138c277830d0a56250423f8429237e0a9c1d240178f3a00343ce801680ab2ccc74b812e802f07bc0f683f7073601540c587a10b56005c38d878f236625844af816d16661e1474b8fdb183648fc19f90511b12284c00581fb09c647fc08586d70a5507b60f683eb86ae07ba0f6c0551a321e8400b818b0f2205b68d9896108323f6c2b88e351b1101563d091b30e06062c00b870d03de0d5c3c883570dda25844af896b11362ccc3f88fdb13d2306c74b816d0f0a48fc82880550fce1b2c39d8ad715422b1c693869682db0d5c0b6857111ce0c145528a97154226643af84851a4e135427791bf03da11020b6c89b15b62a643af830509c6239c2f6860102d90e6e3ce839b07d60fde38d835287d70fac1cd87a123661e444af8b330f421c6c5fe818a87d71c0c1cd43e98c3604421cdc01703161e840f791b307360f6c3de866f17dd0f6e573803b15450e6e38787bd0cde2b445728ae9153629b41bcc57101a50b9631f85be85731b3408842a3985e2ecc473850916d102ee627856f1d523b4c937830b01750a7e2b7802284fb193c00c42258d1e22220eec5711d69046633c81191f75052632f8e07017104ae3c282fd060e14944f140b981721d9207ac1ab1001005e07a80170f42052455940f58f4207740c5801701ea1fac54f871b025508265748d731595036618080d883c7244c57141dd844a005c54487a1054629f20dac1552469063e17f873f0fca21c45e4844c831308445ac41498fd6062a080c70d151903d63d0818b01ea005c34a40f583161e84112801701e903de801875281eb27a4270866113622dd45598afb153e2a2493483a90f1e25844b5889b0fe20e6c60f842b02ae180439a86911c6501867f684ee809318641d240178c92089400b85e100921f243d080f70ad61b1c0f181dd18e2170c1f58db705660ae424689210a921e0407a82df0411012600b85e10c921e743d0818b236601241e08385070239d4638806108ee06d2024c0170c9201245ca8c710f4208941d380d723661e74678807702021c0c7b4829e820308943d08649172a31c46e58e7500ee1284080846d14fa3234083878f166a397a024c7a12366005c112818b0bc2192402485a302031e841128cf100ee035c63883a71ed103464f68048802f192400b85dd0f9215ac7fa86c70312168a00bc79d0f42040400b80d082031f243248225130e17240a487b5031e3fd442287030ac604020a4c5c90c92167c3e4814908da048a00bd1b3044a33c403b879112c2257c61b8b330ffa1ef460d818b070a09f433a8a85155e2ba454d84c1226e283473f83a909c6042c00b852a84c70c342a24225844a0f6c8d983e90ca2098c87182e509890cb636589c685cb2514131427d870a294a131c79d04c608941ed83e90ca20fdc2a8818b0fd609f2131c22507b646cc1f483a70aa2136c3e4856903de45544b587f10852) (q (ReplayFast.packedGroup 6 0x34c5528a991332292c36585710f1e25845d98747095e00d41bd807881a7007402280170f3a32540c5841f022a18446e782990f1e034c2b889a515b629440d9810f0e1a3d8a0d9c8a915b1034e3c7896112be25a45d9830b185245f40698adb14ba033403c41239496253c54d4115803a1624022c551002e007402286490f421e74039824f022a29cc5838aa114b206cc2e4859f08ea22a4582870d158e048c68484a91af906ce00e804500e6005c12783510f2601cc0228017003a093c1a88115151619243d08aa105fe1e740c58ae50aee19bc52c8b0714e626d44b0895f186e39fc7198c4f1d5e32f436c8e19021a14ac2268513147104560398045002e0074127835103161e743e686490f4204540d9900d0b92035c2cf8cf108ea077453b899114ca291c1288bcf186e1d1c65e837f0f69077600b879d042e0c6c4438b4d0dce1b2c1d141b3822a01cc0228017003a093c1a8818b0f3a1e840d98a6d14ee390c27e41b380e6005c00e824f06a2085c00b801d0f9a19243d0879d03662a94365878f12c230bc61b86e708ea169c3da80d7074e34320d9c01d05fe085c00b86490f9a1ed41d387c4822b01cc0228017003a093c1a8818b0f3a1e8420f899514c62a3c53e8a4919e20f943868a81009a34240878d96808b1e74006804503150426365879312c230dc772846d1c6501160398077008a29cc53b8a6314d61b2c945404580ee01145458b071b462b5c7af89b511522c143868ac720421b6436b840b0f2625844af8bb3186e06cc599839b1d5e12046248e6b1cbe11341d2823d022a14aa022c7a100ee33c40228adb151e2a9410b85710f1e25845d98c371dca38cc0ee8eaf05720c6a022ccf1003a005c02281e700ee01cc08483f7153222a40fd8ad88583085c3658c2f186e1d1c3738da70636120c1d98a23214d07ee10b878f1b2e25844af853b186e2ccc2ea870d0636397c02d85f2808b07ec3d0804483f701dc56d8a8f14ba2de458d404580ee0074347810907ee2a6452888a9008a1c3456c410995060de453e400185fe03942b88c9f0f26187c30d896112d22ecc61b8e7f18521644757831b0d3617dc4208805000204240ec8f98808b01cc1a8878f12c2259c6178bb3186e323c3a3802d008a2a0c54085710e8a1214026899b03f61642022c78f12c230bc3a38967180a30dc3658017083e085c1fb80450dce2afc65e848305e501163c78961185e1d1c4b38c05186e1b2c00b841f0f560fdc10b86e7157e2e34502848308f60b04176824b01b221ea00ec79d008a0d3400b83410f9600721a0c18b06820032087c40b12ce257c6028b330e8e31240874341869a005c02283e100e61e842199127069213e2087c57d0afe0c14203833f068208f411c810f0a71101e20484070bde0a5c830854489f313e433089e10cc226645528aa114961e3c5db851b12d22fac3af8d89123a104c38684bf0e8e186454b8615074913e657d89b114e22bfc54f8a57060a102c68480d312be2ccc6248e6b1f0608f411c8538869b1e7400687a1031601cc1a684f889d71c0c53a434d89d61e843ce818b06b60d343d0879d00e61c0c1f4452996660b4a275c7a10f3a062c03984eb09f329c47378a6489d70d6c32984eb069b19845f589e1069a48744cc84f889d72b5457f8379153d01163ce804500190f965478a6314fa22a4546404580e601143ce87a10e060fa40c583e51a910fa65388aff153e22a457e4367954a34dc55141b38ae22ecc61b84af1cfe16442c68eaf07d101163d0818b0f3a01cc3298045036613ac6a44045808a062c3d0865300e6352403b87a119e20d9c0c5879d09d733c403b8073002e107c3d58661225a0d3423f879119de25844b49105186e24742754367802e1e843ce8073083e2bec5388a8915fe2a7c1b3878e808b01140c5451b8cd21d743dc448b9a32272a022c48b00e600243ce80770f22146c0228ada8a3701dc3c88961186e11fc0398017083e1eac27c8a8315ae0bf49088a0a89f319843c887b90eba16cc4b088e50c2615c48518fc50c0606dc25780bd09f227ea275c51b0495122e03b807315f629c45448ad507ee38aa219c01707c21f2c893895487cb44b46c48bb686cf1b2c10b89b112c2259c61b8d33180a1d1c6d385cb0b9e1d141d98ac514ae0bce239804d10fe3d620d9cafb14e22bfc5718a8916ea0d9c27e41559d5e20ba09cc15702aa131a039c71b0f4206cc39382f300b20f9403b81390f3a1544678807313522b945748a9b1db22a14529879312c230dc4738747197a062c29d837f18e10f9600b87cb07c2243c051854103be0b746e84073831619bc2bb879d03661c9c1798cf10e1e34640398c4685e70bcc00b41b38f42062c09c81b315c639bc54d41b3836601dc2a8818b0ca633c43ce85770cde365c1a6c9e1154906ce00b87cb07c2243c05187a103660d32193c01707c231c209cc3270e3604e2193c0170f960f841b980a3121e1e840d987b5064e08a46e7834d8e4e10ca09cc70f069a14a409c848a86ff005c1d383e5062e144c10886ae8273005c17c837f0e4e005c2e7813909d6062c3d087cb226a196421985bf08ae31b43d98e748273005c3e5844f08aa0f943d98e75172a14b409c87811fa23232245c55103161e843ce834d0e1e122c5db88ed17d5122e03b879312be2ccc67889f514ae) (ReplayFast.packedGroup 6 0x1e0c36786cd028e49ba0eec0010d1e2714567929f16221b2406ec78d09aa25844b38217042208645d982a3191e1e1c4e786ab00d21fd446d8181133605fc522804e803b008c00b801d03ba037411e42998f1e25845fb8ee50e9a1d3c16383a50d5638f206ec21500460372128c6c90712093e77c897a847b000458880010d9227142d58215024e1e3c4b0896712be3b945a88b3307120bf447385750df23be41bb41dd802e085401181dd01bb1e3c4b08c2f1dca304406e823d0d92034a11ec72714e9077600b81dd042b1c9c1fe41dd8002008c58886c91f0e131400b401d802e008c03b84cd003a00044e28a61162203943648d2505fa25844b48b231b062ecc61b8ee5006a30a42b98b410d56085c10c852b0fea014c5da844d0b163d9200ec78f12c230bc608801c831717442b58ec50d8e3b240a5401d8f1a25843a78bb317f23b9406987830f0a1b240409041003a296a069c74f17f21d341d286ab138e0c0c2f48c7d16b1005e0008023152626540c5878d002e25840ee812701a507ee3ea81e704b21b041d3844a83bb00045468a8123d22a4c3c6896716a23bb44af8b3312c22ecc54584d5055626545248077066a09540df87871f0625ec31880e31b1906fe3c68961185e24fc4738e7d0255062e00b8727004601dc3c7895f16662a345318315056d0336066878c8047008c1be836300ee0bf40c5409380020eac1eb809283171ad4000870d07260d8c19c83ab021f0034087857104e5043e3a78217177e062c36786cd021d062e7cf8b68828f1d3c087c74d0221024e21e87c70799008e000809315be2a0c03b8ad7134a008c3c8896112ce257c6118c37000a3014599874f1532062c53592110e9a34f416183a5021e2b442ea870d00b626dc77c8c6712122ab425f80d7074e1f540f38535028e118486e410f80022a0c56f80770f22308c4b080051532062c4af8c4f12ce3014093870d021e2afa0c5c00115be26942218117936e2ab2087c00115be2a0c3a78c37134a29ac908874d1a7a0b0c00183a510ae334c12f84be81bb085c7298961185e2fdc61b8ee50e9e0b1c3a68d77074a17a449b409381ba01dc011870d01261c3c3c98961021e000461b8bb3185e2c2c5678ee5000229ec8d2899716d23bd44c78ff70a4a0ab408841158f22257c627825f0ca9043e093810904e503760008a93132a024c011812701ba1042049c01700ee025c04941098f2211fc066c51112c1024e0008b150e1e000458589c514f604241fb92b08047008c19c836306fa0d7c3868393120a1ad2011c00100ee024c01189a515ae294456f82fd0e1a2afc3c88961184630bc61b8005136e1d3c7008a99155a110c53592110e9a15545c6898f0c1902a63d28aa08047008c0498077015203344c6879301bb2584069c51104e502a6000870d14c203943c989611766195c1394023800219b404980770046025c000868f138a2c549308a6105fa039459185710c7e1454567879312c22ecc61b87450e8e36342cd8c2c8127000403b80230d1e2a4c5458a830f22259c64780170ece1c343a6870f1502121452489950b561bb453185a523d636ac254853711b6237438088bf046e12f45c68573042a46fc22040738c7e145200ec01d0749008e03b802306720d8c1be835f0702003435a800105fa0eac10b85cd0fdd008e03b80730046294456881130f22257c627898904e5008e000802300ee02a44da8093161502a6011807300ee02a423f879112c2257c5fb8b33189e0b1c3a780d3019b039406640d394a6398c08c81bf24e1033603b879112c22ecc69d8272815300047c3800114c2039417e800105ce49bc53d8727159d008e0398077132a2a2c5418a850b321e4408c895f004609ca039c01700ee025c039409394b22b942b781130bcd00763c88961186e2ecc0728e370d56164433f801c80e700049308f87098901160828a94803b2c8c73e8301060617a200bccf50003005c00083e1003a011438c8bbb1b9e0bdc116819308b1000600b801d0002192451c801d008a0004165864900e6024a000c79d001a01140c587a10f3a01dc6788001153215c438183668003000402287a119e201dc0c5879d00e6034c38183e5015229dc5358a750da24082054c045002e007438187cd0f42079c2358dcf05ee114c89a83f5019a17541ea82dd0d4a02a42e040d3803a005c00081e7008a1e8467880770e32062c3ce8073147213fc7e4865d0baa14ec38183e5019a29dc5348a6d239229d2066c01703161e7406689bd15d22c3406e83ec819b14ec69b81b315ce26e408b879280031e84678807703161e740698001153215c41b34001802e00743e6804500e60e3408787b5074e01dc0c5879d000229dc5318a6b148e15c407280cc821f005c00e87cd0f4211ac6e785eb05ee077c35b8501089d000600b801d0f9a01143d08cf100ee062c3ce86dd0d1e01cc20f87b5074e034c1f2800115b60294586831917e60c52000c1b30ae234dc52d89b90001034e3818044819b1a1c36884ea808b1e74006801d008a062c00b879d00e61e8464a832701a62c1c56b8aa114b229cc1b88571136a0c14205879312c2257c25780cd1cfe2ccc2958c491cd63e0c11e84e281a7005c00e80450f3a1e8464a818b00e628240698a7714d6299436585711aa1034e00e8045002e1e743d08c950316))) (q (q (ReplayFast.packedGroup 6 0x18a06fc0010f1e2a242738969123a2a4c12b8661176e2fac3a18bfb0b6602e4211869c8103014c3ef888480c725a46148441089a210440e8f4301d9014e6278577070a221412f8cd305a202e2025c92b12c1008e61189b6802f01dc0118017009601461e682a50019012e000801700460f641be804b07260eac313836306720f5c029833b03ba16ac17e90d90aea15cc06f805080a7008c02583630e1e00041be83ab05fa0e4c19c810f07c5012e011801706fa0004386833b099a107c1d583d906c60ce41eb804b0e4e0f8a028c00107560f6431382fd1d260f141da823b06721b241eb874d0922003402983a50e5a084471b824310da2f4c443404b8d92189c3a782170e9a012c11d8d83089a1104431891912621fe443c88dd1dae3a347ac81ff09de0724028404b8f0e0c0418181810bd22ef2011c00100962a0c56f878d12c2001454c81890002012c5418adf15ae005c56a8023157e1e3461189a5022e000456f8a830f1a25845fb874f1c1626943a6844110f211340028a9912d224744b38c05186e30bc20f844314d648447ac82c3131e01342ec80d91e4a06da025c0770002005c011804b136a2c2c8838afb15162b1c3c88cab12c2257c4b48bb317ee2f0c599891d012e1ebc39683c513ae12047a481b71d1a165407284c10b6d012e00b802300c6020400b802300c603843c88961176630dc3a7804b185e00b414c404b8f0a012a070c001002e008c3c8895f12c22ecc5678b031cb23814070809b256103860008b031c0a2714887829f15d9018e0008a93132a2a2454086270f22121449f896112be25a40db874f0e9a2fec3c38bb3166624742ca8e8d02f6110482884ee804701dc000802315be005c56a8ad71506269426687911846045c0008adf15061e444b08bf71c161d344d2874f088221e422687f9074a001454c8967180a30dc617841f088629ac9088f5900a215543f086e70512018a011c001002e008c07089b51616441c57d879112c225a46558bb317ee2f0c48e87af012e0f1439689d70a463d240db8e8d0b2a1c340728b05092216da070c01700461c34040c79112c22ecc61b80810e9e03843fe804b053103863c889610f0a1e1c0a3408180021e444b4891d12ce2d444b08c37138a2c4458186c91dca289417e84db11ce400c3358037036e1aac77186290749012e3c186cf009501b6139809680971b34040820080470004549899515122a2c3138791036e1d3c4b0896712d22fdc5a8891d0f5e3a3401183c312f60402011c0011526189c4b4891d1d1a25845fb87af12ce2d445d98a8b0e9e1d0c0db89950e1a2a34512897b097e3ce404f4017802e0ce4011837d06c6012c1c984c305fa01dc000833b0d920eac1eb868f00da03840738211022208640294111878e18c481840e79d4a2da2070c0010d1e0f5c1d5806d0ade15cc2ba80df81ca039c3a7874d088204444118ee50486223c070833f034e046a036c6c90546436410a88511f662324498862f12461d3c06f8eed16d20844036404b80ee005c011804b06f90606180878700d20b1c31880e703f60602025c33b06c60ce40ee86e30095014e35589e6809700041d5874f00020eac364874d06c608ec1eb8053079a012c11e85750ae611342958ee5042224c418b83891062202a11ec6c911ce214445a893112e21f8c1c4874d04c908ee1e3863101ce3a4a029c0010faa17442d5856b099a0eac1eb823d0ae215d42b9863f1e021b141af81c50e9a0394220844d0fee23042958ee5105624c409b823b00a508f600086c907560f5c473888f12620e24512874d08823e3427741fb878e18c40fd858e8303316c0c04215878e18c40738bb883f723d4445851683bb00041c0856f06761b241d583d71e42051c47c893104be289425f82fd088a25dc3a782c713cd051e6178bb317ee3b94473874f058e106200bc017028e2b5a0c4c4e108860ff20a3c00115062b7c3c68961000a378454c406d80da0e9447085270ac211ec25684d2809f1e344b38b51144a0e243a78c8f096648942bc857b18aa1e1c0a3897b097e1fec1ca808d0fea0da402741478cf21ef40d38dd681bb3fcc5128bf70e9e1d3400288e50cde14341c283a512f61dd429384631a2d034e2bc857b00c502361e38f7117f5018e03683a5117a149c2448188803b187413480cc802f0004011868f002e00744da8b0b160a034c3c6896112ce257c611800516a22ccc55080630b56023452c80cd0baa18fc03b89b709223be455a88890faa079c24981fb07ea1b042b4848b0376421c14682f7056a0aea046c00116161e344b0800515422ecc072865704b5018e0008b0b158e1e344b38b5112c230dc5d98c23160a26d457291310ade3c843968d8724e2018c55a84e10f2e202a031c001136a2c2c2b78f210f1a25844b38b51096607e40318a5912be313c13a800515421f540f380dd1a220964046908681bb00044da8b0b0ade1e344b092711766361c61b8bf907fa1e5c4eb40638f1a25845d9856f1b0e257c62784a30966259c5a88c3717f20da48e3810d08f2149c03183a50f2e10c2069c001002e007458589b501ba049c10a879112c2001428880d281bb00045858a590f1a03944b08bb3000a34ec069c25b154100763478023002e00740ee80dd0f1a1b244b08c2f1822034c03b8ee481bb26e4564848501ba) (ReplayFast.packedGroup 6 0x1a3c00b858317ee1d3c64d874d008e178c0be86da808f00b45468ab7002e03ac57385c917ee1d3c4dc874d0a1a126441d8047129611342208c37077e3e2c3a1800511ca30bc3c781d712d6308c10887f1020a1cfc0b3840311ce286418180d90ce60372075c7430f2203b44af40dd8f72023c0ac831109ee182a05ac0eb01ba013c030802d002e1e3c4b08c2f182209cc364878f12c22fdc3a7895f12ce2d441c48b33016a02fe286824e816b04043c7895f0d92259c5a8838912d230a46278727150229f448980e9150a292405a811712f502d62e4862317f60e9c0bd8177017e02d208bc67508261ef2080c78f12ce2d4407b83b9181903de3a786c9071225ec077c40b135503ae06e878f12c209cc030802d151a03740278017000a2a8c0748a5b17ee14343a78c3713721cb43c7895f0e4e2b240298ae70b9203ac3a686e1074a15543f040eb93721d3422689b905fa239c2a3873e81d31f5412c84f1210d037604b80608193000461b8c2f0d92271425384e31286036447390030e7e08444e440638b920b92030c001005a2a4c030804e807f000436489c50602084471b803f062e1b9c0bd822080c300043478b110d921e3c4b38b51144a018c0008727159e09cc000872d16221b243c7895f12ce2d441c48a251666258461b8c2f00c21b9c4c785231df200044e284a709c6250c06c80f680c3000439688e516221b244e282111df21294271806110761cfc034852511ce38cc28c80c880c30864030406380022c443c7896716a20e244b089c522e60afc3dc87bb0356138c06e880105fa379c03140dd9bce04ca027c0e9022e0554016878f12c22fdc6178c1112d61fc44af8c4f12ce2d44002801701de03ac02781010b922fdc0028c37185e085c0eb87a51529013e3a686c9071228943a7868f0b0605bc10b80dd0bc234f414a804f155e0d84529404f8d92013c069922482df2fdc3a78a6d14ce374c64d897b097e0cbc23340dd986e2fdc61782171736075c23a8aaf01ba1a0a075cab714ea03ac64d40ef8f1e25846178c1112ce2d443ea80ef02de1b241c481750ed204be097833482eb17245fb874f032e077c342897b0d821434319416f8f1e258400287a5154503be3c7896112ce30146178c1101de1b245a88389000a05bc3d28a9a82df25846178c1112be313c4b38b5104e60376364857711ce0c0c06e40ef883e29d410b82c301de09ca0aac11702aa0ada057c0af074a0f0c6064155805a2a343c7895f14c6051e5998314825f1f540874117812e03a2088c18b1dfa191c17b810f034624543b4410f8ad6143c0c540e9800200b453d878f12c2259c6178c3716a2043c000872d162229ec8d28b9b0a462a4c4238001138a03a40aa410f80022c4436491730e7103a61d98fd6814f2ccc20588cd0f7901ae000896280c71cfc473402d805a029c035825b00c646cc022c79108fe258461180050089038655984010fc501ae03180a7005a038412a825b00022af44e28aa922460bfc1d48d751c3a306c0748c1f02ce10ac162897f10ee0bac033806b07163dd410f40e1805a029c0368001157a018c12d8234805b1c3c00080a7005a01b4585402d814e01b4000802d0f22258461b8009014e018c8d28001138a107c1398b150e8a0bf4125402d814e018c00b806d00021e3c4b08c2f186e00b44af8967180a1c3420f8a7b234a2b3c087811101c22982088c0010faa18cc0f38faf01961974327890913c200641d384611551038650282a705260382087c90902f6319a076cc4f0aee19bc4428c1504be16cc05c40a78e1e018c05380ec8103313c2bb808109ba0e12076c0011616025c539829d0151034674b810e817f1f54824814a814f018c07680a70dda1e3c4b08c23185e30dc01689b70f1e257c5998a67098203ba053c00101da018c00b8583138a29ec8d28abd0f1e08d44b0896912d60e446178c3711ca24743f880d1022e044405f81d101be029a08bc001157a3cfc82940d180d2148c29285190dce413c3c186cf0d9a366c3048839017a14aa05fc0010f1e3a5c4b587f112c2239461b8c2f138a034408883bd1f16343418b86e7017e05bc0ba878706020e1c215860508ba100c33989fa8223000474b89c5105e0e94087c7df1b5a13ca068c001138a037c06840ed80c61bb400b841f0f1e25844af8c2f186e2ccc01680ed012e001426080ef02031e9453240ef8e9e1e3c4b08bf70a1a1d34239887f05da1134220874312be2ccc4b38c05042e099c4848ef904721eb4277873f0ce61de2076c0010f1e25846178c37005a4694000878f12c230dc633890902f60ab44af8b331df2130453d8967180a107c37680e10e8a2c543f387a5099103860008c37185e160c4178473089a1b2c43f8f590e1a2b3c4c7804d01b2092c160885081bf05f40bf831e81a30d3c31b40638e1e018c000806d152501c62058f8d025d018e0008a8b0f1e265454986ed002e018c53f80d113da01c43a780df1d2e00f460d863d07aa0af446740638002107c5458a630f1e308c4ca8a93002e025c3a1874f0e9a03845fd806300122a243ec80e78cc2367a031c001083e257c4ca8a930dda160c347870d1502014c03183b9056d018e3ec806304650386000841f12be298c4ca8a930dda160c3d686170c461c342268a81103a014c03180ef04661e947944063809a)) (q (ReplayFast.packedGroup 6 0xce43a6874f0d92011c3478363002e160c12d808505fe001449884b9144a063c1f1821712fa102c59288810f7a044442885ad0ded063e0088339018e0d8c00b804704b602140028931144a1b2425c88c90e9a1d3c347858305f21c9c1c9846f09661d5437b914d0ab2044492e8b248223031c1b18085076a0bfc1eb85e3189605cc440889910a246b421385790af607dc20784c680070044006801106c60ce406383d704e6000c014c70f07c6125c10b8005164a102c43186230f7a1eec60d802d0cea3bcc2774003802e011c00880c7067209cc3a6874f0e5a0d8c1eb858306761b240fa818f05fa124401489771062224449988b5071215fc2be8f8d097e131c1d28211134e000a014c7d502220e4419d872d0672031c1eb850d00520d7c074833480530e9424882fd0d9207fc014888f126207ea0c7c363018e0f5c042841505fe2c944bb8971042222d444c857d031d07d619c833b0d92031c3a6874f0e5a107c1eb87ad0c4600b41d281f5010a0bf424888d507c603a41af81ff005217ec4478c6b1f0613ba0ffc789109e225c5a881fb9f060e2425f41f58d9200144988389144a102c4d584ee83d71d0c1e041e18fbe24ec25f416b9c0a0bbc3dc87bb0cd205aa023c011001a1e9400880850672011c19d870f0011000600082d8818b000406241dd8002199a0edc0010a15075600081d483af000416b41d18002285a0e4c0010ef906ae00081e0834f0004685418980023cfa009c0010025060e000929a8303000432b417f80024a7a0bbc0011f0d05d6000926082df000492c4151800205420acc001221d05560009142826700048b940cf8002033a094c001230d046e00091e4822f000421240eb8002132206fc0012245034e00089c48193000458a40c780020eaa061c001157902fe0008a92816b000453040a980022b7a047c001162102360008b0281070004567406780022bb2031c001161501860008a7a809f00045544047801a0d8c139800107b21cb421a402d8e9e0a42008c00100222c2c04b800100222c2c545878f005a258201fc6330faa1724031863f0d821af47d7901b03ca158c63684cb1b3216a2016c005015100a617e86c9089a11cc39f887504220a0a008c047005a00440148afd151a2adc5e7800116220efc5fb8203193500a60088047005a005c3c78961185e3044000878f12ce2d440148a93151229fc3a784e707de0a52014c0010f1e257c4b38b51144a1b241c48c4f12c230dc617802916062af427384ef00ce0184576804f245a15e42bd803f0a89019e3c7896716a22894364838909ce12fc43b84ef11d2138c4b587f112c230dc617806700d20ef40e88715042e2e6c18b875301b2116c50a40618f1e259c5a88a250d920e2427384ef103625ac3f88961186e160c030900307760c0c76e8fa480c31e3c4b38b51144a1b241c484e709de110480585ab0f1e257c4b38b510d920e2459989611c7a1e1c20087bb018644da014c0290f1e258461b8bf71c160f1c5598bfb01ba085c06f40298f1e1d3c4af8b3312ce2d441284011802200a4030878f12c230bc0168c110f1e259c5a8895f0e9e2ccc17e808d04a101860238a89005200b43c78961185e30445fb801100c23ce458f8a7c80c31e3c3a7896716a22a247028294805300445e780170b0600b40238a8d00c22bf404185ab083e1e3c4af8b3309822fdc3a789b90e9a382c220894700521d0c0f5402997ee1d3c4dc874d1c16126447280050882251c1d28835011e160442e88790052091c3c78969123a257c59988230f0e28641a180c702363a3462181290f5a3da2047c661176e1d0c2bf86170b661d9429e808f03b500a63c78969123a259c60282170e863d6448482c303d602d40144083805a011c5468afd13721e3c4b0895f17ee00143a68e0b0e9e2a8c220894704b619843a1861703d61de2030c9b915fa4434573879112be308c6cf874d0e9e16cc0418060816b1eb474640838f0e1e444b08c371846367c3a7874d074a215c10883170f0611cc4a585b312d22474069874303d61eb439b4061989e097c0c140118002107c023802d002e160c5498b1116061b243c7896112ce257c61b880916a22ccc1c48a2500c216ac0418787200602fc1c880b51f1a129425380910b02235c43a827f01921cb4000878f12be1b244b38b510712289459987871f1a129c4a184a50b02229c40f8961186e400c4b4891d138a1d4c03485250a3e0f2c18c80c1214e00442328f490d32316409487b7226d03260008b1522e60afc2328cca816b00043c7896112ce2d4451286c907122c0c6f28e05016902fe0008b110f1e258461b80830f0e400c4b38b5112be289436483891666226c5818aa920ca1294048883b10ea13247358e5f13262fac12181f4816b15f4064408380022c443c785c312c10186000878f12ce2d444af8a250d920e246278b3312c22714576804f0af215ec6ea82d513023722027c6c911ce3fcc1818001138a2bb4041825f0e51011e030804f005a02d4023878f12c230bc608878f12c2095405f80dd14fe001412d8a9481bb1e3c4b38b51144a1d343a7896b0fe2037401b84050c7a0c7404540dd8d920e24512829501220f0c43f877b17f502fe3c7895f12ce2d443648389144a25843a68bf70e9e2ccc05780bf14fd011e05a8061179e00b45468ab71372) (ReplayFast.packedGroup 6 0x2863c989691852258461b80e5238e1fa418c848105521104239884110b207647cc821c80cb077c3ea868f0b061c642c3808f010605bc03381d10d0a1b0477e82f70e3602841d380650b8102860308117062a02d444b896b0fb5012e02780a10095055e34285d10d8902860278aa303be1f5405080030e3205843c786850b9225843608bf70c22192c77e87af05ee0e9c100806504d61712078c0f1000b02140018363018e001444782ff06761c6c73283e281e3000c07881fa822f0bfc0698127062a223c61b889b0da6369c18c841b041a055c2a98fb481e3000c0788a8d14fa011e3c7895f16661c6c02340f1822e184401f800901e232a411740f18b0e1f5430880031546012c77e878f17f60bdc1d3820101e2068c38d8217871a115a078c71b01e108063ea81e72232114c53283f519e241fa0b2c78f17f6259c1dc8b51081a19da08bc03f0406045c0b28a8d15023694542416582ca06d60478067010605be61c891282cb161c0b0caa31536369454b4117807e000c36e811702c2265405f8a8d14fa29fc1fd878f1a6225ac31e86210401058608b803f02c2034c04780c3009e037c17f878f12c2226c0b781b51fb2103470e860102ae09bc2714161822e00fc10b8165007e002480680d719e246cc18c8e931102222c44c89e90bfa17ec89f8789154626642d08a94822f080c01f800900061b743ea8117132a02fc5468a7d15021e3c4b0896717ee2d4420681611506349c5c983b7077219dc4eb41618b9240342cf8f3d191231b424e81610432463a08bc003022e07ee047804f0f26257c599871b03f5045e0048203007e045c10bc587009726640258a98822f1f5400185c9201a167c79e8c8901ae31b424e801902c20af408b8219042e0bfc1da8f68842f292c3ed896112ce2fdc5a8850d042d08663b48741051e469a10bc999154619dc55241178b921f540f380fb0e361aa436382850eee1d0408b421580ce037c1c24213871a113a108c2110f2100fe0c7803e842314a44af41c983c2281a011cab70f22023c4dc802282d729ac26b8ada807f096c01f83d2829f2cc47c68e07111100fe01f8009029e080c001816b017e023c054808300ce05dc02781c90f2625844b3895f176630dc6478c4f0a3a3b2c9038cd30cf2013c069840d0e3613bc0308eaf088105ae347879112c2259c4af8bb317ee226c6478b51189e05ac4ca8a83151a29f454285991502395c2068e6309663c8412f8d6d094a13bc253811503f220ec47083b71f02158426982a108f2098c1cf416b8f2205ac4b042038e32000a0b5c00522722a8c4cc8a9b02d62a62100c7f120a6231a0cec3fb033a103444441ff952a3ab4532414f8b560024347800304e61c640a78a8d14fa2a046fb8a8f0da22e9425881fe829f000c139814f0f26259c5a8871b025107fe3dc87bb081a103c400414f84e6004408bc79101e325844b3800516a2412a023c31514c500fe01f804709ca0f34042814f1ae9011e12d803f008b000c67891b30e360114546907f14c501160228116807f002401f825b008e0214063836306760e04002888f0faa18cc13983c11b260b4c32e8faf06bd011e0018009007e1c64078808f03921e4c4b38b51142a011a0fdc31500c103c6004803f00061c64139879104b603c44b08967000a2d445518a97153636244468aa483eb3604061404b8c3a15c43c8804b1a4506be56d819b15d1058e30b8969123a30a46118661088e1ee42d981b71d1a3d2c05c81630ad90026004818f8e06000a0a8c18902a1040e047810300c102964b38b5101ca02940c6cd9d148d05ae3c8895f189e097c4b08bf7058e30dc24892710f2e1952082cbb30c3a329428840f1951a29f47408a8e8013002434540e187b202142fc800c816f1e9407884010d65002600880b700122a2404689b1156629c47568c2301c100260088009016e05ac3c887a5020a044604780c319920322082c96117ee308c833847f020a06340888a8c831b25845fb874912ce2d44368875713261bcc4f6913d1c161d2c1668704820b2a3c8dd8105157105ae8ee804e82ab26645518a9b14ca1c6433e8a96816f004400480b7151a29f43d28a8f1bee1e3c3688ba318d102de0088009016e055404780610f22259c5a881038f4a367406440b7883e000c08187a5016e2bf457f84d714e102de3c88003083e040c3d286dd12c225a45fb891d0ab604445148e05092212fc49e825b016e33ac6f2851f0ea104467058b0d0e961d240b583a4820726645518a9f14ca1e3c4b0896712d22fdc602891d1c1628a438c8a9704823814248821309de110414b855d0c5603540d740f189b22ae2060c6d113e22854256821b1995024e1218280808f09cc06440178c8a190403f40118e36000e001801106c60ce400b80930d69005e0088003079a0d8c19c80c707ae0cec3648017070210f417e834b0fc615e444889330972219200bc01106760ce41b18003008e005c1e680c707ae10f404982fd0922040c36d834b1106090c060821901e215f439f852710f60bac66f88ad17ee14344f340f18b9218cc0c640299dfa079c278908700fe176c87e8a1c80070044006800300220d8c07882730672031c1eb802881e3004419c833b0d920e0420f8363018e1d3c088866f0aee03c41f1821705fa08fa078c0110e4e03c2088c011018e)))) (q (q (ReplayFast.packedGroup 6 0x41402c8335022b000c3ea809706e60be42a082771aae037201acc2f0d922fdc3a78c11176603cc20f80af153200d408a811781b22e4c0ad8d3a822b000c06c80970d921a3c0328a97090a13540828a4b00b2045453281bf05f2150480a86b8822b083c33182871b550416001863f0faa079c1ba85d504ee1b02032c0030c7e025c3ea85d10ad601940c586c501ba112413b40f381b2107c057879112c2257c4b48bb317ee2ccc48e8105160a2bec55089b523722b5c883840d1c0a28a41828e6b1cbe1d5c3d783310f8603ca082c79112d224744af8b3312c22fdc057811515462bf456c874f0c4e3ce4702874d1d1a0c1408241158f22257c599896716a2258405785ab0d92155c512874f0712035408a803f21560c14087cf8d1001042e1d7878f1a6225ac31e862f0fe21d3c70e8d7502ce28fc21440db8ae2187469d830b01b601e206ec0970ed21e0206ac0d90f1e25a448e896716a225845d98aa315322a7c08d8aa1144a28a45fd8743013e06dc25f40af81ba02bc047804f00c203ac6ad40af8f1e25846178c1112be2ccc44d8bf70b5603544f4806d015e002c0a19117075e17f420d40d581ba1e3c4b08c2f1822257c59981170b5601b406a80ef001629d48db8233060a2cc47358e5f0ce6414405c8239021613bc73f854481ab000c036841f12ce2d446028aa314ca2a84087847d144a3f64120874f032e0194525829701aa2a5a057c961185e30444b38b5115462a8454a874d144a1d3c057410f92ce2d445518a650faa36745528769021e0cd206ec11701ba023c03186c9009e034c34785ab0f1e25844b3895f16a22ccc2068389060a27847358f8d11ce090c3034151800608a41118efd07cd028e00182f908fa0dcc2e4849f01462f742b48647064a077c644914d05be09120a1c99d156e040455a40dd8f1e257c08b85c902820372005c0ef02023f648dc8305081639ac00586d30a0505062e480a681bb000c12a8aa313322a8406e8a9508fa0be40a0859f1dfa025c1ee81a322550506001878f12c230bc17c83730d9211d4373809704161c9c1228f05046e094c60190e8822f16ac08b812581a6023c0278063011a03ac364830509221e3c4b0895f11362ccc5f587bb1836264c8328e6b1cbe0244252800b0a0621d441d845f0b7a3efc5ac411781ce01b408b8e6f15f5045e3c78961185e304408ac10115fa19848db41098c823aca082d051143103de0b9841a81e3000c07e90e30c8a19042ef40e79546266454f8aa10d921e3c4b38c2316a21d3c1c48e0512f6025c073827280431ffc25f802081d3185c35640e59546266406e8aa081b30c3c00140bf8f4a0322059ce57022900de01b80b280ef3a3c3dc406b97fe269202bc679081e1ef2001c0770005012e0f18ac4808f03dc022c3b9136500fe5fb8f3920ca0a52019c61715a9002658689bd15d22b2c0048a76804701ac033401195a2344c5564005870a0e02001c18f000a1394001800500221e946fb885a8023000c01180110006001401f81510f1e258461b8c230f4a00ac1df8cd7049206448dd87e28057299c26b8ab8805302bc27785230a3220dc5ef40098cfa1e4a001c005007e000c0148a8d00122a140b787191501002605f8995083e0e4400480030e322a043c7896117ee00cc20b80a501b200aa019c0bf0006002438c8a810f1e25845fb8995083e0e44023804b00572a0c52485711726349c73e87d88053001401f8009040600cc0da802b0f2225844af8c4f005203a402289131342041455f40459352045c5684029836a000c38d879112c22fdc28689691852257c627896716a2016c07281df0faa13c42108028805700fc1018033036a001402b879112c203a40228127005503a64dc8ad9020a2b9a015c1b50f2200ac084847f15a22afc33e8a6a80af00fc1018033036a001400480030e36015c3c8896112ce257c4b48bf716a2313c614850d01cb45f43d280a115ce2b2458680818102281a050ce131b3a2ba4337820880af1f542f080e903ce13c402d90870052118417b84ed003100ce101841f000a00fc004868f00061b7401981970e36105c34280a501b2015c05a80d30106018405487db01ca15c44b08969193e471c61b8c290c3e11e46ac80a11f31015e001871b03be1f5436e879112c2259c4b48bf7191e30a4286917d022e2b640b5872d01e2015c67f4117976624ac69d40f1957e29ac5288bfb078a275c291851f1d85015e20b81df0faa15a4843805681b31a140ef87d50baa047c24986c1038615a40c381da814b1a140ef87d50b92017436089fd122900ce002800300661e4c4b38b51014902860ec80a101b2210a052c71b020500ce002803f0012011c025879112c22ecc0228a5b00662b62022c02b0f4a1e444b08bb3008a029469d404b8faa17540f3823105e211846f483a708963f22015c4430c3a15c43c88d2312c200ac495404780121f5400185c907a21c6c0238efd05ee012c10b86b7229a1d543dd83f50425012e3ea81e71a1e118422980190296050a023c5c907a21f5464485a300320494178814104250116221816a800b0014022804b008e29f2032c1df0faa15ac0ab4047951a011c001404b81e2002420f8197007e1a3c00186dd00960bfc032858701a6023c05485710e32020c0b787932042019c4b086d517660e6c05085d30169) (q (ReplayFast.packedGroup 6 0xc31986eb0b4e287c04c85690a0a3f7a00ac0030c6607941ef80ff032a169c0d68014812703cc003871b00762cc41578757012609cc0044093800603cc3c782af12d230a4003871b0076007c0494095876e0e9404a89d681e70434079878f12be2ccc4b38c8f12c22fdc5d985ab0076001c36e871b020a1a3c08b84df0c3a2e4c2b883b713fe1c646b480cd0a46275c220816520d6230446e8ac914ea19cc0f6411795b248748d541058e3625a4614895f1666308c2d5841f022e3d2c082411781de045a086c78f12be16ac01d810d0d1e043a086c78f12be2ccc4b08bf7007604944dc810c824b001c01d871b0f1e25a46148125012745f4139878f081a25845fb809307d10496003803b0e3616ac09382730f1e0fa4832811792be2ccc4b0840b0bc9043657e91b71e72419433483051662414427781b90171042638c800681e71e3c01d80f3021217243c780a712bd042e00185c912b628f403e83dd045a1f5417b8b210576094c8c18383143e052c2ce8c890ce24042084c007015e25a4614895f1666308c01d841f0e3645f4082c0e91ed639aa074c0d901d103ce3c7895f0076001c057800b020203cc57e906512c22fdc79c8b33113646dc334830508162cc48288f1901721d2450c41018b9218fc3198f3d0b4616fc25d84ca81e7001c01d80af0f1e25a4614917d12be16ac087878f081a25845fb80939e72419451484ef106e21bc0dc895f1666258444d8e5f1f020c142058e6b07423c64049403b800e00ec3c7871b02a900ee4cc841f0f1e25845d98bf700762a64079861d172615c4156848d022d03ce003803b0f1e03cc4b48c2912ce2d446028aa3083e1c6c38c8a65152e367455281051496013424880f7848200dc79a853f066d03ce54c8969123a259c5a8896117662a7c08d8bfb036e03645518a29083e1c6c5328d9d013e124425f403b80061e3c4b38b51000e00ec54f85c912b628f4001807d07ba08b438d82f720962c8414580e78132460a01dc0d90f1e308c4cc841f01d22a8c3c78a29015e292c4b38c05083e002c54b803b0f761ef43b1866b0e3612fc532887701cb01341208f34807702bc01d8a4a815f000c1ba85cf087100ee551878f145225a46148967180a107c38d8a65009a00dc465824113dd002e001849b0b76042450f40078016001c01d804f018635d410a8273026500ee003803b160a1e4427489b515422ad44b0896b01aa2fdc3f880af123d02ce3c78d3112d603543f880af9326414c01fc52513ad00ee003803b13722a8c55b91df075e1e44610896b01aa00b43f88735085100ee003800b0f1e25844b3896b185e2fdc5a887f118221d3c512803b0166040401f80af00ae0a5426f80d5155902ce54d8a9522722a6468a8dd30ca900ee00180070f1e257c364896716a20e245128961185e1d3c608896b0fe225a4614889b001600ec080803f0e8602bc02b84ef052a21bc1dc8bfb0c2205f40b98179016647d406a8a4d0262043407287870b620b241cf81f718a90396627889b0d92239c18581fd0e520e5c37987b70b6903561fd863c81672acc934863c815f2abc57183af07f6059c112403b8006160c003878f0d92259c5a88389144a2584617874f182225ac3f8896918521d340058a9b152a03946e984e3052a22ec1e18bfb0c2218b40be846702f22a7c8fa8a4b026e0d54130825d0dce435c17440078016001c047804f00c6019c3648035860a1e3c4b0895f0b5e239a003c0030016001c5828aa115ca3aac182840b20fe29cc17c87d50422296423e801f2232429401d89e10c7215a432e842c800f002c01a83db006a001c005878f12c2259c6178bb317ee2d44608874f144a04040574035800e002c01a8aa315ce2b6408c830508161e4480f895f0d960b8201ac007083e002c364878f12c2259c4af8c2f17662fdc44d8b5118221d3c5128389006a1a3c07380af953644e40598a98806b1e3c4b38b51144a25846178bf70e9e30445d9800b01aa00fc01a40078016001c1ed80030016107c00380af0f1e25844af8c2f189e30440808a9b08fa19bc6a68a4a815f03643c88c23099e152c3db91b72156155c30b856c800f000c00580af0c6647d40038aa315ce084452d4007815e18cc34786c90f1e25844b3895f12d230bc5fb889b16a230a4608874f0712001c073c10f00ae25ec1dc80f70f5d001e00191f500162a6c525911501ce177400385a3038a2d8a073ca9b189e2ccc54b925f0cb612cc7f187b70b722192057c00b01ce0abc3c88b3112c21d3c4b38b510aae1d5c139803f15fd00d65718ad5254e02ca005c0af0b5603cc01a91b300162c1455a8aa115ae0ebc182810b0f2225844ec819c82172ad4800920c801703cc01a91b3015e049400589b9156e042c56c400b81e600d409285ab0f1e25844b3895f185e2d445998c110e9e002c01f810e824b46cc5518999152a03943c7874f08d2259c31e8b511e5a0a52079c0af0b56023c0278063024a02a4364868f060a1e3c4b0895f11ce15c408740358b5603cc3478035160a2a844da879112c2257c599800b021f102c1828b33029d00d6079868f015e16ac01a89b915462b643c8896112be2ecc032874f01b7036c28840659546102c1828b33236e414460d810e806b03cc3c7896112ce1d346478b51006a1e3c4b08c2f1822040404b863f00ca) (ReplayFast.packedGroup 6 0x3a41b8899080e325845d980e717ee3ce483280710cca470c04a40718bea1ee431392508027107c003807f1412049c3c6806b088e004a035c35b14e1004e03f800714121e344b08bb317ee004c03580711e7201b436e906504e6026404a87491a6902665c38627036629aa04ac0950f5d01fe03880070e36026c09380990f1a25846178c11019a01fc2a4409b8f1a25844b38b5101360d7452b409b86ba41945fb8f3914b6263452c8a29085d026638d806c80ff000c2e7809d20aa14c486d407181b2107c0038aa313322a7c2af871b06ba2a84525878d145212444b08969088e14845d9891d01e2025c7028a9902361cb425f809e806b000c23e81e70152051406b8180800f001c3818099009e034c00386ed00c600d406180df0f1e257c599807f0152026c0b680708137001c04c804f006a030c031807f0152026c347878f12be2ccc376830500e2043c365901e814f01340cf8f0d1111026e3c78e1d011a0564273809a80ff0264027803501861e3c4af896b0fe2037c03f80a702820852053c0030d1e0264027878f12be18cc8fa80ec80ff387403180d3011a198427383ad04e603243a3874503d100d604c8063009e001c37680a7015201fc3c9895f166600d42b88305065a01c201ac0630f26257c59986ed01761a3c08780710d9600d205dc0a901061e4c4af808d20ca026c046806301a6019c0ac8c170176201c2f740a78132013c3c7895f01d6036c5f5838500ce074405340db800602643c7895f009e036c347847d01db02d4108810e81b702643c7895f1666258444d804f000e1bb4046906501d60c1459880711cbe306c828873312da16f204cc0070e060262065c00306ea178421c40b98006169c2d186e916c9026604c80968167000c3ea83750326079c17882f70196114400c81bd0c9e051421680f91b1d0266059827301321cb48d98b7d000e1bb4599838500e22a6a04cc273016601fc3c7896117ee026406a896b0fe2257c5d9872d000e1bb405c891f180e1d3c4ce80db155902e6077861d03061eb467183fb1c3a10a42a182c50171035654b8a990be22a8204cc007016609cc39686ed23661e3c4af8b33013217240f78fdb13d2306c74b865d017217041678107068902668d9872d17d60262059c0b3000e09cc396807f0dda035429d879312be03b40298ac10a9a2b92029cabf00a62b4206ac0030166107c139872d0f1e257c06a847d189e2ccc00386ed00e2048a06ac78f12be09cc396807f000e1bb40b18ae300a62b12059c273000e02cc03f872d0f1e25844af8bb3166603542b8861d01e61e3c4af8b330dda01c2079ca9716922a8206ac0070dda01c454c40338c3a00ca059cca90165009e001802701e6191c85240b384e6001c03f80b3083e1cb43d783a701aa03ce00187670faa17240138efd05ee3f0c14586a51ac2093206ac78f000e1bb40b18098816701fc00382730e5a184430b802701331e3c4af8b330165009e001870f0ece172401e900d0b3e3c143a082070e0243347d580990a5a009c14740b3800e1bb454f8071860a01c203fc70d000d019663b800280ab007c0014043819a294201fcb850199004e0018375002500562548042800f01fc01f80152366001c5518ab7060a0ebc4dc8055161a1e445fd874b184618840a940558e5a01545be4007802a46cc003806501aa1b7438d878f0166259c4c88c0518f503564cc8065002a46cc01f80070e361c640ff8a65152e257c83f846913ca1e143c383070612183c3b18e9711a1019600a91b3000e240c54a405787f241c201fc057002a03fc5518ab715b200fc586806515ce4a4c58e8e6302321d743af80d50309019607f80f30d1e16ac0328b7c807f03fc551830500ae2b6400a91b301e61a3c00386dd0e5a1c6c53a803f166601947ed8c1b029100fe55b8aa3137225c4455911709be10ec01f40ff84e603cc347805701fe171c08040ff8f1e259c5a8896117ee2ecc079868f00ae005400386dd020203fc3ab89f11326338c1668e570ced040600a80070dba1e3c4b38b5123e203fc36889f113260e2421b40ff84e22a9455c89bd0165015e00180f30c6647d400383210202160c38d80150f2225a4614917d12d61fc44b08bf70d1e001c36e805715462adc8ef8a75222e035421d843e80af1e444b48c2922fa259c647868f01fe10340828aaf14ce29345558f2100ae12cc021410587f602ca07fc68f152a29945258a971536374c66b804d09663c843fd40f3802a03cc8d980070dba264c3dd82731b12284c0598ab881e72a8c55b91df15fa0ebc8008e1c81272edc0464015802a01fe0278007011e1c6c03080cf028e257a01dc00303ce0dd42ea814c802b03cc01d80070dba1c6c00a809300fe14ec3c8896112be2ecc5fb8b3301ce03bc08b861d09be2e4c2c685230129039e23b89a480ff000c003807f07be03fc32581ad01ce169a03fc003020a1274852807f01ce0bdc14581dc820b000c84b86eb045a3bf403f85a70ad20264299850703b9024e205854a802b001c38d80f300761e3c4b0895f17ee2ccc049868f021e042400a81170b8e137c139856f00ae0024598874b0ebe195200ac0030faa18cc1398015020a425c113849d18be2d9485282f705760a1408685630032193c6a5410d8faa3f0c18686bc820b0414073c003093a125437480e6820b))) (q (q (ReplayFast.packedGroup 6 0x1c84901878f12be2ccc0228065099a1b7409385ab0e1a00a45568a6b00b22b62014c0d90f1e25844728bf71766308c0008127000e0e442b8861d13fe2e4c15680331d2e34540148c1b12ae275c03a85230a32164c6cd80bd1cc100a63c7896117ee345474b8b93055a15c430e8bb313fe23940038391080646147ec8028806703644b08bf717260ab42b8861d176627fc4728c23000e0e4455b8055103212447ec80690cea13bc45283c8802f00cc09380170a11003e06c8001024e014c01780c3008e1e3c4b0895f17662ccc02580a9001e05fc0c48c1b0f76011474b857103020e148df8039040a072a025c003000200bc0318053008e1e3c4b08c2f000e03f402585e100be06241c280670b46436c32384752316082c3d281750dcd017e001863323e901661208e9709223f642009047174e1294184858480ab0364156800707222ab455b880d0ae212447ec881902f605c433a85930c1202c42774053800600040938255008a00bc06980c300c6012c1f980a90ae2003c041817f127e46fc632878d12c2257c6178b331d2e02540c483850f76306c01c812b0acd003e003802f001e02fa025c02f011a011400081f4807f187400b402f806a025a00bc571005d003e000870d0312264c04740018006005c003914f0152003c1ba83cf0652035c93980550e06011400081e70faa1144230805f082e08c40da40358f4a001a00bc003001e0dd400383cf0652035c8a7841f024e01543818045002e079c3ea846108a2105c1188098802f1e344b08c231766005c69d89a4803b259c5a88a6915923674565400f806a012c02f8003000e012c01a8375229e0f3c093805500b600fc0f387d503261184228800f082e08c400e80588097000c003914f06ea0f3c39381f30096018c041878d12c22ecc035404b8006001c1e7837503e6453c093803f8f1a2584611804a806b000c003914f06ea0f3c01f805300c6015402d879312c22ecc03881e70faa064c2308451082e08c4033803500b101c6041806b83ae0112029c003000e00fc8a78375079e049c02a805b0f2625846118bb30096079c3ea819308c211441fa84170462039c02c80cd0535012e5d9841f008a005c5c289a4807f000c003914f06ea0f3c093872703e600fc3c88063010625845d981d704b500fe00384430f2225845d9803f008b096c003402f9ad200bc066401f94d60dc4528400f86b629aa003c01f001e1284003401f801e1c0c001804b000e014c504801f00d611f40f387d500b6017c0938349008a01c2025c003000e0d240298a09003e016c03587d503ce1754025406b801e1c0c003805300d6017c20f878d00fe01b202fc35b00c1014e387800e806b25844af8bb3189e2d0c01a4045801e1bb406a878d12c2257c5d98bf701ce01142888ad1157e020402940178a2203a456a401380c20dc405a400f800e004c90191b3001e005c02f871b000e0d5c54a8ab7156a1b24182868080bf000c0af83f32405005e1588006801f001c901871b000e0d5c00380172406057c04a804f04aa267455b8727001d013e1f98002802f16ac0038095002e017c027409586ae030a02fc0070e36480a027c00705f60d5c003835d152a267455b8ab515661e3431387bd12c2257c0db8669166617b200bc00702be005c901400f955603643c6896716a2258444d8bf7185e2a5455a8aad0d922da43a6874f09be0a544f1840b001e07c43de81a50739011e061836d00c1005e02f80028027001c009801700870d7405a40178006004c027808f000e0d24075835b00c21c6c031804308fa005c0bb81d48087049c069808d0f1a28a45f5896112be1ef459981590cca19ac07885ed0151004e00180070026010c02380951412049c00f847d01331e344b0895f1766313c07380cd15b22b444898abe812b000c023804300261f5400383491412007c0f3805b00e301646878455214a0fd4297856919621ef202cc00308fa0bc417b8059037602cc90a842c80b3193413e40478086001c38d805900e213d48c4872702c21e344b08967185e2fdc5a88c11008d01c600180590086004c093847d1a220fd43de801d0cde2b4202cc71b0026025400182f90faa1c9c02c854100e2045204ac0030e360be402180130faa001c1a4801f08fa07cc85286390ad210b4038c64f01b9010e00180130faa001c1a480431412007c2ea81e700b6012e0a6811f04620bc422b8455214a0fd42978fc88087004c00383490096005c02e80710ae218746b4802f06ba010a038c35d14a10176001801705f21f542e4895b02a2028c122913502ba077c02e809c802f000c68881f3002e070420e90a50ad2302a025c71b0026001c1a4863f002e1c9c02c8114802f000c13d81f28027000c20f800700260264504801f0096004c04c80950dba001c504878d12c22fdc0358969123a049c20f855f20ca3ce4157840d145216dc7a48349002e09cc0384017800603f4195822d002e02e204ac00714120d6c04a40998026095438d8099012b000c00f878d12ce2d446478127012a2bf457d90ab15c62b141b28a251baa150c1894099800e026c1ae8a4a812b000c1578a2912d224744b0889b17ee30bc20f8127003e304404a8f39081a41942db8f490bb20c146304095800e476454d8a970f7a0ccc6eb404b8f1a257c627807f00962bf203fcc23088e) (ReplayFast.packedGroup 6 0x257c599801715d246ec52081130f7616e43788ba6802f1e3c2cb896117ee34544b38b510da2264c1c484051655000e00a800b006a16ac3c7896b0fe225a448e8c2912c22fdc61180130002005c00f8d15004645f400c85970056461460d80030b2e139c0e9874b004100ae4b38b510ced0066000917d00462c348dd8cd70032000e444816701120e9c06b80028047000452d8cc914b9007e4b38b5112c22adc4ce8ab922ea1b444f88389082612da00bc78f12c22fdc5d980130dba18742b88b9313fe0ab400f8d151d9a148c03889d6802b005401a800b0f1e259c5a880130e36005c00382e320cd005e573921b0f61005601a800b002600040038a010e360e3c00b8015003b172402a833c802f01f40088038802b004c38d80010f1e25a4614917d12d61fc448e896117ee308c83380170c76139c334801514b6461453a8b0d03a610ec2cb8020802b00043c78969185245f44b587f1123a259c5a8896117ee308c00a801999ae28a40e984e71f4a008200bc02b156d002e3c7841f0026001c012800b006a00044b48c29002e45f400c80230d1e257c4b08bf7176600bc53a8b0d15ce395c40381190226078441f8f43026a013438c801c805f259c5a88961005e378c36889f113260e242eb402f92be313c5998a7715d2090468283f10f6e02b2011c96716a247e42c1896716a206bc0cd90890f610066003841f00161e3c0098025006a005c2d580190d1e1c6400e801f0f1e25a46148967191e008c53a8b0d009a1d2401b802f0eba01da017c967191e078446d85611832231446184a7122219ec2d940238f1e25a4614896716a230142488023009a03da011c96716a229dc0d889930d1a03d200cc0350026001c012878f12ce2d448fc800b083e00d400f80190e32004a00fc0010f1e25a4614917d12c22fdc5d98007072218742b88b93019a3b3473e8523007d002e0098007004a1e3c01a800b04b61c644af8c4f12ce2d4400080a1076219bc573400b8f1e107c0098007004a00d400f896716a2042c00591f900021e3c4b48c2922fa308c074400b8026001c012878f12ce2d4400591f90033004c00380250f1e007400b80010f1e25a4614917d0026001c012801914ea2c34026851b1c0a04b40e44019800e004c012841f0f1e259c60283911452124470284bf0122129c43b887511ae03944b38b5112c2202453b91d10181005e4b38b510002296c00ac18d14b9004e0178063002a02a400080b50026030c01a80c90e8a0dbc069874700460e9407180190ae2005a011c03d005e004c01a80c90fbe06243dd4019800200cc01780610032008c00a80a9016a004c0618d1f12d61fc44b48c2912c22ecc1b78f1b009a020c03980670312417a01ec02f0066018400c868f0046000405a80130186347c4b48c2912ce30141b78e97080a374c3dd87bd00ce029c0398082806700bc00980c3002a02a400080b51a3e00d4064859700c61d144b587f112d230a41b780d3000e0e4412a818918361ef43a38033097e21dc1d281cd011500ce06981c7035242dc0374023805e004c061803500a5005e30f8d22802700bc01a80c9002e000400a80a900c6006402285710e1e0184009878f1b2e25844b38bb3191e1d143a3802f002a02a42b8868f000202d403180d3060e0c2403c861f0e1a17a42208db1010500660178063002a02a401a80c9019e25843a28969123a2ecc0468001016a034c702851b03c2236c3a383a50c52073c0718120802f00bc0478035019204cc00a80630002010c3c9896112ce30bc5a88f23025208dc00782f9048a082c39381aa802b00bc00b8045004600bc01a80c9008a005c00080b501860dbc3c7806300661c3c030874700321a3c74b8967191e17240c4870d183a30f460d80830ebe197400a85be803300bc0618001016a0dbc3c78e9712d22474069808d034e01fc3308ee30fbe012200bc045006600bc01a80c9000202d438780610026016438680831a12257c4b48c4f185201d402687d5000e005c2e480a5007a006423081c5026a0d5408380d70b821a9c8064059805e018c00080b501a6023403f878f0cc22fac4b4891d0c321d1c2098564806700d4019802f0221014e0998c1c80670114017808f006a000405a813300fe00cc030812916a2259c68440338d1e001c000800f00a60164019808702a2020c021816f03a101fe017809280eb253c033407181a20e9200fc001003e05ac56c40219e920082037c0d90955000e115800280d7438c001406988fa000a032c0d9103101660b4800280ab256c001405385ea000a025d14f0005011e1ff8002807f03643ec403980de000a019cdbf000500965d58002802f0f3c0014011845a000a007c373000500261ba80028003003c3818007001e1c6c00480610002030c756896716a2040a004c00f0e0601140088007001e1c6c000801724061e3c4b38b51004a00e43d2800920ce19bc24740258002480c3c7895f1666259c5a8803f155a26945358abf15b200cc74b8491048241345a387850612009201fc127007d00e600185d501fa436c07d849d05b5005e0018045000e003c0008017018a02da00bc001002d00a657380290ade097a014cae715b22c342b78c15005100ce2008aac80531d2c4ab4011808a003c390800124060194093878f12c22ecc01480e70a220042014c001001e)) (q (ReplayFast.packedGroup 5 0x187400a83cd180e1c6c4bb801707c50056000800b002a0e04337800f0e360f8c008837d0ae2021419d801b003a25bc1c9401d8e32003a00dc003000219bc30e85710ec21d8c38c839304ea12cc47c88fd146e23945a884791f8a07e409c40158002003c38d83e3001600441be80850676006438c80ab0726016c000800700060904205857100120d7c1ac8a431712223c36a8bb311363c6427d400980061f5400481e70076041c08f83470462223c1788bf71df6115a008c001010a004400a8d75079900460008085001600541e683fb000a000400d8015079a003c38d8755010a002c01085c9003a01f40088b21008e0acc3a084710a9e16fa010c0010d250056000800f0e32002c19d841f002a0e042bb802100021c641c9871b07c6032c480835e804300040018007070219bc2bb839307b20084650401580020214007810b015e0f641af8001001e1c6c1f183590676090420f840b1bfe1eec44987610ec63014832871901220e4c43f8322801f00042728001001e0f3404283fb002a0e041c2800a802b0004001801507c6003c1e6802506be0dac19d8cd700461a3c04283fb075e16ac25a813b111e22445fb889b115e301c20d80570bfe2222012c001002a008c3478085001e049c0018001079a0cec1f18cd707f60ebc1a984b5183a223c4488761113622bc0cc841a802b0004001802506fa003c1e68085002a0ebc19d83390d9202ac3448272804b000400380030016003c1e680850046013c1af83fb075e0cec19c815f092227a433a867309de00b431181cd09a1008e000800f00a1005e44884b4801f000427280010006001c005833b06721b24042800f06fa187400b83810cde02ac24384450ec21d8c483874f0e9a1a847e240178002008c1f1800b001e0df42b88085002e0cec19c86c90156102c12088e71712223c1a48359068e0d7c083804100b600ea011c0010016003c19d800300020df42b8861d067202ac393800106fa43641c9400f8002002c00783810cde15dc00b806906760ce4364813c801f000400b806906be021419d83390d9202ac205800f07c6290c4498b511b3a1ce41e08755025d003e007805c802f000419c80170f4a0062010cc7301d1007e0008003000e0ce472c88ef01d1006600080e0802f00040f58002802b000400640138002000c003833909be1cf2005c00107a5001e00083d68007031c000c0130e06000c04780070002030c66480be8003000400180430f26259c5a88013000e009408140038006004c1f5800700020094504400380261c0c0058015000600d43c78961176611dc2c1895f189e2fdc00f802300521e3c4b08bb308ee) (ReplayFast.packedGroup 4 0xf0e06000c000800f000e0f34002837d002e1874006870d09863b344778977180e125a003c001000e000c002800f083e1c34261837d002e18742b88009070219bc76688ef00c90026000800700060ce4007800d083e1c341c9870f07c60014261874d06fa005c30e85710f4a0214055800906be0d640268ecd206e410447786e110c6223c4bb806504da3e0c598897f00250026000800d001e107c005870f0ece1e94042870d00b6005c002837d0076002408f823704621dc4380811d1cee0a3c2b4847080170004002837d002e003c1ec801f034100160028703001d001600084e50002000c003800506be0ce42c1808500321a3c00a83e300160f341d783fb06d602ac008838119ca223c5fb889b0e9e301c20d83850e9a05cc2f140118002000c1e683fb075e003c2e4870d17b62fdc44d8097180e0e643b3861104f200c2005c001002a0f8c042800506be00441c0813f0015004600c87d5000a00440ee800f0e1a009a008c5c90c7e18cc03d900d1d621b02002c001001a1e94000801b0bc2017c00a8011079a02141fd80ab06a6001400183fb00d642645ed401b8002139400083d900220f3404288b1002f01b400140158e1e003a008c0010096021403483d91cde002a007c001001a1e9400080030016003c042801106fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457712 : (runProg 6 (evenMask 217) (s2457712,get4 s2457712 0) p2457712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h54 h58 h59 h63 h64 h91 h116 h120 h122 h125 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u52 := (R u116 Z2647 116)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457712 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3376,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z814,Z3970,Z814,Z814⟩,(R u63 (R u27 Z1541 27) 63),Z2289⟩,⟨⟨(R u7 Z285 7),Z3563,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1027 u5 5),Z4051,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1704,Z2412⟩,⟨⟨Z468,Z3724,Z468,Z468⟩,⟨(R u57 Z1225 57),Z4144,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1880,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3896,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,Z2086,(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z871,Z3992,Z871,Z871⟩,Z1589,Z2337⟩,⟨⟨(R u71 Z312 71),Z3596,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4083,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1742,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z513,Z3773,Z513,Z513⟩,Z1307,(R u6 Z1923 6),(R u116 Z2689 116)⟩,⟨⟨(R u7 Z697 7),Z3915,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1454 u61 61),(R Z2165 u105 105),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3470,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z907 27),Z4010,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1623,Z2360⟩,⟨⟨(R u1 Z377 1),Z3644,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1116 7),Z4103,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1777,Z2484⟩,⟨⟨Z565,Z3816,Z565,Z565⟩,(R (R u27 Z1345 27) u59 59),(R u7 Z1977 7),(R (R Z2749 u113 113) u118 118)⟩,⟨⟨(R u71 Z732 71),Z3933,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1496,(R (R Z2219 u105 105) u123 123),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3508,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z963,Z4030,Z963,Z963⟩,(R u1 Z1650 1),(R u63 Z2385 63)⟩,⟨⟨Z433,Z3696,Z433,Z433⟩,⟨(R u71 Z1156 71),Z4123,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1829,(R u54 Z2548 54)⟩,⟨⟨Z613,Z3859,Z613,Z613⟩,Z1387,(R Z2035 u56 56),(R u63 Z2823 63)⟩,⟨⟨Z777,Z3954,Z777,Z777⟩,Z1520,Z2262,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3384,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3976,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u27 Z1546 27),(R Z2301 u61 61)⟩,⟨⟨(R u7 Z293 7),Z3569,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1035,Z4055,Z1035,Z1035⟩,Z1715,Z2421⟩,⟨⟨Z475,Z3739,Z475,Z475⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4150,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1886,(R u116 Z2677 116)⟩,⟨⟨(R u70 Z670 70),Z3901,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1423 u91 91),Z2126,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3432,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3996,Z882,Z882⟩,(R Z1609 u64 64),Z2342⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3613,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4088,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,Z2465⟩,⟨⟨Z528,Z3780,Z528,Z528⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1938 70),(R u116 Z2693 116)⟩,⟨⟨(R u7 Z704 7),Z3919,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1482,(R Z2169 u122 122),(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3477,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z4016,Z925,Z925⟩,Z1630,Z2367⟩,⟨⟨(R u1 Z385 1),Z3653,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1124 7),Z4107,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1794,(R u57 Z2490 57)⟩,⟨⟨Z576,Z3823,Z576,Z576⟩,Z1375,(R u71 Z1993 71),(R u54 Z2761 54)⟩,⟨⟨Z746,Z3940,Z746,Z746⟩,Z1502,Z2250,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3514,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z975 u52 52),Z4036,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1659 1),(R u63 Z2390 63)⟩,⟨⟨Z442,Z3706,Z442,Z442⟩,⟨Z1174,Z4127,Z1174,Z1174⟩,(R u116 Z1841 116),(R u116 Z2583 116)⟩,⟨⟨(R Z628 u69 69),Z3863,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,(R u120 Z2051 120),(R u120 Z2835 120)⟩,⟨⟨Z786,Z3958,Z786,Z786⟩,Z1526,Z2266,Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3390,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3982,Z854,Z854⟩,(R u63 (R u27 Z1552 27) 63),Z2329⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3575,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z4060,Z1045,Z1045⟩,Z1724,Z2437⟩,⟨⟨Z481,Z3753,Z481,Z481⟩,⟨Z1275,Z4156,Z1275,Z1275⟩,(R Z1904 u69 69),(R u116 Z2681 116)⟩,⟨⟨(R u70 Z677 70),Z3905,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3437,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z4000,Z894,Z894⟩,Z1614,Z2348⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3619,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1089 70),Z4093,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1752,Z2472⟩,⟨⟨(R Z550 u44 44),Z3786,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u27 Z1327 27),(R u70 Z1949 70),(R u54 Z2703 54)⟩,⟨⟨(R u71 Z717 71),Z3923,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,Z2185,(R u125 Z3187 125)⟩⟩,⟨⟨⟨Z163,Z3486,Z163,Z163⟩,⟨(R Z949 u91 91),Z4021,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1636,Z2372⟩,⟨⟨(R u65 Z399 65),Z3660,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),Z4113,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1803,(R u57 Z2499 57)⟩,⟨⟨Z580,Z3833,Z580,Z580⟩,(R u27 Z1379 27),(R u71 Z2002 71),(R (R u54 Z2776 54) u56 56)⟩,⟨⟨Z755,Z3944,Z755,Z755⟩,Z1509,Z2254,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3521,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u116 Z990 116),Z4040,(R u116 Z990 116),(R u116 Z990 116)⟩,(R u65 Z1679 65),Z2395⟩,⟨⟨Z448,Z3712,Z448,Z448⟩,⟨(R u120 Z1198 120),Z4133,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1852,Z2613⟩,⟨⟨(R u6 Z641 6),Z3873,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1395,(R u57 Z2070 57),Z2844⟩,⟨⟨(R u1 Z798 1),Z3962,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1531,Z2270,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3988,Z863,Z863⟩,(R (R Z1582 u91 91) u127 127),Z2333⟩,⟨⟨(R u71 Z308 71),Z3589,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4079,Z1057,Z1057⟩,Z1731,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u27 Z493 27),Z3759,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1292 u58 58),(R u54 (R u6 Z1915 6) 54),(R u120 (R u116 Z2685 116) 120)⟩,⟨⟨(R u7 Z688 7),Z3911,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),Z2156,(R u116 Z3098 116)⟩⟩,⟨⟨⟨Z88,Z3445,Z88,Z88⟩,⟨(R u27 Z900 27),Z4004,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1619,Z2356⟩,⟨⟨Z368,Z3633,Z368,Z368⟩,⟨(R u70 Z1100 70),Z4097,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,Z2477⟩,⟨⟨Z554,Z3792,Z554,Z554⟩,(R u27 Z1334 27),(R u7 Z1967 7),Z2712⟩,⟨⟨(R u71 Z726 71),Z3927,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,(R (R Z2194 u44 44) u59 59),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z189,Z3495,Z189,Z189⟩,⟨Z953,Z4025,Z953,Z953⟩,Z1640,Z2380⟩,⟨⟨Z424,Z3680,Z424,Z424⟩,⟨(R u71 Z1150 71),Z4117,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1823 u44 44) u52 52),(R u57 Z2506 57)⟩,⟨⟨(R Z601 u5 5),Z3840,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1383 27),Z2011,Z2818⟩,⟨⟨Z763,Z3948,Z763,Z763⟩,Z1513,Z2258,Z3317⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3546,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z4045,Z1004,Z1004⟩,Z1695,(R u63 Z2401 63)⟩,⟨⟨Z459,Z3718,Z459,Z459⟩,⟨(R u120 Z1207 120),Z4138,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1869,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3878,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,(R u57 Z2078 57),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R u1 Z806 1),Z3966,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1537,Z2276,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3378,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z3973,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1543 63),(R Z2297 u61 61)⟩,⟨⟨(R u7 Z286 7),Z3564,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1028 u5 5),Z4052,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1705,Z2413⟩,⟨⟨Z469,Z3733,Z469,Z469⟩,⟨(R u57 Z1226 57),Z4145,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1881,(R u120 (R u116 Z2674 116) 120)⟩,⟨⟨(R u70 Z664 70),Z3897,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,Z2117,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z3993,Z873,Z873⟩,Z1590,Z2339⟩,⟨⟨(R u71 Z313 71),Z3598,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z4084,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1743,Z2462⟩,⟨⟨(R Z521 u91 91),Z3775,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1309,(R u54 (R u6 Z1924 6) 54),(R u120 (R u116 Z2690 116) 120)⟩,⟨⟨(R u7 Z700 7),Z3916,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u125 Z1458 125),(R (R Z2166 u105 105) u122 122),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3471,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z913 27),Z4011,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1625,Z2361⟩,⟨⟨(R u1 Z379 1),Z3645,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1118 7),Z4104,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1780,Z2485⟩,⟨⟨Z569,Z3817,Z569,Z569⟩,(R (R u27 Z1346 27) u59 59),(R u7 Z1978 7),(R u54 Z2758 54)⟩,⟨⟨Z735,Z3934,Z735,Z735⟩,Z1497,(R (R Z2220 u105 105) u123 123),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3509,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z965,Z4032,Z965,Z965⟩,(R u1 Z1653 1),Z2387⟩,⟨⟨Z434,Z3697,Z434,Z434⟩,⟨Z1158,Z4124,Z1158,Z1158⟩,(R u116 Z1835 116),Z2551⟩,⟨⟨Z618,Z3860,Z618,Z618⟩,Z1388,(R u120 Z2045 120),(R u63 Z2824 63)⟩,⟨⟨Z778,Z3955,Z778,Z778⟩,Z1522,Z2263,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3385,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3979,Z845,Z845⟩,(R u63 (R u27 Z1547 27) 63),(R Z2302 u61 61)⟩,⟨⟨(R u7 Z294 7),Z3570,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1037,Z4056,Z1037,Z1037⟩,Z1716,(R Z2432 u127 127)⟩,⟨⟨(R u27 Z477 27),Z3746,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u57 Z1234 57),Z4151,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1900 u69 69),(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨(R u70 Z673 70),Z3902,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1424 u91 91),Z2135,Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3433,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z3997,Z886,Z886⟩,(R Z1610 u64 64),Z2343⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3614,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4090,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1748,Z2468⟩,⟨⟨Z529,Z3782,Z529,Z529⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1940 70),(R u116 Z2697 116)⟩,⟨⟨(R u7 Z706 7),Z3920,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1483,Z2170,Z3158⟩⟩,⟨⟨⟨Z141,Z3479,Z141,Z141⟩,⟨Z937,Z4018,Z937,Z937⟩,Z1633,Z2368⟩,⟨⟨(R u1 Z386 1),Z3654,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1126 7),Z4108,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1795,(R u57 Z2493 57)⟩,⟨⟨Z577,Z3824,Z577,Z577⟩,(R u27 Z1376 27),(R u71 Z1994 71),(R u54 Z2762 54)⟩,⟨⟨Z749,Z3941,Z749,Z749⟩,Z1505,Z2251,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3515,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z976 u52 52),Z4037,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1661,(R u63 Z2392 63)⟩,⟨⟨Z443,Z3707,Z443,Z443⟩,⟨(R Z1186 u56 56),Z4129,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u116 Z1842 116),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z633,Z3864,Z633,Z633⟩,Z1392,(R u120 Z2054 120),(R u120 Z2836 120)⟩,⟨⟨Z787,Z3959,Z787,Z787⟩,Z1528,Z2267,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3403,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3983,Z856,Z856⟩,(R u63 (R u27 Z1553 27) 63),Z2330⟩,⟨⟨(R u71 Z301 71),Z3577,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1054 u69 69),Z4061,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1725,Z2439⟩,⟨⟨(R u27 Z484 27),Z3754,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1277,Z4159,Z1277,Z1277⟩,Z1905,(R u116 Z2682 116)⟩,⟨⟨(R u70 Z679 70),Z3906,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1430,(R Z2142 u58 58),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3439,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z4001,Z895,Z895⟩,Z1616,Z2351⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3620,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1091 70),Z4094,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,Z2473⟩,⟨⟨(R Z551 u44 44),Z3787,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u27 Z1328 27),(R Z1952 u118 118),(R u54 Z2704 54)⟩,⟨⟨(R u71 Z720 71),Z3924,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,Z2188,(R u125 Z3194 125)⟩⟩,⟨⟨⟨Z164,Z3488,Z164,Z164⟩,⟨(R Z950 u91 91),Z4022,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1637,Z2374⟩,⟨⟨(R u65 Z405 65),Z3661,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),Z4114,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2502 57)⟩,⟨⟨Z590,Z3835,Z590,Z590⟩,(R u27 Z1380 27),(R u71 Z2003 71),(R (R u54 Z2777 54) u56 56)⟩,⟨⟨Z758,Z3945,Z758,Z758⟩,Z1510,Z2255,Z3309⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3522,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u116 Z992 116),Z4041,(R u116 Z992 116),(R u116 Z992 116)⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2396 63)⟩,⟨⟨Z450,Z3713,Z450,Z450⟩,⟨Z1200,Z4134,Z1200,Z1200⟩,Z1857,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z642 6),Z3874,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1412,(R u57 Z2072 57),(R Z2858 u127 127)⟩,⟨⟨(R u1 Z800 1),Z3963,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1532,Z2273,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z3989,Z866,Z866⟩,(R (R Z1583 u91 91) u127 127),Z2334⟩,⟨⟨(R u71 Z309 71),Z3591,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1060 6),Z4080,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1733,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z496,Z3760,Z496,Z496⟩,(R Z1293 u58 58),(R u6 Z1918 6),(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨(R u7 Z691 7),Z3912,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),Z2158,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3446,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z4005,Z902,Z902⟩,Z1620,Z2357⟩,⟨⟨(R u1 Z370 1),Z3635,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1105 u118 118),Z4099,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1768,Z2479⟩,⟨⟨Z555,Z3803,Z555,Z555⟩,(R u27 Z1336 27),(R u7 Z1968 7),Z2713⟩,⟨⟨(R u71 Z727 71),Z3928,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1492,(R (R Z2195 u44 44) u59 59),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z190,Z3498,Z190,Z190⟩,⟨Z954,Z4026,Z954,Z954⟩,(R u1 Z1644 1),Z2381⟩,⟨⟨Z425,Z3689,Z425,Z425⟩,⟨(R u71 Z1152 71),Z4118,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1824 u44 44) u52 52),Z2511⟩,⟨⟨(R Z602 u5 5),Z3841,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1384 27),Z2016,Z2819⟩,⟨⟨Z771,Z3951,Z771,Z771⟩,Z1514,Z2259,Z3318⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3547,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z4046,Z1019,Z1019⟩,Z1696,Z2404⟩,⟨⟨Z460,Z3719,Z460,Z460⟩,⟨Z1210,Z4140,Z1210,Z1210⟩,(R Z1874 u5 5),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3879,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,(R u57 Z2080 57),(R u120 (R u116 Z2902 116) 120)⟩,⟨⟨(R u1 Z808 1),Z3967,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u63 Z1538 63),Z2277,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z824 65),Z3974,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1544 63),(R Z2299 u61 61)⟩,⟨⟨(R u7 Z287 7),Z3566,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1031,Z4053,Z1031,Z1031⟩,Z1707,Z2415⟩,⟨⟨Z472,Z3735,Z472,Z472⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4147,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1883,(R u116 Z2675 116)⟩,⟨⟨(R u70 Z667 70),Z3899,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,Z2122,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3994,Z876,Z876⟩,Z1595,Z2340⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3599,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),Z4085,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1744,Z2463⟩,⟨⟨(R Z526 u91 91),Z3776,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1312,(R u54 (R u6 Z1925 6) 54),(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨(R u7 Z701 7),Z3917,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1475 u89 89),(R (R Z2167 u105 105) u122 122),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3472,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z916 27),Z4012,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1627,Z2362⟩,⟨⟨(R u1 Z382 1),Z3651,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1120 7),Z4105,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1786,Z2486⟩,⟨⟨Z574,Z3818,Z574,Z574⟩,(R (R u27 Z1347 27) u59 59),Z1979,(R u54 Z2759 54)⟩,⟨⟨Z739,Z3935,Z739,Z739⟩,Z1499,(R Z2221 u123 123),Z3302⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3510,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z972,Z4034,Z972,Z972⟩,(R u1 Z1655 1),(R u63 Z2388 63)⟩,⟨⟨Z437,Z3701,Z437,Z437⟩,⟨Z1163,Z4125,Z1163,Z1163⟩,(R u116 Z1837 116),(R u54 Z2560 54)⟩,⟨⟨Z619,Z3861,Z619,Z619⟩,Z1389,Z2048,(R Z2829 u56 56)⟩,⟨⟨Z781,Z3956,Z781,Z781⟩,Z1523,Z2264,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3386,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3980,Z847,Z847⟩,(R u63 Z1549 63),(R u125 Z2305 125)⟩,⟨⟨(R u7 Z295 7),Z3572,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z4057,Z1039,Z1039⟩,Z1721,(R Z2434 u127 127)⟩,⟨⟨Z478,Z3749,Z478,Z478⟩,⟨(R u57 Z1235 57),Z4153,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1901 u69 69),(R u120 (R u116 Z2679 116) 120)⟩,⟨⟨(R u70 Z674 70),Z3903,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1425 u91 91),(R (R Z2138 u44 44) u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3434,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z3998,Z889,Z889⟩,(R Z1612 u64 64),Z2345⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3615,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4091,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1749,Z2470⟩,⟨⟨Z532,Z3783,Z532,Z532⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1944 70),Z2700⟩,⟨⟨Z709,Z3921,Z709,Z709⟩,Z1484,Z2181,(R u54 Z3178 54)⟩⟩,⟨⟨⟨Z161,Z3481,Z161,Z161⟩,⟨(R Z945 u91 91),Z4019,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1634,Z2369⟩,⟨⟨Z391,Z3656,Z391,Z391⟩,⟨(R u7 Z1127 7),Z4110,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,(R u57 Z2496 57)⟩,⟨⟨Z578,Z3825,Z578,Z578⟩,(R u27 Z1377 27),(R u71 Z1997 71),(R u54 Z2770 54)⟩,⟨⟨Z751,Z3942,Z751,Z751⟩,Z1506,Z2252,Z3306⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3517,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z977 u52 52),Z4038,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1670 65),Z2393⟩,⟨⟨Z446,Z3708,Z446,Z446⟩,⟨(R Z1187 u56 56),Z4130,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u116 Z1844 116),Z2594⟩,⟨⟨(R u6 Z635 6),Z3866,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1393,Z2059,(R u120 Z2838 120)⟩,⟨⟨Z789,Z3960,Z789,Z789⟩,Z1529,Z2268,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3408,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3984,Z858,Z858⟩,Z1562,Z2331⟩,⟨⟨(R u71 Z302 71),Z3578,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1055 u69 69),Z4077,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1727,Z2444⟩,⟨⟨(R u27 Z486 27),Z3756,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1286,Z4160,Z1286,Z1286⟩,(R u6 Z1909 6),(R u116 Z2683 116)⟩,⟨⟨Z682,Z3907,Z682,Z682⟩,Z1431,(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3441,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z4002,Z896,Z896⟩,Z1617,Z2353⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3621,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z4095,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1758,Z2474⟩,⟨⟨(R Z552 u44 44),Z3789,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u27 Z1330 27),Z1958,(R u54 Z2706 54)⟩,⟨⟨(R u71 Z721 71),Z3925,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,(R (R Z2191 u44 44) u59 59),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨Z187,Z3489,Z187,Z187⟩,⟨Z951,Z4023,Z951,Z951⟩,Z1638,Z2377⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3663,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1144 71),Z4115,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1821 u44 44),(R u57 Z2503 57)⟩,⟨⟨Z596,Z3837,Z596,Z596⟩,(R u27 Z1381 27),(R u71 Z2004 71),Z2806⟩,⟨⟨Z760,Z3946,Z760,Z760⟩,Z1511,Z2256,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3524,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u116 Z995 116),Z4042,(R u116 Z995 116),(R u116 Z995 116)⟩,Z1693,(R u63 Z2398 63)⟩,⟨⟨Z451,Z3715,Z451,Z451⟩,⟨(R u120 Z1202 120),Z4135,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1860,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3875,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1413,(R u57 Z2074 57),(R u120 (R u116 Z2890 116) 120)⟩,⟨⟨(R u1 Z802 1),Z3964,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1534,Z2274,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3415,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3990,Z868,Z868⟩,(R (R Z1586 u91 91) u127 127),Z2335⟩,⟨⟨(R u71 Z310 71),Z3593,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),Z4081,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1736,(R Z2459 u64 64)⟩,⟨⟨Z504,Z3762,Z504,Z504⟩,(R Z1294 u58 58),(R u6 Z1920 6),(R u116 Z2687 116)⟩,⟨⟨(R u7 Z694 7),Z3913,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1452 u61 61),Z2161,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3467,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z903 27),Z4006,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1621,Z2358⟩,⟨⟨(R u1 Z373 1),Z3641,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,Z4100,Z1110,Z1110⟩,Z1772,Z2482⟩,⟨⟨Z556,Z3810,Z556,Z556⟩,(R u27 Z1339 27),(R u7 Z1974 7),Z2719⟩,⟨⟨(R u71 Z729 71),Z3929,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1493,(R Z2196 u59 59),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3500,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,Z4027,Z957,Z957⟩,(R u1 Z1647 1),Z2382⟩,⟨⟨Z428,Z3690,Z428,Z428⟩,⟨(R u71 Z1153 71),Z4120,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1825 u44 44) u52 52),Z2541⟩,⟨⟨(R Z605 u5 5),Z3854,(R Z605 u5 5),(R Z605 u5 5)⟩,(R u27 Z1385 27),Z2022,(R u63 Z2820 63)⟩,⟨⟨Z772,Z3952,Z772,Z772⟩,Z1518,Z2260,Z3319⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3548,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z4049,Z1022,Z1022⟩,Z1698,Z2409⟩,⟨⟨Z463,Z3721,Z463,Z463⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4141,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R Z1875 u5 5),(R u116 Z2627 116)⟩,⟨⟨(R u6 Z651 6),Z3881,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1417,(R u57 Z2081 57),(R u120 (R u116 Z2903 116) 120)⟩,⟨⟨(R u1 Z809 1),Z3968,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u27 Z1539 27),Z2280,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3382,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z830 65),Z3975,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1545 27),(R Z2300 u61 61)⟩,⟨⟨(R u7 Z292 7),Z3568,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1032,Z4054,Z1032,Z1032⟩,Z1710,Z2419⟩,⟨⟨Z474,Z3737,Z474,Z474⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4148,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1884,(R u116 Z2676 116)⟩,⟨⟨(R u70 Z668 70),Z3900,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1422 u91 91),Z2124,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z35,Z3427,Z35,Z35⟩,⟨Z880,Z3995,Z880,Z880⟩,Z1601,Z2341⟩,⟨⟨Z315,Z3602,Z315,Z315⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4087,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1745,Z2464⟩,⟨⟨Z527,Z3778,Z527,Z527⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1935 70),(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨(R u7 Z703 7),Z3918,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3475,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,Z4015,Z921,Z921⟩,Z1629,Z2366⟩,⟨⟨(R u1 Z383 1),Z3652,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1122 7),Z4106,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1789,Z2487⟩,⟨⟨Z575,Z3820,Z575,Z575⟩,(R (R u27 Z1348 27) u59 59),(R u71 Z1988 71),(R u54 Z2760 54)⟩,⟨⟨Z745,Z3936,Z745,Z745⟩,Z1500,(R (R Z2222 u105 105) u123 123),Z3303⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3512,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z973 u52 52),Z4035,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1658 1),Z2389⟩,⟨⟨Z440,Z3703,Z440,Z440⟩,⟨Z1168,Z4126,Z1168,Z1168⟩,(R u116 Z1839 116),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3862,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,(R u120 Z2049 120),(R u120 Z2833 120)⟩,⟨⟨Z784,Z3957,Z784,Z784⟩,Z1525,Z2265,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3388,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z3981,Z849,Z849⟩,(R u63 Z1550 63),(R Z2324 u105 105)⟩,⟨⟨(R u7 Z296 7),Z3574,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,Z4058,Z1043,Z1043⟩,Z1722,Z2435⟩,⟨⟨(R u27 Z480 27),Z3750,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1269,Z4155,Z1269,Z1269⟩,(R Z1903 u69 69),(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨(R u70 Z676 70),Z3904,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1426 u91 91),(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3436,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z3999,Z892,Z892⟩,(R Z1613 u64 64),Z2346⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3616,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1086 70),Z4092,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,Z2471⟩,⟨⟨Z538,Z3784,Z538,Z538⟩,(R Z1321 u122 122),(R u70 Z1946 70),(R u54 Z2701 54)⟩,⟨⟨(R u71 Z714 71),Z3922,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1485,Z2183,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z162,Z3483,Z162,Z162⟩,⟨(R Z948 u91 91),Z4020,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1635,Z2371⟩,⟨⟨(R u65 Z396 65),Z3658,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),Z4111,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,(R u57 Z2497 57)⟩,⟨⟨Z579,Z3830,Z579,Z579⟩,(R u27 Z1378 27),(R u71 Z1999 71),(R u54 Z2771 54)⟩,⟨⟨Z752,Z3943,Z752,Z752⟩,Z1508,Z2253,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3519,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u116 Z986 116),Z4039,(R u116 Z986 116),(R u116 Z986 116)⟩,(R u65 Z1673 65),(R u63 Z2394 63)⟩,⟨⟨Z447,Z3710,Z447,Z447⟩,⟨Z1191,Z4132,Z1191,Z1191⟩,Z1847,Z2607⟩,⟨⟨(R u6 Z638 6),Z3868,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1394,(R u57 Z2067 57),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z795 1),Z3961,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1530,Z2269,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3410,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3987,Z860,Z860⟩,Z1563,Z2332⟩,⟨⟨(R u71 Z303 71),Z3579,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z4078,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1730,Z2450⟩,⟨⟨(R u27 Z490 27),Z3757,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R Z1291 u58 58),Z4165,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1912 6),(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨Z686,Z3908,Z686,Z686⟩,Z1449,Z2154,(R u116 Z3095 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3443,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z4003,Z898,Z898⟩,Z1618,Z2355⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3629,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),Z4096,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,Z2476⟩,⟨⟨(R Z553 u44 44),Z3791,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u27 Z1333 27),(R u7 Z1965 7),(R u54 Z2707 54)⟩,⟨⟨(R u71 Z723 71),Z3926,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,(R (R Z2193 u44 44) u59 59),(R u63 Z3231 63)⟩⟩,⟨⟨⟨Z188,Z3491,Z188,Z188⟩,⟨Z952,Z4024,Z952,Z952⟩,Z1639,Z2379⟩,⟨⟨Z421,Z3670,Z421,Z421⟩,⟨(R u71 Z1148 71),Z4116,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1822 u52 52),(R u57 Z2505 57)⟩,⟨⟨Z599,Z3839,Z599,Z599⟩,(R u27 Z1382 27),Z2005,(R u63 Z2817 63)⟩,⟨⟨Z761,Z3947,Z761,Z761⟩,Z1512,Z2257,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3545,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z998,Z4043,Z998,Z998⟩,Z1694,(R u63 Z2399 63)⟩,⟨⟨Z457,Z3716,Z457,Z457⟩,⟨(R u120 Z1204 120),Z4137,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1863,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3876,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1414,(R u57 Z2076 57),(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨(R u1 Z804 1),Z3965,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1535 27),Z2275,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z870,Z3991,Z870,Z870⟩,Z1587,Z2336⟩,⟨⟨(R u71 Z311 71),Z3595,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1065 6),Z4082,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1741,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z507,Z3763,Z507,Z507⟩,(R Z1295 u58 58),(R u54 (R u6 Z1921 6) 54),(R u116 Z2688 116)⟩,⟨⟨(R u7 Z695 7),Z3914,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1453 u61 61),(R (R Z2164 u105 105) u122 122),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3469,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z4009,Z905,Z905⟩,Z1622,Z2359⟩,⟨⟨(R u1 Z376 1),Z3642,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1113 7),Z4102,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1774,Z2483⟩,⟨⟨Z564,Z3811,Z564,Z564⟩,(R (R u27 Z1344 27) u59 59),(R u7 Z1976 7),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3930,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1494,(R (R Z2217 u105 105) u123 123),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3501,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z959,Z4029,Z959,Z959⟩,(R u1 Z1649 1),Z2383⟩,⟨⟨Z431,Z3691,Z431,Z431⟩,⟨(R u71 Z1155 71),Z4121,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u116 Z1828 116),(R u54 Z2547 54)⟩,⟨⟨Z610,Z3858,Z610,Z610⟩,Z1386,(R Z2034 u56 56),(R u63 Z2821 63)⟩,⟨⟨Z775,Z3953,Z775,Z775⟩,Z1519,Z2261,Z3320⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3550,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),Z4050,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,Z2410⟩,⟨⟨Z466,Z3722,Z466,Z466⟩,⟨(R u57 Z1223 57),Z4142,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1876 u5 5),(R u116 Z2630 116)⟩,⟨⟨(R u6 Z653 6),Z3895,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1418,(R u57 Z2083 57),(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨(R u1 Z811 1),Z3969,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u27 Z1540 27),Z2283,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457712 ok2457712)
