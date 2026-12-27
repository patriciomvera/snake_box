import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211535) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 12482723857) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833775) (lf 6376054815)) (node (node (lf 1695903) (lf 3424567) (lf 1695903) (lf 1695903)) (node (lf 58827026554915) (lf 16912924726) (lf 58827026554915) (lf 58827026554915)) (lf 56630687948871) (lf 108203214782563847118798918)) (node (node (lf 118208171548823) (lf 3408225) (lf 118208171548823) (lf 118208171548823)) (lf 401453) (lf 7449731143) (lf 139104127639781)) (node (node (lf 10805813403) (lf 11275378728) (lf 10805813403) (lf 10805813403)) (lf 136901614297257) (lf 729175) (lf 8523800679))) (node (node (node (lf 172037) (lf 3375385) (lf 172037) (lf 172037)) (node (lf 30239321546787) (lf 2064401) (lf 30239321546787) (lf 30239321546787)) (lf 1441185969646010416) (lf 1144036915530088606)) (node (node (lf 5570224147) (lf 3473729) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064422562) (lf 16644735060) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1477229060987322376) (lf 7047274597)) (node (node (lf 101715094462613) (lf 3506535) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 5704933443) (lf 7449960495)) (node (node (lf 2080595991) (lf 15436128358) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 52233044189259) (lf 8255135803))) (node (node (node (lf 1122313) (lf 3424547) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 139648178307096) (lf 127005875364007) (lf 127005875364007)) (lf 13624713411) (lf 7181492323)) (node (node (lf 46731190542357) (lf 3490121) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 126459138850916) (lf 12685025453) (lf 12685025453)) (lf 129206509478091) (lf 136355080093864)) (node (node (lf 17044376608787) (lf 3482023) (lf 17044376608787) (lf 17044376608787)) (lf 846777897163456660) (lf 102762974708232082422267924) (lf 140203773485231)) (node (node (lf 8191210140627843104918) (lf 12080021511) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094074925) (lf 122060556427466) (lf 17114587327))) (node (node (node (lf 1417373) (lf 3195179) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 117659824472116) (lf 92919941079177) (lf 92919941079177)) (lf 125908377182403) (lf 107598678058756990325784612)) (node (node (lf 1237015) (lf 3490133) (lf 1237015) (lf 1237015)) (lf 7449600047) (lf 6241755205) (lf 130307900137643)) (node (node (lf 120409073868947) (lf 3416479) (lf 120409073868947) (lf 120409073868947)) (lf 12282290327) (lf 103367511432038939215151126) (lf 202317388120112)) (node (node (lf 6644097059) (lf 15704342535) (lf 6644097059) (lf 6644097059)) (lf 4228341815) (lf 139103053766861) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 14362001425) (lf 125905424130211) (lf 125905424130211)) (lf 1144019321196298398) (lf 69825364451415)) (node (node (lf 139273) (lf 3359035) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 119859250413626) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023044291) (lf 108203214782563847118569510)) (node (node (lf 118209782210711) (lf 3514795) (lf 118209782210711) (lf 118209782210711)) (lf 97318457376912) (lf 14966989007) (lf 139104127639725)) (node (node (lf 10805813397) (lf 12214902838) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 5973385241) (lf 7986798647))) (node (node (node (lf 1220741) (lf 3490073) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 92369177608216) (lf 56628540153895) (lf 56628540153895)) (lf 1441184869865881632) (lf 6376103969)) (node (node (lf 10403094675) (lf 3391811) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 125358687682646) (lf 3288703013) (lf 3288703013)) (lf 1477237858288304136) (lf 7047274537)) (node (node (lf 119307817394325) (lf 3441003) (lf 119307817394325) (lf 119307817394325)) (lf 11363464596172608667668) (lf 5839151123) (lf 8523735119)) (node (node (lf 6375858207) (lf 2031749) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 52232909905947) (lf 16980353213))) (node (node (node (lf 756683911430455428) (lf 3309861) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486322024707295297670) (lf 116559507521576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5704818755) (lf 7181459491)) (node (node (lf 83418980732527781374738436) (lf 3260747) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 139653278580836) (lf 15906349229) (lf 15906349229)) (lf 120410416439491) (lf 61030211084331)) (node (node (lf 50029725442067) (lf 3391859) (lf 50029725442067) (lf 50029725442067)) (lf 34638307581975) (lf 121510599237781) (lf 1144045712696983726)) (node (node (lf 2214830105) (lf 12482723847) (lf 2214830105) (lf 2214830105)) (lf 103916399665309) (lf 122060489179290) (lf 2081020))) (node (node (node (lf 253969) (lf 3391789) (lf 253969) (lf 253969)) (node (lf 128104447385737) (lf 128654940913716) (lf 128104447385737) (lf 128104447385737)) (lf 1026937276495052932) (lf 128108474179749)) (node (node (lf 30238650343447) (lf 3424599) (lf 30238650343447) (lf 30238650343447)) (lf 16040468655) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 981886983952621714) (lf 3441023) (lf 981886983952621714) (lf 981886983952621714)) (lf 3825655861) (lf 122610110881991) (lf 958547)) (node (node (lf 11476967587) (lf 2064391) (lf 11476967587) (lf 11476967587)) (lf 4228309039) (lf 1135028616763703500) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 15301640209) (lf 125905692598437) (lf 125905692598437)) (lf 4228358177) (lf 140202699612375)) (node (node (lf 1319057) (lf 3506491) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 16644522042) (lf 129204227498147) (lf 129204227498147)) (lf 1035945575395639430) (lf 128108608413863)) (node (node (lf 7896026205551422750854) (lf 3424613) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1482915) (lf 14966972615) (lf 1135037413930598572)) (node (node (lf 14832345237) (lf 14228168788) (lf 14832345237) (lf 14832345237)) (lf 1116994424628740248) (lf 119311441764505) (lf 16711884985))) (node (node (node (lf 73735) (lf 3244315) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 116558433779736) (lf 56628540203047) (lf 56628540203047)) (lf 5570601027) (lf 1585318752055656480)) (node (node (lf 1269907) (lf 3342661) (lf 1269907) (lf 1269907)) (node (lf 7315234853) (lf 16913186902) (lf 7315234853) (lf 7315234853)) (lf 50033081278531) (lf 7047258153)) (node (node (lf 119309428007049) (lf 3309933) (lf 119309428007049) (lf 119309428007049)) (lf 11363716799950764670996) (lf 1744981) (lf 61030076833839)) (node (node (lf 12819112095) (lf 17046741118) (lf 12819112095) (lf 12819112095)) (lf 12550758555) (lf 104576584825608357357961242) (lf 69826438225983))) (node (node (node (lf 630789) (lf 3309863) (lf 630789) (lf 630789)) (node (lf 57727112241189) (lf 126455112319016) (lf 57727112241189) (lf 57727112241189)) (lf 55531042021443) (lf 55531981545509)) (node (node (lf 99516339658901) (lf 3440973) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 139653412798566) (lf 3288719399) (lf 3288719399)) (lf 981897982156300482) (lf 109412288176133265261609034)) (node (node (lf 10404224882845128286226) (lf 3539315) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437512784544570728470) (lf 120960776315028) (lf 7449976937)) (node (node (lf 88521290514576) (lf 14362001415) (lf 88521290514576) (lf 88521290514576)) (lf 139100905971885) (lf 6241869853) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 3375413) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 102266795671606) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5839052867) (lf 127558718357668)) (node (node (lf 47830836371475) (lf 3359067) (lf 47830836371475) (lf 47830836371475)) (lf 12819226791) (lf 15906513101) (lf 7315742821)) (node (node (lf 4093878299) (lf 1105925) (lf 4093878299) (lf 4093878299)) (lf 3825655833) (lf 122060287959190) (lf 1007715)) (node (node (lf 1400995) (lf 10200743953) (lf 1400995) (lf 1400995)) (lf 8523341855) (lf 1135028616360984732) (lf 3227913)))) (node (node (node (node (lf 1597603) (lf 3211543) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 15704342545) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4094107681) (lf 140202699579599)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 119860995244116) (lf 129205167022243) (lf 129205167022243)) (lf 4765294601) (lf 127558852591782)) (node (node (lf 84628054252200188107210772) (lf 3359079) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1499283) (lf 14027440272) (lf 1957999)) (node (node (lf 2214846491) (lf 14630821978) (lf 2214846491) (lf 2214846491)) (lf 11585104751533025091610) (lf 119311374647448) (lf 8523833435))) (node (node (node (lf 1122439) (lf 3522845) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 126454038577176) (lf 127005338443943) (lf 127005338443943)) (lf 6644359235) (lf 6913040483)) (node (node (lf 29139004465171) (lf 3375433) (lf 29139004465171) (lf 29139004465171)) (node (lf 11611234469) (lf 128657491050586) (lf 11611234469) (lf 11611234469)) (lf 12175328513094859710530) (lf 136904835915945)) (node (node (lf 7969822186296669536392) (lf 3375473) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685058197) (lf 64327672045589) (lf 140203773485287)) (node (node (lf 14966579355) (lf 10200743943) (lf 14966579355) (lf 14966579355)) (lf 4094124077) (lf 122610379350219) (lf 14093884496544365527102))) (node (node (node (lf 1679505) (lf 3457321) (lf 1679505) (lf 1679505)) (node (lf 89464347826474012186542088) (lf 139649252048936) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55531042086981) (lf 64328208785445)) (node (node (lf 6641530511650192507012) (lf 3375445) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243499) (lf 2064632) (lf 4228243499) (lf 4228243499)) (lf 1679437) (lf 109412288167125515646877738)) (node (node (lf 120407060603027) (lf 3449251) (lf 120407060603027) (lf 120407060603027)) (lf 12416639143) (lf 1761367) (lf 202317522370664)) (node (node (lf 2617548835) (lf 15301640199) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913244) (lf 6241820701) (lf 3260675))) (node (node (node (lf 1302663) (lf 3506485) (lf 1302663) (lf 1302663)) (node (lf 32438747504683) (lf 125356540198966) (lf 32438747504683) (lf 32438747504683)) (lf 6912925767) (lf 57731273482279)) (node (node (lf 84023517438318590189256710) (lf 3490139) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1450033) (lf 8707854109071898132676) (lf 59930565189677)) (node (node (lf 4093878293) (lf 1187973) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 1777753) (lf 7852564565)) (node (node (lf 29140078338083) (lf 12080021521) (lf 29140078338083) (lf 29140078338083)) (lf 69823216672799) (lf 8523604059) (lf 3260685))))) (node (node (node (node (node (lf 286739) (lf 3244303) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 12483436602) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833759) (lf 8523604047)) (node (node (lf 1695919) (lf 3473719) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 139650191573046) (lf 58827831894059) (lf 58827831894059)) (lf 98531217821735768159698950) (lf 108203214782563847118798886)) (node (node (lf 118209782161559) (lf 3440993) (lf 118209782161559) (lf 118209782161559)) (lf 401449) (lf 7449862223) (lf 130307900350669)) (node (node (lf 10537361557) (lf 12080021509) (lf 10537361557) (lf 10537361557)) (lf 136901614297241) (lf 5973401625) (lf 8523800663))) (node (node (node (lf 303109) (lf 3408153) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 2064529) (lf 56627600613411) (lf 56627600613411)) (lf 1441185969646010400) (lf 1144036915530023070)) (node (node (lf 5570256915) (lf 3506497) (lf 5570256915) (lf 5570256915)) (node (lf 1417261) (lf 16913170516) (lf 1417261) (lf 1417261)) (lf 1477237857080344584) (lf 7047274597)) (node (node (lf 119307280507029) (lf 3539303) (lf 119307280507029) (lf 119307280507029)) (lf 31339638464533) (lf 5704933395) (lf 8523735143)) (node (node (lf 6375596059) (lf 15704342533) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 52233044189211) (lf 13946306040904549089338))) (node (node (node (lf 2751668233) (lf 3522851) (lf 2751668233) (lf 2751668233)) (node (lf 6715398561535624495238) (lf 98967321215016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13624729795) (lf 6913024067)) (node (node (lf 46732801155093) (lf 3539273) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 128658162139236) (lf 15906250925) (lf 15906250925)) (lf 120410282221763) (lf 136355080077480)) (node (node (lf 32437673631771) (lf 3506545) (lf 32437673631771) (lf 32437673631771)) (lf 1499191) (lf 102762974726246480931749908) (lf 140203773452495)) (node (node (lf 1318945) (lf 12080701492) (lf 1318945) (lf 1318945)) (lf 4094074909) (lf 122060556427418) (lf 140203773386943))) (node (node (node (lf 1679517) (lf 3244331) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 119858847760436) (lf 128104447402149) (lf 128104447402149)) (lf 125908377247941) (lf 107598678076773038304034852)) (node (node (lf 17044108140563) (lf 3539285) (lf 17044108140563) (lf 17044108140563)) (lf 11879702699) (lf 7315497029) (lf 131407411765419)) (node (node (lf 837756402579759250) (lf 3359103) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 103367511405016791359471638) (lf 974965)) (node (node (lf 6644129827) (lf 15704580202) (lf 6644129827) (lf 6644129827)) (lf 4228341807) (lf 139103053766813) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 3424531) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 14362484822) (lf 125905692565667) (lf 125905692565667)) (lf 1144019321196232862) (lf 69825364418639)) (node (node (lf 270353) (lf 3391803) (lf 270353) (lf 270353)) (node (lf 10994736881380318609451) (lf 125356808634426) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127008023109831) (lf 108203214782563297027211302)) (node (node (lf 6715326495144419672198) (lf 3539297) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97318323159184) (lf 13893198023) (lf 139104127590605)) (node (node (lf 12684894365) (lf 12482723845) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 5973385241) (lf 7986667575))) (node (node (node (lf 1351813) (lf 3522841) (lf 1351813) (lf 1351813)) (node (lf 30239724199971) (lf 98966247473176) (lf 30239724199971) (lf 30239724199971)) (lf 1597507) (lf 6376071201)) (node (node (lf 1220755) (lf 3424579) (lf 1220755) (lf 1220755)) (node (lf 4094042157) (lf 126458199326806) (lf 4094042157) (lf 4094042157)) (lf 1663051) (lf 7047274537)) (node (node (lf 119307280490633) (lf 3457387) (lf 119307280490633) (lf 119307280490633)) (lf 11363716799950966136868) (lf 6107586627) (lf 8523735087)) (node (node (lf 86441664369572614550798358) (lf 2064389) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819325099) (lf 52232909840411) (lf 139104060407996))) (node (node (node (lf 237585) (lf 3162407) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 117659019165736) (lf 1384489) (lf 1384489)) (lf 6778560579) (lf 1876069)) (node (node (lf 117108257235091) (lf 3342667) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 128658296356966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206509461699) (lf 59930564976683)) (node (node (lf 50031738724379) (lf 3424627) (lf 50031738724379) (lf 50031738724379)) (lf 65425170161703) (lf 119311307415701) (lf 1076488969238724782)) (node (node (lf 2214830105) (lf 12483354682) (lf 2214830105) (lf 2214830105)) (lf 139100906021045) (lf 1810525) (lf 2081016))) (node (node (node (lf 385041) (lf 3440941) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 16644472884) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670172895966150788) (lf 130307497435301)) (node (node (lf 47830836387863) (lf 3473751) (lf 47830836387863) (lf 47830836387863)) (lf 11745452199) (lf 14832738507) (lf 129758144315562)) (node (node (lf 1286173) (lf 3473791) (lf 1286173) (lf 1286173)) (lf 31339772813353) (lf 122610110881943) (lf 1007735)) (node (node (lf 1351843) (lf 2064519) (lf 1351843) (lf 1351843)) (lf 4228309023) (lf 995415378645057692) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 3227925) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 15302008932) (lf 125906229469349) (lf 125906229469349)) (lf 4228325425) (lf 122610245099679)) (node (node (lf 1450129) (lf 3522875) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 16912957498) (lf 129205167038635) (lf 129205167038635)) (lf 1035945575865442438) (lf 131407143297191)) (node (node (lf 1253401) (lf 3457381) (lf 1253401) (lf 1253401)) (lf 1482899) (lf 16040714439) (lf 1067481769849749676)) (node (node (lf 14832607389) (lf 14362001413) (lf 14832607389) (lf 14832607389)) (lf 1116994424628641944) (lf 136903762043033) (lf 136904835801273))) (node (node (node (lf 188423) (lf 3277083) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 117657945423896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6644342851) (lf 193520355475488)) (node (node (lf 1220629) (lf 3211591) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 139652339056726) (lf 7315365933) (lf 7315365933)) (lf 58829979639883) (lf 860201)) (node (node (lf 6789122479188201341064) (lf 3342701) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622757) (lf 51132995624981) (lf 69826438291535)) (node (node (lf 14966595743) (lf 1187847) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 104576584825608357357895706) (lf 14093884496544902529118))) (node (node (node (lf 9887797121271134814212) (lf 3375401) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 128654135607336) (lf 26940786663433) (lf 26940786663433)) (lf 5704884293) (lf 57731139018789)) (node (node (lf 117108525703317) (lf 3457357) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 16644915306) (lf 4228259887) (lf 4228259887)) (lf 1053955576194228418) (lf 109412288176133265261609002)) (node (node (lf 10404368998033204142098) (lf 3228021) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437512781245968597014) (lf 118761551593620) (lf 7449976881)) (node (node (lf 88521290481808) (lf 14362402902) (lf 88521290481808) (lf 88521290481808)) (lf 139100905971869) (lf 51133398294605) (lf 3195139))) (node (node (node (lf 1302673) (lf 3391797) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 116560447045686) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6912794691) (lf 129757741613220)) (node (node (lf 47832446984211) (lf 3391835) (lf 47832446984211) (lf 47832446984211)) (lf 16040452263) (lf 14832738501) (lf 7315742797)) (node (node (lf 2214830101) (lf 1089543) (lf 2214830101) (lf 2214830101)) (lf 31339772715033) (lf 118761685827734) (lf 1007699)) (node (node (lf 1351717) (lf 10201735192) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 1826911) (lf 3178765)))) (node (node (node (node (lf 873787397950718084) (lf 3227927) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 15704662122) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4094042145) (lf 140202699579551)) (node (node (lf 1812111379) (lf 3375425) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 125358553464916) (lf 837765199746654370) (lf 837765199746654370)) (lf 5973270537) (lf 1071984270166769830)) (node (node (lf 84628054252196339615170568) (lf 3408231) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1532067) (lf 14027423888) (lf 7449960551)) (node (node (lf 2214846487) (lf 15301640197) (lf 2214846487) (lf 2214846487)) (lf 11585104750433446215706) (lf 136354006220952) (lf 8523833403))) (node (node (node (lf 1237127) (lf 3522847) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 128653061865496) (lf 127005875314855) (lf 127005875314855)) (lf 6644392003) (lf 7181475939)) (node (node (lf 46731190509587) (lf 3408201) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992683) (lf 16644784218) (lf 12684992683) (lf 12684992683)) (lf 12175328519692063703115) (lf 136904835899561)) (node (node (lf 7969822190145161576584) (lf 3408241) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12148056213) (lf 102762974726248130400632900) (lf 131407411994831)) (node (node (lf 12819095703) (lf 10201653272) (lf 12819095703) (lf 12819095703)) (lf 4094124061) (lf 122610379350171) (lf 14093884494345342271550))) (node (node (node (lf 1286277) (lf 3506473) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678582280) (lf 100067638165556) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 97926681115943859833552900) (lf 107598678076773038304280644)) (node (node (lf 7822122132367603810436) (lf 3391829) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468971) (lf 17047683198) (lf 7449468971) (lf 7449468971)) (lf 5167996997) (lf 109412288176132714901618730)) (node (node (lf 120409073885339) (lf 3187075) (lf 120409073885339) (lf 120409073885339)) (lf 12416639127) (lf 52232641372183) (lf 1657385143260479536)) (node (node (lf 2885984291) (lf 15301927012) (lf 2885984291) (lf 2885984291)) (lf 1135011022429847708) (lf 121510733455565) (lf 3293443))) (node (node (node (lf 1433735) (lf 3522869) (lf 1433735) (lf 1433735)) (node (lf 32438613270563) (lf 126456051843126) (lf 32438613270563) (lf 32438613270563)) (lf 47834057990211) (lf 61029808365639)) (node (node (lf 84023517546408279781031942) (lf 3539291) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3288719401) (lf 1695823) (lf 7315693645)) (node (node (lf 6241361941) (lf 10200743941) (lf 6241361941) (lf 6241361941)) (lf 3825541145) (lf 5973401685) (lf 7852564533)) (node (node (lf 55528894275619) (lf 12080783412) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866551) (lf 6376087583) (lf 3293453))))) (node (node (node (node (node (lf 548899) (lf 3260687) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 14227767313) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 860289795624386718) (lf 8523603999)) (node (node (lf 927837191354318982) (lf 3506487) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831861283) (lf 116560715481146) (lf 58827831861283) (lf 58827831861283)) (lf 118211393151171) (lf 108202919607636519910162470)) (node (node (lf 118208171532435) (lf 3473761) (lf 118208171532435) (lf 118208171532435)) (lf 97318524526761) (lf 12322920488879339946054) (lf 130307900350637)) (node (node (lf 12684861595) (lf 12080685108) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 5973401625) (lf 8523800631))) (node (node (node (lf 565253) (lf 3424537) (lf 565253) (lf 565253)) (node (lf 30239724216359) (lf 17046683665) (lf 30239724216359) (lf 30239724216359)) (lf 1441185969645944864) (lf 1144036915261587614)) (node (node (lf 10109185061857406386195) (lf 3522881) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 3020251173) (lf 139652204838996) (lf 3020251173) (lf 3020251173)) (lf 12101532535097922191368) (lf 57731273498665)) (node (node (lf 119307280507017) (lf 3359083) (lf 119307280507017) (lf 119307280507017)) (lf 33538661720085) (lf 6107619411) (lf 7449927759)) (node (node (lf 4228112407) (lf 15704563818) (lf 4228112407) (lf 4228112407)) (lf 12685107371) (lf 51133398278171) (lf 16980484317))) (node (node (node (lf 79790579942186610048679940) (lf 3178789) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 100066832859176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 111063963566275) (lf 6913024035)) (node (node (lf 46732801187861) (lf 3162443) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 16644866148) (lf 12684992677) (lf 12684992677)) (lf 129206375243971) (lf 1925227)) (node (node (lf 50029859676187) (lf 3539313) (lf 50029859676187) (lf 50029859676187)) (lf 31339772698647) (lf 102762974726248130400518164) (lf 140203773452463)) (node (node (lf 2214846493) (lf 12214255623) (lf 2214846493) (lf 2214846493)) (lf 11658617006051033448476) (lf 999920078253801626) (lf 140203706269886))) (node (node (node (lf 1679533) (lf 3260715) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 125356405981236) (lf 128105521160359) (lf 128105521160359)) (lf 954875284410613892) (lf 130307766132933)) (node (node (lf 30238247673875) (lf 3359063) (lf 30238247673875) (lf 30238247673875)) (lf 11879702695) (lf 7315628109) (lf 130857723322570)) (node (node (lf 981871590655615122) (lf 3383707) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 103367511432038939215052822) (lf 1007733)) (node (node (lf 10699552938607316860963) (lf 2031623) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 4228341791) (lf 139103053717709) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3522835) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 14630469649) (lf 125906229436579) (lf 125906229436579)) (lf 1144019320927797406) (lf 69825364418591)) (node (node (lf 401425) (lf 3440955) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 126456320278586) (lf 102816082665643) (lf 102816082665643)) (lf 963883583311200390) (lf 131407277777095)) (node (node (lf 7895918115861830975622) (lf 3375461) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499317) (lf 14966972619) (lf 139104127590573)) (node (node (lf 14832378013) (lf 12483338298) (lf 14832378013) (lf 14832378013)) (lf 833265998702641304) (lf 729113) (lf 16712016089))) (node (node (node (lf 1613957) (lf 3162395) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 100065759117336) (lf 56628003266595) (lf 56628003266595)) (lf 4765294659) (lf 6241853473)) (node (node (lf 10403111059) (lf 3490115) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 128657222615126) (lf 7315267629) (lf 7315267629)) (lf 43435877294147) (lf 860261)) (node (node (lf 119309428007061) (lf 3506539) (lf 119309428007061) (lf 119309428007061)) (lf 11363716799950966136852) (lf 6107586579) (lf 69826438324327)) (node (node (lf 10805829787) (lf 2064517) (lf 10805829787) (lf 10805829787)) (lf 12819325083) (lf 104576584825608357357961290) (lf 2089087))) (node (node (node (lf 368657) (lf 3211559) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 119858042454056) (lf 26940786663461) (lf 26940786663461)) (lf 46734412128323) (lf 59930162520133)) (node (node (lf 117108525670547) (lf 3375437) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 16644882534) (lf 1433647) (lf 1433647)) (lf 129207314800843) (lf 61030076801067)) (node (node (lf 50031738740763) (lf 3473779) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835849238) (lf 121510330671253) (lf 1144045712696787118)) (node (node (lf 270365) (lf 14227767303) (lf 270365) (lf 270365)) (lf 139100906021037) (lf 6241869909) (lf 2064632))) (node (node (node (lf 647185) (lf 3457325) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 16912908340) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1026937276964839556) (lf 129757943210180)) (node (node (lf 47832447000599) (lf 3490135) (lf 47832447000599) (lf 47832447000599)) (lf 12819226795) (lf 15906480331) (lf 130857655943338)) (node (node (lf 2214830107) (lf 3506559) (lf 2214830107) (lf 2214830107)) (lf 31339772813337) (lf 122609976533143) (lf 974947)) (node (node (lf 11476983971) (lf 17046683655) (lf 11476983971) (lf 11476983971)) (lf 8523341879) (lf 1135028616763703452) (lf 3178761)))) (node (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 15435874321) (lf 125906229502117) (lf 125906229502117)) (lf 4228325409) (lf 140202699612367)) (node (node (lf 1712273) (lf 3195197) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 139650460008506) (lf 129204361715875) (lf 129204361715875)) (lf 5973270597) (lf 130857454854342)) (node (node (lf 18143619768341) (lf 3506533) (lf 18143619768341) (lf 18143619768341)) (lf 1532087) (lf 16040845519) (lf 1135037413930401964)) (node (node (lf 8117414157133615939732) (lf 14362386518) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 136903762026649) (lf 136904768684216))) (node (node (node (lf 319495) (lf 3391773) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 119856968712216) (lf 127004935774371) (lf 127004935774371)) (lf 5033746499) (lf 193520355442720)) (node (node (lf 29138736029715) (lf 3227975) (lf 29138736029715) (lf 29138736029715)) (node (lf 90673421238059478307651620) (lf 125358956118106) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 58829979607107) (lf 136904835916005)) (node (node (lf 7969714099905612644488) (lf 3285391) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416622741) (lf 46734814781461) (lf 69826438291503)) (node (node (lf 10671579287) (lf 1105937) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 104576584816600607743361050) (lf 14093884496544902529086))) (node (node (node (lf 1286289) (lf 3408169) (lf 1286289) (lf 1286289)) (node (lf 26940786647049) (lf 16644374568) (lf 26940786647049) (lf 26940786647049)) (lf 6778626117) (lf 64328745918501)) (node (node (lf 117110136316053) (lf 3539279) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 16913350762) (lf 7449485359) (lf 7449485359)) (lf 1053962173398221003) (lf 109411845445267746617638954)) (node (node (lf 102815008792731) (lf 3342709) (lf 102815008792731) (lf 102815008792731)) (lf 93696104730989123407757334) (lf 120960574849172) (lf 7449944113)) (node (node (lf 88521156264080) (lf 14630469639) (lf 88521156264080) (lf 88521156264080)) (lf 851282596235411612) (lf 51133398294557) (lf 3219847))) (node (node (node (lf 1433745) (lf 3424565) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 117659958689846) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5839118407) (lf 1062977070777794724)) (node (node (lf 47832447049751) (lf 3440987) (lf 47832447049751) (lf 47832447049751)) (lf 16040583343) (lf 15906480325) (lf 7315742765)) (node (node (lf 4093911069) (lf 1187845) (lf 4093911069) (lf 4093911069)) (lf 3825639465) (lf 999917878962077846) (lf 811091)) (node (node (lf 29139809902627) (lf 11274616849) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705583) (lf 6376087639) (lf 3195149)))) (node (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 2031633) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 3825606689) (lf 1144036915530088654)) (node (node (lf 5570207763) (lf 3408193) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 126458065109076) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7047012361) (lf 130857387475110)) (node (node (lf 84628054252200188107210760) (lf 3424615) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1532051) (lf 5839167571) (lf 8523735147)) (node (node (lf 4228128799) (lf 15301910628) (lf 4228128799) (lf 4228128799)) (lf 11585104751532957843482) (lf 136354006204568) (lf 8255266907))) (node (node (node (lf 1368199) (lf 3359011) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 16644243480) (lf 127005338427555) (lf 127005338427555)) (lf 97322144410151951708749891) (lf 6778806339)) (node (node (lf 46732801122323) (lf 3424585) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 16913219674) (lf 15906218155) (lf 15906218155)) (lf 113813212455107) (lf 136355080093924)) (node (node (lf 7969822190145161560200) (lf 3441009) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447589) (lf 102762089264516544363790356) (lf 131407411994799)) (node (node (lf 14966579351) (lf 11274616839) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 121510733373595) (lf 17114718431))) (node (node (node (lf 1417349) (lf 3522857) (lf 1417349) (lf 1417349)) (node (lf 89464347826477860678565896) (lf 102266661453876) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111747289283) (lf 107598678076773038304280612)) (node (node (lf 7822230218758660702340) (lf 3424597) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243495) (lf 17047715966) (lf 4228243495) (lf 4228243495)) (lf 6241755211) (lf 131407546245323)) (node (node (lf 120407194820755) (lf 3219847) (lf 120407194820755) (lf 120407194820755)) (lf 101717107859607) (lf 103367511432038939215151174) (lf 202317522370608)) (node (node (lf 6644080675) (lf 15435874311) (lf 6644080675) (lf 6644080675)) (lf 1135011022027194524) (lf 139103053766869) (lf 3326211))) (node (node (node (lf 1695879) (lf 3359031) (lf 1695879) (lf 1695879)) (node (lf 58826892337187) (lf 128655075131446) (lf 58826892337187) (lf 58826892337187)) (lf 56630151012419) (lf 61029808365607)) (node (node (lf 118207768879251) (lf 3318163) (lf 118207768879251) (lf 118207768879251)) (lf 401455) (lf 5302214727) (lf 7315693613)) (node (node (lf 6241624093) (lf 10201636888) (lf 6241624093) (lf 6241624093)) (lf 136901614297269) (lf 5973401685) (lf 7852433461)) (node (node (lf 29140078370853) (lf 12214255633) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 6376054863) (lf 3326221))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293455) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 14228267092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1144019321196298414) (lf 52232909938767)) (node (node (lf 1187857) (lf 3522871) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 117660227125306) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486173379) (lf 108203214755541699262988326)) (node (node (lf 118209782145171) (lf 3490145) (lf 118209782145171) (lf 118209782145171)) (lf 97318457409680) (lf 14027448519) (lf 139104127639757)) (node (node (lf 14832345243) (lf 12214255621) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 729173) (lf 7986798679))) (node (node (node (lf 1122437) (lf 3473689) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 17046839422) (lf 56628003282983) (lf 56628003282983)) (lf 1441185969377509408) (lf 6376104025)) (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 119861129461846) (lf 7315234859) (lf 7315234859)) (lf 1477237858288320520) (lf 860263)) (node (node (lf 119309428007063) (lf 3391851) (lf 119309428007063) (lf 119309428007063)) (lf 64325524299813) (lf 5839151171) (lf 7449927727)) (node (node (lf 6375596055) (lf 2031621) (lf 6375596055) (lf 6375596055)) (lf 12685107355) (lf 51133398212635) (lf 16980484285))) (node (node (node (lf 684626317392527492) (lf 3227941) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486322021408760414342) (lf 102265856147496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1613893) (lf 7181459523)) (node (node (lf 83417800140907063963435012) (lf 3195211) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 16913301604) (lf 15906218149) (lf 15906218149)) (lf 129207314784459) (lf 61030211084363)) (node (node (lf 32437539397651) (lf 3359091) (lf 32437539397651) (lf 32437539397651)) (lf 65424767508503) (lf 121510599237829) (lf 1144045712696983758)) (node (node (lf 270367) (lf 12214919222) (lf 270367) (lf 270367)) (lf 103916399665325) (lf 120960977551514) (lf 17114833145))) (node (node (node (lf 918828892453732484) (lf 3309867) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402121) (lf 126455917625396) (lf 128104447402121) (lf 128104447402121)) (lf 1026932878448541828) (lf 130307766132901)) (node (node (lf 47830433718291) (lf 3408215) (lf 47830433718291) (lf 47830433718291)) (lf 12819243183) (lf 12249124504285601153092) (lf 130857723322538)) (node (node (lf 981886983818403986) (lf 3408255) (lf 981886983818403986) (lf 981886983818403986)) (lf 1515577) (lf 103367511432038389123694614) (lf 958563)) (node (node (lf 11208532131) (lf 2031751) (lf 11208532131) (lf 11208532131)) (lf 8523341883) (lf 139103053717661) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 14630920282) (lf 99517413531813) (lf 99517413531813)) (lf 9371806279240076607646) (lf 122610245099727)) (node (node (lf 1187977) (lf 3473723) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 128655343566906) (lf 129204361732267) (lf 129204361732267)) (lf 1035941177349128326) (lf 131407277777063)) (node (node (lf 7896026202252887867526) (lf 3391845) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1532085) (lf 16040714443) (lf 1135037413930598604)) (node (node (lf 12684861589) (lf 14227767301) (lf 12684861589) (lf 12684861589)) (lf 1116994424628740264) (lf 136903762043093) (lf 16712016057))) (node (node (node (lf 1105927) (lf 3195163) (lf 1105927) (lf 1105927)) (node (lf 56628540137507) (lf 102264782405656) (lf 56628540137507) (lf 56628540137507)) (lf 5033730115) (lf 193520355475544)) (node (node (lf 1237139) (lf 3178821) (lf 1237139) (lf 1237139)) (node (lf 4094009381) (lf 16644751446) (lf 4094009381) (lf 4094009381)) (lf 58829979623499) (lf 7047258153)) (node (node (lf 119307817394313) (lf 3539307) (lf 119307817394313) (lf 119307817394313)) (lf 11363716797751741415444) (lf 102157552558725185994768402) (lf 61030076833871)) (node (node (lf 10805829783) (lf 17046683653) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 104575551798932480008470554) (lf 69826975227999))) (node (node (node (lf 630801) (lf 3260711) (lf 630801) (lf 630801)) (node (lf 22542605918217) (lf 125355600674856) (lf 22542605918217) (lf 22542605918217)) (lf 55530505150531) (lf 59930162520101)) (node (node (lf 117110136283283) (lf 3391821) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719403) (lf 16913317990) (lf 3288719403) (lf 3288719403)) (lf 129207314768067) (lf 61030076604459)) (node (node (lf 50031738707987) (lf 3506547) (lf 50031738707987) (lf 50031738707987)) (lf 11437512784544570728486) (lf 120960776315076) (lf 1144045712428351662)) (node (node (lf 270361) (lf 14228185172) (lf 270361) (lf 270361)) (lf 139100906021021) (lf 6241869901) (lf 3162371))) (node (node (node (lf 385055) (lf 3522861) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 139650057355316) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630279) (lf 129757943210148)) (node (node (lf 30238650327059) (lf 3539287) (lf 30238650327059) (lf 30238650327059)) (lf 16040452267) (lf 14027432133) (lf 1941613)) (node (node (lf 1946378261) (lf 3539327) (lf 1946378261) (lf 1946378261)) (lf 3825655849) (lf 122060287959238) (lf 974931)) (node (node (lf 1368227) (lf 17046757502) (lf 1368227) (lf 1368227)) (lf 8523341871) (lf 1135028616763637916) (lf 3211529)))) (node (node (node (node (lf 1597587) (lf 3162391) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 15436226662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228259873) (lf 140202699612319)) (node (node (lf 1204243) (lf 3277117) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 117661971955796) (lf 129205167055019) (lf 129205167055019)) (lf 7047012421) (lf 130857454854310)) (node (node (lf 84628054144109948558278664) (lf 3539301) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1499299) (lf 8781650092566125297862) (lf 1135037413527748780)) (node (node (lf 1302559) (lf 14630469637) (lf 1302559) (lf 1302559)) (lf 11585104751533025091626) (lf 136354006221012) (lf 8523833451))) (node (node (node (lf 581639) (lf 3440925) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 125354526933016) (lf 100617059377319) (lf 100617059377319)) (lf 5570617411) (lf 193520221224992)) (node (node (lf 46730922074131) (lf 3342663) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 126458467762266) (lf 11879686315) (lf 11879686315)) (lf 12175256455500821782594) (lf 128108608659625)) (node (node (lf 7969822190145161576596) (lf 3342703) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685058213) (lf 51132995510293) (lf 110621361574202983892762670)) (node (node (lf 12819095707) (lf 1187975) (lf 12819095707) (lf 12819095707)) (lf 4094124085) (lf 104576584825607806998102042) (lf 14093884496544902398014))) (node (node (node (lf 1417361) (lf 3424553) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678582308) (lf 16912810024) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 6778691653) (lf 59930162274341)) (node (node (lf 117110136348821) (lf 3342675) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 139653681234026) (lf 3154468903) (lf 3154468903)) (lf 1053962173398212802) (lf 109412288176133265261412394)) (node (node (lf 120407194837147) (lf 3252619) (lf 120407194837147) (lf 120407194837147)) (lf 11437512784544503480342) (lf 990910679573102740) (lf 7315726385)) (node (node (lf 1335331) (lf 14630838362) (lf 1335331) (lf 1335331)) (lf 1135011022429913260) (lf 6241820749) (lf 3227907))) (node (node (node (lf 1695889) (lf 3473717) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 119858981978166) (lf 1400875) (lf 1400875)) (lf 6912860231) (lf 1892455)) (node (node (lf 84022336846697872777953286) (lf 3473755) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8781505959783715651750) (lf 15906611405) (lf 59930565189709)) (node (node (lf 6241394717) (lf 1089553) (lf 6241394717) (lf 6241394717)) (lf 3825639449) (lf 122060220711062) (lf 13651140118578578866258)) (node (node (lf 55528088969251) (lf 11275477032) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705567) (lf 6376087631) (lf 3244301)))) (node (node (node (node (lf 73733) (lf 3326231) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 2031761) (lf 1368103) (lf 1368103)) (lf 11806195463340117327904) (lf 1004422578034032798)) (node (node (lf 1812127763) (lf 3440961) (lf 1812127763) (lf 1812127763)) (node (lf 1053944578930204834) (lf 128657088397396) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1477237858288320580) (lf 1908841)) (node (node (lf 84628054252200188107194376) (lf 3457383) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 837769598329962642) (lf 6107603027) (lf 7449960527)) (node (node (lf 6375612447) (lf 15435874309) (lf 6375612447) (lf 6375612447)) (lf 12819341499) (lf 1794139) (lf 8255266875))) (node (node (node (lf 1630343) (lf 3391779) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 16912678936) (lf 127005875298467) (lf 127005875298467)) (lf 13356277955) (lf 6778806307)) (node (node (lf 29139004497941) (lf 3457353) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 139652607492186) (lf 11879686309) (lf 11879686309)) (lf 120410416455883) (lf 128108541542568)) (node (node (lf 1269787) (lf 3457393) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 102762974726248130400632852) (lf 140203773485263)) (node (node (lf 14966841503) (lf 11275395112) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 122610245001371) (lf 17114718399))) (node (node (node (lf 1679493) (lf 3162411) (lf 1679493) (lf 1679493)) (node (lf 101716168335525) (lf 116560312827956) (lf 101716168335525) (lf 101716168335525)) (lf 125907840311491) (lf 107598382910851810972958756)) (node (node (lf 7822230220957683957892) (lf 3473749) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449468967) (lf 7315497035) (lf 131407546245291)) (node (node (lf 120409073901723) (lf 3342715) (lf 120409073901723) (lf 120409073901723)) (lf 12819292311) (lf 103366625961301253300994070) (lf 202317522337840)) (node (node (lf 2886000675) (lf 15436144742) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 121510733455517) (lf 3350935))) (node (node (node (lf 1433759) (lf 3408183) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 16644489270) (lf 58827831877675) (lf 58827831877675)) (lf 56630687883331) (lf 61029808136231)) (node (node (lf 100615985504407) (lf 3375457) (lf 100615985504407) (lf 100615985504407)) (lf 3288703017) (lf 6375989319) (lf 13429720636300764741676)) (node (node (lf 85837127663781805736280084) (lf 11274616837) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107875993) (lf 48934106603545) (lf 1675403389523623988)) (node (node (lf 55528357437477) (lf 12215001142) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 8523604055) (lf 3162383))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x6240d981d0985703845a685f317d625ec011801f07060e2c4c3897f1842308e18189630fd6214c5ef4bc9934e308c5e489871012260c011802113561f1c4d78315065e262c43883e70fd6258c5ea4c2992c221525e4c8091306008c010832f10e21fac4b18bc9184f17fc6104c239326269c5f5897b0b26308c40489830f2a264c07089a717d625ec2c9857308de1a7c012801f184a21cc3f088bb094530960118021065d308e5f5897b0b2620244c180e1004600841c18987065e21c43f589630ae217cc5e48c218f0a0fb43db4c1f8bfe2f5460bcb5b0ab930164ac88e8901330143b18809004a007c2c08c170f1a26ac3e389af0bfe30543db8b7512c625a44cf87eb0fc622e444084a909421acc237897f0d32087c11d834f130d305e4048c050b022fac4bd8c0d169e263c3bc89ab13361f1c35a8c17135d2d3e5f5897b12ea25c400e80d50aa22d3c4d54b1f963e157260cc96511c9301660c8809183a1e3434f8beb12f60e24070897512e2008c00f801d178625fc181825d10aa1f8446d8bab180a263a5e1c69f0d761ae44cd899f16ce2ef45e14c1d97922fac4bd8389182a1e5460dc595131e2eac58e8bd4983316044044c0d87121e52603c023003e1aa4609480997d625ec1c489930b261e54606880913561f1c60389af131e1de44cd86b5182f267c5ba8c1587da2302404c8091791304e181825c901330344c98beb12f60e242c9879510122306186898690131a7c0708023003e0fb43c28b9712fe0c0c12e885310b61fac3f38963118220243db4c0581aa30125cbc69f0d761ae4601899b133e0d2431c8723172e2d9a608cb55121930366068992981326bc6048c0f8712164c06a8b4d026e154430d818d03a130365f5897b181726ac6038c098b0e263a603c59312ea25c400e80d5169e1542602c0490271300e34f86bb0d72266c4cf8b670e46244c3da87e512d530060e1813a97d72fac4d3489592ba22525fcc4790d012fa63cd830f13152026012801f17d11f7e03887df10112fde41287e3120618d25f5cbeb01da261c5fb8bf897ff24645fec96511712fe62c68bf917d52fee3bd8b6697f3073c00f8021023e20943f1890313561f1c4d785ff0c692fde1bb8bf697d72fac1b88377130e2fde186898297eb2f3429e4bf391b62fc64b0890096eb1e04012801f0d4e2dd25e5cbcb11792f0e45d8bc297df10fc2474bed8f021ccc3d94beb9326163407080250042007c0e7811f104a209c3f187e5120622fc31a8be9894217cc5f3c46f0aed2f961be879497c7073c08f485d8fd2217242bc95910ad2f865b6890c97bf1acc12e4bdd8c061eea5b3c02500462d9a5edc72317b318e434046639756263a32fc65f0ece198a5ebc23b0d2d2f562ff87830f6d2f4e3d98bd196da23fa5e7c2f101092f3646e863717971f8c4814bc9935e1f1c4d54b1d963a258a5e3c89d178b25844394bc3804a007c5e0c69f09512efe45d8bbd92c2243a5ddcb0510a520a6484882897732d5447f4bb790fa2ed64b2889a905b256c4164bb3976626aa2a2c7b70a061ed229ec53d0ed21512400c07102a62004417c95d105d2ece3e389a69763133c2e34baf867e19ca5d5c02500422eaa5d6c46300cd2eae28e8540975315044c74ba790ee096442cc7e510b12e963bb887112ca251a5d1c60f099a17225d0c70d00cd2e7e35a8694973b163c3ca4b9b8d6a1e525cccb0510e12e5e4878683172b1f8448d4b938be615c25c8c6130aed2e3e38c869690f71fa443d4b8d92c221cc1974b8b8fce23825c4c0250046007c330890f0fc222ec2528b8788de15ca5c2c5411707244c5c0c94111bd2dfe1978b7d91c22dee484887896f322ec5bbc96111b52dd639184a90f6a2db445c4b73870e1e525b8cb2710ed2dbe109826c96db25944b14b6b8c2215da5b4c4770d012d9e31c866096cb0c645b1c317003522263f5888896c3216c5afc7e711812d76240855d0a061a025adc8e912b225a245ac95711692d6628f898e90cb20cc49a886496af0dac114832f0d0e21c45aac96512312d4e3bc84570cc12d4631c865c969f03541c487a90bce17941a08067041e012409c813d035e07425a6c58f0ae12d2e4b189690fd61f8c438889b11020cb4211811506a12d26338866f09ea119259fc513167d2d1e3a2851301092d1614c86ec968718ec37886d2968308d435c8698924b25944924b3f85ea021259ec257167724644b2885296730e9c2e14b37851a0eca59ac0f501e62cc2599c883123f250448f4b31845e08c457acaf5000d2cbe0f98672965b0ffc30d87c4965702cc1974b2982c2170a593c7e512252c96076835096471dcc3b284570afa14ea590c229069d2c7e4728b1d8fd6236258dc6730cda1aec10b4b07800e080c5834b198bc2019a58bc3cf16012c5618d831d00351fd640087d580a61f543fa4b138e361a0a588c7d1017a2c3e3e78006961b133c3754b0b818a2c260038b0780a61f3c4ad87f2960b259443e4b0392321a02580c7090e0e019a57fc4cd15fb18542e04afb8f0a0fcc3da4af98f0e1a0257bc4c908892bd603887d312ba2002579c80100e12bc622086e495df040c2b94aed84761a62575c7a50aa92ba610683130676006c230855295cf03542a94ae5842619c2571cac50d422b32570caa10af62aba56fc0290152060c0b1807300cd) (ReplayFast.packedGroup 6 0x31ee3e38a2298f3165450f4c77876a1eaa63ac51d0a7d31ce3e38a1e98d708fc34e4c61970614f2626c4d30b9122964b784230fd31fa44524c3389a6171a3f1c8ff0c69194e3968680883f286c31d81f30ca61f84411887f113a246c50f8c33189a31ac4fb820113f60c3c31d81f318d627dc10089fb0af2280c20f80b318e6282c63089f30b2a281c3bc851d08ae150446c87eb128e1f8a630c9f71406107c0598c7314160dec6304c738af2164c4f981cf00860dec08f441f83e602440478341061a0ed44ff836f07c20d441a780e1049a04cc20f81cf13e531c63788c6f8e3a1d62635c093011e09ac13a821f0d3e1ae45898a1698671ab450f86530fc224ec0f98a1b0c761bc46378c3318da27da619c76f0ec615e4049808f04ea31ac1c3838b13fe27ec4f9878b1416163c62a8c33140d31be3788c6d13ee1ae450b871b0eb131b6181876098d7024c047838104e931a623c868698cf1cb43414c6588aa196a631c44b08e21292630c30d13fe03b462fc3e106a1194e3298a1e98bb172c223855498b71bbc3d54c5984521a1a624c5d90fa314842918b088def0c44189801a8cb318ec37b84590cb5194e62489f7040227ec4a4890f03e6286c31d86530f221964505858f140e1ac43bc87d08cb3192c2bc8a1b0cb2281c2ca89f30d62010c62c87631446316c2a4805900ae0ce438987aa98b70d041e5830d140627fc1bd81cf07c203b41a8811d10fb21f44b2882098b3286c3f9c63b0fa31bc432d46598c761de428e87e28ca731244fb8457140e16544f980430896115462a8a0b0cae194c32c820113f607dc0ff8949143618ec3e887e3861a27fc3c5830f0eee1e7c50147d18b2a27cc5058579136625d4043876f0a52001c3e787d10fe6014c0e589f314161f8c62bc30d13fd1f8e1b980ed023a208441287eb0fc621f449e8353049a1d8262ac58f08ae281a629c7190d2902fe0e480bf02311f4e4ae87d28feb1fd40384c5181da0d4a627cbff093d2c0e23c8759127225943c38b02989307cc6248c4d8f22287a25bc6db0da6137c25b4c4b838e0fac2134c498126023c13a878d143d311e1c38274988b02fc1964c43839e18d2620c3b7084530fe3f98052987b08045a94c3b8032134a61cc51d186f030c29f4c3588ae196a619c0c3185f2e1432d4b0f8fa22c3a615c4790ab930a6061832c9847115c60ec65b170614ea60dc27f050a16c42d6814b029e12d42578b08982b2dc432e48c587ce1ee2235c95b11890f6622084e908d50f5e1ec806107ad3046057810a89e308ec13944ef89e213bc3364c0f8d5a2b12605c4f308c9302635986ad149d301e55486a11555300e3588ac897d31a7c015802d0d6219c44ce4bdf86f2010c08f4bc99566163c5524bc38d461ac45284bb38b9217042bb80ad0bc6058a58cc5e316312ea66148872972f16442b94b818f3230825a7c8bf17021502489c941117d2306377866c9013087c34e47e58bea18c2331c46f0d39105610f834e88270fcc5ea4347882610541a3898306d2261c5d989af0f360c544c54347934e104c20a83670eca198c3f2834713251f964d384130eca10541b386630d3e1dcc5f5897b004a008400f8809131e302c5e48540882b269c20987710eca00940118021082a1a7c4608983065e21cc3f288769183269c20987650ee21054460878f0f1a1dcc5f5897b01c225d44b880250042007448989930b0215044c780d502722f0c0244913934e104c3b28771082a23043b98beb12f600940108809131e302c2a048c18d3e009401188db11be1f963f087e510aa244c330899b0d6a1aec4cf8c0712fd202620989a717d625ec0708975181e2fa44d7441588261dcc3b289a717d625ec0128023004210543318983065e21e43f388e10f2a15e42ca8ba88cc7269c20987730ed61d945f5897b004a00843ca85790b2a164c4c789930a8223643f588e512c62ecc4d78c150bfe15743dd846f08f21c6434a899e882b269c209876517d625ec0118021003e0e241c5898312fe0cbc43987e110aa0c0c5ef44139012269c20984150cc6260c3bd899b0d760dd44bf46638f1a2d3c4c787791356266c3e386b5135e267c60a858716e910561b38beb12f6009400f87950af216542c9898f13261df43bc89831356266c3e389af182a2dd42ff8bd5133e258c3f588b911fe24e425484a10c6a1acc237841d12fe1a541098719185a19ba209c809134e230420a869f06ea25fc35d86b91336267c5b3890f0fc224ec4d587c7135e1c8c3c0875f0826300a20ac36717d625ec5cb89930f2a15e433188db0fc224044d587c7135e306c2ff84150c692e5e5f5897b1713164c3ca48c1930620244d38b8906ce30741a3c8c10d3e0d1c1a2836f12fe1aec35c899b133e18e423c8b6718221a1a5c4c993134e20241b38983183a1e34460869f17d625ec0708975068e0dbc4bf86bb0d72266c4cf8639172e30245c44c1d97d625ec3ca85790b2630744c94bc991b61f8445d84a88cc715e42ca86629013269c404898317d625ec5e487630ed21df43bd898f133626ac2ca87c7135e30ac4c985ff184630bc3ca4c318cda1e942a74c2f8d761ad44bf899f0b0211e4603855d1832214a611c023003e0e0c1c5898712fe308c6134c2d8dde1d72615cbeb12f61654070897512e200745a68c2b0f2a1aec024813b0272)) (q (ReplayFast.packedGroup 6 0x1d44bc89b700ee22fc4ff8bfd0b9234d41d88b15061e31ec244843f13f6285c439874f0dd921ce51387851416287c443859313e60db43f58a230bba281c061877d1436289c39686410d4e1a0448d891912c225944398939065e1d6463881f30dde19cc5094bfd8fc21fac5058a23143e22fc4ff88870bba01d402b8979136e01dc02c844309a62c542328a0317fa1e946864bfd936e01dc221848f00b2134c23785790e321a3439c86dd144e19b43cd8a1315f63154356896317fa127a443ca1f14461f1c50587e10fd6221c45f856e904b256441248bf9a6222fc5b24887944e1f843f58a0b143e288c2b785710bba0244047807300ae01544bc89b700b227fc1f687a5110e323a69dcd3b12d5323e0578c11027a037c187831115be006c45fc4430b91221e51389ff0f0a038403a805712f226dc03b83670f1e0d4444388a712de22fc50b874f0e4634343da8797143522fe2378a0712f2016424484650b0e22fc3568c8e917f220c4a088bf093e115c64748bd92b222f269ec8a7110d343637286e7099e07c46864d3b923e1a0269cc0e10aed34de3cb87b49a6b01cc02a8d338162058a5b2c979136e2d92698c07300aa0c54697c31902c534b62bb8107062a0c5c5d984cf003534ae00b8489021615da694c7190dcd1bde4bc89b70ded31fe1ef84268fd7015402c85eb0fd6287a574c55d0d02247648f88ea920f345445047eb94462ba450987eb141e1f8402a897900b21e943e38a270f3217e44838a0b169a31fc48e856f08de349c50b848908ce154c053812119ba0df406c4d278d421e045ed8ca70f6d241e5118a0f0f8e289c2fc85cb120e34962c0862e993f1c6464f49078f32241c484896d18fe2f525b1cca70f6524764bc89b7169a31fc2b78795123a1e043c28a1713fe12240838b62923b1a7c2378a0f0bf21e6403b80590f6e25a44b589591282247449f8bdb142e122434686b909a21b944fb8a1b06061bc43b04d2399c627ea690c2350d2d2ba65748a229a3f1c643724d1d8d6a1a5a574cae9143d342e244856e98ff0fb41f38c7e9a0b11bc2ae4ae99a0a283c6858a1b0f3a2ba434f86b50d76285c4fb871b0f8e289c3c085f91a371ecc1818d1992d6345e3af8d15928224fa574cd051a16286c3f58a0f0fc2015c02a8979136e01643ca87c70f4a289c2f585f90cda345434b866f04be07bc57482169a2b26dc03b8a1717de1e042b7890f141625a42238959117a344e3538d118b02343e23c849e9a1701d402b897900ee016438086e70dca134400c844105360c3c58d4d0580ea015c02a8979136e01dc02c8a1f0f4a342c3e3874f0d6a19b43378d050bd6118426886eb1a1b2c5414d4d0b80ea01dc684c7c70e99341e639855c9a0b01dc02c801903d213443754d0384262dee35b867091c323845bd832c9a030f9c3da4cff8de233d267ec72308f233ee60b87b299f303b41b88c8d07da32641a84cf7960a236267ac63b0cb9330635b866c98f30d4459a834e9007200c03848e981c204ca3f5ca0f00aa01642f585ef18f215e42e589f3143e163c50587c7144e1e0c3cc85f50a4a01d402b8979136e18bc4818901120e25644b0890911d223cc4b68c8d0b5a1ecc48789ff09561c6450d87eb0dda2c546604cf397a218c2678c9030c6d33be484890699db01cc4db80d5019e042a675c01702c2313263dcc7b143d33a64db89790dbe2c54673c4cf161a0ec42e44ce58cda1a342224ce38122023c1c4859519a133860e78c8d18e618c2665c3a50dd531ce60c88fe8fc3288c63987e100ee01cc2ee861e98e731cc6658a2299bf329c3444cdd80e626dc09080a70215336e3d98cd98eb2335e4b18cd592ca24e2669c74f0dc9334606a813c999f02440478103199b0e0c09d4ccb8fc201dc03985dd0c45332638d8cc78c821a02662c0e1170d32e60598cb898e7015402c861118e617ba3f3c7e7120d330e0708572997f040c5cb4cb9888e154a64ac77b04022d423f0c05900aa32543f086110bd532763d987bb0f360fb463fca03062a27fa3f0c05900aa17ac2dc8a27193a281c2f985cb19721f844ff490f8f2e31fa3f5c07500ae0064376831505351f862c38caf11fe24043f587e112c6236c4878a1f197e1d8c3b287790f66284c38e8cc3143532fe65f8a1b0f2e1c743d9876f0f0214ec50b844708ae284c35a8c850ce20c3464d4cbf997e330c50984570d5a14ec3b787750f66196c38c86ef0dc9330e03a80570e021bac18a8cc1862e0a6a65fc79b197b0c545014cb9944e281c2f9807700ea32e43b287730f2e286c50f8587195e24043f088db0a76111c22b8a130e0219b437286b50e9d32ee377865a997332bc47f87eb12c6308265bc589196b073c3184cb381860cba658c2290d0532be2c3862e972b08a43bb8683172a2522656c3ed184232ae1a78ca992d222064ac8880994f25a4652c9591239328e3bc820106562dc45a94ca192da2e2c29d4c9f8e3a1b9450d4c9d80b201542f847e78ec21f9c4a14c9b80ae25e40f58216993323b44848884992f239c4b08948992b287c03b807300b2015431287c70be12c7e58f8c74991b1e2c6464c938d3e1ad450b822919230c0c12d4c8f8cda284a646c0ed0ac1322e181875a9913115c29d4c878a3a14ea642c093011e320e1c084f0990330644384c7f8e3a1eca63ec3a702c5) (ReplayFast.packedGroup 6 0x25840bf48cf92c223ca445c961111521b64b2886c9017259440548a792ca23c215ac8a705692036453880c8357229c0d54807914e201a3fec8a70ff9224e45388929057229c415483d921220f2466c90911f122b648488ec90d32504434483b928220ea3d1c95f0f451dfe4aa877e9157254c3bf477792a21dda454c94f0eed21be4a5877690db251c3bb486b929a1dda297c8d70a5d141646a850489cf2334273486991a6139a421c8cf09cd210646884e6887b22a421e483f915610f241ec8ad08790ad643782b4907721b415a483990d20ad241bc86b0569079641f81e4906b21040f2480d90860792405c83d03c906ae41d81aa82ff20d40bf4807907205fa402c83702fd029640580a48ffb20340524071900e01c23fcc80500e1014e3fe80528fef1fdc02947dd8ff2014a003c7dd000d1f6e3ed80068fb31f6400347d78fae001a63cc78918f1306e3cf8c1a97e31de45f84b578f122d5a5a5c36d169535b63c38d6c99f31e2c67c4ca38d62328a656c785195932763bd8c9c97fb1de45fe4c238d46308a649c36f19252d763c38b5c966b00cc59a4b31806a2cc2695c0131a551f3e01187ce9b231e146d84d5d8f1635725edc78117b502fe1bb80be918b1e6c46244138f36104a6b5c6a11ad532563528c948cb31de432c4b47807e2d1a07cc03301f1032601080c895f71e6c57d420580460812103c023040d03ee01980fa81ef00cc07b4233806a08ca241c0370905011600f8044818f00840634ccf8572364215bc093056d32162c98cce97df00fc5f74c0b805a302a608c6b91909146601d8c10812b025428c448d807e1232248c03f0921124e01f8492891f00fc2474469805a11a2024c0390091146e04a851a81b300a406c40dd8052037206dc02901b5037e01480de8613024c184430b81260c2a0e9c09103a5075604881d4808f00e40234b3f807e2cfa085c03b0215043601d810c821f00ec0874243807a090a088c03b022111960168464860f024c18341d181220742123c03d048d092601e8248848b00f41224467805a119a236c02d08d90876015821c843300ac10c421b8056086a10bc02b042d364e0148d92992f13a464b43d9805a0f626e6c6bb0f291f3e31c86430c8a001c10387cf12b6211215bc2b7060d372e0e78377084537260c985f100ca0f726e3c4cd0b81371626686ea9b87335c3da4dc1899a1b926dfc4cd0e761b926dec4cd0a2d36ee5e88634925725044954db9843e11bc34c4db7865621d64ac8874924f25844934db58e061b94274866c8fff1ffc0384cc788f2331a22dc4a7095210b422d4db385c20b7c1a74db187f236be30287b68ff7014c47e87fa9b5b18246d5c5250ab936a63ba865a9b4f111c24f4da580820be413a4da38c6a24fe49f8941120936863c580ed06da0d4c64c85649b3f23043ac4d9d81c20d4a6cdc639153536663f787d38fa6001a169c2d305a20d3a6cbc0b3065936563788a9e9b2702a40c180de9b2307a410e4d8f8e32363623786949b17335c3ad4d898b9618c26c3c0ed1461361610f826c9b072d6c6464d818e321f126bfc789045e19143414d7d8e5a1eca6bdc4470cc135e617c821f04e535de2f9856e9aeb18443e24d73838618d26b6cd6d0d0133563ac891999aa24626b8c4cb088935be2928a989adb1dd42b1471180e21ffc3f6470f8e1e01943884d6b8c721e0439186829ad31abc6454d6787e60e626b2cd650f0a1e2c5594d6594ea1e0c5414d6394e21e2c5434d6195a21e0c5554bb580c601843894409837606fc5a64407881201fc20348e586e2073c6468423176a23926afccd915f5357607685850ac5356e69d87b49ab3073c08c4d578bce17940334d558bfa18d26a9c06300ca0f526a8c57b190d2d265a48d4f805a19c2611c639184535361b78d4b87c20d3a60ec51f0b0e30724a4c9490eed3526104866e979f00f45e74d47805200b42a94d458b0e147c6444d438efa1dec54d4d418b1e154264ec201193a325269fc9e7010934c60dd85769a5b005c686c019063d33a631c863b15951ffe4ad87fe993b2dc41954c978882134a647c777192e1572638c029005a1552630c8db143d315603880f7100a24d440e4bfd8a762e0c3304ae98f0e2ba246dca230f8e236a5f8c6a108ae2de624f8b790a75236e2e5841f144e17fc45f88db142e1c8c20f85ff0f0e327258ac6ef18d9258e350865a91b71fac51185dd18aa2ff44b1841f0fc2172c46d84cf0b9234d43d28ce691b7284c50387790af614742ac89b700ee123422b86950a761ce446d8bf1162931565fe896314461fac3f0807500ae25e44db80590bba1c0433684651a1a00645868ce9053523764ac88dc97fb288c35a8a13083e1fac2e585dd140e160428e877908ae14ec46d896112021f1c58aca270bfe32ba4b1ca1b1446107c2e587c7144e1c743cb87830bfe24463d988bf92c6259447f8d24910f2564488487388de305a20fc7e100e626dc5058a1f110e164c439857718220d8420f8a170f1a1a6220fc7eb144617745038a0b143e221c2c989f3136e1f84439857700e6304418689fb01861df44bc8d2d1436172c3208b151426107c45f4b15936e25e403987e10fd6282c5118a1f10e615dc443859318222d9418a8bb308820c5c18680570f4a2c6a45fc57918aa1a8c630866090e711bc3f58a0b0fc2))) (q (q (ReplayFast.packedGroup 6 0x2674380871d13493b5e38e8ac29dab115c29e4ed3877a3b460fe832a9d9f1484323886e9d9b030c6e58ecb978e0cb2764c2910dcd12b61f384ad0f6d3b1e28e85609d8b0edc0e384229d7b03b451444ad92d221d4760896711160f9c1db8ebd07320e5c195832d0136076c0a988311066211c3eb87dd040e11442eb84ad0df6210a761c51d10dd3b061df8ebf818a0cb275ec96f0fd2259c445896910ea0f9c1db8399072e0cb4210809b02a60b3c7074ebb8026003c01e4eb98da6137c36d4eb7905e2184144839b0136054a75ac7050ce53ace02184a89d6312242cd4eaf8df61d62756c2010cbd05b64b787e912ce222c4b4887507ce0edc0b6480185b62002755c50d192d3aa616282169d4f224c4b74ea5887e15da751c5d90bae1f52750c32f0a6b1dd429a86609d3f1c8c57d4e9d9226209a74dcb71065d09162b9857109121214311807f04892dfe0618b7f186d3a6622386b50ce13a5e2908523161d3a562eb862e986f162461b4e938be603845a64e918dde1d82747c52d0fad24ce02989329d1b10b42414e8b942a27743fa4e8992b6259452083831505125624a862e99732ef45e2866119720cba743c5911d0b040c2b84e838c8e3a0629588d09cff16442a74e7d8b9e18ba73dc1bd0c4539e6338866d058e085a73bc303084139d6181895a9ce708a46334e718a5a14ac0a68af49cdf15ec717ce2f12d939b65f9853a9cd71c745694e69911a23d460d83969ccf1c8c5e98cae9ccb111c0f98670903b1f6440e4e638aba39866398d249cbf147467e4e5d96b61eca72dcbd51b9639663f4896e9caf0dbc1a74e558c82394e23c8ae89ca30c0c1ba842082db0cb41cc8dcb084605b404d819902a6032440988309c9f0fcc1a84e4d8c821cb4725c8d11c93259c3d94e478a261232722c4610889390e37a87d49c830bec3af4e3f87ee0fd43fa4e3d81921f6440a4e3b829e2c2271cc7d3103203da71bc8130fed38d604586349c6717d45574e31955217d455a4a0f941e004c007801111a938be677862e9c5b0c0c4ab4e2b914e249460d86d29c531f5c4184e27954a1e0c54b4e2595921e0c5544e238f361e8455f4e219036200a70fc317048938766eb8e1b91a2259a70cc007116d385e2eb84590a75385653185f514c1384e54c85f5152d38462e6862e9c1f20bc5794e0d95e6231c25c4e0b8a4a1582704ce071bb925c61db89709c0f1e6c3cc8a889c0b1e6c6ee4e019c02380e2fc85ff154d380655985f5157d37766f28ddc9bff0a3c3744dfd8c32186c0094dfb951e0f841cc4df981da15926fbc23d0d3937d6041850d1be71bb44ae829a9be3144428684449bdf01e403e861e9bdb00fc01d85729bd7142404a4de9839e18ca633c6410f02319a6f3cddd1bca375c3c08a7a9bcb0f9c3db4de39bae243c53e4de18e361b426efc1b902c537766108a709bb718ec32d4dd980fe188a6a7c02b1a9d276e006899913b5375e3c283f30f6d37565208a590b1a374e02184a69ba32a3453d83f3072d31665648a5915a22a0c31c878918b1373e30e85150c4601fc0de874f0d1a15ca6d8c5150e9e188603f86248c3b1884040861c999f01f403c8624993b06f40864c238ee6158464c835297b7163451e4adf837a04424f7c6af158908661a0831104310126047804893d7012409e49e793c629141b88a2893c70dec1b78a2c93bf034c2a849db88c2133c2aa86e512ba171c3818ade93af28d40768a7693a700640f884d10dd9273e4e585ef0a9d272e2a981910a9d26663f085db1331271e06a81369387110422e89ac937f2abc2c18a3c93770c7c01d803d06c926de0158029068126d601f803d0d3926b6372895d0e2d25660f48958935328ac1c18a5a933316e42ef895d00cd25e626784c70b72119c2a7497186ea0804195496587c20dbc210496188c2257e267844492bb1b9415e86ec92af1e244ab495b839e0dec21449598572085a4abc3e106de08a41a78955976e10824a9c7e70c6525463528c9c929f1de4611494d8d422f6a00dc9950035252e4c8894c929326244a54947935a25224a0c9a9128d24d64d889409213269449a48fd930a242247cc97d11f923ce4d088f891e3267447948ed930223c246bc98d11d923564cc88d691a725e446a489992ee234a01cc027007100be4b9802e85c7007444c42b78056333a042c2e3056d01260138048808f009c0234045811200c4022401380260212008c0110109003e00780848037274c00d494d939e006a4a5c9c7003525264f5801a928f279c00d494193de006a49ac9e3003524264e1801a91fb26ec00d48f993be006a479c9db003523c64df801a91db272c00d48d793ae006a46ac9b70035234e4da801a80f701ec00d407980f2006a01fc03f003500f601e801a807300e400d402f805e006a44cc971003501f603e801a807700ec00d40539132014a003c899000d207e44c881e80e323f403847db91fa1f6a3fcc9350ff11f7649a87dc8fb324d43ec48c9926a2322427c935109d22ae4ab88aa8faf255c3eb484792ae211a40dc9571035204e4ab88128fe3255c3f848c792ba231a430c95d10c120464ae881090bf256c42f484b92b6212a40bc95b102d21be4ac886e907f256441f483592b220d2052c959014923464b0894890872584421443d92c210f241cc961107107964b081e482ff) (ReplayFast.packedGroup 6 0x1f6434f84df102a254c0e780c89fa314c44f689af0a5a14ac3ec88150b1a03227e6cd410b022aca79fca5906060dd41db8f3f10e22f1460c889d12ca256c2148e89150629040e185950f2a012435a813b15a203840818ab308f2159279fc53114b20c0c1ba83b7144a27b44d7832d01663f347e585cb0bba388c55f8fd1039a3cfc7eac4291fa71fa44854fd186ea0c0c1db8fd11fa623fc3174fd3865607cc45385ad10da16c421d814f1e6619bc26f869f0fce18ba7e8c375076e0cac0fa832d060614b429587d9102a18bc064890b0fd2256a7e7c4ad093d3f361db8a5906ea0cb405987a51f970c0c2aa85510b2a29044ad86b3113e22f47b84fc982da2b6a7e3c62f033e18da76fc1f31dbd3f062998fc10c9221b27e2c51f0a753f0e3178fc18bae14cc3fb886d1f7f191c3eb4fa388e23e8a79fc1cd02f618c240bc817161e11c479f4fbd816615527ddc09901f13ee62c885509f6f17742a84fb59e2e19727d9c4e90b8d34ee1bc8c2897db1ccc23b8d3b17d93e8e293855c9f0b1a7c3ca4f27980a159a77fc565095b306445c416d8f961e6c75b89f5137a0f9c1db816d149212b42f985f90c0617fc525897f1452164c7948571148a03841b48f0506a22f144458d3d1d8220044b787b492ff0ddc77f44ad87ce1e6c3db896d19de12b47c88a4c895b1e6c1f387b712de1fa47c48a29076e259c4458397073225a44de897f13ea167c1228a4b095a164c1b38369148a3ca408186130092203e09c813b03120742256c3b70f360f9c3db896711160e5c4b787e912d221d41958ec5054a12b2122cc0510ea0edc2bd851d0aba3cbc763886f087206840f187d30fae206441880f706d23c9a0b6c7cb1d6e295c1ca816d0be617e42ff8a4d149617742c78b4d0b8615440da80ad1ede034c0b1416d8a623adc3e58a5707ce26f44c0897f0f360e543db896912ce25b44b78875180a33bc3f48f89145216540b68a4d101e29141c180491f46292c7438245020615cc2048f84901f1e6c1db83e711160e640a7814b072e0da4656832b065a0b5c0ef82a5101d05b64b787e91f1228a42ca879b076e0f9c4b3888b073204fc298859f0bba05b42e385510a9e0da422080cb148a0c5c4764fb187062e227d7c51d0ab93e7e39187588907010c2414eb78f363e7c1f383b706ea0c0c210889f113a226c43a888b16da0cb41958ed307321edc3da854502de07d40d185f90e561c744ea8a0d1d6e2bca7d5c96d19de32ba7cfcf9f1f553eb6081859302753336081859319993eae2cf879b1bca18141f383b706ea0c0c3da84210e561c7444f889d10ea222c769832d06560e641cb809b02de07d44324fa98d661d7a788c6b51e21120e75984a70892120a7d3c6e51f4b1e942e04fa38a4a16042b086351f4303846004f6b9ed63e7e4b787e91ca30f9c42fc3b71ca1203e064880f10be2c3c74182889ed73dac3e5879b07ce0edc1ba83030f6e10842f985f91c02227c51a8b4d11023a1c070835114ed3dae7b58f9d92de1fa47c44f6b86f20f9c3cd87b70f6a15142fc860513aa28341db8f891ed61cac44f87f910ea20cc622832d016a054a7cdcd2515613e6637787589f2f35047b785c29eeb3dd42e04f958ce63e4e4ac86ea9f2317346574f8f8bb2031463a4f8d891225027bec5d11ef93e2e569863b15893e261f38f87876e372a7c2c5110c453e0e2c08d2502ee18d27c0c6b314a93dfe37987589efb052c2d84e8d894e3a347594f7b843e198a7bcc04309493dde7b785c69eeb06e42e344e189c218ba7b9c2410d393dc62238eb29edf060c05480d89edb060c2aa4f6b876e372c1cc8f69911622727b3c043094e3a342544f65806e00c42534801865a0e641cb80bd034620027b1c5cd15753d8638087aa9ebf21e47aeccef0c693d6e7518af29eb31c043394c45877e3112129c2530d113d5e02284a69bcb1e6c6f24f558af22b842b8810314793d4e0e784229ea327ec0078013002223f2122c10306ca0c5c18c824513753d3e0c6813c9e9b068404f8152834b0d4c541419d834a067408e4f4b88ea12827a4c1a90bfa2bca7a3c6390d4a19825d4c1fd1da60ab45d4825c9e8b00444764f439226127a7a0c011128138de71b80c89e7f15942ae80a101ed3cf604c85290ac13cee0598d409e73163c2ca8a3297d7008400f8beb02353cde5398a311e522a5a79ac8791052046a799c32b1da63cc60fa8b089e5f14a404f85609e5b11842a74f2b9066054a794c5931d093c9e760832d017a054a792c523017a14fa791c91f10d53c663ff8f1915e53c8631d8a689e3f1c8c5334f1d8e3a29a278dc0c1023d3c6661f8ee30fa53c5e31f863d0fa53c562ff8ec69e2721dc48985890086115c2544f11973e12245a44f0f8e4608a4786ccab0f693c2e3ff8af310061f5c61f8ea31dc53c260f6829a9e0f1f5c0d0883102a53c1643f896706a21edc5c9c0e117253c0e42a82569e0311943394eff876e3b3277ec6b51c5a2b4277dc51d15653be61f08a829def238463a4ef582a60e62779c83110661f5c3ee85d71dc53bc618b831912693bbe11f848b1d753bb622b85409dd70224046825c9dd304fc2e14ee788ae1ac429d877516a53b9621988d09dc71484226853a9dc30d446d98e2101f13b7e22386729dbb27fc4f98c8514153b6e22b865e90cb054c43282889db3)) (q (ReplayFast.packedGroup 6 0x37ca81ec50d0b8d40ee0db8404a073163c6a350379fa6108a81acadf026640ce0d981d0a06317fc7024c2b8f0e30aa57cc71b15f133d61018cf4a05f1c143818066a05b1e1c2b1902b923a1a1a814cbff094d409e11480ed0f0e11e435580431aba23ac4778859105634f412d811d082e0d52812c47f09022bd2811c3d107a6019a810cd3d0eed3d9e28e857f1ecd407e0ad85c691c314742bf80c311c2150280ec5830bfa37e280dc2d703be0a1a80cc2130cdd405e055831b007d4056357863b0e3a196c809cd691fb72ef449d4cff8ef618ec7ed8cfea0233f6c32d500f8c7e21ba583c1fb160d403631f88d0835300dc3ea81a896fb0cb45be853ea01718643a187c4a01306d408541a989fe06a4579500786a20b741a950058a4e11c42b1500384760e041385001816a0cb25d6c5510aa6064c5d64b138c822c4a7ffc011002600ea7fec5730a222fba7fdc51317dd3fe604484a89fef147c2d84ff5814e03627f9c1db054a0a2267dc72908ea33ea79ac021003e0d1c6128f3512f53fc608e8fef905623ba7f6cb8b11513fae17e84209fd318ec4374c2986ee30a27f3c43f08cd3f963578cfe9fc71b947f0c4430a16123273bc3751ced3cfe6528c050b0a3cfa67fc20119fd3f7e5be85409fbb1ecc487872315953f6e593886a9fb334543ac4fd7811a1d7a1fac79b07ea1cac3da4ba18e162e827e8ceeb040228427e6c453093d3f2e01b80330ac53f2632088d096232c4461f4fc188b21bec7564fad8ba614ea73bc79b07ce39dc72c87b69cef0edc73b4f67818615027a9c5811e7f11e477ec6810eea1572746c58d1ecd3a2617f8760834b0694537879b14860e545368e8907ce0c0c77e85f30bf2181430185ff14c61acc7468f339a321ed2746ca430d66298418189f9138229bc38c872b0e3a1c8c3ef8a69116e3e9c26684cf1d1a28ac7948593080e15c4057810111fa3d440f881ef05ee1b9c161830a9d1b3bcc2c68043113e22f47464efd94860c0c1f3879b0f6e259c4b5896d12de222c68a8cef0fd23bf435987610ebe1bbc38c871d14d21b9c13b8f3308320e5a799c633084a172c63b4efd87ce1e6c3db896f0fd225ac68a8a43060627e44e089830842109c1dd83b9038e1acc3b0875f0dde1c64395871d0e461ca45348a6715e61b9c3ea89590df6299435a866e9de70dec0e784269d1306945354d738dfa1d6a69dc64504461a0a5d4c44113d713a4233462b9ede1552299c3e71ea506960b68a59144a27b44d78add1f920edc1ba83030a660694564820112e21abc43b8bc51a2a216444e825d04ae25944ad84291d12108402082dd150629040e181cd1f5a1d8455986fb0dfa1f547a441a58a6617cc52c830306ea0edc51289ed135e069443b887110f22f1468a8b0518322e2c44e896512b610a47448421150629040e181cd033e18a431583e300923eb435987611c022acc2fe8f491006206c4f58aa51e4a3f2c6a880f708a6158c3ea8499175127ae2f983951ae616542ee85c30196034c09d81b502c506962998a5906060dd41db832d065602cc69d857913d6227c44088bd034a37562c38aa4834b17cc52c8fb70aa63804223856f169a11bc07086b3094637541278e87034934ee52c8375076e0cac0fa81f3065a02cc76985330be628944f689af1ae62a947608d3b017a290479f889f113a226c46e8881117a222c7e58ef31e662b5c380866f0f1e3bf454180490206164c09c4f3391ba0cb405e8ec11da61e7c7678fc11e66114c29d4ef3935e28944f68ef31c022acc2cf86010bfa054c7e68ad70e0219bc339869f0d6a111c6878ad09f9b1e7c7e0839907c63c627e5c51d1566164c79485711506038462f4f3f94b20c0c51289ed135e10a421089eb033e18a41f1859315661acc2fe8f491e321f543e988df08a611c47a14d738be629641818fcb0bba38042c7856f13d6154c237889f088e22f4359849e8a6729641818375076e14cc564820112e21abc43b8871178a2c9c42c8c19113a097412b896512b610a474484210082087c5418a4103860f7c7d68365156603842c08d729d331fc43fb4d739d8e158455287750a4a16543308abf088e205e2ee854e8a6729641818375076e3cfc552853310ee21c45e28d15183222744b2895b08523a245418a41038601242c386b30ebe1c647d68ab30a3a15742378479173e2b42299cf3f154a161c52c8375076e0cac0f9832d01663cfc5528d3b14820c0c2998ad70e0219bc3c6878f13d60124451813d19de35ca299ca5906ea3b041db832d065634ec520853303ea07cc05e8ed306061e7c40b8e991f8723fc6574e99944a27b44d78fc310da240c32088dd15a23a6429d48178f3e29641ba83b7065607d419680bd016634ec5208ec11da628944f689af0bae3f0461f8f331136191c4b2842913d623440e3859311ce205c5594533816629641818375076e14742998ab30b2618bc7e989ea9e7f29641818375076e3cfc2bc8fcd178a22744b2895b08523a245418a410386012409d858102062aca7e6cf3f0af229641818375076e0cb40598fb71c462afc7e685cb0f4a27ac44d88a319de3f440e686329fa30dd41db832b03ea0cb42988a2513da26bc7e88fd693d72964513895b08523a2452081c313d53f5e1ba83b7065607d40f9832d0606229c43685b10b5a053c21d866f1e66) (ReplayFast.packedGroup 6 0x1e2c1b483eb01ea0d42798c1fd1e613afe3be83c31d7d416630584750ab9415e0e1813498830da41f08c40a0ab1c7469b5039835e0442789c6b90f293b562c58ed49db3030c3be8f129d8b046c43e83529b2311e46d04d4f86a6340658288fe99ff0804358905499f7090c34e4c77813605421fcc78507f203a41a84be98bba155244bc7dd112d2f7631c8c8e97330d445cc832c972b34f41a9401d81ea1582006cb0506a5002e3578cfe801300340058009003a25024dbc71b0c822e524d8c3df0be61f124cec3e51d890fde3cd83f71b5d26463948bdc82eb109c0ba842082e72644211817702e631d24c8c17d02f231d24c6c6ef18ed26261d2829a930b0bf46d9875a9303182c67d497d8bea34924bbc2df05621fd24b9c94907ce0c5446b48b5852e1b9a122c3ed069d01763cd8d0080b7072c31b402b837e06e41d9402781c2070c099401d804e26141868989005626dc187805b00ba0f6c3e389b10f0a26343cd800d001600241229039132225cc00e88b51302418435c869f0d7623cc4ce86390e461de422b8afb1abe25a437e8887194a21bc3308d7f12af3a5c4228204916b009c4c2830d131200ac4db830f00b601741ed87c713621e144c6879b07c20ed41229039132215644bb897306de0c0c2108957113e227444d8881117a222c5b6835107322bec2a28d9107ea027c77088030b1222d45f48482805b2d7c451402b8f1e091481c89911a9e26740138985061a2624187898d07c200340058009070e23b41c488f90b120c0c3578ef30086115c44f8029917a12a2013c245005625f42c980270f1e00b2013c05b0052009c02fc13d027204040e8402d848a40e44c88009001600344a38587005625f42c990590f8e26c43be855912ee25cc6a78795133a0d9c1c5838311da262410083030f0a0fb401680bd018a017c19583c11db2243448b8bbd160a1fa449d8351084e1d7c0cd87291dc13b66100897712e600747e0904316a52e4e31e863f161d017e3c28877178a2c9c782877116a500b6100877d1d36415a015c24520722644016802b0f1a353c22b899c805700b4004800b001a251c1229039132216240e780c306ee41643e389b100be00ac22b899d17263c044a186ef1db21d62016c009001600344a38245207226442c481cf01860ddc82c87c7136200b402f802b20ba267478086710dde3b643c687591726250a82ec245207226443be8009001600341bb80c320b241743c8878d20c223b4789c2011e260cba830c05d004e00ac82fc27104ea0b94183505d848a40e44c88009001600344a385890186073c3be837717ea175c2ec85cb20b21f1c4d8897712e600745c98915114621e482a8f89065a07ec10188d7076a30fc18a87ab1d2e2624377854107da196c3c28b770ee23c125c9c82919de04645c98634a0b31a7c6a786ad1339415e1008be920ab115c3be8b53065e1dd47ef50538606095a825c22904ad412628c8081091d410e31e863f1611410618189649ed71e2c31c8479115222b46ae4e0d88f2351e3208af898e315fc67c4c5184020c0c4cacdb7113e1082488c78b164909164ca805b005a00a4013800d0016002401582450b96251c8218c511222154c3d287a9132219cc4db899d11fa1de461c897d134b04f409c89a1835e0742488c995209626c43c18009001600344a39043048a172c2bc89a51322147463889a1195e240c46e8c050aba11bc488904120aa2672488cd4f12222c8c4ce4c71932215e48218c638a3a30ac6398cae934b15e482589b1132a0024005800d128e410c12285cb0bba165446a88f90a4a269463188f31cc230aa631c5250f321e0c821897712e60034005800912221a7c35a86b9133a23b46928cfb0086240c48088ff117a30144678b6d1d66318c2b085ad17aa1ecc487845501d60b8470649118f06410c34a8719122126964ca8009001a002c12289470bba2354292904b13621e6447c87832086009c015848d0922020c285851320ae0c3418a88fd131a37cc4d28c711a9e400c4ce88ed0ef63daa638c00d0016002434f86b50d72267467f88ec98a3265482589b10f060024005800d128e410c12290530bba351c2ca88d50af21e4c47c87990a4a353c82c899d11fa1dec82e88e711de234469e86390c7626844848c5108de123439d8697043e0d646384c518f260d9c34c9049043e31444c4505d8af200340058009191a30ac2ae8949134211bc8245053a086172c016802b132214742bd87a50ce626743bc9052987315ec0e78c3920b72fcc3185059861a415e67c8988a0ab1de42bd851d20a7115c29d905196ee413e4808d24a083264428e800d00be00ac32590411e01413622b820117f9412e004800b001a1f1c4a3504986b21e4c34c5047891a1a72821c5ff0f8e26c2638cda113110916006800b0012251c3e389b1132a31c44c8857b048a262428e85ff19f225f402d8029004e0034005800920862354822904702661e4409a504795be04440da85c2a08b07440d690330b85410e2ff87990b9a39bc6134245932a1f1c4d885ff0f0631c44c8857b12e600a4013800d00160074004830d062a23f44c6877d0f360edc1f3816d17aa25fc1c0896912ce25b44be8c05111633bc76383970732038412281330b9a070c31850418d3e00340058009133a3b6435a870111e639544d2503f8e76)))) (q (q (q (ReplayFast.packedGroup 6 0x71c02284750fda44dc3ff872b0ebd33b64ff8ced1416160488f89f30b2a0e2c880511f8bfe1e141f681cf06e2447c3f14ced91b6024c047807500ae016486c858f1a82119c00c843f0ae633746768795043a1ae4124826aa2830b7c579513f8a4a182461549c388c2270a89ec4791ad944ee3a786e6a27302440478055027a04ec05380dea26f26cc0438975226b0bf48114e1f9c3e0d92306c0eb0c1a1582899c6b31827010c1bd8c12a263111c33648c1888e230269ac5c3061e34d2897c0b11a6a0c6c469512d83e62d42592c3ed164944ae26785c0a2530a6c37651278d6e2bb2892c3030851448e353864121b9448634e869504ca1b0a88fcb051649447620e8760a2370ab421051198dde1d4c3d583b508411fae2ee87eaa22f032c2cd51158a3a394a889c79104e544464b48c05194a3d4a887c1cf19e530d63bc86ad186944360b085c6a217115c3ac8fdb0cb5442665387b4a20f1a9c86e510591a221fc592510383de090a880c091011e01cc87d50ff98322db482c872921fb1dcc3d950fb827a04ec0538110a1f3170450750f781aa154287ac23504dd43ce381845f0dca144c2224c158d62080460a8970a1e31bc436849eb95e227aa877ca71152a39cc54750ed8fd21082875c7811a6d43a61f0896521cf3da41cb43c985321baa1e3c3c70792019a49bc7df126d439618d831d1291438e35c8b729dfb2d5460c8efca1c3056c0ca50df919a25b286ec5851ca530d63788c34a1b7184c0ae85c2a1b3163c2a750d789ee064c0334e8f8a563a3a85ec88710ea42f433050d584721a5a715c79d1c55434e4ff8011001e004c4a450d1837a042a867c893125d43365498d4b1501432e01280230cbd193e32790bca1931f142bb81bb021520261f98afb069e1c64404503da07a170a863c57b0efa03148608bf318e9232625c88c9106523e64f980110026003c47c4bdd8f161dec5ee50c586d20d3a861c5d7213d43060e685d90c6142fe0c780d8a17b1d9c19550bb94c21a9c23c8ae921731c6c53450b7a1661e2c1a78351045203b451c50b59486299c52d8e2d14b942ce5558b218f122c82855c26f0f2609aa811c3010fe9002600490229fff00247ff4ba180122e82817c009205d2eb60048baca02f002480b4eef80123bba75dc0091d7501ee004807a999f002466749998012266203cc00900f100ee004803a937700244dd407d801201f201ec009007937b60048dec807f002401f49b5801226d26abc0091aad2c660048b189637002458d40678012019a580c00916012c5e0048b168fc3171c3f085c89bdf064c0c383b292e7002401e803f21561a6447989730af237bc478894120d216543e3801b11f224d423c81cf0bfe25345dc8634a15725cc3c6894092e737bc85589730a9e395627a84669bdf00248558973007a00fc03e88d30e022e84385890909a62504834801b216615442a78def01a619942e088f90d3223542c188f30a4a17d4353871b1ca942ce00490ab128241a400d89730e0224244698ba10e1a00f401f807b007215e48598555088e199434c88f315f31a9c3208479189e2be2859c54b01ae1e443c6830704e639e26f7c00900fa25cc380870b09a6234c5d090ab1bda15440c185c71bdd42b63cc86090f6542ae3d28973928241a44b9801aa0d300248554973801225cc2ee88d50bea14942e5803d007e16046928903120a301468a8c2b11e61a6434e869f0d721c643af830311d925ce004803b007e41a446a89410f8e24d48568fb512e61e642bb85f90f72006c4b4896d0a4a1e0c6028cef0b021574004803d007600fc01c847911e618d434c81c3039e1e343c7813b11f142c627484d093130aec4c450a985820c1a834c00900f21eac8549069215942be17c826ea15b002403c807d0f961894855c58f1bd942a62e18b39214f06140b1497387da25ca852c2a10595428e15c829a9f6b00247da402f805e25027dac7190e4626d4479402f8f8e00ba7b5c8a11a2a1d82017c935061a25240178335071223e400487a50f2237b42a8801b1296093e2ff857b0a3a33e2017c009126a0c3c46b879b007a0c344a4878507da1c2403d830711a62c041e9870111e21bbc01c802f11320b8c3d28f6b0166034406b833b11f2252c13581cf0b120dc43bc88ed06061abc779889f1142226c4438825110234545b68119023e26141fc834f0a8a0394579824f1f693dae004803b007a0c344a488f100720864139878d0d7237b42a8813911e6006c4a588f90a3a1de47b550a18c1a0fc43dd509f8bfe18ba583c45908a22c1a84ec56309fe1582584c1ff03ee2c2284dc1fb065d42660768118a12f030c5c248b58e7a22d267fc609121d2e163bd8457170a33fa84ac5250bea1572849c6130ae142460a683e50355423e247857692a30edc4a8508b8a4a422a846c2f90841422e3048560a1131e6430487b6a10f14942fa85609e2b1e0c78a50858bb230fa801c6b92005420e28e8562a103170483fc5150dc941f639f86150f8941ee3498576a0f30b9c183507792321d7a83acbdf1052216a168c2dd05a141ce0ec832a85a30b4421050718a462342837c3030ebd41b63c881329da30f04768506b87820cac154c2a90841203640683c1051541a63e38940a0cf04d48198570a0cb16442a94e999d320112831c2970dd9418617a840ca0bb) (ReplayFast.packedGroup 6 0x289c3c1871d19b226ca5d3c087112a284c33686ef12ea286c129c6a70e3633547064087912a284c34f80871416160450f88db0d761ad44fb8a170f0e11e45d38c570ce6083464982530aba1474503833b0aa9094e03a805711d6306448f8253061e0a6a649c07500e601dc2f985f51a6a283a62bc6ef12ea286c7068ca5127a31b25d3ca1f0d3e021c505889514261aec4fb86b5142e2e9c513805700b2315c33989750f8e1c5262bc89514261aec64d42538b0211e445c84a712721e1c7068a1b0dce1c64129875e974f11e43c385810bfe1c8c77e893920dd26ce2ff890e92eb2254509870114450bee00a80d8810f1a7c44a8a1300ae287c35d86b513ee285c17d889f120624f4043830318da1d7c37787190e362c6c3398a1b03d21b9a048c77d00862e9c6594087942e27dc62b8559083e43645038587012227cc1b989b3010e25d418181cf18da1d7c625863722a21c944fdc7271eb5024644a8a130122023c1c48593027a31b4377833b0ce50bee50f889514261aec4fb82fb06de27dc2ac837b1db90bee34f8a1f112a284c35d86b50ab2107c86c82fb1102215c62b889514261aec4fb89fb13e6010c64949fb912a284c35d89f70d6a285c11487890122023c1c485931b3a04ea17dc881104a281c50b89f70ab20244047807500e6015403b8f5113f6458c3c4822905f60d4c4f980e10b2604d406f8573002e123a8b1c9f700ee01d40398f510b0e3b7406181cf17bd27ee1b589faa2c3164c09e4c6f8d6631ba8afc0c306da0cb28acc4430b8144e602a915f01be02440478073071644e48ac8132a2bf225450986bb0126023c62350f5912a284c35b8093011e082487a4c478426311a8aec895142601dc46d915d0aaa1184469848d1681457644a8a1300aa45742ca854b1a0603628aec89514261adc02a8b9b16e60e2c06c4cdd91b617cc2ff8a0b1a82163c3ca8cdd16992e561f690c4971f087c5c74937972a248a17dc789045216340218857110222f412d825906a63acc25382fb03ea10b423b89369ee322f47b890d8912b225463d8a26a2b7110c6f951598b26044244bc3cb0f550f1644b83c4a2ab1c44022515381660d028a5c2990dcd36a65bb8bbd1b51366602280bd1b3136a66d4853a926f26cc043897501d2039457a4737926e1cda65ec7290ebd321600b80d898c3329c3dd49fb86f23b7244ac89518c2287c8a98a1f112a452c5058c8511b601544fb89fb1a820c6418680d893f7281c44a8343143e452c76e837b197a455402184571d6622541a18a1f22963b740e79155118620ac08f80c313f5455e358804306f6073c18186351206241442b88bd1a2a097475986570ec1454e6089152a2971eb444a8a1f0f06455c50b8c112295455e3918c60a2ab16041a1858d1db9454e3918a16a2a30ab4159842889cb139431b514f8c0618d2630ca1f112a31848a78c610d42285a8a7cc110d6227da65eca1f0d461ac450b8c1113ed318644a8343197a1d8c3c18a1f18c2282c76e8c8500ea01cc02a8077062a0c641868a031ea203641f3897f1a82281a888c6390d0532f665e83e72222280a8a6c5f90f65444618a8894997b453450b8cbd141617fc88887ba997b287c44a83430ab23b7465e896f0fd20c545018f8913f70c344fd514d912a45344fb8c11143d3c562bd8f14a29b225412587ad229701d40398077062a0c345018f51225f1dec0d24cbd80ba32f244ac895143d348e37e8c3e99db0dbc3c286390d4a08a434189231a7a091244ad12f13fe33b44fb836f0f0a0fb435888950eca348c3da89f312de073c3f48303084d22568978ced13ee0c0c44a8dc39a2e228244acced13ee0c0c8978a2318c227fc1b7878507da26cc0438175084e10840e383b50f561bbc3ad8dc3127a24e43b8879b110e22045b6865d048a26440ff8201044a0f1444a8af2a25f33b44fb86af225d348e3bc877b1a46281a897ca2313fe33b44fb836f225e25bc3f4896b1a2a31841f68303228744643b0512f98c227fc03a807300ee2e0450791430ee218ec6108a1b0be617042e184cf225d450e4ff871918c21c7450d914b22861e6c1878a02a297288c63089ff19da27dc3c280750f5a01cc03b8f510ef606941008a0322961b9c1d287aaa29727dc35783030dde19748a4cbbd228f24ec3b0514380e601d403b8b81141e30842f98d34a23f1c746e1cdc31ad12e062fc8b80a203110c2474ced943e1eb432580930122023c03a805700ee236c6768a070ef2440488f89f30716164c09e913916e61f2434f86b9142e1d3c391863922161bbc3788a1b0dce1eac19f83cb1e1209aa88fd1010c9633b450389ff07da26cc043807500e625d403b8589039e0dc488f85f30c0618142fc8a0f2286227c4818423084e0aac8a2c2fd15e63a8c31b51438b12044c46d8073117a1ab422b849f08de15dc08580ad0b85447e0e785891b761e141f68c210f761e6c38c87231406285c35c86970d2a08d418e848911a544063258ced140e27fc50585ff0a3a15ec8808cf913e544063258ced140e282c2bd851d0bfe1de412589ff0f0a0fb4043897502261ab422b911f11b223fc49c88b9220214ec31a84a9223a011437e91379d461fba88fc5ff16da30643dd8c2b0aba1c6450b846f0d721a52880c57b0bfe26cc04388d911fe24e444d88b902e618d486184a9093e)) (q (ReplayFast.packedGroup 6 0x45de18186af144227a44d5822922ee45e61878a92a2ef18e4625842102ea0d3c1dc88831a2a247c34386830a021c9c57987610df61f528bac581185545ce3c087bb194e4442630c7810e4631846b5517187da1eea8b7c7730bfe33e28b6cadd0f322af28b5c6eb0dca0bbc14d4d73860235ca8b4c0550022003c00988d6a2cf15ec631516585da0a6a87ec91f12d6248445687230f0616042ff90fd1855458e2ff8cfca2bb08a43558686923b11e42c28787144624742b247fd8a16110c26841478d721a5a05dc7d50fa602ec0a387fc91fb0c7418d88fca2731d143e2501d836a4072891c60515e5442e0df81b70b8543e65e88bd4908b212c42250f58c821b4222ac455093d43ce61f89850ffd31de2da85ad034631da082c10500f143c61f98356a1d71cb467650b99b5222ea851c4eb09a5426e2bd85f50c5d422e1b48c5ea1132a2c1008a46a0b30da41ba8a44a06306ec20250278b9217040c38162a04b01842f8501d815a058a80ac6ad08ae161c24f4fff80aa003c7ff500f8c723f92806c63912c5402685c8a669fcb1a843404b0b8a4207ec58543d987b217242e0818709e617c27e0cf2319913df62c481cf20b630da5eec0c306ee3562406c3690af61474350863917ba1ddc43588d11eb6120423f887b123e239c1f083e907d63b1c401807101e62cd43eb8867222207ec38d880d06553d6e28e857b191e1ddc240847f1a7a31e27aac3ff076e2a4a7a9c57b0a3a1a8423c84571e973f3c6154f3f86d215ec07680c3039e244443e81189e4b01540088013001e251a784c2e704e53bf6179808f80aa023a76ec7791db926de35489b698a31dec6284ed984963b62760c3791d813a2e2c28e8a9dcf1bc480a416d864205b2702c5311c0937e63c08df8964b0dc45924c7d86da244237cc6f918f91d263bd8fe48ca71e04329474780aa060c03345ed8e8e020c3a445e98bd2018c2f648098f0a202265cc77b1971120e2c584829dbb1ab488549b78f1226da628c37518a13b663d681a491cb160c4724ed18ef60cba760c6b11db12c260118b08960f008c5834ebb8f0e3d4a745c36f204d30e63be8c389d0700dc8124e4d8f0640c25bfc77d16fd05b63d6816c9c1b1de47734e058b123d526fcc7971c99378e3cd8de29beb1c6c8914dd78f0e3bf225ec4bd21e536a63bc8da8964b1e0c5924d678f0e3cfa470c77d11c125fe3be897e98471e2c6114d35933e3a2a684c3951c0926ce3c189b299eb18ec878460d8f061832659c77d196509163c2824492a30dd44a84ce38b02355266ec78320b1327e1ba8ed099371dec8074c938d5e3f02640c78b203931f63bd8cf498f71dec80645358ef214d261bc77d186d30d63d08f7c9823161c74a4bcf8b023d2a5d3c79d1d052d9628a8df4944f1e2c6fc46538c82194a511c6a71c19287e31d8c3494371cb48754a178f064222509c7832115282e3bd909a940f1df479249ff8efa3b024fbc79b1bad25c63bd897093e71e6c6b349898e721a724bac2eb1e11236e285910091a707c44c441e983d2428a44ac0ad20111fae02a8011001e004c47947e180aa003c009801113691bde52a823b1599107e02a8bce811f004475d408795462b7478a8ab080ef085c33940759056238a039c7710f6501661b4832a80af107431a4055912a284c043805908c231ec047805700aa288c3f587ab0f9601cc35a866f0dee07ac1ea831d11a501ce63d8a27142e1c8c3538077010e2fbc44a8a13011e288c02c87eb0f961eac230844700ea024c505858f00e63502049c7810bfe11e424f8efd117101ce02b80550ae61bdc053807280eb2254509808708c2015c02a85790b1a15444f980cb19c601ce469831b07a90166043805908ca110400b8a070b0e31ec513808f088e01d40398077193e024c5078a23083e01cc02a8c7d0fc1107e3d588db0f95024e2fc87990a3e1734317890311fe23745b6853b0ec61eca047ca1f12ea286c02b80590e2a1bbc0438895142601d403b88db0f8e1d3420f805700b225d438a87c7144e2254509808708c225d450d87970cca19ac3778093011e01d403980770dee2d947a889ff19ba0da46108cad12d6087c68a826f18de27da20fc465087e107a501cbd1213d107e5cf8a170d4e3042043ca1f112a284c043866d00ae01644ba871514361bbc5d3841f1406285c35387c71823190438d807500e601dc51387810f2e1d6449d8939124e2db4368890f095617cc2fc90f894072e9c505841f21b2281c02b8059112a284c043866d12ea1c5433881f300ea01cc03b8c811ea2324c60890f5193627fc24488d30f8e289c3a6869704be1e5450d871d0f0a1df403a807300ee01642c9856913e6030c1b6832f10e22db44878afb0bf2280c6758a0e9927015c02c8895142619b44ba87150ce201d403b8e7903ce342434b4c81912a284c043866d0dde19c40f98ba71416340c4fb86b306061d8449e885718ae27cc606c5931819315e021837b04b92e9e04388951426015c02c8ba7142e19b4377897514361c5450f8c811a0627dc35987c718ad32060438559174e285c44a8a130ce2287c649805700b219b44ba871503e601d403980771ea239e460889ff193611bc246801722ba281c89c851d0efa27cc061836d1aba32041974c9b912a284c03a80771a122e7a649c0770032079c246869898af) (ReplayFast.packedGroup 6 0x29b2970c60f0026003c6f652df992e170296ec43f09194b6e56a872d159d4b665328a4322ae28aa96bcba90b814b5610d82caa5a7171c0b092d19bda333a967c6b919f54b361148b12a5970da453f52c991020d4453f52c7a14e1eaa962c18520394b0e3bc8ac4a5834b043cd8797151d4b0654a879f15ad4afe95f8adaa52f02a494b52bf8f062aba95eca930f3e2b52086c0ad021a4a5c09e52bb92d2221c959d2b3158d4ad60d28a92a53b1e0454e8a511582299c7608a38a4bb0c6c92e5299a5462a0c3c48ad0a4bb497494e910b00220bb417a80190dce4ad464b8317247e170494c81850be61eac95c8df715b216542c7891d95aa2b3c5588a3f150203b448e52b98ad2123295ac01525694ade3bd8660a56b154494b923ea5634ac4563529d86364a72959c65b25631bc456a52af949e2b045618a791436329c7394ee79dce2b2a956ca9f14e62a6c54e90eb14914aae0d28a90a5531e6c54952a78f6e1ed43919272a54b0bd417686e6a4f749ec56e52a38f021e1453d52a1958e1de4551529fa36228b294ec01908ca018c2749299a5324a6e0df81b70b894a6600a81630b8d44be5498ac7225e29b294bc18302c54a4e5338a6114de43f494952958b022aba634d263156631a4568525da4ba0c6c0408015207a058c0c181850f5615443c68ad8a527299c5308a2314d14a460f7869ca4bb006492e84bf08c94a3e5288a8d10be299a946c1390276062406f528b8c821a0a944ca8d14ce3e1c51c5283a5062aba943ca9f0c822a72942ca9f16c62a7292ec31b0102020c92e8317081d4a06543851d1509497692e86690636020400c80152502058c0318f00a5071e1c56652818c2a171293fcac315522b0493ec4790ca5498e9318d61156549ee3cb8ad4a4f32aa45118ac0a4ef2b742ff8ab0a4eb17fc55452738bfe2aaa938c479155937d66fa8ab2a4df2b445558a51159628e44d9926d9cb246c2935cadd15622b545679269a1fa288a6facad715a237d45204d618f023582933cce9158619045605265954a15ec55952638f0e3582930c5ff155d497e5f0865aa4bb0064234525ba4b615ec2c18a30a4b72a5c2c48a32a4b349643c587891555496653a878714f5495e53f878b155d49561878f6ea4a72cc41a74f41801e3d02928c4f70dc9493e0da80ad022143c63c290f0a49b177c6a0524b8de218ec808524988f2147424f8b5f1151491e09e8dcd00914916100837504b1490e493891a9e37004478d4fc18c823f02920c457177a2ddc32c8b0b96a6281c29e8b0b0a7530be3bc8c2ea47f40f464b85c6a47b321c29d851f154d48ee39c87c4a4730c44189803ea46f08d48f852358d2a1a7435b8242a467249441052318d6e48be1048b48a45b111c681522b86260c448fb48c19a2a244c3ac88c1093d2526245848921a6436c1888948a453164487b52278b22488406a855109e6355c0049225841e0d02911c56f0ae2122c0808ffe9d3307340e78e98a4430354832521f8d6e1a5a71dc14b1c7548761788242a437186c90d4c898ede1d8c644521b8c32023a90cc0d3242f1e9c0ca521586320c5c4b950138e921bc4809521394ae48466e98a3e9f7b172c7de520f8632090418b91f70d39483643a8836a417173461b5209808e09aa903c55313960362902cdfd240708dc1b2520186fe47ea8ffc013090a47428fec97f147147ee20191f981fe0d928fbc489007d475608491d4a3eb0dfc0248134a3e73bf434c51f18d6e1a628f7c4890d3937c62228df109a93c6e0078013126907260e48f1aa3db041c2bb51eb8e7a1cec7ff51e9908e1fda8f3c4cf22d54796244848b001e00fa8f1c013001e004400d51e1813203ea8efc5cb18b547760c880daa3b709cc13882bf060d4766231854ea3af39542aa51d58e861d147ff51d3809204ea8e8cdfd0aed473e024859702714736099818103a1472e30c8576a3930fec3e2484583b20b5c1528844a38f2f4c31951c583de07ac13751c386260c4449a51c19a8243640c784f500cd46fe2e185c102b6131c03348458466211410351bd910221bc3218c78a3772f1c19551b98b1e15ba8dbc79f0f3a2a22736c5cd08ae39b484d51b5880244e25b1c72d16c6319a8d9c7030d6a2e7c34b87fd03da1bb28d8c3031de5391e34b8e470d310a5614a8010a35f187c3e251ad8f5646ae1e791a9879a019a8d3c4af0fe9446e159911a85530abc15451a586de088412250d788ae127a02ac05521ad002602a8008974301545d0502f80aa40ba5d6c05517593bbe02a8eee80230154008400f80aa003a009c055002537f602a8dfc9aaf01546ab4b1980aa2c625a3c055168d011e02a8046967f015459f406780aa019a580c05516012c5e02a8b16a3470154047800f0026004401f869aa34301542ef85db00cd467e29285f51855467606a919b831a15420a1c7f70286200a8ccc2c50439465e1bb90009e8301540098f409a7f015430a86171a7d465602a91950c361864007519580aa186c30c80111bfa25028c9c0551aae1c528c8c7890019463e3b1918d87da0d426adc7670ec61d9439186a71ab5462e3c48cc916660d421e3c055078d0f6e0c983daa3130b241638340a30f015458086e69e8b01540098f44a30b143c8c1c5c916d617048c0c187203945fe053810aa2fb1a6434a917b85e6090a7e7cfcf0ac5))) (q (q (ReplayFast.packedGroup 6 0x4e3e3bd8a6aa71b0fb45385261a4c22b6a9c5c573014e37b214ac2950dcd4e2614886eaa70b055c0ae938500cd4e1e2e0937b0b8d4e167648078a7072ac46158acea7032ab49898bd4a6ff0fcc539537da47e3edc9bdc1b9252d4de618c83171bd94dd654983f3150140e609e8313207204e29b6ca93159e2b54540872d15f5091e123829f05ed4cfe1f38a8aa66f2ea423384f30b814c9e1f38a92a6270f9c5475301840229b2207c00f02c50e8634f83a109e6103c99b932708824cfc98f93010cd21ad435d831526da4c4c9ba840c9e673ccc9bbc7230e3a2b2a9bac2e70f854c4e94c83df1632019c93d815b0b922b742f99312a603103c993933f263e11041d093010bba1f249b6d36d26d54c9e1d084f3081e4c9c3348f010bba4dce18e831b128d4d4e1fe83090f854d2e187934aa66f103c1d084f326a6110421f933f263e4cdc3348ad916320f349b980130a361f2c9b687bf0a2d4dce17682e705954dc62e481870be14cfe22086eb254a2bc41d785c9037e4cfa3f9caa12586371c56287f315a54dbe32d8bbd12761d6a9b6c3fd0c2a004a9b5c3ad0b914da614986eaa63f06fc98f5367863a0c6c6f6534b8636086a995cab114da2a0463e8a3e9b7b185439f8dbc9f6718442b74dc5a54a0a4c37386eb099a1d3a3e1c3ab073e0b2a207c3a109e60f7c99586691f664a943e1936526a24d4c35a86bb1e0201242a685dd234237142079299037606c420492b5026a36449a581a4a62f29bc533934914c136465388a47152a29745468a87145e08a42ff85811b213716952933d1b8a4c5a9b2c01907462d940df8012a6c72c6456c53598b721b9428a874ea6a3151c6055345a66a302a7aad2a915b91f0e7d9932b254a19a41d084f30f860e8c9a286b50d763c042ee935126b210145368f5526594d6e5db91b0a6b34ad4202535188064c8c79247c38b721f0c372534f86820c4c06d534587423ecc1d19350a6834d0455052b586220c4c03c43a3802e133c1d14fb3a6560e8495a9345087e11849a793591f6606fc9ad4fb38d761ad496085f30b960f7c7d984070b260c349af92f70f6e25b46778caf26c337a451852f7952a2a9497b8a6ea6bf1dbc9ae8781153a28e47be8a66a6bb2a945378f7d14814d669a792b5037e4d649adc6250106102a9acd32b268a4ad40df83a10cd2183c00982ed05ce2b6458c87a905954d5e5508adb1f561eda9aac1bf0c1e107c00982f50d394d1695a83a126564d142a385dd269e4d4c35a926b0c1e123c7d9535387424d4699a9344a69f1f0495a532986220c4c6f652b587424ca495a534d950a2a940b68a5ea6972ac45678add269311e46ad5321953e4c84552533195422b4c5578acd0a3a321c3208feca643286c54e52b5a6560e849a285470bba4c8499a86b5256a4cc4247856f24d54ad635a83df061a49ac2b7846f256a2b3c6ad8adca56b1aec95a86b525e94cc60409330a6430e849a285df263e4c8469985c925e6325a9a3cad51562288c567532188024c829a2cc0b07414aae550934125554d0e1888946a6831df45355321a6464c8299fc51500254cf618b933c9b8b0a446e28010a67b0c6403c533b952629b499cc3b726594cce2799332a6570e8499593010bba1f22999cba92666119a99bc3a126024cd62ee8ad8a667005c1d153318106103a995c7c126554cbe1da932d95262a045678e2d14ad4cae1d093272653005c22083a2a64f0e84992c4f308cd4c8e18b831900f94c8698f8c97001e0e8e1d185c8a63f02040db8c970b914c7618b93178632251a980c3a124bb13cc2364fb38ae60d7c2034ee780120c7a6e3c91517162a846438aae9a5f29447738ac093d72ef495943a3830e06dc0b143a1a4ba34bc4f583a3254a0e846e3846122163ecc98b89469f670eb42e143a19ec20f341e783a100ce13a43754dc79f6606fc4f58d2f254a4c146e34fb393d634bc92e912b1652251a1d1c9eb26021eac1e683cf07463ecc033530193d64c749808d2f22162ea46e3cdc70a2a3c9298ed10b13d634bc92e912b1652170c03d807d07461eac7924dc78dd20ebc2e349eb9a5e49744f592a5263a1184885931f254a170c6e38163030a1eac4a3531d9a5e4a9492e9321037e2d94009931ca64334bc92e912b2639371e6e3800ea63b4c1498e8464a63f1f0420549eba60234bc88592d7263e003c28a89eaa63f4974697910b1752171c0b1806122d527ae4f586e4a60334bc17a89eb26014c76032916aa6030bd43724d2f9a5e4c043d583a3247d4c6e6538a1aa6332ca497785c0a62f003c286910ca62b44344a053138f6e4c464b48ca5261f2b545408acf1ce6295a986caa30efa29b2985c5770ade164c44a50ef951a43bc52353098a36145a983c74d0fc13c7678e8a6ea60b13a42208464a5e31c8c546529b9ffe2fbc2bb50b394ea42cc5254d2fa5364bc4203840b0106325c98087ab0b8e0614697530387322a42980d2f10f914bfe56b8ab315a211e428e86410e362ba297eca6d12fe28fa5f5cbeb12f54bc63e092f0a537020464b929aa5f70edc1cc52f9a5ea2a4c5518a6d25ef1df40d252f595ba1e0456752f381061012978d25d0b86170405892ef992e110403e52ed830a34ca975d1f70ae54ba635c926aa113422452e52e795ba1e0c5584bbf977e3aca972c5c5252e1542971cac70ef6) (ReplayFast.packedGroup 6 0x11b43c69392a8b71844223869f08c2516a96cc3c725a6110484092c725b2516434f86b50d764ff6a2e830d27f9517635a86bb25f1508e307861300254b6623092d8a6f74b8c5498add15621e0c0d252e98a2a1d3296cc78d26f50f1e96984410b8e056c7ba85f321024b1c1d084470d3e40cc1e386150c22004c97492d90d72508a96cd45d087e4fcc35f80490e8a1a743c6878f048243ec18792d928bf2a8c52b8ac71d8228faa2ec4470d3e516e35a9422a5d310fc230845d00ce0e9ca2b83050f7a507a1e3d2d30882171c0ad85f321024b1c1d092e9078e516493d869f0d6a1aec18a8add26234a649889442a5d311047ba92e8a89f4ac4a275459a5622b74a27cad51546513c56352e98be6004c28a860f25d20c5421f8019259e2b7493d869f262251569318fdca57751546ed8a68878f10fc223869f08c2117403394570d720c142f6941f078e4aeaa2bc28d0d7e0e9c9a582cb05d20b9434e54559bb63ab4529545394a62ab45348a9f147614742be9096a89b4b8c54992f503494b1e9698441002e513456c85c71eea4b1a9f3d3e70f655146378944f8c761c7476e544da5a611042e38ad9074e1eaaa25ca5f040229228d4c7ab08ba46a2a24ca69153e2f7451d5447a7361b0aa22c2e50595510e487943ca883308453c543f8a3a30aaa0fc28d283e0b2aa1ecc2114f942067ba9081275e004a97fd26525fd50ee68c87b2a8732b2c56b8aad26ee43f45fc52bba5c649ec9338add26ee4aec97a87b2a5a73d2ca1c8b39287250b47a5831b26e60f3c1e680670f8e1e3427492d2a8731eac9b954378e9e1ad45d45373a6e63d2aa1ac3b10dd544ee18e83a500f644ea1d4c5c707521baaa19c5c10b8613a40ad8066a8630fb453e542d9e960c6ca16542f879a1eaaa16cf4b063a25026c5c90f0e3a362aa15c5110a2a1a72a14c23d0021509e18d941aa4df49bc5684c4f8452313a937d41724dd50965688a5915662a0c7458a40936f29644db8a82a8474fcca10cd0f17fe4d1aa0fc26305ed4c069808a56a83b1c64809541b80f601f403c93069f7f3efc40154198e3a2b72a0bc3ed14f550569de8a74a55f29e41f692aea82707cc32f50eb9556292c55690eb14e94ffe1e4807d27eb1b949d7874e9e9742d47a593ff27e950460d293df1516291c52e871d202518860418620a81f4e1c2a8540d95ba50165678ac714ae2a049f7c72319d94b7e65c8966a16b4fe47a586b50d760124a0293ef0bba1eac231878d0f1e0ed400485512806063c055908100ce41144b980d925be04ec18b8ec90b86038494c90b528121c642f9940b148e2a34538822922e20fb465490c4a8170f9c02e896912de22043f4908b24e3217c5224c67917a3294938865318ce22f49dd822908f2292aa04ca9515a229647168a82a5ff4bfc5524cab95262b3c52b8a6d15024dd4114872315f60dac6555349a5322b745498acf15624dd49a481a4a6734ce4549435799520d5aa03ca431962296aa02d3f90f91500e9c3923f192e020494b54019486353452d4cd3a75e420466953fda61e2b729fccf4b28024fe435a8ba908ce4ff423454018f8e3d2a9fccf4b27ea4fe49ffcba908ce4ff627993870f1a15429fdcac114a225c453353f99e961aec9a18a9314da4c7499c53f787c229ea9a1c31326854fd69f78468a7e716042c38a96a7e3237c4898d0ea7df302c98286691e02018c9a2c5c71eea34ca7a5d3451e9543e694a8aaf21f2427a9f6c72300b935361148d4ca7d73ecc6ba8513091d343e5678d0f1561003600688d8a6db396402e4f4b9e961f2a987d30f194e4db29f3c7b727ce4c4a9f4c08f1ffe0d929f3c72d27b14f962b893e38a22123a6f1cde3121e2a3a9f0c107062e00ea9efca8f02da29a29eec0ad00754f6e5af89429df33be454a53d987ce2a329ebc9131d654f560da85769df73bec55253d3a7561eca9e5cc0527054f1602e8a92830306046995081899a420283fc4cd20fd4e162ff8a86a5bf4e1494b4f4b95b21eac7a592df25da4e72938cacb24e2127a9cec5c30b8e185464b4f4b95b21eac1da83a1088e1a7c57f93c50be6185c30887bd25ba0a54373939d04ee234c03d83191e961dcc94a8a91159a2abc53f847907c2127c9e583969e974a545668aaf08f23d2a9e2caff15b21eac1da83a1088e1a7c2e1923b0b8204fc0c284e9203a019c9d182bb081e461c38c933d091e2dac94a928315222b345578a7f08f20f8424f88bb1172222c5aa93c526054f46023839104d54f3e5558c8d14714f364db8a28a797222445c42ad8ebe0ab43ac53c9946239d452453c7a24a2942144c39b07320b6414453c58ee22fe29e1d295159a2abc23c8c4f989e1a2296fc61701024b7a9e0cc2513054eee9dd8a74a77f0e3c09950b3950e29d41f090b2a77b30ac53d53bb9a1e29ea8f4ca9d22ea2a5a102d1e904094ee61f08a72a76f0c0c52753b58fc237dc4da53b3846203cc74153b1814e00ea9d7c6e505de1baa9d6ca8b15f629e29d5c72327532a344fb8a7a9bff1d046ff53a7852a01ea9c2c07f0e9e4e129d2c07f0e9d4e8e3a0828f0dcd4e860ae8078a73b4e7491d539f9d92019a9cecdbf0c2e1ef44c486e705d61f829cdc74504721a729ccc7c5272a17029cbd2cb14d54dee96b923f26f615429cac50f192d4e4e96b923f0aa2185c94b5391958a)) (q (ReplayFast.packedGroup 6 0x24742e48f01203a15342a38467002e058c0d6813500fe020400c8fe7237217742e590a515e21c647cd937b1ac93e6e93b8f9aa14b1ae435a874d25ce4b3c186912e9e0315d45ff83c709e64a1435a8ba9123a172423380190bba46847f386b9088e1a7ca1a831528ae0c3c9a583a707624ac496792e305961c6417c8ad5158e18ec9b74bff878e13cc56c85dd08da1f2c48e83a10aea2b641e387a90bba2c6491d87c5272a1d0c89c86690d6e302c1848019214a2de6009815f0b91271e443890291c349d4a2045758aea0f1c279846d16f23c043e383c71e0215d45ff90b5123a10fc5bc85e30882172480e857709e61aec00b816300fe0c2400c8081163219a42e583a1088e4fd415082cb076a0024931929325ee4ddc7738e1f138e0d9c1c188e10efa17fc54b48e1834a4d3454388e1145d3c061e384f3123a15d45ff90b508824dc25bccbff216a10fc220842b0aea24741e385cb0742111c34f8f0123064a0c57087c50e322de418689a7143a2b345508aaf14fe4f0c23c851d18c63f3c7a5c5fd16692de65708acd15422abc53584790a3a1df45bc4f01878e15d42e58f0124c24aaa780c3c717fe42d42208ad90bc624742e4901d1d49345e1f38ef899e301249df4c4f94962aac5568a7504524a2a5ffc575123a0f1c2798bff189e4c143e39370989f2b641e38b19079a0a8c5ff86690aea247427985cb0742111c34f930508ca1b049b4842b087e17240af8cf1062a0ec43e282cb0e320be4182801309f60c3c5709283189e0d1c9418acd14fe28745578b35278533c698285c902be4da415183cd088e2dac7d9831501c215e43e2830f07621c6416582f9060a4a6c27d8c67189f4d046274c67959a1e2453f4c4f959a313c3b98aa10a76345c46f4c4f934e279450e8aa115a629ac53f864125961d7c49e893b11ba21d44408ca5259241c475f90071afe0fac78c4bff8cd215d448e83c709e6172c223869f0f961aec7808049260a10fc18a85c92532061c0af806726d207443c6878f261643ec9f9926f17fe319c62787710f2e50e2633cefb2849313e94c8c670bfe25a4a214bffa4de2acc5198c67039e33c24f5ca49045229ca2bac91d078e13cc1d084470d3e177496985750f8a1c644f58fe723722ac45678ac70f0e16049b98bff1a1d27ae48e857507424b4c3e28719078e151c223869f0d7611849f58f4b06360c5418e90e524b2006c47988ed0b0211e46274575a5a624741e384f30aea3f9c8dc85dd0bbe27ac7a58017088217240b1808127ea49aa4f5d2d3123a0f1c27985751fce46e42ee83a1088e1a7c18792e32276499c93d8add13d6259c93b9454a27746849af8293161915d61e385dd2342151c48e83a108c23d2c89d931102c249ac18d8574a6e718e45fc535fa34244ee9b482930b7a133418d913b076515d601f803b0ae94c462e4831b063a4bba942c6b508d942ee94c9372923b42ec48e86130c1e184483f83c70b7616e42f984f30b960e8434f846d08ca1ad435d801327ea01249888b190bc62cdc81992c1250a0c34666935f25ee3f744b68cef288a4d843be8de914554a1694c928526e72b4452c8ad715062a549668b331a994a169609299288625b46778caf14922a74539822925094c4635d86b50d3e4ff493d8add0d3e0c5498850bb878e177448e86110f91333e18e807a923b41fc66787c712392b7e5248a9f1536404c52f49c78d3e1aec9f98adf138e1d9c3b48e6123d21df485d8a66938f4fcc34f86bb15be271c9b98787198e24846778d24a6e72a746578bf3190d2b7e54b8a4b195e0c0c68b8904938f2b2c6318a9e923b0f1c279891d08da0f1c279907f199e247430b86150b72111c34f86690d6a3c049f98013275e508248ecccf0c2a4b7430b907f078e17cc27985470bbe15349b9891d0d72119c024801700261d147b9903315be04d45638a5715624f1451f491d999e4dcc1e391a10a9a177c2a3907f0c2e18542dc85f3088e1a7ca2e93f9002e004c35f8dff28be0e1c1868adf2066271c48e545fa4ce4b8c4f5891b268d51769b4831d062a2b7c2f986bf206624741c58136a6e711849b94ccf878e13cc3e485dd199e11b2a2dd2f7282250b66a18a5f0ef22992667c3c70f922c6466780190c42177483f85f309e6172c34f86690d6a1aec931935925fe4ddca1692c105421ecc4b4896d180a33bc18482cb00124a4ca2287690efa47a2a22ccaf269950b61e387c90bba41fc35a85f30d3e333c310935925fe4fcc35d804924c6005c2f18447061e0c5406f8adf0f1a1e3c09c926f18ce25a4a2a890f0ee250e29bdc30d26f53e6e7cd8ab31592296452093c58b02455a7cdd3c512da33bc7cd4ccf9e960c6c18e8ccea0ff41fc30887caa6c72f44462535785de0bac34e52c3995e2f447ee507f878e4b4c570907f0b96111c34f87f3078e2b6458c92d3285a10fc2f985cb0cd21f2c30a861700264aac3a2869d0f520baca2252ab95c22a845578c6315992cde1e68b36a0ff50b41e385b90be613cc2e58b0d20fe4ebca1180130c2e4b4c9b193f5255611b295fd2c315414aae95f86b725560c3456d92bf152229fc3cd83f326ad4d8e1499362a5a74cd41e3d2d3002e110496383c70b814e4ea2f8a6ca5b3165487b52c78f56171c7ba83a7214d0f1e969844121024b1c00b83c725b2516c9ce8ddf00c6) (q (ReplayFast.packedGroup 6 0x46042e44fb3aa462b4c35e93710f961a7c360824b295653a4a7e8aa1198e46143a58efd05de0ba47d98b190f521e9410882ca998f161c566871b0c8228744f289a725062abc66384790a3a24846528ae916be33bc49e86010bfa129c3af8f7f055a3a648a254ab8f96548c35e86c104962b34569871b15221e7c50e89a70d3e5464a559283155e4a54663847912362484652888b16be33bc49e84a70eb23dfc1568e990dde18dc2e585c30f5604fc1da93029da72abc28e9283159a1c6c3cf8641143a27944d383750efa549c7e0951110da0f94240893d10e21ffc64589ff1da654a63798c3eaa4f1df442f87e90eed54965668a7f29722ccc96655238d7a4dc456c86c10e0219cca708209163245ac2638864a8fb1bc43cf863928fa52dc7e083e307ca243446c84811d062bcc37c95219d46281a9d0d12b2742170aa8fc88d25f554761f0897ea8fb1e7c3bb886b112624ac97d8de1027e51f2a8dc0c5160d54661ef87c4aa2f1d6ca8ac92512712e6607980bd1731544e44683989b8f371ca4d5511a5063b0c557550f8e1a082c339550d96321e9410a86729f671f2c2e088db0b86423c7d9901d0b3a049c092818504d6542e33387aaaa13143c2694baf8aaa49bc5d08baf0f55541e5658a7d1a9a294a123c019048e2ffaa82cba10f5619cc16283d4aa0734cc991806309a524465568911147554060e78a3aa9571f2c6ba94ab2a02170c2e09297211e540c80e80ad25e62254031818509a61eac46d80190cce3ecc18f812706815406a8086c0aa070d7c6ba55018f4a2c649b894ff842219caa7ec5dd298553ee5da87aaa5e7020497954f988021f12a55d4ab1ae953de04080170992058c2e448659ec2170c162818500cd0b3e1f089108333108421182cf03322192a7ac46f12bd53ce5398a5b186e28b2a78d46b29df131c37254ed94ca18e453354eb8a26143c222807ca9d3020403f874a9b831cfc6e051858a264612a73d12b123a4fe2a72d3f90e0a3ad4a71c2b916194fe6267912b27f2479aa70c2111d693d2632186450fa63a0c7a4855ca9bf020c26694df0dda07c414d4de18c823782a6fc4cd12b9537626689aca9b711fc59a54d9836206ec09d5251898e4942a6bd2d7298553565518ab10a3a21b2a69c4f70b8152e65668c672971534623c8d4d16664572a67c31d00f1533610a91a11015532e27585c8a99327ac1a78a72a98f290c1148a66a98b170c2aa81b7252d530e2e192970aa9530695294bf8dce07a43395487899a521aa5ed33325ad52ee2948601166152e66a68a7ea6df0f7c9b754b78f3e21b2a5ad477142952ce008801311e152c600b84d2a94f2a0455894a7147d52be5608a9b287e2aa2a56ca8d150e4a046154c4d953a4dcc54b440f881e004c62654ab8c2252a60dd81b7211e1722a53c1cf2131529618d807aa103133c840526f80c249baa51c385027a09a41a054a181fa00eaa4fc6fb187e282c1978e970cae15027e3c7271f8e2bca583c0bd160d52769c38554914b229450d549b8c722d44583865aa933147472454958aa252542a754979ede1542a4acf6f247d44b637887971fba2d8c6c58969043e0be4443912d04d5524e17581ed049139263cd948f1c915246653894ca91f1e6c468548d899e01eaa45c709010a0c148c386eb0a1e1d3aa44c92719e94d3e107934ea90f2574a375485a31246829f6d3ed1525520e9f68a2ea9032c2c330547f8cc22dc402c547d89561712a3dc63910dd3bd628e8a72970f040c5c34ea1977a2f1475088d0989316742b74b0b83f62c2c62488d09afb1e5c6be41db963216e49b4409d8f3618e43da896912ce221c46e8ca51116198429e853b2222027429081db03b21f6419280c510663bd2a3ccde514b951de0448a0908f2129aa3ac237011d2c2e22b8bbd16ee2c2a795c53d0a7603143e847f980fa134a0edc52312ae07640ed91110f621cd41ce83970ff205c4795515383e6454a8f3c01923cd51ce267895ca8e3131c1e4546fa34246faa36c08b011a109a7a2c00f1e8951ae00487aaa8d3038408c5467844e1cd48885465806e00d43435463963246fa65dc4c709f115d634f8447197615d2a30cea328bf073431b545d819e1552a2bd457042a2c647b05457858a1c041068009098e45aaa22c30d14d5510658c87aaa86b017452e5425a5f6422c0d0809f16614ff6495896aa7f317240c3902ea7d703441a053db8c861a02297c0070a5d3d5e3f88f56a78b4d048d0862aa7870c4c479526f81ae49ba9dfc1590b85067e0d3819ea6f720bc7a6419f833e04729b8c6650ae94dbe09f9302a6bf1edc3d98723282d4d068d085c29e033c0457e52e788f22ac2969c3ad09921722964c9590dcd39ce1148e7316660912955c4cf088a1b9428993f4a5370bcc3a7526fa342155289dc5c30b82056c2618066a25f332456a43c792b20f1c10b50e5862a4392847c8db0aed40960098fff211d3e6e2be8e529017153c2aa80d50b35088e0fa822310153c06264807c97ff1324009491d80ca40921e3c2c507650e861e384f30aea2ffc35a8467002e3f9c48e9285237217742a685df0a8e1ae40248ba90742111c34f85c91e0240740b181ad026a3e6c91d87c525621c6452b8ac7156228fc2c08d69216b4f6c75950a5920e31b27cdc57517fe1ae402483c709e64a142ef86b51752) (ReplayFast.packedGroup 6 0x4fcc0d2956514c21df454b55658ed21e6c8b154aba7e6498c35d93710d3e0c34ab192c121764e14a0b8a5106063cca9c2d3772582498ca1c8641295625a4a21805d2709558e38092aaa1e73ecca9a90f2a3fb2a748fe8a66a69f2a1452f93b9146201741db8b4aa49329bc52c8ec1148143ce9249299269e112c34f86bf04964fcc9998a8d133e277450a8a9d15a22b0453d8a6715561e6c1f987790a3a104c4c0896912d625bc46e8875110221bc68a87e9076e0da470b817320d6417432790f2a6674fcc95e8a8b15922a6c5548a790f360fcc99952bda7e64a6495e8093152a2acc77d8aa515063d4c23c90d717e2230c31487e9188149267d99535249155865458a6515922a6c51b955f87ce25faaaeca9d2ab7299c51c9559a7b225faa6fca6f154a290422b94818186073c5fa4f37950a297c79b8f9d00b949269f9924915822a2c5648a9b15521e6c28e933f183d49267d986bf27e6498c1c0934f0d3e537c9248a8d153a2b445338aab24e6147422b93d91bca25fc4b4896d1472009e46e88bd180a33bc2a0802709514926a6f93f324c61a7c31c809315663bec552847908ae2fc492485cb25823bc68958ef0812718e4a6f93f30e463134aad95590dfa1bec22b8093150e264c50489d10f3601744b48967110e5202aadd2f914c1556662695578c723b72626ca9721fa3132aaac1a5151954de7f6853a9a872a2c5328ac91a8605b2a99ca6f14b23bec82654df8ef61de452f534f88963ecc34f830d0d7e0e1c9a793f3297a2a3454e8ad1158229ec555879b0ef249cc1f984570a3a2f544b4896d11ba22f46028cef0a8212a49e780279e2a18d40598041004d52f61258e5fa5320c849f992bd15162b2493a8a9b15521e6c72f52bda7e64a6431c92bd15663bec5528a831df2115c23c877921ae2fc47e788bb1172230c2e58bbd16aa1fa432d8c690d020d1488c52bd8e4652f495e8a86a97b1c8c31c879b00ba25a44438ca528ca3134341877916ce1de4443845716a6196c15881d912ae21ba9a7cfb3070e112caa794d10bc2178c58c859300124d3a9a4cedd15494cce28e8c1ea5f317fc7a94cbb997651aa95ed0fd26e53ef67de9188a4872b2493a8a790f3608a4821c36f1959112e2258ace9f7b02ac06d4eb5817a410a225cfb308964dc47de95370d76490c34f8a9314ae2ac453684790b020edc18192110b2a153c2a991a101963ad49a38ad5194a1c6c49e875e9d6b539475a820b128d3ef69218fb308961aec7de933a92ab25548624fbda4864c34a9b869f15462ac428e84790f0e3ef4935d2bd1f822b527dec69f1f66112c7de953727e61aec52b8ab108f2490c5368a93076e49ac908c303147e4844016895aa4d73ecc3c686bb070649ac3a087bf0e7e387c07f93e8a4d73ecc1c186bb00921f14a6f840108063ffc007928c9f7b3ecc7de952d1f66112c35d924325f13ef67d9844b0d764dc4921926b2692539498e4f239e462fe2225cfb32a6654b492192e30d3e2a4c5638ab114da1e1c2c08fbd15020edc2259373123624846528bc516be24f402c8d0f0cae1d62225d24314da3ef4540869f1f664b8ca99955515260da41db83e1156216045638a2113d226ac38c87250f8a1e34a5e93330aa602cc196887710e2244c582844b1a1d3ef6a998ab10b022a4c9218a6d0f0e11e45638639144226ac35f824b25c61a7c1db955726e640a448d8921194a2ef45e28b5f19de24f42ba8d0f08aa1d6415686571d320cc47de8636aaaf54ccaaa87190e361f1456a8401080652f479285db0746133428d84910a2d112e2258c78a84b0f84a125555958e2b74558955388f243f44a6555191ba14f2aa7c5c30b82236c985554b85e20922aa0c72315b954f63918ac8a74b17244ae80b102c602049d25343947e29b4993897ea4df13dc38b52439f6654f492193712a823ecc3c7953d2342490c9b88fb3042a3ad495e85db2a5a0c4493786bb061a1a7c9a180cf2a9653dc33984930dde39142558ad524b219046f0871b125252ae65294ab189d55264b389271bc14d0e10a91890ce5490ea9e8fb30d7e0e1caa495412a7a1afc7d983872a924d0c95892bd062649bca9b85db0622552ca7b8493088a12ac56a934724863782aa6c3712315552e03c807d00f6103aaa4cba9266e0e842e0845d0e2e15348c453439f6654b493793432a8f257ca7b8492aa8b4eb45645543a6ee1c6c56b55418f1a153aa9ecfb32a6654f4549553f830e34caa9ec6bb14ae4dc434f8303061a2a043c482291a9a0dbc4418d1510b2095c0f98e910ce554ee6af8a72a05340a43405439a4c650e4556877522c552fe28c8576a55719cc9558215041a45ac26694bf062601eaa5fc74f297d54e66528c05152e17fc75d5533aa6654de7d995358f1a5342a99d2a10d3e2b1c55189fb956215ec28e87870c7228844f489ab08ae11e47a98d0f17e217f430088bb11722ef45aa8b530cb64dcc15889faa967003ca5955318b265342a97cbb71a9940e606a83890b2a40e2a96c58f29a154ae0f3803c983f1e0423c8c1ea9a353442b85523802e042a9bfd37f150953462b788db228952f6a5e94c48e5b2a7c3968aa4a95732945fc44519526295ca688a80817718e428e886b0eee404448f845908a21a043418d7f090208c459a80bb15e546061b58a6a9f673ecc56c51458b82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x562c68b93270a3a2344436896711b24a9c29f8a41018629ba638ca85150e4a0454a8a2f14e217fc638532d8f8e021a993d57314c1392e7c38bb718f9361e5618ca314a534ce41681529377361c54b40879376021c3c894d093771f244dd80871c96112c3ca85931a660c34a4c94e70a3248e45b549bb810e112c3ca8593154626ec56e9343152526ee551930d010e392c22587950b26011c2bc8a93159e29b451f83b712fe030c0e786a718520f7c1f0887710f21f145408d1510521c648c289bb0ebe2f7c98f82f914ae3bf413949bb9c96021ca738319062e26ec991807b28094c762478b6aa5531c8c3539538a2a713cc33650239bf228ea71cca8f1bf317fc6fc4451a60a3e4a07bc36906e228aa043c087159e2ac43c380f70ece38e418684509c732b3c3538aa3156215ec725844b04264fe456a934728421c6c6528447127a3e6433a40f78896392c0438acf01ee172c71c8f07861a2a0271cc6a7156211e4551851d0f0e2a4c935912b27f22d2452b81f306de0c0c6a68e218452220c694c85904ad311e1f081cf01da0dc41678885110220a444f811d2362109c0208a5705f2311a07bc087061a2b3c725808708962ac43c386a708f22a8c28e857b15262a0493580f707124fe452b932d06de0c0c6a68229076a21fc4418b7710b231d48a9825698c707cc1a040f795462ac428e8a3f0b323a2c5b98a56810f2a8c558851d159e1e1c4f489ab1526167c9868a6d01ee2b7493b92a9264e37944b489671cde3014437888b0bb2021c321864525f6027c78340f7952629b49868aa3156214745678787144227a44d58e4b29aa0d0c23c86a724d603dc2e5931c81ef1a9cacd857b0896318c2fe86011a521dc407b8903127a18dc0e68e21088e114c33686ef0eb21d8439390229c4315ec9f840f78d4e11e428e878711ba30146528a070ac62fe407b87271c4134a62bd8c630c0217f4353959b076e38e4446889f120624f431b8d2907be105c3e287190ebd34a60e683b70af6167c97d839704ee383c20e911d0ebe1bbc6944e0f9dee108405e8e0e9c7315ec46e8e391cca3542acdc3b70af6073c061837712fe30a477b83e507c621e45e28cef113a35542148af306023a8aa6ace4b08964c345518a6d159e2a4c5588a2113d226ac5408c7915621e1c551851d261a2a4c53684790d4e49ac2e5912b15020f841b483b70af628844f489ab29aa1dc45a481f300b2265443b887106020bf448f8b0518323a8c5ae905d15e531e635383e106d20edc2bd8ef718c603142fe860118f2227c210830105fa2bcc3ea845327e34fc46a84c7991ba22046a8844918f153565588787154614749868a9314da11e4353926b15020f841db857b144227a44d5859f2b36172c8958b4903e6016443b887111822c14a6a867d2189566e1f08787076e0da45cc851d0af63bdc63180c50bfa18048de888d113e4bec2108e0f82a60bf470755998cda19bc9828211041245aa71cc4790a3a1e1c43a8c0510de0cc4a1f85630c86191405e81a71c7156566369594ab2f1c9c579559586023a62ac9c88110de1904a835591841a2d229fcc21320322d2438293f8ab1f4c14ac6d3af03d21baaac5ca97154a297c51883e72a5f3e2472c8bd4a9eb4bcc3e24d338622112c98f952f062634cc0318061030e1c54a7a85c0aa5f170c2e4891d09d61c5418994f5a5de19b298fd4e90f8a06dc98f85c30b92247427587150cd952a61f08a2ca933539c95a544d976e0b3e1b882cea12f0de484b51258cae0cc2725d2a115262b3c5518e4b224a29b41be838707122a0452b8a3f0f120f84a9791b0a24b2a4c1db9125147e0e2c1c1932ca24b0edc1b381cf12fe030c1f0832d15022f141c0889d224a295a725cac715464a84a548e4b08961e542bc92a115462b1ca4c8a3f289a073c56786a10c72560c2e5891d08ae0f6c31b8bf5120602cc443834103e62d4aa54cacf13f71a844fd5499959e1a842c989faa89b2a4c53683b7158e2b3c350863915464a84225897f0186073c1bb83df07c20cb43e28a8110ee21e45e28719123e20a444e8bdd023e10a4070804105f20c0c1b28a57238a0c6410f823707b253ac4dd868529ea1d2aa02d4a92049392e7258a9315462b749939405289a562c536540586fa0e1ca02544f9d8625a2725cacf25ea4a847258a93135627a45108aa3158e2b74aa08a6d0c721a8495494992b1a28fc061944f15020db457d896912ce25ac43a886f1d4234545058c4504063abc3e8544f95462b74563944f1dba1bbcac7931da2564c72ac7c91d23ce4c72a4ccadd156249dca4c558d88962e22725d2a12b1a2a8c5638add156249dcaa0863925521474725558da8b2560c188891d24de479c1898946ab1725fc1c58a3eab131474ac3cde5291e259aac2c28512ad560e186954e81b702a40c180daab0329647278a44aaff030c76a557d9df255ee520897f14dd55e65438a852aef28bc2ff8c38aaeb18e422b95369f671aac527444b9f66112c87985dd0f1a15442e1854f03060e845809402aae72a1c54b897f146543ce7d9844b0f8e43caab8c47917e155be5548a611496404c556556d94ca1bc4534553594ca35a452150f388963ecc879953529571aec34f9263295655ac54e8a670efa5552ab5d2f727e61c8cab38a87148e11e42ff83032ad3375c49c875eaacf) (ReplayFast.packedGroup 6 0x19041b4877d076e3d6ca5b87770bfa180446c889b112605cc62083990c52383a06dc80d010e4cb42f692c10896036c2ac85c30b82553c2558343211e038480e810900c206143d5830d0dde0d6c18b835f06c2540c3ca829f17fe15e417b82f90a724ddc4728ec3151a1e048114ec39d861e04aad4ec3a6ee3b0c811955914cd408e81187b512d2259c41289271bc25122811d3131bc21a9ca8b4ec3947228ecaa4948291cb2a743c08f368a732a945688a4115ae29bc6f0923317b9036e99692c10896498c92d80db0a72360c4728a8d150e4a048b14d8386fa360a472c53911ca36161f3932691cb021c29c932d2582562c06d9263101a112c4728767034a0e046c1c5990f29239693192c107ce4a9c4b3896f0fd225a4944892711164b04472877d14d2170c2e0813f09560e644c68de091cb1474960886e8a73036c996830d2931036e99680db1b062a5206dd32d24c6239440692c11a2e14e4953896f0fd2361451993272b3a46c41da8a4b04260e1c06d4d85a65a4b049318d170a724a9c4b48c05110255e492d851d21d636147618a390ece408a875c5ff27793b0e28e8c0510de3614ab28a389b0b03b478a40db8682036c2e14539a4b6498c5598aa515a2290456b8efb1506073c32082cf06e221fc44288d1105233bc84c85390c6d239640691012b0644041868087265a498c8809267101a4b0422594e726ee360c02e88e512d20194440946b2af20b1c1618d8514f228dc1678aa89b0b01744b48ca51d862aac8758d6b070e36126c1d25b150e4a045178a71151e17fc6c189b291cb4cb4960926724c6539c9bb8d1700ba25a44b788810fd2559c1da95792b3a147476188e4ab3f4f3c53d48e594f228dc93a88e4ab3b29d451983710a6555e654b8a31059e29caab3c087101a1eac5da8df92689539e5648ab3154a2a545208efb15061de481082cea203203404394e70b861704058940500c240740b1857701024402a73d32d285a499c960949926ee539c71cca8d150e4a0471c54e7a4c65264a00958aa80b37e43d5818507a937e62768712901b021c996844b0b962c643d2880d280a0e241868b892a76559ca738a8d150a2a2c5439281151e1de46fc54e7aace4ddc9319267258201744b494e72af22b045558ec38ef23b0aabcc3892af256162bc8794aaf3559cabbc6a7297a4e12a73d26329cd559e932944ea80b203404387a51632112ca02953b842a19baa02c80d010e2c642e5932d24ce0c34a6d93772a762a14a028a8aaa77536c9bb9299258201744b488872a7655dc2c39566aaef2b0450f8acaaacf01744b68cef12ce249c4b4926706420a8cab39573839e18daab3c887145a25ec4dc8a3b146e33b4378877916861a8443795850cb954ee9bb8a9d153e2a6c35095398de254eaa6dd26715922b4456b95430de24d22920ca39145a28dc35094db2221443e92d8a9714622a7c2ff910f136541d61868a82901b021c3d28b19265a112c406924120ea3ca49f8926325264bdca9c8a8d0d4e55aaa9cd263034a559c3be8a9ca0eb49044068343010e1e9458c85cb265a112ca9c85590cde07cc108957326ee55dc5468a8514ba28bc5238589039e030c18186a920ea315aabbd5771e6e06943be8a2b286a290c1f3926caae72a945208a6f25ee0ddc3b78b7eaa734b04931925b29324ddcace957924b65264ace958b0efa4fc40d25499954a2a54537877d2685490640685cb265a4b042259267285a4904794838324c61e542bc944f26ee539ca9b851d29322a3454580938d42024aa9bcaab180e024c55454999c9254dc22b9274a89f54e455252418b964cb4920957328b653449315241a65a021cab09267101a0d0c58c82a30b96112c1c087950af2513c2ac94df26ee52649bb92412aef1e04aae5241a85a499c79b92412ada3b72920c3b707ce01744b4896712de21d43f48c29251227c44bd89b914761a84920544fa89e2a145438a952aee2972a27d263285a4b04ac5934326ee513aaceca61145650d42ff910ea89f50b4933940187ce0174a279326a6872acc4d789ed144a2904acd8a6e901b021c58c82a30f4a4cb42259299268620349f892f726ee4a3c9ef81a52aaa29745388a4720b21aa4739528fa51e2a143be8a5ca51f4a6468b805d12d225bc44087e9251e53243be9400a993297c82c94c8a7e30844337480da532516c1c58b89285a4a6496093f1257a262c5008a8d150a27245458a8714ba29c42ff880ca57b4ddc94c945b049650b493392c100ba25a443792bd29cd4fc6a16926725324b045648ab3154a2b4454a89af13da289456b8a6f1df22a0caa186a10de20da47ad860101754d0e9969299010e1e9458c844b268619bc10892f727e22a345388a47151e1a9c4f38e72a7e34a6497b93771a2e069402e876712d225bc4408ca50fd2541c94486a71626501c3be89eaa687172c99692c124ce50b49a194d1265a4b04933942d26864fc4ab055738af25584a2d929d29bd4af628e8aab15521a8495e553995922acc5688efb2ae1539e54e8aa50e5a2a6c3508c4ca487490c52754d595921a8485d52ada55a2a92924d24915914fc62bc94df26ee4fc4a4cca85280b2a3c9fcc6f11db94fc69bb932d25324b0468b805d12d2259c4b78825194a249c3f49289129a11bc98585770b9203842558cf528914d0e94c925b18e2)) (q (ReplayFast.packedGroup 6 0x227c4ce84bb12421a1c34082d1107f1c9457944bb915a20f42ae85fd09751f4623f8c05194a20fc5ae84ba84ab009c5508a6b0efa2abc28e8acd15c24a0c5698641296e23643e88f8f04a91f462cf8027013a29ac4ff837514aa2a843be8ad30f3e2b343209511125222341db8ae112ee1f441088b190f560f540c285c284ab1df428e8acd0c8252dc46c890d143a27944d38ae3158a09540018a070b9651f24ffc02715422abc28e8a6b25062b4c3cf877d159a1904a5b8871121a5444494888d076e167c04e8ae1065a27fc19580bd03e609543e889778dde2e846f085e3095617023e8c027154229ac3be9283089619d422393310b96170c9b7939884ab1df45668a1d13ca2b8c56286f12935036e1f787350f7502765709283134e27945668aa1155e29ac56d92610a3a1df41db879b07ce37944b4896712da3014437888b19de3c543218645260643047a68f2f1c51021e39882312515009e043932d01b6009c3e88311061a553c3d28d99013a0c4c46b409d810e4cb406d844b0fa22034013831129a20c34aa78b190f4a36642e5929912ee164c2bc8d1716ea553c2e594d10b2615e49e1872300ba25b4677809d2ae628da04ec72300ba25b4677896b1a2a25a465288bd110e0a8c2cf87790c721a845b3894d28ca3f5c22b8b53195e11dc254875f0c0a095404e4b75953a28c439181cf0c6e2f4402e4977810e036c3e8802706224cb44bb912b0b82170c49a80ad211d25de3d28d9923851f46225808701b6009c99694d1204615e42c995610fa225dc5468a85145e29743918639039e030c22b8edd17ea1bbc2e585c10b861eac962908e92ef1f4401394d10b2655744bb8343010e036c225932d004e53442c987d120465584a1685590f021c8c79b94d10af22c2e1f387230c723b7437e86a10f021e6c3da8b75161625ac4b689c113f228ac68a8cef039e1d7c31b8635229e0bf472fcea32245366689584cf23ce178c9d24b0b8e4618e476e86fb0dfa115c35087810f361ed45ba896912ce221c45e8b531ff23d945854977810e036c225932d004e53442c987d120465584a1685790ab24a64aa78d17034a172c58c824b054647f43cd87230c721a8402e896912d6221c46e8ca510de34545b38d6b28ca3f5c4bb845716a6196c0ec86fb1e56255a4bbd34f1e6d1f46996844b010e036c013902329a2164cab08579154a2a54a6f957b0b963bc477c453983d60c7a013d32d24c6021c06d844b0a724fcc81189771b322a3454e8aab27b249cc560879b0fa2147495386ad0ef2115c1c48969004e25b26ccc08701b64cb429c844b204625dc1868d990e464fcc931805d12d222f465286a7255252f472f92430c72115c65893ba8fa3021c06d932d0a72112c8118977061a1f426ccca85150e4be45454977a7e6498ca168977022654dc7248a8d133e277454e8a6727b249cc560879b0a3a3b6495384570d5a25a446e88bd180a326c2a084a91f463662724d537285a4fcc3918093153649d428e8cfd15161dc472450238e0219b4ac7866e92ef1664931942d2ac225dc3ca8381181255acaaa47d1a4b6498c3cd8d170fa24a9c54e8aab24e629ec4b4851d180a4f3a3e8c7230f36496c931805d12d225ac4b78881194a34543f495792046264c50489d114ea301c554959d1afe3abc3bc863907720eec3e8886ea0471c8c02e896d19de25a4602851d194a2204391879b0bfe3c5471a855d068e120492082cf14f21de4a3d4ee9876e0162638c79b280125de9318c710f36345cac592a7264e25a44b7851d10de1fa431c92888a734cb493180db010e112c5598aa515a226bc4f68a2524ca14e44068ac90ef218e4350944f0bb2175c23c8f5308ae435c2fe8601117622e45de8b5516a6196c634897726e5203638094570cdd14e6996808701b6498c22592f70a721c04acc4539a65a021c06d926325ee2b44353824b24ca513c99985cb1de1036e06d95310a720c344064ec395823a9e54e8e39a7f22b2a406d32d01b6044c29c838308961e542bc88e526ee498c40692c125263a9c71c8a8c9d4f036c29c838308961e549969293022615e4472937724c620349608e39150e49a45474e399dd236961f3805d1d4e4bea472d26315662b444f68a2515ae1c6c32086a708f2288c97f9029194a17f4300893d0ebe0c0c17e91548a734cb493180db101a021c960844b0a7223949bb8da5151a267c4ee8a15153a2aac9ec9273159629ec02e857b0a3a25a44b3896d180a222c6778f150aba430c86080f501e6170c09f8399073a0ee414182851ba31fdc69a847b0fad36966d2844b010e4cb406d853911ca20349f98dd104261a9c9c24dd18b824c143384da58896021c99680db0a7223949f9957691cb0e249318ab315a22b5c932871b0c8223946e8893d1c1e084c35384790ebe36948144e0f95a242ec3548a589ba3329451148e595a22b24a6a86a1297914e6996859f0a7223945428a5d0efa38e2472c59f265a021c29c937724c64b0495e8d1700ba192c4b4896710ea22044458dd127e623926e8ca9d14ce29ec3be83b71db2431402c88451ba123962cf932d0a724ddc931805d12ce222c68b880d258223945308ee925f5239699692630b3e14e49bb805d12d24aa4960851d22c514e693192c115662a945688a95135e27b45128ad724ca3bec77c8a8314de) (ReplayFast.packedGroup 6 0x4a0c50e89a704aa17cc190859f013a0edc30a86171a7e1d041668ad90e020a549d191e71282025c18c8a7f25960f847168f5b113621c483587cf00b13b4e0498ae115422abc28e877d15222b349418a1d134e09542f983210b3e02741db86150c2e34fc56c82cd27763b4c3cf8ad30e821c0414a93a323ce250404b831914fe0f847ad887100b207cc5ae907f0ce53d6e5828c1920ba43142ae822f1d053b4e0498aa1155e2a449dd8255159a167c190809d15b234fc2f98f5b1da62b4c380831706324e8c8f389409da717cc5508aaf159a2a447ad928315c214743be88a9115a3b1c0708a1d134e27949988a3d059a1f049018a550d523b4a901c37f24053d6e3be89e5143a269c53f92cb07c23d6a9ddc09315422abc12a8acd0be63d4c562526b95921c0456b4e298d4e2fe229bcc29146d024e12a85f30b3e024c3b8876d0eea14dc4ee8a9d133e2aac546857b24d60edc3e38ad127b23794863896912ce30144458f150aba0e641cb84391e5e3d340f18e28a4d714dc5674e498eea1dc467e8adc8a6f14dc3ba87710be649ac7248a87152a4df62bd8cfc9c9314dc31086410c721db43b383211b6206947248aa9155a2ac435d91638e022d740f486e69c9314dc19087670eda06943b887750c8218e43e493f31c921aec811916315ad39267248ac8a4d72a1454b8aa51e670f9c60f45378f8e4ef430a85f315262ac43ba876d0ece49ac29b409384aa024c5558a9d0a3a1df454685f318f22b44931958698f31f1c5674c71801e004c9dd40938126498c3c39424812709542f9832101262a1c5499281150a15ec4728a9518e252ac81192c119f931c67248a9491cb1f1c549409384aa4fb43be85f3064231e49be88e527e62824559899313a21a9c39195370f363794ac38093076e0f9ca55896912d625b4290902310ea329468a8cef28723ccc3418f7f055a430431a841d20e6211a472cc7102261df428e958724ca23947a98ac9268752ac8114c718efa0c849a1872318e131e612a93ed0be6185463c94258f8e2ac2a08c71b27f131e628e877d18f21f1c935c49327e64e0c23c86a711d60c5c93589131a1e0c64223895f128d31e63e38537876e14743be89ab144227a4540857b06d24e0c3538c7911ce23ac5e28913065a14dc6875403a0d63a62a00c37714594fb62f993c3a77a2a946f292a912d14ef63e38aa2a77700444a54e3d86d2016419681fb1c794e96350871b0de21d646eb8938a7331c6c54f5385978e25c29bec77d1562562456e5373876e30a44b88a28a2bf1df48af48478efa30fc3fb8b0f108e02f4196833106ea081a879c3e525f509560138acd04aa1904569863921e64cca9b7c77d018a176429f53558efa385c19187d51d4612ee062853e86471bf41018b5084ab009c5668aaf15220c8423c859f15c22a8428e877d13ca4a0c50e89a721e62b6412a86a70d8a4ccc22b9015257222ec5de8b7716a6150405e817b064612ea999cad920462b12962c779258902ee3bc80ba90031df44004f498eea3d228bbc36f22ed4cc63be959aa65b1eb4a084b998efa2e62953c7ad254d39b62bd8e6ca23f1bc488f4ecd8efa3b3295cc51d2571182e3c1860aa2af16348ab4bafaa1a2eba989c31d284d48ce2ee9232a5c3184c9704e9981163a625b1c79716c54bb63849368a4631a8c91851fd8f0247f2966c48926a9470635491c09ecf1df47b35227870a489a858c0552161494e3c3835101ea03cc92952c58dfa527a05dc78b0175200628188009eb71e2c7ad4f498eda3d228dec78b237945de3c49176a57b007caca52978f125092734c79d1cd13cae3be8f2a9e67358479951cda52e4732782c7851e093a863bd8ea09dcf46ac7734f238f0e3c8a5ccc78b173132ae9518caaa54f498c9534e6d8a3a39b267ec78319f9447e3cb911e9d9b0ddc76652b98b0e55c24aac36912a94a2e3bd947ea4d31e049f64c1f8b02307a87fc7ad28a9313e92c8c4e9f9b15f47e6409186f20242305c60b21fd26063c1898097db1e045f64d5f8f36357a583c57b160d36963cd8da49ce70dd473949578046255a920c50f286d04360da810ca4674df440b4e99803e3a62907c745241d2d8e3c08b62a32308a48c850c78bb2431a85ec77b217930563bd8c14a18715ec86147d18c8a1f4206dc78101b530a63be8c28a4631e1c9b94cb18f1232c28fec6a528cd385e3bc8e16a3eb1534a0151c18f124b3284bc58b212d467e00c923097f31e1c5fc5193a3ea04da22ac6ad08a945763c4915c97bb16245ee5183803245f284dc5cd213545be3089182a2471e148b851018b0645ba850c783214139361ca8e4c9afb1e046be50eb8afa50fa86bc6772a85088e322822287470e8c8954d4d8f123532858c2c923813e3e28f920a9e6f13dc8c94ef78b02467a727c7851c9d3bbe1208eee9a2f0e5468b4ef18a224ae276cc3a725d906060d681809ac31eb46b048fd861e23f26e3c4412161015616480549b331f5461f8af30fa22c3a5bac08b011a10a25aec7010cdd2c1e3be80c50bb23bda4ffc60112ef071c31847d18e4e08b6116868289770edc3be851d097621dc4388879178a2c9c48f8c1917162274a4d8b5d1c2e267437e8c3f0ffe1c9c168868289770edc3be851d065a0cac10181fb160e12ec37d85d71b8d12ee1db8c3f0faa11ac587847f0fa2))) (q (q (ReplayFast.packedGroup 6 0x22f43c3851d2706343c23c913d0bfa45043448b3525530c5454051418f0e11fc219868098d31aac52b49fb81262a744fd8969255231a48a052a98e4645069de8aa498d317fca1b49fb953a4ef49548aa481b7024c9f689fb13f227044c18a6714c2297c53294ed14de1a8428e857b1e3e17fc5748c691206430406d4c6988fe12044c189f9180a329478a8d6b166a313618a8a5a93f74fb40498c4d13f62b2456092752a7a31a44b49123062a29e2634caa90af63014a574c3da26a1fa421349fb989a4fb493189fb285a31a44c98a0913a22aac55986390d421c8c2c38edd0dde1bec37e910d110e30f4706510d920624f43af82fd1fde18143018af328c244d27f7c969127a240c7f786349c1b161c22b86a10c72221c46e8875117a2d4c80a84a903f611cc79585cb0bb23a8c3d58c3f0fde0ed458791970089006e2639471221a006a634cc4d27da27ec6348ad10af617fc863914114a20dd418186af1c1a240c49e92f921861d8439587292871383622b8201110e237485e8e0d1db60ed48ef54398dfa34d49aac1c70c694be649e86af20dd450656885ff218e15ec4ee899f24c650b412586ad1ece240c49e8969218618d40e38fef0e561ca469a902d86021bf43b04fef8f76105c3af4f6788ae147444388dd117a30147b3854109523e8c05e80450fda2e4c58781fb16a53d4ea2f87d498d331349f692f90c721474350857b205a26bc5128f531fde17f430088bb11722ef45bb8b5526aa31a48a092309fdf11e480a4ec78af62f747f78ec6989b4fb49318a9d15362a943508723189950de8919427862a29ca9f6c7c713f540b601b8033006a40b24fdd42d159e2a8c4fd8ac6a4870c7492153c386364ece03f8617299e4d0e2678b78a4871d0414b94a52143133c3764d738c2a41f4266873f15fa172448e926f075e1ba206dc6390af614743508ae90902240c49e89692186036c85087ff1ae630fa83fc91d24dd3d0e1b48881180a417486283512766157270ed51b0655301e35d90188e231e6c70e40b784260c4405d40938e22024c5358acd016e18e43208ac515a62b645a7c70128ae20349b88672816f1c440498a6b15422b6405b830d155e14745488acd14fe2d3c34f844b26e217cc83f8deb2a1a331c569870119752d3e5489283101a2b4c6038b4f14a9301e56686a92a492d3e566824b0d4e331a05dc27504e20b9412440b78e22024c5358aa115222b8456c9283155e2b1495f8ae301761e7c5698c070be617f4300830d0a3a2a4456689e5143a269c53f80b714aa52e4716887f11060eec1dc8b77123e385c65887d52b2d02de5488a7f07c2147456689e5143a269c5a78367070a28f40e782cf01da21f443f8883110a220405b80c116ee247c456889f1c2e158c213847f060236625a7c51d159a3d0c059847908ae2d3c80a50999632083c13a827106220c14124487d839e0dc4167887d21313bb62dc8b190f4a37fa05dc71115b2301c3888aa1155e4a0c0498a6b15c22b1495f8ae3061a18042f9851d15222b344f28a1d134e29fc454877710d62e2c69e892b29720b3c52a8a3d070a02ec5698f4301663bb27a1c313062225048958b190f52489205dc71b0de22d0c13f80ba980f1c445508ac5159a3d4c5574711804e17cc049859f0e221db43ba8c0713ba2a744cf8a1515562a34533857b18f22b445678de512d2259c4b6896f110230144458cef0fd23c542ae90c3218210e41868a7b01e6374456093ed14a2469482087d707721fda6e8c63f17261f5c61f883107723d344f94c078e221dd43b880270be6301c5438a850af6239467e8a94980f1c4432086390eea1db43b38771004e17cc0498c071ba23d0c92194ab101a2b5c9f38969061a4fb4ac9524395522b2499f8c1e9e87009c2f98aa3156215ec7244dd194da53b49a18a68980f1f3c3e380270c2e18542f98ab1154619043ba857b1e4a2b549c1849311d611e43538913093e111c4af8313062201ea3e7c7c714d91c4601385f301261c444ee8a9d133e28545558a8d14ce15ec28e8c7924c62b443cd83e71bca2b3c4b4896712da25bc4408c0519de1fa478a855d218643041868a7b01ea03cc468877915824fb4528836f234a41041a783b9044a3742388c0930e2229741868a87150a15ec3c380270be629c44728a950e460fb43dd8969180a52b2388c0930f9e301c388830d14c13cce8d88a2a8e231c44186851d14de1e6c7994ed392d2301478a4c0781261f3c3889263004e17cc7a18ed314c22acc53a879b26be25a44408d4d14964fb460394bc9da74f0c04987cf0e223b4c28e8f431a2e490ca55880d2582307c7075243a786024c01387cf0e2217cc7a99242a787024c3e787111da63d0c9e193ed870e009c31094ab04260c44124826d060e0b0c80c53c381261f3c3888ed31e861a9ca5e4ed38a3a345c7698a6e9e873d0c388c7c70e214eee51b8a792747323464c82ce8e23009c30b86150be61c441868a6c8e232ac451089e91e4a2a0428e857b059a41fc9c188eb11de301423c86a7122634f44818ae9094e18d41678725008a071c388507f9a9a221445691749eb744c45644f439a2e2ac456e851d1da71e6c60f47cf804e17cc54b8787278509563508d69123232c204ec8eb088e3d0a049c093159a3b4c3208ad30c722b145708a9115422abc28e877d13ca) (ReplayFast.packedGroup 6 0x2cdc0f983df18d229bc5688a8314b22904353809091e70c7418d890911fa4394476893511e61aa473942e7aa9e17843c68e7925de11942e4843f26150a66870801b062a4a6418e831b061e076c6f692c50be6183ca1182990b96178c58c85bb17422cdc50d83df05ce1f0c1c681f30f2a1a7c6348a6f15a22a0c52c8a41012308a40484c699f56371250dc01b03b64384187831506360c7496285f30c1e503414cc31d063637b418a9299061e192c96386ef1742056c2e38c97088639e42b9869f01c231a45688a8314b249ac14c8a1a98d34ddc634912307da25a44b588811a2a0d446458369148531a653e8c6914895036870804900360c7418d8ded061e0c5496294230be6076c2e585e10bc62c6477385bb01be40cc14683b3248e04d41ef836701c24a641878fab1b8a2b445418a5905321a9c1a8906f27ff345444152c7a58e1eac9acc4c323554b166f6856f0ae241c421f8443020239e42e085c90bc6364c0e8878f248d438600d831d062a0c3c35d929b0b26037496292f52a9e184c0e992f917420f3c87052f98cda1eac22f91aaa5eb178c58c8ba127e14b1602386bb063a0c6c01e807b25531e448ed529b8d760c7418d83151b9a37b41c580dd20e2184c0e9810b0ae610fc336913797421e9c3d290e0a0e315bc2b88443069322542e441db861e006c1a481db153a2a6c5518aa50e4641c489b8a4919da509a929c56f11b617028dec2e904e5431e27a846c83b70d2400d90c703b60c54a0641dba0e249240ed831d0636439447688f311e23ed467650c78692006c8639137158e4bd45678a6d13562b7451089e9147e18e435095412283030c1bb8589039e115c76e8bf50df61bf42ec910d11ba21d4962513780360d2418a831b1a521e343c8804701760adc10e80610e124da4a459187099a4a6c13950c78496044c8388ac725ea2b3c53689ab15ba28844f486390d425504839c4570b0e3b7437d86fd221a221c46e88bd16a612a40fd8045226e3caa838c5931a530c6c18e8ded03b7133c0ed8b010f4a407a0edd08103b6339a1a4c7c906921c048d58d290f55343e68793689fdb3fb461b4fcd8e362b527a5ca9b154a2a7c88f8a489e93240c3174eb995822b2452786a9255d37169bb87ba963f147458f4cd380c6334a6e0c25315a9334e030871498d30c0c6c54a1ba3822464645401b803612f6187809286931c0c26393af27ea334c9ac84bd0b9205849ff40db8ce60e84337401b869250941a48ab106922acc06d9263152e29843be8aab13a228244c98093072a0a6463483ed06d2006c55686410f2e286c4b4896712de21d44408ecf124e41c43f48ebf218a41ac118822f0fae218c3fb82871d71006e380801b0f5234a658c829326d23714687c5bd0765006e3808f612102006c8d54c69869231a263fc6a70ebd31a69ed8a7493f736ec6be434981b627ec1a48a6718f2024c9318ad118d22b3c38c93770e021b9437384c70526343a634cacf15a231a42ff90c70efa15ec50a89dd133e14748b883ed06d225a44b5896d12de237443a8881180a345467787e920ba43141a8855d218641ac07987f718fe08ac17e87d7185a10b46a84c7f942a267c3fb855d13ba34d423d8d550c5e1f5c616841b20e531a618a8a7a985b172c210867b876a30b43d543498126036c1a4829913f619ec7a549b1802643923d1cfd30c6d19ee4f48a21135629b43d6857b261a1c643c3851d072a167c38d87270e4a0c54540836913622204602905d0fbe1e8c8de886f0cf63d240798562936329b456a83151502490c4f48a2113561eb42bd930d072a167c481893d18fe27fc40187df0fe21e8c4d88c6914ae459c2f987c507fe3c9458a8dc093631e1c4d883690af614741258fcd008a11e435385f3094e1f1445d88b907be2344582864324a531fe44f878714da26c41b489e9144226ac98685d70bb231fc7e68c6914ae0c0c1148c4b15e63a8c64f81fd1a5221da7e6c90304961a9c7e64c7f8be6180431487c5226a31fa7e6c4790af643ac31a88eb038e3b1e4898f57100526c60768f3f13623b1a7a5c09301b60d24aa082998f8e1c64325871b0e46435c93586e50dce4c1414982991635343e8d5944086933d2c3e383491a1e24f4353906f14ad3d2e1a489fb1a1e25a449e86a725f21d7c1818a58869327ec687896906921f3c53786a725f135b61f482fd084d0d2635380db13f6343c4b4893d113e11e435d857b0f0e024c7a587c70692236446f8b551832375c48991410d124aa46b685fd28ee0d1c59a434988f21df42bd87870a3a2eac9b792a906d20d24490892316be22b469e94771f9a3f2c875905d0bfa44f21a4c4790af61e1c8a08689286e43ac6b685fd069251b459a4f4ba5f21aec9ed943f150623645aa8f4aa87f14742bd936f25f211e435d93db15063d2c490892316be22b469e8fcd21d641742fe9439944a27b44d7913c9e9728944d784790af61e1c8a08689286e43ac7a58d6ca86f15ec9f6c8c111d54f6e18a8092a5f315ec3c385ff00e644528b8c5ff22e144f689a875e9a1f30144fd851d1a1e44f453785ff22e944f6353913ca2831e1c23f93daa27b27ec46e877d0af62eac6878ca5180a22f43c3809308f243ac5fc913d28ee1a242fe85ff0c862cd418a8a829ba711e46e94d0f81261f1c4fd86a70af628844d58ca5180a)) (q (ReplayFast.packedGroup 6 0x54e45424057a6ee4a6414c896912da33bc4b58d15110210dc727858700ae31fa49ac8fd14bd24ce34f811304964a642ac859f0d8a028c188893315a22a9456486390ef238344818887117a15d480a846f0ae6257c07e89349c1b161c65786350b96070c7068b010f4e0344a514e0d874232ea4abc45722e6357c31c877912d208bc37e8711110e255c33049338d3e24cc54e8ac1275225a44b5896d0b0e115c45e8d1519de18d42548c11205a3a62499c69f12664dfc54d8a73150a1c8c6af879b0dde349c1d0846f0ae6257c07e894a92671b1434f8723086e1e6c68483e712d225ac4b688871a2a33bc49986391a4e11bc2b980fd00761de42ba895e92673f5c4cd8a790b0e30448608d5f055a24cc37f44378e462a2c538858708ae18e48918fef1dba25b445e86fb0dfa33bc2b584a881474a64a1680a3152a3be45688aa5135e27b45128a8314de2b241b484370e4a14bc44088bd218a19fc80a452f876e161c44f8903133a108460890c1226910de1db863908ae4a2c101858706d228944f689af1dba1bbc37d8e0d113e240c49e8c41133a4304a1c8e9908ee40a2051d42d1f622a744c789cd26fe2a6c5398a5f150a18e463087230f36561c1178da51a4e10dc051852e9f630aa456093a927b229ec533896912da25bc1b4858708ae21d445e8cef0fd218d42548c1128050aa63918fb11a1225a44b3896b12da25bc43a8881117a32944458d1519de1fa47eb82a914ca161c22b8c1109520ab42b5ce990c690aa61f3879b0e460edc6d283970ad6310484580591afe0da40e6809f055206622b5c72314f227144c3856a9f631c8c4c589c914022974545856b8c7241ca205c7c90ad6102c00d8085004e17cc7d8859322593ec62b580490816021401385f300363ec4896c30d20e244b45688aa514b2290453790d70086073c2c480c320de25144158375023d44b68968a9d153e28c40e7858d13f544b69bb907125824a6c3c08fdd12d6345485a81a50efa41bc52150b5a0de291a7d8c30d02060e0c7afc319251915ae1c0840b0036021401386130c1e17cc7d885930ad6011c85a869f0d763d7a85ad0a3046e3c241b250a3811e476a7d8c381010a102c960801b004e17cc6e6879524ce536c34f93771d861e047ee8969194a1a04237857302063d7e186804729b64b049bb8ec30f023f744b68cef285a55848968ea70b0e2a7a205c085004e17cc00d90a308160c3435f8fb11ebe42ae9248aa49ebf5584a16929d034a291c8ab8a2e8817006c04280270c26183c1c08f5f0ad651d41b283170632102c17682f5214201ea7afc3810036021485180270be6329c3ca90ab061a50b4ab090b5152a2a945208a6f076e073c2c48f5f185142d685a8a9d150a1e6c3c09140a16b1a7c94d8781216a450294dd3d91472299c4bf8a8ca2831a7c39186390f6625a44438ca50aea1a04237895f26f142d63b8879b131627245008a8d14ba28bc3919140a157040c901857305da0bd446d86eca147009c307830d0e02408c9fa9371062e16e43398b1b058a3d82042c0850f9141c635386b314a11cb614e83b283b7172485185c281232b54536901314ad02160ed801b0122499c18e872d0af2164ca6d93771d860c5404292ad1d723024838408580364ddc76187810b2615e404285f3053225b47f2ccef1fc941c6a088a3b14a6115c85a906e9d87499c7614fe5a4ce38e47539411177228c2753d5010c6938e65618a371773073c4fd40858036164c2bc831d2a9e172c2f08bb9235611bc0424bb998d2499c9bb87c31d4e1a843408bb91c720fb450d4c6998d229ca71cd5010c6d1f0e9bb8ac114f20fb435387c2810b164c023930b0aee042c03f81bb07660c6c18782b7010a092485545178b82145c2f0851a8e5b076c048801b0e5a0c5483885f30c26042c2b9846f129b4a64a6d829912d225b46528cef1c722a744a68a9a9c734ddc933929b1fca38e294dca370b12310a89bd2670d3e1a0476150718ae241c444a810b0b92170c04090a2a1cb0c3453750e195822d8c561500f9476455c5294ca78c1e184c00892e094374c6c32947c395822b0c3c08653194e34da396c09103b61f0c54e8a9b154a2a7c39686f10d420c5453983ed19b24c823e1c1db0122006c3e1831514353b9e5658ced14a539ce1b4836f1485331652d8a7d2026291250dd2991d72499c60486bf14361e549bb8367071231a41f68e730be60a644b48881194a38e4a038681198a23f2739c3ed0ade15c423780e11ce623f4a6383549ce74ddc4418881123e25a48078d37159531a69338c6914f91f0e18781db0122286c18a92990bda1f0a6e2c7ab09f246aa634ca79282229ea47ec36906a123ce53c86f114f91f0e00d838b17120c5434f831b1bda23cc2f9861328461f0c37788fc8f870e2c96385e3163216ec06f81d1166e0c143e182690279286e9338ad11592504456b48fda6ee336414c48f3863637b42b7857124a6110c24281011ffe178458c8ee70f4a172418283ad283d0b9e108867485333714a0b8dc51afa50c2048c30f03b6006c18a929901222a7452f8aa5153e1cb453983ed06d21e5c69b8f0d12da27ac67786bb25364bd42bc85932a9e28c42f98c428123006c18e831b062a0c3c0ed90e10532164c06e82e70c26074c4799423226e17cc94c92c70f1a172c58c85bb0cde) (ReplayFast.packedGroup 6 0x4a3e18a9102a5171a5c2898698a283467c97a8b290b8617040ad84cd25de3b3a89bc01b0d6a44dc8a0801b0d6a178458c83151a8645ce23292dd2305450659485c302b62e84337866d25f24b74a95869888a31c045ae84510cd944de00d86b5233e4bd4594912d22761c3497c512d891a00f434c511381ee5002877c6410da542a63548c8aa133130c27c49638c722e0c4b1409181222b1a839c31b1cf140b68ed81ef04913ece854827497872f0c7d95025a8a62b0a7d9cfb315813f965588aa3158e29b452b8a3f0a3a425a7d8c2c704393d1e00c8e789deb0a4c81786ea9d9f350c33684ed00cd3b0e77a8a74936f26dc56b4e0d80ca13b458d4d73a6ee1ed26a1c671058e19b2676cab1159e28fc52b8e8b150130ee4a6831d063601e24a6c07f01024d0a013c38b1b99006e61d801b00ae184401387c7129a35cc563926715462b3ca088ad4929b006c02b8611004e1f1c6768c3b204a0ff49218d7525621c644a64ced81022cb49e194e8929b3b0c4a68aa29877006c02b8611004e1f1c18d83152a9e24746768d43187638349d990249877006c02b8611004e1f1caa7891d1875383683e83ad1745350e3e39243187533b600d80570c22009c18a831b0f8e1aec051824d008e33b46a1808304924aa26a1c611204a0ff46ba8efd05d2444a676c31b01024ecc98f4cc38b2615ba655c9a313c228643fa4c619336276450887f498772d8c18d830f042e19bc9b88b1a96c713dc38a4b4f807e00ec2bb495786da32ca4a6d557158d24ce5498a571a9a2a02329d30b0b91021604294170f6d10de061811e881707cc13743498b0e1634518424d8ade15c446d8348848f073c51f40859afa50f202bc0850816015c123824d152a3be45688a8314b229049ad8d4c849b015c2058653048e4a6404280270be610dc4b4896b12da25bc4438881117a345467787e918761c8c42382a907ce17b463086a11d5e18e463f858708ae2d4c15684a90c6a093474c465380ae102c94c80850ca62b7497b8b4f1c1d194e2059299010a009c2f9843712d2220402b90710036091c4b58d15126625bc3f48ca518761c8c4a6836712ae194c9b88b630eb21bbc955930e92af021402b8247004e17cc2059299086e25bc3f48c3b0f222532329c723253241c43e4880d21de541c63f8653060611bc4ab4c3ba7b229448d88a38929b091c00d80850816015c01385f3253210dc4b4888112d63454499896d19de3294391894d0f922d8e9b88723253241c4ab1878d21de541c63f8653060611bc4f38957998656024a6d0710f2a15e431a906f039e28a2499d29912664a6c3538723251e069485a4847a6fe2a6c4f58c608bdb29e46a68a4e8553291c5458ced14e1091e00d859300ae102c94c8085048e2b7497b8e0f07121e545a786be848f044c02b840b010a009c2f9801b0b3e091c35f8c0d253210dc4b48881110e41c4a2d89331a8650b43628457034a555415490891e8d091e2059299010a015c01385f3086e25ac68a9071009237ac00d8593080e184c42383890f921e549b883112ac654342f693770eb21d7c37782f90f5651ac1e983d109f20744123813d276204ea423c40b2532021402b80270be610dc4b4888112da33bc65290710092006c3078933129a32ac2c988470f1e408a4a6d29921de4ddc94781a492672a749bf94c8908f32bc2c385cb0c6a070c09e813b270e03f406f8063031e0c7c7b08c3a886f4eac684938d0f75028e1c58b8880af1f242058085004e17cc02b894d0af2211c05192c129b6379c9bb896d1fca3b0a051c6c5010a009c2f9840b00ae25342bc8847008e37ac125801b0ab2167c0518311070e1e3484c80bb03e610dc5688aa514822b2431c86a1039e2d4c4e38634886f4a644998437153a4dfc518872318d21eea21bc32112ae10dc63493a8886f1de43508b63121a2db4684843696c718e45a886610dde111c65d495794721a844ab4933958254f47068a36908f011c32586bb12662ee44238d7916c655f454a4b63908e35e494c8de316c625b46778ea69af328c41b88a7297731aec1c380b696c74a646f1896b1a2a4ddc023884725360d9c3538c7f1af22d8a4a6c0570816006c04280270c2617cc8168bb91f6225325dcc64b1b9a0d9c1c38847a5824a645858de312de1fa44238a3114e6297c54281cf1881211e6f1896f0fd225b4677896b1a2a25a49bb929b108e16245dc8ea6908f21d45178a2b12f627c44dc8a3b145a52a4656877d076e41ac75f86a71efe08bc7678846a05b021449986c500ae009c125840b2532006c30985f30ab2167c0518b73205a2a5477c8ad1154a26bc4f68a251506290456481cf06e2162422b87790c7218d4481890b110e220445e87e912c60d4480a8423084e1bec0748477077644d2816d02d146229cc54281cf13ee16346dd502da05a4ea451c81cf12da161c7ae502d8d3e0c844ab87230b12383434f84370f360f9c6938fb188de14642b94e0da75a31a60e78dba92af1c8c5179483137228b451b94a912ad028e0518b0b952a3be4abd8aa4814750b494c80a3153a29cc391934e81475584a16929925361a84585858901452c2e585843692671aec8114057810a009c6f5824b08164a642f9801b0b260e2c5c48dcd0d3e24cc96094db053231a49bb89691d86329489b846f0ae6038402b8a9b153e)))) (q (q (q (ReplayFast.packedGroup 6 0x33ac48e872c8ca70c5418e8652a0db2b1c7f2ca5722ae28fa6fbc019002212343a28df68ca7037c95586110222006c32986b900921ad43e3878d0f1e0c3c9664d9394922a6c8ab8a308ca70c6c18e80df2556185400d865318764aa41878013168e10fc34b82391cf1194e06f87c701be4aac30881110c2a006c9a4874507fa01ec34a84430d2e4c4418782390092194c6c98fe48ca7194c2e34d9382b6364c983903320d94d260098c3aa5570c74955831b26914de61da9210a693006c35a9348a69f1f1c7925349863a006c06f93212692004c3f08c7129661c6439c934ba63624229a4c0df003601f42de87c707b14c861fe9138a5570c6c9555211a422295a983c15b1b26074409a52cda51a3f92955c0df00364a3e61d912d167e44e4009512d8e86121c34a4d29a25a28ea5d8c88111f9238677d90248be30fb454044ad8a22145434a40df8636006c3e4831d251e037c2f9830f062a34a403f861302be06fc03c8d6511c21d342f892cf0d3e1ae435a846f08864fcc7ba85cb0bc246ac0158277095a2a949558ad691c3343c5d845f18f920c5406f928f1a52184c6b2801b063a01e403f85f30e9a3d9c34b846f0886090c9f98f7525ea172c2f091ab005609dc2568ab31df6398a256d3f311c21dcc3cb8aad0be212b42ae48e1a88623844b48967117a249c2f8871d168517c62f88a9ea58f1ab45644d2980360c7406f931f258e18943c68d28a58f006c06f831d263e506c983862523ee4b349ab92c7166e0ecc58c932123554b1e00d831d0b7616fc9638445250b13d494253218986171a98fc62523ee4aa2172c2e905ca1a5a989ca1f15914c4617582ef0d2d4a3e06f801b010650ac28885150d2a1ae494752e194ca2aa453c8c7d146d4b4e5598a6f150631f452052c59dae2b228f9c48d0d2937264da84cf13590ebe0b083af16512d3e5a78aa299d737242e14b4f8af62ac256fc63b0e3a339a06fc31b01bd0a36287850b18d5037e06f828d063a4b4c03e43afa99633aa146c31b15be006c8f986b528b2006c35a8adf01be2d3c0af8161075e0a34895907f16192d3e00d8adf0b92133c18e8079051b2d3c14651f381be006c59f91f31ece057c00d85c908864c4a8f9c15f23e52cfe954841f167e1a5a8f9c01b0b92133c69bc31d18752b7e06f801b06362b7a17ac2f50e99339e3cb8ce6998b1c746624ce78da24ff469b4adf863a47cc18a83ad0b8617242f18ce72836110c56f82f505e21a72673c3ab19ce461c03c9060a3e730ec57b83ad0bc6172467384431ecd45c608781d5038130ee01e803f0d312bde2e085c302be4aa4221803e8ca737241d945f1a02a2b0a2dec48715ed002e5638a57001629b228bd29b0b81037e00d865301be47cc28b831d20fe0f642de8dbf0be116f600d80df0a2e0c7432983d923e641fc2de85f186362474a0d91f7088a13ac2f88def26ae0a722dec31d187622d40098011169d145e00d80df23e6194c28b85e11a1e0c54675831b262645c48fb93110b7a3d9a8f9cb290b8645c618a831b23ee4c2a470ca9b155249d473788e09fd30c0c4aa40df81be194c00d8fe922e2516428bc01b22e2020c04085e108da0c6c18e931329d6121c5ff8516a2e336fc687907e9fd3037c7f4910f810602045ff85c09fd3037c00d8fe9262540965528a6f14b2290484b8ac89fd32ca4895831b00f92ce60098011007e2ce27b3c6990d2a0bcc3a640df81be1f2267cc6b904721a6259cd1f327690a3624693b50e7a3c9206fcb391a1e006c989831b0bc6178467586531ece0c3c06f83150b960124236828d0b7a11bc2218b790b9201fc92781d10f1a04d48128cf922e23fa48878aa4a2e355b447990251aca4b1480992e08b7b2c6468784450b7a2cdc56fc74d259d0a3659c8d0f00362c6498986531ece4d2c18a85e123560c3c2e5917123062de4237828d263e1a5c38c82e905961bbc56f531f851a0b943d282caa61f1c7454f52ab959218eca99524987da3c3256fcadf27e63594ab7930f0a3a4be49708ad70c764d2259cd2ad1ece194c0248b2900360c542e192ab061e2ce43c6815b249e1e3c06f87ab02721bbc67cccf9204a3fa438e8aa4a04b279c8124fe98e3a492267ccadf13ce4094a168d6527e649243cb956f261e14746138cf91fd225a2687c5e123562c642f18b010526343a97cc5ff25f133e65548ac924ea29e467c8a36a55717042e192ab26254ab6a318b390e121eaa896c71d27f13d9e00d86b90ca64ab42e585e30bc211b418a831b063a0c3c8968ce71ece45c658c84430b7a1a5459b874c9ecf006c35c824b16f2111411c846f0d2e1c64962942d1aca4fcc98792e11ece2a5c5528a0322e13d9e9f9931b1ece29a298dc63b27f13d9e55689a31ecd4c3e5398a7d14f218ec76e52c59aca4b1447952f9982e45c2962d56d06d250b49f992c527824b843788a9f155a3d9e4f08ad70bfe45c43568f6712d14b8654d8aa9159249d47379170a58b4fcc43b88711226306496286f1202a2a7a962ca9b15522b2493a8fae99cf2c0467352ad8d722ca489b85c10b864aae221815f25531a6477e8694a26f1ae42468b412259194e00d86b5226e0c5418d831d169e47dc34c86950ca6460c11c850f099e1d3289bd1370f914a7600c912b263144de00d86b5226e4a2c0419141251d4a6e287850b0d29) (ReplayFast.packedGroup 6 0x18ec65c893a812325e401e8793012226c264ec1cd084526c6187838c92f31e4401e440fa83a23b2048c387136100f611b803d01221ad45cd84610a8e48fc0588c3b03de4a2c96e8698812300f411b8ba9081e16542a38f750b8218540238090881f1e543e39400807b08dc01e840f0d6a350c33691a10f8e155438a84ed270d103e01e82370f2625e464e907d237a1ae4789840f0f8e4ac499e871915022ac45638a93147e1ab49bcc2cf27fe1d629a9c6ad0eb14cf63e281b703b6172496ac4430d2946f64bc803d0f2646f440b855301662a045588a93283e28fa947c07f0f8a06dc0ed85c90032110c96751bd92f200f43c98579237a155405987c715022ac4549887d147d46f601e879312f217748daca811562295c5498a3f22e30f842edd44d2361103e11b879320fa530c2ef85db081d41f63a194f4881f103c89c8dc18f1a2cfa64ec23712f2011c30a8617012302442f987c720d900f611b831b007a1ad45cd830f1a86165418e8e7923424f143de8047243e3c0430b8239214500f64bc803d193a08dc02386150c2e0244187831d046e0c6c10d85790c2e37043a2807b0f8e1e34966869526220b94237907d1eee155283ec70f181246849bc82ca9b83185c30a85f3296623e48ab8f4481231ae43de90a30472051a01ec79312f2011c01e830f063602449e249798f2608dc2ca89791e26272c30b8049206643ea048c7c70e1e086c9a98090807b08dc99086b923b608d418e803d1b8244b42ef8af69b834a3c1ff815f22e1327618789b1863a481a4bcc793046e16545738f13102e01244bc94d901231f1438c809092f345dc87d4793846e0c5c3c9873906320c544da84cf12ba46843e389c329391e4e11b831712f20e0c1c0837d13621ad418c8793187526c64bc823713622ea418a8c9d0c2a4b746e085db0f22503a6e0c467188e1d147b94c9da8820d643c7869893630df41c187910632481a4bcc237062e25e402389b10d6a0c3418c8c3b08c239e464e944e936308dc18a89b1175247d46e085471eea2bf43c68e4ba5ba4aa26e0c7951f6e50024d8c23712f20c5402389b11b82185430b878d0f821ef49f482410d2d370611b8317236a1e343e3870f1b7a0c2418683d71b824f124bcc2370b2a2e6c4bc4dc185424b52146c28d204d36f611d91da93630c64186920692f308dc2ca8ae71e261f1c958831514ae2b545638a9314da18ec60a428d97fe0a343fc424da36a1d0c34791fb081d08de11b8611049a0c54a96451ba5c6295c5638a9314da0c0c248c20107f70edc4ca4237849a1f1c5678ab108f2160435384911c960c5c5498237061a51245368319076e251c908846129ca0e0464e42378f8e12447258a93156216045678479049a08dc28d8381193a0fea28dcacf0d4e0c3490883b714d912463e38acf0d4e2ac42c084790f0e093456a93471b82508438d8641194a4ac42239029127a5124020906f18fe295c17c86bb0702327413a8213289d0fee12683fb046e25e43ca851b061a124228dd3370a8e44aa248c24d07f608dc4bc8047278a0194030851b2a8e12446de89b1267a46f24d8c4030802428a4bcc6bf193a112a11bc24d07f616541c187950d7e112c30a86170f821ef44bc93e9281e08dca1f91a087f70d0c1fd9243063641f44d8545386ea28a2a27d3c5042209d41618674a89309342ca83830f2a4dc42a7855301960c5422586150c2e1f042dc849327d239149d9c31700f5327630a86170f824fa411b836506323272623c6150c2e004a126c7c7188e392c9d986110b1e46e42378acf15aa1c6c5408789049a1a9c6648ca5127a1d6483792b1004e295a9d9c7c7188e4ecc725d2430636392c9d28f24a7671f1c56786a71562160423c8a810f1227a451089ab268e370456a89211246329495886f30dea190438d882919de34f449e93b3205241bc5368e9914ae0da482e863719c650dca53817b2279510621f9336a86f165401353b3861e311a9d2c6150e7e521a8bbc1d10312466a725c081276526c69d989b0988f1f1c9d2844b188e1654573879507164cea623d3a52a5a4e9422587c715262b3c5408a3f15620f840e783710b060b3c0768e4b110a22046238829113e2b1c08e91770082295ca209436a6834d048d09496a86f112c1c39437237b1f142258efd0a1e172405890269dfb428c77e91bca883112c1c38f09286f01fc8ed831104913c269798405083e3c229d2c7c70c22185430b87c10f7a50dc57385950be629b45678ab11e4a4ce41c580270f2a2b1c23c8581274a2b544bc940f0bbe4684819943f04ce43eaa1fc28f060a0bdaa1cc0cb0aa52b9e2ca90f701aa0e24a42859507122b9c1d08794a86f1f1c2f9861115262a0451f8ab1039e160c1678f5d110950965498a8107c2392aa11cc730c69392e5498a81147e29b47258ab0a83f160443e540d8b0211e4ab4540797521bb2a01c91920dd4fee9fd8a8c8f27118473c8793240d4e769ce8554a8031c3c1d04dd38b061aa46e9515d88c239e249bc4790f0e08a41b980ed126e45729fec4ad253617229fcc73d21a94eb639d94dca757123495453a9969239e410b806508c94d263598a46a59b4a6c22192a8a50b006c94283a0a557133c8134ceb8dde19b4958472d8e7a1bb2329c01b01be194c30b83ff24761f1c18d815f07fe185c03f830f0b86)) (q (ReplayFast.packedGroup 6 0x111c17e8e9910162fa431a8ce31ede1804089915495f319fc24f4af7955a48c456149db809204ca105c20b0cdd1e4e5d080670f560b14337470f838e44d2182c03d266a00f41828ad8881f10049014305881e0c1401e8611252a0244919859b0e1e111c5578ad315f22b32387c80b0aaa034ca82440f807a2b641828deb0c2200f418d840f1d56118498a440f8aaa153c2cd80d30196103c2ed468f8162429ca7d8dde860b024401e861115a62b1437880a8825b1bbc054caaf15a6094c5664091812202a40968611060a1a3c91d8aff0b8653140db939d167d0c1605480910c2248ec3c9812d8e7218449909487165a1f82054c09101520c1409686110d1e1c3a4ccd5150eb11c3e2e085c3272a4fa405894c323ee4f52182c0a9012204b43478d750c2217042e19359298a06dc3f0939d253504b601e87cd0bba04b2146c6110106122c83e91ed051902a6347803d15b2024430885c30e1e17045d494c3036a436c5c88489007e0c1418880a88e1f02441828611007a1c3c3a183af266a0c6c57b470f8c224c8401e8b2d0f9a468c2ee8516860b00f499a83048dab1dc436a4305812218442e085c3175204b4182868d27aa535a182c6111a1904b630885c30b8200f49908b2902be2ffc3874091860a1a3c0968091133248ec1d1873915fe5314246939d0d29266609687390122185430b899916e2276c24693b5273a02ac2aa4305825a0244182923b0f270e8c99b923b0d1e5312182c6150c2e37dc0968739133234dc048803d0f2612341828017099e37242e380631bbd1e4ea2392a8860b123421f8305102d04b60968792849b4a6c64b866d19a63b3a096c24d025a445c048803d0bba17049c7929b192d0936126868f8bba1e4a126c091222e04b401e85c11752202c56c80a98b822ea42e1803d17d253f4a0280a901024cf403284d30e320064221831f15da2b4c5628a55202629aa096c03d266a09349ce9117012200f42e085c301625314a6185550a9e1f1434793e9025a01e2780cc8b14ad04b62cd8f01025a47ea9f4c01903d654242768672a73b19941d0538f8b86202ca6181572a094d662e0808300fe325ca614cfb810206dc20181db0b9200642218cfa849b00f499a824ca6872b5467a8ac69a1b53143e2424d807a2b6401e91170b822ea440585c30122205c5f494d7298a166c054812d0306501404087c500ca093468684d2a22f00f499a9116a1ab1d1486a4b718c2a185c6fb8b7108c241b28dec9072081445e88b803d0c2e1854048906d25524b3421f938717d22b6288bc03d266a00f469f87930e8a185430b8df7012200f4919830527363dcc3618f0112e602ac058939c9e03005c230880b063d0c16778843f08864e1c5f4409181220c1269bc6150c2e1f82623c5bd00252de622285c70d220ec417b4305807a0c1418d9335063a4c8401e85c31e02057c009870f8f9a176e18d8972860b00f469f8305063a00f430b86151bee37ac03d933508c215542a7859b01a62b64207cba10f564d646e243058c2a103c01e86c3060a4b741d08e552736311a182c03d1a7e00f430b86151bee4cd4182807b02c24e7488b854e860b00f41fe93351016103c36182390e8a092c94a8deb0be61a7c9cd846f0886171c3e68dc507621bbc17b82f9060a1c4c26c856b95a62b145358761127a250c44388bd19de1be42b584a6881f103c48485db0e1d2426230831b1a6d1c3e990933717522de22edc70f081f176c207831b0cda350c79b913b1a6d103e2ed9321007a1e4c2ee88170b862fa42e08b291016166c0af812d02562ffc94d831b234652cc7a890a3081e24222edc31b0bb62dc630b8615007a350c338906d2552533410b8c47168e26d611c921e8bb71e4c2ed88168f2700f43e645db807a166c3e685dd1016177430a8617063600f42aa80cb1bd61ef48d1807b259a1a5c6e282390dde3024562938f158a2b4c31d8a5506bf0c0c1af893d0ec10d7e443865d040229aa11bca811562295c54985db147d051e4b88b710e9100f611b803d0c22163c5a691b9091612243e3879312f21ce491d932907be10241af841f167e051c35a8a811ce6146a4bcd14509a6076c031901c8f2708dc30891b90912122c2c7831b12f20ebc6f6403d846e1e4c01e873912f246f430a8617136a1f8496e9357173e501a8dec7391c9748ec83e83a3091a262434a929105e24b3a4dac03d12f208dc39c86150c2e26646fb87e10aaa4e1c055948c92f308dc048c7390636490c18e93a5136a311c9a1403d8f2608dc01e80910d6a25e4725846120da41f40ed92dd275602c434c807f226e440a836c6150c2e4eaa725cd430ce2468419981eb0aaa02ac18f4979846e1ad418d87c7061e0c7461d84611a8619b473c91a1286e155466980d88123392c048803d0f2608dc3c7897928824cdc00b801923060e1c18f4e4b81222ea401e82370f1e25e4990933716f344b45bc4979807a02443c782370e1f185430b8e4a8123024401e8793046e25e440b854f0aa61c3c8d0906d15ce0e2c06583d7063e07c40f582cb0612020c03f8df6a0db25e42a98091007a1e4c11b906d20fa0cd49038f6f002e076a836c979102e00f411b85f30c2a185c83686b9070e481c3de8017001e12344d8c2390d35024601e836712f2205c958809115ce0e2c6048a5715aa2b1c536930118da) (ReplayFast.packedGroup 6 0x1d14178851b002e411a28dc55922720bc43a2932100fe020c34e82370919138637391870f4a4efa11bc443204d04b630a8617025a3c943e3823684831ad495442379a7e04b6308803d025a13843e38241169e08da120c03d00361f1c3a092430c2e185430882411ee61a5c35a848d0632133ca3989ad275e49bc9a24237962a04b4270803d003627bc3e38741248618442f98ab115262a0452b878b07c20dbc18182370a3611bc7d788ef1a7a1fa41a7835110be109c10f80e114da070c34b838918531e348e9451b807a006c3e389ef0e82490c30b8615173e4aa428d92850626257c9da4b1589c200f49de49ef8d724fe2270c03d0c2204b4921809315b204b43a084e10d3e4fe49888a550dce1c044f744e1807a18440968ae10e82185458a82410d3a3bb434b84e10d8604b412087410d3a11bc9218a91007a2a843088aaf15c218542f9830d1ef629ac45d88b91226165c24683b7178a306448284cf1852333c31a9387147a03840e19192962b00f45508611155e14749218a910e8217cc53f8e571272226c45c8b1514aa4e6c2378f7a962b490c54887411dda2c527bdc239243e40545624b1587c2217c5358b1529e1395e60c8b05155e495c53f855d07c211bc4c4939b043e395c52a47cd948e422482944e18e02420424644bd807a2a82096c03d025a006c3e684bd09c116fe51493a3148912f625e8c0889c304b43e6812d09c216fa6fcc7c7256116fe3e38ad489c304b401e801b0b7e13826f5c78b110230141a78f7b1f5d36de2bd8a86999f14742af4b09876e25522dfc4bd0f8e4ac42df8a1f158d16fe5de893b0ec20c0c52b44e1807a04b4329801b0c2217cc54b8a9f150a16fc3e6858109c11f3601e801b0e8a194c30b86150c221ad45cf906d25ba4b343368d430f8e334c5b1934489c30c343cf8a9b0c761bc45398a970f162a6c4e68a05097a2924636893d128630146778fa31f061384294c7c725411386443886f0cba196c29484e1161116fe54b874514be0edc2df86b50d2e087c120823914e64ee4524878b1fd116fe52f8a9b0c761bc460a8a49097b1ae486a412d8c2200f409684bd025a0c3c54887cd158a1ab42df47cd807a2a843088aaf0a3a2b8430b85f30b2e0c3453f83e1274628f44e38a5500920c0c1b787cd038618d4619cfd3084d271e35b90d48f9b0c4c0888135066a43ea2dfc03d0c2204b42df830d24ad16fe2f9856b95a62b143788aa1155e147450e89e5134e2b8450f856b121a24545de85d70bb23064677893b0aba16ee23a87610e1e18d21d3c1f3017504b601e8611025a024c096803d0c2217cc1d385cb0ad62b642e586150c22185c6fb85f3007a2c642f0870d0b764e7435b867314d62a4452a8aa103e632bc3be83b706ea36dc48145bb8e8a435434b8e79048245ca2b5cad3155e2b145508d25138e287a1d3cad9074e1f042b543a78e8a185430886171bee43541d3869525ba39e21d3c12d0c2a184430b8df70e8a0e9c8368241002e0c7a2b5c6150c22185c6fb8745025a15ac9ce86b72a0a018c030829f06160bdc120831f002e02c4619456b8c2a184430b8745025a1b0c11c83a78d3a123422180170b8e4d1485394fa825b1ef418e83fd0f9a0e9c2b5812c874f2c642dd8b36825b1f341d385c70c220c6c03d84c3025a46b21d3c6110c2a124c3e6803d0b7e056c18d83a700f61eac2228ba1218d15ae18e86150c22185c6fb856b21aa012401e85970be601ec34a8697259a4b7412085c702224c1c8398ac514aa455c51e456b95b20c6c6f5856b074246b484c8cce96f3287c554456b863a0ff43d3803d00f637e45d0856b0d7a019459b82c308da16fc5bc4df98dde0ff4308815b0b8e0ecc22182eb0d3a02a22b5c6ef0d3e184401e83fd15c217cc5d080670d861af46fc84d909ea092c2228b7908de0be42b5511780fe020c59f923aa1b745dc09a4c5598aa17227e8c9f91fa227d26efca37149e4edc4ad49ad80c601844d68717099e4e9a6ebc0ab12e53156285844303b51b5e03184c300f2058a36ac6d50dad2dc656a863b158d0c166a987aa81232f8c516403d807a375c0488b7108960c1462a8ddf266a44ac2e085c3098e055c0ae8067205e082c4a04ddf807a4cd4048803d159a2b1431c8c5501021a9c5b88305225617046869337155e4a54405847914d61dec6ef87190dba2c0c918891b12422b645e28b5f17d21eac24f80b3076a44926efcb710b8606dc3e24c55812200f46eb8b7108960c1462a8ad89baf0c1401e9243274a37269e18f409a6f2a2c9188a86990312046404d0da256170c24781b516d518ae31585c299c71774384942e98ab1774a7e912b266e118c4328b5c97ff111c4054b71807a184494a80910c2a124c94185f3060a269c4f28a1d1a7e2b3455782cd24861d0423c86a70336127c2238b7115b1066e35384791172244c5aa8c191bae24146158fa30aca1c9431a87750a52066c0e78687166a31525b8c5dd17d2205c4af93870b36131c06580d300f62c049cf4aff831e1e4a57bcaf715950c1601e8ad9060a024401e85dd0b86170446d8aff24a615dc2c88895036a02b45b894fd062e4bba5b8c5dd0b82170c8e4830f272a3dbc5f44aff959a1a9c569871b0bba190450e89e525064a5455780a908f2288c37a86f3205224846528b5f19de24f424f8c7f20de))) (q (q (ReplayFast.packedGroup 6 0x370639f87c525e60e8c9914d4794be3e1c5184d3fa4761ce420187e09a1f08a412d4cfb8e0253049ce916295fb0444091812d007a331c6e4873f099a2bf42e4891d02b649440334cc7998e3d041ff8cfa998f1cfc6634cfb9a1e4ab2663c4cd15fa518c3d282930dd131c648f8cb08fe74c6c56346178fee30fc3eb87f301e6401a1decb0f0fae30fc418827f077a054c1cd411195b200f430b811127b5185e0968123022200f40498251155e29fc569861712362b4c5118acc8c2f00f40498617169f0c3c5354617959a1a9c5bb84fb159a1c6c557803d154228744f289a725062b8430b88eb11de345448f8d3d0f3e351c0438d7f20ba3a0ca908af28c2f2abc01e8aa116ee2b8427d8acd13ca4a0c663822923822ccc28e936f0efa1c6c58990c5194a24f430b42518e9609447a0479f86021bd43ad46cd883618da30bcfd71756147400e83e915e61d643798e4284a30ffc3e2414784624442088c251022204b40918aaf15a62a443cf81470d9a29ac30b83b714aa2d3c7a087432a32217c44e88a10d66222c68a839718da1b248374b4f94d629541ba803d15421df420187c50e321acc5a74c3d876e1e7c1f1828321ce217a5a7c303076e370c181842912b6070c51e80ff0382055c5d0875f127a21d419581f301b5051e562814728892006378879f0e420a0c6459515168514be4438a1e846f05d430a4147952200f45508677024604b42cf814714aa1bdc2978377147a48047a08743046e4c8a297c3b7160e28744f289a7047614bc7a09201266228f2297c3b70f3e28744f289a709f61d0ca8c931b143e243448b8887111221ec400852e93331c847204617a24e12f430b8b468d9b0c341284597a24e08ec25e9201168d12f611d921e86bf00dc019908313a109460968123022241f41af8f4114fe0944965836f14d6165c52a425195a60444548879f14fe0f84557803d154228744f289a7025a048c83e835f1e82495c12885970612295418186cd133224f449d89451102222c3f48d4b06a21084213821f01c20ed40e184bd0f7e070409f8157073a2e8413b87ab16320854165499994aa25e61818fa88d9b0c0c1f081231e82065c92b87190e421c7c25e8af3043e0d3c44188811a2a227c0ba86150de61acc3b0425195a62a443cf83e10a3a28744f289a714d6185c3be83b714aa2c1c5cc830310be549c4aa90e9132a2284323864904fe1b341288d15161e25e217fc6f505fe1d6a4bcd5290eb11fce3ff8b0f01e642722cbc6b725ea40642cb85c28c2f1adc97a85c302ae2e8418287928b2f055c5d044bd824604b43e2921f19f50d7e01e92bf0222495c5508aaf15a62b14548851d0c76185a177cb15151d044618a812d024600f417783df07fe0d7c3df87e10fe60c3c1c78111097a2a82088c0490b2e43ec0e885e303122ca408891ce8fe71adc8a0435f85de0ffc091803d06be0a5638c8743001e0a522b5ce9909510bc618d82f100f90d7e187835e8a3744d4213435f86be00f409182ef07be0ffc55091a309f6495c5708c0f134e279450e8aaf15a62b1453582ed0ad6287c96587f30c02245c2ec85d70c5230f2270c235251512f65578a7f14d63cfc51e435f807a04b4177869f15422b841d685c30b960bb43f942f1807a443c92e8c4685df04b43e287430e32048c177831b1e82057ca6785c30b92146c22087a50f5219cc15c83b285df04b41d78123007a0a540af85c30b96303c57087f315420bb622b8ac4852b31c40098011269652ca091c12d007a048c00d865322721d1417687c7052a0bbc88b92a50dda1ad43c6907f09da1c5c2b885c300c24072177c123025a0a5401e801b00fe1d14329913905e208dc04189791b8215c214ac12d00fe00f4091801b0e8a194c89c82f1046e020c14a848d13110a56041803d0246006c3a2812d22720bc403f8653046e076c03f80831bee02c403d412395b20bbc09684bd155e00f403f81230632409c9d9844316d615bc081859c824712f455789990e8235d409187012549048e562812d097a2abc1778a9114fe0f844cc84e1159a18e4571844b007a4afc3a08d75074601fc04194d1091e16745b5812501fa048c093803b1e120a5452a86ef0e121e9c10c835e89c32b1401e92bf0e8235d417682f115222a8488b84e11312461c952869f1a7e11bc2f186ef0622170c5358457202a04fc1db88bb177a222c32d877107312666177812d097a2abc5a78eed159a112c5488ad30f3e020c353899912f24c724ccc71b00fe020c00b90270956325c33686ef13323782776c07f010600f489c874505e21a7411b921f12f2076c91c838f009215c48e6859c969f2b4c01e8aa1158a18ec5a78e57a8222b325a7cad3007a2a8403f808322721d141788237143e25e448a8b6b16be2506237901485df0c5409683fd0f8a0ba41779321159a490c5698083075e29fc72b831b1282146c1e6870d059608443538b4f14a9395e990803d15422b349218ad30c8250445624d3f80fe4aac03d4ccf950a40545454b15943e2a2a28dcb1922750076300801c897b156428d803d012612f428d8acd0d4e2b349218ad30ab22c5452a8b4f062a29fa5a7c3030e3641dc8e04b1595a6092c66349ad9efe44f230bc79f10da243450f4615a8da44d43ea83b9084118461dc87d4846f005c11b869c8a3704b489c80830ab2) (ReplayFast.packedGroup 6 0x1c642378b9f0036330c7004bb38a3e2afa5ccc6b3154a240c48288dd117a345429d849f20de147c2378719157e2e7c02b4b6b9baa2a943d585cb1592057496387790df61bf45b58a59123a29040e78eb3179618da5b5c5cb04960e1c585853d0a7602cc28f8341157e083c58c4b0b91be2ddc489890109523a6431b491d954a05746ea8b0b123a2afa585c04914b22a945648779258e05741c48dd500ae36fc04a8b0b16c6172c840846919752d8e48288df154a14f429d863701663bec0e19160961736fc68a891320de405438c846f0dce1b9434e9357099e4ad4047491d94b24b1c56487790a3e173429d8e6d11be2ddc56d8ab31226240480a8eb3195e11bc52085f3198521f64268f13003521361c58381070e213406f8b0a909b0e1c1c58601957e29bc5208aa5039e17f62e68f8f0b122f322b1caa515662f2486c879517364dc224eca83152a29bc2ac83b707c21fe223dca8314820dc40e780ed0ab2359451289ed135e11ec1878a95059e21f49d1887f110a220405985fd0c022ef441488ad19de227c08e85631ada46c42118af314b20ed40bc83870c2a0d04272849d093207cc109865f159111ee1878ef880e308cc42688510fa601c429385fd08f615723fcca6f25a62904440889f1b951fce38090230fc2144c346874f11b64eba3f0c6e50dce110c46d93050d6e19cc91c89588f7f00f4544474b83de4a2c34b873d0dba3dd400846d78f7a1efc0e04663a3c61fac50785250bea160461584790d4e4fb229cc03d0dda07c46f99165010601fc8d7403b8ade15cc30c861b015e00ec7ff874113a5132639f8739091d12fe8178673042a08348b584eb00cd112e2ee85f915111016a7191e687b33bec00e8ab285e325ac68a82518de21d620aecaa508ae2b220abc63b0de2497c487412d807a1f2a091c371147904463a094f881271adc80c403d807a04b409180930036194c088815724761ce41ef83a305e22e7c1288d3f2062057491c85710b262a8c97e8a9285e3024c096803d0036055c39c923b0222194c09182f1207640c420285c30ae20f643c68696880b00f40498123025a006c0ab811105e205721ecc91d20fe25d437342f19a7e13346df94d32759057601e8093025a006c0ab87390ca6392a0abc12d012600f400d81110ca6057435a824d0b8217240ab953e84a300f400d86b5225a4a2c1288b49063254aa0abc03d0126006c088815d0d6a093409685c10b9224745b1815722a6019a128c03d0ca641f400d415d822200f40ae871904a22a8a14ac44309190a361f08369069909463f98ad482bb024c0ae812d0f8a100c040803d00364a3c99e415d807a024c329801b024605743df8251051a1f82128c03d0126006c0918111025a0f64623865302ba10143df825118d64c8c00781db204e003c36b84d284a300f404986530222006c091812d07b2311c0ae8405264612320aec093007a006c091812d052a1f12088c7c701272b64128812d0222370408882510126048c096803d1e82057469f844b20462b142018d750cc604245b5846f159a00f45508e051522343446d90150b960c342e486eb17e222ec535813f04ee1dcc4458b9882bb3d04548803d154229fc0ae8b6b22de04042678a3d256a5474535415d82ba112c01e902308de05746338acd007a2a845628ae30c720bc438c868112422d7c80a42f182ba35d41d1848e82bb3d04548803d154248ec39c83df0376442c1d18cfb16d615c42e585e30c961de42378579230e4ad4176827714d640541db88bb16ee222c29d8773072d04461288093025a04447928bb302ba2dac0818e1c82bb3c94040850b1c8104460498123025a3d040888d750e9605740848b6b062e0c647c6415d825a024c0918f41022235d43a5871915a6094401e82f1158a395c0888d75007a1a3424481db169248e40ae853885e300f498d8aa084a30c5456c8093024604b46638ad305e20c6c1288e43159a190438d8eed097e132418e87f89ddb0c6c7218acd1dda15bc5b58a7f0b924dac0b088951aea049409394eb273a1a9c8168a55075f500c658425181260c6c0968123198e00f47a083af04a247dc72bcb6b0ade04042ce42f1998e2b4c562863b007a2a843788f3f16d63dcc72b8f4101c229fc01e8aa120160bc41ef8a3d112a0dc42e185cb061e29ac5ee882310422ddc5828c370ede0d427b9c0e1007a2a841ff8b2d02be040438c85c90b860c3c51e84ab0f5229ac1d98bdd04ee208c49386d49e7f331c569863b007a2a8472b848b09123d040af81da851b0204245828d097e45ba5d9c08109160a3425f8bb29e4b46149798d749e1341bc5284eed8a26142c9b58d749c87122c3a192349c830c648134935926a29ca178c48b16d6020407e82f09c3b00f42ce94d09bef087c8578426846f08dc5794b99876e0e6a57ed3b91a8d2b869fb92888cc71b747d241b7870a09b2088c1bb036e31545b54093825a044457e8dc102222bf4096803d01262b840918ad91a7e48ec7a081b707460f7c39c8a91007a2a842e484ab19f64ad43bc8a6b14fe495c557851d25960edc5838df71732198a67dccfb1589198e1db8bc506560cb45bb8a1d13ca269c70b897114aa372410181fb2a36172c61f93a1161e2e4c11a8663087937de43f8d4b043e411a6e4cb77178a387429d41478e4e051a6e1c1ed0485)) (q (ReplayFast.packedGroup 6 0x355c3d282e688973b2c62040fd8142028c2c78b730f2a0e0407e42a180ba4e343da4299a31a094652d8a2d1f1229c207ec58f1ec63ea47f440a18f8e163c35d878f0d720a8491380a102063a1c65f8fe90a22272c40b90330c463334204826706c902862c780a11aae43646a080d30196019c27a845d1bda0c6c18240a18f8e4a6434f858f014215cc2b780e101fa04042f9844b04a24ddc14c896912d6220468a87c314ca254c53c47c38f861d624a9c3ed11f91f0eab686f111e650c447e425195922b44537877b04a1112e0308b01089612561d088168897018458086230a1a4bb44a942518c722b5c86b86f10eb224f44a18887194a33bc6ed8681088e12542e590d8814301943e3929902261a7c2c7846f11b63f9c79f906521b2205c05985cb0f4a02849b4926704a22b245688ad721ae1a043788cd484a34a6493393770f8609442258a1b8f2e1e6455c444b88961ed2128c96912d6329468a868104a22b2a225c3ed286229dc47985f91b16105c8e340a180ca3f9c86c87a50b1e205c46d846f0f8e4a6434f85590142381c4a99377063e00642478511169a0384933844b12d222046528681282e299c47e8a7a88971ecc02e844a92a734b49c48dec81434a644f68a2515922b445378a95157e3be4541877b0c720edc3d08369065a21dc4388bc5123e2c14436889d0d02422c050899d0e4a3b82150c6b90d761a7c3e3858f203a43647b188170b96355c3d487a5061e0c44107830d14362d342b985f30a22373c23788db0c461b9403f82a125820b2c17c8d27208e2b2456b81cf0de2254a693ca41147228dc5178d171a4d286e80e90d91aae1ae42c78f630f1e083c186804706220c3c40b89cb0d761a7c3e380e10a3201fc0de8249237209ac237948b24ce40b45208a39145e28ec68b8a1aa05b4b0494c85cb205a4ddc823844b00ba25a465286810bf22ada823d0471bcd40b65688ad71df25534541501d8d721aec7f48fa9061a1ae47f486bb1f52041c80e91b91fce018c2f280d91a8140762c786bb17523ddc35c8fe91f520424223878f0d3e1f1c2f98dcf0c46020c81685510b9617943d2846715e20c54960901d15922b445208a6f15ae37a43bd86f11206221c806501da03a28ac51c8a3714761e043bd8156a03b4ddc80e878127ce411e4b68cef1bd140ee3bd832ca05b041c02380d900c601842338307003208741b0826aa03b4f645338a8d0f723ff672c8f869eef3edc2ee8f769fd3163c7fe8b4c9f53163c7bd8fa5810206f47c6cbef23713dee8bf810b0aa2005c7b9c5e508cd3d8e2a99207014e005c5a693e30ae53d2e076878b0b06421a79fc595287126862ca813d0272155c0c689a09bab375456d4eb59726348e37d8d229bab37540ae8ac9258e221c552877b117a237451289ed135e3cfc2548ad11e963b6c5a986fb0dfa1dd49b78eb50a813d2e020877b11ba221c51289ed135e07cc10081fb040629648018a831e96196c3ba936f0a82385c75a4f4b90ea237451289ed135e1bbc37d8add1e56172c75187ab0fde0ed48af80449e7f2a943bd88dd110e28944f689af0cee18e4806832300362d4c37d8abf03f617347954c5b876a1dec46e88870a8214ec19285cb18b63b6a792cef7157d3bb645c8c191ded39ee9d18a829caf079c72345db863a176a725c47308ee2bd2721cf631541390654d85cd1569387655e85cd154538163e092049b83299455a851f0b9a3df26bacaa526fe3d2a69fd2c52a89343694d84d299f706f430f4cc789e617aa661caa51df615023f2caa315622af42e687e48c3f187c01e862497e32b345898ad29733147c28e8aa6801b035406880b314b22b5c56d8cc315922fc40068add17422e62006c0d101aa29643e48bcd1742111c0064bf1954a2afc2e68e0124ca2acc5f88d25088e55444814bf18d662a9455f8e010b9a2fc497f4cc381aa499477d8aa50166192c31d86f10d5e05746174c6b81ae01848e184610aaa355c56e4b3d98e6158244bc0d7071216548ce813c8fc30dbc1148b3d1961015e56884470c96015c33886730d3e1bbc380926b21ae322c49e8ca5238241d202bc44715a207cc63581f300ae2b4434f86670606225c5528dd517322ebc3f0862f0c6e17cc0e78a411986164c742885315060dbc82547e186061a7c481890510ae345462b906f14821c6486b85930fc21b942b785730a1a39ea5d7cab31c02459a44bc667042a015c55f8ad11aae225c86c8a9515663bdc4778d3d1a9a41d202bcbaf00ad330e9108593154a2e6465785f31d0a15c454180e106de4642635c3030d66192c33686ef24d61d84129893d1566215c6068c5714812fc618186b30d6a19c433681f30dde1d8449e894310ae33bc62b8caf148230347004bcd80ae1ad4338950d041a0c4c18691c32306110c2de8bcb8b823dd498f4b99954a172c2e68abf0f561f2c02b86b5066e19ba006c24b009237545528adb17321d8c00680570d6a19bc10a8b19066e1eaa006cadb0d660034481890511ba22f468a853d1d66127c83780b3148211bc38c8389173e2b4423c90d71566164c372813d0ae615bc28681af0c45003665786371c02070c0e78a41071233342c98a83027a04ec5cd836f01660384568853d045200325cccaa515b6296435980491baa2e6465786370be6073c520838916c63454489906f093e) (q (ReplayFast.packedGroup 6 0x34c203ec08f259a40fa03dc3110626506a03cc07900fa01ec0474dbf8dba1a525d1c7792ae9061e5d184cd0c1e17040c3873b1b7e2574580926ea12b1e6c3d08ab3007a2a9a83eca8d14f60b3c51c501d9466292c54b909715513ffe51b86af14513f2655a86af14993f1686c8d4117523ed69c392550b8d38de0f382429427285c5ad8a1282f307ec3bd800314160cac0bc8e369f3725d43764f958c3618640474f518f0e42527a2d1a1293905b635c816c9e4714947914f418a3e18247cd4f1b950629d46b290ac9b731acc42c8913192236e42524edf8806023a29bc321285a0edc195853726e6512a29bc53715353a2e55493bb151505a60b481d3032939b62338552881b020c2064e5f8e461ee272ec59916e537b62c18ce09b2b18749844d1b94722b445558a9d049e29ea65cc4f50a9d328680e8b009927310c51c4bdf8d421a0a3a3c54f0aa213d43a34b39807a2c462ee80de8f771de473647b98f761dac3dc4a0f97e632ba4a5c77911f323e465749478ef217346f488f997e63512478c66727d523b662b8edf1d65235e0e7858d0c6d23562fc8de4916f365454d48998f3a3f223f5c7011f2916e6161830685c71c1ca7742b396021eaa120c5cd0a3e2dfa047c00f1e8100fe3c18a130c12397201cc5250f32182467e4013840232e2008c5dd19c646fa007c03923c616e400787eb0d4e4d3c78d85ff0e4643f45fc877120f9003e008800f002600e401f913711d900fe0088013001e00fc4a58973128d00fe008800f002600fc12088f10d5a00e48f185310ef239b446a803d01be3c6c46b85ff0f063ed43cd8d1a807322dc3c6808f21a622dc2c988f90022004c0079069129616e415987eb0036283c2e680391e8a0dcc33f40398022004c00782e30072428a171c791116d0ace0078b38811f3ffc047830d1ea222dc2c988f90022004c007906912960acc1b2831507be25fc46b42b3916e164c47c80110026003c834894b061a3d4406185b911320b8c1c08f45039e0c0c02186b317be209c4128d151226227c481876120de129c4ad91b10c6a139415982e1078606a245bc00f0022004c6f648b3926e1dd4745481f8a3e32845c045b9801e004400985791bda16048f1456d80c20a4c8c344838b721112155d14f07da108c21382ab1ada18d472f86368397154c2798d408293411c7e28abc828b15b40de92a8822f0dd418182010f0a0fb46108cad12d22654110888710ea21bc1e083c319260cbc31e8b1081f71e7402185cd0a3e37a42d68ff71206241425784b3104a22f468a8483116622dc40f8e890faa072c0a480c1028a047c08b837301f53a2637a8e88a2a717e46574bbf88ae1ac42c48bbf143d03f618683110a3247dc07e405f8b1e0e2444b80d500bd450635791571d66230c45e87e9127a46c43d8906ea2771f1c55e5139957a1f1c55f43f787ce1ab44c883f707ea44d43ff8c3f07721bf47b58424a24b2e7c8bd86989877449c24486b706320c5c61d4f3b8b1a073c34f8ad114b21b041bd907f00863acc33f8ab31186172c2e6882b154a3cec08f511187023732887c4b30e5e1b42873c4610aaa015433950d5941a00f451250af8bfe17d4541803d14ed429e6a08553213b118c2f748af8b1e43642a88fe9115e45fc309856ea133173454080a114e506763538677145a163452289e7033a19fc75985cb0b9a111c86c8a72833b28b4021824b0b1a29ec35389fd130e27144618913117a20ac42e87e9120a24f418189e7039e3244779906f0ec219fc0489151044e067439284e502f61fd2841ca7b15064a6439185f90f321eca83fceed1ba519fe18186a70086073c31b8903120a215c45e8d151922129c33f8c7ea0fb1dd467e4f11973e122435a8f1103ce097c9d4507780c217ba83acf4b146d18461dd8610a0e71ff43724ff193ce3fc2836d2d5253647ca6acca35149a0dec6ac4ff1947e295c5408abd1562073c7a5804301da3fc2829c82b02393a364b488811649386697792d100f24c64972442d8086073c4128881117a04748d284a71d663a34072842d1c31412e5548779152d33ce2e68cf29df717fc5ea8b5b1f5d35be77d803d173335bc5cc8a969df33be468b938c93af275c553504788ae2b1a617c457185d40b61f68a76a03b035c2a84d6f973235ba65accb514653ea668b834e9ef716645cd48b180ea047a457cfe917de02048bf444b876e112a280c8af11621ffc029850105593cfe61083ed17632ec44b44ddb8bf229da173c10b01fb06f42b740a18b1e1f1c05080a316e603f41738ddb0bca17742c78f3f095a188c0de85730912119c2a980ab240d3cfe2c791b9169a12240578467240d3b2e44d8b6d113e22043c28ddd1d2646323d1c1cf0b1a1e8c6204ddb85ce0284051858f0f2a0e045b990d91a82254c21f846700c602ac06c4d2799aa25a44b788810fd20914128429985321e141284cd5a88650f43c28a710e3a23124a9c5730ade06f47bd42e78142028c3e3858f0f2a0e0407e804716e60b9c231846112a6350466a8b4d0ae6144469382110412019c0668dec9a4f11845ae866f1d562e843868f77019a188c6f691c500fe0c1a66ad3b122fe0824270823500fe2d743a6921e81fb163c05087950702028c07e82e71fd2254c6a08bb79f4a45fa4a9cd570f4a4fc23e1cc41176e422a173c0a121b2) (ReplayFast.packedGroup 6 0x3082921c0d3032615428e1c3030d5e095a7d9c48b095a46e272ec9c328e6468486c49b18b9a2afc2988a6f148216242e58e5d0d720e1c5b9830d008e26c42e1930b0912470a4d8c60f0c2615a477e89b1011d39761868b6296d71ae472e4b639ade11ec559491d94de14c42c38b6b0712303434f86b90d6a29640248ac902ba1de45b18b271a2a287c6368ad70dde24725b5c58714de14c40238a4111ae240c4808905110e237442b88bd1a2a490c564815d258e1de450f8ed51d6636a429d8ad70a6a296437789ef16d607cc35c83871f65490e53786b511da2964049838704261c3413a82e5060d23b618186b318da1bbc4764e238d660c0c559851d0bea173484d8901120a233c68a875f18da1bbc38c859f061e2a5471185ad09561b1c3728ad68aeb2b442ba8aa5240b006c5d7cbaf2263173455f457595662b44353838b0b2a1e540138ac90ef644c4568863908f21604223849f117622e45de8c190aea3d4455f51319566205c2a78abf1c02172c82dce611ded413e31c851f0f321e044374d0799fe167c5458ac91c46341c7334cff95821de467f4d078ec6341a5d5c01b0b962734502898f15322a6c54e863915460c3c3e38f5b150a2a943918bed0f0237944b591c71a2a071c0e68baa9eb71f1c2fc8aa49e571de446e85cd1a89051e3c4814693ff27fc3e78a6e9b831f1c53749ff8ca627fc2fc830f14c527fe329830f13fd341e3c08cfe93ff298c3cc89fe87b3194c2e585e9061e1f1c1ec8a5f14c629bc3cc85f913ff32bc47f8b6d184231321ecc9ff0ca617a43e387a5061e172c1ec8e6f1a0e370451a92050b12073c3b9863111fe2db418a8f2a9b83194c2e585e9061e1e944ff83d90f8e39bc683877d0a3e283c1a48dc10a761aec8984f2b9842416a737cabf1482397e6e48f8e9a0f17e451a85890186341c55b86b91b9214f42238ed50cda2ad26e4cb771202235a683c5f913aa28344cb86050c061c8c0618377039e162446b86a717ea240c482845310ea345475f913c87b327fc1ec86530bd21f1c2e5824b0716164c5c48dcd1e261a7c683916f1cbe17e44cb8a0d13aa2adc391858708ae1e0431c8edd0dfa1bec8868b0b110e372272fc77d157e2b440ae851f1a8a161c31c8bfd129e080c70bc6fb1615341e3298d071baa240c6574d078d3e341c4cb8a0d13aa2adc55a87230b0e1e0422b86391dba3fbc37e86fb110e23746e4cca51e562d4c0ec8d6a9a0f1df43cc8fab19fe1e0418a935e99ff23e456049ff87b2194c2f487c70b962734502898f15322a943cc85f913fe0e2c2c98b891b9a3c4c34f8a9b153a18e43c0872317da471c3d981c7039a25ac68a8bab9d5e44f24ffc653153217a43e38aa50b9627fc2fc936093ff194c54c88ff16da2e04a1343d98ca617a43e3830f0b9638045cc83d924b64d7446489ff152e28c4670942693ff380490289ff1efa28ca4ffc9ff12da33bc84d49ff942e0fb418a905a9193297c5158a61049e31321ecc6530bd21f1c700830f0b960f645318a6114de22fc5c08c4c87b3194c2f487c71c02172c1ec831513fe232454b8aa5117e26ca464c6b90ca617a43e38d651c021e942e588c9175610ce5538fab08652eae3be8d25120623fc44388dd16da287c6a8890f1eb523266b28a7714ea2a0c4648d2493ff0c541ec86530bd21f1c2e58bab1c0227fc8b38ab714f648cc5684bab9c02480454e49ffa4c61b147008aa715661e7496148c997a233fa1ecc31507b1207639190ac87b3194c2f487c71c02172c1ec8a9914e62a5c55288bf17010f6632985e90f8e38043d285cb07b229dc53a8a7d1cde420c78d86b90e321b9434a85af89d61ff21ecc6530b9617a43e3877d1c021e941ec8aa7157e413c5bb8d51088e22fc1f6904f16ee309c72f8ab70d7219b45918ab487b3194c2e585e90f8e044c70083d9240d10ce5c08ab287b31df432985e90f8e35945cc8e010b96233c1ec899313a22acc1b487991e7e23447fb85ad195a027c0d080f90876078440e43d9872a194c2e585e90f8e2e645bb877d1aa2111c2bd936f140e2eac4678d651c021e9418784330f32289456b88c90782341c2d7831b07b2054441987dd09b2385c2f58ac900c22c6a1ecc3d918e627fa683c57b09b610bc61f846b097213f4683909a919328944f6836916ee1df429f8bc51b92016456481f30d762d72219cb770af64dbc503877d1aa2233c4688ff70b5a10cc26d862f12062204602905d0aba054423a88c8a46739bc5c0505b94ee296c516851f1ef9370682d8dc1146d416e919905b128e298a82dc45720b648ce47c8a34a0b7030c0e7905b0a79481e4808caea40b298c7be8a34a4070ffc1fe808ea4032a6454b8b9927e625f46398c2aa3f71d047ca51f3927e18ba8f6c8d71455479e8758a60a3c7154479691d3819a01e28e7cad1150629646a68a94a39b006c56c51bf88c219c2740c6431d0146be8ed807f1df906be0d78194828b15cc0a2856e85cf0b9c2b951a38cde19b410a846300cd4676520871d1475464e04782432855461625692a8a2f71ce47cd8988a253020c39d91289b7f13b43fe8dbea2e724fc3ae516f959217e455a5163a196266a8b0c51f1579457e8fb91558d2a53ac7b35137a3ee1a74698841ea1a71a5c945874c81fb0c4c07e831125d5428e2e68a76a07f381c3d94d31837e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x408c9bb8b6f0426009c05b812b1d920d025b7c02f0ece41c47849115189d18361c495848a370d7c1c48b630f5a0c3c35a934f06224fcc811937f224a11bc28d85f31c022c648ac92388a371da43b187651bba25a44b58c051a2a15745568a4b0e3a25e21afcb630f5a0c3c01787690ec61d9492d8b6f1df217fc5ea896912da25bc6028cef0fd20d7c78a855d2186430471a834708de4dcc35a8699043e4e3c6568a2d0c1a073c6aa851aa71f0d9c7bd537396c62dbc187925b0bfe1da43b187650f5a3be45ea8969180a1574440847920f9499638c8b9e96df29d41878a8716c60fcc519925b0f5a00bc3b28b6f00364a9c7008aa712da17346778cb496df0c3c54383f30d6a2dbc556870116ba20343368e23ab1a4a6c6e34b6f86e2073c3b187650e3a4154786896f043e1fa48d8842714960be41c38b6e96c70c349b986b5005e1f1c9328b6307120c449bf8a59224a388c55f8bcd271b10fc91c537f8426024c5d087a727d54dce00d802f0f8e2ebc56852ff9c024bfa9b5c31323ee4492053d1dd002e029c9f2938aa6c31d9c3b286f504fe1b4a9aec45f00f14d66338843f16914d3e386953a93f711bc8f8490f8f8e4c323bfc21f1e8d00be0178aa5277a2a82017c9fb154200bc54f871d121e25ac68a877f0d6a1ae454d88b71ad229223bfc90f12d63454550802f153e1c743bf8a9b116e4d4a3bfcaa113f61dfc487896d19de00bc9a78bab1462073c3d6858d11ae467c31a85cb0be617e454c85c30b8202c4982915ea69f2a84487896b1a2a00bc54f871d264725e4524477f952e17fc4fd877f285a297c487896d19de25ac68a8969180a2204550802f153e1c744c78a05139a1da43b1876527e626047c1855d0c6a11bc0e38699135a087c3598a49224e2e54539477f952e243c4b68cef12d634544b38927154200bc54f871d13f6263c50289cd0ed21d9c3b28321061e2a142ff93f313023e0c31a81c7135a1ab43598a9b0efe29243ef809305061bbc369490f954200bc54f871d0ec601744878a850ca63d6e2fc8a9893f72a8c55087c7154a2a8c54e89fb1492006c9918a9893f727ec7ad533791ae073c2d086349eb72a7454d86a1005e22dc9cc92a1285a0c3c54287630f8e4cf455249fb805e4cdc888857900362a6454f87690ec62a8c3e38f5b154a243c4b48c0523d21aec00d8a99153a028c51881cf13f54cde99b930d005e2a7c9a7931d86922a74518801b1532073c98e89fb8bf227ea9a7d337261a29cc35d8a9d07162e2454b84790d760e2c5c48a97005e1da43b18dcd0af21f1c9cc92f915494cde35d8387016e084c6e68047266e04ac1a0533795463b26004870b180d00be0178aa28e1f0c3c189916b088201e2260c6bb008e02da077c6eb2b1a25648d583d91ec100be3e38aa501de1d8c3879331153650b4356830f150a130454c802f28d64cdc764834927e61c645d5931f149100be2608a990f8e2a94077870f266250b41878a8515361ab43b186ef0f4a4cf438c802f149231b449c8b6d1bca17cc9a5d12b266b0c4499a402f8e120c3c35c93f906221a5414d86ed0626110c017533d99b2017299bc30f150a1f1c552946b0b963b2438c805d263e25b45248cef0d72235c84f8b731462164c54b4ec9963251cc7649335862601e298fd06f19ae0172260c0ef0e1e4cc498f84c0a6631ad48118b5d0e020c3c8d5866d0f564c141ec8f9289833d6c3e38aa50ec62a6ca1686ad061e00245428de512d625b468a8cef0c5e172c3d586ef0ec21d6439484c0a63f3d6c077870f0f8e2a944c78a05139a1da43b1876506924fcc5d58a490606114435a8a9b285a0c3c1868a8526fe3774539896712d625bc1b78cad119e34543f48225186a312c604875f0ec21ca437d861515e51146606845128592eae35c80a28e1f1f1c55287670ec61d9400d8a9d15321c8c3538f5b26461ecc5f68a4912d625b468a8cef18fe1d6437784c10af20d24013942d175651aa260c98f140a273431786351cfa174438740ef9546130400d8a99153a03bca16931f14921f1c55293238d561d8c3b28f5b06061c8ca1d531f8e0e1aec336866f2046117c10491f881df2a8c260801b15322a7426c898f140a27343b487670eca0c3c542830d14e64ee43e38aa50bf2379c4b4896712d625bc65288cf1a2a30d435387231ab61d7c1568bed1afe11cc89a8c3f038e42440778b0ea06f40dc46b531d8f8e2a92260caa30e0e130435a866d09d2117c81183c923f1130638380630ec61d94a16830f150a4c7427584c50982131c3d58a990f8e0ed47ad8aa51bca0f9c4b3888b072e09dc8c3873d256a023a98ec707061e0194188916a9d9f1ad476753158ed21d941cc85b71123233444852fd8ec61d9c67351f9863a01e23fcc5590ff10dfe1bf91f8a5a700647234aff8c961b1496992fd064219b42318add25da17747db8aff1ec14bf697e93078cda19bc2318461042208240338079019a15442f38adca5fb192c36292d2a5db19b4337958d12b24bae6e3850f0dcd4b9656486c506360c7403c84610cda4b4e9358adca5a30c6c73c831d08c201e2961c9091cf13d1e94586991c8e4b747a352ad9dee4aae602890312f94a3e35087250eb11036040840c889f1f4c22787d4a5132ccc658525fa0420d3a92ac6e70a1e1baa929c6e70dda13b426852519c36) (ReplayFast.packedGroup 6 0x1f7211fc02f0ef2015ca16830f267e02dc825859f142e25b46778e4112f902de02b802f0ef202dc564942d25420c3c99f8a8b0ec6161c11f8451156a22fc2e585d70bb215fc6f2896b12da25bc68a8cef0fd218d40e78a37181a0c345d5869f14f2293c9db876106de19ee88c89788aff015c950802f0ef250b4187933f151628444ec899b0ec61d942f986030c0a15fc2e191350f6a04fc4b3896b1116345433d8398917f00bc3bc80570ec650b4950830f151602dc564858708a22ad411f933f0eca14a42f9857f0f6a25ac4b68d1519de25e446b8a4f175628da2bfc7191dae0c441898fa7099e01e2294ce2f1bc9114646a85f90b9a38ba11fc01b156a45bc7208d06816f14a402bc057261a1f1c017877d00ae15fc4b58d1508a202dc45f823f1456164c013890f92f2290a2bfc451016e00bc3be8057117e08fc515859314de1d8c3b2857f0f6a2e6c1f689a888a302dc017877d00ae22fc11f8a2b0b26009c537930d1e3a3c7c35a8450917f00bc3be805714de4c344b7857f0d6a22fc38c8f1d119336d499848bf805e1df402b8a6f12de1d8c3b287b30bf2298c06f94348aff00bc3be87630eca006c78f914d14c508fe3f4857f005e1df402b8a6f016e4c3411f85f30bf2298c06f801b117e1ad45219023233e4bd42e085c32536325c058915e8aff162c017423f805e1df402b8a6f0ec608fc53180df18d251e211fc02f0b9a015c017877d14de1d8c0e7863111fe2db44ff9478816f015c986802f0efa1d8c53080b7145615fc11f8a4310e61f1c53781cf121e1fa48d883e711922972487c90b12de18c4a3c85cd0ca6298a45fca6f01be297418183e71de521ce5308e150bfe00f453745179da626ca11fc02f0efa015c53080b7145615fc98687630eca1f1c53781cf049e17fc52d823f00363c7c5318cf30f6502de02b930d005e1df43e38a6f016e00bc3be8a610036298c3048a670ed21d949be40b7805e1df402b8a6f016e290c1c586bb14c24c343b487630eca3c4c2bc85ff047e296c6138969117e30142e585cd0aba298c23780df173e33e4811874d25d2145a11fc7690ec6449c18a846f182e51e205bc02f0efa015c53087690ec61d9412580b714b64fcc359887314de17fc67e8a670d6a3d1c11f93a91cf20c0c21f86950e3250ea439c057121d02de017877d00ae4c346e08057005e1df453086b30ece02dc533801b1e3e3d0453140b7805e1df402b8a6104961ad47a3821f0bfe1d9482140a788de499202bc057014e02dc7648873070e084c78980931a062d2427a843f0d2a166479d87c902561ce48c4871490e7015c01780b715621da42be905f007a2b7406f8a93014e3b2428d876324ee0c34540912510e627da82fcec9005e015c05b8ab10afa029c28d87690ec62af470e85f512fa240c602855d08de0c348924ec980ae02dc7648ab09ea32ee452b4ec9805e006c55e8acf1c3a2d8e2fa9166816f029c02b8c0d008e3b245b18a57070e0c3405b4b63959e1a9c00d8c0d147e2d8c42d8cef1c3a235a764c057014e30340238f3b14ae3b247a7c03d0f913cee1c38213012609d41618f3a9d9300bc02b80a7181a28fc2c58e1d11ae240c4828857117a34544764e2d8d66295a053c0a700ae1a7c35a8acf0d76295c5b18853160a0c3402b830f12652d8e51f837b008632441148f06814f00bc02b86b500362af456780a7156215f423c8b63180a240c70e897c96c7006c55e8f51159d029e02b80a7061a2a041da86bb14ae1ad45678e2d22f1029e18786bb00ae1ad4053830d15aa295c5678a812382248c69e8932814f0e242c98057005e029c5b188f191e240ba5b1c5930d761ad400d8acf0ce6563446d830d0ade17cc70e893306bf340465740a78cca4c141889329275e10fc2b9856f02022d940474057861e0d7c5b1869f0d6a1aec02b801b00920e242c987c7061a029c7648f611e9e331c25f4f4f81a23d3a764c7011df20ed400494091d9213149944ec98ec61d9437286eb0e3209dc150896712d6222c68a839721692d8e186835f0a3630340238b631d924d3c9b58f3b8426417a764c35f181a1f1c023830f2046006c5dc80a696c70e1c02b835f0a362d8c9b5801a96c70d7c02b851b061e408c3e3838726d6029a306c6b3263d029e017876320e242ec9bb80a70b9a18320ceca7b033a29da28dc0192b21015e188878f00ad0b9e04380e901ca392a053c7ad1df22d8a02bc35f0d6a006c35d869f061e0c3418980790f8e1e3402b8ef9014e3b2428d85cb16c61fcc1734b63805e1d9c3b1876526ee35cc4b4896b12da329468a8cef1e1232bc5b18cb11bb53b2600483370f4e355228dd50b0681029e3b387630eca02cc19c80a71ec2146c9bb8d7301c225a44b58573194a34542378d598d023c226aac45f0ce52dbe7d58de296c700bc3b1876514a22934410c5f91ccd1836544931f1499015e35d86b51482296455f80571e75146e1a487670ec61d949bb851b0be615bc237860d104e208448f8b6d0d024f646b9460d8bf2356228dd377005e0d243b1876527ce25a44b588251a2a356478485cd1ccd0d7e1868b630f5a0c3c77c802f0ed21d9428d801b254e38044b4896d11023014677835f0d764fcca0a94ad195e17345268d4d156d0d7e5b187ad0eca0c3c77c92a712d634544b48ca5003638041af83890c1a)) (q (ReplayFast.packedGroup 6 0x84c0f9919f00f2122c051821f04761a4c12f8dcd0ad223242bc87c70ab20c7405892c11df2076c3008b77178a44542288d791eb6349a228d13708a228d4531895714ed114628f85cd08a21e14a79513795122a145178f8f14b944565e4957b1529180643f889d04a203dc1228600a193486c97450bb8bf241e63c08e66a0bf0c3418991f722f9412e3c6917ca08712cc8d350378b1a28ba815ca670f0e298280ec77b11513ff623c902b18553f0e55b851f15393e9e55a851f15353d06526851f14913cbe518851f14693ca62b7857312a606f48bf8552926f1dd42928a4d146a29dc49b8ab69e4329d42928a769da72acc2928abe9d93161c40f4e898b0e115c40f4e7b94b6291453990971459390e77c8a871466298453a8ffd184138ce54a8e7b148138865548e8b0a4a2ad240fc5cd103d385655a8a4d14c628d47608a989b8f297c5248a85146225c45e38f889b83298c28f8a5e9a7340745304d0787ce2a22679ca63142e2982670ca5324fa292a663c5c70b86143469684d284a309445414c979e422992634ca43148e28a4aaf8a48989b1dbc3c29024989346dc54787a115712ece5d98aa4982f29f45c08ab893b7276c2cc4c1394b629e452282010ef60caa5a7ca6f1456298c52e8a6114b618249d1492d92d634544968a5b062e0c648fb890f13ff1ae4576492d92de1fa44b68cef14de297c0178983138227e43c281a5175628ac07b81cf0b120aaa474d01314ba23a41f68c4c91d31abc3788c8b202629ac3cb893b124e33d4255894319de24e45b687b9223e17cc3c1878514c2296c2fc8a631e5217042e591ec9123287c52f470f87e23182054c4571461015e5459141148d00be017877d00ae29ac18680a88b3b0f9c46a8e591de50a6e3f388d68153015c95f8ad9025a0a6c054859d174219cc66387aa8b3b015c56c92bf01522e8414d802f0efa29ac004831106264d74339457f839e0dc481b42e7914633bc46b40a980ae00bc95f8ad90efa29ac14d82e7061e02a2173c0610e023d6414fc3110e1d06de2fa8ce0815300bc02b92bf15b21df4535829b07a60c4c14f857f15a622445488667025a2aec18880790152024c35b93590dde44b4474859d028a38ca054c02f0efa015c535829b15b20f4c189831100f24afc14f857f15a622445488667147a29fc56682e7203219c40db86ef087e1ef462480a885cf1a7c1734667870a4faa173c057025a390c4f289a7143a1d9c3b1837111ae240c4408ca518be35fc1738680836f015c01792bf0efa29ac14d8313053e15fc3338891152201840968abb203219c437788e90be617d43e28aaf20f24bcc0db8bef219106de0db81ef2a9523a60178057025a390c55d89e5134e28743b487671c563f0a448c7190e362b34333c6b726b21a5214fc0570f96015c14f8719005e295495f877d14d60a6c189812d1c862aec1878a91062201e433388ff1272295418186b312fa32bc3b08aaf0be61bbc3e2866f25e644dc360466780ae00bc53f836f025a2aec3b18b05183252e46a5821f0d3a11bc2448587155e17d47d7429f80ae00bc53f8a5506de1df45358313025a390c55d87670ec61acc4bc8419127a250c5578881194a33bc6588caf159a17cc1878a910622317c8fb8d38853700bc3be805714d64afc2bf803d15760a7c557829b1c86084c52a841992fa0d7e49f8978853f015c017877d14d60a7c186802f00ae1df453592bf0426295456686a905361064548876714fe32c44918d3d29710a7e02b92bf005e1df4535820d05362b642bf803d08322a441098a5503e61d8c186831306660cdc19d8a7f00f247dc8c1869f0cd2199c22287ab009213ac2f583e106de25e40c6893d10ae2204609835111d228f214dc057257e00bc3be8a6b041a1c6414d8ad30e362b3414f835f246a22449158aae912300bc02b8719257e15fc14d8ad30e362b3414f877d14d60d7c2c3820d246a11bc01e8e4315761da43b185f5255615721afc057005e1df4a22430b8d8e1d8214fc057005e1df4535829f061a29fa14fc02f00ae1df453592bf0426295438c829b15a61c6c566857f060601fc04187210e3e00f47218abb08322a4410689e5134e28743b183e106de0a7c59f841f0d3e1a742378237069e088418588a1120a312c779897d1dc22abc04b91f6861700bc02b85870efa29ac95f821314aa0c0c38c829b15a615fc01e8e431576106454889e5134e28743b487651a2a244c3b08e89093e1bcc36386c9089238ec1ce88910b6908de1f088831102345444f876118961bcc11b429f805e015c3be8a6b257e084c52a8719053615fc1b782150616083420c829f007a390c54887630f8a0bdc2f9821f06be352a14dc05715b215fc01e802f08322a443be8a6b257e084c52a820d042a07cc3b287012b1a1b9c13b89750536020c1818dc70cda1a7c1868a7f06de43a41da8f6109d61ff44c48acd1c4252e245fc8cf240d15fe02b87ca8833015c017877d169d08fe466892c816f4da42b6850f1b8d015e017805725421de405b87c7159102de02b92a1005e1de411f942d061e4cfc3b280b720961da42be8981151628444ec899b0ec649d45ea852912d2259c4b5896d12de175c2ec8c051116345467787e91f4618d40e391350afe0ee420c8c610e5630b22bfc7630eca0e641cb8f2f02a620c441987d704f6) (ReplayFast.packedGroup 6 0x15e42ca878d179229040e78b1115a20c6c72f4b11807a0c3c2ee825314461bbc37889210f562b2467791ab079a18d423185f32789286e3b58773143600f493d92c1061e194c58885311d1215e42c785950f1a39bc74b879717922b446fa85f304a61704594862b0dde4bbc5d4820b28653a5e56b8a3b155a2b2c9bb85ff0d4e359c7f74e89943600f493d92c116220c3c74486530a9e3edc223923f0166056c7b78e911d2e02841c58f130aea1e5c5618aad1d37554c5654e979d121dc43b28e971586294c10086af0cc20dd474d4e979d121d943cb8a5915920dd437882010d5e3a6c95d4e9188c62e848d64e8994d21e5c5374e6f943600f4960865324f62c441879495143600f4960865324f60c6c588878d1cbf0c7403c8e41087e4bbc94e8f752309390603c803d17d245542218fb49437286c3e38a0e9c1b18d46398c8c9b3b1acc18186f122921d22507ca0f15a9286e50d8ad70f3a2afa58ec93d1a2a22046ce8b1c98b708a46eb4bfd8f32399a58ec8df120a14fc31b80b320ad23e67068c09005e23e42e585cd1c82298c526902d0b0e115c82c8201060626541da8c5b0f5624f474848f998122c7453b8ddb11f229e258ecb1d156a45bc7d58b80963b39cc72f8bfd14c62e0458e8d449cbf3a245264bfd84020c0c6e783c30b0e115c62d8b85103e2ff449e8021017a27545068eb50ec138366048a6f0fe629645418aa5135e27b4512815d159237541b583030b0e080449e8b8517fa1d8406280bd1d69375e3c487232491373e1f689949b3f3f6c32e4c37869200bc61b853b015228da67cc1f3132931266249453145531261bb837b14852f760178aa5153a1e049a64b139f0e217c5144afd81ee444c52d495792ae2374570ca3f186e2a8a507c79d1579255e481892d91ae28fa464ca3f150229b4551951d1525230639f8741011d126651f8a6d15464e4c2c480c3093122464488a648fe744c455245fd94764f3451c45db9716216a235ca31147628d452085cd0f3a42ea0edc0e90e0203bc35a81db003611ac3e3878d09ff12dc25fc70111b61fac7fd86e4896f15bc2b981bd1b9e188c28686e488d7076c077830f0f8e1e343f9830d0ade15cc18990d083b703bc35a87010b1e1f1c0ed90d91ec6272c18784be83b71ad42308fe9015e41a418b81f102161bac373807f248103be38080e916ba03bc0d3858f0f2a0ccc0f58dd70bb63edc97641a78e0219b45ae9023260a0c3c7c940ef8e0219b45ae846108be1104811830f01dd03a605086bb0146076c0748047034e23243808b5d0cda117c22080ee834f02840ed86bb014633e405086bb0146076c00d80e9008e2324300842b0bfa0d240d38f2f0a3e37044cb89d5141a030c353871b039e0ddc24c85d70bb211ac4138877120a2f74659863501c207cc2f98ea50ce111ae38d86a70a3e1dbc3b986411a2a247c49588c10f3e2c4c23b8c3f08d63a5c0ef84b68933073c46b8bf51206241441288c10932047a0d3c6bb014602841a481db0036011c46485fd0c0200bc0d3892d09fe2bf451a492da012298c2e686a723da14ec48284471a2a367a27fc0c306ee150438d86a7088e19c433681f30dde1d6449e88751965069e5bb890111c620ac46f8d150d76028c050834903b6006c02388c90bfa1804496899713aa283451a8a630e362f740e786a711ae31fc31a8f7f1182176427f81a7226924b60ed86bb0146011c4648b77120217348f680a10036283a464c30d1771180651c8ab7153a3f0c30085cd1b9103a60748451862e0c6403c40e9925a02840ed801b0d76028c6be8451119201e40748a77145a296c84c8e5e9193028443cc6bb245d03a635d80a303b635f407b892d08a2028400d8097204617f407481f3169103a61a480e9119221e43b7878917161802464cc49069200bc4ab889f01d221c443c8b8b226e0f8457088c90c82370443640e9805e03a24abc02f10ea03a607489569afb1aec05180471771114635d80a3014235e40ed845103e62d7467cd31d153d2bf6050801b0a3e17343ce860121762bf25a0c5f91af9283e2e68afd0bf2283a57ec7c71cdd17f6a808a3b157217f4534492d81421aec18e922f00f1180651c8ab72416299a277ca9d21de2a7a0edc0a103b60c74277919f00f113be0ed87c7061e028435d83d9014600642448695062a1a6467c860126621c0422f84ef1c1a13e2300d0c90e9a020469541db8d76028c05081db0d322e7c67c91271682011c8118f3b219215dc69683bb815e01e20edc0a10d76028c2448b4903e6084c0ed848b1a3a011c8d78367070211448118719005e0d2430089571966297452d83e101d200f4abd892d15f503a66598a5d14b60f840e78a630b9a0eec31b85fb01d242444854957945a28ac7748a2e8777312401793c1039e32cc6e089f91382297452d8a6314d2173431b857f1206240448583b90776237446787e90a76109c6b68453208644d42fb85ac8c030d2443c882917d62f1444e8cef171611443008a01139229c45179137039e00f41558a948c03114438c87c70c0123266248bc5113a0edc5ba899d10f220a45f58b8b10e2222443a802f1f0e26542118397137228d47978a3b05fa0c040e682850b9a39a42fb8f188c032f1444e887116da3be4abd8afb04a111460178a5f150a0edc8dd8afc83b7028435d84891692))) (q (q (ReplayFast.packedGroup 6 0xc76177931318122c4438e8785143e0c720a1c0ad01b2006c0b18bab1812012401e80df1df2164c0178a1b15ae2a3c5618a7d14a62a7c1b78785263e161c22b8f0528b61ca43958bbd16ee222c1c485090286150405990450279050e54789a31432278450d87750a42148c32d86610dde1bf437d81f70f561f5c1da81431bf5058e06c803d01be286c6b28ef9063e18940b192810ff225a4443851b0a3a0ef4556451b916e2a6c35684c2877b14745bc4163943600f406c80df063e189477c8d650b3e2f3459480d90036146c18f8a1b007a037c312859f1aca3be45e68b110d724fcc0178be1133627645088a9b1a7e2aa493a8efb0a2e25a44b387110a5211bc23880f501e6221c44586490bb2175c7b383bd112202049fe85090626058a5f0cef91aca00bc31d8e1b0ff12f369f9802f13c228644d18a8f158629f454f9381155a17fc77d845712d2259c388852908e22374602888b0bb2175c2a085611e7a3742594ca8528a22a2a588ca7928a229ca312cd6515ae35bc347431f815a036400d851b071600f406f937f0c4a0c7c05885c711d2331a347c02f258e2ca228dc03d1aca036400d80df005e286c77c8b110d1e1ad45df81a50a3645f418992390886121c5e54bbf951e291c38e9055171b335c4bc468f9df235943478a8f1516447c523468f981235943478d651aea3be43fc8b8d12d214bc5294b8d98121fe488f896b12de29f468a87e906de0c0c8a1931e962300f46b280d9005e286c56b8a591ade1acc5888b29959205749254b11807a037c6b292f700361ad45e6851b260a45f42e0851125b91fe682a93808d3726c448e468fa58a0c7698f8a4e815b036400d831d015a00f400b807a8ceb2a9433a8ad6815b0c7405680b10b8d134e8558dc7069234a422b914118d1093e1c08f12815b00f406c80df0d1e558418e8017003612ac474950909a6143428585c3015a15dc58886b90d3608ec77c8d650ff24c9c1da87ab0dde127456f824f153d2c46a2d88e10ede1e0c69c47f981b2006c01e80df14363be46b2932728b61fe435c869b043e17fc4b9cafd1a4d23a627683048d1f0c7406c801b007a037c18c83130162171c2e18cc71d56018c767467594822b245df8a5889872a94539930f1abd0c7606c801b063a130c33a80190d6a07ac5a446758d6a01e47ba85c1230a12b4244861e8c4b1ad400c922e89870c742618bb50f5606142e3450980c62ed4a3544c3863a036401e80df26890cfe04a85090b81093e5568a3b049e29f218ec03d01b2006c18e815709860cfc3d580df00f6354a18ec33f0f560ed401e80d90036037c35c86b5063a1894ab0945b189255b43b6876f204a371c3788d868c4b0cfc06c801b007a189218ec33f0f1a036400d86b50d721a7c01e831d0c4b51ac261807a867f036400d803d0dde13b40ab869f0d721ad43898bb50f1e1e347de831d81b2006c01e80df005e5584a2d876f189a409473d8dc70f060d2469c845725760c5c48a8bbd23ee33bc49d856f0be631a46378ea682af055c96a8d0c8587122434a41578a1e1d34a84807f2599036601e8a1b0a62177406c8157102e43645f485790b2a1e349c384ab067e1eac37782c317421c3406b93c50be61884974906d063a2b5c5e4825315a10c769bb90ff12ce25b44938cef1d4e43d464942c38bba03640ab8be9270e0cfc3d584ed102e16541618f6f063a2c42161c157102e165402380d90f1a177419f87ab17d24e1c2768713058e1e4416182750dde12ac2bc90d9007a5174188830d1c82359477c8eb91c1e2b7c74b433f82ae205c2ca80d917d21e343d3815f0cea0ce42ee93871ede2c446a9831da07a52c20afc18f058a0cfc1ea415781b217748fa923f1f6e35042ca878d0f22057c2318157030a1e4a0abc03d0bba48fc0ab926308c2011c09f91f50f562e843358159068225cc949831703de09c47078d9126ee36920afc0d90bba48fc5d48f750d1e17020abc5dd08c2118c723879303de05644b940d98bba0c3c01e8a1b01b229a456b81570b2a153c7db80b301a63a44561877b02be0284529837504020c5453e9431171a3c120afc0d90bba055c2ca854f1f6e034c7488ac3007a2b5c5568e9b0bba055c2ca854f247e057c7db80cb007a0c6c03c9319062a10fc310918525d24b3a0abc0d9007a2b5c1878a1b02ae54042bc858f155a17fc31a88ff16da0c54a1e41578bba525206cc30f0bba00f4474858f0b2a055c5f4862b1ede188481e862522160c7406c90bf00c20ecc18d829c9623036485f94fa82af23a43c685950b1e15e458885dd061e00f450d8447247e056c0af8e91175217042f986210c3e4ba428886951ac243fc4b68cef2526324c0ab8e3891d32c442ee830f072a00f450d854f088e48fc0ad8e91165223a418a929917c202845d485c10be643fc4b48ca524f2055e3bd86ad02ad2f8694c8eb90ef61bc46628d2f07da40345f08d7291d31c7453288e9148602849494b298bba153c91f815b1d22057c0e88fb7061e3dbc0b08b110e3a0e5401e8a1b06364c6470c85f3235210fc18a86ef230a1a7c3c786b9009204ec0708b29148623a45324b29965229146c5c7851e7d2ca638e83032026362c3c28a7896230c3c2ee803d14de2c442a78fb7247e056c7b78e9115922ca46ce8a58965302841c58f130ae92c4601e85dd0a62) (ReplayFast.packedGroup 6 0x34c1c189a089932f3438084c195622b3c55e8a5720fe28fa057cbcd205e1c0c260858f13963fa423080af20d200ec0f887fd09921bb2260c701205e2f3409784c10b2a034c0248539027a1e3c968933a8a731c048178bcd09821654069919a89832ac449b8cec821f02bc08741b78b0606da189c0d30b2a04d20c5cc2b2b3d04be187830d183a2f34382902f03160e1c5dc82130982373435d8d7d025e04940958341286e19c40c293050a721c643a0873f0dae198a0c5c311062601e41868bcd205e1c040c580d708c2154c2bc85950b1e3fc20c5cbcd205e1c0466283890092062c186830f27e6012406885e911e2331c0e18acf126634043f24cc7832a493c09948f1861a0c3c997418b871240bc0688593171204f40c588f0998b1c045e6830f061a46d40cec19d14ae2a4c5678a3f12660f849ad4ca7956217d455e46098c120fb453a4c6f8d5231b2634ca8d156e294451c83030b3931562fc8a4c989b17e451a4c1d8e021f225f0d3570e592f363808f4e9797133439d8f9b25152de62669128915f4a2c8d740cd8e0240bc06691cd0bbe165456c40cd807a1c045bc8f550e0a40bc5f091a117962f342bc940f0aa2153c9a088db019a4e742f98bdb115e01e457f9263062e4f4c4b4888126ea4caa5f0c70123992f36380870523422f8456c8bcd0b1e329c7cb4bcd959e00f456e803d0e4649dc5e64be18e0a2de45e591a1007a1c04817808315b2123c4578add24ee2b3caa08bcd9562392487e8e28915f163c92688af062e4e2a0acc15900f12f2e26784611e892bfe57f8a6e96f32f2c329902f02b61c145bc4bcb8e022b625bcd1a10b8e2d262678b29863647e258fc95d22f52c5691b923496231c2c23185e509f1058e081838302c5280e27487928bbf034c2ef855093b7012402f90389353040c7f448e99e4e25a2422cba91386395437240138c720dac35280128ff31e64928468f87a60862312c595001a17747db80d30565178e077800c8b93006424491248a5f164c577852386320c5c8fb41bf837e2cfa290c5cd08ae1ac460e451b8b26009c00d80df02ae061c4f7808e89a702843e4407b801a01ea241c0d5134902b635c838101590c761f68a6e830342bc53a4157801a3d3a0a1c59507163c4a06fc5930202424a06cc6b907020c5c02380ada00613c415f821c80f700f456e400d81b202b458c800d02ae01ec1e880df041e0e1c1a0831323b9037e06c815700f6003401e80df14360c74186814303021e342b8856f112a315218ec00d01b2055c03d831d1b06055c06c8a1b007a037c18e800d028700f46b28d75028619d218ec15700f6036400d82e78622417a0c0c0d902ae01ec006803d01be286c2f9830d0cea33544b68cef06920c747534157815a17842f18b1901b2006c01e80df0d6a1c34336820b02ae12b47b3843f1815055e01e8157087e53dc7b341579a1a01e405885c880f7003405685cb01b201ec0ab803d10fa2a945208a6f02ba15e4a404157801a00f406c80df2ac2055c54794511509055e056800d007a036406f95610b960f9c0ab945114620b9c6a3415794762a7c4bf8a6880f7003401e80d901be5584a2d876d09a500360568b190302036400d8311007a0c4c03d815724ba00342c991f7090615ba006c0d9003602b458c818102ae0c3401e80df143635940068625028635d20abc6b5269d050e01e8d651df2167c1de851d063a2f32006c0d9015a2c640c083d1007a037c2f1801b00f6172c0a1830d02ae0d0400694f71aca4fcc77c8a1b0d724dfc7b3862508de148c77d83bd95525144556400d9aca4fcc059802f143617cc31092e9001a1ae49bf86950c4a11bc2919443163e25a4554852f155900362f98d65143600342918fab2885055e0c080ad16320c4c18681430bc6083c19d8049134a164c81a8143015a178406c801b007a037c3c68157204e45142e481ad13b5060605685e31632172c06c801b007a037c50d81810a420ef435a870d0cda302c21f8f67095a53da1ded3f3077a148c28d938114062ab2291d3f3152e2a1471385ff0a51146e9f983bd0a364fcca288a8b24ea14a228dd4511c490ef65528ad71ade2b2450f868f170632220c0c143015a036400d8677007a037c50d818104962eac35c92f50c4a00f46b28ef90b3e0ef454f8aad0a3a2f321decd651df241544b4888711220ef458a8a84877b3be46b28b1120aa25a444090c512ce222c43a8887005e146c1db83bd00b20e5c5f0884483033be40868d650b262e6c0c08785162229f20c0c31d15ad050e0568113007a036406f802f06ce0e2c1c183891df204343d2878f02862b5c54a8a5914de0c7418183b719f219ba0a1c78514fa29c44d48a450e3a49c44838978821b00bc0d28bbf25ed02b606c801b007a050c18b80ad00920c6435c823b00f227fc9458443179502b60a1830d0286036400d8317007a037c18c80ad021a17042568bca821b23a40ab40ad8286036400d8317063201e40568521070600f406f92850b7a1e349468cfb0b86060408645218706006c2c98bab0206058e18680491ebd050e05680d9003600f406f81631756050c35a8c0d1a5a130e5a481eb2751050e01e80d901be02b40b1801b1756050c18ecc090a420c7445b84c3150914866048ef9121a2ef45b6893b1a7e1bc418f8b110f0a415218fcc6d14b1)) (q (ReplayFast.packedGroup 6 0x198c5e582a9152a31c45494107820e3fa25e5c663148e29c41b78bcb151a1aa411482a913b628bc02188b319222a1c4298b5523822a3c0ed8a9297972a343318a4714e229744728a9517271c8c3548bca8cc7198c7078a868cc70aa471c8a710ab216045c9803d0f8e2a24a1b866297272a545c98df5145d38e615486bb151a44442c78a8708a2118433686ef0806094c5474e2798e63bda707c0a115250aa647282a89a6f111c7b142a9952a389c5468723152634dc544800d0bba0aa47078a870b1e503c26784509c1f2a34aa98a8a8553389c5468a710552383c0508e29945e2a1c6fad1011d1a309a69bca950f3217e454687810e461ecc4b48ca51526389c5458df5014234da713c01b1512239454a85f9150a173470390791519389640e904f12d1387eac680da9c3316543ca4b9395261f1c54a8e0f15122a345c98969180a38640748ef7150d38665468a951c1e2a245c98969194a1c8c5458e1901423cac5424e199a6e2a32707c01b152638362ca85df001a18942ee88171f6e503c580815f07422d745d44cbb95ce006a638c0cd15122a3452386a90e462e4c4b58d152169033600680cd0bba42042284bcb86ea0fb41148b21198e220c3b88c709727381c2fc87810a711efe0fd8d9918f51d2e3df8a9485df161c35684570dfa0c046d4914680532a245498a8b0d5a262c50082ef14ba2a443a58edb0406175c8428a8b14ba1ab43a58edb0406172c4c58a010bae3a8c014474b8b962a2c4c58a010df61bf42ec8ea31a4600a63f7802885df172c54482ef152614c43a586ef210211a419f474b85de2a4c54485cb1516115c298802f201a2a3499a80192102133c8958709218e44a47ba861f0663122422240298a62006c1778a8b0d5a115c017898b1392297401486ef0e123ab432d8a4717261ae44f78bcb22d23dd43a584cf012d00a652e858705de2a2c35684570a6200bc4c589c90f5642041da8029256e1dd45c980bd1fbe0cc2014c3b514ba14c400d8587007a2a5454586ad08ae262c50089c9211208044f7845111a629c477c86e70f0a3b3438c80450052443219fd46b1976131c19f4dfd8d5a1bf40ff8eda9bf72a2c542802f0eea147c32d8a89266a1bbc2678489210249742224df58e461e0452386af0606167c68c903e9ba31cac1f787b49b9f17cc2ff8e87150d07b60f686e69b8f02f41974d998ee61dd4750485190a208ca6c8c77b1e2e197432d81fb089d1d4e37e86fb0ea6312c0ba87f49b0f1abc1818c4b02ea1ffc6918c6c9b0740bc8d146d58daa1b64390871f1f7d35f60de91ea9aef11bc6bb4d758b1e187a6a2c63919d922c6458853e8c2f1e2c30b4d3fa8ca36620cdc581033534e63c48f429a5f1dec71e4d2986863b2a693c7ad1c8500ee01e803a85332bf414c4d0d8efa3fb20c5c559031534062bd8efa99f7160c7064cf986d2373a676c7871ff901f600c807c96071a9c5814085a5460212663c7851e19095631c82548a431de42904cc58f0a4632661c02f1985112e1b4844a97bf18e45ef4c1d86863ea2400c6af10012c7e31d94108e231e14388481d8f02207257fc739163d21e600c887893a71904887487d807a21f24d0c7791a8900763c5801c86471a8419141678f0642b20a3c6a1028d021e3c48086819f1ce43724079819e01e2083c10700f1032e065807882c3058403c40b1816201e2055c0ab00f1025e04b8078802f005c0b34165802e059200ac01502c9042e00a810a8cff0dec33f49779452217c517493784124822499c5cd12ed23c6380840315b10446041807f0c3e0442201c701179a17a420180af8bd202bc35d812f179a1c040518e1d14da2af45518a3f0fcb3e3c381cb77120224b22f4c0af0d7604bc5e687030bd2028c2c78f63222211847f484d3209200ea2f4c0af286e02bc2f491110af22f343808ab1157a14942fa85f12796240a2f4cbcd0e0217a42bc8ab1157a198e29285f50316301448185f18bea091c31a45e98e0204bc81789cb08c22ca4a1244c98d4e3aea1add2e515fd00e62c28038815f1c04057835b09921bbc8388315159e55049348cd71e0114e63d98de525e1132638080af15b913065268f0f156d0d6e0578bcd0e021bbc838929922da2b745678abd2a8206762fc8cda82d317c456e40dd863a296a057c0af01ba1c04097933a815f067406e8701179a02bc09786ef02d20d6c55e851f15450d6e34f8e1d098201240178a6d159e2a8c5408a5706d60d6a260ce1d189218041a48a570cfe28fa24ccaab0d52292a1adc78904520c0c2c38b1d0ec105a609780dd033a1c045e680af1c3a0c6c5948e79087e05a41ad83199bfa15ba0cec0dd0e022f34057812f20e213042c9878d02d20674594831907af14648ff431998921c045e68e1d165a1c6424c4169979a1c0c041874113a64ea473c8d2d0882418a06ec1690e022f3405785e9025e40bc26085930f220c5418c83d701b913060578bcd0e02100e5588e1d159e2a8c5b18abc82d31c045e680af1c3a05a41adcacf15462af45b18ab082d31c045e680af0bd204bc8178315062e0f5c18c807906b639e43c7816301bb03740b4807f0806042470f435b8cca10fc3ca835b0ae502be81780af0982163c18b83191396118483444c18982165426444c18e0202bc5e685390cca1e541c184c08a7302bc024902f0992) (ReplayFast.packedGroup 6 0x19865e68451080a19ba086c0470159037e0bd8a85005e00a41548677131628044e480df0d6a1ae45458a4708ae0dbc1818587021a1db43ba863b0a76236446f88e316ee23745828d150fd224044bc8c4b195e140c6d986610e6d04366a782a901be1ad454586b9148e262c50089c91c7a0434330c3ed06de227c49e89790e56361a086c3ed0f0a0aa406f86b9177e05ec0178a850d6a2a2c22b85870d3e00a444388dd0cc2354429d90891bf62a1a06fca9301be28bc014810d0e962a1a086c0df021a1f1c517802911ae242c3f488ff16da240c46e834302f62a1454a8ef90f0a41548d88a8f148e076c1c38a8b2afe2972086c0df145e0dc41a180290f8e2a5477c81cf008e235c481890b11021fa48d88427148e0be4139821f0489037e1a1817b150a00a406f8a5d181a0e245438d630f2a15e454987c7152a17fc84f8b6f120623fc81188dd16da2a2c5918c2681bf1f3454982a90f8e2a543c283431df22eac190817b150a00bc0149349021a161c0778a8b08ae3b2454480df030e45a4954873d262211bc3738ccf0dde42e23e6c17b150a00bc0148a871b6e22bc54587bb08ae2a24643803d16ee1f3454a48af82f62a145438a930052408c00687c7151238049198a948f9b240484f417b8f9a22bc52382a902f61ad45178029206e35d646b8c518a822412457c2a902f61ad43e68a2f00522a4c0748a870e9629c43f1c23b097a0e0402388ae82f72a4c3e680470fc60aa462887c702f629c4501c31701591f8e6289089148e1f8c48587cd145e00a446b47e390ba1f348998a2e8f9b314415481430b2a1f8c1c1852f17362974545877b26922a1c523802905520dd41818a930f8e2a542c085ff0f064cb43178903120a215c68a87cd216a1d8410f87190dde3f8c34e47e39526383c53885950552050c62887850fc60fb45df8d750d6a2d7438092ed2b1a19b42ee85df140535d653883ed0552050c523830318a229741b5898b1402272454590890ef633e41da86251512381c5c085f912d625bc6568d150fd208946c34c5185520c346288cd18286276a3a5cdf5036e1d2a628c2a9145e0c345388c51148e438c2c78a8702f600a401e8a89036f14940db4c51a06e28bc472830d152a29c41b986b3055219dc4c589c91df237d48d887e316f310b444f43a186f632420bbc595190900a60148a850b960aa44728a9502ee0e842e78a9315120034628870919a229c418b921516f244ac267940f1eea35d2668c8e5152a05dc1d085cf151200a45428a9318a21e9c3128a2f001a2f342e58df51f8a2a1a628c029150a0aa44728a9502ee0e8454985cf1512003426c85cb21021eaca358451076a29745388ef90f0a05ec523830318a22554545821f0d6a05f60778f4682f72a54154814309a638a20bbc5cb02d617440bb817d02f62a4c544800d05662c048408451266a29c477c8a5d07aa0da4162842301b6227c54588752075256e3598c6c88b7114489584cf095a3dd430f43c58e3240fa1d0c029150a172c15487e319a20f140a18595148e01249a490b518da1c64377845b12b60fc472085811c862a1c44f90d90a5e017c4408a7114ba39cc3c28d29218a381c10f83a10d2d256e1549349216a291c63686ef0e561c644c58a01139238e45798a8b0faa1ad45cd8d1d0cde0a8c1c4850183ce085a22dc2a900522a141e28143269233445238c6d0dde0c0c2ca87e30f5a172c4c58a01139223fc4858b6d0fd239241c18b9b0f922a2c71c87ab07e2071c1da8424878b33440148a850fc61eb41548a2f008e40dc0e783c50d72134c54385ff1bea18d453888ff07022db46de89b313de2a3a1e2c98b140227245239349216a31b4021872b078a242c4618e41094e38e4280845a878b0dec0218303039e20ac42e87e9023e44cc4ad9151064a0f12668c029150a1f8c2e582a9131628044e4893d1272250c4a28875117a2db467787e91c86390489a8cd1145e073c31a85f30bf217fc5448a870b1e43647cb91b9088e438c2379349093d33460148a850552050c2ca8a47009239241c18dcf173618d454581c319a204f452e908901660dd47684e49855200a45428143148e16543d685cb14e23be43c2836f17022efc2108a89076a177c1598a929c871eb40148a85055240dc316858102862a1c52380490a5e017c1818a711df239cc21347e38552180c39487e31c7a4d2485a8a8b1272250c5b68cef224629c47218579206e0e0c5cd4e438e52180c5b6912314e20aa4305914f150e073c2978a2e9c7b291c394860305521ab485a9157127228bc5b6912314e214bc54385810c151f8e30187ad0552050c2698a2f206e2a1c0e7860b0fc500a6154898b1402272429885cd0bae17645498a89007a003454a85871b722a2c014890d122a2ef44438cef12761ab471e8a871c8238e48a78729039e42d428d8a2e9c8318149aa4e398d5a44d489e87610e5638e271ec6ad1832161c2ff87830c163ebc7f786350b761cac0e38e398ffe348a6dcc6b5204515061bd804310b236e4732913280eb14c4017854100ea046a0b1c59302c50aa61548d4f91ca2a525e5c53f01662f2a5b1c5cd16c52f2e1c492470272070c0708d4f0c6d0aa61548a8500362a2454685cd0f02381c41042a985520c345e54e0f8f8e2a52154c8e5055131c67b18461020d198e0e18ccc8553)))) (q (q (q (ReplayFast.packedGroup 6 0x3bbc11c9335071908de2c7889703fe1c64161936700521a5c10f862711f2239438f872106ce03841ae8d4f276208d411b8a5715020f849ad834c846f27c44bd89b9145a28a4a5483030d6608dc1a64d4f8b1e353444b81ff0e320b0c34b8627007a23e46a085530b9613cc2f7846719a619bc12f8a3f14ae16346ba4d4d8c4e305e38e8adc8c4f23e44728367112e1c740ff87191a9a0df41c387c71482305c60492c50c4e19d26a6c7c70e3207fc38e889711f20034472836714de290460b92c5185f1bc431d92c70b1a367452c84d3154a2ecc0618c2e982f03a45cf8a590d2e11bc10f858d0d66010c50cc4a713472d8464848f991ca225c0ff871905861c74297838b071223e400687c714de29646ce8ac9173e1a5c2458f11134601fc88149a38c46023c5a6823d294123e638e8add0e32225c1c58049071223940ff82c314da295c6ce8ac7173e1a5c24586ab020250a4a5048e595aa1c743e38ad6912f1c746a787c71a991ebe7ce88d48e3b1c7456a871d26ee1eb438c800d0f5e225c8ce88e5117e07fc0068897128e17e438e8a530f5a46749bb900f0b1a3b5c6288ea691cb1eb460b8a7d286225bc6fa87e9155a46c42698a52912f00344a387ad26ee07fc3d785f90e521cac38e8719143638640a1836707060e245298a7d1e3a268c76b88e519591ebe00689470e3a4ddc38c930f0b9a1ebc556857b12fa1eec4818ed7180a2e7c23786128f5f4c3c006894726ee1ebc2e685f90e3a14bc7d58c168f5f00344a3930f0a3e1c743d68a1b233a54042fc85cd0b1218c47be88ff1e3a2db4186943c83ff225c38e88970f5a4ddc35a92c50d7207fc3c287af0f0629f4556852f201d07fe44b87290e564ddc35c8a531b5a23e40ff800d0f5a1ad496280491b5e120c78e877b27be0c544d1c3751432268c4f08c1714fa50c44b5896f1a2a1fa46c34dad83fe003444b89470f5a4ddc35a92c50d72012434f87750a3e14949878db714a62ab42c78daf090614bc78e8c1720b2080496f49478e3a2ae247cc897261e23e444b87ad26ee1ad496281ff001a1e143d787830e3a2ab455c8a7d0a5e251c8ce48f9912e4c3c3d688f91b5a3c726dbc71d112d36be55c85f9201d36b60ff830f0052225c006871d157217e42e685870a5123e644b93770d721ad4987871d14a61eb4962909714760c840ff800d1b5a14bc47c4dad912e4c3c3d693770d6a4b140ff800d0e3a2ae43dd8aac912f07fc3e38896885b1654216489795ae353c35a92c50c761bc435c8a59009207fc0068abf0d3e14845528897148216345b88ab3063e0c0c14d893d0b963dc25b8c5f516e1225e241889696e3455c52c46278de2296431388979b3a29ba313c58f14b2012402f8a411e52010c2c6846f094e22f449e831e83ff07fc01e941915a907fe56a8d4d0d6a1ae40ff8a57158e367453641ff9a9a1ad435c869f0e4206a652b92b1009226ac5108abd158e2dc4290895b154624f44a189450906215c45e8cef0fd23f9451f9133125a46c431381ff0ba2173c0d4921289070e242ca88970905358e2c6867e9a9f435c5684d4d9f9a2b3a667c00d15b9172635a85c898b71ad43364bbfa50a1144244895e96f34cd417384cf09124a1422240fb987603ea3cbc7970e3a33d25b7ca8f0aa52ce659c8340944f11e42c28a269673439c99a4b2381ae2c262aa8a8f88c24cd2545c5e71aae2e8410a933512c3118433949539aae08542f38ba10a9a19ca429c97914891f3e3b18a5514fe2a4418183e1161101de032870b00ed1aae2c98b9b0ae2186c7ca87bd1a3a3c4411e842d8156436a06eca6b14b61aac4298a610f9e29bc06e8a8b0e3210b45318f1d151e00a43298b290b1e122472e896112a6257a547ca6f11671e140d2442d8d56296c5218e7310a629843e78a6f151628ac33b898313821ca42c686b3170210b44b4485394b628ac429803d14c614942fa81cf19f5214e5158a5b1bea29ba355ca2b1486299c3558a5f0b16006c53185cd0cfd1aae52d8a431ce6299c1148a2b0d56010c4598a610b1e3d8c7f480e11922464442940dd8eca181c017838d1456296c73987ad01ba290c4c189c10cee37d42c68a611516163c5cd8c090e522de48d84a8b9516286c3038a8b14d2286c1c68a2b0f5a03745218a5b0f0a447c53287b50d6a2e6c4b585790a812a2e51587ad01ba290c52d8785151649b43da4a8b8f321e6c5368a630052194c59c81db1f892a1e8bf95231cd92a160c783b28c0f299c5218a5b1ce6316a282c71f08ea12cc3038504907f1c9c41f4a5d95022b3c52b863925123532523cab10a4a2af2517c78b2209262e21f8e7891cb087c68e48bf8d722f5a457ccd702cd1f36a5090668e970fc46d742df8d0e0b7c34047338b1e1e545f283831ec5184e3c18dac86c70d8c34e460f8c26183c04742a99952104a00ac2a9036a0052154d3dd036a05920bdc7251ea63f1a06fc0291521015e3998b6880530aa406f8a710e9614bc014805701f70c3406c405782f62a140148a8b08ae239454a80df055229c43a5852f145e162c02b402991ca2a540bd8a850552037c538874b0a5e28bc2c58559005219dc4c58a011876291c9a48a931b722a3c0068a890bf222fc07d474b91ca2a540bd8a85005e00a41548a870bfe32bc48188ff11ba2db46a889b308ae2a3c5458db91525) (ReplayFast.packedGroup 6 0xbc2c38ac902ba072429d8c891766194c00d8b7925ed07260cf8ac90b26237c5bb8913120240546bb8cae833f157c52c8a4106f6073c552802f0086163451289af13da03ac3598add03b62b240ae91571d6622ec46188bd177a2ddc415885d0fd224f46fe81c90d8e047c0cf8c91226646c4837809905ba07dc2818f0a8abf296452080430b1a163c2af8573237203842f981cf17ee1b1e0e7837b0239157e2af86c70e6710fc22846c78abe148c2c7855f0e663d8c35f858f21b2154c4a98adc8abf157c07581db15b9157e2c786c70abe46e42b981bd22fe072a2afc6c714b2300c5208a8306e6010c3a8855f21b2179456e455f88de163c520858d088e13cc2528d411186244c059882b120a157a3a8c46f148216342e590d91a82111c05984a5118620ac5f146c78e3a1b1c2e58fe721b11c762c791b90ae606f454346c794b2300c5208a8306e6163c021858d08de129c45c88c312262d54415890518b2122423385530166157e08d80e10ae217cc6f444f18e3234721adcac90d6a0d6a261c6e70dd6143c26844998e321c74839869488d722bc3af42378932313a0fec0a115b904d61c38dcc81d708dc56e8aa515ae002c00680eb15a2190409a81fd14b202845598ed31c021a9c23541fd95ae2b44320800d00161aa40fe8ab31da63804235c4790627160457441fd95a2190456886a90496165402483af150606ce4d48e87199a272c819413595ae03ac5688641001a2a940058a41026a07f452c413581422acc7698e01220d03ae09a8aa481cf03ac0738af4826b04d435a8ac90d72012452c8ad7001636745378483062504d60068ad7001606cc76984d314b211ac09a41b38366134c0a180471566380452081cf19f62a0c1c082e9917e13c41748dbc836729640d9846b8d360c4e52081fd8d6641bc0fac675128506ce52c81f5026b04d41878c0d1df229048d88675114504d65ce858f14b229bc1c69013159201242e48c311f6604d4a5081210aa21e941058d56826b118c2c78b4d0c4606cc09a83130a9a1e4a0faca8314b22afc5598e011aca11ac5379013159229bc5598a5906de0c0c51289af13da3d1c359906f0b02106410f893d0ba2173c42b8881180a095c82e8fa303ea07f430b446b861e276c0d4423788d601ec56e8ad709862b4432085310016536c5d786a701d2296411b83af1505130e29887f315ae002c50d931b1592161c2af80e9098629646ba8a408abf161c29887f317662afc0178a25135e27b45598e0112fa240c480890511ba30144678d15247a31d42d685b1088e114c259816f18b61bbc3ac875d092e44d40d0855e898714c45d58c0d0a5e17242614521888e316a235cccf15ae11ac564863b0de22afc290853108d61ae4a6d45218a422962235c69f0a6200bc50d86b50d762b4400d8bb325fe26dc11bc7f314b2058c6b1846a83ff020c03f861f264106a652085831c6502767d788e716ee321a005c1a9013a1f1c55888910e3207fc44b81a9013a08dc3e3803d1436286456a8a81157a329c2c0878b0d8e002c5cf846f0aba23ac52389130ea2369c675400b95021e2c563800b0f76050c5514a47957a23ac6028d151206256c4be8a5702863872363cabd0e320e2470c8aa30d8e1eec5638b9f271a340a50cc8910352027411b87c711f300f4472ca81194e28fc1238cfa8be316042f84891835202743e3803d148d20a62bc8c4314691c0e554877b14c108de04e87c70e32225c0d48237117e1c746b7809d007a1b1e50d8ad51c3a295c5588abd194e25f44808905119e34542d686c712b508de0ff809d0f8e1a6c51f8719112e22fc11b87c714ad08de2c6889703fe1c64021837b046e19d44a18df912b519d61bd80430d66073c2c6882916be33bc08f8eb311ae02cc62e42378d662e7c3818696813b06a444b871d03fe2acc2c082370cea296404e869b1482073c3e4800d157e38045b8863518a22b22381c46f043e286234dc3831c31027638e867514b21acc024823703522acc2c08ad7112e07fc38c8a831aca1a6c52084831e3a1f246ce800d15923b4c7008b9f1e8e11bc0f3809d0ab91a6e0d4871d039e333c3134675846e1c740d488970e32050c52081cf117e2a0c313800d182d189e5598ed31c0233ea11bc71d03522acc2c088970e322a9411b8c17001a2afc70087f312fa1eec4818ac9180a2e7c25e846f1aca3eba11bc71d15ae06a450d8ccf14b21acc6b78ab3157e38043f9897d120224144678d150b5a1b1c18f41e78ce2079c73c41a9912e1c740ff81a9173a08dc5cd8b890af2189c00687c701d22afc5528a4114b217346ba4627912e06a411b8b9b0af207fc5c48047173a1f2401e8e1d157a28fc551892d0a3e240c6ba88dd14ae2b8479d8a6c846f07fc0d48b9d17121e5411b803d0f8e15e430dce1d005e2a8c3818148846f06a40ff87950e3a2b74006823683771a5424585710f8a06ec59f42378b261c7456b8a41258a30bc2c981ff112e06a45ce871d154a2b7434d8674835308dc44b81ff0e3206a430d8f110d2d186e0d48d4d0c4e00f411b8e1d11f2239430d88910e062a8c8b08c368c3724545c58abd14da28fc7c78aa283533534313803d11ca1c8444b81ff0e320e1c30d8c090351186e1619239173d0d769928552846f07fc6a688f9112e1c6416186950d2e08dc5a6861b1f2a)) (q (ReplayFast.packedGroup 6 0x4c074815d08961fcc4d8801a88972a94017891d0a76006c5d941f787f624cc4818c0511ba004c5378387154a00bc2bc8593156626a40fb8add0fe648f49bf815c87f7112c2c98521113e240c56e8ab306422a940178013049626bc4f68a250aea03ac35c909b157e0dfc3298a9507f6116c1db8d17159205746968a831aca391c1b48c41043e26742108b0708d2307418085d711063a6489a8913179d14865598aa5005e15e446e8c051baa07dc56e83fb01d6194c38087f30a4248f2225c0130b32112c4818dd501d22b72499ca6f1266164c55989a9157e1fcc4be49a980260dfc00d86530d7203ac9fc933512a7133c7ba807c92672a940098a411266006c4d888d688972904009844b150603ec00d89328897290455280c3039e00bc2258a950ca624ce3f988d680234a645688a41150615e44d78a250a62163c5e4893311fe226c0e78c4115ba2a5407586350be60044700493388f203b41b68b0518320d4c6ae9005144e3204a5d48f1888e155a470c479205122c631c8aa8915f27944d38af4912f0a1436c44ada3a615520dfc4ad037d219623084508ea71e542a883671b2d1cd62ff8a088cf700f44ea443188623b921bfc03d0e6a19ec01e8013003621f43298a9506fe172c77c8a41154a25fc3e4891d0b3119ee01e801300361ae443e85790ca62a5433d8aa5005e0dfc5418ac90b96146c5598d6502ba4b1c6a888d911be2ddc5828d151226240480a846f0d321a5410f87190c6e1d7c20e8c1c86ff00f4009837f0d721cd400d437f82ae1d4c01e80130cf6006c329887d27f208ec228869924ba1224623936506fe16623a9c03d0e6b177456e467b807a2b6c01e80130d764bd456e4621a6323aac2e343bf8bee18ba144c3bf0511187e7ba861f0b8117863368d430e29131e2fd8932885f1f743fb88330fae10bc63b43a9898e1c1c2f083a88c1329345318eb71511158e0658552899b00642614405858a063c03340db81b61014266803d03d602ac7db87c8899b163c2ca80470052036cac684c7099a1014298803d0f921e443c685dd28ae21943c987ab0be6188422881eb11a6018437382170e3246bc10f8609093a158a304cafd1df21ee43cd896f198e1fa4128415982b2474c91f8be8863f1ecc18f87b4867f47f439a83ef22110c7e304902c83932d7438089590cda4bac37541a995663804769830f035103be00d87f280272b740e48a6f002629040778ab30b022964075867b1592455c700831f1ade0c3423d431f94b22b248ab85f30d66177418f85c10dde2ea419f467b81d60724537830f002629040778a590e020fec63591a30cea1ad4442830d239d0fee0758db907f5072652c80131482010c0778ab30b020c841bc81c9005e2a946b788e10186073c45887f315ba140e329801b1b7200320e4c0eb14b2004c5208379008603bc559858103922b743808503039e230c415885d0fd2047c89983251ce9140e0098a4101de2acc2c08a590d66374c759852115a1072652c801314822b2410081c8863f29640fa831e839344cc063c67510b5004e0e48a83018e276c5378a5906d6165407586b3060619ec56885030452004c56e8ac90d8a49ac3a98f5911231184594475394b20c0c35981f312b2095c37388570e3224f4837467b81d6072406389db14de29642ca80ef1aca2acc1ad877b15ba06940148495157e19ec3a8c55f165119ee2e58d5708321c642b6455f8aa2153c069855b960246a224ac5950bba177c312881716020ea42208b28818f2a9401780ef0392359454181131566160452c8a25135e0dbc07586b307f62b740d38ac902ba1eec55f865300523be497b832108d2172c2eb85d9092a2ef45bb8dfd19861fdc40980c70132317c44188811a2a227c33d831e892b2964359836f144a26bc4f6887f113a22ec49d8c1d202a0c7c4bc822508ea1d4a234cd5111b2237c5bb8b051226240462f90150ab632ba1fdc3fb154907de568801b1e4907260e48aa501de07dc1fdd20515a107de0e480eb14b22b740d38ac903ee172c3f98653092a1bbc840846907f512563598c6d127a375487243fb954a29643d5833f076a29bc97b837505b9069e35a81a683ef072452c80ef15662a940178ac902ba1eec6a88abf11c6194c43d802912e243920e4c04909061a6c34f80ef1566160452c80eb0f920c0c0e48ad10d7e23c423c80cd157e380477b956911d61c6448986e7093e25642238f5883931f24075804909061a6c34f859514b229bc1ad82010ef60dd418a8029034a25c43b68877182a2c9c68a88590dde4adc4bc91c3088e1c6410f854f102e1b9434e85e50ff9067e06a8b6e81df01240cf859303922a9407781b38a5e06ca077ca830092067c0e48aa500be29bc2c98a5915ba03ac35983030d8a0fec5688013159249ac077849503ed004e114836b0402004c781450380520edca0443fb94b20c0c075805f14de2a0c1b5859306b61dec100813d005206f677c83fa827b164c9b3831b091246e45cb917d037a1e3c8bb9193027a22d427fc0d31601072656e8531033e2964075816315060dbc0e487f30ca6006c5bc80291b7229bc97b83b715920b763b68ca28393067c52c853102c62a0c1b780eb005e161c2c98049039203bc35a8ad100364a641148bb303ee0c3c5e58cf7239d07de07786b50e0213fa0e4c0eb0a62) (ReplayFast.packedGroup 6 0x1274045808914121e0c167851d0c6a240c4858c050fd21574a36846f07da2bb44fe4089819a27d450e8f130af20224036806b00d2013c045804b009a03a45d58c6113e2115c35680c31ff23a7408f4437893a03344fa8a1d011a02240458367070e0e2c1c089f913e227f41f68427113e20944408b25141202845028349086d127650e8a250f8e288223dc0cd13ea11bc23c91f11429116e5458b08889717d471a42cf8bea17fc86a415b9a2a244c7eb8719019a27d40448723142a08ec34e846f094d03be8ad8450819b287451082cf019a03bc00d8a0d00d201ac026806d0096013c69a86a90f021c8c3cc8fd712722db48a640ef944201a4035804d00da012c02780cd1a6a03bc50690d5001a17743c08723089618345088a011ec20ea48d540ef80d201ac026806d0096013c0668d3514421aa4125808d02b607f44f8907f06f628246b186750b96250c4518d410ebe03bc06b82b3001507f6024848282b727e40ad89f106f207f20adc24b009201a4035804d00da012c02780cd1a6a28840ad85811412116c0d9c5950365056e034806b009a01b4025804f019a34d4354815b14123bb4a5a415b80d201ac026806d0096013c0668d3514421aa4044815b094e11bc65f845b93fa2e4c167415b8116230c489885d120a056c31a89fd0be63a1a0fec06900d60134036804b009e033469a86a90112022c4f8858d20fe28242c78f6303fa3fa446180e120a5112e034806b009a01b4025804f019a34d439186a91fae24f465288570496192c31c8cb113fa0c344fc83751fa10dfe391846a83fb3fe469b94b482b701a4035804d00da012c02780cd1a6a0234044836b1a1d03360668a1d14360dfc4fc804d00da013c035804b00d232ac125808b0016404c0ad8a1103d61ad473c821700ca0184510800d0f261f1c50685cb0bd6289423085f908a2471c3c289fc82b72874066800b06fe27e40ad804d00da013c035804b00d232ac125901303fa28444a286b50fd22dd41db8a0106360c540098b2887f707ac10d437f82b60334187830d140227f450e800b0d66023404583e11fae0d6e4838426859f1f1c51241fd809a01b4027806b009601a4655800b011a1d747eb86ef0de21a7c3378a1081df0ed45ba40cd944203bc50880cd049605f450e41f796ba4d3c380866d2b1a13a49828d5728d505f60be87010cda2d74187880d1c4505f63808b5d039225643738b0d0e7a05f42288e3681df03bc0adc37502b503be50e86af011a022c077830f140207f42138b7507ce0ed40fb90d483fb03340468089113e228442b8d1504b62e3c7eb41f7861e2804046808b03fa1bbc3b089450fd2109c1f081f683fb0c3c500808b0f56172c3e380110bf20f9c3198fd328d903be06686af0c96092c04689f91fa2215442c8857178a228449e897116ea1d847eb8a01076a1bbc38c856d0f561a543728b190b5d033606680ef02b727e41b781f681df0dd4066c24b143a0124077815b019907de18689fc82b7161c2c68a05090627c2066c0ef04962874024804d009e01a4035806d00960334630869f13f23f4442a8bc51442092c2c3858d0b0228144f88a090a5e04f44b88a0081df2874066869f0496023404580ef1fa2216c42c885719de228449e815b144103be50e869f011a0224077821f04b6216c42c885719de228449e8a21011a022c0adc7c7084e3f5c71a87b1002103be34f808901de216c42b8b5f127a129c237869d0e323f5a077ca1d009a013c034806b00da012c0668c610d3e3bac18689fd0d3e4cd40778913120a28843e3878d1c6a0044075873481df0c3c50080891ff2129c32b846f0d3a262400887191abd03ae244869d0ade35f42b940cd8d6a2872009c98b23050046009801101d603340778143049e438c1ad8a4109a62a0c32587c9039e189c40b8ba91eed03be06680eb0022004c0778ac90d7617a498340ef81de2b4406680eb0022004c125864b0c721a8456e81f706fe205c5d485c10b8e503c6d8815b168a156c0b041f7956611e42c089ed144a2afc7698e0108963bdc57481c7039e23ac39387251d8d03be06681fd00250336008801304962a9443e8abf0fe603345d980ef15a2009c56486a102ba161c4d0894f05de385a077c013019a0e2c0088f12819b290400981f70d7203bc06641f78022004c4268794819b033400986bb1baa06a648188d6819b2a942c4802f0022004c53790e3026a006c0ae8bb30fe6372429d40118f22004400980eb13de07dc2ca8a41019a29bc1bb81cf0d72011c2988bc90b1e15e46de91db0f922a0c6b2821f01da189c1a9849d110a338ca378cef07f5033600980110d7207dc2ca80470b1e0e1c07589ef061e36f40d4933506fe254a008cadd03ee165452082cf14de00442bc858f0a622f2456881cf08960dfc18a8a9524c60334564845b08d317cc96b862a88b718e43bd83b70d4e0ddc0e78479135e289431a89031216221c43a88bd180a32946b387e90646311480084551f461c944ce8d3e859f07dc2ca8a41039e2b442988bc90b1e15e4167844b957e3804a118ef6859f07dc56e878d15a21a9c2ca80470a622f242bc8311061a2b44075830f101a2b2431c837f152a004c1c38a41150611ec05d941f059e1da40f980b310fe15545de8d7a87f717cc31a41f78af20fec499890311ba07dc2cc8add154a))) (q (q (ReplayFast.packedGroup 6 0xb3c4ec4031806e04744e880351b42271401b811d13a2056c4f6878300661594602896911d6244c03989dd00623d944d984a10d5a1acc4f0844713b226f462d8315097a2f341e24075939a01d44ec811d13a200dc1aa901480eb01cc4ee811d023627044e889cd0afa00c4019803704b226f41aa84a1088e316c03a89ed0f92145c38089e080eb01cc4ee8037023a27444e6857d006201d44dc83550942111c62d86ef0a3a00f43e3859701110d5601988b9122630644828f15213619ec4f64259806a00c4181837504b1046e03989dd00ea26e408e89d1139a15f401a80310376046c4de830304b31acc12d8b611ec9046e03989dd00ea26e40dd89bd06de046a0ddc38917361ad479d8d032032084c9bf830f02564c1427a918926b21f248bd871480eb047403989dd022601d41b38f7b00ea27640dd8377138106ee4e68457023a27442be851d006200dc35684a5117230646ae811b861a271203ac113008e04744e889cd0afa01cc4ee8031006606ec4ec86b500ea270479d8259137901d628e80310066030c08d80751046111c5e2867103e632ca0ddc113023a27444e6857d0a3a01cc4ee80310066115c03a80c3138206ec5b589bc8377273422b811d13a215f401a8031006e1ac44d184a4823b06ec4ec807313ba00d4018803313d21f1c4f686ad023a14bc5d589c5137a1e141b78c9117760d4a08ec1bb13b201cc4ee86ad006200cc4dc858d039e3d94461882b0d8e04744de837101f627120ddc1bb00e6277429789b9187626f435a80310066163412cc6c70a82209a0ddc9e904b227544e280330f8e27b43cc81bb0bf2362c4e041bb83760e1c4de8367006a00c4019878507da0d5444188590d66324212cc07313ba1ad42f189e8837701cc4ee86b5006a00cc5cd8b9d0af206ec4ea803d0ca627b44e4825913820d5c4e290f11106244c1678f6486af01cc4ee86b5173a06ec4ea865306ad096603989dd0d6a2e740dd89d50ca600f44f68b9b171226e44e68579018609644e283578cc200344f44259806a00c4019836d0f0a3b120ddc07313ba2e6c35a8b8913722e744e6802f0af200c401981bb04b2237c471891310560b3c4e080c302360db41bc89c5187626f2167c07313ba00c401b86b3137a48b425042598b9a147c03989dd1f1e14ec4e084471a061acc4de41bb80e6277435a8b9d139a2e6c2e6851f171226e40178579006a00c40dd89c5059e22ec4618b7710ba3e3c29d89c1088e340c33889bd03e60dcc12c42cf80e627745cd85791ec906ee03989dd173615e47b2807313ba1ad45ce89cd171226e445d8b771f1e0c344e0407393ca01cc4e88035006200dc0dd89d902b627b416786a11ad627a4490892316be217492289bd014240544e642cf9382056c4f687810376276401a87231ad6247c187896b00ba2722150c5111c0a123a0ddc1bb02b627b20ddc781054227040dd89bd006a00c401b87230d520dd434482b796763242150c1bb137a00d401b89e90f8e0c3c4f689c90e461aa43c08cdf00b906ee03989d101d227a20adc7c713d101ce4f489e500e6275429287870ab200cc01b87c713da3804474881c80e7279401e89ed0f0e17fc0ad88eb180a247c4b48035006e1c8c039868a82b700f44f685ff0cee006c0ad8787006600dc2b385650ee6160c4dc869b138a27b401a803318420fb41ab415b8d3e1e1c01a80370b02056c45c8b5518321a1c3ba8fca82b716047b240cd8b9a2a5a04ec69f0cda2b8a046c4c500cd022e46584b880db0c7c32982a080d70adc7d886e6809f01ac35c873913de22fc34b8235009e1eb40a18d6f0f8e00f434a846f27e601b46da87fd019e1bbc044cab1194e2a043c58a470ab901b601e87390d2a11bc9f98e1d005e2ac46538a8115461e2c823809c80d71ae439c87c713de22fc34b8235009e087c34a846f007a01b45588abd194e2a04292858300d64e8c536830f005101b63e38a3e80d717d42c18da080d31ce434b8695007a37cc6df87fd0dce01944ba404f8e721a543e382c31f2a479491d81bb165a10242c992b5119101367ca9222803f012c00f80310fe9012e5108a1d086e0234506800d0bba012c4f886250b2a38348d587a71f6e157ca3880ca8097022c504808d059e4354034806b009a01b4025804f011234d42c18df51c6a27f448286a702b502360458a0900d201ac026806d0096013c0448d35011a27c42c18e270895023621b8a1d019a27d41c5859506fe28947c2808c86ff1f1c50e408d81162824034806b009a01b4025804f011234d4046837e886f28740458a0900d201ac026806d0096013c0448d35140a006c5b18a0c8117287406689f501160284510408b8112287406689f5140a006c506808b142203a4510408b88ae01a4035804d00da012c02780891a6a1a8c06685cd0b0e2c2c4d040899442127406689f5143a0234036806b00d2013c045804b009a10dc789857909d2281404489f9061e28041f3879b08f62824074830d175631844fe89f108ae1ab41b88ff9005a109a23dc08b059e36ec5ea4089943a10dc06689f509d228147898579093a022c044837706d227c44fe8593047628243c182cf0a3a18d44818905180a056c2ae86ad08f62842274c49d0f5a03344fa8a1d0d72050c26989f11412011c6fa82e913f9022606689f5143a10dc78985790d72) (ReplayFast.packedGroup 6 0x160414c4a0d805e50dc88885790d4e324c4328c5a93fb0c5447c84ab0d3e02b450089fd005e0c6c5068ba10f4a478a506ca05005d28260178701140b22443364a01805e17740068f750b8e3b647b049fd8d3e23e4056835913f2004401780a11c0228044b787e912da33bc4b4943715fa27f2500c02f0ec61d949af94430e02242433649fd805e02b4a1b8579180a23e434f80a11c021da44fe8c430e023ce4336890903150b3e52d82cf14c127f601788f90142380400887650ec623e4056944312d634540178579286e3a9c005882517d630143b48829188612cc2578f39145a3e0c692801d07da1ec461642999c0200443b4876500523be46938b4f05324bec4eb85a712f927e63e388f893e345cc31a49c98f8e00421acc02f11f21a7c05687630eca27c483889c902fa002c0068359173a1f1c7a380111c02079c3d9896f0fd224244bbc02907ce3e244bb4359805e0e344fc858f06b23d1a4fcc02f13eb30c4230921493e300bc47c869f015a1d8c3b2869b1c321f1c1b3801113e21564838817d0bfe3d1c0059443043e25ac68a8cad10a527c64e4802f13e21a7c34d86b3148927c601788f90d3e1f1c0088e1906ce02b43b283ed0d6641c4525817d0bc63ecc0058c55198e362c10f80e113d3434c6ec8b4c815b23e44f49391181200bc34f86ad0ed2028438186a71582050c4ea8a37008e02b453c89ed9bea073c0088cfb007a38c24f4c9e911f11846308851093d3303c01789e9014230224f4c6ad0d3e2aa44f487c70f2a2dcc5f28ac907123ffc6fa8a7893d300bc18780290ec615e42ca8a37039e1f1c56485ff1b7637924f2c4891c89278606a838504262ce24eec763069e0d44110822501e603d402549d9805e1c6400586971b060c3c0308f9a93a32e04654824493931acc52148f991f21a9c56748f991f21ab456348f995b21a7c4e88e2d09e300bc56c8a6d09e22e6c1b394370f922b641278a81005e1da401e804f157a091c56a84b5095e23bc5588fb3028a12249b38a93076e272462048ef8ab22392278c02f286e28fc3b485790b1e2ac44ec8a8111f22ac4076836d0ed21d8c3b28add24ee32344778c051a7a25a41a987b3043e13c24ecc02f286e1f8a4eac23525a527460178e2d139b084c87183871a06152c59c49c995022a4c1f089ab0ec61d9444f889d1102222c8668397073209fc0ef873c8803100476f49c588c61184033809702d620fa4e0d58d0ce526c60178a8b136126f601793af0dca1bac067873f11a607c47b08d5705723d642308bef0a8e0eec2b949b982be19ca01bc59f0ec61d942fc80370f650856257876926c20dfc2d38214936f51e453749b197422c8c01749af81a60652315c1c70f6108563b283c50c560e741418285094a03c428b420d805e51ac231802f1516155406b8673042a0834033807909f239142838094929b002c73546218c423d3c006812c8c432ca44a684cf1eea46841499369059200aa093c1270242154a207cb0d21020a4c8d043a98206103c8ca41618f4e1ea48d583a90cda188422f8160935b2abc93085f5007a2aea4d4c5b70b661a2c2e88436931729548c08a7e928f52842b84933839a071c69983c4923b1c8c5e98de891d310d427e88c980a6022a219c0111c024d7c4b48c05173210cc4b68cef27e647a484d88c398562ada2b0c5610af60fb449a44339c022a9c54b85cd086522c683e8aaa8afb15f441948af8786327243eca610a4a298a42ecd9b153921364588aaa907f145c1e2482b861e297a102c45716a6196c15882048b0b12941e2442f9582293c5c98a64807f2aac55b8a3901da161401f404b809622ba018c031009610ba073c0310096039a0bdc04b006205ea40ec031009620fa36ac04b00621b52406c04b0062410a401c031009638e23ffc04b006236423fdc04b0062361a308c04b0c211fde0258d22889f012c018844e82f3012c0bc47f5809600c479847f38062012c7254737809600c439b43f7809600c41fb42ab8062012c15540718062012c0384117809600c408b42058096081230bc0310096185a30ac0310c291f7e018804b1e1516ee02580310b751f76018804b1359066e018804b03351f6e02592bc8fb3012c69c47d78062012c89e47d5806234ba3e9c04b006244323d8c031009644d23c3c04b252d1cf6018804b1c751cd6018804b1c551a2e0188e8e8d0f012c741467b80963a8a330c0311e2d18ae02580311c7d189e018804b1dc116be01887da800f00c4003457d80621f622bac0310fa5159602580311cd1156e018804b1ce1148601887d68a2f00c458745118062012c57944e98062012c40144a5809600c43ff449d8062012c3ef447b80961f72225c04b0ff5014e0258052886f012c3fb43c980961f521e2c04b187d0dfe018804b18350d5e0258b3486ab012c59842cf9bea28aa132c7590d4e2b2a131cca5180a289c9188a3684b33834128417184022d5a0adc3c909d6133208eca5d158d046e633886c80eb4cd4186869d0586440c1328263068101ce5b68b051c12473a01bcde30bf2251a01ac0150ae500ce1cb839d02e23d32018c9e5023a27442c0811d13a2056c4f6878300ea01cc4ee8033006e00c44dc8143137a1acc2ff8eff1ec900c60ad89ed023a27442ff811d13a2056c4f68783006600dc2b288eb122600c44e08f650d5a)) (q (ReplayFast.packedGroup 6 0x233c4938cef266a20a4753842b064e30d43788b431426458c10a44e1805a1f1c008802f008e2dcc2bc838701420c3c0868115014a12ac3b48763095a38042168e091d1646bc4b48693110e4cd4222844708ba152c2a3800928d60d043779412895b177430f442d802215e43b487631c0238244b4896d180a33bc1938d8d0ab90c9e6218a32821b0c340168317005e1a6c08a84ab0ec60434193858f0f8e3ddc008833386661dec51b8a4f276e2ad42ce8359862a00a2199ca651456290c53185f922ad0c9e017802d022a1a6c18b810d064e29944398a2b22ae290a193c02f0ef61a6c51b8a4f0cea216c4519133064e377a172ca790ef6296a163ca79145a29140c0915682632ad483a8a78822b00bc08a8461242a118c01681310b2a0b1c4ef8792858f00bca1b80490b2a11842f38d570a9a1e9410583bb22fa10b4833808125b904c6017811508c24854255820d005a04c42f38d570a8e2e843ca866f04220e32098c02f022a118490a84ab041a00b4098815981420e345ce413189560834017811508c2485401689091402391c10f81ef02b21c043b2813082b300bc231879300c22804106876522d604c63e380111c0225ca08ac4ab005a280401780a50ec61d943368d430dde1c046ab800b21b21f1c0088e0119b500b6017815915b24e440168d431aae19b45d084ab0aaa272c16380e381a627942cd402d82b24e445358ad9014a00bc2318461242a29fc016854d0f262424030818f23a62a447b087ab03de07ac1db86ef02621a5c52a8719060625944838c8a805b29fc0168159272200bc2308a6b014a24242a88a9107c2038c0f781eb0d2e391c33787190b221bbc51e8759120e3e1a071ca7f02b24e44017890915220f8453583b72596118c56c879300c211844d384ab0ece1d8c3b280b10b8e2aec08a8b5d0cde2b4c07186ef095e26c41cb888d111e22044958d4b171e1b4a08aca7f15220f840ac8a6b076e4b2c9c8802f08c62b643c9806108c2269c25587630eca07cc335916b15a6038c25789b1072e223444588751102227419488fd1a96108c08a821f147a1644723402d82b24e440178461088e29ac56c80a50bce355c2a38ba112124854337820b152229fc10883bb07c229541c7917d009204e42378a3d17b63e1c0168f78858f00bc3368d430ce22e846ab81eb09590ae61f990f882b32b64255802f061e4cd40c2815906660cec15c8aaf05ce083c6ab82e48573156456c830d030a26b40ac833b066629fc99a842b061e2a44255802f0ed21d8c1f082e50bba355c55d82b9058e083c3758a5523062b4c1b7929508de12cc2ae8c9913b90b96106802f0aaa51ac21f918900ce14248bd87ca830b4cd4255802f0bca11742aa854f088a03547584159a66a056434c846f087e1224557802f0ed21d8c4d6880b252a15742e58e6082b32b64004830d14fe0c3c548933509560834052802f0ec6087c0ac834106ce061455782c309120b9c38c8445070a3ca46a58547110651ac14ccd151f31061610f8559135a0d9c1868a7f061e2a4499a87690ec6352c4428881115a25a47268adb007a2aec7a58a3d070a4a54682918282b30c3453f830f15224cd42558ad9041a00bc05980d5147a0564a0f8aae82b300bc24484450a963ca2056c02f151e19b2052c69f11f202b414c8359030a2e843868701014a1a9c56681590cd61acc52a8131846a006401785e713aa138434b9215125e1d3417291c504da011c09889de925f1d1418393d1056b16440264159815a0a6434f867113fa029647c8185015a2e8401785e7053212ac0528a91165239142308f2d0aaa034c75889f8814b0a6447c8185015a1c04569835914d61a7c3b183b7014a1c643aa871b159a1a5c10f815914fe0f844aa4159805e12f48ae9214814b0a641ac8a6b11f205641db80ad030a1c04569803d157612bc259802f174205ac37789a70d3e02941f083e507c629fc3d8880d26c209fc49782b508a207cc8df40a585320d6453588f9076e02b40c2870115a61bbc3b38765014a1b4c8678396814b0a6405688f9030a1c045698159007a2aec257802f1742038c1ac8a6b134e1d9413f8285014a1cf4a8f415985321f2a071cad30bce10ac25a81591575029605688f9030a2e840b58299134e10dc3808ad3050a0a0c1ca802f0bce1c342558769136214847a28555157602cc069880d0e7a02940718a3c93fb08247c04185853200bc47c81851aae02b434f866f04223e020c2c0ad11f21a7c01781850f5646ac231866c830b02b447c869f09560614ac68b5c93f31a9c5664185805e23e414c8ad30f560ed4056869f0cde19b42318793058a05ac0c2923f157612bc25984b5053202b4017846115220d6453589a711f21d943598a550412485453f92cb07c226c41cb888b113a10844ce87b0936309fc14289c486b302b447c84ab041b08340174299815a23e4255802f0532083654589b104190a6647c80ad06b200bca1b80a10eca27e400889fd141a1c040068e01053215e488885811a4d0a6601788f90d3e27e400889fd005202b41ac94370ec62834380800b00ba25bc3f4896d19de259c4458969110202840068e01008e0a64353838105d2324a506c9fd005200bc47c80ad06b227e40089437014212ac3b18765140238046f2896912ce25b44b78881111633bc3f48a0d1a4e) (q (ReplayFast.packedGroup 6 0xc2e056802d00d24e4435b8019005e2b6490a898b14fe167c0868ad314aa29ac052831b15220c0c15c83b707c243b44a242b986060c2c4bc4299815a01a49c8802d0b9600bc56c86b70572355c151859f021a2b4c25784b3096a295453589a70ed21d9414c950f242a025c5948a7f15221f3c1db8c3d04424104025873d113a17ec46785b0857312ac01787690ec639144f2846f155e4a544d68e62853301a4056802d27221adc0178ad90bce172c02484610a8e153490a8a7f14d60e3c59489a515221e8c51e410d815a00b403493910d6e29545358ad9095600bc3b187650e021fac37580cf0dca4ebc231846115b61c64346810d05323d842e585e71aae3bd490a84b715220ae453f4299a3562a441f3936d10bd04369a888d30f5502b6016878d00d200b435a86b90e9a0c0c97180a5095600bc05687c70022043414c852f0e060ccc335846b0e32002c2b386e4866700bc2ee8315281d0a66971802f0ec63ddc19941859a2a25e2086d2e30f8e00443a68303009200bc1728e73021a061406e8f770ef619ac51b8b810cea25b20c2d2e30f8e00441f6802f0ec61d940c28b810f6a19ac24a800a830b0fb44b4896f11021fa48c78fa1084d043697187c700220fb41818763005204543358b810b3a25a44b788810fd23314728842701c23004515407594d21dec5614069805a01a43c6810d00d200b405284ab005e1d8c51e818524560c3c99a830d152239142228a7f15b2151c2a5845d001251ac37786c30f960dc49cd807523a21c64070875927fe317a0c2c10d0b3601a2086c069005e165456c802d00d200bc2ca84ab041a043436180d50f960c3c99a81850aaa10fc004946b15fe0a6c389410d8956083401780d5085901a601684ab005e01a4086820d0532035487b842d8bca355c00486c305370e149124299861a01a414c8aaf005e48ac255810d041a3ca214cc0690ab226fc187855900d228f43b48a91061a29fc4d693a2824f01e42a84115805e1774a07410d95b201a601684ab005e1ad435c806903fa00bc086830d266a1224222845d0e390436186830f236901a601686b9009200bc05684830d6a043418684ab085a0c3c3e38ef9058e1d8c4f38765002238046ee896911020d444eb83470052307410f896d19de259c467806909be1bbc19085310ed24cd408a868d088a1174004946b0b96355c2a685b105460d040a584372b1a22ac3788910822b1bbc01787630d3a1b9421f85490a9e172c4be406980223804024802f09060c3c01484ab0ec61d944f380691bba25ac68a81150e3225743728d57194104560528758821b00bc186922b1e5102b63c7802c80d30b1c00580a500d228dc4bd94a9146a28a45198a3b0b021d642fa8419060612bc2598801128a27c42e887e9038e18542884069814a1da40349379154e292c8ab85a1053501a653c89ed155100b6052802d021a049c03480ad0f2a438c1c48a3f14ae2b1c01786751286216c6368655226503f6017858f156216543b488ee815b0434093802d061a1f24017858f156216543b4803d11dd01a6093802d095600bc4e680ad0dde012402f830f06224cd42308d430ce23d1419d85551e6e03f4008873900d24c4437640fd814a12ac3d68e0113b2336408a405f80be163c07e4127821a049c7a78abc824f043497184f1024e3d1c093810d09e24b8c01781e708c208542289102842b020c03f93aa824f12ac016810d09e2167c971802f0b1e2794228812703de440c0559311214e1cb40308cd30a0219ba093c10d25c600b468e81270e8a1f22093c10d25c600b468e871909560854278859f014a1d8c093801121a617e481f92ed053225aa278c10d09e24b8a10ac02f0b1e27949b34127805e163c5ce89e5009a11441c641158ec61d943d98010821b00b40178115021a0854093873a8e9b293c3bd8a428e770564256c70305ca1f1c00882cf0ef637d451b4127805e00b408a82150956165470c87c7095a1cec09085e50bba355c7d981450912119c2b1812703de4e244f44121805e165486c85510f5604842b984890196119c18d8d528e7700bc2ca87a521b2154472a8121091215ca256c02f005a16540a18115042a0434270873b095a159e3d289df160112b60168115021a085401787c700221c0c2ff814309c212ac256873b0cd618743b487630eca1b949d786eb0e32440c04788d3063e1a643d5896912ce11bc2e58d57180a233c2d893690ace04fc20380e10382070c8e3473b8f8e004438185ff0ed21d8c3b28f67288611bc4b48c050b021572349d5350eb61dec9db42cb8f560b2c6ab466b94c61dec55a4215805a00bc10a83891c3115265548a4b223e2ab210ac21505ce00b410a9335021a0c448be843f061e00a401780a50ec615242aa80d706721eac15987c70dde002c99e80108a9300b4017866b066a15243ca466b805e179400485cb095600b42168115042a4cd4086831122fa10fc18780a50ed2154c2bc87c70f221e940088e010682126474585c72b1a1bc46d7429b86060a6a2e3d1f30eb113860419103251510b6187802f0bba00342e084ad06222d9210ac02d061e12ac01780a113aa138410a85dd02ae2d942e04215805a00bc27084fb061e04343e38ef900222dcc2bc80a10052045405287690ec61d94700842d1c123a2c38c873b12d2259c4b688871116) (ReplayFast.packedGroup 6 0xe625587a7085a02fc01c801501c612ac5008e01041a00b4052929300161aec00887670ec61d9487f896912d625bc6528d150fd23c243418ce1045239441ac8852807302fc3d383b5002a038c2558a01005e3804008820d005a1d943d4803f21fe4a4c01c896f22221a6c3f4897723b246aa01cc0bf0eca038c008801509562804700802d0ec64d7c4b58d1512d232943ca8367041a02940968038807f4ebc3758b5d141207a201cc02d017e1d940058039007e29ea01cc2bb14ea29dc01c8a2c85771d8c052876712d2329434084fd12d6345444083ed231e24444528347053104b63b380270392002c6278bf91e11005605f802f005a12ac106812d045a163c05080e30022280405287670ec61d9415d87eb21b2154c4e5800b1aae2e84a8780cb1c8a1214339846f1a5a2564162802b169a040400a808f166e0f7c6b9896912d6329468a8d58805700ac31142bb81c602fc017802d09560834096822d0b1e02840088a010ec61d942308fe901c20404a50831b03e200a415d83330ade17cc28a853900e61bb44b48939001622044298e73231d0cce3b286070ec612fc005940a8577188c7c6422d8b1e3d8c7f48fa50a3104b601783170b1e028402481b318e1038e3e380bf8956038c56c9391045a02fc5698701275e102c7b040bf805a2b340718ad9272208b438d80a5017e329449e879f025a2aec25989231a7a248467788ad1236222c53589a7005e1d943ac829905761bbc36585a70b421eac31a83b50af20e6c2a78a9108c646aa17bc1cd038e2032116c0bf194a24f44918d3d124233bc456891b01c629ac56c812d157600b4566802f0b96355c151822d15a60aee77b82bb155d0b061f1880c857700bc25984b5134e02943b1871b11ae31fc51e82fd0b220a6431985f30b5617ec7438571101a29fc96580e1078605fc1a980b906a90a660e681c70fb908b60718ad90f964e4401785e71742172c05f892119de04b455d84ab12fa26f455740bf8f96038c9c88ad9025a2aec0168acd134e0294255802f0ece0aec54880bf0532179c6ab8ba1054608b4160429985762a440968abb017e169c2d5802d159a269c05287690ece0a64569822d0e361bd439a89390f3d0aee0719391005e0aec569802d159a12ac0528763199211bc7228b288577038c9c88ad9095600bc38093691aae0a6205fc7cb01c629ac9c88ad9025a2aec0168acd014a12ac3b38a910576172c3d280bf05832b4c3728719137a2fe455740bf814a1d8c05f42bb81c62a445359391025a2aec0168acd014a1d8c15d829915a602fe664846f017d0a66071939115b21c0422a8f60817f269c052802f0ed21d9425984af05321c6c51185b1155e17cc2fd856f0aee15e42c880e1147a235c4818905104a345405f87d68577038c5358a9115b20edc9c8812d157600b456689a7014a1d942e882bb0f563d843778ad30e360e4a15dc12d1576038c56c8a9114d64e440168acd0f4e115456983e507aa0b1415d82c1095600bc0719391005a2b343e58ad9014a1d8c3d3845515a633242378e4517e2087c38d8a23155e0ccc25b87c1232a1ef417b44b7805e15bc2bb859127c24f4222ac4ab085b4ebc205c8d30dd50f96052802f0ec612cc38d8cc9031e01842e884dd134e11e45578bad0af2164451e933706ee24144858d150fd226743eb43938eb224ec4458393050a0e6a14cc8fb11260294255802f0ece1d8c3b283b725f60e6c1f086cf053108b625784b5014a1d9c3b1814d0e7a052c406873104590e4e38d84af096a1d94445892726c243bc39e828307320e3e1f2880c866700bc52a80e3272200b456680a509561d9c3b18cb105331a0453f846f1c8a11420cdccd91681038e14c80e315b200b40178763066628f40e7819b0b96355c107830d14fe0dc435e804711ae240c48588810fd20c3c54883e11bee352a19ec6190ae1066e0cd80e315b21eac1998a3d053204b455d802d159a02943b387630b1a1af40239337120624146528d15071e1a0c63f821f05f209bc19e8272871f00b4566819b09561c6438d86e515a50cce0178ad9053204b455d802d159a02949138aaf05723bdc475891317fe344215cc0d51aae1ea414d419b8dde0a640718ac515b204b455d802d159a269c052802f0ece1d8c15c9227155e26b494a847916063bdc39388eb180a066c68a8903094e11543b087db0c690c2e6528bf0857328f4377829901c62b1456c812d157600b456680a5005e1af40238bdb266e240c48288871a2a1d643b087190e360be45698b010e12035c57586ef088e501c32f830f12ea102a14cc30d005e038c56c82b91aae00b45668a5514fe08a4255830b0e321c6c56986e50f4e2c0414c80d707260862185c30314fe038c562802d159a02943b38cb10fc2329432a893d21510ae60168acd14aa29fc11480a509561d9c3b182b9124632c45f8871912b90ae669e94b9061e2a4214cc0a5005e1da43b390f70af2164455789ad19d90436032907681c712ac1068ad8815b1da43b38e5280d32f3470f402d815a00b40968aba805b02b4016806927221adc52a8a6b15b20294255802f0b3e043456982990616038c3d583b506ea0c0c15c893d1286251443a86750fd228f421481c3066615542309215077633c2199c02f016602ac1948461165d038e0178ba10cca153c2aa80e323a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5405f802d014a12ac017807b0102042c01e800b0ed21d9c51f8acf1562329c86e410b8ed21d9c0088a3f159e2ac496d927721b90206017840308a21b947228513092501ee2c7845108c20c347b14053817e005404092e300a6295c35d8343007200b405284ab005e28fc5678a6d06da04b42c78f6308c23fa4070814115aa01ec8dc846f17de462c28983df0f8a05a203dc02f017e04b41a1802d010200e42c78f631fd2062c8bf8d410b96042c00a84ab25c6014c52b86bb08c2050456a800b01c229b45678a3f135602943b285f31b1624b403d858d0b8e240c55e810d09be1bd465284b5033f35fc4e2418b9f4a3fa20a0c40316525634337412d802a00b45678039147e020497180bf014a12ac3b4876715624b9c6ae88eb123e4d1c5fc84031a3d020602983430072005405f802d0102005401c8a3f06e200b456780bf06860294255802f0ed21d8c123858d0f9200f455e80fd11de4cdc5588903104a3294078810d24de04742a980b3023203842b98b4d08de3e549d7912e823b13cc08acfe70e3903c66a090d9016651a47f44081808e3d42029c015005a2b3c0528053017e002c3b383ae80a7005401684ab00a6020456786eb0dde2b1c12a87190dd9020600a805325c602fc1258343007200bc1878081057a1c5c93784f521b246d2040c01500a64b8c05f824b068600b405284ab0dca0c3c38c811d0051014e05f801500720d0c4f1802d014a12ac3b384030dca1c6451f8acf045232c402182b6807302fc0178595014a00b400a8039004e014c1c18a570ece2b3c540808100160eba040c0bf00a60e0c00a8a81005a2b3c01780a5007216540138a5709561d9c20186e50e320eba029c0bf005a005401c84ab00a600bc01680bf002a00e42ca8f2d0102032c013805108a20c6c99d4081817e00bc2ca855080a700bc02981910a9a020403284f701e207ac33940f180a22c6a040c5ef00ce055c77a806880a700bc70c8595248e154c0c6939d213901462ca819e80734b8c01780d5007216542a8855309e60c3c1c48e1915ce04342f783db031a528a01cc02f25c60e2435f8e18802b02fc3e380bf00a2005401c802d00ea04b43a683030d8a029400881150316014c560953d1a320202029c0a5005e1d9c3b187650ef6260c5338f1f067e02044b4896b12de329468a86811a763abc645846f09fa10d425c86fd197e232c3818873000e014c24e80f1038a05040d5418b8eca0b94303877b085d04b601680bf002a014403a802f0ed21d9405087030f8e004408a9317183e1dec5604075805e16540fe82b921ed014605f805100ea272408ac015017e038c1f6831505c9038e1f3802880eb0c3c01487c7061a345a028c763017e01d43e38011095600b40718723014a1d9c3b287b512d23294340846f12de1fa44b68cef180a22040968051061e00bc3b485dd022a17042bc85f3064e0c340c54051805a02fc00a803900ea1f1c00887630eca12ac07187230f6a25a4440896f0fd202943b38ca50d0211bc096843509fa25ac68a8967119e0c3c01486c50ed238040f48a35146e25ec0288c351d5e0ee446441e9817e01d43e3802d00221d8c3b284ab01c61c8c3da8969110225bc3f480a50ece3294340846f025a38044b68cef0ed2307c0e8c58d064d04b601787c700220c3c01487630142163c2b9830d01c2279c662929f2b01038e1878029005e1d8c3b280e3254e23542c78115156d038e51c896d12de33bc3f491b114a2028455592730b06324a03ac015005a01d407140818ec61d943da4051814a1d9c3b1876512d2259c652888b0d061a041cb839909fa10d416b81df029e053428888c70aea014425c4075802a02fc01787690eca1f1c00880750142307c3814075817e1f1c00887230ec61d943da896f0fd225ac68a8015014a1d343498f330ef6137c05f80390d8a005405287670ec61d944cd8a65146e0ddc3e380112a7a1ed44b4896f194a1fa434088af223623a201fc44b12621bfa01cc0bf0f8e02fc0178039014200fc0fe80bf002a00bc01c803f061e0284006802d014a004400587630eca01d448f896b0f661ed42fc8d0680eb00443b18c69005200bc2c7800b0ece1a04237856f0ae617cc0708de512d2220418695071df2279c957911f2b0100fe05f802f002a00e40508011001a002c01680a50ec61d9403a866b096612bc2fc8fdd12d225ac6528d15007e0202071cac10ef6299a040c0750e9a1d8c3b28fdd12d6345417f896f0fd21a4cab686f11582438451b8ddf044e46c41e1870e807f01d4017858f0142002c3b387630d261bc456092af170e1a0201cc0bf001a3804008800b002a00b4052876521fe25a4652927f00721bc457b4039814a1d947008cd921fd005605f802d014a12ac3b28a0101c6004400a8e01007200fc00590ff12d634547cc80bf01c600e400a802d0956280401f87ab0b961d9405f8011005a380487f896d19de25ac68a8969194a002c05287670ec61d9469291c715562ab44c98057053100fe500802f1c02004410687630eca1c047b093f50dca1bac01f85e71aae020438c851305261aec3c6878f03a21ecc7228029009225bc22883e70fd2181c87d8b128073005407184ab017e280401c878d025a1c0401f412d805e02fc2ca85791c020044016876521fe25a44b68c0519de20a4649913f064d) (ReplayFast.packedGroup 6 0x1c2410291b1084228d41da89db0c120a4c45a830907f60b2a102c3ed01b229341b78785113e226c4408b6d184e1ed4553871900a615b401441ab81b20044526836f0f0a0fb408b8a990356227c44d888116da309c3db8aa70be643646a08053237210fc80b8028835703645268011038a2ad488f8ab90606045c54c91b1084228d41da859513be0aca08bc01101b229340e28ab5132e1de41028a77157a3f240d585cb0bb20cfc08b830f00520fcc1fb836b2362410451a83b507121eac159870901a208621b5c36f06060d6c1f987851142226c68a8b6d1ba2264425287f718d90d6e3c2874b1cb2312a08bc1c5156a1de42e5833f01b23f2453b8a4d132e298c100836b205a0c0c67c83b50f560f5437781170c524294213433f838a03647e48a770f0a293455a89970ee2381c1878a63205a08041b5830319f20ed43d586ef0cba243448b8bbd16da2c143f4893b132226143fd41ab8022071406c8fc9156a29340d587710ee6381c1878a630b0e41320d5c011040a29dc3c2853101b229341ad830f00520f6c5cc836f067e06ac2c9922b0b0e15bc2f9852887ef071455a8ab907cb002c98d43db840a29dc06c8a4d06de081453b801106b60c3c014878501b2071455a81ab0ef2115c2c3853b11b2237c5b68b0512262504404435b8022071406c8fc9040a40b41ad83d594ee03645268a6306d6071455a82010f0a14c45cc8d991e0a164c70a435b840a29dc06c8a4d14c60dac00881c5156a1de43c2860904aa08044cb811716fe17cc7008a350b26342c5944205861a081219fca3501b229340e28ab50557162422b9140840b0814531853101b229340e28ab51d82058c51a4205838a2ad43bc801101b22a9c3c1830d062a18220eccc6d1fb63ab206ccabd0f8e076435c81c5040a028c02380d9061a280a06cc1d90d7208140518a35039e004406c8a99067e175c2ec81c5156a265c53b902d06e20aac30186050f620d6c40142ab802240b40ec86b9040a028c51a81cf01b22a642c381c5156a18d448188ff117a2db480a8d8f0f71081600880d91532161c0e28ab50d5a115c19f85d70bb2076435c802f0496265c5538b991c020f5481682ab040a298c47f8939061e39044018e0713010f560ec87830d72036454c831515da341c703846f1a010aae2c3899714ee40b41b4820511fe226c43888b9055641ac2b542058f062db460c87b91b1e3eba0eccabd038a2ad455b86a10c72036454c802f067e172c125899708ae17642eb85870f8e00443c087231dba1bbc37e87f70f561f4c21b83b5110e21d445e8ca50fe22d4c80a84a91ad607642398045040a465c28b40d981b228d40a183d486db211486c40d981b2298c186836c87ab0f5455b407ba1b201ec6a040d9838a044c19083d5156e03641b6c36d154e29dc6fa913887ab0db45539139038a554c55a43598716386219fc33f1532071455a8abd01421f1c55380111c020d6451a81432aa62ada1acc7830b0637d40e78a770c6223fc5b68de506b10e6e2c790d90727272c2f7436d81422af219fcabd067e28d40e28ab50ef2092c2c384570f8e00441b68ab717562a9c91e8e0120a10db60e28ab505de1ab422b85870ef2265c31c92b90f021c8c5538edd0b261bec58587d30a7622f43b990151aee399a19fc33f14c62af418780290b16071455a89970f8e0044060c1cf08ae1ab446b8bf51206240447f80c111ba36a45b68c890df60fda19fc0c3038a2ad46e48ed4866704bc3828dbf0e7234741878f9a82571aec43c8387042604d40f48047025606ec1a09335180e19c4164845f025e1c520e2c1c522710bfe7ea8636857b1aec02785e914090aee2c99111009206cc0b141c5838a2af212acab70f0229dc81684c083d3084c35d83871e760c3405d41c5838a0c3c7038d0704aa2a9c5ea8969194a07a435d821316ba2ae409a8387154e288c55b937f139a16620f4c1c5061e341c7038255154e2f544b787e90f0600a452691b1146a07f40f4860c84ab07141878d07005203a45268255001607a402881da84ab25e43068939128a1e043c28b6d0fd22adc53b88c5236214bc62641e980161c8c0d38ab6838b298c0e280e9149a07a44bc89450fd239440148255156e2e4c18a8a7684ab071407481e9149a298c4bc89450fd2394401483150b922ca20f4c00b0e462adc35a81c8838b071455b86b503d21c640058db50e0212620f4c1c5156e1ad43d68e01154e298c0f482550716009c0a1857917320aec5eb912704760adc2898125235d0aee3c18a77205a0da489192f912d211bc440841523e10ade35a8bd7224e08ec18a851306ca408c17a42558d6a28d46fa87e314ed07a60e28ab70d6a2a9c3c187ad1c0229340be8a1b171a1eca0e2c7ad1c022a9c39181c5149a0c0c354940c838b1c8c55387ad1c02071453b911103d208344818828841b329460284c883d3071453b91110af21c8c55387830f5a3804a1b8a990d4e43ac6028fee838b1c8c33b87ad1c022a9c6fa9123146a25a40139437180a15e45cc88c283570fcc2604169a84645d20a0c445165104b6390880c823f395c337410b81660ca205fc1cf06f61b1c8f0811e814b0a0c13f880c810317cc2e28e0080f72edc7f4405393ee3a4c7274039820a2d32016c7630c1a1d3200ac015005a4b8c0298f06805b014c00a8a810072)) (q (ReplayFast.packedGroup 6 0xbc3538039057602bc52b804915021b9c372830306de1e2411493050ce607cc4ac82570bb62f2a0e2c05f159e00f4063808915462d8c55885930a3e161c70e802f03da00e415d81c514ae0124540876d12f20dbc1148b1c83db161c3538ac70292411c4a782ef11be1bec68a89791615071635381c4833f017c567803d018e02245518b6315621a9c56a800b0c822c7c0e28ac68113017c56786a7007a031c0448ad5001619040cf8ca715624b9c2928312833f017c567808915aa190400586a7033e071601c82bb14ae0ebc540419f95aa19040058a1b007a031c4d58ac725621d6449e893b1286221c652892719de4d0c5a1801525662d4422382a521b2172c0cf85f31f2a18cc16682f6833f16548dc8e8508de2a043c48cc88113017c044819f038a21140c588c0838b00f41cd90d900ca13ac93786e5275e1cfc7ca808f02022d320cfc0890b2a017c01e8039057601440578a6d26722ca418d84611e5a043458d40898b2a017c56786a7007a031c5588ef711d6301448989031a2225f422385cb0a9d017e01e805f028602242ca8a5700922b1c604848314da4c049718d9d15aa1ce4422819f18da1bbc067854f007a13ac1c9419f86ea24f44a1885710ea33bc8e18971043e2a4c0958ca71562160431785cb1656155a095d1ef26cd017e551805f14ae00e40278ac707ca2b5202fcaa30b0e00f470e802f018e092c359812b12fa18bc55885f30a5e017c5638149208e237c5938d151226287c6368979093e2b54377871908de262491d81ed2439017e01e8e1d1546161c017812b0c5e17cc31b81cd018e25f455884c7077e1acc125851f13561ad402f833f0b9229b456a800b27521f740eb893d11ba21d429f853b193e114c224829082571acc063851f1206241446e8d150a76052463684470dde316a078c03914ae00f451f858d048e03c435a80891c3a35d2078c37b0b1a1acc01e80c7159e19fc83f85cb1c3a2ac407890d9104e111c9eb40898072295c359805f14da1ad40958ab11e8e160410f81e7088e022451f804306f2268c75940898d6a04ac01c805f1e8e079c2308215043e2ac42c0803d018e14946538a570d6629b44d58e190d360d9c5408e3706061e2c33786ef0ec20224523893d128611c4843885719de03cc12b8f831cfa1fd2095c05f14da1ad401c80490b1e3ecc0a2846f09124d9c01483b702561aac02694a1047a1d1468e412b94ae1acc51f858d2421017e01c8049007a04ac0288a3f0b1a0c3402f8ff082571ad401c8a57007a031c70e8aa30b0e35d451f8389181a1e5455884190e32002c5cf833f06663bc45788c5a807300e40cf812b14d9067e35d819f014628fc01e80c700722a8c70e87e4833f00f406380391546147c2c38e1d194e2ac40cf8e612705067e558803d018e00e45518e1d005e1aec02782bf001625f4481890511ba34546a8844719d60f543ac40398d76067c01c8d03009e093462d8ceb0016334c0e24039807a031c01c8ab10a4a329c35d8359147e16341ed419f807a031c01c8ab10a4a329c35d8359147e163423083db00721aec1ac825e80731aec1ac8a3f0b1a091c5ce858f07020e1c0cf8635125a17cc2e58b4d21b2154403d8ff5009e334c01c419f8d762e741c38a6d07022a042c78359048e28fc48189051216209445e8ca51a2a1fa46208a93057a2b5417d800b1efe1d6415686ef033e316c7b1419f86362e741b3858d007a26ac2238909093e03c45678473021a067a01cc6bb06b21184337820907e6163c01c83bb1fd10fce51f858d007a031c6538ab10a4a097c1edd383180a240c01e85f1018d097e01e80c71562149435d825f1c8d0bee35d8359007a031c3538acf07aa118423182fb19a619bc01c858f1562391c292825f8476239201cc2090d761e5412f8e471a3a47c43de8039168d0bee35d82fb00ce1bbc9f843d58bc233ac03182fb801600f40638a6d0d3e1acc3538a57159e09340e2802f1c3a2a8c28f82fb1756255a17dc03d018e147c2c386b314ae1a9c5678ca7156234947be8903147e23742cb8d51092e02220e2c2fb007a07141ac8047147e091c2c683d5194e2ac44f8852505f2320c47243d5807a27942c780ab214d0bee01e919f13aa0d642c782fb214d0dae00c848724690d0e18d86b525850cfe35a87392476445c5cf8d1d1b6a1ff4372895d0dda46cc8b291c904850c261ef8396857f27340954291817a031441f427384322aaa138c2191495095600a92fc843716bc42840db979a036a10cc5ff0bea004401e80c6840b17741598b49203d06d6149936909861ff4265802b0add06b62428d70835702cc478415b8bca355c2ee82910999045e0d681b50275036613882bf04e5031e89d801101b229340e28ab5022e2a640d5916d1c0e0c3c7e48a630402056c55b93ef14ee031c35f869a82b7381c1878a1b0eca03640e28315067e355c3d287a9052622d40ad830904360b2a0d5cabd022e2a640d58a7704320c5410240c7946a0c0c0638c5684330364526837b06ea28d40fe8a62840b06ac53b80111a0e00a406c8a4d0606071455a8205061a12445314205838a0c3433541ab8022045c54c80d9149a07141a1836f07da06ac335830f13b600a451a9171236234a455341ab81b200441a18a4d06de09543c281c5156a0fb488f8ab90606045c54c81ab1aae) (ReplayFast.packedGroup 6 0xa41878b2914b606d453b8f21142e1e648438c7b07de039a0dac5dd040a1e9c84041ab950204f40d58a83009e002c53e80a101d229cc98d8a7883571eb409e84d314e62a040748a79010a28b42c489870356296c1878a710182172c851800d13de183c4a4930b0b8506ae0428a2d039e134c5398a8101d229e42c480c308ae2fd4851865314e23be44bf41a78ca6428a09ec085145a069c53a858324b206040e78a7b02d204f431a8773007a23fc5418b6d26bd069e0d380a11501069e54087c7035504f60c08a751e4205a2042c13d010a296a09ec1a713b6069c2ca90f705722a02042c0850f1e069c2ca813d0d763c4c53c8a7b15021f1c0508a832aa629d209ec0850f1e069c2ca813d173629ec54087c715061c8c429893916da420c0639371102d04f6042813d150102160d38595010a1e5209eca4514f206f419082e520b20c0c3e38201036a1abc54181a70b2a012435f8495027a29dc53a846b0e3215b46ab8750837b29f40059012834f2a043e381ab14e62a043e38a83034e161c0de8a772146376c3178bf3042906f65398a810f8e069c53c802f0ca6003453881bd0a362de45228a5b034a41641db82dc837b2a0c3cd8a730b0e261c0c08a751d86359472689810a5225ac4b685d70bb234546778e411005069e0d38a7315021f1c54181ab0d6a2e2453a85030b0e29dc851808912f906ae5418a7314f6006c94c8a772146376c5fe41a795021f1c53981ab15020e2c1c483671506376c0d341b594b606f453841ab95020e2c52283030712296c1b3802f007a0eea042ca81036a02140d541b58bba09620d5c38914b60e2c52287c7150629e41ed81c903561c643918a7b0d2e017c37341ab8b2a0e2452d838b148a1f1c5418a7907b6072453b86af04020d9c0da83b50f52097478d896910ea42f40d5832884bb1ea41da838b148a1abc1c48a5b04021f1c54183671f7243640598447065242f443b889f12d22c9c42c8e5104ba00a20dac7c715060e2452d838b148a29e41ed87ab0b960f943d5815b0bca355c2ca87c7036a34b4233856287cb29dc1c58a45083229d21edca7d129a404a0e4c5950acd021653b87c715061e646ed838b071207244a6885312722db4042834319a90f562a8854f01a6118c3c942598b2a154401e838b07120d9c00686250ace0ed484080cb0636096406d8bc71825069e5418a450606296c298877d034e428c1ddc653001a01a45388ef9092229e20d3c531148a32bc48189051216237468a87e910a639440058723005229ec32981a7042a29da12ec30314ee1eb4841824b0f321abc3a491c304ba29f410f8041027a1a5c6b28719063d0e8633a894318d90e6e267912b0aaa2d9421f8be1011d0b0653587a1134e2b149c8901d10de23342b28c35058216b21c9c02f1542147c44c4379a0322b9427a837906f700e456c437984262e84004866686db2d64345436384620fa41a7433f80a20ccc00d8a9d156e161c2e685f9061e14a454643339ac20aec951431396ee00bc3ba92870a7614fc2188453052219243228aca85f72d6c3094295a5360a5204cc09906a10bde3c18a611ca2292a175c06b0dca16e413a42cd804a00842a142bf82622aa215ed20f1f290aa68ea85230aed097e200824d89160d8c2bb42478a5e03ea034c01b0ca601a211ec09b02de054210ac9a114f1054e0a9882f0a2101a65e68069260a316a104cb81139107b668a800b12f105761f085cd0a62011c01c815d036e25fc43c80e903d229820f3c7891745057629883490a6200bc01c85cd0a3e235c48188ff11ba2db429d8b810f8e057209ac30f00521e842e6859f069216640f3813521c649643e380111a36380448e819e83cf00a41f085cd13ce079c5198a4b11ae3f4c8d841e780520f842e6851f043216fc0db8caf16c610644818a390e3237aa0eacf5b1b762e020e2ca2b14be29942e68dc91341067e1a48a31146e3cbc2e68ba2831706240ea41498ba6114c25784e6821b12d4257827f107d041e3958225198d03c61548e4e815f3a1457785f308de52443d940a79e8e21940f34089920623fc6028b6d0c26029c0b3403980721f2202fc2eb1b8500e602f8039147e163401e80c7048e02bc5588525011102be01e803901e2067c123805f0cee2b1c3568a3f0b1a05240578759128633bc46b86350b9617cc03d90d923720c5c21f8106815f163c01e86ef256202bc39f8741011e3e540c591b921b23d8c46d810d06220c3c8b540afa5621bbc01e836d02f602ba0cfca3f0b1a186a0a4c00b0e3200f41b6810d24de05240bdc4eb0dc905260058719007a02be422839a8113329c0b48ab080bf00f4044805f141d022601c80f1158e1ab451f858d007a031c02f8ad500164ac43ac893b1286249c677933719e9017e04485cb159e017c01c80f1158e00f402787391fca211486c8ca681132b3c01c80f1158e1ab4044800b25623f6401c80ae811300e40788a3f011202be482892c8113013c52b8043158e1ab42c688591226129c2378989043e0e8202fc03901e22b1c3568a3f0b1a00f40178e1d1546052482388df164e244c50f8eb315aa013c52b4039807a031c4d5805f159e02240178e1d1546161c28f81c500722b1c0a4894f05de2ddc37d890102f500e60e28719033e017c567803d018e02245518b631562164c28f85871c3a))) (q (q (ReplayFast.packedGroup 6 0x2fc14b806b001e0ec418780b70636074c149831502f615542a785950926043c642818b0382018c30e804f00261c5a0bdcb29010210fc05f829700d6003c1d8830f016e0c6c0e98293062a13dc0bd80670b2a0634249810f03821874027926f00271e34009408180722ca405f86e11c8a0c1c149844508ba019c223829700d6003c37783b1061e02dc18d81d3018e0c5404287c702de02040088d650c3a1e640b8810f008e07040c485510af21e443c682eb230610bc5e1935f12d2221c602865b201a1dd49e7430796520c3c18a92e302de12b40b8c5950abd01ae0358b29017e0a4c0b8843f065e15520b8c0bf0dc22ca40e9844508ba00e43e38d9480d702fc37083b116520c3c18d81d3018e0a5c1498315016600e43e3816f0e022c043838307010218740088d6500d6034c25693090f320214237843f090e011c2a7949326be15e43c8896904d630145e1861314c22aac5548a4b109a05c20bdc54f139e13dc0bd432f9aae00e2157c7ab0071074e14b82930c42468404783b1207902fe05f90a1165102fe0e980bf016e0c3c59486ed0882153c2ca8c851ede2a120e9c0b71bde1b9c0cacb01007102fe0ca80bf09ee13ac37440bf816e06546f780be832b15544489406817f2ca48c389c30bde155205bc3ad017e0c5459483ab016e10241ed86ed0886132c8dc83dd0c4502de59483ab073e0c3c05f80c707be0c54042839500721f1c7008011081a35943cc87b712ce25ac4b788cf1a2a1fa40e981950b961e946ab92a50dce1bac05b808f0e321d3c2558443032e316c2d685b30a4a14b443e899315520da44e888af043e054434c882d0d3e1fdc3ac41958f8e004418a8d650f321edc4b68cef12d634544b388cf12d2220443a842b010a0acc3d58f610dde26bc25692e1032a0abc376871926a50abe25584410b5a153c29285791969074e0d891770b2a074a0cac16b032a26bc0598afd25c24f041a882cf0b9e40ec505832f055e10dc29080f301ca28ca1eec3ff07fa003a0e5c58f03950f6e4609060817f02fc01c419383260f721ddc7c700710e865548a97019a252a17dc2fb142d0e762e68faa8737173467f438d829a0b96437951285bb266c3508bfa815b160435380ac85b7071c1f88422804700840118328858f153c0bb855484bb24f42dd40658f620a744508d1501be019412e429d8f620da42148d6d07821612032c7c7007a1a7c35386b3159a29544848b2913ca153c336912d09da019426a425d8ec21d7c37787190f560e7c3e2425987c231047b492fa84a3004456d4235896a12bc41f422d83e63d6210ac3c30659081623b81c9853218da0ded4a1172d06d699a83371aa9069e37d86fd039a24cc3fb839d03be145a0d1c67d0eb105be3d2816e83031eac0b7c6e70526355a063c0c71575058629d853d0166318c29a415381e61a1a09ec3eb0a21026e1db889f113a21d4445832d072e4bec16d81a3013605bc0a940e7a6220a7205fc1b51651024622d854b0ce502260428a7e80cb1ce401e82c30d2a1a5c9fc8569091608d491d808f24a62cb48b280650ffa2572042ca8102c202443d680bf14ee420c4b68cef1bb6021451680890b9637a2044c09115021eb405f8a77210625bc3f4896b1a2a29ec3918089148a039c53c86a5010a28b4645898d1ce902fe54080bf0bba039c05f8091010a01ec0de40e7950202fc0488a7b010a02245228a2d01ce00f453b907f14ea01ec545822c81cf024453d8a830e464a640448a450d5202fc0428a2d008616340c080e7027a01ec3ba88e114e906060428a2d0b1a02245228043012229ec541872325321aa43b88a1b2052076c23c8a74827b0214516858d150602fc0488a7b01ce01ec53a818119f9039e5418091253202fc53d8085145a172c2ee8ddb123902fe53980910036428c53d8089148a02146b18a2c812302245228085145a024435a8a79017e29cc0d38a80817f024435a8a790112291435980e7027a0214516858f081219d41d091571502228c47985f31e5246c491d848926ce3be2048c0bf14e602440448a45010a28b433a88a3150246c418787c71df102fe0488089148a0214516804301ce156409e8197130e162c1878a710392209c4508905017e39d446b8819077219ea0e4c085145a162c0448a4506061acc0218d1510b2244c2a08761226612a432b8a78812302245228085145a010c4f380e714b60e345ce879514e615e406180911d82209c2a08a7881cf039c3e38a8081cf072407381bc839335940c08a7514e6021451681c9061e194c52d90a3187107265418089148a02145168a711df249b468441bd8112021416341ab9f6a0e6a09ec1ab14e60224522813d14f2021451682c722ae163c2f985190ae106ae09e8a79150202245228085145a069e15581618f8e2a0a09eca81010a02245228a2d0d6a05f400680e714e616248518d7481cf1ad40448a8102fa002c0428a2d011229140fa885281130214516813d1502073c0d58a750b06060431a8903121623743f4808914e63b0c2cc90e30f8e53cc0d38250811306ac0c08085145a29d42c1813d1502073c31a890b0fd223fc5b686b913aa039c4e687c71506094404489b3018e29f40b0820481cf29e40d58181010a28b453a85831502073c31a88ff16da240c6028901130e1f1c5418d650c1626cc7268fa314fa) (ReplayFast.packedGroup 6 0x25ac68a896910ea55b41e783b500da2694059875f1ce640ec9db4115801e033408080390dde004c8d585e5062a02143e380110f0a286c005800d018e02dc18785f90f6625bc3f4896910ea55b41da811500da38641b383ed08424edc18186f114a504562c78b9d02b204843a94101819a1bbc18780b700261ad462d866f08c6118420282c5042e46ac08f81931a8103360668013061e02dc1a1407f8b5a005403f40cd819a031c0078156819b0eec18a808500221e14007800b016e286c604819c816f0c3c05b40bf8b1e072c08a8552816f02dc01c4081980a020205bc01302860c5457e86b9001e286c042800d0142002c3e380111aca0c7c4b48881048a087c036921f23e24a2c02392dd235e1e44618406d862a021457e87c70022003c005800d1aca286c18f896911020b3c122896f0fd2259c4938c0510ea031c25682bf00da02062928f4b10de18ec51d406d984a2ab45198b430f2e0fb483588af07f20b5c40640558016286c51b8a3b0c761bc43568fd910d5004e01c87c70026015418a808500221e14007800b061e194c063851f005e286c1ca83ed0f6a25ac68a85cd0bf201fc487405580221ae40098653061e003c50d800b062a02143c283ed0f6a25b467780c70a3e00bc1ca85cd0bf232dc040807f014628aa009c653018e00bc0078a1b062a02144c78a9f00720c3c0058a5f06d20eec008878507da3d6c5c089d112d2259c4b5896f043e21d44938d150fd241ac457801300aa2a6c45b863b15be2d0c3fc84af03be0db421b40558f0a03a48f88b99152e11bc9f992f88027002c991400f8072003c32980c700aa1f1c0088799062a02143c2806d0636004c05f81010f560f6406689691652055445a80b682ab194c1878881018e00443cc8315010a0e54303810f8f0a031c017807f172a147c4f58fc28203004c59491ab098a332a066d35f0f6622d438c8b29048647ba05fc9c9001e194c2fc80c6816f090c244904b01d501b602a855900260c3c0078653018e0c5404285cb0f560ed41e791ab0f8e136400887850f320fb403687b50e320e948c3406d92de1fa44b4888110ea0fb43c2802f0ba217344c78a5f126a0da48358b4b065a0b6c1e488191f750156009830f001e194c0638315010a015403685cb0f560ed43e380110f320fb4610896f0fd200ac739842106061734524402b8496031c066808517321e2c0088799184225a460288810ac203cc07a834712de1fa443a802f0b9a297c02c83690ff22e5401581dd05a24fcc03840818ca62e64063802f062a02141ca896d19de01fc6578a5e80db1f1c0368055001e194c5cc80c7005e0c5404283950022359403fc79906d230846c587f9195a25a44b3834703c221d446785b10b5a027c0d0843b0a4220c411e821502a101b602a800f0ca60c3c18a808514be29842bd87c700220c747178cf280ab003c32987c71c0100ae33b802a80270c6c380800f0ca60c543e38b2900aa004c041807f218e06b202acb29001e194c3e383150e021bbc18786dd00da0204244805480db0c5400786530f8e2ca436e8719018e00443cc80850f0a1c04700806d12d2301402a846f27e6184c1d04055a18e1112009c7010dde0c6c0078013052e2ca43e3830f0ca60c5403f808109120152040c0c7002217e40638799010a1e149af896912d634540408a9b153a1a847cf4081818e1e643c2802f0a3e21bca76839b018e1e641b48cad0cf2068a03fc011018e3804015808500aa11bc9f983a107da0bea015c0c700221e6404287850865004e0078653018e1f1c0088799062a021458b831b24a600ac37684ab0886004c1d9813f26162e6470085b7119e259c61040138ca6031c0088799062a02143c2801300fe34c42198055a59e1a52009c0c700221e640428785083e1a74219856f0aee164c28c400f9652003c05b83b100aa1bac22080131bde3db2009c00f076201543758441098a12ac207830f027e0b1c06380bf00261c6418a85cb0bde1f1c0088d651c021e642d990df0f65015600783b1016e01546f7819480ab0c3c00780550aaa153c0c1817680ab11840ca80130dba1bbc00783b1017e1c6405b8315203e02040aa80c70b2a23040088d651c021e643d9896912d6301468a9353057d003e00980b716520c3c00786df07660b2402a8b17020211742308716820315542a7818f02ed003e05b8b29001e043c0b78555020200e20b7c45d02e2019a0a0c5510aa611742f7410f816e2ca4007830f190a165401c855f02031ea46ab82930765003e007818f03220aba007c0b700262ca400784410dc637bc2aa400f877602fc18a80b7002604042ca810f0dd6074c1d293af0c3a0abc2a3818d02820704289800e820301841978550817f004c18a80bf02de2ca42c789cb00c61184220843f0e3a4ebc2b9856f0bbe0c6408085150c4505be594816f00ce117419790d882e32ca4220936882df02dc2c780bf006a0f3401c403585260ecc5949369161a110c01a40bf8b1e004c05b86df21620ecc0ca808180c237bc3a34013862a02fc1498b290026163c035808100ce272c230843f0e3a034c1978fb8810313dc65c406b8dca2bc426289cb00cd004e05f83a50026060401c4013817e0ec459480b703a60a5c18a806b001e020421f80130f8e05bc580861d0aaa05c40c4810f0381004e5948081087e)) (q (ReplayFast.packedGroup 6 0x497486384d90f560ed44f9839703c6148439e827909d1005e07e80c70f8e004401b855927e6003c1868ef91426038410c80291a1225b4677863503860bec23784070c3a0c4400b41298d7230a200bc389001e4cd409c90e30d7227bc34c807d025204cc0e08261002e0f4c1a0412981a204a400b81c082730e24024917d0f1a04e409d80d10672070c6c482b281fb0c3401c8219007a00443c1800f005234244b68cef006e00342ac93f3266a133c07e816713de055408f41678ab24fcc270861f02ab172c31740fd801a133c942895f0b7a1a3430f895d163103b60088783005e08642ac800f00520d9c1c3838906fa496c0428ef91a1203c44b4896d12de0d1c4dd80ed01ea23744408c0519de1fa428e8faf145205cc38890c3234a410421c83b90c2d00de01b803d00221e0c0078055043200a40ab830d0622342499a896d19de03f42e58d2481fb133c7ba81aa806f00dc07e89cd0d6a05f401c40fd861a02140638525001e015410c8559005200e43e38011082625a44b3896b12da30144678d1519de0afc7a58c3512f6160473e8cdd003a200a01bc055006e1e2c040c30d010901561868cd0806f16041868167018e149410c8559001e02140768a3b00720204710803700aa28a2040c6b508b64cd419d91be80ab003c01487a10de2002c6b4893d1276055404040379476003c06390e300161ab402a86f119b203f401b89c882cf031c8438c0512d2002c0b3811482e30af4154825f0f8905be2c780eb2669055600a94888243003c38c8c53052a37ca08fc00f12a50476459801082031e04391860c80ff012403f811d023e0404533411f94a2003c01483b706ea39d49e386631471047603f9071001e227c45088751a2a3c24005810127f60aec0ed803882030c3403fc11514a202141b7800f00524fdc181807f1ca23bcc5338a39067e02de35f8c0c80ff003c014879b113634a45b6801b1702031a009c00f0052021485b8e4f1d7a42ca007c101023a003c32980c700fe192c05b801304e60e6a080c11d0072003c03f864b0201047600780b7152e003c32980c700fe192c3dd811c801f048403f800f0016047c350875912720c5405b8039001e055c005801324b2286c5b6831f1391048603f864b001e0c3cab6877b02ae031c005811f002633a405b8a1b0de21a847918aac823f045400980b704e601fc0078acb0de2002c555831524b2286c04283ed21fe37d488f896b1472294468a83590d3e1d6203fc07f022b0eec128407f80260c5405b9259001e286c04287ad0072003421980b70026003c50d8315010a0fb401c92a712de1fa44b48ca5110200343d68e01018e002c92c8115218a23f41a3836900fe2aac5548aad046e08bc32088af286e28cc6e581cf01ca0ed41e0823519ce477c8e3407f862a021408a8369016e004c0078a1b07da4a9c4b58d1512d2220463e807f001e002c0098ac1147250dc8388f0880ff0c54042800f143600e400680c7002602dc92c83ed254e259c292896b1a2a002c03f826504aa226208ac30f001e1eb405b8013252501fe187800f0f5a02dc00992930dde003c00680c70a4a02dc0098a1b062a02141f692a712de1fa44b388cf12d222043d68e0124b20e5486288fd00fe08bc1a385cb0fb21eac1da862d084502de08f80b7001e002c08a8039001a031c0098bc3062a02141dd80111dce0bc45c0411f816e003c08a803900260c543e38eb8822b01b408a80b7023b20ac18a80851536004c54e86a30f12003c54f898f0ca6031c017926714360e5400588b70eb224f449d8887194a21bc4938ba706462f7c6bf852d09de16bc433901a822b194c063802f0026003c05b926714360c54042851f022a2b2c56187890b9a22a45c589a0822b003c00580b70026045498d8ac0822b00e405b81018f8e0c540428789001e194c063851f0026286c008802f24ce0fb470d8d72816f045c08080b70ca6031c009800f14360c54042800b061e18043c480dd20e200bc066851f0bfa173468681150c82294a08bc0e90071043e22f8b28820300e41878593004e02dc080801320e2003c0058653018e286c18a8085072a045454e8a671e12173463c893d002222042fc810e822b1aa408a851f0199045635480cd0b9a25e411486a90f120c0c1b7802f127a24ec46e885710ea3294166825b196247043448a690936327c1894101801e009c32980c7005e004c50d8315010a294c5288f410c821e2446889670411033654e9287075e292205bc013001e0c542c78b29003211844e580b700a250dc73c8049007200345d087c70f1e19cc0089299019a045c20483c6819b004c18a800f1436181c00c808502ca203c1e380e107be2ec46b940b78b1e2ca4230855313960c3c642406d814200e2009c0cd0dde01b4009889118b501b603680cd0dde0c3c05b800f14360c540428395007200343d5800b2ada031c2e587c7002217e43c287b312ce233c080956f0a4a01fa080c013019a00e403686ef0f5617942f380b7062a163c18d81010aa604543c7811d0092269208ac58f0aa6119c21f917c8203004c2c7806d019a1bbc3d585e5001e00342a68b29091237c42b7406d802600e48d585e5022a1e3403690d908ba4d9a036c0b7022a012400780cd020200e43c7878d0d3e0c5404287c700221e1450d800b001a031c18785f90f66) (ReplayFast.packedGroup 6 0x30343e38011061a4a8c07d819b0d7622da045d3f317322a5c7098e5280a3005c03e801b0026003c0148051181a4fcc01c87c700223804931852880a300e400b808b0d7e1a7c03e801b018e001c00580131436029402881630f8e021494c801110420332052c013002e31e419f801080a301f400b801b00a2022c063800f00522d8c52581011391022e34f86bb000e01f400b801b018e00e4005800f00521f1c008830d0bf22314042896d1abe33bc052407d80260e242418e190b2a0354573804904d201f41a093352486050203ad5150065004e009801700ea022c1dd812189a602fa03ac30d00e9022e0098047062207a203dc1571c0501d600980390f8e022a039c03d018d004e01c87c7001e0c3404289e7000e003406380170016286c0088ef9253217e4663812118d2004c039822900f623fc51485cb11ad001e0948007008e01d400b801b061a00e40078029018e1e840ed8bb90f8e38040094129802e001c03a801b001e00a406387a1061a02140988129007200bc09781348263031c51c8789033d04be042800f0052147c2e687a102ba01fc3c481a9110221bc31c85ec825301d40038349002e006c1868039010a031c51881cf03aa2722068c5f9002102fe00d80c7001e00a400880bf0bf20d243d085cd153a28c41f38781039e18d45e887b6817f006c06380110bf20d2400780290f4202fc67f87811c5e14e205fca9d0f0214a203ac007002e00e403a80a103b61afc18680bf066a2e7203ac0390f8e001c03a830d011502de391853912d225b41068cef016d022e007802900221e6c0238017010a2ee477c92a712d225ac4b6896f1102345467787e911621c8c353808b04c602de0e88a328117003c01482190c06181493a899314663abc07e4075801e00a401c87c700221e6c0038017061a004c138810104e5004e008800f1df2279c0098ca91bcd015636b88c0800f0eec0034051953a384c900404f839a18aa003c007002e04bc6038011066601440078029009e2a7439180fa809f003c01480170022001c02880690f360ccc06385f9073a14e2003c00f005200443cd86c5002e013c65d80c70bf20c340428de712d2259c4b5896d194a233c68a8cef007201d403e8055181a1a7c04087110a5614b428f8fa71f86263c39181471afe2fb41568eaf0ab6001c045811e81033e4442e407d85724b6202ac0c717324fcc0179263002217e400780290f3614e41d08969180a47a4a5785cd1c4a33fa027c30d001e3be400b8055005200443cd81fd254e006c4b680c71c0233bc7c8804e80ab005c05b404f908e2a7200bc039002e013c38c800b02521ae402a86b5071214bc03e918700c20344347407d80be47bc99a405580721f1c01c8017009e04a400581db00fa1ae402a80c70692003c01480110bf2364c2e6862f11fe2db44fb808082531c641619334809f005c01c804f01d21ad41734121818e17e41a4800f005240fc4b68cef1c2203ea08fc9a90b9e16ca03ec58f06220c3405f8f29091201e202acb790019013e00b8039001e00a402a804f181a2eac297869f0f8e0214008878515f625ac4b68d1519de1d640528b79018e01f407dc60d1491029600688b7018e01f62e69152809f00e4027807d001a031c00780290f8e004401bc3e70bf21ee466b803680fb00e4027800d018e005c02a8349001e00a407d87c7010a004457d85f912da33bc31a862f039e1734518404f802e011c02a8349001e00a405283870d7203ec02789ef010a3be400891db266a2bec3cd821f091201f44b4896d198e22046778d7921e203842bb8b910be6384406340a5802e00e402a8349001e00a45bc80c70f8e00442fc8d930b9a4d8c3174055802e00e4050858f00aa02940b7830d1e521a4417340a5801e00a401c87c700221e6c00b80a100aa003406385f9006e24e45b6830d19a900de60487590ebe4edc378900e802f00e400b89c880671b4c05286d0802f0c340078029002e0f9c3d68039006e292c1819095132602146b2836f06b6041c0198a3307120154359802f152e4fcc306871900161ca46dc85111552115c76480c705c6002408f889f127a1fea08fc457110e23746fe867b02c100ce0078029212a02141b783e7020e0c0c1ad87ad1aca46c42ce889f113a226c42b888111162db472790550a8a1444417886100663fcc89940fd86e2073c6b686110a6503b60e78dbb184100de00b8037152e00e43e3801121c615e435c800f005216640dd8aa9077a115c35689ef01da0e84063830d1aca4cd429485cb023d03b64f786b913aa00bc3e3801121c615e41c3800f005217cc701830d1aca4cd4090912b00ba172c3d48969110e23740b0403780721f1c00890e30af2005c02a80370be6380c0ab85dd269500de0078029064e23fc5b689f7118a021438c88be802f00e42ac8037002e03f435a85990f2a1f1c07640fd8ab200dc00b925b01fa031c01782190b32438c6c985cd0c5e240c46e8c05247a115c1868130802f005c3c189c8802f00dc2ac93f3071203f40638219001e00a43e38011061a3be468482fb1426259c4b6846f01c2222c6778635038604a400b8f6709f64a6c01b855927e603f406387c70022003c1868ef905f611bc5cc8029005e08640428711142603d407983470872003c014808501fa031c3d08037266a460c222837908da)))) (q (q (q (ReplayFast.packedGroup 6 0x9e0178050802f004c0428007001e00a400b802f004e1e2401b83bb034900de08b83bb001e00a400b80270cee006c06387a1002602143c4802f000e004405f81a50bf2379c391896912ce25b40518887110232944458e8119de1a7c040868310de1a047d38dc108ee2d9c3c34027802e001c01b801b153a01fc30080c70b9a164c0138c7901a233fa01bc017005e00dc028c3bb0093004c0428007001e04740144037801e00a40038013010a005c1dd80111df200e45d58afd006e03a4ab083490f3601244c18a2b018203b42ec85d70c061814401890701f901260078029000e004c04280170776004477c803917562bf401b80e92ac20d243c2879b0d7200bc1db8f3512fe02a4356881f018e055c0c386c513de023c0cb804912d2259c4b7887511161efc3f4903b1d7e41ac97d8397017a0662024c013010a207c3c2800f00521e6c02e8de50a8a0fd4629809b094a11bc62088af0fee405431490b8806f0d243c2879b005e297c6a38a31076e228c0e780ed0f5e2d2c677914f005b026c02e40178776134c00780290026021400b8677077600443cd878907c2163c0038e73034a181c78283b7178a222c0118e9f1bae25a46ad888108ee11cc3c3401780fa005c2c78013000e1ad47d98145091200e4050815918620f54024854d1aae179c3d2820b0f99005e016806d000e004c042800f00520f8473980dd14860c0c01c80172082312c0ba83b50c4a031c01b8d2d00a2034c58082b302b602aa01bc00f00521e840038983001629a4ab68c9700ea25e200bc013010a003c014889f113622045b68016805b003c009808500520edc1b4803700da293c016903b01660142016c013010a003c014887116da2c1401640518b1e004c003800f0396154c6968466806f004c0428369001e00a41f0885f113e226c4408b6d005b00e400bc0531391004e0098531006e006c06385cd001e00a43d08017005a01fc85d8114805b005c0098531006e006c06385cd001e00a43d0803901d201442c98e85005a17cc008907919fd014601c801701d200dc3e38120806f005c0098531048e14bc003803700a2290c5328a2b038a0aac01ec0c7007a0942028c00f0052001c00980170a5e091c2988037181231241a4802f1e6a014451b8a2901520edc65181d90eea18f431f86fb0dfa0a445c24051801e00a400b8007002614c4297824718920d2401c802f0186014405380c70a3e17341db8b7c814f2efc0064051806e005c01c8051018e0034228818709124aa40848b9080a3004c01c851f0b9a3df42fc89c8806f005c2978247002600e435a85e3018e173401c800f0a6236e400586b50692001c01b8a431aea28aa01bc5cd0a3e001c624800f005214c41a4802f076e01445be893d018625e45144013802e001c0078029002600dc52f8a9d076e14bc1238a31069231249e48a49113e228442b8875117a34544768536806f005c01b8171006e004c63c40378026005c01b807d8072028403f40378072005c297807d0022163c0078029014e02bc00580370d6a27d201bc037018d02be2c78451091203ac1b08572814f001c007800d1eee205c06d8ba880270eec009402d8702040c2c98aef05423a12009c013002e001c33b800f00520044269879b0f02297c00d8723018e1ebc51882bb0b2602bc54d4013802e001c33b800f005201241dd80110f022f740d9872307ce004c02e8e591625005e016801700362e640538a971c262a7400780290036031c3d0905b0b02387467e89c8814f005c01c80a70f8e498a053c02d002e006c06385cd001e00a40538273155631e42bd85290021029e01c802d002e006c06385cd001e00a43d087c7002238047334017805a4fcc0178007001e00e405383830776004400b86b90476093c45f80b7140604944ff836508de144c24683df037e0bd41d180c71c020bec1d040b7849e08ec35c8383056e4a2c09280ff1df9005e0088007001e00a40d2878305ee292c00b88a10d6a05f40f640a7805a166412780390f8e00bc003800f005200440d287831b09015e54b8a31076e022a028c3b7005e237443a853b0a6e3994195402d800e00b403e805100ae40ac53088730b021a9c1dd80111e3e08347f740a588f21494647408b8f360f9c72d4057801e00a4028802d00fa022c1ac94370d3e0eec00892630f9238340638e031bca25a44b58887180a329468a82dd1dee1c8c4268aa91b4a015c757814d0296200a045c3bb00a200b403e8007001e00a4008926300721e6c04580c7001a177406d8469016d022e007802900221e6c93185f9016d0146016807d000e0144533407d8286011c0454051805a0144023808b00fa0452045c3810d720ba203ec00f00521e6c5558a3927b254ba028c00f0052050ca1b899f04e62aac56085810776004493187c907ce37942948e0d12d625b40638d1519de0bec2e785d11c8211d4401402d877600b4003800f0052004493181a50f360f9c953896f0fd24c5c42f8a51149609c439180ac805b001c01686b5014d00b60078029077600443cd80071812005c10c8783034a1d34071802d1cee0c0c3db87290b02260c532896b12da345467787611f06390437d8802802f29845258aa9270a3942009ca43145607d44874007800e002c0098017001e00a403e801b018e01442e68e1d153a2a7c94386a70116) (ReplayFast.packedGroup 6 0x14fc26383bf08420f140108325094a19241108281106905d618183e1076e217c87488a10d92061200fc155006e059c128807300d21bbc190809302a601ec044837b0dea1bcc187933501be04041f08139003e19cc19d833708b61eac028816f0b9605d4244844509d604a20bac053018e05d420c401f812601ec181844708c2117c017805102de51ac098851f0b9a05ac359853b11be238c5bb8d1512261fa448089990952312c1df801e82eb1c646f58f4882e706d43d5416f8b0e01420b6c4610cd905a635b93f082c70ed40b141678f5a01b20b2c6f50de60f120b1c7ab06f50556325815482c307340e3858482bb053428841598bf6007a0abc4010e860af4126415580d21bc401b4153861a012209dc5cf027505262dd87d70e6e0b8488c414582ea1fdc3b041438c821cbc5b441418c6e139409dc5d10f61013e31a8e7d009d04e6044836f00f504de0458053011202dc292925e82031d0c08040fd936a03f209ac0611de904c62cf85ea825f167c0b241298b3e1352093c59f09a104962cf84d680630064244917c8043008401840338f3a00ca000c00102f1048e2c6933682431df45be411d8b0205a208dc6b12099045e86587fe822b03d40a941098de60522083c78906c50406041836a81ff008414840fd897a2c5207dc01526290096012844e81ef0e149bf40f18efa371a076c79d13a503ae2e689a081d31dec19140e398fe008a003c00705810376003839281b7001c9cb40d1800e262a066c0072721031e00389ac8183001c08d40bf800e0ea2025c00700950276003809c816f001c7c540af800e0bb2054c007181d029e00393328147001c63340a1800e4c0a04dc00727a1022e0039256810b001c9414081800e1bda03fc007224101f60038bda80f7001c52a4075800e269a036c0070f9501a60038ad280bb001c1c84057800e166a029c007155d01460038aa08093001c5354041800e28f201ec0070d8100e600386bc806f001c562402d800e1b0a015c00715c500a60039294804f01e41ae81268047001c566401b800e048c53f4017800e0c2a009d1e52469004600389a715222b4c0a7814b0469003e8108c5e801b1a8c6a2400b9b3e1d62003c11500260214006800f00520edc1f08017007a1e14008877b000e22344b48397254e017413b816d0e32002c62982950dd9001e00680110ef6004c042878506d2003c01483b707c2005c01e801b000e17e430180231466372c5a5802c8047005c00380390f5a380430286030bf2006c0098085001e00a41f08881001a0da43c28011076e21d481d80991c9e044c70686271f762a5c6d288191d7e4dea003c0170036004c042800d06d2001c0078881048a087c0148e4f01c200443bd83b710ea0cac0fd820303e60f843c2903b013202cc01188bd004e00f44fb8d2712de2d2c1c587e9133a22bc62084211f76070c17c8819026e04cc136844f0af201045e0401b801a0044009808506d21dec0078029076e21d419581fb07c222043c2903b0132091401180270496005c10c808b0826259c4b787e9115e006c02485310faa149c31e948e8037004c042800d06d2003c01483e1076e104c4b787e908420be462081c310ea00443bd832b1102001c1228219043e393c07081f3207602cc3c287ad004e005c1c5813704da15e42ca86b90a52006c01540118022004c0428785001a0da40078029076e0f84013824b002e00f455492751336104c0788cad12d2259c4b780f501e6301444587e9072e0b440ef858100e21c8c1064011802602140078029006e27dc0088968806f005c3d68e0100f600e402980688023004c042800d06d2001c0078881048a087c43a803700520edc1f08027002e00f44fb8d2712de00443f4908c806f004c0428785001a0da40078029076e0f84013824b002e00f410c841301e225a44b3896f068e03d40798cad10ea222c3f4821f05a20e5c01c842103be0be4008804900a6031c2928581180a00da024c41312de1fa41b483b705a225a460280f101e603d43c283e100ae496c28e803680231aec1c5943704da00bc0f9832a801b009c00b8013010a001c007802914c221cc3c5804901ee014453286bb286e160452f80390f8e408c008800d0a521734063404980260214003801714c21e2c439800f004e00f40248a65077600444db82cf195a25a4a1b821f180a297c2c091e71f5e27ec533403d801e00a43d0879b007901460098085000e005c530878b10e6009c125800f01ee1ab42c083bb002226dcaa9896912d625b453388bd1a2a33bc0a1863514be447422b8c110dfa15aa024c11500260214003801714c21e2c4398983001e00a41f08027059e51e465680f112d2259c4b5896d01e630144458d1519de554c69286ad0b023e8c7c1863514ce050c52f85cd1a0230440d385ba804f005c003800f0026021401483bb00223be46b280490f36009c381874d0432104c1b78303020e39dc4b5896f1306299468a87e90d5e32f43fd4027801e00a41dd80110f36005c0038013010a39cc01388730c0e32b435a877e804f009c01c805300a2031a029c00f01b60032028c00f00520edc0038013010a39cc1dd8049002a1da4008879b002e359477c85f911aa27446c58e77262a25a44b3896f068e027c525814d180a222c46787e9072e16b462082d103be18b401bc7d900e1)) (q (ReplayFast.packedGroup 6 0xc3c99a82c30912055c9cd802c82af3e548e890310f89048e3ce87591276250c4938cef024633d20a1c0a900fa368c3ac4141861e037a00dca8b08b60c3c06b8ba128d61eac23189b8801b0c34036800d003604e4913805301aa05546ab8555088e022c01480c7028201cc70580a911d6301468a89131206344c0a18022801b006c09c80d502aa355c2aa800d0012117499a400d8282006c09c922701aa05546ab8555175200a4063830f0f564cd427a843f02ce019c12880370112014c03983450a4a2ed40068aff004505561e8829a828701cc4be86350b9644742aa86ef00322ea406741418036278409c413d8c721c945b4412581320322089c5fb0a2104361f4813c817301a400c802300821c6c3ac893b1286249c67781231bc102b60338d570aa2063c3d540a58f3a1b1400c80750da20434369409b852e1d0437340919afe02443218520812335fc341868104621fca043c59102d21adc6ab83d48107014c0638029167a18d203cc075094a012c05c83c480cb485418683171d522582021c04306e6096a00cc37b02aa00dc0b38251014a01a400c80230e361bcc37a864100e61bbc03c893d1276250c4a28c05124e33bc3f48ef700a60194041801f01ce00f40b640838de61bd43ce80750dde010403e81cf11ae048c31a85cb0ba21b6c2fd85f70f560f140a083b5094a0b642124065814a0064011816704a201cc3778155006e0dec03486f50de601e449e8c051dee014c4a287e9128633bc65288bd0d4e1c6c32080750112028c65880870286332403d816108de019404180910092036c2148c4b07860a72041c07502c2111c230816b0c6e12a431a85d102b1019600c80230d4e1bbc0aa803702ce09441bd80690dea1bcc0528079127a32940518cc908de01d404480870286058438d8641196201ec0398c051dee014c4a18cef00ca11840b586350bf6050203cc06900461c6c32080730f3a25e4071807b022602b40ab807900cb019473f94ff1aad019604880490112008c353807300d201d4020807d039e020c6648921124633bc3f486370c6a31042e585d10be617ec2fb806481070be4048805d02ea01040e780490112008c03480730f3a01d4237847702f2037c04182111aae1eac2aa91ab079e32147fa91cb0249020e4b0809b292609241658083024a46aa048ca8b042602442a7407981120bf438d897900f61a9c039879d00ea111c230815f08de11dc14c816502f6012422d831100f105ee0208461011201cc03a81791652037a0bcc3b707c21f0c12c857f034204ea0bac1ef126d05964f081bd02ca2e5a0b5c57900fa15cc4f081bd02cb0384024831b0f86037a0afc08900f61a9c03a8cc91242248c5af8cef0fd2127c251807d0b1a3a6402289e10fde1fc402480db07921744457863307d617dc274415790ca055a056c053018e02b4030415780d2008c38d8979021e01ea0a9c6350b460e62089c06900461c6c4bc807b01462194051810f8ce60c541088d570f56057c2aa40e7817e3a1a052c0690032008c38d86f30dea19040b3825100e61e7403a80510a3e173405286a70b0e039c089810f020604c45bb81531206241445e8d1512f201ec05f830d009215dc9b7846f1eae10da0a9c71b0b9a1a9c2c386f30dea19041df8caf0c6e17cc14c8161127a22f46528be7094e1a141138e988263240449d83bf0391037602885870d4e173428f802f0e361e7403a80dd1f82240449d8204821f01442c380230d4e173428f802f0f3a01d404480a301ba3f04480891b08ee18dc043816081cf01cc01186410f3a010403980510b9a147c01788d7120623744378f8f02a6028a052c02f00460214030c0c700a600a4052401f997e4f8c7434019803e01240aa803702ce094403980690dde0dec37a86f30032034403d80e70ce60c5422881eb01be01dc10b8061058a1eac1ba85cb026230f41db810f13ca055c8058128821f0c0c03a80530052106417f871f02c1039e068807b00d2039c34f866908a2111c0398961005e01440b7851f0b9a14ec46f8b771a2a2404039807513320efc0b0863681cf0344039866f08a207ac230845f042e0184098879281a31adc89387330cd900660b3825106f6007c0aa803700d21bbc04480190d6e35240b480e701b6034469686ef0d6e352404b80490cda037c1db83e1088e19bc0f9816904961bcc37a867700e61e7403a810f0a62355c23187ab0f2602ac0b58bad078a10dc2bc884b102605943b18175065203240bbc1cf1f0e15fc12c88a30b463d720bac3b707c221c45e28b0511122274862839705a20a141194165876e2654195875710ee2f14489889d09523a64211410f88ca302c18240d18d6e19b40b480d10f56355c60584f30202019c9018dee81a3043c8d54019803e034403d808902ce09441bd804902aa00dc03480730f3a1bbc0b2817501be04bc3d591ab079a118c33980770a02006409287430d3a142c28384f8824b02540928b10825f01cc2f385e50f522ca4080896108c2480c09489590766339409781b90f89059603d804900e600bc028816f0b9a1bcc37a879d00ea0c0c0ba817707d60fa40b2871f06be0efa0b2c6f30dea058425282ff078605920bbc3030b9a1acc0bb897913321c7c0b08c330c6d05de18185cd0a3e1e7449e893b1286251446e88cf19de1fa49b78a070a76) (ReplayFast.packedGroup 6 0x8cc4278814800f0bf418080df01120f841db87a1006e01d400c8069000e21dc4388b271256222401980a10e3e1d540a781170a21001e33b80df076e00dc066832d065602cc0fd80071a5a00d2003c06901be02241f087a100ea033402980c7011604dc2928007013218b403840118cee002403680490002037c1db8037019a2ef45e2888b119e249c4b8832b040607ec00881710102036405b808c81b305c439c8111017703bc4c440a584ee0c22046c07300a614940638c35006e01d400c8069010602a4012408380de1c84019402580d230d43d08075004a053c97d838f023d009603480190f4201d40528235022e1c7c0ae85b6802300240368049006e033400080df076e2f1419581fb04060cb4059888b00e61e8403a808907c202841cb8277002202dc31e864f0ca21ce439e86ed0b9e12ac42140119116002403680490002037c1db80730f4202241f0839704ee028401b80110e7234b437387a523ad004606f814b029e05344938075003201a40088283014a1c7c28880250792173c421407f8296053c1f083b70a5616a42d287d51f0e3f4c6f440638d161cf44318289086d00e63458862806b41947b98fb880171ce403981f12522461c37680630a16049a000c06d0002002c18d808d007216442b3803500fe2fbc21f8619128d01fe2c881bd0ade47ec578405b82c218dc31a85d100fd010e0a38b33020d00d62c88567063639fc2b189cb1aae1ea40d69203006900e603680010016023401c8023063602a401b807500120124039804700fa010418a805d039e02240518043121a245448b8b5519de1fa409e88d700b618d42e785fb0539010e0518089006e008c31c80cd028203a407a86ef0106240c42b80bb00f608a41818042817702ec8cc821d01b2092417981808107073c03a88d700b6019c2e583c90106058c086823105fa255207ac0230c72325432e83a700f5023618a873916522cb416191ef005a08e407a83d6801701b4054803700ea00041ca8009009201cc066801900d202dc3ce8d9d00f6023401180b90e36039c3ac800b01b60224051893d1276345410181fb10d62204493868b020e1b4c4318286811b01b401b8009009201a46ce807b016e00640548001019a03d403e808c81eb16440268745047204aa046c3150092367403d807500e6011c020805d039e048c38c871f165a023448a8bbd19de24ec46b86350ec217ec09d408d80e6048c38f8721039e050432e86f903e6020c4828d150ec20be4135827504721a447ca94be8107016c31a807f8792044a02dc5d100b500060368009009201cc3d680cd0a6202a40148075006e014c0638525023a008c0ff8149028a1dac3b8879d062a2ca4044842b00fe18d40418cfb1206241448580f301ea221c43a8c051a2a1fa40a0855d1ada11d40258737055a000203fc0730f3a01a439c856d1aae0c540448b290636014c0e181cf0082157c03f8fe1087e1b9427f855480ff1ce44c4807f0d2a087c121826718460384099854b01a602342224149862a036a08ec5251dee11e431c92ad023a239c57485cf177a1c9c39280e902c10516063831500e6014c292803700ea022c0448149120624144858881180a21bc64d8d150fd24174705855d1f4603cc23a86610a2e012c08682d30289052633b80730a4a00dc03a87ad0a6239f44be8f830c6a172c0e381cf02a61b14594842b02ae11d40aa88831102345444f814882af14946d58c8f11d63454489849f094e19343ed876082ab01cc292846f08ea262410f90c506a6043420880f30cc22e943ea41539f0601d400c80b710de097464741418df6319207dc4b50966012a077c31701dd035e432855481ab153c1ea84630cca46b2033c5f70c69009e03981290a1a143ca7a401b93721552004c30d0011003631a893f18d90026004801b00da003401385cb1aae17943d282b900f601cc016806700a64ab420c80230e3241b40674067a44216445d48467087e37fc18c402781aa009c1e887a7053e1552018c0cf0e7241b2013c7ab0dde01cc06a8fb900a61494063808b006e022403a80a900520c3c99a85550856111c5d4843f15fe008c31c8b0308f233b439283571f9d0036004806d0036003401385cb1aae1ea43d2808900e601040db8053061e037c1f081cf008e235c48587e92362109c03d82f9041e0b2c1478f95266a00c491d8d2b091234c2018c039292609ba013c00900da006c006830f00e6037c3d0808907c201040e7807d004e0ed4211857f113a228c4458cef02a5009e04482b30f56035c3778555088e39545d4843f15fe154401180a300ae009c2f98577112a06bc28c402780fa02a431a81431206220445e8af9069d00260b38251003201a400d80090b96355c0ab80d502aa01ec1818c0900e602240168761127a250c6528cef238225f401180530622164401880268013059c128801b016e0064034800d0a12055c039922900a61494063808b0f3a022403a80a90052094c01181410e321c8438f8067076a0f2c00480df09b20f840ac80fb05c905660a6814b0a221ec47b5861480cf03543d5855509ea395421f806700fe46220a0c52500ea1d642e3893d127617446028927003a00cc0a0415782ce094403980890082073c0ab8053018e149467d415782ce0944020806900e61e7400c801b006e02a405c81230e32))) (q (q (ReplayFast.packedGroup 6 0x24000806d001a003c00980230e0201cc02980c70a4a45d495688eb0b96244c7b08d13088e006a009c07301be1e8438080490e7200c4373817103e202246968017015616447dc804d051e355a007c701001e004c594846102da06b401e8095004a37147b084c52355004e01180730092014c063852522ea4ab447388eb0b962f1448981631a26111c33981f3062a036c0858554801f026c39c8031165a452c0b88012801b01b4039800900920064034879d001e037c1db800d00461a9c320871b0eb224ec445892700fe03b46f090ef003e12d4257828304fe0a140e685d1029601e40bf400d8012012400780df076e01b403980690f3a0064000800d002a05c40448017010e00ca00bc3e1076e010403e8176802b031c01480530092037c1db8073002a01ec4ad8943128a33bc3f4897d2082172c04480650f55005603980d10d6e0052006c0090092003c06f83b700d20064000806d001a05c40448d2d002e00ce03d91bd12b5005e036800102e200244e386b7006a3e542dc82b50e86011c02e808f238a476c082907a801b00a4063870d1aae2e8402480df076e005c03d86b312b600344a281cf0fd2010482080d301ae022200bc029018e01cc35b8017002b022c00a401788a2165c019401580a6012406f83b700ea036c0448d2d07c2391c10f8d4b12aa221469e830105fa33bc2828e7d00b5003e036807300d21e7400c800100ea0e5400780230d4e094c38d80b90eb2014c49e893b0b22249c06a8de121de355c18a8015054602240518017045e406c01c8898801f00040368009001e015c0318315025d018e02b87ab2356118c18d807680af1adc4848cc0801f00040368ba10e161e94007404388a211840b6810f007900c639c86e7019e00c47f086b71312256402f896108a100d63868d571742271c35b80fd1f2a34848f287c523a602c40d892168067015c79640258e0201cc6ab85e5052604d4a70925508c2049a008ccc12591003e0398315165211840808f2d0aaa04a4069833100ad001e05a80e5023100060078037000e008c31c800900da012400080df076e01cc3d08075019a00ac008837506ee01ec02080e700a6031c042852511a222a4437886b123624ec466888d164e30d403f80e9004a0f8c16f87270fa2028423f8eaf0e79009631c852511a2246c012401f80ea0064034871b00650046003802b001e002403680490002037c1db803700e60334008803500862274480899d00c616447438cbf003e159c8fd88db12ba01aa031c041039e01d403e8067039e235c09d84288087003c0368011001203340398049006e000406f8007005600d43628023076e2ef45e2888b12e20cac03d81fb01ce01040e79001188a010c45088a31a2a018c3b7807f00e21c9c17e80e280ff1e840a690f280e300dc0fd863900ea01c432b87f7094a145c23e84b11079018e0048049177a03a444586c50c7201cc3d080751d0223440a0806280872f140208c45076e40040e78037065607ec5de863900ea2674027842900861dbc03886fb0cae1fdc3d8851708fa12c421e4071806e03a408b881d0a2217dc0a14043977a03a444586390f4201d474088d10096018c2fb87250b9e3abc49f8632806b008c31c83b70f4201d402980c7010a149446888a910d6227448d88cd164e26740278c3501d2009601286fb0fee0f24252881d09022f62012c63911522334468893b20224a3c3b0813b0f62136c2d64011800e00ac0078037004618e4004806d0092000406f80730f42033400c806912a21c6c03d801101ce02e2008c0230f4201d402980c7010a149444c88a910de22744668929133a30d4019400f800e008c004806d0092000406f83b7006e01cc066853101b6022405183e10056003c0298d2d002221fc44e8c5f1b9603840208b970b220cf4247401181be0f8431c83b70f4201d45e2888b11a201fc050400f8046022406f804307c2028c31c83b70f4201d42928a2f0182497c468800f071a226c438822f1236045407988af065a2f6406488111039001e004806d0092000406f8073019a001c06d837502e201ec02980c70a4a02a40148099001700dc00c80b70016240449d911d0c69002e034801900ea2ef444588cf124e197437c8c35010607ec012400780da000401b80090092004442a887f113a239c003876d016e18fc31e8739001605c40888035040202ca01ac0c700a619dc0398081131211bc0148daa8017037c02483b7009e19dc03a80891a5a41046a5821b0016025a003c00900da012400080df002222744ce893b120221541db8037000e05c4027803510ee21c444488a700e21ce4088808d013201ec059d1c3043e02ea04cc23b01b1023633b820101020362038c92b164e0edc01b801900d201c4101830104fe20ea038c069003201cc0298525018e30d43d08075011a203444b403581be05c433b803700e625c404080d90069013e1f18fea806b0edc4ce80a900d200640638075006a1d843ac84170e3e04ec319403580d20064063807508421d64014871f009d001e004806d0092000406f8011113a2674473887f076e01cc3d080cd01120f848208c411b96108445781c300820bf400387391a5a00d4438888901420e5c09f82770dce461c3d29218806b010433b80370a620cb419580b303f600d404487a100a6022c292925f024a) (ReplayFast.packedGroup 6 0x191411781e5051601bc40e875912320242003c06d004a0124039800100a2147c04480db0b9a00a403a8009005e01a400380df076e0f840908ecd017a003443f889d117624044ce9041009e10841df807b09d2129418087b10fe2206c00b80450bea03e4845828d0146087c8f8846f08a61282006c3b70f3a173428f8b771116233c03f839704fe0a14141837f0bee1f7a003c069003201b4012804900e60004028851f0112036c2e6802900ea00240178395000e1db4051808b0f16007409080bd001a21fc44e89011276131c1df800f060210841f4834b021a13a44178015096a14840fc827d106a20da00ac79d18ee23d447b88751256016415286d8801f01a400c851f0b9a00a403a800f002a12bc22980210a750036036802500920224039800100a2147c004802f16ee2f1400f800c803b0004017806d00e60094024800900a2022406d8395000e022c05185cd07820034480893b00e617340448395000e028c00c8b290202480c31b862f083617cc6c0875c802b000c1e4829d1032043428881cf01f208ac1a6400f80d2006428f85cd005201d40078235002a00742268ee300432374420401d8f3a0f2423d851110661c840a886d1047e16d2007c0690032147c2e6802900ea281c46f800f095e114c434400f87921ec40078510802b01a400c804b05fa003e390875c801b00241ca806900da009402480730002014428f80db005201d40178b770a76111c00781d71652040419881290e160032007c51f16ee14fc29d8a07119e1e740188ee30041001e034879d0a3e173401480750c96001c09080c3017a003c32086470c92008c2ba802b10fe240426383bf002a156400e402b8a3e01d45bb8bc50062007e29d8059193e111c0f98b7b00f500762e6807500a6031c00f400f8a3e17340348007024202f43ce801900ea21ac4378777005a24ac44f890310f6131c1df805920d60a940fc83e9001e1b52003c79d0a3e17340148075078200b43238649003a1564018882310fe227448084c7077e001c0158a0711b2238c453887b01e200cc25786370b6a104404f835080670f24225810d0a2221241a78225040d00c63ce851f16ee233c503853f0a4208d44188c76803b147c03a8053018e00c42638c73003900c62e6801f803e240484d401f96ee007c503857c805b1e7428f85cd005201d443788a90eee343447a8903171634f426383bf140e14fc0238559002a20bc1e484af18ed00ae2ba801480371c6457840159032144407c900680230024012806d0e021ce40088f5880170024012806d00021c0439c80cf260a330400d4007839e001c6b68575006618d2004c00100a2161c01b800b004618e40368073000201442e6851f004a0124017802b0012005445d8901006218da00ac06d000201cc01b802d00a1002637d845912c60022005c06d00e60004028851f004a012401780150292036c1ba80df02e2031c0548039001500560368001004a01240398051007a21fc44e88bb120224ec00a8171008f1734021c97d00a5005603980510b9a147c01480a9002900a606283c302410056044807300a217341df84c70cee147c01b87ad005e00543b680290d8a010c37d8eaf0ec20b5439b404380ea0a74018c45702360bbc2b54029806201a200ac677006e01d403987ad002a1b140148eaf0fad005628f803700ea006403480b7130a1e74252886d121a005201ec073006e00b65bb80ea805336cc39b4025804a009e000816e804b0c3403680730002014401685cd0a3e00bc044830f01be0f840128023004e07dc34f8029027201ec5908229060621fc4418b7710b214ec12b803b888e08b2014c06d004e00b41878701004a008c04480df07c201cc3d0800100a2173428f802f04263d6498284470dd61b9429d82770e32236446f8b771112345448083970d9a31fa013c0250046028c0368073000203740344025805a01b40128701004d0096036802d00e6000402885cd0052009446f803b1a2a01ec00c895a80770004028806d005a01cc5bb89010b9a03dcab98040805b0c34016403591ba2012016c06d00e6000402885cd006e147c044802d00460c3c06f87a103cd00b6036800100a200a401a830f007600b4173403b849600e603985cd006e02bc05480eb05de237c5bb88dd1226240480a84a90c6e11bc74c8aff0df612ac420403580d201b4039800100a200c401b40338bee044a018c0eb1706287a014c30d00a601b4039800100a200a40188701004e2d8c011403180da01cc045830f01be1e84000802f00d200c4011864100c100c6036807300a600a400080510b9a147c04480c71bda010407b807b06061acc00c85cd0fce25f2014c03700da01cc00080510f76014a013c739019e024c373805f1312110c99a4025861e01b4039851f000200bc29d8447266a0cc4013870b09d605ca00fc51f16ee233c29f823d1fed005632c801480371c0437386e512b24c147ac4017a1823a541e240158df20f12009c51f0baa12ea007c4b50095003666080768013147c22c8fac800300040368009001a1c04007801300860004006806d002a0024007801300e6037c3d087010092022469680170b22006c2f2815b007652849f2401b802a0024024806d00e60004006800f01be1e8404480170b2234b400987011ec23ee46a980cb015a00ec46d9388802b)) (q (ReplayFast.packedGroup 5 0x37c017801306ea0ddc03d8041002a005e0818317017e423c8b5401580da00040398051001a24040234013860217341df8007076e147c090804f017a003c13d8016801f003c0254011805e01cc024805101be00441db87a10d8a173428f8075002600fc27184df09ca426c317853b0386073c02985f311b201040818889114e16d409f80550dce02943e2401380a2037c01185cd002618dc20e87610d3e029a009c5cd077e001c1db851f00ea048402780c3094a016c63787ed008a114c35384a880230edc2e681cd002603140a58034801b01b401280490006001418a80df00e61e8400580090e02000402885cd0a3e00bc5bb88cf0a763e3c2238041138212ac2d685f3018e040c847400580da01cc00080510006173428f807500120094024802f003201a400880df076e001c002830104fe003444e8901002a0efc090804f0a2202f40078575002f07e4906832a801f10ac228400d84fe0c041db879d00ea2ddc44589271072281c1cb81f907c603ec36a4007898e01fc44488fe800b01b401280490022037c1db8069003201cc00080510006173403a8009005e003444e8901077e003c00a804f000e1924142805b000a2494084401580e6173403a804906ea0ddc03d80410b2e008c38d86a70261001e2e683bf076e147c03a8121009e02f440687df0096001c02d400d80e61e742e6851f00ea2ddc46789270026281c00683e3101a37842d6802302e2031a008c3150005003e03980690f3a00642e681cd0026031486088d911c6031c492880702e216ac6f08022800f113401040058f3a1b4c09686d8800701b4039800100a2147c03a80250092022406d85cd000e001400180df076e0f84090800f1d9a21fc44e890118be26740278421077e13a425283011036005c2fa8fba8007001c002806d004a0124039800100a2147c04480db0b9a000c09080c3017a003c43f890100da01cc00080510b9a0efc26380470ab2002c011810709d2206c00880f9045e0d4a007c06d00e60004028851f00120094024802f16ee2f1429d803b00b1000e0038005004a036c044800f10fe240449d8002800b002c051400380da01cc00080510b9a0efc2638025009201d400a8003000a002c01183550c6e1044862401580da01cc00080510b9a002401280490e02004450388e310f603c40f98f5916ba1a7c31b841b06361d7c00d8096802301b4039800100a217341df84c70016008c59481070856012a007c00900da009402480070e020f041ca86c500e60004028851f0112036c2e6802900ea192c0178b77140e14ec29f8447064a004404e80230146114c22483c9089600fc21b80ff10ce) (q (ReplayFast.packedGroup 2 0xc54006889d1176240449d80110546004c15882a7000e0dd41bb807b0082005c0214007854601cc2e683bf01be001c1db87a10046147c090804f04820cac05e804110e2003c111864500f621b400b80848027000403680250012192c00180050e02002c18a800d113a22ec480893b00220a8c03980510092) (ReplayFast.packedGroup 0 0xdec013800100a20024325806d004a0124039802f0006173400287010016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h36 h48 h56 h60 h62 h100 h105 h113 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z860,Z3987,Z860,Z860⟩,Z1578,(R u48 Z2389 48)⟩,⟨⟨(R u71 Z312 71),Z3575,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1017,(R Z4075 u62 62),Z1017,Z1017⟩,Z1763,Z2615⟩,⟨⟨Z507,Z3759,Z507,Z507⟩,(R u56 (R u32 Z1178 32) 56),(R u7 Z1977 7),Z2784⟩,⟨⟨(R u70 Z661 70),Z3906,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1410,(R u48 (R u36 Z2228 36) 48),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3432,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z900,(R Z4011 u62 62),Z900,Z900⟩,(R (R u32 Z1609 32) u64 64),(R Z2431 u112 112)⟩,⟨⟨(R u1 Z383 1),Z3617,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1056 u69 69),(R Z4120 u60 60),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R u36 Z1821 36) u40 40),(R u56 Z2648 56)⟩,⟨⟨Z556,Z3791,Z556,Z556⟩,Z1269,(R u57 Z2072 57),(R u56 Z2810 56)⟩,⟨⟨(R u7 Z697 7),Z3928,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,Z2278,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z141,Z3481,Z141,Z141⟩,⟨Z942,Z4031,Z942,Z942⟩,(R u65 Z1673 65),(R u57 Z2499 57)⟩,⟨⟨Z434,Z3658,Z434,Z434⟩,⟨(R u70 Z1097 70),Z4147,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1881,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z581,Z3830,Z581,Z581⟩,(R Z1321 u122 122),Z2141,Z2847⟩,⟨⟨Z735,Z3947,Z735,Z735⟩,(R u32 Z1492 32),(R (R Z2323 u105 105) u125 125),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3519,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z4053,Z980,Z980⟩,Z1727,Z2565⟩,⟨⟨Z474,Z3713,Z474,Z474⟩,(R u7 Z1130 7),(R u6 Z1923 6),Z2736⟩,⟨⟨Z625,Z3875,Z625,Z625⟩,(R u89 Z1362 89),Z2193,(R (R u56 (R Z2885 u40 40) 56) u64 64)⟩,⟨⟨(R u1 Z808 1),Z3969,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1535 32),Z2363,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z3995,Z875,Z875⟩,(R Z1583 u96 96),Z2394⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3589,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z4081,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1786,Z2619⟩,⟨⟨Z519,Z3763,Z519,Z519⟩,(R (R Z1214 u96 96) u120 120),(R u71 Z1993 71),Z2788⟩,⟨⟨(R u70 Z670 70),Z3910,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,(R u48 Z2236 48),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3437,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z907,Z4015,Z907,Z907⟩,(R (R u32 Z1613 32) u64 64),(R u48 Z2439 48)⟩,⟨⟨(R u65 Z399 65),Z3623,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z4125,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R u36 Z1825 36) u40 40),(R u56 Z2654 56)⟩,⟨⟨Z566,Z3805,Z566,Z566⟩,(R Z1290 u25 25),(R u57 Z2080 57),(R u56 Z2814 56)⟩,⟨⟨(R u7 Z706 7),(R Z3934 u60 60),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,Z2289,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3495,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z950,Z4037,Z950,Z950⟩,(R u36 Z1695 36),(R u57 Z2506 57)⟩,⟨⟨Z443,Z3666,Z443,Z443⟩,⟨(R u70 Z1103 70),Z4152,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1889,Z2704⟩,⟨⟨Z587,Z3835,Z587,Z587⟩,Z1339,Z2156,(R Z2854 u120 120)⟩,⟨⟨(R u32 Z751 32),Z3951,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1513,(R (R Z2328 u105 105) u125 125),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3528,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z993,Z4058,Z993,Z993⟩,(R Z1743 u100 100),Z2583⟩,⟨⟨Z480,Z3719,Z480,Z480⟩,(R u71 Z1146 71),(R u70 Z1938 70),(R Z2750 u125 125)⟩,⟨⟨(R Z632 u69 69),Z3883,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u32 Z1376 32),Z2201,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z824 65),(R Z3975 u62 62),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1539 32),(R Z2376 u112 112),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z4001,Z884,Z884⟩,(R u32 Z1590 32),Z2420⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3595,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,(R Z4087 u60 60),Z1037,Z1037⟩,(R Z1796 u100 100),Z2630⟩,⟨⟨Z526,Z3778,Z526,Z526⟩,(R u121 (R u89 Z1251 89) 121),(R u71 Z2002 71),(R Z2801 u120 120)⟩,⟨⟨(R u70 Z677 70),Z3918,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1424 u96 96),Z2253,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3445,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z916,Z4021,Z916,Z916⟩,(R u1 Z1649 1),(R (R u48 Z2458 48) u64 64)⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3641,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,⟨(R u6 Z1076 6),(R Z4130 u62 62),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1863,(R u36 Z2663 36)⟩,⟨⟨Z573,Z3816,Z573,Z573⟩,(R Z1294 u25 25),Z2117,Z2819⟩,⟨⟨(R u71 Z720 71),Z3938,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u89 Z1471 89),Z2299,Z3231⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3505,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z955,Z4042,Z955,Z955⟩,Z1701,Z2551⟩,⟨⟨Z459,Z3674,Z459,Z459⟩,⟨(R u7 Z1116 7),Z4157,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1900 u69 69),Z2721⟩,⟨⟨(R Z601 u5 5),Z3841,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1345 u25 25),(R (R Z2166 u105 105) u122 122),(R u56 Z2860 56)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3959,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1525,(R u48 Z2333 48),Z3318⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3563,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z4063,Z1001,Z1001⟩,(R u36 Z1748 36),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z487,Z3733,Z487,Z487⟩,(R u71 Z1153 71),(R u70 Z1947 70),(R u56 Z2754 56)⟩,⟨⟨(R u6 Z641 6),Z3896,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1381 32),(R (R Z2219 u105 105) u123 123),(R u57 Z2923 57)⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z3979,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,(R u32 Z1544 32),(R Z2381 u112 112),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z4005,Z894,Z894⟩,(R u32 Z1599 32),Z2425⟩,⟨⟨(R u1 Z370 1),Z3613,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z4114,Z1048,Z1048⟩,(R u36 Z1803 36),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z550,Z3784,Z550,Z550⟩,(R u121 (R u89 Z1258 89) 121),(R (R (R Z2062 u100 100) u112 112) u120 120),Z2806⟩,⟨⟨(R u7 Z688 7),Z3922,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1451 u25 25),(R (R Z2271 u100 100) u112 112),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3458,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z4026,Z931,Z931⟩,(R u1 Z1656 1),(R u57 Z2490 57)⟩,⟨⟨Z427,Z3652,Z427,Z427⟩,⟨(R u70 Z1089 70),Z4135,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1875 u5 5),Z2682⟩,⟨⟨Z577,Z3826,Z577,Z577⟩,(R u89 Z1301 89),Z2136,Z2843⟩,⟨⟨(R u71 Z727 71),Z3943,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1483 32),Z2304,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3512,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z975,Z4047,Z975,Z975⟩,Z1710,Z2561⟩,⟨⟨Z468,Z3707,Z468,Z468⟩,⟨(R u7 Z1124 7),(R (R Z4165 u60 60) u62 62),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1905,Z2725⟩,⟨⟨Z613,Z3861,Z613,Z613⟩,(R u89 Z1350 89),Z2170,(R (R u56 (R Z2880 u40 40) 56) u64 64)⟩,⟨⟨(R u1 Z795 1),Z3965,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1530 u96 96),(R u48 Z2342 48),Z3323⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3569,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1006,Z4070,Z1006,Z1006⟩,(R u36 Z1754 36),Z2598⟩,⟨⟨Z496,Z3739,Z496,Z496⟩,Z1163,Z1952,Z2760⟩,⟨⟨(R u6 Z650 6),Z3902,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,Z2223,(R u57 Z2954 57)⟩,⟨⟨Z850,Z3983,Z850,Z850⟩,Z1553,(R u48 Z2385 48),Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3385,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3988,Z863,Z863⟩,Z1579,(R u48 Z2390 48)⟩,⟨⟨(R u71 Z313 71),Z3577,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z4076,Z1019,Z1019⟩,Z1772,Z2616⟩,⟨⟨Z510,Z3760,Z510,Z510⟩,(R u56 (R u32 Z1181 32) 56),(R u7 Z1978 7),Z2785⟩,⟨⟨(R u70 Z664 70),Z3907,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1411,(R u48 Z2230 48),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3433,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,(R Z4012 u62 62),Z902,Z902⟩,(R (R u32 Z1610 32) u64 64),(R Z2432 u112 112)⟩,⟨⟨(R u1 Z386 1),Z3618,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1057,(R Z4121 u62 62),Z1057,Z1057⟩,(R (R u36 Z1822 36) u40 40),(R u36 Z2650 36)⟩,⟨⟨Z557,Z3792,Z557,Z557⟩,Z1283,(R u57 Z2074 57),(R u56 Z2811 56)⟩,⟨⟨(R u7 Z701 7),Z3929,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,Z2280,(R Z3129 u62 62)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3486,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z945,Z4032,Z945,Z945⟩,(R u65 Z1679 65),(R u57 Z2502 57)⟩,⟨⟨Z437,Z3660,Z437,Z437⟩,⟨(R u70 Z1099 70),Z4148,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1883,(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z583,Z3831,Z583,Z583⟩,Z1322,Z2142,Z2849⟩,⟨⟨Z739,Z3948,Z739,Z739⟩,(R u32 Z1493 32),(R (R Z2325 u105 105) u125 125),Z3257⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3521,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z4054,Z981,Z981⟩,Z1736,Z2567⟩,⟨⟨Z475,Z3715,Z475,Z475⟩,(R u71 Z1139 71),(R u6 Z1924 6),Z2742⟩,⟨⟨(R Z627 u69 69),Z3880,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1365,Z2194,(R u57 Z2914 57)⟩,⟨⟨(R u1 Z811 1),Z3970,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1536 32),Z2365,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3405,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z3996,Z878,Z878⟩,(R Z1584 u96 96),Z2399⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3591,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1028 u5 5),Z4083,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1789,Z2620⟩,⟨⟨Z521,Z3764,Z521,Z521⟩,(R (R Z1215 u96 96) u120 120),(R u71 Z1997 71),Z2796⟩,⟨⟨(R u70 Z673 70),Z3911,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,(R u36 Z2238 36),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3439,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z909,Z4016,Z909,Z909⟩,Z1640,(R u48 Z2442 48)⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3625,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,⟨(R u6 Z1071 6),Z4126,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1852,(R u36 Z2657 36)⟩,⟨⟨Z568,Z3806,Z568,Z568⟩,(R Z1291 u25 25),(R u57 Z2081 57),(R u56 Z2815 56)⟩,⟨⟨Z709,(R Z3935 u62 62),Z709,Z709⟩,(R u89 Z1465 89),Z2291,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3498,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z4038,Z951,Z951⟩,(R u36 Z1696 36),Z2541⟩,⟨⟨Z451,Z3670,Z451,Z451⟩,⟨Z1105,Z4153,Z1105,Z1105⟩,Z1890,Z2710⟩,⟨⟨Z590,Z3837,Z590,Z590⟩,Z1340,Z2158,(R Z2855 u120 120)⟩,⟨⟨(R u48 Z752 48),Z3952,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1514,Z2329,(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3530,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,(R Z4060 u60 60),Z998,Z998⟩,Z1744,Z2586⟩,⟨⟨Z481,Z3721,Z481,Z481⟩,(R u71 Z1148 71),(R u70 Z1940 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z633,Z3884,Z633,Z633⟩,Z1377,Z2203,(R u57 Z2919 57)⟩,⟨⟨(R u89 (R u65 Z826 65) 89),(R Z3976 u62 62),(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,(R u32 Z1540 32),(R Z2377 u112 112),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3415,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z886,Z4002,Z886,Z886⟩,(R u32 Z1592 32),Z2421⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3596,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,(R Z4088 u62 62),Z1039,Z1039⟩,(R Z1797 u100 100),Z2639⟩,⟨⟨Z527,Z3780,Z527,Z527⟩,(R u121 (R u89 Z1252 89) 121),(R u71 Z2003 71),(R Z2802 u120 120)⟩,⟨⟨(R u70 Z679 70),Z3919,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1426 u96 96),Z2259,Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3446,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z4022,Z921,Z921⟩,(R u1 Z1650 1),(R (R u48 (R Z2459 u40 40) 48) u64 64)⟩,⟨⟨Z421,Z3644,Z421,Z421⟩,⟨(R u6 Z1077 6),Z4131,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1866,(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨Z574,Z3817,Z574,Z574⟩,(R u89 Z1297 89),Z2124,Z2823⟩,⟨⟨(R u71 Z721 71),Z3940,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),Z2300,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3508,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z4043,Z957,Z957⟩,(R u36 Z1704 36),Z2557⟩,⟨⟨Z460,Z3675,Z460,Z460⟩,⟨(R u7 Z1118 7),(R Z4159 u60 60),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1901 u69 69),Z2722⟩,⟨⟨(R Z602 u5 5),Z3845,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1346 u25 25),(R (R Z2167 u105 105) u122 122),(R u56 Z2863 56)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3960,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1526,Z2334,Z3319⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3564,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z4066,Z1002,Z1002⟩,(R u36 Z1749 36),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z490,Z3735,Z490,Z490⟩,(R u71 Z1155 71),(R u70 Z1949 70),(R u56 Z2756 56)⟩,⟨⟨(R u6 Z644 6),Z3897,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1383,(R (R Z2220 u105 105) u123 123),(R u57 Z2924 57)⟩,⟨⟨Z845,Z3980,Z845,Z845⟩,Z1547,Z2382,Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z4006,Z895,Z895⟩,(R u32 Z1601 32),Z2427⟩,⟨⟨(R u1 Z373 1),Z3614,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z4116,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u36 Z1808 36),(R Z2645 u123 123)⟩,⟨⟨Z551,Z3786,Z551,Z551⟩,(R u121 (R u89 Z1260 89) 121),(R (R (R Z2063 u100 100) u112 112) u120 120),(R u56 Z2807 56)⟩,⟨⟨(R u7 Z691 7),Z3925,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1453 u25 25),(R (R Z2274 u100 100) u112 112),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3467,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z4027,Z933,Z933⟩,(R u1 Z1659 1),(R u57 Z2493 57)⟩,⟨⟨Z428,Z3653,Z428,Z428⟩,⟨(R u70 Z1091 70),(R Z4137 u60 60),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1876 u5 5),Z2688⟩,⟨⟨Z578,Z3827,Z578,Z578⟩,(R u89 Z1303 89),Z2138,Z2844⟩,⟨⟨(R u71 Z729 71),Z3944,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1484 32),Z2306,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3514,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z976,Z4048,Z976,Z976⟩,Z1718,Z2562⟩,⟨⟨Z469,Z3708,Z469,Z469⟩,⟨(R u7 Z1126 7),(R Z4166 u60 60),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1912 6),Z2726⟩,⟨⟨Z616,Z3866,Z616,Z616⟩,(R u89 Z1351 89),Z2188,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3966,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1531 u96 96),Z2360,Z3325⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3570,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1009,Z4071,Z1009,Z1009⟩,Z1757,Z2606⟩,⟨⟨Z500,Z3741,Z500,Z500⟩,(R u56 Z1170 56),Z1958,(R u56 Z2765 56)⟩,⟨⟨(R u6 Z651 6),Z3903,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1392 32),(R u48 Z2224 48),(R u57 Z2955 57)⟩,⟨⟨Z854,Z3984,Z854,Z854⟩,Z1573,(R u48 Z2386 48),Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3386,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3993,Z866,Z866⟩,(R Z1581 u96 96),(R u48 Z2392 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3578,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1022,Z4079,Z1022,Z1022⟩,Z1783,Z2617⟩,⟨⟨Z513,Z3761,Z513,Z513⟩,Z1190,(R Z1979 u40 40),Z2786⟩,⟨⟨(R u70 Z667 70),Z3908,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,(R u36 Z2232 36),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3434,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z903,Z4013,Z903,Z903⟩,(R (R u32 Z1611 32) u64 64),(R Z2433 u112 112)⟩,⟨⟨(R Z391 u25 25),Z3619,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨(R u6 Z1063 6),Z4122,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u36 Z1823 36),Z2651⟩,⟨⟨Z562,Z3801,Z562,Z562⟩,Z1286,(R u57 Z2076 57),(R u56 Z2812 56)⟩,⟨⟨(R u7 Z703 7),Z3930,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u89 Z1459 89),Z2283,(R u128 Z3198 128)⟩⟩,⟨⟨⟨Z162,Z3488,Z162,Z162⟩,⟨Z947,Z4033,Z947,Z947⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2503 57)⟩,⟨⟨Z440,Z3661,Z440,Z440⟩,⟨(R u70 Z1100 70),(R Z4150 u60 60),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1884,Z2700⟩,⟨⟨Z584,Z3832,Z584,Z584⟩,Z1330,Z2143,Z2850⟩,⟨⟨(R u48 Z743 48),Z3949,(R u48 Z743 48),(R u48 Z743 48)⟩,(R Z1506 u62 62),(R Z2326 u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3522,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z4056,Z986,Z986⟩,(R Z1741 u100 100),Z2579⟩,⟨⟨Z477,Z3716,Z477,Z477⟩,(R u71 Z1142 71),(R u6 Z1925 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z628 u69 69),Z3881,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1373 u123 123),Z2195,(R u57 Z2915 57)⟩,⟨⟨(R Z814 u25 25),(R Z3973 u60 60),(R Z814 u25 25),(R Z814 u25 25)⟩,(R u32 Z1537 32),Z2372,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3410,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z3997,Z880,Z880⟩,(R Z1585 u96 96),Z2401⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3593,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z4084,Z1032,Z1032⟩,(R Z1794 u100 100),Z2626⟩,⟨⟨Z522,Z3775,Z522,Z522⟩,(R u121 (R u89 Z1246 89) 121),(R u71 Z1999 71),Z2797⟩,⟨⟨(R u70 Z674 70),Z3912,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1422 u96 96),(R u48 (R u36 Z2241 36) 48),(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3441,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z4017,Z911,Z911⟩,(R u1 Z1644 1),(R u48 Z2448 48)⟩,⟨⟨(R u65 Z405 65),Z3629,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z4127,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1853,(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨Z569,Z3808,Z569,Z569⟩,(R Z1292 u25 25),(R u57 Z2083 57),Z2817⟩,⟨⟨(R u71 Z714 71),(R Z3936 u62 62),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u89 Z1466 89),Z2297,Z3211⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3500,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z4039,Z952,Z952⟩,Z1698,Z2547⟩,⟨⟨Z454,Z3671,Z454,Z454⟩,⟨Z1110,(R Z4155 u60 60),Z1110,Z1110⟩,Z1892,Z2713⟩,⟨⟨Z596,Z3839,Z596,Z596⟩,(R Z1343 u25 25),Z2161,(R Z2856 u120 120)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3957,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1516,(R u48 Z2330 48),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3531,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,(R Z4061 u62 62),Z999,Z999⟩,(R Z1745 u100 100),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z484,Z3722,Z484,Z484⟩,(R u71 Z1150 71),(R u70 Z1941 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3885,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1378,Z2214,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z830 65),Z3977,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1541 32),(R Z2378 u112 112),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z4003,Z889,Z889⟩,(R u32 Z1593 32),Z2422⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3599,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,Z4089,Z1043,Z1043⟩,(R u36 Z1801 36),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z528,Z3782,Z528,Z528⟩,(R u121 (R u89 Z1255 89) 121),(R u71 Z2004 71),(R Z2803 u120 120)⟩,⟨⟨Z682,Z3920,Z682,Z682⟩,Z1428,Z2265,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3452,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z4023,Z928,Z928⟩,(R u1 Z1653 1),(R (R u48 (R Z2460 u40 40) 48) u64 64)⟩,⟨⟨Z424,Z3645,Z424,Z424⟩,⟨Z1079,Z4133,Z1079,Z1079⟩,Z1869,Z2675⟩,⟨⟨Z575,Z3823,Z575,Z575⟩,(R u89 Z1298 89),Z2126,Z2824⟩,⟨⟨(R u71 Z723 71),Z3941,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,Z2301,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3509,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z963,(R Z4045 u60 60),Z963,Z963⟩,(R u36 Z1705 36),Z2559⟩,⟨⟨Z463,Z3688,Z463,Z463⟩,⟨(R u7 Z1120 7),(R Z4160 u62 62),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1902 u69 69),Z2723⟩,⟨⟨Z609,Z3849,Z609,Z609⟩,Z1347,(R (R Z2168 u105 105) u122 122),(R u56 Z2866 56)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3961,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1528 u96 96),Z2336,Z3320⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3566,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4067,Z1003,Z1003⟩,(R u36 Z1751 36),(R Z2593 u122 122)⟩,⟨⟨Z493,Z3737,Z493,Z493⟩,(R u71 Z1156 71),(R u70 Z1950 70),(R u56 Z2757 56)⟩,⟨⟨(R u6 Z647 6),Z3900,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1386 32),(R Z2221 u123 123),(R u57 Z2926 57)⟩,⟨⟨Z847,Z3981,Z847,Z847⟩,Z1549,(R u48 Z2383 48),Z3373⟩⟩⟩,⟨⟨⟨⟨Z35,Z3427,Z35,Z35⟩,⟨Z896,(R Z4009 u60 60),Z896,Z896⟩,(R u32 Z1604 32),(R Z2429 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3615,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),Z4117,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u36 Z1809 36),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z552,Z3787,Z552,Z552⟩,(R u121 (R u89 Z1261 89) 121),(R u57 Z2067 57),(R u56 Z2808 56)⟩,⟨⟨(R u7 Z694 7),Z3926,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1454 u25 25),(R (R Z2275 u100 100) u112 112),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3477,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,(R Z4029 u60 60),Z937,Z937⟩,Z1661,(R u57 Z2496 57)⟩,⟨⟨Z431,Z3654,Z431,Z431⟩,⟨(R u70 Z1093 70),(R Z4138 u62 62),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1879,(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z579,Z3828,Z579,Z579⟩,Z1306,Z2139,Z2845⟩,⟨⟨(R u71 Z730 71),Z3945,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,Z2311,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3515,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z977,Z4049,Z977,Z977⟩,Z1724,Z2563⟩,⟨⟨Z471,Z3710,Z471,Z471⟩,⟨(R u7 Z1127 7),(R Z4167 u62 62),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1914 6),Z2729⟩,⟨⟨Z619,Z3868,Z619,Z619⟩,Z1356,Z2191,(R (R u56 (R Z2883 u40 40) 56) u64 64)⟩,⟨⟨(R u1 Z802 1),Z3967,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1533 u96 96),Z2361,Z3327⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3572,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1011,Z4072,Z1011,Z1011⟩,Z1758,Z2607⟩,⟨⟨Z504,Z3756,Z504,Z504⟩,(R u56 (R u32 Z1172 32) 56),(R u7 Z1971 7),(R u56 Z2766 56)⟩,⟨⟨(R u6 Z653 6),Z3904,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1405,(R u36 Z2225 36),(R u57 Z2956 57)⟩,⟨⟨Z856,Z3985,Z856,Z856⟩,Z1575,(R u48 Z2387 48),Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3388,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3994,Z868,Z868⟩,(R Z1582 u96 96),Z2393⟩,⟨⟨Z315,Z3579,Z315,Z315⟩,⟨(R Z1025 u5 5),Z4080,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1784,Z2618⟩,⟨⟨Z516,Z3762,Z516,Z516⟩,(R (R Z1213 u96 96) u120 120),(R u71 Z1991 71),Z2787⟩,⟨⟨(R u70 Z668 70),Z3909,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,(R u48 (R u36 Z2234 36) 48),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3436,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z4014,Z905,Z905⟩,(R (R u32 Z1612 32) u64 64),(R u48 Z2436 48)⟩,⟨⟨(R u65 Z396 65),Z3620,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),Z4123,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R u36 Z1824 36) u40 40),(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨Z563,Z3803,Z563,Z563⟩,Z1287,(R u57 Z2078 57),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z704 7),(R Z3933 u60 60),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u89 Z1460 89),Z2285,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3491,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z948,Z4034,Z948,Z948⟩,Z1693,(R u57 Z2505 57)⟩,⟨⟨Z442,Z3663,Z442,Z442⟩,⟨(R u70 Z1102 70),(R Z4151 u62 62),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1886,Z2703⟩,⟨⟨Z586,Z3833,Z586,Z586⟩,Z1332,Z2154,(R Z2853 u120 120)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3950,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1512,(R (R Z2327 u105 105) u125 125),(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3524,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z987,Z4057,Z987,Z987⟩,(R Z1742 u100 100),Z2580⟩,⟨⟨Z478,Z3718,Z478,Z478⟩,(R u71 Z1144 71),(R Z1926 u40 40),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z631 u69 69),Z3882,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1375,Z2196,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z821 65),(R Z3974 u60 60),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1538 32),Z2374,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3998,Z882,Z882⟩,Z1586,Z2419⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3594,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z4085,Z1034,Z1034⟩,(R Z1795 u100 100),Z2627⟩,⟨⟨Z524,Z3776,Z524,Z524⟩,(R u121 (R u89 Z1249 89) 121),(R u71 Z2000 71),(R Z2800 u120 120)⟩,⟨⟨(R u70 Z676 70),Z3917,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1423 u96 96),Z2252,(R u128 Z3096 128)⟩⟩,⟨⟨⟨Z88,Z3443,Z88,Z88⟩,⟨Z913,Z4018,Z913,Z913⟩,(R u1 Z1647 1),(R (R u48 (R Z2456 u40 40) 48) u64 64)⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3632,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,⟨(R u6 Z1074 6),(R Z4129 u60 60),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1860,(R u56 Z2660 56)⟩,⟨⟨Z571,Z3809,Z571,Z571⟩,(R Z1293 u25 25),Z2086,Z2818⟩,⟨⟨(R u71 Z717 71),Z3937,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1468,Z2298,Z3228⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3503,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z954,Z4041,Z954,Z954⟩,Z1699,Z2548⟩,⟨⟨Z457,Z3672,Z457,Z457⟩,⟨(R u7 Z1113 7),(R Z4156 u62 62),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1895,Z2716⟩,⟨⟨Z599,Z3840,Z599,Z599⟩,(R Z1344 u25 25),(R (R Z2164 u105 105) u122 122),(R Z2857 u120 120)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3958,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1517,(R u48 Z2331 48),Z3317⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3534,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z4062,Z1000,Z1000⟩,Z1746,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z486,Z3724,Z486,Z486⟩,(R u71 Z1152 71),(R u70 Z1944 70),Z2753⟩,⟨⟨(R u6 Z638 6),Z3886,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1380 32),(R (R Z2217 u105 105) u123 123),(R u57 Z2921 57)⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z3978,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,(R u32 Z1543 32),(R Z2379 u112 112),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z4004,Z892,Z892⟩,(R u32 Z1595 32),Z2424⟩,⟨⟨Z368,Z3602,Z368,Z368⟩,⟨Z1045,Z4113,Z1045,Z1045⟩,(R u36 Z1802 36),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z549,Z3783,Z549,Z549⟩,(R u121 (R u89 Z1257 89) 121),Z2005,(R Z2805 u120 120)⟩,⟨⟨Z686,Z3921,Z686,Z686⟩,(R Z1450 u25 25),(R (R Z2270 u100 100) u112 112),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3454,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z4025,Z929,Z929⟩,(R u1 Z1655 1),(R (R u48 (R Z2461 u40 40) 48) u64 64)⟩,⟨⟨Z425,Z3651,Z425,Z425⟩,⟨(R u70 Z1086 70),Z4134,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1874 u5 5),Z2677⟩,⟨⟨Z576,Z3825,Z576,Z576⟩,(R u89 Z1300 89),Z2135,Z2832⟩,⟨⟨(R u71 Z726 71),Z3942,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1482 32),Z2302,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3510,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z973,(R Z4046 u62 62),Z973,Z973⟩,(R u36 Z1707 36),Z2560⟩,⟨⟨Z466,Z3706,Z466,Z466⟩,⟨(R u7 Z1122 7),Z4161,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1904 u69 69),Z2724⟩,⟨⟨Z610,Z3854,Z610,Z610⟩,(R Z1348 u25 25),(R Z2169 u122 122),(R u56 Z2872 56)⟩,⟨⟨Z792,Z3962,Z792,Z792⟩,(R Z1529 u96 96),(R u48 Z2340 48),Z3321⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3568,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z4068,Z1004,Z1004⟩,(R u36 Z1752 36),Z2594⟩,⟨⟨Z495,Z3738,Z495,Z495⟩,Z1158,(R u70 Z1951 70),Z2759⟩,⟨⟨(R u6 Z648 6),Z3901,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1387 32),(R (R Z2222 u105 105) u123 123),(R u57 (R Z2929 u25 25) 57)⟩,⟨⟨Z849,Z3982,Z849,Z849⟩,Z1550,(R u48 Z2384 48),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3430,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,(R Z4010 u60 60),Z898,Z898⟩,(R u32 Z1608 32),(R Z2430 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3616,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1055 u69 69),Z4118,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R u36 Z1820 36) u40 40),Z2647⟩,⟨⟨Z553,Z3789,Z553,Z553⟩,(R u89 Z1263 89),(R u57 Z2070 57),(R u56 Z2809 56)⟩,⟨⟨(R u7 Z695 7),Z3927,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u89 Z1455 89),Z2276,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3479,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,(R Z4030 u62 62),Z939,Z939⟩,(R u65 Z1670 65),(R u57 Z2497 57)⟩,⟨⟨Z433,Z3656,Z433,Z433⟩,⟨(R u70 Z1095 70),Z4139,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1880,(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z580,Z3829,Z580,Z580⟩,Z1312,Z2140,Z2846⟩,⟨⟨(R u71 Z732 71),Z3946,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2317,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3517,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z979,Z4052,Z979,Z979⟩,Z1725,Z2564⟩,⟨⟨Z472,Z3712,Z472,Z472⟩,(R u7 Z1129 7),(R u6 Z1915 6),Z2730⟩,⟨⟨Z622,Z3872,Z622,Z622⟩,(R u89 Z1360 89),Z2192,(R (R u56 (R Z2884 u40 40) 56) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3968,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,Z2362,Z3328⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3574,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,(R Z4074 u60 60),Z1013,Z1013⟩,Z1760,Z2613⟩,⟨⟨Z506,Z3758,Z506,Z506⟩,(R u56 Z1176 56),(R u7 Z1976 7),(R Z2778 u62 62)⟩,⟨⟨Z656,Z3905,Z656,Z656⟩,Z1409,Z2227,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z858,Z3986,Z858,Z858⟩,Z1576,(R u48 Z2388 48),Z3382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
