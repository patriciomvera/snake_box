import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 15436144742) (lf 125905692598437) (lf 125905692598437)) (lf 4362592311) (lf 6510338127)) (node (node (lf 1433735) (lf 3178801) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 116559507521576) (lf 3288703013) (lf 3288703013)) (lf 97926090784102505085681668) (lf 196819494158374)) (node (node (lf 84022336846697872777953286) (lf 3490135) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638464533) (lf 125357748158536) (lf 31339638464533) (lf 31339638464533)) (lf 6241787981) (lf 139104127639781)) (node (node (lf 6241361941) (lf 1089553) (lf 6241361941) (lf 6241361941)) (lf 106115288719529) (lf 1531274456545656852) (lf 8892402629997261095088))) (node (node (node (lf 1105927) (lf 3244301) (lf 1105927) (lf 1105927)) (node (lf 56628540137507) (lf 12215001142) (lf 56628540137507) (lf 56628540137507)) (lf 864796144030826654) (lf 1004422578034032798)) (node (node (lf 1543675923) (lf 3522871) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 14631206964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687899719) (lf 8781695141208057757862)) (node (node (lf 7896026205551422750854) (lf 3375461) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 828761849185206420) (lf 123159664394326) (lf 828761849185206420) (lf 828761849185206420)) (lf 6375989319) (lf 9298240007367613317292)) (node (node (lf 6375596055) (lf 14227767301) (lf 6375596055) (lf 6375596055)) (lf 7084382990303170461848) (lf 1540282755446259734) (lf 16577650871))) (node (node (node (lf 7379382255801213173892) (lf 3277077) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 15302008932) (lf 26940786647049) (lf 26940786647049)) (lf 106115691421857) (lf 123709957996704)) (node (node (lf 46732801122323) (lf 3178821) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 126456051843126) (lf 12819226791) (lf 12819226791)) (lf 1646665) (lf 132506789388457)) (node (node (lf 84122774184073) (lf 3309935) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 15705309280) (lf 105015642742935) (lf 105015642742935)) (lf 62128917192783) (lf 131407411994799)) (node (node (lf 53330676293663) (lf 16643981317) (lf 53330676293663) (lf 53330676293663)) (lf 855787295844155546) (lf 53332287348809) (lf 1153058410315186360))) (node (node (node (lf 1679493) (lf 3522851) (lf 1679493) (lf 1679493)) (node (lf 128104447385737) (lf 109961363914776) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933595545760) (lf 130307766132963)) (node (node (lf 117110136348821) (lf 3195211) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607919) (lf 2064570) (lf 132504104607919) (lf 132504104607919)) (lf 1044949476249747652) (lf 131407411765419)) (node (node (lf 87421711769747) (lf 3539321) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524279136297) (lf 136355548954736) (lf 66524279136297) (lf 66524279136297)) (lf 8855378520966094717072) (lf 1657386792527724592)) (node (node (lf 8264866511433774596240) (lf 1523847) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100906021021) (lf 122610245066955) (lf 141304224686305)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 1026915284316102788) (lf 16107233392) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 4228309023) (lf 12913153249393488019486)) (node (node (lf 1695919) (lf 3326257) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 125355600674856) (lf 7315234853) (lf 7315234853)) (lf 125907840344261) (lf 128108608643239)) (node (node (lf 118207768879251) (lf 3277149) (lf 118207768879251) (lf 118207768879251)) (node (lf 1387139475112755220) (lf 136352864600136) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 7315628109) (lf 139104127639725)) (node (node (lf 12684861595) (lf 11274616837) (lf 12684861595) (lf 12684861595)) (lf 136901614297257) (lf 14295908500) (lf 2023651))) (node (node (node (lf 581639) (lf 3162383) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 12886089792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356260897) (lf 53332689952801)) (node (node (lf 12013707411) (lf 3309885) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 15704948788) (lf 7449485359) (lf 7449485359)) (lf 98530627489893313900199942) (lf 132506789404901)) (node (node (lf 18143619768329) (lf 3506533) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339772698647) (lf 131955757547606) (lf 31339772698647) (lf 31339772698647)) (lf 14027448519) (lf 62129856897071)) (node (node (lf 12819112095) (lf 1785861) (lf 12819112095) (lf 12819112095)) (lf 9150449853405299277976) (lf 122609976533143) (lf 25233924152))) (node (node (node (lf 630801) (lf 3277079) (lf 630801) (lf 630801)) (node (lf 10920724719606218145800) (lf 1917073) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197744817) (lf 140752589553824)) (node (node (lf 46732801187861) (lf 3342661) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 16912924726) (lf 1450033) (lf 1450033)) (lf 12101424440460528091144) (lf 136905372803273)) (node (node (lf 88520954912905) (lf 3441009) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076626847213796245654) (lf 126459138850916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 62128917192777) (lf 1080995317645164718)) (node (node (lf 53330676293657) (lf 1187847) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977645) (lf 48934106505241) (lf 140754468831420))) (node (node (node (lf 918828892453732484) (lf 3326245) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 123155503644696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 130307766132901)) (node (node (lf 7822230220957683957892) (lf 3260753) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607913) (lf 14631305280) (lf 132504104607913) (lf 132504104607913)) (lf 1044949476249747592) (lf 1071986469458493610)) (node (node (lf 120409073885339) (lf 3359103) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023605) (lf 14698586323) (lf 132507192074449)) (node (node (lf 1306066984232058915) (lf 13422878792) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 139101174472877) (lf 122060489244826) (lf 141303956250817)))) (node (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 25841275035683) (lf 2064519) (lf 25841275035683) (lf 25841275035683)) (lf 106115691405471) (lf 123710025162959)) (node (node (lf 270353) (lf 3473717) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 136350717116456) (lf 12684992683) (lf 12684992683)) (lf 1026932878649892996) (lf 135805324288199)) (node (node (lf 100615985488019) (lf 3342687) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973740197) (lf 123159530176596) (lf 101716973740197) (lf 101716973740197)) (lf 14027432133) (lf 139104396091597)) (node (node (lf 846764701413228692) (lf 12214255621) (lf 846764701413228692) (lf 846764701413228692)) (lf 136902151184565) (lf 1761367) (lf 1859763))) (node (node (node (lf 1630343) (lf 3293455) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 14228267092) (lf 127005875364007) (lf 127005875364007)) (lf 96716463925156082222497824) (lf 12986944728738600517664)) (node (node (lf 14161207443) (lf 3375425) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 12483739702) (lf 7449600047) (lf 7449600047)) (lf 127007486189767) (lf 136905372803303)) (node (node (lf 48930482233365) (lf 3424615) (lf 48930482233365) (lf 48930482233365)) (node (lf 1396146674501730326) (lf 15302606948) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14966972619) (lf 7449927727)) (node (node (lf 14966579355) (lf 15301640197) (lf 14966579355) (lf 14966579355)) (lf 103916399648939) (lf 1108007568553951382) (lf 141303956300009))) (node (node (node (lf 630813) (lf 3473689) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 16644186232) (lf 128104447402149) (lf 128104447402149)) (lf 106115557105825) (lf 128658297356515)) (node (node (lf 99516071190675) (lf 3342663) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416605737) (lf 14362820694) (lf 35737416605737) (lf 35737416605737)) (lf 114912455614661) (lf 9150666052579048063176)) (node (node (lf 6789122479188201341064) (lf 3539313) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953558581) (lf 16913301604) (lf 35737953558581) (lf 35737953558581)) (lf 123709085573321) (lf 62129856946225)) (node (node (lf 106113677910169) (lf 10201653272) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187765) (lf 53332287332377) (lf 909407))) (node (node (node (lf 385055) (lf 3309863) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 131951596797976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530236715075) (lf 1062977070778040484)) (node (node (lf 47830433718291) (lf 3424597) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282405043) (lf 15705047104) (lf 12282405043) (lf 12282405043)) (lf 129206509478091) (lf 62129722662989)) (node (node (lf 120409073868947) (lf 3506559) (lf 120409073868947) (lf 120409073868947)) (lf 35737953443865) (lf 14698569875) (lf 132507057856721)) (node (node (lf 55528894275619) (lf 14362402902) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 53332555767885) (lf 1157563659344281792)))) (node (node (node (node (lf 1122437) (lf 3227913) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 11275477032) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309471) (lf 1008928926708973774)) (node (node (lf 1319057) (lf 3408183) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 105565196386356) (lf 15906250925) (lf 15906250925)) (lf 47833655337027) (lf 127008828350631)) (node (node (lf 6715326495144419672198) (lf 3473761) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103915996881045) (lf 131955623329876) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 9298240007368016167116)) (node (node (lf 6375612447) (lf 12885426181) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 1540282755513507910) (lf 16712130775))) (node (node (node (lf 79791760533807327459983364) (lf 3522835) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 1786001) (lf 1384489) (lf 1384489)) (lf 11806208975238511067168) (lf 123710025113761)) (node (node (lf 1220629) (lf 3506497) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 117659958689846) (lf 16040468655) (lf 16040468655)) (lf 1035941177416278150) (lf 136904835915945)) (node (node (lf 84628054252196339615170568) (lf 3178861) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015777091751) (lf 16644784248) (lf 105015777091751) (lf 105015777091751)) (lf 16040845519) (lf 132507192090799)) (node (node (lf 8191210140627843104918) (lf 1916933) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 53332287348821) (lf 140754200477928))) (node (node (node (lf 1417361) (lf 3277083) (lf 1417361) (lf 1417361)) (node (lf 128104447402121) (lf 98966247473176) (lf 128104447402121) (lf 128104447402121)) (lf 141300197695665) (lf 195720318328868)) (node (node (lf 117110136283283) (lf 3457353) (lf 117110136283283) (lf 117110136283283)) (node (lf 91880723694654925561987088) (lf 15436562534) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 114912455614601) (lf 9150666052579047833768)) (node (node (lf 828750302635278472) (lf 3424633) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35737953558569) (lf 16913317990) (lf 35737953558569) (lf 35737953558569)) (lf 132505178579145) (lf 1657386792662171696)) (node (node (lf 123705863938201) (lf 12080701492) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665325) (lf 66526963769417) (lf 210014103650366))) (node (node (node (lf 1302673) (lf 3424553) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 100066832859176) (lf 129205167055019) (lf 129205167055019)) (lf 46734412161093) (lf 1892455)) (node (node (lf 30238650327059) (lf 3359063) (lf 30238650327059) (lf 30238650327059)) (node (lf 12282388627) (lf 116561655005256) (lf 12282388627) (lf 12282388627)) (lf 128656686547147) (lf 132507057873125)) (node (node (lf 2214830101) (lf 1089543) (lf 2214830101) (lf 2214830101)) (lf 106115288719541) (lf 51132995510293) (lf 141303419314385)) (node (node (lf 55528894341157) (lf 15033491552) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808193998979228) (lf 1826911) (lf 3162371))))) (node (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 1916935) (lf 125906229469349) (lf 125906229469349)) (lf 4362592303) (lf 6510338079)) (node (node (lf 1695879) (lf 3211569) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 117659019165736) (lf 4094042157) (lf 4094042157)) (lf 97926681079912863791333380) (lf 1612349146650951718)) (node (node (lf 84023517438318590189256710) (lf 3539287) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661720085) (lf 126457259802696) (lf 33538661720085) (lf 33538661720085)) (lf 7315529805) (lf 130307900350669)) (node (node (lf 6241624093) (lf 1187973) (lf 6241624093) (lf 6241624093)) (lf 106115288719513) (lf 12544200349672429617172) (lf 9445818464107209818288))) (node (node (node (lf 73735) (lf 3260685) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 1523729) (lf 56628540203047) (lf 56628540203047)) (lf 860289795624386718) (lf 1843297)) (node (node (lf 1234000593027235859) (lf 3178813) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 1433647) (lf 123157382692916) (lf 1433647) (lf 1433647)) (lf 47834057990211) (lf 9076843046387410583718)) (node (node (lf 1253401) (lf 3391845) (lf 1253401) (lf 1253401)) (node (lf 846776247694688404) (lf 125358687682646) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449731143) (lf 1957999)) (node (node (lf 6375858207) (lf 14228168788) (lf 6375858207) (lf 6375858207)) (lf 9150449853405433594024) (lf 122609976631447) (lf 1117028512710705334))) (node (node (node (lf 7379454313395251101828) (lf 3162391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218145828) (lf 15435874321) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197744829) (lf 140752589668512)) (node (node (lf 29139004497941) (lf 3195205) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 15704965174) (lf 16040452263) (lf 16040452263)) (lf 40136939708425) (lf 136904835899593)) (node (node (lf 101715094462613) (lf 3342703) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 131956428636256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53331750395977) (lf 1080995317913796814)) (node (node (lf 35736342732825) (lf 16644087928) (lf 35736342732825) (lf 35736342732825)) (lf 846779546229620890) (lf 66526963769431) (lf 140754200363192))) (node (node (node (lf 1417373) (lf 3195173) (lf 1417373) (lf 1417373)) (node (lf 101716705222793) (lf 116558433779736) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595480224) (lf 128108474425541)) (node (node (lf 6641530511650192507012) (lf 3178833) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 109964048269376) (lf 106114751766697) (lf 106114751766697)) (lf 936859236700815496) (lf 129207851638955)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279136281) (lf 16913399920) (lf 66524279136281) (lf 66524279136281)) (lf 8855446076609906966672) (lf 141303419363565)) (node (node (lf 8265006124671624773776) (lf 12885426183) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138605) (lf 122610245066907) (lf 141304224686273)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 1026919682362613892) (lf 16643981319) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 11732417495893667069982) (lf 123710025195735)) (node (node (lf 927837191354318982) (lf 3375413) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 126455112319016) (lf 7315365933) (lf 7315365933)) (lf 125908377215173) (lf 135805726957799)) (node (node (lf 100615985504407) (lf 3342685) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387141674136010772) (lf 16913072200) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14027432139) (lf 139104396091621)) (node (node (lf 10805813397) (lf 11275378728) (lf 10805813397) (lf 10805813397)) (lf 136901614297241) (lf 117112082825364) (lf 2023635))) (node (node (node (lf 1122439) (lf 3211535) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 13422362641) (lf 100617059377319) (lf 100617059377319)) (lf 35738356228145) (lf 53332555800609)) (node (node (lf 14161191059) (lf 3211583) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 131953475846196) (lf 4228243499) (lf 4228243499)) (lf 98531217785703672605851654) (lf 136904835916005)) (node (node (lf 48930482233367) (lf 3539301) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307581975) (lf 136353804124246) (lf 34638307581975) (lf 34638307581975)) (lf 14966989007) (lf 7584211023)) (node (node (lf 14966595743) (lf 1785989) (lf 14966595743) (lf 14966595743)) (lf 105016045559987) (lf 135804653068439) (lf 206716306915384))) (node (node (node (lf 237573) (lf 3375385) (lf 237573) (lf 237573)) (node (lf 10920724719606218129416) (lf 16107044881) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 141300197744801) (lf 15504023779)) (node (node (lf 83417800140907063963435012) (lf 3162439) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622121) (lf 12886425664) (lf 35737416622121) (lf 35737416622121)) (lf 12101460469257547055112) (lf 136905372803241)) (node (node (lf 101715631349909) (lf 3457393) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651826838) (lf 15705342052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 101553310987325458780586000) (lf 1076488969238724782)) (node (node (lf 87045020344130017658339344) (lf 1105937) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738221977629) (lf 66526426882073) (lf 17181941948))) (node (node (node (lf 253969) (lf 3162407) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 125354526933016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1450199766641705027) (lf 128108474179749)) (node (node (lf 7822230220957885309060) (lf 3342673) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7084346957107568115856) (lf 123158187999296) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1044949476249731208) (lf 1062978719843958954)) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (lf 31339638497305) (lf 14295916691) (lf 132507192074417)) (node (node (lf 1351717) (lf 14227767303) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 122060489179290) (lf 141303956119745)))) (node (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 30239321546787) (lf 10200743953) (lf 30239321546787) (lf 30239321546787)) (lf 106115691372719) (lf 123710025162911)) (node (node (lf 401425) (lf 3506485) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 16912810024) (lf 15906218155) (lf 15906218155)) (lf 1026937276696404100) (lf 135805324288167)) (node (node (lf 118208171532435) (lf 3375457) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996995733) (lf 125358553464916) (lf 103915996995733) (lf 103915996995733)) (lf 15906513101) (lf 139104396091565)) (node (node (lf 1302559) (lf 12214902838) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 52232775721031) (lf 1728691))) (node (node (node (lf 1122313) (lf 3326223) (lf 1122313) (lf 1122313)) (node (lf 819750800968704134) (lf 14362001425) (lf 819750800968704134) (lf 819750800968704134)) (lf 11806208975238779568176) (lf 12986944728738332016672)) (node (node (lf 12013756563) (lf 3408193) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 105565330604086) (lf 11879702699) (lf 11879702699)) (lf 127008023060679) (lf 132506789404873)) (node (node (lf 48930482233353) (lf 3457383) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437260579666835849238) (lf 15436824678) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040714443) (lf 13503521126143398363182)) (node (node (lf 12819095703) (lf 15301910628) (lf 12819095703) (lf 12819095703)) (lf 103916399648923) (lf 1108003719927611542) (lf 141303956299961))) (node (node (node (lf 630829) (lf 3490073) (lf 630829) (lf 630829)) (node (lf 128104984289447) (lf 2064401) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728433) (lf 1876069)) (node (node (lf 117108257235091) (lf 3375433) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695672361) (lf 1786042) (lf 62125695672361) (lf 62125695672361)) (lf 128106595147973) (lf 9150666052579048063144)) (node (node (lf 720660063086346376) (lf 3252619) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 31339772813353) (lf 15705358438) (lf 31339772813353) (lf 31339772813353)) (lf 132505178595529) (lf 62129856716849)) (node (node (lf 123705863954585) (lf 11274616839) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187757) (lf 66526426865737) (lf 909375))) (node (node (node (lf 647199) (lf 3326247) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 136349643374616) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 1044961022799544484)) (node (node (lf 30238650343447) (lf 3473749) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550840499) (lf 131954281152576) (lf 12550840499) (lf 12550840499)) (lf 129207314784459) (lf 62129722662957)) (node (node (lf 837756402579759250) (lf 3539327) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023593) (lf 1744981) (lf 132507057856689)) (node (node (lf 29140078370853) (lf 1785863) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 53332555767837) (lf 1157563659344150720)))) (node (node (node (node (lf 1220741) (lf 3326217) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 12080021521) (lf 56628540153895) (lf 56628540153895)) (lf 864796144299327662) (lf 1008928926708973726)) (node (node (lf 1450129) (lf 3424567) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 109963242962996) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 131407143297191)) (node (node (lf 7895918115861830975622) (lf 3490145) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 136353669906516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 5436465223) (lf 9298240007368016167084)) (node (node (lf 4228112411) (lf 12885991488) (lf 4228112411) (lf 4228112411)) (lf 136902151184553) (lf 1540282755513507862) (lf 16712130743))) (node (node (node (lf 79791760605864921497911300) (lf 3178773) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 15033171985) (lf 26940786663461) (lf 26940786663461)) (lf 11806208974138999439392) (lf 141302345490593)) (node (node (lf 29138736029715) (lf 3522881) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 14631223350) (lf 11745452199) (lf 11745452199)) (lf 1035945575462789254) (lf 128108608430249)) (node (node (lf 84628054252200188107210760) (lf 3309933) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 105015777091735) (lf 2064602) (lf 105015777091735) (lf 105015777091735)) (lf 8781650092566125297862) (lf 132507192058063)) (node (node (lf 1318945) (lf 1917061) (lf 1318945) (lf 1318945)) (lf 102816351084699) (lf 48934106603593) (lf 1153058410315186360))) (node (node (node (lf 1679505) (lf 3211553) (lf 1679505) (lf 1679505)) (node (lf 101716705222821) (lf 100065759117336) (lf 101716705222821) (lf 101716705222821)) (lf 141300197695649) (lf 195719848296484)) (node (node (lf 99516339658901) (lf 3490121) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494582086001678942224) (lf 1917114) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128106595147913) (lf 9150666052578913616040)) (node (node (lf 828750302635262088) (lf 3449251) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35737953558553) (lf 16108044400) (lf 35737953558553) (lf 35737953558553)) (lf 132506252353741) (lf 13577312605488510795824)) (node (node (lf 123708011454621) (lf 12214255623) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665309) (lf 53332287234073) (lf 141304224751857))) (node (node (node (lf 1433745) (lf 3457321) (lf 1433745) (lf 1433745)) (node (lf 102266259734699) (lf 12483625000) (lf 102266259734699) (lf 102266259734699)) (lf 55530505183301) (lf 61029808136231)) (node (node (lf 47830836371475) (lf 3408215) (lf 47830836371475) (lf 47830836371475)) (node (lf 12550824083) (lf 117661166649416) (lf 12550824083) (lf 12550824083)) (lf 1679437) (lf 139104396091627)) (node (node (lf 4093911069) (lf 1106053) (lf 4093911069) (lf 4093911069)) (lf 101717107974313) (lf 1531274456747122756) (lf 141303419117745)) (node (node (lf 88253503491431971867082756) (lf 15301640199) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 53332690001999) (lf 3187075))))) (node (node (node (node (node (lf 548899) (lf 3326211) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 1917063) (lf 125906229502117) (lf 125906229502117)) (lf 4362592287) (lf 6376054863)) (node (node (lf 1433759) (lf 3244337) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 14631108648) (lf 7315267629) (lf 7315267629)) (lf 97926681115943859833552900) (lf 131407277777123)) (node (node (lf 87421443301523) (lf 3178845) (lf 87421443301523) (lf 87421443301523)) (node (lf 1387141674337476644) (lf 15705112648) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 6241755205) (lf 130307900350637)) (node (node (lf 10805813403) (lf 10200743941) (lf 10805813403) (lf 10805813403)) (lf 136902151184567) (lf 14295908548) (lf 9445818464106941382832))) (node (node (node (lf 188423) (lf 3293453) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 1523857) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1581121) (lf 53332690051153)) (node (node (lf 10134659219) (lf 3195197) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 125356405981236) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 9076870068535266164902)) (node (node (lf 18143619768341) (lf 3424613) (lf 18143619768341) (lf 18143619768341)) (node (lf 846777897163456660) (lf 126458199326806) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449862223) (lf 7584211047)) (node (node (lf 10805829787) (lf 14362001413) (lf 10805829787) (lf 10805829787)) (lf 9150449853405433594008) (lf 118211661586583) (lf 2039929))) (node (node (node (lf 237585) (lf 3211543) (lf 237585) (lf 237585)) (node (lf 10920688686960707141640) (lf 15436226662) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 141300197744825) (lf 1153045214564843680)) (node (node (lf 46731190542357) (lf 3227973) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 131953610063926) (lf 16040583343) (lf 16040583343)) (lf 12101460473106039095364) (lf 136904835899561)) (node (node (lf 88520954929289) (lf 3375473) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925158) (lf 136354475212896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 62127843418185) (lf 1080995317913796782)) (node (node (lf 53328528777241) (lf 2064389) (lf 53328528777241) (lf 53328528777241)) (lf 855786745484361882) (lf 53332287348761) (lf 141304224653501))) (node (node (node (lf 1679517) (lf 3227941) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 117657945423896) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933327044768) (lf 130307497681093)) (node (node (lf 7822122132367603810436) (lf 3211601) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030833321) (lf 116561118134336) (lf 132503030833321) (lf 132503030833321)) (lf 8560226109437932765320) (lf 1071986469458690250)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953542185) (lf 16913465464) (lf 35737953542185) (lf 35737953542185)) (lf 8855446076609906933904) (lf 132507192107217)) (node (node (lf 8265006124671624741008) (lf 12886007872) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557138589) (lf 122610245001371) (lf 141304224555201)))) (node (node (node (node (lf 9798992004) (lf 3482023) (lf 9798992004) (lf 9798992004)) (node (lf 1026919682631049348) (lf 16644104312) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115691405495) (lf 123710025195727)) (node (node (lf 1187857) (lf 3391797) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 15704850472) (lf 11879686315) (lf 11879686315)) (lf 125908377247941) (lf 131407277777095)) (node (node (lf 118208171548823) (lf 3162463) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464596172608667668) (lf 117661971955796) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13758980293) (lf 132507057823949)) (node (node (lf 12684894365) (lf 12080021509) (lf 12684894365) (lf 12684894365)) (lf 106115288703145) (lf 117112082825364) (lf 2023603))) (node (node (node (lf 1237127) (lf 3244303) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 13422960712) (lf 127005338443943) (lf 127005338443943)) (lf 35738356162593) (lf 53332555735073)) (node (node (lf 10403111059) (lf 3277119) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 136351522422836) (lf 4228243495) (lf 4228243495)) (lf 98531217821735768159698950) (lf 128108608659657)) (node (node (lf 48932092846103) (lf 3359079) (lf 48932092846103) (lf 48932092846103)) (node (lf 1396149973103861798) (lf 16913186902) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 16040730831) (lf 7584210991)) (node (node (lf 10671579287) (lf 15033171973) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 1108007568553951430) (lf 206716306915384))) (node (node (node (lf 368645) (lf 3408153) (lf 368645) (lf 368645)) (node (lf 101716168335525) (lf 16107315312) (lf 101716168335525) (lf 101716168335525)) (lf 106115557171361) (lf 15772459235)) (node (node (lf 83418980732527781374738436) (lf 3211591) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695688745) (lf 13423296584) (lf 62125695688745) (lf 62125695688745)) (lf 12101460473106039095304) (lf 132506789159081)) (node (node (lf 101715094446217) (lf 3482023) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 131956697071716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 101553901283135817486237712) (lf 1974385)) (node (node (lf 87046200935750735069642768) (lf 1187975) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1423172670715166748) (lf 53332287332425) (lf 140754468831420))) (node (node (node (lf 385041) (lf 3211559) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 126454038577176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 130307497435301)) (node (node (lf 1237015) (lf 3375445) (lf 1237015) (lf 1237015)) (node (lf 8855234388183685070992) (lf 125357211287616) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 181424653697099) (lf 1071985919098699946)) (node (node (lf 120407194820755) (lf 3441023) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119913) (lf 14698602707) (lf 141303419363505)) (node (node (lf 29139809902627) (lf 14228185172) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 120410617757850) (lf 141303419248833)))) (node (node (node (node (lf 303109) (lf 3178761) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 10201735192) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372703) (lf 122610245099727)) (node (node (lf 663569) (lf 3522869) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 100067638165556) (lf 11879686309) (lf 11879686309)) (lf 1026937276964839556) (lf 128108608413863)) (node (node (lf 118209782145171) (lf 3408225) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447589) (lf 126458065109076) (lf 103916265447589) (lf 103916265447589)) (lf 15906480325) (lf 139104127590605)) (node (node (lf 2214846487) (lf 1523717) (lf 2214846487) (lf 2214846487)) (lf 136901614280873) (lf 48934106488855) (lf 135255098540210))) (node (node (node (lf 40134926082057) (lf 3391763) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583082487942) (lf 14362484822) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 11806208975238779568160) (lf 12986944727638820388896)) (node (node (lf 14161240211) (lf 3440961) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 109963377180726) (lf 11879702695) (lf 11879702695)) (lf 127008023109831) (lf 132506789404841)) (node (node (lf 84626873552489231146975240) (lf 3506535) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101717107957927) (lf 1917146) (lf 101717107957927) (lf 101717107957927)) (lf 14966972615) (lf 132507192090855)) (node (node (lf 14966579351) (lf 15435874309) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 1108007568553853078) (lf 136905775456441))) (node (node (node (lf 9887797121271134814212) (lf 3522841) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335497) (lf 2064529) (lf 101716168335497) (lf 101716168335497)) (lf 141300197728417) (lf 59930162274341)) (node (node (lf 99516339626131) (lf 3408201) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 15033909344) (lf 62126769446957) (lf 62126769446957)) (lf 110514274869385) (lf 8855486620552901755048)) (node (node (lf 828750302635278484) (lf 3375481) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 31339772813337) (lf 131956831289446) (lf 31339772813337) (lf 31339772813337)) (lf 132506252353743) (lf 62129722499121)) (node (node (lf 123708011454623) (lf 11275395112) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187741) (lf 48933972287513) (lf 778303))) (node (node (node (lf 647215) (lf 3375401) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 16912678936) (lf 129204361732267) (lf 129204361732267)) (lf 55530505150531) (lf 1062975421309026468)) (node (node (lf 47830836387863) (lf 3490133) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170899) (lf 136352327729216) (lf 12148170899) (lf 12148170899)) (lf 129207314800843) (lf 1639371844329504812)) (node (node (lf 981871590655615122) (lf 57349) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023577) (lf 51133264076869) (lf 141303419347153)) (node (node (lf 55528357437477) (lf 1785991) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697948) (lf 1567305453124812828) (lf 1157563658807279808)))) (node (node (node (node (lf 1351813) (lf 3178765) (lf 1351813) (lf 1351813)) (node (lf 30239724199971) (lf 12080783412) (lf 30239724199971) (lf 30239724199971)) (lf 864796144299327646) (lf 1008928926708908190)) (node (node (lf 1712273) (lf 3473719) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 116560312827956) (lf 15906218149) (lf 15906218149)) (lf 47834058006599) (lf 9076870068535266394310)) (node (node (lf 7896026202252887867526) (lf 3514795) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 846777897163571364) (lf 16913170516) (lf 846777897163571364) (lf 846777897163571364)) (lf 6376005711) (lf 8855504637150434525356)) (node (node (lf 6375596059) (lf 13422362629) (lf 6375596059) (lf 6375596059)) (lf 136902151184537) (lf 1540279456911376406) (lf 16577781975))) (node (node (node (lf 110512261243017) (lf 3195157) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 15033573472) (lf 22542605918217) (lf 22542605918217)) (lf 106115691421881) (lf 141302345375905)) (node (node (lf 46730922074131) (lf 3547567) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226795) (lf 123157516910646) (lf 12819226795) (lf 12819226795)) (lf 8486466157489772093574) (lf 136905372803301)) (node (node (lf 84628054252200188107194376) (lf 3342701) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015642841239) (lf 125359358771296) (lf 105015642841239) (lf 105015642841239)) (lf 1712209) (lf 132507192058031)) (node (node (lf 35736342749209) (lf 16107044869) (lf 35736342749209) (lf 35736342749209)) (lf 855787295844221098) (lf 66526426882133) (lf 140754200477880))) (node (node (node (lf 1286277) (lf 3244321) (lf 1286277) (lf 1286277)) (node (lf 128104984289445) (lf 12483493912) (lf 128104984289445) (lf 128104984289445)) (lf 7121298999747529801888) (lf 1603340847750348836)) (node (node (lf 117108525703317) (lf 3539273) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783081) (lf 16107651184) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035269) (lf 131407546245323)) (node (node (lf 1269787) (lf 3473785) (lf 1269787) (lf 1269787)) (node (lf 66524816023607) (lf 16644915320) (lf 66524816023607) (lf 66524816023607)) (lf 132506252353737) (lf 13577312605488510795824)) (node (node (lf 123708011454617) (lf 12214919222) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021045) (lf 66526963769369) (lf 141304224751841))) (node (node (node (lf 1695889) (lf 3506473) (lf 1695889) (lf 1695889)) (node (lf 128654538801323) (lf 105564391079976) (lf 128654538801323) (lf 128654538801323)) (lf 55531042054213) (lf 196819964190790)) (node (node (lf 47832446984211) (lf 3424599) (lf 47832446984211) (lf 47832446984211)) (node (lf 837769598330101906) (lf 14631370824) (lf 837769598330101906) (lf 837769598330101906)) (lf 7315497035) (lf 132507057873101)) (node (node (lf 6241394717) (lf 139269) (lf 6241394717) (lf 6241394717)) (lf 101717107974297) (lf 1531274456747122708) (lf 9445818464107210014928)) (node (node (lf 88255274378863047984037892) (lf 15301927012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356211759) (lf 6510338135) (lf 3195139))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 810742502202318980) (lf 16107044871) (lf 810742502202318980) (lf 810742502202318980)) (lf 4228309039) (lf 6376054815)) (node (node (lf 1695903) (lf 3309873) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 123156577386536) (lf 4094009381) (lf 4094009381)) (lf 117111747322053) (lf 128108608643271)) (node (node (lf 100615582834835) (lf 3195229) (lf 100615582834835) (lf 100615582834835)) (node (lf 1387141674337476628) (lf 131954818023496) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 7315497029) (lf 139104127639757)) (node (node (lf 10537361557) (lf 10201636888) (lf 10537361557) (lf 10537361557)) (lf 101717107875993) (lf 117112082825364) (lf 9445818463007429755056))) (node (node (node (lf 319495) (lf 3326221) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 12885426193) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356260913) (lf 53332690051105)) (node (node (lf 10403094675) (lf 3277117) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 126455917625396) (lf 4228259887) (lf 4228259887)) (lf 56630687948871) (lf 9076870067985174806694)) (node (node (lf 13745439023113) (lf 3457381) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 15705227350) (lf 1499191) (lf 1499191)) (lf 14027448523) (lf 62129856897103)) (node (node (lf 10805829783) (lf 14362386518) (lf 10805829783) (lf 10805829783)) (lf 9150449853405433495704) (lf 135804653068487) (lf 25233924184))) (node (node (node (lf 368657) (lf 3227927) (lf 368657) (lf 368657)) (node (lf 10920724715757726105608) (lf 1916945) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691323553) (lf 1153045214564843680)) (node (node (lf 46732801155093) (lf 3293509) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 136351656640566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135164195684672269221896) (lf 128108474212521)) (node (node (lf 101715094462601) (lf 3408241) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 16913268832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 62128917192781) (lf 1080995317913600174)) (node (node (lf 53330676293661) (lf 2064517) (lf 53330676293661) (lf 53330676293661)) (lf 1548349) (lf 66526426882121) (lf 17181941996))) (node (node (node (lf 1679533) (lf 3309861) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 14630977560) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602263833815416992) (lf 130307766132933)) (node (node (lf 7822230218758660702340) (lf 3244369) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607917) (lf 117660629778496) (lf 132504104607917) (lf 132504104607917)) (lf 1044945627757707400) (lf 1071986469458690218)) (node (node (lf 120407060603027) (lf 3416479) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542169) (lf 14430150867) (lf 141303419363561)) (node (node (lf 2617548835) (lf 13422362631) (lf 2617548835) (lf 2617548835)) (lf 139101174472885) (lf 122060489244874) (lf 141303956250849)))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 2064391) (lf 1368103) (lf 1368103)) (lf 106115691405487) (lf 123710025195679)) (node (node (lf 139273) (lf 3424565) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 131952670539816) (lf 11611234469) (lf 11611234469)) (lf 954875284611965060) (lf 131407277777063)) (node (node (lf 118209782161559) (lf 3318163) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447603) (lf 14631469140) (lf 103916265447603) (lf 103916265447603)) (lf 15906480331) (lf 132507057823917)) (node (node (lf 12684861589) (lf 12080685108) (lf 12684861589) (lf 12684861589)) (lf 106115288703129) (lf 14295793812) (lf 1859795))) (node (node (node (lf 1368199) (lf 3260687) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 14227767313) (lf 127005875314855) (lf 127005875314855)) (lf 35738221944865) (lf 12986944728738600517712)) (node (node (lf 12013723795) (lf 3350935) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 16912908340) (lf 7449468967) (lf 7449468967)) (lf 118211393167559) (lf 128108608659625)) (node (node (lf 18143619751945) (lf 3408231) (lf 18143619751945) (lf 18143619751945)) (node (lf 1396149973103861782) (lf 15034171488) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 13893198023) (lf 7449927759)) (node (node (lf 12819095707) (lf 15033475168) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 999917328870719638) (lf 206716306915384))) (node (node (node (lf 368669) (lf 3424537) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 16643981329) (lf 92919941079177) (lf 92919941079177)) (lf 141300197728441) (lf 15772475619)) (node (node (lf 86321931657363) (lf 3227975) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446959) (lf 14228602964) (lf 62126769446959) (lf 62126769446959)) (lf 12101460473106039078920) (lf 136904835670185)) (node (node (lf 101715631349897) (lf 3506545) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515577) (lf 136354743648356) (lf 1515577) (lf 1515577)) (lf 114912858317001) (lf 62129856946257)) (node (node (lf 106113677910173) (lf 10200743943) (lf 106113677910173) (lf 106113677910173)) (lf 1423171020843745308) (lf 66526963769429) (lf 16980476092))) (node (node (node (lf 647185) (lf 3227943) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 15704719384) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734143692867) (lf 1062977070778040516)) (node (node (lf 30238247673875) (lf 3391829) (lf 30238247673875) (lf 30238247673875)) (node (lf 8855301943827497320592) (lf 126456722931776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410416455883) (lf 1941613)) (node (node (lf 120409073901723) (lf 3473791) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119897) (lf 14430134419) (lf 141303419347177)) (node (node (lf 55528088969251) (lf 14362001415) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 999919527894007962) (lf 1157563659344281824)))) (node (node (node (node (lf 565253) (lf 3211529) (lf 565253) (lf 565253)) (node (lf 30239724216359) (lf 11274616849) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 122610245099679)) (node (node (lf 1187977) (lf 3359031) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 12483723316) (lf 12685025453) (lf 12685025453)) (lf 1630279) (lf 131407143526599)) (node (node (lf 118209782210711) (lf 3440993) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916265447573) (lf 15705210964) (lf 103916265447573) (lf 103916265447573)) (lf 1062963875027697860) (lf 139104127590573)) (node (node (lf 4228128799) (lf 1523845) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 52232641372183) (lf 16712130791))) (node (node (node (lf 79790579942186610048679940) (lf 3424531) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035927981531652230) (lf 1785873) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 11806208975238779502624) (lf 141302345490641)) (node (node (lf 7748434236364146507923) (lf 3473729) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 116560447045686) (lf 12819243183) (lf 12819243183)) (lf 963883583378350214) (lf 136904835915977)) (node (node (lf 84628054252200188107210772) (lf 3539303) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101717107957911) (lf 16107913328) (lf 101717107957911) (lf 101717107957911)) (lf 16040714439) (lf 132507192090831)) (node (node (lf 14966841503) (lf 15436128358) (lf 14966841503) (lf 14966841503)) (lf 105015911276699) (lf 9076798001593970114710) (lf 141303956185273))) (node (node (node (lf 1286289) (lf 3162395) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 92369177608216) (lf 128105521160359) (lf 128105521160359)) (lf 106115288670369) (lf 195720318328900)) (node (node (lf 117108525670547) (lf 3424585) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446953) (lf 15302344804) (lf 62126769446953) (lf 62126769446953)) (lf 128107132035271) (lf 9150634525732254580904)) (node (node (lf 828746454143238280) (lf 3408249) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 66524279136309) (lf 136354877866086) (lf 66524279136309) (lf 66524279136309)) (lf 123709085556937) (lf 1657386792662171728)) (node (node (lf 106113677893785) (lf 12080021511) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472891) (lf 66526426865689) (lf 7449862207))) (node (node (node (lf 9961593105864873607174) (lf 3408169) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 98967321215016) (lf 129205167038635) (lf 129205167038635)) (lf 55531042021443) (lf 1062977070777794724)) (node (node (lf 47832447000599) (lf 3539285) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550856883) (lf 16913006656) (lf 12550856883) (lf 12550856883)) (lf 119860593524939) (lf 1639370194458083372)) (node (node (lf 1286173) (lf 1105925) (lf 1286173) (lf 1286173)) (lf 66524279021593) (lf 48933972254741) (lf 132507057660081)) (node (node (lf 55528894308389) (lf 15033171975) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 1567303803253391388) (lf 1157561459784024256)))) (node (node (node (node (lf 1613957) (lf 3195149) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 12214255633) (lf 56628003266595) (lf 56628003266595)) (lf 864796144299262110) (lf 1008928926440472734)) (node (node (lf 1204243) (lf 3506487) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 117659824472116) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 9076870068535266394278)) (node (node (lf 7896026205551489900678) (lf 3539297) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846777897163571348) (lf 14631485526) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449747535) (lf 9298226494919463764140)) (node (node (lf 4228112407) (lf 13422862408) (lf 4228112407) (lf 4228112407)) (lf 136901614182553) (lf 12617996333166656798742) (lf 16577781943))) (node (node (node (lf 6198790635083801870468) (lf 3227925) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 15301640209) (lf 26940786663433) (lf 26940786663433)) (lf 106115691421873) (lf 140752589668560)) (node (node (lf 46731190509587) (lf 3490115) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452267) (lf 125356540198966) (lf 16040452267) (lf 16040452267)) (lf 1035945575865442438) (lf 132506789388489)) (node (node (lf 88520954929301) (lf 3285391) (lf 88520954929301) (lf 88520954929301)) (node (lf 100617327796375) (lf 126458870415456) (lf 100617327796375) (lf 100617327796375)) (lf 53331750412361) (lf 131407411994831)) (node (node (lf 53328528793625) (lf 16107217008) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844221082) (lf 48934106603545) (lf 136905708339384))) (node (node (node (lf 1417349) (lf 3277089) (lf 1417349) (lf 1417349)) (node (lf 128105521160357) (lf 105563317338136) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545776) (lf 1603340847750348836)) (node (node (lf 117110136316053) (lf 3162443) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849705) (lf 16644522104) (lf 132503030849705) (lf 132503030849705)) (lf 128106595131529) (lf 130307900137643)) (node (node (lf 155033153011739) (lf 3506553) (lf 155033153011739) (lf 155033153011739)) (node (lf 31339772715033) (lf 2064618) (lf 31339772715033) (lf 31339772715033)) (lf 8265082710607389065360) (lf 1657386792661942320)) (node (node (lf 7084274890716363292816) (lf 1523719) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021037) (lf 66526426767385) (lf 141304224751809))) (node (node (node (lf 1302663) (lf 3522857) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 109962437656616) (lf 1417261) (lf 1417261)) (lf 55531042086981) (lf 196819964190758)) (node (node (lf 47832447049751) (lf 3473751) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 123158724870216) (lf 1482805) (lf 1482805)) (lf 5436448837) (lf 132507057873069)) (node (node (lf 4093878293) (lf 1187845) (lf 4093878293) (lf 4093878293)) (lf 136901614297269) (lf 1531272257522401300) (lf 9445818464107210014896)) (node (node (lf 99517413531813) (lf 15435874311) (lf 99517413531813) (lf 99517413531813)) (lf 35738356211743) (lf 53332690001951) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x26244d8832b048e339e6738cf699f71e643de87b919d21b3c4c88cfb07412fc63cc897f12ee003c5f8899513520fec200856d132216cc2d882f70a6a185c1a6808b001a0aec60dc17107892fc63cc8cfd136a25dc00a8013001e26544e289a90fb61f742b689bd135a16c439285d10bf21f644d08bab12d21e544098bf11116306a684c70d00d1341e1f387ca90ff204443f4ce1870a338243cc95b10f132be65788789a0b27044d6899d12fa33a2681c79906aa0d6c4c68999189a334a680cc5117e533263cc8c3d1992267267fc6010fb133f661e899d096616cc2b689a899f71e646548989002a004410d832d19f3225c4098875048d30f62ed85d5135a30f44d04cf7802e005432d4cf5891619ba678c70d0f0d33163888cc4982f33c42508c17126933ce392867c99e3083c11786cf136a2674250868099df32544d04ced8e4a19fa64cc40d193133ae117869e99d31e6c00b801500221ef43dc8389070a1b243618989133226f44d882d70496196c673ccc710ed3396259869c99c730e44894ce18f421ef266fc2c101153376478863519b7202c48b4cd98d621ee266bccd11165228e45183cc992f1e6400a80110f7a0e6c64b4cd5802a00443678c9699a70e443de4c1d802a004c60e485390a6203c4af87aa99a3259c4464cab802e004465584cf199f15244de4ccd8c1616c260ecc1d0f79332e3cc8cc9995a1ee2663c967124533163898068998704f4660c95f197f24744294cbd8f322fb265dc6c90f7132e62438584996f225c4b588b0995b083c5fd8cac996b202c4ac485792c6215a659c3c7086932c64ac8caf92b622d2655c6b10d9632ac4da4cad936a1b3c655c21b131132a63678c40994f06dc2104ca5802a004410d824b136a0b5c35889bc9947328c2068994994727144ca8ca185ee0f5c1df4c9f8d9626f264ec2e908c9326e1ee83be99330bdc1a34c97848e262264ac017002615fa649c79b19230dfc3de4c8f92ba32365d8867e991715fc4d04c898f360bc41bf8346990f203443d4c858c2a13d42f74c83935232062b6860b0bd131fe38b806898fb1ae463dc39b0f7531e63cc8c778fd61ee263acc39111531ce1c887ba98e300540098309065a2e544454c6f8bf216c2636c2f106f20d1a601cc03048d25d64ba889698d70ba42334c698ad217a2633cc6306092256408889498cb317c4c64c63911a20244ab87aa98c30fa40344c5f8f5a31764ab8c5b92ce22341844c5985e20dec1a44c57901e23d262ac7df0f79314e3ee87bc98a315fc627c927129a23ca626c7df1389312e1848c4991ea311e48e8892988b2354621c96711dd31061ca87be987f2f044484c3d8ace16c430589a89877255461cc96b12d130de17a800c986b19f4619cbf712a930c63af8c2f92b230b64ad8948985723644a6895c92fb1f744e24975902625543d5400192fa00044ba8077045220b4437c95310dd30a63ef8c27870a1eea612c97f12ee106420b808a984700540098308984312cc6034c03980621ea60fc48b09d530761c88c1b8612263260cc6ab0f71305e2658c15901e236a609c7010f91304625385990a4a19f2607c8fd12b625b2606c3910fd21eea605c4b30d45233e4a988ce9813125c33e4c078ace16ca602c8d9180720344ae87ac97ab2f544464bfd802e00445fe4c0187ce119a5ffc2f10f360dfc1a44bfd8996146c2674bfb8f3a12cc35b86a30f1e16ca5fcc88b17ef25ac4964bf58f1616225f9c47d0cb52fc63c78bef801a03642c44bed8ace16c25f5c6730ce214542474be38a6e2f8a5f4c0b917cf07ac1914be58f2e1e525f1c2c501152f86287829300d127e64fc8b4097bf143c2f64bdd925a25ac43a4bdb8a1e1f1a5ecc793076617a25ebc92317ab259c4ab4bd381fe03f45d14bd1865a19fc5e7c89d176325344994ba38442088c5c4cb89000d2e860f5867493f32ec45d08279147a27e44d78ba3165e13d45d4800d011605c417d8bca979b02e41844bcb877e06dc2f44bc982e217a25e3c411077d2ec64fc89af17622ea45974bc588ee195a5e1c95d0cae2f064068926977f03dc1974bbd84360cb25dacbb511f12ec64fc89af17622cbc0b8800c97771b9429c85e6977316b45b44bb7901222341834bb5902623b25d9c6750cde1b141034b99800e07e45cc4baf8bda2ea62b8800c97432e845d4878f175e2ec62f68b2e975f2e845d4879117460f0a5d6c3e117212ea65d08a3d13f226bc5a38b2f17522e8c1e18bab85f600325d1cb4707c22e8a5d4c6eb17220f841e187930bd92e9e37386ed053e143c0344ba197422e964d789f900192e8e51e89af168e2cbc1ef84f300d12e860b88b2e973f259442d482b9056207e02a87ff8ffe207a5cec7fb01821fe63fc80069737001c5ccc0550ff2258c40e4b97865a25545cac96b112d2e4e496867c97231c243838068971f0bcc1e883be971b1e443c68b7e971712cc2d64b8980ee1ff44b2882a970f20ac03b4b85870e05625c1c56f00192e0608785b296ff08bc3514b7d81be162a5bdc36915652de65598b7786e629e25bacb751642176457d4b758b86171c57f4b73956a171c55c4b71869e0c745b7cb6d15660da454a4b6d86ae0d7454c4b6b9646170c59e4b6996d22dac58685c316212dae2e785bd16412da658d8b2b0b722d125b3c01b014e061c0b9807900d1) (ReplayFast.packedGroup 6 0x25de4bb800f0019320e4b68c71996a1e9a46cc94d11b1319646c880d12ba1e9a62ecc5d0f51313624b86a692fb0ca43d74927841e0cb234cc6990f290ca66218956825b2704096834f06521ef43cd8991132a2714645898d06a22664404c3d70f950ca6096834f138200044c2897f001e31344cc83290f1a1e6c4c88351131a26544e289b907ba0c7c06d8c64865327044be89ad189a266409680ed002e00540088329131a0d944c489270d8a1b3c36589b1133a26f432d85491246202446a84cf099217042e68497134a301c4d04927938204b446dc34f0f7d0ca64e0897d135a31344cc812d069e00044c280ed12fe25dc0078d23124e267463889a5065217044c88c8917fe236c68b4c7181da27040968c4d13320d3c6918927133a25f44d68001130a005c009801119ba26846568ccf0afd249e00a801119521b2468c8989137a248c1ac82d71012264443b8bff041e0912096c9c10002261400a8013025a320c3cd87990f2e26444d289b5132a2714645898d0612222c4488813101a24b44938c710f86339c68c89bd133a32963928cfa98e30e741cf899918e22622645c3dd0f95320e00a80130f7225a44c68309111a20243de887707160e741cf8991133232944c44969872e1ef2477c3970f7504b64e08001130a005c00a8013189a26644be89ad025a1e6c3cc87970f6226444d289b5080217f44e287db137a1c943ec89691026222c4768309131a34146658c8a825b27046268999002e00540098d1f025a2634184888d19aa2242096c9c1189a266468f88ef0f6e25f44d68001130a03b44bf8977002e004c007812d1a1e26944ce85c10afe268406f81570086320c12c8d0c825b270462689991a3e23bc000898501da005c0098cdd025a26844ce8cad0afd23be00b801511de23cc66ac809101a21dc4938ce70cb626f44d886c51a162622656ccd5138904b6096820f195a343266ec0ed0ace337268fc9c11a3e1efa691c7bf13813486327869c9a3f270462689990002261400a801300220e5c1cf898d13120c24446880910ee27143ed8d031379347610783489a37204c47c859886530ca41ac89890d8a1ae465489b1136a26742508cf719fa1a0268cc6c30cb9345e021815902ae062c0d481e2999f23bc4798809101a23544938ccf099d31c610d840118e1329600a801119491d76377875c9a2b259c43b4ccf99ce333a689cc0f0b3123f64ad88fc9a2325ac47c4c838d8a32a44d8899d19ee331c6414d0f99521adc0968989136a083c10d8d0d97fe2642652cca5048d332e0008985072e1efc68289a10b72332a685c0150022340a682c0df17e9340e16b824a99fb2fdc4904cd58f320e5c3de87dd194626b42e689a0825b1b0c0968cd499cf1af432e4ca381be2fc62b38588825b339c4d8400192fe003c00089c117e203dc4c8812d06de0dd44c68999194626544e289a913720f740b48c6597221f3a32eccf7136104b600089c1025a00540098995138a26e46328017002a0f743d589571012248c3e786ef0e0219744d848ad80ee102c417893f115922964b288a4973f2e7c4834cfb894219f2677c64d0f292fc600089c101da2694677834f06c60dd44c889990f422fc2677c9a50002270409680ed002e005400989a90f5615b44ab8809111a23bc184857f131a33744d04ce987ae1f3a66ec977001e26544d482f3001a03640b880b6999b00540098c5e921b258c4864c2585ba11725f7c2f307a20c72488c32b087120ce488880780ee201c4194001825a03b45f780f701ea26443cd8ccd131a00041a7836719b900064c88c25000133366498c25802a004c0088c4d133230944c6836706122234404884d027a07246654c2592ee003c6448995135226e461284f5001a05c45d74c918872305e3a9863297fb152431948db8f36005c0088ca90d72267460b89b4901f24b44b588d2800326443cd800117fa07244d681bb0f3632444c68017002a00443de87b919d20e244ce8989199a092c43e880f11b6133c29e8648999b0054009842f05ae0c344de88910d7a20344d8892719ed00064c8879b00022ff64cc838517e100060088013027a214440688d910f626443cd8017002a1ef46748389133a26245fe84cb048e092c16584a1000133263c886e697df04b407689a517de33346644cdd97e22662666cbef1a0626444bb800f189a26641b3898d19122e0c4ca89a913723094006861509ea05c42f74bef8f322fbc4d689a9183b15b46664bf1993226525f7cbef0f32004c0088cdd027a07244cc8c1d1122224c406880f17e223d46774cdd802e004c4268851101220344778bf119152fbe626899917de332e4be89ac97df25dc00b80150026004400781c9027a2134404888d11de0c242bf898d1342159c5f74cc9869e32ae3cc87bc993f33742c14c9791de259c48a4c8391aa21dc00b8015002232ac12384cf1312152464f4bf18f321ee42b385b3092e005c008887b11b2132c4ce8ce919aa332c4c8412d825a2fc407b85cb0b8a1724682899097e3048c4bf800f134a2fc44e085d70bba26844d68567190626544e289a9137205c40b4858901c62e4461ec3dd0f9d2fc64d2812d01da1e645f88999189a338460e8991111a33244048877192d2fc607689a50f3233f44da8c3d133a04b40918015002210945f887b919d233ec36786c31322)) (q (ReplayFast.packedGroup 6 0x3af62b687949d77125c7574eb9834a06140f04eb79a920d0a75ac1d502de06e2409c5c710261a02759c4a10b8e30d2758cb110fca2c72757c53d09c537f61eb8b1c925b37f449647c18d9e1f02756c9a300193aae3f6855d0f093aa6244866e9a131f8c58e4ba7878a0ef40c48ba68e371bbc3b0470f8e1e342238cc71900ce1c6a05ac0b51bc1220616c807710522202465c96311953a9e3ef8b1c9d4b08bc1a24ea380ca018c38e4bed8ad21f2c634841d8bce0a7c0c48bdb00d1106e0d981b717d90d2e20e808508350d0e1a5878d068533ae3cf8cea9d4303dc2e4859c9cdb39b43414e9f97aa0c1274ec5fb0c663a6e28d85989d33113c22183449d2f019403383f09d2b06dc20f4e938b7215ea748c7a918661a02747c321063a063c0724e8d882a042c1a34beb97d63a2e00f86729d131b2c6c14cdf805e337a743c79919753a1635e86769cff07dc73f8dde9d0706cc2db4e8189f217aa414c963105139fe61f83049cfb19f467e86569cf7006c0c78cc49cf3006c00f858c9cef07cc73ac3c9060939ce03b8101105e24fc4244e718af6313c32d4e6f82b2056c05281209cdb2f3c1964e6b88fa1314622cc450af539a63648e3c9ccf0b5c3b04e07813a025c24b84a11c0d2ea64c189cd175123c64ad88f09ccb0bdc3ca492592b62492731c3dd1449213e4ad884e9cc310d465b832e8dc71b8c2f74e5f85ae10e246bc95b11ad39761fd8e04914322f44504e5b8e6a292272cca15021e288272bc6e3078939563928e53948a39463278a489c9f02cc0b947538ea610e2726c64b1c970bc43ca4e498dde1c8c3734e4788fa160a61bc983139a30dc3ca4e45815a0efa704c79d1c11390e2508e418b3219f471fcbb111fd38f604e8097139a01f425f84e89c77389445b4cd98f2e336271cc09d01361c8c3c18e378df629226b6c09b013235b271aca191c671b3c2744dc78b82371a6fac153142936d66fa8db5144138c6355869e9c5f177c3d74e2d8d86307a715cc3b0f51307e04e8097183d38a624b85989c4f1d7c712c94d1295388e2e08e218942387e2a484c49c3b056c50a4e1b8ba638663d383290af5385e385809d01361f6c35e8786988f159c2d648f591ea311c1834e1581ee0d6c6ca84011b5a0cba600c09b01320e446004e138d5e19ba708c32f17a60cb2416c82d00ed383e250859c986b30d43d34e0d8d5219ba69ec3771a7a2862705c6351237247448d4e098ace2e2a703c4e314593816076832e9c0703b42cf4e0183d619626bbc34f073a35dc1974dff80f227340a180a5023137f64b589449bf71d243724df985e60efa6fbc3fb078e11726fac099012e0d3c1ab8363143a28546f9c0df02b537c643f824a9bdf1efc1c287f49bdb026404b8deb821e0e2c0ac4de98bb2375c2a485d90c5d379e05c8d649bcb03641914de3821e301a6d2c5dd1b49378632887949bbf07dc32c4ddd813a026c3ed86b10f09376e1df8a249bb31bbc32b4dd799b61e9a6eac09d012e374e25986b709d137462e787a69b9f031c1844dcd8d9e28646e5c21b0cfd37262e68dc78a9218ba44dc95b113537164b68dc392b624c26e0c1f7060a30fc5f94dbf861236f62bb865a9b77043c1c181589b73175c0638d309b6b026404b834f06de36d26dbc64f0dc936d650a8db3821e05626d8c0591306081a6d7c2f3144936b6480891d113d36ae04c8097069e0dd46d4c1591429369e2068a249a6334c43d54da586ea07243d5863119b7336c4ac4da383ee0c326d0c1f70cb5367e35586bd148a293410d8d9d85ae09226cdc49709c536662cd8d979a2225526cac0f70b35364e02b8983015603a26c6cd8d060d364616b87589b1f11f42bd4d8d9a22222a6c5c57102e536261c483489b0f332c5f94d85878e1f3a6c1c3950f7536062fe862e9aff06fc3194d7d9996196269ec09b012e0d3c1b18d3c9af72f5c32c4c6398c60c3245dc973086a204640888ba9af310041964d7781ee28526bac37f05e20c726b9c5490ead35c62a487609adf0e241384d6d87f6118c6b5c3d7144935a61bc84669acf1f843e34d6588da16326b1c21b0d01358623f86569abf015c4c1831d064a0bd40724d5d912e25ac4254d5b939225fc04680bd018a2e6a6acc401065d30b6616884e9aaf0d3c1984d558386030c09b47fd92ca1ff26a9c401145120ae41580769aa317f42cd4d4f81ee0cc25c9c96b172535360e083ff0871352e063857e902724b440989550f4d3526107867e9a8f17f42cc4d458d761a7240ec81d00a9350e0fb8bf29a83026c04c834f06ae34fe22e840d144134f6137822f144134ee063857c9a7311f432b4d379996195a69ac36f0f551fee62886568ff31fec3fc4d3389421662698c95f18ae15f2405c80b12b21eaa697c0c7060d34b623e8657189e15ea642c56d1909237e4b188de87eb143424a43f387ea018c1f947138fc61c4a678c55b19e134ae05781189a530e04693c22f04dd31861f58c609a4b144c288866e9a3f347c691c7150f8d347e63f87c69a331cf43c24d158f8e1c5438b8d149a2f192c33947138f8e1c4c3888d1580d2343e1f587ca9a1b0dac01a813c9a170e640ee81589a0b0f9c18f4ce789621a72446cd15111921ee06f8588901b21ec4068cdd92ba1ea2635c1dd18d53356174845e999f0da43d54ccb97ae1e9a656c5bd1929) (ReplayFast.packedGroup 6 0x254c432484792a6211a41fc953107d20664a9881890c32594483485592ca2382421c96510c520f64b2883c9073258c435483792c6210a417c95b105d028e4b380a283d322f40f44827917a209a41ac8bd10a911ae48e846a90632474480446b917e11aa0f4c86103d1028e41a80a2905f20dc05148279072028a03bc83100ed208e417807680ab209c02a482190420152402c82300a9001e40280069007200c00348019002001a5e9c3591b3d2e8e0128bd2816b009c5d140b3816602d277cc36f1b713bde3268f1c9aab0d9c6aa4edf873e3baa63dc6c518f53b661cf8ee097571e7c5d54ea58f3e3a92746c3831d19326e1798c9a9c9b1e7c7264ccd86ae3332667c5c3199d040e012810285b7024c16d41cb8122072a0e6c0910399033600980cc85b3024c16c41fb802a07ea0fec01503f904060128100844f009c1134225804e0892114c027045112a601484a8895b00a425644ab805212aa241c0170905120600b84808a9702542a54039802200e201bc011006d153604a854c8077004401d40cb8026032a76bc6c31d85106e3cc841a9d831f7c7744eb987222fba5d7c09b175d3ac61c68ec098031f7c6004d2b805a34aa610c79d1841159604e8564897f00c425f44b7806212da25dc031097512f601884bc897300c425c4493803e124a021c02b0085157e04e855e8ac702742b14561813a1582071c01b01c5039e00d80e681cb006c07240e9803603a2176c09b05d90bae04d82ea83bf02640ef41e58132079201fc02b007d0106015804083c302640f04be380622f8a08cc02d0231046e016811a823f00b408f411d805a0472119c02f046504860168120891f007c24740eb803603aa177c09b05dd078e04c81e2846f00bc11b4235805e08d224ac01f0929124600f8490841b00741064209803a0822105c01d0415081e00e82069d4f026475c4e6f8a1a13e21fac01f07e9380636287be9a8f07fc13e4d098b9636525d7c28d05dd2eae17b8ea4970707241b3843493db019c1fc494d8fc6202212ccbab13da28c42078411011625345d58ef904b21e2c20689ed1462103c208808b1dae1e8a4b5c4b50d4d25364f689a3162e2c3c327873f09ea1bb41dc8bae92971bec3e449318a7214ac3c248f98efe14b43c344db9c022fba12ccef71a123ac47538b1b16322eac22284db0892103455b89ed1462103c208808b07f624c457c85d90a921e9c4aa896b11f22e0c4a582591db1252e3d3895d129a252c3ab8b0f0dde2c5c225c4f50c9e1cfc3724259975627b4518840f0822022c26d8ea716362be42ec8b83089611143918259162e193c3534b83892e12d46a38b0c84b32eac58d8af90bb2103455b89ed1462103c208808b04b22e0c58685fd1cde36545314b8393da268c5c18ed7962e2c3c4acc615126713d42f349318c462c6c4f68a31134612c435d8ed9126225b44ad89590f521e9c1b18b691dae298a498c7d90bfa2c5c586864f0e7e339226dcbab0886136c5898b171e362c7226dcd0909b5248e01e84e889b72c547538b1b1756103455b89ed1462103c208808b0a320fec2128239145e27ac58c84db15f23ac439285d90a921e9c4ae8959129a256c4a5893312da1d7c3ab8ced0fb20a1411186031101136e58a8bab16321c942228ea7163611242068ab713da28c4207841101160fec58e87e51622136c498895b12da248a498c93112b233b43d4820f06c63b7c13749238fb217e42fe8b0f161a12bc44bc56d0b59136e3f28b11162a2eac3928ea716361114224840d156e0fec2128a2f13423cac54e83570f5225644aa892312b625ac26d896d112e1f6419785f90bfa03b42da8b0c9e572c547538b1b175611142218449081a2adc2128a2f13420bcc5f7831f04c2248c3d4836314c603447564f2986aa2efa793c03d02b53c961078f23892e1a8a672c79d19c931f63cb8c7c9bfb1b7c2f64bab9bfa2eaa447c95b111d3c863ce87949757268c4f68bab077e00340b88b0e9e3f122433b4f1d8e061b94286866e9e371c043e74f1983620efa78bc6fd0dfe01a278ac6ef0eb13c4e13b83bc905320a403b4f11852609f2787c5f91e1b14f43194f0b8cf60cb2242c4cd099e11a42424f0985620abc1964f078bfa3652412c055121e2092782ccb50f513c0e3c983be9e031dfc28987849dff252c4a689189dfb06ac2324efb81ee0d541988dad0b3d3be67538ef790122c7277ac1db08c51ff63fe8006918f243c46347ff85b201543ff8882999333241de48c592a62312779c2a7054a0cb2778c27907793bbe1e380b9060d230e4b288c29ddb11b432b4eeb8d9e1f0a774c3d70f993b9e01e81509dcb06ec22e4ee38e46125c34e4ee1807a056276fc03d14c53b761b18330981f303c6ca4edb9b321e9a76cc7231a422c5a76bc79d0d7612cc01e826f09d208b45c185b30b5a0434295808a9dab088433f4ed38dde1f3a768c28f04193b3e3c585ae8f831e643e04ecd85e60ef2765c46d0cb53afe28984e292471c94260823912ae257475f8967129a1bc43798923129624cc6768cf3041e088c24b826703d6196c23684690902138c462853d12a61d7c44282d89d9315b42d84ec78d9e1efa762c3c703d60c12761c7990f7d3b061018bee9c8b0bec7224ead93da3ab275fc95712ba259c4a68923129624cc32c87590cfe07ac164820f04cd))) (q (q (ReplayFast.packedGroup 6 0x19fa82bc64b19e941562b3858aa0a7043c3d08346a0a3177469a4ccd999a2642827c0a10b35413635e8c26a097216c5c381cb0a7f14fc31950498f42043c1a3834305f200ba7c5c3851f1500060098011000204e2823c48b0ced3ede3d08fb6a08b043c0ab50438c9e1a7a820c48b0b0940fe0e58e9ca07b0304185503b818215f281cc6050b3540de2918598a04720a48118b869fa71f1c3e585691fa6107281ac7970d4d40ce23f882aa0632aac3928aa6a05f0f1c3e5502d83922962815c5cf10522e1c7e48d310af611fc23b881d017e1ff2814c47d0995409e3598ce4a04b173c4148b871f9234c406280bd2047207423987fca04312cc2db501f8c9a2d0280ecfc91f85406e4498cbf18ae224446c80c70ba200d423e8d8f1a1a18b426750198c9a19c2637c0ed18dd405e06480c1103a20843fc90159032085401c8246a02723d42be50118f3e043c806500f8f4215b480585b70c2a3f92806c4b30b65402e25a8fe4a013023c049824aa00f0aa41578242a007173c3d589571886400a802c829170e20747e4847f0b05400e414882d170e20747e48473100240060608d3088e711cc2bd4f77865e3c247bb81029f6b1e847da4fff88da19d27fec5cf0f553fee5108a151bda28d27fcc47d0cbd3fde3928aee9feb26cc7f9c70113753fc64d389871fdf0e746554fed818e2e0c7f5ccd7060d3fa60e084349fcf03241834fe5801600ba7f1c9410e9a1cca7f0c64d0e0a19d27efc035099d3f7637885470ead3f6e3808a489fb307dc32f4fd387d631845ed85150bda3f4c2c64fd796c61c945ac441d8f961f1c20e85e89fab14c47374bed8f961f1c14f85691cf22fb47e8818f00d22f6c2f68fd3814e3d227e8c5690b113f3e28a84909f9b1cd434e4fcb8d561af459f872516853f262f985f1103d3f1e24b8cf29f8b30fc1844fb18be23ec27e1c5d11a7524f637a805512793f0623484ac97031e845c04fbf8f321ee27deca4313fe20aa7ddc1f71f73331c668865b1bce0c227dbc5671f6b043c2d84fb3843208545c44fb18a8618ba7d7c1eb0ced3eb6339866f053a081a7d5c2d708653ea608783468453092c12481e704513e9e46588c09f4b0b5c4ea4fa396b615245824fa186da1eaa7cfcd1b12a93e7623681eb1a2d3e6e38087c69f333e6458885bb15fd3e662dc85c115f13e5e35e86709f2b0e743e14c278f36309a7c9c537096d3e466ca8ac49f1f192c35587970d393e36325866e9f171e6c3de4f898f220d1a7c1c7971f053e1e3cd838b0f793e162a484cc9f071adc3dc4f81812a02443194f7f9472002c45e40078906001c4644f7d873a1ef27bdc47709553de63e387cb07d62e427bbc84710593dd637787c69ee7072c402885e9ee3001c4684f6f8be211fc2bd4f6d9eda0dcc1b48a769edb29f41b68a989ed73dac1b0836d15293dae53b835714f13da65978f678bfa2c7a7b2c2750dd13d8e295853509d13d862a3854110553d7e07083e5063d3d7607b859e9eb73d6c53c837714b53d6e1b1836114ad3d661bb803504953d5e3878069091a19d27aacf170dc93d4e04485311ea31bb44ec827a9e9f00c401685b2823f06d408f4f4d8a5615927a5c535097d3d260d881729e8f021430e4e8b803a3a2a7a2c6190a72187404281b50e921a342d94f438a721d247a0c0850c3d186e00e801b0641186630d80870c313cfe041807f0c3d3cf63b3876f0dc93cee0da811a9e73166c6d683309e6f3cdc79c85d90bbe29a279ccaff0bba298279bcb4514e6176c5844f35890e138a650cd1f19413cce0da81209e6308241924043812e010a797cf2f14f20d6c52b4f2f86e20d6452d4f2d967a17745354f2b94ce03dc55d4d1f9a3e2c842e58a689e3b0bd42b587949da304541a34d9f85da0a64146c28d0dcd347e2e185dd14c932de5d285c312cd27d617a89f499432d1459585c514e52ebe17e802d005e0d0a508c06502e5283600e801b06492826018802f0d4d281637289d90e4128064e8867493fb29641c58a9493eb03644f8c321063e0a6c10449e98ad213cc4f2c4910b09278635b87be93bb1b0c3df49d98dca0a4c37649d583920dc421d49d1851e081a4e6ccb70865271e0fa865893571f9468f400d937e00324b3c9a712cd25964cd896492c7264c4b1495b938e256a4a9c9c312a524fe4dd893e923b267c48e490f931e243a483c987120d24064db890091d326cc47448e19316238245fc997117d22f64d588bc93071034650408b9306022a457c983115d22264c0888880570064015402192f200824e5c01d1da125ee1598bae80870064021403f803200fa020c019008100e60478038806f023c01b403b811e00ea01cc023007100de01180368077008c01d408b92f6022a005c00b01150036504800c92cf27c4006496593ca00324b1c9dd0019256e508800c92a72834006493f940a003248ec9e90019243e4ec800c920f2744006490194020032474c9fd001923864ea800c917f278400648bd93ea0032457c9cd001922264e5800c81030204006407f80fe0032018c031001900be017800c805700ac006402180420032041c083001900b6016800c80ab22bc02a4007915e001a439c8af111121a6457886890d722bc439481b915e206a03bc90f00ed208e49f8822900b24fc4024803927e200a432c93f11d120064a9880090c7) (ReplayFast.packedGroup 6 0x7488ac26d04e20ad41774c6f861e45ec4d1800912b63fc43ee89af0ba2031c3ef899b03921f6c0068367222a267c2a48c6f1252224c18383c7235f37643e74c6f8f1a1e4c65f891b026e31bc31951158012426436186cf136623840fb91149fe31e347f887b8a343350c4cf4ff18012256c8bd879100c200747f89195a32a26ca7f8d1a11fe146b63e486fb137546863c6834f0f793fc67f8899f22f6268c23e800912b646848d68907018e46bc7ba8656a35f24ac44a902f060d46b63c691ab873e1ef28d0cff1133e45ec4d1800912b623840fb8d431256225481783049fe300244ad878d0d861b3c35b86c90f7a26cc4708901001a0d3c0fb8ff11256377c37787c9078e4684182899322fa224410d899b190e46a616b82429fe30d3c187917b1346164443f88950612031c4c38ff10716266c4c982d70436090a8d3c01b00324112799ce251ae10c3e004895b1e661e343ee830f0f79468e23e87fa9b1b46244c7430f80120c3c45e43b38b7e031c6c68d94861f468c2fc8f330fba1f2c004830f23420bf41d9917d1336264c3c98e791346243c1a789a7078e1f1c37780610bda183427c84010df61c0400689b32282262c1cf8907234b16fc70a514183ee0b5c8a088b50865468e0048f330fba1f2c18791a105fa2f6445e51a1861e017c02e82f7070a0fc28cfc15b02ae069c0f1519d8df61b9284cc01f00320184273909909d5466e2dc9199839234ec64b8630a32f258c178898ea32b194c7fa90aa9e670024799895aa32740ec0fc81f1232303248c7c47f231b11dc5cd518b8cea26ca5dac5b91b2a2ed47e14f33a30a3ccc3ef917d0f95462617989969e67269c4d787931cf2268c2dc9185132617f44cd8e15130e017400d8019001222f48c381530f263ccc09081ad0bd1461e3c981e3034a45e42f4518585ee265a8c1c5310bd946064c7917f85e622fa8bec00907ce0f5c17e517b8f2639e28bcc1ab03c545de382870300d145d606f831ea2e70194031871ea2e3167471f8680a2df086c07b84a1006a3a8447f8903190e20d44508249027610b4199516d8d9213aa8b5c4a5094e2e228b4c3ed07de01a28b3cbed0f9645963e383df07c2145403451638b7e352a8b0c1690bd923d62df80c711ea15fa8afc55d09d145762ae8648a2b716fc69d515985260f0a5dbcbb71131455e3c683bf078a0a441fc5155877e0a441e251538eae454661787a8a29f0694320514d9bf20f0c15e8f10a297080c338514985ae1d7a8a3c78f222e195a8a2cd912287331c4a35141924a196287bc5691fa241d44f4c9e90bd911363e387cb053e43dc03485130c7e1924226913f8356077a87bc18d031e43da89ec37f0f362ffc1a280a50832046a89dc2030e0a1c0c18e8321031e01a289cc9f915a944de51e800b17492e660f88b989f9b193c7e6513586fe0d12897c029103e44ba899c38f17dd44c60d68118a25f14840d18b86a25b0cbc1568330a25708bc1c4826ca25302ec183504d8fd24132893c6c7007a139a7a8c7911ea144960ee815aa2471cd434f51218036007c2c7511f8b66447629a84b8a237177c2e48b2aa23314dc25c511788da161288ac309187e196a706c48d1c19444e04a808f099e28aa888c55b0c91443e1738782a1b3182c86c510d8fc21f2a885c5d7018e34d45eacbd5060d44262de859aa20f182c83251058b8e1e9a881c5bd0b36365c3d55101818e04e287fc0c1100143f63f58f7ca1f720d448150f98fd63e2a697c3671a5d43de3ee858f0b121924321878b0a5614443dc84dd0ac143d60c690f3853e0fc2419c8330c1130663cb8c18a1e31b9429784b693571fac86e86c30f721e247458d0f135543be30986111fc943b605c857ea1d7008c01389fb21d307dc12350e7812a024c3af4c7f8e2a31fa872d00903ee28fa871cc1313763452609cc1321c31934380801d003e19d286fc01b003e163c4d150dd8132027432450db83ba36ea86cc56d0839435e01480250b3943563058642a1a7152c868c05511d5433e23f86f11fb1304e60983eb135541c63259070a19b0db41b28af4a1971e5c35887be9f83176c7e050c986e2072421c50c78de61d62862c2150cfd423e32787010d5a423c37350c38b0a43062868490a0af1ab482b50bf8942131285ec8191041428e85184c4a177151c28387569fff07ac7ff50b98c9a19d433886bf091d42de24c8598a16b071c0c08630a167159c2c250b18142040a857c569208141f683e81cca15b14342f650ab8ce219d4361848ea153159c2b48f68a14f02547b050a58b3e428e68888d2a1431e5c3cd8ac0a13f055c0ac818b03c542761a1909b841e33b24f0c79713c142662948562a12f2fc483a8c68a12b14bc27c507fa0fe179a849c6f90cdd42464e886eaa11f2744338508d8a8e18ba845c57105f21e526f1c7a11bc54226354864b0e1619c2843c5c1210b15246e3817d0c6531361078c4ca10700d42655081a0ea17b283fc1b10bd9072e0e5907d9046217a83dc6330a0218c283cc5050c5d41de11886a6a0eb061c05380e29f8300d42668fc1099d3e1601480231f0a279a839cab30fc62b12838c6ad19c941be7e48b86a0db125c266506b83da0c22834c7010ce9419e4ae8bb10d0541962b68fb4a0c717743d550618436417e5cb87a8a0bb142c2af505b943a002c48750599f66)) (q (ReplayFast.packedGroup 6 0x25944c7917d1419475600483c92301474e1678f090eb14746004895a80c3002403091b6a39f1f943e551c980120c3c4a98793003e006c2eb833e9b1b08ac209834280c30024187895300c20d5c6c651c3983a22f2030c06100120c3c4a987a90012255c668917b134622fc179890f01820c1c1e380090f96256a8e0cd51134d018603089af2382266c7f884012392470c19751c98f1a1e4c00d8019001203b407e80ef12ce261c2d8863b02a5470e4508961238d470603089af00121f944ad50b98b62259a3b9c81f03422e1a030c32704ca002418789530c461fbc3fb917d00c20d3c1ab8a0d131d01860048793003e006c19f8e6100120c3c4a9877312aa2e544ab8c4312c20c9c13286230fde1fdc8be90b90afe34c445e8061230b26cc78d89baa173030405e9027931e261c22dc38f14190186329826500c2017c193830f0fde1fdc8be87cf0e3a00243c9857908b6209c197815d07f617b445f876d8dbe0f0222dc01b003203b4077898702a6116c0ab426580120c3c4a9805d00360064132895b0fc21f8c4d7899b1cc23fc43d58955172a46144c98401065e03b4813876d238203bc4c388bd230e054a3b6c2650012256c3f1899b230a264c2008ff1061e254c3f089af1cc21eac4aa8b95065a083c3c68791003200741098221131626dc35a826b0eda1a7a813d027136645ec4d18009061e254c132895b0fc226bc73087e313363fc43d5895719a2310c4c0800f08ee15ec85c88bf11060bcc7e49197121d47064bc800f1002221485c50278012256c3c8801f003a409a85cd17b00120c3c4a9826512b61f844d78e610fc6266c7f887ab12c220444aa8b9512ae33443a68061003a24fc45f86fb21720bcc17b87cf1366243c4c983c708020cb4182843303f208ec77982daa32f07e473a518992c60bdc45f4ff180120c3c4a9836906ba465a730c009061e254c3c9801f0036173c19fc58b1d590cd613c86e684cb1e4400f801d1fe20cfc1a78e61133647244aa8b9512ba23644ab8cc7066a46144c98401065a46244c991c31cc2266c19f834f00120c3c4a983a322f6099436686b51346267c48085d308fa195c37787830a7a131433d91c0866b00248db80090f1a470c3c8833f1cc2266c8e48955172a0cd434f890112c220441a78019003a1004196893f0436262c13582c908660f1c4a5895aa39b03b4193830f003600640a99189074904ae0dd80ed0036006409591cb82a6261a19ac34f041e0cd46bc8992a3930cfc1a791c780120c3c8e2c7a912a5470e19f834f00120c3c4a987a91cc2266c0048723067e0d3c4ae8955176222fc17b8993238226ec39180090e6a19f448051c1892e2e5461c80090f1a1e4c200832f0fb203b42fc85970b6e259a8dfc4e51239409e38586749d1715e41844e61801224fc4ad88bf0df63ba2724c735204d1dce004830f0f56254a19fc009067e45ec756433f80120c3c4a98e612312243c3c8805f0032007419f895712ba331c5d8877306da0d5c4c5896305d2465436686b505ee099c360899f1202083c11589b308fa19fc13d86571c9224fa3b9c0092312243c730833f12ba2ec44ab8cc70f22017c00c801d1d161dcc36082e90d9a1ad44d98267133e2404107847d0cfe195c49f87230dde1b9c15d827b05ee08da3b9c0092312243c730833f12ae33443c8801f003a23843b983c7060a07dc7f8c9b30cea1be44dd4773801246244878e61061e254c19f89571d1623843b9895f197e334423381bb1fe2241c06385d71a1a0c2448e81f70d7e26ca7f8ce6100124624487833f12ae3a2c470877308be0fec4aa8b950036006445f82f713260cbc07681568ee733440048791003e00743b98675136607dc18283c70f92256a745c0092312243c730833f12aa2e544ae8c8712ae33443c88e8b1366465447081f7060a0c241e380c7130e46fc16482e10486083c00488e10f1a1e4c3c8805f00c222fc17b8993043626dc7f8869f0e6a14dc13e808b09f222f48dc85e6a37f00248ca88e10f1a1e4422f846707f6074445f82f7081e264c0458233065a086c4db873b0d3d465600c801d23290cfe004830f12a60cfc3d451ad8aba13aa19fc009061e254c00d8019003a0db41ab836f1316258c4c382e904ce0cfc0ab4e61801239841e391ad12b546f625989b6a37707dc6bdcd7b0f5146e60db81b1078139860049189121e266c004830f12a60da488589871cc246de8c28962a36b469c4b34e61880239828d9c1bb02a1398600d801902b6055c0dd80ed1cc146561748270a13344244d3430f861e36327f8c78d0f221a74351873d046531be46b84ce861f0c3c004895b1fe21f6c3ef87dd18de261c8d087b7213246544cf51a180ba006c00c815b02ae04340f15195861e45ec4d1800912b63fc43ee89af0fb600342a484c118de261c3ef899b0b221e343c8898112f23a2c3df89b3069e0e7c1c588e113260b5c20091950182350c490892b198e2e544088947065e10e43af81950e563dda8cac1f71f8a4682637c00912b63fc43ee87db18de247484c917b1346031c004895b1fe21f7c4cd83670fb6003436186cf0d6e26cc470890103ee0b5c1848891117e321c17b82430436264a637cc6f0012256c8bd89a30f22018400e847d232931be004895b22f61e44030801d18de465280dc1f720360c228d8c05f0032) (ReplayFast.packedGroup 6 0x47a600488bca39b002421291cd23cf3ab445e91df803e006c8edc5690b1947361ab87a912ae334462191cca3ab18d409e854900754736063910b06120a1c8e5c0c70bae26040078ef90afe060c28291c9879a471e40288a682eb264c1ab87a90732006c00c817502ad33563f18cd482eb25545ca8399132e0f5c4c9835700c2017c02e801900120074076832f06620fec10783bf077a099c0d682b3024205d413e808b12b315b44ac51b78b7a1eaa8c5c5671cf146161ce912580360064892518191420cc28bec8cf095545ee07f859aa17300ec09c509984360d84730cc8f0f512f4610d8e6117a1409e030801b003a3fc61f383229cc301841a783530c36263a67fc3d107790cfe297808a861f03b4087909884cb0dbc8854061801246dc8e680091fe2471c4aa8b9523b60cbc076878d0f26018485c412b8e5633fa030c12b0012018418789531fe2471c4aa8b9523b60cbc076832d1872099400680ff01ee116c730833f0b7a437a730c987001225944c08979003600640dd81cb02a2085c1cc898a88b71cac30287d8867f0024030896523a20c9c8be8ff1238e25545ca91db065e03dc4c3845b121e03fc095895f1236344461c89571886331c3c9898112f2003c19f8e790f9e1f2c4d186ef0fca26bc74e91850bfa195c32c87d90af207e47849004867f002403089651fe2471c4aa8b9523b60cbc07b898701da257c48d833f135e17f4318433f803600640ee81528257002418789531fe2471c4ab8c430256060c0bf917b13460cfc4d38a0d8b7a15f219fcff1238e47344aa8b9523b60cbc076878d0f2616c2095d1d1064e0024030896522fa3fc48e38955172a476c19780ed065a47344af8cbf12ae33443c68793025645ec4d1833f060e263c506838d071e2384483821b136e03dc4b385b7239204f42598035133d0cfe06480c5204d04ae0048ff1238e25545ca91db065e255c6218793003e006c095817d02f215f419f40619fe2471c4aa8b9523b60cbc4b0881112ae310c8bd89a31cc201848c084350256478a8c0c00923013fce21c817b086539867f891c722f6268c4ab8cc723a21e4400f801d1cc226cc7f986749cc335840048265001a1e4400f801d0dde1bc48c54061801209940068ff1238e25747128955172a472c8f391cd23b60cbc73091df23aa26044bc800f100a20744248909105247348f48009061e254c7f891c712aa2e548ed832f23be45ec4d18c3900c21f6430288bf020617d41798ef9121d47a600482650e5600328f3c2cf1e121d7a8e5c0091fe2471c4aa8b9523b62584408895d1c4a4744132800d23ce0b3c8e591d2a3cf47340048ff1238e25545ca91db065e03b43c6879321724734004830f12a63fc48e38955172a476c19791df22f6268c8ea8961102234444ab8c43130225e400785bd23c6479440e88290a3a3a6a8f2c4ff0a0215ea8f1d1e1086a05f40bc857ca3c3060c0bf857ca3bf03b43c687930012478a730d1d5084a00247f891c712aa2e548ed832f01da0cb48e68265001a1e343c98979001e39842a4891d23be478485391e381fe42e28f0d1db00123fc48e389611022071c21a9181879646028efc20f00be006400e82a3042e088c177898b136e1aec1354e61a3b600247f891c712c220444ae8e2523a209940068e610ec2472e21991878dde3612730c05d0c46109400488bd230e3fc48e3895f123639844aa8b9523b60cbc076801b00323bcc8ef86330392472a8efd1df00120c3c4a98ff1238e45ec4d18981001e47547e48955172a476c197896110224744132800d12f206843138b87086a14941e38ed322a5477e004830f12a63fc48e3895f123645ec4d18e6123aa25545ca91db065e03b4196895719a2310c0308265001a1e444c08979003e006c00c800f003a18d431781bb033207240e3898702a2478477982d7085e262c1c9890f060a079c81185250bf6454c08186ef23be21128f0c0091fe2471c4aa8b9512ba3894132800d0f2226044bc801f001e00743af87611e1214943778b8723bf19d440f86f1136547568ed80091fe2471c4b0881104ca003416a91d5086547764af891b12ba38943af842d0c6946168c291d0a3b700241878953117e0bcc48791d1064e10044b2917d0812101c7f891c712ba38944ab8c43198e09940068793130225e400787d3127e39e43e587cf1e36268c3f286ef1366477c4d751cd8012477445f82f3121e10242038265001a0c3c4a98ff1238e24fc8e88327239a25948be8f1b13661f3c37787931cf2268c8ed87e5135e257471289571886331c4c08979001e1f4c8efc6590eae07e40f885412055477600485f904ca003418789531fe2471c4aa8c39127e474419391cd12ca45f478d89b30f9e1bbc3c98e7913462e544ab8cc70f1a1e4419687d9041e1c8c3928d39117e26dc48e82f30d3e1aec48791bb11c147368ed85f900120c3c7f891c712aa2e54132878d0036006421284010fee0cbc31d88bd01da47340ad8c1d120e269c8e48e14a3b700242fc8265001a3fc48e38955187224fc4b08811172a25747128957198e0c9c8e880610f2626044bc800f23b61bbc38089b31cf21f2c4d183c722fa266c20091d3065e0cb43ec84350cb2195c395819503ce11dc5c451db8f8e47428ecc3b104f5475e0a889869fe30c9c8e88009061e254c1a78ff106ae)))) (q (q (q (ReplayFast.packedGroup 6 0x4892913c1e7060948961528432a1c300244ad90e1137541a63269068910b21bc4424ff59fea256a910cc431b1d468631a851d0a9944be4c78ff599c6265a3aac7550875338e030801b003a333e1ee8322996716fc6ca4bd1930225e400786810cfe148c5c3881f08fe195c284857b026216024c9c7db19b105d60ba898f00c2006c004801d0646256c1ee899691731f9c66c417582ea266c4c98401196622e44b98811234122e667189870032006c4c98bd1134e05d44cd8351080232cc19780ed02a606ec90a912f1fea26bc2fe898112f2003c00487d91e12468445e88b51172477c44788fd196a246c4d18ccf0b72270c74e8631073e2e1c4708e771f9132ce9108bd1134e3fd44d785fd02ea266c4c9840119c6261c02e801b0032002444f889b106222d445e91df134616e42cd80ed02a606ec65981e2a447249432d522199c6261c00d8019244206cc0d48152a44305d47fa8bd119c6261c02e801b003200240f1812102a5486616b85490ebd46864c98ff519c6261c0ba899b06a2017400d8019065e03b48d08152a4230f2418291c3850210ca413c0c1104d46860dd81e3035232ce0d281751336264c1a88061001210d41e3921897a305d467189871fea2f44086800900ba006400d815322f24844671898717a204340ba8ff50032006c0a981a5035206ec8c589a3135e266c4c9835100c200243cc89530802173c3d588bf12c20efc4088cb297a300245e8918b1d592f460ba899b132610047fa805d03c6338c4c3835100c2006c00c800912b622f449f856d23861e643ca8cef2342054c32789b3073e03b448088e1065e07dc44c8bd1198e1c945f989bf123a1f6c74351c382ea266c4c984011fea26bc02e81e306a200244a985cf0f5625545ca91c3065d487613c83c4a3ff16a427150bda17a00da8e1cce3130e006c00c80ed02a53fd6004895b00123fd44b391c30c1622f28e1c1751336264c20080091fea259c1a891c30fba1f844a9800d0f5225744aa8bb1172a0cbc07691ff001216c42d7879d092e47166798900a38705d44cd89930802338c4c380091fea259c1a8801b0032470c3c587990f3a254c48087a912ba25544b08bb1172a2044197893f01da054c2d781bb092e10d41e387c90df633cc00651c382ea266c4c9840119c6261c86f80091fea259c1a891c301da0cbc44e88a11762258490e85ad092e488448091c500121ef41cf8d6311c1488603084b3133e487c4e187b90d0e1e5290fc5d30f5548760048ff523fe259a90dc2bb0dcd470e0048ff52386259a90cc3bf117d48264378226a40f0b142104ff58012256c90487dd02ea266c4c984010012338c4c38591225e0e7c4708351240e1f1c3778ff5065a086c4db8c1919b226cc8a0800c9feb1f743e392071132334418281f71fe9485e13e83c2a42b0d441ff80ff065d3f9e1e58fe6a4271eac907ccb108694836302849d0b31482689089a30012254c2de899319c6261c0ba899b06a226044bc801b0032003c20087ab12ae25544b08cc7188630e45ca8811065e478c07680ff02a606ec21a8439078e0f24779895b0f961f843e7800d0dde116c5c3881f1ac23fd2901c0ed1ab146b600f80190d9a46b28c6c805121217d2897c01b003200240ab815b2217069c0904db98d721efa671c00912b600240ba899b13260d4467189531b72442c1e583c9078e26044bc801b001e1f3c20087a912ae25546218cd1172a0cbc19680f701de259c5f889a3018e175c18481e71fea15fc282918ca217002488591e69b7300240ba899b13260d446718953224236e44d150238bf614fa671c00912b605d44cd899306a2480c4d78009225e259c8c589a3241a483c7f683cb07921f6c00685d1018e1e640e4920901da03cc0778ce3204618c42fc9211a3fe16c2811c99302ea266c1a8898112f2003c48b8913123e23c4447889b18722044184832d025610e40f382cf2045338e4c08979001e00247e488bd0ada16cc2d885350bf2185c04582a31ec22e1c3198ce30255483e004912f12ce483490189af2316268c0ba899b13260d448178feca41b05d44cd84011325482690189af001244bc4b3918b134617440638175133607244c98351026e4824425512fa40626bc00491e7132603dc2e28175133607241a88981001e031c09b884d1096310c6688b951a2234ec183832f225a166c2ce85f10be60f248975203932605d44cd83512406269c07b91d10fba437c06385bf240e0ecc18385f9112632fc905c1370376190a904cb951ab1480e8c589a3018e1e64091899302ea266c1a882ff0012481c1839203136648243ee895aa4131ef43dc86c50741481e00483c712b648163ee87caa407462c4d180c70f320bfc004895b1126315c09181750fba1ef43dc83a10d9e267c2ea920188fa15fa8ffc56d117947f636491cc9c8f17547234175932e00244ad83d702ea270c8fdc7df0f95406e063901a9abb04e46ae8330a3f31fa436487c2a3ef1b2c8ca4175801205d48fac98f204e256a0bac993001205d44ad800911c247d44d98ff5003e007433a864d137547d60fb83570f52255c6638cd123760c24182817f084a2604007828b079a22a441285070cb547ce15d827ca3e31024079832ea3df11ec28084c4a3db0e6489251eb9b2e16728e6c01f003246b20bac9930012256c0ba91cd120d) (ReplayFast.packedGroup 6 0x257446c91d1135e42fc8eb891d09ca12fc7a5852f0bce22f28ebd12113460c04004833f12a61eac4ab8cc702ea1e7c48087a1134e11cc00c801d213612844c58e91041e09b285fd0e1136614f42ae899f08fa42fa8e8c30100120cfc4a987ab12aa34440ba87a1134e1e7c4808473003e00642fe895b0b3234cc24b891d0f961f3c3ba84e4a37f11cc004833f12a60c040ba806100be017400f8019003a0f1c8df87890f421e7c30d87ab134e240448783f912aa34448e88723127e1bec37383ad04f21f1c3f089af0bfa35442cc8d3301da125c48e834309ca08d43bd8270a3a343844d9830100120cfc4a987ab12ba2ec42398019003a19fc107826d11c207dc63351bf878e47440048ce3121e11cc19f895321c226cc89089a313360c040ba898112f20064007801d0f56255c4ae8961198e33445d8881123ae47344cf909b131609b41178271136e083c164867f237e1cbc748843317e61cc4483849b080a07c441691291001475e89089a30602002419f89530f562584408895f197e2554688899b135e475c07692312381475e4d7899b02ea018402e801b00320d1c1fd84191706078c8eb523182ea0024076810f2462241a757c1c9026d11ce030801b003a490c1808009067e254c3d7895d11b2321c4ab8cd11886331c87089b32242268c4cd8979001e3abc4df924113161b3435a899f120211f432b8bf3051207c492480c1018e032492d85030a1211cc26787f9102a00da92dc98112f2003c40f881d102e1fe401b849b09954926621857ea48343844d9800903ee426c48e86b31202196c23f901788ee43844d981f7130225e400783091cee031c80b509ba1c2350c4d94eaf8602002419f89530f5e2554688895d190e43844d9899b02ea01843a68eaf11c21b4c0fb82d70f3e090c49f88bf041e193c1a28419082e022c39f92489d5f1d341808009067e254c3d7895d17623894870817500c2017c00f8019003a490448086d124b6426c1a282670f420b2417780890e4a12fc757875ea4b700243a69241120225745d8805f0032007491e9247a136099a920c17500c2017c00c801d248d0cfe0ba80090f360cfc4d791c598a6256a19fc1750f361ef4311833f130e017400d8019233d0cfe19f89a70bfa44844d1800912b61f6c006924f121e266c18080c70392466c2f991c50c66490409b90fb1aa149060048549123a14f42fe924f121e05d43cd830100c2007c00c80ed01ea0d1c1a483fb041e490445a88fd1b8616646768497136e1adc2725241839225e40078b8308720f2416790a6a38b44844d1833f134e17f4004924f121e43844d9899b233617cc0e480c712b61f6c00681750f360c04030898112f2003c48b8913123e23c44278c39102204dc07680f5068e0fec5c1843902560f241679004867f00244ad87db001a493c48781750f3644844d1899b060201841878907018e072419f8917123e213c6e18811026e03b41a3834907f6083c21c8ced05ae26dc920898a867f266c004830f120e072489089a3249e243c063895b0fb6003487089b30602007c00c833f0c6614f42a4891d09d6138c36786b7092e238448081f719e6316c497433f80c205d43cd800912b644844d188bd0ada1e544cd830f120e0724927890f018e1f6c18085f90bd2179c8e28851026e03b445f83470b6e05bc20b833ea38b00240068bb102ea1e6c00487bf0b5a125c34391c4a4af100c202882aa3ef1ebc180c0090602479a8c2c0090fbe256a187d1a702e90c061a7817500c2002418789c30f36493c4878301125e4614483836b06ce262c4b2924123ee24040068ced041e0d14928c40d117d4616180892f11f60c3c4e18175230a492c004834f249e243c0ba801b0032266c1b2898b24ae496a8c2c009069e493c48781750f3601841a3834501da043c10789a71aa226bc8c2899b06ca262c920890124a233b436589bea4b7017c00c801d04ce09b4365923ca4b305d40308347068a03b4087820f134e12848b852578682055a180c009069e0c3c4e1924f121e0c04470836512ca22fc4ad92458fbe2022180c175061e270c3cd834f00120c0492291b112b649563ef87baa48b0d3c92252538e6e1b92928c01f003200242ce84970942139c48e524f80c2186a922c1750f3600243dd87db12b50c0687089b30012310c663834f00c21b3c4cf847d17e6186c48783010afd49060ba8019003a44ae35c912a861f1e9c1a78061003600749229241135e493c4c389551a2225745d8834f02ea018400d8009003a494418d890f06da262c925800912b6002403081751d4a240466a800d213a043c18785fd134d427684e8174a4a30024916895aa49f00241ba836f23ea25928dfc961102225745d8817500c2007c00c8009003a09c413682c905be083c340849723660d1c087810b134e022c2508555237d46ce0ba801b00320fec1a091b3086d49360ba924b881a265a924c1750f3e01841a486a701da125c25a859d134d491e1178ea5247a099a920c34f00c2006c00e9241248b266c1b492438642263a920c34f00124494483836f23e948fe29c86e4a47b0adc177523b870648e60878c98a46f043c60e523583be191a919c2c1046948c60e480c7026d48be107834ca4530b5c914522d87ae265a915c7250d0548a63928758a3db00244d38cb70b9647b44c35225855a)) (q (ReplayFast.packedGroup 6 0x7d412142b1932e269c87089b30012238418d899b060226044bc800f026e04ec06280bd048210e412182b103de45aa120d0e1136626044bc800f05a20b2c12090330cb5215627e8997134e002447087a712ba2ec44aa8d1118222584408895f197e255c621831b13360c0410c82150c36166c42a81bd034604ec11f843890ab086410a861b21c226cc4c08979001e2e1c8b58861017a15f42bf813708fe070c2fa461b930225e4007861a89fb265c4d390e11366002447087a712ba2ec44aa8d111822255c663895f060226044bc800f0b3a3a4407a80f104323ecc5c3847708d6215432b84fd09d93486870801f0032348202ec009120e265c4d388e1060243844d9890f018e427446a899f00ba24724cfc4a108fa420a02ec3010636266c00488e1121e241c063909d128e235402f83a9132e269c33c899f001a0b5c02e853d19c71c943af405d80ba007c00c84eb09c61edc25f8f4b010e48d24cfc01f003242fc8b649978012017c0ba8301063647a42b68997135e182c3d092371fea002448381750f42238448783a92316268c2d885ad018e03b424b909d109a24bc09c8cf3006a26fc8fe891c932f265c8f4856d02ea1e8400488e10636266c02f8301003e00644cf8725137e338c487917913860e2c8c5890713460724063909d109a24549188d0d123a16c4787916ca2f343844d9800911c2265c671890f03ee0c6c4cd83010f4e46ec4ab895d2316331c6688c871346426e32d909b202f141c80b4ce38012338a4cfc9970012338c4cb91e9133e1854920805d0c460c6c8bc830102ea006c00c9195021e054a4cfc99723d215b40ba87a121c226cc00488e100be0c048d99241067616dc24b84af0cfa267c5d8895d0f5e270c1bf838b2316243c483901b134546ce4cb91e900120c6c18091b3232a338e671895aa36741940ba51958012243c0ba87a111c2266c03089072316268c063909d109a24bc918922f0cfd427687089b3204f07dc62d4d2189c6139c2ae86d2863743844d9800900be05d41c289530f4e255c6218379121e0c041c088e1237607dc1c18907084a0c6a30dc0f501e245aa18dc3010012319c45e828b2396348202fc1750636492c004831b0c36017c4df87e312b5017e30d800902ea017c3cf89010f36254c3d389551a2225745d887a1134e0c6c84e895b01da465230dc00902ea017c3cf89010f36254c3d3895d176238944ab8cc700c2186c48787a1134e0c6c1808019003a256c8d9898b204e00346768725041e099c1648f750eb146ce87089b31bbe1bbc91687c8a04f006400e902705d2267c13384a1237946563f28d51135d409e366919488e746fc11a405f8012256c4cb80090636409c92a895306021eac4aa8d112366257c65f895d176205d4030805f081a32644c183d7077a0d140d682bb041e11cc753846108ba1f8c176800d045e33b448050278636409c62a89c2a04f0c6c18081750f5e255468891b3204e26bc8e0924b00ba07840ba8061068a265c030805f07ae0ef4230845d05761f8c12982eca3830c6c0ba8061082a0d1c07681172381409e18d87e506021ebc4aa8d112366257c65f817508e610540ea922d08c111ce18d87e50012241c813890f08e60c040ba806100364734926834701da046c5f889a3018e482a8e6c175249605d4030801f003200241a38345023616a430884e3011618e415a8464a3670c6c89289af063605d4030924d068e03b408791c09a43477c75644738602006c00c8009133e11cc4a987af12aa344489089a31a42269c8e689af2366261c8eb8156a39b002418d895b245a473a690c99f2242268c004847312a605d40308d21068e043c48391b3863600248d991f4a37f0b0c90d51b3a1c226cc23e83010f5e255c6218d4a9a43493418d447388e60c6a68ec415023511ce004895b0fbe48b43e544718a7a0b243c0433f88e2196a18dc30100c2006c004801d13360cfc4a98473063600348d888e10f5e25747128bb11a3a34844cf91b3248546f61078e909a43266c004833f12a611cc18d800d2362238418087af12ba38945d88d1d1a42125c8df8cf3237a259a690c01f00320024272853d22921c8c392893f1a4226da8dfc009067e254c4cd8473063600348d888e106021ebc4ae8e25176234744aa8d1102ea018424b8cf30b3a26dc07684b1068e49044cb4d1d82ea007c00c80090f421e7c4d389010e4a33cc2509149092e247429e84e48637265c2398061003e006c00c8009003a46fc18d890f23a234744b391b3123a47344d792592482154c25784e4a4b3002419f89532242268c4cd830102ea01848fb834712be32fc918524182ea106420b808aa36711cc004833f12a644844d1899b060243844d981750032007423e87af12ae258466388112136262c136822f04e224041648bf32492031c18189872366496268ed1bf23a2002400e806100360c6c4878473067e254c89089a3060205d400c91b712ae25546638d112482267c84d898b04da08bc48084a11a39490689089a300120cfc4a98301236e255468891bf23a211cc0ba80612482125c2ce8d1d01da26dc1a38349046212c420c808aa483007c00c84e6a3af03b46a84d1d860205d4030859d1d2203b468e51d180120074030801b0636243c239833f12a644844d1830102ea007c00c878b0f421e7c3d589a71202) (ReplayFast.packedGroup 6 0x7bc0ba861b0ec905d632c89c702e91f0607a86070b351d967d98b8704860a1440f461b8432401c33f430f81ea166c0cc813686031f947bc41ef83ea05d60f78b9a826707dc184408b870210345d5406183e20c2202fc3810685007607b813680370ca42bf4019818e25e2007c6cb0f8500260ba8009001e00644c7801b06fe0df44a989070bae172c756918b12cd006e00c924f131d00660078009003a0d3c00c89c30036261c89089a300c2017c48e89af224a266c1b2898b235a1b3c8d8401b8036269c00c89c302ea00241b385c512ca43e44d7401b8032270c1a7800923160c3c4d1890700c2017c1b58367123a26bc4c589650fd61f0200cc34f02ea006c00c800906d20db41b789651316261c82291ec803b43844d98009003a254c00790df0bae261c0ba85bd12ce469c1c388e103ee1ea44ab8cc71b7a427200ed0df001e05d4004805f135e00744c5838900c224748d686cf236246143e1405f82ea00242e885b9130e259c1c5830e803b007402f406182ea00242ea85bb236a261a02fc1750f3600248e2401da1c226cc0fb90df001e05d4004838b070a241c4cd85d50b7e031c48e8967213a21dc4598fc51bbe1bbc00e895b0fba3a1c00682d7049604cc21d401d80120f1c4ad87dd0f91003e4dd800921c205d402f801d130e0e1c1c588bf001e26dc3cf864f00c20ce4920873f0d4e1a7c258852f0c361b6a030c00902ea017c00e898706fa243c1c388e10716254c18087af12ae22fc663800f136e47a43b286ef08962604030808a9303193c3a0833480c305d400e898700120c0402f838b12a643844d9838711c20df448781f7117e01840b783bf078e319a3b2d0e11bbe26ca30dc6e50df6256a27ec51f0a950076004895b003a44ba18dc1ad02350b463b28644803b002400e91e6803f141c8e4401da1c226cc02f830102ea0024063801d12ca0e141c0895311c207dc62f401d818e43844d982ff0246003c4db805f0602007c00c8009084a00741e482b1112233447128c871166255c18d88e107520b444ea8979135e247435b84eb0a7a157427e800c803b031c87089b3060200740fb8c4b018e186c2bf497988fa31446a1461b818e43844d98301003a07dc00789b7084a017c17f812304720ea4004847d123a1adc62d894710ee007c00c84eb0a7a13f44df899312b513f687089b303ee05d400789b70f3e0c0400482d70ebe090c49f8723041e410a00ec00f136e0c044c5831b12ae257c65f801c863700240ba805f071247dc4a9401d9316031c87089b3003e00640048cd106123f9c0f8924908fe11f423b891d09fa1aec4b384b309cd003e004817500be00741bd890f0636266c1c48953070e241c89089a321c226cc18082390f4e255c4af8cbf19a2031c1588fe71a62492487089b31302003c23f847d103e201440b8909007604f40e485f489fb26044bc800f103a207c3fc881701e242e2158c3c903f20c32120c6170b61017625c85b6803b00241588ebb001205d402f801d0716241c1bf890f132e269c87089b311c20c6c4cd8301018e427402e88d511f624544d7899f039239e200ec0090482007448342418012254c3d3895d190e255c663861b21bd007612089af0012254c4cb89a70636266c33c805f00c2006c00e812307520c8c1e38bd1037a070c27e82b121c226cc00488e1132e269c3d3895d176225546888c1112c220444ab8cc70f160c6c4cd830102ea01844c08979001e3a442ce820f043203b40788b87069a3ecc1fd843305a208ec40f84750cb52f4615880610036007402f831b02460ea419183c70012254c3d3896110222554688878b132e269c4cd830102ea10d41fd8bd11d22167410780ed06992f460048241135e265c4d3867909fb125c2508d2112390906158800911c2265c4d389530f4e25745d889551a2230444b0881112be32fc6438957198e0c6c4cd805f0602018400d801d17a217fc45e85691346186c48383a9039213f41918597078e04dc09d89d5018a09025e8c2b100122f4475dcead0ad222f25e8c00912a61e9c4aa8d11132e269c699891d0b32125c4af891b12ba321c4ab8cc70636266c00f80190c36241c0e488559e1a138a158c997134e0024470831b133643844d9801f00320ac44d790df10aa3aec4a987a712ae25744aa895f198e2364688891b0c36241c0e4899f123a2f444cb89a7056217f44d74ebb932e269c86f82b1135e0024470831b1336017c180817506fe0e2c4878907018e072484e884d11f624546868e79923a17f400f801917a3166475d863290ab017c1808175001221dc643895d0f5e270c1bf838b121e241c063909c8c3743844d9800911c20c6c4cd805f060205d41c5837d12a6243c3d391bb03ee255c32d8bf319a2405a158d0e113660024470831b1336017c18081751cf2268c02e838b06fa254c48787a7237607dc4ab895d198e3344643909a80bb265c4d390e11366188c00488e10636266c02f830102ea241c02e837f12a61e9c4ab895d198e321c46c8bb109fa215433f872305621cc430d81ef0cb2090c37782c905ae26fc85f87830fc2256a158d0e113660c0418d899b0012238402f817500ba0dfc4a987a712ba321c311890710aa0b2c4cb89a7176219fc27e89551a2230444b0881112be32fc4ab8c43198e166c30382b103861cc45e842cb85a2))) (q (q (ReplayFast.packedGroup 6 0x12942538e0709d211b436386bf0afe2864526904f0e4a1f640cf9058a39b344469951bd8cf2164471e86bf091629347038725172528e62de85c30b8e28c451e8a2d237a29048578a389a3717f451e80990bf202743204b67948246f451e85fd148246f451e85c30f4e25546888957198e164403e80790cf2026404b808d00f625fc5b38a15239a475c06f905b23b203b40ac834f1a36129425084a71c0e28b42368e3d0cb607dc50c838723662e8c51051d9a37a28f42e18edaa3af026404b815323a303b42cd51bda37a43725b3ca410f4e2554688859100f201f430f91cd23962d9c2368e070b312d9e09187a712ae331c03d807900fa195c3778f7f14aa016402d87cf18d22d9c1ee9074a39b016c2cc84951c0d472e7e98588a38b16442de85cb1462285403e80790132027432086211fa2470606988ae9a53164404d8099012e01ec03c807d0f521e9c1a785bd0b96171c5188a15145a056c0ac80df01a6416c090836906da28a450c86bb1a5146f68de91b5a36a1e9c2de8a30a37b1e948de8a54a37f12fc27451bd92aa30e44ae8bb112ae331c8df8a29013a026404b87e10c8229342fc872519da33cc3ec84970942381c2008a2d08da13a432d81e7237946fe3f28a54a37b255461c895d176219e432989c9013a026404687e10c82293436985f90e4a33b467982390fb2261c253840300ee21c411251b58132025c03d807900fa1ea43d3834f0b8628f486e85cb14aa28543f2815b1452037c1b4905aa3671ea4748895d09422ec451691b199da1b3452651ad881a46b40c38b8ea35b0de418f51a785d21dfa8cac3eb1721464e3cd86cb23170e243dd518987ba3b326c7c5d31b1d46161a49233068d45de190831d031e45da8c1c2f3063a45e61ec83db00d145de14f8068a2db0bec4b151698f121b9a8b3c6b9188145961ca8397007d44ee1ea8169032144be2b88962a24b0bcc8ba51218f961f1c1f08c5ea1df2e441f787caa1c3157431f50df845a1a7a86cca210016258a85fce09184206d408c50b98aba1fb4324509d802e005432f509b8ad2460c63450498b7203248058c970af9410e0588f3aa03b28540058906a02f0d44196500f8a8e17c46c0500b838e17cc31850078f261e2c1a283490366046a7fac2d510553f9623485989fa701ec03c807d1ef315a47bf40098012459a7abc00922c93d5600491689e9f00248774c7f801231fa79fc00922ed3cce00490d89e2f002489d444d8012113220ec00908393c3e00490489e1b00248054ebb80123f9274fc009201d3a3e0048fd29cf300247ab4dbd80123de2040c0090101359e0048f3e9a4300247aa407f801201fa016c00900592ebe0048bae81070024041402f801200ba018c009006128260048a089a2b00247a7470f80121c3a5d3c009174d33160048f1698c300247474c5f801233125f0c0091a292f460048c608e2700243894bb380122f825d6c009176501a60048068972300245c8498f80122eb24c5c0c703920ac409e901d102e00ea3bad1930af90c4e0048313115e262c00483130f26161428a898f092211b43c68f4f12ce162447486ef006200ac06e818f120e1f2c3ba84e90ede003432b892b178220444ae8c5f12a61f7c3ee86cf12ca2e9447082d717a1317e2e587a68eeb00244c788e90626020c3ba85630fba18dc62f8952931f263c1894c758a1e13e262fc93f001200b43c68793006216dc4b383130dde22bc26d8b91121e16242c280dd08da241c2e58bc31a69269e00489a697a32f448644313862622f262dc50d09ed314614891d8862700243e387cf18be259462d800d0f1a1e4403f8c510bf234843ee89531fa226dc5e8831318ea1f62690c00900fe1f3c6908c5086270f1c05c8313121e0da41834d2180121e343c9807f01063d3c30f4c5f80120f9c221844f07ae2eba62dc0090f1a01fc01680310106359c3e788bd18a2301c30f480b901622d2628c7930bd22f64625c18902e52f46200918897371c8c3534b99851e09ea4dbc009136d270e1f3897992f21f3a4ddc18b08c526be1ab89979d3e1ea24bcc93f09b700244578b9107de26bc4a9917f0dde1c0438486fb001a136c4b289bb005e00c44bc89630f52265c3918725120226fe327879f0d4d26ee1a78375063e036c483499780121bbc3808709115e2e4426d896512aa30e44cb497980121bbc3808709115e2e4426d807f01020c9c2108979117d26de3918725141224024d9c31f06460e5410449af801200b40178bff12c622bc5c883ef0df61c1c38487010dde01fc04084db08422594200917f135e0c7c0c38c9b117d26be00483ef001a00c40158083072e0e5448388e104120b5c19180e1092a1f2c3ee8ba50ac6138c864891d1e6622da26dc3ef09b647ec4a9499b85e6108a26dc8af0602136c0048ba50f4e266c65b89a78f261e347a744db92ae331c26d88be9347193c4cfc79d0d4d136e1f782f309b60e341048323030e1f2c2228c9a89b7136c474499b8f5237441a78f5f1d590c060048300932f002445788bf05e60f7449f87010e122e444cb87d90bf222f40b483c30dbe17aa4cbc00907ba0bcc017802d07f6100464d8963030e0d0c191837b0411263e380893e93172e4449f49878c0e10143ec4979993605a445e476588fe11dc5cc44ed8c9e1cd4350446b98221294276846a82eb) (ReplayFast.packedGroup 6 0x193c522846d01a628541b787a912ae331c32d81f714320164106805b0922026c04b849709a63a44107826aa3971e9c8e2cbd70cb547063c78584a28f43143fc50d182e20f0a72fca2d117629443c785d30bbe28c472aca1523821622728d0d10a992396472854c9c6f398c3e74e358f8e2952496c3c7061922ee728805b0f1e22ec518858516ce1244520892d149a1624236809d012e01ec03c807d148a22bc06c905b1a36368c4b689251b86196c67981f7092e38d2496ce07125938a630e85b0917724b445d8a4d1c0f1f6c52a48bb96ce290445d8e07145a38a451e8e551a5138a65b38a411176381c516847d0cae248461c809d013219042fc8da29c0f016c2b98b67092a36a668d8da9176225bc6d14da9813a025c27584e30d0e125c6798a449b4739545248da31449346e3c7878900f601e403e85f91a3628d42d88da79efe17a405688ae91772d9c2b9892d0f1e01ec03c807d00b61bbc52a8a490fbe1f743e7864f145228f41e38a45115e125472a88bb19e62ec44b78a251b4617e45e48f7e9b4722bc3c8878f00f601e403e87d907f63dfc0b88e570bd922ee3c78789092e381c51a85ad0b6617e408a810914422854200835b039222ec3ec4d3d82e217b267ec23704d524b64968b678c9a2922496c7890f7a0d3c3dc878f00f601e402c807d00b629045b38a4d1caa29543e587c7078e1bbc38e864f125a416c67e8a310b0a16248a38491017224ac36788951b46286267eca4100fa01ec03c87890f721ef45b38a4d14aa1f1c3778e5500b2016c38e864f125a416c52290dd147a027404b8573092a34a451686cf09c6286424b8ddf19fa33ca694c54908fa1d5c636d1430cad2d9e52a8e370f8d24b6522874d07220e541bf8a2914321b545108d91125a373251cccc711f512662b487948453026404b80792369084610885c3238a28f2108ca39148a34f45168e2901da12645b386af143236a43d7895f1062084468d90b68423126471480ed147229145b386af143236a43d7895512ba23646438d290d52293469e8a2d1392026404b808d00f601e44bf807d1b4e02e40508153142a03d401a8bcd1cbe21bc636880120b6084406180c7105208a451882d30b1e207423685451fbd41ae7e987949cbf34f45168a39148a12645b386a9149a38a407686af143236a43d789551b4e346c5e68097013202e40a98a15006a03d4050895d190e2724046882d0422397a6d3c4991c5203b451c8a4516ce1abc50c8da90f5e255468d84991c5203b451c8a4516ce1abc50c8da90f5e2574643895719a234a43548a4d1a7a28b403d807900fa29248358c6d20b60c1c1e38f1b14a931b64378a4514421e7c07689c912fe475c50a80f1006a2004108822905ae28a46d38c6ca0d734f45168a39148a12645b386a9149a2f3461c8e2901da1abc50c8da90f5e2574643895719a234a451089c9011a472c72f906b143a475c50a80f5006a20b4108c2cd042209228ebc099012e0df40ac51cb81da272404c8097011a03c407d8a15105a056439683830fb2100c5144e5f9c5203b451c8a4509322d9c3578a191b5227244bf87fd108a397a6d4c099012e36a272fcd3d145a28e4522849916ce1aa45268bcd187234a43578a191c52272404687af12ba258464388111cbe03d401a882d0e5a0b343ec82ad0491397e51080ed0132025c50a810102b2067c0ca83831cbe28a2694ca39148a12645b386a9149a1abc50c8e2901da34f451689c90132025c046897f01ee03fc07e8361142a1ebc0ac815312ae255405c8cd118722e546888d291a3642dc5e68df5171134a61b08d289beb101c39687d89a5301ec03c807d042635e4514838f20d6416a5e6cd1124192d9e7148d3d145a28e45228a411a52255c6638c43239603b404c809708fa15fc6fa80b9143a054c50a80f714420bc45f98a55144a07ac6674499947229147288d3d145a28e45228e2901da2d9c3d589551a22257446c8c8712ae310c5e68a411a3612648e5ca31237b01ec03c807d00b63dfc2b489e4893303b44e48099012e02344bf847d0b3215ec2bf8497093202e40c0904f02a6285407b81271442133c3cf85010d46083c1178a1903de091a5e6ca551fb634f451c8a451c5203b45b387ab12ae3344621807b00f201f4337867108da07ac8de905b1bea28c45e691ca9beb026404b857f0172031c6fa51bd8cde016c24788af01b2472a5b3c099012e2d9a8dac15b02b202940904e299a3638a42cd46a58f121a92714c83112be46d270ec79f0f2934f651c8a451a3634a44aa8d110b3628e45228e1d1a7a34a44aa8d1112ae310c6638e289b530d3c1bb8da89c5303b452286bb1432346c520809d0132025c8de8a1502a6475c2368e2909c5475e05c807b00f201f42bf8a3101be368482d51bd948a346c520809d012e016c07b8a211c52138c24a879f1492193c35d8a1908da22bc32d81f71e3a287269eca391a36291404e809709d2125c69e8f9f0f5534f604c8097069e34f450a815902b6416605288ae9c3b28e4522809d0132025c3568c1f09d213ac518849708da416447d88311886257c2bf87ab01720d3c69e8e1ca0b3027404c85990bf217f43208a3c96cf0d3c0ac8d3d142928e64e4809d012e02344bf8d1b236a255c4ae895518862ec461c8d1114722d9c8e68a2d237a28c48848599092e)) (q (ReplayFast.packedGroup 6 0x1e403e8725148a1e7430f8f7f1b522892114c74d144210046a98a3d084a08a452887f706ba1ea44b08811067e072421a83c70f96295219fcd53147a29441ae87a912aa34445ca8c390802194c19f8a31095a0cbc3ec80ed0bf217f485485b1146912b63918725148a313451a84ad237931361ae8d53147a07bc2fe85c30b3231346bc433f94a247643d48955172a30e411c807b00f201f42c8833f145a12b419787d901da3dfc2fc8ec8895b07bc3918725148a1aec672433f9aa628f42e787a912aa30e4095895d11b238944ab8c43198e02344bf854908fa133c2628037102a205c465833f095a1c948a98fdd1b1e1bcc2f9881e867f11f46a98a3d0b9e02344bf833f1a7215ec1448fc8845308a40f7807b00f201f45128f7f1ebb15b43ca8dad85f622ba114c6531b5a28c45108d53147a28d42fe85b90452385450a4dad9442354c51e8dad145a15247ae8a350b8248b450a8229873e08a2916c5fd080207241ad8dab2437244c3194f5d80b612448594dad944210046a98a3d03de027404b807b00f2015c03e8ca90d9e416c27487bf06a2125c1cf8a151b5a28d42b38bf101c602a43ca4dad8bfa17145df8dad1eb9354e6a98a54a41702e418380df143939963d08e64a3fb05c463451fb8132025c02b815b02b2029407451f787161efa8fac35d06653fd61678ff4a1bb2ffc21050ab83de016c3918a490dce2744855503787023a92292c525206d2f262b88bc89a0700d41b88d028a3b147429287569aa743743ee8d5314a147be3778d3896ff1abc5bf51c185ae10ea8d9c7251489398e353869d04ae1b6a72fc401177d396605c8fd09ca7031c50a4dab972a2efa6d4c5e902e222ba6d1c3dd1da5355e3d081ef00f601e403e8a2505ee3af47bf4d53813a026403d807900fa19041088a351a37182c7bf4c8386ba36ac1ba8e59146907be0f78e5296cf1d5431948bb851224f20f7cd1b16ce22ec528805b2382125452a81ef147a43743f08a4d1b52368c72f8c8283df07bc5b38a411176294433c91c1146229543c787890132025c03d807900ae01f46e8895712aa331c5ca91b3145a12e469c85b30dde03b43e387cf1aae04240878a211cc6416c074835702b60cbc2278d529aaf0f1c45d8a51238228c452a8a1504ca355a8f6c321014a31828d9c8bb14a247045188b671ba22584408895d1762255c66891b303de016c24a8a550f221e2404e809b012e138c24b85a90d02083c8f687c70f9e0f1c8f791f50692288410d8a1904ce07ac4d78a1d1cc7398c52a51f5942a0f1c52a88bb0f221e241a7844f1452072421a83fb069a28941ee83a4a3df0f1c04c809700f601e403e815902a60d3c05c8317060e416a8f6cb67148222ec52891c1146237444ae8bb100b6125404e809709c6125c340867d236607bc2d484eb12ae3344663867914aa272404c808d00f601e44bf807d0dde195c32c91ed142a05640a9834f0ca222bc37d809f01a21b4c82d83990eca3f9c51451ed89822d9c52088bb14a247045188dd112ae331c377865903ce07ac32b8477055e083c4af8cbf0b9e19e452a89c90136025c046897f0ca222bc37d809f149a1b4c3fe87270472099c40b886d170e0d3c01d822501e606fc09d51b383de1e3c3c491b30b6147a60df8630a36722bc3c7807b00f201f48d94da78a1215ea3b9c4970b5907be5b38a41117629448e08a31139202344bf8a350b7a1e9c4ab895d12aa331c62188d91762344460881ef145a2fcc69c847d094234cc144857b0afe19f4340859d23de0604157877283df01f433c84bf16ce22ec52891c1146228d42de87a712aa344402d84950f1e027404b807b00f213940f780ed0b3617e46d351b39efe46c605685e892f31f8c68341ef917629448e08a31146a16f43d3895d176219e43c8878903de0d3c4bc8349068e083c8d8923292f30d3c45d8a5114aa026404b8a2106c60d741ab8a15145228740a8846b87ce03444bc41ef946a29548d981ef0dde1f3c2358d579cc62872235ca550dde1f3c1e388bb14a2470451885bd08d6319a46fc285086511ae5b38a41117629448e08a310b7a1e9c4aa8d1112ba2ec44ab8c4312be2724046897f0caa0a240f8857b0afe142406480c11042207440088df08d507be5b38a41117629448e08a31146a16f43d389611022255c6688c43198e19e43c887891392023403d807912fe01f432b865908fe11dc457809f23da0d3451081ef23d2416a0f7cb67148222bc04f81eb117629448e08a31146a16f43d389611022255c6218679139202344bf91f51452355c50c81ef0802478a6abc8bb14a247045188a350b7a1e9c4ae8bb112aa34446088b950136025c046897f04ce0e4c50a8d9501ee181c05a8d56a3eb29545b388bb013602641f38d0708ba1f8c1c686d2a3db2d9c5208a49115e027c0f591c1146211dc23f88bb14a228d42de8a55139202344bf83fb23da28748fa8a190da607bc37d91e30f8e1f3c2218a28a3eb026c04b807b00f2099c1bd838d084147b645d8a51238228c42de8b6714822724046897f23d31dd43b2857903060c1a8d9c8bb14a219e403d820f236608d28f3c6ef0ea2477e3e783c70865470645d8a510f1e1e242c488af014a470460391d9842228d28ebc34d04ae0d1a8e0cb67148201f403d80790f1e16248e08a49115e036482d88bb14a2) (q (ReplayFast.packedGroup 6 0x357e1148a29088a1f2a6a0c3d71a7e288404d8099012e016422e83fb065a083c10682669a7f026c04c8381081a1172108c2291452026c04c8a55144a0f5c1088a190732357c69f421180fa01ec03c88c720b62fe45288a25045228a452a83d71a8236bc1088a3112f2255c668808d12fe07dc8dd83050612472c14580c9003d357e5fc8a5100fa01ec03c88c720b60d5c1148a2912f225545ca895719a2026c04c80971abe07ac0fb8a1904ce083c196833107f603b422e8eef02a1357e04d8099012e26bc18483c70172117472e8150842325e44aa8b9512ae334403e807b00f2231c82d8bf914a208a45148099012e08446af4daf92f225545ca895719a201f403d8079118e416c5fc8a51045228a46a98a3d0132025c2e785c31462357e51a85671b7636d45108d5f073228640fb8309017216226afc09b0132025c0ac815b01da482c6fb832e92f301f403d8079118e416c5fc8a511aa628f43d38dd10f52170c5188db51469231e52a822914520f9c3e788c7045228a41f38d5f12f2015c6e68daf064603940538dda9b9b1bbc5fc8a511aa628f44638a310b9e37fa6afc97917f229446a98a3d118e28c42e7822914520f9c6e686ef1a0e11146af8dff83d635f26e6c2291452266e1f387ce92f3231c518822914520f9c04d8099071e11744bc831d03d63b4c6a98a3d17f229442e78d7c92f301ec03c82f11335231e1148a2907ce026c04c807b00f2231c1c79175224a11741788422918f28541148a2907ce3b4c4bc8a4d1b9a231c6d7906a918f354c51e822917f229442b985dd0f4e255c663895d1c4a2ec44638dff1489231e392865919e619fc3ac87571fba11a4152828104760b642a48481118e221a6ffcd53147a2fe452885dd0f4e2554688879d0f3e28d47838a209b9b354c51e8bf914a228542ee822914521e9c4ab8cc707ce46ba6bbc4910b1d33e667c83309803300452a4d6d870a32645124bf99ada194c1148a2917f228c46bb805700b63734248858f0b0a1e2c7be8cd301c537362b589e49aef08a46bb8a289adb2fe45188229145249345228e69149a1c9452a87df1ada3e2c5108dcd0f323efc5f890b30f7a37fc2698c069b9b29146a98a3d146a38f42fe8dcd1b8a1f62734c7e91d0e39a2926c22914523e0c6bbc7df14a92fe652a8bf9148a08a451487df18fa286403e807b00f2300482d8d6d013602646bb924ca4870dac7fd4d7783ee354c51e834f070a0e745108a152036373c516888b1baa2e546bb8a3497f308a4514807b00f201f49218a551802416c927834f070a0e6c1ce8a211432285410d81f717f1493e1148a2914aa1f7c04d8099249b35ac2334bf99b9e2fe433f524b806a0dc40e482d70a9218cc48b891910f2235c712824b1fbe19546b852439c722952920ccd1061948de23f8e18a46b0a14145843aa467142428186349b53141c1e5893c9aaf0a0c16d453f8c0214fa5d4c817007108a66a9807b00f201f45128ba90452164430f8da91efd08a66ab8228a4632ea43ca4d579aae28d25d4c07b00f201f45d48f7ea0d707bc835513585e244d2917c07b00f201f48dec56d1efd38ce17b8d518ada1e843ca4c839aa628f43d487a70b86320a452c5b91aa11fce1b987a8845328841148a1906b21fcc72d8a45114a38cc528502f8de6207272dc3591bbb086c33f8937114235e2452ca551bba22945264ddd9cb63772452c7f30452286451084011aa628f416b88a5116e22c47128c390ebe1f642a485fd145a375451a48a58452286416b87f314aa28841ac84011aa628f44e4808d1fe610e421981c1078e1f3c377875912922514492889b187219646bc812b03ea07dc10b83cf114a2e1a71cc725149a1f6c71c47f38fe6291403c807b00fa3dfc39181ef205e1e5c52491bd144a0bcc91751bd94aa1e5c1148a1900f601e40f7807d20b607dc51291bd0dce1f3c1d8922f97521e528deca191bba293416b87971aa628f40f7807b0dde19641198cc70d3e251c35b8d71145940be5108d5314aa08a450c83590802109452887a912c220448de8a4d0fee0b5c8178432a37b28841148a1906b2295403d807900fa46f482d81f72376461c4d751bd944a2924703c3dd189b1bec3e747f380f201ec03e8a211efe2954391822914320d642008425084207bc392821b149a292471c86fb0fb61b9c52887a9237a25545ca9017143a326c5124229813a026c1148a4d189a1c8c3f98a510d96381c3c2522d841a09c23f9cc4d0e4608a45268a211aa628f421287a506ba1ea44aa8b951a2248b42fe85c30b3235e4524867b0fe61ad4522522d80f201ec03e8a2104522934626872306ba1ea44aa8f7f172a255c6688a35149215b452a807900f601f45108f7f0802109421081ef0df61b9c8de832f144a03b464d88af20b60bec05b8eef077d46f603d8059115e05c413d47f39aa6027404d87850f021bec3f94ec98ade1e52626ca21189a29441ae8e339c562884200807b00f2354c51e807d0fb217e42fe8a251efe28d42b68da8989b08a45268a4914aa12b63ed833f8df61f1a114ca210802354c51e809d012e08a419f84ad14a21e643cb8a35148a17f43ec896d1b8633ec6798a2d092e38ca256c74d0802354c51e84250f4a0d743d487f712aa258461c88110fb229543e387cb0dde0f1c8a9862908690cfe3c58d5300f6) (ReplayFast.packedGroup 6 0x28f451885cf0f56255c66884e9084a026c04c84bf1c6e0e94457815301720c240f58cfc915f04244574a35945201f403d8079011a416c510835114a2354c51e8a310b9e1eac4ab8425074649248fd8e52943328841088a4103de286450ec1eb1439286671c8d53147a28a41088a4114aa01f403d8079011a416c02b8a2d1c5a28c41a881ef1efe286450a80c70392373c4498a25197e04dc07b8a350f323d7250cca291fb625b46a98a3d0422290402b8a2d1c5a02348fd839f1432385c5228dd5146a10042fe87d91492356c8554fdb80fa01ec03c808d20b608445208057145a38b45188a2906a2026404b888f11360c246e780b9142a480c0a94e178422290470b8a4d14520b5c03e807b00f2023482d83510436090c43a8b951af138e66a98a3d145208445208a5500ae28b47168a3100fa01ec03c808d20b60d4404e80970b7217442748a35142a125c2598ed7148a0e7c50c821b080238e47364fd380ae28b41088a411cab1e6c1c589dc990728c47b08c829c6f08445208057145a1b1c04d809700f635ae11b826e9907015c5168211148207bc67a4a299ad628a261bc0b9063d28767b08670811b29547b08e3680b707bc918405780ae295202cc3510609015e02b8c011c6e084452080571c2e294402c8955172a35ac514808d098207bc03d807900fa016c82d8369186e1b043548a19148a289450e8a35190639945108dad8802086c80b4c838ace123a61bc2111482015c60081ef0ce207ac6b58a290422290402b8e1714a20da402c895719a230044e4cd85060901666b58c831451015e4e48f611ad6354c0f7805900ae29543e787c70fee39543cb8fd30f2a30dc6d683f09cab27246a98a3d149a1524046846d148a1c9472a8567146a17047fd4e55949a2914392807d0982023425c8d531ad63d8452a89c90f8e1fdc51e854908da39547fd8a351fb62fc27fdc4a1098a2e4c4694fdb8f3241642d94e559aa628f42ed8e549393023402d84c1091d25fe3ef87c6859b1d5c11fcc2f0f5d02360f78211148202347b0866e83db00d41b8824a811b084452081ed146a3f6c52886bd0d8a1aac5268a19148a12846a98a3d0a9217044e4808d12fe17f43928b931226251446990850c661d7c3ab84cd098a0b3416b82d30a0e00d411f881f0d06412c5d8819712de1f627edc1ed23b13d866ad8a4898e331c44a44d5b842229043808a54943b354c51e85c10bfa1ebc8e6895483db084452081ed149a1af436086a914a228646ad834f06da0ddc1b08a1d142a288417887a11adb043c8c24d5b83da2934600821114821af452886a9148a354c51e85d90d82286403d8d5b143a08d46b68d931442086c3d7895d176229241088a4103de01ec02c867f0e461b9c13d8a551bdb0f7478d4db1972a0cc26c9c2f10f42043c1be83489adb084452081ef180219d491781eb1aa628f452885d9142a00d4601821b14421e840f78e4a9ab707b45268c010422290436082ff042229040f78db10ce930061088a410e162952237c21b1af107b61088a411ec2294436286ab03da25242378211148230047ed8a549803084452081ef00b22eb2237ca451432354c51e854908dd2f4e394906e88df300451482d719c507b67b08a512166084452086ab0d8a28640f6846f17a60d646c94bd3943216447fd83711b2511be7b08a510422290436286ab0b2242cc0f688d7113621e44278d53147a28c42e68a4514321e642a48bd314423fec178837f1bda00d47ef847908de35b40f5824b048e4614169821501da356c09c4d6d85e247b48c24bd3842229043628a191ada285401a8bd31b2730045144d6d842229043628a190d56291410d8099012e0e5c0ac80ed066107b644d884f1462291450c87990b22130404c809700f601e403e905b230235b410d81ed0662285407681531b2646be25c85b29adb286403e807b00f2416c8c08d53147a17345108ffb018e343401a81c9027228a40768d6ca3030d4c9214f619ec232d46a98a3d20d717643d34f619aa61e943a68f610dde35ac71ac7f71c6935ae52a8211148229246b58f1a9ec325246a98a3d0a921d5c3b08a550e463d845248211148207bc03d80590e021b9c78d83d704f53d861088a4114520b5c50c86af23653c1e35e8c0c9ddf354c7fe8a3c9cd3031c1aa83069cbb0e4c1904e3d84060e3418e4df797e2029465e4ddb8802405a6e6c2870506090a6dac0b9197e04f26afd181126d350635588818f2e1efa0f6c21b1aa628f42a485db006a21e444d88d70492091c1988fdf099a0b340f68469093e22021e7d1c7079d302660484e29a7f02e41924cdd978233725fccc430af525e66638658918f10d421d82a705b522064e4808d12fe03cc0778b888453079c32c421194aa2fe4528807d00f601e4463905b1102289450c8211142a0dbc1148a2907ae3b4c8dd4881944a295411c807d00f601e4463905b17f229441088a1506de25e44aa8b95045228a4329809b01320f5c69f8a211a82357c23187e3149a220405c80c714623b4c4bc8957198e3f4c776858c910325e44aa8b9500fa01ec03c88c720b62fe45288211142a0dbc8f88d53147a17744af891b197e2574712895719a208a44e4808d12fe0c2418381f91da636bc44087590ec23c247b0882d02f6060c40c91d4910327240468ef3110136be2a0872b22a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3184072806304114ade1bb803519831ebc6608138a56b0a5417652b38d761a82958c4af0b694abe021815682c7183c0b152ad8bda179c0d8861e976b2ed407b8dcf076617cc2f88dd503f24722955c27b0dd147ae2de91eb24cd4aa606d831ea54f0f7461e831f01b6317a767c22f0f3e0d222dacecf0b694a962eb8d3487c70f941f18068a5471454034529fa53e17a2950c56918d24a7e2f3816909e601a294ec5711201335e2198cd706094a6e1c58389007d4a663cc8c469e270f7c78952978d9e4a561c487bea5270dec1789176a5234a4452f835d14b54a461ba836315654a3e537837515e144fe324913f0c7d401e0179006a1930b5c864528d8f961f1c945c7111ea93e4e34f8f930d454a262b38569163d4a1e63f87cea50b1de4321528386921082940c3d507a601a293fc7cf24fb0f841ef8068a4f71f2c3e383e118fd49e63f09120a4ef10341a2527589422bf246fc28b11bd470e14391c284270d641098d78a32b034c2c4405780ae46528b2c05722c945de02b9176a307015c8c1512180ae4482180c0570601002602b80089eaf015c7ab4f5580ae3d527a7c0571e9d31fe02b8c7ea1c7015c8714f3f80ae3cfa609c05718253cce02b8f329e2f015c78b444d80ae113220ec05708392fb602b8bec9e1b015c7864e9f80ae3a7a747c0571d1d39e602b8e789b7b015c6de4d2180ae3482005c05700151c3e02b870e974f015c5d34cc580ae331273dc0571cf5317e02b8c5e97c3015c5f04bd180ae2f42389c0570e252ece02b8bb2807f015c01f404180ae01025f1c05717c501a602b80689723015c5c8498f80ae263a939c3050612196c0bf8507104149c60fc865905160c12937c6b30e7612c4350526d80ae295400580310d4136ce1c38db2a4d7037c0c691750f261622934c3690f51499e2de87a69c1f171c7075265853608327d4c3871f51498e1b39128a4c30a74191525f944a207a92ec0570406452c339851522ed496e2e987a6a4b31004579524f8b52047a926c78b208149262b78118a2f3015c8bc5243853e0a741924f3181b60e3c7984e518c5e42d4728523180ae2e44373476380ae0f841ef83af00d213cc2f542d18ec60b42673c0570f3e0d243518ce70d3d48be05281189e3306dc78c48a386a6086c0fb865b124224ac5fb8b9510fe225433f8681065a0cc430d8243060a0c24291819f0506109c0bf88291145482e1618232a407019c10651fb8b8234ca8ecc7d91b8a19fa8eac4010fb1473659d91c78ae2256a8ddc5fd1c2946ce02b800b09b546661ee8ad2a3031bac37282bf04f5431e16a90c6a2df015c00588bea2d71ba415e827aa1df015c87787c6a283015c2068ae11b7a2b6a89ec0570fbe36f26dcc7971b7144c649a88310b8217f4699400f87361fa400750ab8cee13ac01e820682c7015c279806902c617a2605c6bb1815428e08a834c9ca706b472950858316077a837c603170d412e0db904aa0bb1aa434f50598ba611f4262504b835e17a2811c1690785406e25785ac99071b34641500d86c62a527edc54508f613127e9c81d23a620a27dec1dd0c8d3ece0db86449f63044c03f4f618a4e41727aec10500fd3d4e02b863903b633143c14eef8382429a768c53500f53aee0b880809d5f11f473bc4a11cf9397e56b81f714f5394e05681729c3f11f42e68e1e9c73015c005802c9c6f0424074815a9c6b179c716c5270a16158a70bc5d12331383611583449bab031c1b38eae83cb078c0f2818b007a055a6c6c18f07f1361e1c482349ab716e4250847d0a92428c6994bb7976e2efa6a9c0570016256a67ec4e709d2144424a4ce783662f8a66fc03d04e1320e01e826e983f0b0c52a4c01822e16c252ac0571d7529461b5901a9493172452449c986b6397a3a2c2f913911a9602b818700d11a8635286a08e871d0c0448744949b0d948a04765802a1d92524c35922dd2916014916a9483009c7d94a3d8ba6361a51ac2f7227928c61b691ba87670d541d941cb8122072a516c9b51f7928a62e09022944b0d9473b4a218e1a383250ec5cd1f61286629c8f52942b1e7480649c98f423b42457c3811b19199615d827a863714bc25c42118cca3f3a0f7c0ad22610276327893e8137015c00589008133015c0058964812f339c03e408d815a0c6a03ec0570016282203dc05719bd01e658e88a51659016e103867480af354c51482111482015c516805b0d861afc2128f611c69016e514807d00f601e4046905b012e016c1b4836714a23f4c50a405b8132294404b879b00b50266641809d1aa628f42e78a55042229040f7809b149a300433787ab12ae334404c409b9aa628f42e7807d00f601e4046905b0136319c3a68a5514520f1c6a987a5084a0e9202dc097144a0bdc02d409d9aa628a403e807b00f2023482d87a5013629542128211148207bc338809d18020c141e383a58fee1f2a04ec07d00f601e4046905b0422290402b8a2d03de19cc2458a31012e11b46a98a3d1126334462b8957013a29447e98a150ba2352a04ec2111482015c51681ef0ce6122c7778a308137084452081ef1439026603e807b00f2023482d8211148207ac33689c8812f28645288057145a027404b84e9013212cc8ec4099943208445208057145a307c04e809709d611b451a8a21145201f403d8079011a416c1a88a511aa6) (ReplayFast.packedGroup 6 0x15a41058ce908da0224162840f057a105c9b98981010224cc3c4879102e213cc86083c309a613748ca91790b1248bc06b8c0700d2187c1ef913f27a21b3c9a853d18fe21b349a8532fa79a4dfc1058bc918d2020404183af265d4f3e1ae87a8a79b082c67483f51a7a256c9bc86eb27970eb43e74a198d921adc3a449338dca1ba43c783b90bd9082e10593cb26fe33a43319373126628648b74933a6e624cc45f53cb99d2082c3319373279606dc50c83f30912354c9b1841ea74b15b49d253cb99d2082c331937307f60fcc26986c709121b0c35f8a1112663ab401688e112a600342da896712b616f478d9363078e3d544b2935719623eaa499c5711266002a508c1af00fe15c42f443f3a76e4f04247420b99d228449bf820b07e61f3c3e38443083d0fce1058ce914224dfc2b4895b00160fcc84d4f6580ca1242220c5690bd20fce9b58588841733a4508937f0ad2022415e82b726e63d9486087890f2213cc04084d309ba46542c4936b01b2029406b8c69180e01a430f93cb0d9e082c1508441227e1f741f944418fd611029e5c5690b12029406c80b905822b843e79363078e0d2c1a493c9869e2b7c9b6c7a912ae33441838a96a2d72afc1b18a6a94230fd49b68f6514224e442f38539092a019c8b54a1187ea28442f684950f1e4f0603391809ecb0b147b2916a99d333a456d8b5f0f9e0ebc1ef83e1262201a424493c0a78f25b465a8dd0a78b2f249d685e6a787002c2988d3ca7834edc9dfc93f1a7b15c469e4de585ea37929dec5bd1d5901f63a3807ca7774e5457c85c716194ee62e385bd15f14ede286848ea76b2b643928adca7670f8c19153b19eda1ea21f9c0d901ae0fcc1508068a75f035405b533f80022612684cad11a122972674cce9267e2b6a9d6c0831cdd4eae1788320a753397c54b53a58c2a1e840058d14a7431e842d88c47022a00c29a0c0ad02354ce61c9831e99d30fd49b68adb26822d7c99c87c719d21f743ef93a099d32b6c1fa8b5f26824e9467493390f8e4db43fb93a78c1a4e629d2cadb07ea2d7c99c87c726824db43f187e127434e8421053a39a2227e45828b5323f62c9a9d0c3f5274215b42b88d66a74317b40b88d670f4234529cfc00b00194e762e68b20a73700b48c25399801624fa9a0cadb07ea4e2c9a053979fce24f25bdcb7b158e0d4457a4b7b96da2dea9cad2670ba62bea9c9c7b10f294e3e1788d04887f1f8c9c7843f0f994e462b880829423002c508849488831104324538f8fc61e0a9c6c1891ca54dae053936aa71715c404053898b66187a9c3cb1d1ba22d1a9c2cb1d24ce2cb29c1cb050ba62c5a9c0d267162d0fde032806707ed4cfe99f9310a6ff06dc0d78c68a6fb1fd43de537ba5221ea29bcc78f0f9e0ebc2f6537795061fcc573537595be2b3c1328a5ca6e70b1415e86e6a6e34d6c56f536f8fda1e0a9b6c1b7035e17aa9b5c18702e52dd65ba8b09165617045a253698ada1e842d6401b80361e9a9b3c15702b2062c074536596322aac6a58a70a6c72f443e7536187c64d7e1bc831ca6bb07dc546535b9ed61ea29acc38f22e94d5e7b687aea6ab258440889f915e22aa45c18a6ea6a70e5418e535196a2283c5298b5915262b244518aaea69f2cb42fe8b46a6874d0c591534d967e17f4592534b965217f45a1534996aa12845835347965617f45a24b6b96d62d3a9a2c7cf0f8e0f5c3fb53438bfa2cf29a0c5ed267f0ebc3e78b5ea67b0c74191839301c94cee99d933d14c61714588533d8b7216fc534533b96422c342e88a64a67317ac1d787cea66f0f8403449b7936e1c9404e8900a66b0bcc83a53338f3a16ca998c169031e0f0a996c0b5065916ae0b487990ada17a430b85ab0016254c996932f8f9e354a996c00b00560f1c8bc818d031e416c2c481531d5a099480e532b84f21e242b6806509e64cac3728b910bda05bc6a9532b84ee15b430a929ea65301a42798d20a64f0bcc37386fd198a408e8bc9022a64b06cc0d683c4a6470b042105321835a02b4090531f83ee0d941234fbd8fda3ef298ec6bf19e94c6e17d83c4a633080c1c68324a23b1e3c32585b3223a16c2888c7ed22214c5e2888648a62b0b742098464a6270ba435a826e999f0bcc66753118ad2426c73785eca61f15a43e587c70e0231fc0c4818f213617b4737858ca61b1cdc39c8e38a6171e248608d20a55301a41f192a8a613157432353078f220c8211fc37305ae08fa982c1ff06494c0e0e381c921794c0640b8036a5ff037c82a4eef9dde10e211fc5d9047e35c297ec6a70d42192c36d52fb8c961abc34f4fab86e63eaa959c4b325654be61fa84e4a5ef041c1d452f585f20c4a979c1b105ee0f1478c829104f94bc617c800b0462428a977c02f06994bb61e5843aa5cf4b9c1e252eb821e4ba61c18342a5cf0aec1a652e5910e231a971c22b06994b861158342a5bf175c2e98a6096ff192c5bf52dd881a0efa96dcbd10f994b6608a802ca5af062c0f0528b8f8e4a2c88652d5882a01ec1788379082638e41a452d38e821cfc71c52d18f0a1df414c82ea90c7218c41052cf990e0922966c2f106f63a92965c4b5001600c2964c00b12cd4b1e178837b1d9d4b161188f0d0b6d4b0e414881500754b06137826d052a0bba95fc2f106f6383295ec069257712342c252b980ca062c2b0864098c3)) (q (ReplayFast.packedGroup 6 0x2ca9c4c569271151fe5ac8b6315262bdc564947d8e4a396a987d43b23090fce0b9866315c20fcc2b4930f27261624a3dc0a906250fce0b986c30cc60fcc56d547994ee372c54a54778ad250949888e6f28eb021c9b54dfba87e2eec6fd539d85e20dfc4f84e718b7239c27cccf9915f64e74586547386460c741cb80e49c9f1e4c2f6907f1c9d51c63d483731cf138865ac8b2d16c62d1c7108b0a9cf32a0c9338a80973f15b4568417395b62b7c73c81730d5e1aa457087c70f9e2e7c33194710fee4d8c1f4850d230151c63e783c70f8e1f941f98569091a3d5497a8f6d15ba1ea44b0881128e229ea97ac79f25ea1e52a38cacb156210047d54e7982e62b843e387cf173e198c73c86c107e6123456f85690f8e1f3c5e887f7177612e4a268f5528df2b3456c8add152e2b2c5688725283249a273cc7c70f9e2e7c33586630db21d9c79e86e7276e0a4473c818f1fa12e7e1e3846d09a6122c35686c709121afc7aa8bd10fee513456f8623159e2b745cf872515b12e7e56e8f6d0f5225844088955187225747128957188629ec5688a97159616f46748d4b1b6e0b5c4c39149087647940e68b9f0be951b62b6860b0bcd50666198cfaa237506488d85cb15f551ae52a8e39068551a62b892eea8cf02b401654658f1641faa2fc1b528bd518e55e85fd157151862008acaa8bf06b42f5545d8c1e17ac0d28644a8b703742c44bbb89ea2eeaa2cc02d005e017a91fc4f5247d515e56a85fd15a13fde7fb8af2a8ab0bc41bd831ca8a71c9400654518c4a1d7aa27c35708815136305856d0bd24e342da544b9e86179aa24c60f02da17a2a23c4f50c1a179aa22c6e701021d22a21cb271b2a29ba977c7930f164bbaa14c75f050a1d5aa0bca6315023e9457253dfa7be2cac58d85bf14e54f7e9ef8b0d0b96298a8e0caef23822a2a611cc2313194f2658a8b0d162247ec57c49bb831e26ea9e0c06302ce020413d5375818e006a9b6cf8114754d069ba8a96a29f472c32b86f310c7218c0fd4db78036060470c417382e615a424a806707ea34263c7918115b505ce5708db702e6021c83f8e6f09e643043e78bd109ba1f1c3fb860f229e17a25eac22312cb03f4522444197aa1ea20b9cae11b6e082c56d81731a121f3c2208301078e18347e880b9284a063c27990c100d23d5426f829705360a449a086d3278248c4a1d87890f22475c56f8965232a4a449b653c1983e4f2413353419a122b6c0b984411fa25094279860d2851342656d817315c236dc105849509260fd49e0806500ce137c2f385ed284a1b4c7278e530bf2183430591810f121f1c18093410c76054c56f8d0912aa4dea684cd111a122ac20b9cadb15c236dc0b986d109a6505c24394418f8e4d8c3fb496592ca258c487926906ba2f52a1dc0a50059505e1fa943b0bcd05ce56d8db708964f040b986db0882134ca0b861ea87f1b9415f86eaa85345bc32787410dce09d4a148588a87b0d5c1b78a5aa87712541fa806500ce17b483f8e5323021e242d98f430c3e50e6374808904f550de58e8aaf1a9629d2a11d4230b1150d60428748a81b0be403f41738d76112c32790c10922503437285ed00ca1d040d88172a82f193c225879d2806308430b8e3925a61b9c35382750cc94f06327849507ea4f029a0d41704560d141a68387268150ce0ff831c9b6f2b6c57093711b6e4fec366850d09264e26a128fd0a6e31e3c2b4833f07ea3cf26dbcadb1b6e1acc269820b15c20cfc38987cf0ece1f849c484871fa23d54a129423031e0fc427a829124621e243c8942f0c3e359c04281b501a608d41a6937128632b2c2008ab0a71312541fa806500ce179c2f6907f0dca4aac7a480ad0f1202249c4542f8b66029468a542d82da31a49ecc1b527b105b60b6807ea857396c86c52f7869a0d1497b802ca85301a413d80d70101509e96c9412a84b179ca0d85ec9b6f430436b87351b6d508e2f48441014e01faa10cb2d16b234cc585541f8f261e2c1a6834506fa410aa0ed3111fa2506e0d8936aa83329942e38a60a82f002c0168a55069950563d087451a29504e3d085b2a5c71e849715411968a29cc2e88b1aa2172db45bd8a9493eb056c4fa910b02ad503e26e863ea81b43042f3540b83ee2aba0b9c00b02e550265ad872516a514ee306853aa80f106420b8d52a7ef15a494c879927ee16caa02c2f70f361e5290bc41705ee485aa01c79d0b59500655f835715494ffe17b8e1ca7fb09dc37553fb8d821b3424853f9964e17f45a053f78c2a38e29fac79d0f2a4fce17d8d14a7e32d4c546906115854fbe0f785b4a7db38e498684f50dd14fae5968aaf15923ca453a532f85e64cba9f4d37304ee1b9c37584f50e910ee61dc85eea7cf0d848304be18fbe2f829f2c78d05ea34529f1c37b27554f8656880f714b94d861789360a7bf175c2de8a64a7bb0df418e497d92fa15ea9edc37d27554dc69b88ad11562297456f895506c636aa9ecc0b700fd4f5e5a385c316594f563ef8f8aa7a31f7c7f750ad963a2cb45b28ce98b7a3862105cce9041642b433193d127a73c6c1ef83e1075a01a428686eaa7a333a4856866326e6082c9e881b727a54f4610593cd9792256a997d179064542b610593cd0ad24cbc3e783df07c20ebc8568068a65f4f349bf820b265e4f449e9d3c312b54f4699793cd26fe) (ReplayFast.packedGroup 6 0x47165ae910b0f52255468883a387462c12897d17907792de6563840115e928669ca87a68f631e9c6e885ab8ba62bfa1d1cb53164e4e0c699420b96f20d741b08a7c82e744bc0b9820b278a082c1d1912f02e63f5469e85ab0f8e1ec43ee83ec8cc744c467d45ab96be082e0b9949514320e8c897817304160f841ef87c700d21ec43ee850d1a7a0fb668a8d66841716ac50c81731a12198c1058173074644bc1f6850d0a62179472b83f521824a0435b8589288a063c8ab87948cc7082c0b983a3225e0fb433186ab0d862eeca4f93b7288a14342f28cef250252848ab45ab94320e8c89781730d7a1b2486084930bda0ed43748767001216aa50cc3a3225e05cc10591c50f9e4fec5e485e7253e0204041827719921d2450c86ab21814fee10594a702e50eee37583bb0f2947163e785ab87461af40b986c929050e8ea4983a3225e05cc10594990b564714a558e571a7a17b40408083076a1d2437451c5841605cca499499238a395ca5651c5a92644bc5dd83a30b56082c0b994990f9e528a2d5c173292644bca5485ab27f6143469e85ed076a1ba43b387c712b516aea54820b02e6524ca4c85ab225e0fb41e391c50f121e4472b8d3d12a6243c017802d11c223a41a681f7285b26bc4b14e578f22179472b51c588da527c28683f524fa527c2f2948f078a09dc13c806907aa063c8e2942d278552a60b994a927f61434a56cd3d0f9e256aa54c3a30b561b5c2699499292644bc0b983ed04161f3c2368d090a1a17941fa83bf078216243c682fb04ee50bc6b391c500d2076c85c45aba932524c1d1912f02e6082c3318bbb0b561b04a5494aba93e143493e949ba93e17945dd9445078a09dc13c8069031e256ca4d93c2a88b0bec1d89444a9533c6ca51d4a307e516aea4c949302e6082c2d58f1b294f3424a51c5e5291e0efa2d5c6632932524c8978173041616ac35f949f0a1a4edc93e948f294552960c780b6a947527c2f283c504ee01a4a50c18f0b11527e2f6949d876a1baa2d5c6632932524c1d1912f02e6082c36c84dd091249f45dd83f30bca2eeca46878d078a09dc13c806907aa16ac0c6818f0fe219246b3861f293706d405b51c592a6243c47488e1276207dc8e25499a92605cca4ad4952799521ea438b16a92f2b0c2008af0a92744bc0b993c51faa4efaa45c02d005e0d3c1ab834312c54abe0b783c487474abc1d1864f225e05cc1f6820b2926525c9ec948b0d76124c1898794a92f193c3c6868b0f9e3c4c37283e10a1a01a2a45c46d27b2254c48788e111d207dc1b6948aa92b44bc0b99371253d524e95783a302e6193c897820b279a52343c6868b1a121b9c28683f50bca09dc0348589031e0efaa46c95b27b30bec3ca43a3a25e4abc0b989810c9e4ffc35686af00861aa422583ed27b23c6c3e3934507ae0f1c1ef83e107464a7c03485f90c76182c307848d2786416c86c92c9236a3ab41d98906a7b344bc95781731302112c105948d1a1214342f294910f1a0efc1e2829100d2063c9ec8d52a92333bca47c2fb12b552369e68172a917337432d52af82e64abc9888171127d522629a85390d4d4abe957817307ea4efaa43c26514dd4abe0b992af262212340b4806916be4dc61ef87cea55f1ab4357804302e644bc33193ff0d520fb424793b700ca34f42f380e90bf24abc3ca879d16be1f1c3e793450fca18ec1e383a302b6241c756890f12ce0ecc4b152af8f1a01f2897c3ed041611b43c7878b0f2615a42b8912f255e4dc424983f50d9e5224a1f890f005e00b447480211112020c03f929d11c20d34a435489a6e215a424a83ed225e124c36784df00ca0fd495785710ada1e4c3c58173041611b45af8ec10f8e1edc3ee948b28be5222a45c0e903c6056c08d9489868e2d4c5a58aa9148e280c54688a31585521e45190d8a6e315a489792af0ae21e3c35e86c3276e19ac89785690ada4abc36186bd08da2d7c3e387dd1f322c145a98b2716823e8ca048ffaa55f1aac35b8492a25f15c495791c7225e4dc449f512fa25e15a495783f50ae21e3c3358571127d502ea058a92a25f15a495784930ae21e4c3c5817307da082c35d91c70f9e0f1c1eb88e112a6243c01788e925ee07dc4d7912e80fb0204041807f00f9496692c8ac4a90b2bbc2008ac0a55f15c4a42895b0ad20fb42b886ad091e019407486af0ada1e4c3c58173041611b43e783d712a63ab4487802f123a00b44b392f70b76006c1d180c7255e241aa42d1c70ad252149db85710f1e05cca4392790cd624faa43c1730f9e0f5c2b483ed0ae25214247806501d215b42368b6912a600ac756890f005a01fc00d80c703c6054c483548582e6122493f91c6a9074304684548185e60f449ac43ed87da15a42c480d902e630f44ad543996ba2bc43f98a8ca84705bc30785eaa82b4e2c13e43ed82e6082c1f68c3d1a1334f44ad466b81060fce372943f0e910fb6179850d07ea45e433583bd1bf24cbc0b886a504ee4eb20b9c20b08da05cc1f98ae10f8e1f3c3d887b70fba1f7c1f68e97092a12442b48fd10d9e1adca1294230a62342454b89df14462b5c53d8ad911462ac2684d4150c3e50340da918487db2b843e78f550a1a4e2457083f302e61f3c1f78f550a1a393c1f687c70f6e124c3678d09284a27c27a0c0891e813d262f385ed20fe3d0c7a4861f2872))) (q (q (ReplayFast.packedGroup 6 0x1f3c05c892ca9db03241e5830ca9d70694a74c18503bd539e3f6855d0c1618faa37c56918d2157487092850ede06940c2817303be138c0a48586a5bf4b7c53185df15f14d5e56685d3159d39e61b9837514ad198606c91da875753a478d425f87562b7c333866129ce1c04326867503d639e41d594eb0d8e080c100826104be46042798f1b0f8e4d8c03483c70fee063c0c6935723b622fc9a0810702a14d5e279806903120f1c1a593570ae217a4305946ea9d7199c33094e70e02193433a83ab0e021f3c14d820729d30a6c380864d1eaa13cc8c054e787562b6aa72cae524ce2b9aa71cb5b16823e8c3ab4c81a8da2d121d5c66107561c0463f816907c23204a6fc2f32299320633083ab18fe0f840b48e790e021c5c37794df0d8e320417b9217a42e0efa640cb5d16a650245ad8b0515522b0c1ab87a922a625742a48bb113f233ec6408b26a9bf19841d58c7f02d239e438086ef16ba5024a6f89831eda1ea44ae8e2515e22d6c6c88a8ca9bf50249ad895d17622a345618dcb16a539e633086670e160eac73c94df0c9a19d410291811e3613cc7aa54e18bfa2b9aa6fc6610e160eac56d4e798cc21c2c1d5866715b61c2c32686751cf21f1aa6ec56d0c1616baa6dc0f114893c5e101864d1e2e19d2a6cc1070059535e59492671631535658a926716494e065b48b7d194145de9c08b268cd319a4381917696fb15a45be54d385b21d7aa68ca9b06ae2ad2a4dca9d06ae2ada992c56901c2163296ec1670bd119863308ae0a5070db41bb8a58a45315a443d4e3394f60d8455846678cce05ca330c3ab0dde19849418b5f0e063cfc0b4949b25ba531471986c716ca4ec44ae8e2516b22a4c57b922916c538ce0b494c51c662d94a4d9324a98b4a048f9532596b22abc57b8b630e4a4c94934549b82d20bcc8bc946b87861b7ca3552dd87562d7c79f87050e064a0c96e86c729362d92a61d28128d61b7ca5690d107f65312a4dcb5915262b245b1872521314b765b2816925ba4a04a16946b0dbe13d4a5691b9081e354aa35d1cd0bd950b694f85eb0f264de636f83c2a5bb1bbc88587a912aa30e44ae8bb10fe205a49bc86df09ea15849fc85f925b94fe65b18b5915922bdc39291d4a5bb05a494f87930786063432292dca7e31c945b153798bda15b45b18b591616329459652dd96b22c2c5b18b470e4a4b7297bc3d305260ef296ec54922a54a0e1d586f916bd47ce17b92dca38b13e469e466ba7862f221edcb0b09422cb21d5c17307b60eac3268675187a1f1c73c904b1e360f8403484f31a7a19aa825c29b1e3539e632686c10ece274437343ab96ba4bdc1ed93451cf21b1c1d5878f07b605cc3e38c3d0f9e1f941f083df00d247cc1d79379209617a427785f90c1616149cc8417238947ce36387910f1e1e2449f8bc90bf2182c2c291c5285a475a73cc3ab25ee0f6c0b986d9268a1e443c494090f8e30f43e787e507c20f7c9d8806912aa155c61c85171cf217e42f293f10fb20fec8f94e798f1e2f242f483af1cf10eae5ae83db02e619d461e81eb25ee50249fc86c70402094412f87c7268a1f3c3f283c707c201a4a3583fb075e0eac94185f90c6e182c3ec851712da178447e858507454a0e5e48a110bd20204016878b250551ae9ab82fb0ae22f242c287950bf2182c3d18343285b03b408393df1db62c9a9abc08300fe0204487946b28594bde5ae83db187a526c3c8878907b649e438986bf0d8205cca6193570f8e1f3c3bc83e107be01a428b85e5127e4fc48f98419299547ce1e291f325ed4fc67b6949727e14d5e30a8b7526ad530e5e4893ea9472f240415357a6ae4e8c4aa549b8d824fe61ed81730cea30f4103829b0f9d434617d90d0a7474fe49d143db96be19341ed93cd247e526c9b981b71aa5526e91f83f30bc213cca4d94a2a61b441c52f4e7992a61e443c4802d120200bc470834d2132258a500c9d12986081a1edce7916be1934360817314020bcc33a8205261a3c641ed9179265213cc3b48516a5530e3c9544a018c9a0cd49298a010dd617946a981b7291e0f1273cce7916c9533e00589529cf32d7c32681731cf219d4102930d253e53362b8807ea61b193419a92531aa539e65af86bf0d8205cc9868e78a96b002c96485c7123939e63268675272a39e44e886e70e464c964ae8bb1296945b617b916ca61b193435f86c102e628042b692530dce12e42d685b50f1a4c9498643358e720cd2778d3731de1017671c805ca4a713d492952e9881a4ba29cac5690b0939e63d38e790f524e541b68a9ca997105c00554458e6219f22d5d4450b9e16aaa64cdf907860af413e54c785360fe2a62c9631202254c9f388e0a9870a6c1e054c1872227c2a53ca0b149e2d5c54894a7169d52fe588854915f152f68bc82f328e552ee3cc85aca9732a0410d8ab6a96f1a0c2508b048a77155429d512fa65e0bcc147912ea96b2cb45858cfb16b152ce58285d9168152c6018802d0b6952be2fe8b26974b17f45d254ada5020f02a55ce27123152a615f82bb133d529e4518ac6a92b525455751358f3644d2a50c5390e8d52661798794a92b2c2c58e8a9316a22d1c5288a74a9270bcc1e8839129070ef4159845ea50b4a1432047b18f4e1ec4a22caf90bb22c426a7cab71a9e298a83bc79f20ed4fee54c840115294f1654e81f71501) (ReplayFast.packedGroup 6 0x3fa67aa87ce82eb097c5a88a93017a05d47f48a2f14763d4c66d8dd09fd32c7487f817504be3ba436b8ae122724e1c57b85cf12ae331c62194ff1ede3fa41a7836106da2b2455791ad00ce08245f74fe992ae3344663874d261a3fa4830530d938a2abca058ddf24e24e5a830d10f235a0fec8308ac8a1ff05d405e825f1dd21b5c3f9895712be331c48d94ff1ea62c743f9895d17625464a858957198e33dc4af891b18860dcc3a6913924e62abc2e7900b1ede1daca8a8fe98dfa3ef627985590a2d3d4e9b68a2f0b9e28ea3b5c9551872258440887d929f61cbc7f4417584be3ba436b855d127205d41b9836106da0ddc3b5860f0c1a3d4a3b5cfbd12ba2ec42ae893915ee1dac5574fbd8aba24e47de930c82eb3ba412f86d70aba24e40ba860f0c1a294c87f8f52a21f0f8c1799377171d3d4e5708af71aa61fb4940873905c2103c7a98462a1ff1d3458e87a912ba2ec4a858957198e33dc57092731aa62abc13c917905e654541de9061082e2b220bac25f0f522584408895d190e3ba436b80bd26c205d458e87a912ba2ec4a858957198e33dc2ae893915ee1dac8878aaf0e4643faa73c3bf26ef0ef40b49510a6c3157449c93612a1105d658e87a912ba2ec4a858957198e33dc2ae89390e9a4ddc0ba94faa6ef1ea44aa8c3912ba2ec4a8c950b12ae331c67b896110223444621855d12721d349398aaf2a2a1f64830872f159253dc59690ad221216f48f183cf103e10d40ca8b8682eb54549398aae817b097c77486d70bf2541c05e950302ea4d342b68ad9042b4a7c13b83df21a224020bac5f92a0605d454385fd150615b453d929f04ee0f7c86888e082eb540c0ba82150f5105d61b9836106ee1c4c0ba4215aa0608549bb93ed8e262b929bbcb110bfa2c342b6895d176217e49bb856d0df617e43e89061159e19f455b82f7253e09dc24b87a107be3c4c1e185b7082e06bc9f6537787f610045678ab705ee48ce789929e938f257c48d8957198e07242ee92330c6a13fc32b421592c2204437d82150122024c3898a271b0a10ea10ac95d17625464a858957198e540c37d84c10e9a08540fa865b08ee271c9bb85fd0c02180c41688cf0952545a9bbc71315d5271e4ab8cc7138e25745d8950b19ee25844088c87188649cc46f94f926ee2a8a10ad5030982085489c5377987a2b5205ec0bd16b124e637e81732a1d02f654985f926ee02f43d387a916d20d841bb89391ba2539a05ed3772a0e17e412f86d7017a0d841bb934f1592419453a54e78bf22c4455b8a630bfa41945864939957a419453441758bf22bac5598a5f0bfa419457340bd92ba2ec4a8c950b12ae331c67b895f197e321c6688c4309821d34a738a53269e2c7457b8b470c02180c2e782151052013c02989c703ea0a1440a865b0496090c23b8039041e086c49c817515922abc05e87a105e20de42be83490c4e54360768136a9ef15b43d0902b8b620454a58421592ba2ec4a8c950b12ae331c67b8c430bfa1804301902b042a20b2a73c95d17625464a858957198e33dc4b08811190e310c2608a53163a2d1c30094f90fa253ec862902aa6ef17e412f86d70aba539c3f987a906c20ddc98687ed0c7d4c36572930d24ce4dda7dec55d0fda443c7de86470e6e1ce40ea901ca9cf097c36b855d2a0e17e4774895712ba25846638c8717622044a7f94e72a1e5434a8c876b15ee54541b994f68ed71fb41f1910f0e461dac39b87391b96354c56481d51ad1546610c87310cfd54561fd8ae105e645e41de83bf04ee08243528322a9ef25745d8950b12ae331c67b89611022310c2fc94fb2a2a5464a7b8ac8aa2b2cb43029514aa3317e49b484972a2f1f4433e5515963a2cb485686070b7a478c41554fb92c220444ab8cc729f542b658e847f215a544e2848656aa1b15749b0837306ee289c7de8a12a6c3024c0479009049207ac10d8a1f05e254349b08a26aa1b024c048950d08714c369868ab2a21f15743f695130dfe443aa89c06903b6190a8d6c3e305e210348d683bd2a2309dc034550f8dfa5402a86c09301220fec21d8a23078e0efc0b88888a9cf25745d8950b12ae331c67b8c8719a21d34a848aaf163a502c1b690ff24e628c430d865b0e5e2bdc28394e71272181c596550b8052009c340550994360db487255078bf2097c7748b512a064d0ca82c56d15ae4a7c13b83df21a223a2a81c7e1067d54062798516842b233c10a4ee99dd22d7c946876f187a2b6aa7fc46d1bb205ca7f4c81f079e3fa45c354fd851e0822a7dc8df138d53e61b986030c021f5c20190c5205620b44e381f5050a0a2c40c824b13aa00e2a7bc955172a25745d8821b0d020ccc24b80ed0b6940ae301902a842b001410a84a90d0153d62eb8136a9e73f240e38634a5171f8494554ef8a2a05ca984c7ed03ba4c22774c25f0e9a2d7c5238a0313722d2c5a98aa9151a28c40fb836d0dde1ea40b9895719a253bc58b927315e21f8c7748adaa72f0db437a893b104a032418450ff83ee0db43d48957198e196c23b895d1762334451890c524e243fa939c1f706da1ea44ab8cc70cb628c4283895d1762321c30d896110223344939872f1272101446f939692730db4414893924e21bd2a78c3cb086949ce0fb836d0f52255c663865b08ee25745d88cd11462431451290ffa4e643fc18454efa3b6)) (q (ReplayFast.packedGroup 6 0xb945538b3f0bb21e9c4ab895f198e310c48d843f162a1c4c3e78aef23b60f1c1b485778172110221fca1d11750ec637d8173272a1b3411c874d076226545119357159a2b3c3d3847d147a255c6db8e19198e15dc69c43b185ca16ac3d8895712ba25544af8961198e310c6688bb11872344448d88112a164db41d893c90c2e10fc2798d3d1d5910fe75693c304f249f486843b185ca44e467b874d1ede22ec21f87d907f60ec43b3833e87631bec1d8893320c110fe391872f0e6210fc499c4f31a7a247221fc6fb076230f43a69061126613d42af843f189922ee6c78d3917e617cc45d4c4d836e2a6ca88891d15c649c47f393c3103e105c4418b87156a0b6c6a643b18f221b9c1d887ce85cb1bec3f0893924fa1f3210ac16d298602f4366825f26d608545a48b011626174c3d389551a2234cca828b22842b0b9456c929d04290b96366936b0e9a540c2d587a712ae25544af8cc71a22246c67b936d22720b945668acf08fa34e451e8a1d2a410b96366936b2a0616ac1728bc90ada259c699891c82db530c626816d2a064d1a0b6cc4d298617e437d80bd0d9a15b42f485e709e613d418d833f0ece05b4a67895302ce02b403485b704ea45a2626c25f298602f4a8d951d268624e4626551d8bf25412a8dc5f926d61bec0b986cd2a365474a8f536b8df605cc2b48c690bce1f3c8ed84f30d4a05b41ef936aaa3f1b3437d81732a36547ca81934caa3f1e9c4ae8bb111b2255c6218cc70d9a1d3467b95032a3e545c3e8913919f62c3423e8a3d1a723dbca90cdb71175547e57d85fd15fd5476a818b74aa3715b42c285f92a361e9c4ab8c43198e15b43a68cf705ca2b345678a2308fa28f46c78d391b6e15de28488ba85cb1bec94f83df05ca09dc2bb90d11d59546e2b695030b0a16aaa61cb5f29862b8291cc7a1247154569cb895a9a1313cc68454c3a986097c05e86cd0ad254549ca5517812a023c51984a1099954560b990c122c23312a88ca9b06d25344571950f85ee1034a84d28129cd530ea618b648a3f148c28f90589273156c49c54c384be02f4366874d138a294c5a88b0b163a530c2e9847d147a1e9c14489571886363c6db8509127905d637f8174aa0f0f640ff82f3063953ee9138224a9872c2c58e94c30ba6332a728ce5115c134fe0f58d3ea9f300dc26754f7873207742334e5da9624f940688e5ca9872c2c69c8b1ca94f05a4a16818d0c8951be7de84f30dd5408e0b485ee9f7b0bcc81180689ca317e49e64577854243440f58a3d123905d61ec82e504ee07fc15040bd817a05d4a3786fb16b90ee67aa87ca82eb02f45ae946f02e602f412f86d71f7a05d43e791db031e01a41ef8ade82eb51bc38980bd15be097c36b80bd28de05d40b98fbd09821d347f48aad077249e45a2857705ee41840db8417299e13d439b8932877302f4a37825f0dae05cc7de8fe9155a05d4260874d2a062d142bb82f720c20ee420b84190f1e494ca674577952243345a781f715ea2c6c5ab8a4f13822b1c5bc94a70436396c80b847f0e5e226444f8cd112360c2451285790aee39420bac5f92a064d1c2b68adf253e0f7c13b8174a8df02f45b253ed818a04da1dcc419082e533c27a873707721ba29cbc17105f62f2464283c5250b185c13c800a9aff015440f88eb1afd49ce39784a70cf935fe5c3854d1afd3ba611a834297af1e841a24771881e1044a6741858832105ca674175a1a2254a05ec17504be1b5c77480bd030a313412f8b5102eb3ba405e856902ea1bec3b5c1730b0905d612f86d71dd202f40c2874d02ea49cc3b78771198a4a145ac825f26ee1bbc9f693970ed64ec45eb94fea7db2a5c5188a7aa72f05a41ea91f329854dde2b4936181c21622942c64903163f42939cba5017947f63d0923a9b5300e41254da58bba284a3b5d139138a294c5498af70fe625745d895190ed62abca058da88ed72a4c57b87f312c220444af891b06e6294c50789c505fe54545be8a751b4a07242ee907b086a060c3b551ad85e645e4a734ba582e64e520bac25f0dae3ba405e8175030b1bf42798559090e145a0bacee9017a17e42b481750dfe31a4352858882eb097c36b80bd0bf205d40b9818515c1262604880930871161e2fc934f26d22b220c2c5f923fa42cc5d2896682eb15a463490e1250a1dbc3f68185034a05cca3781df0b0e034c01840bd9dd2097c36b874d017a290c4da8a8b16922c545ac86fb02e63ef4a818b3f1ba2173c4ab8c4319a23dbc9398aa703ee0db45188c6705164e5a05ec0bd04be3ba436b81750df605cc7de8989189b2b5c543d27d1899262637d81731f7a540c8d68a81150e37442e7895718863dbc9398a7713121c4c53e5337801623824c4cdd112be246c4ab8cd1198e173c50b89d313121bec3a6900b06d249c4412893b0dea195c32c87650182361418351adaa061bec0b98fbd0e9a46b451789a124e62a749e293ed1b5328c41b987f312ae331c6688305144a36a432d52738df63fa28d6d1390df61d346e885cf12ae257c6638c4319a2246c7b78f53235a49ca986c51b0cf949ce3a68fe9261a33dc7b68a9924e207dc9cb8a30a35b37444ae8bb12a32542c2e7895718863dbc6638cf712be246c1b9927320161dac1fd840123593ef637d8fbca61b1f8c96d51ad9fd22a5c54a90ff85ee4186a738f13266d) (ReplayFast.packedGroup 6 0x362a951c4ef097d3f1e3e786ef26d207fc9518fc6a6d30c748b4c2f315b53f1e0f581ff0cb201a44908bc10aae2fdc4ae84e329ae3f1ca6a514f972205cc856d0ad0f9d45061c980db03b23c9a856d0ef1eaa1f14822c5572a01397672e87cea00f0bcc79dc3dd187a397699c80db17212f5e02f825f017a1b443698bd700be02f46a8c7f721de322c56d4bd78ada182c2f48bd70c1648a49ca84d317cf53749b481ee97af15b430593e50bd251b45eb8be71cba35449bd81ef12ba53745d8849719e62d4a6a8c6511aa139762b6860b0bd251b42798fe91722059ca584be7963229c42eb8b5b09e63d547f486ef0e1235f43528be697af15b430593e50bd251b41c98bd715b60f7461e8169063a143c0ff806897af15b430593e50bd251b42798f551cba1a9499c458785f605c486883bf057a1044335405f84be017c5a840bf80ee429c44394d280bf2f5c05f80bd04be2d94369858716c6017c9eb87a69ca32cfc2e18b2480bf255461c895d17622d645a3934f165a1c9467685c31b32017c3ec4587817a2f5c3f780bf04be2d9436886d31e76161c3d38b470bba29d26cdcb3f0bba29b22c3cd9b16c639445ac8b4714ea2abc1b7858720a13cee12f80bd0da61b445b280bf17ae1fbc6cd8aaf1e761ea41ab8ac920ca043c30a8617115e354a79dc25f017a1b4c3688b65017e2f5c3f78d9b16c63cec728cb590e4a394279dc56d0bf23ed45ac8aaf15920d5c3d4858792ba25545d88b9519e6125c2c34d9b8ada366c79d887b168e29d42ee87a712ae331ca7f85849e772d8c5ac8725270e39464aa8c390fb22d7c57083fb2a29366e6cd8b6316b20e3417f856d0b22130411c8725138a283c5298b4714ea180430185dd0f4e255c4ae8cc7188638945d894ff1fba33cc676820f1e762b24728858516393cee17887a122820d12728c5dd06c63b541119025105a013c467914f08ee12a26cdc56d007a21ec5ac85f90ada2d8c9c3895712ba331c5d894ff19e638d46cd4bd784be2d445ac80bf017a097c5b286d10da62d8c3928e5117ae1e9c3d4834f1e762cb49c285cb0ad229d443d81dd007a2abc0ac83571592401c4b6892526d5401e085803d03ba15a443d87d916be0feca238e3905ba08ac133926508b93cee305916897af2d8c392895d12aa2ec461c8d1119da1f645af8ae107f65454596805f22124e0c58e405f87f6083c076832b00be2b225bec90b0be916be2b8900682330d5c19740bf817a097c5b286d10da642b405f8b5116b2130411c8b63138a283c5298af7168e1c9408c8aaf06d249a4730895712ba25544af820f198e33447128bb118722e5465f891b1fba33cc570849716be49c42c393f90fb20fec20284030b5e2cb42e18edb24e603b44148343102a20741c3803b216a071c09e8a748b5f15a43d093971a29161e2fc934f0b0e1f5470285b482332d1c57b81190f4e1ea49e785dd0b860d3c564904514e904665b1872515ee255c4ae8955198e2ec461c94ff19e633b45708b7d092e083c1798b5f023217e49fc87d906f60fec5eb83430cc23cea08cc2f30ad24a84033950707b209dc8d6837b078643440d7811927f216bc9a75045965a037c01e9044817f097c5a8825f017a1b4c3688b65215a4eec5ac8b1d270e255c4ae8955198e310c6688e25176230e45708b6319e62d1c3928fdd15ee2abc1b48e6114a6283c4e28fe724e2207405f934f165a1f649398987080620a205fc20f0e4a13042c880bf27f21f6417b87a107f6428c4ad40bf8e4a3f742e786010c0620a405f82cf28a14eee5ac91690bf22d8c57b9387168e1c944ae8955176230e46888ced15c24fe43ec820f05e60dec1fd8bd7068603b403c40bf8afa386423b84a9119a23444658807059e087c3ac87fd0de602fc40e4bd787f61004564837b17ad42b605e87f104be2d9436890ad09ba2d4457b8aaf24d24e0e4ab8cc726d753fc9ca44dd8ad248a47e8858501c2137489f50ad817a097c5b286d322d217e4305860d0c1e2d649b58b51163a2cb4933895712ba25546638cd11c4a2ec461c8cf72a1649cc5b1872521ce2bdc8568aaf1aa6261c1b482a324e23f9c415536b96ca2c74596926712ba25545d88c391a224fe4884837b01da2d8c5708ced1aa6083c20b8342a48318fc26b9368a4430da452c5169a79a2b8273dc18b031a0c7a72ec1ff0ada39726c5c5570c7d31363f187cd08ce075c62f4933892e1a023b7c7cb0ede1f3a45dc1690bda14c43b883be8ef30af41df476b8bce362c2f5427384e60ef23b3c7cb067e1f1c62f8e7b03124c448ed443fa482255a1d1d281081e118a0b6c38d03fe099a05ec16d017a2d72172c65127b102f612f816d298602f41728b4b15b61b341d1856922421dbc3b543a387461e9c2d5860b27750e8e3a685f912aa2c144af891b1a22255c6638cf7148e2c5c9c183a3147a34e43058289087d0b960b6825f169605b41728ada887f2d0450e86f5244224ec2f9882485cb530c12f80bd0d9a05b417285692186179a172c6cd0e9a2c1493c85ab0f4e255c6638cf7148e2d0458b8a3d1a720a2417285f30be224f2172c95718862c146c78b16842b205ca7c416da98605b456f86fb02e62a1ca8087790f8d05b60b694c3017a097c10a82e515ae2a1c1d8c4f31a7a23a2172c6cd07622c0c56c89b514861bec0b9874d187a)))) (q (q (q (ReplayFast.packedGroup 6 0xaec11b40a388fe331c32c81f90eca201407e80a310b222940af88fd033639464b687d8874b0e9402f885516ae394486a8b9103ae1c2402b86ef1656097c05e86d30da230249a38b610e4a0e6401e815b02b202e406e818716362da47208adf0ff6125ca16846d09c614ac885c1b50c3d435612f80bd0da61b4402f8c09268a2b7a728c25f017a1b4c368805f074a30241cc803d0ada442c12f80bd0da215b4369805f074a0e6401e91ff2365215612f80bd0da61b4402f83a521aa2d4c6048b3f073200f4923934d164a39443d3895712aa257c6638d11123653fc2cd80ed0b32056424b81bb10a9491e6048399007a15b4923910b8e0e2e440eb815b02b203740c38c852215491e2b68399007a1f3c8ffc3d717a20fac27985ed284a394c0ab50d584be02f436986d100be0e9486a91ff262a4ddc3778c09073200f49b587a716d2491c9ca53778dde30241cc803d16824dac6e88b172166491e24394ff0e3a2484171829d17ee491a98ac05f074a47fc3e783d715b547fe12f80bd0da61b4402f83a5181247fc1eb8bd107d20fac02b84f302e6145c26b854f07e61e243c78f490bda394c2d951ffa1aa097c05e86d30da2017c1d28c09073200f48d986ef0e0e2e449b581d70f4e056c0ac80dd030e2da4642856d2217158c2f685e907ea47fa86ac25f017a1b4c368805f074a02cc5ad839921aa0f5c5e8805709e605cc28b854f07e61e3c3e3942508aa3c9a86ad0d518122d0c1cc803d0f9e1c1c5c881d702b6056406e818701da2c646e8895712ba25546638bb11a2253fc33e88a5092e2ca42718c850ac543566048b4315560e6401e87cf1722075c0ad815901ba03b458c8dd112aa2e5468888a5165236cc3e98119158930261cc803d0fca0774685864321aa183430791b5262a38e21d2d10b16ba442c5a980bd04be1b4c36880b322162d6c01e83a50dde2aa4578936b24d10e9605e93bb22162d4c12f80bd0da20e9436980b322162d6c01e805f15e22aa4934895712ba331c5d88c090aae49f456d43a5817a017c9bb83a4a70b2d0458b8b270bfa36044c3900b0fb2100c8535377a21646cc5a986ef017a442c5ad93850ad2465449f510b80be097c05e86d122164ddc9d687f715be263c3e353ada75a263c56f53ad82e641149c1d27d15bd4dde05e910b00be0e9402f91b317221c2456f81d902d250b40c8860d0c1e033c04094cea3671f3c02f510b80be46cc9d693830dde2e444c7818d031e3f4456c825f017a1b44369803d01664f243d493771b66442a9e4c03d26d54e0e05e938327771fdc3e3805ea70f17f48ea5383a75a46cc02f93830dde2e444c79386a707097c05e86d1275a46cc369803d0166017c0b9904524fa4e5456c938307e207640c7815b02a60d3c1c380ed26d31ea44aa8b9515962a5c9b48ab0a7074e0c39282970536255c4ae8955198e38945d88b9519ee439c6768cf3041e125c133944d070e2b2c54b8ad1156249cc2528401174604629d6d1b30166017c12f80bd0da22bcc55583690f52255c66394ff275a1fdc9dd87c6a78713cc93e53ada75a4eee4c78adca75b411493e8adca367017c05e91b307494da62008118a36702cc02f825f017a1b4436991b3229a1f3c3779369270f2b649c0938584be02f436886d3007a02cc9b593838f524ddc883910aa70303747e85377a6ee49a4a725377953a499c54f536b8e4a255c4ae8cc71c4a2ec43ab853d18114da637781d900c605dc032803d02d250b40c885f90c16183430780b901ba1f2c31b933d069e0e1c3d4895712ba25546638c4319a22ec461c8b9518122b045778aa7162a52145928df5061207e422d8a0d242a195c2828a2c98131c94a7f8c08a67b05648da8e3905ee105ca7351b395e62aac1b487a912ae331c621914d0f9e1bbc32c865703f22b740ec806302ee26f4525862302d250b40c8860b017203745948b190b7a11fc8c6857ca29b2e443e7514195de0da455345a7a69a1f62059c05f0166169c5ae91410ae2270a8a0c3e70f9e1c245c887071aa22b7a6ffc56d0b5d169e0598b5d016602f402f825f0da243bc3fb914f1e962b7a26ed0ef0fee45048a740b380be097c05e86d10da613741f3838d239e37fc2d387cf1d4602cc8a68bef15b502ce1c680b317de0c7419282f51c9e03949d690b28167098405945a787ce473c1c687cf1d46169c8a6831d05ea270a8a6c6ef03d607fc6be80690a2a4e022d3cea3007a0e342b680b327ca0c72059c56d03fe01a428985150a1e138c2f685e70b4e02cc1f64dff80be13741f391cf04be02f4369838d0f9e1bbc5c893771bfe2da46be81eb1b170f9c6c583249bff15b41c68d8b27ca34126c5c3e70f9e2e4406a89c29aa305a46fe8fbc97af0e341f3803d0f9e2e4406d81d702b5137602f80bd1aa2017c12f80bd0da21b4c5eb922909ba3f449ca80e102e6121c8a787c50e3a07fca7f9455178225749bd4bd780be2f5c12f80bd0da21b4c6c593df1bfe45341ee8adaa29b1f3c3778ea31afa07ac56d82f3267a05c48a64dff84be2f5c05e86d30da2017c6c593df229e01947f486ef1bfe01947f491b325470bd426d51b380ca3fa41f783231f8f035426d4f4b80ca3fa41f7806305e605a48308fbd285a0af4306860f2365362e1c9803d2282453c7e38f5529de3d542ab803d09c64a8c28b87c51e96) (ReplayFast.packedGroup 6 0xc2405fc6550afd02f60608764814706540e6405f90123a3a025c25f00962d2c025825f017a1b4c368805f169e028c59e8b49169a1c9411c83a51e5a29ac3d3895d12aa389461c8b950b0e2a941b784dd0a9e1bbc3838b910e12015c6d78ad702ee1bbc3ac842506de27ec51f89b102d250b4a6285f9157e47c46fa80bf0b4f0a0c14089ae8b0f43bc3fb83e70f9e1c1c2c387d907f6443c56b458787ce1f3c5c885f9268615b42f4816713850e96025825f017a1b4c368805f169e028c5a48b4d0e4a00f41d284dd0a9e2e440eb858712da32d43d387a916d636cca00458797221c2438385870fb20fec56b906102d21e4c6fe94ac8b0f17e49a1856d253e2b5a2a7c25f017a1b4c368805f00962d3c051934515ad13763fb8ad712024d121d2c05f04be02f436886d317ae1372051cb4b01462a942a78a6b06de1ea44ae89551c4a30e41d28aed0fca161c4808ad68b0f1f940b9904525b50e96535836f16922d343928ad7074a1bbc5c88709131e24043ac8169285a17e431d87d90322109c2bb454f969a2d240518aa50e4a00f46048aed24d2255461c8ad7074a1c1c5c88709131e05a40ec942d0bf2182c306860f23aa4cf41c38abe874b05cc822927e8147453c7a58ad68097012c0518b5c8167310c7e140a380962d5c05e8b61074a29cc0598aad00be169c5a2854f17221c244a9805701462c6c56f85692542161c18988ba81471c9456f85d1018e05dc3778a4f141627040b4942d23e617e4563876d16561fec6ca80a311f51db62b68c850bda1dc43b649538fee2b7c480c98f0f9521ce32c87650cad169e0258b57017a2d840598aad074a017c2d38b910e1221cc4808fd101ae254a480cb2b172205dc377862314e6293c50589c116364f7c480830115e9240606387fb08fe1c9448088fb125e251c3e08ced0eb20a9416a881d24e620a2480c367018e310c668915b05624632439c56d0c164a7c56f45a780be012c05e825f0da205cc82293830f9d012e0258b530166012c55383a514da0dbc3d48955172a30e44ab8cd1188602f45aa805f268e1bbc5c8817710e62cfc6d78901162a347c5538a6d06de1ea44ae8e250eb2255461c8957198e53fc5be90b3054e169a68fc05f009602f49a380b3074a2a9c536836f0f52255c6218cd112aa30e45ca8b5510e61bbc59f8daf12022c545c881770e5a2df65538a6d06de2cfc6d78d9b0f52257c48d8957198e26d44ff8d7b29fe195c0fc90b323b64d3483a8c692136187c0c990a720f228b2480cb3f0e122e441b78b55136a27fc52180c700c22b644c781690f9650b43fb85f923e62b046fa91f104ca373c143902490e72e440bb8aa714da26d44ff8a430dde188c4398b151fa2035c480487386de175c269c7a912ae310c6638d7b0cae07e45be404b84be02f436986d1098202cc1d293470dde134c554887316b6012c2b485891a3e4e5240dc81b1191012e9bb9409047246e40258f490be62c5a439c0bd04be1b4402f80b3074a1b4c260934709a6502455486ef0472188c5ad804b0f4e1ea4934943d06de297c3f2887322524f7a439c60b2481012e4ab895d12aa4eb46638e2517622e5402780450096014432c86570eb21d5ca858cf319da07c4152851b0a9611a447188eb1072232c4148873044a12a416c835d07fe3842894cfd1272a2024a3b4d1fa0ea4c42269c25f017a1b4c36884c100be02cc1d293470dde08e45c8817723664dac89491b90f4e1ea468f943d0ada4c5485984d3284d46e6392895712ba4eb46638e25176233dc32c865721ce1d643ab90bb2a1633cc67681f103f20a942a08055104a208423490a71192234443888010c06120425482250182028a894d36b017a097c36886d30472017c05983a5268e1bbc5c88177236629c45a1905112ae331ca7f8657225215a48ed90b320ea063c634909b0bda187c36f91b915b944a63778a71168617746be81f920a2255c668836f140e26f45258b9102ee2c6456e847f0eca263c41291290f9622a43fb842507994dae05e825f0da21b4c11c805f01660e949a386ef172205dc8d984c10c464dac9d687a924d20dbc1808a5ea75b1c944ab895d198e38945d88cf70cb2195c873875719e607e427f93aca6d7188c52589bd140e29c41b787a912ae331c62194ff0cb2195c9ca81f91632175c5bec47f0eca01545be903aa3672aac8188a1b131a29649b58aa323661e9c6be895712ba331c7128bb10eb23f7467682810452218a9b5c98d1436130431193bb153a4e5418084df15324dac1ba87a8a777175c3d38d7d12ae25746638e251762195c3ac875719e611fc14093ad8a36434a9a3c3a50166017c0b9854f268d4dde3d3931597ce4c545315347a72a2aa43e783c7290d3d267a48aa8a62b37445344f4994de3be458b4be78bba175c588454f82e6017c12f80bd0da22f9c98a806500ce13cc82295010a9e0fcc3c4878f268a3d2298ac25f017a1b4402f80b3074a05cc9b19347208a4c529a3d3950f9e0f1c93e934097cf05cc1d2805f04be02f4368856d17ce4d8c27995011bf617b426b87890b66509c0f74f338fca3cca5f3c25f017a1b4402f83a517ce4c563fb87c697cf15b430594490bd253a432084d717cd491e71685630a5a1b928ffc0c90af946ce55185dd14b1435654b836f14b9215613b90d0874b21541d28b5c90b3)) (q (ReplayFast.packedGroup 6 0x41ba17ec56d0f32303c2d887bf0bce38b417e83f509d64a6c0a3833783de17a217ec7990c9a3af4057833705f9303e3ee841d0f161ee22d7d4c515c22b6c2d785271ff6214632687010cde534c33845af95b65314570852710a254ec2d78397284116be5708adb10a244f4a62933b15ba16bc56c8ad515a22b2c52e8ab10e4a17f460791d48b5f2b8456d837f05e216bc2f485e701ca13cc7aa831e90a32b8456d913d298a149c428864d0e0219bc338848903d6491c496953915ba274437386eb0e4614cc25f84e90066395456a8ad1159629ec55885fd05ae475461c8a9706ca21d4125492d8c9a1c04337867103d611b489e933b159e2b2c52e8a97018e0d9c6a588f7112a24b478d485195c22b6ca62852710a254e456b925715b921465708adb227a531429391a515b22b7456b933b0e4a49041c485af132a288c56789df15aa2b445658a5d152e17f40e480c706ce385c72085f3092e129c2f38e2d07ea1394019813d109a21444258c4319a22ec461c82b119da261c3ec82ad200954ee3268701075619c2a9cc39f0f7e1e243c595370e0219bc3388489225154de1cf9420aa6b1e4c2b89533805e00b41a454218f7e1e2c2f38e2d284154c63cc85b09e3f1f1478f8f54aa5f2a8c52c8a9501ee22927c8d33b165229c49a58f90aa5b143c38e552b94da296c7a5cf4b0cfd54a63cd902aa98b531457055278fb6548a8d2cacf15aa2b445658a5d156217f48d2552588fa2b32a91c70b0f8d37065a58b051b822a32a90c20328a9392e3268e4aa7af1c949eb551fa86e14148c64bb7818e0d545db551d872e1f0aa8dc79b23ed545632686f90cde19c49db9090aa0b0e7c3e154ff8f1617a2a77c6ef0ead534e9db8b99a87e2e6437554c3873e2772a3bc79b0f7d3e563f58f94a8bb1e6c1bf87baa8430fd4270852f097d43863f390e0a3370a6c03440e5814e061c07250f5873e1efa740c0c71c8d39ae2fe919a9a474d3ca10452795c2149c2b4858918d216140c38173172251da4bfc4a10a9239aa293c04b15c225fc87a87dd0f96348c3e3870118fe06240c68e810bd6149c32250f595c2012c4bf86c3269a366a7ccc1152309366e5f086bd0d8a1b0c56e8ad90e4a2b4453d8acd15aa2b2c250854905ae343e5c989450ebd2bfe3e58d231ea925fe0258ae11b3625fc3ee87cb0f8e0a7c57f83f1031a190a57fc7cb1a1e2f445ed851328ba1daa4bfc04b1f3253fc7cc856d00961e6457f8ae121ea1b242f385ad0a5e25fc9a3ca7b15622b2c56c947d15b925fe4bf87df1b7a31d287ac04b269a3e660258f990d9e1b2c7fdcad915ba26b64d68ad69f332bfc570804b29a62b6456d913d29852bfe0258ae121ea1b3c1c494ef009643d4367879b268e2b5c02590f50d9e541456c89ad9f321c943b889ad159a11f42a48ffb15a126b64d68a3b15fe3884590477195f22c3458891310ee143d6a828d9b00962b84a8a95110fba1f2c3218f8b21ea1f1aa8ac79b0ada40aaa89c0310b59544656b925795b249063a68acf15b644f454b899514462b444ef8a7b27522b5456587250bfa16e472084a724ae0f1c3e786ef2482450c6ef525785ae0d94a8885f30be2495aa88c2d706ca17f4738904908fe495e73f8cd70de6495aa82c04b29a61b2c56e54ef8fba4d34a7754d38096534c3648adca9a7012c57086d5298b1f6c19f8ada9b372b840258d9b29a6531436795052a222b62a62d4c515b1366e3ee87cb0f8e3d54287851328ba366aa88c72515a22b343318ad4aa0b012ca7fc6cf269953be7c385af083953a6a808fe8a9cb1c945718ae70cc62baaa6bc7df1a0d52b614e9243295a0c72a62d4c515b5535658b8b27114a2d02a69c04b15c24a3456e54c580962b84946913d15ba4ddca61ca7b156251f4565528d8fb64a32a56c0a901c927364e69016a90f38e40059366979f2f3c7945485938a294c5b18b5116162cb49f88e20a89b0b0411b54358e4a2d329f1c0872869347e68f8a74a7af370c67d8b0ca7931934362879b06fe0bc472586690ae211cc98ac02d17fd39dea1d89f09c4311f42dd8cfb1cee24bc37986f12629058e032806709e6058c3b54bd3968e2cb42dc8b6314a6283c4e28b0b08fa12842a48d5b1c4239ac2fd85ff11aa234c6638bf717e6195c67d828917a54eee00588e8a75b07ac9c1c0b9275527d606f839713e94dde3cd930ea6d707740ac91b503661182680c47d063e0c7405c81eb1a014c3e1bf82f1261e4e7298acc430af64c542bf534d8f324d1e2b685ad0636179a99ec56908394c560c0918ca5430d4c55640bd819202f2920cadd14f6364456551f395ca2a646e78a5ea3e32d040e48a6ea373080c9f151b396862c645798aab1baa29c28a7caf106ba2b0a894cf1b0bd20a6c0c48068a21f3fa483cc4f30dc94116282951285230a4413d502590b607320b1c1630bcd276627a89d897af3cfc5eb4a0589ea28127a5c4a517453d2686c93cf01313a3e0d481b302b13846171845c9b3701943b54d1f963a2cb48ad8aae981319349294bd78c9a4dcc3738b990ce92df6662925296d72c742de8b2c968b290ca8b8a2a92a72c045a48d33164522ee56c8ad11a662b323b8cb15161a33ec57c476d83b61912371c78f02e21b8c86845878dce1e441e2454f8f1a0c7a26ec10900590e965d88e250e5219fc152875884bf) (ReplayFast.packedGroup 6 0xd942dc8ddf1cfe2484494892b0792344462b887f112a16647b78dcf0cf6207c5d4931ea5db0fec92c82f720c213cc69e800ca17b07dc1b285b9149626f449288f110f2223c44d88fd1b86196c7b78133114a49cc23b80c701da55ac92f8a71158a205c1c5879b05ee00e41a4820f263d2e0eaae877116864d2c82485b916aa292c4de823925da22d448b896d16b62e0c9a48b070b3211f450e88fb11fe331c62188d90cae2fcc8b184cb051242f25c1d55d26962d542d78a07137a2d0ca0584c12ada1f64397953914e207245c1907b079235faa9cc6cf2a9654e2ab6c6cf252a4962a3bc22b0cd54bb611c85b9149626f444d88fd23f616645839569094e12943678a712ad60e7ca3b8ac48ee35574a0587a51e962c3458a89a1145e27ac5888ae516262c642fe87250ee21304ab68a81278a0d9416b91450de6186c45a894912da1d7c4c385af214e071c976461b8e4a451437986f105ae0d9449288791b86196c30d8cf324e611a424088c1119220a402a84050796335a8a2d1451bbd55b658c87250bfa2b9451789a10d9e2c5c961896d1136370c6799273094a55ac55b92958f364a52ab5c40106a24cb2961d1d50fb22adc1fd879b05ee0e24830834709e634f401640b38392031c0598631109a375409e81a1258555a6478884f111e262aab3c2cf0eb145c60148025004e45c2a05caaf2aba1e947a58b470fea2cb45ac8b1d15ee27145078a5327e22d445b1934f0b7241245e98e41218e129c252888f11fa370c03c8ced01da2e8c1078ac90f360bdc7c38d9b069229d4a05834f1b9d559636790f4a18f16e472084a7122e25244b6900f0b5e261c41490c7103955763d28f4b2aba558e3ed9120aabb557404480870f4a3d2cab0c66b010555763d28f4b2aba187c0d881b5036e47346b3955f85f63c648aa8d8d016d361e3cd82f7068e361c1a6555d8f4a4f347a54bd586a2226c47e9215202e0cbc5ea8598a04702f41824b7d89ea408c5be555b82de17a2aacca9715c2555e3ee90ef15b555563f3855d0f8645948df55538f1617b27a5cf4b15bd5546101954584e209b415a8236a12719348494f4baa8a3d2c54b94d715c13d2e56c82fd2a8a2b4454b8acf15aa3d2caa88add1e823a5439291351912083c07688a5191a23fa7a5cad1159e2b542dc8acb1446265417e85f91562554456e872508021f644b688fd1b8622942cc84a71e9555469468ae0811b02342f6554f9c964ddaaa6c6ef0efd55164968adeaa830e1c97050338fba3e6a775c39b1dd53296a698b0a84b71f9c36487c30aba1e1c338829504b6081a496cad92a8224b4306860f0bf22b448b78f5105462b3c17f8acb15c21f743e387cb053e0fc40bb818d20662b34a6988ff176254446528adcaa231bec56d50338dde1f74511899513be45743248add0a7a1c9456d870115ae1d5c4a48945124a370c61c86572a7a49cc4c39032a34b1ee43e1879b0741462e01f91be81d31fac7ca81dd073a26b43658043236a056c0ac81071c7203a4170841313753bf616f954492631fa41cd82e91262187c0db8efc925b2b644968f5195c244f456d4d9b8f36462a4d6c39d23f125960058eac925b55042fc82ff298a2b445708add159e2b5456585b9125a25943cd838b135a366c4ee8f4390a22b6a4d6cadd15c226b4aa5951092cb1c945118995156210041a891d512da226c47e9215065a0cbc2cc822304422592496cadd15c20bfc7a191a51ea254446cd892d15b53d463cd8f41071237fcaa6916f083e14c42f6808d068e3d4456d554d836e06d4a068346aa9700f43678f630c3e06d40d58ed8923b002c48e518b8d9e462aaa4d03b10e5551e2898562aa8b1b2c3bf554385c6080466f49238aba248aaa0c2fd15bd54fe06485f30af947fe7b7953d103e3f248ff553d8de654c60fc8658976b16e45da47758b7a1dd29e9c70127a5492e2ed924a889b1f7422653a58c2e4e92981c09126054ade2ef92b6a5e706dc9794f3187ca3cc29e0c74d2781428e17c90a2a65b0cbc07f80fd26593f4e84e8fd293170d9c4c54d7f9f0235fa5dac35517691dd600b87749aa335440344fed86ce3fb24bfc5cd12fd27361a889cca94f018ca534f9985f23e62a41c40f2905532617994c8a83b50749ca497d8b7a25f29d0c56727414c0e0089302a58b1e8496252f3810a4bca953c2f3254d3cc60318f30a09317cc824500f8b72403aa49c40f292544be033912e942306dc50840198baa0062978c79f25e137562e88dd4a37717148dd4e9f84623a7a9f2c79327c9534e2dd8d3282db0b8c0b653c18cf250229c7c169278146562b59194a71b1e745c5511d8f12447280dc56720353ea63d08fa8a69b15a42f650a38f42428a605c79d1815438e3f290e29e1b08c47864b7b85fe2dea94dc379271d446e3d2911a96ff1e7c5bf50438f364a5a510c64b1441304e3f28c128b47168c821421f903e20745c3821f0ff1337e1cc8cdea4af42ec24152478ebe49063148438a0df03242f98a0ca0330244049843a981f1c0480c421f8e52087c33f4c098e52489433f45af88061cc43ec45278df2302217ec52715c2531456d8c0f0b5e0bf4a9d934d0ada1e643df85e722ca38b41fa84ea85fb149c57094c515b6303c2d7856d05fa214456b8add15b22b3c56a8acd0e4a34a437785e90f9e4e34a984ffb9f92))) (q (q (ReplayFast.packedGroup 6 0x244c155cc39258503365888ae50bfa298c0e483b106ce08e432982a705aa03343cd82aa8763151c83d8eff0ead0aae11c8b110bfa2b9432980cd05ee0e246ff8cef162d0a9e3ac8e3b08750866a0283891bfd033651789a1100a2104412886711fa226c4478ab706a2016418381fd209e088406681231a9d02ce58c9527163902363d28f4b2aba023450d89d7131a2a9c54f8a9d15462a645528aab0b7240c42fe8e410166245c80590c68167129425385b9131a286c47e8dc3114a33b4076820f17462a543cd82f71b120d2453b89fd2a3243143e094da811b5574a0587a51e961dc40468b49136227ec51f8b2315da2cf49a19435169a02cc544817b12da47543ec8b4b157e0fec17b83b120c105ee16b90490b7223c444788fd1b861664862817b12de25c4712891b0eb2403c51281e9904a066e49d86f682f7129c2dc89870b5e29145c3903b144a3f22059c0b312da47543ec8b4b157e0fec3cd82f7071241841a3834509e623a4a2f947681672c8c2dc8a3f13622d2444d88fd12a6166436784a7094a55ac94a8abe811b1dc4aae80b315de2b9c575899913c6289c5798ff70bfa16e40468a7d03ee04cc48b894912da403c3ec82a70de6066c06485f32a7e18c447b817b0ea9066e0fb85b90bfa390425284a7103e209440e88a9079a066c5c3951904320aac497893703d2334481e87f88337067c0cd88a511fe240c5d88827228d0a9e2dc8ddf0eae1d644908929054e0b4c6888c57114a54fc0cf90a6826716e42fe8e41094a129c49288f111fa370ca9e90cf23fe54fc4529519218a20845c380fb100102360598ae715de5574579877115d616e47fb85fd1c82129425394e5144e2664a0587a51e9608e40998917129225b480787d915e20feca9c8a5f018e299451c87590de6209445483cd07662acc3cd82f7071241846ff834709e6023251cc2a714721ffa532c5f3038a18c251cc1f92a7a0a0c4958755912a0c2a099ca27133223f46e188a519da03b45d1820f1b122aca059c7712aba502c09989a5146627bc5928b2116521c9405985490b9a34a437786f10de626144928d430ea9261648b89490ebe0b3c21686030c022e1ca798ff4885b25b44a48917085a18ca3aac5cd08fa152449288f1111e235c5f98e1f099e07c424d857b0be63f243e7881d102e0f1c3fc9263006d02ceaae813316522c943928b210ee2502c3d28f4b147222d44a4896d01662c9c541836505ae396c3af8ab905ee2ea41fd92410fb102ce57d80b3130a4cea059cb2115f628e44b68e7f0c0217e411c8949122e22d45948b250e4a27bc51991c1038e17cc1e58635244629941b387550165488e3679536a3832c84300860316522c943928fdd13de28cc4d28ff50ebe1d6431286290de64e148539539080629941b384389cff2ca459287250f4a3d2c8ea87d9164e2ae41fd82f7175341845c1c4f31a7a259a51ccb29146626944928879111e54f451c8a8306ca07dc16b90cf049653b440f88171b9e00e251ccafb04721b3c51c839f2a96508251ccb2114662694532933b2ad12616a9c8b2682671dc4aae940b147226144da89ff167e16e42fe904917062a2c16b81332382245c4a48ba9201e35c4396872b1cfd470623e81f7244504ce54582d703ee0d942fe90490b72290c4ff89b5026622d448b900f17521cb43958e7f0cb22484494892b1a22315c65f887f112a092c8e08039018e0c3c1589004a3832a2c1b28a4313fe26d440a88171052207c0e083c9238139fe379874f145a313e0e08632975325b44a482d70bfa261c3ec875f1b22100c37990a682670b5c0fb8365124a21e444790cf0266092c063803924be205a5c1cb3f0bfa41242dc89ff136a08e45c185491752245c4a4896d201e18cc0e0842d0e5a1cac51682d50de635c2216c7d9085a1d7a5d4c47d124a23c446b88fd22c615fc26790b7018200dc40a87f903e22fca5c1cb3f0bfa1e947a58b0316a654e453690bd01ee03b456090a1269126163d28f4b13f228e43b887a51e9616e48b88985175217f439290491ab62e0c48b936d218d2ea664a8c4f19ed2e0e492887919ee2e0c50b836521c92e0e6e18ced041e23f445280ed113616e42fe87251c821294253956b170655a453c8a570f360bdc1c5834897070d9416b81f70b7224944788879111e04cc8ff824b018e2ea24c2c771147216e48b887a51e9626145c189170bfa1c948248d5b26da26748634b838b72249446b88fd1b8633dc5a28c11170622946798ced01da12941078ba31b122ad25c1c4a11c3d26163b88a390b7245c4aae940b0f4a2e0c48b8e7f2a7217f4392904926da431c09690bd13094f066638c4323fd02ce1b387570eb2189416780b2a6930bdc1c48d89068e0b0401790fb883219aa85ec5b91baa43ec2cd4e7f929216e48b893c121ce17f482489b9218d2e0e26087a51e96249447e8cf7170654e42fe88a50e4a03b447e85b91b86304411c867d0cfe083c6c48e7f1f023bfc8734e7f9b8616e4ab4952a9b131e6c17b8d8897074f042fe8a4711fa16e42cd8dc30cfa129433f8c11124a33dc3678ba3252a2b0a51cc771281655743d28f4b16aa4d2c5c18a8f03ee39fca698a3917e539fe1b28b43269641242dc8a4b137a2d5485e88b5122e25b45ad92ed0fb239fc46f893d0a0614246c04d7f839241ec6bf4e7f83ee) (ReplayFast.packedGroup 6 0x39048b888ff094e2ec4416867f118a083c093857f017207a44178ab483d31e6c17b834482f72b2472a8b0a824f001c2fe80b30b7239042528949011a194c2369257024e2d6c583953916c503c62fe85af130e048c2dc865321ae03c449a8c15100622942cc84a7094a208c4168849118a0404060903b0afe17c424140f18b72435c091823901874e1c2fe88a5130e16647c085af094e01dc411867f10e221241128003020102d67fa875e80774d3c8ea4001847216e406180c706ce072405a88ed11ee2fdc6888835112a1d5486b80011baa04f4078803b102a1fe433f81e71b9d02d606181c906ce031c11c85b90ca602d447f8903176220d43aa82a6818717f43ec8a6f0802193410c8a5a816b16e464a82390ca602d406383670392456c8b185f108da049c74e80c3126a32fc09e808f0076206c40b8fe51f921894a14934a818707241b380c7047216e432987551036120c09e88c9109a21a466880c302f61e6c17b83890cfe083c6c48345005a105c87d417ba1ae287c2fe87c10b5e201a093d527019a2d7a061c3671daa34bc6e783c903f902d62fe91d502f5001e059808d0f4a3d2c478889b11fa370c0038aeb0b72289c4f189991532194c3aa85fd114a47ec2cc8ae3092e02d453e90c50186297c72a8ab306a603fc10d80fd065a101c52240c3a2b6458c0788770816b2b8c36180ed016a297c0f4952715ed02d607680f705562aca003c0b3011a1e947a580c3016a23f455185fd23f62a6c4c689d714361d346e1865310ae29dc0038a591caa51e2003cdc3218a0b5c2dc88fd0bfa166425284a723f6229443c88f103920dc407887c1076229040038249024e15fa42bc8fd154617f48fd8a9b0d8616e42cc8497114a03b46e181e9055654ba153d15b22c604f42f8881a83d30e7c01e8ed9224e13a40f28489010e158a0bdca5b114a1e6c17b838901da0d1c20b84190cd6241a05ac0b502bf1e944fc8f4a816b02cc06188fd011a02d451c865302f6057c47e85b921ae23c464a953f1b861d5446b887903d22104153880306ca0b5c86285f110ae219c5ce857e90cf205440e803903e6092a42bcdc3111e194c3aa84831192289402a4803968a395450f42a79b86210486282d706ca23f42dc90d711e2325443c86530af640ec3aa886712a61fe440180490382205442480390202092481c8a4083d316e44788c951b86226c1a88ed508de285c42b417b91fa16e486b88f1192a370c42780c706ce07248ad8dd522c604f42f880f10eaa28e440d90c5000d057e47888fd0b72435c64a8a1314ae17f40bd40b5816623f451c87a51e96023405989fd073e370c47e80b50f360bdc72a953519de2294a5b80ed054d02d604680b301861d342dc88f1192a1e947a589fd03d202d455a9539158502d647e85b921ae23c464a953f1b86235c44d8653242a3b5405a85f102be15fc05c882f168a215e2fe840117a920be1cf94c3007a552c3c585e92642055a0afcdc31daa1d542bc8483000e230407e882f10ae057a05acdc31daa23f42dc90d711e23254329857b20761d544a98091016927f611c85b91b8623f442788f10ca627f406383670392456c8b1813d0be21d5440d8a398bfa534a40dc03b1036120a4fec8f10b7232546e188fd1136284c2fe88a50b3203b425384a52ad60aac52d49538ff2230400392570a8e382c4a748678ca6001c8628ed5108329fc72a8a788eab129433e40b59b8623f444d92150cfa19fc60884a501690a9e1078d888187023415387a51e9627e405988fd113623c404685b9192a030c3aa81e8819b1af484940c3816623f42dc90d711e232540668dc3109e023432980c32a4e29c49b291b326962a3c8ad80f123f63f9486287718be2001a061c8f116c650dc35e80c2819b023406682a79556549c55740cd811a02cc06682a71686549c5a342a791fa226c47885b9192a0a9c3aad52714964d2c8fd8599160e129c2528e552ad62b12153c8f10b7232540f4c8fd1136294c9a78d230b32395425384a52ad62b22066c08d0f4a3d2c0f49527019907a699d8dc311fa213c7c891b301da0aaa066d33b0d8a23c45b19437018711b48498b5e816702343d28f4b162a02cc06188b5129225b43928ae5162202cc0668a8105ae1d7ca5f81e91caa4e1c55b41e996222b9454082d70ebe151c6c88a9d0ca6505c1e481e8819b2c440668b1c8187023458a80b30e4a030a066c5fd25862c5a061c08d0f4a3d2c58a80b3111e4f5c57c8b1d0d862c442fe8dc311362b9454e865301862a041b282d7218a03343aa8e5526760a9a3aaca8106ca2adca5c8d78854f2c442fe8ae5145e268453181c9054e0f241d881e9879607a21d8c547295641ea153d263087622c461c8b93130e16bc52240cd9b22251458b8c390c9a1c048ea87d90cde2adc1fd848921fd030e04687a51e962c5405993d715f22c7454e8ae507622b945888a6303920d9c99d85fd1b86213c32980c3019a0a9c0f48d5501da03dc55b82ab9a9236220f4ca2f134207a2153c75520f5033691a8b17055622c2061cae51622298c0e4836726764f5c57c86c3111e213c06683cb1aaa030c15380f7061a04f41648ab703d600cc6b743b19b86226c58a8a9d145e268472a8ab724e619f4252956a819b2c442fe8ae5145e268453181c9076203341e48055121617dc3188755962e)) (q (ReplayFast.packedGroup 6 0x256a093c00117c22d7c0008be1163a00045f0812716b105d6326870309e60aac9c883f2824f00045f08b470f4a3d2c0938ac927e22d8c5078a53269e271455782d31526523c0ba43d5a2c23cfa169c5b906a6086c79c867f1c86390407b80ff125e24d449b8bb1094e310c48d887f12de54fc8078df51052219c169881c82eb00045f087a51e961b140ba8f3f07aa05a4a3541758c9a19c410091cd05564a0403494e71de205a42088d5309ea48fc2f741278c9a1e6c1c2908b005a3262000c127164e049c00087a51e962cb44b38571105d049e0ba8b5f02ea049c32887a51e9600041ee817505e6206c2b8817121a21e54a6494df051e1f243d9831c903705d449f4771a8121f620bac0010ee24a343d28f4b02ea256c37b8f410ee21e947a58001251a05d44ad866b0dee06dc72b8d3c8def05c43c786e3102a17ba0bac0010ee2049c3d28f4b05e61bdc40d8175118a15c40b8866b10ae23bc4a98869142237e24a9d183121f13cc69e490796b22bdc5498e5b159105d63d28f4b00021dc440d82f30dee0e540ba88c50ae219ac400935323061bf4279949e900305c42b882f311de241c18c8f191001241e0b88571016e047c5e448ef81a2041405b48c580021dc4946895a90371ce413c932680772bdc01d8ac88ee3049c3d28f4b00021dc43c4878f105e1fd4420881a911b3c64210486982e20bcc8bc831709e602dc08f85ee90af53f4104829b21a121061ca87bc905f0bcc1ee882f10aa3c4c017808100fe00b486e482f987a1c1c6a84771824e1dc240dd37728fd1dc63d28f4b00020bcc37b8771103620bc18e8323072e03941e18df904f21d72417d17907b213cc4ad857102e2200c2f7923f07e5206e3d28f4b05e6206c10494fd053a0a6c9f483bc90371e947a582f303fe256c2b881711006200491f861f07e63c6440ac4f322f1200e5ef8720900315c494f477185e61bdc1ee90ef1002333c18e83970f6603943b8879490030bcc37b880104120a749f48f1290030f74179839503fe0c7c8038c3d01ca1c1c6a8877199364e2c3aeca1108411bde3cd908b005e4c52316c70d1d5110be0b4942c876345e40348169299105ee38684891d09049e09387a51e96000407a8b5e824f1e947a5800101ea0bcc326812702f61be419a8d09235a45e42108f1903fb2f2403f417b80021e947a582f30c9a0a9c07a812702f61e2c56482ab235a0fec1d8842f069e27e40fe8ae516322a0453190c91b5622c2217d179235a0bcc8c1831f040a3ef4034827901aa01fc21043b1872e0872155c64d0e0613cc6fd42a78d8a0e5492e421d85e645e48c1831f040a036c03441fd8b721fd45ac8af727e24d3c01d896d11fa32cc6918a750d8654720bdd1cd19dd057e3818fbc824f19341bf879b1c96422c6ff81270d7a1be48a5939a824f1e6c3fa93c911dd03d66f680c387ba02ce61e8c7f02d2537a046c67502e619c2000c001165a000404687a51e962c9c78d8b8324f9000604680b300022a9c57787a51e96030c5ac87232a4e502432687010dca13cc93f40c3967e2d64a938b55018617f482485b9148627fc4da938708020d444b6896f12e225cc478888f113623f4712891b1022485480b832f0b32403c90880fd1042049c10e82cf100203d42348e92824f290c4da88210b3227fc51690a709463a74317880101ea10bc91340c39582428417b80c316a503d62198439078e18b43ae87ce81874a746774001811a1e947a5800101861c8c3928fcb203e2d0c5a086f90a4e19c419a86e7226e0a3c0b7807f265215c417d955b1e3206d4a5240c38f4a3d2c046800101862bdc05985b90f4a3d2c046800101861c8c9f8934f0d7a2d7c77b864d019a1be429383350ce21b9c6a9848f13a201fc2b894052ab62b24aa58e1514e9030e39195272812193438080c30dca1b9c9db827717590006059808d0f4a3d2c0008af715d616e42fe8af10186390c57140c38e021934361866f091249fa000c00102bd001e8aa827c8003001c4b6808d00024e1c5548a950c9a1e6c845890e800302cc06180b30002001c4b6808d0f4a3d2c07a938712da05ec09385fd0fb22d7c5b18ac914ea0fec32686f9066a42f40768d86824f25b44a4891703fa252487385b912da245c45a85fd130e16bc807842d209227145498a0f14ea15047fa90a70792275207ac001000e25b4059808d0f4a3d2c093938701e904b63778917116a18b43e783c716cd03d64b68949122e22d43d281fd054e17f44a490e70b72245c45a904905560d9c0e490bd0c6641ec012812d01ea15047fa8759230e10ea155c96d1292295c52d8d910fb210b417b86ef14de0fec29e906109125402153c99d13ce29fc53083651b220b5c2fe89870b5e07243af9049246a429a0fed0e70b72194c091884106ca364416b85fd130e16bc807875f209215048b88077105224ec37b804d144a22344334001816600040fe80c3153508661fe82cf087107f6000800712da02343d28f4b0bfa1f645578aa90802549c326953904322a52093d52726961f649768b5a81e3100c21c40018166030c00040b58a9202d2061c5b90bfa390a000c0b3011a08e4003896d1292245c3d28f4b0002048c07888ed17ee34442dc90d7018503c63d28f4b011a02cc0038917129225b4000839f0b724e1c2fe89870b5e1f641fd80f11f02) (q (ReplayFast.packedGroup 6 0x2abc5a88af715922c2c5298b21018e100423e85f10be63fb41e4893d0ff52c864e28a75155e2d4457b8ac91616294c063847d039210047238c9f1fda23cc2a183c907962f0449e8656954703d455180010a4e2d7a551c7db23252a0e00080f52a4e15b44878b5e94af031c09e490f8f324fcc67748db91b62be42e88a6091b717342ed8a6287a715b42d685b106360f4a1ddc7990ada193406686f9276e0eec2f6412d89d2139c288856281eb236c09680f5268d23be5658a7b1cb62ac246dc12d01ea0bf42fc80010f3215b447786cf1952295c56e8a5b12da213c44d8dc311b62b3c56c8cf3092e16cc076890f14f351841974a5ba76a50c43ec4a578d9e25c61cf8ec291df23bc07a8adb01ea2b5407a8a5705fa08e409685f9159e2b7456c89711595295e362885092e31c945668ad71562173423e854923aa10b4694897111ae1bc4379891b099e4c0c319412d825a23be07a8ae090cf2b3490c8a7a83d32954960412d81ea2b6c52d80010f3207a494b80f510ce4c3c56b8add15962b540968ad90f6e3dd452b412d81ea2b2c56780010f3207a407a82fd0c2e4a5c4778867261e2b7452d834f15ae00fc2fc8ad90e4a295c52e81c90ba233f424b867d126a370c48d842d025a18c252dc0010ada1e640f492971f32345252bc725152e451453d48ef8f32043c1c588ef1f3200ba433c56d0c9a422c68a41e981ea0bf42fc800103d2219c36a8a5707163b0a52bcad715ba2b545658acd14f6492c52e48ef86920d0c17c8081083d219e1c4800101ea07a417e86150f3215b49d2822b11de219c1788c59022a54ca433cad715ba2b2c5679139132a277c5118ad9159a2a5c52e87250b9a0d9c063886691df043c8d741e98f3215b4725864d0e022144333867520962eb207ac1e901ea2d7a172c5d12ad103d60f480010f3215b407a82e511dd262e2e8898a866f15b419b85b094732bc45a58b4116b62c14537924b151927f617b84171c19259e578940915862d4c72d8a8c92a70d441ac8a7692070d4419748ef80021e64386c56d1a2903d60f48b170e1a1e4407a81e900021e642b68d1511de17e430a86170016240c49889530742277488e80ed11f625b4427889b121e2bc42008f2f065d254e3cc856d1a2a05c447786150f22042488e80b71dae1b0c0a68d3d1cde38b4275493182e215b43718115082e02dc1df818f01d5240e000879903d21c342b68d1511de18542fc879101ea1b14700834f07120e7c69e8c7502e234f43e78e6f07c219dc07581eb016e03b447d890312d9243e54a8ab3157a375452d49039586223c44d8d5923e523eea4b877091df15b48d885b08e1b00042b687990f2a07a417d893e87a707bc2f741e980021e642b681e905e633bc3ca882f12b64e5c0b886f7190a185ca03800b240e09e4868917907b213cc40186e883d300042b681e9162a2b9458c8b1d0e4a1c3454083d31cb6399455b48c5857209ba40dc29f07f1157e14f880283d300040f4855f28fe00042b6895b2a524e9420b93968dc70bdc3cc810f071646122afc7990ada157c1e9c56d0f2220040b8881b190a0f0c94286e283d307a4000879907a61c345a387f516a22bdc5ac8aaf138a294c5078b6314ea4fc406383670ba2219c58588698d9e1ee2433c5491a521bc4379898511e2223c12f485792021f1a386c0010a4e1e642b6870d0f2234540b8881b21a21b8c1df82790c2e108240dc90f24f920063cc8d148e1b1e642b6855f87621e52293c79905ee0e24a99874502e2045420c8c8507ab01ec1a443d3873e1e642b687bf0d9e345408481710b66321425c43b18ada4fca0f4c1e9000215b43cc949085a719341ea8dfa83d305d40f0c70124fd049e3c587ba8003049c0008b2d227a2c9a093c00103d21c4c58e800103d21c4c5a382d300020e443d28f4b05e60f4418f81e90fd2524c75c81270e2616e40f083d3078603944d683b087a7351ca7e41e18b720e4417983d10e2607841d8cb511a022c2a0f0c39105e60f4418f8eb9135a1b240728c0d07861e243c581e129f90b4e00081e90e260b4c5ac41e18fd20ba4365839b12622df494f85e900ce018c37f83d302de0cd43c3846714aa157c64181e085a707a40008713163a1e947a589f903d20ec409380010e2616e43f48aaf16a227149a782d3135a2c2c691847d11f64d447218cc705d21b2c391954d0cad0ec600087e91f1507a60f480010f4a3d2ca6b8b590a4e00040f494d7024e2c741c887a51e960bcc1e8831f1d722d449a78ac927e22f4c38683b129fa2a4c1de821b07f64762386c0e514ea2e3c65983fb11fa3942293c39105e60f4418f840d28763222169ca531592149c53a41e983d200043d292451e9507a60938b1d168e00043d28f4b16b22abc5a889c5269e294c5078b6327e2356c58581e91592149c53a82d307622a4a293ccb311f6240c668883517690ec6aa5922283d31e6c2068385193207a4076820f00f238fc676412780021e947a58be1024e3ae41e8820510361af4783904d0fd21e24a49852729920ec40b8870d1a4a1df4041874a8a4f0814293895b1002354a40dc00117c21e947a581271d7208141c882f307a20c7c5af83d105e605d4a7386a50822103c6a982ab89ea4e442f641278002049c5f087a51e962d7c35e8be10c9a1be4338800f2a2a2744316928121a2) (ReplayFast.packedGroup 6 0xb7c67882bf25020ef43c687b8823b039c000927904e6047419a800f05ce2a0a19ac0010fce1af400795150e9615543068533024e33c447c92811dea1c3a093c7e70c8a179c22b8126823b039c000927904e60b7c007811d05ce2d7c007804312724a04a848b9d0f221e4c19a8b7d03fa2cfa173c79b05ee0e1411ac2350689047600082df001e49e43f38f95184e0cd45e48587023a3ad459f85550f0a1df4173871f09de12ea2c3c33503fa2cfc2aa8bd50ef90cd6306860f167d0b7e00087e70d7a003c16f855b0b0e1dfc19a82e7040d161e2ad92810e1e1ddc0ed81691376064219ac48f1d090b7e3be870f03b61922139c0e7000249e41398bdf0002039c3f382df04e649e419a82b7057a161c5af893922f2292686880808b0f3c043bf91791f7a434403187688a770bcc6fc83bd02d205c4a7e9472866b2d7c13c83351d76161a19accc502d24c6c04042738002039c19a82730a764ddc93c8ba91492156c2aa81fd0842002c8d6893e94931f9c31f4769853a52f229dc00101ce49e45d48a490a762ed43b48be1084206a43204be18002039c93c833504e61f9c7c38018976b00040739279066a09cc5d48a8300021f9c7c381fd167e15545f0878305d6018c5da4be18aaa49e40fe87e71f0e2f548b98bb583be190229dc00101ce49e419a827317522ed454144bb897614ea5ead4a719892ed60008bc90fce1e6c17b8f8703fa046c11a834c975318343078d529493039c00087e705be51743ae800101ce1f9c16f951d28ba09cc0fe8ba914910b7e073800124f20cd413982df00332c745a88b0b155e2a4c00c8a74967f407499b93bb123a259400c905a85bf09cc073800124f20cd43f38f87150509ce07380010fce1b2c13983950f8509ce073800124f21f9c8c986cb2a0a2cfc306860f1aa60b7c020833504e60fec9039323057a3bf4780826b053a1ee4034878d02d22ed2139c6cb24f21f9c13987b897a70a74106427385be1b2c3c68bd51dfa3c04139878d22ae0f1413c9172967f2cfc5e94bdf8e722d7a139c16900d2206c1394bd5810a022415f8c1f078a0ef41358169298d2f4e00080e70fce1b2ca82919324f207f42108d53175315545d44bb587860f1c5648bad965a2c745578bb714e924c615b8784866b039c00092791262183c3068d5316be1be4326833497531914a7581df0bd206347814931800224c40734b3f97920202524c0992592247404d90d9203a292499b49318d7a1f9c3dc87890f1653fc0b4870f0cde4edc2f345a38b4651a2073c0010f4a039c496c92d2ab1039e0008b3f0fd6188c404893100022cfc3f5880901ce2d7a59ec60f274d2a8e7ca839d03ba46d4362804285a70e740ee91b481cf000459f87eb02ea4a0407382f31d720e447589493040a4ad418f80690316119a073cb3f167a039c0ba92810c9a1e2c3c682d3276e17941e182771545039e0008b3f0fd620240ba92810c9a2cf487c8c7b00862e7407385e12919039e0ba92810c9a183469e82d307e6039c2f18f3f03b606425cec7eb073a4daa59fcb3f16be2cfc00087dd0f961f1c93e850f277d2cfe59f80010c462d9c4984b83962e37045544b678fba215a59fcb3f0f3600045a28b3d0bf24fe44b688fd165a2c746528b58967f00045a28b3f16bd2d163ee927a967f000481991c729212cf60008b219792149c4ad4aa38dbe2eb2498cb1d290a2d62487c39f1c01149e3ee87cb0f8e49f402ec5130c7d00060008adb00ba44f40008ae0895b26e45018a4710550fb64d889fb147e20aa000c4ad16be000402e890f0a4e1e642b683ec921f2f24a5849078f320fb2293c6170c2a4e5c207800a895b491402e43d5955e2b2453a83bb86aa373a19bc39b0fd21b2c3dd43158f323b1a0bdc799021e0e2c1ea905281eb0b7c115826e80bb03d402e8ada81eb017407a84ad15c1017607a805d0d9200043cc95630f7e0eec2939165072e05ec67e84af16be15b41798795006205c437b8617249e002c05b83170ef105ee1cb82f30f3215b419b83ed0c2a185c0b8800b0ef245e418a817a8a4f03d4ab1852716bd1de63bc83c28ff72d645578af7152636b45644527800201743cc80f50d921efc1dd85272ac60d3c3a6856d121e2c745ac89c5155e2bdc5498a5315924d445a8821b08fe35e444c8cc719a2377c7f38a2512790eee000805d0f3203d436487bf0a4e0dfc17b87990ada3454a9489312749017607a956300ba2d7a15cc7870efa0ae4175405d8002149c1dd87fb0f3203d4ab1805d0c2a185c4834815902a1ba2483c90712b6354c391827921a245e437e84f30dd11fee3cc82f306fe1b8e7cc9532877703d4ab18b5f0a4e03d400083bb0ff6525407a87fb00020eec29386e315072c745a88b0b08fa4d423fdc7db10ad149e293800101ea1fec74387db16bd149e54180010f3203d436587fb1882130411c89710a4e3a1c3ed8b470e9a2c745ac89c514ea2abc5a88af71592294c50785d1080255a47f6891712da0f1c1e483cb154617e42d787d90e5e35fa551c56d0b6252c408993970cd60af486847fb81ea1b2cab180010f321fec1ca897116be01042b682f315461e5202ec2f30ada1e5437b8083010201fc02e4aa392b64e5c0b886f7190a185c03d8d5305be09ba3fdcaa3150603d4ab18b1d00021b2c4b89563168e236c3a689c514ea))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x8cc3768d9f1006103417b8385076a12ea3bbc7970a764fd430f44578002115c89e87970c1618343a586b90d561adc2af804314aa38e459f92e905a51d2e30683b7054e18343a586f68ebb111c17ec0010f2e09a417e86b10a76558c2c384570eba1cd47e682df265205a43c3877690ab2bdc2008ac8902b166455c4777876e1d2c936475d85fa558c5af463d8c7a049a29dc5350a721a7217ec0010f2e1d7429d826905fa15b403e8b671acd0bf600087970eba14ec17e807f00021e5c3ca82690eee2d9c1d8861e8eef00043cb853b00f91d768e6800108ae0bf4134875d0d562d7c2af8d5302de1ddc03f455f93021d0413c86ed0bca157c524475d8eba0bf413480010f2e2d7c40a861f054e0edc9cb8030902b000422b82690f2e05bc3c3c4ef0eef06d40db955e8ed3187c96582a6800f001c1e2475d80020bf413487970c1e0a9c1db86f716be1d2e13c812700611bde307800b09dd194631b87b88c7b0aec15f869e85bf09dc37f86e684d3000416f82688b471a6c3c0452f80ca27b2134c52f294609a219acaa9018e29ba17ec0010f2e14ec0414269866a0bf413445878ae213ba1dbc2a700f62f8c34f42fd866a0bf41db80008a4f0b143a343b78f2e14ec29383b70f264e2c016807d005e01fc89e885708421edc1a443b78f2e1e541db85e88a7715c49ec42fd85fa2f24000809d0a5f2f2400086b10a4f1e5c277c02f00621a8a25dd39308bd115e1798be4888f49145af43b3a69e2cb45648a7507662aba17ed4a300022f2404e82fc875f1a8c34e82c30e8d0bf617e8269875e2f2413443f98f2e1ae411686a284d309a400043af979200043cb81fd14121d046a942fd85fa0cd616f800085fb00043cb8bc905ce01f2168c5fd05a10b9e173879320c21c1c27987cf293a17aa173c795253e2f6438487ce85bf2f2404e42d19a264e1a153c6a3183e1a72134c79700f9098e299852f0d39096e34f85370d4505d678d866f023b122493e40cd8fce1b2ca8240018002003c3058b2105f9003e00087a5001e24b200cc0e50785003e00080190fd6202400780cd0822103c6a9811b8c1a154431f40e78fd63bac7ca918a819b00649228b5f0032000492280cd01ce18346a98279024e256a073c019248a4f3200cc001001e00643f386c90aba1ee43cd811b01ce555430690e08237047430781a90c8d039e0738001001e006436487e70f721e343c487c324f215740ba90e10c1a183c8df811b0d92098c6a987850f0e0afc8b9881b077905d63f3825b0e1e05a48ae818d077d047690389310841039e000800f00321b243f387c324f2157406690e10c1a46fc073811ba34a053c8ae40e78d92098c6a987390f0900660008019023a039c08d8b5f0fba322a08dc00116ce05d408d8d0922f21c8403188550ed1046e179811b12b605c437b860d0c1e354c90382bd102a1de20bac64d02ea046c3828fbd04f21b7ca11842082374dcc08d94cd0841039e08e80e7003209a429d83dd28fd09a600c8001168a2d7c0ba91ac823b039c00c800f0f360dfc4ee937681cf00641798001001e1b3c6549043072a1e243c587c3054e1f740738b5f02361d7416282b705820af413486ed03fe13cc390411ba6e64fa4210860f253d039e00c8001001e1b3c1ca87c30fba2c7482186cf072a1f0c3ee8b5f0d9e0e543e187dd165a32a4564878b235a0334033929f288e17e416f82e68033000400c80e716be1f743e587c7023a49f41d7850f01d34e2c2f640e78002003c00c80e701d2046c5b3823481d3039c00c83fb001e000431182d101d108d65ac8ac90ff62a4c9f8889d04363232074cb2d163a27145298af715922abc53a80e91e5216fc1e583c91132310ca8f8d1e823700f41cf8e8f0842022416f40e7803200040078419082e046c16880e68237000400c841708323e1c3ee80e68033046c00c8001001e0b4458e8ac9165a08d42fc82e7a7f225b447e8cb314e908d6000800f00320b449e6401980320214044811b001e000411a947f05bf1b3c01e9505073e46fc31e91b4846b046c000800f0fba215c76f896681d32bdc2008bac80330004007801905a203a200cc11b001e000408e947f0d9e00f41cf8018823b1f7429388571679046e08e8001001e046c11a82d116be0bdc13c8ebb07890b463ee87cb07c249f42ab913e846b0bdc3cd8f8707161f741a3810712b5046e11a82d1019a354c3068bc902350b463ee852710ae168c3289404846b410c17b879b071608d208dc11b1b0d04760008b45023a0224168808105f605c43bc9155078a0fe403284f905cd0b4613c82738102049e17d8c1a823b2d14074c0cd01cf354c30694a2819b183c0fe4019846e4b02007c0010f4a24b400080e70fce09cc00c82f31d720f441c8831f01d21034066811d01ca0f0c00794fc823b3e545ce86cb008503363f3839101d2103420883d11d723c1c55182050f160394a6485ed276e0332074c3d1171e11840ee80e4803309cc073800124f20064208840d081e03a40078a8281d300043f386bd1546003c07485550c1a0474299812711f21c3c0ed82d081d303a44b2411d8aaa18343c284470c8903a680e92c9123a026c82d90d9266e03dc2df80c706aa00d410d8d5c8033039c000927904e60474044808501d20b7c007801885cf0ed4a0a85ec85bf0b8400087e70d7a) (ReplayFast.packedGroup 6 0x36b62fc88fb12da32d464293cf1ba22baa6c3c7f71b0e5072061cb5b16be030c56d43af8c2a1e7425983ae9b3f1ea49bd87a7069e46d46ac835d28e200f45b94d5995ce16f457240c39ab2192c6d6927b0fee188c30580c316ba35642fc8b6f0f52255c4aa8961188630e45ca8d1110222c5c5018a4715862bc4a4b8d9f164e2aa46d5845b202e1c8c2de9215041e16648f184971aba1a843578a8c9b5b15a42c2941d091a4c44333816912cd35665ad8b5f16962d746d68d590c1e183430586230cf217e458b8a03148e2b0c578914f292e367c593917727321c8c395872d0b7a255c4aa896118862e546888dab1022478c2cd859901fe125c196882d1aba21bc54682270eee079c6c4ca3d160935666ac8ada982f070460b8d4c9ab31fdc2fc87cb07ba1fdc3e583c71b122c5c5018a4716ba2b0c8a78b4b155235644d74dad96b62d7c6d4c5690bf216142368d89958636246cfcb5d15e230ee9e78c3b23a936265618b4b15e210045ae914f279e255c4b08cc71022479c32b4d87920e4e526c1c35b14e50a3637f828d0efd35fe102867097c338e452a8be09adf47948a985070a1225f26b3c6af2295357e52e8e69152d29f653e837714bd134e7f384d29abb0b5c10b907d0871356e33e8c33279d356605e84409a9f1ae46c14a6997ce298c2e78a689a93002ca894d4798863344811857a9a1f1ca46874d258c521d7a691cab906ae2a7a68fcac506ae2aaa68ccff31ddd344e147827c99e3129c6784c95a1ce32543ac875723ca3fd2687c2230cfd3426853875e93b30bc44ec4d01845e4bea4ecc10b13b1167601480250b3a27ba678c5fb0b313296014802523d627ba64fd303099d325e23e801a99132c2423e8b4e990b2b949e78ab698eb2b3c2e78ad498c3192c82e4c27959e2b5456b8e1f15992dde2ff917a90870d745bb41fb908607ea60fce2d25f1306e2b8864f25ba48c2606c2d71b512f8682d8c59266d2f7e0128e7297b7193c35c84ba97b30d3c9708f6c97ab1c0460786670ce92ed653d93a923512eb656a85b915a120f693389551a22166c07e80ff1b2a435c2cc8b87105a20f446780cb09563f9400d49658a9212746b889650c651dde35d877697532c1c5cecd3916992e2ea5f8b18925b1f2c49687c6970700f40a94b7d870e00f407a4b459436439450b4b3f807a46fa59ecb7b16de2ab2590d43d201a2962551c3991dc106fe0df90a695073fa47aa92609493141427f862e9473121c9ca49ed8e124dc24ecc37d068d26ee5a48b0119f62c8a4b3cc7f00d21f3c14d867092cb07047fa493987264972498cc2b099d24b675190f2920f3d5c3e542a1a5221eaa126c2e308ba093415048f981b20f62462c64b0f2a0bec277478796ba2d046f48b048eef08b43504769838e10d21ecc2f3265e0f6414783c28ebb0724535427384e62d423a5c66b23691bde11792c08d2f12fc0964689801600aa335c1e303161622328c1e9183e231231ec0d30b1518e625085491a1d002600493948bc71b0c3dc452f8942086c1af80f71abe358a25dc74121bd123e25b82a688af1e5c5c5444797d63eb41038067091d0ede117838919ce3a921dac7dd0f710ece63089f0862f2b445678ab119662972170c031005e020427786a10c9e1d1a139caf715262c2c5a3924b14e909a61cb89e0824f39ec0f140eb800209a4170864f01d605bc0db83a281d709cc09380eb2ac6000413483170c2a256c005841725e10c5e7a0866b1acd049e00080eb0d621e5c09382fd8fd21ee2093c27301d6558c00086b105c2193c3c8878f04d21e5c04e817105fa022439e8f410ef20ecc18b86a100f6049a18bc5a9016e0c5c3df43b38a5e47120a3c64b0f1e1e5c2598cfd0b661efc0a3803e81d703ac00082e10c9e111a075c00105c209a40758689013a0ecc1da86152996428a1dac00105c209cc04e82691e8219aa1d9c00101d60b84139809d02e2193c3c8826905fa3d0400086b705c2192c04e86870d72193c3c782690bf21e5c2d9810914710bf6210800684e709a4306800105c21e4404e817100161de400082e10c9e2d7c3ee927d17b634f2075c00105c2192c32787910f1e09a43cb82fd04e61a5c29a803124da187c0b884b30b521de405b87bf078e0c5c0c7834f01d60e7c5c1427380020b84327826904e60224ab042fd80020b8432782690c16183417e84b704e709cc03d85270d4109ce139926d0d420204093c2bb024d09cea5082bf04e50bf6000879704d20b84328860d0c96193c3c887b90f7e1f7417e8697006249b40b88d3d0ef23f5427c84eb22ca14ba17ec4e909c200ac1fa8d3c85c309a4000879705fa0ed435895630fd23034170860f0c2e0edc3c98c270f763c641ce83c707650ede134845705c10ece1d98b1c8747021403f82fb000d0b86000879704d20ed4358853b05fa1fa4170861f0ada0bf400083b50d621fa43cb82690a760b8430f83b70ed218f448342e18a761bdc39e82e11a323c0431c83a2876b0ed4a6684ba8abf325c6e344bb84d20ed422bc2fd036e1d7403f82fb2a1213cc83f43b585fa09a43ae83b50ae215b46b385e30ada15c43c980010f2e18343f5874b21f231f435586b7271600ac1698b3f1d720f44a7e83c2876b000413482fd0eba44f422b87770d56157c6a9913d0d56157c35c8797291214c429c844b13b2)) (q (ReplayFast.packedGroup 6 0x2fc48608e731d52390c25a849100ca019c0718df70152187404282ef0d3209aa721c5670b66390c2d64ea9a406124265ece7b0f320ec42b390b3091a2fc47548201197a01a2754c64b0ace19c463f8cbd81ae34521d8d0b31cf625c43cc8c410f7e0e247228e510fba38fc2438ea9180e32f424b84af0762187420d81b115a63ae693e8e0b077d0ec62fc8e45090e1f7c2b387991fa239cc30b90751faa0ec452d896d1b863ad656e8cf315b10ec61d8927d29ce1de42104ea99cf625c43cc87bf07123aa46fb88018ace2002754c5671c8706d47214e459c8a392a73dce7b0ace1e645f880d31a293a1e92c8af31556240c5624e7f8ace345273dd0b30d721b3c7258e451cf61e6472886cf0f6e1ae472581151cfd3a16a1980689cff0bc4a994e7b8ace1b1436786b91c9639142c481151eca038a739d0811fa1392e2b387991c9539462b3879910d23efc3de91ab0d720e247228e4ba23e32f2722c5671c86021c0da84b92531390e91785889c7f1b2c3ed8fbe822742fc6108e09014a044c7e8861d1ec614e412a92b28c7b15ac31e4e2d8de240ba70ac20500d138361178c0a9c170bec1894b8983d60c3224fc49b093e2e226ffc78f2081371e3f48cba9ad711a42544d098cb21d6411482810476218a66fd0ef0f9e0f9c3fb4c8d8c224ac23ddc7970d721eea387c4870b1d169632786b9076d168e9d6857e89cb193c56d424d84de09b4171820c820b01a463f8ea8805f00f41cc8dff05d24c4c66f8a5503a200bc14e828f05363a3c126402f807a041c17483992626337c2728069005e0e64067810489cb01940338559041a122438785a309c907fe1cc803d1ad5041e0ff803d0732041c0ab80d112b507fe083803d073211ac0ab410789ba50ec0ff8e0b020e1b3c025929b167507fe70581070d9e012c1cc803d03fe46d4090813f05ea341459d45119b2e1e9a0ffc39903fd041e1cc810703ff0744a1d8f26820f382c0768399007a50ec7938c8d0a2207740eb8ca90b4a38e42578529005a13ac17a81071a0a55140ff8069090e371a2d2c511191a382c1cc803d05ba09bc1158d09021216942d495129c170e6401e86bb1bfe3d7471c84b1287614426ffc22d05ba09ba6e3cb2d163a2d1c5b2926712aa370668888a49b3f022404282dd04de01ec22e4511873200f479384e909ce075c2888d8787c64c140344d09846e022425f4c8d87321e342a78d0514730f445704105820a074477340bb86de02ec1844a1d8c961ab433748858f8e144c324483d81c20e5c935815a8f0f23cc62188d9122a133c98186348e870f9c3ef87c88cbf1f743e345fb85e60c7c8c180e1053a01a227cc1e7054a0a04113888505b1128e3b2857e875f089c43688710ffa01dc2fd84a30b310b1e0c78c7e8293192c79040c3a3c20c1a059cb5d16b6052406180b321c62d7a059cb5f058e05240618ac30bf202cc27c83e70b4e1e9c4aa8b951a222b6c7588b05151a0d841d7940921322d4a27cc4f90b4f44e42e78b1689f317e405987a712ae25744aa8c431c4a30e45ca8d1115b637d41eb8b171372280c5a08aa9160a0d5c1d794090ee21024a9f93450dde1d5c3ac85a7214d0ebe2fc864b0d5a0ebc7a08b272942166424b869d0d421e341078f19065a187c1fd83bf02e2020a059c42509f20f9c0598ada89f313042d587a712be246c4aa8b95187225747128adb1bea2c5c5018b4115523e8c3c38a1d06ae18cc2f9819709f24d1439586ef039612b43b0828304c9065e0cb8195065d0b1e5af82c7029113e62ec85490f4e2574712875715b61bbc9a242c78ad22b6c9a28c7f0e2a05a484d84f90bd905265ae8b5f018620f432f8b5b16960b1c02584250bf2502458b89b91406291c5a08ac315b62d4c6e885cf07ae4264646895712ba25545468b27198e310c7128bb11872185c30a8d0f0cfe1dc49cc820f07f6102416e874315520e341798c9b08ba09bc68281491d4d1d0e7ee953d2a7e1ffc68442c7a8121d0c2fc89b9148e2d045618b5321322a346468b270c2e18549cc82dd058e0bfc1c68dc0858f2aa41ab87a91cc225741078adb1c4a103c9a282c70dde0a4ca718a390e3932362e187a7186a3b6c4ae84a7094a2e8c646483d81861f944048ada80bf1f9402f465f8186361c5ad8b4b0cf220f430a86170cbe2b6c9cc840f1b3d197e33c883d0c2a185c2b684250bf22c5c5a08adb27322aa46e883d712ae25744af8cc71c4a246c32f840f142a39140404daf94622a3232fc2a31682291c4dc8b051f461e1c23e8a1d0be63b4c32f87611fb20a043ff483d884a17e45b487a712ae25544af8c431872344448d8f5315b60f5c58b8b4115862d2c59394d51bea32cc07f94431b5e2aa41c782f31e32341430f80b90a32006c2be847d0be620f26d7d00f13720d5c8378daf0de6207c256885b207d36be6d784ad03f235ea6c3cd87018537069ca8fd1283a4c449a285150d4a0a745f78aa89b5b17745374d9f9d76326a6c3cac31b0e0d8c1ab8adb14de52045544d878f52255c6638adb268a2d2c3778aff9dda4e52061cb5d1b0e030c5af8dad0c1e182c2fc88fb12da32d49bd87a916de48a457f863b1b3d36b63fb8da9a4f62b6a6c3cb5d01862d6c5af85f91b0e182c6d488fb12da32d464287a90f4e499c6ac835d1571361e2fc8d871b5a2af455b93c711f5) (ReplayFast.packedGroup 6 0xbf43cc8cb7a37a345217ec2fd237a0bf400594cf259216f47bc8eac8da7155c79a42fda99e337400582fd001a00c471c86d329624ccc68a85f901361d24392800b0f52255461c88bf117a4e6473987d88da7533c66e800b006200ac71c92c9296a32dc2de85cb1d5a40747ab905b0da61ea468d81dd12ae4cdc0a98cc719a202e406e8da109c60c242ab81eb03ee01a49dd8fe127313d5e9148f7e8da71b4ca6792c90b96407400585bd1d5a33742c480b901ba11041e3895b117e0c4c3e7842117223c441de46d38132533c96485cb203a002c2de8ead296a337417e803100563d741c3837d266e416c3d48957198e3d5c47481f70da63b2c27346d380161b4c04e92f51aa53686236848b1b4223a27aed4cf2592172c80e800b0b7a3ab465b94b519ba0bf4006802b1c7229540ac8343037607641fd87a912c2204421a8439078e256c16482d71eba23842c287cf04ce121c5c8829d0e3933760058031005638e41a78cdd01320d741b4837512c6416c80e941302ae4b2406f93bc99bb0d3c0058031005638e466e88e11a36504c86c836306ae407482d81571a16041c06f85aa9a37002c0158e39259232dc2e58d0b203933761a7800b006200ac71c837706c240744b181592826077465b42fda99e002c0188e3905fa3ab42e785bd226e4b24a6e8f7e85fb533c00580311c720bf47b8856726650bf666e94cf05fa002c48e85d9226e52d468d94b085fb533c00580310056139c274855d226e32dc2e785dd29623ab480e848b0ace2e0417e4f71801600c401594b5196e157435984e89ecb002c45f842112b6418445e4f5d80fe020c0408f57a15e3dfa66ec04b1efd1a261ab83270f4a1e24005895b117e22f434c8f570f3a012c66e86888d33018c13b92308d13002c4ad87a5226e194c3c580310d124a7c05e82fd0d321c4c2738ead268a47bc48e4f578f16002c30f8f49a53e22f24a5c7e3129539ce3c6878907f62e9c13b8e7300d213cc37287071aa539ce3c683fb00ca41846a94c4b8ada544a05ec6230c3e002c01880bd27ee1d2e07588be817b002c47486230c3e026486c84010bf2533c1ae874b1d5a3ff44aa8c3922de1f6405e87fb936e1c943ce809a817b17e41ae8ffd12aa30e49cc8b951af2255c62185cf1ede10043ec8f0912be246c805896110223344663800b12b622244bb8021273e1bec61e905b2422207440f893d1072220c32b8d7d045228c411382db017a1cbc6a690048e97188c34cc61f0ada002c0188e39272a4ccc02582fc88b3026486c8401001645bc3ec93990e46256c77b81e085fb11b489b94cf001622244bb861d0bf223a417e891d1f9e430424884930bb213ec8e587a712b6255c4af8cc712364d343e787c70cae312c1e383dd07ae1fdc144905b01322dbc3a68441216a24f217ed4cf0016436417e87a91e920d841ab836311c2416c083901c85fb002c474846d12ae258466388110cae196c37788bf1aa607ac86c8689299e29540058c3d20b60d5c0fb88e104d609b416482fd013210048ef42fd87ae11643e6427388020cbc3ec80ed0bf2356c24b85b483fb14fc200843508720a0c10c85490c663fec31a41139c7e2d1c7398ac90ace044c3fd81fd0d62432c17e858883fb19e4549859115ee29d41ad8401168e283c4e28b630fea43247c18c19116a2c2c13985db0a9218040774113968e39cc3cc8113072a1a649be411383fa2d643cb8db90d720e7c3dc81130fe907f65a381fd0f321d2a1e9c4a1226233ca0fec1fd073e46ac3df86cb0fe907f657b8b4714ea39cc0e48ae116762d7c33c8ac9155e2bdc1a8840103fa0f4c1e38435116a223c1838f3981722fc20fec61703f90f4e2b38f3907a6354c13c90d11a290f4e29a84af07a53ce62d685b30c2e18540f78e391a561de23fdcb59168e39cc3cc8a7515922bdc549821b1e722abc1d087fb046a1efc44e86c90d7a321c5858b51006a4c7a79ccee112b5044e79c85670226162279cc797066e3ce2089c6b102262b847a9c56727e9044e17e83950f2e0cdc325943b1e7230840894f3999b239cc3f38b468ef739cc5a342fd8f2e256c06c82fd07411d2e79c8e72846f00f4ab28edf073e1e2c3a58087010a46fc3bd823719053d2e2b48b3a9e7346544ad4f2f896616d2790cba30d01272e4e5897b04cd3c1e1ae8ffc9bd70bc492e49698f3a16a40da82a68afb03142be41a98f3225a2093c39705e237ac82981a9024d3c0e96c92c69e031e5c3258f8f1dff482c3514efd845e1abc3ce864b214613ba77ac78d0f120e3492e4ef1a37e3d8c31f4eefa5121622700c79b07123802775c7eb1dd53bb61c695069dcf14545e846678cce4e52770c0d90ad61622754d1f115e139ee478857a9ce72cb453a8af723762b22728c56917c9390e0d7841e876727c405283b29c7f2cec0758ae08b0f1e3c2c3421381d62cea077c0350392213c44d88d70276084c2668fdf1f8203bc2348f709bef0f0c1de81af240d36367958b1e997b2aec2008ae893d31be43858b5e91931ac43cb87b90fb61ac4325879709de0bd48e6879482c30bd40b093ae8d331b2c62044b99c9612e4043922e87632304464882900aa148ca1442efa2aa36341df41138ace162407190750ace2cec4f48b5e81c732f473d89711ca21e643df83890fba0ec4089804118821f7c71f85672166))) (q (q (ReplayFast.packedGroup 6 0x356c33f85210b2e088c41942e180560cfc4aa8c3905fa0b849cc800b064e193c22cca090f1a108e45e8f650e0e41e2173c00b05a622fc2fc8699253d0b86193842105c2002c39186850d161d1c16988bf0bf20b9c45e42e1801600c452a86a105c21c8c3a3878b0f1a0b4c45f85f91e263d2217ec00b006229542769398817b07a4a67814b0f4e0bf439186230056002c6a9916f117a4e642388327084202f43c4878b0f1a1a645d38f65253e4cac30f40bd92aa2e5417e87d3005602640f494cf08e20d7419683272732002c45e84231a2230e40a5803114aa26dc9cf84ed0096026c22c867b017a166462592c888e34e6400588bd05fa1f4c0f4802b0132108c8b78d5312c220444af891b0e46188c0a5803114aa258c8b689bf0136012c392939f0df61144a99834f070e40740e4843908e218ca228c7890f161e8434c861f253d108e3e882fd9aa600ac0a882d312da32d419f42d3813238e452a800b22de1f641fd8401117a4e644b1916d20c24bbc1a680650e0e13cc3c4949f2299054600585f90bfa4b2445e856d1a921e343d0842112b622fc91993988057002c16981e9299e002c82d802b06ae0bf44b1402b801622fc01583d71aa500ae005802b117e22f40a8939903d2533c0a587ab12aa30e417e90d9172a002c2118bbf0fb24b244ad85f90ada1262211c2fd03d2002c1fd895b049a418445181692299093638387ce82a30bf486c87d303d2533c0a587ab12aa2e540058bbf2592256c38987fb001900ae82d81e9299e052c3d582fd21b2002c4ab8cd1005638e452a901d049a0e641e38305060e07ac05c826708a2054217ec00b24a25162126c00b12b60bf480e839920b622f440081e9005629542118cd5117e0ef41df938f11c209f40348f1b1722093402586bb02e61594a8044238016200489b81e9299e052c3d5895518720fec21186030fb21c8c9cc87131e3600344748689136d108e193842307f6002c45e8801226e07a4a67814b0f56255461c939912021f642fc85fd259215b4a89929f0f121e7434c87130e912406400939903d2533c0a587ab12aa2e54196901d0732002c45e8d1112ae334401888890056008452a87230fa23c2449f8077120225042cc867b01361ccc35089b70d5e1a24474493f801600ac52a872f0e56026c989939e92033c24196832f04723ddc4168003014221bc184822703d619e4025826c91c30b8c147826685fb40741cc800b117a07a4a67814b0f56255c66882fd175e23840b4800b12b645349cc42fd83d2533c005802b14aa256c9cc83131b7a3ab422482fd04ce012c35d86af03d6247451e88e891c340741cc800b117a07a4a2c8baf1aa6228e1e087930e26228c0598dfd0f9d228e3c985e89003002c4ad9399117e1f941eb89010f991ed62ae86cd09d11ece17486cd1d5513b635a84ec867f07a4a67814b0f4d0bf6005802b14aa09bc135834f071a0e640f5905b1b9e40720f4c1e9226e002c4ad939916ce22fa0f4c33f0c46187c00581e905fa24743d987970d6e0b823d9c00b12b622f49cc88bf00021d2e2b4849993da4a7a17ec33f2592002c0f4800d05fa0f4c04d42fd80160bf47568797013a256c189849911790bf6005857305f90cfe3cc800b196d07a619f800b03d10cfe00582fd8e9622f2169c9c31aa507a60f4895b0ece3dfa0f4c7db1aa5052e71c8a5500160bf40a5939f03d24074169879b1f0e0e2ca9983430fd20bdc20f42d3867e07a480e814b273e002c17e8cdd10024b2401589ad05a624742e09136867f002c17e8cdd10024b2486c81e9203a052c9cf803100561ecc1cb839f20b64cdc19f91370b82247436484e708da122c474814b273e0bf400588890042256c451899301350cfe17e800b02964e7c3f3893f067e256a3d9c1e9203a052c9cf800b005638e40ac81570316256c0f1844d8fc20cfc49f41e982964e7c00582fd19ba20049648031005617242e2891d1a2a44da0a5c00b05fa337440092c9029624740f485c11b4244da0f4c1e9029624743a682fd19ba002c0158e3914aa1f0c3de87890f1a1e6c3cb879921b2026c3a492c909421c942e085c9226e40740ab82d301be0264210905b08020d44736821b2732238445f86c513962e9a0f4c1e919ba002c68d895a83d3052c48e8cdd05fa002c3d98e7f2592170489b8da105f9052e3a682fd001600c401581e90f6a052c3db812d076a354a0a5c00b12b6337417e80091f06026c3a681e90f6a21a499b800b0f7238e40188c0725921884392814b226e171480e8f7d1f0e50ac04c414b8c86503c2c7814b08991ed666e82fd001600c4015878b0f6a1e643d9812d1aa600242c4844d0c42052c32141e985fa33740f480991aa61f7c68dc0091efd07a600582fd19ba278404d874d084a07a499b8dbf1a36258ca9983131aa536fe3cd947d21b136863ee8d5283d3002c01586cf03d1346e17e89e101361efc367947d266d277692689dc99bb0bf4005802b1d5a337496485bb0b7e247480e8da1290e09a468d4da1801600ac01882fd1d5a337496485b9226e16ec48e8d15001a16fc80e834f073a0e2c1cb839f0132436482d933705ae368436186b711d2026c0fb821b048621dc6638cd11b7d368617e800b1d5a337496485bf203a0e2c1cf802b006216ec48e8cfd1e02346e0008f7e9a2b1b248af4cdd8016) (ReplayFast.packedGroup 6 0x156e37e855b0ef9118e940841108c519860ee8aa289df1e7c11786b508e113b60fb83531b9e30fc6a144998e7a1cec00544918fca2f4423044718c9e448a039c59b0b32040403984aa88df15a43cc90b317e21e548609425266a17b222cc37d20a5114601e87b4889b0e4c01e86c7127255443c682f509dd079601e8fb5021e36cc0d581e488471e746808efd045e2dfc5f181b3281a0d2220dc025004e0f6619889da867f0e6464e42fd8d8e33d2173cc8711b2367479284ca849b1d4421d41e983d20c043ee87cb078e215c173889318ae093456642e79a5e39a4559424d8baa11f46a541e98fba215c2b98f8302a3000456940d587223152015c5150b0900661ee82f319161f743ef87db03d2006433c815105fa03542b580d900560c7c4d9837f22ca1edc033858b11f212440b586970297022421040d582a207a40a582e701ca0354126833e82a30f740a88f1b067d05460f4816502a10cfe17983dd07860f64a644019867e07a417980190f3215bc3ca841b0c962cca20dc0190f320bcc0f4856f0f2a0cfc0a583dd00560b9c07283c307b253243278b3287b30a4c61e42e785e60f744d98067150500ae17e81e90ade1e6419f8c8b0fbe1f7417983dd01b23794071841b273a53f421083c3011202b47144019867e2c7c645833f0fbe00ac00c8ae880573b840f4401987ba0bcc0a58c8b0fba07a419f801900560c7418f820501ca02aca648cef0f360b9a015c14b19161f7419f837f05cd006664587dd067e07a43ef814b07ba00ac00c82fc867f07a464587df01d615a45e48d3d0cc220bc7ea42fd83d20bcc1ee8c9b014e44bc4d9401985e60bf4173837f063e006451a4313a3762aea17ec2f301b2379418f89b306fe019c14e828f07b237dc0b58421011213dc3748b3480332cbc1798a67166646ec55d837f06824b1c18e831f29fa0062173cb2f157646ec53342d38fb21c9459b42b9853a0822148c0e117210a2e2c285890a2a1a92126cb91187907a6041808100fe07a20a8cc7f1879052e17983dd072e0c7c06d912501d630f45c88b3480571f7c57487df005630f43ef8fd101c22e44578409b89661adc70480999ec604b2015c0eb15d100860e485db0c69002e6a9800b013602644e1905b00424cdc01588e903ee07a4a67814b1f42255c6688cc706da22244bb801f98ce19648e5830902fe0a2c00f409b82a24eec015c02b01364e643278021001622fc45e8ded17aa081c1ef8f1a82a34e640058a551c7200ac04d824d03d2533c010933706e60ae44b0881112aa30e44ae8e2512ae310c212814b111225dc148891d05fa3ab418982d30bf2054445e8f2f2592478c30282e70e6a00346c891491ade237c86942e78056026c327800b05ce1e2c5044313801600ac04d93990c9e295421280310e4626fc22c42fda73200ac04d864f00162954212803106260bf439189bf08450a4632993990056026c327800b14aa07a40108425006213041488ead06260bf439189bf0d421b6c37d86e5117a13cc7b242fda73207a4a678021266e0dcc15c89551872109400582d3117e17e43a588bc852313040f494cf00424cdc9cc83730572255461c895d1c4a255c62184250056026c0a5800b111225dc23e82910e461cd4169800d1b1e05446c886f10de636dc8c6429183d2008432993990056026c327800b14aa109401889bf0d42282421086db0f1a1bec37386e5117a13cc3b7906105210ae60f494cf02961eaa126c8bf07f610044b1916d0f3e0d32015c00b1c72295433c824d05fa258c15c83fb117e45b41a688bd067e054489b895b089a1d24015433f867e07a4a678021266e093404c837302961ebc4aa8c3905a6354a19fc7d30573002c17e8963117a0ae496487a10e190ae60f494cf00424cdc126809906e6052c3d789551a2225745d8800b0b220cfc75682b929a61f4467d42b980161644010933703d2533c126809906e6052c3d782fd117e45b445e895b12aa30e49cc89631c72295448e82b9226e187c2fe87d90e461c94228939f069a1bec3b187ce885f29242bd42b98cf207a400588bd009622fc4ad8021049a4e6421786fb0fc215743e683df057110be005895b03d2533c0109337049a02641b9814b0f5e2584408895d1c4a00343928fab230e364219fc00b117e22f44ad81e9299e008499b824d01320dcc0a587af12aa30e49cc856913da215c94f85f90c3e1f643f0945285fb07a4a678021266e093404c837302961ebc4aa8b9508dd0936010933703d2533c0a5800b12b6270c82d836d0f5a25744aa8bb1172a093486c8dcb0fa62ef2126c00b117a4e644ad88bf07ae0934a8742e18436323a05ec6af0c961a8a010c0211aa500ae73993988043002c17e800d05c2258c19f8955187200ac0188e3914aa00849cc89bf01361c9416985f9117e22f48b680bd1e264bbc94f40bd883e002c0188a55137e026c39282d30bf21d8c3e78b910e1210ba010c00b05fa0b844b1833f12aa30e44ab8cd1017a07a4a67802b013208e40a58031111225dc0108e3914aa1c8c3a3874905a6193c3cf8b7f117e17e45f088e922da22f41b4834d0ec64ffc3e785690dde134c75642fd817a11c489b42e1867e25545ca8c3912ba2ec405e913700560b8404d82fd273e11c6005844c85fb026420081e9299e0d74005888900421c94169832f0342)) (q (ReplayFast.packedGroup 6 0x1e6432583f90d371c6404043f98c961e644a086c501c6115c34d8f8f07f204541278851294216dc04080af1d7a2b4a34dc6c50f320ed456a845701c61e6436289710966192c5f581eb04061a6c25a8e31008213841a78389159e21444498a5d1b9e2a5a449caf10966236c4498cbf267e3344459891b08ae2b3c56e8a2313be2b345588a5d039207f234dc4b301c6192c36280810d3624743cc871915b512de32784b720ed2f866de8ada979329742ed8ad4975f00645694b8d9a2247ea3edc89d1762321c44c8cc70436358c0fb931f0986196a05bc0b70101115e22b87db22425442088cab11abe2b3a016c1110059115e3ed87c6849f1adc25984570a72093a5bfca2313be01da559c1dd0fda119a53bc79d05e2364c0878e8d1d3d18b635f862c94d329dc7b68f6b14d22a1453d8a93130605c4a454a838f4e336c5fe4a69881a29ea51ac64f1c39282677f869c837f18c40df862e93870f9c4dbc7e50f991a4e1f78692923b3bdc48e49b38bfa2a7a4c9c7dd2a0925de1ce925492d7192c1ca82031ace09c414c82032229026604c812d0b5a16d404392488a5b1b0c6e984b320e214b409642639732098c62d4969822a3992166c74d0b562e2c166496381b60df418f495b8e2e35fa4a0c7df18f524fe70a831c9273193437c8f9685db118423382b705d9247635581e110a1240635c897091f30bec3bc48e9836a002a470c64d0cde19c45cc89d1117f316c29986e6917b33bc17dc2fb01011cde39b87390015228e4109015231d22261b29026910b1f747c34149822a052205dc5d71a6a255c66880c70de6006c063836f00c2195405d830d0306463a3fec727261a1d5a0a5c087029511d63fe8475103d20be17983c290031cfc4b547fb8dce1bb428784f68f6b06dc0054787a0ea0efa3b7c41724391db61cb80df02ad1d8e1ce8c548e97021c044841e8e8f2e34767473daa7a1bcc684471985f63b22386c6f10f0e15ea328cf690ca11bf66638c432a911a4e75187c88ca32a845748b2f1c2e299a31bc799235500862a480208ae34af42c480d781ae02022b7c5850b12121c83a9281077d15ae1eb83bc8a572f2404045138fda1db2270d2c1010a194221ec56b01010ece0d38190849f4ccc4b4940283bf446c5958a730b922c22052d3df014a04562b78080814b02b49ef879d0ae216cca01860b014a00b2056ca69282102962a7824f0d764f7c3ce85710b660454a0181b5014a13840ef80ad05ea10f43ce85b3007e500c0da80a509c20bd41d983230412019c24a84e30a56158c31b87cd167510f63ce94030b6606d41d9879d0f2a39dc32783a7087a2e3c56d424f8ae24f7c3ce854f280616cc0da80a509c202b417a83b30a7633f4327803f0d26093c28946938ae24f7c3ce854f280616cc0da83b319fa00fc29d864f014a138405682f523da0954289d2b30a72002c29382bf078a2b6a270c3b30d66126429d8cfd0d4200fc12a824f260d077e9ef879d0ae216cc2a79403036a077c1d9c64b0d5a14ea0efc54f0ae2077c14e82b90d261aec38e85150a2613820efc6fd27be1e742b885b3014a0bd4a0181b50a9e0ecc34986bb1d461c6429d8cfd03be4c1c19182550f8a3d5495988850a7218721d9c11505ea0e9c1d946fda7be1e742b885b3280606d42a786fd007e1c3435682b90e7a145475f473d814a0bd49d9470d8a76192c67e453b8a760a9a37ec2f5071a01f434987190d5e1cf2349d3df0f3a15c42d99403036a193c969869d133e1aec1168f4f1e6d15c69ef84b30a9f4b7c5398b1b0baa2c2226dc4db163616ac9dc946d1619136e26d85ab2772174ca368afa89b72c242dd85cd19022caa06cc0d101b111ae3c6831c864b1cfc3a0800a81b30e3403e80d91b0e143c19242518d3a09443534325871a0c9418f43e58822002a192c2f31c9e2cea06cc06500c60f9406d93190e4101f603e80d90e0e1c2404192a881b30e3403e80d907ce11ac18f854f0f260c92235c07d01a303440404325a2d21e5212ec031133e1c3403d416d81162b6a08fc25d08cd03663c8807f88d6341203ecd07071a01f403f879d01020bd42b78d050f2a1a1ca17407f80fe4b1c966929b014a347203fc6fd01b201f435787e5071a1bbc03f874703d62fbc569407f823e01f43f287e30dfa0f9c06c838d00fe0c9418e80e50f2617a46c580b280ff1abc14e825100fe05862b8808080ff01fc2f3952d0dbe1b7460d84da80ff3d04059864f0f2a522417a807f0015047e37e807d0d76010435787e50fc60f9c06c838d0dde1e2c3c686930a9e0c740b680e503d6047a03ec7e50fc61bf41f380d9071a1bbc03e878b0f1a1e7c3ce854f1dea0c7407281eb053a047e3a385ed0bd2143ca968f410a62047c034800b02c2136a3a3d3df1672332c7b4874712aa344432c8b23162629ac6598abe8e8f196479687468e1b06dc741407d87ce0e3403e870d25460c7a3a3d16b0f551c3603e8fc7172101f603e87e307ce03641c6870d22d21cf6325925c8e1b3a8ca56871c80fb036438387e307ce0e3403e8d0501ca537c56d407d8f220bd403e46fd8f2e1ae4352c7df18e507563f281d51f66118206cc0830d12145404080d90ad6163234bc0d9010301fc0404689871a3d7c1f18e8481070bd48bf408181060204005468585e62b4a33dc7350c9e1bf43c0850b0dc9) (ReplayFast.packedGroup 6 0x159656b8a97159a31447fc81f9132a288c2f8856498a32b5c4ca8a230dde1bc4379865f15aa15967e4881718a1136e56685d315ae11f46db84db0cad15162a284ce89b72b5c37886f31add124e5698adb15c22b3456b847d0ae61d344ca8a2321de31bc37786f10de63fa424984f30aca188c3ee918d15be136c6db4c6f959a34e456b4c51959a2b5c23e8dd902ca2b3456d8ad708fa1f3c32d83c7152e15cc00087970c9e2b2c56685cd0a922b5c23e89951446277c9d481f70d722f6c2c3879509763144a1886e71fda1c8c01b8c6f130935be5668a23132a46342e6854915a6188c40f881715b62b8456b847d0ae61d346e8895d11b2133c5f986570dde124c2b28a9703ee1c0c01b45659fd253a403284f30ac9359e04183229ac704546c98fb504563d3a6afc5f90bfa3edc5684d5d8c0647a26a9c38703c9228e060830880e7433c1b681f7146228f432d86f31c5a11dc4518837119601ca6a8c4971d6911d632c865703e211d268cc2d71a9a3fcc68c88291c5a399a6a5cb6f26d1350e06985888ac315842948611188d33c621e8794987f0d646ae421faa16087a39ec0530e79049e0188126846f26b411b4c1786a230fa541c5d915052ff60418e768ae310f42b84bd98bb22ff25e4c5b919e12e165ec8b6e874705ac1d14a658ba229924e2c115285d258e17889628edf2d9c63d470585ee1dba22cc2f108b1059689e8c7a81030594040416b82d60202067c0cf0101034e069808082e305c404040a981520202055c0ab0101029e053808085f30be404040b18162020204fc09f01011c0e2eb93748df300f45c246df966e2ccc5978afd0e4a35ca31ecf1d010113863928dca88c3119c31e846089771e7c8458080812f12ec04b425b84b61382331cbc915990ca63928329168d0f565a38b5927e20ca65968663161509764d08cad0652499a0b3c1670101057e2de8f9f236d03a6074870115c103a607483d501d503a6295825d0c1e183479f8169001603a417d82790e0623e494093310ede1784305815f0e0217e45578b6516f602dc59680ed22063f4458e43d59e7e05a41ea425d82be1c0437c852b1e7e05a45b18b4716ca097458e83d58ad217b436f82fb2662162212eca53141e2abc4e285f902ee173c3828d4315920d5c3d5895712aa257c4b08cd118722e5448d88111bea352c2f8825d08020f248ea812b1f92305c5c3425d94a627140bb8af704ba0a1c8e4425d955e2b241ab83d504ba0c226a5c6310c5e065c2a090a707920a1c1dd81ca9a8705a46a147058bf205a43828ac91a870aac6a147058b9e294c50789c502ee0d5c38282650f562bdc53a895719a20c1c12ec0b904b9350e0b482f70ede002c20c83c50dbe34f669e80808e0b0da47fe8961102225545ca8c3912ae334420080591bea405c09584352422079c0e0900282bf3cfc0b4870502be1b7c6a181610bdd350e3828f3f02d21c0c8bc82f30ef23c646a1800a82bf19340af946e9a8719349c8923f0e0635425c4c60b0ada17a4a75864293eb1f3c33b83c71711259e0ee8640812f002c39f8096880f101c78487d88edb036c94d463d856e4ad217ac0df253509760eb913a801b09740068d42824f043c1c580431f32049c9b3400d966e3f44069800c834f14344b3412181be0e5c021883d1be61db40d3863d194604844fa82f5091a45d48cd83208c7b1db41cb8df3034e18f497f81209a93037c9ed4d1da1823f3c3724c5b86a63eea448c21b06a643a23a2d2290001097612e8d1d155648a459b425d84ba1d143ef8b628e8b1d145a688911a3922f64288c7a91232b743cb8b3718f615a445e474584ba1e5c3a28b1919ae2b745b187dd11222b141c582f713c2010c0f1d4d9068e05640ab8e8f01ba078a448cb1916c62bcc66b8a8f11220f1c59b8be398f63f4406e914c912307dc02c889117822cdc76593948e8b15cc68e410989ba285204ec09d0d0e0424999425d96c62b7462d8b3682f70c4463d40318f2e04541c58fb5170212d401881b704ba1e440bd40318e8a00c212ecb81096a3ed40db817b17c60be412e41478d6e051c08a824e9a87000459b4d2f8f3200041208c7b12b22f6c0054d1d95ba03ac59b4ce581c6339268dc0df233d34260e3863299fb1e6430589711882425a672c7991f7e33763df839b0fe9336e24c86a0841b1ae41c4820c99af0e7c6dc42418ada0434120424f849e3392665c6b907120c54020820da256349c14a820c996f297456a8c9d956232068dd8ad08ed71e5c8b345658aca3d34043876a8633063c14d831907e131ee59a8b5f15b64914578801918b61f744fc80eb0ad2115c2c28fd108da4c4405c816902e205bc83a81e318f63204071839f1b722d6c5938b5307a62c1476c9043024132065548b4b151a07dc32d83651f8931ee2468c7f24fd316e00480ea98970e7c3dd4c3f8802335a60dc72d28512fae22b8b3a934f1f7459d491d876a2cea057c79908ae193438083110d5602bc0008f9b0fba269c08a891c934f1c04326831b22321b9248ec5ad0b6606d47a2861d0a621b92057c3110f32159c67786ab1c9602bc4d343118e021a6c3cc8c0f1126159c3df8cef062251ec7058fd111c1224e32687010cde303c42893b70032424234dc69b07f2038c0a8469b87f21a6c32680e300022cd234dc7990d351c666078b3487f3)))) (q (q (q (ReplayFast.packedGroup 6 0xfc61f8829715b2531456e85e31ea201cc37c89dd09161b0c8b284eb09ce14a4aa38dff19e91be65658ad514f62ac41ac821b159a04843318a5d006a14bc0e48d9d15a221f46da8bf08c37315457045e395b20fc453d8ab1298a2b7454b84d304bf1c9412f4575a49a178a1f8c3f115a2038c57044fda37612521f8c3f1092b01cc56a43f1892a2ac47a88acb07e246ec52e44d39ea22b2a24ace01052f53140a88ad915ae2b743928ae115a615a414b849515a2038c859937708da4ea432d94271242125c5fb8eb4892b2b64392829702a231ec5f687dd15aa0594565857315ae265451189df07a62b348218fd114f64ddc06b82d7152e4ea4069914d0c3629741e388b513a90a5e0a88bed0fba2b540b28acb15b22ac4477829701c611966408a5c883b1f743c585850f963b9c3e343f195a60a5e00087451ea22b849c0839f18f62f8c9ca8fd127122e4418c83f102e60a5c6078271007a43021d5cad30f3631ec2b482f919dd097e1b28ddc83d307741c1846480e72b8456d830103d22b4c32f8adf04be1f8457f87cf083a2a5c0398ad70c9a0eac5ea407395a607a4180865f15be097c3f08aff0f9e107454b8fe909e651b45688acf00e633a4236847d0a2e155c566441d959e2b2c56982ff06d23a5c37c8b9f09a5097e3e381e986021c0456b8acb03d22b4c12f8adf0fba22145f687cb21de29745c48acf00020f1c54b836715a23e0ca9288f484bf2b2c0f48ad30e022b5c37d870717221bbc57f8acf00e6097c54b8f5505e2258c52e83750bae35ec5f48d3084bf0da412f8ef915a2441c52e41e9972205dc3808ad70df61bbc3118ab103d22b7c6378add15961ea44ab8cc70cae25844088955172a30e44ae8e251af62ac451189df28622bfc52d8a7923862b3c0d0851d08fe3f4a0f4cacb17221c0456b86fb15ba1bbc3ee87cb21de0f1c0c78a9728622b4c5268fd114f62b3c00081e9189629720b1c18f172101ce3d289951446188c2b981630eca01cc568846d08fa15d43d3895712ba334471284fd152e107452e934121aa373c0c1828723191076569860b1e6641945b7841c82c741145e08ad312ba1e9c3d492670bae31bc5688a5d220e2ac2039c9951446188c03985d3147a1e9c6db8957198e2192039c76515a215cc3298073152e2b4c2b6860b28da058c1fa8fe909fa1bbc63640738ae62f0c3f28acb06d201cc24a841c97870c043e38acb0dde0da45e187a88ecb265451186230b7a499c4ab8cc70eca36dc32d88658cae0a248c64765a4ce2574712846d08fa13f454b86f906d2314227ecacd132a288c311928b06022b745658ad309fa05dc5c890ac89fb46342fa86f305aa24243b0875910ca13f237ccae10b7a46dc4ab8c4319a2030c66389951446188c5698adb0df22b5c5bf825f231a07e474591ca84bf16f48db895715b6334437c8ad71886030c51189df141a400470c8d470eca0f1c6be86ef0f9a0584039816304bd2dfe82292368df319345ea8ec51e35030e06480c2883b1eac4ae8bb115a615b42f4946715a615b457085b5183a125c3ce8eb50fc2107224ac42515a62b6c57087a5159e175c9ab85bd14ba2b442b6938d220e058c56c804b156250c45bf93e7092a29ec3d4803d12ba13ac2738bb10aba3542269cad315c23fa454b865f15be2b3c56d87e50fc22b2c56e836916fe2b5c3d4895518722e54039825f0bae4d5c2de8a5d15a24e348838ad9156209ce392827284bf2b84569865f15be3fa454b8adb0fca2b2c1b48b7f15ae1f8456e87a912ae33447f38cc72a7a310c31189951446277c26986f104be46346c28d4680e72b843f28acb06d21f8456e87a912ae33447f38cc72a7a25546888c3912ba321c6218623132a288c4ef8ad30bf218ec3058a5b15a22ac42de910309a603b4378825f231a413c0638d8f14ba01cc56686f914f52dfe3268bd51e3607ac89483c718ce182c2de8ad095ff2b6c5698ae116fe2b5457f87cf078e0c0456585691fa250946a584f306d2337a6a5c0b9284a11042798cdf9fd22a5a57fc30115961bbc0748b9115ae4e0452e83750f52255c6638afe96ff2b4c5708adb0c462dfc6a5939515b61e942368d7f19be1f3c3e381731ade2a5c86a83c70fee319c5e8845303d6121c246804104e24ea26bfc6ef01d234dc56b4d4b8c462b4c570856915b61e946a585889adf1f3c3e3844f0fed352e2b480dd284a2e44279944096ff188c3d285dd27123f4452e84f301ba2e44a204a5b95aa2b8456d950308021f642128d6f152e2b545708ad315b631bc1938add14b637d43278d8715ae352c3d48957198e54f44b088110e5610044ca8a2313be35fc436887116fe479c07c819529e211d26c3cbd51e3607ac1e389ae9aff1c9420087a912ae25544b08cc7172a20446bc91e7045228c41134d6f95aa2b845698adb18de0c9c4ca8a2313be4a2c1808add159650c452d91d50c9e1c8c395910f0dde03a45c88ad702ee1ea46bd895712ba25544b08cc71c4a2e54408865714f235e48e1846d04524c94567918f08fe03e47e94c6f86ba31461808aca920b20a448285f696ef34445bb4565845e1e7c17c834c89b7173423e86f305aa2fe44a38d7089272b4c5708adb159a2b5c23e857309262a5c26d8adf00021e5c6288fd914f61ae45ed858718de159456a4c6f8fba511c20e860f22dd) (ReplayFast.packedGroup 6 0x3be48a8d80813753140a8809b0d561e5c0778ad5076a2b82077cadd034e096c01f8a7b02a2026c3558f511596297407782170f2e188c2378acd0cc60084173891884b7054404d864b0d563d4456581a714ba1e5c57084570d360ed45688ad523762ac4821822f1a020e24020825a81372b840a8809b0d723d4456581a714ba1e5c0718ad1076a2b548dd8ab120860e24020809b08ae05447a88acb01de1eec3ee8465041a2ac204dc1a714ba03bc54b8f5115960d9c0a88797007e12c455883a115c2115c56e8c53013512c60a88ad3097631ea237c6ab0916139c27584b10ac5069e07781510f2e335c0d3838b1f0e00c486589e11a82186c1d5ca97159a2b745688a7b042e0544565836505ae2b843ee8ad50a9217042fe8adb0c5e193c48b891910f238945da88671ae2083c39186ef21e240d20d3c1510f2e069c2498f7c834f2b84565815119ae03bc56d864f07561aac607870111c22e643379381034d0eae558815119ae29ec22b8add05ae03bc54b93a90986305a077c15108de03bc66b8269024103be570955701dd0c0e33882050ae103be077839115960e548b2834f08de2ac4181809b94ba2b540e48a7b042e05443a682d723762b4404d8acd0cc600d40108917123e213c43c8811027624446ce40ef94ba11bc0a890cb13c22b7456683ab0cc6134c3dd8a7b01de2f8457044d382a2432c1d5846f1562134c53d846509262b2a269c15113c20eac3318a5d08de05444f08acd21962b7407784938fbe2b82077cab106be2b542a481510cf226544ef8acb286246ec86488ef01de22d21d5c1510f2e0eac3de446f8d2e05441bf93ab05e20c7c14d876b1a8208221d8c43d0b09085e03982170607531456e421789262b3c0a88ae115a615a463d864f042e4bd4558421795aa2b4c2498acf15c22fb410b87c517c6297463d80e902a2193c0b28acb0e9a11948dd8a7b15a20ec4237421789262b3c0a887970606085c5708ad30ad231ec327879502ca2b2c28484fb0e9a1f3c7f482f9078e2a5c558943108ca29ec16b8a4d139a2b5c10786ab20820c447c9446595aa054435c8cd719ca1192181c493159e05443cb817d030606045708ad30ad2059463d8acb0c9e1e5417c8083156250c454b83511fd610d210bc4d30e9a2b542498acf02a21e5c2128303159a1adc3dc87f5042e29741d88a7b2086339464e43b195aa2974212874d02a208e401f809b15a246ec55881510f2e1adc3dc87f515b6193c97a856915a5085e0a889e1069e109466b8269071629ec54b8ab128620b5c1d882170a821cac0958e2712dd085e0a88493159e335c53d82d71446277c10b843309870f1c5f18ad2842f22d444d8d79042e24121d8c42502a2353445a889b1af229e490a820f01da2fec568430395aa124c56781510f2e13042a488ef09860c0c66b8a7b10ce399c39186ef15b6193c1d886f7080a1d942e0862b15a222d485980311946226c5588a97202e2b4c10781730d3d1bde0a884c110ce2b6c327854914f6399c377872d132a288c4ef80b5170e2b5c40f86ab1a8219c413f8397040d0ec656a874d02a2124c567830319ae130c2a48a7b1cce1bbc16b88ef084a265451189df123e20444a9838b1f0e35043fa8ad7016a1f3c20281c1078e10da181c4c309262b3c4778ad5098210943a681510f2e2974020866306061ae46728ad123762ac41c486f717b62b6a181c5490982265451189df14f6219c73380350e5a0c0c48f88dd0eca133405a83b109090c0e1b8803505ae072441a887f102204f468189d5246a0c0c1e744c389262b3c4778ad50a92265451189df1292253c4a8892510f2235c47e891b102218ac3b28ff5098629740e486330bf217f456890b3253211b424b84c48987130456a8493159e054466b8a7b0086254c1c580311abe3504568863315ae06ec6f98159152e4ea407683650496196c261859e92a705442498acf19ae29ec2128ab128620d6456d843315a60f1c9c0914d15c118ae260842515aa124c56781510cc618ac2e08cd715a229ec0188ca305ae2ac4a188953087123be2608ad502a2180439588ef11ea219c56b8945129e30e448d91d515622774331838b1a8127763958601187247545588151179a14fc56881c90062297247aca7b0e561804260815110ce492c4a28a5d18724754558803115a217045e648ef95aa18042a484c10e9a054435c8cd719ca29743318ad103922f3490d449382a2265451189df0ae612542f885f315c22b4c22b8c7b02ca2b745658039159a17342a483f915ae124c4908929198e249448d894710ca2b443b280b50a7e1cac0e488671a5e29723b2c603189d02d62a48ff5016a1d84396876490cb34442a485cd0bfa2f342cc842d0c66259439681c10ecb20a471643f98d56214201cc16515960544311845715ba1e5c4ca8a2309820fe456b8765024609a4ab289e1152e4ea453d834f07160b5c5588c17078e0f243e7881f0dde205c32c80391be224aa3b2c15118f6193c127862302ca2b2c65b84bb8c9e12ea127c6b70ada093a1fcc1510d6e05945658c7b0c9e1e5c78d8bd52a760a6c10383f92aca32dc37cc2f90b490b9e1b880350c96321c1738f9d1a050a5e259856d0c16500a0a8c29702a10fc607685a087571f74570429787e20eac14b45e3a5b2392a2b1c48b2a8e158c33b8067040d)) (q (ReplayFast.packedGroup 6 0x2202109c68715c2084c343c6c312a61a1c63d88bf8c9a303c38089d10cde22fc375414f8d861f744d5814e92a7006401c47638f361d8a4a7c2fb0f29224e43e90a900691f0e35588928edf11b483447218c9e3d4a352c1c906e204ea2bacc5b125d14ce1bf82f10d4903ae17b80ea89ef1b9c375853309ed053e0a787c70f721e6c7c1814d28fd053e0a6814f0f860e2ca8e8f830ede08d21dcc0090001053e0a78557029a3e0c3dc91a50f1a0ee4390857507751c86390829d05260a7c1918039014e0f0a20ec3bd0832105c005414f8c7e1f0c20e803f029e192220ecf631f061ee43cc91be829b053422b88b9077505363f38cbb0f161b247df88b9083a1f0c2ae894f1a2a05342c4495181120214310494f897e022429b92d0883b15743f386c9007e22e47df8ef087571f7420e83ab120e24b232fc7dd07561f2c32f85151ea9250601f84ea923f1b0c2458ec3029a4152488c7990769241606880b6806b0dc401a81c90bb6152465f8c15027a379c7ef48f5873a1efa478c2fb01d5168e6638c430b46196a41ec397107a346a477cba50f7d1346268858e91c315a4a02852b02e21c142f6909b0016284472b48bd85ee35b2153c6ab1f19096e12d82a6910322043bc85e90bda14c4005488182de2f2a433cd1123a1158e35d8d268a53043c2768fb7115e184400542a99e220f02140c7570ec20a0415487fe89d7122c36184eb09ce14a42b147eb8d7633aa075ce5101d51eee2508ae28def1bcc32c405b80ce1c5402d468781d600e22b0cd9d1b6221d225cc4b90fba1e645f8943b183a2cea25cc5670dee1e6425c94bb0b66184c2b0922f17e115862b384b92976184c87c86f70f3242cc5f890850c924c5c2b044b98f321ef47df85670dee2fc425c90f9071213b436a9085096a1a54321800b05f216a41a68417007112e63cc8fbf0ace1bdc25c868701521e523c0c0830f2902763c7809c8def1bdc3b7c76f00711bde08a87990dee1dae26e85b08def182c59d46a597ca02ac4f8466384663e4a315ca67018e2c3a30dc64f087a5012296c7e70f851406a6c815689fb184480d44ed8f42184c60044e586fa45d2269c03d16fa36ec08a81d11f6a3d8c00544c38c22184c00544bb8d6a08bc35044b18832336a07ac22f24de0be43598ea51d9e06cc0058499056e03d43bb84d90f01125630b86150015124e3ce81150b6511be1c3844688cb045426e9332888f043c17c8ece882731ec5ae43f98826105400543bb80022cea1d5c78b0b090cfe3c48f888623339c1a2421580a6142428084751fb2085210bca9700722b7ca278ab082a307743f6833e815f00e456f835d15960c9c01c8adf06ae0d8c7198a97020e297204dca0d0af640ec8c8403995c2054401c8ab1015e090452e809b159e085c1878ad515a631ec0b2864f1596058451a824f05e22b447358a96861f1f747c142418716278211ec6b70f2e37bc7c140af80e6054401c8ab1048200c411e80af054f3c0c66540af959a08f456b8ad5015e29ea12dc389084508f611e8ae084832b34a628add01362b3c10b815115a201cc56a85fd1b92245c4788e9308fa2b6c56b83f915c108f60a886ab01363d0a057d4c515ba00e4558809b159e085c0a8847d0a9217342bd88f31886236448a8fdf1b0229740188ad0807302bc565815100721adc566809b159e531456e86ab15ae085c11e8ad509b61ae453d89951446277c47a824108020d6445a894924321cb468c424182a200e411e86b701362b3c56686ab15ae11f456a85cd042e39ea11ed4c515ba054401c86b914f602bc56582d706b2026c56786b7159a1aac56b847d064e50c457087dd0f960f1c21988b5124a195c0d3c6ef0cbd02be01c849302a21adc566809b159e02bc2ea85bb14ba3fbc56840af81362b3c0a880390d6e2b343558ad708fa085c2bd849502a200e435594c515ba1adc04d8acf11e6310c48a88d9159a2b5c23e86b914f6085c2a48dc91fbe29742fe8ae127a22b4201cc1510f2e02bc01c824118e500e604d8acf007229740d38ad10b7e4f8410b81510cf2288c4ef8a97018e0d548ad88ed11ee2e546888835112a0cc4896903902720c3c1dd81e7105a08f49044241892602ba0d3c0af00720c9ca628151034e1e5c7c184b30fd6026401f839b1b71069e1208ad7015e00e452e809b159e05443cb8acd04b62a5c2768a7b0736069a12dc1510f2e1a945704241815e00e4a6281510f2e31e41208ae10d4a25040a8864b0136111a120ced70a5a0e6c01f40af95c22b2c01c8a5d015e13f456840af848200e419394c502a21e5c1da80af0966026401f825509ca302a057c03902a21e5c1da8ad504822b2ca628add14ba085c5668021123e204448b88f1064e026c567943121922b6c53d80af072a2b5c7408a96848322040a8403982a21e5c01c8a97072e1efa0d3d25515c100e60a8879715c225dc01c8151034e04242b68ad2834f2b840a88797076a2b54a628add01362b3c10b8acd15b61734327831115ae11f4569824112b20a9c24b8c45184d03be2bd8c4301dd00e604d8acf02a21e5c57083b5175a0c9c5688acb15aa0bfc3df839f0bfa412463d864f034e00e484787230e820b441198f2280732b4404d8acf042e2b5456982ff15ae4ea4738847f0071069e0a887970f7e0e7c3dc82ff298a0eac04d88bd15c1) (ReplayFast.packedGroup 6 0x406231ed27b144516ce12687a9149d0936021824d0b0f000451b424d94a628dc63d8569049a28fc5118f1b0c9a275493e424d80d601b4023806f008a01240218a2d14a6115c525872521ce252443c89250472194c1268a1b168a377c1b28a230dde3b04513450b96ce00e2235c0c70baa3432021c06f00da01ac0248045008e010c25644319c7610e2190c36d06c2286c1788a1e85d710044c4428d878e0f9c31e8a268087010c52942638e1e0f8a06ac5cf0bba170c51780d5142502c607b813a808702c451f864f00861c041318c3d04f7303c380866f173214347f442638472010c0588a3f0c9e1c043378c0f117e2744375850d14460bec9e99060834f193c3cb81a7117e256410987c2834f1e5c32787010cde303c00c953b04c502c6021864f034e293c3cb8165144e02c41b283591436287c17887950b0e28da058c1a7149e02c4126c019144502c60d38a4f02ca289c0588a4b0ca608e40498095168a321c43c88b7129240648c38760834f069c513824d06ee0d841b68a13143e286c3b683e7229909360588a4b0ca608e404980950f5225744b08e25190e20443b090e7168a1bbc12641a78f4a02c452586530086193c11c8093011e10941b987a90c7a25741e38e25190e439c5a2900904921c8c0f5820f0d3e1e343cf846b064603441d340b1808608e422b8a4f01621f8c51383730086024c04780910f5225744b08c871022092421c820f080211c43cf8a1e8163193c39a86fb0dce1b943bf877d051a0acc28582eb17a2252a021c0430162293a021ca5300860dcc1bb836106da289c5098a1f1436034494d40b194a6010c13d80b10c9e069c50d8321143e0bc43ca8161146d0c8611c835f06b2284c5138f3117221d0a0d3ca5300860d940b28a2681ab328c519404384f608e42d98a4f0d6e28ac0218321034e294c06a8431147617342ed8a2f107a284a218c7dd21dd069e19082390b66293c35b8a2b0d62292c0588b4510f225245298431012602540d38760886328ec2e685c1145e28cc3908a22864316cc52786b1149602c411c809301220c845a2887d190e21e448d88b71292294c89e8a2714462d9c21843218b66293c3588a4b0126023c190820f049221f46438879123622dc4a48a530126024489e90ef144e1f74218c43921ce1f5c9b643218b66293c35b8a2b0d62292c327808f012a0c8443e8879182a25242668497206a1c8c87343218b66293c13d8047009201ac036806f008a02c41f6823920121a4435b81eb0d62292c21883210f6e43bc5294431945607ac218864f0126023c048809501721a5488984cd08fa195424b8a2f206a04843918a130eb630b409e46958172023c04888d511ba310c41a813d1426037c9008a2e8863024c0478091012a0bc46ba913506fe2ffc1e383fb0366132424b84cd11ba20442188a271d323e2a2d9c7a912ba321c0588239168a40240f585b30d220c8c334c3c70cd11a461798a228cd318f451383e714a518f63d48cb1203116ce0588239168a020c05c9009011e02c411c8b45008e0124035806d00de01141f6827b012216cc3d6895712be331c6218cbf027a284c06f8a2f017e024c04a8d3914561acc5088a4a8b67193c2d68a331d7a28da2d6c5cb0b7a16b213dc0b10472024c04a878b0f2e1e7c3ce8a4f143e28cc1b0827b14561acc52587a912ba25847128c871022439c3b08b450dde294c126c24d0f9d16b651780df1425093604883c707ce0934513427b86c2011c024806b00da01bc02283ed0472023c04a85c70f5a25744af8c8711b232fc5a284cf08da11f4517858d012202e406f801d142502c635586a90d5a293c51580b10f3e1e7450f8a3306c2171c31e40b181621ab43548a4b0d56293c3278093011e09ec50d836d0b5a1eb44ae8e25190e09241078b9b21cd16b65158a4f0472024c04785c70bb22fdc5198a3b0b5a16cc30992d30f524bf44ae820f259d09ee3558a4f0d5a28ac354864f04f618f45fb9499144509ee3558a4f06ee09ec509463d9496293c3278093011e02543d6895d1c4a321c46c9009099e07ac236871b0ce909ee05886ab149e0d3c1b98361144e287c17886691d1a1324347823101a2002c190831f040a0f441f1827b09e21ba2264c64f0d4e4b4c1a440b18d5a28ac3558a4f0d52193c34886951446132450d8497293218f41b9837706c202c45138a1325d2287a264c497149e193c1b684c8980330142664bf78ba6171c9448a2e8993292c5278093011e02543d4895d1c4a321c46c8761201213243778ffe8c7b023c04a94990c7a04545178a330b7a487c61584cc97db020c3444be98c9e39225f2d1a10c612f8e20892ae900703a4401827707850b8e171806897c31e2c65c4bdb82d222022b8c671040215c25eac85717d92f2e2508d111d412f1e21e8588811b19340464bc38d82469a5dac5fd14652eb64ae88d922252e962e78dd112ae310c81d8e192a7e463a5cfc17107852e260b78bc696df1e846034a798f3a16c252dc40f287e13cca8446c38c9a1b0c0464a4d9e3206e2508c7a7185e1d82240c4ab1f4e12024f0c579060d27760fb836d0dee209441088a9103230341e649d589e61c1ca4f49cd82c2063c05b49ab82de183c634458b81a6162a4bbc29b031e01a24acc5690f2a02a47e846c3840201a40b38c688d0f05840b885ed2786))) (q (q (ReplayFast.packedGroup 6 0x100451380d900de01b40358049008a011c52981350e2628ec52585c30f5228cc4ae879d1c4a1982126c24d12be1db23a1c08100d102c606a8a1f01b2023c04880b08d231c1c529424d9236035450f8091012a1004513824d147618cc3eb80d9012602543d6895d1c4a1d7c334ca4b0a531c4c529424d81aa287c2008a27027b294c09ac7e51011035609a80d5149504d65118a5324f204f206ac0d901aa1d6c3d540d581aa28cc2de8a2f087a035451985bd145e093451380d90126024409a89611022406421c83c707f6294c51187cf05ee0ef41df81e585260a2a09ac0d90f51035609e824d144e035406c8043142e023c04887a103ca284c2eb85df145e28ac2b384fd09da002c1158a2305ee105c1a680ed0a5222d44278f39026914a680c83c70f0e16220f2c13d220e28da09ec24d0086285c51d813d0bba17642e785c3142628ac5178a33070e079209ec24d144e035450d80d90086285c049808f01221eac358895f12c217f465f88111466406421c83c707f6288c17b83bf1f5241d4509813d018e2fc451743218bfa1ac2126c24d05ee288a126c043142e0e041908a3b0a521a44334824d146519a60218a170f423ea41a28a1304563d3c2eb93a1145d14a652987130efd0c8606c85290f5614a4529895f12ba1d0c1908a4a8a53010c50b85c30b9e28cc5178da509a7043c7d48b6f1f6e14d41fc43219236024404a87e30642284c29484d30c650c8648d8cbf01aa286c06c808f012202542ee813d0c66031c2fc8a2f267a28da06ac043142e01bc036806b0092011402380d50cd20c84513810714561edc1f6870f145e520451147b7811e03540218a1706f619a41908a27020e28ac3b6895d11b20254267846d05e23ac478b8ada8643010c50b837b01aa19a41908a3b01b21edc0498091012a257c4b0891b102218cc21c83fb08b22ed23dbc0d50edb03643d5471b8c9e12b2387c0d9011e025423e89310f5919a650980d505e2010c50b837b01b2023c04887ad12be32fc09e80b9063e036433444bb90a604ea06ac043142e0364047809101aa284c2ee85d70bbe172c51d8a2f145628cc94484ed0f4213f400592bf04560fec1fc8c59144e03b44c488b5109e04d405c8eee81ab035451985bd145e098e21e887a81ab010c50b8d6301aa28ea06cc043142e0d3c1318a3b01b2289c1ba835d1426287c25d85c30bb2173c5198a2b145e079621e81e48977098c51d8091012a12ec38d8a328977010c50b80d9144e0d7450f837514260da450d8d93022a08ac22c82631476024404a87a712be246c3198a370bf214ac72185e8882b1d0c48c40d98086285c20a8a4b14a61c3c3b68a1f06ae0d8c50d8a1307ce12ec3928a4301b21f3a390c2030c791c3e1318a3b0086285c2ee85c301aa17642e78a131466286c5158a2f0ace0d5c01e8a1f1b76043c7da8b8103a222bc29a800a882b098c51d841514360dbc5098357143e14a426986b18122025438745298bf217f45199065146d134e0218a170bb2134c3668a2a89a7010c50b85c30bb228cc2698a2a882b010c50b834f04c614a45098363143e294c174929b07ce1f8c66a8467082a4b5a294c2631476288c0218a17020e28ac06a806f00da01ac0248045008e3ac4a4083ed145e14a4835426384c6287c1ae8a270d2b1a5452344bb812602543db426384c60d3c04980950d62284c1b783751436289c25d872114961ede638875e8e43010c50b87b714a512ee0218a170e42292c39187b314560bc4047806f00da01ac0248045012a011c3d3895d11b2444c266846d092e12ec51684a1148e3c5c1f6847d145e4a242c247b78fda0ba41f38d6903b6317c4e1472198ca1c82358c2630d621dfe525876d8f4e1d6e4ae87439c4a236487387218e46010c50b808f012a1c945238a43045e1e7c32786a719d6125c35d84cd14551ac61a782630642286c1b48a270086285c0a88691881a288a190c691087a0c82348c87b0643034419046618d2228b2190c043142e358c519806f00da01ac0248045008e46e41f683210b5b28bc51591050a5311f45d64321807a1402131c043142e098c513837506ba0da45098a1f1436358c51985bd0b5a2f1c51742638086285c1318a33064228ac5fb85df0ba6284c5178529143e0d5c43d8a1a8643010c50b8321143e0d5c1b18a1b020e284a190c2631466010c50b8321142600f486d432184c6010c50b836f0bae286c5178bed251232e2131c34f0086285c126c5cb0b8e284c515803d03ba1984a1d815a84932f445294043849a293c021832106da0d841b983771436287c5138a13049228cc35885bd0b8e16b45178a2b04c61392358c249146609345278091012a1ac451d871b8bfa1c3e6eb86328d6301ac036804700de011402484ad049a293c0218373144e1a561808a528d23024c04a8ce284930934527804306ee284c1b98a2706c2287c1a792391445010e021824914a519be17b9276808701ac036804700de01140248043145a09345278a4b0b671c94146d15121cd09262d98a1b04924a2c51d4249849a293c406824d149e16cc50d828d00d601b4023806f008a01240218a2d0126023c1268a4f0492086c50f82f1201207ac048831d06460df405c8a130bba330c3d7463d85e20f9c9af45b384720bfc2d9895d12c2321c4088b450e1618f43f18a271b0a) (ReplayFast.packedGroup 6 0x283c49a89370fbe1f7460a887f1142278c4fb931f1bb6274c4ed80e3071227ac18a8e1f13cd105620a89d68773283c20a89d70772274c01380230052115c3ef8a0713c61c941b2868317ba367220aca0f0032277a1dcc18b13de1a6c507418b93e60094014818b14160ee44fb85c30bfa14442cf43b98316282c20a83b913cd10560c58a0b141e16440138029082a281c3928683194a24bc5d889eb198e2574857939500be27ec23689e30cae49a437789d7187a277a20ac18b1416283c01380290fc215743b3863f0d0227ac2fc89350b7a20c42cc43b9804e00a4409424986d2275a0c5c6790492283c08dc7dd0771039e3f380011fa215748ae811b0316039c89f4249849223fc5d8828d0643281c175c457141d0a360138029245509264fb822d8bfa009401485a0839f17f42cf413d8b2216ec2ce40d993f6009c01189d3263e43ac1b5889113c6273c4ed8763141d03563d68d9721ad02f621e9040812b1d2c20f82c5096d024e0b08167016d0246178837b258e50ec18f408fa7722bec2e98b0c80df1f8c37d87c908ae0f5c56f406d8d9a469a035cb3708ae2ce2024d4631029011e2e28efa808b0bdc2d2401180860044011882a8087294c0248a370086284c0698fd08087010c5198045149e28dc0248c7b17aa1f7451d85fd02ca289c22b8a4b0b8a46ec9b68415143d010e0238045149e010c50b8a5301c6161a024c047008a161c527404794a601145278047008636e450b40478086285c0228a4f0d72024c0478091069e0e541cf839b0712286c5098a27143e100421c88b5109e226c4e49017065e28cc10780ed1222038c5fd8a3b145e236c52b4045808e0124035806d00de01142568a23012a289c05e8a4b14a60f5c4a54095808e0124035806d00de011406c8095041e04f45168e610e46035442c80bd14961ea44b0881120321d6c51183c707f6332437d8a52827b02f452580d90f522584408895f197e04f40e782eb144d073e5118043142e1ad4174867b1f9a1cd43278095045a0b7c9408069049228ec1908a3325960bec0408411039e3ec452642498fda076c3c284630aa904f639a8043142e1ad43ce8a3305d60c845138a2314760ba43f687b30ab628ac94085c729ee112a05ec0d90f5225545ca828d0fa6036406a8a1f124e0252058c0e1265d02562948a3b0d2a289c12480b10a5228ec2898a2b027a03640218a17011e02542d98a2f0ba61c3c3d58a3f12ba02f446c906c8b6728cc06a8a1f2512100406a8a1f01b2024c0488439116a226c70286910b610926330880d0a2628ac35885df142601ac036804700de01140248a2d0a52092451d45558aaa002a124c043142e0e640ee85b314960ba45599111049119862898a2b0d62177c509806b00da011c0378045009228b42948a3b01aa287c06c8093012a19841fd8043142e05442008a268d6301ac036804700de01140248a2d0f6e292c2948a3b0f8601ca34fcf0b0fb11a463058a368163144c51580d900de01b40358049008a011c2c885c7016228b460295168163144c51585c701b2023c04a80b1180116b63c78f92816302c43c7813d0086285c24b86a70d461c8c35a828d149502c62898a2b0b8e0364037806d00d6012402280470d220fb42d687ab12ba257c46c8cbf222602c4236858b14251a462898a2b0b8e04f406c808f012a1eac4ae88d9099a010c50b8497094202f45214529864214a2334c58d091a3d546b345298a2628ac2ec80d9011e02543d5895d11b241b42898a2b0bb21ac42fc8a33027a225c51b43218b860c82289c5291496144c391828d81b20a32289c043142e144c52186bb027a01bc036806b00920114023871b0d3d14a6023806f009201b4022806b0086285c2898a430d7604f423884ac8a27144c29442eb81aa287c06c82ea8a53289c06a8a1f08021d6a289c0d9012602542948660849b0ba4126413d827a288a225c0b1142504f609e877f07f61e1c513840f0822002c06a87a50a261e8c3b68949146e19a404980950ec21bbc2258a468a271e1c513878901b2010c50b806f00da01ac0248045008e1e7451685b30f5e292c4af82e91236291c39b82df0d2218442aa936f0a263312348c78b0d211dfe09e83fb0efe1e7451985c70b8628ac51d880b0f86292a3bfc13d07f61dfc406ca270eb7035450f80d90eb51dfe035806d008e01bc0228049145a04f406a87a5081e104400587a30b66292c3bf8a3b0fda18442aa863e8eff010c50b82e90bb217745158a13049b0e64641413d81b2024c037806d00d601240488045008e093409e8a2d0b66292c3bf88b5087214a4513477f81b23c122d9c0d90b651a469b685f9253e28da09ec24d027a1e343c480d9012602443ce8a330efe292c405876d116a10e45138a37148e54242798691287e112c0058b8907ae294a3b6ccb50ed9202e06c8093012202542de8a2f17c21ea44ae89611c4a20443b084390dde289c9b18a528eff1e74519824d027a49bc3bf85c314761f0e93c8a528eff010c50b86bb01b2024c04887ab12be258465f8811016210e4509802f144d04f606c8a2b027a28ec2ec87c30efe289a3e1ca530f1a0f5c1df8171146d1ede06c8093012a1ebc4ae87251c4d1e1e06c877f9016262209ec0d5143e036409e8a270eb74f3c65889888cc3292c3928c310f51093606a8a1f049a)) (q (ReplayFast.packedGroup 6 0x275a0bdc009141627bc2de859c814b27ac0048a0b194a002450580d913fe02941b0837706da0dcc4ed89cf13ae278c53b89f2814b002450587a913d603644ff8027004625744af8c87197e091c0f5817b13b602944eb90eb0316273c0e789e31b3a281c8448a0e839f03644ff879d2476277a0c5c0091416008c01285d7220102964ef817b13b6008c013895d190e091c0f5895f197e002406c89ff004a062c22c80a5139e04e405c8ccf141d062e06c89ff0f3a105c20c800b096a4b6408a85b70c2a27ca0bdc02712aa2e540f4413d80120a345054047822a4e3201ac4b308c9002609e89f70012344401a822d13dd002606c89ff0012279c35b879702f6278c63b817b13c603644ff800913ce1adc3cb804713ae062c639404782f6011c4f1418b82f6278c3ef8a0e808f00d44f789f70bfa03644ff800913ce1adc3cb802700523e0c6e388f50fbe08f44e7804713b505ee425800913ce00d44f780d913fe009c012802902f6276c09e89f70316273c13489d706a20cc444f88310bfa16820d4c0250052073a0c5c023004a07241ad85c5027505ee42580d913fe00244f386b7006a27bc3cb8023004a410c8fb89d3139e04f44fb85c50d4904f600489e701b227fc1878a0e801300d44f780d913fe1e5c0138023027a0c8400485c10b9227dc4e790fd19ae278c4e982d702f621d46ce824506ca0d640f589d71a92276a0bdc03513de00242e489cf027a03644ff87970b8227dc87e89e3004e2e544f9922913ae376c4ed8885141d002601a89ef064213040128029001227dc2fe90a51f090026507813d0fba00244f9413d806a27bc011802913d616ec09e817b139e06a44f1839d031506a619080d913fe1aac3cb81a913ee0ed450741a98e9a03644ff8035084a30644f789eb0b76008c01486230a9206a4263846d054e1fd4127c701140506a60128dc111a5062e06c89ff0d561e5c92a8a0e82f703644ff818b069e35040bd89fa831700d44f789eb0b76008c01481a913c6062c09ec13d13f5062e4f5803513de03644ff818b13ae0e446a041a98982048c020803513de27ac2dd80d913fe1e5c212817b13f61aac0c589d7119225ac50389d305ce23fc86b418b8046009406381391096344486b417b806a27bc4f585bb004600a409ec47d0996234c688813c806b03644ff802700460094014817b13f6062c7c189e70352273c12789e304b6274c1b8803513d6175423e84cb11ba20d443f86a51b3a27dc45c8a06806b093c4f181a9139e096c4e9837101b227fc0c58f8313ce05ec01380230ace336450384b91b3a27dc01a887c84b703644ff818b0d723efa127c0d913fe062c63e89d301b227fc0c5879719a6275c1278ce113b5093e0bd81a9139e0dac8758875172a009c0f4c025066106a606c89ff031605ec4fd80270046009401881a913b6275c62589d306a607dc67c418b81b227fc0138023004a283c22b87df140e278c0c580311202276c4e983590ac1062e5078457140e03644ff89f318f6193c12789e70fbe278c0c589f7004600944e785db03923e1446e88350d4a04ec4e9835b04b6276a0c5c7dd141d05ee4f980d913fe1aac325824f02f6283a06cc1e92a1624dc43f841506be0364a858937114207a40c5834f0712106a0c5c18b13de07a43cc82eb0f790d7e0c589ef03d21e6417589d7108207a44eb950b126e0bac4e9835f1926276a1afc2eb031627bc0f481a9139e2284013802506be0cc220ac937114221fc0f482eb031627bc01380231f7e32ac35e86c5069e281c4e9841b1b3a0e144f141e983d2282a15ac023004a17740e484ba851b13042d241e983d2276c15a8a07051a12dc5d8835706ba0d841b1895d13ae278c4e989cf020e277c4f3948124b627aa15ac1e913b60ad44e7836308c50ad60f489db004e00a415a89f708c60d5c1ae836113ae278c4e9810713ce1a04619906a87730cc445089610f510ad60f489db05d610544ae89df0f520d3c1ab835d06c2275c4f189d307a231aa124c6111f6907a6225818b13de0ee401380290492279c2ec85d313ee27ac9448fb709da18440f48e90849300a40138681176225741dc818b13de118c1a782b513ee37444f58fb71bc612bc17c9053036e092215ac34f031627bc08782eb191a07a40e9861302b2191c26c85b483d3062c4f7810f05d6002c1248459170a4bac15a81e884930fe403d89e31b2609221dcc0270052273c1dc89d306ee3a421dcc9cf0772275c1b7846287730ee427e844b88961e9a27ec18b13de1e8401380290bba177c2eb89f713ce27ac27e92d51d220dd44f143b986f60bc40c589ef0f424b641a342eb8ab6161c29489f705d625745d8828c85d70ee44eb82eb1416062c4f78dd113d6328c4e785b38bba1e9a2d2c5d918ca3e122c3c7e5141d14a6294855b93c60bac505858713b60d742ad4587831627bc4f183b913ae0bac505802700523a44340837506e62ec44e789d312ba358c65187a713ee173c4f5455b85d6118c505455593b6144e20091f487730bac505818b13de0ee44f18513069e0dbc1ab89cf13b648e44ef44d385f2134a289c3b913c6144c294ca070fc6283a289c2eb141612de01380290e4a419c3d444638f52112e4ae84159762542a1dcc2eb0052009c50583691d210bae0c589ef004e008c01483b913f610541758a0719da) (q (ReplayFast.packedGroup 6 0x2b845c480a480f3034426e8154804f036c01380230f4a2b840e880a500f212540058553016501e617983d100f1029617983d1095e002c03cc1710ef1009e0e880230ada036c1c787a50fde01e49f28e35016612bc0528027001502ce2b694030b6a012c0a284e8814b036c57040798046125406d87a50fde0e3c57083d105e6520a013c3d12905008e0599229016602940138023020e0e3c09180db14722c740048043098210943d28b690f56257c48d89551a222e5461c89571886331c17f813f165a32b489c8ae1269e2a4c03c85f10be62ddc20380fd02f6032c2bf8fe501aa20a40e588c111c62074319848303ea1bdc2a640d585e62e2428c8e9d001606ec06a417b8012010c41d883f1052217481f413f95c234c41798c3681b7041c06d813d87ce453478d8f3081b7008c1f3838f15b60bcc8998d0503d6036c9438b4b0f9e037e3778d7a81b343bc59a40b3871e2cec1f38ad305e6341406d914d1669029605280258fca0092052cb3b03ba0294059802907c6473c06c800b0aa2190206cc3e315c20bcc5c440b383ba029401483e3239e0e3c0ee802907c6035457040a58f4a1834307800b014a02cc1808ae107a2103c13c8ecc81ab103c76682b308b902960ee90b8804f009c564407f81064d62012c3e7020e0e3c0ee8024804f01fc1798ab08047008c1b08027159201fe1c7807e80bf07741c7831d040a4aa4014c5570c81009e08382f31c65009694580248047041c01182f314f500963e4846705320bb2011c107071e03446828a928013283c01489e3014a03644ff8009004a008c50387e314424b6a011c02313ee03644ff8009014a009482b813d13cd009612780088047002401490e313c50026052802913c600244fb805f13e5002601489e3014a00245058023004a274c1bb836d06c2273c4eb82f513b500960048a0b01b227fc01289cf004e03544eb835713b611bc4f7851103510356052802913c652044ef40258052278c0048a0b01b227fc1b1836f13b6275c1f38090804727ec0048a0b004a275c011841b1142258406a9051139d03560048a0b0f5a009e0048a0b01b227fc2e180d4804702940048a0b01b227fc01185dd0b8617644e789ef251240444f340238012282c013802301be274c0fb8c0281bf0024505802913c603644ff8713140e1ea409e895513ce34440f481a913dd00960048a0b0046009406f89cf0bba04fc0bd80b9198105ee01489e3004e009494d83d8827f002450585dd12e9037e01489e3014a00245058027004a037c94d83b913b503564f785d9006a279a014c009141600a44ed835d083622844b093ce805302940048a0b00460094014813f13a60dcc06a89ef251205ec4fb818b139e073c4f392b70bbe38bc05c895d11b2359426541cf81b227fc14b89f28317029427680d913fe1e7c6f18249021e3c3400582f9069a105c4ef417b8012282c05280d5251227bc06c89ff02f617642ee89e72022273a0bdc009141604fc4e9837302f60ad44e7417b8012282c05280d5251227bc09f89d306e603644ff8027004600a40c590110c96279c3d6822d039d035609f89d302f60352116c95d03d6321c46c8d9d0996281c23686a90ce503560048a0b06e6002406a8a0a839f002450580270046300a0bdc13f02f6274a0c5c0a50012282c01380230f52257464390eb048e275c0f58d4882f7002450585cb139e0dcc052817b0f52257464390eb13e648a44eb417b8012282c2e389e7014a42bc4f9413f81b227fc09f92c713ae05ec4e783871d9e0bdc4ef417b8012282c0bd89e706d21ea44af8cbf12ba23640528023004a00a42ef84cb027211b405c91db13e504fe0048a0b02f6279c09f89cf06ea4b640048a0b13ce273c2ef80d513dd04fe05280091416008c0128029021e27bc2e3910512ba255446c8d11099613340d4859f08da14f44fb85f90c8204fc2c7417b82f6062c0e7822d29b2273a116c9ef0012282c0528023004a0dd42e587ab12be32fc09c8e5913e5073e0bd89ef01b227fc17c800914160294011802500524b1c76789d7069e0e1c4e782b50b9634d44fb895512be344465f859f027204ec2fc80b903761344320418b81b227fc35d822f0f3e1a8c3278a0282f703644ff80a525b23082052c009141603644ff8023004a27ac05289d3045a273c2eb81cf13c60dd415a87ab13ee25744aa895f11b2344465f817b0272062c3ce80b913ae09144ed822f23720dec17892c7259a27ec08b823d13ce12cc02392b30992184424c8526848b002450581cf13c627ac11689cf0bae0dd43d58955172a009c0128512839f02944e980d913fe09144fd86af039d09164f58009141608b44e785d7014a274c06c89ff004e00943d38ca512ba255446c8b95047a279c0f48edd13b507a625986bb07024b643a341cf814a274c4f580d913fe07a44aa8b951a22073c0bd8381084507a606c89ff0c9627ac0048a0b045a273c2eb80a513a64a943d589d7069e0d8c0f4422d845a02944e989eb0012282c06c89ff004e00944aa8b951a2205ec122846f0aaa278a122c9eb12ba236406c89ff014a274c4aa8d1102f600d44f3823d13f62e541cc8423039d08f60048a0b0ba6008c0149028839f276c0e7841a845b27ac0048a0b01b227fc92d89e7006a32920f4cdeb13b5073e05289d30012282c1ab89df1d62) (ReplayFast.packedGroup 6 0x203c841449f891642ca241c6bf208d11d606e819088cb121c859446383920dd49078e2e88972a848c48ad28847173c2de85d716822c9c6b18a6e883702241c083f91849001e17b800b0832001a20acb5d15520d5c56143cf82de0efc8aa84f3139a01a21dcc7292acd0b46a1e8c6682c73dac54892a1158d003e2b48880801b003c0068b3a81ab316c44c400d88ae1e64007800d1ed203543cd879718f644e4569801916662c7c5508b370e4a44f45748cbd02c647544b6889b1b86240c2ca8cf282c71c944d48ae9197a0d448ea82d112da1294253889b053103361e58768801b00341dc830118f500360b1800f161e0f3c006800f01aa1e643cd87a515d22c7c65e83b90fba01ac0668aa104be2a1476f8a6708362eda066c00f07721f7406c400d801a003c0b180cd15d22c3c0078a6701aa10040078415176e2cec20dc3c72409105600783e395420f6601c801916750b1e23e8bf30cae0a2417340cd8f32003c58f400d8f32003c58f800f02c62c3c0078afd058e0f3c066800d0e4a003c31183d9048b26a41228b3087b3003c362899316750f3e007879716650b1e00780d50f321e5c5f582c68757046c03c42c7801a2ccc5748401163e2a14392821b06b249d4736404380862a4a0b1c00f17d6003c59d82c70f1616243ee865f0f8e1f2c0b183aa858f1e2c1dc85890fba1f2c16387c68773003c59d4043965a2c2c2978a74801300240218ba4875f010c7b9439d8086277210ac00900860852140c0430501026e0218009013502d6004804301690e46021800910c90dde021800908e90dae02180091a310d96004804311590d8e021873c8177002402180ba86bf010c71643318012010c37e41bf801206fa190c0090086127a00fc043003d07f6004804303f90c3e0218f2085eb0024021918e85db002402183ae85d7010c00484a285cf010c43142e580864f0215ac043001230fa159c0430012351a153c0430012259214fc00919290a66021932c852f010c5ef4291808647fa10fc043043d0a3e02187fe851b010c004898484d3010c49e425b8012010c863424f808655aa124c04305c904ce00480430265091e00480431fe909160218e20847b010c8c6423780860024439422d8086262a102c043001220ca0fac04300123f4a0f4c043079d073e02180090ee9072e0218a448353010c7e4418b8012010c801417b8086002480241658012072a0aac009214d053600480431eed051600487f8828300240218b86827f0024021882c8237010c004882881cf0024021880681b70024021882280ef00240218076814f010c40240a58086209202ac04300a9025e02188208127010c40f40798086207201dc043148100a60218ba2801f31ec3cb8799001e3f4434b803b00521e5c3cc878b288e003c9ca8fd102361e3401c89ab001609e499880790a2a01a414f8ebb100501e63cb87990f16511c00789ab00163f4408d878d0f124dcc52d80a705dd00a63cc8797001e4e543c4802901d2199c24689390ae20c0c4e8809680531e643cb800f00520334365852d01ce0e5487b40298f321e5c007939501264e0403c80292615024e3cc8797001e4e543c59447097e1e2401f8d1521ee43049b094650e6e348201dc7990f2e003c01d80a5012631ec5f080db0f361d143bd40db9fd20a447e840a58f321e5c007803b17c231ec06d80a501261e6401d80d5027e2d1c3fa8af7165a3b7c8dd8a74827f1e5c3cd8799001e00ec04980a50d9e08dc3bd40a581261e643cb800f00762f8463d879b014a51fc06dc03901b602ca052c78b0f321e5c0078589012631ec3c684570072053439b816f26fe0bba049c7990f2e003c01d8be118f649343c6878b02ca024c01c92810b12051444089ad20e9024e01d8c7b00721e643cb800f072247e40b2924d02890236a708aea807731ec01d87990f2e003c3c6878b0f1203a409f8bbb255a13cc034808d01c2024c0b3910b18d102363cc8797001e00ec3c580e90f1204fc5dd92ad09e602340528206827f00ec074808d0f1a0a3c14d8b9f007100ee3c4814118f605ec37f803b27fa00e201dc14118f6055439b8723027e1e643cd87970f1a1b8401c8be316b22cb4585803b1b8a33ea0bdc14118f6055439b87990f2e003c3c6946509e61b845fa8069266200e20aacc7b028200e40a6c7990f2e003c3c6878b0f120b7c99481691102063c5fa4141827e05045af41458f321e5c007878b0f120514279934d1bf6145405391da828b1e643cb878d0f161e24a84840f0822002c50284f5289505063cc8797001e1e2c3c485851a3a4304a25413f8f321e5c007878b0f12115c63d9395218237ec2f687090515035601c879b1592035455d80db87c21e343c58bda81ab1e6c56480d51576115c3cb878b0f1231ec5c88dfa81ab1e6c5648abb18f613cc059c9ed00d102963c6878b0d86080488585e500d2035c05b40978f161e2427b86e728921cda014c0290e6d01e606689ad0299017e29c862080531f9c22b81d30c86183c59d40278c32009ca548232804f1bb4298861d010a08ca012c6bb0c9e025a011c023004e009414b80b2804b0e3c0118027004a077465187a500f2182c025802927ca0f8c02f80a529ba0c7c0a084e707ea51b2059c0251675017e9f2805e804f009c03cc0db1675009e0118027071e01e2052c0230106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc44d48ae904921c94824813304b5011658f86231ed215cc01f8b31003a2a1400687a50d6e09045338099069e0e141bf8ae91542011431581f7167600e4076806b05ee038c1fd834d041e46a4813887681c716e400e8a85001a43244588b350c9e084a04cc24114ce1adc00e8a85007e2cc400687a5008a03b459d806b18522ba41b8803900320bdc5508349068e07dc10783fb235232bc86440458c463da459d8a67163e007401f800d18522ba459a90bd0c9e14cc550401d828a142c59d800d003a2bf4ab28a67034e2cbc0a286b90a262ba422b8abb23762c7c18a84b30926045404c9403036a095430e85392565007626081450d7200fc022897100820074781820c803b144c57481a7165e051435c8b3b008a25c453381c90f4a01ac00e8b0f01c617c42f9803f166226a455d8cbd06b607f43008603048e10c405a41fd8a2632f457481a7165e051435c8b3b008a25c453381c9003a2c3c2e687a500d6152401f8b31001a18cc59a89171226193c46b8c391c3e3b8c3ec4045803a2c3c0d38b2f0f4a2cec035803f166211f428980e30be2051435c8239001a2c7c7b48b350c9e01140fe8248808b05140228ad283fb17342a48ae913522aec65e83510426244c458888b11a607f49088c9e842730e468887d91dc616620d3c1450d722cec00683b4828b2cec00681a7076a2ccc59781451676003457e956514ce144c5748b2f003a2c3c11c803f166226a410989291256315c65f8895045a0922109c7a5167601ac597801d161e003457e956514ce144c57480e3007e2cc422b82391352084c124c9531541084e39285d10be217cc124953d12da0a3403c85410c4a0b4c2d78405023505162898ae90f4a2cec035801d161e038c2f885f3034e00fc5988b33047226a42a485cd07a61c9458f8d2912e21bbc379835f14ce1f3c14683c7124a223c46b8dc317e6387c67681e7093605120d3c7a5167601ac01f8b311666144c574801d161e038c11c89a90d9e2bf423e8213165e15242f985f10b9a1c9469486ef0de60d7c3e7828d012e0f1c492888f11ae370c40c8bf31c3e133c67681e7093600dc0a2c2c724c6051200ec00d003a299c8d581a7134e2cba0d3c01d14ce149c3658b3719ae2ccc1cf84db07a60edc58f401d801a069c12f8b33003a0e547448280803b097c59981a7003a0e248c9828199562cdc1cd8b1e803b00fc5508b31001a069c4348afd04be2ccc1ec85db0246038c11c89a915762fac59b85491c8a2c7c5e5831312422514445884b11a64114711846d003a02e421e858c803b0d5400e8309038a195414043138392152455d83550bb6048c7958bcb1242244c458884b2a7a411451486330432355409d85ff0021097e00681a707b2048c01f8d4f0d7231f42638fbf04be2ba20d3c3e3007e048c17f841f1666131c1db8b1f07b20c4c0d3441f876e2c7c5f58b3707370f641e98afd09b6410c1cd852887b32cbc109c9a709ed038e01f800d04262c3c1ec8aa101c621a48d58afd14ce2fac59b852d0d722ccc20f8b2f09721ef458f872507360e2467d8abb197a2f3a20fc52d0d722ccc00680e310d22bf45f58b37083e2ba41cd8cab0a99107e0068213161e038c8d58a6710d22bf42ed852d0d722ccc5f58b3707b22a841b380210392245c427841f0a9b0f4c58f441f8d720034434841e8a5b003407187b88a530c4c57440e397d6038a293c00d21e9038e1098b0f166e2cec3ee80e30fbe2cbc58f8ae90a4e299c1cf8cd709b60f4c5994527a3762aec1c484db07a62ccc285c6f91669136e0068ec715f90ede0718b3a84272cec1db8b2f0426299c01f8b31047200343d2806b2aca2bf42e6847d0a161f7c57484db1666240458f857b1ed2157a26dc03f1662136c2a4847d0b9a1c943868d288a17084c533800d2aca2bf43d2806b076e2cbc01f8b31189618dc599897f163d0ede1098a67001a2cec3ee91aa8427084c1f1425f86262c7a109c00d042617542e88afd165e1b3c48e4213818e00fc59887a504262bf47238c43122a144c5748b3b00d6008459a850b165d084e00686cf1676084c1cd925484272cec06382ff024600fc5988ae906ce34ec47688f718862e5441a8895102224541588213163e097c55d8d9b0fba194212fc367018e007479484291cd1084e57483670f4a01ac36789a912220c545978d5d0712072455d8cbd043218d40668154807f13dc01f81a795d21f7c59d403f96762ebc3d2806b1542069c34d8a85007e045401c83b71666097c55d940525b2447201fc69b007e084a1dbc64b034e003408a879505f600e20d3c52716662c7c00681a7121e1aac32584f70fba2cbc53391bb15760be41db41a78a4e2ccc35581a718f5149e27b87dd163e2a8459784570f4a01ac3928527150a0b5c12f863915762bf41098e551281149e2938e011575149e27b87dd163e2cbc00691bb121e299a27bc7a509ee2cea289c7a5167200e427e8b3a8a232b4c27ed245167113de59c8c7b10ae2b4a276c2f319fd13ae09f886f0449139e5e88f1a89b306dc76844bf85f21b8a20fcbf101725434725419ba7c6107a0a7c0a5033500fe0718457029e13ac25f803e89a30bc427244cb8d2e1622247c089010a123a264d45b1721131e1069043008112fe48f84ea897700343dc87e7022512de7a5904089472c2c59683db19f6) (ReplayFast.packedGroup 6 0x14e439185f906022ba41c2895712aa334461c91d515760bdc02f8329062a1d240058a850c9e06c40da8f19193628041a683c70f8a2a8434783050ce207dc598405f8f421e7c9f1805e870b00643d48b3886ff0b143da4371858a06dc29c800a86d7332400c877d0f060ba436b864f0dca0b8c17d83be85c709e413b816b001613c43a141db8fca2f44248845f03b60b8a1adc40f07c90c0659d83011669098e00c8b3906ea098c53341738d8e080c0b98deb08990d4e114832c80ff006459c85cf0bba2c3c03f8a6686830c0c3af867d0a360502189c2f7064e2a1431583871f522eac58f8b330e4a19fc9398312866f519c1e2432985ee0b0c382946706990c563a682f70a722cd418a874912a21c14a3392e2862b14e4117874111d20d32189c1e709d50c0e3af87590512140c04942e1806a2cca163c35d050207d214ac9551a22257471285250a3a3a6c8a9428d80322ce43d387a9279e0da41ba8abb1542299c1318d63161e16f458f428181fe0cbc0d1910284db4e547b4425f8682339a06bc43d0b0a162424380d700d1095621e84ca84930bec343424185e228d211ac64f293108ce73c8a7c8437088c1fe832c842325844088955172a0ffc0cb843483a7024c812417381a24c1a0acc1151aa503ae46f91c31af9035606a86e881d303444f840a181420cba054c1d302160562006ca8d0dde3642000ce3f015203a40758001161639140b9400181d60004054800d1b8e1b2425d417381d62b240748b59015229d459681730a5e2a4a0b9c0eb000202a400683370d9612ea06ac4f50015000600c856901aa0002090c64f27fd0006000801882273fcc021c54b00aa23aa000c00d02422c2c0b9800110d21b3c66e4001808615a45a88b591fae2a4c0008aaf15c2044c56488e116bd044e2ba8dca800305cc02180a916be00040898ae105e61a5ca60417396be3f5c0218121161605cc9ca846d1fa21a5c57088e126a105ce7e880a9001a32a477590430d9e41d457b8855159233f463493eb0bf2226c4b691d48243010c5a88b591fae02a453a84c102422d1c25c9395165a0f6c23685c909462a4c73e9395001a1bbc5af8173188243da090c4c116b2188c12f85e309822d64311825f1c8a02a612a80a9001a0e7cab28b3b0ad223bc9ca82110f2902a605480eb95c22d7c4708b3a81532a4c0218b51001a2b240748b59043602a47be87e916c633b44978b3b0ad248a462d8aae815303a405480eb02421b24a3f40eb95ee2a4c5648b590436010c5a88aaf046a376c36487db161503a67a580d5801a2d7c570864f129d02a6564800d0f7e0e5c5578043069e23d442a8a9316a22cec2b480a916b203545de40a9801a1efc1cb88f501522d8c5708b3b270231ec2388cc5130208ca054c74d15c22d7c11a80190c9e00342b4894e8087003412080a904da1aac32580432a36243c124404384da192c02180eb15c1010e1368e3f00861aac1408d410c960e8459d80e906050a061368e3f0c961aac2b88b3b01d303a45af40eb81d60062136cb5f077619340068b3b0ad21e5412ac2fb15c10926247866280872cec0218b590c9623c457040439c7e0034124825511ea02a4120825f209a0cdc021425f86522d8a12ac0a904821af435583d4849300343338c76815338fc124800d17e202a467842498c9a2d7a120c4b71c7d085e15d82328087010c56442138c5210ea000c0010ad20034aa7420d85c21eb20d5caf306ba2b12007c00f03561c045c8870701c235da0d5c99b001d05a6180913d0e264d141798dbd0e022e443838f5f01c21a242228ccf29fa4622007d13d041a0f5c0078b390e260c0410683d703561e9c4ae8e25001e44f49a286ef0dbd003e8a6816905f6003a106d13d0e262bfc56f41fd87d2114c227922c83db06542cd41e3855a067c1b241ab860244f43898f3716ea069e6de856709920c0489e87cf0b124d141e38443089e02e47878216828f0f9c03e87ce828b10fc3d4413389164c743c7858a80d70db403540998132170c89c4127870e53641a440998f4a32845b492891a8501ae0fb8c5c808b06940d68158807f09b414a826e80633d8c885861f0356056200ec3871e4d00661ec801d150a00fc59887a50c4600c45878c7b16762b4c89e806b00322ba455081f7008a2ccca3e872515764514377812714ce026457e83b1090e49fa093c00d05ee115c89e91f707161b541d884df03c501165698c7b0c360112071c72b0281026616b86232496224c0f6403180622cec022c7a500d600fc00e8abb150a2cc44d48ad3003201145508ae9197a07dc1a982d7182e0f1c1e487cf0dde1964490892b198e30e45ca8811128e04ac8e9836a808b1e9427e40319676254c3d2806b007e00740228b310ae62a144d48aa101322bf49ea8ae90062299c31580e3028e2cca071c2d70e4a22248a2884d116624bc4a386f31baa3e9486495190ebe067c1e58154806300740068031071622f456940998ae6188c00e8a85007e2cc400684c114a2299c9e88126808b00fc5988623003a2a143d28b1f1ed216e40228afd08fa2cec03583d30a922ccc59a864f12a62a8456981f714a249145338ae901c61bbc04c87230cb6249421640e39cce450c7ec409987160bdc00686e729b24f2c1a340458c463da458f804516761e942888b330f4a01ac00e8a85007e)) (q (ReplayFast.packedGroup 6 0x216c0e6843908b6091a02dc125036a1d3400c830100b61fc2070c19f0346442202dc18715420c040928ad315d210142018cbd0156006459c81b5163e08448db895719a2310c66385bd0c4626a412b83c70f8a0f7c93e83e109f6016c59880e12a7a098c11e82b080b713ec055801916722c7c8db89550b7a188c15e864b27fe0ad435786ad00b62bf42368bcd1c3636dc0a088610be90af6055801916720c0457481b5236e2584408895d1c4a00ec5998725057a0b5c8a4843b0a7a06ec32042bd954202ac00c8b39036a46dc4ab8cd10ae62a1415e8afd0912155c36389f5215618aa15ec72528310ad6325879f0ce20414103822f0b59095e3e786ef01c2091678d8b3481c3061c550830115a62ba42028403197a08441fd80e11661061e1808ad315d210142018cbd04220fec1ee8c9b0f9e091459992cd166a1c048a682b9030e333a122c6ef0156006459c830115d206d458f91b712ba38944ab8c430b7a188c392829522a6046c14f91e511c605dc2a58c7f0489084600c8b3906020844574412580322ce41808ae9024a08461ae836915762a84178838915a504961088257167602ac00c8b3906022ba458f91b712ae33446218cc707f616f431189a9197a100c2028ad324f60f7493e8b31154213ec070826302420494158c2b31419098e6db80c90caa0c22070c019167202ac1808ae9036a2c7c8db895719a225745d88c430b7a15cc4d4829512f2046c0fb831301c1095e1e382118f962cea0e9c1151f6905e66688fe71886331c2de8b7f0242049450681cf056635f41e48268824b15e4158823c8243386432d81f9047903862de8a0d056215fc2828fe700f102c608b85b681572b4c0708abb161e02c45998b3505ee02aa058cb3b15a6006459c830115d2048457e80b115420da43d4895d17622c3c93c8b3701c22aec3928cf319f6125c58f87a1138a2fc2058cad3161e2cec93c8b3701c22aec17b812115fa006459c830115d2098c1ee8c3d0f5213944ae8a67190e049454282d71eb22cd40f5914d0e0e02c2092c3dd06f617ec3838b3481c32cec59a8125154203845c881ca81c30c045748257161e049455080e117e22c7c00c8b3906ba1ea44aa8b95024205e44e48a66824b0c045748019167210040da835d04ae2cc43d4895518722cd45878b3b172a255c663874d064e048401d8623135254f44818ad301da04948a681791b1a09cc5f885b5166612d495c417980ca03746bb412592aa2e5448189611022255c66883c724fa10d4183821109f604940bc81d284af006459c830115d20d74587825115421ea4569895719a22cec59a864d0e023c6c1e3927d060a12345d042519676085e59a8701039730f456941b586522cda0a9c01916722ba455d835d0f5225545ca8c39197a1c9461d8d5b065e09cc2cb8b1e82432c3c59a80d700c62cec8a683df15a502ae21e8a3480772cec18a803a80bf344485b84a11726167c393830e80772cdc2fc830115d2006459c805f16661c9461d8abb064e006459c805f166606d458f85f9166e1c947598afd06022ba415e862301562c3c93385bd12ae25744aa8b931b32310c6688e25176230e46888ad3094e03b433f85af130e0bdc073820f071223ac1a1803b0006413c2758d310afe4524282854a8077129c252832713520a5c0e5803b03ce2a146e7837b154102ae59d82bd05f22cd45698f1301ad017e59d801916720c045748b37036a2c7c15e805f0bf20ad4090878f0f161e4c055843d161e057c0a9849715421a74353825104ae466418e4153856a006459c91b702be440c4aa849701da2e5434e86a723ae083c6ed8aba81571e4c3c5878f06022ba415e82b500322ce40da8b1f00be17e454282d70f5225746438ad3166a2e9c42b843d0c762c3c0af9103092e03b4353820f042e36741218347006607ac15d83a90156054a15dc37d19360394667412186022ba415e82b502422cda15ac01916720d741b9836915762a149668aa0824319e400c8b3906022ba40da8b1f00be17e4311838512ae25544b08c4318722e544088ad3166a0aec58785bd02be440c24b8121157632f46fa91d51b5603fc22d91e3027e036c6bc886f10be083c15a81cd0d422a1411384390d5e079c3a88d7b16610aee1808ad30c9e06d458f93ff157632f42c48dab01a6299a0dacb3b062a2b4c59b830109860af40da8abb0f420bdc15d834d06960cda15dcae900322ce4107823105762ccc2258725191e49a20dac30115d2100430884c300be17e40da895518720e2c1a5c27916690af602f85f906022ba400c8b3907f60dfc04482bd06960e5455d835d1c560e2e1698b351666193c3fd434b86fe0c041ca838b06950e5620b8ad286ff06dc1fd83011efe3a5421085310a6a0dfc59b838ba4f22cea1bfc2f706022ba402f85f906fe0e261808ae900322ce41b9836906ea2cec5428aa114ce0f7472e8b3486ff1d3400c8b3913521ea44ab895d12aa25846638e25190e30e440882d3166a2cec59989bf0c9e083c11786e5150a1bbc5c887011cce3eac0bb8b311b9a195c51884ff03d1017e29c837f00bd0ca659d8315a4f22b4a02fc05f15a506d600c8b3906024f3c574405f9676017c42b8b3480bf0c04574801916722b4c59d8b3500be0d741b9836906ea2aec5428aa114ce0bdc79d405f96761f8459b8b3515a6) (ReplayFast.packedGroup 6 0x2aec2048dcb135e0a3c1a041cd839a2cda0f0cf1b166107362fc8b0f003a2cbc00c8b391ba225745d8877319e5072e59d8187830e2b4a014cb3b15a600a40c3c3d712962cd2014c05b161e0074597801916722cdc6e88955187200a47b482d280532c7c02d8b0f003a2cbc00c8b391ba225745d8842512aa344407087250eaa2f244d488a50cfe0ab4014836480b7006459c801d030e2ec44ae87a700b602620c3cb3b0e262cdc39280191672109400e89a90cfe19f424b8187163e02647b484a524e61e9c76d8955005230e40f182d2830f2cd421e8b3b0cf2003c569871300fe2a840d3805b12aa30e45ca815305a60fec17d856e82a7006459c85f90faa311c2da87a101da046455d413d88fa17648358549147a34dc4ab895d03ee07e446c8bf9099e02ec0d4930080b7006459c807f1542007459790510f52299c1ab836d00b62aea03fc07f167502ae1e882f306460c7c1c6820880ff2cd400e8b2f00322ce41f3818700fe2cdc09e80ab02a6083c08a824116661e9c6198cec815704f41bc8b35030e2cdc00e8b2f07ce01fc58f8f690156255468881b516661e7c2cd80ed19322b4a0dac955187225745d8872505a636641fd80ed1d6d04f60da8147166a06d43278abb003a2cbc1f3807f00322ce454283610f5e2554688813d039a2c3c0e5801d165e2c7c6c688a4839b2cd40b48ad283971e7434281150f2906d655d8b35030e2cdc00e8b2f07ce01fc00c8b3916661c940da8a8506c208320dac1b516623ac456941b5871a007459783e700fe006459c8ad317de07ac6d18d7c81570bc400c8b3924ce02ac587935914cd061e1f3894a82a71e841bc866f15a502ae00e8b2f003216cc59c405b89a62a1201dc01d165e006459c85d90132382457e401d80322ce41808ae90156016c55083690f52257c65f801d0ae600ec0a98abb030e2ccc0da81d3039a06ec533862b01da53d20c3c187003a00ec02341b5839600740a98abb00322ce41808ae9036a02ac02d8aa106d21ea44ae8e250076188c4d4872503a6299c77c87030a0a190411e853d285107363d081150b61072e00c8b3906022ba402d8aa1034602aa0c3c05b154202ac1808ae900322ce40c381a386d21ea44ab8cd11fcd061e055801916722bf41808ae9036a016c5508623135204940c38b30824b0da43d4895d11b2255c663953d0249061e569815315760bdc00e8b3502af1e8408a8cee82a7006459c830115d206d4055805b15420da43d489611022255c6688327080248447f3815702a62cca0abc01916720c0457480ab00b62a841b487a912ba23644ab8cc715a6007401d86231352011c57e812501e62cc2092c5d308fa1c0c00d8e1b0182085411e40f385f6052202dc01916720c04574805b150a0dcc3d48955172a03cc55d8ad3024a2ccc65e8bbc824b2cd400e805d8f3a0172079cb3b00322ce41808ae900b62a141b981b50f5225747128ad301e62ccc3928da31b2103ce00e8ad3166a1e8402ec1150469016e59d821716622b4c02d8b33167608e417f801916720c0457481b5015615cc17983dd051a255c4ae895512be25846638e2517622e5465f881101e6333ca2a831d01722aec5b883931a1e299c07285d700ba326c1fd80eb1b4619643fe835303f60502079c1eb1b46196202ec1bd01e604da02dcb3b003a00ec0238afd00b62cc40e580ab00322ce492d8957198e47ba02dc2030d5e1c6200ec01d15422cec02e8b3100b613ec7aa824480bb016c00c8b3901562c7c2de81b50de211fc69b405b80322ce40558b1f1676007455085bd06022ba409287a712ae016c1b98a8506ba2aec0ab86ef198e2cc401d865903d6515494987c500b9016e0ab86ef00322ce40558b1f0b7a0c0457481b5024a1e9c4b0881112aa2e544ae8e2512ae310c6638b31003a2a8402d86231352478c14a81a3150a061c32c81eb238608f41638a0d27062aea0d1c019167202ac58f85bd06022ba40da81250f4e055c377829512c2204402d89571886478c4ae8e25198e2cc431189a91cce067e32c8d392386010a0c3c019167202ac58f85bd0f4e016c4aa8b95003a2a841bd839315762efc5334157967600740e58aa0824b00741288aa081470f1c78d401d9676016c00c8b3901562c7c2de830115d206d44d48369236e255c4aa8961188630e4688881123c6061c00e8b31024a1c543e783c708b6484c21982470c0e07b200ec18701462aec1808ae900322ce41b480ab00b606d458f85bd236e255c62189611022478c4aa8d11187225746438cd1198e15cc31189a92a7a08f44be8a0d22b6073c23e80b90c560c1457e839d150a116c1c3801d007a055c0dd80ed087244243038246830f0c04574801916720da40558b1f0b7a46dc4ab8cc709f604945bf8b30824b2b4c0d18b3a81470c04574801916720da4055805b036a2c7c2de91b712ae310c4b0881123c625545ca8cd1198e2cec569862312063ca407e9211024a13ec0cf80a310b6061c0d1c1e11669067e00c8b3906022ba40da8ad31676049427d927d01562c7c1b491b712ae33444b0881100b648444aa8b95120603f490a85bd1886478c61c8cc70432116c0a08b351e36061e4d48b310de20dda092c0ab00322ce41808ae9036a2c7c1b491b712ae33444b0881100b648444aa8b951e5248542de8c4323c630e431189a90126))) (q (q (ReplayFast.packedGroup 6 0x2ce400e8b2f004a2ba459d80d915420da40658ad312ae2cd401485cf0bb2177404c8b0f15fa299c21e88570fee13240998b311f7207dc54282fb01a613745c180b7034a19aa014cb351676006400e8ad300aa2cc43808029268907ee0f5906880532cd40128ae900322ce406c8aa115a601545988b3b0c9a032c4ab8cd106d207ec1e3927d060a18b401481eb181e41a49db8f3d24f507ee59a805516623c6c59d4055803a009400c8b3b166a2b4c02a87f710ad015600c8b39004a2ba406c8aa11676032c4ab8cd102a62cd456986fb00aa13ec93f415386d2465a02ac74d02a62bf400e8b2f004a2ba400c8b3901b22a841b480cb12ae33444af891b12c220440f68cbf12aa344462189a904d201e405280551462221c475890b150a07ec1068a67040e08242028cbd0852046c0ac8e9d163d08360e4822d0bee2f92104c01d165e009457480191672036455083690196255c668895f1236258440881ed135201e43a68afd040e08240c387650235082606c8aa1019625546888c39003a2cbc30087d90a4a1cbc1708b1e840f2cd406c8aa10196255461c801d004a2ba41038abb09de05645998f690b5d081e06c8aa1019625545ca8c3900322ce40128ae906d20074203821b05c23da20fdca850d9a1d3406c8aa1019625844088955172a255c6688019167200945748369003a2cbc18288c703d60724533803d03f610cc16482db04e23bcc1c38aba83f70094574801d165e072453381c1166a036455080cb12ba2ec465e840309de056408d8b3324e62c7a0f6c3cb019a0c1c3ea90b482a7036455080cb12ba23644ab8c43198e006459c801d165e26a40f08b0f087a445c012801d00322cd459d89a916722cbc57480d91542032c4ab8cc71886257446c81e1161e2b4c42b87f70e9a2584408895f123625545ca83690cb6195c0fc81ed208a150c6c0862f098a2c7c24b815283db09a437a80cd038e24ec20284030a7e01da0f0d53f1ede34e423e8a3d1b1e0a2438181f7035209a440b854929f101ae0fb8a3100d60c140bf835e81b3006400e8b3b004a2b4c59a80d91c0e1fda0e5c58d0cd212343368fe8830f024c472406186d201840f8822924e242d48e5850704d105763cf82f7146a0e8c96c92c50699032e00c8b39004a49a457440a182ba20ec05080cb02fe1da20aec837023642c415783328113173c698407f85e23d544b18e8480b70df41788f5512c624fa01dc1c101c210d2014c43d2575009e2e7900b046d009659d801d007600940448f46804b009456983d70489009659a8025166e1f8c0148b330076061c58f801d0c9e1cd437d8be9233a3d842988f7f15a610441eb836a804b00a4599803b030e2c7c3ce801d004a2b4c59a864f00b6187425a8539291225a4013405b966a2b4c1eb808708220572012c029166600ec0c38b1f03c2006459c807f1542072c3918b3503da2aec1ab87a912be246c56983d700b607ec0148b330c9e1d343ce801d165e006459c861d2596009429d948915fa398c1298ee517b1072e00c8b3900522ccc01d8187163e1e7403f8aa1166a07b455d83570f5225741038e250395081e0c38b1f00522ccc00c8b3900fe2a8459a81ed15760d5c56983d700b607ee043815c8397193c00e8b2f0c3a009429c853115fa1b943778d72830f00ec00e85910c3100ee0148b3300322ce403f8aa1030e00ec1b681fb150900ee00c8b3900fe2a840148b3300761eac4ab8cd1198e061c3cf81cb163e078421289a9166a193c56983d7081a0bdc0458983077a3c4c542820705c608243728d9901da0d343478c0f166207dc00f420980322ce40148b33030e01fc5508ad301162a1459a86ef0e0228c459841879576061c03f8aa100322ce41ab8029166600ec3d58955187207845ca840712be246c0e58b1f003a2cbc5bb8d1112ae331c56983d7084a26a459b8b351e362cc43e7914d0dde05dca9881550c66454c3958d9502c907360aa83af0c65072e0e5802916662b4c0e68b3483f7022c56941cb95762b4c0e58b3483c32cd40f08ad28077007459780191672173c01d8b0e83db1e74327822f10020fe417c903683c300a4599801d165e3d9c2fc81cb1576073617b81151469072e1eb80291666006459c807f15420d5c02d81cb096a05720e5c1152805057617d83bf077a05ac13c8f7e80b71e7432783fb06b62004107905e8053006459c807f1542007459789a916762b4c1eb805b161e173c01483fb081a0d6c55d851906ae1eac4ab8955198e310c6688c39172a0cb459a822104460574301953f031649c40f0415d87f60f5c4a582d280532cec014801916720074597805b161e173c56983d70cf201fc55089a903961e243c687a1129a0efc1de8abb166e05743928dd112ba25544b08e25176230e476a81ed0fb237d459a84091e2630d433f8dcb05c60cac542882706422bf40e685190a8253bc1f941cd803a2cbc00c8b391ba2255c6218cc70b9e26a40a08291166202040e641ed80322ce4392801d165e37444ae8bb112ae310c66385cf1352180c3008b350cfe088c0a0829103c10736363810483972cd402d8b0f003a2cbc00c8b3903962cdc6e88955187225745d88e2512ae310c6638b3b0052173c56983d700fe2a8421289a9022a1c940e682d30cfe54fc1568f1b166254f47ee80a511520f341328a672476) (ReplayFast.packedGroup 6 0x2b8c0188af6800700fc54c836f14be006c1b08b6d061a02345778f6d072244144ae8955176234442e38d331c1e48340d08681288a13ac00182968723125c08584510f762b9a00dca9906de297c7b68361007e006c025c37f15cd006e0468aef00362b8c17a8af280372a641b78a5f1eda0d84046803f069e006c025839115ce130c0e94391807a02a400583a707760e421d3c3b515e10e46577859115e633cc5d8895d0f4e0e7c21e81b48037006c54c836f14be3db401e803f092e1b4c565802d24fa1f3c578843d0991006e1b0803f15320dbc52f834f1eda00f40468aef092e042c1cf87a712ba2ec4572802d15963fdc33f820f067611b400d80b90a010cee01e84e3224e155c2a889cb24fa0e9a12dc9490721013e2fe825a809b013c026425f8676097a00cc5ed00310f662f4801882cf059c00c43d58bc200621e9c61700310f3e30780188777183400c43b78c1600621dac4f500310ec630a801886c713cc00c416182c2006212dc72504b50136026836285670acc8094303802a0c0a166c2cd05190cf6642828c858b0dc445d40b7822a02da12fc33d04bd066e162819a875b1e8425f412785f2049a1d4c46909010bd63928eb2805f1aec0174017802e0bd2173c01505cd01fe1be807e84f7193413d43a785ee10721c9c6c72a8505ce1c981728747333417041ab83560af212ec25d05c10e8669182b0873f356416d439d98ea00921cdd14104890e5e8a78412872b534415a438ba80208d21c2d49b05190ddea59841286e34d5c012433fa51e104a15bcb73058d085653482e2841b43bc016416f995a0b82025c3611eda2a641b78a5f045600f4046834f009653641a1404b856e09bc0258018821704545c0408d86c23db454c834f06de297c56582f729b23b3a01fcf6d06c20d3c1bb836906de2bac52f803f15de05bc0db8ae30bb241ac4aa8d11088e02342238ae7045e2bc410680ed02164b4c2cf8497137d08361068ece836f00f435d838482df0d847b6837706d200fc57784ef15e100fe1bb836906c206dc01f8ae7041a0ddc1b4836f14be3db41b0821506e100fe19f837706d22bac01f816f15c506de1bb8369007e19e41b78a5f1eda0d841a7838b0a6a12f43d08acb05ee27f47d481b706e10e2e1bb836915960e262958018867f00fc33c85f906ee0da4046836106de297c08787a1022a16dc18d81b58bce0062022c5eb003100fe33c837706d20dbc52f8f6d06c20d3c0ac809915ce023401f804b0d9a2bcc0da87a6807f0d841bb836906de297ca6c803f06ee3db41b4836f14be00f41a7833e807f00fc7b6836104562954107837706d20dbc52f8159013201143d3895d176219e47fb867e808b01141bb403f86ee0da47b6836106de297c1a7803f16fa0e240058045808a00b21c4c34f06c23db41bb836906de297ca6c803d067f021c84f403f807a00fc1378159011a2b9c04c92c1247a1e9caa0886712a906de0db853514a908567b683610456043c08a87a10b6e06e624a801882df41ac5c68954810b17bc00c404586c20da41b78a5f021602141a7801915961064578833f02dd00c63668b7d007a0e24575815901322b9c018808d0f4e25544af8d111236085429e85530c66002c0dd810b1d1e01140dc4215807a1b3410a84e9010e125c701909e87131b345be803d0152157449187e1001614d431f437786ee2aa41a3ca970493092400c416f85ee1bec929800b083205bc1e79553068d0e1611782f90ac600fc91e8ea486ff04547da84c304560be41b84377955e03541b48af686e31e84087838706910dae3c887a104620d9696c834c816f137405b4001800210521b0c0011679058e0008162869700045dc41df8002077a1a0c0010a9d02b600080ac866f0004644418580020612025c00100950cce0008b78865700045bd432980024f7a190c00126810c560009438862700045ba430f80024d12186c00121990c060008f3685df00041d342e380022a42170c00113810b6e0008af485a700043fb42c780022b1a15ec00116c10ad60008b088563000459542ab80022da2146c0011635095e0008aac84a70004539425180021b62122c00116ad08ee00086d0846b00045a7421980021b6a10bc37520c508563668b3e842300049488ac71b062bd2016c02d16bd02de06780b682e3039c4a1413186ba2e5c9e7402d96762b840b8802c81ab00045b2402d95c20bec0168161110100b60008ae105f62d941088af701aa0dd41b4835d14ea2abc564802d02c2241206ac21115c20354098917884232b84940813189e634f206ac21115c20bec098870502c200b405b818f05de206c1d6841901a900b65708705005a0aac005413195ee2abc1e3885515920854000821716ca2b8417d8161016e03b4481889b114222d44b084350f5604c453a84dd1fa22daa10bc00116ca2b8417d830711162e5408c80ed02c202da10ac001155e2d941e3857684232b8417d82110dc20f141b881610bd1084669e8ae0841b0bdc5654209845e1e7c17c864b0621081e11d84f8839728940aa40e98eba2bb201cc79101d100060008038823f047c2304001800231ea0d2d161003104ce0b8801880030064124800081b345e42fd40cb8382101421a401380260054186405588da145a014c24706a210ec10c83c90755009601c8ade803b1a5c0e540198032)) (q (ReplayFast.packedGroup 6 0x6f40e1435586c6097e12f8bc6863f10f4104858882cf059c189c0191faa0f62174c2e905a61f2a174cc5f0f9d082621e825f0412161216ec2d321dd09fe0f783b31a55007621e801c84170f74103cc3d0f96317c169408d811a082c16d41d18c0a07420e1c1c3048d079621e8bc720ea00642868584832f1bbc0cb871303c9078e0f1848d26c50796377830f15b5051633a81eb0289065e3f287c682fb49e456d416595e226e43a688df04d1036638e80a780d216240c787ce800f036400383d715fd001e06c85730f9e1bbc13f80a715fe001c260802b0ee22d6c33c80bd02563a8c5a5816506b60ec416e41658f9e10f409481e505f615aa094c01917660f02015c7cf087a45343838081034a14c41ad8eb8800f09fc57f80a70f9e036421e85730056001c8a6870701023ae2003c7d90dde10943b88b0516b626e41bb8fa30cf204ac8358a831bd228444ab895d12aa257c0dd817d0592331c46c8b95123611741a7812915860bdc00383bd1e823c42094c72d032e0cbc19680e302ca04a410388c3099e1964524848484ff17e42fe827e85bf10f486181b484ff1f3c21e83d9036a09fc8a6808115fd09fe2879095164e519c2da40a7887a06d43e7850f0dde0f642b987d915fe020463f914d00d22d2ca048b5b04fe19e409580a70982382416ec099164e1e9c4ab895512be331c688891b0cae166452483a8814f2d6c4dc8377160a1e9c5418de912ae05f4663904500bf17dc02bc0a7121100ae1fd80d90056109421e85f915fe0c3c1eb840d06b652043778057076214c418981a50f5631fc8a6895d12aa2d2c5828b5b13723e8c5618b2717622e5402f8d7d1422081c19640d9887a0b4c57f89070b0900ae57f843d061e0d6c40484450b1200ac06c907507b20b0e298801881ab0ed40da406f86c61baa017c3d100da26041ad800b02d637e2000c36101aa00bc000806f0059076e08a81da83ff00f471b8aa282c70d8c8c040d581aa00bc0b1836103fe1f941878024856f17cc2f883cd014e229a126c5f12176160a0ffc02f01aa0d840ff83d7004907fe0b187c901a9078e3258e1281ab00bc06a41dda87e002c0b083cf0369038e39680e280db193c39f806c83ab075437241db83b61e243b541db8dca0b7c0eac36300d100be017835703aa2abc0ed8a9702c60c3a0edc02f06ae2abc0b18361152e0f5c4db41d582c60d8401687e30f8d074624e859e82c7015c0178b21063e095a02bc36102c600b420980251722015c0eb80ce82c700b4000802f06ae0d845c8805703ae2a5c067c081019e0642082d06b185e35ca017cac9005e04145628361084a41cca914105805e1d34082800115921c041878ab0820b0414016415b81020f62082c361005e304c000408782c20ed41dd81b4805f0b1c590836102b607740e88d1f010e00bc0b1834f005a1f94a7b82c905ba04143e686ef142214f40ea8645034f0eec005415b805a0b1c017839503a2347c54a8abd20d6257446c89571886331c2ec808707162c844c883610002056ca3181a703c20e120adc2c720d6257c48d895d11b2255c6218cc70bb226445ec81bb03c22ac455b815b229907461638b21069e021c1b0816305d23134016415b810211d2096c3630369047e39192aa820b0adc261864281230fac082402f805e021e1b08ac907ae2ac203dc115036900be1638b2106c200bc0eb8001229a2b22017c2c7005e347c590807b06c210940438ac10e4a024404c83a128c61e9c76d895d12aa2ec461c8ced24e6078c3ec4091858e2c840b1836109ba2a8a043c2c7164201ec01a80990f4e25546888087092e0122043c2c71642058c01a86bb005e01ec01e834f236a021c096406d876a1b92017c2c71642058c036836113d200bc5e187e3159101b61b08163058e2c841a786cd007a0ba4138926517a601b2017c24d0d9a0ba416181ff0e7600ba036cac9049a0ba43a6842520e63354233806d289a074424c407b82c60d84163811f069e024403d855703b62b2208fcb2106c2077456487e50c9101ee1a78163007a0d840ee815b1a1606cc8da835506da138c4b3861109862b2403d82dd0fca4c5c08f436d82c60d841a785570aa2002c16e807b023f09bc133897715921f9408f435582c600f41a7836103ba342c0d991b5095e16a4005807b05ba09bc26b8ac90fca191a048cb2102c60d84048930908a213641264195a01e17f42e191050a92421c541895d12aa09747128d11179a166c0ca83af18360592191c2ff06da08520d6c1ad069906060c0823c863f0d5412943198f9e0c642c642ef863e0c8c10182ee86f705840da436f81ca0d22077c5030a12141c07743599c9a0eb21a4c82f0ef2344a1a2c3dd2312326c072831f06460deca7e40bf818e0d9c05f8dce858329e40768dd4822f045c53c42978be615f212fc1b528360062104cfd51cde51d41ec41c782a210d2003ce6502ba0dac1d88133000d05460e381c1075500e6178837d29b23b3c01c40f59fe60d7c6b84091964205440b1408d90860b1c1ac82e28073192c01c40318d660bc43cf8349068a49bc12f81b30c9650ec0058bfd063e105c07a80310e220fda025c7590a061d7a018c37b09de082407a924300d21c7c1f780908037364c160845880072a6401f83611eda0dbc52f804b06c23db40468a9906de297c00d834f0006) (ReplayFast.packedGroup 6 0x2c0a0c9c05f0c46064c1c2829b15ad0e16558835d063f03fc568429b9432255c6218cc7011e038c1b08acc832728644aa8b950e4a1c8c0c98b4916462afc327869903aa0f844e4829b14d5064e50c89571886331c04787250e460e140928afb156a0d7407f41258326188c23e812504ba15ec5bf8a3d063e34e2092c623134a2c943278699071207541dd817707c20204005812504f220bc54f40ff8c0e03fc88143859432258440889571886331c047872d0e56188c071811b06c2267455a835d23c62dfc1ab436190c211f46c78b7f1b6e17d2174c2e906c22b3a1bbc7a70fe60d041bf8a8086c31c8c392835b962a193c1998ab686af0d7c04991c31af507565c881d486670bdc1c483cf0776002c13c8319882e2e9a174d3cf12aa0ba41408ace85d32e543928b150e462c34567864f07120f3c1dd89c90016298c13c89812462263c14dc1d9019d09d656e805f16322c1c053827507f6101492c840305ee0ba4789921f12aa34440ee82f7160e2c643118b4d08fa0c6414d431f9b6e0a2411e431996322d3423e83b7022a3ed417b8b1914e20d143818aaa85372c642e98b29241a25f46db80db121217d427d927d070a01a213ac05f014e0a6c0ee827505d30bdc1b9837506d22a3c5388f3b15550a6e02f81ab04ea07763268701010e1f3c0ee836324f909d65838b19243e258440889571886331c2e98b4d08fa363c6db827485030edc059c11500f60f641b18081016509d65a68b07137a28f45d49045238609a20d1c2811e1205c60b88732814f029c56d407b876e01ea0bec4590689029e05383b70711029e209805f014e2c9ca04808f0f4e25745d88b0519f62d4a053c0a70c96017c04787a712ae33440be862315522bc414989b9160a2d6c58b8b27034609d43e783c724fa319c27d81eb0cea19c423686af12fa2a34512823c84eb017c58b81a30f4e25545e6829312c220445ca895d1c4a255c6688c4324f61bbc63f87c504da0204a4b8ac306aa484414091d303b212b40c8847921d909b60b0838a84ab1f04129418986ee30f20bec3dd014e30f438b8c7f01025322053c62300be104c0538413011e1e9c4ab8cd115520a4c5788c2316962c145ad8b171fce049206cc0e529bd029e02f808f0f4e2d2c1ee87cf0dde255c663865903d6333c05c8b0523462c5a02fc05f0536009202fc05f02fa1c2c14d80a709164c74241878f0631029e12a80d904da0a6c21e805f02fa1c2c3e782e91d2e06241e981b915b61cdc32686e704ea029a0c4c43d07b206d40c4831b1ca616d2174c03f01321eac4aa8d1128ae22ea14dc05f02fa1c2c21e87cf257649f2136c05f02fa1c2c8448a21087a1f3c14d80a682fb036402f82d31f3636a206ec7ab12be246c4aa8b9512ba38944ab8cc7052a195c52481f481a70f2c1af405f887a017c012825501b200fc02f831f0b1202e457f86fb152e1f3c1e3844080bf10f406c83330826034c06c82550666037402f817d2165017e06c80d301ba0ccc12a803f0ae6026413687ab12ae257c4b08cd1197e246c408835b06ae4cfc1b082f707220fec9aa8af103da3aa41e4805e81bb32e42c4927d01ba0ba21c8c391197249f21c8c2e9070b02041df436184aa036401f80990f5625546888b9518722bc45938ac3292e166490a84070fb2001c34f852300ee3f8a1adc0d906660954554433390ae0ccc169435781b244e2136c5f907b20204174927d090e09b2069c43d01a505768168a98825f1e840ae841708324b6496585b680bf18c483d805e81a70d5c069812f04aa1bec1ad87ce86af2b6c069c12f01a60cce37d87cf24fa07961b181df82660062069c0d30b1a04cc18940d384aa034c83a8360825f04bc06c82d303be1f2c3e383571721077e12a892c825f036416988570826036416989070b1a02e43e583c710ae095412f40d9825e03620e8c00306ea488206cc43d01b106de0f58eca81ef0e1c0db40d981ee095406c802501ee095457f80d98b12410406980638b0a121c031907501b103de21e825503a203dc01281df1a860e120efcd4303ca0ccc3e78ea303bd074621e8aff1a86074412a83848717192c9ff438583ca3c6c3e7836d86da0dde0408c7e83a306340e8425f95e22aa41b4844083a310f40e8825e86b73a5c4f24357831e06242c690c10031097e861825e83a3074412a833383ca0ddc8a6429386d2000a0efc2f703be019c28a858d20ea485a0efc2f700d20a4c1e190750b1103de07b818d887a350a07bc0f703be1f842ae913f0c92063488641df81ee077c20980630049036693e82fb01b245643e7406380c60f7c06b4063a29a018c06b41df83a2095421e858920ea00641ec83b5079e002c57f81e511f1074612a81bd887a16140bec58920ea0c4a07bc0f7025f540c0be40f784aa0d5c199835b04aa095c1638253056a077c1588f2901ee226444e889f1136334446c8831116a0744209812f1e360794012412f84aa095c15e82b505b60b840008235070a0f1c21a8307037a04bc23d8544870b45341bb802486af09541ab838507163c6a1c2c255070a0e2e0f28afe870b0d5c8a68aff06ef10f486181a486db10f41b0c3130b0907960f2927c86af09541ad8357164d0d6e21e8bf1076e41d41ec4357a6f625545ca8355955229bc56180f7292e04620e1c43d06aa0c7a0dec433086a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f648a4875f1072109ca7d40059cc22ec433e8811012e01c420287d9033a06840cc8119104e10e411b82d706be20e44658225000a12a204bce61012e16bc1d28609121a0d7a04bc06b040a30ea02bcd11187233446218cc7002a1304311805f0b7a09744c3803716fe025c1a781d1073600047b6867d24e633b424b8057041e36dc236833a812f00dc02f825d0b7a00542608623012e2a9c939805702ee478c6db8b9107f64fec23682f71e2601a42ab83630a2d025e2de953d1fce025c02b823d108e181481c8ef9207630ec08040d3824205ac03d80150982188c02f89a116262c3404e8a9d05261ea44ab895d12aa25846638e25176230e45ca88112a7a261c01b8b151cc249cc3aa824f00d6100c167875f0096044a035c7a912ae3344663811b00d613ac11480d3244d04860b5807b002a1c9404e817d024200dc5a441218e561c9426086230302255c4b08cc7188620443e887d3006e2c944da9031073616f48f1953d02be2dfc090809708ee45f20c0d2670f520da454f417d80be00dc58a417995024f148d4416b8c46017c4de8b19169a2ca42de809d15560a4c3d5817912ad027603d808787ba0bcc8a6808107121de478c81a680f72b6c00a808700be01ec04e816b08262bc458b8aa905261ea44ab895d12aa310c6688bb118722e545ad8b4b16a633cc1398497158602fc0858a6e817f175c05f416b80be0054043807b013a13045ad8413028608e4a048591162e2bc45a58b5315520a4c9348d7b1cc2255c4ae895503e2331c7128bb1074a30e45ca865719e61ff413984770952089443588d0813b12cc023841315e22c5c55493b11eda255c4ae8cc719a238946438b5b16962a3416b81f72352092c1078033013a1c8c8a4853d1d96138a04ec6a1133e027419a83088287104c5a58daf1551011e25980470c26130c249877705f6519c96c82bf240e0f1203dcda300be0054043807b28122d6c20985910982188c02f8b1716962d4c0a1895712ba331c7128bb10cae1d5c67987fd08fe35ac2a588cf11cd050e58b87a70f520c542118396827f017c1fd8125292d01ee1ee82f3187a01ec667831d01b2050c08a8a1480f730f414e952d00f50496179817c810f2c9c043805f0c46029c2098aa905262c5c5ad8b4b082646dc4ab8c4302de33442de86ef0c461bcc3788263047a361415940d1884e489a053c413164e2d6c5a5825d162e2aa42de92670526255c6638c4319a254f45bf80c31afa195c11e81ce810f30f40438412812b4624966834529fa4f72043caf100be0f741798087012a0fec8c494fd063a0aeca4b40958dde188c02f8b5b010e2c9c12e8b170b7a499c4ab895d12aa25846638c431c4a30e4408845b16962a341b98e6723c647940cf408f91c60252043c3dd05e6017c04380d9199e04cc1a4408785e6034499c4015814e02cc0438015014e0a04012408780be005414682b5056216ec11a8337057a0b843118087048a1c9467d8eaf125e1bcc3788c430af606042bf4087814e01cc01bc64f071204fc1e783bb0d32075400583e1010223e200ac0a7006e2b8c059805f15ca2bcc3118aed24b6255c6218cc70ba6005201bc073014e077401b8275014e188c02f8087011e2b3c56b8acd06e204944ab8cc718860052047c281010f1004201840507f6017c04787a712ae25744aa8c431c4a2ec43e9816b010e2b5c568899506b62b32043c9551a2225745d88e2512ae33446218cc700be023c3118087032626745808afb156a04fc5818c1105ea2a6c1498fe716fe015a17ac2f707ba0d1414dc9632299064e4aa8957198e310c4ae8e25010e2ec4047837f137604fe3a0873f053604fa043c193156a0e240438133079e1c140054193811e0d841bf8b23179a046c19982f503250dfe311801486ef046c123835f0eb10d8655f8ab913220d6e23e8bcd1b6e0d0608d82e986be0a7a0b5c05f15f22c345678cfb02d62c541c487410e7e0a6e1e7800a8327193c32e8b49160611f469c8db706bd05ae1ad8ace806f029c01b80b383ba01ca01bc0a7006e064c0598b0124b6255461c87d902d62b5a059c0a704ea00dc0c9805f053604944aa8c390fb202cc039429b8c46023c50c895712ba25544b08cc71886389461c881116fe01cc00a899d15f6116c4c3805702ee478c5c88369187a2a6a02bc29f048e1bcc021c0430ebd00565bf847d1b1e34e451e8db70bea1bcc00a80568327017c0c9829b12da32d49e78377156d0a6e02f8acf0fb202ce2fc80b28327017c04787a712aa30e456787d902d717e41c4413f8e821cfc005816b008a0d8c36e927e806f029c01b828100e504963d3925b279e1fcc1a08a7f06fe2ad204ac35f0a96091c3b0403780be029c13a82e90e4a1c8c0c980371692193c1998ad6806f029c13a805f05d2064c3928723006e01cc50c89571886331c04781250666193c5814037832628644ae88d912ae331c02f808f0e5a1cac39287230c46038c09f881905360d841b9837506d200dc04a847d099e1d3c69c4095960629fc54d92cd258e06cc04a43619432255c6218cc7011e0d8408d8a1912c220444ab8c43011e09748f1835f159a255c6638d388537017c14d837306ea0bdc199864f14da0e6c79d8a8a8537046c50c89611022255c6218cc7011e188c14d836186c22bea14dc25d23c60ccc1af864f1a72) (ReplayFast.packedGroup 6 0x545548fe7027a0a444668035080a100c3ea8155085900d63b8812b0c06091c6b584390c4e15ea00ac00305a60f7434982068027000c0068b5b12ae331c32e895f123632d404c808f16822c9c5a58b530bfa402c027400d95b6000c169927b00be000c00682d3002a011c02d8b17007e2d0455487cd078e2d2c5788ffd12ae3344009895d11b2310c66385cf017e29bc0f0803516090056006800300be1bbc751801500b7050c58b805b015a00d42d5405b807e1eac5a58aa915e2257c65f895d11b2255c6688c43198e08e484e8b4103c208b4582803514dd011e1ee87c8801b000c169927b011e000c169805f00b630f43e683c71696026401f87ab12aa30e45788aa912ae33440098961102234445ca8c430cf2011c5a08b2701962294837800d00e22d6c1af825f106e030408040718bfa004c02c8ddb080e03f40fb81f105d9016e047800300be1bbc751801515e22d2c023c03f155202643d5895f123632fc4ae88d91c4a255c6688c43198e016c0a18239008e130405380f7267e08b45374047964e4274023405b81322aa40008af10f56255c4ae8955198e310c7128b9516962c9c0538b5b1ede41bca9e829515862ddc0fa404781322d045828b5b1ede41bc70f85fd054d0056001820a801b031c93182eb18c5000e0399279000602cc20980730006077400680150f4204541db902a802b00540068003008e01c4000805b011901c65788b5b008e00345a987a912aa30e45ca82731585011e00a800d008e000a02dc2f307ba017c363817304060bbc0728c9b105e1de40a58ca712f62164005826b036616d426a94df0ced011e35684b30c961e740238a08801b01c40128015000601ec038800d15b6026c02b864d0e020d3c04b823300b60194244847329b20d0c0cd8bd681370a4c54b40978d8e46e41019521031e3c7c63f87c680e300340018015012e1c040388c3d042a3db41868256812f104c006807b0006025c1498aa8812f0bdc1a783dd063a06241a4400d801a009400181dd001a104a038c64d0e021b1c0ba400d801a01ca02bc2f902c228d2006c00303ba01cc578800300f6023c5ad865304da50243d4895712ba25546218cd11c4a2ec461c89b9164e2d4c2de898724e600345548fe7053e1bbc02b87cf029e0f1c038400d87ba30f4a90800c811f017c58b407b8006005403d8001042205cc046407b80f6009400181dd082501ee039807b03ba000a03dcaf115b6017c03d940916a61ea44ae8955176230e45ca8b2711f609743aa86050faa0a64561407b8006192c00a86ad24f6188c02f807b011e31fc3e2817701022aa44dc8b17164e525c2de91b712ae25544b08c4319a22e54408921106aa07640c880b9141a15fc282823c811f1f3c08e8a1c80f70f744ad81892991014625989a2800701cc001828100f5010e21c8d570869000e0018072806f193c3cf86bb045e0be41884005972207540338fe8800701ec00a800305c20b6c15e82350562001404e825700a225b44b78973124a226c6e18e25102200dc122867d19da1d549398497041e093c163804304ae08d416d805f069e0d9c186825305c600f419d89cb08da0fd432b86ef0dd61e24093404385c20ac46e182450eaa0b6c12b889b24e6093c16382bd19da083c33e8497124a54f447e888f00be0a342608623011e3f9c043804305920b5c1718097070e00f419d81b704cd025e158832904a900de01b807a811f100c1678ff30eb21bcc021405184ae017c1468235057a0b6c170807b002a00dc122808f069e0d9c195830d04a60b8c01e80a900a214643029273094e061400589352a8220c41f84051802a01ec1a7832b007a02a404b830d0982188c02f8051125e19f46768497041e0cec1fa816103bd01464c38cc719a2014204bc2a30b5e002c2fc83b506f50146a9e8351069e01dc08d808710e2238c02883cb0192152c18581eb03e208940b08ced1b8625243af82c90856099c3ec822b0bf20354005408f806e09144c382e10c46023c302845b24e6129c8ea892f126a370c7208cc71886334441889490b7e54f42d0809b1fce024c11e88450202228c06083070b02109c32a8758811f0b8401b82450982188c04b8899116624bc4a3867d19da1d5412782c705ee023c20182cf244a3fcc1e48042811f261c26086230236023c3ec83fb1e26030c49588951fce0d7c6c8875901a213aa061c11b11c61304311953d010e01440bb854b172201a43af855706c6145c16b846d09d6079c32d408f82361f542c980c3011e0ba402988f31782021a061cfe71892478a04bc987198e310c668953d1fce021c16785af008625246e1867d0eaa164c04b809b88fe1bc432b4097847a40ec10f40438096010a043c1410236024c1af8d6080eb100c1678c091fe6012c0f4400580060af403d8725006e0912001c07b0c46017c002899915ca2bcc5768ae7073e499c4ab8cc7188633440438003153254f400f80c316fe07c411e809a800b01ec0b5812101a6027400289b116462a942de82930f56255c4ae8955188633447128bb11872261c01b8b49018649cc14f8057029e0f24038c28918cd015e2838da6800b0274069812102d601ec00a84c10c4606044ab895d12aa25846638cd11c4a2ec461c8b951022015c4d28a9f05263f9c01b8b250cfa398400280750ffa148428d835f1876)) (q (ReplayFast.packedGroup 6 0x255c621806d12be246c2e7808d0fb2402c202840306ed02366e8895d1c4a3f744ab8c4300da2584408895f123633442e78603136601460f687d5009f091c9234047800637444ab895d12be258465a8c431c4a246c4088047157e4d0c8ea40478b9e003400182d321de00fc02380498c02150421640479fba01b402387d9201610142018340808f180ca3189b30802011a00bc05b0042173c009800d0c9e000c1698723002e37444af896112362044106803f00a201244d88aa50fa22b5c17b808d009e0b541e4843308760fec0748ba703a609e40dc408d8e5a1cac08d87d303821d4c3b240499ba2257c48d8957198e1cb439585cf00921bcc378874f0eca038c67b8096809337444ab8cc7213a0122028c64f0e46014456b869905ee05840ea83e1010206949bc87cc80a337444ab8c4300da257c48d872d0e56173c3e880510de60232028cdd112ae310c03680498fa21f4c6e889611022257c48d8957198e1cb439585cf16fe35ec8e1809c802f004c001872d0e561c8c02d80210b9e003432782d31ba2255c4ae895512be25840248cd111b22e5448d8811002e2afc200835d21de2a946ed9211019a083c028899f1602125c2a484c5099a1d9423c8010802f331c001872d0e56016c2e7800d05a6005c4c88053007e2a54a9e87d10fa62dfc04ec1511921014e006800305b9005e396872b0b9e10041ae90ef002e1bcc378875108720544014c3a31319005e1ae8401198e1cb439587230b9e19e484e835300a61f448058b7f026235ec32b832f041e470c00b805102a203e40148a9a8093004c001872d0e56016c01085cf001a0b4c4ab895512be25846218cd1123620440248abf164610041ae8b77201e478c87783ed24222a92024c957188601b44af891b0e5a1cac02d85cf00921bcc378874f0eca038c04bc151035218d2036c16f134901264af891b12aa34444ab8cc7196a000c395805b0b9e19e400682d3213a01b455c804928c6403c805825b21de2a54a9e804f0cae232c7bd406d92ae331c84e89611022257c48d8955172a1cb439585cf08020d741a987d1201635ec32b832f2386005c02780f902350086009805b001a193c00182d300be2c4c0108acf00f22adc04d805d007e1ea44ae81151c4a025c377898100da06e408b800a812f364404b82cc8137268404c8b0d0f4e17f44c3895712ba257c4b08cb50fb2331c6688e2512362044216820d08063f742a0803f153a0504a9e81ed012501e64d0840106ba30ec9e7812b0c0625744b0820d1c4a204454e8fdd008f033401482471a49008602f8b130026016c006864f00060b4c0238079156e00843d887f3012f383454040218e5a1cac39189a112ba257c4b08e25190e246c40880970b562be45c580210eca1bcc3788751016a054468486350fae060c21b40978c9e38340288a81041e04541b9824102f100864af891b12ba236439185490bb208fc3b28a8101c608bc2378861137e298c24b81c900423f6c54185f70fae060c231407980be000c169800d00b6011c396872b0e46268433c840106ba4f3c4ab895d12aa257c4b08cc71c4a321c5ca891b102201e42d58af917161d9408d80f50ea20d4c02940798f3a0034327805f096601446a2820f159e01740bc405386ba1cb439585490bb208fc3b2807710e2089c6bc40478e5a1cac39189a10c9e026458687a70bfa255c4af8cc712362b3c0238ab700a62be43f58a81041a2a749e2953d00f20236378874f00f70544319407986e635ea029c7230d3217f454181bb0392075453183e1019d011e39185fd159e1a643d3896110222554396872b134210041ae8b7703aa038c08d817706ae0d7c02980dc8027016c02f8b19278e016c02f8b190b9e2d344de800d0006004c56e80470f4e01744ab895d12aa2aac6638c4311b22e5403d807903c22c1a03cc79d096601e43a0873f0372002c08a80b080f72aac3ce85cf137a496474387d901da078408a85f920422c1a023cadd1632173c4de82d326962ca43ec820d07f6496401f8aab0f3e0bdc7fe91032092255c0768c4319a20d347b78153045e09a45188a8e802700340098047022a0be451a40798f3a01442598231022a06e4038d2d90b6d011e02f805b1632173c3d389611022257c48d8955172a257446c89570f3a1c8c5a689bd001a193c33c9259035601c410782af0d4e014424b8b0720b2147c023854302e2237c301900b04d101c6562800d15ba376c02e8aaa808f331c5ce40138e46016c02f8b190b9e26f4006867900060b4c9a58b2915ba01c4009807912ba25544af86ef01de321c688891b008e1664805803f092e09a44df8289050a083c1178243151d01e63cf87231632173c5a689bd0c9e19e4009895712ba25544af8cc71886321c688891b1ede1664292900b092e26fc34e820f045e2a3c10c837309820b2c04988cd178a12aa038cac503563c1c0af89550a462e540d1405b800644e2006c00d0825013e80580790be24232006c00d00060b4c6d4401580062d02006c00300be003400a403595ca173c57540159682374458b40139686374458c400d95e22b6c001800d002650244ae8bb116a619fc1078015007e0e5c6c9833e802b000c006940912ae331c32e8b5b002616445a089551872023c2e78b4b12ba38945a98bb10cfe013461a8fdd12c220446688c43196a) (ReplayFast.packedGroup 6 0xbc40b08795007208cc0098a608063005402d808f00221e7c0068031022a2b6c17b812f07a606e424c8231082e0d341b585a920ed00c62e780150006257c48d900b12aa34444ae88d912ae33446218cc7001a1d3402f806d164e2b6ca6a859901da3dbc24b8031155207840a98b0504d21acc5188a8d045e12c42b240318b9e255c62180151ede2554688800300be53540768adb05ee257c48d900b12c22044663800d258e00c41ee8a8d07f6105c20c837302ca002c69c8659160a07ac9378339063900462e78047022a00448358f070542042455a4011808e173c006874d12ae25744aa895f198e310c66888d918722e5448d900b13720e5ca4b8ac315b61f64008872315523dbc0a98d7903c209a41078b0514624acc54640478cf200343a68047072e3ff2023c5cf12aa30e45ca8d11164e0e5ca4b8ac30b321f6429181a280630bdc1ee8094802b2bc45a5805f000600343a68015008e00c401f8b171ffa2584408895f1236257446c89570bfa1f444dc8aa9009e2d4a018cb4b002a1804301804700be000c2fc8031022a2c5c006874d009201ac3ea87a10b9e0bfc4dc8b530f4e30d44ab895d12be258424b8cc7176232fc40885b700a203b419f8a6f1d522dfc09b80eb086a03140f4406b801a1d34a4b8b4b0b9e37444ab895512c2310c5ca881113720e5c5618b5301d6396c10d8f6f00a701dc025c151110e010a024c5cf05fe180c30085f913722d2c3eb804916a61cc43d3814112ba25845d8881100a20cfc02580eb035101463d08d93021e083c49985b68097173c3d38961102203ac4af891b12ae310c07388eb14de3aa44e3843517ca12b40bf8e4680931f5c2e786030c0217f41cb8ac316a63ff4398895512c205045ca881101d606a4024812301420222024c5cf1ffa258440880eb0c02180c07388eb00ee24ec4af891b14de3aa44e38be50dea34b2023c031022a00542fc8003008e00fc0478ffd12aa2e540249497011a2b0a024c12f15b5011e006801115b500c6a578014802708bc0184011987a0f7462f808129bd00360088025001a000c16988568023000c169800d1f36004c006800305a6017c008899915ca2bac5798aed1fee2bbc2e78dd112ae25744aa90ef198e310c6688e25176230e401f8a9919da54f401087d9003e0ab4a9f82e503e207dc436888305b208943af840902a900866e88957198e54f44ae8bb119da38946688c430b9e1804301801f2a7e07c40438009054a5142008c013001a000c169805f00a600fc3d4895712ba255465a8cc71886389461c865d2272011c01080110b9e01245a48aa52a7e012c3ec842d0b5e101403585410282055412383030792265a025c7a912ae310c66885cf2a7e2584408895d1c4a180430187d52422014416783b90096053a028c14100a206a485d857a80d717c42a391dc80a30fb412394290792084a024c05f000600340098053007e44e41698047004200442e787a912ae331c32e895f1236255461c895d1c4a32d47ee80490b2202a43d4895d1c4a3f742e78957198e19744b0881112be246c66886010c06014430186010f5225747128fdd0b9e255c663865d12c220444af891b17622a9c7308cf3009a01d4043814101ce025c46885491ad636da008c03f0f52255c663865d12c220444af8cbf12aa30e44ae8bb11c4a32d45898b15153a026c56780791fba54f47308cf3022a2adc10784970f420bdc00885af0fb20fec202806b069a150408780ad085900463d085f90c02180c2db834b01da043c53181c91aaa04ec12380f10021008689c87a912ae331c32e89611022257c48d89551872257446c8cd116322d345aa8aab0b9e39840108591009e402c2d787d900c22dfc2009271014a09a4438805d94620892027c5cf186a33446218cc70c022dfc0f081ed24e2024c13488cd1ad6195a010cb190f52255461c895d17624d2c59485af24e60082023c003001a004c16980470e4a215c56c404780060034169885715b900862e787a912be246c4aa8d1112ae33446218cc726962ca48fd900b1ede49c40c3807a8027003400182d31f36004a00bc7010dce1b944e893b720d1004e0098003001a0b4c42b8aca8027016c006800300be004c4b68cb50f6237443d487f3279e0d3c5408037156d004e009805b001a000c0108017008e013c56b805d007e3ff44af8cbf154a2b5c3278115013a0bdc05381b904f21d0418c40a79f6a0b04535409d9ffa257471289b10b9e2afc20091d5013a17c485d8e18809f011c00b805b0042173c009800d00060b4c6e8895712ba257c65a90ef198e389448d8fdd014e33dc02780a98fb210b48058405080615041bb404f9ba225747128fdd007e2584408895f197e255c62185cf022a1f543018601009e180c30085f91f6a29640ae8a79087203b49f68246814f37444af891b12ae331c65a85cf0052029c8ea87d9085a402c54a8405080654f40aa40a79ba225747128fdd007e1f5404ec6030c0217e46e88961102225545ca895d1c4a255c62185cf022a0274027d53f009d027654a808d865e03b453c40478006005c02d80210b9e004c00682d3008e1e7c02489b116464d0c56b89870fb20bdc87783fb080600fc5528ffd220641244ab8cb501da33441a6822f1512072c21640498b9e003400182d31ba232d4877803f009237444ae8e251fba))) (q (q (ReplayFast.packedGroup 6 0x2bfc00183d700560b7a00ac43d000a1624104830f1f9e1612009d2830429004600183e71c7900160028072801b34e45824005826a000e00880130016009402f800d00220014009800b002a000c01f82f902ae02643d589611022257c48d89551a2230e44ab8cd118861bec5658acf15aa2a5ca2b8ad100ae00ec56c85af159e54fc56c899515a20b140188bc90d7e0504607809303d639d2009c013004a0034008800500260054001803f28620044006874d00be2ac41ce899515962b3c56a8a971e0e255c4aa895f12c2310c6688c39172a344448d881124223f9c6bc832f0096083c568802715b24f9c10d822114f600d436087d910a21cbc26080310316061c3b240359e0e25844088042804f1cd401340158c9a1bec877827b00723cf2002c005004a004e008803500222a1c00640058022004c0058acb001a0044009800b064e1d34001805f008e2b5456b8403073a26545678005007e2a5c3d5805712ae25744af896115b2331c6218cd111b2246c408953f002a1f4c5bf81531cc2024c134806100b100562fe87d7009d00160058acf073a1bec02d8ad90f4e255c4ae895517623444002834f06e60dd453d8a5d00fe00541b19457058a168c2ac8054800b002c02d8ad907f61bec3e98e61041e3fa40228363000a1ce439b81b90362507c00c40059fd20d8c033806505e20014955878906ca3d02022c2f10df63fa40248363025a1cdc022878b0359011e00680110026002c37d874d0006011c028805d007e173c3d389611022255c6688cc715ae2a5c4ca80eb019a2dfc029405d80d2011c02885cf001a0044009800300d60dcc1ba800b0df629ec52e87a700fe25744aa806706c601745d88c390bf200543ec8f41023d01ae2e7800b0f562584408895f1236255461c895d1762255c66382ff0b9e2b5c4ca80eb16fe01ac2d787d920161cbc0f481c680d717e43e894570cfa04543d0849700e101a600880130016015c56c405d86c61bec024812d008a1cdc3c581af13b1016e37d87350c9e090437283d50091014600880130016000c56a40499fd20194096878f0009011e00880130016017c567400b8266002c01ac16103c9002e38282f724fa0efc1e18161083209dc0058069076a0692009c00300be004c01a839d00be000c00980490802011a024cab70b9e2af2023c0030026011c2e79138808f000c00680111c0e00fc37d813300be004c2d582ab17d216445f380ad0e9a26845888b13156e2c5419e8a9d12ae25544b08cc719a230e45ca881104360cbc5de927100921f64391872f05f6027c05b814d03b6032c0dc83c70ef1004e006874d0006017c009804700a250c45678acb007e1eac4b0881112aa34445ca8c3912ae310c663802922722ac456b8a9715b2012c196832f177a03ac7b7953f04360884021826900121f6432b82370af21cbc07c817a80b321b402e405384d2195c1988d8513c10146008813305f605841c481e524fa0efc3bc888c8087180430180db00ee212444380430392189c8588d30809325844088957198e18042fe86030092036c82289c71092027c081404780be000c009803f0f5625546888b951872257446c89571886331c0068011008e2b3ca1880290e9a44e45588ad7152e012c0f08ad117d22b32023c011001a1bec39a864f0dca0d8c099898105f649f41df8ca70711004e008800d1c0e2b2c00680111c0e50c402f80030e9a011c56782ff22722ac456b899515b20d7478393e712ae25544af89610262331c61c891b1022088c5bf80eb00921f64805872f02a2004a024c6010c06014a023c00d00221bec39a864f233a00e61b18fe88023004420940318be210ba008c05f0006169c56d8011008e0044001804880232b6c001800d0e9a017c58b8b41292e2b0c1cb8af11e0e255461c8b951a22012c593895719a200440798b5300622aa401c93e71519012e2fe80ff0fb2057c2928f090d3e05c201dcd85007501261c4816125e604cc161861e808f1e8417b92d902660e240dc841725cd00e608a870b0d8204cc3e783c700b20c4c7d74031801a00443858c3c804f1e7463040118022104a00dc1b9021a16da00ac11500a2006c0dc401383d20294972401195e2000c02f8b1700622d2c02f8003002a004458b8b410b9e257c48d900b197e257446c895719a2310c663800d0e9a004c4dc802716fe00e455481e102a62c141348ddf151a08b40ac8a6e8073000c4ab8cc700be00540088b17001a1d340098adb16822d4c2e78b7f004e04544dc895f1236402c4b0881112ba2ec417f813f024a105c0dc8051067e3aa407581e90869009e001895518720054008805f001a1d3458b8b4116a616bc4dc85cf12be246c8058d1112ae33446218cc7164e53545e48f6f00722aa40a98269095a03ec013403980be000c006874d002a0044009895712aa30e44af891b16822c5c2e78adb16a616bc68894d5164e310c7b780ed20160bdc4b0881112ba2ec401c87d90cfe0fec107834506fa0d0a01cc2ff16a600343e98039069e4a9c19f4039979226e42e780eb095a07a401d4013962e004c018cdd11681004e4ab895512be25846218c39172a246c4088adb13f2173c80589b916960e5ca4b8ac316a63dbc3ec80eb080e1cbc9f380a5009500465788b4b011e016c00a800d000600443cf8031042e41ac7fe834f007e) (ReplayFast.packedGroup 6 0xc24f800e80131c0400186af03c6303c05681eb068e028c1684007800e00240068adc800f002c5a58003000e0f9c004801509a2002c31e81eb05e2010c083801e802b002c004800705e2000c31e8015003f53f400f8ada802b0024001800b000a05b4a04801501321e9c4ae8e250045005600580030012001c0b681150f420bc46f0400b800e00bc00a800900162b5a017c00307ce0a6c00440158012001c0028014803f000c206856a802b000c31e81eb07ce002c56a8a5d0bba3b4c6be400b800610340b48014800f007c5a5801f001600240028003000e2b6c8fe80990f4e255c6638cd115520c8c0184007803e000c004816d15b6007c017800b0012001400191fd01321e9c4ae8955176230e4688800716a6535467680ed041e4ba2017c01f004300145a0401f803e2b5c0068008803f00bc0028009001600840068003070610944ca8a97159e0e746e88957198e334401a83232752007a01acacf1ba2257c48d89551a2230e44ae8bb112ae310c663839d132a0c9c01a8eb515b2125c3928ced052222ac085945715a21f6407082ad081500d6567812308de00dc5688195159900be004800d15fd00860029138801700240058ad7001b0084001400b800a002c05687a712ae331c668800d005e004c018402f800a002c00680ad0f4e25747128009000605b4a04802395b6000c1c083d7081a260c753845d05923b4c3ac40218266260a006c005001602b43d389571886331c001842522721974124832114ba2a5c5678fc32a7a0ada005c00d16960034004800b15ad003657f8009000a000c1eb840d13060bdc753856b001600341a780130836384413e400d800a0024001898300162d0475387a912ba38940068dad0f52255c6688cc700610036001840d07ae0e04045845d28120b2478a830e8013008456e802115ae000c0068009071e008c1f38021000a2bfc2d58acf159a28f469f8c968013008456d8021156200bc002802100021ea44ab8cc719a233dc001842500124ea454b839d003d0026002802100021ea4006812312ae255461c8b95198e334467b9139005e257c48d895d11b2310c001842507322a5c1ce8acf03c2007c5bf953f159a07c40fc803d00120adc6de89e10cae1bbc3e7803f07d6115435d81ff006a0c7c20381cc805f2bfc010c249169609240068003004200bc0119133290207ac021cb05147a2c5a018ccf700061094554935d003d00be00183d7151a1f3c3778a3115510086124800d000600840119133290207ac6c482588043092400080050f52255c663895518722d040018cd119ee001c12c85cf084a2aa400f81f103f2002415b89e10cae1bbc187400780060f5c002843d000e1f3c1fd8ea302520a2c17d92f6801b008456d802115ba0084558800d1eb600143d489551a220084017803100863d6c3d4895d176229ec02284e115b1011608a864f0f3a1e02018c02115fd00be7ad8003084a4d6c4ab8ad515ae265454b8a5d1cbe331c66885dd003d00860108249001a00bc179800307ae30f406c82b91fe100be0068f5b000a1ea44aa8c3900420bcc12480031682001c1fd84ed29fa1a5c7f84021801a092400183d715522d2c3e786ef1b5d005600182f3171e3c4c07280aa801b00bc56e8005005e003400a80ad0f4e25745d88e2512ae310c6638021008a2b543008603015a2b3c32e8ad71562297456c87251a1e19fc0268297010d00360178add001a00bc01880af156100c60178005002a02b43d38ad512be246c4ae8bb11c4a255c6218cc70042000c1f38acf05fe08e40188ad715622974532804515b21c9476a867f009a1f3c17380de805f000c010838d002a09240154021805e2b6c0178015000a02b400087ab12be246c4aa8b951872255c668800304b22d0402485fd16b62c9c0028015015a00043d5895719a2255461c8b9512be246c017800304b22d0402485f9001a32fc0148aa90fa2012c0018425169600845a9404b822a000405686bb096629e407681ef010a307c0198a6f066a04e2024cb5b008f00a40008003084a2b0c5378aa9080e09946e78a65050e0adc0df40358006109456b8add152e2b643928020805f092400a8005015a00043d5895719a2310c66380290006109456a8ad7152e2b3c52e8111003e3f0c14382b6801b0054001802f001a0e3456d802b80060f9c1798bef06de3412006c02f15b6000c0028015005e02b43d38957198e00a45a0842504b201240238aa9005600342fc8034809302b43d38b4112be246c4aa8d111f222c145938ac30bfa32cc0ca4047800a045405687a712ae331c55480291682003401a85f907b207bc53c4035960a2d6c6f48b4b017629ba006c00d169500be0178003006a0f9c0028015015a1e9c4ab8cc70f9e1bbc56b8acf1a722b32022c147000500be0018035071a005402082f31a0a03946838b8f0892011403e802e808b08eca26826e8087515c18b403f800636f40fe87ce80770924a2b8d11062d00e60f78084806b001400a8249015a00a456a8ad715ba2a5c567813d159900ae08a81b507b20c6c9f74015800a00541808099006a00ac57f4015802a2bfa01ac00308ca2fb200ac015000600d477680d6806b005400280010f56255461c8d11004e00ac4fc800715861f54a21402b8ace16440318eee804f000c1eb843d0056056c8a64015802a)) (q (ReplayFast.packedGroup 5 0x34c2009c00d15b600240018007002600f4363800f07320034000800b000a0f5c93d8259061e173c63f87ab03ae02044ab8d9f0322334405c8aa9061207ac13884490551004e0068adb0006002c12c83d7000200142d587ab12ae310c014800f047200340048007084a0c3c3778c7f02ee075c0408aa9160a3e8c0c88105142202e4220872d05060a3c15b84790b05003e010800d84922b7400382490002002c0048005001a2b3c56a8a970f52255c4af8cd11236003c78d8003078e2f44182848903f5003e124864d0246000c2128017159a21440ca825115a21d04346868b064a045400d400d8c9a000c1cc800d07261b1c007400d84921c043e3864d0b5621443d5895d11b22b3456a8549002a00cc130876f099d002e0c6800980160024003800500262b72005c009000e0014001800b001a1c8494d837901ca0584726835900320f64298910b1e820fe4774400d800a00340048007003b2b6c009c003003a260a006c005001602b400480070e021934006801f00262b3c3d58a9715aa2974063895712ba257c6218e25197e008c78d8003078e2f442448144804729ec54b80c7132a19343298017159a1c8c23585491ae609340e29429029d007e006864d00060e0400f86c7181e0804007401f8e021f1c3268041002b3c6c0018bd107d2114c03783630cca2e64133400980122d6c004824915b9002600380050016002400a8adb00060f9c645802b05e611141df801d810231fc187401580060024008c3e71e36001a004c015000a002c05680091eb61eac4ab8cd112aa30e45ca895f123600440118047162d005601080118012002c0028007015a3d6c3d5895719a23c6c12483c70221002e003801d037a001c00180270386139a004c0070012020c0084009800a002404c800b002a44e4a57801e802b002c00280090132000400380bd0f56255456d93a3000e000c1b681e28017001400480990002001c00587ab00762552007c0911e35002e326870100060bf40f1800e80130014004800b002a02b400f80238bf20e2456d401f80021eac4af891b12aa2e5461c895719a2007c001401580120054a048001000e001424f83010f5625747128003032e538a00fcadb008e096200ac0150002001c35780091552001400380ad0f56007c0f58149022a255c668879d0c960c1418483c701721f3c63f871504fe29e41e9853b15b642540d2401f822a192c3388d1702ce31fa00ac79d000e1abc0048567118a2b6a005c021001300140038009001602b41a3801503d600043d5895719a2001c0518304802b001c005864d0e0241a460786c7276e0fcc37285390a6e16d408a80388017) (q (ReplayFast.packedGroup 2 0x9240124001800e0024000800500162b6c001838f043a1c54187400b80060044000c0050002001c00e80030e0209243268f1b17a20fa40b14001801a2d6c0068adb00060f5c007800b000a004c00680010012001c212830f18fe075c04089b915522a3458b85a703221ea405c89570882334418481f3056e) (ReplayFast.packedGroup 0 0xb400087130005000600084130002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h52 h58 h59 h61 h63 h64 h81 h97 h108 h110 h122 h127
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3116 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z3968,Z884,Z884⟩,(R u63 Z1541 63),(R u63 Z2390 63)⟩,⟨⟨(R u71 Z309 71),Z3545,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4037,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1715,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z495,Z3722,Z495,Z495⟩,⟨Z1283,Z4106,Z1283,Z1283⟩,(R u6 Z1920 6),Z2784⟩,⟨⟨(R u6 Z651 6),Z3901,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1406,(R (R Z2142 u41 41) u58 58),Z2908⟩⟩,⟨⟨⟨Z88,Z3375,Z88,Z88⟩,⟨Z913,Z3986,Z913,Z913⟩,(R Z1585 u127 127),(R Z2434 u127 127)⟩,⟨⟨(R u1 Z370 1),Z3579,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,(R Z4054 u45 45),Z1105,Z1105⟩,Z1754,Z2643⟩,⟨⟨Z526,Z3775,Z526,Z526⟩,⟨(R Z1319 u122 122),Z4124,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1976 7),Z2805⟩,⟨⟨(R u7 Z704 7),Z3917,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1422,(R (R Z2196 u41 41) u59 59),(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z189,Z3417,Z189,Z189⟩,⟨Z963,Z4002,Z963,Z963⟩,Z1616,(R (R Z2483 u108 108) u110 110)⟩,⟨⟨Z431,Z3632,Z431,Z431⟩,⟨(R u71 Z1153 71),Z4071,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1799,Z2686⟩,⟨⟨Z555,Z3824,Z555,Z555⟩,⟨Z1365,(R Z4142 u53 53),Z1365,Z1365⟩,Z2019,Z2845⟩,⟨⟨Z749,Z3933,Z749,Z749⟩,(R Z1478 u125 125),Z2228,(R Z3103 u108 108)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3486,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z993,Z4020,Z993,Z993⟩,Z1636,Z2568⟩,⟨⟨Z466,Z3663,Z466,Z466⟩,⟨Z1198,(R (R Z4088 u29 29) u62 62),Z1198,Z1198⟩,(R Z1846 u108 108),Z2742⟩,⟨⟨Z607,Z3864,Z607,Z607⟩,⟨Z1384,Z4162,Z1384,Z1384⟩,Z2060,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z787,(R Z3952 u29 29),Z787,Z787⟩,Z1517,Z2313,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z894 u81 81),Z3972,(R Z894 u81 81),(R Z894 u81 81)⟩,(R u63 Z1553 63),(R Z2404 u45 45)⟩,⟨⟨(R u71 Z313 71),Z3551,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),Z4041,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1731,Z2624⟩,⟨⟨Z504,Z3746,Z504,Z504⟩,⟨(R (R Z1293 u25 25) u58 58),Z4110,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u6 Z1925 6),Z2788⟩,⟨⟨(R u70 Z667 70),Z3905,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1410,(R (R (R Z2166 u108 108) u110 110) u122 122),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3382,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,Z3990,Z924,Z924⟩,Z1590,Z2444⟩,⟨⟨(R u65 Z402 65),Z3603,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1120 7),(R Z4058 u53 53),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1768,Z2674⟩,⟨⟨Z532,Z3782,Z532,Z532⟩,⟨Z1330,Z4128,Z1330,Z1330⟩,(R u71 Z1991 71),Z2813⟩,⟨⟨(R u71 Z720 71),(R Z3921 u45 45),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1427,Z2214,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3427,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z976 u52 52),(R Z4006 u53 53),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1622,(R (R Z2487 u108 108) u110 110)⟩,⟨⟨Z440,Z3641,Z440,Z440⟩,⟨Z1163,(R Z4075 u62 62),Z1163,Z1163⟩,(R Z1822 u52 52),Z2690⟩,⟨⟨Z564,Z3828,Z564,Z564⟩,⟨Z1372,Z4147,Z1372,Z1372⟩,Z2028,(R Z2857 u127 127)⟩,⟨⟨Z758,Z3940,Z758,Z758⟩,Z1492,Z2232,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3496,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z4024,Z999,Z999⟩,(R u1 Z1644 1),Z2580⟩,⟨⟨Z472,Z3692,Z472,Z472⟩,⟨Z1207,(R Z4093 u45 45),Z1207,Z1207⟩,(R Z1850 u108 108),(R Z2750 u125 125)⟩,⟨⟨Z616,Z3880,Z616,Z616⟩,Z1388,(R u121 Z2096 121),Z2891⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3956,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1522,(R (R Z2325 u110 110) u125 125),Z3308⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3339,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z899,(R Z3976 u62 62),Z899,Z899⟩,Z1563,Z2413⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3568,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4045,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1742 u97 97),Z2628⟩,⟨⟨Z512,Z3757,Z512,Z512⟩,⟨Z1297,Z4115,Z1297,Z1297⟩,(R u70 Z1944 70),Z2793⟩,⟨⟨(R Z682 u110 110),Z3909,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1414,Z2170,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3388,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,Z3994,Z942,Z942⟩,Z1608,(R Z2458 u64 64)⟩,⟨⟨(R u65 Z409 65),Z3614,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1130 7),(R Z4063 u29 29),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1778,Z2678⟩,⟨⟨Z540,Z3787,Z540,Z540⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z4133 u45 45),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u71 Z1999 71),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z727 71),Z3925,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1459,(R Z2219 u108 108),Z3083⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3436,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,Z4010,Z981,Z981⟩,Z1627,(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z450,Z3651,Z450,Z450⟩,⟨Z1174,(R Z4080 u29 29),Z1174,Z1174⟩,Z1826,Z2694⟩,⟨⟨Z574,Z3832,Z574,Z574⟩,⟨Z1376,(R Z4151 u62 62),Z1376,Z1376⟩,Z2042,Z2863⟩,⟨⟨Z771,Z3944,Z771,Z771⟩,Z1508,Z2236,(R u63 (R u61 Z3225 61) 63)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3505,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z4028,Z1003,Z1003⟩,Z1696,(R Z2589 u122 122)⟩,⟨⟨Z478,Z3710,Z478,Z478⟩,⟨(R u121 Z1246 121),(R Z4097 u53 53),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1881,Z2765⟩,⟨⟨Z625,Z3885,Z625,Z625⟩,Z1392,(R u121 Z2109 121),Z2897⟩,⟨⟨Z854,Z3960,Z854,Z854⟩,Z1528,Z2340,(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3353,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3982,Z905,Z905⟩,Z1572,(R Z2429 u127 127)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3574,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),Z4050,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1748,Z2636⟩,⟨⟨Z521,Z3761,Z521,Z521⟩,⟨Z1312,Z4119,Z1312,Z1312⟩,Z1958,Z2800⟩,⟨⟨(R u7 Z695 7),Z3913,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1418,(R (R Z2191 u41 41) u59 59),(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z163,Z3410,Z163,Z163⟩,⟨Z951,(R Z3998 u45 45),Z951,Z951⟩,(R Z1612 u64 64),Z2470⟩,⟨⟨Z421,Z3618,Z421,Z421⟩,⟨(R u71 Z1146 71),Z4067,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1795 u97 97),Z2682⟩,⟨⟨Z551,Z3810,Z551,Z551⟩,⟨Z1353,(R Z4137 u45 45),Z1353,Z1353⟩,(R u71 Z2004 71),Z2836⟩,⟨⟨Z735,(R Z3929 u53 53),Z735,Z735⟩,Z1468,Z2224,(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3446,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z987,Z4016,Z987,Z987⟩,Z1631,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z457,Z3656,Z457,Z457⟩,⟨Z1184,(R Z4084 u29 29),Z1184,Z1184⟩,Z1832,Z2698⟩,⟨⟨(R Z578 u108 108),Z3860,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1380,(R Z4156 u62 62),Z1380,Z1380⟩,Z2049,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z778,Z3948,Z778,Z778⟩,Z1512,Z2240,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3510,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,Z4033,Z1045,Z1045⟩,Z1704,Z2594⟩,⟨⟨Z486,Z3716,Z486,Z486⟩,⟨(R u121 Z1258 121),Z4102,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R (R Z1901 u69 69) u97 97),Z2780⟩,⟨⟨(R u6 Z644 6),Z3897,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1402,Z2135,Z2902⟩,⟨⟨Z863,Z3964,Z863,Z863⟩,Z1533,Z2382,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,(R Z3969 u53 53),Z886,Z886⟩,(R u63 Z1543 63),(R u63 Z2392 63)⟩,⟨⟨(R u71 Z310 71),Z3546,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),Z4038,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1716,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z496,Z3724,Z496,Z496⟩,⟨Z1286,Z4107,Z1286,Z1286⟩,(R u6 Z1921 6),Z2785⟩,⟨⟨(R u6 Z653 6),Z3902,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1407,(R Z2143 u58 58),Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3376,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z916,(R Z3987 u29 29),Z916,Z916⟩,(R Z1586 u127 127),Z2435⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3598,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1110,Z4055,Z1110,Z1110⟩,Z1757,Z2644⟩,⟨⟨Z527,Z3776,Z527,Z527⟩,⟨(R Z1320 u122 122),Z4125,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1977 7),Z2806⟩,⟨⟨(R u7 Z706 7),Z3918,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1423,Z2209,(R Z3050 u127 127)⟩⟩,⟨⟨⟨Z190,Z3422,Z190,Z190⟩,⟨(R Z973 u52 52),Z4003,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1617,(R (R Z2484 u108 108) u110 110)⟩,⟨⟨Z433,Z3633,Z433,Z433⟩,⟨(R u71 Z1155 71),(R Z4072 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1803,Z2687⟩,⟨⟨Z556,Z3825,Z556,Z556⟩,⟨Z1369,Z4143,Z1369,Z1369⟩,Z2022,(R Z2853 u127 127)⟩,⟨⟨Z751,Z3934,Z751,Z751⟩,(R Z1479 u125 125),Z2229,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3489,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z994,Z4021,Z994,Z994⟩,Z1637,Z2570⟩,⟨⟨Z468,Z3689,Z468,Z468⟩,⟨Z1200,Z4090,Z1200,Z1200⟩,(R Z1847 u108 108),Z2745⟩,⟨⟨Z610,Z3866,Z610,Z610⟩,⟨Z1385,(R Z4163 u62 62),Z1385,Z1385⟩,Z2061,Z2887⟩,⟨⟨Z789,Z3953,Z789,Z789⟩,Z1518,Z2315,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z895 u81 81),Z3973,(R Z895 u81 81),(R Z895 u81 81)⟩,(R Z1555 u29 29),Z2409⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3563,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),Z4042,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1733,Z2625⟩,⟨⟨Z506,Z3749,Z506,Z506⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4111 u62 62),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u70 Z1935 70),Z2790⟩,⟨⟨(R u70 Z670 70),Z3906,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1411,(R (R Z2167 u108 108) u122 122),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3384,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z929,Z3991,Z929,Z929⟩,Z1592,Z2448⟩,⟨⟨(R u65 Z403 65),Z3608,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1124 7),Z4059,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1769,Z2675⟩,⟨⟨Z534,Z3783,Z534,Z534⟩,⟨Z1339,Z4129,Z1339,Z1339⟩,(R u71 Z1993 71),(R u63 Z2814 63)⟩,⟨⟨(R u71 Z721 71),(R Z3922 u45 45),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1455,Z2215,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3432,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z977 u52 52),Z4007,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1623,(R u121 Z2516 121)⟩,⟨⟨Z442,Z3642,Z442,Z442⟩,⟨Z1168,(R Z4077 u29 29),Z1168,Z1168⟩,(R Z1823 u52 52),Z2691⟩,⟨⟨Z565,Z3829,Z565,Z565⟩,⟨Z1373,(R Z4148 u53 53),Z1373,Z1373⟩,Z2033,(R Z2858 u127 127)⟩,⟨⟨Z760,Z3941,Z760,Z760⟩,Z1493,Z2233,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3498,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z4025,Z1000,Z1000⟩,(R (R Z1661 u41 41) u49 49),Z2583⟩,⟨⟨Z473,Z3696,Z473,Z473⟩,⟨Z1210,Z4094,Z1210,Z1210⟩,(R Z1851 u108 108),(R Z2751 u125 125)⟩,⟨⟨Z618,Z3881,Z618,Z618⟩,Z1389,(R u121 Z2100 121),Z2892⟩,⟨⟨Z845,Z3957,Z845,Z845⟩,Z1523,(R (R Z2326 u110 110) u125 125),Z3309⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3341,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z900,Z3979,Z900,Z900⟩,Z1565,Z2415⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3569,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),(R Z4046 u62 62),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1743 u97 97),Z2629⟩,⟨⟨Z513,Z3758,Z513,Z513⟩,⟨Z1301,Z4116,Z1301,Z1301⟩,(R u70 Z1947 70),Z2794⟩,⟨⟨Z686,Z3910,Z686,Z686⟩,Z1415,Z2175,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z141,Z3390,Z141,Z141⟩,⟨(R Z945 u81 81),Z3995,(R Z945 u81 81),(R Z945 u81 81)⟩,(R Z1609 u64 64),(R Z2460 u64 64)⟩,⟨⟨(R u65 Z411 65),Z3615,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1139 71),Z4064,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1780,Z2679⟩,⟨⟨Z545,Z3789,Z545,Z545⟩,⟨(R Z1347 u59 59),(R Z4134 u45 45),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2000 71),(R Z2829 u53 53)⟩,⟨⟨(R u71 Z729 71),Z3926,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1460,(R Z2220 u108 108),Z3085⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3437,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z984,(R Z4011 u62 62),Z984,Z984⟩,Z1628,Z2541⟩,⟨⟨Z451,Z3652,Z451,Z451⟩,⟨Z1176,(R (R Z4081 u29 29) u45 45),Z1176,Z1176⟩,Z1828,Z2695⟩,⟨⟨(R Z575 u108 108),Z3854,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1377,(R Z4153 u53 53),Z1377,Z1377⟩,Z2043,Z2869⟩,⟨⟨Z772,Z3945,Z772,Z772⟩,Z1509,Z2237,(R u63 (R u61 Z3226 61) 63)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3506,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z4029,Z1032,Z1032⟩,Z1698,(R Z2591 u122 122)⟩,⟨⟨Z480,Z3712,Z480,Z480⟩,⟨(R u121 Z1249 121),Z4098,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1886,Z2766⟩,⟨⟨(R Z627 u69 69),Z3886,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1393,Z2117,Z2898⟩,⟨⟨Z856,(R Z3961 u45 45),Z856,Z856⟩,Z1529,Z2342,(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3359,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z907,Z3983,Z907,Z907⟩,(R Z1582 u127 127),(R Z2431 u127 127)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3575,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),Z4051,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,Z2639⟩,⟨⟨Z522,Z3762,Z522,Z522⟩,⟨Z1316,Z4120,Z1316,Z1316⟩,(R u7 Z1965 7),Z2801⟩,⟨⟨(R u7 Z700 7),Z3914,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1419,(R (R Z2193 u41 41) u59 59),(R u121 Z3029 121)⟩⟩,⟨⟨⟨Z164,Z3412,Z164,Z164⟩,⟨Z952,Z3999,Z952,Z952⟩,(R Z1613 u64 64),Z2471⟩,⟨⟨Z424,Z3619,Z424,Z424⟩,⟨(R u71 Z1148 71),(R Z4068 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1796 u97 97),Z2683⟩,⟨⟨Z552,Z3816,Z552,Z552⟩,⟨Z1354,(R (R Z4138 u45 45) u62 62),Z1354,Z1354⟩,Z2005,Z2838⟩,⟨⟨Z739,(R Z3930 u53 53),Z739,Z739⟩,Z1471,Z2225,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3470,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z988,Z4017,Z988,Z988⟩,Z1632,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z459,Z3658,Z459,Z459⟩,⟨Z1186,(R (R Z4085 u29 29) u53 53),Z1186,Z1186⟩,Z1835,Z2699⟩,⟨⟨(R Z579 u108 108),Z3861,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1381,(R Z4158 u53 53),Z1381,Z1381⟩,Z2051,(R Z2882 u52 52)⟩,⟨⟨Z781,Z3949,Z781,Z781⟩,Z1513,Z2241,Z3301⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3512,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z1051 u69 69) u81 81),(R Z4034 u29 29),(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1705,Z2613⟩,⟨⟨Z487,Z3718,Z487,Z487⟩,⟨(R u121 Z1261 121),Z4103,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1905,Z2781⟩,⟨⟨(R u6 Z647 6),Z3898,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1403,(R (R Z2138 u41 41) u58 58),Z2905⟩,⟨⟨Z866,Z3965,Z866,Z866⟩,Z1534,Z2387,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3327,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,(R Z3970 u53 53),Z889,Z889⟩,(R u63 Z1544 63),(R u63 Z2399 63)⟩,⟨⟨(R u71 Z311 71),Z3547,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),(R Z4039 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1718,Z2621⟩,⟨⟨Z501,Z3742,Z501,Z501⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4108 u53 53),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u6 Z1923 6),Z2786⟩,⟨⟨(R u70 Z661 70),Z3903,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1408,(R (R (R Z2164 u108 108) u110 110) u122 122),Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3378,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z919,(R Z3988 u29 29),Z919,Z919⟩,Z1587,Z2437⟩,⟨⟨(R u65 Z396 65),Z3599,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),Z4056,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,Z2645⟩,⟨⟨Z528,Z3778,Z528,Z528⟩,⟨(R Z1321 u122 122),Z4126,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1978 7),(R u63 Z2811 63)⟩,⟨⟨(R u71 Z714 71),Z3919,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1424,Z2211,Z3052⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3424,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z974 u52 52),Z4004,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1620,(R Z2485 u110 110)⟩,⟨⟨Z434,Z3635,Z434,Z434⟩,⟨(R u71 Z1156 71),Z4073,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1820 u52 52),Z2688⟩,⟨⟨Z558,Z3826,Z558,Z558⟩,⟨Z1370,Z4144,Z1370,Z1370⟩,Z2023,(R Z2854 u127 127)⟩,⟨⟨Z752,(R Z3935 u62 62),Z752,Z752⟩,(R Z1480 u125 125),Z2230,Z3199⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3491,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4022,Z995,Z995⟩,Z1638,Z2573⟩,⟨⟨Z469,Z3690,Z469,Z469⟩,⟨Z1202,Z4091,Z1202,Z1202⟩,Z1848,(R Z2747 u125 125)⟩,⟨⟨Z612,Z3868,Z612,Z612⟩,⟨Z1386,(R Z4165 u62 62),Z1386,Z1386⟩,Z2062,Z2888⟩,⟨⟨Z790,Z3954,Z790,Z790⟩,Z1519,Z2317,Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3335,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z896 u81 81),Z3974,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1561,Z2410⟩,⟨⟨Z315,Z3564,Z315,Z315⟩,⟨(R u70 Z1086 70),(R Z4043 u53 53),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1736,Z2626⟩,⟨⟨Z507,Z3750,Z507,Z507⟩,⟨(R Z1295 u58 58),Z4113,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1938 70),Z2791⟩,⟨⟨(R u70 Z673 70),Z3907,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1412,(R (R Z2168 u110 110) u122 122),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3385,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z3992,Z931,Z931⟩,Z1595,Z2450⟩,⟨⟨(R u65 Z405 65),Z3610,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),Z4060,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1772,Z2676⟩,⟨⟨Z537,Z3784,Z537,Z537⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z4130 u62 62),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u71 Z1994 71),(R u63 Z2815 63)⟩,⟨⟨(R u71 Z723 71),Z3923,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,(R Z2217 u108 108),(R (R (R Z3076 u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3433,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z979,Z4008,Z979,Z979⟩,Z1625,(R u121 Z2519 121)⟩,⟨⟨Z443,Z3644,Z443,Z443⟩,⟨Z1170,(R Z4078 u29 29),Z1170,Z1170⟩,(R Z1824 u52 52),Z2692⟩,⟨⟨Z567,Z3830,Z567,Z567⟩,⟨Z1374,Z4149,Z1374,Z1374⟩,Z2034,Z2859⟩,⟨⟨Z761,Z3942,Z761,Z761⟩,(R (R Z1505 u29 29) u62 62),Z2234,(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3500,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z4026,Z1001,Z1001⟩,Z1693,Z2586⟩,⟨⟨Z474,Z3707,Z474,Z474⟩,⟨Z1212,Z4095,Z1212,Z1212⟩,(R (R (R Z1876 u5 5) u45 45) u53 53),(R Z2752 u125 125)⟩,⟨⟨Z619,Z3883,Z619,Z619⟩,Z1390,(R u121 Z2102 121),Z2894⟩,⟨⟨Z847,Z3958,Z847,Z847⟩,Z1525,(R (R Z2327 u110 110) u125 125),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3351,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3980,Z902,Z902⟩,Z1566,Z2419⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3570,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z4048,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1744 u97 97),Z2630⟩,⟨⟨Z516,Z3759,Z516,Z516⟩,⟨Z1306,Z4117,Z1306,Z1306⟩,(R u70 Z1950 70),Z2796⟩,⟨⟨(R u7 Z691 7),(R Z3911 u29 29),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1416,Z2179,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z161,Z3403,Z161,Z161⟩,⟨(R Z947 u81 81),Z3996,(R Z947 u81 81),(R Z947 u81 81)⟩,(R Z1610 u64 64),(R Z2461 u64 64)⟩,⟨⟨(R u65 Z412 65),Z3616,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1142 71),Z4065,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1789,Z2680⟩,⟨⟨Z548,Z3791,Z548,Z548⟩,⟨Z1350,(R (R Z4135 u45 45) u53 53),Z1350,Z1350⟩,(R u71 Z2002 71),Z2833⟩,⟨⟨(R u71 Z730 71),Z3927,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,(R Z2221 u108 108),Z3087⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3439,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z985,(R Z4012 u62 62),Z985,Z985⟩,Z1629,Z2560⟩,⟨⟨Z453,Z3653,Z453,Z453⟩,⟨Z1178,(R Z4082 u29 29),Z1178,Z1178⟩,Z1829,Z2696⟩,⟨⟨(R Z576 u108 108),Z3858,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1378,Z4154,Z1378,Z1378⟩,Z2045,Z2875⟩,⟨⟨Z775,Z3946,Z775,Z775⟩,Z1510,Z2238,(R u63 (R u61 Z3227 61) 63)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3508,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,(R Z4030 u62 62),Z1034,Z1034⟩,Z1699,(R Z2592 u122 122)⟩,⟨⟨Z481,Z3713,Z481,Z481⟩,⟨(R u121 Z1252 121),Z4099,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1892,(R (R Z2777 u53 53) u62 62)⟩,⟨⟨(R Z628 u69 69),Z3895,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1394,Z2128,Z2899⟩,⟨⟨Z858,(R Z3962 u45 45),Z858,Z858⟩,Z1530,(R (R Z2353 u45 45) u62 62),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3372,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z909,Z3984,Z909,Z909⟩,(R Z1583 u127 127),(R Z2432 u127 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3577,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z4052,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1751,Z2641⟩,⟨⟨Z524,Z3763,Z524,Z524⟩,⟨(R Z1317 u122 122),(R Z4121 u62 62),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1967 7),Z2802⟩,⟨⟨(R u7 Z701 7),Z3915,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1420,(R (R Z2194 u41 41) u59 59),(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z187,Z3413,Z187,Z187⟩,⟨Z954,Z4000,Z954,Z954⟩,Z1614,Z2481⟩,⟨⟨Z425,Z3620,Z425,Z425⟩,⟨(R u71 Z1150 71),Z4069,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1797,Z2684⟩,⟨⟨Z553,Z3817,Z553,Z553⟩,⟨Z1360,Z4140,Z1360,Z1360⟩,Z2011,Z2839⟩,⟨⟨Z745,Z3931,Z745,Z745⟩,(R Z1476 u125 125),Z2226,(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3471,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z990,(R Z4018 u29 29),Z990,Z990⟩,Z1634,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z460,Z3660,Z460,Z460⟩,⟨Z1194,(R Z4086 u29 29),Z1194,Z1194⟩,Z1837,Z2729⟩,⟨⟨Z580,Z3862,Z580,Z580⟩,⟨Z1382,(R Z4159 u53 53),Z1382,Z1382⟩,Z2054,(R Z2883 u64 64)⟩,⟨⟨Z784,Z3950,Z784,Z784⟩,Z1514,Z2242,Z3302⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3514,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4035,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1707,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z490,Z3719,Z490,Z490⟩,⟨(R Z1263 u81 81),(R Z4104 u45 45),(R Z1263 u81 81),(R Z1263 u81 81)⟩,(R u6 Z1915 6),Z2782⟩,⟨⟨(R u6 Z648 6),Z3899,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1404,(R (R Z2140 u41 41) u58 58),Z2906⟩,⟨⟨Z868,Z3966,Z868,Z868⟩,Z1539,(R u63 Z2388 63),Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3328,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z892 u81 81),Z3971,(R Z892 u81 81),(R Z892 u81 81)⟩,(R u63 Z1552 63),(R u63 Z2401 63)⟩,⟨⟨(R u71 Z312 71),Z3550,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z4040,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1730,Z2623⟩,⟨⟨Z503,Z3743,Z503,Z503⟩,⟨(R (R Z1292 u25 25) u58 58),Z4109,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u6 Z1924 6),Z2787⟩,⟨⟨(R u70 Z664 70),Z3904,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1409,(R (R Z2165 u108 108) u110 110),Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3380,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z3989,Z921,Z921⟩,Z1589,Z2439⟩,⟨⟨(R u65 Z399 65),Z3602,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1118 7),Z4057,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1763,Z2646⟩,⟨⟨Z529,Z3780,Z529,Z529⟩,⟨Z1322,(R Z4127 u53 53),Z1322,Z1322⟩,(R u71 Z1988 71),Z2812⟩,⟨⟨(R u71 Z717 71),Z3920,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1426,Z2213,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3425,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z975 u52 52),(R Z4005 u53 53),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1621,(R Z2486 u108 108)⟩,⟨⟨Z437,Z3639,Z437,Z437⟩,⟨Z1158,Z4074,Z1158,Z1158⟩,Z1821,Z2689⟩,⟨⟨Z561,Z3827,Z561,Z561⟩,⟨Z1371,(R Z4145 u62 62),Z1371,Z1371⟩,Z2025,(R Z2856 u127 127)⟩,⟨⟨Z755,(R Z3936 u62 62),Z755,Z755⟩,Z1481,Z2231,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3495,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,(R Z4023 u45 45),Z998,Z998⟩,Z1639,Z2579⟩,⟨⟨Z471,Z3691,Z471,Z471⟩,⟨Z1204,Z4092,Z1204,Z1204⟩,(R Z1849 u108 108),(R Z2748 u125 125)⟩,⟨⟨Z613,Z3875,Z613,Z613⟩,Z1387,(R u121 Z2093 121),Z2890⟩,⟨⟨(R u1 Z795 1),Z3955,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1520,(R (R Z2323 u110 110) u125 125),Z3307⟩⟩⟩,⟨⟨⟨⟨Z35,Z3337,Z35,Z35⟩,⟨Z898,(R Z3975 u62 62),Z898,Z898⟩,Z1562,Z2412⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3566,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4044,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1741 u97 97),Z2627⟩,⟨⟨Z510,Z3756,Z510,Z510⟩,⟨Z1296,(R Z4114 u45 45),Z1296,Z1296⟩,(R u70 Z1941 70),Z2792⟩,⟨⟨(R u70 Z676 70),Z3908,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1413,(R (R (R Z2169 u108 108) u110 110) u122 122),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3386,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z933,Z3993,Z933,Z933⟩,Z1601,(R Z2456 u64 64)⟩,⟨⟨(R u65 Z408 65),Z3613,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1129 7),(R Z4061 u62 62),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1777,Z2677⟩,⟨⟨Z538,Z3786,Z538,Z538⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4132 u45 45),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u71 Z1997 71),(R u63 Z2823 63)⟩,⟨⟨(R u71 Z726 71),Z3924,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,(R Z2218 u108 108),(R (R (R Z3078 u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3434,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z4009,Z980,Z980⟩,Z1626,(R u121 Z2525 121)⟩,⟨⟨Z448,Z3645,Z448,Z448⟩,⟨Z1172,(R Z4079 u29 29),Z1172,Z1172⟩,(R Z1825 u52 52),Z2693⟩,⟨⟨Z570,Z3831,Z570,Z570⟩,⟨Z1375,Z4150,Z1375,Z1375⟩,Z2038,Z2862⟩,⟨⟨Z768,Z3943,Z768,Z768⟩,(R (R Z1506 u29 29) u62 62),Z2235,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3501,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,(R Z4027 u53 53),Z1002,Z1002⟩,Z1695,(R Z2588 u122 122)⟩,⟨⟨Z477,Z3708,Z477,Z477⟩,⟨Z1213,Z4096,Z1213,Z1213⟩,Z1880,Z2753⟩,⟨⟨Z622,Z3884,Z622,Z622⟩,Z1391,(R u121 Z2106 121),Z2896⟩,⟨⟨Z849,Z3959,Z849,Z849⟩,Z1526,(R Z2328 u125 125),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3352,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z903,Z3981,Z903,Z903⟩,Z1571,Z2421⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3572,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),(R Z4049 u29 29),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1746,Z2632⟩,⟨⟨Z519,Z3760,Z519,Z519⟩,⟨Z1307,(R Z4118 u53 53),Z1307,Z1307⟩,(R Z1952 u110 110),Z2797⟩,⟨⟨(R u7 Z694 7),(R Z3912 u29 29),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,Z2188,(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z162,Z3405,Z162,Z162⟩,⟨(R Z950 u81 81),(R Z3997 u45 45),(R Z950 u81 81),(R Z950 u81 81)⟩,(R Z1611 u64 64),Z2469⟩,⟨⟨Z417,Z3617,Z417,Z417⟩,⟨(R u71 Z1144 71),Z4066,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1794 u97 97),Z2681⟩,⟨⟨Z550,Z3792,Z550,Z550⟩,⟨Z1351,(R Z4136 u45 45),Z1351,Z1351⟩,(R u71 Z2003 71),Z2835⟩,⟨⟨(R u71 Z732 71),Z3928,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1466,Z2222,Z3096⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3441,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z4015,Z986,Z986⟩,Z1630,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z454,Z3654,Z454,Z454⟩,⟨Z1181,(R Z4083 u29 29),Z1181,Z1181⟩,Z1831,Z2697⟩,⟨⟨(R Z577 u108 108),Z3859,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1379,Z4155,Z1379,Z1379⟩,Z2048,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z777,Z3947,Z777,Z777⟩,Z1511,Z2239,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3509,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z4032,Z1039,Z1039⟩,Z1701,(R Z2593 u122 122)⟩,⟨⟨Z484,Z3715,Z484,Z484⟩,⟨(R u121 Z1255 121),(R Z4100 u62 62),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R (R Z1900 u69 69) u97 97),(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z633,Z3896,Z633,Z633⟩,Z1395,Z2132,Z2901⟩,⟨⟨Z860,Z3963,Z860,Z860⟩,Z1531,(R (R Z2354 u45 45) u62 62),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3373,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z3985,Z911,Z911⟩,(R Z1584 u127 127),(R Z2433 u127 127)⟩,⟨⟨Z368,Z3578,Z368,Z368⟩,⟨(R u70 Z1103 70),Z4053,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,Z2642⟩,⟨⟨Z525,Z3764,Z525,Z525⟩,⟨(R Z1318 u122 122),(R Z4123 u45 45),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1968 7),Z2804⟩,⟨⟨(R u7 Z703 7),Z3916,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1421,(R Z2195 u59 59),(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z188,Z3415,Z188,Z188⟩,⟨Z957,Z4001,Z957,Z957⟩,Z1615,(R (R Z2482 u108 108) u110 110)⟩,⟨⟨Z428,Z3629,Z428,Z428⟩,⟨(R u71 Z1152 71),Z4070,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1798 u97 97),Z2685⟩,⟨⟨Z554,Z3823,Z554,Z554⟩,⟨Z1362,Z4141,Z1362,Z1362⟩,Z2016,Z2844⟩,⟨⟨Z746,Z3932,Z746,Z746⟩,(R Z1477 u125 125),Z2227,(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3472,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z992,Z4019,Z992,Z992⟩,Z1635,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z463,Z3661,Z463,Z463⟩,⟨Z1196,(R Z4087 u29 29),Z1196,Z1196⟩,Z1841,Z2736⟩,⟨⟨(R (R (R Z604 u5 5) u29 29) u45 45),Z3863,(R (R (R Z604 u5 5) u29 29) u45 45),(R (R (R Z604 u5 5) u29 29) u45 45)⟩,⟨Z1383,(R (R Z4160 u53 53) u62 62),Z1383,Z1383⟩,Z2059,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z786,(R Z3951 u29 29),Z786,Z786⟩,Z1516,Z2243,Z3303⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3515,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4036,Z1057,Z1057⟩,Z1710,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z493,Z3721,Z493,Z493⟩,⟨Z1269,Z4105,Z1269,Z1269⟩,(R u6 Z1918 6),Z2783⟩,⟨⟨(R u6 Z650 6),Z3900,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1405,(R (R Z2141 u41 41) u58 58),Z2907⟩,⟨⟨Z882,Z3967,Z882,Z882⟩,Z1540,Z2389,Z3320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
