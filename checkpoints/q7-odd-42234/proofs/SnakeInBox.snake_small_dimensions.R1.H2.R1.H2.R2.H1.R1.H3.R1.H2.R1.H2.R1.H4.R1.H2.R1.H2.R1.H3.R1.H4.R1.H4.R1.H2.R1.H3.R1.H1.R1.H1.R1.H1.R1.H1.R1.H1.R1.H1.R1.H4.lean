import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1153058409375531192) (lf 286739) (lf 286739)) (node (lf 92919941079177) (lf 3162491) (lf 92919941079177) (lf 92919941079177)) (lf 11806208975238511067168) (lf 53332690001999)) (node (node (lf 117110136316053) (lf 9482761497348356702400) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 1523770) (lf 4228259887) (lf 4228259887)) (lf 47833655337027) (lf 130307497435301)) (node (node (lf 2214830107) (lf 3522857) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608667668) (lf 126458870415456) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448837) (lf 62129722712109)) (node (node (lf 3422855203) (lf 3391829) (lf 3422855203) (lf 3422855203)) (lf 68723839311925) (lf 1744981) (lf 140203773485287))) (node (node (node (lf 13423149193) (lf 17249050861) (lf 13423149193) (lf 13423149193)) (node (lf 8560118009301034123400) (lf 3473791) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197695665) (lf 140202833862863)) (node (node (lf 86871620378770) (lf 3178761) (lf 86871620378770) (lf 86871620378770)) (node (lf 16040452263) (lf 117660227125306) (lf 16040452263) (lf 16040452263)) (lf 118211393151171) (lf 131407143297191)) (node (node (lf 1302559) (lf 3424565) (lf 1302559) (lf 1302559)) (node (lf 35737953443865) (lf 139653412798566) (lf 35737953443865) (lf 35737953443865)) (lf 5436465223) (lf 110016824881924623227781164)) (node (node (lf 55528894308389) (lf 3408225) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 1540278906820018198) (lf 1657386792662171696))) (node (node (node (lf 1204243) (lf 17249067247) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 136349643374616) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 17248821471)) (node (node (lf 88520954929289) (lf 3178773) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783085) (lf 131954281152576) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035271) (lf 136904835899561)) (node (node (lf 12819095707) (lf 3408193) (lf 12819095707) (lf 12819095707)) (lf 1116998273120764056) (lf 16040714439) (lf 139104127590573)) (node (node (lf 1026915284316102818) (lf 3359083) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738356244511) (lf 119311307448473) (lf 9445818464107210014928))) (node (node (node (lf 46731190509587) (lf 141304358772929) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315234853) (lf 138549740404776) (lf 7315234853) (lf 7315234853)) (lf 11953940565911115702338) (lf 7181492323)) (node (node (lf 7969822186296669536392) (lf 3277089) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840803) (lf 125358553464916) (lf 3959840803) (lf 3959840803)) (lf 1663051) (lf 109411845445267746617638954)) (node (node (lf 123705863954589) (lf 3408201) (lf 123705863954589) (lf 123705863954589)) (lf 104466222637226) (lf 132505178595529) (lf 61030076833871)) (node (node (lf 126455515512999) (lf 3482023) (lf 126455515512999) (lf 126455515512999)) (lf 1144019871287689390) (lf 1843405) (lf 2089191)))) (node (node (node (node (lf 1335443) (lf 8523833451) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 3277179) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744829) (lf 69825498701855)) (node (node (lf 954862087519248530) (lf 3219847) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449468971) (lf 1753174) (lf 7449468971) (lf 7449468971)) (lf 56630687899719) (lf 129757741613220)) (node (node (lf 4093911069) (lf 3260715) (lf 4093911069) (lf 4093911069)) (node (lf 103366442524836) (lf 138553498501216) (lf 103366442524836) (lf 103366442524836)) (lf 14027432139) (lf 68726792478797)) (node (node (lf 6644129827) (lf 3539285) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 1531270608053633044) (lf 140203773485231))) (node (node (node (lf 147339658756124) (lf 140754468831420) (lf 147339658756124) (lf 147339658756124)) (node (lf 58827831877675) (lf 98966247473176) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595480224) (lf 14967038111)) (node (node (lf 1253401) (lf 3195149) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 128655343566906) (lf 35737416622121) (lf 35737416622121)) (lf 1035945575462789314) (lf 136904835916005)) (node (node (lf 6375612447) (lf 3359035) (lf 6375612447) (lf 6375612447)) (node (lf 106115288703145) (lf 139653681234026) (lf 106115288703145) (lf 106115288703145)) (lf 6375989323) (lf 132507057873069)) (node (node (lf 10773348927599370608674) (lf 3375461) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 139101174472877) (lf 14564384919) (lf 132507192107241))) (node (node (node (lf 5570207763) (lf 141304358756543) (lf 5570207763) (lf 5570207763)) (node (lf 837765199746654370) (lf 1376296) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 123710025113761)) (node (node (lf 88520954912905) (lf 3211543) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607919) (lf 116561655005256) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035269) (lf 132506789159081)) (node (node (lf 14966841503) (lf 3391811) (lf 14966841503) (lf 14966841503)) (lf 34638710399019) (lf 53331750412361) (lf 9298240007367613317292)) (node (node (lf 1368103) (lf 3178861) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 136904298930329) (lf 9445818464106941382832))) (node (node (node (lf 46732801155093) (lf 141304224686305) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 105565196386356) (lf 12684992683) (lf 12684992683)) (lf 117111747289283) (lf 7181459491)) (node (node (lf 32437673615379) (lf 3178789) (lf 32437673615379) (lf 32437673615379)) (node (lf 33538930286643) (lf 136353669906516) (lf 33538930286643) (lf 33538930286643)) (lf 1486246156383649867) (lf 131407546245291)) (node (node (lf 106113677893785) (lf 3539273) (lf 106113677893785) (lf 106113677893785)) (lf 104466155389082) (lf 132506252353741) (lf 69826438291535)) (node (node (lf 31338833174565) (lf 3424627) (lf 31338833174565) (lf 31338833174565)) (lf 1144019321196232862) (lf 2072789) (lf 2039929)))) (node (node (node (node (lf 1122313) (lf 2072701) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 3441021) (lf 101716705222793) (lf 101716705222793)) (lf 106115691323553) (lf 12913288357932668928030)) (node (node (lf 47830836387863) (lf 3326211) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702699) (lf 1917034) (lf 11879702699) (lf 11879702699)) (lf 12027664488512367419458) (lf 61029808136231)) (node (node (lf 12684861595) (lf 3211569) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163456660) (lf 131956697071716) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432133) (lf 62129722662957)) (node (node (lf 11476983971) (lf 3473751) (lf 11476983971) (lf 11476983971)) (lf 106115557187765) (lf 14564368533) (lf 8855513644349823500462))) (node (node (node (lf 13691617436) (lf 69827243532351) (lf 13691617436) (lf 13691617436)) (node (lf 10994736874783114616866) (lf 109961363914776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4765294659) (lf 1843297)) (node (node (lf 31338296188949) (lf 3326221) (lf 31338296188949) (lf 31338296188949)) (node (lf 62125695672361) (lf 139650460008506) (lf 62125695672361) (lf 62125695672361)) (lf 44535120453701) (lf 132506789404873)) (node (node (lf 4228112407) (lf 3522875) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280873) (lf 138555109113976) (lf 136901614280873) (lf 136901614280873)) (lf 14027448523) (lf 139104127639757)) (node (node (lf 99517413499043) (lf 3506533) (lf 99517413499043) (lf 99517413499043)) (lf 7084401006900703232156) (lf 999917878962077846) (lf 141303419347177))) (node (node (node (lf 82814444134824463330082835) (lf 140203773386943) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944579064422562) (lf 116559507521576) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530505150531) (lf 17248821457)) (node (node (lf 119307280490633) (lf 3490073) (lf 119307280490633) (lf 119307280490633)) (node (lf 132504104607913) (lf 126457259802696) (lf 132504104607913) (lf 132504104607913)) (lf 119311039013001) (lf 8855486620552901755048)) (node (node (lf 53330676293663) (lf 3227973) (lf 53330676293663) (lf 53330676293663)) (lf 94905178124558541550665754) (lf 62128917192781) (lf 62129856929871)) (node (node (lf 1324083581899038754) (lf 3342701) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 106115691405487) (lf 9150593986187843240088) (lf 1007667))) (node (node (node (lf 10182981059645553156114) (lf 141303956250817) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 15906250925) (lf 123157382692916) (lf 15906250925) (lf 15906250925)) (lf 125907840344261) (lf 1603340847750594628)) (node (node (lf 10537361555) (lf 3162407) (lf 10537361555) (lf 10537361555)) (node (lf 33538930286629) (lf 125358687682646) (lf 33538930286629) (lf 33538930286629)) (lf 13893198019) (lf 130857723322538)) (node (node (lf 864779649745649816) (lf 3293515) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723839311931) (lf 1080987069898670284) (lf 140203907735787)) (node (node (lf 31338833158153) (lf 3252619) (lf 31338833158153) (lf 31338833158153)) (lf 35738356228145) (lf 15101239501) (lf 25233924152)))) (node (node (node (node (lf 145140367032329) (lf 208915598884924) (lf 145140367032329) (lf 145140367032329)) (node (lf 6789194545579406164104) (lf 3359103) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557105825) (lf 17114603743)) (node (node (lf 87421443301523) (lf 3482023) (lf 87421443301523) (lf 87421443301523)) (node (lf 11745452199) (lf 2080894) (lf 11745452199) (lf 11745452199)) (lf 118210990497987) (lf 1612349146650951718)) (node (node (lf 1319069) (lf 3195187) (lf 1319069) (lf 1319069)) (node (lf 66524816023605) (lf 128658296356966) (lf 66524816023605) (lf 66524816023605)) (lf 15906480325) (lf 68726792429613)) (node (node (lf 55528088969251) (lf 3277151) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665325) (lf 1761367) (lf 62129856946257))) (node (node (node (lf 1433759) (lf 1720444884831944766) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 125354526933016) (lf 129204361732267) (lf 129204361732267)) (lf 5033746499) (lf 1585320401457250336)) (node (node (lf 10330428900450345582600) (lf 3260687) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11216124826914795126824) (lf 123158187999296) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1477224663142137864) (lf 136905372803301)) (node (node (lf 10805829783) (lf 3211583) (lf 10805829783) (lf 10805829783)) (lf 136902151184537) (lf 13893198023) (lf 132507057823917)) (node (node (lf 125905692598437) (lf 3424615) (lf 125905692598437) (lf 125905692598437)) (lf 9298010295745849426076) (lf 136904298930391) (lf 141303419347121))) (node (node (node (lf 84672462880915) (lf 141304359002337) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703013) (lf 126455112319016) (lf 3288703013) (lf 3288703013)) (lf 55531042054213) (lf 6913040483)) (node (node (lf 119309428007049) (lf 3244315) (lf 119309428007049) (lf 119309428007049)) (node (lf 1080969475564880040) (lf 138551887888456) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 8560226109437932765320) (lf 61030211084331)) (node (node (lf 53330676293657) (lf 3211591) (lf 53330676293657) (lf 53330676293657)) (lf 105016045559979) (lf 12396716473473078771788) (lf 62129856897071)) (node (node (lf 127005338443943) (lf 3375473) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117023) (lf 1826971) (lf 1666398938913718322))) (node (node (node (lf 99516339626131) (lf 9482770506747171700928) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 131953475846196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026932878649893058) (lf 1603340847750348836)) (node (node (lf 12550660251) (lf 3375401) (lf 12550660251) (lf 12550660251)) (node (lf 11363464596172608782372) (lf 136353804124246) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 1941613)) (node (node (lf 1008911880453062808) (lf 3211601) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 68723570860077) (lf 5704933395) (lf 132507192058063)) (node (node (lf 10920724719606218145800) (lf 3449251) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 35738221944865) (lf 16980287693) (lf 16712016089))))) (node (node (node (node (node (lf 548883) (lf 8523849851) (lf 548883) (lf 548883)) (node (lf 128104447402149) (lf 3187075) (lf 128104447402149) (lf 128104447402149)) (lf 11806208974138999439392) (lf 69825498701911)) (node (node (lf 117110136348821) (lf 3162371) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 1572928) (lf 7449485359) (lf 7449485359)) (lf 56629748359235) (lf 129757943210180)) (node (node (lf 1946378261) (lf 3162411) (lf 1946378261) (lf 1946378261)) (node (lf 103916265447573) (lf 128657893703776) (lf 103916265447573) (lf 103916265447573)) (lf 7315529805) (lf 68726792478821)) (node (node (lf 2886000675) (lf 3424597) (lf 2886000675) (lf 2886000675)) (lf 68723839311917) (lf 46734814781461) (lf 131407411994831))) (node (node (node (lf 368669) (lf 141304224653501) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 3506559) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7121298999747529801888) (lf 140202833862815)) (node (node (lf 117657945956498) (lf 3211529) (lf 117657945956498) (lf 117657945956498)) (node (lf 16040583343) (lf 123157785346106) (lf 16040583343) (lf 16040583343)) (lf 127007486173379) (lf 15503777959)) (node (node (lf 2214846491) (lf 3473717) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023593) (lf 131957099724906) (lf 66524816023593) (lf 66524816023593)) (lf 6376005711) (lf 132507057873125)) (node (node (lf 55528894341157) (lf 3440993) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138605) (lf 1540282755446259734) (lf 13577312605488510795824))) (node (node (node (lf 1543675923) (lf 17249067231) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 138548666662936) (lf 129204361715875) (lf 129204361715875)) (lf 13624713411) (lf 15101321377)) (node (node (lf 101715631349911) (lf 3195157) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849709) (lf 136352327729216) (lf 132503030849709) (lf 132503030849709)) (lf 128107668906183) (lf 128108474212521)) (node (node (lf 14966579355) (lf 3440961) (lf 14966579355) (lf 14966579355)) (lf 1116994424494424216) (lf 16040845519) (lf 8855504637150434525356)) (node (node (lf 1026919682362613922) (lf 3391851) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 69823350956091) (lf 136903762026649) (lf 9445818464107210014896))) (node (node (node (lf 46732801122323) (lf 141304224751857) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315365933) (lf 139649252048936) (lf 7315365933) (lf 7315365933)) (lf 112713432342723) (lf 6913024067)) (node (node (lf 7969822190145161576584) (lf 3293473) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840787) (lf 126458065109076) (lf 3959840787) (lf 3959840787)) (lf 43435877294147) (lf 109412288176133265261412394)) (node (node (lf 106113677910169) (lf 3424585) (lf 106113677910169) (lf 106113677910169)) (lf 104466222637210) (lf 132506252353743) (lf 61030076833839)) (node (node (lf 126455515504802) (lf 3506545) (lf 126455515504802) (lf 126455515504802)) (lf 1144019871287689374) (lf 2072801) (lf 2089175)))) (node (node (node (node (lf 1597587) (lf 8523833403) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 3375485) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389105) (lf 69825364418639)) (node (node (lf 954862087519273109) (lf 3227907) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228243495) (lf 1835104) (lf 4228243495) (lf 4228243495)) (lf 56630151012419) (lf 1062977070777794724)) (node (node (lf 4093878293) (lf 3309867) (lf 4093878293) (lf 4093878293)) (node (lf 103366442524820) (lf 139653010145376) (lf 103366442524820) (lf 103366442524820)) (lf 13758980293) (lf 68726792478765)) (node (node (lf 87650737709102135901454371) (lf 3359063) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95507501207548606221221916) (lf 1531270608053633044) (lf 140203773452495))) (node (node (node (lf 1417373) (lf 2089087) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 1245208) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933327044768) (lf 17114587343)) (node (node (lf 18143619768341) (lf 3244301) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695688745) (lf 131953878499386) (lf 62125695688745) (lf 62125695688745)) (lf 1035945575865450695) (lf 128108608659657)) (node (node (lf 2080595991) (lf 3391803) (lf 2080595991) (lf 2080595991)) (node (lf 106115288703129) (lf 136355548954736) (lf 106115288703129) (lf 106115288703129)) (lf 6375989319) (lf 139104127639781)) (node (node (lf 95119098552483) (lf 3391845) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472861) (lf 122609976533143) (lf 141303419363561))) (node (node (node (lf 1812127763) (lf 17114718431) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 102265856147496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734143692867) (lf 141302345490593)) (node (node (lf 101715631349909) (lf 3227927) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751766697) (lf 117661166649416) (lf 106114751766697) (lf 106114751766697)) (lf 114912455598217) (lf 136904835670185)) (node (node (lf 8191210140627843104918) (lf 3490115) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064487979) (lf 62128917192783) (lf 1957999)) (node (node (lf 56627600613411) (lf 3195245) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 136903761928345) (lf 9445818463007429755056))) (node (node (node (lf 46732801187861) (lf 141304224686273) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218155) (lf 109963242962996) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 1876069)) (node (node (lf 1270031589472165906) (lf 3195173) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 31339638579237) (lf 138552693194836) (lf 31339638579237) (lf 31339638579237)) (lf 113813212455107) (lf 130307900137643)) (node (node (lf 123705863938201) (lf 3162443) (lf 123705863938201) (lf 123705863938201)) (lf 1548349) (lf 132506252353737) (lf 69826438291503)) (node (node (lf 22542605918217) (lf 3473779) (lf 22542605918217) (lf 22542605918217)) (lf 1581121) (lf 1745053) (lf 3080313)))) (node (node (node (node (lf 40134926082057) (lf 68727732019261) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521225897) (lf 3473789) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744817) (lf 12913288357382309134366)) (node (node (lf 47830836371475) (lf 3350935) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702695) (lf 1966192) (lf 11879702695) (lf 11879702695)) (lf 12027736546106405347394) (lf 1612349146651181126)) (node (node (lf 1286299) (lf 3260721) (lf 1286299) (lf 1286299)) (node (lf 1515577) (lf 136354743648356) (lf 1515577) (lf 1515577)) (lf 1712333) (lf 68727060930637)) (node (node (lf 93469629776035) (lf 3490135) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187757) (lf 119311307415701) (lf 9372026984762097385646))) (node (node (node (lf 385055) (lf 69826438225983) (lf 385055) (lf 385055)) (node (lf 10994736881380318609451) (lf 116558433779736) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5033730115) (lf 53332689952801)) (node (node (lf 10330428900450345598996) (lf 3162383) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62126769446957) (lf 109964048269376) (lf 62126769446957) (lf 62126769446957)) (lf 1477224663142154308) (lf 132506789404841)) (node (node (lf 6375596055) (lf 3178813) (lf 6375596055) (lf 6375596055)) (node (lf 136901614280857) (lf 139654620758136) (lf 136901614280857) (lf 136901614280857)) (lf 14027448519) (lf 139104127639725)) (node (node (lf 125905692565667) (lf 3539301) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697964) (lf 119311441764553) (lf 132507057856721))) (node (node (node (lf 10134659219) (lf 1153061708313116862) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 117659019165736) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 15101206689)) (node (node (lf 119309428007061) (lf 3522841) (lf 119309428007061) (lf 119309428007061)) (node (lf 864788446912544936) (lf 128656283091016) (lf 864788446912544936) (lf 864788446912544936)) (lf 128107668906121) (lf 9150634525732254580904)) (node (node (lf 35736342732825) (lf 3293509) (lf 35736342732825) (lf 35736342732825)) (lf 94905178124558541550600218) (lf 62128917192777) (lf 62129856929839)) (node (node (lf 1324114368627269666) (lf 3162479) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115691405471) (lf 9150562459341049888920) (lf 811091))) (node (node (node (lf 86321931657363) (lf 141303956119745) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 125356405981236) (lf 12684992677) (lf 12684992677)) (lf 125908377215173) (lf 1603340847750594596)) (node (node (lf 12550643867) (lf 3211559) (lf 12550643867) (lf 12550643867)) (node (lf 33538930286613) (lf 126458199326806) (lf 33538930286613) (lf 33538930286613)) (lf 15772278987) (lf 1071986469458493610)) (node (node (lf 1008894837821505688) (lf 3342667) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 33539064504365) (lf 1080987069898653896) (lf 132507192090831)) (node (node (lf 89462576903014139050622984) (lf 3375481) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356228129) (lf 15101239453) (lf 25233924152)))) (node (node (node (node (lf 110512261243017) (lf 1711436586065690684) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 3383707) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728433) (lf 15101321375)) (node (node (lf 118207768879251) (lf 3514795) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 105565599039546) (lf 12819226795) (lf 12819226795)) (lf 127007083520195) (lf 16040927463)) (node (node (lf 12684861589) (lf 3227955) (lf 12684861589) (lf 12684861589)) (node (lf 31339638497305) (lf 131956831289446) (lf 31339638497305) (lf 31339638497305)) (lf 1941709) (lf 110016382146554406048989228)) (node (node (lf 55528894275619) (lf 3318163) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 52232641470535) (lf 62129856946225))) (node (node (node (lf 1695903) (lf 14093884496544365527102) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 126454038577176) (lf 102815948431523) (lf 102815948431523)) (lf 5570617411) (lf 1585320401457250336)) (node (node (lf 88520954929301) (lf 3293455) (lf 88520954929301) (lf 88520954929301)) (node (lf 11216124835161333678124) (lf 125357211287616) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 114912455614661) (lf 132506789388489)) (node (node (lf 12819112095) (lf 3277119) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 14966972619) (lf 139104396091597)) (node (node (lf 125906229469349) (lf 3457383) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808193998979228) (lf 123709622509721) (lf 141303419314385))) (node (node (node (lf 1220629) (lf 141304359002305) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 128654135607336) (lf 4094042157) (lf 4094042157)) (lf 55531042086981) (lf 7181475939)) (node (node (lf 6789122479188201341064) (lf 3277083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959857203) (lf 139651399532616) (lf 3959857203) (lf 3959857203)) (lf 8560262138234951729288) (lf 61030076801067)) (node (node (lf 10625612834976808796184) (lf 3227975) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 105016045559963) (lf 114912858317001) (lf 69826572574799)) (node (node (lf 127005338427555) (lf 3408241) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866543) (lf 1663131) (lf 2089209))) (node (node (node (lf 117110136283283) (lf 9482770506747171569856) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 136351522422836) (lf 1433647) (lf 1433647)) (lf 1026937276964839618) (lf 130307766132933)) (node (node (lf 12550627475) (lf 3408169) (lf 12550627475) (lf 12550627475)) (node (lf 11363464596172608782356) (lf 138552827412566) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448843) (lf 62129722712165)) (node (node (lf 1335331) (lf 3342673) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 5839151171) (lf 132507192058031)) (node (node (lf 10920724719606218129416) (lf 3473785) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 35737953509409) (lf 16980287645) (lf 16712016057))))) (node (node (node (node (node (lf 548899) (lf 8389615723) (lf 548899) (lf 548899)) (node (lf 101716168335497) (lf 3195259) (lf 101716168335497) (lf 101716168335497)) (lf 106115691421881) (lf 53332690001951)) (node (node (lf 810733705035423890) (lf 3187075) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3154468903) (lf 1638472) (lf 3154468903) (lf 3154468903)) (lf 47834058006599) (lf 129757943210148)) (node (node (lf 4093878299) (lf 3195179) (lf 4093878299) (lf 4093878299)) (node (lf 101716973625493) (lf 131956428636256) (lf 101716973625493) (lf 101716973625493)) (lf 7315497029) (lf 59930565189709)) (node (node (lf 3422871587) (lf 3473749) (lf 3422871587) (lf 3422871587)) (lf 68723839311901) (lf 186922681647172) (lf 131407411994799))) (node (node (node (lf 630813) (lf 17249050813) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 3539327) (lf 1400875) (lf 1400875)) (lf 9445602264933595545776) (lf 14967038159)) (node (node (lf 117658348617879) (lf 3227913) (lf 117658348617879) (lf 117658348617879)) (node (lf 8781505959783715651750) (lf 125356808634426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 963883583378350274) (lf 1071984270166769830)) (node (node (lf 2214846487) (lf 3506485) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023577) (lf 136355146301546) (lf 66524816023577) (lf 66524816023577)) (lf 7449747535) (lf 139104396091627)) (node (node (lf 10773132750418941878306) (lf 3490145) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557138589) (lf 12617996332616565440534) (lf 1657386792661942320))) (node (node (node (lf 1812111379) (lf 17249067199) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 139648178307096) (lf 129205167055019) (lf 129205167055019)) (lf 13624729795) (lf 123710025179345)) (node (node (lf 119307817394327) (lf 3227925) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751783081) (lf 138551351017536) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147913) (lf 136905372803273)) (node (node (lf 12819095703) (lf 3522881) (lf 12819095703) (lf 12819095703)) (lf 1116998273120665752) (lf 8781650092566125297862) (lf 9298240007368015970476)) (node (node (lf 1026919682631049378) (lf 3441003) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823350956079) (lf 136904298930377) (lf 8892402629997261095088))) (node (node (node (lf 29139004497941) (lf 141304224751841) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 1474612) (lf 11879686315) (lf 11879686315)) (lf 117111478853827) (lf 6913024035)) (node (node (lf 7969822190145161560200) (lf 3359011) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11289668610479358230546) (lf 128657088397396) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 58829040083011) (lf 109412288167125515646877738)) (node (node (lf 123705863954585) (lf 3457353) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844155546) (lf 123709085556937) (lf 69826438324303)) (node (node (lf 1384489) (lf 3359091) (lf 1384489) (lf 1384489)) (lf 9371810785588751483038) (lf 1843357) (lf 1892567)))) (node (node (node (node (lf 1597603) (lf 8255266875) (lf 1597603) (lf 1597603)) (node (lf 128105521160357) (lf 3391869) (lf 128105521160357) (lf 128105521160357)) (lf 106115691389089) (lf 69825364418591)) (node (node (lf 1237015) (lf 3260675) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 1867876) (lf 7449468967) (lf 7449468967)) (lf 56630687883331) (lf 1892455)) (node (node (lf 10805813403) (lf 3326251) (lf 10805813403) (lf 10805813403)) (node (lf 101167217803412) (lf 126459138850916) (lf 101167217803412) (lf 101167217803412)) (lf 1679563) (lf 68727060930661)) (node (node (lf 11208532131) (lf 3408215) (lf 11208532131) (lf 11208532131)) (lf 95509714830349899919622172) (lf 186922681532436) (lf 9372026984762366017742))) (node (node (node (lf 1679517) (lf 69827243663455) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 102264782405656) (lf 58827831861283) (lf 58827831861283)) (lf 9445602263833815416992) (lf 17114587295)) (node (node (lf 18143619768329) (lf 3260685) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446959) (lf 136351925076026) (lf 62126769446959) (lf 62126769446959)) (lf 1035945575865442498) (lf 128108608659625)) (node (node (lf 4228112411) (lf 3440955) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184565) (lf 138554572243056) (lf 136902151184565) (lf 136902151184565)) (lf 7449731143) (lf 130307900350669)) (node (node (lf 99517145063587) (lf 3424613) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 14967038103) (lf 132507192074449))) (node (node (node (lf 3422740499) (lf 17114718399) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064430763) (lf 105564391079976) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530236715075) (lf 15101272273)) (node (node (lf 119307817394325) (lf 3277079) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030833321) (lf 123158724870216) (lf 132503030833321) (lf 132503030833321)) (lf 128107668906181) (lf 9150666052579048063176)) (node (node (lf 1318945) (lf 3178821) (lf 1318945) (lf 1318945)) (lf 34638576115755) (lf 53331750395977) (lf 62129856929895)) (node (node (lf 56628003282983) (lf 3244397) (lf 56628003282983) (lf 56628003282983)) (lf 11732417495893935505438) (lf 9150593986187843240136) (lf 1007715))) (node (node (node (lf 10182836931263069331474) (lf 141304224555201) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11879686309) (lf 116560312827956) (lf 11879686309) (lf 11879686309)) (lf 125908377182403) (lf 55531981545509)) (node (node (lf 10671595675) (lf 3227941) (lf 10671595675) (lf 10671595675)) (node (lf 33538661834773) (lf 139652204838996) (lf 33538661834773) (lf 33538661834773)) (lf 13758980291) (lf 131407411765419)) (node (node (lf 123708011454621) (lf 3195211) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026805) (lf 1008921229322191048) (lf 110620845065368920025317422)) (node (node (lf 31339370061863) (lf 3506547) (lf 31339370061863) (lf 31339370061863)) (lf 35738356260921) (lf 2072781) (lf 25233924152)))) (node (node (node (node (lf 145138219417609) (lf 208915598884972) (lf 145138219417609) (lf 145138219417609)) (node (lf 128104984289417) (lf 3506557) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744801) (lf 15101321431)) (node (node (lf 1252017190694215698) (lf 3416479) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12819243183) (lf 2031736) (lf 12819243183) (lf 12819243183)) (lf 12027736550504854511682) (lf 1612349146651181094)) (node (node (lf 10805813397) (lf 3309873) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542185) (lf 138553766936676) (lf 35737953542185) (lf 35737953542185)) (lf 15906513101) (lf 68727060930605)) (node (node (lf 1351717) (lf 3162463) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 14295802005) (lf 9372022478413690945710))) (node (node (node (lf 647215) (lf 1720444884832075870) (lf 647215) (lf 647215)) (node (lf 96218878664867) (lf 117657945423896) (lf 96218878664867) (lf 96218878664867)) (lf 5570601027) (lf 193520556818512)) (node (node (lf 10330428896601853558792) (lf 3211535) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 62126769446953) (lf 116561118134336) (lf 62126769446953) (lf 62126769446953)) (lf 1477220814650114056) (lf 136904835915977)) (node (node (lf 6375858207) (lf 3277117) (lf 6375858207) (lf 6375858207)) (node (lf 106115288604825) (lf 139654889193596) (lf 106115288604825) (lf 106115288604825)) (lf 14966989007) (lf 139104396091621)) (node (node (lf 125906229436579) (lf 3359079) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697948) (lf 119311441764505) (lf 132507057856689))) (node (node (node (lf 10403094675) (lf 141304359002361) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 123156577386536) (lf 3288703019) (lf 3288703019)) (lf 46734412161093) (lf 123709622460577)) (node (node (lf 101715631349897) (lf 3162395) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080961229026328744) (lf 131954818023496) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 8560262142083443769540) (lf 9150666052579047833768)) (node (node (lf 53328528777241) (lf 3342661) (lf 53328528777241) (lf 53328528777241)) (lf 94905178115550791936065562) (lf 12396644407632502292552) (lf 69826572574823)) (node (node (lf 96218610196643) (lf 3285391) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117051) (lf 9150593986187708924056) (lf 811059))) (node (node (node (lf 99516071190675) (lf 141303419248833) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 126455917625396) (lf 15906218149) (lf 15906218149)) (lf 125908377247941) (lf 1603336999258325028)) (node (node (lf 102815008776339) (lf 3227943) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638464533) (lf 128657222615126) (lf 31339638464533) (lf 31339638464533)) (lf 15772246211) (lf 129758144315562)) (node (node (lf 1008911880453079196) (lf 3391821) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 33539064504349) (lf 5839167571) (lf 132507192090799)) (node (node (lf 10920724719606218145828) (lf 3408249) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 35738356162593) (lf 16980385997) (lf 17249018089)))) (node (node (node (node (lf 11275534473) (lf 1711436586065690684) (lf 11275534473) (lf 11275534473)) (node (lf 8560081976655523119240) (lf 3408255) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728417) (lf 123710025162959)) (node (node (lf 118208171548823) (lf 3547567) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452267) (lf 109963645616186) (lf 16040452267) (lf 16040452267)) (lf 118211393167559) (lf 15638257831)) (node (node (lf 1286293) (lf 3375413) (lf 1286293) (lf 1286293)) (node (lf 66524279119913) (lf 136354877866086) (lf 66524279119913) (lf 66524279119913)) (lf 1695823) (lf 110016824881924623630434348)) (node (node (lf 29140078370853) (lf 3342687) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 1540282755446358086) (lf 62129856716849))) (node (node (node (lf 1695919) (lf 1720444884026638398) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 128653061865496) (lf 129204227498147) (lf 129204227498147)) (lf 6644359235) (lf 193520556703776)) (node (node (lf 101715094462613) (lf 3326223) (lf 101715094462613) (lf 101715094462613)) (node (lf 11216124835161333661736) (lf 126456722931776) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 128106595147973) (lf 132506789388457)) (node (node (lf 14966595743) (lf 3309887) (lf 14966595743) (lf 14966595743)) (lf 864792845361676440) (lf 16040714443) (lf 139104396091565)) (node (node (lf 125906229502117) (lf 3506535) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 119311441666201) (lf 141303419314353))) (node (node (node (lf 29138736029715) (lf 141304358904033) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315267629) (lf 131952670539816) (lf 7315267629) (lf 7315267629)) (lf 11953868503918762827842) (lf 6778806339)) (node (node (lf 7969714099905612644488) (lf 3178785) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187619) (lf 117661971955796) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769480) (lf 109412288176133265261609034)) (node (node (lf 10625756950164884652056) (lf 3342663) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 103916399583387) (lf 132505178595533) (lf 69826572574767)) (node (node (lf 95668787273890) (lf 3441009) (lf 95668787273890) (lf 95668787273890)) (lf 140200551866527) (lf 14899822746) (lf 2040039))) (node (node (node (lf 99516339658901) (lf 9482770506746634698944) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 138550545711156) (lf 3288719403) (lf 3288719403)) (lf 1026937276964864197) (lf 130307766132901)) (node (node (lf 837756402579759250) (lf 3424553) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363446580124630417428) (lf 139652339056726) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5167996997) (lf 68727060930667)) (node (node (lf 2617548835) (lf 3277139) (lf 2617548835) (lf 2617548835)) (lf 35738221977645) (lf 5839151123) (lf 140203907735759)) (node (node (lf 97318121824421) (lf 3506553) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779568176) (lf 1135030265628426396) (lf 141303956185273))))) (node (node (node (node (node (lf 141841429446674) (lf 8389615675) (lf 141841429446674) (lf 141841429446674)) (node (lf 128105521160359) (lf 3219847) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421857) (lf 69825498701903)) (node (node (lf 954848893111279762) (lf 3195139) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228243499) (lf 1736788) (lf 4228243499) (lf 4228243499)) (lf 56630151028807) (lf 127558718357668)) (node (node (lf 2214830101) (lf 3244331) (lf 2214830101) (lf 2214830101)) (node (lf 103915996881045) (lf 136354475212896) (lf 103915996881045) (lf 103915996881045)) (lf 12249124497688531386436) (lf 59930565189677)) (node (node (lf 3422904355) (lf 3490133) (lf 3422904355) (lf 3422904355)) (lf 68723570810925) (lf 186922681647124) (lf 140203773485263))) (node (node (node (lf 630829) (lf 16980484285) (lf 630829) (lf 630829)) (node (lf 32438613270563) (lf 92369177608216) (lf 32438613270563) (lf 32438613270563)) (lf 9445602264933595545760) (lf 17114587351)) (node (node (lf 117658348609682) (lf 3178765) (lf 117658348609682) (lf 117658348609682)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (lf 1035941177416278210) (lf 132506789404901)) (node (node (lf 4228128799) (lf 3522869) (lf 4228128799) (lf 4228128799)) (node (lf 66524279021593) (lf 138554169589866) (lf 66524279021593) (lf 66524279021593)) (lf 5302214727) (lf 132507057873101)) (node (node (lf 10773348923201055662114) (lf 3514795) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139101174472885) (lf 14564384967) (lf 1657386792527724592))) (node (node (node (lf 3422724115) (lf 141304358887615) (lf 3422724115) (lf 3422724115)) (node (lf 129205167022243) (lf 98967321215016) (lf 129205167022243) (lf 129205167022243)) (lf 111063963566275) (lf 123710025179297)) (node (node (lf 101715094462601) (lf 3277077) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030849705) (lf 139650862661696) (lf 132503030849705) (lf 132503030849705)) (lf 119311039013061) (lf 136905372803241)) (node (node (lf 14966579351) (lf 3547567) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 1026919682631073957) (lf 3457387) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823350956063) (lf 123709622395033) (lf 9445818464107209818288))) (node (node (node (lf 46731190542357) (lf 141304224751809) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 102266661453876) (lf 11611234469) (lf 11611234469)) (lf 125907571876035) (lf 7181459523)) (node (node (lf 1269787) (lf 3457315) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 131955623329876) (lf 1482805) (lf 1482805)) (lf 1486230763086635074) (lf 109412288176132714901618730)) (node (node (lf 123708011454623) (lf 3490121) (lf 123708011454623) (lf 123708011454623)) (lf 103366643761306) (lf 132505178579145) (lf 69826438324271)) (node (node (lf 26940786663461) (lf 3391859) (lf 26940786663461) (lf 26940786663461)) (lf 1144019871287591070) (lf 1745101) (lf 139654621610198)))) (node (node (node (node (lf 13020446866) (lf 13946306041455445884986) (lf 13020446866) (lf 13020446866)) (node (lf 128104447385737) (lf 3416479) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744825) (lf 12913153249393488019486)) (node (node (lf 47830433718291) (lf 3285391) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449600047) (lf 1884262) (lf 7449600047) (lf 7449600047)) (lf 56630687948871) (lf 61029808365639)) (node (node (lf 10537361557) (lf 3178801) (lf 10537361557) (lf 10537361557)) (node (lf 103366241058964) (lf 128658162139236) (lf 103366241058964) (lf 103366241058964)) (lf 15906480331) (lf 62129722662989)) (node (node (lf 11476967587) (lf 3424599) (lf 11476967587) (lf 11476967587)) (lf 95509714816837451367415836) (lf 14564368581) (lf 9372026984762366017710))) (node (node (node (lf 1679533) (lf 69827243663423) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 105563317338136) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1597507) (lf 9371954918370892693662)) (node (node (lf 18143619751945) (lf 3293453) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737416605737) (lf 138550948364346) (lf 35737416605737) (lf 35737416605737)) (lf 1646665) (lf 136905372803303)) (node (node (lf 6375596059) (lf 3506491) (lf 6375596059) (lf 6375596059)) (node (lf 101716973658265) (lf 139654083887216) (lf 101716973658265) (lf 101716973658265)) (lf 7449862223) (lf 130307900350637)) (node (node (lf 125905424130211) (lf 3457381) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 14430036119) (lf 132507192074417))) (node (node (node (lf 5570224147) (lf 17114587327) (lf 5570224147) (lf 5570224147)) (node (lf 1053944578930204834) (lf 109962437656616) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 46734412128323) (lf 17248821465)) (node (node (lf 101715094446217) (lf 3424537) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607917) (lf 125357748158536) (lf 132504104607917) (lf 132504104607917)) (lf 128106595131529) (lf 9150666052579048063144)) (node (node (lf 53328528793625) (lf 3195205) (lf 53328528793625) (lf 53328528793625)) (lf 94905178124558541550665770) (lf 62127843418185) (lf 69826572574827)) (node (node (lf 56628003266595) (lf 3309933) (lf 56628003266595) (lf 56628003266595)) (lf 11732696719070832476190) (lf 8265118743802991411352) (lf 1007699))) (node (node (node (lf 10182981046451145187346) (lf 141303956250849) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12685025453) (lf 117659824472116) (lf 12685025453) (lf 12685025453)) (lf 117111747322053) (lf 59930162274341)) (node (node (lf 102814874558611) (lf 3326245) (lf 102814874558611) (lf 102814874558611)) (node (lf 29140480991253) (lf 123159664394326) (lf 29140480991253) (lf 29140480991253)) (lf 15772262603) (lf 130857723322570)) (node (node (lf 123708011454617) (lf 3244363) (lf 123708011454617) (lf 123708011454617)) (lf 35738222026797) (lf 1080978823360118984) (lf 132507192090855)) (node (node (lf 31339370061861) (lf 3539315) (lf 31339370061861) (lf 31339370061861)) (lf 35738356260897) (lf 2072733) (lf 25233924152)))) (node (node (node (node (lf 145140366901257) (lf 1711436586065690684) (lf 145140366901257) (lf 145140366901257)) (node (lf 128105521160329) (lf 3539325) (lf 128105521160329) (lf 128105521160329)) (lf 106115557171377) (lf 15101321423)) (node (node (lf 1252047977422446610) (lf 3449251) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 16040468655) (lf 2064508) (lf 16040468655) (lf 16040468655)) (lf 113812943986883) (lf 1612345298024710182)) (node (node (lf 12684894365) (lf 3162419) (lf 12684894365) (lf 12684894365)) (node (lf 35737953542169) (lf 139653278580836) (lf 35737953542169) (lf 35737953542169)) (lf 1679557) (lf 68726792429645)) (node (node (lf 29139809902627) (lf 3211615) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472891) (lf 118761551593620) (lf 1974385))) (node (node (node (lf 148439304618014) (lf 1720444884832075838) (lf 148439304618014) (lf 148439304618014)) (node (lf 102816082665643) (lf 123155503644696) (lf 102816082665643) (lf 102816082665643)) (lf 6644342851) (lf 193520556818464)) (node (node (lf 10330428900450345598984) (lf 3244303) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11215908654132681343016) (lf 117660629778496) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1477224663142154248) (lf 128108608430249)) (node (node (lf 10805829787) (lf 3162431) (lf 10805829787) (lf 10805829787)) (lf 136902151184553) (lf 16040730831) (lf 132507057823949)) (node (node (lf 99517413531813) (lf 3408231) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 123709622509769) (lf 141303419347153))) (node (node (node (lf 10403111059) (lf 141304359002353) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 125355600674856) (lf 3020251173) (lf 3020251173)) (lf 55530505183301) (lf 9445746397715736690848)) (node (node (lf 119309428072601) (lf 3195163) (lf 119309428072601) (lf 119309428072601)) (node (lf 1080969475564880044) (lf 136352864600136) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 7969930299079227113608) (lf 1925227)) (node (node (lf 53330676293661) (lf 3162439) (lf 53330676293661) (lf 53330676293661)) (lf 94905178124557991190806554) (lf 12396716465226540220488) (lf 62129856897103)) (node (node (lf 127004935774371) (lf 3309935) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117039) (lf 1827019) (lf 679987))) (node (node (node (lf 117108257235091) (lf 9482770506747171700960) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906349229) (lf 128654940913716) (lf 15906349229) (lf 15906349229)) (lf 954875284611965122) (lf 13134568224772871192612)) (node (node (lf 10671579283) (lf 3309863) (lf 10671579283) (lf 10671579283)) (node (lf 33538661720085) (lf 131955757547606) (lf 33538661720085) (lf 33538661720085)) (lf 1053955576194228418) (lf 130857655943338)) (node (node (lf 1008911880453079192) (lf 3178833) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 68723570860085) (lf 5704933443) (lf 140203907735783)) (node (node (lf 10920724715757726105608) (lf 3424633) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 35738222010401) (lf 16980385949) (lf 17249018041)))) (node (node (node (node (lf 13423018121) (lf 208915598770236) (lf 13423018121) (lf 13423018121)) (node (lf 8560118005452542083208) (lf 3441023) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115288670369) (lf 123710025162911)) (node (node (lf 118208171532435) (lf 3383707) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (lf 127007486189767) (lf 16040911015)) (node (node (lf 1548445) (lf 3391797) (lf 1548445) (lf 1548445)) (node (lf 66524279119897) (lf 138553901154406) (lf 66524279119897) (lf 66524279119897)) (lf 5436465227) (lf 110016824868412175078228012)) (node (node (lf 55528357437477) (lf 3375457) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 1540282755446358038) (lf 1657386792662171728))) (node (node (node (lf 13825851550) (lf 14093884496544365527102) (lf 13825851550) (lf 13825851550)) (node (lf 129205167038635) (lf 131951596797976) (lf 129205167038635) (lf 129205167038635)) (lf 97322144410151951708749891) (lf 15101321425)) (node (node (lf 119307280507029) (lf 3490067) (lf 119307280507029) (lf 119307280507029)) (node (lf 97318524526761) (lf 128655746220096) (lf 97318524526761) (lf 97318524526761)) (lf 119311039013063) (lf 136904835899593)) (node (node (lf 10671579287) (lf 3350935) (lf 10671579287) (lf 10671579287)) (lf 1116998273120764072) (lf 14966972615) (lf 139104127590605)) (node (node (lf 810742502202319010) (lf 3539303) (lf 810742502202319010) (lf 810742502202319010)) (lf 35738356244527) (lf 136903762026697) (lf 132506789224625))) (node (node (node (lf 46730922074131) (lf 141304358904001) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 136350717116456) (lf 4094009381) (lf 4094009381)) (lf 11953940561512800755778) (lf 6778806307)) (node (node (lf 7969822190145161576596) (lf 3211553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187603) (lf 123159530176596) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443753096) (lf 109412288176133265261609002)) (node (node (lf 106113677910173) (lf 3375433) (lf 106113677910173) (lf 106113677910173)) (lf 105015911211163) (lf 123709085573321) (lf 69826438324327)) (node (node (lf 126455112851618) (lf 3457393) (lf 126455112851618) (lf 126455112851618)) (lf 864796144299262110) (lf 1843413) (lf 2040023))) (node (node (node (lf 117108525703317) (lf 9482770504547611443392) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 139650057355316) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 128108474179749)) (node (node (lf 1286173) (lf 3457321) (lf 1286173) (lf 1286173)) (node (lf 11363464594523139899412) (lf 125359358771296) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497035) (lf 62129722712141)) (node (node (lf 2885984291) (lf 3375445) (lf 2885984291) (lf 2885984291)) (lf 35738221977629) (lf 12470386349580669698066) (lf 140203907735727)) (node (node (lf 101716168335525) (lf 3539321) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779568160) (lf 1826911) (lf 136904835801273))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26b269ac5530f3d34ce2a987a69a63122434b4d2f8ebe1a5222bc4570ce134b62bd88829a5715dc2bc8b669a53196c382845b0ce1349e4028703102d349632d8d238df619c25c4c00711e6221e5038886911322242298b8896ef055c5b1cb77006d24360148b6311e1224e48684e7112625ca690cc7f0965347e37386df09fe139a68ec06505f530a60348c2896bb2d744da4d1b8b220c3a68cc3191a2f0b6c1b682f8914f229c0144d1587020c64689cc4310312d365a689f69a2315d4687c0690b0d343622c86709a170c7c3f74d0985be220a442cc030ce1220e44288829a0f12242ce4d058fd601a4680cd0113f9340e50a8d01980a161a621cc43142133fe1c0881899fb01a417d4cfb8ce233e65a689ac99ef201437e8cf5902a33066608a0c99e7116433889af0b09275e01b876d1176266c4eb483b878620ea4b5ca0312d50ed6221850b08f50ece1da802b076533c64358cf10bf23022678c8290bf63132677c2fd05fe0c4c1b5842c98db15a46364c0987563022676c5150a221a0a675c5f5184220a42fb8c0899d3145c23b4ce78a2e11ea672ccdd19c71d045c24ce199ba337e39e8b8499bb20a466dc3a9170904e609c814508512e162f78b8499b312842234cd78efa15843e44cd5866a05bc0714cd38b8e195a64ec3a70615247e64e891e97631dec5d84cd185a21092667c3190fdd33365d287ea99971f2c664c2970f81331e0ea821e998b1624661c9811983225465fc9f50fd532f64058cbb907232e650f8cb798921faa4b2c9e112c92fc65f887ea996b1be43414cb38e96313a658c6b30f8932be5fc89f4995b09cc0184cab905232a62f78730994f2fe42c64ca593521d5444f8a19107d328e44f898b0b39328640a8c9f97da282a64eca0f11f5326e3018c5f19332f542ce498f93f2263a64bcb950b39325650d898a99272f244d44c91806e0f34647c8b913aa24ea646c1bb0d7a1a12645c661191312243494c8783761af4391868498a7148c6294c858b2a0c3a60bc329182d2656501899499070e441844c81933a22f601b88931179223e45c888f1332183a3cec4010f3a18ea63fc9b51436257a63ec0fb0bb931ee4c08a0f134131e639b8030920322744804c778ed220d247ec9f911f931d65f689a898e7300c5e24c718c0e20f2637c4730d0531b639b87ca989b1cec6264c6b96962482634cb4b1305319e3aa8c658cb21a4a631c6590d2d318632c87550d29317e301883898bb2fb44cf4c5b853e00fa44bc89713452e1e5c38a1898b311fc3494c5798a2250262ac6070c76314e292883498a3283c48f4c4f97be20d24d5ca0f1355313639e8030989727f4468c9a711a1312644b89f691ab280c46a4c4793ee27e44a14c459286310e44b89f70fd931060a483e6987f20e4297883691af281c46b4c3d8e1a2f0a619cc33123930ee3f78c3997de20e261bc59d0a5a20d261ac75b106930ce44f8a19107130c6168842a985f0e741b14c2d8efa158c3e34c2b88ea00c2614c5750b1123fe1b888189133226447f4c278fb2247450d89e4984b1894611c4f30bb930863a08030983f27d460eca0f1419306e44a8a0d1031306644a89b697bb2f740fb4c1785a210b260acbcf05f1304e1b6834e982313d42ee4927913a249a606cc0d1301303e44f8a19106d303644a8c0b93ea1fba604c3a90061301e3f889f5141e247c17e4c059136261a601c589135f26bc4f0898498030bf45ffc98717fb269c4924bfb92c22fe6507898092472e6c4914bf78376086a5fac75517e71fcc5f8c83717df27cc5f6ca1b14312fae3498be9979227ca5f3cba50fe12f964fb89f913b92f8e243869297c3196433a4bdf97be286247ac9f111e924a644f892897bb2f7447f4bdf913e27cc3f84bd7806e2f5c45a49679136259a5eec89913f61fca5edc72b10512f66247859d0a5e1a4a5ebc88911ae03aa5eac98f13f2287a5e9c8b712b727c44ad4bd1891e16725e7c7f117472e8c48f4bcd91b624264ea890897970b6c1bb82f89793286c4da4bc78a2e00c25e2c4590ce92f0e32c867297830c3c5dfc3a5177b0e8c0184bbb84fa08ba5dcc96b140625325dbc6870d0a146439c8030976b091c37b4bb38cb61bec36f4bb18ef200fa5d7c76f0ded27065058a1b13812eb632d86e68a1f143c1358030975703e401f4ba9846e0d925d3c3dd07b600fa5d2c9ab1747283c4fa49bb93c226ea5a8cb51000d2e8602d8586973f06543444b9d88a619c25cdc899135d2e663e78b9788b216125cacb8713152e4e28d86ee972321044144b8f8bde00c25c6c62d171718ac01f4b89910e001a5c3c89f12fd2d9600381a316c92e162f68030970713cc01f4b818de21bdc13b8b7f8a1e00c25bec4ef00612dee07d800e96f31e1c01f4b77916a2dd60148b73911222a25b8c2a1007d2dbe3a686949107220c0034b6d89ea1bd25b5c06316d301ac5b3c00716cb00a44418b639406229a5b0c00712ee280c4414b5996b222ca5afc98b16bb227c5adc9f30fd52d6650189768e631ccc398803096af0e441b14b558702205a5a9c49709e2111a5a8c037110e281c45a4b4f916a00da5a6c8151697225c5084b4993ca286c4f94b4788861bba5a2c0810b2d2d065a08b3896870c645414b41967606ec59fca83167b0c8c5244b3b86260c2459cca830632299259bc10f0061) (q (ReplayFast.packedGroup 6 0x239e4f287d891cb27ac3ec457f92fa15fa283c9750a0d10fe4a4843e917f252c21f42e592320b9245dc91705c922e648d82e48317239c0c548b191ca062a028c8bf00a100de45d8036915b22e401b4029916200a2455c8ab005122464568028800f2244003488d911a001a445c88b000d381632c8e0499c321ac6704e1b8cb2386a41dc80b10753b0e3a68c8a9cc70cec7314e5586763952760c80316a93afe40188369cbb099c72e4e6590ce399275ec32d190539261948e48977709545dd4e078a16381a75dc1ad036e092a75cc26505ad3ade0ac831707fd3ad608f85fd005e0eea759c01b01c53ac627986f49d5f007c11082231d5b06340f14eab943220da754c4f30ddd3a9e0b4842c9d4b150c29a87c89d471f0c29b87ca9d4313cc3c186ee9d3f13cc2a24e9d9bea317431d49c793c2271a74dc6fd141b28343f74e998036039274bcbdf1be924864fc8920938706e434248b5941e270a454c8031d061d9401b88b5140e22a440a870b0e1200a274ac23705493a4e39686ef0a161a0a506ca0d13e9050e0a183629d231c9c39480309d1f096c12c82f89d1b1cc44144e8b847e0d82459c8b3006d3a26135824a9d0f145c3444e85829a18f2741c38910313a06304883880cb01941c482fa911f223c01b4e7f831e0d82457c029133622ba73ec7d30ce139ee3d08e79996e277273bc8051ceb1bf440b4e738caa1f2a28ac7c30a2a1f226cac5531b2a37d2738c13d085539be60e898c9cdb05b42144e6b9006205a647cc8f006d39a64518887910e001a4a9c99b12a5399e15b8b7380522dcc488495193e225424a7ca07129d39961cb88289cc71b2c2e588009cc31bec5724e5f80aa043c0444e5d831e071272dc01b01b539660c883609caf28643d04e558036172c0714a0d941e283440b4e5384ce0d824c5c98b0fd539463af88349c9f155c5accb59006d393612383609c97119c3414e498376320a723c137021a05ca722c16701f2052a6d0c7a1032a0a9c10c4d938e1a205a4dacd93136927de43a856b0f91262e4f98a1b131627dc4fc8a1f1b4220d2721c7a1102e390660e89da9c7f11c43414e3d86d20d840888b809c7700dc45988a098f31ce463c4e39856e38de01b88b3121d255e50189569c6b20dc719c3c3150538c6016802b0e850f8e286803087c30f8c01c83e09c5f12243f58d590b45378e50889a31bc62062716c60d107138ae3e887d51bc220da714c4a50a6615043e24e27853a092a60ac7d1182938962fd85f9006117d62fa85f70061388e300863b1c4314842ce4e1f805a00bc1d84e1d8aa61d3437e879e9c371fb45f486969c330c34184811b010d385e5548371157d385628a856c99e7196467949e793ce1f62709c4b10c6938460d786849c1f0b1c3bf87c89c1b0b6c5404e0b862a2a0a491c1a1124635da704c6590cb62c6260cc2db09121f6460c86929167280c459492392460be2703c44309ed38163498c930ce126063ec89810b39274e50189d29c0700dc04a88b913aa2332700c2db05f126be2c289af0ce937fe22c84b317f616126fec195178537ee0558d489bf3284440e4df7900a1c0c40a4df5900634da6f9c803102937c60e486969bdf0ad43d3489b80d2226c50a4ded8e1a11646f5c8151bd331a42c2498393f2260a6f3c8031b9d26b64fc89ac919f27e44674de19bc228826f2c8030e1a319c6cb881492c727e44b14de3821218da5f5c65917d537864dd86929bbf002c02b8d3c9bbb202441b4ddb8e9a1a4a6ecc80319e9375e3a586f09b9f283c6e74dd5877a10024c8c59d0d2626ec4c84dd397de20d26e8cd691069373e506881493bf27844ef4dcd8912372e2a984b29b931fac657ccaf0b092ff60dd86ad0d0d261e4c38bfd05f5371e1e188369b8b12246324dc38df634fa6e0c755091236fe64c88349b7b1aec3e54dbb8d5a1a0a45bc8b7006d36e624485a09b6f2fac3f54db58d4e1a0a6d9c74b0f8d36c662e86369b5f18f44d2c9a7134936b64028dab8dfa20526d4c00b01f634f24e0c9c10dbd369e60f881e9b4b1c343384da3832a19ca6d0c7cf0b3d367e4038377103123fe40388fe9b3b1be467a4c1b900a306a6cdc74b0df21f1a6ccc7ed0e1a2d326cbcbc9141536563cf8a199432364e50d89d89b23327c40c4d8f902a363664f88349b172d343f64d898eaa361e65c88349b0b18dc40c8d83983a26826c0c74d0cc21a4a6bfc6f91051354623f8d509afb01ec1874d7b87de18da6bcc33f01020d126bbc1a1178535d60d086749a9f20246a74d738df219c26b8cbc912fd2f4e5e980369adf35ac44bc8970fd535b603482fc9ad7154c31a4c199832279a6b4ca1f137327e44dc4d0183420be44918bc4933f34043f8489f8912154c2ce898b113e267c31a4981931a283c4f34895930222544d08636972b15d424484590b3a2e542c24d678fde35966578d489ac70c946b0c1590fde357e31b8897912e27da6aec36b1031226e44d89871a91325e64b8d489ab706845f04d59992a27ca6abc2b50f4135563a587c49aa715d42c24d518e961a4a6a7c74f1069353623f84d89a9733345e24d498aea161a6a3c14f0c75351666686729a871fcc5d286729a8315d45a4c7d916921fc269fc65b0ce534f627b85dc9a77215c4144945864a1fc244ec89d128934e63af86929a6f180c41a4b4b9696) (ReplayFast.packedGroup 6 0x38041b588290df23ebc7de8f2119ca3efe3ef8af09f7b19cc3e98f0e9f770f2c41a8fb919ba068441a8a1f1442277c4dc85ef19ca1be4670873116222c3c3d081e71a5e1f745864fb9944a22747d08a829f6b292441a8a1f143a24ac512889d1f5a24847cd82db1f7238cc7da8e0105fa0dac41485ef1f753ed641a81a119ba17bc7da4fb9949220d450f8a1d1256289444e8fad12423e6c16d8fb906d60bec1a8806300d203ac46a88dd02b636c27dcca49106a287c50e892b144a22747d689211f360b6c4d688290bde3ebc7dc82fd1f7701a437c8a23134a287c4d68fb50cf2116c78a86369f73287c4908f9b03423ed27dbcce515193ed651089df1f671be46268ce516223ec63d0879f05563bd27d7c6f90bde2e143988741157e2aec32d81a10ce53eb64908f9b05b60f0c1b683fd1c020bec1a8834f05520abc0cb8fab80c603ac484c8d911b624241188fa991163e9e2bb8667122d315e0348eb718ae0bea7d2c23d0de1138e512889d143a24ac50f892106da0f0c7008fa10a0e138a7cecce114ba1d3c7ce4fa38aea167a7d0c36d122705441ff450786e60b6c0d1825714ae0d3c67283c31499138e50f89211f36289444e8a1d12560b6c1e1836d04fa0ff41a8834f1c020bec01a804502fe03ac46c88db11da222c4898891034e114c15c84e30e1e15442834f9f8aea245a7cecf2314b53e6e16d83751e1301ac17d427d944a227450e892b143e248416d83c306da0d441a782fb07fa0114075827d1e113e6617d810306a13e5e00981f889ff1b7c27f86e69f2b235c482823106aa01140754f938e5e1a227c8c01309713e3e35386849f1b1c3c2a8879e9f17196c38286de9e57196c3b38f2a9f1306845e78e009f0f068433c4f859f062a5a79cca25113a28744958a1f12420b6c1e1836d1e713e0e2f48a869f0301140818bd785122f5a79bc0451e6d3c8e2f685ef1e453dfe18e8f5785b63d5a7bec2fd0fa6160c33a4f7b886e117a7bcc197033a34aa7bbc47f18cd3dd618d8c0180d230046874f738aee15e44414f71867228aa7b7cabb0d522af261dc3c3064630ea7b6c71d005227427b5c2bb03f53da60ad863c9ecf07340e58b509ecb0db417d4f638a9a18d27b0c14d08513d7e343868304ea06fa7aec7350f813d6e676856c9eb30ad41fe4f5786e63d560ce82f89ea707ec0fc817d03a53d46591855315a53c862ba8a1f1446260c4c78f21122d328e65189f29e9f269431a4f4d8aea37027a5c89d14493d266e08ad89e8f15245b14f458cc23d0e24489909e831ae43424f3f856a0c541fe4f3d8d521afc5684f3b8672200279cc2fb06a23adc1ff8101008a048c79bc0eb00de231446c4f358cc21d7c4a38f33943a20d2798c46d088d3cbe3808b749e5b0aac3d24f2b8ce62d3c3828b749e530f2c1e48b629e4f0c743f64f2593c22e8c66748c9910e232404a4bd3879220d42968bd3092517ee2fd85f91e471cc460488289e4326942ce8f1b0c693c7e22f800712a93c6e21e85210b0e161403184b10a023c6a78ec2db128d3c6e22f894d12ae220c33284929e330f247014f17928e287278ac15b1e2722444704f11800e2572787c2db17f231444a382fd1c02197432f806b00c60dcc44188a71e1b116c2c24f0b91ba056a619c3c318662782784c8d7169d3c1e78383230632291a783ca4d063a29a2782ca1f18923c0e3f68f0194920c7453249e186da278277fc80b1db13bf611c86f29df714d429f84dc9df30dc41fe4ef7848e38f20a7cb071656290431b863502aa053c77ac5510a962d8a779c80515213bc626384cd0f893bbe60f8d269ddb020c1d2830a9dd729241938a2a9dd32a443818a8c9dcf0c9c00981fa9dcb04f40b94ee3853a0a840c94ee1848e3a443784edf9d221bba29dc03d0a761bdc4e582489dbb201c4028aa89db7051c0524d2f8cc234ba76cca811daf38cc41c4ecd9d9a3b565948703162d3b4e5498ed19a9e2a42767c74d0db93b365948ec7162d3b2e7048ec98e0619c2763c65b0ce1281e5038b230e062c42762c5430f263ae601c862e99d71eac3d886ee9437201c4018ab0941f051c0534a0994920c845154a078dfa1c3458749eb951a27ac5324a05823a165a4f4c5e713d1280e16a82711403099437849f98102037a4f3c00913cd27c64038d9f102a1c3453949ef8dde272c3a449ed8de21a244cdc18f133527ae0d08bca93d3175c2f589cb0061279e03d89e5861a0c2c13981c093c30b6c18a81a105f1275627a844693971bbc13586f6934f056419084029337099c0df4993833e2f0a4bec86d19d524fe1488eb8805324fc0144007927e001a477c93f11dd00de4cd803692e3266c4b848e39336238a456c9d5115922464ea8890911b2754446491393aa244a45cc9f11171222e4f8888a91db27c447648cb93e2232a462c9f1118922964f888a49293281c4a442e5940e0b924baca07139525b6503896c920b281c48248eb940e23aa461ca071185246e501891a9177280c45d4937940624da481ca03120523c650188f0922f27e448b4947941e279a283ca0f0a0d10fe507843e9257283c49548e79436239a458ca1b116124c64a3893091a7251c46948bf934e22fa028c9a700a1252e4d38992831727840c5480f9412203a4a4ca05101d246e500880e8fb327bc3ec491993da1f6248bc9e90fb1))) (q (q (ReplayFast.packedGroup 6 0x18d40a68525084e10ac459826f11ba0ee407f815a889f367c50a89a514162fb4508892113060f241e582db06ee38047cd8f5705f6065c031844f1f57181c7d5444f9166113c5a74097812e29927f2cef50c693f8e53c875514e93f8653b874f14f13f7e03380b89fbb151c31a4fdb99c620a2030c8b3169e3f1c4cf858508b6114c4538061110d3f664598b4f1fb23f1c4cf4fd980ce017c227c8a7089e221a7ebc4e71fab25b45a74fd38cbe19744434fd18c063e8a04bc09715153f3e3af8b029f9b2c143a78b02812f025c54b4fc99a1e3f1e2bb8579110d3e162248686832306441244f1987963c627b5cf0f1a31387e3f789f518a23d5c7cd89fd134a27cc5f6880b032e3c3c70f83cb079220cc7d940979f0a3dac04b4fc3889237227b5c80b1531025e04b8a9898af0db462b46778aea2bf2271c9871a9107ae0f58696812f025c27186771e02297a33bc4e3012e141e18e8a9489c7025c16d84e307d6141c33b8a950fde27d44fd89f313fa314444c8bed134a3e6c7ab82fd00d207cc1e583c91f66181c45988a111ba243c453815b0c7a15342a880171ed53ece7d9815b0c6d07ce16d87ef13ea314417e806900c63d5c7cd89fd134a27cc5f689fb113224ac41b88390c12181c7da8bd311662d3c45088dd121e229c46b815b01d618f41ab854d0aa2060c00b82bb03e53efe22c85850fa62f127dac283051a07d233bc1a1032e067433b87ef13ea27cc4fe8c5117da26947cd8e1f1e1e20cc1e583c91f562f4e3f789f517f22f4a787c7ef13e62fb441c86070c1220dc4fa8c511f3624ac5fc819705b63ef478785770b0a3e7621b89469e1f223444588db116e03ac7da467799ca2c4a283c2db14be339452b87ef13ea26ac628850705fa3c3c3e985830cee1be466e45078fde27d44958ce514ae141c0cd8f9d1c3d3ed614483569f5f22cc453845b0b19387e3f789f518a23e6c4f98bed17f220d441b86090c0e0f245e9c8b3116e229c2278fbd1115138e04b84e317a6387c30486071f5e2b0c3f789f51c6a20cc7e18fb51f7d3f0e62889ab05b606847be8f0e9f7f1fbc4fa8c511f3624ac16d882906d60d441a78bd71f7b15e4031899e889f15dc22785849f7731244964faf812e138c70f86090c0e0f0c5e988371f5e249c4ff8fb98fde2a527d7c2db07860db47cd82fb00c62a543f789f512560d445eb834e9c3f2f4c16d883907960f241e18ac30fde27d44fe89ab18a226947cd8f570c6e3ecc0ad8faf1c3d3ece46e88b31f57314c31a4e1f80d20bf40cb8fb897a7287c6248bd30fde2b0a5e9ca1f12423d5c7cd82db144a227450e892b07860db47d083fd06a20d3c70082fb055205fc7d544e385b6297c52683c306da138c3f78837107227d4304860718a224ac7cd82fb06a20d3c0318bd6812f292404b8315150617bc7d98bd30c0633847df8cdc97a70b6c5248fb31f7a33747dd8e1f135226c464a8bed180a20e41e583c91f6e15d42ce88e70a5a1a3c21e865f169e2f4c443845900c616227dbc7df15113ece1898cdd1f6e068470f89a917da20dc1de88271f653ef60d08fb69f5312c431d4e1f8df217bc339865b0e622a4204bca49012e3ea470f8fbd0c0633742f78ce11f7f1cc47e3874f0fbe2bd27deccdd1f7633747de8ce10bde1cc47694fbd8df2287c50e89ad1f79387e52480971f523efc2ff86031066387c7e189430bde3f241b68c4d1f9d387e1a3874b05b620a41b58e1f0bde38041d8891d18a209bc134892912820d440738fcd0e963f3c560874f0de22afa7e7c3fd056a3f1a7e6c7c30f8e1b142b685310bb93efe5248fa91f7e3f0c50f8839078617bc7e44fcb88b219e27e4cc4d0e6209f27e1c9ad124238041b68fae9f7f0d1c414836b1c0224745f68ed89f5306847e18fa903423b5c3048fbf1f6b338c2f78c4d1f693efe0d08195068e20a42f783b11f7e2aec7b786849f8b1d5455e4fbf905209bc1b588330c0606843a58fc918a225041fe8fbf056a3f147e34fc9905209bc1b5819d032e06843a582db1f360bec0318fbf1f8a3f1c15a874f0eba0ff44a0892b06a20d3c5e6c0eb179a08c27e3c7df15ed3f1635c87c29f7320a41b58fb89edf2aec7b786b90eaa2b027dcc06905f6249460289a51a1e163431b86351ee6055428088a69f5306847e18fa907963ee27e1ccdd1f7717bc6728ce11f6b1cc47d6cb110e9e2c3a7d4ca25113a28744958a1f1f5a2a0a13ecabf0e9e2b0204bca491f6a1824303860304fa3ea441b83bd079238d416d8cdd1f762494468809719b93f0632d8af4812f209c5c28271084a10a47b8814d00d23dd405988ad0af2233404b4fbb85b6380417e836b00d23dc47d9c42504e22e127d4ca1f144226b449089df1f363d5c700836b06da20a42f78faf1f66287c4908e0106d620a437c836d135a3ebc2f78f571f3628844ef86730cb61be467087311f622c8a13eca49034209f47db8e3484fb29240ce81a11f6a181c3048a1f144224844ef8f9b04fa33742f78fb284fb287c4908f9b143a24ac4d6819d032e0b6c13e83c9078622dc5a78faf10520dac17d80631f523e5213eca1f12423e6c4d68fbb04fa3eba7ddca1f12423e6c50e892b05b620a41b582fb06a2018c07588d71506289444e83fd05522d3a7daca4905b620d450f8a1d144a26b4490889d1eae3ed41e58fa11f76) (ReplayFast.packedGroup 6 0x1941bb8d9f1422284c5058921138e24a417d8bcb1eae01740cb880b09c924be6cf8d830c6904060a78097008a24bc80081009ff732544af4101901620e441a887107d62a4c6a7875b1b3e28445058a15124224a44d283c907960ddc405902f120a3fec31b802305b6041c08082ff202b0d540cb82309ff73da431b4f4f8fba2a3a497c0452002053c022809710e2202c41a88391526353c3ad892f18af248480a492f86362f2c0cb8f5706ee0b6c17d83c90796202c032902f1dea3e547a7892e979b0c5c62b40459492053c04b8bd7008a2a5a484c5750b3901164338863179a287c50e8a2512562274022904515050aa621e8492808b248440582db15ce2b041e1836d062a3e841fe82fb1c020d441a78f57055201140cb89091ff52f3640582db1526412c3048a8307860db418a82b5106e0ff43ae874f12862504490892b1eae0bec7008351069e011408181971799412e4058ed6a093154c3d2504790421bba822c3c31e7f0db479f5043878620e279ccf391505053e0a78a94a07f1c8c341503b84d21bc20a7c14f063a29220a7cfef029d40d64cd86f4a06301ac6a450038d4e1cd43424fe5964a196c5894f138c6e18d4092815b0aa23c4a7bfc3c31d6f0db475b4f3990160c5479c414f829e32e454a4f758a9e1bfc3cf4f6b802612d27b4c15b115a2382793c0f1001d3c3e541886b1525053e0a78bd78bd22a5a0a7c14f151507ce16d82fb06a20d3c031812f17ad053e04b81f3152a2924543814f206107ce52481f3150e2a54303860920760f2478741f3950e2a5481a8f69063a3c9c4fa8c5110163dac0f94f69863a3c9c4fe89a51892181c304880b07920f0c7198a9710d622cc8018a9311ba15447b4414f901620e41e183c907960c6c0a78aeb15d22ad46858f7f10d627d44fe8ae718a2269468e8fe4829f0c6c405883907860f241e5883505b640fc5988ac310d62cac3ad902f11ae053c1b9819d1eae3dd448e85791f8e24a41138355004603aa0a7c31b00d202a40a789a3130624847e49041832e0bf281fc80b1a1640ec4fe89a51f5540f639586889a3b0b6c1ba8d1c98af0b6c62b4f0f80d20c6c40582db1a1627d46288f0f05f940ee034831b05b6342c7bf89f517f2314417e81971fb140e60e489fb13761a6281bc2250de140c6405883907860f241e590351e4e27f44d28fb29c3f22cc81841f3863a202c70f81f2a06b0c743f78ba31f353dfe18e8f7ea0673bd47b4503191ba3da271ac80b1c693cb63ae8f2ca05f0f2c1e48b4ea05b314c29684b6a0571c644c950258786409204bc09714c940a641c83c90796206440a86351f560de42818b6286a70d3c1a982e301d5409e284856ca04b0dc40ac83fea04702ac31b50219f5618dc785c8b3020e3c2a095cc9f1071012e095804b01d5025e04b8a98a03f0a040fc40b78262049c05b5009826a18045a74bcf825a402204bc0971515113e490892c83a72f3c17d4097889e025c0e98a49068e286c80f831d2042400441c50218c063edc54a501fa03e3e6616d83771f31407e16d83771b3e2844505892112522fb417d83511072011430480eb11b223147f3806e9f333a0c5088a0b124224a47cc40659d0631ac0324fe78c0e182416d83771b3e2844505892112522fb417d8351069e20dc02e8bd683a7074c52445078b461674027809483a7113c1a380971436074c28383c306360c4c1e483cb077a20441a38e331f6e180c6cf8a0b142a2fb44d28fe6a03b010c2be859ea0372dd47d58b4ea0271d7c58e4507812e0d1c50d844f0a0e074a807c5490c75074e809901503a60ddc16d892105f601740328e01032e3d5c47e8d9f1426282c50a89c712522fb44d284e5106a0f0c1e483cb05b60ddc7d586370c6a00dc5a780af1dea23dc48a900f1f2913961e483cb05b60ddc3038833116e2d3c4458b751f2a139438486670db9074e490837705b60bec6cf8a15134a074c08386372033180c7db41d39b3e28544d28a0b17da24a41e183c907963eac1bb89211c02065c16d82fb1eae23f44568037116e2d3c46388e111ee24544528b751f2a01bc0ad80490c7a245c77a854d0cc20aec00b81d2a02f13bc2b650159422367a809cd9f202328447dccc491f71403e3af82bb03a7074c0fc500387860f241e59002a01b38047ab819716cd402e2be804b0b3d400e3f789f518a23d5c5ba8b4f0c0e400a804c2db1eae0bec4488045200f236c0755005800200142bf5003943e268c46f9003169d3dfe5e78f7ea007314c0ad863a889f113c54c4fff824e18da227c097068e286c2278fff15151b6e16d8a111416248448b892906a20d3c0c486db0462008c0ce80eb00c60bfa800cfeb14393ffe6cf8a0b17da20e43038609106e0ddc16d8929069e0a241a88a111242260c7f488ad169e236c075806b05fe161c0bf8fc69ffb01ac17f4ffb85b63e6c17d806301d53fe60358ff785fe161c0cb8fc69fd315e40318586889f0d1c04b8a1b1fd2113c5454ff59376239261bc60b186d3c66296859c9933182c64c8c76889f2924227831b1b3e0ddc5058bed142a26947d58a11131e24844c182db1fea068417f80631f6e180c2ba8f190b3d3fd67db86030aea18d42ce8f1b11cd3fa67f48a5f1fe733046cf4fe99fd22c1c7f8c31d1fdf1fb47f6c9f51fd730746cf4fe98a0e113a7f3c637106a)) (q (ReplayFast.packedGroup 6 0x43ce3e9858897ff01a42ba8bfe913f15d444f50f18e4a1bba877cc5d1ad543b60ac88951a2143ae0ac83810c7a360c40f50e99ad6268c4d0898f183a16743e78814a1cf3fa40d1819b00d6439622d845316cd438e4738a0aa1c3053431b50df8cc2264286ec14107bd436e09e81749dff180c77f50d98e320e0c40f4d3f834634fa86bc72f0e5a00c286ac0810615434e016802b0e8d43461b5830ea19f31fc25b50cd8d8a137a865c48d091e2d42864c3ad075e00c25e3c829075a0ebc5e34cad90521a1408f8caca18f110425650c58e961f0a861c11306cd43061b1836904d20eea85fc36304d20da285ec79f17ca1fb285dc285030608ba85cc36306ce0a6c74450b783761a12857c381062a068485750b58cb61d3c33890b39aae42c64d589daa0eb196c83a8dc2a15f26b44908a198ce61f5417c483b907628646ab50ad89fa1172855d0750ce142a60dd90a78e5e1cb4184830d214b046c0184de58cbe0b7448b4b6583362d92650c3870e32205a4dac65f05ba251a258cde510061c3485288030eaa328441a852b096220dc4da81350cb21c343cf88b3117a25dc4ae8cfb0a5610c428084910c061552650c8030e1a3282258c4b110061c34852cdcf13b5428e5ba909e89631d5432c88030e1a1e7c2588cfa936b1d54386828b050231844da87a097ff2ffc2c350a18656320a050c13f0141427e295909d826a2d3a84dc597023e30aa5deceed1779425e36190798036136a5b7c66116dd3fc67f890789f130c747c4457b8af6221a84ac2c9007d41e66df8a9719c238ca839c4751b693ff66708aba9f6f0b3c2144fa7859e1f1a7cac2bb03e93cde6708ab49b7f01945244c0f981e0d3a5d1c0691a162e8c17d4c0f82fe095c118458b8eb612146df4189a0e6284a032d07902023ff45498065031107be6078a0a8313202c7f58a1d212a20da032d0971526426431880651b3e284450989df141624a45f6858b0e2a1c4c49088331f6e182c0c481ee8b1720cc405879f18a606261e583c9117a267445b82db06ee2484419902f1306202c3078575122e3cdc28081890b163e9c3348f5780c6222a79bc377208a3e520c4c0270311019641983c906ee202c16d8d9f1422284c505892113be24a45f68f9b17960bec7ab819700c63cdc032879e9e6f0f241e5880b18a63cda84cc5df150d4246405892d143e424284bca931b3e202c5058bed106a42563aa8f4ea12700dc4854ffd9fe241e27fcc06b1e5107be79481ef1ff93e5681782db1ff23ca20c4c8d705b60094280858b00c63e54075818906a93fc67f88a94a1230d3c36c883680cb1c4c0324ca391aa012a032c6fd00c9285e3f68575194524c64988a16a11f301448c4cfd862e33f2846c57514a1422e25e844108f1422622285390949421e4dc898f20a9370e0d08dc2a10b2ffc2c450838df62a42840c8351a9e1d5458c497d8bee25f27ddc34f1f761fb283fc9770aa9187630f861d007d41f6692907b98ea353a83cca970bc6040283bc349106d41d65cd88e4a0e7277c3cf507188b22a32837c80b079230863ae88368e7f1cfc610506d88b23492835c455096541a63f6906793e62fb47695065875217d20fbc1fb03ee09fc15d50638cc2251a830c55520bf00a44bd4ffd85b60dd47fe4f8788b61c3c7c3505d97b60eac4be505b82ce10a27c0c12f1f0141660348588a0af3c1c3f650558912409634987d30b390c861909024a0a740b482788a720a31c4c40a504f86f62062819c9a31bc63d8c453502d86f2408e38a88169bf7263c4c18dfb1f4540864c1898f134a35248118fa2a02b07e40fb825905753fee190815908013fde38887a09fcf19940e586949f33110c2858478820304045324f7b891212ca79ccffb09653a1e31a81290c792f3e7438bce9c171544282879e979f1a2434287ab0d762d1c23b46db8c4a00fa240c48120310a260ab8636829f19645904101808a2a6204bc92105f501160228a8a80cb22bc485837705b62f3a022ca49008a0ddc0a7880b05b6025c0808065150e367c505892917da0d4441c8c3f106e04bc16d8a0b12520d3c14483511422248401b88ad169e242c46d86db0af23f1c07581971ff9139634286890d7e11da032c0651c65089e18d8cfc80cb21c403284e5150e2a4c16d83771b3e28444908a0b1252260c30383c90796202c81788b711ae3fdc031806b01d60d5470582271f8e222c48b84370b09382e6cf83cb00d6181c1e488ad11c228544d283c3206531ae63582fa80cb01947058d9f142a26944058a0b17da20d416d8377142224844b18983150e3ce4012806b05fe07c40cb81a11f323dec7d5902e9ef7260c4a78fc7122e3dec2c54f99901640b42c38fc7205d3ce640583c307920f2c7d94e0b9b3e28544d28a0b17da382c5084f37a05e3e547d388869c170ddc16d892105f6202c1e183c907964082032c3c907960ddc40582db063601946cf8a11141624844948bed17960bec7ab8835032e01a45738d4f0eb63e548174bcf97962f3c80a4101808a0ddc40582db0b02040479c86091c663f9c7058f991b3e2844505892112520bec79b83509fcf202c16d831b00ca3f9a79cc581101638cc79c88389bc31da42438de118ed41362398596a03315ec2ce4101829e406408041ef83de1e92822c2b10e2a1e82800c7130f3d139618d880b05b6) (ReplayFast.packedGroup 6 0x91c37850858f9a19c25f3c381034242bc5088be7210939f65fc89ab1cf949b60048088a4d70cbc2e080811d3139a600a80631cd149a61ff840305020ae2933c32500ce48f43e7899ea4cb197c0be867297132e240e852638df61e8290cc65b243149863b58ebf0516492292fc54b0eb642f21c6c505071949761b5925b998220624a9c953122949664d586709be326e46f84e7d9cfa161292bcd91106d49566c18df2a4a7433486384dca4a3116c6e4524f8a0618f2926c25b0571403e303900ea497228c00b52498cb21a52923ccb91d7d491619187eca4871c444534eab8e9e3aac6ab5241844608840c681c4851b0a345a7523f907204c42cf523d870a206222ac4550b0948ee07280e300a602228d4c2ad235148e638a82b30f4148de2ba8dc8a46b1a0c344820d0da948ce22c8dc8a46346e41ff522f87061c545064f198a5e3c6261bcc9517da30da916c1b5061d48ae3868cf4a453287c50e8983183a47dc2c24cb5889232d2913c807244b0dc440b5223810e0c3a910c38307f9487e291852f0f3d48763a78dc6a4372fbc6ee52198df6351290bc25d07f922fe45588a7111625ac45f52158fd62e9433a521381f60d9a908c7030ce5483e0f18218a41b379c4fa520b820e417e82f8556a41325e42ab4cfb8e1a33ea6f5c6fd1bd5481e50889b90d2548164dd8a211be93d0e2ba8f42a407078c10e52019c3a276c60e8daca3ff154c22c879f216219c267ccd69106d33ce22c8cf30ce21f3c67c51fd934a35aa8fdc05b133d410616e9040a27732545f6913b0eb647e63e78834a3ef112465a8814a3eb038c0728053014d47ce26e90c709bd47c625684450ddd47be01b88f703a147b6396846b0dde150422351eb86e22a028f4c2d10f85479e1ce8360a3cb1bec36e51e3823a33a40058086a3c3091c37a51d9861a0c2408d91d8a3bf0c248eec399073600c28edc30d06121a14343811b0a32476613b8030a3af180c41a859d0a5a124a8eac2450f121bc28e9c24506c20a8c3784c21850230828e8c36306d2047c1348030a04b2f2464a9024a39f0cc4199801ca39b0b7c5b351cb8b9e472600e84d8a38f0cb47b88d1114c9471615a87ed17ca1e828e1c4b1153117de28d811f006117d62fb85f5189a47061cf882888af1c5c22b51bd90e246f421391bf82be00c28dec871059e109249bc377070e0f3449b88a68a933d8c31a86370a9204245b151bb90d60b443e551b9906e30fc8af8283169d46de24d800ea36b314460e8bf9063233fc1c0918f1fd21f444028c1522d63c241308b650a0a46ce01489d10e3546c63f68ba51a4931ee035828918f635228d7c551232146b63a68a76a357133467451a985662d8a742c1a31d09406621890189f9301a40ac918101723f244518018a34f047c0898364a1cf439c6a451a596ba3b0a6edc74d1e89348633084891a42376a8d1c5c101b9468613782d6a33f0c646054945864a2512088c11101f946761288278a337099c124519984ce0c3a8cbc1150851465608c8172a13b148c84e51938c1a0f1c41e51918c0618d28c7c381103d2d9622d845316c946363b786a4917f2f6424684e9117d462632c9187230a3ed48c4518b8b4214ac2cf51859786264c8c251899ece2d3c0fa825d16e93ed60e68fb50d29461e0cf918583322d9a8c1c5750b1206848c0845305fa0c043ea82df222e19cc4458263115546060cd82dd05f945fe2ba8c0380d2300a8bec6c71001315e62b8bcaa2f71e14885455980263e442ac84b4a10b205c3e686729d0b32841c38c14980711646019084991f151c74243cf991e0f3a8bcc48908b23daa8b4c01322d145de1b682db124545d63058c76a2e7263c7e85171884e108c3de8876a10b068484287d5178945be3af8ddca2db113432e867481670564059516b8f9e37228b4c4830969459e0a88b62a2cb0ab477a5163878e2d8a8b0c5430ddd457e09381291071457615a83811c85456e4038816a2b30b7c4a35157900a20628aac135192145461459150a2a706140be82f8921b24340e8515184fe0ff28a7c805141915662908558a29b18f42918556a1e711648798d0ca2970e741875063900a418a7aac37d1ea945261be82f9228f09641fe514586fe055c62351438b6a165a8a0c52b0d2544fe15183e6a27b09141ed83689e130dfc7844c478fde311c1ff513b8c1612142ce51398e9e377289bc453111544d6443909e924b0e0403482fb124a24846028a110b0e1f3c67f498780d2261c688513390e21b1440051319f8e2d3a897c7651165408e1c390229ab335642d0438d871a44b64488934a257127c26c4cd190d63342202c30d080a0c3a894c43309cd449e3028ffea24b224449a838aa0a7201c829512391ce2d6a890c39106c13e861e08fa0a23f202c1e58e8097470c7c5d14c718eb631c288ec40102120ff288dc5011aa5446688b83ff020e352288bc10b1a9144564fe89a513f6277c3d283f50c79444e3ad8607106944460cd8fc68b17182c2c5510f86ee2832886ccc1102d442e12286f09b8f202c6e35109900633fa883c31d0342196c6a1510582de10aa881c1a11a854406046814d01b525160ac83ff128631244a250ff9ee623a40d250fd8cba197c44150858342421287dc9df0f41421622c8bc505fa1f4c84250f9930e163287bc03b094d43d640187551c85)))) (q (q (q (ReplayFast.packedGroup 6 0xc8c7ac53a7876a13629d2c06914554e8e6e186fb216524c61bb90ad12620d429d0c3771ce94e7e0cd8882810b165c5028084a73b0b1410c539b979a28ea9ccc4f50ddd4e5e1c083fea72b256c4554fdf852a1f1a038c883089601c20a9c1531fbd4e4e3c28783007d4e463e487c104e20b4a9c7c8ed11554e363bb885f10a54e2e27a9330a7130ad4721538786e22ada622cc451ff5312e00e84dc85af088410f826d05ad02d619380130fe6312c05a4bdd864e004c5ee538584da0b529c1c53309494e0660f88fea6ff06f48ec8688a6fb0b1c3e2537b8aea2602897c51b10ce44bc214842502320ce4018826b06ca178c723512f8a3609c4018811306c541ae19b8425084e0b2c08c80309e8b1d9c8974d7ba23641aa6acc75f1e890fde2ba8d590fd50fce03e830a87db180c40183f310320fb43f789f313fa2fb44d28d7b18bd0fb630183ed07ee36c462f43f39006180c5088a0b142a31245f689a50fde317c1f98636a6f31ef43d88278a6ef200c9baca1119fd4dce1cf8e8aa6e328ac1928a82a6df28f41928abe849b09a41264743874e0c2441482750a361d0a9b6c1af0d0d4dae3af8dd11a5d3fee15a8ffaa6d306b418453678efa00fa9b2c243007d4d8e3308b48a69b19849a64fbb87863eea6bcc395072600c21d0c3a1073e00c2434c3091af20c3a2fac8690be9275e41b8c3f13ad485e1319216a28f097c8a353618a8600fa9afc313061a3c029aec7730eea00fa9adc773007d4d661319124a6af0be417e867502161414455535583462f0c13182f8a6a71c943794ed794162fb41f58ed715314d462f5934f8bce00c29a6c2db06322d225dec0811779484632d9210a69709cc0e25349a19220a413a830e9c4b38943a25347837642dc343851923b115be32b85130add2ef686a830d177a09cc9a2c11f076d4d0e13b827506214d0603e832b06154cfe3f589fd134a27cc5f689f5183a180c2ba8df510063a0c31b8d051f5620e48af828f1ed14cf631a828920bd4cee39886f0a6730e7c5c2533782264b122f9c7eb1529050e0a481428be317c42f98030a66b20f46b49248a6672cb44018b2ea6631bd4377829d04913fde1598ff6a65f2134377532d85360922995c5ed0bde43247465329823a0c2a993c8671e454c9623986830d0e281428d8275006147e64dd8a21137a252c3aa860323f2341a991c6031b8145f619b887122f94c86277931f8bca00c2962c13f25894c7622c84b2a63708fc37853198ebe29da956c6c925594b7e0a492dea62f317462f48e9834a074447888e8a62b05bc32b531389aa1364988c01b0ba14c3e36487caa61b089413c530b85861f1a984c3d925694c1e04f800ea60b28444c18d52a607051402c53018df2151c3e052558c062e542ba8803143e28745118983131e30744d28d531a9216746f988192322116c085848f0e32417a929c7c90f86151c37c92550c690846929821100394bfe19d8e98a5fb14c481352fb8dda17726f6c5751bd94be604c800ea5ef059c01f4d8f9006363a97ac10114cd4bce2588a78a5e31f0c977c26505a51926324816d1d221f1a6fdcdfb0c6d4bb66e38c9f244d4bae0eb821e9c0b116470252e9900a36346fb52e78a7e316a972c27306c11696306883902621692971c48925c31d7c70252df8c2e00fa96ed22725b7327c8214ec98cb63b2296cc6c50ad617148998339066e007486684dd0882339a96bc45925ab122470252d38a1a13da968c57521c62052967caa50342292a4f5c9eb14914b360a283dea597177408980fca59300ac2fe52c795561c3455252c580ae03f26e5c4591b954b0e32c8670a35b29e48d68a74a583258c2594b698aee066c5b452bf8a2617f295ec5310a1215c295dc3b50bba044c28b85fc912b056444a8d0e816701a418b80b282ef05d40bb81150036038279cc575091211642a98f391a0d4ae625692b789b61374288847aa56b0f5c01f52b3852a0882958c44909b54abe00d8222a55b006c11051ed924a28d285ad0af14b13c6e3e98f1a926f0e0449b4ff185ce3fc2032c1e500c93bfe37d90b49d970fac77f4dbf905636fa022c2e7008935861918d609a7f1b5c765478f8e0e34fa3c6c78d007a1e3a80dc803203524de1c489369fe307947f8406590560192619c80b186537ae4028dea9b7f0b9c6df4bcf8e462f3a022c82b00893cd64048f3489d713ac8f65103863a440a8f2c65b23c9410e4059042a2ef0c548bb4925862e24927aac3151ea949ee403904ea0e71cdc839502d900e40b229dc5430a7534e63308d38a15b201c93d4433886642b2955c7db1531064614c8190a337063c8cd40a180ae0282954c44909a94a9e26d853309bd4a9603b8058a5431fcc4fa8bf9183a4a82951caeb166a3f4457d52a190321f3c2c2529f8f9a20d294ec9f317da4a1a94dc009036a386294cc603091212cc812895ea52f121c5a74b7782a22dda94ac8190c6e098c949d15f0a914a465fc8d5280bb017417e528f8e122d8a946c3190702305467f528b9cf21e7a944c99b06c14a1e3018d4ea50b16f426f5283988637ca887c807221d4a063038c76a4ff020493ec32f061949ee1bb8816a4f306ec93bc329061107760c681dc99e71964679512d831e07021c7d12d071d316662c84d68917122c34952759c760052939c5c109ad49c602d8310a4df) (ReplayFast.packedGroup 6 0x29ac538920114ed538e0808ab0a9c30db45d154df957e45bc55e54dd807a0f7a234c5ff089218bc00785430a6a119423480310fba1fd47d390b0a9b350242ff94d8a9b70ef4a6cc449298d535e9678a66a9ab2aa45528aa115462aac301907ca6334c6453a52e396262c945988ad715f22c7438192e2a9a701ec00754d193f6284c3f592271585441e0808aa9154a2abc5568a4b14ce1c0c88354cf964e4f6e3af8b1e926352f45328e0d1686533c9ed8a071261533e5548aa5155a46c455554cd865e0c2aa65c4c90a2215b2a40c1c304f151865f68c9510721f3c4048ad328c22c625a1cb431529513ea049481296620e450f8c490fda513aa08cb15164e196ca0854c98bfe531ea208839143e28746248c1d0fd62c4c5928df71661531643587c6a9872ccc66694bea9835304405880915515306558880d165152fe58b8b291a4a2cbaa3ec05528f952f676e8aaf101a2c9aa01cae916622be42ba94029a472c545938d23165952ee5038816a9732c5c5768adb166a2c8476a8cf2a96f12c459554b599725232a59cecd166952c65578a7d158a278453054af8992144423e54ada42a2a32a55c1952429527e33f949ea9532aec1c08a72a94f06c413c54a595b22c9c58f8afb234a2cb2a51c6fd2159526650394991629528640b8aa506ee29caa4fc29f293b09040c9549b8bfe50247048a99151a20e450f89ad0ce2281ca4ccb270df62cb2a4bca95292b4dc43f654939c1227d44f989ab17da19d4a1e883ca87f2cd4a1f9492a90b2c5c59493ef16653bfe58d8b191dfe2af2a04d4092909524e5319245158d52460808f031559523e50d880b155d523641c883728421d54a115059a7b22fe4628948d15d24164520548d9c1a3c1c17d8a2b00d22a1aa45caad153e2e8c516548985460a6c3785487a90e2a6441c8a1f18923c0c52f8aad00ca29eaa43ca1b290b513459a548390ea1f1aa21d443166552064d48b9b17da27ec41c87ed16653fee5248ffb145551fea3c810115622a9455384b1155551f608780fca8371ae43608101153a2ac45508aa715522a8ca0d8aaaa8f729d45378a7114fe29e453591f928e951e60808aae9a632bf45908d3115b551de58a8b2d1a4a2c9a690c5531a4151d653a8a6f14ee3b0c535547381c2038c08a8088a8e3198434a4eb796022a9c55e8a751d6e28eaa37caab158229e45828bcd147d51b6543946b8aea2a22a34cae70aea2bdaa33cae50cc22b8aa32cae714f230a451f5417a82e2bf2a31caa10aea2a7aa30cd0715e9517e59a8b2726d62c7aa2ec7eb1649516e4d689b928ae5152a2cc03d00760f9aa2bce0928a151565878af1161a2b3ca29c4891a71514633a8d3f14ee068452d544f964a2c4c7648b30a89b200c4048b26a897103c20587c6a88f511c63a54498656435263acb2516262cc457c8b071012484463a8c5ea88f3bac3f989f317da20e43e6880328615116593916f163d510e5928b13163a2cc48b78c751a7d51065998b350fd650fe5d28ecca86f50f475f50139c1250dca1e921520262c92a1ecb0f0ebe2c32a1dcb331b922bb2a1cc7eb163950de41b8a1f135a3124a1ac6750fd62c4aa19d409106d50c690a8b14a85f2ccc90a8b16a85b0b4c43d87c6a67f0fb499f542b807a00ec187808721420f9a858d0b128394da61989368a83b2b64a0e8b2ca1633824503940925c242c48408a1f135a26e43388b0f15e22c347618acea8530cc418450b196162b6c5948b211d9a42c470e52e1940e2cbc58d8b2316222bdca0992e0a84b5084a129427966a2bec3018b08a84b2a64a1184b127eb4fd457854239602180c5795421965e2bdc3018b04a83f122457a541d966a2bec5938b09163e506e8fc8ec2a8332bdc86fcb2f16362c8ca09875f21bd505e5858adb15da227c5905415965e2c6c9b58b22a7bf4f7c51054139636122456a5411965a2cd457d8b27162a2c2437d8671281f31d49434e099c122c3c3308b0ca81b19c4546540b83c2064aa02d40515f9502640188051651501e16586d4a807500c595529da53a1faaa02cd5315d9500e5928deb15d150060c986c303c14fee5978af7160a180c9fd53ff95f2180c58353fd859609e29fdcb2f16462c44999865b107231d433853f993522e6c5f689fb0fd62c9489c8b32a7ef2c9c90c8b14a7eb180c57f53f3973627ec2f953f186120c3c1978086a7df196c90a53ed965a2cd4593907d16294fae5708aed15ca41f457353e995fe2c0c8d88b06a7cf37246f58b24a7cb2bc457b8d2515e94f8e53a8a6f14f629e453b91a514d54f864fd93df93be4f765428a9315222a3c70e8a8aa7b74f5c59853d993ea17ca9ebcb2d158a2c9c58a831923614f5637c8814a7a718a401f53d180624f3e2778edea79b1bc43938e9127974774861413f827e015c05350ab8df6196c8554967891215d4259896712314f2643a9314a7634ec492453c78d7631ba9e2c1bb06520c429e1c1cd0ec61a527cac1cb1f294f063868d44a77f0b443598220a77b11644d58bf91a522da65e28fe90b1a2da42c253bb875a1cf441453b98f8e1f0414882650d7a0b4a9dbc46309b2142422343f380622efc1f953b5835a4baa9d9c31918854ec65f487f099a715ac66953af8d7a4d1a9d6c2e311cd32d64ef89650f3e32d425953ab836e0c429d4c09d007d450e04091429eb3)) (q (ReplayFast.packedGroup 6 0x5546a8195398202547654f94631b91539ea60887f178e539ca468a1f144a312444e9057155a297c595935f95863cfc53d4d238a2e0f84691811d0bfa1034a898bbf06111036206840f0cad348e1f084052a25311654f8aed1b7e29b2498c51709ca24c45c285e30bde4164622952f07be51f401e8d22a0b3216c6724c45aa5e0ef4224817507be00f414d82951c0e09e42ee836b2192039c9628a6501ba3834a4590590f9e0d4449593d8981b30346a949e79b922b9c56f8a5114662ad41928c449263145c27287e313ce17949af8930a62b218498a535faa5e51f42ee8e07007a0f7c430865702de10342038309011524c628b87e313ce1794018952f297a112454b951d07be218432b840d080e0c4454a935f1e0652ac4fa8bf912615476a5e829b052a0f5c13c836b076652ac189830ca957404440c49e7a97a145c22485fd2806047408f8a970fd627d45fc8c1d10320c3c498ca891aa629941bb8a9e825704ac49885d72a3a05241f48149171524c6498812b295654e42ca84652aa2556c9a889e7007600e40a281412aa63e9434d8792aabb08f4758803eaab71b1435887e6aab304045405551825652aca9c84650b2a132428b908b2ab20f641eb8b792aa155669a89555909a55524a2d559155e2c245628b3114fa290c1b68944aab355645518a9b145a2ab45338381128955664039557103230749ec555786ee0dc453455559f4a4cbca4485db259a554e02c800eaaa33a7c01f554f900e196467d554d9e0e2824561554b900e2a02a6dcaa511fe2aeaa55c517295524c63f1812b126205242eb951d07d124c60958517211624c426685b1028a279ea4483e89263145c23e8f990bd6163caa1412b8256177c49889e70292524c3ef94daaa932efc18554db93ce17fc498812b0bd252f4a6d5537a9324fb440a8a11141626b45f68839296553561f2887b1fbf0a8c7ef49e79262279ca9783e8a9573e64a9b847893cf00f4703953713cd511e4388fa693cf04ac2ef803d2996381c01c8517211617ac2c789312a8a4d442f4844908f2511c36286cb0d6a1fec2ee80fd13ce51faa23c29b054600e4a5e83bd28820f84a558e090d621adca4c94d50bba4fec08080fd2a2e2efca2489e7032a0c4ca239547a7f24fa430193e4a9570ef4a9f86b11f4e510c546840929564de2aa2d5430b62381c0a29484aa8716c496285dc9263213c49895418016110ca9a4931825654bc9a885e90a2e112423c84c9126254cc3ed94bd07be54f4a9f87e11c1154fea1a8cbf2a5b5264a96553d90be1df47d3553b8fd627d460e881916122b144a28a42aa6700fca97c03b0282348e70385dc926304ac2c784c9099e4d442f485950bd6177c224803d00720a8c14f829b052a0f5c70381750bba039c07e805701ba52f41de88450fc21f6c3e38e090d9e24c40db827904320dac1898d23286b2c4c5988cfb1655348ea4c9495141a27d44d58d228257145c22483b519ce002ca95812b0bc617740a4884f286a530e3ef94938c5e521601e83e8a86b213c0a483e90bc62e142ff8149007a18bc3f28e09052a0a6ca6083bd07c2302413c8195290a524c41c8a1f135a50d2a08cae11dff48dc5894ca593622e6c60289fb140f1fac5748d5315f104ae28b847d099e133467394af076a0ef422494bd2a5e54e40a4812b007e532430b86250d8a1ad4a089499286d04ae2ff94bd077a04ac36286b5153238245038b2d1a46329458f4a07a93252f4a9941e994b23bfc586412b8bfe0ef40958b15164e2cd459893ed0cb61ac43648b1f14c24daca2781e9242904ae14a82a3007a05242ff83bd140e18bc32087c72932205409594c2940f17fc1de86150fca17f408e8119286e510ca278a0706261b240728eeaaa730ed46739537801654d6a9585dcaa670ef4a1bce09286d54c65758afb246e2cc2a1bc8151422282c4d68bed296619c4a1b552f801654ac42785dcaa5b26ac60e88151a4554ae089814101f954a642686f0aa4f119c0075525a3ba0c3aa91c1490a7600faa5bcb1316662cc4a5b8b1caa4326b433a8a8caa3f2c4c9f98674aa3b0a8c377551b9ad245baa51caad164a2cc459594a314f554665948adb165e2c848d28afca7431d3c9d0510f95622cd45318a7f29e20c748875517977e35f2a7acad314b62c6457a94f5147942468b78aa705b60ddc84890acaa27544c54c54fda8d215d4a7e551596522cd456d8b2f16424804585551394ca54466df8a80aa1f3c0ca81550da97a27d44f98c1d17da20e45588b3514fe53c485654f7964a53dc5985509aa122cd26acc5751ab1542e83387eaaa132ca45998cf7165d541e2b985449fc33f8453f450b8a16110c23b5505966a2c7c5988b2d14fa290c18f8bf4aa072ab45998dbf14f54e864fa89f3183a2fb441b8ab116522cbc9d08a7eaa032abc59a8dbf14f953fe5508dbf14dd53f637e8af4a9f72ca456d8b2f15fa2c8424485750cc21d344c854f9979a290aa7bcad7160e2c749008b2aa9eb12247b554f396662c9456b8af9163a45bc2448d691a7153c659486fd165d53be9f08a96a9db2adc5598abd1d862b02a75c2db06da0d42a74cae9155a2c9457c8b1d14f60b6c2ba86611e2e45baa73caed15622ca45638afd164229fc59982db063219846a054e5a8f2538ca728dbf15522a745538aab24022a8aa72ca7914ea) (ReplayFast.packedGroup 6 0x53454b915d1e023c0c4fa89ff183a2274aa29397157e36b4560515d964a297c58e8b2b158629ec40286fd0e9a45725f9c3d523ba477c1878345108a279e065865687cb0f9467344058476003a1f2c3d507ba145c1de844907ca10145c2839f108a3f6a202c33f0bfa101408c91f4880b2a5ca0187eb13ce27d4a348c1d1b5a2a421f2c517274217f44228bc68257145c095867f07ca52245f9952329aa1b0427285df0b2a0f842029558aa470034a918930a9ab2fcc1f2948929aa177ca9a814907d153568d58bf307ca04aca448ce9097a1aac35d956d29a955ce91b94ffa9fe2bf2ab6c5d70dde150c3c951ab8b1e46aaa9acbf307ca04aca44867f077a54d423985950b1e17a41f0948507d2051420295590d5a1af425385b12ada4f6460e9573143e31243f594e7166155ceab88aaf1562286ca4655719b3e2a5aab7cdf5154155b653f8a7b291e52d2a9acce9235612f435594d587d20514a49c5b10fcd2fce1f288510fb62fca428c5d710a21bba5f9c3e5025619fc28b84490fc624c45f985df0bc633a48d584cf09921b0ca4494932a6a051409d83d9067e038ca6a8a96a9cf2ab46cf8a7aa9ab55347dc8a1129ce3c0ca8e94d52aab23fc55a5535a91255541ef5493a9260f7c5df840d0611524e09d88450cad2fce1f28931025652245f984730b2a163c2f4935129261f84a9a89452aab4cbc2799308928b0ef41ef92cd128a04ec06e821701bd54d61f29489077a1b5401087710dde1bc4279826529961f1c42f8945067e4b34070549387ca24c45f993510b2a04ac23985170fc2524c36a95332aa9524e09583e50cfe1dc4378909184d20c3a5f9c7e307ca04ac33f851719d246ac26786c30d762fcca44851721220f6482c85fd290f044c9afcb830bb942461de8449067e0f7c966813b01c655347dc894321222a7c5288ae7156a3cfc5365091aa9a3ee44a1946f29aa3c0c556935f14bd2fce42293a1265617f2498c00b09ea54d21f2c12b0cfe145c1de844912620524a43846708da55bc1f286b90d521b045f994930c2e17942f1803f00620a6c14a827921222efc1f054938292524aab3c86719c92fce0a486152ada2fcaa72ca6314fe089c5224bf38d821aa435c85fd023a047ca728311065a0f821f2d56f0256521c2368467001a24c40a4867f0a2e1124ab88bf32ace2e142f1862f007a0f941288ce51812104c13c5567a98205241de95730daa559ca79951907c20fa4a5a8329177e0a543208643085955d630b86410c7e3f7c01f557382920f84a4283e90c5e0a8c14a863f29052fceab794c10256521c2338931029217fc33f83bd0c4a185401f94cb05360a545f98b8504f220947ef90efa9462ccc56b8b2b160e43bc41c54a38fd627cc5f6883915b62c2c6b78b2e97e724c430a956f2ae204aca4384670bfe0ef4ab98bf30d7a528aab9c12b290e11b428b89310c2a17f408f811d0292189401f82a3299655c4ab784670cfe0c441f0832928961b52ab8d56f0256521c23689310cfe145c22486a70d5a1f94ab8910f0bc65542ab8c14907c252141f48bbf0c5e0a6c14a8279263d54365658aef15ea2bcc9008af6a9ab27d45fc94c39aa62a22a43c9310292521c2ef956f298655bca4385df12620524a49956f2ae2521c2ef85e90b2a04ac23989310bfe19fc28b83bd0c4a532ca6a86d507c254cca51d4a32a1a1faaa6ac149077a1af4a6a840517e555c6ab794870bbe24c40a487e5292555be4278930a90f24c40a4812b0cfe145c67484e50d561b0c35d884f290e55b65c283e107d233946048413053609e2a43c5ff077a521cab5d5410fcd55a6575857515f5550630a93a10bf924c6aa08930a1235404622956929fe354c4bf898317da2f2450894752aca4244554556996522bf459785751bd5506e572941b15d9559ea798cc12a3a5244ab2cd9f2a8b29e46d68a76a21f540c887951d29fe36fc91b8a6ca9cf2ab453d837721f1423e5748aad164a2be458e8a7b0aea354c33082db211d43e65748aad14be290453d806906360b6c87c54ab9422282c6248bed0fd620dc599549195d648dc57d541ba2de2b8a9d0c11d023e0c3a498c12b0cfe24c42ef84730bd616542c794ab29ce4e8435483e1290a1014253954528354e862f485df297a163c2ca85eb08e6145c1de93a10daa0f84a9994a3290a129caa29490a90b00eca425491a96a54629d0c5e90bbe52f42ca867f077a1ab41f08405020252445548aaf15564e8455854e7a95624c42f485950256177c33f83bd0d7a1a9c35c8bf3080a0f825f9d4bd02022aa45538aad14962ac4533875f063a2fcaa55c93129561f8c3ed87e126a217a42ca812b08e6177c33f85170daa539ca9994a32ac355843f555639b5a2aa2a51cb2516622c1c56b8b1d1656528c7208e1caac327ec4ef89bb27ba557aa3ad47514f1557e5938ad915f62c7c7618b2caa672efc9e254e7aa5e52f41de83df05360a5413c836b07660c34197953b152952ae09589312a5e17a4a5e93510b2a17ac2ef867f0d7a1ae4a7394cb0f7e00f429883df0bba03f4202800904a209e41b58a951e0252ac54b54e7a6a2539c1eb953d2a65539ea9783df05460a5442287c69a471f8c2544931825619fc28b83bd089233a48d584e5099e12f426486ab0d861aec4988d230bc617bcaa294e719ca3024207955b8612))) (q (q (ReplayFast.packedGroup 6 0x1b6e1ed8b8a8b5b0304221812b0b5a4d44a5180c10b5a11949a885e90882110c09584492a5e50c463a86d3059a52d43f3935107260f441de85e91c12502436d85dd06be09e40ca9013285d52d62d6935101821194224812b088611042ef85e92a5e50c4a564c758b5a17a4224812b0182110c22085df26a21194a979431281200341de86b3295a0f441c982cf007e1de43f2944129b2531c2ee854506be151c13c8195038631d4a2487eb13f625947c893ef27e93e4652d8ad31f2228f2a56c87b18360f9aa18c3db07aa0f9401f87bf0a6a1f842ee86d31c120d7c1ad8279032a06dca8f89e7a862548490a8a1115764a3453945ad8182110c09585ad170a279ca51c23f0de9279e2d6812b170a145c23e86b1295e03042208443089254bc670839f07ca0f9c14d829504f2065454a8e09295916b628b847d0d6204ac0608443088252bc1f286c9099a11242d692bb0bba17941af803116da279aa4fcaed181a2bf29add37904f23f7c3d790f78a8a00fa4f3c35b06be279c9e495610fcd279e1de94430fce50fc70483bd2a6a2a3414a8279032a19d44d48b9b17da27ec50994df152e49146fb8a5a8b5b04ac0608443088252bc1f284490292133ca44935b168d133e1de940929910f961ed83dd007e18ac3be8544818304ac28b83bd23560f942ef85950bd24d4426789e71b2a21dca51867f08e61ab491d9525281252d42d690f707a60e4c165827906be08ec0f1950901820cd4a82949f164a2c74595875f295636b2060c42d0432465406092a5001d527e18993e10fd916b60958517007a527c00780fb00b216b46d454b5a8124f5ca5a9508a9470f94267851713ce3654095844908f21adc9a885e9077a48eca22d40929324fa67048a992a5a50dc50e94449fcb200c54b4da5962e2cbc6d28b349b2b1af4364847893cf0f942f485df099e16540958517077a279cac183d107a63f9433f84732a4a1b543f293e928125424a518b2515ae2cac57c8b0716621d3c37e8d94a9473c0ca5189f328422fb441b874f2a8f2bd43018b029fcb133c095958307ca4d441c983d307a2279c2f485950bbe0ef422486cf0fca3f949f4cea1007d3f96a0494992a6e5104a9f93fb2a8e3f947808f0327d227d430189ab27c9551e18583132a8d560e4f384cf07ca4d442ef812b0a2e560c23986d50fca5614ac3958987ce54be0a4952eab0f00f401c949f0c5e36a400755838a2e04ac1f2859526a2133c2ef85e913ce4f641de84490d9e1f94ac19585847e1a6c3785583a8125104a4c8a652a6e54fc9fd8b4327d2180c7e0cfc115e154dea049536a9035024a9f49e787ca17a42ef84cf26a2094c2ca812b0a2e0ef44f3867f0d4e5494a408393059e09e411f940915322a54aaecf0313ea27cc60e8bed152e20dc41c8c3f102a206498c8389152245bca9d8609160154ee384876716c552061f285e913ce1a9c23985df099e46ac43d8c1b0fce43dea9a90f707cd306e01e94cb1fbd279e1f285e9099e4d442ca812b0a2e0ef422484790d6254ec1e883d307260b3c60d8a9713ce08fcaae948093cf279ca21557d93ea26aca2b5561814216c2a9dc51708f21ac4264908b099e0f942f485df235621ec7ef87e72a6b0f9c0a281490b614f668ee8c1baa4a099c0d8957e899f0f942f485df0256145c1ed83dd099e11cc60d86ad0d7a15cc3f184a92b0255849ebcb2515ae2c745958af9166236b46cb8ec298370f94267847318361f8436a4c1b87ca04ac9a8956b025646ac1f283dd099e11cc01085df07aa17ac0ba85950a2e19fca92833f01ca1f8c2f4935127ae2c945618a7b16624f641c08c1aa7af1a9c2248f0313f62594a7a8a9702560f6c35381e10cfe0f541de88052a760dac9eb884f29961efc298957904f14f5e1ea8845109a4ee40c9957e899f0f942ef812b07aa17ac1ee817507b64d442f485950a2e11248458479099e13243f193d704e6099ca9a95852b0655f2ac2c26704e606dcac255358d9254d4ac2c30b06ce0d1409f91a2a7af54949eb55838d6e4964ac0c03f1d3f18ac3c38e9eaaff2dec1b355358d621b2454b9535047e1dc4abdcb830de54f5e1ee83d507b655ecabe86b724b208fc5bc86f0a4b329945a18e092a7e4964592880516614966a4c93d70fda20144fa9259161d55f63f086ceaaf71ac43648a972a6a55ae11f87710de154d654a89e78fd627d44d5945715190f968d5812b0a2e11246738ce90cfe133c25e84c90d561b0c35d83e52a6a179401889e72477522411f86f122bb1bd4279879293cf178c2f283bd2812279c54a8a971e0645744fa89f317f230745f69545102a506ca7888390bfe1034ab5816f247555ae9d2858c93cf178c8ee91df2ad60c3c206887913ce0d12a9ac44917e654d2abbd1e1001d54d6a9a94892ada55dc27986f52af30d7c2ee5577a9121f9c2d88145007d54d61de8a951e0627cc5f6941b1b921f3c54c9529906e548e54894d58ebe2a3a9afc81526732a4437e8a92a2bb457478189f513e630745f69545102a33fca6f94f097e7145c9d091df0bfa2f1c207887e90a32e141cf8fda87cb339c67486bb0d861aac26484cf0cfe46ac09585170fc60f9442885e5006208fca94485187b60f5416c885117e62e1499c823f04f12fce1ee83db0bfa03cc9af43e58a2e0f9430c85e307aa0ef45f988450cae) (ReplayFast.packedGroup 6 0x304a6487ab085210941959194a993145c67393510b2a54d427994c90de154d677e86f323362f025d2c101155a2a9452594d714ce2a9c18e8ba4aa3f0ddc532550d80a6003aa6cd3650de153464f5944f0892145c673859526a2365c23c8d9509921ac4a6c80392a1a547c2ed86ed29a25484007805913ca02641a255218362502aa8fd51f001e03dc2ee814700b1547e11e86f4aa1b21eca82ca010f8d536643d935d0f8e0994161957aa96703b407b94b29a6f2b1c55b8ab9291e34daa68c101155a2a94a6b8aa71e0e2e963f68ba517c1532611c803ea96752cc01854b59f321b4c3b786ee93d72a5ca2785170fc21dc467393511b2a165422486f104ce09a41878a951e023c0c4fa89ab18a227ac55294d717c22a9aa59cfa5001d52b6a3e830ea9372bec58f8d0715b151d67068a64a8cb2bd4581935b18bd513e877943ea88b5304a2787ed26b6501c4fa89f313562fb469f93db106935a66b4883ea88727d44d5942a96872d0c532543f88924fcaa18d4310fd950de58b8b29166a52cc5a58df6a7e72a5c9f9942aa86327d44d58a9728572a345488ee91d8d501e55283c315754fee52c8aa71fe229d29fcc51708f14f7e55783c315894dd65568ac30786510a9adcaa907862afa950c1a114f943be2f48ce69f230b243e34d978bbe339a267c9ad189234fca2e4469a5422b921f2c7031a7e2e6c4fd94d10fd62ab21adcb1515b22c7c5988afb09124dc470d412ba9b620646fb8e16818311241de8517025603041f2844308823eb4a9784690cfe119c23686b90d521f6c3c684cf00560d6c01f83e71cca0e4c2fe94090c2e17742a2835f0a8e09e415387df153230e660d88371ad230e260dcc1b0eaa1d3c58c4c39906e28844ef87a516362b5457b8c8b1645306e58d875f16452fcea3a8d972a890d6e1de936106d60d6c1cf85dd281217fc54b881914162fb441c8a98899f0ef45c28031281203cc08e85e50bba5494a8a85ff1072287c50e8983183a2a2c54b954519fe133c1e8803f0c4a2a1c6a9950c899f288c4d28a931ad62aca234c12b07ca3eb406083bd0892133c2ef85e908ca11a4a4c87db28121f74a1b87df283911a609580c107ca133c9a885950bbe3eb4a97800d0d8e1f6c5f983e7072611a40e185ad865a0c2a234c4cf26a204ac06083e51f5a54bc22184410fb6177c5f983e70fbe17a42f5800d001611a42d64bf38fea306a267c12b07ca3eb422180c10a2e112423e86c50d6a1f6c26783bd0f165112423c6170a891e2e1cf87f51051133e1de8b85006203cca4d85dc87cb03040958517042a0f94267867f0d5213949a887db2475133e1f2851701820854095908b08f611e49a884c90d6a133c91d46db98fa003a267c3db07ba56021f2c517018208541de83e50cfe1aa435f84e50bbe17a43ed94090fbe507454c93df29190f9628b80c1042a112423d84790bd21ad43ed9499077a5024a1b8a96842b1ae43628478818304ac28b83bd0892030422184411f5a54bc267867f08ce11b410a8b850bc60e7c7ed9361007e0f942b986db17e621fc209827906be17742ff86250fce43bc356878b16662024592478b8f9e3c046e4949f10122b9236dc6db108e15121f2c0c102563eb4a9784cf0cfe08545c2839f26c2338469d83e6842b0304267846d08ce19fc0958fad2a5e1104221851708920f943c585e500620854a04935b28061f9c00580a70bca00c41de86ad004230e49b0803f07ce185c9ba85dd0a8e19341af82792856102ca398f90a6eb185ca18536185360a5413c4c39877a0d6c8ee85dd1e023c0c2ff8c39293d3e467808f03293e27d44fd89f317f225945f688371f221d3ca328af6a6b718542ee835f06b609e414a87e5280e0f9a10ac5e500160f6c1ea86db007e17741af835b04f21f8416c8215109a1f8c9f88545014e4f8c044864d0ca603749eb949513ea27ec6248c1d1376557c9ad87cf100a2b946828a3ca6b74dd440a8abf20271bf4560478b877a17f407985dd0bfe1b6ca0490ee87cb133c33f812b01823eb4a9784410886145c1f285e5006255d42d6c5dd06be0d6c13c87bf26b50f9626786a70a2e04ac060844308823eb4a97846d07ca502435e84670cfe0ef42fe80f3023a1774a9285ff295a2a641e88839007e287c3128c491e0653ca1f2c3db07ca00fc29a85630bba044c2fe44cf825603047d6952f0882110c28b83bd089216b426785df0bd21194a4c85730d9a1e2c3f294092a6e51049fd942f27f21fac9f289f50c0630746f98b089f5b110c37a9489168e0d7c2ee814926c1133ea5785ad01821104221812b089254bc2678b850bc6404ca1f878d27d23eb41e8803f0c4a15127d6cb85073e178c7d6543f8fc64fa665293e915c22b9c6928ae4a0271e2c3f290130bfe4fac9f4cca527ca504491b8b251a4a2caa809c78b073e50fc7d6c87f10511e2e1ed803f0c561e2c2a244cf82560304a97851708fa52bc2d6844108860ef42249499099e4aec2f28031202650249f490130bba0d6c1af86b70fca3eb4a1fc3d1286b00fca18c69b0a893eb6a04942f077a2a641f3829504f206547d6542f96262c9432d94349f5b5264a178fad194a19e2a17d40917e250fa809c3db007e21342a24eff95c23bfc5784c758ce22e6c4d58a1313b61e845968df716452e2ea4c8ca527ca19c4a0844cf899e)) (q (ReplayFast.packedGroup 6 0x3dee54c948f061e49f41349495189253bc5088a1f0de235743a5958c90f31fac43c89f513f654cc60e89651b9a286c40c954f2b822a84ab88a6e90f31fac4fa89fb183a25944dd8dcd2b5a0c3cb104053a356145c33f8449097a11cc3618f7b10f258a4aa08bbf2ae616c408e8053061202f40435629aa023c0c4fa8c1d1502367cb13d5cf14fd55ce28b8bc090f3132425e91ab0a2e21e4b1295412ae616c408e80530bfa021c05d8656ac4b3c1c3f689f5183a5404b10ca1b1032555c5588a6722122a6aab9c4c9097a46ac28b95410b624e8418685fd068a030c32b4f7ba9223deca8e9381260a4f9e5e0805b0fd627d45fc858d150d4e069c087eaa60b2ad491b8ab69ef755cc62241eb952a030423c930527ce11cc3f193510b2a145c33f84491ef61af43f581eb13ea27ec60e89bb2c3a1d2c3b896212b5a588e58f8afb15b2322c5935621859e217c2148425178212d4b0fc1630685587642f8fa710a614d4a6544b58efe4d9a0f5ca970fd627ec4dd896513ea3074ad6830f2b021f344038a9d14962a9c5338a9b1542122494681eb0969560640c955714ce33fc54d4f7b818211e498293e708e61f8c2ca85170cfe112436a95812a661fac4fa89fb183a25944dd8dcd2a9e3decae095c39542367c53755c1ab820ddcae14f7ba9ce206440f8799100e2a745538f7b154156b61b5826929ce20643a586f11db9560644093510fd627d44fd8c1d12ca26ecb0d95811b9a56b4425c84b13d156b6429874b061e56b26e6cb1f15f62cb45848dcd15b156b6a7395572b5a299aac0c36b04d21bd42eb9580ac3752f4b0c955eab03214c3a58a9729cf20643e68807153a2a9c6448aa0a7cf145c33f84490bfa1f8c9f38b3115d22be46a9898314224e84a7353e7aa3a1faca4889f517f230746cf93a12b614c168d5851708f211242ef8ce90fc612f426486bb2c36177c5748af90aea2cac59885e50062186498288610cae059cac093e6a60b177c5748af916622ab4561930511fd586e2ef84492c295606a879580ac33206440a8e170dfa585e55588ff1581585654392371511584eaa58818ac231af4aac560f93e62fb4b06ce351501582e40590431f8a20d2b04cf670d2d581e548875f1b0d0c865548b2716062afc52d832114795816af08b32a7f71efc2154999a7f61d7c3308d391a5e20d4145852b026a22b44cc893b0c1e0f346448a4f1fe229aab01c75f17d23222b00ca9d07862acaaffd5fd28721fac5928d5995ae2ba46ac8af8abfb27d44f98bf917da20d4afd875f15e6354c57155fb95ea354c572446988d22c9aafccff114f557d641c95f526b557de5588b3316522cd45908a630cee29fc16d831d20c6302aafac75f2bbd57ce37e87a0882f0c3420b830ea4ef2efc93b55f186260c42aeeca8b2bba20d2af7cc1b189d57b651f86fd147957ae5558dbf14f157a65548dbf14ed578655695e129e5579e3f589f317da5796a918834abc71d7c548543b8cee50eaaf0c3c31585577e55383c3157957763018a88abb74ffc5995519aa322cca33bc67715d95766acc8834abaf37d454555d590f64ee4378556f9a6e371c557956f1545574e3c2803eaba3545c00755cf9b7e2992ae6cdc71501572e8b8821308515726a8f8a80ab8f08e4ae2c2c104f145862799160a83f2a8c3018aa09f8b3f145604f5196322b4c7a8941f0965570e54e8aa31b9a2a9aae0ca6b14e2373453a55bf803e0d0410c55bd95462c0455c8a7116064d36406934cab771fac4fd89652b422a4aadcc7a504ba1e7aadbc35506a20a1c11855b59b3e2a82ad9c4890d3156c65378d5314d956bea878030ab5b0e0454d55ab952a2a145498a8f1522469454455a98ee2214aad3ca950fd627ec4b295a1950a2a2c54485532b41569619f80daab472a146838a8eab432a147bd8a8eab3f354c543559d95c62b746838ac8a32f046c8cb559ba9b23c9caca8030ab2701a46625587884a10a419a8e46a917522c533538fa71e069223cd0ef08f1513e194830c88f3365c23c4da595c2513c575469b8dde0a7437a4679863e28aa23cc479089219e434d95870bfe564ca5b87eb13ea36944d5814f2b332a3c3aa8a929b4b27d44f989ab17da053ca478834829f2c5c0a78da4ab2f523c6275595aa1e00faac9c479287e19e434d86cd2b0e12f42648e9f19ce18b49a885d7007e3bf63c48efcab232bec5758a7d1852290aac7c1ab032556365578e351669562e8d180e1066a05d2ac3c4790cf21a6c36692bb08de11242ca93512332561c842ca9723321fac4fa89ab183a4212ac3c1b7061e0c345e0836b065e5254ac2c9f5183a2a5cac1c81f1032201c9635085aa9e27c4552870d210a48aaaa7caab1b3e29e2a87c78904721bc28cccaad16262cc458e954f16551a6e35b93f88cf350fc23c84490d9e339c2ca93510fc21b3c33c869b0de209a48cc4679aa1e540408089f5258e2a94a6b89ab0cf155ee2678a10a9435264a5e87eb13ea26ac60e94770ce25282abac1b706115116a229374aac32a34a9bc4b1152553462588ac0a9930c2c106830ea89f2b9c2588ae293d714f47034479a1de513c060844913d6534428b91ab19ce4d446cb908b08f2365416786b1174a2efca6495370f5610a409c813d292554de5d28fa5001e545ca9ac2670de1532628b8bbf19ce4d441678d97289e) (ReplayFast.packedGroup 6 0x571401843218642598a088d663297a0444a2d8a1f2be94f6e554963715493b266fb8a909ad32a34a268a9728b6287c41a8a912cfe4f6a088cb2715b22c7c57d93df0ebe35a464540ed977e0444187830901da0cac0434e399c722ab45988b2516264ffc561870325b938e63f58e3913ea27cc4d58bed28ca53a4a638ec927e9044608894aca9d3501c76493de9ab32c946ac8b1c93332fb464a95f515b62bf459086771a0d11a630d83eb0c2a18c42ff9095177e57dc2348aad29d257e452f4469abee1fac4fd89f313762fb464a8839133259ea1f2c3e51c2e11a2b31cab1166a598c1b88ac6a86342548b8d43122e1425643a8617212a10a2a18c31328622a52b48c2c50846081c152568fa97a579c5568b3125b62b0aafad5f510695a0635e86a7059210a43d59680ad1b29b40d08a50a0f72c945898b2b0df641eab45d689152159eeb3d8ad2ad132024a6a8c4ea0f72c945898b2b20f63b1ab43c8772b0d419e2ff84490cfe11b4356846b20ce477418483130fca54248349402a0cf2a6454a85ff20ce3c0ab42c3932b89594e573923715ed571611b95c4aca33c0c4fa89ab2ca62a4432d8ec72ca219d2b29d653161d5a0e01f968183be0a92b3fd3190ebe2c7c1c08abcacfb50f46c34b5f95a62d7cb3d53dbac6e4f6ab3dcae516322bd4b3cc5751a0d592e11b964b04f159dea918c4eaceb596441a8b2515ae2c7457c9673943e19844dc8c88ace30b14ae0566f90122a42b36caf1159e2c4458b945523f22bfab16cb1916522b4c57a8b031646306c8fc8c88a8bf5024a2f5415a81250549c490812c5a2a42b35c76316c559a616987c6accf055c93455c183aa0a926bace0920ae27d44d595c110122c3c53b8d7514b5570682b89f513563824b2c95c1263219d40d0966594b21d7c52d4f7b9c121fac4fa89fb13e627f44d589bb17da2694a2a88350ce234fc147871915ea2b4c7bd8b02acc72c5c59496371669514682b89f513563824ae0945125434a8433a5661951a2a5cb1b8a90acbf306c41a4f918efe217c7c8565d964a2cc4b1b8b12abff57fca1d4ee3a9963b8ab2dc23b2c9a0d840e483932c932a545a187ed13ea27ec6248c1d1376592460d8a8f28e22a42b24d409164229fc5948b352c9251c2b2ccf07189d595e4048c4ea96b1ac435994b4acab186c01f457b969e15f42bd56538fd627d44d58a8d27df4fbc76396518e064a8272bcd4f0e9e395ab27c69d001e593611d8192ab23370c5244d71aabe35c4ac8532395a62c8c9918b0297f753d45fd95fa9383201437e89c11ce931fe6e68c7f2abd592e10182a4a5434a84530563bac763bfab24d649165e591456356498e9e4ddc5605647916a1b7ab22c3811ce9590e0ac8a3aac83091c1b453e780a603049f385170b2a4d44729d1dd1ca65492b1fc39128914f9e02980c10a2e339c67491dd06c603ec9f3563d861e034c184560396622cd458f8afb164e2b643f586612c0558eea0494032a7e1fac32d89f517f257eab1ccea122f600fab1bcd3f1696349a234cb25157e296c1918468ab832c4c52b8abb287a5702771c03f293a3b8c14987c6ac6b49845b1563380b63312b18c9b916dd58b650f8a1d13723074aaf8d2f1cea2c6a9c4d409166a2c845978a63158e2ca4a78874d27115276a4e803eab830c8c62752238722428491155338ee24f42a3fc6ef0d361e4a9f3c67f08e24774a92836106c6101459b405388f243bc23c80532b824f9a9d1c1012bd257ac5528a4b14ce2a6c3a793a2a7cf014c9f3851704293ae601e8eb886430c84ab794651db21d7ca1153e788f24fe402986cb2a6658b423c947f00a64f9c2ca93512b971fecae58273061558be2588aa486432a5c50f8a25135a22741908d3f151958b623c8d96ac5728444d6942a9e7f2a4c5248f3f150558a65408c1b1c6a287c547962592c626e45458f511a725894a098af6ac4b258cad054fba9f62bb223cc0530cfe54cc23c85952b961ae42ef86c114ca5444a7155cb8ff60c32ae0c6b527f155ce3bf803eaa671f6c02953e788f2339a98bc575135d11e602986bf19d107ae18783090666021a029c4790cfe014c2f48ce90d861aec0f58a950bc655642f185e90a2e11245e393e710fd07ae02984490fc62a542f4961480a7145c23c867f00a61a9c35586ad19d216542ef81eb2a662ab498b8bc102014c5e56b8b2b160e154c5998aad10162b0c1e187e5160e2be498b9190aa6707ac23c80530d4e1aac67485df0b2a1ab428b867f2a662f0408094e3153a2a8c5558d6f0c061f9455055338d4e1ab4b1285df0d5a1f9471c87eb143627d460e8d5d10d107ae3f0805383d6145c23c867f00a61aec35e8ce90b2a54cc54a52dba5b623faa99c5df2a662f04aac5533aa6604043f58aaf13ea55c660e9620aa670c3c186836b06261fb44fa8c1d152e46ae50d88189ef7449c2a44e39955e2cd457d8a61158a2c2440586031875014e0298a9490f323fc64f8dc680a707ac8d5851708f219fc060844900a633a436a85eb0b2a4d442ef81e504a621dc43c8f7b07d60b2ca99836b2a822abc59a8b1f165a2c2456c87551ade154c30386090fd627ec4f989df17da1e948378e38aa83286c92d5533ab96109419a81731dca00ec09c84a70b613dee7bd87eb13ea27cc60e8bed2c422abc59a8b1f165a2b14a77c7551b8d))))) (q (q (q (ReplayFast.packedGroup 6 0x4f406e8429153255bc50f8a23131e26e44d28a89150a108482a86372c862af2210cb0915464b6c55c43e5940e108431380c10bb20f945c2969727a62ea423485e30bfe11244cc8b5b0bfe1fac4fa89f313562fb476994be96b741ec5994999a982119c3f28999160e2cac56b8b331ad63174b2f499993321fac4f98bed2cbe2c2c6b78ada93332e945974421a87e11a4503844927d211a41f285e3287e281cb4b85ff0892119c21087e113322c1c5748af9163a2cac44f8ad69333266491b8af715de35bc565499995ce2b945648adf15ba34845714421ad2e119c1f285e3287e11a450385ff0a2e030422496952982108443f8bc72aa21ab4a7d899916b65782210ca0708d20f942f18eb90892030428b9697001a50fcb4a82510cfe2e146048ce504f20b2c210955a88d3281c6d580c10bb20f945c2846927a62ea43cb943f0a2e3b5c23e86b10d92338454a94c10bfe2a642248d75178e3c3c5248c3b15013b5e5038dab018217641f28b852d2e11a49e98ba9298209ec12985e30bfe119c3538ce11dae2c1c5928b33163a2b5c56195f50cc2378451189a51ec60a248b38636a0fb05445a74ed79b561a9c1f28a07018217645c2846927a62ea4a6085ff2bce36ac54c4ba9873e2ea2234cdab07ca2e14a1f8a072d2e176428b80c108d136ae1f285e3170a18ac3168857299600fc3bf930a88d317fc2248dab08fa1ac42348a9529821fac4f98ce117da57d457e923715d936ae2ff84670d4e338423494c1133227cc3f5960488d30e7c1b143e5a87e281cb4b85d90bfe145c060844908d217f408e811f07ca1dec31394091b565264a178cf527d936aea04867f08ce54241b18ed70d5a41f41888ed30626287c50e8c49183a1fb45988b251b562caa83ed5eb2a06540467b95e89daf5424a0494f7174b32e4b2f477ba8065244b2987eb13ea2fe460e8dad2bf50f9628b943f08d217f408f8119023a00ac5039697001a17642ff80c108920f9431386290ef611f4a1b86b10d9207048e89431174a57c4a224bfb8ebe4ba23bdc46907ca1894a658a070c4e5024b4b93d30a2e50fc2fe811f023200ac00685d90bfe0304353877b049e5a04b478ab11dae2cd23bdc62706ca0a4414e87c710f6108c1898a95281217fcb3b8a98824f049c2a443e58a2e50fc23485fd023e046408e8a072d2e17642ff80c108921dec315862d299600fc7c88bfb08fa1ac436495311dfe0d8c1f24bfb8016112433f84670d7a1a9c2e680212a622feca5e907d0622283c84ac0dd068941f68479067998256025fdd53100421734a928a0f067e03845fd8805152a1fac98289f517f2307467f95b08ef71124a04943b2a621dec23e8eff194a1ac469f95fd28b91deea04844908ce1a9caff4469a87e281c2ff84490c321854a0484690ef64faca179437246e2bd457b907d15e11dee22486150c3250fc23495310a2e179401886430c825a5cb1b8a070bfe030423394030ef6547483386ad221e4e0498282c1177e10a2833d51d29f61b5460d969b25b60afc189842b26091dee2248469140e1854a1f969708ce500c30c94090a2e179401896370bb217fc060823706ca51341cc9067168657bca7d44698a2e179401886430c7e1904b1b943f140e030422482c30f8e1d2c234877b0c32502430a861b0bfe54c4a1b8835143a307409591ab06d642523bdc5170bca00c42ec80c1217d11a6b4b96370c8218fc28b85e500620b0c3e3877b053a281c30c94090c2a190ca1f85ff0182112433f84670d7a09e4b3a84692a6226645058d5caceb145c2f280312d2e58dc16186410c7e1f1c14e867f04f21af4233877b0e96281c30c94090c2a17fca2683992cea2a62a1fc5e92d2e11b4503943ead3f2a54a5e87eb13ea30740958b09158a358c521544394f62cc455683772cb947f6a4c944127da376483d435b8fd6510c1ad4f7ba8125104b0192e31ef6496a503d697001a175c2ff8517018211245a38b6d22c21a6c3a5963727a600fc316813d23fa281c998802b04d209942fe959728fe5a8423e86b70bfe1124aa8969f178d5a862248bdb2d3f21fc21183132d3a527ea4f8b32ad3b2a54b4dd51d1016313aacbcceb1051281e31685ff047e2e14a1d9531100620d450f89831892281a8fed6970bae1a6c8b0803f0c5a04f4b1b8b470e962db42ff80c108ca16549a885e9047e09a413282672d3621dc214969906222a64189948f1db2565c5118b0715ae47f4595569bad2e175c34d9161007e18b42f48b6d26a2099c1328269047e4f4c2328595027a2d1c3a585ff018233ac3b784292d320c441899087a10e2cc4acb8b34a10f286c8438ab11daf2b1c76b88fea10f3b64acb8a1f15ae2c748438af8ad335a645988a7d166a2b1418c9596ad33286cb108a11141631245f687eb106a2ccab4bc0c100a6145cb4ac5d923a15a4e85f9350acc708ec1b45655810e27929e9c62527a558de30b9654a9db53b455f55f9a89a00340e186d108c64ffa79ec7dd15325024b2f8a1f143a288c60e89a5152e3cf4a4c8df29e7b2a2c22484672c4a2c6c6b58f3cabef0e4419694acaabf2a34a9b8a96a9d3003423386a908d61e34a7d81df00623b4c60d8237143e288415289b913be0a9caaf8a930f42531e37e8a90a95b0d841488424a2ff2b4c52d8af514ee2b948bf8a3ca89b19fc23593ff9af2) (q (ReplayFast.packedGroup 6 0x2b5c91b8ac88f7f2c9491b8ae48d6b158c42343218f7e0b0c87b421590ea0b3c6bc8429084a05bc1a14207840e1f6c103811106421f7c2ef82150bd217ac22486b500a6002c22184650bba03f401d947f1c125024a0e92e119f6266235ac20706421f7c2ef82150bd203042248c5d1c125024a1b952d143a5094b2f440584de0a92190c2070bbe08542f493510bd6044428b80c10cfe1b0435f846d0ae6014c672878d281242fc07d85db01f21f7c254941d0642151400793ff046e52741b081c906d62a3ca0a881928422844b188a9086431e3425490f6842b081c08885170d721f7c10a800b0d8a1b1c0108f990bbe17a49a885950bd6163c06084490bba1014a0486b5258a03f401d8039026e532c3ca80dd288e0c8235ac6b51ca62a645468a89152e516c6b48a110c0637dc58146b590e20b3c6bc8429084a0ce47234405840e1ae43628f990222177428b87df0d8e08542ef85e926a216540608b4716da1a6ca51874b0ee61ebc1348267007e04dc503830f28f2538c50d9581193e55ba103c5e926a2145c060844918fe081c366846500a64f9c35a90bf01f6003c11d83611af24962103c40518fe1f8c2f485df26a216542f5811101821124690800b001a110c23285dd0da6081c07e8039026e0d6ca5e825113ce06dca27830f06d659746bac7eb13ea30740958a9693cf382436982cd089235d41d9944304f206544f34d758da60b34224885f2c3a10a43a5836b1c12510c3f589f513f630744dd94e715f62b646448b1e86b71dc45a3420781820444202851718fe422c69084431b2a4d4423286d3059a163c3f185dd027e177c2f485950892528c07c8d75007e1dfc11b964b054a0dac0e4820704125974070835a9b2b1df442987bb0a893486060851718fe17a49a8844900a64f9c6ca91d101f6176ca51800f04760d841b596512cb931fe20285df0bd24d4428b80c1089211cc23687e300a6348435a8c7f217e4f5c07d87eb13ea27ec60e8965001e08ec1b0836b22ae3d4454546b5a6a21ad4a514d218bd211b49f384730bbe0304202858f0fc6014c33f93510b2a17ac28b84490d7a4744010813f01f6176c07c94a31a4205d406e800f0476064c1b081c906d636ac76bcf03152936ae4fa89fb183a25944dd94f522ae2bec56c8b1f0912198434b4d21ac3a4ffc9b344058bd2030422484051a421b34232805318ba3824a404d21880a17a49a880c10cfe11b402993e719ca596c5bd90be99cb30eca5144058bd24d442f5858f0222145c224840519ca422c69084432a86528c9f94d75859a35e4ac383610f761eac69bc23721ed348628b8ce50bd24d44060844900a6474407d85db001e528c11d836106d65982672c5df0bd24d440888517018219fc35e846d00a61ad42ee80fb01f2003c11d8193174a078443d803d1dc51ad62ed91d0880b17a435a85df26a2165428b8449080a339423286d31a423824a1b94092c064b8c3f589f513f627cc60e89bb17da04ac6f994550e0648545818af5157e06546fa8cff2a4a4c62690c443168e2db4a51874b04d2099c690831106260cbc84395db292a27d44f98c1d17da5634ab78d37143620641b88ab09a435a64aed87eb13ea27cc60e8bed2c4255bc59a4ce5880a17a435a85df26a2145c060844900a64f9c6ca8c5d1c1250dca0490bf01f6003c11d836106d65974a28905727ea27d44d59457254131769a8823f18b910162f486b50bbe4d4408880c10892101422184650bba1b4c67294372812580c97187eb13ea27ec4f98c1d13762fb46f994550e062c0c57a86031ef6317a672c2cf16da33ac1349586880b4d4428b80c100a635e41b1836101f6101235ac5e926a2145c060867f08e61af4236805327ce1ad45d28c5d2812580c1b0836b103228444dc8c4920ae2c745998af915ae514c5924c5da6a21bd461dc5db217d2e961678d7904f11ad623693510a2e08ec5bd91d08c871ae4362847c87cb09a437a411187ca1f7c08844699af20d92088c3e50fb60442210ca9d15462a7c44f8aa6822304441f285d90a2e03042248421170a178c2f484691d720034321847d0d961ad4ab690bf04a21aa416c8b5b8d5e432413c81951c122a34543931715111abe9d194e28d53219c66e4643884217a408883e50d5217fc35f85e31d7255b4a7d8449151e2a4cb128a1f2cbe353c3e6962c884304441f285ff0a2e10843218eb90d5e11ec23e86b52ada3cf2357c3e50fba1aba503c4290ffa108a357c64326a211a42328421022217fc2248ec50d5e42c24ccd66d161911a62ec80c108d11abe2eb8b470de608fc0294643884204441f285d70bfe145c22485df2c6e11f434d86b5286e3824a04965f2a5a2872210c11107ca175c2ff85170d521afc2108ec50dde190c79e84768c871764060846d26a211a685f805288430f9435f86c10d5204442eb85ff0a2e03042ef85e50c2e186c320864308ee00c4a3f803f001a53eca04878d2cbe287c50e89b9183a1084b0d82c10852077c13482a488431b04a74411187ca1f6c3ef83e50d72145c362847d0bbe17a49a88595042a003436386af0bb217fc06084491d7210848e882512b9604440e18101059e09e4a3c836b27b510861f286b90a2e1b1423e85df0bd24d442ca858f0d8e008410a86af0bae17fc0608b4716da4584675874b0f5e08fc134862f028e) (ReplayFast.packedGroup 6 0x422c22480e701fa550c01d81370cae2e2c675947e971738245c5943710ea12f49ba40e7840e039c599c44908f3585454a432195860e0453d40e78a2e081c06983b508f6044495d85e50062528ca048e090bba03e423e84cd295e422c06084490b62039ca5b86cf0f1a54b42a289f5007e1fb415f964b073235e45a140e78bba028400686c903be2a5454683210f56334c05d8e53152e55f478140d381ce1f6c59985e3040e034c23c84670222039c2f784430bba1f7c28b86430d521b0400580fd00720b64006803b170a19fc224947f04a209e4864962929c52cce07387db0a2e044410380d308f2110c23380e70c861f7c00580c10bba044c07e80310bfa00ec09b947f166621cc2b787ff084e09bc2154b33a9822a6454b96191836284450589b917da5734a7647bf8ff21fd42b7442f82261772073c0d308f2119c221800b040e04440608449085e17bc2f185dd258a03f409b80e70fc641643df95a71ad11efe23385cd0016112435e835b10ae34ec0108853178e0dac3a5808901ba43e454492370f7e2b8a073c7e70a2e19fc0698479001a110c233842f170a002c2f781110bba03f401d80391a4204dc96280e70bc6110410395430baa1dec0448b329a43338460486d528fe0b2c8ce4b33a8ea2ccc35e947f10fe20a41b58a9529821fac4fa892b15020d445e7ce3315312cce01095a48ef74324b1e464f8ebe486a217c0d308f2119c221800b040e044428b80c10bba044c07e80310bfa04dc21787e30ef656ac5b6826904ca193c43084288c9f1124327477b81a611e42218111085e1f8c2ee800b022603f409b82070a2e17f4233867f018211241ad885d297a214c3a587af0c9e10ac0768313211e1fc44fd89bb151230345728ae319162b22327ca95097b1324a98442f81a611e422181110bba002c08980fd007200ec28b8031040e119c220800d0cfe0304224842f0daa51fc12884bd2a324f5ca988c1b2a3a21e498282cb04f20dacaa044bda982145c08985fd01fa04dc01892c50b6216ec32784bd059610ac214831306d62a5c54a8a931d362a4225ed5091836530425e9619152d12f650894ab189238cca4a8aac885f034c23c844302221774005811301fa04dc10385170bfa00c423384410cfe030422486bd097a2f3c5a38b6d0e961eb43d782690cae10a4217953109922ccc5568879158510be28b81130bfa16ec8f1842f152d12f62ee811301fa00e401d8795097a1f9a264d51d27024c1225ec517022617f401892c50b62193c32685bb1f4e1f1c8f18a9704de10be18789e72c41034e06987db01821dec5c2937301821dec5c290bf0bb6034c217877b099212f45c2839f0222145c0608b9106c2151411b8d20885f1dec5c280d30bc610bc10381110a2e030428584770ae611042ee80f91a6d35a6b298b2a9a6f0e7c5c88a079a6e0d823bdc0d3085e081c28b80c108921f8c3bd8a070bfa2fce07991d0940f1794672803081a710bc33f82070222145c060844901a61b0435f84e50a16002c22085dd022603e401894a31902281c1cf87f51fb5281e089800b01121e3401880210bfa1f7c09f8bf31af24ffc01f85450a8e193432980dd140e2a4c1538d711ad21e943d38c1b29e135a64ee89db12c630746d694f4990347740f54bf38f1a00340ef800b011232042a2803f046e0a941538a9728122fcc63f8a11137253b41c093891526306ca638e42990300842a3864d0ca603745498d7128122fcc63f8a11142626e44ef94ed07024e2460d94c70f3d034e217867f040e044428b80c101a62e142f785e3073e3f6c43f93ff190212f42648ce50f1a35a4690c4671b523482640c50b08ee15cca5184410f1a17742a28baa81a7145c06080d3006203cc08f836281a710bc08880c101a612f42648ce50f1a32046b4cc3b0a89320606080d308ce33949f381110a2e36a46404d21807e03e4b31800e990350243618467001e2a5c11d836106d635e44f3881881a7081c28b802b0bfa10bc08880c10892142c23b86d52946002c220878d217e502406980f91a423204a01953127c64c149d98c7e9903030408882070a2e00ac2fe850b08ee10bc36a94a30f1a42fc07c8d210016110406986310b323202690c4410056145c6bc944d059600fc2a2865119f7194c2144c818daa2a5c6408c1b15313206a04878d18fe284c50589df17da2a647698a93190200fc11b82bf054a0724b244c81906e04d428e85450a8e1e943078c21190131fe40c88152a8a26641c09012885f081c088851701821ae435e86bb085e142c23b800d088247446ca81df022603e401f80310efe0b0c74a442f8cfe081c08885170d76142c23b800b0882177408980f90062034c217839f1fb61eec3d58d3726f1034e33f952523be021c06980bd292510be10385170d76142c08884770bba044c2fe80312946502407c8441001a1af433f80c10892077c10a83210e961ebc54b89e710320dac13c842f157a2c848848a7493cf28446249057152910be129842f044a08dc4f3851d007d31764db89bb183a27ec82b8a9914f6442456149e7952a3c0c4fa8bf9183a22d440c89990cc213fc37384e712d62a1c2c6810b114d26665948a7722122afa190c5dd01f20c8435a8e95007d1efe3df89b713762fe44fd90571aa62ba2423caf915ba29bc55b87ed236a27d23dfc7bf1916))) (q (q (ReplayFast.packedGroup 6 0x176c91181b5001e111c458c47f13cd085610a8a98860b065c16e81cb1161085654a821528121af40298304940f00bc96443058fd627d460e8a97102a2064131955d077a0dac1b181130bfa13e41de8f0313ea307440c836b06c2266c1b180f90bb603ec5038e59293a14745478f0313ea27cc5f689fb13762a2c54883bd183a20641b58361044a22d43af86611a7234bc41a86e70516182421c8304940f003c223847f151e3c0c4fd89bb13cf34e4548478b8d123c0c4cd89f5183a2a5c40c881506d6098c1b083bd2ab903b607687e68c87389c9dc435ba12608ba076c2150d761af402980ec860b22d41b082251fae1b9a076d409004203b4344835b036a193c18286431529193e2ee850d23ba169e1b183670536092a182c0fb0226176c07c8175060a169c223800e860b003c22385af01ba0c140714643868a52544fa8c1d152e20641b5830b023a00c4043850d18f90d6e3448eb506b6266c86145d39f4e00c21add4090d12266c1288361077a2a6454b835b152a2d0c3f689f513e627fc60e8bed113a20dca6f9319242e2d521adca9515322d0c3f689f513e627fc60e8bed113a20dca6f8c3f263248f49cb8a9116aa457ca9d425184e60eea10ac5e10bca00c4a0486bb0d7a0d6c1288215037a477c85092230ba603ec6d490bf0ac6103210ac875042a0ef41e883d329e62a6478087ed13e62fb441b874b1f4e13362b1803e84a31af402985e11af217940188689036606f44cd821506ce0f4407d85db001e09442234479837a1a221adc0530d7a1aec2f085e501da00c216ccd39151d094625080c0840f09cc1b240ed8d1206cc0de899b04e60d9c1b080fb0bb6397c1de80ed163e2c9c5988b350c9e415a076c3bd2812008407694f31982415c40c899913e62fb41038a7f19fe2b1a103d67f1bb903b61de833f1532003c223847f0b4e16bc070954d2a4603b2088cb1d1a722c92076cc5d153250cc4f38a1f1332312469c87ed1639039e19689e480a7034c3ee80d30fc2014a060c03f01f21772029c0d301ce17a428b80ed08fa1adc35885e3040e014c2f781110886177400580fd0fca04dc5c280c108924fa4aa88b4716da2f1c864874b04ca21fc2118313293e0944b4e40ed81ce17a42f180d3040e014c08884430bba002c3f28517089219fc35386ad2aa22f1c076887e84a35854aed420781ce17a45c280d30a2e112410383b508fa528c35887e527d1081e0738b85073e17a42f185ef01a6044428b86a70d563f6c2b9850b08ee21fc2ee8441289a03e4a1a41e995b62c2c8248b2e8387154c54240e781a6044428b80c101ce070c029800b0886177408980fd006204dc3f281e9168e2db4a5a874b04d2099459985df08ca21dc2148a992ade287c5118c49134a1fac56b8b2b160e576c6b541e98a2e110c2ee8113001603f43f28137089253040f485df2882081c35991071c722efc8b841e9889211f435893e8838703040f49351187607a406980e70fca177c9a884490386528c103d4092a7e1f543e9942f286e47f4a1093f5215648ac59341c383d204442ee80f901a6145c073908b0bbe03049a885951ca61124a5a86b10d664fe400681c3040e35e416795c5007e1de42a285470f7610a40a6825114be2c4c5988b07164a29ec0d0863d242226b44d142518fd627d44fe89ab134a18f457f93ef1605081e54a87eb13ea26ac60e8a8d27de266459341e981ce145c069811108920ed423e86b10fca4aeca9885e50062528c690943729323762073c0c101ce4d4423680531876039c069846d00a64d4433f81110bba03ecb2740e781a611243f2847881a707a43ed80e703d21aa408882070a2e034c23e847b0fbe1b2c32183b50bba178c2f78b85001a002c224835b01fa00ec01c947f05b209445ad435b83d2039c3c58b8483d3081c069851708f6039c5c2844903d21f8c1ad93e9168e2db41348b9086b711f423d844906b6215c3648bc7140d07a610380d3076a145c23d811101ce17742f7800b08fa1334845844903d2550c07e803b171651fc9f44b8b840e034c1da851708f6044407385dd001617bc0f480fd0072178c845847d099a550c5c28b8b16da09a4acb4b8b88fa1b2423d800d089238241288ca517162f1c8649379032a19d477f4b8ba98254e484741e9840e034c1da85170222039c2ee8b85295e422c060839f294603e40f486cf0f1a151401f82bf2c9507a610380d3076a145c08880e70bba03e45c2839f295e422c06081e91051281e7048ca5140e2a24a0892372d1a19d2503cb1d14be2c4c6ad8a7a83d31eac50340e781ce1f6c0f482070a2e034c23e80e70c8611ec00584cd295e0ed40888449257617742f280fd007604dca3f8657298221cc54b962b025507a6103851701a611f407386cb0c8611eca5783b5211604440608449257617742f280f90062528c3c68545007e08dc0f488732bee57e20f4c78d2932502470494372a5a306c0f489b713b61a540e482a5054e31d43d08b1081cf081c069851708f6002c23e84cd295e0ed40888449257617742f280e70fc62e2c07e81370cae21744309531099246625c5c0c10a2e081c06981112576422c07387e30bca00c41da85dd089203e4a518b8b27d13486a17880516492e2e6ca885d007e1dfc42940e78a2e081c069847b02224aec2f283b50bba002c23e84cd295e) (ReplayFast.packedGroup 6 0xf6c1ee800f007e1df427887c70a663cc2672c6bd13362ccc136827306c20f6c1ee8111985a00fa076c05301da044434487bb10a231fc66ccb852476339263fc6bd0f56266c3784c7593e62fb46ee8a90822303b402986890222279e0dc8b8482a720246c3411181da014c34481110daa279c34487bb0f1a06fc1398fdb0bc621fc4cd81bf04e6484c5a9815317770f4c1e8803e82232a6454a805301da1a2408889e783662e12449cbed28c2508c8b7954682231af407680530d121eec6708f07133606fc1399213022217fcb4547bb837a2e12088c05301da1a242fa8ce10d7a06fc1398fdb0f761eac007905713f626ec783811102a6415c4f98bed077a13eeb37952882a706fc136899b02a603e4b41411189e2151423f84a113ce2c64a11968881db044407684fb22c2193e2eb947e89f7014c07681110d12081c327957709f613bc279824703661bc401887932912469a327c0fb1b2a177491d948909de13cc0188c75007d13ee029800f040f13d422386ef0a8251fa101d1e1048e064c27986f105421e4a088c0ed2a12080c0768c1b28120d1c02986890376081c2ff965f143e287451089b9189222d44ef87eb163a297c5958b31164a04447f386fd0cc2395c36e86df0f3e2eec28f84fb0872224a103c20300a61a240da81bd281203b41038b2b16622c9437e8b3119b2003c32785db102a111c508847f13720442103cc1b2812081c63f4cd981f6193a63fc1bb036a06f46ca864f0bb61b543f3800f06bb12642234207877a2fc2101c2070d8603b460d940906ba080c1de8837143e28746248c1d0fd62cac5988dad16490d76a0485ff2cbe287c51089b91892277c3f58b1d15ae2cac5988b251d86387457c8615160d080e10386c301da080c6e88b3329ed080e10386c3281203b43c680531ba235640d7820b04060d741b48361054a03ec07c836b24b633621aecd9506ba177428691d086bb03cc018940904960d74007829109da111c599847f2d0e1fac4fa89fb183a26ec63f8b1f164e36045964dd1840e014c6d5c1b90d11336658f8b27165a2b6401f800f234a13c466c8afa9b2b03ec85f83630bba4d44599811f1ad314342fe49c18bb20da2103c0ed1382306ca048207152927066ac80ed1ad206fc0bd899b183650241a3836106d6365458e8a5f16562cc45928e750dfa19845088a0b1c8627044dc8bed05620aac11781112cbe20dc482909e9b2b0daca048d71a4b62a5a6b4c99b183650241398a95040e0d825a9cb53001d35660298688840f0ef4782883681db03b454c41539336081c0df40ed82a603b46ac86290fcd356e19583f29a4355a4a4d415382a62a5263ac1451a41054e07686bb00a6054c34481bd18e9356663e8d378f1600fa63ac7eb13ea307463a8a969a43047402c4ca58aea36e20a9c15301d931f63ba910a98eb2ccc3c5880310320dac8e9803f01f217741b1836709de0f4c376856d2ba92cce2f0931e82a71af402987eb13e62fb4599815298bb16ec9e44b338f161a244cd86f10e961dd459983bd1d7e2a5a599c99b17562cca0a9c7eb13e62fb435e805302a61a2454b878b13361bc437a874b0eea13bc75f83bd007e03e41b284691d6924ee97281be82a71fac4f98bed02a62a5a3c5c4f30ee61bba0a9c68913361bc437a874b0a7a1dd475f83bd007e03e4103932081db03b454c4127a6a2206431b8253024d03b607685ff28121aec35e8c5d194a34842ff940902a61e2c58f8ad10fd627d44f98c7513f9054e17385ff068e31f430b861b0f162c7c52c8ad116322b8c5799439007e15d44fa89fb13e627f413d8c3717f2307444c8bed192a234422a883510723e8c0988f451182054c0548d491032042c021806c82a72bcc7d18131115a24ec45b88f514760c9c00983cd1ea6054c1578b62994b317407685ff28121aec35e8ca51a432c7456b8b2515f21d7c6e88c8a994b50242ff8ca52c061fac3c589f513e627f45688c75983a2fb44d285df18e91e2e3f589fb13e626ec5f68c95106a20e463b875f15a62bd452d8481091238bc3c58d06994b35643f589f513e62fe460e8bed192a329441a88392cf62c7c5688ae314ea2bcc14787650aea3e8c22a81311a922064035838716c532965f68c95106a1d7cb3d4c7598ea2c0262ec6bd0d76502407685ff0c2a31741738347152a31f63f589f513e627f46248c1d17da269441a883918760a3c3b2875f163e2b445808de31be63d8c40c86370e162d8c0a8935898bb2a5462e8c7d163e29645688a7516020c743f889f513e627f460e8bed134a31d263ecc5d0fd627d44f989fd183a2fb44d288350ebe2c9c5698b0318eb20e441a828f26a2206431b82532525317662e8b1d15d2297c56b8b31164a29ec583875f26d620d40e58a1f143a288c4c189b9183a26947f481111be63a0c7b184830e162d9a62ec7eb13ea27cc4fe8c1d17da269441a8839051e4c6461d875f163e2c047ff88a8987720e441a828f164e2b4c58192951be503b60768a9897231d7cb398df48f1704c43e9857d2c1108563b588b281db03b4029878b04292e2e00480fb00f6193c2f381bd2a491e2e23c9350842b2a5410a94090d7a014c3c54b5b9166243c15d4b3386ca09cc9a842158bbe03b60768053042a2a6454a8a8f0fd627cc5f68b33077a45bc5484b3393f626ec5ab80fb01e6)) (q (ReplayFast.packedGroup 6 0x17a42828ae508a63d5c1298b849eaf0c7438e89c9139e22bc03590411a120bf2795c1a1063a1fb44fa89ab0cea114c4fd89bb11323ed462891031fce3cac3e893551ead42ae0d0831d0fda27d44d5867508a6440c28289fb137622647da89ff113a27cc5f68c5121561da488383c7242e430c38e87d1139e3c244575107863a22cc4e4871d00464d5416f9188a187485c38e89c9139e22cc457915f06fe0ffa855c1a1063a1fb44fa89ab0cea114c4fd89bb11323ed462891031fce3cac3e88f551eaf4d5c7ab82fc9e570c743f689fb13763f9c349869513e62fb44fa8c4f106e14ac09a909f1ece3f1c8ac42e5809e429c70482e514b229d458691030e0e1c142f48ae319c229d452c831d161a068455e87ed13e62fb44fa8c51135620248838765215620e41e38f2b00d60dfc18050ab8eca1d9c3f689f518a22fe485586092185441e55e87ed13e62fb44fa8c5117f220246278ddd026a0f1485586072187178c58050ab96c6018416e8f0885cb429c67082e49fe334e42958d2f0fda27d44f989ab18a22fb43c78d2922de04d414590a3006e3e6c49e83cc85cb429c02785e920ae27ec4dd8d2f13e62fb48b7828b0ebe2024b2c8d390a5627d445a8c5113563c1c7048a8d1fe2291c5348a6d213e3f9c1e18d29120a25b47e3894700070b9400184e70dba1b9c38390ba9fe30a2c09a852b0f1e3fc452888b3006e34a445388f700d646040e84ff18f1e0a2c29588091fe2440c0d090aaa14f013ca0490a707d6430c58f8b15164e2984a678a7d063a1fb462793b113f627cc0e689bb17da441c69c50c3809e430c548510f8fda27cc5f689fb1376313c3498ebf213e10c4885c94f08b9441e8b7852b026a3fc464850f7a1f21d2c87b50f990ea15ac7d38b32a1ef1fb44f98bed13f626ec4fa8bf9189e1a4c7f38ebf0a5604d403050c39e0627d4858d0a9151942ae84f86750e0a24144b684312176139c5d650a9983a37da853c04f2127415c847c9f5183a2a34548908b9bee2a5a5cfc31d173e1fb2843c499001d41ee017937e93db0c8c1928a2681db2a9c3af8aa8809f2a6433d804f13da1cac34489e70cf6013c4f6872b0d1203b43dd85e32ab14116277933099c72a7c6e38ab493db2a544f6804f0cf6338c83d4f59952629247ac8a8293db013c671804f208a03b44f6867b1b562e124f6cc1b29823c0c54089f317da27b2076c04f19c603b2822c04f0cf61cd4822907b8f761a22822c04f0bc61cd40769610973f2e7c4fa4cb7996e2712027c04f15313d4637c87150e261a245ba81af037203fc6ebcb7d26612d1627a82070bba044c86b404f809e2a521a4c5c1168902d60dd90a90d11013e1a48f51009e19ec6eb86c3150202d43f5501f8cfa429a7ffc07d062102d6a4780b5152e56644f98bed13f626ec4ef89f5183a20dc41a8a4915262a3c1e490451fce37cc5478a930df21c4c1038689037a06d4998800f09de010401880ff1156428c4458fd98cc61a4a05aca97150202d43f54fb9a43e14ac4ee89b91a7102d660d89f513f627cc60e88b513be2fb4b2f8eff15222a4c54793390cc239d490f80b49baf0d24027867b0daa375c54b4bf18eaa2fc26ebc1bb0d121fac37c920c97bb2a5c3f589f5183a2a446d68a92973f314460e90ad17961be45cf434986921fac4fa8c1d152e367c53243499ea22a02027ca99152a19ec1a4804f0e461a240de8f51036a1aec35e87e714924cc42778bdd06263bac19183f315052f76547933109de13d40ca8a811bae2a1499884ef006213d40ca948f152e1fb47dc89f51422287c5fc8837187e1dac793800f26a201e459980592356026c1bc8a2b150e2a2c5ee911f03963f626ebc031291e2a5c71983c907961fb45df8a85001e27d44f989fd01e201e45fc8c1d17da26941858059065616a45158a05150e2ccc5ee91ab1516072c1bc8fab1fb10d261a48a94925b24b450f834f106e08946eb43499ea2013c39186bd0cf60d227ebc31d064e28a276bc1cd203d0d26a478f0313e62fb4540834913db20dc5248ff114c90d263a589ec809f2a6454b8ed71ea21aec35e867b009d02d61bc837b069213fc794404f952a1fac4fa89fb13e626ec5f68a8114922a3c548875f1a7234bc8b78a851916121c24183cb15123d9c17190630af201240278a87016a450c515467b8cf6034a76bcf510d7a2a5c76b89f5183a57248d54f5181da2a5437c8f509f33091c0074f7b8dd60d9a7a8c7eb13ea307454c8df3152d3cf67f295d89e0b1fb45f78eff983620da771c3931d3709ac1b04e9599ea2a5a71cc3bd248d389e40a8a969ba301f41a24d599a0e33962ba8a8696bf1fac6e88b5e8c871aec07680530d12190c67281bd036a35641b58a950fd638765488dd193ea30748ab8a969ab3169c07d85db0fc621141b0824b007a003c255844699cb217c42e86bd133633949a88eb5108a0d82672c6bd04e62114944464380a61a2435e80ed19ca06f40da8d5923ba0e4428986431ba20f6c1ee82d326ce1f1a6e8c3690bb203e425a88529ab3169c07985d90062144c6ac83db07aa2134b344d5986c2214c3bf824a99cb1af4076899b19ca35649a88dd1023e3ad401883d50a260da47c885d901f24d9c4294dd186ce0d8407983db07aa2e9c01882d30efa15743e34d598d7a266c076826d04e606cc50392132512) (ReplayFast.packedGroup 6 0x2bac56f88030fd627d44fd89f313fa31244d5931f13762fb44d28de3205647f463b92a0a15731dc7948838a09f49ec7944b379fca1fac02f800313e62fb441a874b220e017c02790ab063a2cdc65980030da62a5c4f98bed10720ef463b89fb137647f432c89f513fa269464a8c1d189212bc98f921b157229c482792e10aea3e8c2ce8aa3128e04c402682e1219545661bd8f28a157017c627874b000642ac883c02d279d42ae02786d3095e017c6598b37215619643f689f3192a313c3b5876917da20e492c8003152e413e4f98bed10720ef44fa89ab13fa269460e8c49263e40ac8ac921b14e24b84551904f1e5142ae32c87ed13e632544fa8c4f0ed61da45f6883924b227f44d28c1d18922b1455c931f22b2486a59bccb300be013c00186d3095e1e5c92289f513f627cc4fe8c1d13762fb44d291fd166e2bac56f880327124c7c63b8839078e2d3c459897725292cde92289fb137647f432c89f513fa26945fc83230dae12bc3cb8b370f9e200c54590ab05123c3488383c7105e1a4c31a85211c9d441e4f98bed208627fc44e883d233a1da44894b3787d621ec92283230f2e313c59b874b005e1c9c2778567285a1f1c14886f29967017c02780030da632cc1919106a7c710b49bfc2cf1665441e3f589f317da2a5c40188350e96441a2e9ce910ba54b865df937f16ad2cde1f5865913ea26ac4f98bed0dae20e4970902b166d32ce02780030da6017c9f193ed15d62ad44018cb321f14fb67f287ed13f626ec8fe865913e632545f68c4f18ee20e43a590f9158a4fb492c8ab6a7db27cc5f68839077a31dc2f084af0b32456476c8a6927d747749f3c36326ff0d84079937ea7c72a1c1f586590fda27d44d585e10dae1e5c9f1902b166e46729f1c7ed0bc21e5c7f292e187d627ec4dd91fd0cb227d44f98bed0dae31dc41c88bb166f2cdc8558a7c9177307498f920c80bf013c00186d3214e22ec547805f1491447641b876b169e22cc5ba890f0572447202fd2e100be1fb2970c32319c22a0a02fc05f150d478e4fe89a513ea26ac0ac924f0c7a1404961419f8c1227ec4dd91fd0cb2181c5a78975129e27d44d589ff113a1c745ba92c31786055c22e84310d261a5c41981e70801017e4fd89bb23fa27d44d5889917f2178c25792e10046009c4c9819f04ba2f840fd845323c64f6c3038609231222cc2bc88a1002e017c2c351e393ea26ac4c989fb137627fc44e889917f2485c8f193d6a5c3178c97053db99c22ae29ebc3bd07862a8c9e4d373170922ee45d8a8ea76722cc9d98b62917722ec52453898e320e0c73548bb8fd622ec853804f0da61e5c54b89fb137647f44fa89ab205627d498f89fd134a27cc5f68c1d095e2a2c40186070c1222cc9c4901aa76725dc08493a38aae18f29cbc6070c122d3c4598b75271325dc2ab8819021218f2970c4af151627ec4dd91fd0cb227d45fc86030c0e18248b892e1116d3cae40186070c122d3c91e8b7491771fac02786d3214e000c79582e711762a5a8fec1cd0ed6492259bc3bd27be47741b08e4d06c608fc0e08b37061d46764ff889d13ea26ac8fe48bb950e27d498f89f317da27ec4dd9261135640ac4018c1d17f218c49858837187e1d2c8ce92e522be43e445d8323150522ee4fa89fb137627fc44e88bb220d4dfe11f8030a20f43e454148bb935640ac32c8c1d17f212bc91e83ff16ea229c1b88959220e3dcc4a388bb008e161a9bacb6d001d4d9e4fa9357983a48f298fcc1d21ef1c5c6f94f2b8cb21b5c3cb90f714fa2bac79590ab0e9643e456250f7950e200c4f98bed0c6227d44d5902b261620dc3a590f91e0e43da8acc65913ea26ac861902b13f626ec60e81a11d0619d45ba88a71156114c4ac91071ee6456444550f793e62fb44fd89bb24c2200c4fa8c490cb243dc541937714c94c2e32c89f51356430c4f98bed13f626ec9308c1d17f220cc09a86930a564b96401919d111d4b8e3928b85047e0e7c5b69213001e39343c58c7d06ce050401f5221855e4882970c95b220d43e687c92c98e522cca950c02916ea25ec5a7855722be18ea6b9c4491ae6034a94acb750aae055c31c491396ea0e3c4898b4ea527099c89652599f4635042ba8131009a167401b90cb127a0b841e6521b9be6378c81493591031483691e91628007000c54851fda42e264a8f1c3230c12181c41983c51fce45c445b8993033e097413188a503f6269c00b519d8c1a2d3c8b38b74a1ef26ac8158c1d21ee466637c8df2a2e318240305167a22e2062883c0050396124434b50c388b61c5c338400380062a3a49ac891126a229c404883510721d947a28f29078e0e2a294c1570c790b96294912880070b9402786d3214e000c5244f8b8ebe20243f693b113ea27ec4f989bb17da34e48b7852b078a04d401b88b711ee256c0e8859b030a251a0a9d0a913e9000e001875f02a5000e65f82e71c1212bc3f589fb13e626ec5f68d2f1a7245bc09a852b116a072c0e6875f1012427c45b8f8b120a256c6e3859b0006251a7c5c1350a5622d40e68037116e24f44ad83cd0b36430c4a340038006009c1178f8a8b3714ac2cd843b0921430e171834d1ece10e45d6400392da241400150a7809e2a32820c8751eaf05bc66942e5809e38243cb90a710220b945878a7714b6440c0d0831d0fda27d44d58c510cea)))) (q (q (q (ReplayFast.packedGroup 6 0x4bdc21444a7ac420b34a1c8bf9059a588443a91ab06d650dc31885ff0d9210a421683bd041a3afc61f95c728ea0fa4a42874b024204e425394830c9a16c4a1d8af315c629d46888a3aa8771964930894728c6223c6cf857514d950e60b3865326ba520aa1bc33502de10b2972ccc125c950ce27a89caa5cb000c0f286c90426523c129863105ce50740db82cd1aba09e411c878b25c9507658f8ad915d62abc32c84591a961fac91b8dc913ea27ec3eb892b137643fc0be817f249220cc297876b06ae04bc44752e5807e0484985941525ca1faaa0acaa711fe2af2985c87502ce305a972d2e52aaa2a7a972c9fb137627cc5f6926113ea2fe46f9871725ca4c2c61f53ed953a23fc5594213809e000c36482130df21ca49a887eb13ea26ac60e9199174b2c5436dcb1f15b22bac22c92c2842717fc0278003285a4fb458a880304264d449ed8a730fd627d460e8ba48427013c9f68b151006000c2ff942d0fd627d460e821314e6507440c836b0db650cc90994150bf950d627791e0974b00bc5d2541d93ea307458a85e11666200ca168ba5847e33fc40c8ba51575084e58a88030bfe50b49ed821327ea20641b5941d048e091400780fb0bba3094981941189de4fbe08e8030a7db17fca1680030d924fbc2ef9351047e4f6ca088b1f14ea200c3f589f5183a00bc67f8819157a2e961b593ed174950469a893db047e00bca1a81ab1f4a563c5d29410a86b17fc9a893db059a08fc017942d001e03ec6ca92130bba0e4c13984f310f615b47ef930300ee078cadf53f39d0658d29f7d3ef0bfe50b49f986db848e0914a1a85fd09de1b6aa1ac11d01e61774279800f26073654981803ea7e717fca1993f30bf950ce079811f06cd50c69e5942f89de1bd2a16c4f50f1631f40605425a65200c2a0ed3cb242650562779576a7e713bc37987730eea03029e5d3cb00614fbe54780030d92084c59986590bc208fc1668b6d27de4fcaa08c74b03922d0c9d8540398fa00fa9f9c23f16da4fca9f7cd7927dd4fce9f9825303ca2b645758ac514fa352c22c93ef06321fac0cd8dc906d627d44fd87d71ee6314473e89651e122e8c45088a727f3005428184b8a7e7200c92e93ef84f24fb690981ab001d084e2f093ed0416084c8ef53db87320b349ed53eda3ba2ccc9edc23f036e09e29ebc289279f18d45ba8521276725e431c5397847e2e129c4cb1d17f62c929a9c03f01f25a4a314c0fb1b2a30941b48629048a00fa970d1e11c9a13bc6bc520d878a4832950c92126ed351e0148b7512f62d3c2ab8d468007000c54a4639969e155c0a88638a4b347845bd519d8e2e430c887cb4b1be53f968158b4b2711000e00190a686bb08f4a53405f89ea0d72001c05f0bd22a3c7f2804f0f2e1b4c02f80030bbe443c5308a55095e1fac4fa89fb13e627f46248de3263e26ec5f689a524c231dc950825326a1443e02787970da6017c00185df095e1fac4fd89bb23fa2a5c54589f5135640ac98f89f317da31dc4fe89a51892378c950419fa6a2206411f836b06c1000e02f85e7151e000c02f819f19671ca49a8419f9fca014c02786d30006017c2ef819f0fd6298452a910f0c06294c2d986090c0e27d44fd89f3183a4c7c4dd8bed24c22d3c01b893d1966292c93d8b75140a094c0184cb397da0fac1a38cb30e960f3441b510f949a1fac4fa89fb13e6307498f89bb17da4e249308f2a833f32e43f58659009e1b4c02f85df0f2e27d44fd89ab183a26ec8fe819f07d6443c4198693152e40ac98f852b026a00dc49e904f0799443e4fd89bb23fa27d44fe89a526a2094c54b8c3f183a12bc98f8819151618249d94cb39af232ca0cfc9fb137647f44fa89ab13fa269460e804f0da6017c2ef84af0f2e067c5628ab920564c7c9cb419f80a6013c369800300be177c3cb910f033e0f0c540419f864631248ce819f020251e49bb8a66833f160436b84af06920c8c4fd89bb23fa27d492c8b091486478c0cf5259983a4c7c47f8f2b154549168ee83bd27cd443e19189fb137647f432c89f51356307402786d30006017c2ef8581095e49141de883327ce477454b902b263e443c7958be1034229c2922c00300be20dc3a5920ba6364d42659d351047e49643794b3780ee003a02fca8f00be013c00186d3166e32cc5464f3782022a92659c5ed095e1e5c2f18cb314a229543f589f513e627f44d58bf917da269479b87cf0fa2202c7868a4b25c2291c9058ce11499482e3f589fd134a27d462889ab10221b5c3cb828906324d5445789cf0e3a4b0c5e18fbd16c93cde52a8659106a31dc3b591069967178c2f688110dae12bc3cb8cb30fa2202c9058a9f25c229b4b468f370cb2440c191924513ea26ac62882f91eaa2f841bf85051ed94b86864932b170a1eac11f925926a5482e54587cf0cb21e5c3f589f513f627f45fc89bb134a3c3490586350ed24a562908692a4172e142c386370c6a094c9054cb399662a1a92cc5db06cd32ce2578cb30fd627cc5f688350ed61fac4fa89fd1356269492c4cb38646491462789f513f627cc4fe876b17f222645f689a51965496663b86590f2e4f6c883c6370c6a457c45989770aae116c2818670996720e463b84af078e4f5c45988a106462e1431b8d6104a60fd400b8061033207ea59bc04f151a2924659805f009e1b4c2578797166e) (ReplayFast.packedGroup 6 0x46742928261151a1b5c2928659220e523c314876d153e3fcc536476d8cb2523c6f084591a961fac4fa89f313562fe460e931f17da343441c8719248a51345334629953a29ac3f589f513e6307498f8bed200e3a0c855452595a22c345718b1f14ea200c3f589f513f627cc4d58bf9183a25945f68ca11d0620d441c828f0c52229c4e9876d0a5a149498e462988ae1f4c22a42618d9209845678b1515c2200c3f589f513e630745f68c95106a20e43a583bd1dee59e45788629001e13d48cc86ee84c31b5c36481e50f2e1964130910795b22bac53e8d4b03462732130c6590d921e5c401944f0fd627d44fd89f313fa31244d589bb17da26949308c77220e2a1c4018bed107231dc98f8c1d17f226ac32c84591a96343413088bb248a486c5385107a20e2b22a27c8030d9217843f589f513f627cc4dd8bed24c231dc41a8839150a1d2c54383bd13564c7c60e8bf91006196422c8d4b1a1a098437c88bb248a29a41688d7910ea520c1b084290ac6091497b52459d06066c4538f7311ce0bbc2c4519d8dae084c02780030d921e5c922948f233a2c7c58a8ad915d61b6c55786591bc2352c3f5826113e627f45f689a510720ef49ef902f287e25d45848f630e394676922948f0426013c00186c9289e46745688aa70fd627d44f989fd183a2fb44d29007106a20e41de828f2bbe0f2ca1f8b010a9246aaa27c2e70d922b3c55287eb13ea27cc4fe8c49183a2fb44d2883920860ef4a03943f15fe3d8c90d543f8bc2510a8ced245291e0b9c1098659233a3784a1f87eb13ea27ec4f989fd1892307498f89bb17da26949308839289e2a7c827d007209d513e41c931f183a26ac32c8d0d0e3222ec90d9445a89a2a8aa1fd19d248a523c10980030bc250fc01880ff197219646f0883510721dac1de9443288a2a7c8218ab4a88b19643f589f513564c7c68687191e525112a1fccb904a6523c32c8de1106a20e43b583bd287e51143f589f5183a4c7ca26cf2906f646aaa22ca9b0fd622ec4fa543f859a50fa8cec659248a523c173821300061b2454e919d0bc232e4821883915660ef4a21c2d1065221d45df8424a33b2b243f58acd13ea27cc4fe8c4925b6467460e8bed134a486aa1fc329074621d42125245809e000c364943f162a2b6457587eb13ea2fe45cc804f00061b24a1f8ad915d61fac4fe89a513e62fb458a86db163e19646a582610dae084c3cb8de1106a49143b58b091ec61c744e488b32883457c31b543f80064f6c10988030fd627cc5f6883510721d2c1de93eb005a4f42922c7eb13e62fb441c85e12489441e8838acc8427084c54a53f9a4920a2c41b4b6988b226ac5fc8b689a5716342c2806b1a554f6e39493da842b200c303860924f6413c4538215106d496611f921327f1333692c85dc8427013c00186c903ca084c7049409199a2c34a1e8acf287e2c3a666c2132812013c70480030d9207946668b1f164e2b64a67943f8fd64fce4fa89fb13e622d44dd8bed1a5e34e48b7828b0a56427c2418135116e25b447a8d1f03060742666c213199a1faa803c71906f239aa666c9f521522a4236dcccd0db52fae6978d3922de0a2c2958135111d129e4d58bf9183a37dc40c8ad315ca29dc5e2845905ee1632109c04f094e1be41098dd91629084e25387290df2084ca4780030d924d443f589f51356307440a86da894f129c9a88213009e2fac5528b150fd627d460e93f317d6084c25385ff200d50768a1800ea00f000c02787eb13ea307458a94db0652523c40c836b28864e2c00781ad06220474a1f4beb894e084ca4786d700061b240f2879726a22fac58f8ad915d619646a587eb13ea26ac36d8261200e0b9c4e6500795d62b6458f86591a961fac4fa89ab0db609844fd89bb12561164557941d1612181c3048dc9020b1f5c2bc90ff02fa05fc92488330ed60d5c1a788ad020a401aa0ecaeb15b22c7c32c8d4b04c218c4a0e4beb8fd6084c253948f13ea27ec4f98c1d13762fb4a208b33103237cc1318beaa2871e2c8a154418006084ca4784a713ea30749c585ff288220641b59443a88613bc018820d823a08349d054438bba0154a64420d841a0c2a938c19524e14e2e006938aa883084ca4789f5183a2064001836b001e06b49d0943f835a4fc2982c8ff260a4fb422c8ab4a28700fc3ba94d89dbf21d460b44a780a6084ca47804f00061b2416684a7162a2a9476f93f50fd627d460e8a0727e6450c00f81b71aba536c97295c70652483a76fcaa50fd627d460e8edf27e7367c5394edf859a3574a6d88752872305a253c4a7152d354627a84471aa23b7a5f5d3f31031129e2ff8213094e177c129948f00062fac3f589f513f627cc60e89bb17da46ac9f9cdf30e2e50ec303860927e6367c1bd963514e950ee5518d9f14e14fce53393f3154d2fae0db87eb13ea30746ae8d7d0bbe0b3401580530d923574a1d84f51262111c3c58ceb0bba3b7c23f84ab2b0e1d2c8a1941517d65252253c4a7140d50ee6ae93f9801e4b960d5823d04f1129e1298213291e1b5c00186c903ca1e5c97289cd1982129a4e6cb1f15b22bac53e865908b2352c3f58dc9033627d44fd85790aee222c7b98bf91cfa25944e688a10b1a1c7403493f8a86f005425c44a7859a17fcb1091ab10ea0dac3f589f513f627cc4dd8bed094e13d4498878b0d36)) (q (ReplayFast.packedGroup 6 0x3bfcb0683bd23cd50fe60d8b1b158228fc59183251f1720247c58c4ea86f429c001804f0d9e0cbc2f68b85219255d2a1acf8b1ca14fce0db8030a75b30945dd539d93964d429c4c70d0fd648ac9e089f50f9e2fe460e858705ee207a853d0a7153144760408349223a4d4233ac2ef0ce94c762588b04a14f429c98e8a8ea68707549ce531da63a2a5a8f7c837128e0a2c0c291eea63b000ca9b530d848e064a985c7131be54b8e08a8117061549165168a2f29de28fa90dcae709622baa8cecaf709622bea8ccc04900dd409e3e390270de5458e2bc806ca23b4d0c0695111914e43fe7b993ad110541563939434a09f07040c794309ffb0b7c445400380062a627f9c2910f8d3df65dd83629b0f0a6c1b14d2785b6239a324c2c90eea1922653c23706c125d616885e1287e3b7c9858c5b02da041401849359af20f44214457f935631447be8946842700240434127994e27d2082c329036e0862001c003152902be5688e5115a5000e093804f00061b241098e0903ca17b45c285e30bd2094c3f58d2729822a344f98bed102207943cb8a8f020a394441c8c7715a62c0c5728aa9015e40ba082c9f317da27ec4dd857f1b0e27ec4dd896513ea11646a58dc912ea1f5c4958b03155224d4303860905ce0412693c7eb13e62fb44fd89bb13ea22d470483471a4e2c34a1e8acf161e2bfc6ee94710d26202472886070516120c84f890512da42ec68f4d2793fa26944f98bed13ea2fe47fe8d271ca22b4c5818ae51ec611646a58b690b1a06547f98a769ca320247284ffd97f226ac5688b1915c634a422c8d4b16d216340ca8a751fe7016ca924d2793e62fb44fd89bb13ea2fe42bf8d2710122e645724d2793f626ec4f98bed0afe349c6c3c97515c9349e4fd89f512ca2fe422c8d4b0b1a37240ca805b0fae452c49a89758ebe4fca49acbf908b216345818a7716d201a449a854d114650da2bfcad3159a2b248b78d391a5e180c3038609051622f44ae84910b36129e2298dc884272a5425381270006013c109857f12ea2a943f589f317da349a4bac725170a175ca51457f8d921c945c285e90bae1fac4fa89f313fa2fe45f689a5294615fc41c8ce112ea577a109c4a7024e000c02782130fd627cc5f692e3154a349e8218ffc842717a4364821298770bbc6624bfb9dee003a109ca8f0fd627f44d289f317da27d45fc82130afe25d62f18b8504a61b5c4088797106a20e463b876b19c258045fd9043205e2ae455a80af918625d40574bfb95462a6c7b1828922c5129e2538a94926b26ac4a391110ce9129e02781270006129c54644cf86da0c641fe44a78bd21b243928053099e129c2f19422894f1fac4fd89bb0d92178c3b684a70f9e20b46e2923315b922ee55182db14e11db656586031599129e2f1872500a61b242538a850c062b7c22c92368e3b04dc01f44cf8bd22a3c2ff87eb13ea2fe410984cf0aff202c283ca9d17322a7a267c5990bc6129e3f58a850bfe196410989fb137627cc5f685ef1aa2129c41b8693249204d4145852b150e11646a58dc902fa44c2253cb85059a196439286d70e9620cc297876b1f4a129c3048b8504a619643f589fb13ea26ac4b289f310221e5c45688bd169e231c4e880af153e003c02084cf14da0b6c473857f089a120c33884b30a9a1c72267cb8504a617b44ff889d13e62fb40f28797219206dc6708309156a0c4c197911d23c628ca057c6590fd627ec4fa89ab13fa26944b28bf908b2352c6868dc90b1a1c742bc8fc7004a1534927819b097202bc03644a78fd627d44958aa315be223c22c8d4b025e37240ca87d706a20d5c1b5930c84c322f44ae859a84271c94a168b85073e0b3492c4127809e084c093826116264e245984261824e5024109804f2cfa084c0939409094e013c00186c90426049c1308e090a0e2b4458c8aa70e061fac4fa89f3135630745f68457099e349c856837b1269141e10981270a0d054e0a987ea8dcb2fec57a46db97f62b4a130c1272812084c00186c9009e0984b3e804f2812177c25383471c12141c5688b1916021c0c6a287eb13ea27cc62489ab183a22d45f68de308ae34fc2678d27106a24d422690330ece1d940cd890312d608bc27386e48a0f5024b0344cf8e32351412f8e6a84c35024130967c894f533c6c34261a8120794253826115a22c645718df708b255ea253d4091c122c9c56c8aeb299e1b6ca2f84591a9620d4383870502fa372450e8b6921fd098665c8e09106a20e463b875f0ed60ef45698ae508b233cc3f584cf0e3227d44d18a111176129c61d943f157d067e244935104a6067c50f8a1d1446263c4dc8c1d134a41542d191ab0c6e1dac0928548833f122440186591bc220d441c911f0ed6067c456898d134223347b186370a0e0554794419f9356307422b904e824f2a540278a8d19723fcc0cf82130eda09843f589f513fa269460e948f106a20e41479199163e049c5805199a91e20d441c828f18ee2a5c9a88253183a4c7c0939444a20f29947f6cfed150142ae533904314d1067e65c8a9704c2084c4018839077a1fac4fa8c1d033d3fce2ef826093a7122425b476d80061b2454246299af24f9a130c2611529149622c8659135630745e290c319423a0c0cd88a7115625ac7b984e9128e0b7c4458483087d098636b8213009e000c36481e50f2e) (ReplayFast.packedGroup 6 0x7941d08625129e0fac5438b83050b1fac4fa89fb13e626ac5fc8c51116a26ec5f68c6718c22d2451e88090df634945d98e5122de3fa49328453050a44d25c1ca3f16460c7c685880913f6313c4dd8ff0929f3e2c3f589f518a227ec4f989bb17da319c4a7831f16922ad4a1a8ae496930c7c0348d0523021f3c7e3908112b2166a4a7ca2f147a0c64a1a462594f229dc3f58809243220a44fa819510fe22d41658c58898b15549b790a7009e000c36684af0d9e0794262853794ea28ec18f87ed13ea27f45fc8c5111a228ec18f85e9170a178c5718253160201a468291810b1a3f1c7b9845b1146229c00c8155017109861308a670fd6202c6e9437594f228fc5738aab1a160c7c034880b05b627d45a4857f03a62fe42bc837516ca1632262c6590aaa4dbc853804f00061b3425786cf03ca17a42f68b850bc6094c26287eb13ea27ec4f98bf913762fb429b8c09059618943aa8c6118ce2a1c4a78b83106a1f3c4058a671a1e28b25c1cc5117f214ac1308b8315de28d4550860900d20c7c8378f9b1f5d2e0e6888603146d253e11f8b6d170514de32c85e30fd627ec4dd89ff113a27cc5f689f50bd221fc78e8fbb248a1d546308c670a6e098485545378a6e2b7c55a8f7f153d14de5fc8d1115162adc7bf8aa089a74af42b885370ddd13168538b8504a6178c2f685e90cb2014c2aa936f009e000c36686cf0b32017c8418c090596131426987eb13ea27cc5fc8bed0c4a1d545c1894f106a1f3c4058a67145a343c54f494f8fd627ec4dd8c6103921d54633865913ea27cc5f68bf9095e07942958261129e06540cd821906262a1c540906f22e22a2a4a7c7eb13f626ec633852b0eaa318432c89f513e62fb45fc84af22ba48543878431092225644ae894f16ea11740358fe90b0e221c3e781cf106e04d445e42618a5629c45338609101641bc13091ee97070b2c92c464fa88a003a312c7eb13ea2fe453c8ae71fd24daa262c003098a189432744c5a14e17b48418c09009e000c3678b8505964b94366805300be178c2f785e90cb215549b7800f00824daca2287eb1ae6131410785b12a86571c04f8b82a88b08fc909536b94f228fc573831f1a1601a468289f50f9e1f5c5fc8c510afe16340ca8b6504f2347411f8aaaa107000c9b790a70bd2178c43f8f1d1f761d542aa8829292a51d41b589f329162fb471a4f33a6e24ec278ec5ed074220a26fecb8510420b2c2124da18df62024b2f936b1cae287c0e482a7135a37f410c4cdb90162d747994555952a15545474cab901217b45c28c0905961fac90c89f5032a22d462cc279044a2eca2aacc591956013c00186cf0d9a155419a801b0fd627ec4ef89bb18c207248418da098b332ac02780030d9e1b3485385550bc6006c9b78c590b8216f466d87eb13e627ec4dd8c61039227d44fe89a5192a196478e4da18eaa36848ae4f1d866a0fac0548b8504a61ccc16592e5043239745b68a89150e2fe478e86031fa2352431b81071e253c760078aef14e2484c2ba8b5d15453166655804f00061b3c36690a70aaa178c19a801b26de17b45c2873305961fac4fa89fb135626ec6308c5903924af42b882190a6e39743794d7393ea27ec4d589bb18ce316423f92bd0ae214d42ee8b7b2a8532ae0018a9296bb202c78e409b8136003a2aaca95151e000c2aa9445009e1b3c0f286cd095e4dbc5ae8e091f16306c00d90a71ae62afc37d8caa9ae7079400d8c1b095e3e2c6b98ccf13e62fb46e385ed19560e8437d8aa89ae729dc37d945c8aab000c02786cf03ca1b34257936f16ba38247c58c1b0c6235cc55e8a7516320c6440486fb0aa935ce02780030d9a171ca2286cf03ca12bc9b78b5d1c123e2c60d801b214e35cc37d8abf14ee333c4fa89fb13e626ac4dd8bed18b2371c2b283a1155151165478003009e1b3c36690a726de2d74704944510fe20a437c81e5095e3e2c60d801b195717a45c2825328ba514455a8abf0fd648644fa9453195551462578ccf063227cc4fe8cab17da26942de9450a8bb29c453b87eb13e632ac5f685bd250e29baa2dc7d70b0d514e73e8bf90b7a439c55b5451a86a2c0c57a86032322464c144883d078a3bd22aad1b10fda42f462789f50a02148c45a85550dba25dc4b591289f17306c58d8ac114f22c8c18c8f8a96bb2d7454a544f8fd61d54b07515d8cb235127ddcac114f245741b68aaa9ae7013c00186cd0b8e1b3c00d87eb19571d544fa89fb1356277c4dd879f0a8e316632c87551ae631625aed36f214e013c00186cd0d9e17a45c285ef289e32ac1b5839f04de2d7418987ed13e62fb47dd960c96bb457400d821903922d7450f89b9189231843f69231957a0c6453a4b5da2ba3eec5ae8abd1b8e2a9a5aec1c916ba31827ddcfbb22bb2c6c5608a7915ce2aac32c83190fd6202c1e182db13ea27cc4ff857f128e2fb444e819b1f8e48c42674cab8006429c2f1887f19550afe399893f057e457499d4fbb8e963f143aa8fe326762a9c18c822510160db416d8fbaa89f000c85385e310fe2e142f782731d194dbe54a90a7009e000c367936f289b0ca41d39575170951162f190a6a86f171c197807d02d63a629b7d0a70bc617a4853800310fe4caca1b94450f9e2024572936f0bda2e144cf934980b64d22a22d32b183617b45c290c9105209aca4a89f317da))) (q (q (ReplayFast.packedGroup 6 0x2c345678c8915e130b63f589f513f626ec5fd8d4115ea29bc9de8aca97f72b8c56e8dc51591273601d803d0efa0f7c42945078a0e20345878ae517322b4a283c507154925164a28a968af7314416d831906da3e844a391530af525161af94bd0fd627d460e812a8f7b27d460e8a970f6b52f409543b386be000c42b94bd1ae90d7e001877106be1ec43da8e910766000c3de862b128925d619a842a928b046408f930908511ef67c5885307ae521a1d9c35f0e522ccc001835f07663a44079913d0e4a25d43de8b8d0bba3ad47bd47bd99660d7a2e9c3db17f512f6aab915a8767000c1af8e910e4a1be44ba85eb07661b2425e43b38fd627d44d58ff117490d7e1d9835f0006217c61687711f16177c2f593510ba643e44e643b3928a000c1d98c2d0ee20d7c4ba85e90de22d0c3f685df26a227d41328c1d0f8e27343648c588767000c42b8a97000625d4029835f128a341436985e70ee24d447d283b31a6e1fac4fa8c1d0bd627ec4dd8c510f7a5054a6d9581100e19643e88d1714ce2a6c6a8819507020c6400794b305f6016c02c81e3013256fa68bc80721050ece1af9351128a25d400187eb13ea314442b83b31b7206545a18ff1158a2abc68b8a7c9fe330746e8d54b2b0136e611c93789a0b000c42b8975128a1b2482b89f5183a31668538a96928b0d7c682935086bf000c3b88dd10d920d7c42f82d10f8e30b44a289cd939a18ac2b64c2d805a00bca9949cd8ee2214c997878b202d25163b8885f0c3230b4984885286bf000c81d835e908f2e142f682cd0ada1f1a1afc0030ee236e47f88dd10d9225d41af88470c5618b401f82c70f8e409c2b68239005a54ca423c7710fc61b242e688532912316408e894486bf3744364897500061dc46dc87e30fd627d47f881e50dae1e5c30c85e110a64cbc3789489168613d41af92cd2642094c7d2800f00b2016c42389cd1629211e60e8bf9108e536c6a491349b733fc46e886c912ea000c42b885d0fd627d44f98c1d192a3c444228db90bae33aa89ad305153d36e63b887e30dde3a1c27a84ef0bb617f408e81191b72023402c814b283936e66dc8b1f194a2baa6dcd4152b021f3c6dc4845908a000a896cbcb14c93fc66e886c900061dc47f8885f05a20f543e388530c56186480b86ee9fe3000c7f8903ba0762e127f8c97500061dc47f8912d10a618ac3169402a25b0f6c1ee8d369fe321744228eb506c209145c687711dee50b47d3cd95001d37464ba80030da637447f88ce11f4e217ca99938b0ee23e2c8a187e30de23c0c99682491e4e27d44f989fd10a63e44164800f183a32544d285ff0c32151c8cb8059011a442c5758fa315f5442e31a943a9f4f1dc442f8f8b1f4e43e62b095949fe3000c3b883d51a0a1bbca9984ef072a4f9a6e8cdd1170a3fc2853d581100e535c841ca67251a2a6a7f8c975214e415c4fa8c1d1e0e2a5c841958110263fc225ed05713ea314460e8f070fc62a5ca3a9083097a5604a6d866f1026201c17c8a66a14f37445c289751ba2000c5998eb50ee21e2c3778ba70a1a4f9a6e8c0031ba240ee0158771267609a469d4dd180061b4c503877110ba15aca824d05aad6000a4bac975196625d46e887eb1a0a374e01593509a0b000c2f3803127b61dc46828dd306d62a5c7f8c9f5183a584a6e9c1b71f4a1bbc18784f529a53746029897500061dc436985e70bbe0d249a8802b1ba2217c7c58bbf059e3e9c0b98561256a10a26e8c00312ea1dc481d86f104ce21a24bac00312ea1be439387eb13ea30746e88dd31a0a3fc26e9c3d527d537464ba8dd11ba63a426e8c00312ea3a4437c8dd11a0a047408f830b0626420e3f689f5183a3fc654b8fbbaa9620526e8c7270e523a441cd93cb225a47646e8830e9f170f6431688529d0f2bec55b88ff154125d600189751a0b215c995497592ea000c6828e870da53c469f68ad89d0f31646e9c11f041935ce2e884d69a0b1b244ba8d050005342e55c88ff15453416503877118b2047408f86f1225a0c3a655c075001d3166503953292eb000c3b8861910ba178442992c90f1652243788c5907aa2efc87c919b0da60c2410b897498b321743b886190fc6214c3788c59150d0d7ea59835f07bd316611283bd0bc62ccc134823f04ce0c24187831300b61fac4fa899f12561f3c3eb857528c60d3c9c38afa970726ec4ef8759249209fc3d04b499e263e8a4a7c7590f323a1c5a748f1847e51149ba437586ea2532399c06316c9013e3878d2a80072a6402780031519189678884908aab44a429bc971122913163eb8f08850b19645e18b650ce1000e0018a9484c315d466d4003809e000c36786cd095e429c9b78555050a09821bac8f103a10a1637c81e50bd22e142f187331c1214dc60d81e5098a0dd41428a86898b306c53c8a7114ee29b440487eb13ea27ec4f989ab116a39f44ef89bb17da34a48f287a118ce597c8b79113225230844b6909e86eb306ca1f8ae707d62e0a130c003098a306c0278e090aaa4dbc85386cd095e1b3c2f485ed170a178c1308b1b14ea28ec58c8ae3063e342c6828cab24323ef48d889f50fae2af45b28c511e11098660d81e50c4a53041ba8261050a2b7c5198ae5153e0c7c37d82db23624d8c5fa90bd24be10d48178501221509863f589f513f627cc4dd8bed18ce098463046259836) (ReplayFast.packedGroup 6 0xb2c01c92e50de2003c8cd95170413553c4f88a8081a74d444e584f5095a082466080d316bf1be47dd42099982179c2b893510596560c1b5959504d600fcb4882a5232a08249394845a61222023d8c3d9007d190e5559227158106fe03881bf096b5264a5e8e9486bf4fdc59641bf800613cc3c38071037e146c4f741bf89e6000c3c386ee82231dfc1eb885280e32a541af86bb000601c425a81110bfe18ac3168627037e1ec43218c7901e600fc1ed836306d62d7a3d8cd75007d06fe00184b5037e0d0c321411186be01c4001884502221ec432187a9174e214a088c00306be01c408888450f2e1df43d8885307aa190c3f586f90cfa31e44fa8c1d27423ad454b89e9900a20523d8c7b10c8521163b8872323aa50b4378878b048e00fc3d5c3dd1f4d04460018111096b215c428411180060d0c088864286871ce49a841118ee21c8c905407186be1aec00180710c5618b430c81110e6a215c69d8b850bda09bc25a4111800601c430c835f0d76189c316862b0bfe19ec1a187ab0fd627cc64a8d210fd627cc64a8c2d13ea30744038111108a4ad401f82c9103220541b586f9085210947c8832b0ada00b40b948458fd627cc64a8c2d100e27f44d289f5183a21123d5ca97037e52f430c862d0c561eac6e993510bce31e416784b58ada12d43e34845902a442c01f86f90a8e3e423d5d0671ba6104463c8688837f1dc44f441118fd627d44f98c1d192a3c447438d59282901c61af867b000601c439a8d3b170a09cc344407186be1aec35e867b000606fc3f1834310a61ea43bf87af0ee21df434487ab152e214c3be87710efe1d2c3f1807116662114088827320b521163cb87eb13ea27ec4dd8a89150a211460e8eb519165052038d4bd0fd627d460e807119de35746b4c429084a0cac72385dd023235a2677c7eb13ea307463fc819173f0dac5cf407180e21fac4fa8c1d297a56023d5d4bd152e1a2420887eb13ea27ec60e89bb0f564d44ad68b9f807e10a4b0f84248f571fac4fa8c1d082256021a1c0030fc60d7c35d885f06861eac54b8b9f00e31fac4fa8c1d1d0e52f43f589f517f201c402d8d49150d2e7e54b8343297a409a3d5c343202d10460de935086870d7c33d80030f621a243d5885f0fc61aec37886ef18fe099c0c784f52a66003c793935100f2016454b87eb011a27d44f98c1d192a3c447439415194a2a1a0dfca9700060d7c1a18411037d04465998739059e0442208c4110cf62112038c07111874e04540484596661ce423c44118cf6230c3f186bd0fd651d4544841114b229d45cf8aa6882327d45488a870aea418a0dfc343000621143f1835f0d761af433d85cd037e230c20883d919dd01c617387eb13ea307440c807106d60c4c1854cef87d652f417387eb13ea3074503881906d601c41898eeb06160fcca3e84c98a1a1772038ca89151e1fac4fa8c1d102a20641318bf915221c243308a87181a445c6a48d411156229c89282e105c623140388a84882319ec46194bd0fc61aec3f589f5183a3c4474387eb13e632544fd89bb13ea307440a88190992342ca0a82631c2e141464587630ec22a0c6ac93670c0a2d8a0dfc7e30d761af433d88c3297a1fac4fa8c1d17f2008450388152b021be41ec83d728ea3c04544803f0efa1a240df80092a56177429887c7289610448fa8a91150e35046a48661274a29d2461c7710e463dea1a1c003108a0d7c33d85810bbe17ac9a88c79206e52f454b800306be19ec63c87e30d7a1fac4fa89fd183a31444d2847910320dac40a8c79206e094ca1d958107d60b3c1ec83d728ea2a2401f953d0a8e14c4344910b0c7a17740ca8605029a0424a95842d00820d0c054815b11be230c5ba806f0e1233bc53b50378ee23dea80bd4bd202e2a5a813c00310be419a80bc00306be19ec42f8cc10f624d4423c95809ef752246dcc6f123361a2239ecb850e7a47026bacc7d1d2203cc89e442f89e610bc0bf4d5189e64e72693c725207505fe748878a820719644038819142226b48618a0b1252260c22c8bc519e616142c687190fae15dc1a8834f020605fc888494586e2201c60e892b244e0d3c37c903686bf2a541af8a8c87672034693435f876633843f589f5152e30746fb835e87670d7c6ba83b3128a2e969dd8b84928b25143f5435f86be2a42369d3d70b390ece6a883b306be1e5c5d286c920ae27d46dc86d31d6936e61cf8002974b000c1d98ba5073f2e1439e839f1a752e966a887eb13ea0d7c3cb8ba49aa317a46a84d059a0a2b3a68bc5d92d25251668b8a8c8da7415c4fa8c1d128a1b4a5d2ce091b722e9475acb2714ee2afc8da8ae49b732c545708abb236a29ca5d2cc1d135637dc5758ad9174a29f438393bc9aeb000c42b8d5186be34de84787ea9a2f27d44a2cc1d21151b4e3698b14908f27d460e8a91152e37dc369c805157633fc53943b3928a178c1d94507901a35021d9c5070d92000c1d989450bd21fac4fa8c5106be38245c293bb1e0e1f8ca3a8a8915222a044068d4115c229b452889e11569141e00183b3128a1b4c283862b0c5a55cc4234d05961a2b84b3c8af098b32b245658a6b0aea349a616caa715422a74a318d06908f2e1439e88468a0f000c1d987e30da625142f487eb13f626ec4fa8bf906be38245c2850704a61cf49dd8b4328ea2734423874b185a)) (q (ReplayFast.packedGroup 6 0x1c410b800316861f8c6ef93e89d9f3b3c55b4ddf94ca1fb44fa8bf91e1251d45438ddf1ae53d46587873315c93c265528aab153e2aa45338aa11d9f439c90c44f18076002c27880fd0bb9348e53991ad24c629e210bc0d300e2085c367800320b21cac33d8689032a1eec82b8a81101f2a0c4fa8c511a45085e06982170cf61ec45c2421781a6178c06980031d1a000c10b80d3101e21049954e479ae61f5c18791fb150d203e06985e900061b5c408882b0fc61fac4fa94751686203c6b98a650fd627d46288a830f9e2fe468c8a871b922a348738a88901f203c7234ddf9fd2377a687ca8714ca343c515421781a6000c10b8e8d90b63c8a6b4ca730cb229d210bc00301a617a403886cd042e000c06987eb1ad217a4a3a8b430fc635ce5438a8f151a35cc5444e47954a2a9c54f8aa11ae719646a04d698006034c2f480710d9a35a410bc7e32656000c5c285ed104220940db80531f4a391c01d857123e22754007830f061201d410b8d729c8f543c106803e9ad327d400180d30bd21b5c408882b101e35a482384f516862e144108fa5001e01046efca650fa227d462887cf150634645438f091b922d945464d69970a17bc74682692675348e68c8a64901f31445fc89ab0fa21f3c5528aa7153e299c54d880f06323c349aa8f091121034e54b87eb00e2034ca5e89f5183a4d7a677ca810fd627d45498c1d15221bf463fd22715051e4601d80390f212e7e13b830e848700eca6e4139954e2aac54e8aa1234a2aa2069ca97000631fc3c4813901a6090c5c9867b007e2ccc7c9826d037a552c78189f5183a2064677886107b22e7a677cf031fe227d263fc13901a619ec63f8ca58bca435a63fc6890de2099c5994b938f0e08345994b5f8f0e3aa2121c13901a619ec3d88b32837f19841d94139827201c45ee405780ae13246ef4139952e034c12186c3037e000c3c487870cf601c4420884d2a961fac4fa8c1d007e4f54344919b270a2db437a84ef16be06d40de800f006203dc03c8059023e026409c834506152d7e60e8c7f2b01090e06981bf152e19ec00187870f1201c436a8cef0fd627ec4dd89f5183a1d2c121803f27aa1a240dd958100060f6433d80710daa1ec4a73881506d61be491a8689035e082c998842309de46fa121c243024200fa3d8c1b91f25090e3e6880715162a9c5558a9d0fd6154c4fd89df13761e943cf86930d2a09fc7a89296837f2a5c6608071037e000c06987b10d8633bc3f589f51726307433d8b5f2a96205440c86f906d61bbc3788db90d1213bc27a8239048600e44cd959b0062003c03c830b00b20cac0524b5f80e21fac4fa8c1d01a6000c33d8b5e972713cc37786f9183a3eea3d8c7b100e21b5406987eb13ea3074a5e867b102a1be434481bb04511ec6069867b000601c45c98d232612000c069867b00e233bc3d88d230fd627cc64a89f5183a35a401c8db90df2281c21980310232044c0a5808d102a201c5538a9d153e32945504d6980e2000c5c9803f0daa0b1433d84330bfa0464089811f2d22108c2ee86eb246902d619480b49a471fac4fa8c1d16bf22044298b5f1ef533be3f18002972700f4279820d0dee1bbc124872d001a15cc6918e9e8f63034c038867b0fd627d460e8845297a1ec24f7c6611d9d1ec63d89350908b17ac9a890d72a6a3e4a3d8c8150df21a240de8229aaca558caa7420d89e6272a0dfd4bd26bd034e54b800300e2034c10686cf108a06fc3f589f5183a08a43d889ef0f1200fc0b38b33059610a41b5958293df52f4a4c88148f630a8c3d841bf8f0e06fa422c00300e2034c42988450fd608a47c592b4908b01c410681bf0bc227ba106ca9701a601c436780030fc621143f589f513562fe460e8d21041a213411483eb1726201cac188151b3e0dac7238af115c229cc6a48d6900b6082c20b420d80e221143f589f5183a06fc10686ce908b01c40df87eb000601c47d390170f1200fc090884d0e96034c36789f513f626ac60e902707d60794ac1836b19de2114aa789f1206d33be1948cef084940de4ef8aa515562a8c9638b83187a1e843cf825f056e152c71b502780e208a280bc00300e23e9c06986cd10a64c2411487ed292a0c4c88e8b429f4f179c0df878713df13cc4f740d3952e000c069886100e208a43f54f91a316184275acc6515190ede5c08269076d34ee09d814501c508a64fa8c1d2a96536c40a8819258e1c341b88ac081a7034c03886cf03ca22041f58d3b1c1252f4a4c8eb5165a2c7c58a8aaf164e2bac3f5874d13ea27ec4d588b513be2e0ca3b8d290dba1b7c3cf87a10a3e44a411485378a6e0ada75ac071037e34ee00188411a75391e3868a929a7734ec54b4d758652552269dc07101a61b3c3f589f5183a0832690cb1b161a2a9c3868bb9900e20525c9caa515562a7ca31865927824e2486185872b06097c0859124841b560c1b584330bfa0834422954f13e22a9454f8a670cb24e22422cb1b13e22a9a219c4ef1725034e2ef807101a638243668845165a2c7c593874d16122c9c58a8b2d293252f42c084af2a7e1fac4fa89fb116a277c36e879f1f1a147c2198bb9225133be1058308908b01c406981bfa93252f467a40d38bbe2a5c00180710d9e1b340df8881108a034a616c2cb0845034e3f1884101a64d442f389cb09ea33045af958306d6) (ReplayFast.packedGroup 6 0x4ce45448d3f15212d16a5e9515168a306c62c86fd19f248045454dff8796223a69fc6611d8626dc4dd8c1d116a288473a90770dbd3166b168af50fa64c8a5a2caf728d2508486f40f180921f7c292819f00921b0435f80210cf61fec3fc8b4520f6407c34481b5266213cc2778c59006200e400792e300f203c48fa80a500b133e63b68d8e98b31e4c6dc4a4f88b22b6a4d7c26d04de0c3a4b4c4591b8a4a444db41898312205210ac21515611ed6a9b8a988b5b12242a98dfe8a4b149454b45a5824a18da292c52525560122292c19f2ac10856b178aaa833f2a3c02487db15322a5c02486b9151a012436287df150a2a0402482150bbe1f6c544819f1515085602487b500921b142d682150fbe1ae43ed948f0d8e196429285a512d22a7ca318a9d29ae11644d749698cb21b1c3628969149e2acc62c8a6b123a27824b4c6c712d2555c32c87db144e15d4a3a891714225882513ca53156e29bc18a82db1a0125a65288a6d156a4a844f045a59502012436385ad042a1b143ef87db291e14945428a891c6619643ed948f150e339467c874b144e115e52484891c661964515917912c2257c4b48a8313562fe45f68bc9192a22745048fe508ae44642d28d3e944f0ccc7dd85e5076d149632c80490d8a1f7c2f086d70d8e00845138aa114962a7ca318a9d091232645148a670a4a25844c691790b4228b40468f7102de17240714a29865a2efc6394a278cb2012436287df0bc240ec5138c5914d6282c6cf4a27a8ea416c54486590d8e2a1c22c8575144e239c514897f1852291a82dc86f0d8a1b1c010833902de1724071865723ea05149fd505786363402514c45922f24a444b04a279452289c16d81a111ce26a45e2503b865a2efc5428fbb1511409e0b785c901c647d40a284269f77339432c8a8718e71164185830900b606546394d59831a003a64dcabb27ea4b6a40ecab30eda4b6a081c81d06e20f0c5cb810315b92e5e2448c9a903b2ad481b8ab6842b0124362881d1d9a26f43ed948f042926f65508a9f153a40dc55142158d8a2a1454582151ab21b1c5458fbb0d8e1964545927b200e26ac5cb8457204e40ea10ac659151626dc4de89bb135630744d28a2108ae08526acca11131e35645444fbb943a3eea6acc6031ab13eee93d90071be61c5c7dd503ba11a294a813cfbb143e263c69f86091ab22a227ddd11f149234fe32c91fd1a7e121c5b14b9797f22e5c5434ecd8fbe012269fc6930ed22d8a10ad27b200e0854814481d80921ed635c8a8c8db751943af956e8b5b2a3c54b8ddf1532012436286b91bbe3eec2d68a8d0fbe1b6c3da8aa915ea2c0c0cfc603033d1ed602486c51f761ae454687df0f6a1b6e3b686da8f6b012435c8a8d0fbe1d7c85489b71b8a2a222d6c0490d721b142d68b0d16322b8c5688b1f0e0611646fb8b4b1d8d16b62d68a9700921ae46ef86c52972409c3da8a0b17da34fc40e8ad32c0245ba40ec81d1552385c9ad81029a7f2c3ca03916e8b5b2a5c02486b9151a01243628a85150e11642d68a91103b1164381910f1a7d16b602486b91bbe52f45588ed51d9a26c45cd8c051426163440e805b06d60ddc2d68a7ea06f180c5ca502795d62ad454f8ae515c22bb4767870325d9405e7d38a889fe31164a2b4fbb9bbe012435c86c50fbe177c5448a8f1f4f382454c95e3150a2a5c64489b7135650ac8388a8699f333e46444f7b8a7223ba7a8d31914fd3c26a1e8b169d9f2b943af8aec9bbf1f6c0244d7f937235fa6d5ca89151e2a1c54b8a8d150a3ba496b4d7f99122a123c8c7911f1523be99b85dc901f161c2aac06b0e6514f647781a48093012454a451f9f3e2be20dfcb1b28d22c8c0df8a788a0f198454743ad94ee346455f421794b2296c3308a5114a6296c52381238aea0eca069c53d09ed012606985e3009219ec5c2874108f2000c06985e3009219ec0918b850e8241647818a810d1206544074123970a1d0433d8daa809301c4367821701a6000c02481230fc6216c2f483eb03ca2e149f483a9289a094c3f589f517f21d2c7848d7f0fd627ec4ef89f5116a2fe44d589f31c12141c1d68a768a0f20346ef86dd0dbe1e843cf84fd0a3e08ac2aa82b6875b2c3c58c8ae515ea439c5e1412380e2085c36780d3000617a45c287e302460eb40db850682471fac4fa8bf927d2048c7844e47a2a215ea6efd469076629e26b9cac124322aea2c1caf30e9a2bda024c04900e21b3c0698b85075a06dc2f4821700061f8c283c50706260c22283ca811522203472344e19a822ada091d475168635cc4068a908093085c70480710d9a1b3c06980030bd22e142f785070df2209c410827504e21f8c42987eb27d20ef44fa89f328ea26ac5fc8c51116a3c240248f8b07ae048c1898a8d150e10b43399195003608640f1800901fa1774270858314ee29d453c880d13dd160e17a83519a922a22091ce0902460d4440683b3150e3e6c7f48d410b062bc45b282fc86a32c3c5728af521ce350a024c7eb13fe22744fa8bf927d238245a1812306a2133c02482ad152501261b680488a0f034c0018ddf10b633721a8cac115762ad47678abe824729dc536850714dd01263f689ff113a0ffc4fd89bb13ea24ac62889f31c1234640e981071ea220341d98a93069e0d442c18049045a048c5718add219636026efc0d30bd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a3c546804901ce21bc40085c50b722a1c54490a728ea178481d465585a20884111818d03c60a8414f87c90caa10aa853c6590aea251c4db810f821e2a127facff5021d2d7654680e700922a1c547886f100216e43ed8a99100e2a245ae8a82a0eb51ac48b40e78fb6039a7cfcf9f143d40de5848aff16024c7458540e781ce2a3a7fccb3515f6509c13040e7952e039c3da4fdba4362b8204bc31700d2025c9bb4b5d8aea196447f887925b628443b4876b0c1a260c48b88b70b0a0b84171913692cf15d482188e596ba2872087c5750cb223945cd84591b8a259c338874b2601015602a810f010d039e5478a8b0fbe039a5d0c7d717420c2a6efd0cb0b39039e3cb80e710e23f6c54049259bbe2cd45638a4514fe0b6c4924ddfa91e326c16d8ddf1ff1326e5378a7d1d9a29a2081c81d0206326a80bcb35158a4f7ca7c4ff995f6509c56290ed1485377eac08a11122e15d48f68ab681cf1e5c07387df15022a2c6ef8fdb95323f6c54b8c9b15122a0c92a8eca9fb72bac5768add156a3b3630192da9bbf2a9c58f8b2128464b6c55e45cf95322a1454490371519039e0738313065a0cdc19c87df0b9d039e02480e705a234060788ecd0bf903c628d8d0081cf01243ef80f101ce437c6ef901681cf012407883f30bfa146c28685130bba1f043e582970f2a00eca3e80fd0012039a078c04901e20b4419b8e331d9b047c08c842c9c673a442fe8d018a261f2a600c3771a01173ea3a85cf0202518c53394d7180228b26efc8010b9651d42e7810128c6292c53394d7145a0d4460045cf82022a7a078d5590092281c19687df10024aec07885cb003a0fcc74885fd02fe4e2c2b384ad09b10fce1d2932881e31f7c1968a070042173c1f9802d0e4e1434219817f0d361774477874b0e3a036c02d8a8f150e2a2c54485751a9225fc5f68bc9192a03c46fa8ff9162d03c6a13949a809303c42f48048979b2a8456e8aef156e2f3451a4c4594e61bec53b4c33a8de2b9a368c00b01a61772024c0490fb61b424ecc5ed170a432413a88288da303c42f180f100921b443ef87f5aace1ae436086bf0fea423c86f94e30eaa04045508a4b153a2a8c54d84890c06154c15a902513b21e923fac7f518333f6c2f690c88da303c42f180490fbe1b425b3c42d290a04ec62d46d19bbe03c402486d10d961b1c5479475137a2a3452ecc191c6526f65558b2f16362b9c588880b0cb23b32368cddf01e2012436886c5137a311486f9075264e2d9a4deca5d16351b466ef80f10da226f46708aa716422c3452c8a75284630cc55e4f2395762a945398b1715c22bfc51c83c317992da64c18963131e26942c49101097125a63cb86a910ce3c8c37c8e09183647fa3b6c6590eaa429c8858969219e443c3b687110e1e11642a992991542371c5b48a1ca19f29bc8678a6a983319643cb86a910ce3c8c37c94c128f63f948878ab115fa2b6c33b8c18a21f443c8854969959a25a4577510f8cb21db422c91ff25aa2bba3b6ca9d15961db4130510b95922b7456f91f917f5437e0808aa6988b1e5c5528a7311f336fc58b48cb8cb2311483a932725ea0404a718aa11496535c5518a9b0eaa0ad418a8603170a4c5c8768c7b04a6116c45588a51196005c0fd88fb11f22fe45f68c951fd2464c04a8fd0a0eb530486f8ab114fe298c33b8b2905b641d286fc79725ea0404af48aa114962a8ca078dc2988b1e5c6224ecd95ee5084a09937a94bb377c0788049137a1b145558b2f162229e452e94691016196416d88e7135224746bb89e10df21aa456049bd81e2178c6ef8f3729c604044de4ddf81e201242f190df1bbe1b2c76690f9151d44067e8863b00b6004488050f997fe3d34a2690f89bbf377c54750df8092437c07850f99c6659b27a6d0df26564c9c4328e33154a2b3c58b93f515c22bc44058f4c9c672a643aa90f915422a747198aa2a1f31d5471a8a1f13722fec542896308b2568286fcbff1525433e3018f38a14f1d545598ab7157238ce8fc8dc49bbf01240788bff1bbe2a4c3a185e30fbe2d9a3a1cbff10ce0cb43a14ded95422ac45528a4b15462aa454d8603056a1bec72b4ddf809203c45ff8ecd26564c9c4328a9316cf2a045458a8314922d9c54c8a8910771d54301883a96cf2a3454487110e1e196454c8a8710161d547198dc70c0615d499a8991143e288c0e5848d131e245c4d28fd1009a0a245b34bff90c62e92292cae31bda2c7a078c0f1151d0d4618d8a2a81e3377c078419f80b60d42078cecd0092149436080f1033e177caac419f8092149436080f1033e540407880490a4a1b0435f8021033e429c5ff856f153254448674bffa8ea437c5408c4517fe53fa86fd62714cd15be43985c902de0ce42b7803b23e9433e5338a7f1fc621e45344bff86ee36fca728bff1489429ea718101211e53fc551860308413fe66e28ada8f6b1ed45464c5783420c5462b4d7b9666367c1298a111416260c4b18bed1a9235ec7fc8836a11f57ac597508d853e078a845cb2d0eaa2cd2841cb110eaa2c5a49fce5d047224fc907507b8cb22a3283bc873084941c628d8748930f2bb457e89871489407e54b84b1151935fe6bf8a889fcb306c3a68b2881e3377c76680f09f772efc7b8d2e3084d34fe867869281e32a5c07894bd0092149435f819f15322a145408c1b1526) (q (ReplayFast.packedGroup 6 0x4324a1487430fbe2a3c5e68ded9bda2aaa5e6ca8715263f945448575153238d450f89832692161a5b3c7db019e025c02484d1130f544c5c286a904e209d42f68c09066e37f45b3821a89a338243ed94c1019e1f7c268492d8df647fa268d475150228cc5e78b490aea251c4738a1d12fe52342c38a4500d229fa067c7db012e01244318e750b16031e392886310522e141348b6d0bc645e43ef826f1d4612b43e1877504e643bc2688e630b96078440084db018e033c37a81930bb6554a268c8630e4a20a45c28bff28ea178c8bc87df04de09cc1b58ce115022f3c08087c30e961f2c2688313150e29944c3880b125a2f344c187d31a1d134640084d1044539d604b85e3012e2ffc43187db009239d48bc9175150145e62f685ef170a3134414826f228545d673181009ceb1f7c73a51438f963a8c2b64e75812e2ffca3a87db29823384431804915022f3c2c58bff10c604046708a331c1217bc5c28c4d059a20a43e18ea306d609cc3a587950542086c1898a65179b261c41b8a1f1242245c17d857500d228d25a4cbcd14dd162e2f687351959025e3ef809681cf37ec0dd8223043e0b140f1409781ce025c2c5832d169239d47fac5e1177d39d61848d7b837a2cca5a4ca9715124aac02480e71af62a1c3ed8a1b1692456c5514b49951e025c6bd8a8725562a4c6cb80a907d61d54aeb8a1f143a288c4c78c1d134a2d245454d2d8afa34b26fdc1b523b52d26816860324f62d226cbca8f15261d54aeb8a1f144626945158a8b0c0637ea6bdc04901ce025c2c5832d07e631e42fe8d018a2e1a0a51ec2db0aea367c9148a11291a45d44c18917205e3fa43318665110d28de44d8d9e93a728dc7fa8a3c8fb32c844e991428b17025c0738d01152e2a243ec87db150229940248a870aea286c4398a991526573c19b88010b8a3d3c54287550b1612246bd47d98092312c3ec8a88989716e439188790f161a0c2e2856b218e44d462547d995022a3c3ed8a87143651d45328575009216e41bb8a2b152201a433087d911ce249c4bf82ff1b2e30a2680ca9701ce012468087db143639d454f8aa31542456c5584e759512039c68087db1436012473a8ae31602456c5904e7581ce34043ed8e75143651d404b804913a62a1c8b8ca8b22b715d491495991be9274e08081e5161619dc5768a7f165e367c508898312c6245ca028d111a923fa433186650892291402d88830d06228486b801502d2443c56d855313a5443e2e592fe9ceb286ca3a8e75221e2a9a73aca89151e456c56f8aed14da2b9c5728ecf1bea0ddc64f8e74a2b7450c60d95d7143a3074ab25143a9e22ca433092d09a03025c07380490fb644dc6808a8ea26f1c8c34188792ab244d6438917d05a2131c3e54d01a8ea1f6c680910f95462a84a318ab115523fd63018f349a03012404b87db020221c41688c03866e340204bc097152d21e67fa903482d717240b5409795022a0c0738c03012e1f6c8878878a23b1d54976510f8fb601244378171219a44045408d7f9506431454c8a1b15122a1c2ba8d7f151d43160dd833123b535fe50490c51e962a443ea875f1afd43161e183711286284450f83fd244e20dc15386f9218944062e4833310010c060348983124230a46cb8300812f025c3ed8a81150621e65478a9915261d5443c40979806025c07350358e461a0c342850b2069025e02487db02e2025a0b5c33b1001025e8678e5f027e025c43785c910020cec01080dd02d6059463c80fd0d06002c67450cf8bba2ccc28587390d05025e54194751502555c5438a9914ca025c515417190de17142b588010cae05c40b58b33176e31e413687ca89c70db416d8069062e138a601cc03152d433639186830d0a142c0de81b526613fd639186830d0a142c0dc81af26613e1628586829e97245c3308a909d9b142c669c69b23361bd2601ccd315011b6e5418a1b11fe284436d89830e46300c3414cd38fb62a2c54188ff14162fb45448ecb15311b6e5058bed0db62a62492ca1114162fb436d86771652198448b48bb943628cc6f4892511763cea492ca1b1d9a249439187d30d0611246694f3baaae2ae4538809716153b3650d9621124a282c3308bed28ca2ca26f4ca37145e28d47668a4494672b7c56e8ab515da29b451983c31efe3d2c62f4d97832a3e12669cde92b01300e22494c281cf039c54b4c018aea19647fa40d590de171440080d502e116e643985c91e75115e206855f007d039e54680e7151d0c6ea3484b10ced039e0738a930fb6470a087c47f0a8e1352073c0e7009221bc2dc8313150e043c96c832d066e0ce43ef8a8d28ea084422b946314ce292c516831b1539115e32c8457159629bc6008a5288af201c853421195e629d452c8a3b16ba2b42087c7df15022a3c54680e70b72300c5448659100e2a1c43780490aea08441999475128e26dc08780d590de15ac66980d5219a13742208d96842315d4403886f00921f6c22b817190de15ac32b8119166605c401d8039042240ee3e587c90e521e52601c0e70b722a1c0248a8910de171440385c90aea1f6c22bca99214e51d41988457150916e62dc8a8096bb15d418dc31b180516e65ae88070b71247682b8a528cdf01a41bb82db100e15d4473897f1416247461490ad0cde0bfa739c2d10442088c0c6934b038a10b413a8e728b73) (ReplayFast.packedGroup 6 0x30066008a809c6b1c8ca444c01917e2a1c16d88ed0bfe0b9c3ed81010d8e38d44b388631252398c06394c115122a146008a8c92cf2b1457d8967166938d616d82e7144e24a408086c7018e530454c8ed920ea287a513d01716112676565836d144d24a643186b90b1523b64768a80920f3fa414248ed950e2a2446cc5751c691e8e57e92db156d184636387c28b430b2c0dc894e826711c4018412f8cca198c33088070aea04bc38a82b3205a28445098a0b131e277c49488d90b421674308911d0265184629785230f4504ce0998611132e267446b88bd00960efca7548d98d1e48e2097c80706da0b6c2ba8cff1422282c4c1898f12523fa444588d9120e56dc02580eb025e167a0d3c8a71156220c476806305f60bfc18a81a6a2f31d5466d51759e1a45145ba915180d6161a8a2c71103462f0a454c7671151438e00d90e2a27720aca464be7862a2f9a755c6fb1d55399619191c4808b18c40224827904e3992897c3a5268138963cb8e249f930c5c7e441f38a5e07ca894c8032419442e1968a649ce721d473950ef81f64c0a871c5c12b153aae4048eaa82573b74095508f8c1644ea64cc48f1931416e82d85b8a0bb2014b224fe587a252b2413c827225d073e33281ce8c93192c324442f8c5610ba7cfc3d12bed394e0178e529f131604a7e4f4d8cc24f0a766c31922893b2e1a38eca8ba71e242e9410585960412712c68d1fc90c16332830489fb146c712411190be0442172c4fd05c93ade27e91289ceb21b482e4e699056523a2fbc2770bed391e5ba88a7169e073c4414e3585b6201c705d0e31b3d253e19a92ae88bf382c22f40618e2200043f589ff113a27f44d289f3192a27ec4ef89f517f24074302894f00c20efc1568c478f4a18cc20043c187820544623448b8fd627d46288d19032a0c644ff889d1f4227f44d289fb137626ac16d836d03a601ac03189f316d2122c5788e2315ea0ecc6c08b6f0aee454c4438959169e166c2a5863489174d54142819b0e1e2f4c45387570916220a711c72b0d0937f666789ff113a27ec4dd89f506320db45718ae528ce20346c08b6f091e391a6efc1510c66377a5e6c60502a218da0e7c759039e1a525b4c75922a21a5245fc06515291cce03185751e1a4d540cd8733117d26f61e2876b1079261e3018e50919715f466789f518a234644ff889d13560db416d83191f124d540cd8d2d1182243cb33806e89c31c8c3c5419f9422033ea3a8916812f13845614065812e178c3ef87db012e067c99380cf00924aac4658da100ca261c5e68aa715c62c0457995df28462b44586880b137a154c2ba948d08b20ccc50f8b6914452f360678097033e4c9c3ed92ab119601246d08f4d00c926f60678097033e4c9c95588cb1bfa261e5558b1b10162f32032c987015226f452e8ded154e2b8c5808a752bbe508c5688b0d101615d4032948d0aa6116450f898312c6263c6f28589097212047344ded94ba1d543b68ae127ea2b3c53985751b822a943e68cda937b26f453c4da18e561a0c76686849197067c04b88cb265636840248097033e232c69f84af25561f6c99380cf1bda2a046feca8f16cf2a243aa8b669bdb2c145558b1b15ce51a457b8ac1147e5084588880b0cb205648218a1f1446260c4c78917134a3c342ce82e105c618ec711848d110e4822465d2ab0fb6025c0cf80cf0092232c5a482bf2ab12d269938ded1bfa202c5a48a331f8a3f8c3aa83c327362c026feca9f15462a84a318a9b145a299c301889496931cac3418449264e202c5198e35179e287c5a4898314ca30a451548cb895e1f6c04b819f019e01246fe82bf1e6e423c46590de9bfb4aac3ed8097033e4c9c06789879bfa3c8a130c80b05b6261c55c8ab70c0609826fed4751502202c5e78a33291a2d2450f8a250aea245c44e86591d6d37b63bd8aaa9b430ccc5c2882510420c2c184807504ce06c49ba4d3f8e561eec34242bf857e24fe39589e70d090afe19d85cb0036398c99385ed0bde2e144128821057e4b94269893f09be0ed437a4bcd960a2aaca348af715822b541e18b9683d32bf45908b29158e2c2c5978adb0e9a19842448ec30aa653ec69f89b90c0218144ee81e9056a0ab493a45ad9c12251a268d4691646508479a419f812e16b44328867019e1f6c0248b85104a20842688bcd0fbe30cc199819f2aea37b20cfc3331532306c71a8a1f150e260c0cf830a986706f43424bcd8b5a025c06787db0fbe21944338a991502306c5448b679c6a288c4d28a8b0c0618dc515815915052976579876d15e126f655582db1379261e1e18dc71f3e2d223bdcac1078630ca357cafd148a29fc2718ac689a3025c5c285ad1042219443380cf0fb60124268877b0fbe2a645408c1b0d5e0cec7049475298238d450f89171526261c00d8a5d1799261e549946b15c62b7c56e8ae515c2180c6d044d18fb616b404b8821170a219402484d10ef72a044e1810089a3025c2d6886510ce13422d6c0970bc6025c02485ed0bde16b439f8cac8b5b025c2f680cf0fb601245b385ad066627643bd88008b5b261ca3a8e0929821abc73187df137a2f342d68c1b1bfa38d450f891714bb15d45798a5d15e137f6a3a89bd154e297455245ad962e2bf45908b0b0cee16b456d4bcd95c62bb4767910b15c12d9e04b8b850bda033c3ed8b6713b2))) (q (q (ReplayFast.packedGroup 6 0x230403640cf80ca17fc3ed822717fe29fc537880b215615d406742278bfe2a5c54192db153104be53f8c9b14e1040e8f28d2909cd031e54a80af917e031c0578a810c32185c30d85ff02062a3c21087d50f9a19643308a8715320c6c113812f152e0ddc6df86c115262a443aa8835143a307440b86f91f0a51fa097c6590fa61f340978af0844f0b9c3bd82270d7221e45484227803e0b9c58a8af1159e28e41bb9679131a3144113892314ad0c6e43985c5063636fc180c3370d9620020cfc16f0b9247d2081c5e3020504be5888dc1159d040e30c85ff02062c8455e92db163d040e2ff86310c32040c3e987cd0c2e0b9c32c8661033e0c04097960b1b7e190450f86c1131e184457d967915b11846b058a1d183a0b9c25e86f90d06142ca3f8b2315ea3704569412f82061f3457e8b2f158e2cd456d9679025e4d5c4c643018602190435c887926b62bd43088ad28c83501c5788acf0c2320e45ea967886032c5c59486b910f1067e32c85ff0c32040c3ea86170c36067c54c960b1b7e287c32089210d9617144008e63062618445448a9706ee0c045154611962a0ddc308419f8cc219640cf907b08961be43918b2725ba2afa225c7a3007d067e01f8b1716521c8c3d140af917e031c30c80af033e178c58f419f95c62bcc2ba8aa706ee2c8440582db11ce282c8d540af917e031c30c86170c3617fc0578aa128c62ac401f819f0bc62a7c55082e71cd2112c54e848928ea4dea225ce6928c60c6c5558755106a287c7068916833f2ac454f85e3153609ec734819f153a1224b3c937b193226344c782dd05be2fe450f8455107239441e388bd169e25cc44384e9089610fa0cfce6905ce067c555866f8eaa20d4067c0cf143d067e54d8aaf1cd20b9c3d186f9033e3b02057c0c70bc602ba19ec33d100102be45f80c7015e2a5a18dc77b0d8a2362057c80705ce186c30b86190bfe1abc5438873015e0c6c48e866f11f2246457886c129fd23e673186bf11f119be18d88070cde1b04365891915e1247643985b90cde0cdc40086470b8a007c01f82c50856316c110491985b615d44c08489282645e456d466f900e0ddc16d82e71b7e19dc61394e48637201c16d831b1c1502be40382e70d5e2a1c16d877b0cde2a242ba8919129659e405786b90d8a2b3a057c8d90aea24644a38981129628742448d0515b6312c05748d98b8a15ac8be801d23e51dee2dc816f0672172413089248cdf0ddc16d877b0d8e1b143378a3514a6415c565466f900e0b6c2ba89810cde1224518477b8cd60ddc16d82e711b200fc51a877b1596007c45d891c8ef717143d1917d22661be43bd8a52924b1b1c01091f492471b1c45dc3371ce645f2357c1030d5e1f6657e8ab725b62bea3bdc31312451abe2ba82db05ce259c403891911ce251c4a58a0b143a59e425e803f0df21abc3d1877b15311e8e43786c50ad6332a357cab320862b6a308cabb19fa28e20d3c2c70c21040e55a8aed25b62baa063c8bf034e2a3c3ea87cd0bfe0b9c32c86610fb6031c210810315422a7c5518ab1154a2aa479088350eaa2aac35c9136820719643ed80c70f461f342ff810315fa2bdc57d87551b1a56d2081c7cd0fa61f6c06386590f460b9c0808a870faa17fc08188e50d5e1b044b487d9124a22ec58249698fa61f3459a8f4916592496173915b0fb1040e0818b0b1b2e2c22081c2e70202040c3608925166a422c7908834924b0b9c51e87d88f470b9c49286c50f45249667085ff05ce1abc35c87a38c4a0402357cb151a0a0ddc73791aa8c4b21c419b82d11d4a18bc0a48e7082072c5451b8a38818f2a043ed8eb90cc219642ff82e7018e3b1408081030f462bc457a8afb0d820fee3958e2323361bc2081c7db05ce031c08087cd0fa6189433086590faa040c1fd88e50d5e1b046d0932316511abe58b8ded16210fee17381010d5e3c8c3608b49157e138c4e9410385ce04043e687d30c4a19642ff810311ca2f3c1fd8b05161622ee6e08acc87f719643e987cd07f62cd45cb8ad882071f5417390171bd20fec79d40c78fb6198432c87d50fa61f3417381031252382479b86c7018d040e173862502021b1c45d88e5020621e449288ed9b3e2c9a081cb15162e040c57f48bb85ce3c8c45d8a268c4b2a7c55a8add15be2bb40808a33078623945cb8ac88843559c9938e0887f71f4c3e682e72b0224bc5088983131e3c6c2ce41e98f9238543e141a7951e22fc2ff82e7034e07a43ed83fb15422bf456e8aef15ee202c3aa883519b6287c50e8a210af215dc4d689b9183a277cae18afb2ace1aa457886f912d23184633879f24ca148431243fb87f62a0210acaab15462ac43aa8575155e39a410a8df508421db635f922887f72a1c3ed81e90bfe15d41fd93271526389466d8a9887f723648458ff883d307a454042618672172c89941e999c22a1c54488d9152d069e54088bf18022a1c16d88ed0bfe0b9c3ed89670202098447281e915962bdc57e8aef156e154c3aa8a5d1016582c3bd876d06da0f0c3fa8a1f1442288c2bb8da1124226e44ef89a518b230e434a8f752b720a2431d83fb22a6069a0f4c261015215d43bd8b0b165e2b6c0f48f39162e1fd46d048e58b96006c3658efb0c5e051c09e8e548ef72394b05426185ce1abc3bd875504c124b63a6892ca02f2b1457d84e31485) (ReplayFast.packedGroup 6 0x1cf632c8c890d263e34246845c8cf719642ba8991091e268c4ee8a1f235e26f48c988b31fee229a292c659106a287c4d689831bca245c8a28f0d2399053e81b887d029e200c6d28525161a2aec9fa90831b1a4422292c8030cf62bcca118abd163643b4884870d0a4a28ec5088ad11cc642d233dc4b10cf646720a7cb2115da19dc5638b17165e0e04386881f142226b44c1814f101e30f2087c7e9018e043c431873c8cf7200c33d925518be449c0989173134519ee2ba88030f46326492a8c5f1bea0a3c648410f94ca2a5c5448a870fb62a6440185750cf62aec57f93f5112a33fc51c8a11142a260c4c789a51aa634142ce863508921b142e5810e8cf715d440187970fb22c0455e8cff1422282c4c18de517da30dc6a98fe918be11641e2867a8fb32a2c54187a38c0615d44018cff1422282c50a8983131e37945f689a51fd226f431a8ddf0c6d19ee30185752212284450a8983134a3c346a988892765192627a8f988c8f171435f88008c4b019430d8617065a21cc30c86b90cf6200486686470c8a1894164842b05461f22312c79507d2189229dc0650c32192454786db0a751d0e8ce8af08dcb3f6c5764649951e2a1c03286170db6186419688730c3617fc3a18afd15f62bc401f86e5059219247fa842c8e87019430b867b0db6186c2ff907b0aea2a5c546803f150a0b24b3c8459131a28a47a189ab005a15a43a5942b1d22520a29ac535150119ee36287428a6b299429a867b10ca306233dc7a300ca17fc33d960b143a307454187b591fe2a5a3d1c0650c32185c43786b922021d0c8668d7f152d1d0e43785c50ad620048e791f28cf7019430c8a988a6b2a3c2f18a8900ca186429a866f900e202c59a453580ca186429a853a8c83534455d453b9526407c54c4535950e019430c86170c3617fc5e78a991072287c541803f152e263c96e96790df21e8c54244c797f230748fb8d52884306ec6fd8292875f1cac3dd8d3f0cf61a22149c223043e0a4c0f142158bae2e144108efc827b1bec3a68b9b138e2e0c7ea8102819f215c5d240c7952a2a3c06780c7042a108454b80c7019e08541d784c70fb601947628eb90cc21f4c3e685ff0f6a04f457e8af715ea1d546c786f922c251fc6dc8b470de213bc8cd84e4827b2a1c54580651d8a3ae42ff813d0fb22a4c3aa8dc12646456c67c867b0df236e209ecec51d720cb435f8dfb22b62ca49a38a030a763a4c3178bbf029204f421144c7818e033c10a83af0fb619643e987cd00ca17fc29a8aa115462ac42638aa48a6b031c0678215075e14d43ed86610cb21f4c3e68a8d151201942ff832d0d72190413090cd15211906545866f24520dac1bd830b00b6161c5fc8983134228448148a988a6b1f6c32c832d00ca519c570872309c21ae4341862f219a11c40a48bbf23790ebe10a84210fa61f3403285ff14ea299c5378a6d14e235a41d78a7d14f2227c53586bf24521f6c53f8fe31be9085654780650bfe190436d87db0a6a1d0c5508215153d1d0e36d8a971512201c3ed80650a6a3b1436d8eb90bfe1ed454385750e861afc33d87d915262d146dc87551b821be467c47d9a82e2cba3a1c80722e22a62263ca9f10e20cb435c88012452261c6fa883915521d2c1de8723219a189426386828a6b2a2436d8535152d189635c8871065a1f0439b8fbb18f114d63ec80650fb63ae41f4862f0a8614d429f8a8710e20cb42ff87f50d7218944008ea50f820b3c39b8d5b0e851fd654387db0fea1b142e78a8a8feb2a1c3ec80650fb63ae41f4862f0a8614d429f88710db60cb42ff862510023a943e082cf0e860984897817f1f4d1d0e8e587430a320dac7b880308fb32a1c43887db0db60cb40328149028e04f4213842b06d62a2454b82d100ca17fc2ba874304c2008406d91ab00b6340a3a1ca8b0cdf19bc8d546dbaace4c9c3a1466f942228548108a2a8c8301942ff8a6714de29b42ba83af14f21f6c53f880b0cdd0ebe3ed81010d8e1892067c0cf151d04be290933c819f2a0406786610cb21f543e987cd00ca17fc06383af0fb604bc3208a8d0fea34fc59495f51e96287a320c0651d8a19643e987cd0bfe2a1c3ec8641179e1b6c55c8ac7158a2e5c8ad86bf10391b6e33087d5179e1b6c5858b031612410c4a28a1c825f019453f812f020235a453b87f51b4223945a446db952e1abe33286630cb21f341b88819142228544c1898f134a354c6a496791f4618d4021911b1e3d0ebe03285ff0fb60ebc5ff8a870cb2190435c86db152d190658a8b1725b62aea1d7c12f125235a2067ca8f019e2a02113d173143d033e5448a8b0d5e031c0328a87019e1f6c3208575044e2f3c2ff883b0fea34fca608a93153257645cb8a1f144a263c44e8a851fa202345418ffb0666172c6fd83af00ea01f443c800e875f0c2c06f83af21b521e639f8e4a90771abc0638065150e033c3ed8bcf1d722a345498a83149221e441d86f92ad920ee41d8a9890f32a647558a908d5f031c0328a87019e1f6c32082270d5e0cc40328eb90fea06ec6fd81e30436468418446af818e019454380cf0fb619041138a9321f223945b38a988c8315d42ff8a7f28ea202c78b90aa844f1f6c11380648c232fe460e89471aba2e8218dc575100e23fc5088a151306263c48b89a51aa6352480c82e305c20a2431b888302b2)) (q (ReplayFast.packedGroup 6 0x21f643c81c104ea48ec9b94879836e2e123acc7371c7d05de3ed8176857f00b4015874482ef1fa4063800102ee0afc35c8759036a4e845db47598ffa1d643cd47fd805606f45db479ba3ba00c407985a68edb47748ef830b037a01542d347598e6e3402324c575152e2a445479229130d14a63088a1c82ef1fa4063800102ee0afc35c84e10c661c8c63e8685036a06f428b93eb23ba00c47d683e70286003c03c90ee857f00043f480c702ee0afa268c333062910de39684ef0d3651fcab683f589d6333218bc6c121890c568ee91df061606f403e8030857f2a5c5438a8f15162a6454988030aea180c6e08f3d0eda2a12146c72d279505de60c839d051a043c41085ed0bde2e143dd81eb23be03ec90987fd185e08dcac4868a821f1cac3dd80958d12014c342400195120004547401985ba3c7a000ca8b0fd2031c087800100322a1c04a8ac514d21f6c3a585750cd62b1c301876b10061d7c7e28f6f157e1c8c270863318fa1bbc37884c7007e11244c681210c92354c2ce804112fe1a3c86582dd11cd02563ed809481670e043ac8943134628448c7879b0f321c5438983fd0c6a2dd48044095950e000404a8a990ed21dac5328603221243b45088a151306263c4d28fe91fa22f3470140958fd2031c0878001152e0066494828d012a2cbc00c8c1a812b0a3449480191c49000608787e9018e05dc50f8001157202545628df50fb62b1a04acab912520a345608ac7250e2afc00cc72b051a3362000ca8b0fb629945438177143e00640bb8001143e2a646fa8a96800300040bb8a87021e0fd44088a1f13ba268c04a888921da28aa04ac66b0152292454c83151aae0ad43018987232620d44de91af0f4a31ec3e8854b006e22cc4e7871f1eaa247c43c400194ca2a1c0bb8a1f00021f6c00c408f8aa6023a00cca990c064a7c7a14001950e07940bb8a1f003202a43ed809512fe2f2464a8a990aea180c7e891930b3a20d44de848f0f9a000204aca8702ee287c00c87db0aea2a643019193106a26f43e68991091e22dc4a88d5302ee287c30188350f9a2a1c2ba8991091a1f446fa89dd021e19ac224845f086e134456a82bf1659000601b88ad0d2a23dc46681d100020252047d1a90f4900660f28a2b00d20c5c0ac889f12fe26245e488d3124e223405980b9011e006445088830cca0b7434a817d1ad910de4948633166a261c5934177950629945458a870a521f6c4c7810f02ee225443e8436911b12347ec48799142229c00b819d03f510de4dc8a491fce0ad418a8575131e260c47e866b0b0a3fa421b8879110622340a888a1119a005c04a81f923163d9a43ec9831a2105de54387db131e22540878a870a521e5c3ed88a310fa0cec36089b9131e2a1454c82bf0036172c7e88a91011a34bc72a8177039200e416b487d90fa398c54248a39306227e6888a2a912b59e4444c603153121e6441894d1e3e117c2a88daf13c510de24684370d251a464c18d0e8a532a1c2ba810f0fb614a45388a7914fe1ae44948a7d1bea200c914452995162a1c3ed810f0a520fd454b4529930620441c08d53089214a43199333165e21e440c46338d7240fa294c3811022502440c8a0b17da37d454c43f592522a4a146c85510a10a1638985510f3e39048c7410f94ca2a340878a8283eb055431b414f943e27744d1814f0c75043e544810f151d053e41e83f50f49043e545889f150e1f6c0a787e9018e043c0fa86030eaa31ec79c82850cf507d614684af03e90a165248315056a22220fac811068e298c18a82b51112250c4d189dd050a1b5c0fa86010c0a1a443ac8b4f129218cc38787110f3214a45ba4633856a0c5432c85751aee37bc4d489b10c66239c602840305da3522348c2b5062a22543d286f90c66100c200836b077a39344788b8483eb0c5415a8889134606842ba8c7b11461d643ab81f51aee3e1c8a2879916ea41f431d41f5935226cc64a89010b3a1a440fa48a398f60c5415a888913ba068432c8575112a3e343d289910e22152c2468b75114e228c48d88bf11f626344db8fb503f63e8c5a78091002d22fe4a389b51a1122260d08575135a260c47e89211f0e460c8ba81fb00d2492a087ca87113e1f6c08788bf11120a3632c857515b63ce429286010c0a25844af89ab17f22f248ba8d31051a371245fc963150a14962448dca821f2a1c44f810f0fb6053c2928a991113180c3aa8888850b38941428603111331ec33d428593ba38947c689c50cb215d459486fb050914962578525057e07944448a2a8a4b26e432c8e250d2611fc45f860313721964349848d0aea260c8a8966f0a4922fe4d686cb095e079432c8b2911121bec52286710036172c958489f821e2a4a15fc6cb057d22568598d769113260c46789211f91053e087814f14ea29cc53e8a7909621f6c53f414f821e1fa406383470fb6053c442cb1f2abe2cd243ccc9f1be90a163d0879f05660ab42a588790c0a31ec4c888af00521234485897309ce1b8411790bb00021a54649828490f3152c3a686590aea2d3c77a890512da01ac63d9151110a0b944bf86e1179242ec5b74863807e1fd61ee87f490772e9c3fa881d807e174e2e980fb2279203e01c862d0fb21eaa3fac0390c5a03e46ca9641001e1f6627a80c08ba71e2412285d309ea1bda3d1d641001d0dd632c869506ea) (ReplayFast.packedGroup 6 0x4a4a101c3911d7a05fc10181c10e5223c21accb1515b20cce32c8c72840f1f6c5478333000204f467080c1150e2a2c54b8a990aea173c13095e3040d0cce5478a87151604f4060800119c21fa40638a97151a222443885cf04c21b142ba87971532200c103874b24a60b3c9e8802d0c520ef492a8c5e840f37d43488a1e8407338443882d10d8e300a09ec7db027a000419687e9018e0e44185805b01821b6c10186e5161a2c6c5908b1f0e1a35246348df284070304000813d0db61b9481b832d0fd2031c1c8830b00b63af40ca82e707d60d1c1018d4912fe26144c18bed173628441038c3d2666205438b94211422206440a8de326b1081e58b90831be9080e000813d0db62a5a09ec7db0182080c7048207293240dc372813d28124b4427388151422282c4d68bed066629fc58b82ef0ce5081e5458a8700021fa406386a9170a09c41018a9906b2209c1de8207143e260c8e3435990ce0e5c212842d077a05343018db1040d080e3ed80c100024c9c09e8a992ac22a3a09ec885018300043f480c72ace04f475e8391065a06d40de82030d7221c47cf80c10b4e1e6c07d87370d0611ac00740c1837a06d427086330e4603040078359007d080e3ed8a870002559c3f480c7027a3af40de832d07220c2c1018a972812016c54584e79a9225fc4c18bed14222054a7883338c06597a101c43727dd061e401860310722e1c6a4413d8fb6000409e95670fd2031c0c38a871516502435c86491531061e35c84e10c661c8c63e8685030e40d44cd875908ce35e4909803f001e0f4c970418790e21ae416891351eb61f2a09ec7db150e0004ab3813d1516502454c866b1836180c41a8a1f143a260c60e8a97103255146a482ed1e4104f63ed8a87151e2a64545800107d604f40c38203077a1fa406384370c51080e301857522762e5c50f8a1d144648a44c1898f183a269435f8d491fa237cc5358ad500d601a438a8f12830f04f44018a9882ef177407985fc827b0004ab38a968003000454440c188d63eb49f54001950e1f6c1018177000204f45ff879701821fa40638347151e2a5ca0485751c122a2c0c38333151a139c96888151422282c4d6898317da354c7868d4908a6011c2948a63148a019c8c24529930e2a42273c7031521080e0bb8001027a2ffc06087db04062b8c56f8ae115da3b3c5728aeb0c064ba2101ca8f000204f45ff80c1066205dc3cb87e9018e0d1c0c3d4091c12080c0c38a97102a28444d689831a92016c6d1830c8607139c1728bd0830f080c0c38b030e062c220c3c203281215d470482e7030e3b5438187170e32180c55f8611172a49544c689a1137a1b4a0c3d4090aea2b1459a9427164e533c64c88351e6a1c1c3828a1f143a288c4c788b5134a3f442ce8289009a123445588a7117225ac0c38d1e840750242ba8e0915fe2c5c58a8f090a5237d209eca87152603040bb87e9018e0004101830329322a3c5468a8b152e15d4548874d1b5a20146f5818914262854229854b027a26945e68a8286070e7442a88291c622e144ec826b242607aa101c0c102ee0c0c10187e9018e00041ce80090bde2e140d881ea840703040bb82030607526481b9409152e20545058bed1532180c79e42078c060c0a101c7e9018e00041ce80c1040603ec90985a72172099c44a882884071fa40638001073a03040bb8203150e081c07981eb032a4a4c0e091e704ea0ef4414800f0bb62a2c3fb89e500b622246a488cf12fe261423f8bed1736111c224830316422f8458b4303983620f2103c5a706ce00bc01592931901080e3f480c7073a21e4a1440c18fd2031c000820302fe1f6c060417f848e21f49e68773007e03e41b3905523b90306000820317fe05dc3f480c710fa1a6c06080fb117e081c01d889f114601e40bf87f706061feca2282d31c6505fe43e88bf007603ec44f88a300b6233418440c18d361fa40638001040621f45ff8177001e13d40bf803b140e03040e082d30bfe050c9d091dd0a2e275423f84ab0d8a38cc3fb89e500b62a1c467c575192d1a6e3f480c70002080c43e8bff06624f6c34d80fb117e00ec44f8359114650a402d88cd86d62a1c6a4898314222a5c54c8803103122fe07d83e7007e0d8c2fb878a86b303ec01d889f11460c1c909814306b1228e07d80591db643ba44fc0750132016234dc7e9018e0004101887d001e339434d487d8eea09149e6469b89ea00041018bff0fd2031c0bf803b018217fc0a191dd0866145c3a589d508fe12ac472859d131e268c50f8a97151618dc6fa8ac702b229120bfc03f07ce05fc01693ea84071f6c101430381f6477418184ef00b23b6c2ee4207a52607041399212840705dc3f480c70002081c123869b0406064c43e81e1053e0a8471e487d8bee50a2372c6e515c51a6e3f480c7000205dc103869b035a06c4838904e8d37091c004839d23ce4da41b380f30e6207ac91d904e840f1fa4063800110fa1a6c44f8309061e0ccc02a836706c608fc12283e7040e00ec007879300f210cc018489fa3ba0e642778207001e03ec83885dd22c251fa34dc7e9018e1a6c0e0929304ea09cc91d83608d371fa40638331036e081c007907128620d648b0862f28fe050c27791dc86b303ec6ca85dd06b213bca124207a0e213d4103869b2ada4aea43ec39d265621f444ac7f70611)))) (q (q (q (ReplayFast.packedGroup 6 0x3a6a322c03b0f461e5219cd3910a2a158c5d591d0834f0194000886f0d8e05ac00f83390c2e186c01f82c7034e0cc440082210c8a0a843e441a780ca00042fa886f0d8e05ac19c86170c3600fc163801f031224942fa886f034d20fe13a81c4834f0b1c363883f034e145448090c106d2091486943398002019443786c702d6007c19c82c712320cc447b82229233019419c82c70072000443786c7031217d448c8925a27e1f24360c5470d8124660328339000221bc363816b003e17d448c492384ea2cca48fced511f1246616386c7107e069c28a91d1120303cc0188203194d20fe01c803d053a2dc41b48361043a03cc12843398002019443786c702d617d419c8331100220fc1f38d951c3223de0db8b32907f00ec599864d059a40ea19cc00100ca21bc36385f506720f9c01f85e516660b34751826b04060d8219cc065000200ec19c8795107d23c63e087c904e22cca41fc0f90d8e17d443785e516660b343e1879384d6080c1b343398002019496483388d832a64273ca89152e2a1c5418a8f150a2a3453293770912116496043398002019419c800100ca1b1c0c485f509ce18461668b3289cf00041de886f0f861d2c54c886f15122a5c5438a8f150a2a3440188f1214d0ce607c886f0d8e05ac2fa81619b2a028c0a5816121810626000806510de1ae40c486170c360ce4308803f09ce1b0489f8295053631b43e1873927951b0636080f300aa31e472980310ad2332463646c186c60da48ee829118d9139e30d86b910de0cf432284e7227e18fe14a87c88c230ce400081890c36185c03286b910de440401f84e7227e0a5431f87c889cf17d427380f3176e094494444e78bca430219cc0650002062430d861709cd062603286b9000221bc0c48339007a0f9c2f28b3318f23a8c2b7c26504de0d8219cc00100ca062419c856f0c2217842f28b331b5223fa308c6110d7217d4437803f067a433c0798c79176e09444cd83610c9a3f7a308c0210d7217d443785c92202433c079813f1cbe2edc06e825113360d8489f83e7052a194c3e4456f8002139e35c886f02d6007c01f82c718da179416386b918f200c40d381b916e2087219cc6330e4650b467441898d72000407c90ce80cb00043f48189015e14d453280650a75093e5528aa715622aac2588aae80cb00043f480af0a6a2994196887300ca186c30b85ff2ace0ce400f929b0c222a1c36094c129f6306cb1b8a97049e15bc1539077077a139c41f456fa9f615bc57b8af50dfa395a2b7d4fb183615d4a0c9081143e28844c789df2be615ba127ca8729f6306c3c694c103be0dac1d1824f0f260a9c15283bd107e287c50e898f183a2a242ba856f1cee50623c9d4fb0f262bcc57b8af50dfa43d23c9d4fb183615d4a0c90811c86287c37e898f0add1b06360879311ee0a54a44842d02da435a47bc427084a05b414b829121ae1bc23c9c3e90f26280c21246c1977e0e8c277872d26610ce62dc833902de17248fa86c10041067e19c819e8ff721cc19c9026831300042f188cd0002178c59981890bca175c47b87bf847e435c37a476d90ca061a2b7cae5163259e456944e7943e263c54485752b450626000818903df178c4664189923200043df85e30bc22ccc3b680210ade07bc3b684e7077a06223b6c3370d820b2c0dc85b9003e088a273cd7910e641ac771836104ca266c83b87fb0d090d464698b7f0d0507be196929b0ed90626a048a971532062460d81ef28d220546d68f8915c9062654b940906a22a6460d8a93150a4ce42a7818886a32a5c54c8a89151e2a4c5428a91267229945158a4909123b0c6ed83510026139c4db89bf0c1a30744808e6b1dae24da48cc0010bc6246446647438e862bca48eca3b147e12c451c491980021efc21b85e51666435c11f923b294623f62ed84688f7f00042f188cd0002178c3df88fd11ed23fe0de8c8091ef2a5c5478a93152223dc6d648fd800223f41f38ca5291123f621b80011b2a4f9c9f588fb001e590407990d704a2139247dc4f5166617dca5148f996422bf456d92d7162d19063208abc91ef28444dc8a891d862a12478c4891c5523968af83fe8f7f00042f1803b01f217742f08b3323a2142c09d87bf119a234e34382750d05233654c955f151d1e8e3ec80f91b2a1e8a3ecc03900761f6245fc81f152d22e6597870d162d228e53a8a7f14fa4bcc53948959d9e2b8a444cd911069221661e8b1690f3078c1104867a82a2c7a42aced92ae228723fbcd8706cd1c5e3e587c1052e0b4a382c70314ed1b6e16382208d5326646fb86a915751b4e6498d2e8d5337cc88489990e0629ca34dc4dd09b614442b846919a422c7a324d04b1501184636083310841173e57f8b05159a41b458140018fbe0002294d2d30bb9139ea8d8d3887772a3454886fb1525022e08d808a86b32a3c7288a90866735ac54242078bde2e1439f89c2814302842ee420384ee0eea0c3cca91e3900060008a88827b31ac40c40018fb60002060d29306c100061038001065a1fa406383910616016c09e8ce110e203045718b0116422c7ca118d49030e2fe41de89a121c2109a060ca87151615d41038001065a1fa406383910616016c09e88711f3e3af40608ce1040613841b3836100aa0ef413083591a9225fc5f684e70666061c56d44e79e1237d458b44e19d76) (ReplayFast.packedGroup 6 0x28e30d87a2810f00042f180650d7e021c0cf80a301f60ce2051c21104820d841b480a301e6080c3424211aa4e3d7a0cfc6bf0bc619340f0803f0c2e365406085e3086e00fc9f3861709e623ec2fb8d952aed05ae27985e50f7e2cca060c16b033e07ac23384710d02030400741eba5121a1a0cfd2890d0905ae0b586870d060afc128416b88ce11c400780a30d0a0306b2687448147266c8d38250810f1afc00085c5003605ac19d8865010e00e48fa864b1b2a029ca39408785ae078c0d78e592342088a032c0010fd2019404380af0a6a2994312853a810f0004032808701463af41c8832d0616067c0f5801f00aa0d9c94986c7018107ae2dc87fb0d8e00820cfcd7b1d79028e0438065000217d405183d307a207ac14d8021152e067c01f8a8704221dcc964847c84232a64108856f152107ae000886f0d7200fc9bf81a71d45028e03280010bea021c05180390ef607ac14d8919150e0a7c3a58775042338245428a8d04223fc44d48bc919122a2214fc065010e028c0f58001053600e43bd85f5150e2464164886f099a502414f86f91532143c212831309ce15bc25585c903920894152456fa87a1d7c108450f8df20dac28744ab950a12ac54682110da63fc2287ca990a1e37e2255cb1915ea4b5c587429f8592520c2b48653126907ae164800110de1ae40f58c6d053a12aa051c065000217d4043886f01461d2c14f829b00422a5c0cf96370c8a00fc3b994090ade1ebc2f08d79084a0c4c2738361044a2a1c48f85c99c12143c4e28ee90dbd15be03280010bea028c043829f10de0a6c010819f2c6e191401f87732812382454b874b26fe3a8c37c85f7084a0c4c273856f138a1b7c11283608adf26e45468bfb11f2143e3278a8489cf45fc587429f800221bc35c85b9003e030481a879526fe31b47518d791cda31e2051c065000217d404381eb0536008414f819f2c6e36540518e45007e11f4869850f0bc212ae6bc836088fb158ca238b32833f416c30d819e853f178431441898ac6062214dc86f0d8e22ec0b5801e83d7000443786b90b72007c06081890ad235e40d392891e81069e39c8b3283134dfc3e440c190de0cdc32a917c810f000404380c103120a7415183610bc247720c4c00100ca21bc0c481a70182021c13d85f5053e0ef414a829b08fa21f4a0481eb0ad21ecc8ee93cb04a64d840ca8a97153238245468a85150e2f144d489b117362fb46028a1310722a24a6f8c3f0aea183491e845516c507ae03280010bea021c0608189034e21bc14f887d1fbe434c14d85f72426248c0f5447d8a2a1f0c8ee93cb242600ac35a429f8002071c8ee85690add071e1b1836101e603ec94981ea8183021c03280010bea0624060874b0eea36aa060c087034e019400085f5031221bc06085ff0b920ef414f829b152e2a644018839143e28744d68c1d038e139c7ef41c7953200f425586f91cd60daca549213038e2a147f88a86838f178423e81c68b9303042ff8087034e019400085f503121334a048a9715322a1454395e50c9e287a266c2450de2469c74840c1810e069c03280010bea062443780c1152e2a642738a99077a3f7c37c92c9150a2a1c32785c9150503060608087007a12ac0d38065000217d40c48d950ade52bc2668a9715322a14543864f14221aa2327c9ad13723fc4a2a456f90de2ccc11b82c30f8e0a942fb856e8183021c03280010bea062454c84e70181172650f8a1110062d547a88836838f00e401e89d50e52003c0e3949c8adf39640ef44cd9dee275400740c190de1f241618b32810f069c0c48065000217d4b1b8087099a15bc2e483e71b2a17842f291dd018232022e4c7a900a600ec255879502fe17844ea91dd001e5114599456f800201940c481a7099a58dc043856f0ad2158c01f91dd01f20d9c2f28b33252608fc6d481ea8adf17d4437864f0b920f9c6ca856f0f8e17842f28b330d6b09d464045c990de00ec326813b0cae17842f28b330b921ffc6d48c8103625952327c17f0bc24b248ee87c7285a193c16944cd80020194b1b808710de133435a87ad07ce04ec3fc86568d6b133400080650bea06240d39637152e0f9c07c813b0d821ad4599826f04ca0d9a360c18900ca00042fa86c089cf151c27346b5800221bc32b87c70b921be45428a87151a33cc10844cd800201942fa8189034e58dc2668645152e00fc3b98a85150e2a3422c8ff113623014a6144cd800201942fa8189034e2a643ec856f00021334000886f0f8e1be49648a85150e434c101850f06ca176c01f86b508fe2a3c548875f1c0a2a32287ce890a1e003401f84a90d691f66000864d81f20ce685f8b32810f069c032800110de0ce404383e7007603e432687950fb205fc00785e116664774a22464da72215a48ee836725e209ac59940878002019443783392202069c0c485f51b2a15bc3268645007e3a8c3b990d31666021c729464d8a2a1f0c8ee93eb0e8e434c13a81ea8673069c03280010bea21bc480833d06720f9c01d80f90bba2ccc326939120761e54376826f06cd246657d8aeb162a2b6453e8a6116ba290a480c1a70042019400085f510de172454b8339077a0f9c01d8165028a03742f085e5166602246d494451d220dac13787c30e964aac47bc80324ad0ce619c856f8ade0b4a19cc3390c8a00fc7518b330bee)) (q (ReplayFast.packedGroup 6 0x217c3e481e91f1614c496547ada94a33d437c8c3329311eae09c87e1062e1c1402487db2b562f5c660877a8f530b340db82228ef74d443fe812a8edb151c6aa41398bd21c14a5e87e1062e01242f39351027215ec42f82cf152e36748a1457ba97a419ca5e8b1f16122bec56c8b27158a29f45578661199e12244fa89fb13fe26ec44e8c8b0d2e1d8c2bd41398bd21f843828139294a3304ab247058fb61f8418b93510bce1c14ad583d500e2217c16788530efa15b477187ca8e0b179c9a885eb0fb61c142c785950eda4774729850f2a4a0c2c1ee813f036e05d401090948edb1c143ed85e90bce4d4418b87e10eda01c430b834308da1dcc00786d181f607ac36885dd0a621f14132826f24251c163ed85e90bce4d443f0876d00e21dec1ed83dd0e0a47743d4834308221a2a3d4c7a90fde525418990d48f53094c4fa89fb13fa30744dd89a5152e1e545488df7157620148ab8df7102a0e145788acf15fe00fc3848bcd19161474b354795963237dc58647058fc21f6c03887048ef71f843ed80710e0a47747298361010208dc13382650476007c90188688e0b2ce43f789f511a62a5c3828abf21522aea382cb390fde27d460e8ef31032205467f870529511dd64f48a908ee706cc342476d8fb61aa2350cad1160235bc58d454d82a246a218bc6190c56179c2b693510d4217a43ed87e10c4e18b4038854d007e2b5c57c8b2516622c743bf86e105860c5c24488050cc22b0c0f487c5155a0dc442486f904d6206c1528df11421153635087e10fb601c430c862b0c5a1d1435087e10fb601c430c862b0bce15b49a882530bd617a431385ff171a09ec3bf82c3062e1f1463c854d0fd50c5e30c862b0efe0f6c18b47458dc200fa2bdc7610af51b863bf885f059207a2226cac3163a2c4c1b28489164a1984598880514f60c845aa965d142211344d6898f137242bc9088d070d2e05f42be8b888da7090400746c5859a088c13a87c4848300fc12086c1974e0d8235ac32f268d0dde53a8377163d1aa63f095aa8d431f843ed86272b5512f625e958114ca201c40992cf1829195658a8a7d22062982329c0f70a51193e54b864b99ee2a42323c7cd0dc1191631f8f07181507fe165842303fe09e22a6c9f513fa30744d28f1102562c2457d8ac50c6e18d45e681570a9a3d1a31fcc51183a04aca588b14897b12f454d8aa514962f9c5334629965a2c246b78ad88c4b1bec9454617908e1faa2faca971d9252a22e4c3db1a2d171634188d309f90d965928b130e062cc218bd3510bce176411b82c30ada0c5c1b2433d92420cf48968a9a8b73126c26a456f91de13dc294802d258914ee0ab83fe8a6b0e643fb8b8c8a1f54941cc826706cd13c6469935089cf002c07d87ab014a13962c88058899313248fa44d1a18e1a6a255c4ab0ba600fc266c7871aa1132608c8174895700ec407447d833634b222bc24307be316c959444b80ee165a19ed4751422248419e8a64886f17dc13a8c84881b09d45cf43698e9a2a3a19ec38105f10cee27a92ca8663177408984f0862f17dc3e242bf9006222214fca8928da167214dc5d917522e120b8c17115cd09861e3803684a32ccc108c23f0e521bc2101c70d151907be35087c483d703ec2648da883c31fdc87741c795962b3456a928715a505c63a78ae482c33f3458540c1957e282427340af8fba021e3ed808681471d2c47b408b8a721352043c7df00cb00043f48065010e02bc29a8a6510e60cb4323853a810f000403285c5010e028c89982610d8a15ac19688d90c2e4b64206808a81470004043887300ca171418080a31d7a0e441968f9f270a191c216830b252605bc02a83668147000404388730bc601942e280a307a60f440b0803f0c2e157c32b8b3302de030437c923b2931030606088a282c30f4443985c50c8e4b7c1e883d308ad028e04388270146233206ac91d148503063728a9715321d0c48e889b1be5028e000808700ca022e2e288730d7e0c042f08d7923a207ac1b080f308ce266c0188ee309c9021e00080650b8a021c43786c50ad6022c051861b0276195a045c00100ca021c362808b0d8a05c430b861b034e112a051d13f0c7e0f9a045c0d50bc25a52043c00103de021c060808b00ca00042f180a3057e05848ee874511fe09ac90941618bc20002051c6bf0405022e000876d0146022c2f091dd0e9200aca2286b4818303040438161038e0e7446641618182021c00080650b8a1afc2f18161040608442b2847109be078400e4211a3ba3a6c3a242038d0a1a0c0da81bd08e21e6a0f0c0010bc213420cfc6610dbd058621b93ea8183021c00080650b8a1b2c1988801062e21944664087810e07bc00040878002178c04383bd152e0304a048a991dfe287460e89991be6551467f90128183000404380a3994a022e91d8b32810f00040f7800100ca171435f80870116007419e80a3007a19448f940a38116021c00085e300ca1afc05181e102c200fc30b8d950181028e00085e30145022e043800100ca1afc0cf8039014a080c07d805901161fda101c039007a080c00781d5035e5272101c46711a62cca0cfc0650002021c2f186bf0146058401f86171b2a067c10881af057e080c3438e5908e2593401842119c22067a101c2bf0405067ea938b5282c3178c30d80f902c1028e051816b007d) (ReplayFast.packedGroup 6 0x6ca25ac6c326d908a633c8a648367177c3ed8a95011e08a423981b30bd252f42248612845306cc11484b50fc2012427844b5836617a425a45398372086a222c6ab11a50c5e29c84450a5107ae19a8eb2836708a40f58317171617149a883990a6a0d7c0d9803e89cf06d43444317862e17a469b435f87b6329a0f5c7db152a08a41af85c5011e11cc9a881eb0b2e139c0d980fb00ee177495e853909aa135c361801c89cf2f5c99c81eb06be023c5eb9351264a14d43618f03174e27d460e881f06d60d8411b803e83d708a41af85c5011e11cc2f4935109ce06cc0f586f918de1a24361899b04e61b02273c08f0b66170400484e6836700f4047847316a6234c0d9823b280107ae047822906be11cc5eb85e726a207ac469853509861fac5d389f523a230742ed881f1e620dac36945c5811e11cc35585c486bf0d7c18b453587ba03e485f435f8bd2526454b87eb13ea30743ba4229862e023c1af847326a217a41148535297a06f434486f91d2914d62ec853526a108a632385e90fd627d460e8229152d191e316862b0b9200fa1bbc377154d190e32386e286bf0d7c18b46138c2632fa120d1dd048118a659c87ec885f149c75b435f8c5a18ac01f842f0bd217642f38627011e1724a5e835f00f6016476d8349177a11241898c0b0c275264309435f8bd21724a5e842f29324d44047835f089211942ca800f03620c3418987ed13ea184e4d58c1d102a51da1afc5e90b9252f413d842f29324d4412985ff011e0d243f087eb13ea27ec4fe89ab183a277c4dd89a5102a1eb4593835f165a2c2452194770e9a2dbc31b84b31ac61e840aa81e71ccd10be316862b007e17a4313808f0b9212bc2c087e1297a52643f589f5183a20545578a7d05b610ba23ec65b08fa0eca2b9c9f513565032280c1951a8a2a32259c5010c6912ae5938aaf076629f222ec635161110bea5e8e090fd627d44a38b27165a2c2457d842f0afa154422e44a98936111a22ed4bd0fd652844fa8c1d128e10d422e894d04520d7c58a939f14f9118636791c8885f2cb458f8b150e9a1892198c3d70f12214a047c7db152a177c04741399f4a00f42798331001e1bcc03d919b2121023e09c808f0ee21f843ed8071085e00ec2f593510bce3a442b687af0de110be09c808f085e023c09c85eb26a23a4401f950f027110460de8f928583174c059c4cd0bd2218a047c7e3011e18a425587e100922f5c05995bb08921044343428581ee1772059ca931502201c9158a8c811f1f8c04783eb095617a43f0862900920b0441580b3050a1d2c01f87d90fd627d44fd8c1d095220043f589fb12ca26ec4fa8c1d02421d2c02485810ae61fac4fa8c1d2876553c3f589f5183a49ec4fe89a513f626ec4b289df18a2154c816879f20a61c34389899516ea237c23089df0aa61e7c37c8cb50d0a1224243819514de184c5e5863b063e056a230caf114e612244468461096515ce3a58aa315422aac2448c891b8a154c25987cd23ee2a92254c9bb16122b6457d8b2d091237142a98cb516290a1625585e90fc204e454787eb13ea307454b88010fd627ec4b289f5183a2a046cf8a7914de29c42a984890966112442289f0816718a409c87e109e60cc42f384a90ae63a7a047c7e3095617a43f589f5183a3c443f084ab01662a3c3f589f5183a190c090874b17ae023c4039580811f1fac4fd89bb13be27d460e8aa315422aac5338a9b0ffe322414286010f9a3a0c0474643858204e45bc80b3895617a43ed88810c521f8442987e316720ef43f789f513f6312460e89bb1e222a3c54b8a8b2b02553c3e688071542299c54d8c891d9a02ca255c13926a217a432183d50726393425546438bd20b043ed8881027217a4321878710c5190e09c862910a60f746a8803e858304e43f085d30f121f8c2f4864307ae4d44160950f04721be415287eb039227d44fd8c1d12ca26ec34b8ad917722a7234bc5e90f5a1b8440a87cd100e1a5c2448aa08f5b2a9c5dc8b1e8c871f6c09c87890c52174c3f185e904f6220454288530fd652244fa86f9183a2f5c3d686430fd627ec4ef89f5183a487c540922715722adc829860511651eb63f589f5183a31fc3ff47459166414a370cafb1b9a12242249351108a0b0411c8b150ff20a92314c7ad0c3218ac3f087db0c522e343a28b2b00e21b823a2c7db0c522b5c30c8b070fc22c7409c8b8d0c4e2be424487ad101e2cc42ff93510bae204c8744461a05a42b4455870d12a21182314c7ad0fb618643f0862d0c5618a40388744901f216c2fd46298c5a18ac01f86190fd627d460e85ff0272174c2f48629101e2a7440393510bae2054409c6f91df9203e2ff86190272174c2f486290f121fac4fa8c1d0ffe201c9a885d7102a08e437c86f2900329ac6cf8a9c8fff1fac4fe89a515461fee6b58aaa8ff3072463147d98fc22a3a3d6c1390c5618643d687710fc21f6c03885eb26a2179c2eb8e910ada1ece37987af84ca1f123d6c7db152a18642ff85e90f5a2a1431487eb13ea30746858d6f2c2d1eb6316862b103a04e62ef81388f57217c088870587aa214c3be9352827304e418bc7db152904e63f181390bce1eac5df85e90e0a52f43f0831700924d443d6811110be0b3c8a186f904ea545c3d7874b0efa00fc1ec842506261fbc4fa89fb183a26ec40a96228f5f))) (q (q (ReplayFast.packedGroup 6 0x30744d28815103250ec37c836b0f96323c214413980ee217c0478f8b26a20b3c66b803e80f71f6c047807702e64d44469807a81fb194c01f407b80f6022c04fc5e90fb6035a03dd3510fb6023c03b817311a6023c045805700a61f6c03b81730bd201ec01d87e100b2027c00d807726a21f6c2f4808b00b20b3402b808f02e61f8c256800d03c6088454a8313152e032e621812a80f7023c2e08077007e01ec10492ca8117015c02980770196022c42f870481971f6c03b808f02e60d0c63740858bd22a54a4a89f5183a17d4042408b8fb617a404540a581f20f748e8408b8c2e2a5203dc5610115015e3ed80770bd2014c0478173007a00e408885eb26a201eca5e80a50016015c294947d0186035c63c868b032a06e4aa68a972b020cf450840c382ea170409c40a580f617ac01c80530fb6023c03b817325960d443ed808f00ee05cc01c805300f64b2c2f580fd062e1f8408885e900b2035c04fc5c120f10166322805880f701dc9a882c300a604443bf87db011e05cc2f487e107b608dc15281c911a60d7c1b585f70f8a151c03d8085160e29ec5988365158643ac52040859c3a525203dc5c1152a2ce4849801b09b62a3423f808480b30d9406540538fb6023c03b81730c5618b4029803f0efe016403d9351013e0b0c206885f0f85027e3ed808f0c5618b401f809f0b9211cc2ff85e92d3e014c02c807b0fb601dc2f4808f013e11cc237862b0c5a00fc3bf85ff02e64d442e482c3081a2ef43e283130279016604f80770c5618b4029803f0efe1f6c04781730bd64d442ec85950586029442f83d70f8617dc214842500b2030c77240a58fb6023c315862d007e027c2e484730bfe17a4b4f85eb21b601dc2f4862b0c5a00fc2e493510586027c2c7808f08e611243bf86270fb605cc0d98e0910861f243e184cb0df247d418980a5152906ce0d9864514be29ec5568b131662315c56141b3858607640d986a504ea12ec3e241b383b2006c10e41738d6201c2065ca7b155a2c4c5618b1d22ee297a04fc05300ee023c06586bb013e01ec9a8840d0355032e03b862b0c5a014c01f877f011e1f6c2f593510586032c3f0885f07ae01c43e185f70852082477240cb8c5618b4029803f0b9217fc2f4808f0fb60824b4f40538c5a18ac01f808f02e611bc2328473019618b431586270bfe01dc2f487db0efe003c12085950bd64d4416181b1081a2f0402987c521b6283c26591a32d3d05ce316862b02e600fa0d5c1bd0d1505ce6e98077011e05cc63c93c682e7032c6e9862d011e0d240b987db0bfe01dc2f4935105861724b4f885f07ae0e8c214413d8a8e04f43f78b07166218d46c1812a827b27d44fe8c1d134a04ac22e40d7827a2a52065c62d0c5600fc047809f08ca11cc3ed80770bd2189c3bf800f0bd64d442ec8595058608d406b94bd01961f8442f83d72ce201c470487c30df22a547818b4d0ca9032e86d80cb068206ac31f89f5292d06ae16186c903aa06ac10d40d787b6598a065c5c1141e037c8d1801b067d027e5c68077011e027c35d84f0813f01dc3bf87db0bd64d4416187e100e2027c42f83d70f8617dc21284291dca035c0658596813f023c03b87e10fb601c49a885e90b922a543f082c30efe027c09ec7bd292904e6871833f01bd027e59c94750b82165c02d809f0c8a006c26d847f0272072410e8e5d109e0a9204fcb152952027a09cc0851c360dda04fcb0f14e62c54402813c810b386c58c8b1f0e062c648a78b1e80ef177c0d9808f0fb601dc239846f08c217143f0820500f617a40428049086e112c09c803b01ee4d4444f80590b1e027c26884e5003904e601f878702724d42225c08f00ee11cc2378461040a06cc2f4844b086f15c43a442058fb6023c03b84730fc211842378465036610dc102874b001e4d4411e81b10326502c0e4927724fe184a102c07708c2171421b81b3011e11942f484cd0fc200fc3fa800f26a21f8c024802b047a06c45c08309061e064ca058593040a134221bc1b3011e119423785e9099a11cc01c8789001e536421b87488ae309dc13a8d7c88c317a43ed80770892023c23987e103660214842444baa1e4d42042c5d3010902962b987ec80ef06cc04787db0b8a4d442f385e90fc201dc1a480a5001601ec2cb85b308960124469840d09ca11843c3813888c315c4256846089cb06dc6be836b2b0a17ca225c5d3099a43ba052c7e3011e01dc1a481b30b8a1f842f485e726a21f6c05280490676234c2b8844b0e96139426a85910c8d139623f84e516562ab45898b31163a201c3868659240e2052272c7eb13ea27ec60e89bb09c9191e46989d509b2118400781b7047a0c34102819289cb139475a8b0d16361c343d644e5962a319458f444ba6a217aca19800f095a06c411e84d51702346a052c5e90366174c05242098b82112a03bc5c50fc24d4403b804911a61f6c2f48077152a1fac4fa8c1d04122a5a03bc1b30b8a01dc059433b807613cc96540a583660216266886280ef06cc3f085e726a2023c01e80390ba61e242b88049108a01dc042800b0fc6272c05284ad0bb6139426a4085836600f401c85d300ee012411c8789011e1f6c19d8085001e16cca6c84ad04ea09c423095c103aa0f5c1a0821a80ef012404785c10b2e135403b833b0fc612b2309ca8d152a3ccc54745c59096) (ReplayFast.packedGroup 6 0xd8a07ec7e1010d022e3ed8a950c4e022c54440d79b5a2bea045ca9115261f8428386270fc2030c2ba85ff0fd627cc64a859f13fa269448489f5183a035c335808b05ce09ecad584af15162a3c541828900da2a044218851012336b454b406d891a1d342ba87eb13ea27ec4ef880d128e0b8c1708883219623044a6809100da117c66240d78c4e1f8402985ff1c121fac4fa89fb13fa26ac4ef89bb134a035c5798add15de2bd457b8583156e2bc49f2892d051236043128f8d0df6114c2a587a109220acc9ca40d795222a4c54687e100a61fac4f98c9501160b9c07e89f50aea26ac7048d290df6349422980d7024722d4540880d128e0b8c1708007151e25cc18189ee81af0f6c85480d681fb1fac4fd89bb13be27d44d58adf15ca2ad45738ae315c21bec90c8d250e9a2dbc39e8d570f4249944aa82b30a7903de3f589fd134a27cc64a89fb1376277c4fa89ab00ee53b468286a12cf6021448482891a52504c37d874d16de355c3d0926505662432052c553090a34cc2a6863a81172a5454980530bfe189c04584af0fc2029407b80fd02462bcc5778af5154229bc55b87eb0cc20c641b6934d13ea27cc4fe8fef0af215dc62889a515f60a2424586350d8615448068216824703dc3f080530c4e03f42ba95bd0bfe1fac4f98c95121229942ff8c951f4609ec0918abf16322aa418c836d091e0b6c27183c103a6018c70141238bfe32547d18575024619841d98a80824715d455e9231154e0db41e082db0766138c0e9843d0cd2018c46440fd95be2b7455a8a6d1bfa2a7a07bca6515222a0c3f589f5183a0f6c82e80d785362a5a061c053150d029613d87eb13e602cc05281bf155502963f589fd134a27ec4dd89df13ea26ac4f98e09014a29b453b8a71235a31145348a6714ea29cc5378d230d2a3e344468289101a0acc9329110814b1fac4fe89f3192a27ec4dd89f518a22fe44d58e09014a2b9457a8abf161e2c6455483ad20620c641b682db0e66074a052c7eb13e627ec4dd89df13ea26ac70480a501862bc40918aa481871fac4fa8c5117f226ac90c8d2521ce2a8455b855505b60c647b240b384f62a4c049c7eb13fa26944f98c9513f626ec4ef89f5135638240598a6d14ee29c48d68c4514d229d45398a6f1a461a547c6888d204a0a242478fa3056646a493288a70126220a059c3470fd627cc64a89f517f226ac704882b01662b9457a8b0f16324e24818857512123e8c8a2848f1e1a12344538b631236024c4da888281671fac4fd89bb13be27d44d580a5151a1fac4fe89a513f626ec4fa89ab1a4a1e3c6948453011e2bcc5778583156e360431282890a96229c4ab8490811f48640cd87eb13ea26ac37d8d290f1e34941a389f3192a22d45fc89091f4615548188b65114e024c481896b1f5e08bc3a8808e814b2b7c56e8ab515c22b8c18c86fb1aee48648d8874d03360dd204fcad51a1a2c42047c643085e3b1a045c6270d51021656e8ae715923b0c571407b96022b7c566967915dd01de2e78ade80b31fac4f98c95053d014e2ef807700a61dc404787db02e617ac9a88e9100b2217c03d4059a6a201dc02987710bd63a447d2943300b217a4042808b001e0edc378919b1af9022e0298059016502169a8807700a61dc42f58e911f4a50cc02c87db011e05cc2f385e90582021400794b30fc22a5463786f103c62ce48cd82650fda27d460e808b0682086c25e8a9681170264952408580a61f6c047807702e601643b893510bd63a4401f856109e61eca02cc07700a6179c2f5805880f70b3c3e140599d2256ba02bc7b905221bc2029c0770bd2023c3ed817300a6015c02c811110be022c239846508de01ec5df80850bba4d441678cd701fa1c74a9584288117014c03b805910be044402b87db011e05cc2f4834926a20b3c1d18cd7007e0f642148425029a04dc189832911a6177400e831709b2151c0458b25160e2c4c598863d21522682045c7ef13fa269431e8a8a80b3015c9a885e7011e0164232859527b21f6c2f4847301ae014c02b93510bce023c02c84650b2a4f643ed80770bd2163c0b9808b13d61dfc3be85dd11de1c744fc8313152e40443bd408b80ae4d4404780590b2a1f6c03b81730116158420689af0f89022e029805726a2179c047805908ca16549ec87db00ee05cc294808b00721f8407b8137001e49ac0d89521049a0c3a045c4650ade16549a885eb02ea00fc8d1840d0586132c3e24059a6a217ac02b87db011e01dc0b9805918f206aa02cc7db0bd2016404780570692035a02cc08f00ae0d242f393510fb601dc0b985e923ba14d41af803f0efa47741af803f0ac20164a92840d04da1f1202cc59109be007416687c50df2525c4fa8c1d0eea2a5a02bc0530fb6023c03b81730bd2015c02c811110be01eca5e9351059e335c01f952f0279021642f89eb1c0e158466b87c1059e1d1a03dc7ab00ed016603d808f00ae11cc04f80570b1e17ac03d8595011e119423980530fb601dc0b985e90fc2016400d8085007615840618f7b09b90216294856f018604dc8d1407b811e015c23787db00ee014c0b985eb26a21654052807b01861f6c0478473010901ee03b85e90fc604fc05387930da1015e3ed808f00ee05cc2f48057011601ec42f81390efa4d44167803f07b252f40b9813d952a2a5c3f589f513fa)) (q (ReplayFast.packedGroup 6 0x1f8454180590c4e2a2402985ff0c4e09ec03785d3018e1fac4f98c95150227fc44e89f518a22a2c547848f00f60854995407b9f4651d459c8a6506da2e8c17d8fa1203a380a02cc0530bfe189c03785d300b2031a037c05301fa2a543f0862700de0f5c2ff807b15de2bd404b8ce10efe217c164807115f614543e187c9100a1be408b8547062602ac3f7409780a6189c03d8add15ea2bbc3f08af300de0fac13d8af70b061fac4fa89fb1356307445a89df1376035c5b79059012e2bc49f28aa10df648643128453101a1e840cf81e704ae152c29b810280f71f8403783d70bfe01ec670877f10be0b2403885150f861f2437c8547022e0c4c3f789fd025e269431a8b02822f10942158d79177e09dc08b83b8825f2a5c4028a8b015727d44fe8c1d134a205c31d836b1ec101ee3f0806f07d609ec2ff807b025e02ac5828b23165a2c6c40286610aea1fac4fa89fb13e627f46248bf9137632544d28de31a922f647d1810d0c6d02ae1f5809116062c643f589f513e627f45fc8c95134a35247d189090c6e02ac24781251e1502463f589f5183a0242097c06f0fc217fc13d807b0fd627cc64a8fa313fa2694484857513ea2a4403787e1012e4164704827b0bfe03065458a81101a251c17182e1151e1694865409787ae0a6a03dc3eb00a62b7c5728ae715c6025c82c807a812f1d3457087eb0df648644fa89fb1356277c4dd8d250f422dbc39e825903ce254c15b408b95ea2bdc66080d680f733dc575406f8fb6189c54487e10c4e014c09780c70bfe01ec0378a870fd60b9ca5e89f513e627f462480c1183a32544d288671f46022c5818abf15522c9c357831a8117123c5fc8c1d04f6022c54b8d530c6e455c25980971bc63524086c12501563da204bc289179a05d2045cd0b161101be029807b0fc2189c09780c701161e5c2ff806f0aea18a44fa89f3183a219c04b8aa911da29da04bd4bd0cc25604255407b8fc2189c029812f018e022c0678b390fde2a4402985ff01161dfc31387e100e204bc0638857019e025c2ba807b095e1e5c4fa89f313fa269409c8661027a04fc09b810c827f2a6c1d98a68821b3254484848f0aea26ac13d8a65051219841d9810d154904f653883b3154504e64fa8a75154e0b6c406858b0b59025e3cb8adf15ca519c55a8ae3153e29b44068ccf05b627d44fe8947134a025c57081379fba3d7204bc2db06320db466789f518a20bec68c89ff113a26ac4f989e10f1e11f4465890f012d04be03d84af0c4e1f84045807100a61e5c13d85ff026e04e45928b0715f22b0c58e8ae9166219842ba8805025e29ec09e8b131bee284450a8983131e269478689090c6a2f342478e4e825f2c7457c8cff142228544c7851f134a04bc4844139811604dc03d87e100e2189c09c8af5156e2bec4028d1514de04f40a98af08273014c045813700f612bc3f080710f2e17fc09c813d0fd604fc704827b13ea27cc4fe89ab183a32544d28909152e1e54247819716062afc5878289218643649e74197983a2fe440290a915762bfc91e8d5322ae2f34259817587062d8a09fcae515d6054c570413d8c5a18ac3ac87fd04821e6a09cc62900a617fc04587970fc204dc037807b095e09ec4fa89f313fa2fe464a89a512123e8c5458d530c6a18dc25985210aae04945ac412f85be0b745e690ca821b34a43c7802916ea25ec31c406f95be2b94a338ab515c629b457583810632333c4028a0d13ea27cc4ff8c490e161c246288c95113a378c44888af114e231c48a806f11ce167416f82dd091a220a037c7d70afa34b417c82fb032e01bc04bc15924d101ee3f080530c4e022c04b80cf00f6031c0868cc11d0d043602985ff0c4e1f840458097019e01ec063810d0aea1fac4fa89f3183a32547888d0710cd0436a5e8adf15ba2b9455a8ae3153e2b2457583711c5e12243f589f513e6312460e892b192a40946f1881f2b3a1b6438587d706aa328c819407b8116025c06787e10c4e09ec2ff80c300f62c945838af915862c7456b8b312cf220144c6898f183a268c40c8bcd0706152203dc08b012e033c313827b0bfe01ec5778af5156e2b2c57d88050fd627d44fe8c1d134a206431b838302a2152203dc0c3012e0f6c1a380530116033c17386270fc201c43cb862d0bfe15d409c807b0fde0c4c4e083db05320a44a4a8bf7021901ee2ba89f513e627f46248bf9183a32544d2967b00f62424a4d8d53100a378c8ab88150c6a12cc709870b025e4d6209cc7eb13ea27cc60e8c952cf6526c6fb8d04812f189c3f080530272031c2bd813901161f84038877f0c56215c0f482c70b16025a09cc7e10c4e17fc0298a87026e04e45928af9163a2b5c59883212cf239bc8ab413980a6022c09b8627150e1e5c09c8a6f156e04fc8cf41398c52022c09c8053026e17fc31387e1150e01c44fa89f3192a04f4b3d413f94de2adc8da8afa827b189c2ff8575293620142634139826e189c3f0827b0bfe04e457c844d15ad04e630b813787b60a6a060c9f513e6307464a89091d0d025e02981370272189ca3a833f027a030404b8b1314e62aeca708a38812f2034aa6865b012e04fc6a08a94827f2674537413d8042189c02985cd0c5a132209ccaad15522a9454e94d70cb6352a09bcae9156a2a7c5708a6d1e4a2942086c0210b9a47d40ba810d022e) (ReplayFast.packedGroup 6 0x51d46a0409380660e7c549403380662a42036c48f040d00ce3f0805300662a2454385750fd627d44fd89f3135622d44dd8c9515162a3c3a68661111a2f645418a81101a251c17182e1111625bc0818d1f045601b2019c0331511023e15987010f4100ce04787e101262a0c1ce8b4100a61fcc4fa89fb137627cc64a8a87151615d44ff889d13be2fe433582e7068e20444158a8f0e9a1984645888d17b2081488c813900662da40df80f682731fcc4fa8bf913fe227488c89fb13be27f44d281390c6e05440d54093811e1f8454187971c120e740498b3b07761402049c7eb13ea27ec4dd89df13561e5c70482e7151e1d345b783bb151a350c5c18d570f42499415988e8811f2a0c3f08b390fde27ec4dd89f3011e030c5458c950cd6277c1a380b31056085c28e8093040a29943f789f517f227fc44e911913f6277c28e89bb151e1984446823501ee1bfc3808fbd1c8d08d63f789fd134a2f32102ca8f234a22345b7828b02723e8c09883ce83572d3c07b86ff1e5d03de3d0879f223646a2049c7e106d1023e02987e1150e2a0c0298b391516204405982170a3a023c07b8a8d16721fbc4fd89df13ea26ac3cb86fb20da1e8415681ab012503de147874d01ed023e54687ef13fe22744fa8bf9223226ac1a392191a5208148a380330c0a023c4894217807e085607c83dd0bda4742092c9fd134a27cc64a86051f46049431d42098e020ac43d042078c022422102c7ef13fe227490c914713ea26ac69489f3192a27ec4ef8bf90aea44641028b750ea63c645a742058df618948b287a083a71ab410341bf8dfe1c041c741b388b23312059c7db0165048e1da92bd025e4c4426a40b38fc62a240598a9481b3006c21040b380a6016405987e101b22a1c0918049152e06963f589f52a96131a091c05901b202cc0918111012d065e4618a828247030c3f080d9016609ec3f589f517f230743488a971516560c88b8a8d0aea1fac4f98c9513fa26944fd89bb13ea30744d5865921862f640918a9302fb19648618c3d24564e2412f88072249048e86c8bcd16c503663f08053016600f402c85d307b6030c091807101b204fc34181779c0e145c0bb413f98f21cdc5f940d98ba6382402c81110f2e15d42cc827b00a61fac4fa89fb13e627f45fc8c1d137632544d280d917b204fc58195fb164e2c3c55f845908b62f3486c88bd16c625ec0ab93a2827f1fac4fa8c1d00b2044409f8ac51bee2aea09fc5750fd627cc64a85d31c1227d460e80d913f626ec5ec89fd134a0164088827b152e20140cb923d027e18148ab881507064a3a09fd0a915fd04f63f589f517f2445c453826304be3512091c0b30fc2174c0618123027a174c548413d8fd627d460e810d17f215d41a38091165a418c40291571a92205488b82ed0e124d62091c0b30ba601641ed83eb1102214c14e836106d62a443f589f5183a02448ab8b2c821b2c6c58f8dad163103663ca8b1e81832edc0dc8030816701643f080d90166030482c8a8281831f8402c80d915261f84061810d00b2036405980c11d1a2a0a060ca911c1215d42cc8053018e1fac4f98c9513ea27f44d289fb1376277c13d8a8b151e2f643a691a51b022dbc44680fd027203042cf410d80b21f8406c80b315060e5c08640fd8fd627ec4ef89f517f226ac90c86fb1a5205f43d081e704b20adc7338911206223ac0d240f78fd627d45fc89ab16322c3453a80f7011d03663bf807101f902ce06c812301662a4a091c72b2a1e2e12059c0530b321f8406180b3018e0364545866b04f62a3c5408a9100db15d43f589f3192a27f44d289fb1376277c330874d234a4d346c08bd9111a04e42cf828900d90366549827b00a616643f080c30166016402480c702461e24545807b151e15d43f589f517f227fc44e89fb12ca0fac01c803d027a18143008a81151a3c342928a8501a20ef4037831306464dc4524801b08ad03460298137257a0ed427a84ef095a432409784d50ba2034406c830a827b09ec02985990fc2030c0638059151615d43f589f3192a27d45fc89fd134a27ec4ef89ab00921674144847f091e2a34ad186591e1a2f345a791a916ea1c4433889930f4e11245248547262501be0378b4e80f71fac4fa89ff113a27cc64a8c51151e2a2c03d8601027d01ee2ba83eb0b3a01ec540412395262a4406180530b321f8405980c7151e1fac4fd89bb1b02123470489f513e632544d5857507762a343388d29024502ce0598a948273181445e895508be48da059c0b302722142059c0c307b6174c1f587e100a609ec09e829d23ce02cc0d5ce090fd627ec4dd89f513562fe42ba89f3192a03dc5ec8a8b152604fe30285750fd627d45fc89ab169e2a348ba8a6481ef2c645868d2901ed04f61ed805910a604e6412810c81ef2c645808b0d14ea1814300878f20622d8a059c59904f603dc25780b281fb215c07e829519be1f0a09bd04710a504be95e93a6821b0d7c5c240fd8efe215c42940d78aea27d44ff8bf9113a3c34037d11923522dd41b783fc80b32e343138a89018601bc2e9862700a61f8406380591d1a17fc54583eb04f62a5c54088070fd602ae4fa89f313fa31245fc8c95134a378c6a489091f4618d431b852102190166029862700de174c3f080c700b2025e5418a810fd627d460e87b480f7123c03d40598186))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fc42680c3007e054454787eb151227cc64a89f5183a2fe4a3a87970dae001c318882b0aea0444a8f804a82a3001c30c8b3302ce0cc43f08053177e10a421382cb04da099413884170656502c5b6950d00aa052a09fc0070c32014c3f080e9009202443f1808b06623e2c01f413981d22a02088d1171b92560c2248ca50d0503a6048883a812f01c404b8b93000d02ce2798787000e18645da8b330bba50cc5bd404b983a40b440385750096414a04bc00710ba01c43f08a93000e218442c883b0c32012402987e301171b5c318882b152e2a245418a81151e51b440383710fd627d44fd89f3183a26ec64a9227205a414c828923d0df21c344b58a8d00961f5417182e117b2220c274848d0d06112421f404b932a240c46a892b128e198c33288832b6e012c80580e91f2101ee35690b680e32a543f18a91151201c40038619016601ec3f080490116025c3be8188812f1f8404a881100e252f454780c30aea2a0454993390e9a1fac4fa8c1d116a0444831408b80e2001c30c80b300f6025440889cd011501ee3f18a91151201c43f0807b0166025c09c8094827b06e45db4139800e1864024803f102252f454180c307b21e440b38a8f0cc204e4189937f085504e600387ef1a8227d4a3a90a9151a04de3fe8b32812f02544618071952201ec04a80b319ee1f8404b803f1526001c03885630efa23c2088c19f069639da07bca4d064e28ba06bc2ab1165034690f8e210f3d02ce04a8a91000e217467b8a92812f001c1ee864c80f72a54003861900f6025404b87e1009202cc06881111525034676e881101161dfc42982950f861be43f589f5183a2a0c9128a8081672a4467b8094812f2a5403d80070c320f6c429877f012a2a4c003861907b6214c14e836115220dac6608e76812b2a5c048c5e3000d01ee54a800710b2218442e807b011733bc54b407b9082022c07e807a81170f6c045829906c202442fb80948123001c599827306bd022e1ed800716660d7c11b840480f7001c42c8a9680df058c4ba40078fb6001a030c7390f8901665758ae724562b82019c4490b19001e3f18a9500b2001c01980610f0e02cc004c4f3041a1bdc19d8009049101865448053006601840378a9700b21f8402481a5150d01be0308033012e4c24003803300c2025c02c807b00de2bec550809115e101be3f0806100b2001c019809700f61fac4fa8c1d0d222fe406183eb00de022c5468091900e48ac549408b80c22a5a037caaf00de352203dc85f2b5101be55287eb13ea30744d595831556042c0be406180b2001c01980610f0e3a342798243026d0186544800700b200cc029806f0f02012403090590e560ebc3418b3908921fbc4fa8bf92b3d01860038e8d000e0164693806f0f0202cc01980c30fd627cc64a89fb137601243a58a8315162a3c5498a81007e2a340368dc52492048432c8a8503921a4c23f807b077e2e0c0e68a4900c20c4c07b937080c327fc44e87110aea27d45fc8f0d0cb227ec4dd888d13e6325403680d72232391c0308d4880f70164003857500f62a2c3f589f517f22a347868121152627fc44e8b4f116e22cc47a813d01220c8c045409180a629240e8812302f60a14007408b856a3994201871102ae2dd203dcfc313a901be01980070166016403d893101861f8402484ad07f600cc02c80490aea001c74680b307be43742ee8121077a349c02987eb13ea27ec4f989ff17f222644b28c95113a2a0c5458a8f15262a04546806d0a4a3c345428123025e2cf4524801100de0ad40e681f880f7001c02c8e8d1a4e00cc02980b30fc204dc02484f5095a2a1c1fd87eb13f627fc4b2889d151e2a0c5458a9315022a342928a8501a2048c03d8a65077e3cfa019c00700b200cc426808b09e655e437b408b974e00ce00380330f0e2d7c2fb843327cd00ce0198059000e1e8c059803e8067001c0198787174e4f22019c0b3042a00fc2799047030d001e54a8a890fc2022c00394bd00662f740618a97152202443f541039d5a253a048c5750f2e0fac4fa89f317f2307445a8a8b192a354c6a4881522ae1c24385810b16ea00a44bc8973151e1984831806d0206383475b8b4f26b208ac3b186e6811700cc00380b300b20f540488139011502460298059000e00cc3f08a8707aa3654059809102a22a4c038885f10a61df40bb8153027e1a0a0a9c3d500a6054c1c88b5706c203cc270922282ef014c0bb41538aea38243f589f517f235247798c1d128e42c440c82ed14ed054600380330c9602461ea80b300b22c9c0488b2d0273217c429877d007e03e48e8852909da1772092c65b224500ce54a8a890fc2001c0198a9300e2030c69b8a9715062a444028d1514ca131c4fa87ef292a1ad459e40fd9522054c54640338c9e001e0198007018f338454940079512014c05987e10066416442d87970f22049406387eb007e14744f98c9513ea0fac0038a910fd627ec4dd87970e9a2dbc54383bb151a2e0c07e400795c62c040038aa6824b216c1ea839710523b8c5c2410393e6325430281252cf2155a07bc01b05ad001e45a89ab163220342ba8b0d0b5a349483682e305c2114c4438007111625644b98493020624243a98605116d033e133824a806700cc54a409383760cbc184403395222a2401987e10186024c5478a9315021984067880d1672) (ReplayFast.packedGroup 6 0x119c26c404980621cfc71f400380360cd409f800105a24efc4a781d7007e058c0018049005609d4133827303fe10b469d886b10ea17042fe4049803600041688335277e253c0eb800302c600c40e280491ab2126c23384d900e201bc21681450236036a038c7b70165012619a807301d1000e016802f0ace07142388c7903de1362000c335003602640c480a70d6e04fc9da81a50062000416893bf129e000c01f816301b601d4024849b1ab1000e2b381530ef214643e24001814e1adc000807500e100060c481a50062029c19a801b0d6e4ed400191b7014e0cd400d86b7276a003c000801b014e1adc2e085c717fa04bc25440a78002172c05f80a7074e062400085bd0b82172c19a801b02220b2c1628031027201d406680bb001e040c3f3885b07b2109a09cc3351939044605380010b82171c19a801b129e06b40be40a78002172c05f80a68207118c01f849702a1029e053805b00e1029e00085bd0b82171c2e583350036029c23f84c3097e05dc08882d1255a0724081885f1c1e0382081c10315f22bcc09c8af08207040c57495db119d040e0818ae115c604e63f58be918c5029e0c48187014e00f400085bd0b82172c19a801b02ee04e20c4c099066a01f40b48e5a830f0cd400d8177007200042de85c10b9604e605f80e105a2044600386e5296e030c081cd650fd5038619a801b02060882053c0010b82171c2e583350036029c03a803f02ee031416280bf007e08845b8829901c2159c3e2851909b103860978007296e2f7428d86f2814f00042e580a7017e00fc04c801b066a036c1628123060e253a024c33500361ea40248030814f006c19a81890002033406285cb003602fc9db800e8093006c2b384d90007118c007400181320cd400d80e119aa04440f5808100ea058c00180a7031204e402481ab000202fc0c341ab814e02640f5816300360cd435b813f007d061e8f984db0d3614443d480308093026400d833501c201d400181eb02c6029c0c48139009202040888cd5001e126c00080bf257e47ca09cd0870b61029e053801b066a026407080810222335400080bf02720b2c018855b0a2e137a09cc0a70132006c66a833501c2020400080bf00ea0444110894f031a003c0db8497276e00c2053c11100361adc24f84dd0ab600c40db82cb129d000e00d800302723bea001c09903d6058c00d833501c201d466a81870312421c00d8335013207ac0b1818919aa044400180a6831306b49a1803e814f006c19a809919560382001c187001a1f943f187df00060a4c9db93f2809302640f5816300360cd407080750102044466a80bb001e01240c480a7006206960db82cb129e04e635b81388313126424b8187800e18ba024c01b066a026407080750102044405d800f19aa012424d817d800e00045c28003036e0a4a024c01b066a026407080750102044405d800f014e00c40db90a10596253c35b8048814f118c28984d68133026405381398d9602fa088c33500fa04160b48e9881cf041401840bf800e000a05dc1ad074e4fc2053c099017e0cd400d80a7007602740b180e724d602ec00692b8817702fc19a80a702c63a6403e809d0132006c01d91f3052606dc2898030814f01c404c80bf066a006c040807500fa02ec09c950d0222136c24c80a6827300340d68dfb198e00fc053849d256d0446a868463177e00c41658138813302fc19a801b0d6e04fc04c803f093e044403a87e5014d026635b833500364ed405f8099028a058c0078e99093601f426e84db0a222efc6168030827f07641628220817f02fc09f86b700e1054e24f81518ab6136209fc00700360cd405f81770b7a17042e385cb011a054409f831106d60e9c1c8815282ef1b0c0734153a06e52dc3f589f513e6307464a91ab2545054616886c9129e04fe0dd81950b7a170405f85c70b96023419a8c9d027e1b24038413f81861b9481b94b70aea1fac4fa89f3135632542cf92a31fa250844428b20827321e4091c03d00720b141108c5b0845044619a801b1d32137426d81690a2203165df93ab0061030e3a18afc80e3006c19a80710442054419a830b003601c411084191d3216f406d926b0836398c16282d1061a06b46ba8c9d268e1f84062803f0132030c00740c5893e156c35284d90f060442038c335061a06b418583911aea327400d81fd00e2443c74c85c7027e1f840ec869f0d464edc00780e907d200fc215855b10ee136428c8ef080e30cd418681fd035a0c2c6ba801b02de058c20e8e63018a03842de813900360cd46ba830d035a07f40b781630616107406280e10b7a0e9487193471cc60e8c1c8819103b21a7c351803f17021454091855b00e21512062c01b018a054c0ec86a3007e156c26e415383c600f415085150d3616bc256800b014d04fe19a801b221e04fa0a8c3350616006c20d84191cc604fe06d8e990b5204e600387e682231124b1d40e98132058c72d40c389364eda02ec31f05be0172059c6ab0d05025e35f85bf2649025686b8689037a06d46eb409199720d62038ca950bfe542c025c007153100265768a4f162d001e3ed8a9500e2001c30c804b007a1e1c0598008809701c404b804b000e18643f080e900922a4c3b8808b9666014e3948a010f85012e038809700a6024400386190fc21f8c0748049012a022c2f083310272)) (q (ReplayFast.packedGroup 6 0x4132191c32314e1140601c814089e31b248f444e982c64be40f544e58442088c0eb934a853f0d5414f44e38e1a2bfa26ac2d109a913860dd830889ab0cd495644d18a3636cc47b44cd8d7a31b2265d27f036e17c2264ceef0fd50ade7748d8a81af308415b40d18f42034406b44c79fce072c631852d0921130e8a68636897f0cac19d44bd847e0d9a25dc08718dd12d6165803085d70bac3f744b38bee3a8a256c2e71e022a2c54183df0cf112ae35e91e889531acc8f44497886a3e72249c86d0bf5123e3f589f517f23fa46e4915121c912361b88d12827b4d442f5813c824f4324184830f0626016c09387ee89170bb4a2d44898136554a242cbf9183a3a0c3e7915088fb1fac5f287a688df1aac05f44638cbe0b8447342178a961d44312418997b6085c81e81890d8633a2027cbf9009e39f205cc109021602e2206c7090819118613990a488bf159423884de8033288c4d28a1f131e260c6a991af20323fa400c8f2088bb112481e4437810210da22bc00714c5114622c8ec6889b1dbc378444b80f2554a21fc8090e9e479221ec0fb061110de18681bd21360c2a0bbc60302ed02160428ae486930d247748a910bbe1f745478a8b1b9e012c50e87df130e2a22219c49d09b910be1e38e80870b0e146894429878e2392210d2612502108430488b312ee4e8a210cde3082f417c31d440590ea0b44202440d8e1639448b790a31a7110162b5930e87b3188c1ec938c84ef06b413b44038c1a48fa1fec2cf00610fee63b876922810fce22c87d3242a34340d081a303363dcc45088a70a06163425c806900290fa63f58c1f1d050f9635982d123d21f1443a92fc87bf05bc43a822a87bb182c61a42c783360b1c4da43db8f9e49421e7c80b15010f0629783c08793154c69a87a7243e0f0614188b2877f1fbc4fa8c1d181a14146f943b5a47a07e445391291e8a20da1c7c76b071d0ece98f9634875f1c441be81a314310eb61e38e2c873f1d741c7c3c5106d0e368af815a87071824a204377800e530216bc2df00c60bf2163c7cf0fa61f5c2bf429d9fa619cc338819b058d0a6e86b8292852f200c81441f39f3607ca146c80305190266013809881eb196416b40ef90160a6a02bc29700ad01960038064801f03bc007408981ea003a039c073001d0106020800e8017002c04442958cfe135a0dfc00d0959064e0da819281f710b414a8426810f435c07d80870fba03ea089cd89163d017e233805e81f706fc54a80070e561be407d811319e90a363f58d8913ea27cc3038c1d17da41bc14e41e1811a07aa089c66f14362aba07dc72f01f64d4405740fb994a2a540df80fb0226001c2ff86f91532200c41c8de714390466003828c82271c8c089872b000e21dc0df86f9077a07841b58119051b1fbc4fa8c1d1be62a6208cc31302322ce20f0c1bf0df206920dfc72b152d03ee86b80f301f6047c12340fba1ae03cc608872f0e5603ec00785f7023a0782089d0d701e61cbc14686eb0bba1cbc14686e921ae03cc39691dd0fee001c0a1803f184a044c29f8e4907e64e840ee832d0cfa06fa146c28d2861044e00391610e5a51649f540fb89e6177408980fb006213ac00743758aea30da1b7c4670b71046628d8427084a0464138803086d3001ca104365837a012214ac295270902ae4f980ab17da08d20efc18d03bd0cde3018d5312fe2fe44c18bed1342284441c82351ec62064893893684972c047e78b0a83d31b1c19b917d10e20b442df824b007a07a21afcbb10d490d565458187830e2a221a5c5df015d0d26003820d28110d0655f8809158d0cfe53b880914fd0cf63208ac481ab035452242e595fe2c0c37d8b04845f08bc485897105c90cee0b7887508590cc635d8758864729bc301800714fd089e113928686431a0c2358030863706ec03d873f10463ffa04ac2070e562f6c5e3811f012901e603c800e862f33b438b42f98c420be2183c05506150c0e3918f4085ab109c216829505a90be6311803e85af1d5c94a879e858f221c2288b74858304247b44099a28a1c4404c414186ce0d840a083e6856726ac5fc8906810f17ac04342ab9af20d8a14ec6090e89091e123836685371dac1e48836853311cc25a41db807e076c9b2878505490a4e3428683037a30aa147c6ad268d0a161e983608417082c21642778d660b4410d42598a3603a61948eed177e03a2004c009280909363b787270f8a1424377424b8d8e170c757424390da302421341cd8b8e006c0e642418d861ad211ac835051e20e2115c3351861085e3958683042b145c656420d8bd202ba103c39d10522f6c39f874102264e840da85a6840b2b3c37d8ad283ff398457041fd8e160e1c73541f98e1237ca0f7c7cd0fa23054339921505fa042c131838c83cf12cc2c241cd8ad61b2426e41c985a21b244fb41c58d6646320dfc6a50fcd06ae397931a80cf019c2c341a59b4e1faa0c4c5f7023e1a2428b844307ca00c20c3c603009505f6401875502fa180c3e98dc082fb48146444177800e2b1a0a9caef0aea2b7a0a8c0070ced04e654191eb152d04ce5e78a80825f00f4169411190062152081ca8b14ca28ac5418f7f150103a6aba8030819b2a8c3fd8a9c81771c3c92140b38906121c5a840a78862124204ccbc30f42499412c81e7271d01d623f92b080e31684099406f8936) (ReplayFast.packedGroup 6 0x1a64331849087e719644fa89ab178a06844fd896518a22fe422c8557002a0c7cac98d1d07e5155e32c89f513562f140cd81a31a1a27ec4b28bf908b212e42818d2a809f116432c87eb1a9627d40d1819b009d155645386ff1f610e2e1458c9082131544800402584c624cc4bb89c90716009408581090e36163422c84c28087010c443454d8e12362a29bc70b06f22832266ccb9227103d63f689f5135645144fd89bb13be22d46e186fb23621b743d080f5170614dc75b44b585a21332121cf4d0cc20fec8b791551ca105b64368c09048610940b684b484bb09745ad454ba0de1d122a4c4491989151632c83fb076513f6168833a81b30cbc36180d8869f1b0c99242fb86da0b6c4a18941124224ac17d834f1f0253aa205c9f3192a27ec4ef8f19243e388485e43bf8fde27cc4018c37077e2d8a06dc33500e6036a10ec1d7035e14f4205821c89772bac5748d15156911163558c6f06861aac239844518de13f435584ba8a7f0ca49a3453d835e1ab4975453b8ede1f1229ac9fd134a0e0c7d58c90871b0f34648893d201e238c1c640af98920e0c057452f85a2093407442978fc62a6209dc8031346284450f8de30c6a205440c82970a064d6207bc9ed01ed039e2b1856910ea510c5df8c17027605b462d80e6864f0c9c7cb452980fa2eda293c3351d4d0e0e4fe89a513e62fb41c1452588461ee42134521a42e451c8ae451194b2394452d449f8de24bbc3e341798016026a08ac11502f10226044836288f3314c727446f967e1fb2221c4430d0511a63f58d89131627ec4f987cf101626ec5f68c9517b2318441e828b02623242210c07f02090c7618e8420820b0cd4082443d893e158426e44218342301a136c21f04da08821bfc75b169d05964cd893a81bb059497c80dc816b02d423a80e886cb30249fe414982924b9a1a5c8af139e1c7a1a4c6fb15750cb697c9552861b2bc455b8a531d562bd2181d361194d0c06040832f03760c32097c717228604bc2b6420d88ea0832160c02b00c209b45db427f810611e401841ed916641fa09ec13d0cc220243aa8fb9106a287c50e89b9116a1a4c29389ee827b32e46a78cb7027a09fc09a88b711ea20243aa819f102a284450989b91892277c69787ed0f42060c0f681d084ff20245f8413d8cc220243aa827f144244e46108287027a57ca13fc75513be26ec3d0827f1a5d09c63aa89fb13e6277c5f68c210f41083639b868a83d32fbc66741b1847e11a20becee9102905de3858709114d04f6b2389da82233c0454a4103836a4282063c23d006102be4d180c6812f0dfc29d4087957205dc55b406580ca083454b4065810e2a34057806515260d243ed8a9906962a2c40188110fbe2a247a7809702061d2c6fa8a1f143a26e460e8dc5150a16fc08886f526a2206411f8139150221c41809133065a0402088c0af00ca2a4c043834902061bb43ef8a89151a1d2c7a7834b15161f6c54c8df5143e26e46e28a850b7e287460e88031022176c40c836b06ce2a0409c8feb221644ca081c097010e02bc0328a9306921f6c54c834b0fbe0d543ee86f10dde13bc27a813d00623e941338269047e2a04081830f020207a4088410395022a64a698b3714ca04047f581e91282040a09ec5eb015d025e04380af00ca2a4c6598348810f019454980af010e17ac0be4087815e01945498097152218cc236808706061ae43ed834b027a4d44080899b0ee609ccabf8a80812f0d2c54587df151202bc04b8a851e9e1f6c5c88a9882fb1ae463c829280cb02bc3ed8a990fbe2a247a788110f2e557c04b8a8502fa2a2c3ee85df00c905ce50b8a8881c7202caec40df82c6027407140c99956026c06f40c7846a378c7d940bf801a4cc203ad11726b1017e401804a800300041f582711516017c2e085bd150e14845448355000e2a643f580ab152e01d406340ab900602aa02fc51104e2000419583eb0a42512402f87eb13ea27ec4f989fd189226ec5f689a5017e33843f48a8b000e2a640b98c1d17f22a1c0548a97100637cc40c8fab0df20c2c02d85870b1a51b422485050d06098c4018797095e2a343f28a8f23fa10848af82c0817f001c19587e9152601d443b843c80eb0cac64e830900fa06543dd8a8d25264864548873116da2e140d88caa80bf017c54b80c70a421fac4fd89bb13ea26ac195805f152e0c240ca8c9d0192058c0b48007153202fc1b28a8f0f762a34633807517c10d9605f800106ca065429240bf832a00043f480bf08de1496546929324322a44398933b1d42574a02fc163029a09c4545852128922a1c3f487eb13ea27f44d2863706aa1494549805f0fca02fa02fc7eb13ea30746d68a910656001c54c880324562a346fd805e8a4b18dc31e85230a8e30745fc84af0fd21e5c00381731532200c3048df31032493c131855712ee25e44598b7504f6042c01f858d093a4aa2290c3a7152e0e44540880724b90e8e1d1935084e309c443a8a930bc62a5c0038a9910060cac2f08bbf166648ac2848a8c80bf0c2c02f8caa84e3178c54b800715320cac0b7827115264f8c401925c84e31e5c290832b02de00047fa827101f60b54213936125bd14862e3816f00020cac32b8f570aca2efc21e451f8bc62a2a288c001149109c6216827105a914260de830889c30ca427086bd03760e945db45078b66))) (q (q (ReplayFast.packedGroup 6 0x1b24111818d0d8a1584001908d0b3a2a5c3f589f506c23fac540407389aa006c16886c9044606343cb83eb1e1e334421684f1211a058c5d8400b8222006c2ce85d5062605bc2e381490016039407d856502da01cc54c88610c46109c165811b1af20ee2039c59d0016157c0a480fb0222006c2ea85c719aa05bc189882b00e601fc3f2809d151e00fc16282f480ff20ac039859d029204442ea831301f6002c2b2816d0b8e006c0b780e519aa01fc04d88cd0d8617cc10f81af2a19026e00d85c702de039435b826d27dd01fe088801b0b8e0c4c2ea816f15121674005856519aa0234072847f098209b4018807f07ee2a1a039c1110baa0c4c2ce814901f6002c2b2816d0abe006c2e38cd502de01cc01f809d01360f5c0df81e28137044400d85d50b8e33542ce800b0abe0c4c0b7814901f615940b68073007e0274072805b01361adc0eb84db09d211242328a8728da331204dc111003617542e38cd50b3a002c2af831302de052407d856502da01cc01f809d01ca016c0f188cd0532425c543946d0a9101ce00d803903b207548fa88cd023a026a005c229029203ec088801b0baa171c66a816f06260be454c8073001600e416281d903aa47d42158a8f013621b4aaf811d893217ca005c01b0b8e33540b7800b028e18748fa400b8b8e006c0b780e50016195c08e886d07ae078c466829924d90f5e2e3816f00361f940eb849b09d247d2039c01b00e62a3c35b826d16650be611485d507ae0be498a40738b8e006c0b780e505ea0b2c2f1955f0d86117c26e821f09be00c40d7844100e50bd6110842b0d8621b4aaf40fb8b8e0c4c088801b0baa05bc0728cd5028a47d43f28a8f05ea002c08885d5062615942af803f26120b1454c8c5b0442086436184612abe21b407d400b8b8e006c26e84d7023a1654361800b19cd0bd6088801b0b8e0c4c2ea816f19aa05148fa87e5151e126424e85ab013600fc62d9309058a4d0c54c8221035e1304aaf886d0cad052611481110baa0f7c82081cd02921352094c65904522a242de8111003612bc53283130fd627d44fd89fd13562fe44dd89a5228a3fa431f81290c7a151c29185510b0e01ac17a82b3005248543cc895d08a6124463245878b1a112400384d71eee2a62094c7eb13fa26944f98bed13f626ec4fa8bf904520c4c0a6812901ca016c2c387cf0aee001c54c8fab039e319a31fc637029a039402d85870f9e3624025462d90d60b448dd873b189a302429345318a8e225c00391911531145e361857e896b0f14447444382ce2ec2209c87509690d7e2f085e507fa21d475187cb177633ea1a8c50b06a108de333823684cb0994161814084f315ac6de42378cd22daa0eec30b061e06ec1a240db8a2e2e3a069c16901b5018641588510b9a01849e985ef0bda209401881b9046e09e2030c6bd00c203cc34185170181018635e85dd0bde17b422184f701a600c429882cd00c105968e886850d1203e45bd85db0d861104a83803e801f111483986a70c5a35e47c7800f07a60f445d881dd06be4e0c71484130f81003e3538f8f1cfe18b40b28363001e0a4a31cc22522410d6e143835a8c5b11b434144ff8d5a270a27cc4f90c5a13fa319c30b0612033e02a80ce8c5f175406c86208c5b08941d083608b2f2fb461b8596819f0d9c3fb80ce8c5710bc61f8b4e850b00e4067828488732d3c4b688090cb62eb468f84391a710d265608349157d18a657b8af50dfa2bea313caf50df62bc20e7c49112b2257444381cf11791896330876117c50f7e11483df02210f5e088886107ae0b14311c313220a08a2310cb3d0b39131e3d085030f490af630184c681af035c15e409980460262055c6030155186640595dc8c2f0ddca32405980be016209ec6fd0279184e01587be8c17204402f8e828c0b204402f88188c03204402f8d988bf7204402f8cfe89a3144c26844c78eaa19ea002c005098d0cde40183368b730ddcafa452f8d9214ba2a6c37922b114de402854c875f201429b406580be019218cc319075d016602c85b88a033d642ce448d900e1232060c6bd01810d960178364895b0c642564285850a140218dc32f063501c6361807080071adc001450f805e143a210c5c1084110f6358843c86df1aac1b745a18d861682062c329018901be355806e84c30f1413045f58e5e30ca2e8cf010ba117ce23390968bb34f1c23985c1140a31e22e1c80b1071044e02f8b2d0226170a25dc05f1c4d07060188079178235d40e0406580ca12ea2eac0651685044603281108ba70194434434580ca0d122e8c06514bd173e0328ac28b9b019443f45cb80ca17422e4c06510ed1716032887a8b87019459845bf80ca17522dcc06515d116ce03287e68b5b019436a45a580ca1b322cec0651529165e21782351165164e86c8b4b2055164603293711529017e02f8a968b170c94522458380ca2b1c7e28ac3248e2b122bfc5c12649082e405804a840b081456a418f8c0e3782067c18f019d03ee10580fa8afb242c85d457ba3a6050213cc2cd04f115ce39186f1278e10c637792fd27710fe632c831926aa14840d182df10664854443843118c90f0e69781d10306001468f4353a49e37ca12ac3c323720fe446b8b7504aa0d4a2b8c7d30cda33122b7c49d007d15b604094cc8ab727d44f98c1d17da22a441a45578d2a) (ReplayFast.packedGroup 6 0x12c2ce8003150a1fac4f98bed04162a3c32c8a650baa063c88f80ef116622841f98cf1150d0066005836b00062a142ce8a8d14ca0c7c08881e50baa1e5c2d2868d00322a2c3f5855313ea27ec4f98c1d12ca2fb4039839728ea2a04105803d0b321f8454c9113223e41bc45988b71142256c00a84b9096e125c24a403d8b3a000c5428a8b0fd627f44d283551ad500662ea90650b3a0dac00c8a8c80170dac2ce8a8d001600f45498019151e000c5428a650b3a175460485f9009e2a1a01ec59d0452175408880390c5a144c6044039952e017c1b5925b0b39002e546859d045204442ea83130092002c0b7816302d210742038419151600f45d884a90a2a313408b400b80922a342ce8229022217540058a8b007200f411583bd02221754168836b000616743f589f513e630745f6807f2286302437c88be80ff04442ea82d1049a1454548874b0eee377454c403d80062a142ce801106d6175454987eb0aa627d44fd8c1d12ca01cc25c8c0908b2038201cc59d06d61fac4fa8c1d00722a4c41280728073175420d836b0b3a29944358a971fd613245408a91049a35e2005ca8d0006167408885d50626002c16281d904364d2c006803d0072188a01ec03d05461a943f284a48073175408882c5007200f41b5859d10da102454b81db09922a42005c36b0b3a2a342ea807f10da21d402f8a9700162a4a03fc59d0222175403f83df05a212cc1de803f07b22a64051c36b0bc617dc54b80a30f8501fe2ce8a9306d62a343f589f5183a178c039c05f1b262a5a038c74f0f4101261b58a8d02221754189813f09ca0a9c16882cb152601241d5839728ea01c40bd81d7043e065472e80731516000c542859d14ca17543f5921913ea2a444d58c51092645b417f8a8700d6018c7e58883017501ce2ce8a9300062a143f58553243227ec0398a9080e31754546836b0b3a2a4c02483970756000c542824900e22a2c3f5855308fa27ec1dd807393be1e943a5933a80e31754546836b15264194024c59d0033017c54b800b8e1a4432001c59d045204442ea8313003601cc0388a8f0d6e000c03f841909c9000e2ce8229001604440388a8f0fca0d5454486b700e60dac0018a931516001c54c84af14ca0c7c2ea83eb0cd616842228a870092017c54b8cc3057e361400c90310eba1d6c8af8f6880930eac024407180e616740018a930452002c54580071532044453285d50eaa03ec54686c30afe2a1c3f589f317da01c45448619267e2a041cb8a9680e308a4088801b0baa0c4c2de80df00e2046c08240fb8d1a2a2c257859d0cd619644668c09072e51d4540880b011a03862fc8a86811b1d543f58db7224636244fd85770aea15e429586091376073a039c003000e1674114808d0fca2a4c2ea807302c605a45478a990eaa01c446685e90baa1674114807302d2002c5458007153202343f28a8f00062a4c0b1875500e22a342cc8129150d01c611485bd0222006c2ea83130d8601c484b92a708fe00fc162822120721faa046c59d0452002c1aa8073029a2a2c6af87ea80e716740018a930452002c0038a990baa0fac03f8a8f0eaa0234546865900e62a241aa846880e7000c003807f011a2334039859d0452044400d85d5062616f40f580e50bd2034e936817881371334548408d80fe01cc2ce82290222006c2ea83130d8601c4091808d0b7a07ac95393a8811b0444361859d00062a4c0038a99151e1d54114800b1516006c54483550afe3624a3685310f9a35344c8407f8b3a08a400581110fca0d5454485d50fd627cc64a807f08fe0a7c2d185c103c101fe2ce822902221f9435b80030016006c189807f0b8247d401d869a80ff001c2ce8229001604443f28a8b15321fac4f98c9515121adc00d8313150e51b4298808d1fa101ce2ce822900162a2c0038a990222006c2ea831308422a1c03987eb13e6325403f86b70fca2a24a36829f0a623f4423f808d89b2023422496331cb501fe00380030bde2332039c59d0452175408880031526001c54c801b06261b0c091807300fe2a3c07087550fd60a9c4fd89df0f4a151c04d8a890b7a07ac26e809d0add026e2ce822900162a2c2ea811108422a1c532800715324cfc2f78a9680ff167411485d50222108454380031526002c54580071532006c18987e50a7a2a24298806f01a6023497c8227007e2a449c98ea880e71674114800b151604440018a93000e2a6400d83130df201cc153809b151e14f403f409b8eaa39ea03fc59d0452002c54585d50222108400d87e515120d54a36853100de034c046859f131a17bc60e84ba80e70c4c08885d50452006c361812308422a1c5498a99084610b4070821d0b921f943958a89152214c4113806f011a034a001c59d0452002c088801b14ca175418982d10d921354111818d00e601fc63c868102d2026c2928527211a1edc895800281371674114800b022201cc2ec8a650626175403f87350df212ec508898f18f205a4543811b1d32396c2de808d28d62a241aa859e80ff168403f86c909aa006c1688223031a2a2c25587c510d6151c2b08567152e000c018908d02d2108c08d83951d322a042de8355125d01ce2ea81110b3a08a403f83130d92135400d82d10446063453292412696397441f807280ff135436482d1054203843bc800280e701cc26a801b05a2)) (q (ReplayFast.packedGroup 6 0x26ac5fc80630f9a3514873867080c71fac4fa89ab18a20c644f98bed17f20eb404d8d4900d6018c14e416d873a452c184832f02d906fe20581ec835f32e46ee4043992a15d42408fa30366118c02141aba0c21e9203fc73100fd063e40481ff15c229b432d818d8baa1fb46a189f513f627cc0d1819b116a277c5f68160813f2b9c59188091622196c04f417b8ce6352c102409f8fd627cc5f689fb13be27d445a89ab013e448c1028d4b05de06ca04fc6730346066c04f816115a6343457241619a9e44e43a7921f026a058204fc09f15cd05e65428a93152241b4543416d8426015485c416b85ba3ff208bc11701f24d720b0c35b1765056e1de91e70265053655181611b8d0526821827d1069051e90e8aa0827f20ac0998355027e1fac4f98a8915162a045f68eca827f32f454d412d8c422cfc2e74129935a312448b82eb0ce5048e55d83490ce104762f08b33177e0b3c39494390859046e1c88ea122f62eec01f80f906c5045e07993991dc22dea07dc3e50ddd00ce36485a10bb200c40b480328073058c01c40e189de51fa06fceb101a708fca518bbb11f9028e0b7816b17762ccc1c98c2c813b00d43074089a2f649bc37784f309ea13bc5dd803f1af2022204dc75d06fd01fe5be86ee80e722f44e888b31be6098c012871b24f63da492740518dde08445be403d906a1db431a40338b7a006c019803901ca00fc069811b024500e604e80338b7a07aa005c01b0d864a12001c04b0222002c0198a930d7a1754168800300a218c403980390e961f1403f8a8f007a3d6a03fc0510c62000c0398111001600cc54986bd0baa0b4401c874b0f8a4bf43af86ef152100f60398111001600cc54986bd0baa0b4401c874b0f8a14cc2ae803b00a2000c542859d007a2a5c1148a6506261f943528a891b6a3e3c0608449040205a419b91f50b1e2a1a01cc59d007a2a5c088803315261754189807f1c7200e203fc59d007a2a5c923859d045217540b1814d00062a14028803d152e017c532831f07d601fc01f827b0fd627d44f989fd183a3fac5f689a50c160e34304883480ff01cc0288631007a2a5c088800b00662a4c35e85d505a201fc54787790fca1f1454483550a8e3a7203fc07300062a142ce8051007a2a5c02f80331526299418f85d507d61fac4fa89fb13e627f460e8feb13762fb44d2860b106a04d41c6828b1a5e1e2c548403985a200e421140738b3a00f466086f9097501462ce8111001600cc54986bd0baa0b44532822906262a2c256887506760ef4051403d801600cc54985d507d63c3c39a8cdc8067000c542859d00a22a2c6b7800b0baa0fac532859d063e000c542803d00a22a2c0038a9900e62a5c3f589f317da44e454889fd134a27ec4ef89f517f2154c33581110bd22a1c2f785ed0c7a01fc018810700661ec203fc60918e244e42a9863d02b63da446e875d079220dcadc834b0a0a45aa039c59d0fd627cc5f68c7113fa26944fa8c1d0aa6037c3058ebf0c121d7470f40518b3a08a42ea816f001629941898051153225f402f8a970fd621844fa8c1d1fd62a041ea8d5d084d014601e800b14ca014454b807322723afc548874b00fe27d47f58a8103562cca03fc7eb0b3901ce65c859c80a316742ea803d001639d404d403d8016175401e897d00062a142ce811103ca175454587eb0aa627ec4f989df17da35bc54583eb06aa012414b403d80062a142ce811103ca17541f5803d15161fac2a989fb13e6277c5f680df0092012a01ec59d0fd62a5c4fa8c1d0b3a08a42ea816f00be0ef4189803d1aba108a01ec5d502220b2c599400b80062a142ce8a65045217541898a8d001600f45498007153201fc0b780e1077a109c211886d054e017c54b870d01f61fac02889fb106643ea028ca970e1a017c2ce87eb08fa27d44f989fd0a9e26ac60e8bed00e608d417982f105d20e2449b8673114e04b409887d300a243f2070c07f0bc616740038a9900be32ec2ce8cb9007a001c4668a9901c21834082c7e5151103862ce803d1526001c54c805f14ca000c5428a8d152e03ec08881e50baa0fac73c80e081f716746608ca081c320dc3ae8c3f1166243c5a7870d01ae1e9c2a78b750712443203fc59d007a2a4c0038a9900062a145468a65022207942ea8a8b0fd627d44fd89f3183a277c5f6807f01c2017c54b88390e1a43dc650860b0c120f2445340e18b3a000c542803d1526299454587eb13e62fb44fd896513ea2fe42a9800715322a3418f811103ca31c406f86090bd22a1c22c8b99097220dc00a875d1c75037e6b7859c80ff1fac4f98bed13f6277c2a983eb1ade01263048607106220cc3d295b9184238dc06b403d80962a342ce8003150a08a4189800b0baa0444168833b15161fac4fe89a513e62fb44fd89bb13ea30745fc8a65007a05340b1900f0c6e18f430485470092334402f8a97194237cc305817d0df20ecc9ae8cb1151d01262ea859d045205a408882d100062a141de8415009231342f494c5150e1d2c5cc88368093017c54b88371b3637ca01eca8d0b3a08a4189800b0baa0444168833b15161fac4f98bed13f626ec4fa8c1d14ca108c21683bd10d6017c54b8c5f187e0e0c650860b15120ecc00cc7e5151d002e2ce8a8d022217541b5800b00322a4c359803d1516419402f8d70807b175401c83971502) (ReplayFast.packedGroup 6 0xfc655950d022a052a00bc59d1522013400b86610031013654c80170cc23e0c022804d0e6a178c2f480610d4e36d4224821501221fbca4a85d5063604b2048c7d3195d018604b8abc802f2a6454185e90bc602445458809014a17543f789f317da5794304860713fe22744fd89bb113227d46288bf9009a3e0c04f80450e6a299454781290ebe0e3cb0688b700c222945248d391fce2f4c1be8f55033a0abc16f81fb134e02cc00b40a59506024440487eb13e62fb4af287eb0bc602445458607009a2024022866b0f2e20444fa88b5151e1d7c8b7960d077a09840ad84f9139e08942f785ed0dbe00c41298720813f2a0c04bc80906aa579450f898f18921fbca4a862f151251b4ad140919f06011402687350bc6400c6da81950892147c04885d50fde27d44f98bed192a1f945418c5117f21754404842f06aa20d411a8a8914ca1d947e88c2905ae380a048c0450e6a36d4224807b0fca04b46068a88809b01342ce40638af215dc4fd89bb13ea26ac453918712ae3dcc5e28004809b2a64031804d012101ae2299214809b2a0c54680630a3e3e0c3f280450f2e17a43f58a9113fa269414489f517f227cc64a8bed1356202432d8835046a10bc544876528da3f444a38f0d009a02947018d0d02b211e431d40638bd2147c303860900c638240358ab506822afc55d8abd0ebe1fac6db89f513f627cc45a89bb17da51c4a6f828b213e324421c834d045a3f1c4a3406b80c6147c30486070bd2027c2ea811f151a1fbc4ff889d13e62fb44fd89bb13ea025c0358a8f1062029c53240978fde27fc44e89f51ea2535404b8b18823f17545728ae115c622540e78a6d27620d1c3f689f513f606bc4d588b513760f143c780370afa10e204fc0630a3e1824303952300d62a441e28a8f02b62a343f5822513ea27ec45a89bb087101ae63a87ea80c71f942f18354808b167403185e30b9a2a642f4809f012a2f6c08f806b157229a44288a9b07620114139818880d7178c2e68063013e051c3a580950baa1fb44f98bed00d62a620a3c72b17b6047c37886ef04d20f8a027c04f0fd627d44d5914513f626ec63089f317da314432c81470f9e202c0f7819b091d051e3048607106e023414582db192104a626291508247440c0e840a78cb236dc6288bf913560b1c41b838f213e3f1c1fc91511e1a428a04bc76b0ed218244168833058e025c2908bd2813f2a0c65c8a8d013e147c7c18a9300c6178c2e68a9926561fac4fe89a513ea31444d58c49014e20f40a7828914ca0f1c1e283191de9029e3f589fb13be3e342ea89f5014e20c40c68a64814f182430387eb13fe22744fd89df13ea2fe441b87cf14ca45448d48c46813f2a4c7c187eb13ea27f44ff89a5113a2a3462889ab15321d743ad851f013e1754532818d063220b441783db16ee1e7204fc0630bc61734995408f85522e72035cdc710a22a02031c59d0fd627cc5f6806b0bc62a640318c1b0b9a2144b06406b8fd6018c70485e31532306c2f489f513f627cc4d588b513762fb40358ab506822afc5608abb06922af4091809f2cbe2ecc8f28d7304e21a541a3818304ae08ba035c9f317da2a640318c1b1b8e2a4c035818f155101ae2f18a9900c6306c549808f0b322a2c4f98bed1b8e01ac54889f317da27ec4dd89f5101237746a7842f073e444c5a788bd12da257488a8553024a2c346c0859b014e3722092c8b51356051c692406b80c62a6460d85e915ca2b840ff941b030201aa047c5e90bc62a640318a9313fa26944f98bed13f6277c6248c1b03d604940a48ddd250e023c09483f10f41052657a8b0f1632180c14482bc811f306c4f98bed1b8e27ec4dd89df13ea22d44d58e091012595c047928727ea508c094869524ca0582092c9f317da371c4fd89df13ea22d45818aff02a60b940478170813f0ddc55c827d157e2b0455d8a9b042e1fac4fa89f3116a2fb45d9911f20de37741a6822d169e3f1c09240638bc6018c04f41479d6e10fa04fc7e5028e32e404f414799722a640a6861702924a1c0a3414986ee0da40a48aaa80c71f94031418d9356314418c8bf9073e10bc88982c7169e2f4c7e3915082db27cc5f689fb13be27d445a8809031901ae0358ae680c7178c2e688510bc617342f785ed074220a40f585e3153217a437c8063006209d413583a10bd20c3c8f391d902da016c1de8313133e359c1869468814b180c40487070b2e229a04fca9904fa0d04043883480ef0cfc7f08323189d018e54c834714ca000c54187ef13ea27ec4f989fd13562fe44ef896517da26945468a8900ee018c5499287152101de2ba8077038e027c78690311b96180c05241eb8bc62a642f48ae515be2b9c94e8adc83c308fc2bd41db85b60db46078d18839f22542ea81ce83ab446c83041cf97be338a0dfc135071506ae200924d07fd067e26381aa830b06140e8418f8e9e58320c6c2c702c10606404839d077a479c1128a8f033e27144d68c4917861fb40ca8b3a8253189c57b4063868e167454c806315ea2bdc5788fc114de20240c640639526018c55a8341157e2aec5348575024a35cc32d82dd034604a44e289dd143e0582031ca93095e2a34031806b0aea1fac4fa89fb13e62fe44ef8bed0f421e7c8c982ad223617540df417190124864092818102c101ae0c78ae480c705c47f087eb13ea)))) (q (q (q (ReplayFast.packedGroup 6 0x2a1c542906f223e11642a988b30972228400a81f11f7d01de28f8017000a01341958001074e00dc3f689f513e627f45fc8bed134a17a4027911315022a1c542906f223e11642a988b31cfa163431e81070175013e3e687cf10162a7c54e8d4b24e206ca026c5e3006e000c3f689f513e62fb46288a8b0bd22a041058a65150e3e6c837911f22260b1c5e983730346380201bca93006e2a32021c553009100de0528005002e00dc026800106564284b1f8c9d032a016c90c8ad315ca010c6a5404d9e0627d44d5804e806f02940028017066a00dc00090a12c7e1fac64e8195150e27d402d921913562b4c0bd80438fa606ca01bc0a5068e000c3f685e9150e2a440678a64800b2a4c54685e3006e013477587ed13ea27cc4fe89ab17da32544d28a81151628ac105906f223e444c45988b7169e256c2f48a87000a0d540b98a8928da07d46c4804323ae02ec04740059dd61fb44f98bed0416444c88f906f116e256c5a78a2b149227ec4dd89df13ea2fe44d585990fca2a3c3aa865917ea31840028f8d01323f1c0338f28809b2a4c03b804d006e3bac00b8a8d15221fb44fa8cb9116a202489c874f077a18e45d94077952600dc78189f513560134546804f95225644532404d8bd2013401b85e90fd627d45fc8a8d150e29945158a4900d2516c18e404d802e0e5c99585ef0bda00c411f937306ce103c1834037952600dc02785e30fd627cc5f68ed315162a344fa80df1da6181c1bb8eff150240bc548896d024900de54980370bc60d542f1804d009e00dc2f487eb13e62fb44fd89bb095e07943f28a8b0c0e18245438a81101641bc45b88f5151a2a3c3aa86592492061404640378bc600dc02787eb13e601dc5f6807e80ef013c06687ea809f005c01b83290bd2029404840378bc617a400187ef13e62fb401b80771da62a2c5468a65150e2a4c02780df8fca0d52027ced306ee000c00b83eb1836382402780f5151d01de01b85e90bc6000c3f789f317da0d1c5438a8b1da6180c54980df00ee2bd406793f481bf29942f185e900061fbc4f98bed006e0d1c5438a8b1da61f9460d804f151a033e4fa89ab0df61e3c0b6404f802e0fac4088b0f009e2c6201bc5e90bc6000c3f789f317da013425780a5151600dc5498a8120de202c30c911f22261d5445b895b06aa000c3f789f3192a2fb44fa8bf9150e29945158a8928da30a480c91d6806f178c2f48003014a2a2c36b87ef13e62fb44fa8c5117f2033c3048607150e1f9406f8a9320de299401b88ad1f36236c7f480ea806f178c00194751516037c30386090fde27cc5f689f5002e0fac408906f14ca00dc48580e3151a013c54740e3901624ac62888330eaa07cc1ab8b0d06e60b1c11840df802e0fac4088aa51556299c5538755009d033e05280030fde03364f98bed079e1f94aec4091802e0e9c64180cf193901362f487eb13ea26ac048804c80ff2a0430c874b002e0ca41d385ef2aea01fa053caa5153e343454e4091802e51342f185e90fd627f44d289f317da27d45fc89ab014a024454980a71502202c30c906f1516444c1c187991166464431e8af1146a055405d40b39016186407188332275029e0538a8681231f9400b85e30bd2029400187eb13fa26944f98bed07d6204405980911516202c4168aa51556299c54f804f154d0246a3a80030fd627cc5f68a8b0c122a045498a8d150e2994547906f012102ce07180cc814f2a345328a2b150a01a487940a5802e17bc2f68731006208fc06f409f8bc6025e1aa8ed2812b3f5c2e8406b802e0e9c93c406185160c9a026c1791519005e0038016808b0d1431940178bd2011400b804d00c201ac2f18a8102021af449f406b812a34fc35d8ceb09de142c2088b8e809b01342ce40618bda005c0228725022e0e84030404d9532005c36b85e3009a025c03581331506175454583cf0fde27cc5f689f512563144b06842f187e2a3c3b58b4f150224140ed8a6480d701ac54140918cb21fbc4f98bed13ea4a041639131224501ae04b85e90bc601342ea87ef13fa26944fa8c5117f226ac00b86d7008a1e5c408806b0f9a1f3c3e88a8b012220bc4188a8f078a29945438a8d02524d540f393b116ea3db493288f30245024603587cf002e011404b804d0baa1fbc4ff889d13ea31445fc86d70f2e20447c18a8f151a2994786852102523db4159406b802e011404b85e90bc601342ea87ef13e62fb44fa8c5117f22a2c2178a8701222a3c1e28a65250222dc5a78a8d025219641638fc717a6251c0d1806b02d5024639288370e96024204bc5e3009a17543f789ff113a27cc5f689f51256011400b87250dae1e5c346876f0de2089404b8133079e2a0ca3a960d013e10bc4eb82831502133c532409f9546304c5384097802e0114392876f012317bc028404d9506011400b8091079e011400b80910fd627d44f98bed1db2178c2f480450f2e013400b8091150e04cc5458a8f150241ec301838f0c56025c3038609117a2574459890f128e17b486485ef00622a343f58fc713f627fc4dd889d000a29240db8b3b013d001600281991a95027e12981e5036e06ac093845b16ed025e3eb82e305c22a34253888681231c9408b839d00c34e5c1b3404d808a005c39285e30ede3a8487893990de213bc86485ef0bae176c03f8051047a099c11c83e1061e) (ReplayFast.packedGroup 6 0x1481b419d802a43fa0cdc01525a1063e00283b6831b005468f4189800a3cf20c2c005284d060e00a8c4e83030054a5d417b802a444a0bcc0151a8105ce00a923c82e30054917416d802a48aa0b5c0151841059600a8d1282c30054811415b802a28320aac015187d053e00a8faa829b00544a3414b802a317a0a4c01518a9051e00a8bf48263005441a412d802a20da094c005164d049e00a8838824b00142e44123800a171208fc00514f9045e0028aea822b001458f410f800a2c22083c005166903d60028afa81d700142fe40e5800a1d1a071c0151029037e00a8816819f001455740cd81ca019c9d640a58bd600c202eca8d000e024402e805f800a233202ec091151e01740528a99000a00543f689f317da27ec4dd89f5183a26ac32c805f14fa29c453480bb085e033a02fc01700d61fb4624805f26ee2ae202fc0150fda27d460e8659135602ec4f98bed13f626ec047842f1505017600b80cd14ca2a6400a87ed13ea3fac32c89ab183a02ec4fe89a513e62fb44fd89bb18a2029402f8581263e0fec9308a8b0c16023c45588af1122229c304915f118a23d44ad890b10723944119813101be1664071805d1502401407581d11dd2386c961843b1f521242075c0150fda27cc5f68839077a039202ec7d7063a01748cc40e3802a02943f6809113ea26ac32c8c1d01764c7c4f98bed13f626ec1fd92611516182c047860922be22ac47a89fd134a1e5c4a3816b01c607940c28e1b0906105a071c01500be20e41de947501c6039603385e70555038e77491030a21037e4fe89a50f2e18ec82f8e2f151101760d0830517c2017421a888281b7019c1b187f717764f4c61140d3800a005458f83fb116e23d445e8973164e533c1e1408d802a1fb44f98bed13f626ec04689f5263e19644d58c1d017627fc44e80d322be0f1c9b38b730355034e00a80cf870a023a066c091151d02ee00a8719102e097c3394091951a024430080168123012c549809114ca017c00b80a50fca1fbc4fa89f31fd62fb4013809f19661dbc2f58050813f005415b4027802a507c76c4023800a00545628aaf27be0b6c1b681e91b8e410c61f82fb099e027c1ff82830782243c15c8023004e4524227825481671be4774876f0de21bbc05086b125fa3fcc24f40a18de2014c3e1829105a5015e3b786f10d6215ac05087c500ae4bba048ca65002e2a4c3f789f51fd61fbc4fa8c1d1be61be47748091150102962ef805e814315ac35887c0813f00542144099a092155a01ac015006a30840cf408f802a1512045c0150fde27ec4ef89f517f227cc2ba837503aa3cb4027405f8b3a2a1c0018a8d14ca1fbc4fa8bf9183a314400b8e850116023c00a805e81171fbc4fa87d50fae022a047c7d30cbe023a048c76f0111023e32e8f0d16d615c417e408d802a1dac9fc408b802a26ac5fc8c1d058e251c6508e8305be439433a858880ff00543068cbb026238ba035c0150712344a033c0f31d22045a02fc7f113ea0b1c00a87eb13ea307465089ab07d2430c4538f7322460b7c8728c3b2429013e00a87ef13e632545f68403077d01369bb8a82803321d43b786b10115005e0028a96802b017c002c01719c21674003800480230cac0b4807d01c9001654c8015002e004419583a7000a14245c240119526000c5ef851f0bc601340808011002e0fac0018a910fde202489c8d4f13f626ec52483550a6a3d3400c404d802a001400b804d0a3e07940088003000a005c1f587ef13f627cc4ef8bed009e074c7698377150a010c77f404f8006178c3f789f317da005c008800510a22e142f785ed104213fc0dc93ff0f1a0d9411d8a911a9e44e42ff83bd02c900465498005009e000c2f480150bc60044aac404f8e56005c5c285ed006d004600b8335002201362d08b848023029400b872b19ba36843f786ad13f625945428a8b0aa600440268b8503720b2c97295c7241d0046008820f08ba12e2026c01718120ea420d942f09de06446698218802b2a4c00285e3002a3bac2f487ef13ea27ec4f98bf913be26ec5f6804d009e2a2c03583771da62a1c8898609012e1f9460d8a811dfe41bc524902f116628ac5478a911fce08247e380670aa901ae00b83a7040e0244207836300aa394c5c2404f809a043c002404d8bc6005477587ef13e62fb40268ed106aa147c2f480151dd61fbc4f98bed009a3b4430386090fca306c5438a651dd61fbc4fd89bb13ea2fe47f48d0f151e2a4452485771ece51c2026c0150bc6040400b80050e562e142f68a81006f034c2798612802b00140358015006e000c3f789f317da027a00ac5e3006e000c00287ef13e62fb400a80a501662a0201bca65000a279c2f1804d0a3e17a403f85ff009e000c3f789f317da27ec4ef89f518a21e3460d81e5000a005c1f5803728ea0ddc78280490aa2154c54286c30d0a005c1f586f90e7e1e8407f82811d1e399a01bc01710a200dc3618821170a17b470882cb2d0a078c0b2840f0a7100de2df88210bda1a2423b850b088200da03fc00320d101de0e18048809f074c002404d800a00544f380050bd21cac2f1903d1c461b0c2df850b28fe1bbc2a18541006f02842d840158e5636ec27f80da800b2a4c5468017000a01341958001074e00dc054851f00ee17a43f5804f13ea27ec4f989ab17f225945f691131502)) (q (ReplayFast.packedGroup 6 0xe600181e507d600e40478077951e1fbc4f98bed13f6277c0a38077038500e600187ef13ea307430589fd134a27cc5f6805d01520fac361801b0b7a00e40b281ff070e023c0d9901b1e2a09ec31e803f0a8e10ca047c00f152501be00b80030045003e001800e80d3307493d911f011d003e003800e807b1be408c403b82ce21d42b5861f0b6e195a01bc7ed023205944fd89f306f626ec5f680ef0819003e2ce803d006e1a9c0078069020e041430d80f9007617742ef810e807703e430d803b007a034c2b585e10bca2ccc63c85dd022e007402b806f09ed045e35382cd037214ec703868a822b076436d410781a61a9c2ef81050c3603e408385dd021f17941a8410781f2186c01d86a70ad6171c1b785e518f2178459981070a7634f2082c6a71762041401f85e5166631e416187c30ca21f12082c6a70ac60412083c26f04c904161608b3281a7034c1e9864c81a721d43538bb10bca31e43e087c30ad20ff201bc0370b39030660e80e2806f2a645328037002e1fb44fa8c1d0bf62a0a01bca8f007a003c060803701a603d61a383eb01e900de39185e1006e2cca07ac7ef13e62fb44fd89bb0435034e20986bd1af2179463c835e819b185443a816f18ba15a42b18b331af22eec7db40c180d21672044d6571bba03bc6ff4065834e0192034ca65041e005a032c87526fe09e2007c59d001e2a2a026c0ab156d00563b780a0801f003c0328015001e005c3f2804d14d20fb4537404d8fde3124026400f9516005c01e8015018201a400787ef13ea30743f2808915da29fc5948151133e1814071870905da098c11b814c81131fbc1f58089021e29b2044c3eb0fde03340ff8088819b2b940558af48113061c10240698ede1c8c044400f80d200f400a80c10fca0d0c00740c180d21fbc7f692f480d300540348a990fde0fac54380ab020901a601e801520e60302011d1070fdd00562ce8023002a01960838a7f035e2b1a00aca8b019a005401180650202005c0698a8080470054066803d0cd61e5c1f5806916422bb40838b0b14fe298ca7187ef03e227d44fd89fd023205945fc889913762694131836b0916008c594853720c63d340bb8b751ee63de44888f9480d32a2c00b80cd002a040454387ef13e62fb44fd89bb13ea307462483eb007a19ac3cb92830c0a0dac03480f514ea291c09d81f50bfe033c53b40f593ea3074302836b04c627f44d2866b0c16008c1f580f480d31fbc4fa8c1d0c0a4a0c13189f317da27f44d2814f03fe2fe44fd89bb1132040452590df14ce07d430591b30a0a493c2c2858d0fa601a417b8fb51ed100562ce80151531008e3cb86d72366140c0198634802b2a2c3cb80cd002a008c032801701a71fbc4fe89a513e62fb44fa8c1d17f200f43358797250607fc302814f04c6034c53a8a6902e6079c0e888b323662304282924f0b0a16340ac916281a727d460e860506d6098c4f98bed13fa26940a781ff17f222d41a39109090a122c55e80ab156e04544cc94df0cc21d7c069411593fa26944fa8bf90f2e1b5c8d980670a06141412386350b1a17fc02d80690bba28bc27a848880cb0194536402383ca1fbc4fa8c1d0432374401140338bfe033a00ac033019a2a1c545803d0d7a1fbc00b89fd134a27cc5f689f5183a0d1c16883eb1be61be4302801506d617fc0678a6501eb27d460e860513e62fb44fe89a5029e07fc5fc88b509162a3c54886610ebe45bc069d06303f232442bb896b050e0632067c0670bba13cc7be403387d6033406980330fde033c07a8a6d023e043e0558a6e81eb1fbc4f98c9517da0b6c7f7811501ea061408b890902621a3c0bc40cf953e033c0558aa081a729c40878fef154500ce1f5803301a6047c53a8a6714ee1fbc94189f513e6312409d83af0e1230745f6860724f63ca48b740d387d607940df8fef022a04a433087ef13ea27ec4f988b513762fb488f80ef01a506fe0678aa715521fbc0ff89fb13e608144dd8bed0c0e06fa019c0cd14ca00cc7f78016806700f439186bd153e1fbc81f86851c2227d422481b917f2163499880690a1613cc2778a2d066a00ca066c0cd0b3907e630581f90421033654c821502020334540803d0fda048c4f98bed043e005c4f98bed06b22a4454789f5183a07e44f98bed13f626ec330875f22de1a4c53294710c1607f414590a2843f15cc3a5812d077a179c03391d0843b2c0458181f514a903362d98a99042a04043f683eb150203344fd89f313762fb4547821b952207d452442199ba2047a10bc3af0a6e2dd210ac017007a085423a80c18bd6030210ac03d0d7a1fbc4fa8c1d007a1a0c109c6f901c508460fe88a6841f3fb43f741bfa2de39440df8d2e807b01742ce4015802a00f2002c0050c51044e00281128417005465d4209800a093a103c0050b05081600a855a83ff00541c140af802a02ba0fdc01507b907d600a824280cb0014032417d802a05f206bc01501ad07ce00a916683e300541f441ef802a0fea0f6c015250107ae00a840283d3005421741e7802a0e3a0f1c01524b5076e00a83ac83ab00541cf41d3802a0dd206ac00501a9074600a83b4839f001419e41c7802a08d20e1c0151b1104e600281388187001406141b3802a414202cc00500b10436002810c835f005468a41ab802a3bfa0d1c0052689068600286e4833f) (ReplayFast.packedGroup 6 0x6245478a9301de1d5409e8147205a06cc829927b15222dd4794909d0a3a07bc90f87a50cc6199437c82a7110651fc27a84ef00822efc1ae8b32801b000c3f689f31502166400e863100262fb44fd89bb12ca00942708065151e292454280ef005628ac0168a910bca0032016c75f0c4a0222006c00318f2166400680310822112423b8b471ed61d2c9ae848703060484447402b80d200dc548401d8006004c3f68a81004a01840478095011600b401583a501224a0c37c9279003a01e404c85ad0d05024600181b5274101e6001802d09a600ac99884f509e601e47938bc12aa616a42d782950d35022e86b808b012102564fa8c1d151604341468a928117000c86b80eb08e2139c045408f80060494195800127c2023c01583a500fa05a49e282d4811f03ac006d0d70019022e01790d720890186547800300c2004c0128a8109c21e5c3f689fd134a27cc5f689fb11320fac0778a85011e28ac04580950e46003401580990d1206545248a8b1dce07fc0a7825d0231026628580bf08ed025663c8091801a03aa047c00300c2004c0128a8101161c8c00680eb0056356a045c7ed13e62fb407789f5183a2a2c93d808e801b000c01784ef2662003467484e680c32a3c0018013004a2a043f6800109c200744f98bed13f626ec077806101d603fc0458a8b011f447c0f68b4f042e2a42045c0030d7613844fe89a513e62fb44fa8bf913f61c8c81f868519a611242338195036a077c279804100f23c9caa99307149200fc9ae8a8b150e38d416482a503fe053c2c28225169e1f4c3eb85771f8e3d9c0c540618d7611c42b3903f11621362009c5df151e0094030808b0fda2a041f5866b011e02445158a8500260a34545401380262c12048c9fb13be4f7405a8002811f000c045806107d619ac3cb84e114562a1454580138fda27cc5f680ef13f6226488f81ed169e22cc475890f1492004c80a81cb011e0de40b2408f807206a40fb408b80060cac2da843680e31d540114061800611cc28385e7007a09fa012c017151a2a6454780250cb21fb44fa89fb13e626ac60e89bb17da02ec0f78a81151200a493d83b280772bbc56f81530131009600b8025150212345414025951a2a64547802500c212c45408a87152618c43f689f5263e046477489f313f62594258803b00d228ac03b8659150a11646a58a49033245a4038855880ef000c43a8ee906520472034c00310ea0cac08e403b8006185477488750b6e15ac01d865700ee107c08e402587d62a3454c8a8f0fde27cc5f689fb137627d460e89ab00c2196405d8069004901de37c8ee926ba1f1a038c19d12ed01be558848d158d009601c87ed13fa26944f98bed13f626ec4fa8c1d17f208245538a9f15462a943cb92611be607b40b28df7004a07fc45940618bbe018400b406b93ea27cc5f689fb13762a345478c1d200e01a2030ca8115320184546406980d22a2a030c7ed13ea307480389f317da27ec4dd8a8b00d22a3a02ecf2b0c6d00e617380038b3a000c541801714ca0e0400185d502c900d60ea8a8280170e4c74540038b3a001c00b80030015003e3f989fd11a227ec44c89f5183a0254009800f01721812007c9f317da07ec0098077001e2dd44f98bed13f6226404d8b4f1d7e05ac030400f8fde27f4468860d00dd002e5328a99007200d4047808b001e1fb44fa8c1d02c227cc64a8bed13f6277c5fc8dbf001601ac5448a85150229242ef946d150e11540f5805d03e2013c04d88a702d63afc0688071077a1be4b1c8b3301f200bc0d8408b811e01ac01c800b012200d431884af088a1fb44fa8c1d02c22a245248a8703e2022a01cca65007200d403587ef13ea2fe45448a2b0bbe3444543403994ca2a64047800b012201ac0f283eb001e3fbc3f789f513f627cc60e89df17da2a040b0805d0072244406b8071a67201c4548409983e6013a04ac7150562037c12f8ee680ef1c4c08c406f816e082a035c017000e000c01a800b07d62a2c3f7809100d6111404789fd134a0d54199406b81a62a62024c17b169e4c2c5ba40358fca002e00b80030015008e38a87a104b6037a005ca65151e001c54c808f0fda008c0058147068e18c41f5806b13e62fb44fa8c1d02c227ec4dd89df00ba1d540988135127201241e6828b2b6600d202ec1610366182c5ba4049826a24e44cb809d0799010e20680c080730cd405140298c1a0f2c2e1400b802e2a2c532803900160fac003808f153204040148a8e8073001c5328a8b15320794005822907d601bc1a387ef13ea3074305808f02c22a3c01c8146805302543aa8e97012a1fb43aa814713ea27ec4f98183183a277c4dd8bed0c12181c0b0860b021200a464840398fde27cc5f6817b13f626ec4ef87550386042474b860900862dd464889590516155a005c0170016001c54c8a8b14ca04440478a8f0eaa3a5c08887ed0eaa051c4fa89fb13e627f40c18c1d13be26ec5f689a50c12181c30581610212406c014c02902d60a2c4ae80988017001c00b83eb00de0d1c0078a99000601740f280391fc629c453a8a791d2e060c3f6814714de27d44fd89f317f230744ef8bed02120124021854714d6002c6f981650b7a0d3c224935902161634536403995160fac54c80030fde00e403b80d3950e02ac5444077801e2a641f5800300ba079428b80771525))) (q (q (ReplayFast.packedGroup 6 0x2a6400b83130121009e001801f001a3bac0008017002602d41f580270fd601bc00b4027812a1fac4fa8c1d013205f200fc0030026003418986b305a2009c43a809d010e007c07387c90f96146c05140878006021c202851b177d0276001887505a21acc27e80f1177d009e00980a7004e005c54c8cc102fa37cc37c80a0804f000c00980a7016a003418984af000202dc2e580270ede0272013c00d1516005c5438a8d0f2e3ba40be8a11142a260c4d28a81152228ac32d802703362a2204ec00305a21acc1268bbf0176027424d86a504020c2204ec2d10d66093405280a700062efc04e83088177000c16886b3049a2efc05393bf022a1ea421e8191007e00c40af8c170176126c378847b0f6e137a05dc4dd0f6e113205cc44b000502de00185e701d102d63f28012814b000c0eb82768027004c05240b18a52068c18840af8996000a052c197002d01de2c58ac68027005c0018077002621d400683131dd62a640b78091a6fe024419d40a380062efca218edf290a0a8c97b409188560dac5df83bd09a101de00184e1002601dc035cdd91531004e3cb80a300d619ac0068eeb0fd627d460e8a8b13fa269454c80a907d62a044f98bed223e49ec54780ef03da3da41a9801280d701ac540401393ea27cc5f68c1d24f6447c048860701c6004c8d540a380062a04270806b8fd601ac54c409193e62fb4057402d8d76392a013c7d705c60b84a2d8f0d0b0a02c42298b610985007600186ad0a7d00663b3812c801b005c00381190006009c00686f900f600643f689ff113a0074099802c803300740488003004e006400686a70136007437c807b01172ccc0918317025d01d600186ad03760a6c041808a803b001c3f689f5183a038c051800d15261c4c38a80a500ea0dec3f280a315262a6400e87ed13e62fb48378a871512013e2ba804e80eb1fb44fa8bf9003a0fac00687e500e902963f689f5183a46aa00ec0a3004e003408c86f92672000c2f38bbf016a029400e922d0d3a020c0638192814b000c20880a4816b000c2f582928147009c0068061014600343f080b38fde0fac3f2806e80eb00e454f8075154102b61de8127153101863538060814f000c353853e814700340138095a0e61a9c04d80a480cb3ba44d58c1d01be385c032837115662aec2288ab480cb2a9432d80a6804f310c0be80270129015602a80c4804f019401387ed13ea003460e80a32592000c0068065004e1fb44fa8c1d01461dbc378939925264e84599818f047a0c241878cab0689028e00381230166038a013c065001a001c00c86b30fca009c96480538ede1acc37786f1211207140c882cd00a6194429d4065807a000c0328019001a0264051876f0dde1bc42779293177e0c3c02d8a871ace2a22051c00300ca0064006809906521acc168824d177e028439480a3003e4efc9da8191175e13d40e040a380061fbc16883eb000e12fc03740a18ede03ea04cc76f013232cc00185e70de24e649498bc10106031ca69409980061dbc12c80fa805b04e42804019800e003404c80190fde27cc4fa8c1d0fca2a040168a98813b06dc0e04099801a006422280959526080c08c40578002000a00cc019012a015a045d0d102b5018604d8b3280af003403080190116015c3588099013e026e3fe800281332ccc03040958df2024200dc0030ad6171c120832f00361ea426f851901c9022e04586f90032024609c815a8117000c00c800d00f6022c0654089800615ac35885c7065e006c0e693b5087a126c0448cab01b9022e030856b001a1ac4308853a81132ec49be803e80330034030801900061ac409b4019801a01843f789f5183a00640be4087800607242218ede80c3001c03040278fde27d460e80e30df227cc5f6802713fe22740998123001a04ac3b787c300960a9c3248ef9010d018603080650fde27cc5f6813300962a2c0a58a88804f009c558406187d6018403280798fde01be54c80d3151501963f2800c80c3000c00684450fca00043f789fd13e62fb464a8a81151228ac4d289fb113227d460e83eb0f2e12bc3468a9915162a341aa90070c3243dc93d81c71a8e2dd43b281490a5a23cc4888a910b460aec29780ad1ea62922006c0070019010600180810b82413201bc4e3160900969d78002801b005c54c8a8f004a00340998207028e1234555402595322a3c2d980370c6216640208037001a04cc012872317be1664318960d0c9205543a5876b0de21bbc44784f3024200fc11c8b32808300343f689fb13e626ec5f685b917d601845544037801a01bc00680250246010409987ed13ea27cc60e8bed01c658348b786f90e9600dc0f18e1708621bc201bc00d004a019409180410fda27cc5f6960d0e9627d460e80e30df204cc8b786bb006e078c0508e16806f000c0068041004a321c06c803680d31bc437780a127721aec97e40378fda27d460e80e313e62fb44fd89bb00d2123401b8abe80d32a6c5168aa9153e079c933840c80cb177c54c800d008204cc09180250fda27cc5f6916f025a1d2c2b980ed00c3123455f4041954e123455e400d802e003454c402d97da2a24543802903a6152c549402b95262a3c09e8a90801b00342d9401d800611d4236867f2ba1004e1bc88a7236615347a28ebe801b000c3f689f317da27ec4dd89df13ea3074540801d001a) (ReplayFast.packedGroup 6 0x307459f800d000e00dc31880a90df21c4c38a8011158e115ca788173056a1784b1c8891010e048407c88e106c605746ea4011800200242ef802d167e11bc02d8a870e2a27d45fc89f317da307400881f3006a013a016c007005a016c02c8a9900221fac2ba81a513ea27cc5fc8c1d17da32540e99117036607ac0208050802300445444059a1320022016c037005a02bc101805a806f031c01b8058808307540ba40378082000401b846f167e001c02d8715153200444fa8bf913e62fb460e8001004a06245438a8903e618342ba8035077d010601b80c50012009402085ad00b61bf454880a30be1016e0128a92806f031437c8011004a003401680ab00a602c4052808f0d12016c224846b0a161fac05089f513f647845fc89bb010a3e242c44011813a000401b809d00fa0044049409d801a0004004807d0df216ec00386150bc22ccc04380a500ae0c0c0458141017a08ec2d886890882028203ec7e5018900260658001001201f40718a11189211bc01680ae80fb032c0048001000e2a6437c807b019100260048cc101c501660008037967e0462004c025000e2a6406580370fca002401280590fd6000401983ed1511002603e800d0012179c2f5808b00ae00c2004c001004a002459f800d0fda27d460e8007153201f4065809d01f203346f9409d813a4d42004c0090169033637c96390775032659f80c88197031c0008b3f000e2a64064c7ed13e62fb44fa8c1d000200945418a8b152607fc0b881d502e60122063c0c50012024a062c025008b001c02f4003808a000a061cc8d0005030608d8002817f077400140bb990e000a049c093000502d62b680028163090400140af851e000a055c3010005029e8908002814b0c5400140a38bea000a050ccab000501ee03d8002813b143c00140398072449204cd3db000502469d08002811f49f4001408baa4a000a044c5d30005021e8ee80028107477c00140819c92000a03fc083000501f6040800280ef2d5c00140738616000a037c399000501a61cd800280cb0e440014057837a000a029c1bb000501360d68002805b0cbc0014025800e005c0128a988053048c0338c7d00d215ec9e992fa804b000c016800d00520094000804d0d4e1ff404580030e4631e41cd80f300fa48b485c404d8b6600340168029004a000459f87ed13e62fb40268053025a1d2c12884fa80a718c459f87ed13e62fb44fd89bb0b3200341de8a8f00a62a441ac8a83150a189409a84b480a7019c19c404d800200a40128b3f0fda27fc44e89f317da27d460e8123009a0554096874b00a6537c125966503d248840e88a9080a71c8c034404d967e1fb44fe89a513e62fb44fa8c1d15060f141e3817315164a0c0a781651166098c1f78353114d0096001832f004900b6014804d005901460008a82809b000c35d85e506621ff4018402d8052000400680030246090402687230042019c016806919560cb49ae404d80061aec19887fd23ba00c4079807d245a169a01fcb3f004e3ba49414033809a2ae2014c01700022a6407e8027801a007c010c17f0005007e3f589f317da0034033800906ce1fdc1b183bd18820f9c75f85dd028a1d2c27a86eb01720142004c36b03c500060038017003e000c195800d00120c542f08003065600341c880090616040c655831509da024c017830908d6111c54c812505aa3f940008163270a1fac01f842513e6128c27584a1077a224a00fc003001200341c8809306560c541858103195611ac39b8db5061258fc05484ed088e11fc2d9801309420a1401f827b019a00342d980130f2e19ac1f587eb13f627cc4dd8bed003e078c54c803913fa26944f98bed13f626ec4fa8c1d17f200341a3821d03fe053c16c8072803f0fac006834714a22bb457181f515ca004c2d94009802e2a3400f801700060034003963f00ae1fac4fa8c1d17f205f4001800d0722019c0098b5700120ef4019820a8027000c1c880da801b001c006401186d60692006c00d0022004c59f401b80ee073c19280d48027000c006831300260a3c029401380222a640098a93289e2a3a008c00d004e3bac037801315022a6400b801115262a1c3f589f513e630745f687e51512074c01440118006009c00980010042003400b8a991502006c18980650b5a021c00887eb13ea27cc5498a8515122a3c60e8bed211e01fc2a54011800605bc2fa8dfb0b76004406490d70641021e0098017003601bc04787ea8037009c0068eeb0006004c5408a99002e000400d87eb15262a1454489f513e6423c60e8bed005300a42a5401b8fca006a038ca99033e030c0d086030156044a037c027001a3bac00183a32891009e009806f003a009a037c1e507d6004c00b8a99151e1fac4fa89fb13e630744ef8bed03122a0493d80ef15261d5403881b3025a2dd4733909d0f49019600987eb13ea27ec4f98c1d13be2fb40c481ab152606cc548813d0dfa39dc553921f0a99015600184f30bca178402a85dc80a7004c013c017151a007e0b68a928037017c009c003001a0c4c009801f167e1644359801b013606ec058401b8006003400f80131532009c3f28b3f0b22005c057801b06261fac4fa8c1d00ca014c37c8e911cd601f41b5830a8037000c359943701123a4400d4027803e2a6400987e5027d007e001800d003e3bac013816f10ea)) (q (ReplayFast.packedGroup 5 0x443f6801f0fca00040068009002a00841a28019166627f44d289f317da27d460e8bf91526009c0ea8171007607a400d81570091009e0198ab48043014c03d809121ad00560068001002a0d1400c934f00d201fc05f401580ea1be403d40098d4e02ec39180090246005200fc011001a00f406040118022007c015801f002253c408c401f953200443f689f317da000c00681890bfe2a4c010801f077a051c547402189de1cb41fa80e0803f021c9f340118b660044001801f00422a62012c8b302ee0462010c7ed13e62fb44fa8c1d150605cc548800b151e27cc5f689fb1376010c4fa401f801a1c8c63e80bb00ce002401493d30bba14340434019805e015c041401380a61af4061820d18f201fc045401180262a64547800d0006020407a400b878a0062004cb3300de019c25e8b328007005c003800100221fac4fa8c1d0012002c0c0836b004a0034010800280131fac4fa8c1d01c6009400f800100160d1407b8009001a1be4066917b01f205941b58141028608fc03994110bb9007e00487eb13ea307400f40258fd627d460e817d0fd627d460e80e3001a002401280210002002c00885910df203348bd80f902ca0dac0a0814306c608fc2ee8145166613bc27a80b901d5009602681d72619008600487eb13ea30740be801f801a084c06040118042000400f8021016e0042010c009001a01ac37c80c10bce17ac04381e10061002e010800b00233ba400840218016009c025400b81fa1fac4f98bed00590026003800b0012000400fceeb013d002e005805e80370d4c02e400b801a019c01080250012000407b87ed13ea26ac4fe89a513e632544fd89bb113230745fc801b0016007c5768a63162e2c845228b0b158e2bf4a028d6702e619640368bcd23c605e422980472311009600680010036002c00483eb00ca009406796371dd601e2005c00d00ce002c010cb3300de12f2005c00b0012000407b87ed13ea27f44d28c1d0b32006c3cb801f15da298c58b8b21148a2c2c56385930cb235840ac91e302e6018c31e92330a46417a00fc009007d006e00680090026179c033808706ce4a4c04440138b66002e009800c8013001c0058ee900120042005c05f001a0024010801f1531002607e800d004a0004004801b07d61fac4f98bed005a01c4b1b8b3300aa2eec005402d801a019403380cf00ee17fc056401b803603f2012c3d1048a029a00dc00d0026017a004c0b7001200460008591023100260048797008900260038ee903ca00040048b1b162222e405b801b011a2b02004c00d01324d42000c017000200b459f811900b600240128001005a11bc4fa89ff113a) (ReplayFast.packedGroup 3 0x16740038017000a000c00480010b210026006800101023baa002ca99000a004400180090fda27cc5f6800f0fca1fb44f98bed13ea30745418a9100162a240ed8a8702e6074c012400f8fca003c2ef8096801f000400686a7002641cc04d8345010e00c403f8072800b2a64008800d0fca0fac00487ed13f6277c4fa8c1d17f20d1c002800f15262a1c0d98a8903e62a4473b874f004600e2007c0110006018400880b3000b004400187e5003a00243f689f5183a111404a8a93000a00546d68a5b001e2b4a00ac009000257b408c4005800a0462004ca990006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h64 h91 h105 h110 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u109 := (R (R (R Z4068 u27 27) u45 45) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3104 u122 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,Z3865,Z980,Z980⟩,(R Z1612 u64 64),Z2387⟩,⟨⟨Z463,Z3316,Z463,Z463⟩,⟨(R u7 Z1118 7),(R (R Z4063 u27 27) u91 91),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1748,Z2586⟩,⟨⟨(R u6 Z635 6),Z3515,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1295 u58 58),Z4141,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1918 6),Z2757⟩,⟨⟨(R u1 Z800 1),Z3708,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1494,Z2117,Z2843⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u110 Z3198 110),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1002,Z3884,Z1002,Z1002⟩,Z1631,Z2416⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3351,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z1155 71),Z4080,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1783,Z2639⟩,⟨⟨Z686,Z3566,Z686,Z686⟩,⟨Z1392,Z4157,Z1392,Z1392⟩,(R u7 Z1965 7),Z2779⟩,⟨⟨Z860,Z3759,Z860,Z860⟩,Z1517,(R (R Z2194 u44 44) u59 59),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z368,(R u123 Z3242 123),Z368,Z368⟩,⟨Z1041,Z4029,Z1041,Z1041⟩,(R u65 Z1670 65),(R u110 Z2464 110)⟩,⟨⟨Z558,Z3412,Z558,Z558⟩,⟨Z1191,Z4098,Z1191,Z1191⟩,Z1831,Z2688⟩,⟨⟨(R u71 Z726 71),Z3615,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1424 u91 91),(R u71 Z2003 71),Z2797⟩,⟨⟨(R Z894 u66 66),Z3801,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1537,Z2264,Z2906⟩⟩,⟨⟨⟨Z428,Z3300,Z428,Z428⟩,⟨(R u6 Z1076 6),Z4046,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1718 u2 2),(R u57 Z2499 57)⟩,⟨⟨Z577,Z3472,Z577,Z577⟩,⟨(R u57 Z1234 57),Z4116,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1852,Z2723⟩,⟨⟨Z769,Z3653,Z769,Z769⟩,(R (R Z1476 u89 89) u125 125),Z2043,Z2818⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3830,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1582 u91 91),(R u110 (R u109 Z2357 109) 110),(R u123 (R u121 Z3036 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3116 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z987,Z3870,Z987,Z987⟩,Z1617,Z2392⟩,⟨⟨(R Z472 u66 66),Z3320,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1126 7),(R (R Z4067 u27 27) u91 91),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1754,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3522,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4145,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2761⟩,⟨⟨(R u1 Z811 1),Z3715,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,(R (R Z2141 u44 44) u58 58),Z2847⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z3206 u122 122) u125 125),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1013,Z4016,Z1013,Z1013⟩,Z1637,(R u109 Z2421 109)⟩,⟨⟨Z527,Z3373,Z527,Z527⟩,⟨Z1168,Z4085,Z1168,Z1168⟩,(R Z1796 u67 67),Z2675⟩,⟨⟨(R u7 Z695 7),Z3589,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1412,Z4161,Z1412,Z1412⟩,(R u7 Z1973 7),Z2783⟩,⟨⟨(R Z870 u2 2),Z3775,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1522,(R u123 Z2206 123),Z2886⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3247,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1051 u69 69),(R (R Z4033 u27 27) u91 91),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,Z2470⟩,⟨⟨Z564,Z3424,Z564,Z564⟩,⟨Z1198,Z4102,Z1198,Z1198⟩,Z1837,Z2692⟩,⟨⟨(R u71 Z732 71),Z3623,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1430,Z2016,Z2805⟩,⟨⟨Z898,Z3810,Z898,Z898⟩,Z1549,Z2268,Z2910⟩⟩,⟨⟨⟨Z437,Z3304,Z437,Z437⟩,⟨(R u70 Z1091 70),Z4050,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1724,(R u57 Z2506 57)⟩,⟨⟨Z592,Z3488,Z592,Z592⟩,⟨Z1270,Z4120,Z1270,Z1270⟩,(R (R Z1876 u5 5) u45 45),Z2730⟩,⟨⟨Z777,Z3660,Z777,Z777⟩,(R (R Z1480 u89 89) u125 125),Z2051,Z2823⟩,⟨⟨Z953,Z3837,Z953,Z953⟩,(R Z1586 u91 91),(R u110 (R u109 Z2361 109) 110),Z3052⟩⟩⟩,⟨⟨⟨⟨Z141,Z3158,Z141,Z141⟩,⟨Z994,Z3876,Z994,Z994⟩,Z1621,(R Z2406 u45 45)⟩,⟨⟨Z481,Z3327,Z481,Z481⟩,⟨(R u71 Z1139 71),(R (R Z4072 u27 27) u91 91),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1768 u3 3),Z2613⟩,⟨⟨(R u70 Z667 70),Z3546,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1321 u122 122),Z4149,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1944 70),Z2766⟩,⟨⟨(R u65 Z830 65),Z3721,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1508,(R u110 Z2156 110),Z2855⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3227,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1027 u5 5),Z4020,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1644 1),Z2435⟩,⟨⟨Z539,Z3380,Z539,Z539⟩,⟨Z1176,Z4089,Z1176,Z1176⟩,Z1800,Z2679⟩,⟨⟨(R u7 Z703 7),Z3596,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1416,Z4165,Z1416,Z1416⟩,(R u71 Z1988 71),Z2787⟩,⟨⟨Z876,Z3782,Z876,Z876⟩,Z1528,(R Z2218 u105 105),Z2896⟩⟩,⟨⟨⟨Z391,Z3257,Z391,Z391⟩,⟨(R Z1056 u69 69),Z4037,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1699,(R u110 Z2475 110)⟩,⟨⟨Z568,Z3437,Z568,Z568⟩,⟨Z1207,Z4107,Z1207,Z1207⟩,Z1843,Z2696⟩,⟨⟨Z749,Z3635,Z749,Z749⟩,Z1451,Z2025,Z2809⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3817,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1562,Z2272,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3308,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1099 70),Z4055,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1731,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u109 Z613 109),Z3498,(R u109 Z613 109),(R u109 Z613 109)⟩,⟨Z1280,Z4125,Z1280,Z1280⟩,(R u109 Z1889 109),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z786 u72 72),Z3668,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1485,(R Z2061 u72 72),Z2834⟩,⟨⟨Z965,Z3854,Z965,Z965⟩,Z1592,(R u110 Z2366 110),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z998,Z3880,Z998,Z998⟩,Z1627,(R u109 Z2411 109)⟩,⟨⟨Z501,Z3335,Z501,Z501⟩,⟨(R u71 Z1148 71),(R (R Z4076 u27 27) u91 91),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1774,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3555,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨Z1388,Z4153,Z1388,Z1388⟩,(R u70 Z1950 70),Z2771⟩,⟨⟨Z849,Z3754,Z849,Z849⟩,Z1512,Z2170,Z2862⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3234 u59 59) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z4025,Z1034,Z1034⟩,(R u1 Z1653 1),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3386,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1186 u8 8),Z4094,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R (R Z1825 u44 44) u52 52),Z2684⟩,⟨⟨(R u71 Z717 71),Z3608,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1420,(R u71 Z1997 71),Z2792⟩,⟨⟨Z884,Z3787,Z884,Z884⟩,Z1532,Z2255,Z2900⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3293,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1069 6),Z4042,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1707,(R u57 Z2490 57)⟩,⟨⟨Z573,Z3445,Z573,Z573⟩,⟨(R Z1214 u72 72),Z4111,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1848,Z2704⟩,⟨⟨Z758,Z3644,Z758,Z758⟩,Z1456,(R Z2035 u8 8),Z2813⟩,⟨⟨Z931,Z3826,Z931,Z931⟩,Z1570,(R u110 (R u109 Z2306 109) 110),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z453,Z3312,Z453,Z453⟩,⟨Z1105,Z4059,Z1105,Z1105⟩,(R Z1742 u66 66),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u109 Z622 109),Z3508,(R u109 Z622 109),(R u109 Z622 109)⟩,⟨(R Z1291 u58 58),Z4129,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,Z2753⟩,⟨⟨(R Z791 u72 72),Z3690,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1490,(R u57 Z2074 57),Z2838⟩,⟨⟨(R Z976 u52 52),Z3861,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1601,(R u110 Z2372 110),(R u123 Z3086 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3106 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z981,Z3866,Z981,Z981⟩,(R Z1613 u64 64),Z2388⟩,⟨⟨Z466,Z3317,Z466,Z466⟩,⟨(R u7 Z1120 7),(R (R Z4064 u27 27) u91 91),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1749,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3517,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1307,Z4142,Z1307,Z1307⟩,(R u6 Z1921 6),Z2758⟩,⟨⟨(R u1 Z804 1),Z3710,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1496,Z2126,Z2844⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3199,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z3885,Z1003,Z1003⟩,Z1634,Z2418⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3352,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u71 Z1156 71),Z4082,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1784,(R u123 Z2640 123)⟩,⟨⟨(R u7 Z688 7),Z3568,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1393,Z4158,Z1393,Z1393⟩,(R u7 Z1967 7),Z2780⟩,⟨⟨Z863,Z3760,Z863,Z863⟩,Z1518,(R (R Z2195 u44 44) u59 59),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u123 Z3243 123),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z4030,Z1043,Z1043⟩,(R u65 Z1673 65),(R u110 Z2465 110)⟩,⟨⟨Z559,Z3413,Z559,Z559⟩,⟨Z1193,Z4099,Z1193,Z1193⟩,Z1833,Z2689⟩,⟨⟨(R u71 Z727 71),Z3616,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1425 u91 91),(R u71 Z2004 71),Z2802⟩,⟨⟨(R Z895 u66 66),Z3803,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1538,Z2265,Z2907⟩⟩,⟨⟨⟨Z431,Z3301,Z431,Z431⟩,⟨(R u6 Z1077 6),Z4047,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1720,(R u57 Z2502 57)⟩,⟨⟨Z578,Z3473,Z578,Z578⟩,⟨(R u57 Z1235 57),Z4117,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1853,Z2724⟩,⟨⟨Z771,Z3654,Z771,Z771⟩,(R (R Z1477 u89 89) u125 125),Z2045,Z2819⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3831,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1583 u91 91),(R u110 (R u109 Z2358 109) 110),(R u123 (R u121 Z3037 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3118 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z3873,Z990,Z990⟩,Z1618,Z2399⟩,⟨⟨(R Z473 u66 66),Z3321,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1127 7),(R (R Z4069 u27 27) u91 91),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1758,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3524,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4146,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2762⟩,⟨⟨Z814,Z3716,Z814,Z814⟩,Z1502,(R (R Z2142 u46 46) u58 58),Z2849⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3211,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,(R (R Z4017 u27 27) u91 91),Z1019,Z1019⟩,Z1638,(R u109 Z2422 109)⟩,⟨⟨Z528,Z3375,Z528,Z528⟩,⟨Z1170,Z4086,Z1170,Z1170⟩,(R Z1797 u67 67),Z2676⟩,⟨⟨(R u7 Z697 7),Z3591,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1413,Z4162,Z1413,Z1413⟩,(R u7 Z1976 7),Z2784⟩,⟨⟨Z872,Z3776,Z872,Z872⟩,Z1523,Z2214,Z2890⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u123 Z3254 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z4034,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1695,Z2471⟩,⟨⟨Z565,Z3425,Z565,Z565⟩,⟨Z1200,Z4103,Z1200,Z1200⟩,Z1838,Z2693⟩,⟨⟨Z735,Z3629,Z735,Z735⟩,Z1433,Z2019,Z2806⟩,⟨⟨Z902,Z3811,Z902,Z902⟩,Z1550,Z2269,Z2911⟩⟩,⟨⟨⟨Z440,Z3305,Z440,Z440⟩,⟨(R u70 Z1093 70),Z4051,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,Z2541⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3489,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1271,Z4121,Z1271,Z1271⟩,Z1879,Z2736⟩,⟨⟨Z778,Z3661,Z778,Z778⟩,Z1481,Z2054,Z2824⟩,⟨⟨Z954,Z3839,Z954,Z954⟩,Z1587,(R u110 (R u109 Z2362 109) 110),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3167,Z161,Z161⟩,⟨Z995,Z3877,Z995,Z995⟩,Z1622,(R Z2408 u45 45)⟩,⟨⟨Z487,Z3328,Z487,Z487⟩,⟨(R u71 Z1142 71),(R (R Z4073 u27 27) u91 91),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1769 u3 3),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3548,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨Z1375,Z4150,Z1375,Z1375⟩,(R u110 (R u70 Z1946 70) 110),Z2767⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3722,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1509,Z2158,Z2857⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3231,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1028 u5 5),Z4021,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1647 1),Z2444⟩,⟨⟨(R Z550 u44 44),Z3382,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1178,Z4090,Z1178,Z1178⟩,(R (R Z1820 u44 44) u52 52),Z2680⟩,⟨⟨(R u7 Z704 7),Z3598,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1417,Z4166,Z1417,Z1417⟩,(R u71 Z1991 71),Z2788⟩,⟨⟨Z878,Z3783,Z878,Z878⟩,Z1529,Z2251,Z2897⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z3261 u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z4038,Z1057,Z1057⟩,Z1701,(R u110 Z2476 110)⟩,⟨⟨Z569,Z3439,Z569,Z569⟩,⟨(R Z1210 u72 72),Z4108,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1845,Z2697⟩,⟨⟨Z751,Z3639,Z751,Z751⟩,Z1452,Z2028,Z2810⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3818,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1563,Z2273,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z448,Z3309,Z448,Z448⟩,⟨(R u70 Z1100 70),Z4056,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1733,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u109 Z616 109),Z3500,(R u109 Z616 109),(R u109 Z616 109)⟩,⟨Z1281,Z4126,Z1281,Z1281⟩,(R u109 Z1892 109),(R Z2750 u125 125)⟩,⟨⟨(R Z787 u72 72),Z3670,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1486,(R Z2063 u72 72),Z2835⟩,⟨⟨Z972,Z3858,Z972,Z972⟩,Z1593,(R u110 Z2368 110),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z3182 u46 46) u64 64),Z187,Z187⟩,⟨Z999,Z3881,Z999,Z999⟩,Z1628,(R u109 Z2412 109)⟩,⟨⟨Z504,Z3337,Z504,Z504⟩,⟨(R u71 Z1150 71),Z4077,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1775,(R u123 Z2625 123)⟩,⟨⟨(R u70 Z676 70),Z3557,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1389,Z4154,Z1389,Z1389⟩,(R u110 (R u70 Z1951 70) 110),Z2776⟩,⟨⟨Z854,Z3756,Z854,Z854⟩,Z1513,Z2181,Z2863⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3235 u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z4026,Z1035,Z1035⟩,(R u1 Z1655 1),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z554,Z3388,Z554,Z554⟩,⟨(R Z1187 u8 8),Z4095,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1826,Z2685⟩,⟨⟨(R u71 Z720 71),Z3610,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,(R u71 Z1999 71),Z2793⟩,⟨⟨Z886,Z3789,Z886,Z886⟩,Z1533,Z2256,Z2902⟩⟩,⟨⟨⟨Z421,Z3294,Z421,Z421⟩,⟨(R u6 Z1071 6),Z4043,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1710,(R u57 Z2493 57)⟩,⟨⟨Z574,Z3446,Z574,Z574⟩,⟨(R u57 Z1223 57),Z4112,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1849,Z2713⟩,⟨⟨(R Z760 u8 8),Z3645,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1457,Z2038,Z2814⟩,⟨⟨Z937,Z3827,Z937,Z937⟩,Z1575,(R u110 (R u109 Z2311 109) 110),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨Z457,Z3313,Z457,Z457⟩,⟨Z1110,Z4060,Z1110,Z1110⟩,(R Z1744 u66 66),Z2579⟩,⟨⟨(R u109 Z625 109),Z3509,(R u109 Z625 109),(R u109 Z625 109)⟩,⟨(R Z1292 u58 58),Z4130,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1909 6),Z2754⟩,⟨⟨Z792,Z3696,Z792,Z792⟩,Z1491,(R u57 Z2078 57),Z2839⟩,⟨⟨(R Z977 u52 52),Z3862,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1604,(R u110 Z2374 110),(R u123 Z3087 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3110 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z985,Z3867,Z985,Z985⟩,Z1614,Z2389⟩,⟨⟨(R Z468 u66 66),Z3318,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1122 7),(R (R Z4065 u27 27) u91 91),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1751,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3519,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1309,Z4143,Z1309,Z1309⟩,(R u6 Z1924 6),Z2759⟩,⟨⟨(R u1 Z806 1),Z3712,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1497,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2845⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u110 Z3200 110),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z3886,Z1004,Z1004⟩,Z1635,(R u109 Z2419 109)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3353,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1158,Z4083,Z1158,Z1158⟩,(R Z1794 u67 67),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z691 7),Z3569,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1394,Z4159,Z1394,Z1394⟩,(R u7 Z1968 7),Z2781⟩,⟨⟨(R Z866 u2 2),Z3762,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1519,(R Z2196 u59 59),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u123 Z3244 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z4031,Z1045,Z1045⟩,(R u65 Z1679 65),Z2466⟩,⟨⟨Z560,Z3415,Z560,Z560⟩,⟨Z1194,Z4100,Z1194,Z1194⟩,Z1835,Z2690⟩,⟨⟨(R u71 Z729 71),Z3619,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1426 u91 91),Z2005,Z2803⟩,⟨⟨(R Z896 u66 66),Z3805,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1543,Z2266,Z2908⟩⟩,⟨⟨⟨Z433,Z3302,Z433,Z433⟩,⟨(R u70 Z1086 70),(R (R Z4048 u27 27) u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1721,(R u57 Z2503 57)⟩,⟨⟨Z579,Z3477,Z579,Z579⟩,⟨(R Z1237 u27 27),Z4118,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1858,Z2725⟩,⟨⟨Z772,Z3656,Z772,Z772⟩,(R Z1478 u125 125),Z2048,Z2820⟩,⟨⟨Z951,Z3833,Z951,Z951⟩,Z1584,(R u110 (R u109 Z2359 109) 110),(R u123 (R u121 Z3039 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3123 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z992,Z3874,Z992,Z992⟩,Z1619,Z2401⟩,⟨⟨Z474,Z3323,Z474,Z474⟩,⟨(R u7 Z1129 7),(R (R Z4070 u27 27) u91 91),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1760,Z2594⟩,⟨⟨(R u70 Z661 70),Z3525,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4147,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u110 (R u70 Z1940 70) 110),Z2764⟩,⟨⟨(R u65 Z821 65),Z3718,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1505,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2853⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3225,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z4018,Z1022,Z1022⟩,Z1639,(R u109 Z2424 109)⟩,⟨⟨Z532,Z3376,Z532,Z532⟩,⟨Z1172,Z4087,Z1172,Z1172⟩,(R Z1798 u67 67),Z2677⟩,⟨⟨(R u7 Z700 7),Z3593,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1414,Z4163,Z1414,Z1414⟩,(R u7 Z1977 7),Z2785⟩,⟨⟨Z873,Z3778,Z873,Z873⟩,Z1525,(R u123 Z2215 123),Z2891⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u123 Z3255 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1054 u69 69),Z4035,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1696,(R u110 Z2472 110)⟩,⟨⟨Z566,Z3427,Z566,Z566⟩,⟨Z1202,Z4105,Z1202,Z1202⟩,Z1839,Z2694⟩,⟨⟨Z739,Z3632,Z739,Z739⟩,Z1439,Z2022,Z2807⟩,⟨⟨Z905,Z3813,Z905,Z905⟩,(R Z1555 u27 27),Z2270,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3306,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1095 70),Z4052,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1727,Z2551⟩,⟨⟨(R u109 Z610 109),Z3491,(R u109 Z610 109),(R u109 Z610 109)⟩,⟨Z1275,Z4122,Z1275,Z1275⟩,(R u109 Z1883 109),Z2742⟩,⟨⟨Z781,Z3663,Z781,Z781⟩,Z1482,(R Z2059 u72 72),Z2829⟩,⟨⟨Z956,Z3840,Z956,Z956⟩,Z1588,(R u110 (R u109 Z2363 109) 110),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z996,Z3878,Z996,Z996⟩,Z1623,(R u109 Z2409 109)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3331,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1144 71),(R (R Z4074 u27 27) u91 91),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1772 u3 3),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3550,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1386,Z4151,Z1386,Z1386⟩,(R u70 Z1947 70),Z2768⟩,⟨⟨Z845,Z3750,Z845,Z845⟩,Z1510,(R u110 Z2161 110),Z2858⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3232 u59 59) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1031,Z4022,Z1031,Z1031⟩,(R u1 Z1649 1),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z551 u44 44),Z3384,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1181,Z4091,Z1181,Z1181⟩,(R (R Z1823 u44 44) u52 52),Z2681⟩,⟨⟨(R u7 Z706 7),Z3602,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1418,Z4167,Z1418,Z1418⟩,(R u71 Z1993 71),Z2790⟩,⟨⟨Z880,Z3784,Z880,Z880⟩,Z1530,Z2253,Z2898⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3291,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z4040,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1704,Z2479⟩,⟨⟨Z570,Z3441,Z570,Z570⟩,⟨(R Z1212 u72 72),Z4109,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1846,Z2698⟩,⟨⟨Z752,Z3641,Z752,Z752⟩,Z1453,(R Z2033 u8 8),Z2811⟩,⟨⟨Z925,Z3823,Z925,Z925⟩,Z1564,Z2275,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z450,Z3310,Z450,Z450⟩,⟨(R u70 Z1102 70),Z4057,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1736,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z618,Z3501,Z618,Z618⟩,⟨Z1283,Z4127,Z1283,Z1283⟩,(R u109 Z1895 109),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z789 u72 72),Z3672,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1487,(R u57 Z2067 57),Z2836⟩,⟨⟨(R Z973 u52 52),Z3859,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1595,(R u110 Z2369 110),(R u123 Z3083 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3183 u46 46) u58 58),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1000,Z3882,Z1000,Z1000⟩,Z1629,Z2413⟩,⟨⟨Z507,Z3339,Z507,Z507⟩,⟨(R u71 Z1152 71),Z4078,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1777,(R u123 Z2629 123)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3563,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1390,Z4155,Z1390,Z1390⟩,Z1958,Z2777⟩,⟨⟨Z856,Z3757,Z856,Z856⟩,Z1514,(R (R Z2191 u44 44) u59 59),Z2869⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3236 u59 59) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z4027,Z1037,Z1037⟩,(R u1 Z1656 1),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z556,Z3390,Z556,Z556⟩,⟨(R Z1189 u8 8),Z4096,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1828,Z2686⟩,⟨⟨(R u71 Z721 71),Z3611,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1422 u91 91),(R u71 Z2000 71),Z2794⟩,⟨⟨Z889,Z3791,Z889,Z889⟩,Z1534,Z2258,Z2903⟩⟩,⟨⟨⟨Z424,Z3298,Z424,Z424⟩,⟨(R u6 Z1073 6),Z4044,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1715 u2 2),(R u57 Z2496 57)⟩,⟨⟨Z575,Z3469,Z575,Z575⟩,⟨(R u57 Z1225 57),Z4113,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1850,Z2721⟩,⟨⟨(R Z761 u8 8),Z3651,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1462,Z2040,Z2815⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3828,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1576,(R (R u109 (R Z2328 u105 105) 109) u125 125),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨Z459,Z3314,Z459,Z459⟩,⟨(R u7 Z1113 7),Z4061,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1745 u66 66),Z2580⟩,⟨⟨(R Z627 u69 69),Z3510,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1293 u58 58),Z4131,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1912 6),Z2755⟩,⟨⟨(R u1 Z795 1),Z3703,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1492,(R u57 Z2080 57),Z2840⟩,⟨⟨Z978,Z3863,Z978,Z978⟩,(R Z1609 u64 64),(R u110 Z2381 110),Z3096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z3112 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z986,Z3868,Z986,Z986⟩,Z1616,Z2390⟩,⟨⟨(R Z469 u66 66),Z3319,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1124 7),(R (R Z4066 u27 27) u91 91),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1752,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3521,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1312,Z4144,Z1312,Z1312⟩,(R Z1926 u46 46),Z2760⟩,⟨⟨(R u1 Z809 1),Z3713,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1499,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2846⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u110 Z3204 110),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1009,Z4015,Z1009,Z1009⟩,Z1636,(R u109 Z2420 109)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3372,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1163,Z4084,Z1163,Z1163⟩,(R Z1795 u67 67),Z2674⟩,⟨⟨(R u7 Z694 7),Z3570,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1395,Z4160,Z1395,Z1395⟩,(R u7 Z1971 7),Z2782⟩,⟨⟨(R Z868 u2 2),Z3763,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1520,(R u123 Z2204 123),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3246,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1048,Z4032,Z1048,Z1048⟩,(R (R Z1687 u105 105) u113 113),Z2468⟩,⟨⟨Z561,Z3417,Z561,Z561⟩,⟨Z1196,Z4101,Z1196,Z1196⟩,Z1836,Z2691⟩,⟨⟨(R u71 Z730 71),Z3620,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,Z2011,Z2804⟩,⟨⟨(R Z897 u66 66),Z3806,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1544,Z2267,Z2909⟩⟩,⟨⟨⟨Z434,Z3303,Z434,Z434⟩,⟨(R u70 Z1089 70),Z4049,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1722,(R u57 Z2505 57)⟩,⟨⟨Z580,Z3483,Z580,Z580⟩,⟨Z1269,Z4119,Z1269,Z1269⟩,(R (R Z1874 u5 5) u45 45),Z2726⟩,⟨⟨Z775,Z3658,Z775,Z775⟩,(R (R Z1479 u89 89) u125 125),Z2049,Z2821⟩,⟨⟨Z952,Z3835,Z952,Z952⟩,(R Z1585 u91 91),(R u110 (R u109 Z2360 109) 110),(R u123 (R Z3050 u91 91) 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3129 u45 45),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z993,Z3875,Z993,Z993⟩,Z1620,(R Z2404 u45 45)⟩,⟨⟨Z478,Z3324,Z478,Z478⟩,⟨(R u7 Z1130 7),(R (R Z4071 u27 27) u91 91),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1763,Z2606⟩,⟨⟨(R u70 Z664 70),Z3545,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4148,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1941 70),Z2765⟩,⟨⟨(R u65 Z824 65),Z3719,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1506,(R u110 Z2154 110),Z2854⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3226,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z4019,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1640,Z2433⟩,⟨⟨Z538,Z3378,Z538,Z538⟩,⟨Z1174,Z4088,Z1174,Z1174⟩,Z1799,Z2678⟩,⟨⟨(R u7 Z701 7),Z3595,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1415,Z4164,Z1415,Z1415⟩,(R u7 Z1978 7),Z2786⟩,⟨⟨Z875,Z3780,Z875,Z875⟩,Z1526,(R u123 Z2216 123),Z2892⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u123 Z3256 123),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1055 u69 69),Z4036,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1698,(R u110 Z2473 110)⟩,⟨⟨Z567,Z3434,Z567,Z567⟩,⟨Z1204,Z4106,Z1204,Z1204⟩,Z1841,Z2695⟩,⟨⟨Z746,Z3633,Z746,Z746⟩,Z1450,Z2023,Z2808⟩,⟨⟨Z911,Z3816,Z911,Z911⟩,(R Z1560 u27 27),Z2271,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3307,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1097 70),Z4053,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1730,Z2560⟩,⟨⟨Z612,Z3496,Z612,Z612⟩,⟨Z1277,Z4124,Z1277,Z1277⟩,(R u109 Z1886 109),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z784,Z3665,Z784,Z784⟩,Z1483,(R Z2060 u72 72),Z2833⟩,⟨⟨Z962,Z3841,Z962,Z962⟩,Z1590,(R u110 (R u109 Z2365 109) 110),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z3180 u58 58) u64 64),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z997,Z3879,Z997,Z997⟩,Z1624,(R u109 Z2410 109)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3333,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1146 71),(R (R Z4075 u27 27) u91 91),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1773,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3553,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1387,Z4152,Z1387,Z1387⟩,(R u110 (R u70 Z1949 70) 110),Z2770⟩,⟨⟨Z847,Z3752,Z847,Z847⟩,Z1511,(R (R Z2167 u105 105) u122 122),Z2859⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z3233 u59 59) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1032,Z4024,Z1032,Z1032⟩,(R u1 Z1650 1),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3385,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1184 u8 8),Z4092,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R (R Z1824 u44 44) u52 52),Z2683⟩,⟨⟨(R u71 Z714 71),Z3606,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1419,(R u71 Z1994 71),Z2791⟩,⟨⟨Z882,Z3786,Z882,Z882⟩,Z1531,Z2254,Z2899⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3292,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z4041,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1705,Z2486⟩,⟨⟨Z572,Z3443,Z572,Z572⟩,⟨(R Z1213 u72 72),Z4110,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1847,Z2700⟩,⟨⟨Z755,Z3642,Z755,Z755⟩,Z1454,(R Z2034 u8 8),Z2812⟩,⟨⟨Z928,Z3824,Z928,Z928⟩,Z1569,(R u110 (R u109 Z2304 109) 110),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z451,Z3311,Z451,Z451⟩,⟨(R u70 Z1103 70),Z4058,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1741 u66 66),(R Z2566 u58 58)⟩,⟨⟨(R u109 Z619 109),Z3505,(R u109 Z619 109),(R u109 Z619 109)⟩,⟨Z1286,Z4128,Z1286,Z1286⟩,(R Z1901 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z790 u72 72),Z3689,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1488,(R u57 Z2072 57),Z2837⟩,⟨⟨(R Z975 u52 52),Z3860,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1599,(R u110 Z2371 110),(R u123 Z3085 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1001,Z3883,Z1001,Z1001⟩,Z1630,Z2415⟩,⟨⟨Z513,Z3341,Z513,Z513⟩,⟨(R u71 Z1153 71),Z4079,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1778,(R u123 Z2638 123)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3564,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1391,Z4156,Z1391,Z1391⟩,(R u7 Z1962 7),Z2778⟩,⟨⟨Z858,Z3758,Z858,Z858⟩,Z1516,(R (R Z2193 u44 44) u59 59),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z3237 u59 59),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1039,Z4028,Z1039,Z1039⟩,Z1661,(R u110 Z2463 110)⟩,⟨⟨Z557,Z3408,Z557,Z557⟩,⟨Z1190,Z4097,Z1190,Z1190⟩,Z1830,Z2687⟩,⟨⟨(R u71 Z723 71),Z3613,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1423 u91 91),(R u71 Z2002 71),Z2796⟩,⟨⟨(R Z892 u66 66),Z3792,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1536,Z2263,Z2904⟩⟩,⟨⟨⟨Z425,Z3299,Z425,Z425⟩,⟨(R u6 Z1074 6),Z4045,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1716 u2 2),(R u57 Z2497 57)⟩,⟨⟨Z576,Z3470,Z576,Z576⟩,⟨(R u57 Z1226 57),Z4115,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1851,Z2722⟩,⟨⟨Z768,Z3652,Z768,Z768⟩,Z1468,Z2042,Z2817⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3829,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1581 u91 91),(R u110 (R u109 Z2356 109) 110),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨Z460,Z3315,Z460,Z460⟩,⟨(R u7 Z1116 7),Z4062,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1746,Z2583⟩,⟨⟨Z633,Z3512,Z633,Z633⟩,⟨(R Z1294 u58 58),Z4140,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1915 6),Z2756⟩,⟨⟨(R u1 Z798 1),Z3707,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1493,(R Z2086 u45 45),Z2841⟩,⟨⟨Z979,Z3864,Z979,Z979⟩,(R Z1610 u64 64),Z2382,Z3098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
