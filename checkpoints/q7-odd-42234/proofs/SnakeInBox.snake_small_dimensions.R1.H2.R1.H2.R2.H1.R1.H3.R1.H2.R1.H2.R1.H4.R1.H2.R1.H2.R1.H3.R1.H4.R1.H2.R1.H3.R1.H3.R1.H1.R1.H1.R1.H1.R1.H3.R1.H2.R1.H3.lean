import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2471271 : Store4 := (node (node (node (node (node (lf 1204357) (lf 12148170899) (lf 1062977070778040484) (lf 3342673)) (node (lf 99516339658901) (lf 35738221977645) (lf 68726792429613) (lf 16107217008)) (node (lf 106113677910169) (lf 7121298999747529801888) (lf 24831279154) (lf 139649252048936)) (node (lf 129205167038635) (lf 120960574963908) (lf 141304359002353) (lf 16913465468))) (node (node (lf 7379382255801213173892) (lf 828761849185206420) (lf 1908841) (lf 3457381)) (node (lf 828750302635278472) (lf 139101174472885) (lf 9298240007368016167116) (lf 2031751)) (node (lf 55528894341157) (lf 128106595131529) (lf 140754200477880) (lf 125356808634426)) (node (lf 11879686309) (lf 122610245001371) (lf 3482023) (lf 11879686309))) (node (node (lf 148437157003280) (lf 136901614280873) (lf 136905372803273) (lf 3424627)) (node (lf 981871590655615122) (lf 8523358271) (lf 132507192090799) (lf 15301640209)) (node (lf 1368103) (lf 13758980293) (lf 1711436586065690684) (lf 14631370842)) (node (lf 11745452199) (lf 121510733455517) (lf 3178789) (lf 11745452199))) (node (node (lf 1450129) (lf 103916399648923) (lf 1071986469458690218) (lf 3408255)) (node (lf 14832607389) (lf 1144019321196232862) (lf 13577312605488510992432) (lf 15704719466)) (node (lf 89464347826477860678565896) (lf 1071978771065200842) (lf 1720444884832075838) (lf 131956025983066)) (node (lf 132504104607919) (lf 15369789603) (lf 3522869) (lf 132504104607919)))) (node (node (node (lf 1335443) (lf 1482805) (lf 16040927459) (lf 3490139)) (node (lf 6641530511650192507012) (lf 68723570810909) (lf 132507057873069) (lf 1187975)) (node (lf 11208532131) (lf 9445602264933327044768) (lf 1859795) (lf 14228553780)) (node (lf 129205167022243) (lf 120960574849172) (lf 141304358904001) (lf 129205167022243))) (node (node (lf 630801) (lf 170428463513650) (lf 15638241481) (lf 3457387)) (node (lf 50031738724379) (lf 139100905971869) (lf 9298226494919463764140) (lf 1245329)) (node (lf 99517413499043) (lf 127556839309448) (lf 8389615723) (lf 138550948364346)) (node (lf 15906218149) (lf 999920078253801626) (lf 3178765) (lf 15906218149))) (node (node (lf 1433735) (lf 136902151184537) (lf 9150666052578913616040) (lf 3449251)) (node (lf 6241394717) (lf 8523341855) (lf 140203907735759) (lf 2031761)) (node (lf 11342766243) (lf 14832771277) (lf 141304224653533) (lf 2031816)) (node (lf 16040452263) (lf 139103053717661) (lf 3375401) (lf 16040452263))) (node (node (lf 12013707411) (lf 105015911211163) (lf 1941613) (lf 3539327)) (node (lf 10805829787) (lf 11806208975238779568160) (lf 13577312604388730732592) (lf 17046896766)) (node (lf 101716168335497) (lf 114912858317001) (lf 141304358887647) (lf 128658162139236)) (node (lf 132504104607913) (lf 1876069) (lf 3522871) (lf 132504104607913)))) (node (node (node (lf 1351813) (lf 11363446580124630417428) (lf 16577798311) (lf 3375457)) (node (lf 86871620378758) (lf 139101174472891) (lf 139104127639757) (lf 12483354682)) (node (lf 11476983971) (lf 125908377215173) (lf 17114800375) (lf 131953475846196)) (node (lf 1053944579064422562) (lf 1558312547454246938) (lf 141303956250817) (lf 1053944579064422562))) (node (node (lf 1679493) (lf 4362543157) (lf 16175145129) (lf 3375473)) (node (lf 120407194837147) (lf 9298023808194401632412) (lf 62129856929839) (lf 12482723857)) (node (lf 125905692598437) (lf 129206509478091) (lf 8523833435) (lf 119859653066816)) (node (lf 3288719399) (lf 6241869901) (lf 3293453) (lf 3288719399))) (node (node (lf 1695919) (lf 1116994424494424216) (lf 1630370142566047786) (lf 3391869)) (node (lf 10537361557) (lf 140200686117039) (lf 16040943791) (lf 11275534376)) (node (lf 1384489) (lf 15906611405) (lf 140754468831452) (lf 15302557796)) (node (lf 62126769446957) (lf 140202699612367) (lf 3522857) (lf 62126769446957))) (node (node (lf 7748434236364146507923) (lf 855787295844155546) (lf 59930565189709) (lf 12080685108)) (node (lf 10671579287) (lf 141300197744829) (lf 141303419347177) (lf 13423149096)) (node (lf 8560118009301034107016) (lf 1080978823360118928) (lf 140204310257855) (lf 139653278580836)) (node (lf 8855301943827497287824) (lf 195720049893412) (lf 3375425) (lf 8855301943827497287824)))) (node (node (node (lf 1368199) (lf 103916265447573) (lf 130857454813350) (lf 3539297)) (node (lf 6789122479188201341064) (lf 139100906021037) (lf 139104396091597) (lf 14630838362)) (node (lf 8338730055520019054755) (lf 1026937276696404100) (lf 141303956299961) (lf 105565599039546)) (node (lf 11879686315) (lf 121510733439179) (lf 1157563659344281792) (lf 11879686315))) (node (node (lf 918828892453732484) (lf 106115288703145) (lf 136905372803301) (lf 3482023)) (node (lf 120407194820755) (lf 35738356244511) (lf 1648386740300103726) (lf 1638545)) (node (lf 8412490009117514285188) (lf 128656686547147) (lf 8255135803) (lf 16644571200)) (node (lf 7449468967) (lf 8389369885) (lf 3326223) (lf 7449468967))) (node (node (lf 401425) (lf 94905178124558541550665754) (lf 130307900334251) (lf 3506557)) (node (lf 12684894365) (lf 864796144299262110) (lf 17114718383) (lf 1638552)) (node (lf 89462576903014139050622984) (lf 16040730831) (lf 2089087) (lf 16913170556)) (node (lf 91882494649641645356941328) (lf 6241787937) (lf 3375413) (lf 91882494649641645356941328))) (node (node (lf 99516071190675) (lf 35738222026805) (lf 68727060930661) (lf 1736837)) (node (lf 14966579351) (lf 141300197744817) (lf 8892402629997261095088) (lf 128654135607336)) (node (lf 102816082665643) (lf 14698569875) (lf 1153061708849987774) (lf 139653681234026)) (node (lf 3959857203) (lf 125909316706469) (lf 3522881) (lf 3959857203))))) (node (node (node (node (lf 1335429) (lf 12550824099) (lf 1044961022799544484) (lf 3359067)) (node (lf 117108525703317) (lf 35738221977629) (lf 132507057873125) (lf 2031749)) (node (lf 106113677893785) (lf 9445602264933595545776) (lf 2023651) (lf 102266661453876)) (node (lf 102816082649251) (lf 120960574963860) (lf 141304359002305) (lf 17047683198))) (node (node (lf 7379454313395251101828) (lf 846776247694688404) (lf 62129454227497) (lf 3539301)) (node (lf 828750302635262088) (lf 139101174472877) (lf 9298240007368016167084) (lf 16912539772)) (node (lf 1315106069726691365) (lf 127557309112516) (lf 136905708339384) (lf 128655343566906)) (node (lf 12685025453) (lf 120410684874907) (lf 3547567) (lf 12685025453))) (node (node (lf 1302673) (lf 136901614280857) (lf 136905372803241) (lf 3506547)) (node (lf 2214830107) (lf 69823350956063) (lf 17114734831) (lf 15704342545)) (node (lf 3154452519) (lf 14832738507) (lf 1711436586065559612) (lf 15302459492)) (node (lf 12819226795) (lf 139103053766861) (lf 3227941) (lf 12819226795))) (node (node (lf 1712273) (lf 103916399583387) (lf 1071986469458493610) (lf 3441023)) (node (lf 8117414157133615939732) (lf 1581121) (lf 111225344864161882050265136) (lf 16107372656)) (node (lf 101716168335525) (lf 1712209) (lf 210015244632126) (lf 16644784218)) (node (lf 106114751766697) (lf 1925347) (lf 3359031) (lf 106114751766697)))) (node (node (node (lf 89070240841860) (lf 33538661834789) (lf 15638225063) (lf 3539291)) (node (lf 7822122132367603810436) (lf 106115557187765) (lf 139104127639781) (lf 1245319)) (node (lf 11476967587) (lf 9445602263833815416992) (lf 1859763) (lf 119858847760436)) (node (lf 837765199746654370) (lf 1794139) (lf 141304224751857) (lf 837765199746654370))) (node (node (lf 1207006484530167824) (lf 170428060811302) (lf 15638241449) (lf 3211631)) (node (lf 50031738740763) (lf 7084401006900703232156) (lf 9298240007367613317292) (lf 11274616849)) (node (lf 125905692565667) (lf 127557309112456) (lf 8389615707) (lf 139650460008506)) (node (lf 15906349229) (lf 990912328639266970) (lf 3195149) (lf 15906349229))) (node (node (lf 1695879) (lf 136901614182553) (lf 1925227) (lf 3187075)) (node (lf 6241361941) (lf 106115691405487) (lf 140203907735727) (lf 16912449553)) (node (lf 11745435815) (lf 15906513101) (lf 141304224653501) (lf 16913072252)) (node (lf 16040583343) (lf 995415378645057692) (lf 3408169) (lf 16040583343))) (node (node (lf 14161191059) (lf 102816351084699) (lf 62129722712165) (lf 1187973)) (node (lf 10805829783) (lf 11806208975238511067168) (lf 141303419363565) (lf 98967321215016)) (node (lf 8560118009301034123428) (lf 132505178595529) (lf 141304358887615) (lf 131956697071716)) (node (lf 7084346957107568115856) (lf 195720318353509) (lf 3359035) (lf 7084346957107568115856)))) (node (node (node (lf 1613957) (lf 11363464596172608667668) (lf 16577847463) (lf 3408225)) (node (lf 86871553228934) (lf 103916399665325) (lf 139104127639725) (lf 12886007872)) (node (lf 12013854883) (lf 125908377247941) (lf 2040055) (lf 16644472884)) (node (lf 3020251173) (lf 190223699632154) (lf 1157564759124410560) (lf 3020251173))) (node (node (lf 1417373) (lf 3825639465) (lf 16712016073) (lf 3408241)) (node (lf 102814874558611) (lf 9298023808193998979228) (lf 69826572574767) (lf 12483436602)) (node (lf 125906229469349) (lf 129207314784459) (lf 8523833403) (lf 125357211287616)) (node (lf 4228259887) (lf 8389369947) (lf 3162383) (lf 4228259887))) (node (node (lf 927837191354318982) (lf 1116998273120665752) (lf 1630370142700265514) (lf 3416479)) (node (lf 12684861595) (lf 140200686117023) (lf 140203773485263) (lf 12080840756)) (node (lf 26940786663461) (lf 8707854109071898132676) (lf 140754468831420) (lf 15705210986)) (node (lf 62126769446953) (lf 140202699612319) (lf 3309867) (lf 62126769446953))) (node (node (lf 1220629) (lf 846779546229620890) (lf 59930565189677) (lf 12483338298)) (node (lf 12819095707) (lf 106115691389105) (lf 141303419347153) (lf 14228455464)) (node (lf 1400875) (lf 1080978823360086160) (lf 140203773386943) (lf 131957099724906)) (node (lf 8855301943827363070096) (lf 195720318328868) (lf 3408193) (lf 8855301943827363070096)))) (node (node (node (lf 17716871177) (lf 103915996881045) (lf 135255501324454) (lf 3375461)) (node (lf 720660063086346376) (lf 139100906021021) (lf 139104396091565) (lf 15301927012)) (node (lf 1351717) (lf 1026937276964839556) (lf 141303956185273) (lf 13423296570)) (node (lf 11611234469) (lf 121510733439131) (lf 3219847) (lf 11611234469))) (node (node (lf 253969) (lf 106115288703129) (lf 136904835899593) (lf 3539313)) (node (lf 120409073901723) (lf 69823350956091) (lf 16175194347) (lf 1736721)) (node (lf 8412526037914533249156) (lf 1679437) (lf 2072701) (lf 138551351017536)) (node (lf 7449600047) (lf 12839492372788972978204) (lf 3227925) (lf 7449600047))) (node (node (lf 663569) (lf 105016045559987) (lf 130307900137643) (lf 3539325)) (node (lf 14832378013) (lf 1144019871287689390) (lf 9372026984762365821102) (lf 1736856)) (node (lf 89464347826477860678582308) (lf 14966972619) (lf 210015244730478) (lf 17047388286)) (node (lf 106114751783085) (lf 193520221159456) (lf 3391797) (lf 106114751783085))) (node (node (lf 117108257235091) (lf 35738222026797) (lf 62129722662989) (lf 14630821978)) (node (lf 14966841503) (lf 106115557171377) (lf 9445818464107209818288) (lf 131952670539816)) (node (lf 129204361732267) (lf 119860996235410) (lf 1153061708313116862) (lf 16644964464)) (node (lf 483379) (lf 128108474179749) (lf 3547567) (lf 483379))))) (node (node (node (node (lf 1204359) (lf 12550824083) (lf 1062975421309026468) (lf 3391835)) (node (lf 117110136316053) (lf 68723839311925) (lf 139104396091627) (lf 16912523388)) (node (lf 725166411895472272) (lf 9445602264933595545760) (lf 2023635) (lf 105565196386356)) (node (lf 129204361715875) (lf 117112082825364) (lf 141304358969585) (lf 139654889193596))) (node (node (lf 237585) (lf 846777897163456660) (lf 16175145189) (lf 3359083)) (node (lf 1269787) (lf 139101174472861) (lf 8855504637150434525356) (lf 17046757502)) (node (lf 99517145063587) (lf 114362699776136) (lf 140754200363192) (lf 131953878499386)) (node (lf 15906250925) (lf 999920078253867210) (lf 3383707) (lf 15906250925))) (node (node (lf 1695889) (lf 106115288604825) (lf 132506789159081) (lf 3539315)) (node (lf 1946378261) (lf 8523341883) (lf 16175194319) (lf 16107044881)) (node (lf 161631296618535) (lf 15906480331) (lf 14020088513050138345532) (lf 15705112682)) (node (lf 16040452267) (lf 139103053766813) (lf 3162407) (lf 16040452267))) (node (node (lf 10134659219) (lf 105015911276715) (lf 1062978719843958954) (lf 3473791)) (node (lf 2214846491) (lf 96716463925156082222497824) (lf 13577312605488510795824) (lf 2031768)) (node (lf 92919941079177) (lf 7583965261) (lf 1720444884832075838) (lf 138553095848026)) (node (lf 132503030833321) (lf 1859747) (lf 3408183) (lf 132503030833321)))) (node (node (node (lf 1122437) (lf 11363464596172608782372) (lf 16577847529) (lf 3178845)) (node (lf 7822230220957683957892) (lf 106115557187757) (lf 130307900350669) (lf 11275395112)) (node (lf 12013838499) (lf 117111747322053) (lf 1728691) (lf 125356405981236)) (node (lf 1053937981860438178) (lf 190223699640411) (lf 141304224751809) (lf 1053937981860438178))) (node (node (lf 1286289) (lf 170428463513638) (lf 16712081641) (lf 3285391)) (node (lf 1270064574955225115) (lf 9298023808194401697964) (lf 1957999) (lf 12080021521)) (node (lf 125906229436579) (lf 1044949476249731208) (lf 8389615675) (lf 13423345728)) (node (lf 8707709976289488486564) (lf 999919527894007962) (lf 3244301) (lf 8707709976289488486564))) (node (node (lf 1433759) (lf 864792845361676440) (lf 1630370142700273771) (lf 3219847)) (node (lf 6241624093) (lf 106115691405471) (lf 17114718443) (lf 17046683665)) (node (lf 11745419427) (lf 14832738501) (lf 141304224522429) (lf 17047289982)) (node (lf 8781505959783715651750) (lf 1135028616763637916) (lf 3424553) (lf 8781505959783715651750))) (node (node (lf 10403111059) (lf 855787295844221098) (lf 68727060930667) (lf 1245317)) (node (lf 12819112095) (lf 11806208974138999439392) (lf 132507192107185) (lf 102265856147496)) (node (lf 8560118005452542083208) (lf 132505178579145) (lf 141304358756543) (lf 16644866148)) (node (lf 8855234388183685070992) (lf 1603340847951945764) (lf 3391803) (lf 8855234388183685070992)))) (node (node (node (lf 1122439) (lf 101716973740181) (lf 135255904026850) (lf 3490145)) (node (lf 101715631349911) (lf 103916399665309) (lf 139104396091621) (lf 1638535)) (node (lf 12013887651) (lf 954875284611965060) (lf 2089207) (lf 138550545711156)) (node (lf 3288703013) (lf 122610379350219) (lf 1157564759124345024) (lf 3288703013))) (node (node (lf 1679517) (lf 4362543145) (lf 16712016041) (lf 3441009)) (node (lf 120409073885339) (lf 1564735) (lf 69826438324271) (lf 12885426193)) (node (lf 125906229502117) (lf 129207314800843) (lf 8255266907) (lf 128655746220096)) (node (lf 7449485359) (lf 6241869853) (lf 3211535) (lf 7449485359))) (node (node (lf 139273) (lf 1531963) (lf 131407546245323) (lf 3441021)) (node (lf 14832345243) (lf 140200551866543) (lf 140203773485231) (lf 12483493946)) (node (lf 57727649128487) (lf 14027448523) (lf 140754468700348) (lf 16107864176)) (node (lf 91880723694654925561987088) (lf 122610177917086) (lf 3178801) (lf 91880723694654925561987088))) (node (node (lf 18522275861) (lf 855786745484361882) (lf 68726792478797) (lf 12885991488)) (node (lf 14966579355) (lf 141300197744825) (lf 9445818464107210014928) (lf 119858042454056)) (node (lf 58827831894059) (lf 14698586323) (lf 1153061708850118878) (lf 16644915306)) (node (lf 1466419) (lf 128108474425541) (lf 3440961) (lf 1466419)))) (node (node (node (lf 110512261243017) (lf 846777897163571364) (lf 135255904026790) (lf 3391845)) (node (lf 828750302635278484) (lf 106115557138605) (lf 139104127590605) (lf 15704580202)) (node (lf 29140078370853) (lf 128107132035269) (lf 140754200477928) (lf 14228602938)) (node (lf 12684992683) (lf 121510733373595) (lf 3350935) (lf 12684992683))) (node (node (lf 385041) (lf 136902151184565) (lf 136904835899561) (lf 3359091)) (node (lf 120409073868947) (lf 4362592303) (lf 140203907735787) (lf 1736849)) (node (lf 8412526040113556504708) (lf 7315628109) (lf 68727731888189) (lf 139650862661696)) (node (lf 11879702699) (lf 121510733455565) (lf 3244315) (lf 11879702699))) (node (node (lf 1187977) (lf 105016045559979) (lf 129207851638955) (lf 3359103)) (node (lf 12684861589) (lf 1144019871287689374) (lf 1974385) (lf 14630977626)) (node (lf 89464347790445215167578120) (lf 16040714443) (lf 1720444884832075838) (lf 125358956118106)) (node (lf 132503030849709) (lf 1876195) (lf 3424565) (lf 132503030849709))) (node (node (lf 117108525670547) (lf 68723839311931) (lf 62129722662957) (lf 15301910628)) (node (lf 4362346527) (lf 141300197728441) (lf 9445818464106941382832) (lf 16644374568)) (node (lf 102815948431523) (lf 121510330785941) (lf 1148553160883421374) (lf 138554572243056)) (node (lf 12550840499) (lf 130307497435301) (lf 3178833) (lf 12550840499))))) (node (node (node (node (lf 1335431) (lf 837768498751226002) (lf 1062977070777794724) (lf 3440987)) (node (lf 117110136348821) (lf 68723570810925) (lf 132507057873101) (lf 17046741118)) (node (lf 864779649745649808) (lf 9445602264933595480224) (lf 2023603) (lf 13423247412)) (node (lf 129205167055019) (lf 990909030104334484) (lf 141304358969537) (lf 129205167055019))) (node (node (lf 368657) (lf 1396149973103820838) (lf 16712016101) (lf 3391851)) (node (lf 50029859676187) (lf 139100905971885) (lf 9298240007368015970476) (lf 1245201)) (node (lf 125905424130211) (lf 1044949476249731208) (lf 8523849851) (lf 16644522042)) (node (lf 12684992677) (lf 999920078253867162) (lf 3178761) (lf 12684992677))) (node (node (lf 1302663) (lf 136902151184553) (lf 136904835670185) (lf 3252619)) (node (lf 4093911069) (lf 8523341871) (lf 16175194287) (lf 2031633)) (node (lf 96218610196643) (lf 14027432133) (lf 1711436585126035516) (lf 16107765872)) (node (lf 12819226791) (lf 139103053717709) (lf 3227943) (lf 12819226791))) (node (node (lf 10403094675) (lf 105015911276699) (lf 1071985919098699946) (lf 3506559)) (node (lf 4228128799) (lf 11806208975238779568176) (lf 13577312605488242360368) (lf 16912679036)) (node (lf 101716705222823) (lf 1513271052884082704) (lf 141304358953151) (lf 139652607492186)) (node (lf 132504104607917) (lf 15772442787) (lf 3424567) (lf 132504104607917)))) (node (node (node (lf 1220741) (lf 11363464596172608782356) (lf 16040927399) (lf 3318163)) (node (lf 87421443301523) (lf 106115557187741) (lf 130307900350637) (lf 12080701492)) (node (lf 15235063971) (lf 125907840344261) (lf 135255098540210) (lf 128654940913716)) (node (lf 1053944578930204834) (lf 1558312547454246938) (lf 141304224686273) (lf 1053944578930204834))) (node (node (lf 1286277) (lf 1515577) (lf 16175145161) (lf 3342703)) (node (lf 102815008792731) (lf 9298023808194401697948) (lf 69826572574827) (lf 12080783412)) (node (lf 99517413531813) (lf 120410416455883) (lf 8523833451) (lf 14228652096)) (node (lf 1433647) (lf 1810525) (lf 3260685) (lf 1433647))) (node (node (lf 1695903) (lf 1116998273120764072) (lf 13355992209000642732074) (lf 3375485)) (node (lf 10805813403) (lf 140200686117051) (lf 16040943823) (lf 17046839422)) (node (lf 783718705347707014) (lf 15906480325) (lf 139104127525053) (lf 14631469146)) (node (lf 62126769446959) (lf 1135028616360984732) (lf 3457321) (lf 62126769446959))) (node (node (lf 12013756563) (lf 855787295844221082) (lf 68726792478821) (lf 11275378728)) (node (lf 14966595743) (lf 106115691421881) (lf 141303419363537) (lf 105564391079976)) (node (lf 8560118009301034123400) (lf 941365585509941392) (lf 140204310388927) (lf 138553766936676)) (node (lf 8855301943827497320592) (lf 1603340847951945764) (lf 3522875) (lf 8855301943827497320592)))) (node (node (node (lf 1237127) (lf 103915996995733) (lf 1108016365787955366) (lf 3514795)) (node (lf 101715094446217) (lf 139100906021045) (lf 132507057823917) (lf 1736839)) (node (lf 15235113123) (lf 1026932878649892996) (lf 141303956300009) (lf 139650057355316)) (node (lf 7315267629) (lf 122610379350171) (lf 1157564758855909568) (lf 7315267629))) (node (node (lf 1679533) (lf 35737953542185) (lf 15638012073) (lf 3457393)) (node (lf 102815008776339) (lf 4362592315) (lf 1648379043718709294) (lf 1638417)) (node (lf 6641602578041397330052) (lf 119860593524939) (lf 8255266875) (lf 131954281152576)) (node (lf 4228243495) (lf 8389369933) (lf 3244303) (lf 4228243495))) (node (node (lf 270353) (lf 94905178124558541550665770) (lf 131407546245291) (lf 3473789)) (node (lf 10805813397) (lf 140200551866527) (lf 17114718415) (lf 12886147136)) (node (lf 57727649128485) (lf 14966989007) (lf 139104060407996) (lf 2031828)) (node (lf 91882494582086001678942224) (lf 139652943691934) (lf 3211569) (lf 91882494582086001678942224))) (node (node (lf 86321931657363) (lf 1548349) (lf 68726792478765) (lf 1638533)) (node (lf 12819095703) (lf 106115691323553) (lf 9445818464107210014896) (lf 125355600674856)) (node (lf 1342130966160048171) (lf 14295916691) (lf 1153061708850118846) (lf 138554169589866)) (node (lf 434227) (lf 130307497681093) (lf 3473729) (lf 434227)))) (node (node (node (lf 6198790635083801870468) (lf 846777897163571348) (lf 135255903977638) (lf 3424613)) (node (lf 828746454143238280) (lf 106115557138589) (lf 139104127590573) (lf 16107233392)) (node (lf 55528894308389) (lf 114912455598217) (lf 1153058410315186360) (lf 119859250413626)) (node (lf 15906218155) (lf 122610245066907) (lf 3449251) (lf 15906218155))) (node (node (lf 385055) (lf 101716973658265) (lf 128108474212521) (lf 3391859)) (node (lf 837756402579759250) (lf 4362592287) (lf 132507192090831) (lf 14630469649)) (node (lf 8412526040113757855876) (lf 14027432139) (lf 1711436586065690716) (lf 1736904)) (node (lf 12819243183) (lf 139103053766869) (lf 3277083) (lf 12819243183))) (node (node (lf 1319057) (lf 105016045559963) (lf 1071986469458690250) (lf 3383707)) (node (lf 14832345237) (lf 1144019871287591070) (lf 13577312605488510992464) (lf 15302066276)) (node (lf 89464347826477860678582280) (lf 16040845519) (lf 210015244730430) (lf 128657491050586)) (node (lf 106114751783081) (lf 15772459235) (lf 3473717) (lf 106114751783081))) (node (node (lf 117110136283283) (lf 68723570860085) (lf 68726792429645) (lf 15704563818)) (node (lf 4362346525) (lf 141300197728433) (lf 1007667) (lf 138549740404776)) (node (lf 129204227498147) (lf 121510330671253) (lf 141304359002361) (lf 139654083887216)) (node (lf 12148170915) (lf 1062977070778040516) (lf 3211601) (lf 12148170915))))))
set_option maxRecDepth 524288 in
private def p2471271 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x157a495c33508c924a632e855c924f12142a9492586be0d5c27e4923866a0f8c267845e924310d42914639866a0d82314c6390c51247e1a283a8923b0074051491b8282106a3fcc513048e23aa326c4570801189e28987f88c1f116c1d545dd841a16d632485dc826304c420045ab8ca6189a23ac5110aed01062938289008216d432685ab0c1e11dc23a802a880f0c3c20349198a26105248bc3dd0829245607a826e91d323a439f4913890e122401c4911830209b2487c19f03190a261dc82890a85183e2a0853f05120a1c1db802a837306ec0dc82268b6300ac30785b0921b14a4485c46d0a8124261d9874e861303bc18448e991d2091c3ab49078a4e150240fc81f04d924160d981b1044d171e32385c70289240e14885529203111c29248ff88d61d4a2d9c64b0b66010247ec10b0279026600e809891f7044c088826c91f312b420a48f787c6106a47ac01d014123ce29588f1876614fa477c4cf082923b623c83ec91d710dc29148e9886e1d5c473c5130a4523960cd826c91c7062413648e181d2033c08248df875e222a46ec4e10a82236e328863291b30c3c1ff44a384ea09b406987a28943128401b84a28f9f14a43e748d78846219a46ac1fb058a0962469c03500661292468c375077e155442888cf874a06ac06987b900710b761ee841a85b70b7402682da919b0b242af48cb87920f1c01c48c9806a00dc15548c78a22161428e48c58442087406e808a91871c8c13e87348fa71f4c009840291830d2c1b74869854221a231fc63f0a01203600c880c917f132c45ec2d50aed22ee0078013070922e63508052916f0ce41d448b5801e037440348b3801e004c1c348b18afa15d41678598915f07e410648558a522152456c5270ab522ae293853e9153074c27448a78b0e0b62452c4cd0ae9187e324861e9147161c29048a180fe087a2f4c5fb0bd1227e0368860913b14bc2ae489b80de02fa3d7c58109861eba405c51310151ace030805f0d6522662988824912f052420b4895884e105a446c88d0cc118de31c863691270804287489187ba04cc2158402911f00241bd45b78b6e0102446c6530c0a0e3230ac6170c29222e294846d0a7d222605e886090bb11ac1f6444f8f8a113a35cc6c900c6017442e86b8910f08bc11448858a5a09fc2a145cf8a5a173a022c5a50c9d010e022804307ad220e2a1811f0cb61784106465d8cba197c318488183fa09ba43fc085014521f6416854290f720b42ad487983ee083243bc0a5071d21d603f822290e7093c042825290e30b04412886f844e21b633185e78c92179a109c11f042521ae289851c8d730cac35c4869852e0b62433c1d309c1208623584af10420fb242fc52f10bd219613b85568b3f19542cf861f07e5218e28a850e8b4b1694301838c90c30ce41d645f98cd20ba42d1c5a30bf1217e257855a8f1b1e3430f485d88661ae2359c2b5058a0c1c14886b290b714a423785408f3f1e7c020485983ee08a242bc0fd057e0baa31ec5a50c7a14022d4c5a900552156237853e90a70a142a1456185761582157c34106350ab61578033055921461ba83a68feb163c42787ed09321fd2427c5550aa60f2440347ed854a1fb2426c4c7029a105a425c34d062921261a6831a908f1d1c37884230e852106151849d093e2102422c3dd0805210e151849b093221063d38039054a1552151c5510aa60a8c3d3c3c50f4d20fe264836b09f920f62848384907710bc20b48398282089a41bc2c50abd20d60d380389067090c29048318486147a417c3e3082920b63f2864e905712f43e1482988d21392413c5a50cba157a412c2c10abd208e1ef850e8b7307f4145821c8b3b01042ce85b89043205c2ad481f8a16118240ec0bd0759206e05e827490330a842aa45d18b4617422e6c6490b99205e3f2861a902b20442a1481386220ffa403c499100d20463c685dc901f135c2ba46118ab61f94308480d838e014a405c42d0a3920262f985db8ca6176a30ec6530c39201e24d80388b931e742e4480588821472401c30d0701178e2f1865f0be1200622387e88fff0a5c13745cf84fa150a2d0c5a10b9d1ff628085d90cbe18f23fdc49f00711fe621a82470a3d1fde26185768feb0f1c2a846518ca619423f9c7e50bb11fc611e851e8f2b0b3c3ca47ef895a105a2f0c5a30bc11fb615180388fd7163429047e98482148a3f3c6210bbd1f9632f865c8fc70ecc2a145eb8b4a17aa3f0c5830aa11f7e24585528fbb08f42c8851e8fb70f74214841a8fb307e413f820c8faf03841e6834306a211923eac29d00711ee61a187b8892f100c200834f092e00e23e9c40308020d3c18a47d18312119a3e7c46b089d1f360a4843508351f2e25d84668f93144c28747c788de11323e2c64f0c4b197c31247c38a2216142ba47c18a2a15f23dfc5150aed1ef60c182748f770d141d547b9868a15423dbc50d04c20e9a3dac3e50a1d1ece1f0850e8f6302f41d346218b4218823d7c5150ae91eb628a87ab87c6143a3d4c4cd08bd1e9e1e180388f4b0a6c3cc47a388c2119c0d5834500711e8608d81188f3f16d42cdc02b0b3616aa3cec65f0bc51e6e288857f0ae91e66249849100711e5e19a83d107491e560fe828b04dd1e4e23c8791850a15023c7c5b500811e362cf86548f17052420d4789810a0e123c3c0850441) (ReplayFast.packedGroup 6 0x10024dbc4330e9526d61ef8400936704440c5497d8a6625f24d8c2b70e7926be31e861b07d926b602a805902c1269631e861a933f1dac2578768932f1cd42578736930b10ec28e48b3823e108c1f647f39012083a367c3e702fe118203ac27901fa0ba2016c5bb04aa00b429986cf0fe61e12016c5bb005a01d43c0484381de0c1a420c0050031208610780c504b11b2620183ff0212267a061c3dd084a100203ac78301860dd41df88b30dfa01d411b86c90e72267442088430eda1dec08f87cd104101d637e80750abe0aec39c8375077e22cc364899d1086217c3bd48cf823e0fba03ac3bf0aaa09dc1ba88b30716198c03a85b50e7222bc3648841023e1db2016c5bb005a253a03ac6690b4619842f686630b6a07e415d827900e900b612a802d0d9e1fce468875a805b00b4061c0c30de51af62aa8551119e0e9a061c6790d7a07e41c587f30ea2210439782bb04f208dc061855e8fe719e435e811f0fe61cbc4218755084620843a98947930a0f0c1e289968d671e642a9402d83f2095401688d080870d6c49a402d877e15542a881ab04ee095401680430556214435980a50abe269412c48d1877e15542a881ab06ea22cc46889ab01ba00e43dc83ab00ce251a4d5c375077e0e0a4d4c34f062d269e25d8414934b17bc33442118fce08424cfc1a9026d1ff630389368b7b03841e545bb8ffa267c072c42710d5030e33186610cd216d42f685a300eb083c12c82e90186039405680750b7616f24d1c6610ab52686256891987ba109c48c498787ba0ffa3fec9870ffa1c344be87708ffb1ff44cfc713130e25f43c1499d8d061b244cc8774932710b428f494f92ee1d2a3fec7fd12ee1c1a3fec98703f21ff44a787008ffb07e44c38993133a1cf43fe8688933b2674374499383f2261c4a7c97b129d25de2898992929f261c12a8977129e2676289899093370ebc1c64999930a0f241e389978f3226563f68552932710cc28e4991849214824c7c1f9131b25ec2af498b8a2215e24c4c5fb126d261e29985390ecd26162a88555054a1e624c1c5130a4126064bd883692ff07e42d68607071925f64bc8661106d1fce15d86890fe6157a4bdc5ad0cc525e60fc860492ef25d44a1468984f21a224bac5330a621c7a4b9c533128525c60fd8226928720dc4a1417b82f6118a4b7c3b30ec525b61ab832a92d71bbc211873692d30624251436586ca1e7a4b3c087053e087a4a7c94f0dd125961d9876692c703bc02f4961862610124afc1c5039204624aec14d083d256e0c4891308c12566028835b08ce19fc0c54957885e10524aac52d0a521c8a4a9c04700960f524a8c0f90121253e41b86d4929b14ac294875e92970ecc3af49498ef211bc3b8494781ea02fa4a2c7790ee21cf413e885a9287209438c46a38d461dcc237876a92830f9c49fc1ff0a1d24f6025804707ad24ee29685270e5524e61868324909703e404947cd88461db202ec21f044a07fc09c402380ba008a352c2350da11a8e23684790ed11a861c280df07011a7e10083770a1d1a4635c83bd0d211a76295852d0e3d1a6e0cc84608d1f0024100868e8d3309fc29684790d2620442a04697806a02fa34ac019083d19f6085867c8d27047c3ec4691872a0f0433f80388d1f01fc346c221043e069c09c468b8866148a344c1f9046e047c1064685856e08d417346818876148a33fc45f033e119a33ec19b026d178e2f182e680171a04005467b8cf21a3a33bc6750d1919ce342868a8cdf1a0c344465f8d0e197a329c67f0ca5192e33b864a8c9319c432446478cda191a322c67d0c89190e33786428c7f19cc31f462d8cf618b2335c5130f99185e3358616802b003400a40538022212a011c00d0045007e006801e80430034010401b80aa006a003c00700a50016002805280171a7c005468f8d2e002a346c69300151a2e351800a8d131a84005465f8d4a002a329c69d0015192e34a800a8c931a3c00546478d16002a322c69b0015190e346800a8c7f1a44005462d8d32002a30bc68900150126024800a808f011c00540198032002a00ac0150015012e025800a802f005c00545af8c5a16ba2e1c6470b8516ee32385ba8b8b192c2e245ad8c9216b2302c6530c7d180e32986048bdb194c2f645fb8cbe180a2f7c5fb0bdd182630b86088a03191428046418c8614022d6c6410a0100ae2d6802a8b5f16bc01547d187ce1f4249bc537071920862978820913f0de444f488986f22222421c58f108515862998560920314cc41b48fd849624023fbc5150fed1ffe0fe87fe909b0f9442647cb87c61f2a0ebc05903ad076602c81d883ab01640ea47cd87ca1f321b3c05b06cd230629387908f8f14a43e3484b833623f2424c58d120516e611e85b880c7018c46043738026212a1b8c01310910dbe03183728633004c18c4023802a008a0f9c06306dd07b603183708113003c044408b801e022a046c00f0119018603081ec83d701840f541f180c207c2082c06103e5007e00a801e80430054010405f80be0412048c0170121053e00c814e8127005c049431580260c520f7c06103dd04fe008813e820f017c083431b80260c6a18bc013062d04f6008813c8273004409c413b802204ea09bc011026d238602f88e0926b0d0419c42af80260aba499c0e1079e24c601b82b2925f0cd41d2492d8a62)) (q (ReplayFast.packedGroup 6 0x85c24e84950c96000400a804b062207b42148326932b14c42ad49538356143440184a4864b19bc10b854912ee192a10bc66f0002085c1e480470c2e0f1c4ca81070096254c0f683bf002e005432583250136191a4cac0010b1a265210bc5510aae19bc2bf864b0002197c286861707060e0406e8217061a00e4324829912fa18fa525c341066d24f6000893c92a7254c525855092a72934000804b078e0efc19b862d0c2e232c1d787f50cee142c14c819d0c7e119429c865312a6197c15d855f0cc2180c49b4953877e00044a987ae949b000430b884f1497162c337432581be0f2c1bf83249493066c0c54a0b8002282a523c0010032012402584db083d29160cd822280bf036c02f4a4181aa0302519c6630c3e0faa513c3e30a2a107a505c4ad0d2922ee10f8223048204e22a3c2850a8d20461f184bb08311f6640887d88d0f0f8c2688a268d0713342bb467988660c9a33ac4cd0af919c62c085788cdb163428f40e781ce157a0dbc1d3050a23720d8c2e7032b1504018c6510be500462968540801f06dc0d882e6801b16144054003852e088a000c00d0ce222ec00780030002004434182210486191a017c58b101500360fb80310cea08c40068687058208a40068687006219d416080030002179c52086630ce62094298862d146619e2009c281041a0654173400d8002000c33d866f0cda00c4017800f001a000428880130afe282c04d8093109603dc2bc4a438be619444294a418a4e179c331855e947f072c16f4a3d830e0b5413a4a3b850a0b040fb82310cc619a42da85e70b46083411381530b8f0a1417342bf83ee08c415f82288b6f171c2db4a2d895e22724f6c1f70b76214a018c00100061a0c5168646802700bc009800f00620e144f68375079914962c884410a4928e64e98540946f053c20b4a35829e107a519c013001e0efc518c375070d28be298855f071e0ad4052826e945b003c00680010492028c04f810101250bbe11082ef04451ff62d687fc90bb108c42e4a2b852209b215cc28b04d901d615c8074818f0bac06382e68373073c0dc84e09453077c0e64a27830e1182315c2c1044d12de31584b6944b149c42949af823e26ba505ca091416041a511c09f01d6024a510c41b098e053a50fc1d30d09287608f842303a6273c2fa82e69437028c04f80eb020d22ee28688bb0cf12866219864a942f13642bb4a1580a20b62509c2cf0b0e15e2508c35b0755283e07982d8941b07f431f4a0b81da15e2504c0ef020d281e247848d007128161218a03810a087a41ac2a7055200e22f4c5530aa2100407088348a0317a42804a0191a20efc2aa855105320a6c1a7803893ff09bc0ce827493fb220413981c3121d27ee099840093f3108c25783eb13ef235c4d2c61d0c6521764d2885c93eb158432e88d693e726941f549a787c6269a143c287090215024f8c3e50ca51f564b387d493df12ec20b49ed801e004c1c449eb895a27a62ad8917922e19824f3c12107d922ce23c86550c3e22ca2f7c5ef0cb527960d582aa93c7108c42ec11f10b9278602d805909cd277e259855c8ff712743fd49db935a047c36049d18a0a042420b4887885210522f0c51313a100ae01585e10e2e14cc38382c50abe198c2f381fb110e1a2a432c3af10c9178601587128bb70d0418b41938852064a015c02b12fa17842ed49458caa1a4e30f88ce8bc31c0411987010f0609fc12a893b13be1dc434c86930efe17842c8865b110a15044a284690dd225943ad83750d0e276c03d851309760f8c2878461022a1a524efc9df0bc2196c44283af12ca1d6c1ba89c10e99277e3ad827f03f2083c03987d902361e0c41e874c93b70ebc4e28964907b10ec188883d0805176e4be802b0f0a276c380858d0e7a162c3bf81d304f2277c3b885db0d11277e380858d0e7a162c3bf81d304f2176c380858d0e7a08dc13c88af0236162c3bf89df0ef2122c1ef89dc93bf1c0413c81f903a614dc31e85f10d0a1c022edc5db0be61a1230cc5a30c312776213840093b725f43c149d983f214dc31e49d78b6a083a4eac6510bc92046408888493a7204410749d1885a148a1b2c05b06c923b608f88ec939f187c1f6498f857614cc4c7468b8a261a2a4e6c2bb0abd272e18883288d5f1abc1d249c989060ffa4c6c67d08c9260e1f3850e922f180c1c94837884a245a410c0f500e11abe07a83aa8bd7034403380888ba717b42f945c38916155a2dfc33d0b3500b60b98460805700ac38b85bf005a198c2f382c5130607ec44345bf80561c4a016c02b005a095449d88370e2d16c619f81f28b5f1abc00280070c9100ae016802b0b5e2594442864f04aa24ec2d287668b5f00b416281f904aa24ec4c6419387ba204a0bbc0db014500ae0158783015b25dc3a6402b871600b412a893b058a2084015822f13061bf201fc0070c8500ae35581f904fe17ac2af86630cc216d432885ed115e221412c825703260edc01585b10b5e170c2e985bf024602b442d803f02ed208612a893b1041271e003866e8bd707e413f85ea904308cc4e345eb8512195432785b50bd620824e3c1f90abe198c2f38228938b0dd41c149c386221ada4e0c3110701209e413864e8b7716b432a402d84aa16ec01686af0e2a234438449bf8a26107a4dec70f095e1c424ddc5550aa6127c3d349b987ba) (q (ReplayFast.packedGroup 6 0x9b21c5c38b0d3a1f8a35cc6b914d1294e35c8a5294af1ae452b4a598d722962531c6b914c5293635c8a4c94bf1ae452f40018d72000241ac6b910691fee35c87fa92b71ae44ad46b38d721aca4a9c6b912a517a635c85e88d7b1ae435e49478d72251a468c6b911a10a8e35c82a291971ae446548c58d722312003c6b9000d001635c8004909f1ae442744a38d72128a403c6b9100d22d635c88b48fdb1ae43f647a78d721e9a3d2c6b90f491e8e35c87a28f331ae43cc44978d72125a00fc6b9003d008635c802080731ae401c46178d72185a279c6b909e5125635c8494948309cc13680f314812cbe4208418965b1ae41e083bd00712cae28683770442049400b4b29810a036406d8a030a1a0e0a3eac0850fa92c9e0d3813c964b1ae441a8553164706a411149c78d72271a45cc6b907a20f4c45c4a5d8a120d3c1a8838693f71ae409989fb08060d3c52e4b218efe0b0439b4b1f8a0614145844a618d7229823eac6b9140608843ea81a701c20ac258ec1ab03520892321c3e50c852c6e219832296331ae4279846091b71ae414d829904be00e43cc8333075100fe35c803e89bf236c26f4b1781aa2b5a48ac0fb12292c560e4814e96270ef41d54b1196221e1429587669623149c2988764961f1df4293877e8317119422f81c503152c3644789408c7f1ae400380050c7d2c2e22f8b0b08c515be281856f08bd1ea61f187a896170f9c0e1818a94231ae4508855092271ae42c6891296131ae418889c107fe100c3508351035200e2490c5131241228e28888a29043142c28480f910412c1e26c857c95af03c456b4b0588da1c3a581c425082d2c06214841695ff203420f4afd816a09ca57dc0fb01e60e9a2e0c5c50b812be6264857495ef03dc03845b186aa16c257ac527115620b44124199833207aa579c0fd06c92bc60a4816c95df14a443d885495db2a04575c82d13992ba60fd8ae295cf07ec3814ae586860ce2571c5bb0a7d2b86390811f0dd92b7e07b82d895bb0eb41d280d5017d2b6e01983ce95b31c9423c872095af01b405f4ad595a60eb41d280d506920f3a569c355067e07b2568c2af075a0e9406a834d079d2b3e06e82b2959b13542bb4acb8d72001c002867295930ca4195834706352b1e00e8170958b0724420c6b910812b0e484853e93f311ac4fc49e788e6279a20ec6b901a200e220cc41d0831287611b8a1c92e709544b949cd8a6627324acc35f12b12aae2968aaa92bb0f944ae48d58a662352532c3e714c926ce0e089b287ef0fdc4d44a49821629224f8c3e313e12b0632b86290f8d2afe35c8007000a19da513c4cd144d2af635c8005000e1a52406c6b910192106003884095770a442aa4ab9801204b43fa4ab7850a21e61188878956b080c2874ab38212106a558c52d04fe28e2557c27d143d2ab6042823f04412aae13f854095530b044cc4aa7883e2a96089814e8fdf05043f74aa3884e239a550c5110b0e2642457c4350a3d1f9e3f388ae953f042c09c4a9d852e155a54dc18908c1075e042822283670ba417681b303ad206616785768c5f160c40c422b8caa179c11544b98c5e12e241dc515098620ea54cc31707112a5e43e855c952b11bc42d83ed04ee046c10e447d88fa16a2494c4af1252235a549c7e510492a461d98899105a22aa547c17102de042409e4a8d8582158a545c4850aa12a261428a8783ee083a542ca3b104907460e781d095070b7c08882748f630de43d84a818a5a09f42a04a7f817a09ca53ec46f07d929ee142820e94ef11e453b83ea94f302f41d54a778c42195c29f4a7593520e1a539c97b125929c647d814e94df028c050806501251076281841c94db02141c14a6b83d213da4fac42b13e929a615284f294cf0a5c0fe826c8d071454341468588d611322e9c2b703f61a142e9825694cb06242324a5d8442087406e8a5c94c707f410e8a6185260a5401c4a5f83fe0f84110821d0802100c06e834f14bb06ac01c462f8b3a18ba52dc1b313bd1fa621a87e894b3141c137827501c2067401c4a578482090c00f4a5583960b8402784da94a70d44070803894a307f45014a4f8532154a526c5550aa20a6c3d34a1189e60aa42aa4a0d870e0ff41114a0b8296105a503c513132506d62c184d905a215da073c55d01ce06d43c74a018a0e07fc34a49f5886212aa4ddc07f010e0302354c37514222142323c6a9000e0014323499983ee08c411341d183a21e7a4b4c3e3099a1052000c00114011f5600087d4906b000441a47fb80021fea4adc001140d1ace00086b292a700044cc45e9800217a235ec0010d79251e00089ba922700044a342a380020a8a420c0011081232e000895a918b00044b4404980020122348c0010d21011e0008046802f000400b404b8002012a00cc00100311a560008694909f000446544a38002128a403c00112251fd600088c48fdb000442747a78002201a3d2c0010fe91e8e00087ec8f3300043d344978002125a01cc0010071185e00087a289e700043cc449580021e92192c0e101aa09c210bc001092a1914192821708d2143400a861707060e041a78317149a201c3cc800b12a61554279832b0cde0004283850b008e005c00a858d0afe111c28d8677020e197c32180a1141627d45068088949b143419283830106191a279c001042e012c27981ec892b) (ReplayFast.packedGroup 6 0x2e460a98875840221d25c5c653084e2e2c5cb82e100a224d417b8b791722194c1fd8b9d0a0e0eac1b082ef08562dba5cec65317162e5c17081c703962e725d1c4db157926f64de8716973f0d0418a4b9b8e4e1e0c4be871297172e4432982f717360dd428a8b9717220b4432983f505ee2e2a5cdc2d107ea2e6c28a8b9e9743054c1114b9f972e2e2e5c583d10ae62af25c8cb9105b52e761fa841e97370de433d4b91972215c432983f50ae62e5c5ccc3d115fd2e5e027893516cd2e4617b8b9106f22de402382d897230e9c1d280f3142a24d25c5c50f074e0e940378b948ca70bdc5b4837517222d3405e8b95074a194c167893c8ca72da45c882f7169a02f45ca825f0aae099c5bf865300920b7a329c375074a108416a8b8b15962afc32986450a5211bc1f586210cae1e442d788b9140a191a5cac04b1269205e40b82e095c32b843814b9386c20e0a5c8cb69169a03cc1b089c4946b10d42898a34971f00140054b8d84621ce228bc5170a1d2e2e1e88b89874a2e1e1bc804a8d2f001434b831a970b2e14299852f0e452e1639585370ef10d8603383609707255439485370eed2de61bc804896cb1a8c2a04b5f809a205e02883d6856300d401b82b085ef0bdc5b28b7f000e2d7c5bb8b79102d2dde1f083fb16ed205e5af8b6506ea080c5ae881697031ccc142870c902f2d7c17b8b6516fe001c16a8b4d04be155c42582b508420f945bb811b0f021db43c188170ee92d7e17b8b6516fe2d7c0034b7f81f603cc4284b7d83a61cca5bdc46d15552dc63518b710edd2d7e5af8b7987ce2daa5afc04d16ca0dd40048b5f16992d9617b8b6516d20f841fd8b77000e02ec07d83a9126a0ccc4394b778406071c5bac18302312dce16a82d7000d2da65b4831896e31ddc235877c96d310cc3ab4b6383962572425c84b16c52d9617b8b6508522da25b7c02b0e4d2db649d85330e512dae0e581c308c12da617b831b055e2d9c01a8009000e02fc0e583ab0a0a25725b1cb630f092d9618c831507c20fec01a834116ca2d9e07d80f307512d960048007101a02fc0e183ab0a1a04621b0c0d1017d0bde1b0837505ee013c00486a916bf02fc06883828f6b145420f81130a1d0d863da8361065e21ca046c09f0142035c046436185ee0144027836105c12d66015871a86c31ed417b804f00120d8405f803510e710a418a47b585ee014402782af00120c6c01a80bf05c20d861e883a885ef0bdc21282f7085a2d64354825f0aae21cc1ad8a6508420bdc3da8783056a0d8408d8b5e96c7149c297877686c30dd41f2836096c308ec5014b5f8eea1db43c0852f102f29f440b855e90e70bdc5ac8375074a0cbc21783168f6b1aa405a8375009e1ed419783170642111401c82cf020e0e0c4398a6f0bd604a45314b5985ee109417b842f06311ed61e884c90f690bde10182f716b20dd45ae4b3d84822cf25aec3e50f912d6617b84270ad60bda5aac81710bd212e29385290ef10bde10182f707c20fec3ab86a906ea09a45aa43618406143c1d5841104d2046217bc3610eae1aa4134825f10960cbc18b80b500720c8419a8557086e1e0415a84210d461b943c1852705ee046c5ae42f780a2013c0d681f105e60bdc537484b8eae1aa412f8557016a09a41ba83610406014415a8a65074a2d64190830d00721e0415a820316b21a8c15a8421086e1b94425811b0f06149c5aec55f0cc6187c1f7876c909700240d681f105e60bdc42580a096b70f940948b5496b3108422483e50292046408d87810ef62d6c30d87e516b12d6e35183ef0e852d663ba8a2d0f052d5e2ab85510522165a5aac11916a71044287456b88660c622b3c3750a1d0d86101856707c20d841ba886286c3159c1e8880f07a215ac214831506820d822b3c3d10ace203a5a8c7910e5d203e28a880e8acf0f442b585670f6b0e941ba831b06c30d1c1b045678ace080c15783750f690a6e14d803895fb298457e465f800e197a5a7c1e9086205ba001c1fd00052d361ba86a9126a0eaa578c12515e12d2e1ee842b024e1f4a5a4c12f04492bce57982ea93ef0abc19344998b021262443c3dd110d23861ee8429161117be4f1846b13ed09662f78258854b1f842aa82a50ff502261c286a10111237626b841891832b1420d465f800a197a3d0c1730f41184627e84f5034a07aa2e3c4c30b1215ea0f7c1d311b905b60b7816d034207ba2e0c61107b516fe1a8858d0b7e0c1c18180db049200e40cf88e104e116fe1a881a500720354192826f037a080c030848503190a7625a85b2832f020410f4153853e0a7401c401380260e9a091c37510a2004e1d280b5066600e2007c285001e0b9c106801302a605142e0812281cf0a1429385f50caa198c2e382e91182214c0cb80e7019216fa404c2e710120832488c29912212d1e29b85350e3d12663f684991689110622088c6968b154c2a883c710692d0e0938402968316344a94b3d824a08724b0c5550aa2126624c8834830b0614003437d86fa0a9c154896086fb14341118b3d06fa1fec2ab4b3f84e603cc0604b3d8a1a021c1114b3b851e0a3401c4b3985360a6401c4b378aaa154414d87fa92c3142401c87fb12c12cd628487d108c212540d5834509552cce14c884e966316045264a69843a21cc111444f90b611bc22748d58cc217b446a47e382fa)))) (q (q (ReplayFast.packedGroup 6 0x257434a4105872a15bc56f8105009e1abc49a83330aae1e8c2a88597072a15bc08286af009e24d40058b5a80cb019400b418f856e1cba082c105072a15bc0058923176a2e4c5ad83d6820b0e542b781050eae155c5a68277014a1e0c39388d5120104161ca856f154e2b7c00583d1126a0eac58589ab0a2a0c6c18c8697006a00dc21b81b509b2226c082895d031d0e565d983948d9f117c0e28464872b0e5452286ce9627026c04f8245020d221639288850e21291621b892307c62ed42ed83171402117c589803509a203d420446cf872a002c5da86cf06fe2cb45228b5b977e19d2522c3e316de2d6c33782010d3e1034230819d148919d628a86748d9f0e5456f8449176a0c340058b8b177e2dbc49183d707c60e0c2b9807f010e103449e86cf00712efe1f189230d060f4c2b48a270a2a11840e08abc97170e541d38adf08922ed4186838317262e2c0338047081a13344a08b6e976b0f8c491837106360abc01b84650d5e06140c54395872a2ece1ba8756975b15f45cc83a4925f04bc10e4395872a24ba5adc1ff16b604a45194b9986ba24d2519c19d044524be2108a330f050e5656f8b8308421d5c1ca83af125d0e561ca8b4d07060f4c1b04b9785821c625c8c3e702fe11925b6c73d16da156a585c3a516160eaa5c5c3a71726107403386cf008d2b9e0fb8ae6903b20742af4b77969a26ac585c0f506c128ce393876d0eea1e042378a3312012b7e21787489447028c3478a22954f0e941ca82ae94ab10bc500c5db062e0d341d2481d8e460aec39a456f877e0dc2205c1e109f5102600280be872b0e945c981cd809e24d20c7c18f039a102c28742ef856e1cca170cbb90a862154461425b847a087a091c81d0095002e005842702460d345d4800a83230604232400b801610ac091834d001610dc18b400b84b6002c188874880170b8400581910246096c59682cd05960bbc1df83af08420c74491856f15bd064617782e10246096c596837500160d341ca83f507f610240c0868708c207c420681911045102620482df12b303ec4ac440980a201345bb83d7111201221cac1230016096c59682e1075e0efc177837508420c740c083e30d0e118416f840d0a1e08141018046863b212c49742ef884a2ed2170c2ef0856096c17783fb07ea002c16782d502462cb41ba82e1084a0bbe091825b00162cb41df834d075e0c5c16a82ef085e140c20488b911610bbe16b82d5084210bc17781810ade11842698ade85df24bc3ba85290f010b860f8819110c50b6e0fe8b0a84b7048c18e83708323099412d81ac8017002c091819106ea0c720c8c3950322002c1fa8b6b07f6048c18e831106fe0b6c17082ef08562d62177c5730a0e0bba1cac19100160fd45b5839506ea205e1fa851508561eb42668aa68ae7143c4a08201008d15c6015872a832315c40c880fb102d15c6005819101f60fd42b98571173124ae442863f8e22222c387463981be038411141918016048c1ca81910c72109c31f4653809e2eb231fc37f07f60fd41a6842b05b629545b78b9114020bba0c8c3950c72064217cc88b0e4506461ba895902462cb41df800b07f60fd428a84270a1e18fc1688b8b101e0be417881ad022a064231fc59905b2072c2ba4639884a002a1cac00b02460c76214837282f70804177400b8ca6048c18e839502f603ec1b88b2d0ade0d342108317085e002c49183d680170efc07d83af07a2001431f8acb0c8a002c2968a76863b194c0918bb306420dc41bf831d086618e407b8bbe8c732e5c170456f82fe001c1f3892a863b048c3298bb306e22cb41bf831d06422ed42b782d305a210cc31c84d3176118e631c86cf15bf0014337456f88662cb41df83750b3215bc0e582d915be2efe076809b0dc92ef613f827d0e0915be36785750a06141c2b78b6b073a0b6456f8bbb80e2011a5dcc7210b9e1cca5dbc153043d2ed6217812317670d3418b46538246194c1a683bf075e0c5c2198b83084210bc4974bad80a20b825d4c433062d2e2e4ac8935000a0bdc1d64959809e03cc49a83ac925f1db43c08a770ef5194e1b8812285ef035407980be82470bdc329892f12b20fd45b58b8b16fe0c445d48375024621440c0826708c22e9e2068822971725642148b8b01f624bc329895907ea2dac5ce82f70c952e2e3298bad12b12c2e530822292b32e2c4ac8b7f125e2c2c5d38b9d05ee012c1eb4ba9973a192a5c5c95916fe2c2c32983d117512a162938a84961725645bf8375125e0bdc3d883a50bb601240258433138d256649782f7055e29e418c84330cdd24be5858b8b05ee0c445bf865307ea2dac4978959175f0014325492f96d624bc3254b8b8ca62c2c1fa8b6b05ee2ebc4ac8b8b087603ec5d8c005138d2ebe3298b0b175b0fd45b582f7175619ec497c379125e00125d5c0f3008e0de41d34b8b973e2e2c18a4b0b974e0bdc3298b0b16fe0b8417b865316162dfc1ba8797175320345134b9386ea2e4c1d34ba78ca62e5e1f18b6a96170abc5b3817b172e2e1c1d2835f063600dc5854b97855e1a5c1d5831b0a122e2e01b818a82f7072c0bd8b0a8ca70bdc3298b8b172e0c445a680bd0c952e5e17b8653172e2e2a5d2c7b1172a0e925cbc429172d2e76002835b14f12e5e5cf864b14f30de453c400f801e26625bdc7270eea1e043bd8b7b0e25) (q (ReplayFast.packedGroup 6 0x2fe619a867e97ef03b407b80a097732ee429f854315b211e413e8736976f08e45db4bf595021cda2bdc4cb05a215ea5f9c2d7008e2f4e1bc8bd2819f03a4067840895cb0d0c1d645ed874e2b941d64257840a0dca016c27d0a5a19442f68a8104ae11a40164373872e0dca430c40910c12fc63998a810e412fbe38e87510ea611bc540872e977b0b54462804880232ef40084bab87a62eaa5f6c4f3078a2fae24a855497d317ac1c14be795a607b41ac845e97cb060440b4be389e6155a307c0b50c1e2bf25f0cb1d16592f7e0c4811881b3035c06c821e9517080c1394a31837a13ea421c0fb1085070e0e1826e916b0efc3f68a8b0aa21e9c45a80d3169a28c24f3c37507011e364f3878d050d2f761db847f11552f6e149812f03fa087257bc65110aa1d12208c20508222bdc0024bcf95fa0ccc2324afd83fa2bf401c45ff8bfe2f3a462c3e7040623125e9c20508212f3e3c7836701fa0f6a5e5c05700b20baa01fc005007d0a6e5e5891105352f3641a85568bfb17f41b34bcb84de09b405a81810071004e3cc8012953f066c54f4bb3823e29f25d4c07f14612e765ce81350f32170a5cec1a709160f7c09688350666062a57cc6290cc907be13e81ee95b71d5c372878986ea1e22449c37911250a36146819f04d929fe2d5844c84d709ac3c14a55965a21424e3cb9d0f6122061e88af890e70a643cc4817840a29fa212ca9d026a1e62208c0bd0f6227fc13783ad165a03841a183ce87f70de402343f58a1a09d2192c325079d0dce4ff8b2c863b00dc56d4117910209cc0e1818c8017045c1a68ba90015041632a861f07d61d0a005c00b10e60c7433a85150afa2e6426b8b07022e0dcc082834d11120dc41ba83ad0176271a1b9c00b10e60c7433a85150afa135c08b810508520d34444837306ea2f2c40b431d822e0c741df834d07ea0c6a18ec105022e21cc00583fb06ea2cb418e839d13fe2ecc2858410863b0fec1ba8873022e0fd459683af075a02f4212831d07ca19ba18ec42103220c72212c3fb06ea21cc1fa8a5487f72f6c1fac873022e002c1fa8bd306ea2cb408283fb073a2ecc208c18117990fee08b8bd3085204141ba83f5165a10941fd8873075a064405e8bc9102e10445e7864a97a710a45e94bdb86e2045a5ecc739050a1c4a5ebc2c513612f56286839b13fd2f4e1b98116944b1de43878a250e692f462da8ab694330b6c0fe819b14312ece1d68bb313fe08145ca4bcd965a11941ce8bb3179a27fa5d4c42717512f1e37987530ea21cbc2f7870890e721cc08b834d1752109c43942a38b1a0a8a5ddc3070a360c025d3c205127921ce08b800b020a0d345d3887306352e9e1cb8b2d176627fc1028ba69767080c0be8274974f012445c893c96d30d7c26d4b5783fa143a50bc515142d0bbe177872095bf1c2408f86f2943329841364179851a05e20edc55f04c2217c590417982f2076a135c2c10e7109864128734833b07dc4f94117833a2ecc082826b022e09845d287b716b909860828117176609ac02183ab04c206745ae8a18902f0fd428747e38a22161445f411784d606745d981050016045c5d2881704061f8a08bc0430d5e286410188fb04da060c08b800706be26fa50cc04314f22862135c105033a2ecc56f8b570756144c1f1846504d6143a5abc4330bb52b7e213819c91c7080c471426384c61192565c20316d1102e26585890815205e1d283a7068202d401c444985821cd20cec105001611244918687033a080c0c48007081b02ec13a419d8892067408283e31766002c40b8acb0a0e10345e3846106820abc1d0818100720e0c06e826e959719bc472c2050a1d205e3d8866e833b11241f18bb3020a002c0ce8203174e23120cecbb3089204143438817084a2d5c5d98449020a1a1c40b842b124623940058adf178e0d041d08bd10a0e09bc13a819d00720a3c06e8acb01f22eea565cb9d0b5e197c565803f150a2afa5e8c823179b08143374bc794f219ba56fc10508521ec4325444995be2f1c5d9810500161d5c5a680bd0cde112421b874896a70d7c20f444987ca080c5a680b508920c3401c817d04da069c5a98bce96eb080c1f28b75029a001a5e3cbb3020a0fd41fd842508521d5c5a68313017602f405a8039179a2f242878411178e2f3e0be8118978f2f240258bc6979b02f44318bcb8406192a5e4c5070406291a5e3c50f08222dd43374bb386ea2ecc2b5c4270ad52f160fb885c976b07dc31e490b850a242a0a3c50d0a12051a5b4c18904e92396082800b03fa2da45da834d06fe2cb453088e505b52ed60828b6906ea2ed40fe838300fe10cc5ae864a978707f41458b6097830b045dfc73308de1cd25dacb6906ea0e0c043800b020a01fc3a481fd061a298401c826d02fa19ba0a3c007028e2dd25b4cb69084e1d5a5bacb75000d2e4e2ed8b93062d2ebe1ba8b0b169a24d40278360820b041421384330bb60c5c18c8b93869a2e2e1ba8b0b07052bae111821d0486022a2e7caeb0b9d2df649d8543177a1cac3818a250e312dbe2a18bbd0e06214c38c4b6d977a257c3814b5b800e2eba582c72512fa1c42553cb050e2126c64d8872a8ac32db42b088ad0e51076e0ed81ac820b04142148748948b14545d6495f850a1c6246ac50d12be2de234bc2b70e6d0e565be86f6820b2ecc08241b5957a) (ReplayFast.packedGroup 6 0x6d214dc1b509a22d6a009c13100260f8c14c83c30ade07b44448b1b15890a661f183e50a121ec41d28ba5158a098e5698b1a8027144c14d82630262144c3d88013171210cc439850d148e103426d8c5711aa09b414c8a67027d103620b814d022210345974b898a26004c3d8826302620dbc5c4850d0632291c5ea84db07ea315c46a83a31872299c5f64bd58a2626fc0da811108192e262898872910f12bc3a34263826210d444382630a120f941f187b7078615bc0f68889002a0c9a3dbc7b1074a2e9400a8ad3064d098e289826305371e645ea850f166a06461e18b390f320f1427981810321098e28987b1002619ac52340138026143414d84910666155c13183a88027143c00987b71697124c2ab4887910e0f8c562888907861ec2562c3e50c95221e21a8513110e1e645ea850f040626361028c66910f1ec418a47d388362b1420a4315886a144c3358c668263144c098859517a6261418a442580922f2218ac4270a26051e1ee8c6b0fa504c621383dd0a26051c028841b0b860c5444383590262109458d87b1061e012c59c88fa82630f74098814917110c560288315084a0e722e1c35d082910961e18b3914e10e763d883a517f6306218ac3dd169604c45c387b1074e0e9405a8335172a31520a3c42707ba144c18a81470b8610941ce45c3884e0f7428985c30f322f54439cb350a1d170e60a80b50ff60ffc4c68556873b21cc24589b50b86153433e839d08c9051e1ee81310b86305405d80b517461fec0a383ff156a2e922e1c48b0b860ffc4c6c30f16710c5621383dd0a2631a418a8c6d084a263218ac42707ba0f0c3cc831518a531b61ee87b1182a02d43fd840118d72fec20d4c15875222dc1a08c14931b122c4da898d07fd31a621383dd0a262d2c09887b118cf006420d4c658c6a1954433888b0df1318e0cf881698c31e143b7877d0e761bfc494877698bb31740e14147809a01445bc8127028d317e61882b2923f012440dc2051035097e530825f14a6247a483c5270abe20b44834c5d902e080c0244a978a4e2a5a62dc1a902790fd662b83f5074d31660fb870698af1ec40c1804898ab314c1ff83450071314e20181a907fd30d60fb82311869314605d8bd31596011a627c2cf0af1313601a80330955312e361879e98931b043cf4c4786a2129a2a7c58d0a9e2aea55ac3e11569070e0e18272988b11bc3874c43920e1d4c23787509307080c4c14c4186560ca41a381ec82db21040b64c3f8eee1c5439d877d0bde1bfa5e3cbc70ea930f623588d6987708c411a86ea9873155c1a98b38980b3014388485984622162098c3c50f321fec0984c37834e04fa5f6c1a9027d0ace0d582b28f7706ac3dd487397da21ca0c8c39d032121be437855c986b274c2a14c3383ee25ea5ffc2490d012f9639787510eaa1d6c3a989290de524962ad8527124a1cea488ca9f0272069c40b460f83fa0a5c3078be51222012402382de8c1f1e6454e84910c1d1eee2558bff0f7530c601a8033094d30be21e824113f510961ef848b084a10140058400873b0e741384829875e0b9c175827707b220a42ab4c2d93fe0632492ca8d0f0910e621c892498570f4c16b8578985307dc2d64c07803a0caa5dec1cf09c121ce2a888730aa528f65de8205017a28f25f9c3d317e5111e2238c06984f07dc2dd4a4d863a2ffa3d3c58b149a0f0c1e28b390f4e154a612c55f0ab60ad425688c49817149c0fb82c11815308e02680bb074e0eb41a18933079e09cc06f84110672062402349c98a5a14cc3c249818a6607ec4c0492587be2722184c591048e07a449283d701f60c22031c4fd00c613da566c2d1159914961248524979300145e44c218b0a132c2bb4bc9800e19ea5bbc34b03d9010625a804096270074589492988d624a2539c53114e52cd61028b7692ab0efc59a454f8a9e2122082c8470209183e307803883b715640ed4411817a10422b0c5590ac124a629789288bc708c42f141ef8a5a07ba170c95505c12dde2858bc8921714a4485411783fa045a59acb77183d1ed61f287b48b7f062459a454f8a9e16fa592c037164927f60fe89fc8f1b14a43c64a19806e28625d7c37f175d113e294844e956307e45584bbd89aa2ef259ec1ff16792c061ee8b00960f145458348cb87ce232a5ebc25517ad15ee2c4857a82570f840954c1f877e279a46ac50911a9294e0d58a52958f09145634c1d80ae016417649b5891626d260dc5bb16dd2e761ef848b173a100260cc5090fa5101e2a584071069305e1a284a4841f083c4ec85d8982b0d141ff4a5f825a297a609c34d07fd26365cf898c981708c460546cf8d9e29242324c1184861a02607c8850af9303607985ec981716b407349d793ae039a604c1a70071034603380d10115301e1258522980b1c34235870e98071c3437588d70e09178e2f189988fb3047c11b87d8980308cc34c4bff86a212aa5fec3e1127d2e3e023804b00922182451c23d11452ae60038b8e834707fc55c41a18342068c11144df89be14fa511c0850486288a5fdc10900312a5630e865115291af61ba83bf0d792c5e24e83c30aa12856119871292570e9458b83ac87331e641cc84931721227e16882d3176109660fd852d04fa2a0415b82588257127c0958404910b013c50a406d80da227c1d68343074d0be649582f91109))) (q (ReplayFast.packedGroup 6 0x1002009c1230f4e004c28483e507c60e7405e87b104be0eb418e8051065e038212fc0bd05361ec2009c123085a144c20183530a26048c216825f0f4e004c15a87d301760c64101842d0a26105420d84ad021204441398277052a125c3ad884b0aba19843288c430eb10c6612f801302461e9c1018513085a1f4c16680bb06a60e8c18c8272874724cc45b839b806a24c21a9c123053310b428989a684bf048c21685130f7a100c09187a70026144c21687d3059a104410280468247097c02881230a120f941f1804b017a1ec41d6834305320c6e18e80e1879e063407088168533097c091850907ca012c05e83ad0f620d0c1f18051009e004c59c8817121e212416f412384be004c15a812304060c6c14c86790752222421a8427086615ac250854f0f3216e40948109021609cc57e83a307360d4a444c3a90a26106c08485b90f3221ce36d886f84921a2a3ccc84b0e9a1d543a984af113a30cc383476997fe1b6a1d4c335075119e609185bf84062d7228bc4af0cf104165b8884b0e96041429f43a9899e1f4218dc1230406144c287829902620e6c157c20307861e6459c817d04e5048e12f80510a26048c1ae8a350b85048e12f8b8702450a66009825f04cb014402782de84bf099412f850907c60ea414c80bd05372b94444425f80260c6c12f82cd0596001a12fc265055e109c21980130636080c00482b50a26097c3e48b710e9a1d2c0da89bf017604441398277120d097e1578433084e10d418d82030012099400985130312145c14d80bb04e616fc2078119034e04fc12f8bce8a2f080c1fa8411000e2dd45f68686855f004c18d820304ca144c3e982cd082230e428987d301760b3410182b5031209cc1578b6714a61192157c2770b2a144c28f822f15a60ccc53085170b7e0abc2568513083619ac0a08b1b0ed221bc2938b0f0dfe1cec49187148a2f144c0048985028d10461fa8c228637004c2898411059a0b2c3e9831b174510462898517063610441bc8a468823145c18d8513082202f452344118a2e17b418dc41106f2011c18d44118866144c20880bb017a0a6a208c433084e09940098513075a0e9c1a18a4d079e2dac06f8411008e0a6a28bc2650a26145c3e947bd86f2319a28bc0bb008e0de41fa8513074e0eb44998343079e319c06f820503861042132c517086609941f18299158a0f0c444451784ca0f741f183e505320f0c1b881ed111200541938ac484cb004c15a8513032209941018b5d0a2e1f243de8435084e06d41668be48f93072c26d47bd8a26004c132820316ba145c61c47698efe1cf438b89230e0119e629786788cf712bc297846b0cf3113457c889c8a2f080c46d83990312155c13980b509e50996289819104ca2de4523804712260b7a132c5130322143c13383a7078a291c13289131632011c51f419186f22392009c0130f4e2f4c2168513073a0644201c4c508290e761f2867a832310b428981910406213400380bb064b09d418cc111083506463d38bd3085a144c633401380260dbc5e983a90a260c6418e839d009e014419281910806080c33c841b086a10cc030854f177609bc02f839b0492145c181467986e20dbc47d814916760d2458d854f8ed21d32201c3a908050c96028831d0a26109c20d854f188e10041ff8109069a0634192454f899e24621d4c50907ca0f7433c439d80260dbc5e9839d0752153c10187bd086a10cc3a6876917aa09b40e284da8f7b144c61c454f873a004c1b78bd30807144c52343f583fa1f221d4c51310e50e760098c1906df153c2c686268633004c28987b102620a641b787bd1096291c1ce83f5075202d418c8433083619ac5fd88fb0b7209dc3ad8b710ea60d643a88c430caa16b430f81f707d61c4421186ea86b31dbc3be86ff178a1c5218cc13109422cd4289874d0632100c21a876911f609b40be803906a70d4c1ac89be8ed31d2c5b88277020a310a201c41b11f62cec1a9835908290fd6028851306ba170c1978435167629c44df439d8f62144c213841b0b862fec47d839d08060c3c59d436f8a261da462b801302621da446084a10f620dbc1fa48c18a261da4439c42718711da600981310f622e2218dc513118104c62c68aba8027004c098850b07ca012c05e8bd30f6227fc3cc4131802604c4289873f086610541ac831b06e22c6a18dc0130a261cfc219841506b2133c256841b028204c43d8804b11f619ac13b8b1b06360d3c3b48a9d0b2a14723b4c8730ed21dfc46a873c8ed31da4568852f13e607dc388870513f21baa4f9c9f30c0a25ac2f28c3b0c552b4656a870e8ed32b443b44873980a31443bf88730e79314660281f70ed22b54297846b0c0a1cdc3308a8c95ab1cd43b984490df2248e0e985e28ed31ccc3b48c3b0a5e21c20c8c92303222932568c1f70e19235638b88738ef21c042f7877090df316443747bd8f62133c462804a802704c40098bd30f7a14241f28679958a2b4456a80150cf11ef600985130f7a10cc61c8bd318a221ca3dec01311aa2f4c6348513166a291c2878bd507361ef426d4c6997a6144c628829a91ab004c2898c1911aa315e2198c39883610540e484da91ab0dbc0098131183212845e983f58a262cd452383190a1e2f5426d83f518ae235405a83a304da0d4c6044c1997a62e262898c5111830a6c21988739182) (q (ReplayFast.packedGroup 6 0x14742b48019083104561de831681130e7428883530112161421684c309b502261a98021073a14441ba8c1f07020e145b884a1075e2cb4039808907ee092c03d82ad108e081c5ae8115021a06b40c881f0840f081c28786430cee19cc336864881130dd41c083bd070a1a841a98021073a144404487bb042a17ac2f6421586ea085403f8b5d171d02261ba8381075e307c1a98021073a14441e883d30f4e10d4120851d011215a43c4800489b715d42bb83d305b2113e0e3841886a714442278585110210b42618c2b06a5113e1ba85bf004208bc1ce8511183e0e041c28b71075e01cc26d83f700f61d2c227872c89b70dd41c0838500e60ebc1ce8c1f16e20084117851f04821d2c26d872c8a4303fc174451f8b7e093403f864a889f113c3244353917a2cba149c1fd05b60a4c0cd827280432a8c01040d78226106a010c02102da144429085230afe0d4a010c16d0a220dd431f802107ba109c62983ff0a3e2cb42bf8387094e0d145854021924205b401080d70c7e0e741ba8c1f07021a841c28b710dc60ebc1de80730e5a1d2c1ce82e10cae18dc0b688470a220e743dd83750d4a153c369868f0f921f0c2888817981a15f23e4c51105462e3a3e1c4ad10ce1bc23ddc4d7181d05b62888585132500861ce80d700420f441e9816d0c7e0dd460f8381075e1e9e371874b0e5a0b8432d85a30de22abc38d463f9546035c31f416d8a2210d428f85850ad205b43c4c14b08311dce26187c281af0e741ba80d712421a841e98023141229ba31fc3750bc2248431f83f50d1e2b1231fc375070a01cc1c083af183e0e745b886e70e5a1a9426dc707089f07dc142844e81af0e74288837507ee17844908c1f07020e145b88023075e01cc06b8bf70afa12b4208863f09b61cda31fc72d108e319430f87730c6619442a3863e81af035c5374773908e1d142708c03072a278c378466d846e153a313c73b0dfe1dbc394871503a6047c13c81f91011153e55885470e42251437644db8ee61c442948497850a30d2227c9d30a8d1096002801481af041c06b80db070510362118a7687f701ec1c243f786ea29b4042824317c2090c3c4800b0a450046008871915621c12008c01115ce19542da8a7b0da5004600885470e050ea62ed83f708cd0e861208bda873b161c1ce839f87a2203a1cec58706e20cbc550864686e30b4450b43538942002a18cc42d06310cbe2c383d305a6262a192c4d114150c6e268846681b3144c08280d907a60b5c05d8c2b0afa19d42bf84ad17e60f94101826f04ea09dc0b981110836109c3a98759089e1d4206cc1050a26036421685850fc6220418cc4c3165d036606c81050a26161c1678a13142e0f445e440d981b210cc39f42a3800e064626c895c81b3041406c83d10a260a8c0c8800509b20b5440d81c108310bc6121868a85470f94101800716e613642064191820a03641e8842481b304140e282a3032210d4219802305e20f94101800709ae203c28d8093011a036405087f5021226fa06cc0d9020d0236011808d0db10bc621982a3020a07140258b5a854704140e2800906f202f43d88005075a135c19a832f0f360c6a0e2c2d5160d06460c880070a260f9408284d7082906462898c670a120f8c1ee80150096192c3db8371064e0d240f64105802606441f283e3020a02ec07d8352820b04142168513038a164428e41c583220f8c1f2850b00260e7405e8318820b0bc42198435038a06441ee83e307ca004c5af893d138e0ebc08282a30522243c40b42f1838a06441f183e50a16004c28983d716be24f41af80bd138e10642dc814f048e189c33682f1063a125a0e2c1c50866064456280bd07c60f94285801306332d7c15743098bce21620e2c19107c60f942858013038a014402580bd055f0b7c2dc41c5838a20343e48418838b071459784190092070440d41c596d2071448f419180260c64157842d03220c2407d80bb009a144c19284bb159628da192c2af0632004c05d80fb085a144c1a9820306490d4e0268047040a16e218cc51300260abc216831907ad0abe00982af017603ec1a98acb07f6004c15780fb01760d4c5658513174e143a1b7c52710fa156a1a9c2af03221eec0278352855f004c157836f06f224f41d483d686df0644157891300260dbc21383a1073e0ea4003439f80260644157891306de109c1d0843316b6244c21383a1086a144c444436f8a26136a157c1910026144c1cf836f02620b2c1cb8ba316d20abc51a8318873f004c289884d086a109c21988c10a1a0de41cf8a470f4e2d4c088854f04e523062df884d086a004c28983d716be22260a78b52909b144c26d80128323004c2898191085a0c644448203109a001c05d80fb06492276160873a89b71f4c18cc35f08290646009851309b60644444820316ba0e7c3d3804d01f62b2c18c48898a26064426d804707ae004a3ddc5130322291a3d3c513000e060c5b1827487431a1c268818708ce0e843dd8c5c8f3307040e289be8cf3263428745b9985a09d22b5c1c1038a105a26dc0130a2601445a9835f082a10d426d8aa50a1d136e028804f0a1a2e1c1cf8a82892f063440b4411987e1dba201c2c10e590f3e399896b07d50e8e0c0848908c10d4e1018009009a0b3418cc4db17a9048e09187848537267c3b841238e760b0463040e19566) (ReplayFast.packedGroup 6 0x1b404a800b085e0dd41fb801100160dd40e28860840f01b404a8011001610bc10383bd045602ec16b822914b215e427783228457002c0088001085e01b40e28bb0845302ec16b8a590af9081e1ba83a5074e02ec0e28007067210941b68938838b0dac191406d8002002c04a801106ea0144026857b13ce0f040e2820700da17b41b086e5013b041c04e4207838a279c1de804d00a202541ba833915b907160e280958002025437241b594f22e2a04ac1b5012a0804000800b054600442058311061a0f441e9800506ea29b41d782070faa08bc12781410eda1dd4393878110aa07ec11540958816002c1e883d3036a00142658011085e0dd417783c1165a0e5c1bf81dd0452162416884f70aee294c2838307060601c404a896284530bbc00582a3036a00241e883d3000a08a420583af00220c442658001085e1e2437e87130e4e1db43c087d90e710bbe1e883d3036a001420582ef00862e2a205c1b500020dd41fd86e485df002c1518011017a29e410282d504de0ce41b6834508160e6a0dac3d307a2002c00881b51082093e261842f0831081e16a86a0836b002c0da8010813b2c4c127809c836b192c0da41cd8d5a276c35541b590760534024400b836a002c1ba85150a9e19d41f184cd0f2e2dfc57f41b5801606d41e883d3000a13541ba83e30f5a1a440348382836b073400583750a2a153c33a83e3099a1e5c5bf81b4839b002c1e983d10a2a0f8c26681b48307294c591417b971a1c4a0b2c43f1685002e0c182070c7e002c206863e801700040088311061a073417785150942002c5d783750cde0f043da8ad3173224d43b7857d0f7623745ca832b02f605940a747b58a2a0dd41d687b501720e7449f80468f6b0dd41d6851515ba102444d80090f7623745db814e8cdf14541d28bad173224d44ac82d90aea035c0a982f50402087a0e6cbaf06ea0efc1d383a5039a19ba31fc0010e261dd410387b50f6e0dd40c183bf074a24d4103863f0a2a1eea3dbc0010e261dd44f383bf040e1ed65bd864f13b21c9a3d3c24511e902fe01a8047017d1dbe19c835d0f69081e3b780110a2a10a4103476f830600043ba876d0ede00043c0877b06ea14540e288b1095a135c5d880bb074e0ebc560888a8edf0dd41df8c1f0ede0e923ccc2d7017627fa294c529089a1f145b2476f974a2e643da4183830600441ba88e08cdb0c444f3425f87ba10a4629418380021dd445c877b0eda19b412f818300020dd453686e48cdf2f3446984a5113619e2336c183081b000456d418380021dd43b6877b117219b40c1825f875e0efc3c084a10a52002c206825f0df9060e000866d00220c340218b4d03062ebc4e2418387a60f4453c80b50cde00e40c181a716e919b6000876d0e261dd43bd88b90cda25545bd86550c3e278c37e84d9000222e400886bd886e1e22336c0010eea22e460f84d900021db43bd846b11720b543c08451000222e41e983d10cda0042228c5291036081405e817304de114413b86290cae216a336c66f0cda060c61b8b748d4307f41b9466d8a2a19b233ccbcd106a2c8a336c437029601241f284168c970f940244649949228ca321c58312a518fe2c186bc8307080c003818316e609b22ccc8d313c915b60d58c168ad302e42f6454f899a14542ba867507c6000459683bf17f20bbc2cc82d31579147e552841a89b70f742e1893507fe30c462a43f78a2a0f3e027881687530e743c5804682c7078c180816303590e761f2804686ab1df437f88670e750d4e0278c0c85df145426c8b070aea0b442cc42ad96e22e0c32885ab055a2d9446187c717e10ab63be87770d0a1dba151c5811169097e26c878884af1cb450f86f084530b5412b8048842b0e943d880d683cb012c05e83ad06aa10640a781e509f206ac63140d78a2a035a103c37503230f7455a867881af170c1f2804a812302ec2f640218eea1db4237878080231d24000c511000210cc4b48021073a144400887bb002200041ba8511086611042f680910172001426c8b07101a1062048c3750866081c1f280d716b9004600083750a2210cc28e857f088200841ce83d107a615a4597801100920f945ae8113082d00461ba84330d1623845b88011175e0e0c1cb8383075e23845b884330d1608bc3e9850b00e22544178844701221df439d8729056e189a048c2f90caa187c2f383cf15ce08a415b82ef15c20fca008c22f06ea0e041c283af077a01cc0f6832d14ae025c00886e680431444000843308821a2c1ba85bf004206440e28215009e135c46e8415029e142c3db804b088e05a405e809106520dfc038421586ea097c103c0151881064601083750b7e144400084330a3a0f441e9856d0ad22cbc0248205017a0dcc08acb4d0701022661d862680df24ac19c85ed006a2b5a000c51106ea00041f184cd01120f441e9806f157a1e6448c83a908c1022626683e30a2219d451384150f6a071c51a406f80020dd43d684cd07c614441e883d30d220a8c55e838700d20122010c3750f5a13341f185111306081434a4001873a14441ba800107ba109c287802101121eec2f687d300de106c0268315154902261e883d30fa50086288837500330f7428784270b7e2632000c08917260034044837514020084044800106ea16fc2ed811514f20062000c51b0016000425040198a22))))) (q (q (q (ReplayFast.packedGroup 6 0x196122801d086e2bc4032820a83bf052c0ef816e8417091400e891d06560ca408183470133054c5a48038811f023c0808098840f082c30241ed88762c7a051c08704862ca405141ab854216342a9418f9242051e12586e8822707f410f8a63010e06a401c40cf850a074c52182e6817f179c07340b18e3e2aac385409b8226141c285841a811b0f74215823f13f6141c3e9408989121a6c27b406f826a1002036c515114900c64bb873e805b0bc4396401785e21d1a008c9770e8d00060088031099a2464000801101b2005c03780310cea144426685750b0e07b43b982d9141e0ad41f1818f0866105c0a0806d16ce0e9c5d583330a1a0de40a4811102121184255803303562bac06c8ae707c61d5404680890e3a00b42f2824e811b1cec38c87330dde3004382406d863a29344d98460806302fc0008011011a0f7421380d903da2e0c03787730a22026c036832f016214343de80cf00620ebc3a98c15014a1cbc3aa871d07ba051c23682588063000400881ed00de1dcc0468427017e026c03680b10a1a0f7428887bd019e0cbc06c803108d2100408d812d0e5e2e0c0a38b6f154e2f4432a403180de0044000808d013601b4197872f000200440f6806f0ee6023421380bf013601b4058850d07ba14443de80cf01b22e0c01841c586ca13920a3c7290efa1b9c37f81fb056e0bc411a81d30e2a09e42f188090ba605043d040318eb21c743aa86f304fa2abc0188544819f0f740a4812702ca100408c834f033e129a036c51100d902fe03780110ee6026c0008011011a0f7421385110fa602c41bc814681630004008851103da023421384db07ba01bc1d283ad063a311c0588c130071026e288800101b20e7c2c387ba811b0044046897700020044288806f011a15d426181ed017e12b406c832f0e36026c2848379062a081a04dc01100de023405f83531315023604d84ad011a00442c280bf065e144400086db088e0bc45e3409b8022000404684330b0a02fc197804f03da03645c1851100de15f406781c5056a03cc284850d06f2105c0a08bfb0eaa08541d787530e3a22dc01a82b115d6026c1158bef13aa093a10acb710429093e61d897084570d643bb421597061d64574871c811b07b40088585017e0cbc000808d042a14241bc8315095a036438d8207908e081a114c63915d5085600080110b0a07b405f832f009e0364037871b0e5a085405285ec842b2dc412c874a840f1cb45b882ad0c660d543a2827d0a51023600880bf0a220004037857d01ee033c284850d06f20c5401189bf082a2fec28d8bf70fea0232067c511079d02fe06780110a22000406c801700de203c00380bf16b6142421987d2819f033c008800101b2005c45340bf800a17b456e8005017e0ce2067c0110a22000406c801700de262c2be858509ae2d6c0028007084a10cc63380cf042907b6008806f0afe1e6c4c5880f099a08a407981ed084e0f744a38b17182a294c2f441ed84520044037879b099a15fc407898b0f5e081c1e1856f03da2c6c0c7422980020044037857f101e1ebc28880d9002e00144208007084a01b45ad8433019e106c10ac50915b9081e2a885550ada2d9a0f3c111029d07960638af283bb15e4407889e838b145421b83f70a12225c3de41a1829e10620c7c0010e7d060e1f2878a820f1dec3e686fc81af0f7458140cf95a627da037c00107a20f4c00b8bc880db109c03640178002004403780170d06161c397851118421d5406786f3147a1c742bf875904fa0f8c26a818f03f6287c01685f2819f0f8c21a832480df01bc008858706e101be03784cb00221444610842d089d01be000806f0ea902764f1873281372b9c38c87050dde1ccc29b885c80df000400880d90ea61c7403780958e7e0bc436d406f8e5e1364288870904f201bc21383dd082e05040a5818f12461bca037c5110ea211ac39f872f0e1209e40c78a1d0db6111c379406d87ba1f4a008c0010ead002e2aa85990aa100060058001002210bc28a89a6802f071c513400180160a8c0088375085e025403680010af616240f28311061a035c0a981c5074a0eb41e08b2d03ce20fc10380cf05ee0c1a000c0010dca002c261809500da02741e08b2d077a00440f2837f002e002c217806f06d622142be85070306068427c406f812a01b404e83c1165a0ef400881e506fe005c005842f06ea0fdc1ba806f0bda0dfc1de8b2d0782041c44d88610136060c0ee831f09f1005e00081fd14c20b6c1498799043e04bc09480bd020e094c00a801701350796206806c813b01b404a8011001610bc4f3809d175e0dd400883a5126a0144186866e813b0dd40088095074a279c49a800b085e0852036c0950022002c21782a306ea01b4188830d013a15ec2c480d7038a0e941d683c1165a079c41f840912b2171a0e2c589173224d41b5883f09ea079c25440d780160b3c2e3409d8016130c0e2806d03ca0f0406b8baf0022025400083750a2a15f44ac8375110a01bc04e41e5812a0dd403683a5126a035c4428a4481af01b404a800b00020dd406b8b99099613241d680bb1761035e008806d061a002c04a842f01ae2cb411487c105aa002c1ba8515082a2cbc1f281e481af0254008806d001610bc1ba83a50f62035c49a42078ad221820e2c0010dc901b600584c30022279c1de83c1040e) (q (ReplayFast.packedGroup 6 0x1210bc20103fe085a0ddc4550829068e282841e831b141c4d3417d89760f8c24384f9067e117a09cc4c7098a001208bcb7105f20ecc058411387c627ba088c6df08461b42085c75d08461bd206fc109029d0346330892c811726cc23340678ab606ec2af403388ca11841ae8336805b22142bb835f0af1000e016803300060a5c1bb807f10ea04d4427838280670f4c36d402d81be15fc04580030b1616341e98297005a019c15a80330dd1022e001800901be15fc2c6810506ea0f0c3d88a791752183c0214067800600240fe82970ffe019c50c88ba80671b6c00481fd06ee01fc43a821f1176090401b81a903360a4c1c18323014a02dc1d782df00a20cdc23186e10dc614bc42f86610c0600cc1c786f4806724a436f400381be162c1e981fd052e042c54e80330006044410f80d10115044606f8003006603640858a9d0b1615fc2c683d303fa0a5c120811104462bac068c0d111a609cc0c48046822307f414b81a9153e04e4533827306460f3408780f3006a234c16f846700a20cda001c00302162a7424f848b052e07f401980d901be0f4c0688117034614641bd87b28007000c09680468067042c54e80330ff6021c00183fd071100ce019810b153a037c2c581fd052e044c088817d031a00e42528087031222ea0c6c0df07a60d3c1a58c1f031a007c1e8851b065905f606f8a9d0b1605f4252834f183e0e040c685090a0a0f4428d841a82fb13cc2488087153104460fe82970382044448788bb010e13ca089c0df0066042c54e858b0afe16340fe829714ce09cc079817d043e044c4dd834506ea0e945af82de82fb07f413980f314ae146c16f805116ee05f41ba832b137626a41c4417d87020e0c1a7841c8067042c54e80df0b1615fc2c683d303fa0a5c01b8033033e127c1d0811314ce09cc1e6801f0a3602ec60f82df062e0144620410b81be15fc0fe829707862904085884f02fa011a085c3cf0451037e14b855501be042c00083c3877e041206fc2970aa615541a883c303fa002406f86b3007227f40338b2481bf00cc06f88ba82170a5c2a9855506a20f0c0fe8a41033e213c01c822901be042c45d43d383fa0a5c121821f00f2087452880d901020f341e7c10b008f012c024804700090f360fe8297079d00b62c6802d07990f460fe8297043a087c3478a9f010e0f3e59f8a66831b07f414b8241167a24bc10f811300fe021c24889fd01820134079818d14cd0f362c686d687971f942fd8a2e878707f414b85530aaa1f7c3fd849f01aa18e40968116875b11e447943198e8611ac3a242dd91fe1d4201fc5310c09005621582dc800f10c44084005802a2ae45d88007000a0c6432f40078c8e005455c8bb10a4a2d6a002cbb10c8e2afc1d68243049616bc01f8a85002a2ae45d88007000a00bc33943ad802a2ae42f08bb0802b00545ad4215858208c40fb8214802b13745d88007000a00541d683c30a3631021e1c97717610eb63458bb0873f07b434043978066060458c43718b1e249a0d5c62f03560da6469822a86c32c5420d43558a0e14140438a0c85c30d34111863906fe0f2a130c2610bc2090c21688c70dd109862f0824301861b7c2ac85e10a7602541708527048608bc14c842d0a261f741aa854310aa09dc13086630bce1b841f184bb082e05041b0831f04590d8640585e114ae0904061842d0a260d840fe800900fe0ddc1b48385070622ec1a6803307990d864f8836084c3157c2ad894304c20ad425683e3118a1a7c34a43558c9e1f9441286d685c310b428987dd01860a642f08241012a0b841aa839706e20f940fe85590a26106c0888415095a0c8c13b836e872f0ddc1cb83e307e90e5e3a18741072e2264396439795ee19821b8c42d0a261f7406182990bc2090404a82e106aa319c4f8862d0c8a19dc2378a9086ab07f4293837507ea2d741aa86610ca2150c13b836913e221543224369922221d21aac37507ea0f8c293855f056a0b045e084490e6611441aa42e1885a144c3ee83690532030c21685130fba0b821b4c559063e149c41342e1934e0b821a9c9650f090a6621688c7075e0d4c2f082430dce0ebc04a83b305310d8620a84ef06550a662f082430dba0dd41c1838106c201fc14c893d174a2eba1b0c37503fe2d721aac1fd16ba19da1a9c58b12c10ce637482f10e990cbe178873e864709cc13680f3147d0c7e4d88bd7172d0c764a48784862b1d743b2846f0ebd0c3e16087308187144c41b842d061e04b406184eb0a390c3e21683dd0a26319c1008c2f144220da184cab112be28e2183c9ff159e09ba17bc3b307190bbe41282c10612198a16cc73d0e2e2a243c242d18a5e14c43af4251925e00e2056c2090c3e1c0412682510a260b443bf8423015a1634476878485a309643a642b186ee0fea156c47b08f90a8e08f842308f2273a12cc5911009094e4848758842b0a144eb416394a62d1209ec513115d04be0228542820303e4127408f80721fec46c408d803a09140ef81e9169e2b1c4208101011a06a40cd81a717ee058a046c01d00ca07a41228b4f158e0524046803917f6091403b808e811b00dc1b6813d061e0c9a032c12f00ca1e9c080801d048a027c0428437011a2b22097c215003a10dc1958369007204bc0f18ac6849f0f5400083d684570d441e54215848a0204105c1031239) (ReplayFast.packedGroup 6 0x4e125837512b60804000801309de123c1258b2d0026123424583df13ea01f404d81270292046422d8b8a80fb123c1258b2d06ea256c023807d0705092e36d848b0906004c1258001070a0e764bb886f0b290e160008b9a8497092c009800116b1092e1258756864b0c941834379888e1c1a19bcbfd008d09d64e4893b0e51004e13a801301b109d60098756844b0c2c13740138026256c05a848f06ea2cb41d586a908b60c2c11282748027256c05a8001091e29540098756817b02f4023430b8406121a183c8ef0009022e1f1867f01150ac6042862f04762d1458e884e8403020c1e0838281d70f1c4278493172205fc2288336812702141218023014621fc21580eb0562024c51182010626280c6048220856310ac121887f01d60ac40494017846a005a05fc0bf1331039e11a81f701cd05562aa83c90d65004629882ee801f0044183800f0efa1d1c3aa830b02aa1dac18bc193062215243fd808307110c2e1788710801f0044007853b0b2a0c1e124868b0e8d05560078755060e1df439b840d0df61dfc0fb8b2102aa09dc1848a730ec10c2608283bf1356020c5f1415583ee08dc08f88791012177c2ec86210f3a26640aa83f0860f0044007853b0b29039e08f80e6801f003c008430183ee26ba16ac51307c61334341806d0982102416a83cd049e0d6c3e8400f8002161c2bf8737001e1d843be83b30a561d5420686fb060219542da874705e21c441428c3510f201cc08d811f107a1daa180c8530a861c4413b824314a1005e14281f71105003e2bf877d0b0e1cdc39280010ec20ecc295801703f2214c32a865b0b6a179c2d183010ed62a8c1178697001d0c0600087610afe1df429585870e6e0ecc392801710a619542da8689081a1bea00bc0170e21083640a820c81cf039c14285dc853f0a7c18042df86ea2cb41c08383169a0c3420e42d9810a286a03fc07f008d06d628588a109b505a609c8418817302e4256841f086a144c28e8921048e14642068105000208143738595027200041ba830b01ea06d40b483af02290b4639e8717063a1e420dac64f0fca249437441698a7e150c512831d15de2e0205cc41f1242091c08284350a26147400081b505a205a405c841482d310640b4832b06d6165205cc0b900090b4635e81b5886a1e2420f84350a262484123822f020a146420683750002081437384150a16136c05c82df05a2176c18b83bd03690b461c08385075e01cc2f5830716fa2b9c32a864f0b6a1f9416c86df103a1b4c23783088173136c1f2850b020a2484123840d0dce14641ba820501720b4407d839d0b722b9c5d78381075e306a125c24b0d161cfa185c2d107510c0e000875a85a30de40278568834301440d0405f86160c0c076805e820b0004168810507ae146c38d83d70a3600044c0874c8a3700bc168851300020414102886f05e2111c18f8ae70ae22c144bd8a2d1039146628987e889df00ac36a44db87ca011a264c03511a62f321ebc2d10db50f0e28b874485a30b4460f42ab81ba069c10d82aa85a30b445d789aa80f701ec02342d1877e0dd41c08b4d017a16fc0234211884608441f5420585a200045c280d906ea212c2df83c3008e0dd400080bd040a1ec43548b5f07ae2bec2dc42d185a2132427784da8a0310d443544ef85a213242bf853509dd04f6125813c89df25dc3a244db8afe13664bb874089932534264877689af2cdc427849f149d0b4616887790a6a1d9a26ac1f705822022265c8b30f250da61b4800a899314d43b244c789a6135400244c18d0601b407d84bf805a093a254c55311920872038c071008d0e76410839c83070ddc0c18046881315dc07d857486c32d1c39185390ebd0d7e39a88990ebd0c16288858710310b4e169800485531be423786f6851b0d44529828c84570d8420a40b38166011a0cbc5550456154a0bbc2a908110206040817680f301e4023406f88763044281850700de12a4154819685c31b3c2e18a4a844b03ec127421d8aa216f42a9421785c2155a0ffc1ff042d01be24f806e837f0d7c12741978486065a034c225043a01a40ff804680c30c1418581bf00c112a621d808e87f30fe41c3435d94960d7423044a783120f7c1ff845114962992244c9831046121e102804688fb12fc260800488f707f4139445583f614044b844518a1211841ae8464868b11842338345066d113e2ba8577117e03ec002415b83a6108c0ad442b8486021404f442584921faa0a3c1470d15107e36d840d84962482205c27304da03cc16f440991a6154a1fdc4350a2625a21fbc73f11fa1b6a0e5c5110aea15e40e582d709ae0012146c26f051a035401c43f580fa011a1eac38107060c342f58b3b04dd0f4e0c48a8a808b0ecc02288f282cb0ddc0238509062205921e8c6e9079f12bc37043cd91120012045c3e3099a022c51341bb87c606ea1d0c2cd04d90dee26784d100090be6166800484530de402342178402011a0d1c0490eae144c21a82f8809308e4024804b069e0d4411481a30542085c10e42f98b1a1fc2128c4af0ef5068e024804b069e0d4411488910472011c0a4812507ca04640b584a108ae068c1c0416b886207a40b5422980fe0ddc1c34217824a011a025c23912ce054c12840498a16141c0ff820118ce10ac218820103fe141c286850b042e12842b9804b0092))) (q (ReplayFast.packedGroup 6 0x51c18c853b05be144c049802d095a0d7c00087790e7a0c0c345835905b208f4250829b137a15c405681790caa237a1afc14706320b7c0498205008a1d9c398858712ed0c660a383d70126081418c86f90e0200041af86f486330f3c18c8001028e0f5c1f083d108da1d4a1e8c31900020f3c16f814707ae0f540a3820506320004256891907a10f5610284cb05e20f521f0c14707ae14ec16f802d095a08141ac82f116e20f4426583d5808a1c2a1e8c0450eb90d66289835916010f3e18c814707ae081400083bb8dc211b402286dc8633051c171853b005a16544354147805a144c18c824b13420b7c1eb8093040a1de40a3829b0e0211ac21183010e2e0bc43744319895a246418c435991c20c44060810910890c663bb82df0a26081434586e7088e090c1ac42df805a0b7c18c874b07ae0b7c00082050e8a1d041afc46d00890c66289824a862b11b447842df81261d3216cc2490a45092e2bf851c8357214c485894a81270f5c2898559005a024c1e785230a3a09242ca417992ee1a2c17a851306ea16fc09d82df02f2053c20b850b07a9024e2ac83d1020a1564289802d0356265c25984af095a0814291840d045e090c37c89bd012607dc4cf887107ba0c520d5c02d02ef16344354093846e047c0e986c305c60d7c22486650cd20e6431b85a30502031a016c3e10866109c21a82d9095a0dfc21585110afe10243cd8421040a093c016805f8e8e1bc43a1831906021c1a016c5110afe0414001805f012606ac016405f80a214442bf800302ee21a401689630aaa154c125823d034a017a16cc2d907760f861f08433110d0f86219874485b310cc3a584270866108410287470e820f843a140a38486028c16c43e1876629da1ddc00106ff10cc3a6436f884e261a1abc4bb08c10d5629784af0d09088e06c85130acd04ae42782a7025504d61f0807e8257213c09a848d109e0dfc095421789ae07f41aa884f077e152409a8217044604ae095807e86ab07f41be8a9d0ff61274043835505b60fe4287427f84ee09fc1368016862f014402687d2862b050444a43098cba2652154c23f05b1095629d86a3004209545df85911015095629d86a304aa130c18e84ad00420814160855d062a0c5c51d82a9081a0c2218ac53b0d4609840104255861214ec01086a3062a095418e8591177e10b4289840d0a460aa41218a85062d0c5629d86a31016008212ac6a30a760084216851308d2161427a81cb002e095418b88310611072e2c2851303960d5c22742ad81b20dd42f6425584aa08241dd42558a7609541b7831c84ab09fc0fc82550a76000418a838b0caa0ab42d6436f86de14ec1d980b906290dbe351844304fe11a41b785cf095a2efc2c88a6a87771a8c21688c700550ede015801682d704940b5433d88ee11bc624433b8b22281a18bcc450e190c26370846f0dbd0afe217836b09e908462c484c3059e1efa0fac43103d216c427c40178e3a005c36a40b7884e272a00bc40d0dda07d438180b715ce08cc38d886f0e3208443948275002e125c5b68721053301cc106811b1079084638d886f0e3225dc2bf872b0422085618b897684230b0420686ed005e1c940e981f50e0608cc57386b10e422b841cc827705020c2438f89751132199433488710c6e168c0a180c683eb1b54066c40d01970bc404940c9928201fa05bc0b70e4a00bc39483b30e3e0004395871d06ea0a64381842d075e144c358851d0706164403982150e3102de15f872b019208441d8871f0e3a0edc39488d1016e152c18486d4816f144c15f872b019208441db872907621c7c08283e3016e1c6419e833b075e155c5e682770e060c7c06586ed03a628742f187210282109c20d40cb881a1b52064c71d0a260ee41da80c9019a032c394871f06ea02dc082871907c6143c0fa81ff063e1c0c11887f305d10afe000871f07661ca42bf83ba84230afc38c82110e5216341ddc9770e3508461dd82bf0e321c741d9871f06ea1c6c37684dd0e3a0ebc34589c1070608bc11e872115b201cc3818ae715c208421ddc2bf0e32091c345871a857f156426e851305c61c6c219851d0b2a1b54345822f05c6156420682f10dda1c0c573831f03a60afc38e840d0dda074c29d86b107760b9c13b82810612166c4ba878f028621c21ddc5f50be2179c3f2862b1132050c1dd42bf90ae17d42f382be8983042409b448f8876204a1b0c1ed1309058e0aa816314210ab6156836084eb1ca413a80010d390eee2d9860d077512360ff822286fb0df409680c0855b00045c240c78846074c42b80c703ca16cc15688a8890f01fc1c34475911a2652215c57f08e9107e060850e817f08c405f441d8ab224921ccc23109a9033e11b80ce81171334045403180621d5a1bbc229174908061ba820081d703ac1cc8228816f244c0824047816e011a03bc077008d01ae035804681830ddc02340098012030214fc239053d0fc6385897d0e3d0f5e00786e2879b0c2c28743a9816609ba1c2c89d0f0903b607680e285a7161c2888acd0aea15e426982d2866f219c396425788760c4400f8328849708f42c38060824f1a9436b409b84ae1c6a03ec69f008d004e03e801307be144c2138893013608f452f80468137004c03e85130136000424584830b2a00c204dc3df06ea1a7c19b407d80261d5c3a4831115b5) (q (ReplayFast.packedGroup 6 0x56634e85390ec904960c48046821b01342054109821200bc3a441098976163c217848514d60c0a06fc761005e1d8a034c2ff02de05c40a48b2680a7014c62d846080b71e7c009c6c700261aac20686a680b3142420d405782560e1c1898835091900f6099806880770a442838abb051a154a014c0b30071009e556812501810096086813a80271b1c0098027005200ec01e802501be312402b811b1896042402c84230d8a1adc01786cb067a25dc01786cb002608142c882610d6a05643564059804e00a401e80250076312c02c805b135a172c2e6861d0c6a29f4365802f0d8a00b423584e282130b4411788e681bf1adc02b842907ba054436385131232106c0e480de811f10a44bb835909d6064a02bc6c702121b2c01786c50026144c02b86ad004e00a401e80250076312c04786350c62187c3f289e30d82109c42f824b0d99042602b82d1002608143568027005200f4012803b189604240ac86b50a26016402d815d1892057c362802d09ca26944f1415f84b21ada0aec6bb138621120acc285046e065460e4109807a00ec014802508d20cf41ee89dc80af015c353408f804e00a401e80250076312c26e802d00b2016c27289e108d211ac21089b90d81015e36382430d161ada02ac3dd011d004e36380130d6e0bc4353401382be1b2c02c803d007600a4012805b004e015c3628013189211e421184e90d5a015c3628027005200ec01e80250026312408f86c70a26108c16f83e300b2015431a85cd12360572009c24902b2015c362810902be1b2c16f83e300b2016c0bc8401095a11a400986bf09ca18cc32888f282f3042416f83e3080206ec233415985be20bc08482df07c6193202bc05704920b7c1f18151022615ac0f3405789761ab40af86cb05be0f8c01e803b0052009401381cd189206340bc805702b2050408982498a261b1a02bc27700b2015c2e585a103b617dc35884a30c2e0ad414786b5046e0b920c6c2df031905e60138029007600f401282df039a312425d86ad02be1b2c1f18179028205642e5860303b61ac413987cb014a118440381bb016a145435f8b110725056608f805900aa056411b86b50d8e0924353417985be2042084c6ad05be054401e803b005200940138179189204ec084825710221b1212bc15f0d960b7c1f1805900b611e421186c70a26105c25684e30d2618d20e6c48304ad05e635681510cfa05e416f83e30d8e144c364841a82f30ff412b86c70a260f8c0a881790002098c23281cd06ea01845cf41cd879a25f4358417987c605e20afc15f0d820b7c0a886c7039a144c1f1848b07fe26d40018b9d05c1073624589b507c619f423084d101be144c47b415f85be1b1c289815f045e148a0afc6c70a260c6435a83090d8a108c0e6815f183a09dc175415f85be0f8c02c80550bea17dc2e6863702be1fbc4f042eb80061ac402c805700b60c7423484e90c76168c15b82ea863b000c358805700b6155c2a983af0afe02b415d83db0c322f2a0e6c2df0d8e144c18486c508460fa41f18151039a173431a88f913c10c665a086ba861300bc363430387c612ec242846108be13dc27a8089037a0cfc0f587a306e10b7e36382d188661ada14dca5b03a90a660808070809707fc02542638f0602b6374840d01590646289819084af0f8c1ab42498a4a1ada0edc52d12f1063e38b82310f061ba439e886f0e99010e114837700860eaa0aac1ff0a1d051e06e8b3302a903765f5855081b708a406e807081270f9c019406f977220b44a140618db60e7436d8147015a10ec037818f01260814030800f03b6199433486370b46036c39786f30e120b0411981d31051036e21d806f028e036c0c7c3df136a122c33e83ff02f30d7423240db828e0184056820503b61984301838d0e9d01860bc858d10920a44098849f0ff6036c03082490db505e603783b6828f01bc06c83b680df01bc36d40ad8e9a05e40a380ad0eb60f7c21d81770916204a0a3c179031e00bc3c281790e9a1ba40fb814682f30ce438b825702f200bc3c287010ee2047c1318205063a167c16842638e9a10cc28989a702f3144c19c80ad07c605e4287802b0616005a0bcc75b018214343a680ad07c60ce412b817912ee10cc289802b002e06240e3854b16722994186826282f3095c0bc874c84af1d34219851305b21ba2126c0f3001101f603e81890c2e0f4a0dbc7650e621bd423c81b683db0c2427341c784da0c8c20581c7082d051e292843b118e1cf40a3818f81861c5a0a3c43b118e051c21c83110eb5051e01782050eb6051c1d7866d06a5051e14282310532125a056c0ad0e2e051c3278205176905de0f68361031e2ffc2ca40ad828e195c31487790efe00b410280ad0d0a1dc2056c74d0a2630443ad80ad031d051e3ad80ad028e05dc3a6818f86c20e7c2ca824704ad05de3bc877f015a1e14236802d0ee20eb43b380b90e02108c1f5861b0c4a1f1a0a3c74d015a1d6c0a38361087607b416c8594828f1d6c3bc877f015a1e141028771075a21543b383af06ea29b443782d0815b1d6c1bf8779005a05dc0c7877f0e021cf405687170bde1dc43a6868b042a0932056c0cb0dd100b616f81470a7602b401681798b2a25da016c2df0ff200b2056c2df005a00040a3851307ae081422383ba805b051c016853b095a24645b8402d87ae) (ReplayFast.packedGroup 6 0x23c0bb40978e961b9c4db8513088e25a404b8758816f07040f340978e961b9c178894f0b0e161404b802d0821025e289819306221a0405b825f003e025c62383888033144c00c4117899a2462087c8d714fe18ca06bc3370de1020e04180d682030a840d1855681e3066c42740ef857607e453940e98a120e0a06fc34b1271035e122820a8103007411f80810551028607480f1014100f64b68101049e03bc05040238a2600f43ae81330dea004c06b876100461d942bf80df0e62043c3af802d0bde1c2c41986dc821f008c3b280130afe037c09982d481cf15fc10e87b90f51037e01182b10ec9008e00980230b0e144c4c886dc8147133418240238dba039c2fa80df02661bd439880d70ec200f43ae847901ce18d445481d30e82028c1ec80230a7a0bb4117868a81cf1d3c29d802302b2035c3b0803d0eba11e406f81330dea187c34983ed0e16046c0fe82430f0d028e39880d70ec200f43ae84790caa151c051402380461d3a051c2f10e15008e09986f5007a1d7439880d70ec2132c38580e70a76144c36e80a3010a090c011852303fe0c8450282210d1a0e2454f810f0fad039e06b8761007a1d7423c80df02661bd43af802d01ce1c2c08b873103de219c00b863303fa2a5412186dc822f004c07388a30e15042e2c385130f2a313c0ca830481cf035c016875f040a1d8401e875d08f2004c29d80df02661bd4289820913c606dc30d86210b0e189432b87cf022e2434561815f02e60b3c13b827f13220ebc138850d17d1037e01e813302161d8406bc01308821d02058c47903a606c2012c3e30799004e056874f004a2c444ba8003005e08140a38b41026600f4009884f0a9215340c08687039207c409d81ac804b02c428980250ec209643a040b1815a009406f876501621c2c398803d0eba04cc37a830f01cd02c601280df0eca09843b0402589ba0094058859509b102c601e875d004a1d9423c813302161bd406b870b033e2514058419f81ae1c2c056803d0eba00943b2813302161bd4289874112ee1a2c21982f505fa067c3af8b551765067e1f188e30455035e11e80d6804b077401240d78d161d02012c133015a1bd43988235007a1d7416089290ebe0f8c0e984dd0e9e035c4278493033e0b9c36e827701960fc41cb81810d0e0c8c0f880250359035e09980ad0dea1cc411a82c101ae067e54985f081af1cc409986f5015a00f43ae89290ebe0f8c0e984dd0e9e144c17386dd04ee155c5f1849101060e0c54c850d01820bc4219819f07e1004e06f803d0266042c37a875d09fe25d400182b10e161cc4187811f0466074c1cc82770502155c23483ed0c36188c30e879d0b4618cc0dc8012807b00f43a740c3858e277a01ec2b9007a1cc42c685910b0e05dc3a0403d8a2600f4385874108763044061801f13961d3a061c513007a1c2c4008740807b1d3c0618205057200f4056857f02b2109c1ef8513091203042538189037608b4266834481871d3c15c803d015a15fc3b28285018619542da8879023608c45448073107a1d02061c2b9007a02b42bf8765050a16143b0854303561e4412983df08d2123c3a0403d85c6144c2ac803d16221d9409986f5042a1d8418780c30e1602fe51d80bf0aba050425680d6842b00f42ac82e3057213742ca41338e82144c22386dc807b0ae41668215087a09040998741080e00f2166c51307ba109c47c870b0a260854171830f03ee08c454686630bce20e400a42158ab200bc3a08061016e085400f42b98a2626143a042b18ec6077628984250db906960fe82b8832f0144026824e8117160c2a9855501161fec1e487568117160c0ee851501161dd42aa855306a2000446984a5032e069442181bf0aee0b3c393858300021d8c1d782cd05621b92166c53512fe1c4a0eec51503b9022e2c1806d80da1a0c167889f06b6022a070c3dd01c10aae4c4863084f70214427854d04a308fc5a4422d899e119a0d6c557035a213a0f6c0510a3e143a0f2c22d0dae1b7436881410286287c0e9841704f612b40f281ec833f071c0c4819f0949027e042823f003a29b4595809e804f143401341838a0a060a08cc89910da18aa08ac2ab080903e63f08553078e1e8a06dc02d04a1024605d80db10a22954000830b13fe0b340488181021a069c52981150a06118407c8413023103e604880bb01b629540c0885100020c2c4ff82cd021a294c08a850308c212b407c83bf04ee03dc15a83af06ea01c403d80010dce2a5c3c14115861602441ba87aa81f302ec06d8851077e2954000830b13fe0b340488181021a09dc07b82b5075e0dd428980ad130601c403d86e70a4e209c2a140db81220c2c1ba80fb01f20dcc06d86ae81230dd4185804f012203ec1b980bb02290946128877485cb1e0442d876c81b702ec13789ff06662b2c06d8038808702f402142e1942a1bf201dc583059e00ea0bfc17f00710b7e1418520818f0f1c42787a3093e154a009c013018d039e00980e6817f004c05f42d1802612e214ec0130b6d09d60098c0a83a3004c0e84257802617fa125c01305390926009878e846f004c2d9421f802616720fdc0130b35073600985a88083004c02041c994ca0d0c049419581ea06fa0c6c1fb0e4d05e6233835b068905be21b83e3064905660ac827482bf095429f415d83fe2d8203cc079043d)))) (q (q (ReplayFast.packedGroup 6 0x25dc01980cb0db1013e019801501961b64001806b001200b40008023002600cc00a80cb040a04b412a82150c661b7c36886d711ae1b8a019c519081a002402780b900661b4a027c015086a060c0c8404d87ba0c2c11140338066004c00482050046095461388f28067103428080318afe02b4004802f005a08142ad866318521b4a00ac0d9004600243a980330e5e0134009802f00061d5438481f7046200c405682c102320504027801505ba145a00ac5130029013e0168bc700c21cfa018c04d002615fc018404d80661cbc004875301b2008c102853b009a013c129806b005a1d54236831509be195c39f83630c6e10cc43386f3180e1b6a035c42d098616143f181cb0c2205b427e81670831013e29d80330e5e002406c8023040a02b412988990cc2194404a88530e110136019872f009e1c24026827501590136035804d0de616141fb406b809e1c240fb80330e5e00243a987551216193c00482050c79013e02685190de50136289804d0e1209843aa84230e7e1d4460886da809b0544019872f00121d4c1028209009a11bc56f8ab70b6a19545a8404d80661cbc14281f7046a108429d80090ea6036410285130ea20f74026826304a6214c10686570cb6046c08e81570c6e168c200885705da0b9c23480ff056a0af409d802d038a1d52026c2c1147602fc516875480671cfc01985250db500ce474873f012a1c240fb86f300121d4c10285130eaa21743b487508013002406c80330026013c05180ad004614ac02680f71849013602780a3001200cc02788e900d601340a780d907c6008c1298513015a1cfc2198417095a0872035c0090e7e0f8c2898433060e0f8c0c3868703760c6a027c0330026002439780d9004614ac129804f13da1c22027c0090066004c06c8253004614ac0278277025d013e00480d90db6090c2898b0d03fa01e201fc4470e5900ce035800901b2039c00480d9004602b4298807103ee01ac01983e30d0e00fc330855b095a013a038c00900061c22035c06b01ba00cc24a84f300e2035418581c304e6115c027406b861616342bf849500d6115c191406b8066125427980710b1a15fc0358265075101c628580b280d7152427984950066144c0388187000a02bc18583cd04de01ac076404f8a26013a038c00901b20d12027ca35082900ce00480d90a26223c4c14009806601c4256807d06ea008c0608acb014a00240f380ad0a6227a2004c03300fa03045658375014a06e401180710026002406482d3015a14ac4f54009802601f41ba80230a5600cc0608acb014a06e40c48071095a144c0d280090af202b448b841c801300cc03e80c111c606240d28acb01a601c40048807099a1652004c03300fa0304565837514ca238c0698009009e292c28481c900e2144c1c482190436148c207816481932b2c47180d30325024e0a3854d109e060413840718066231406440338a2601c4133803307c6107a019c513130600cc167837516822c440568071004602941c986030cc23092019c07104d2144c4c1837507ce093401a803301e608b41a2817904ca20ac0f3811680e30ad42898133004601c4064898303120f4c0e48221012629940e0845106820cfc25681b116e60e6c05685310aca0dbc33185e70cd604fc0a08b1b0e0e07dc554815f044d088606483d303120f9c11081b1051e133c30b422181920f4c24a846904ee06241f3807102660ad4159822116e6134c0bc882b022f045c62642218026241c05641c98312294c0e441e78afe051a064c0c100fb144c01240718a2607f4038828b04b60f4c03580c880e304cc0118003002614ac28982b500e2142406083d3052a01f4256822d05ae02b42b280f7842a1982038c51303fa260c5ab81e7019201c407b8221045a09040c0825d1175090623d846314ba2982116c4c7147d088622e847b14c20d0c1a0838683270acc0c9421d8a6211d209fc21d186e2d2c09f421d87ce059210ac60305ed082e29883b30b4902ce22c80b304e5080e07e82c305d105ce0b9826c840300bc1d7813101ba1544234826312ee100c1e183d683e3005c3934135826a015a0f7c4b11779015e1c3805706260ff45e641c187ce2a6a00dc2370b4e006a0cfc581033d06fe2ab881f0302213a01dc58f05220b3c01d86710aee06fc42184ed1205031e2c180c70381079e0fe882283bb07fc3d641c18b060a920dcc8e3159603d40698008836f16043fb412584aa2a02014c187030204940028331005106c616582f8835b11fc0fd406580ca0206040809e8047008c3b1416584062f7a096c42907ba2c2428281650622097c2148845025a13043ed412d862203040968844835703041c08383061a0fd401c417d83d205f4025419f833e1fb20d1c5390ff9067e5998b308333130c20484bf0f5d06560ad85c91331064e0c488e30736024a0bbc461033213ea0b9c24d04e5057e11986ee82b3211c02f413b8b0a1fda091c02d10f6057a089c09707b5004e0098758808f011c1374097846e17f2009c0130dcd023e28988ea8027144c00984470e95004e4db85130a46090c04b878505b208bc009877d00561ca439d83850e2a07dc539876504020dd42df808f040a0bba047c113100e1a1c0a740138e2a07dc0478097070a1e1426e8627024604cc539801282670f8c28983750799023e3a58759012e) (q (ReplayFast.packedGroup 6 0x92410188650719016e07582630086016c33089cc80b703ac131803308e211cc02d85ab0c0614bc229838d02ea0ed4077839280b7180c25a805b076a03ca02dc52f096a0e4405580a900b503ce00480ef83f602ac12440ed81de07c2075c3e90042039c23485810f5e06dc0cb80fb000a023c00a40e7806600c4235802a81cb08d402240e188aa07c206ec1f9041d036614d81d881af00dc33c400f8382003a02bc37d00ad03562c180f880470eac01140d3874a008a067c3a7004502f605e8022819b0ef401140cb8782008a064c3c5004502d605a8022817702ec01140bf877e008a05cc335004502de1998022816708a401140b186ea008a057c53b00161e4a056c53b00160a22051c53b0016214a034c2fd00d101862958060813b11140be409b8a56085202bc12b00ad02661d0810c812b0a5c10b408d886e0232048c0370525023e26282be811708e404c407d87c60c6a03cc0eb0181000e001817a80e3000c170406f8006041a036c003011501ae00182e480c7000c036405f80060632010c00300410166001826a80a3000c5ec404f800629a2026c0031735011e001899c808b000c37e404380061ce201fc0030b2d00ce00187748063000c3bd402f8006164a016c0030e2500ae001876c8053000c3ab401f800612f41f1851512ae1d2200bc0030dc9005600187488003000c000802300161e044b7838c80270c2c023400f88c200a422f400b8006002c011852b0f01003600187808017000c00087810a4e098a004c5310725000e001873f000621cc00440038012003c00180170a26002c5508425015a004c162855f0cc2076c00680cd0e0d003643780088017002c36c80090006005c4bb868b0b0e08f4015400b8012091c04786d88013002c36b800b0012144c01f400b8006002c00a8ae7001e16b2005c00d0006005c00f826300020f5c011800b046209e415b80090bea181c32a807505be0b9c1c580130afe0fec09e86e1126e0ec40e8401f8016000c4c78016801f000c00b85390a6600ba005c0150012144c1bc86d28013003c004800d002a000c00b800100460f5c29c800b025a03942bf801316da08542f9809a8017000c00b8001004614e4006801507ae2b9c00587050dde1ccc119869910ba004c39a857f05a9002e00680150006005c00083d7004630ec018870d0dd600cc009857f05aa00b400583af003d00c600680150006005c00083d7004614e457382790062287c02180130766306a021c001004600540018ae7001a005c2bf82d500161be41d781a28063000c00b8001004614e400680150be6076c009857f05aa01c2004c00f0062004c2bf80e5001100c600780010062008a004c00f0002003400a80030afe002416a8368806300c439740338006005c15b80150a5a2db405840318006005c15b8539001a00541d987550e12033c379402f80460004131401f8e0a1c3438782ab1879003e0018017002a00aa006c00d0006005c00a802b081a02b40178013002a000c00b86d3001e25ca00cc0010045005600a86db065e005600a801f00320dd4289803107c60552018c001015a000c00b80b9020a2dc401680130b2a15844bb86610cca211c328863701ae2fd200fc0cd003d006606680150032007e09686d88033006400180cd003e058c2bf80ad063e1b8c36c8003002e240433186690b46179c00c83e3019a144c4008433024e04440f2401f8032000c00b80230a72033400986e30766007c1fd8bb90da2196c2d18aaf0dad007e01180130766000c00b853900de02b200cc0cd0046146436b86e10da21b6400a812d07ae1b7c00180170a721374235802d021d005601782610025003e0ed8660801312a4001c513006600642348003084e0f74070822a8007000c00c84690012081412a8013005e04142ab8553005a008c1d7857f08ea02b2001c033001e10cc0048019003e09540098421040a00bc001805e801f002400c801f04aa004c234801516720f1c2a8857f015a0814017802d0066000c424855b0cd2168c331861f180a09dc2898031001e148c027822f05820b9c1ca81d308d61be200fc01908d2000c019851307ba109c20081a701c204da00cc01f084e00541ee80030066144c00c80c100b2053436483130a3a148c0218b3b05ea29c2021c01f084e00542898003006600641ee80590d92147418980b701820384286804d00860024022857f1862317c0b94045838e2ce42ca4043803e109c019880b07ba144c20d8317029e03842758918803f007c022842d0066005400485130086008c1ba80910b7e018c0288005017a2d7c156405180a207b428580bd055d018e00a809102720dd42df842d0066144c12c859100d60684031406b802a0cec048842d0066078417982fb14e205a2022c21100d5010e00f802f0089007e00180330012081400f80430afe01c64bb81588087002400f8105004600b410280ad0ab61984301838d0012007c102802d015a156c33286370cc6000c01983af040204c4018800f1852300a00fc033002a0024102801300e210cc03c800106ea02b41ce85bf0246007c19483af008501e6011804580260024102804480e3000c0048033040a0562027c6ef013a1cd2001c003002600540fe8009040a013c085828b047a02b419d81b5005a088c0118061842a268a027c0150006013c00982610b2a) (ReplayFast.packedGroup 6 0x44148855717c6039c05c845b061606c45154011802200a2012c43102ed006e05a83d28023026400d80030022009401f8031003600440168043004a07c402785f300ea09e400c82b7143e0b9c0e781f1056e14e414e80e0809f006c008802d004a07c400c853912f100fe28a85810331009600d8011033e009428280c1002a00fc021802b006200b42668003118a0ad416b816f144e01140a0811f032900fe008802501821414284819f009e004400c8033001200ac00d802d0a6a0672012c01b0022005c016802503ee006401985350b5a181c185886300f6266c07440258a2a0092008c2630022006c01f8055016100fe00d8043002207c44e686630b6a015400d802d008607c413c80bf070601cc02d401184c6006c01f8043005a0044058403f807e098a034c55f0ab60ad425681be807f006c016804300d2004401f4069803600b4019852f05de010a01fc0bf028e00fc24285571672019605b802300bb01a405d847c80af10c40a4841880ab010c13180ed0059013e210878b00dd006e027801b02c6015c0218055007e005c02e807903b90176042805d011a20d202ec5590062112c015855708d200540ff809f03ae0114037811b03a60fbc311861d0ba2168c319815b10ae235c0a182d0809f006c0b18485002e024c42783c90a9a09ec1f184bb1632066c0ff804e8037025413184990062002401980570056010c02a8065109e0a9c00b808500ba011403781d303fe075c08d83ef0c4618742e885a30c66058442b81ef0035019604a82630932015c2648017010a00540ff806501ae00e204ac03300ae00ac02182c1012a19ec0184095806614bc02182c1012a0ebc05f884f113219843018a73002e0e3c02f8085014a024204ac01712c2025424d84f10a9613ac00a81ff14da06ac0eb850913a1025600b8093810a2f34046c0650029015e095837d00ae04d404a80870ff62f342ab831302290196186838880bb0a9c1284055802e0154032801480ab03940214035878e00d40588096806b01741e3803500aa00cc5f186430522013202ec3c7006e029c150823b010a040402e40558a6a1e941e3802d002a0c341c4807300ee01b413b829100aa031203bc03104c630cc42f40718172034a034c0b5119602f2029c4ad0026036a01ec1f508bd000e0018071002e014c0468029002a04b401e826300aa01da01ec055001a002c01681f7007a036c4bd88ac807b01540068031002e01c400a801d005a07dc0298003045e00a406e802b08f210dc0ef803d00c60ebc1d980b101c6033c050800480ab000c02980550f46155c0018053005203540c780bf0a620ebc018802d03ee29cc2d680a913020ad430381f110ee024a02ac037006a0054038843700aa005c00a80f100e2000c21b80ef0b06063c01a801d006201a45f180a9805a07dc01980a910bd03c600a8349069a005c038801d01e103be0388017002a00740778349069a03c621b832681df014c2a8407d81c602dc0c5802301a603d403e40eb817206c2009c68707c6070422f80b9016e06c40028b3b0025032625982488187030c06440e387c6133c075408d811a005206fc45f074602dc01c40c9919a0922029c01700e2000c11780ef00a607a400a801d088a2a3c0d4817080a7014c00a407d800a061403e4063801a002c571405380a6018c07784a1000601c400e802900da037c3d140638006014c064858300c50326077805300ef006401681f7006200ac005800d0b760eb2029c00300e203bc0c780530062038c29785330a6200cc0f884f30d72040c064807681c701c40c7802d03ee000c302866110be00cc27980830051014e00e802d03ee08bc00584a1086e0f8c30286610ab624042af84ad03e20ad4462805302e2078c255834b069e0cb203bc0b507a601dc07140ef80e2005c00a801d087e272c01440eb8172117a046c08d088a07a407584f8811b131404640eb86d60232073c0b50045037621f801d139503461638236818b03740f840ab802a04b40144009801200a2054c6630a5e16b2053c08500ad0026004802b013304b400a4021817a008a004c3e901ce008401487a507d2008401480eb08d2002404c8263017e155c019852f014e01cc131804303e20aec13b855f0cc616d400b808500b5029e05f80b10705026605f855701622ce404bc803002901ee1f2807a80b700b40018a8680130fa4010803301d611a402d8009014e06bc0028263005207c4019852f002e025c54e829703fa075c427819b0131029e13181f10a5e005c014826304ca025c54e829703fa075c0788a66812f010c177802c801300241f4802100b607c40758263008600cc297847308e211ac23480a9015603fc04b82c3043e180413183670b81025e02180ff04c6158c33086670c0618541ed8097014e0e3a055c4690152010c0fd82490586158c333861504ad02a602183af076a155c54e81fb04ee092416180fd0ac6000c2fc400981d6098c019847308e211ac05480ab0012180c06840ab84c612d4021852f0586092c0e683b501fe0e443018613022502a601980eb04c612d41f4802100b607c4021852f08e611c423580a501520ad416187ff049600b400185d5039a0ed407f8283018a0e34303860b0b6a168c10981b28153098c234855f0cc219a430185a30152266c54e40a9808600b400182df03f6))) (q (ReplayFast.packedGroup 5 0x28c0f8803308d20ecc005830b001d002e25d83e30d0e117c02285b100490016131802d0052002c009806f12fa07c40fb800500ee00ca002c00d005600c423c826301060044058830b002a1984328804f115609dc1d78005122a093c1bd80b90fa2008200ac30b00aa017403c82b500290046006802b006211e41d98010802b12b41f184a30182014c22d828d0041004e131802d00560034014808903e2004c0118033002a198c330861f0ca200d40354015805a011c131805d0052003404481f1005a004c011803300d20102005c02d00560074006803108f20b8c131800b0caa195c32780150c6e1f9403382a300d208dc2ea81f708f201ec2748365077201d2005c00d006211e4171807317ba02b40e681fb0b8a002c33186650c3e179c31b81f7119e175c02684e1120a0752026c4b301920514164822680170034018807317ba02b40fd800a803b098c016808903e20074023c64f03ee01b200ec02b005a00340148013004600cc03580470cc6198430f801d14f9011e006802b17ba00b40148013004600cc3c680ad00c60732011c0230c9e1f9402a8079056a0304105804680271374015800d08de004c1d9805b0c061824330865900ce0174056804d096d0226131897d0059008e45588f3075e008a041c14b09a20b2c0c38a2880c701a402080d10ac5002e00580c2802300440314077801601da000c011000101ae008806a80f7002c06c40678016019a03cc00b184901d60058ae280e7002c143407180161902036c00b0c7901a600588cc80cb002c412405d8016156a02dc00b07190156005855e805f0044017400d80220032027c00b0a81013624081ac804702c402e804701d6008a023c04700ba2cec1124047819a0192022c4f50b62117a007c4bb07c602c404780df001e070406580cf07ea0a6201fc46904aa0f8c25d846108be00ec21785b1146205da01dc461011213dc0de81ea802711a40098254806b0fcc00ec00b040d006e005844c802b04844e740138976004a005c00b00230044014803f002d004600a80110006011401680290036160c06387a50076011c015803100da07c408f89e304ee1f9a00dc0ab04c600a40168015008a0044015801d021201bc026801b0a62004414881f7060216b4234866300d100760158263005200cc01a801c80770044148803b00d900560148015006b1e940084015805202640088029002a098c03687a3006a005a00ac02b002a00cc00ec03110be19842d58354802b005421b801107c600a400b801d006a020c2798be7065500fe00882a102b9006e05f801a800b01c406780bb0009006e0088291007e2f8c00d80b2807f) (q (ReplayFast.packedGroup 4 0x3402081f104c6000c480809b0cc1000e0068003008207c413182c5000a241c13b8048800b11a400484bb0009000e0068003001200cc0238263005a010401181e9086207c4012890109f2198425680148003017c000401d816200ec02280cd0079000e00e809d0005012e04080028093057400140478092000a022ca6d000501065e18002807b054c001403b96c2000a01cca51000500de1458002806b08fc001402d8476000a013c003010a02c453680cb019a00e416d8129017a0242012c003004e0214012808b03e6040c329829e804b0d241a383808047000c01281e908620124025800301820db418684f9095a01840114025800605240b54023819a121a010c1ff0005001e00180b1000e201c04380cb14e9001e00184bb07c611840ff8057000e01fc0a586491365001600183e3000a118454f81ff1742021c0bf807e803b000c25d83e3009200f2002c0b107c600dc066807c8007000c01480990009006e1d785ce802b16ac00d400f897600ea000c0710c120002002c02b000a003c018800d0032004e1d680118c9e17ec000400f801a001400c83b3005a007c00481f700e900160158005001e010c131800d005a00c4057864f0fca0192007c005005e00340288043005a00a40078263000a0194021400f8cc219440ed806b009e) (ReplayFast.packedGroup 3 0x148099001a00040018019002600aa001c00500020034001802b075a026c3278661001a098c1d9830b125a0f2c01b8058800b00a40018027002d000e014800303e2098c02f82c514e5000e00681f104c602c40108017003a011400d8042800300c40148099002e00340008019003e002400888f28003003400182630002010c0178005000e0ecc57a846900120f8c005842f001d001e0138005801a07c4000802f0006098c021803f15d9000e00680350002098c025802f000600e402c8277120e11a4005800880070034000804b008607c413e80030cc21944092838b000d000e1318043139a07c2000c0410002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471271 : (runProg 6 (evenMask 217) (s2471271,get4 s2471271 0) p2471271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h33 h35 h43 h44 h48 h58 h64 h91 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u47 := (R u44 (R u43 (R u35 Z2175 35) 43) 44)
  have u11 := (R u44 (R u43 (R u35 Z2179 35) 43) 44)
  have u108 := (R u44 Z2223 44)
  have u42 := (R u48 (R u44 (R u43 Z2224 43) 44) 48)
  have u60 := (R u48 (R u44 (R u43 Z2229 43) 44) 48)
  have u12 := (R u48 (R u44 (R u43 Z2230 43) 44) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471271 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1252 121),(R Z2589 u122 122),Z3696⟩,⟨Z459,Z1492,Z2771,Z3932⟩,⟨Z771,Z1634,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59),Z4047⟩,⟨Z1039,(R (R Z2164 u108 108) u122 122),Z3292,(R Z4165 u60 60)⟩⟩,⟨⟨Z189,(R Z1319 u122 122),Z2647,Z3780⟩,⟨(R Z578 u108 108),Z1520,Z2800,(R Z3974 u60 60)⟩,⟨Z863,Z1841,(R (R Z3101 u108 108) u122 122),Z4083⟩,⟨(R u70 Z1095 70),Z2317,Z3335,(R u70 Z1095 70)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z1416,Z2690,Z3837⟩,⟨(R Z628 u69 69),(R u27 Z1541 27),Z2836,Z4001⟩,⟨Z898,(R u70 Z1938 70),(R (R Z3180 u58 58) u64 64),(R Z4104 u36 36)⟩,⟨(R u71 Z1148 71),Z2362,Z3488,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1460,(R Z2748 u125 125),Z3882⟩,⟨(R u70 Z679 70),(R Z1586 u91 91),(R Z2881 u64 64),(R Z4027 u12 12)⟩,⟨Z977,(R Z2005 u99 99),(R (R Z3235 u47 47) u64 64),Z4136⟩,⟨Z1198,(R u121 Z2523 121),Z3570,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1269,(R u115 Z2621 115),Z3739⟩,⟨Z468,Z1500,Z2783,Z3942⟩,⟨(R u65 Z821 65),Z1638,(R u121 Z2942 121),(R Z4052 u42 42)⟩,⟨Z1048,(R (R Z2169 u108 108) u122 122),Z3299,Z1048⟩⟩,⟨⟨(R u6 Z257 6),(R (R u27 (R Z1345 u11 11) 27) u59 59),(R u115 Z2676 115),Z3806⟩,⟨Z590,Z1526,Z2804,(R Z3980 u12 12)⟩,⟨Z876,(R (R Z1849 u99 99) u108 108),(R u57 Z3110 57),Z4088⟩,⟨(R u70 Z1102 70),(R Z2326 u125 125),Z3372,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z309 71),Z1420,Z2699,Z3861⟩,⟨(R u6 Z648 6),(R u27 Z1553 27),Z2840,(R Z4010 u60 60)⟩,⟨(R u115 Z928 115),(R u70 Z1946 70),Z3198,(R (R Z4110 u36 36) u60 60)⟩,⟨(R u71 Z1155 71),Z2374,Z3508,(R u71 Z1155 71)⟩⟩,⟨⟨(R u65 Z402 65),Z1468,Z2753,Z3886⟩,⟨(R u71 Z714 71),(R Z1610 u64 64),(R Z2885 u64 64),(R Z4031 u12 12)⟩,⟨Z985,Z2038,Z3245,Z4148⟩,⟨Z1207,Z2541,Z3579,Z1207⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1293 u58 58),(R u115 Z2629 115),Z3758⟩,⟨(R (R Z525 u91 91) u107 107),Z1511,Z2787,Z3952⟩,⟨(R u65 Z830 65),Z1733,(R u121 Z3026 121),Z4059⟩,⟨(R Z1056 u69 69),(R (R Z2300 u37 37) u47 47),Z3308,(R Z1056 u69 69)⟩⟩,⟨⟨(R u70 Z276 70),(R u27 Z1376 27),(R u115 Z2680 115),Z3826⟩,⟨Z610,Z1531,Z2810,Z3987⟩,⟨Z884,Z1881,(R u57 Z3117 57),Z4093⟩,⟨(R u7 Z1116 7),(R u48 Z2331 48),Z3378,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1425 u91 91),(R (R Z2725 u37 37) u49 49),Z3874⟩,⟨(R u70 Z664 70),Z1569,(R u115 Z2845 115),(R Z4015 u12 12)⟩,⟨Z951,(R u70 Z1951 70),(R (R Z3205 u122 122) u125 125),(R Z4116 u42 42)⟩,⟨Z1178,Z2422,Z3515,Z1178⟩⟩,⟨⟨Z417,(R Z1478 u125 125),Z2759,Z3908⟩,⟨(R u71 Z723 71),Z1617,Z2896,(R Z4036 u36 36)⟩,⟨Z1003,(R Z2061 u112 112),Z3256,Z4152⟩,⟨Z1214,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3614,Z1214⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1307,(R u115 (R Z2643 u99 99) 115),Z3764⟩,⟨Z574,Z1516,Z2793,Z3962⟩,⟨Z840,(R Z1743 u97 97),Z3085,Z4077⟩,⟨(R u70 Z1086 70),Z2307,(R Z3316 u112 112),(R u70 Z1086 70)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1412,Z2684,Z3830⟩,⟨Z619,Z1537,(R (R Z2832 u39 39) u51 51),(R Z3992 u36 36)⟩,⟨Z894,(R (R Z1901 u69 69) u97 97),(R u57 Z3124 57),(R Z4099 u60 60)⟩,⟨(R u7 Z1129 7),(R u48 Z2345 48),Z3390,(R u7 Z1129 7)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1451,Z2733,Z3878⟩,⟨(R u70 Z673 70),(R Z1581 u91 91),(R u115 Z2850 115),(R (R Z4020 u12 12) u36 36)⟩,⟨Z972,(R u71 Z1994 71),Z3211,(R Z4121 u42 42)⟩,⟨Z1189,(R u48 Z2450 48),Z3563,Z1189⟩⟩,⟨⟨Z450,Z1482,Z2764,(R Z3918 u42 42)⟩,⟨(R u71 Z730 71),Z1622,Z2908,Z4043⟩,⟨Z1032,(R u121 Z2109 121),(R Z3260 u125 125),Z4161⟩,⟨(R u57 Z1223 57),Z2577,Z3619,(R u57 Z1223 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1260 121),(R Z2591 u122 122),Z3733⟩,⟨Z460,Z1493,Z2780,(R Z3934 u60 60)⟩,⟨Z777,Z1635,(R u121 Z2936 121),Z4049⟩,⟨Z1041,(R (R Z2166 u108 108) u122 122),Z3294,(R Z4166 u60 60)⟩⟩,⟨⟨Z190,(R Z1320 u122 122),Z2660,Z3783⟩,⟨(R Z579 u108 108),Z1522,Z2801,Z3976⟩,⟨(R (R Z868 u2 2) u17 17),(R (R Z1846 u99 99) u108 108),(R (R Z3102 u108 108) u122 122),Z4085⟩,⟨(R u70 Z1097 70),Z2320,Z3339,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 Z301 71),Z1417,Z2691,Z3840⟩,⟨(R u6 Z635 6),Z1544,(R u115 Z2837 115),Z4005⟩,⟨(R u27 Z903 27),(R u70 Z1940 70),(R (R Z3181 u58 58) u64 64),(R Z4106 u36 36)⟩,⟨(R u71 Z1150 71),Z2363,Z3491,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1462,(R Z2750 u125 125),Z3883⟩,⟨Z682,Z1587,Z2882,(R Z4028 u12 12)⟩,⟨Z979,Z2011,(R (R (R Z3236 u47 47) u59 59) u64 64),(R Z4137 u60 60)⟩,⟨Z1200,(R u121 (R u115 Z2525 115) 121),Z3572,Z1200⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z1274,(R u115 Z2624 115),Z3741⟩,⟨Z469,Z1508,Z2784,(R Z3944 u12 12)⟩,⟨(R u65 Z824 65),Z1639,(R u121 Z2943 121),Z4054⟩,⟨(R Z1051 u69 69),Z2276,Z3301,(R Z1051 u69 69)⟩⟩,⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),(R (R u27 (R Z1346 u11 11) 27) u59 59),(R u115 Z2677 115),Z3820⟩,⟨Z596,Z1528,Z2805,Z3981⟩,⟨Z878,(R (R Z1850 u99 99) u108 108),(R u57 Z3111 57),Z4089⟩,⟨(R u70 Z1103 70),(R Z2327 u125 125),Z3373,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z310 71),Z1421,Z2700,Z3866⟩,⟨(R u6 Z651 6),Z1562,Z2841,Z4011⟩,⟨(R u115 Z931 115),(R u70 Z1947 70),Z3199,(R Z4111 u36 36)⟩,⟨(R u71 Z1156 71),(R Z2377 u112 112),Z3509,(R u71 Z1156 71)⟩⟩,⟨⟨(R u65 Z403 65),Z1471,Z2754,Z3902⟩,⟨(R u71 Z717 71),(R Z1612 u64 64),Z2887,Z4032⟩,⟨Z999,Z2043,Z3246,Z4149⟩,⟨Z1210,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3589,Z1210⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1295 u58 58),(R u115 Z2638 115),Z3759⟩,⟨(R (R Z526 u91 91) u107 107),Z1512,Z2788,Z3954⟩,⟨(R u65 Z832 65),Z1736,(R u121 (R u115 Z3027 115) 121),(R Z4060 u60 60)⟩,⟨(R u6 Z1063 6),(R (R (R Z2302 u37 37) u41 41) u47 47),(R Z3313 u112 112),(R u6 Z1063 6)⟩⟩,⟨⟨(R u70 Z277 70),(R u27 Z1377 27),(R u115 Z2681 115),Z3827⟩,⟨Z612,Z1533,Z2815,Z3988⟩,⟨Z886,Z1886,(R u57 Z3118 57),Z4095⟩,⟨(R u7 Z1118 7),(R u48 Z2332 48),Z3382,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1426 u91 91),(R (R Z2726 u37 37) u49 49),Z3875⟩,⟨(R u70 Z667 70),Z1570,Z2846,(R Z4016 u12 12)⟩,⟨Z952,Z1952,(R (R Z3206 u122 122) u125 125),(R Z4118 u42 42)⟩,⟨Z1181,Z2424,Z3524,Z1181⟩⟩,⟨⟨Z421,(R Z1479 u125 125),Z2760,Z3912⟩,⟨(R u71 Z726 71),Z1618,Z2899,(R Z4037 u42 42)⟩,⟨Z1004,(R Z2062 u112 112),Z3257,Z4158⟩,⟨Z1215,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3615,Z1215⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u12 12) u36 36),Z1312,(R u115 (R Z2644 u99 99) 115),Z3775⟩,⟨(R Z575 u108 108),Z1517,Z2794,Z3966⟩,⟨Z845,(R Z1744 u97 97),Z3096,(R Z4078 u36 36)⟩,⟨(R u70 Z1089 70),Z2309,Z3320,(R u70 Z1089 70)⟩⟩,⟨⟨(R u7 Z285 7),Z1413,Z2687,Z3832⟩,⟨Z622,Z1538,(R u115 Z2833 115),(R Z3993 u42 42)⟩,⟨Z895,Z1905,Z3158,Z4100⟩,⟨(R u7 Z1130 7),(R Z2354 u42 42),Z3415,(R u7 Z1130 7)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1455,Z2736,Z3879⟩,⟨(R u70 Z674 70),(R Z1582 u91 91),Z2856,(R (R Z4021 u12 12) u42 42)⟩,⟨Z973,(R u71 Z1999 71),(R (R (R Z3232 u47 47) u59 59) u64 64),(R Z4122 u42 42)⟩,⟨Z1191,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3564,Z1191⟩⟩,⟨⟨Z451,Z1483,Z2765,Z3922⟩,⟨(R u71 Z732 71),Z1624,Z2909,Z4044⟩,⟨Z1034,(R (R Z2112 u97 97) u107 107),(R Z3261 u125 125),(R Z4162 u60 60)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2583,Z3620,(R u57 (R u27 Z1229 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z1261 121),(R Z2592 u122 122),Z3735⟩,⟨Z463,Z1494,Z2781,Z3936⟩,⟨(R Z787 u112 112),Z1636,(R u121 Z2937 121),Z4050⟩,⟨Z1043,(R (R Z2167 u108 108) u122 122),Z3295,Z4167⟩⟩,⟨⟨(R u6 Z255 6),(R Z1321 u122 122),(R u115 Z2674 115),Z3801⟩,⟨Z580,Z1523,Z2802,Z3978⟩,⟨Z873,(R (R Z1847 u99 99) u108 108),(R (R Z3104 u108 108) u122 122),Z4086⟩,⟨(R u70 Z1099 70),(R Z2323 u125 125),Z3341,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 Z303 71),Z1418,Z2692,Z3841⟩,⟨(R u6 Z638 6),(R u27 Z1547 27),(R u115 Z2838 115),Z4007⟩,⟨(R (R (R Z921 u3 3) u17 17) u51 51),(R u70 Z1941 70),(R Z3182 u64 64),(R Z4108 u36 36)⟩,⟨(R u71 Z1152 71),Z2365,Z3498,(R u71 Z1152 71)⟩⟩,⟨⟨(R u65 Z396 65),Z1465,(R Z2751 u125 125),Z3884⟩,⟨(R u7 Z688 7),Z1608,(R Z2883 u64 64),(R (R Z4029 u12 12) u60 60)⟩,⟨Z980,(R u48 Z2025 48),(R (R Z3237 u47 47) u59 59),Z4138⟩,⟨Z1202,(R u121 (R u115 Z2529 115) 121),Z3574,Z1202⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1291 u58 58),(R u115 Z2625 115),Z3742⟩,⟨Z472,Z1509,Z2785,Z3946⟩,⟨(R u65 Z826 65),Z1730,(R u121 Z2944 121),Z4056⟩,⟨(R Z1053 u69 69),(R (R (R Z2297 u37 37) u41 41) u47 47),Z3303,(R Z1053 u69 69)⟩⟩,⟨⟨(R u70 Z271 70),(R (R u27 (R Z1347 u11 11) 27) u59 59),(R u115 Z2678 115),Z3823⟩,⟨(R (R Z602 u5 5) u9 9),Z1529,Z2806,Z3983⟩,⟨Z880,(R Z1851 u108 108),(R u57 Z3112 57),(R Z4090 u36 36)⟩,⟨Z1105,(R Z2328 u125 125),Z3375,Z1105⟩⟩,⟨⟨(R u71 Z311 71),(R Z1422 u91 91),(R (R Z2721 u37 37) u49 49),Z3868⟩,⟨(R u6 Z653 6),Z1563,(R u115 Z2843 115),Z4013⟩,⟨(R u115 Z937 115),(R u70 Z1949 70),Z3200,(R Z4112 u36 36)⟩,⟨Z1158,(R Z2379 u112 112),Z3510,Z1158⟩⟩,⟨⟨(R u65 Z405 65),(R Z1476 u125 125),Z2755,(R Z3904 u12 12)⟩,⟨(R u71 Z720 71),(R Z1613 u64 64),Z2889,Z4034⟩,⟨Z1001,Z2049,Z3247,(R Z4150 u60 60)⟩,⟨Z1212,(R (R Z2563 u49 49) u58 58),Z3591,Z1212⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1298,(R u115 (R Z2641 u99 99) 115),Z3762⟩,⟨Z559,Z1513,Z2790,(R Z3956 u36 36)⟩,⟨(R u65 Z835 65),(R Z1741 u97 97),(R u121 (R u115 Z3036 115) 121),Z4061⟩,⟨(R u6 Z1069 6),Z2304,(R Z3314 u112 112),(R u6 Z1069 6)⟩⟩,⟨⟨(R u70 Z278 70),(R u27 Z1380 27),(R u115 Z2682 115),Z3828⟩,⟨Z616,Z1534,Z2821,Z3989⟩,⟨Z889,Z1892,(R u57 Z3122 57),Z4097⟩,⟨(R u7 Z1120 7),(R u48 Z2333 48),Z3384,(R u7 Z1120 7)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1428,Z2729,Z3876⟩,⟨(R u70 Z668 70),Z1575,Z2847,(R Z4018 u12 12)⟩,⟨Z958,(R u71 Z1988 71),(R (R Z3207 u122 122) u125 125),(R Z4119 u42 42)⟩,⟨Z1184,(R (R Z2430 u107 107) u112 112),Z3545,Z1184⟩⟩,⟨⟨(R (R (R (R Z443 u2 2) u9 9) u12 12) u42 42),(R Z1480 u125 125),Z2761,Z3914⟩,⟨(R u71 Z727 71),Z1620,Z2906,Z4039⟩,⟨Z1019,(R u121 Z2096 121),(R Z3258 u125 125),(R Z4159 u60 60)⟩,⟨Z1216,Z2570,Z3616,Z1216⟩⟩⟩,⟨⟨⟨Z187,(R Z1317 u122 122),(R u115 (R Z2645 u99 99) 115),Z3776⟩,⟨(R Z576 u108 108),Z1518,Z2796,Z3970⟩,⟨Z856,Z1837,(R (R Z3099 u108 108) u122 122),(R Z4079 u42 42)⟩,⟨(R u70 Z1091 70),Z2311,Z3328,(R u70 Z1091 70)⟩⟩,⟨⟨(R u7 Z286 7),Z1414,Z2688,Z3833⟩,⟨Z625,(R u27 Z1539 27),Z2834,(R Z3994 u42 42)⟩,⟨Z896,(R u6 Z1925 6),Z3168,Z4101⟩,⟨(R u71 Z1139 71),Z2360,Z3445,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1456,Z2745,Z3880⟩,⟨(R u70 Z676 70),(R Z1583 u91 91),Z2859,(R Z4023 u12 12)⟩,⟨Z974,(R u71 Z2000 71),(R (R Z3233 u59 59) u64 64),Z4133⟩,⟨Z1193,(R u121 (R u115 Z2516 115) 121),Z3566,Z1193⟩⟩,⟨⟨Z454,Z1485,Z2766,Z3926⟩,⟨(R u48 Z749 48),Z1626,Z2910,(R Z4045 u60 60)⟩,⟨Z1035,Z2150,(R Z3263 u125 125),Z4163⟩,⟨(R u121 Z1249 121),Z2586,Z3689,(R u121 Z1249 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1263 u91 91),(R Z2593 u122 122),Z3737⟩,⟨Z466,Z1499,Z2782,Z3938⟩,⟨(R Z789 u112 112),Z1637,(R u121 Z2938 121),(R Z4051 u36 36)⟩,⟨Z1045,(R Z2168 u122 122),Z3297,Z1045⟩⟩,⟨⟨(R u6 Z256 6),(R (R u27 Z1344 27) u59 59),(R u115 Z2675 115),Z3803⟩,⟨Z584,Z1525,Z2803,(R Z3979 u12 12)⟩,⟨Z875,(R Z1848 u99 99),(R u57 Z3106 57),(R Z4087 u60 60)⟩,⟨(R u70 Z1100 70),(R Z2325 u125 125),Z3351,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z308 71),Z1419,Z2693,Z3854⟩,⟨(R u6 Z647 6),(R u27 Z1552 27),(R u115 Z2839 115),(R Z4009 u60 60)⟩,⟨Z925,(R u70 Z1944 70),(R (R Z3184 u58 58) u64 64),(R Z4109 u36 36)⟩,⟨(R u71 Z1153 71),Z2372,Z3501,(R u71 Z1153 71)⟩⟩,⟨⟨(R u65 Z399 65),Z1466,(R Z2752 u125 125),Z3885⟩,⟨(R u7 Z694 7),(R Z1609 u64 64),(R Z2884 u64 64),(R Z4030 u12 12)⟩,⟨Z982,(R (R Z2034 u36 36) u39 39),Z3244,Z4139⟩,⟨Z1204,(R u121 Z2532 121),Z3575,Z1204⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z1292 u58 58),(R u115 Z2627 115),Z3756⟩,⟨Z501,Z1510,Z2786,Z3948⟩,⟨(R u65 Z828 65),Z1731,(R (R (R u121 Z2945 121) u122 122) u125 125),Z4058⟩,⟨(R Z1055 u69 69),(R (R Z2299 u41 41) u47 47),Z3305,(R Z1055 u69 69)⟩⟩,⟨⟨(R u70 Z274 70),Z1375,(R u115 Z2679 115),Z3825⟩,⟨Z609,Z1530,Z2808,Z3984⟩,⟨Z882,Z1880,(R u57 Z3116 57),(R Z4091 u42 42)⟩,⟨Z1110,Z2329,Z3376,Z1110⟩⟩,⟨⟨(R u71 Z312 71),(R Z1423 u91 91),(R Z2722 u49 49),Z3873⟩,⟨(R u70 Z661 70),Z1564,(R u115 Z2844 115),Z4014⟩,⟨(R Z945 u91 91),(R u70 Z1950 70),Z3204,(R Z4114 u42 42)⟩,⟨Z1172,(R Z2381 u112 112),Z3512,Z1172⟩⟩,⟨⟨(R u65 Z411 65),(R Z1477 u125 125),Z2758,Z3906⟩,⟨(R u71 Z721 71),Z1614,Z2893,Z4035⟩,⟨Z1002,(R Z2059 u112 112),Z3255,Z4151⟩,⟨Z1213,(R (R Z2564 u34 34) u49 49),Z3596,Z1213⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1301,(R u115 Z2642 115),Z3763⟩,⟨Z567,Z1514,Z2792,(R Z3958 u42 42)⟩,⟨(R u65 Z837 65),(R Z1742 u97 97),Z3083,Z4062⟩,⟨(R u6 Z1073 6),Z2306,(R Z3315 u112 112),(R u6 Z1073 6)⟩⟩,⟨⟨(R u70 Z279 70),Z1386,(R u115 Z2683 115),Z3829⟩,⟨Z618,(R u27 Z1535 27),(R (R Z2829 u39 39) u51 51),(R Z3991 u36 36)⟩,⟨Z892,(R (R Z1900 u69 69) u97 97),(R u57 Z3123 57),Z4098⟩,⟨(R u7 Z1127 7),(R u48 Z2343 48),Z3385,(R u7 Z1127 7)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1450,Z2730,Z3877⟩,⟨(R u70 Z670 70),Z1576,(R u115 Z2849 115),(R Z4019 u12 12)⟩,⟨Z964,(R u71 Z1993 71),(R (R Z3209 u122 122) u125 125),(R (R Z4120 u42 42) u60 60)⟩,⟨Z1186,(R (R Z2433 u107 107) u112 112),Z3546,Z1186⟩⟩,⟨⟨Z448,Z1481,Z2762,(R Z3916 u36 36)⟩,⟨(R u71 Z729 71),Z1621,Z2907,Z4041⟩,⟨(R (R Z1027 u5 5) u17 17),(R u121 Z2100 121),(R Z3259 u125 125),Z4160⟩,⟨(R u57 (R u27 Z1220 27) 57),Z2573,Z3617,(R u57 (R u27 Z1220 27) 57)⟩⟩⟩,⟨⟨⟨Z188,(R Z1318 u122 122),(R u115 (R Z2646 u99 99) 115),Z3778⟩,⟨(R Z577 u108 108),Z1519,Z2797,Z3972⟩,⟨Z860,Z1838,(R Z3100 u122 122),Z4081⟩,⟨(R u70 Z1093 70),Z2315,Z3333,(R u70 Z1093 70)⟩⟩,⟨⟨(R u7 Z295 7),Z1415,Z2689,Z3835⟩,⟨(R Z627 u69 69),(R u27 Z1540 27),Z2835,Z3997⟩,⟨Z897,(R u70 Z1935 70),(R (R Z3179 u58 58) u64 64),(R (R Z4102 u36 36) u42 42)⟩,⟨(R u71 Z1144 71),Z2361,Z3446,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1457,(R Z2747 u125 125),Z3881⟩,⟨(R u70 Z677 70),(R Z1585 u91 91),(R Z2880 u64 64),(R Z4025 u12 12)⟩,⟨Z976,(R u71 Z2004 71),(R (R (R Z3234 u47 47) u59 59) u64 64),Z4135⟩,⟨Z1194,(R u121 Z2519 121),Z3568,Z1194⟩⟩,⟨⟨Z457,Z1488,Z2770,Z3930⟩,⟨(R u48 Z755 48),Z1628,(R u57 Z2925 57),Z4046⟩,⟨Z1037,Z2161,Z3291,Z4164⟩,⟨(R u121 Z1251 121),(R Z2588 u122 122),Z3690,(R u121 Z1251 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471271 ok2471271)
