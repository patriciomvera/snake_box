import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473779) (lf 286739) (lf 286739)) (lf 7449485359) (lf 1728707) (lf 13577312605488510795824)) (node (node (lf 1252030385236402194) (lf 128655075131446) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 11437512784544503578646) (lf 6241869853) (lf 68726792364093)) (node (lf 6375596055) (lf 139650795946142) (lf 59930162520101) (lf 3195149)) (node (lf 100616656707747) (lf 1053955576194228418) (lf 68726792478821) (lf 3440955))) (node (node (node (lf 385055) (lf 3441021) (lf 385055) (lf 385055)) (lf 16040452263) (lf 119311307415701) (lf 1007699)) (node (node (lf 1261025489527685128) (lf 131955623329876) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614297269) (lf 139103053717709) (lf 2089087)) (node (lf 1297054836638056472) (lf 5704818755) (lf 16040927459) (lf 3227927)) (node (lf 1333091880732491784) (lf 14027432133) (lf 132507057873069) (lf 3162443))) (node (node (node (lf 10403094675) (lf 119856968712216) (lf 10403094675) (lf 10403094675)) (lf 3557187619) (lf 122060287918230) (lf 25233924214)) (node (node (lf 120407194820755) (lf 136355146301546) (lf 120407194820755) (lf 120407194820755)) (lf 11585104751533025017898) (lf 17114587355) (lf 140204578824383)) (node (lf 12013887651) (lf 1026937276964839618) (lf 15638241449) (lf 3309861)) (node (lf 96218878664867) (lf 100949364644900102929465414) (lf 9298240007368015970476) (lf 3440987))) (node (node (node (lf 99516071190675) (lf 138549740404776) (lf 99516071190675) (lf 99516071190675)) (lf 11363464594523139899412) (lf 122610379350227) (lf 8389615707)) (node (lf 14832345243) (lf 138551150149804) (lf 6778806339) (lf 141304157634800)) (node (lf 125905692565667) (lf 58829174317131) (lf 61030076801067) (lf 3211569)) (node (lf 90673421238059478307651620) (lf 663629) (lf 17114734831) (lf 3359083)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 1744981) (lf 141303419347177)) (node (node (lf 12282175639) (lf 139650191573046) (lf 12282175639) (lf 12282175639)) (lf 105015777091751) (lf 6241820749) (lf 14020088513050138345532)) (node (lf 12819112095) (lf 5033730115) (lf 13134568224772871192612) (lf 3326221)) (node (lf 12282306727) (lf 5167996997) (lf 68726792478765) (lf 3178821))) (node (node (node (lf 1695919) (lf 3359103) (lf 1695919) (lf 1695919)) (lf 26941189365801) (lf 972894631594852500) (lf 13651140118577370775602)) (node (node (lf 7969714099905612644488) (lf 125358956118106) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 1135028616763703452) (lf 14093884496544902529118)) (node (lf 2617548835) (lf 5704884293) (lf 16040927399) (lf 3424537)) (node (lf 128105521160359) (lf 15906480325) (lf 139104127639757) (lf 3457359))) (node (node (node (lf 12013756563) (lf 136349643374616) (lf 12013756563) (lf 12013756563)) (lf 417827) (lf 16711885013) (lf 3080313)) (node (node (lf 2214830107) (lf 138554572243056) (lf 2214830107) (lf 2214830107)) (lf 11585104751532353863706) (lf 17114587295) (lf 1153061709118554302)) (node (lf 55528088969251) (lf 179225630400578) (lf 136905372803301) (lf 3309863)) (node (lf 95669055742114) (lf 16040730831) (lf 62129856929871) (lf 3440993))) (node (node (node (lf 117110136283283) (lf 116560312827956) (lf 117110136283283) (lf 117110136283283)) (lf 103915996995733) (lf 121510733373595) (lf 1040507)) (node (lf 12684861589) (lf 4228309039) (lf 13060772240729089523746) (lf 3219847)) (node (lf 125906229469349) (lf 58829979607107) (lf 131407546245323) (lf 3391797)) (node (lf 15906218155) (lf 1728595) (lf 140203907735727) (lf 3342701)))) (node (node (node (node (lf 2751668233) (lf 3473785) (lf 2751668233) (lf 2751668233)) (lf 11879702699) (lf 1531274456545771588) (lf 8892402629997261095088)) (node (node (lf 12282224791) (lf 1917034) (lf 12282224791) (lf 12282224791)) (lf 105015642742935) (lf 8389369885) (lf 139105067180221)) (node (lf 14966579355) (lf 6644392003) (lf 130307766132933) (lf 3260687)) (node (lf 819750800968704162) (lf 7315529805) (lf 68727060930637) (lf 3162439))) (node (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (lf 1369155862660497452) (lf 14967054535) (lf 1859795)) (node (node (lf 1269787) (lf 138553095848026) (lf 1269787) (lf 1269787)) (lf 833265998702641304) (lf 6376087631) (lf 14093884494345342271550)) (node (lf 6644097059) (lf 11953940565911115702338) (lf 16040648871) (lf 3244315)) (node (lf 8560081976655523119240) (lf 6376005711) (lf 132507057823917) (lf 3375445))) (node (node (node (lf 46730922074131) (lf 100066832859176) (lf 46730922074131) (lf 46730922074131)) (lf 12282388643) (lf 136354006204568) (lf 136904835801273)) (node (node (lf 2214830101) (lf 139654889193596) (lf 2214830101) (lf 2214830101)) (lf 8389107765) (lf 6241787937) (lf 141304359002361)) (node (lf 55528894308389) (lf 1695943) (lf 1117024664621449384) (lf 3522857)) (node (lf 1417261) (lf 14966972615) (lf 69826438324303) (lf 3195235))) (node (node (node (lf 117110136348821) (lf 131953475846196) (lf 117110136348821) (lf 117110136348821)) (lf 103915996881045) (lf 9224371956933029675162) (lf 17114833147)) (node (lf 1302559) (lf 8523341855) (lf 15369789603) (lf 3350935)) (node (lf 1026919682631049378) (lf 120410282221763) (lf 9224444023324234301610) (lf 3522869)) (node (lf 12684992677) (lf 6107586627) (lf 140203773485263) (lf 3375473)))) (node (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 121510330785941) (lf 1007735)) (node (node (lf 13745439023113) (lf 2080894) (lf 13745439023113) (lf 13745439023113)) (lf 855785096552431766) (lf 139103053766869) (lf 1153060609606910140)) (node (lf 8191210140627843104918) (lf 13624729795) (lf 1062977070778040484) (lf 3195157)) (node (lf 26940786647049) (lf 14027432139) (lf 110016382146554406048989228) (lf 3408201))) (node (node (node (lf 5570224147) (lf 98966247473176) (lf 5570224147) (lf 5570224147)) (lf 131953275027624) (lf 14967005335) (lf 8523817079)) (node (node (lf 10404368998033204142098) (lf 136354743648356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228358187) (lf 8523603999) (lf 141304358887647)) (node (lf 12013838499) (lf 125908377247941) (lf 130857454583974) (lf 3277089)) (node (lf 1400875) (lf 7449731147) (lf 139104127590573) (lf 3490133))) (node (node (node (lf 46732801155093) (lf 125355600674856) (lf 46732801155093) (lf 46732801155093)) (lf 33538661720085) (lf 104576584825608357357961290) (lf 136904768684216)) (node (lf 6241624093) (lf 68723570810909) (lf 193520355377184) (lf 1157564759124410608)) (node (lf 95119098552483) (lf 180324605132808) (lf 59930565173323) (lf 3309867)) (node (lf 3288703013) (lf 1712209) (lf 16175194347) (lf 3424613))) (node (node (node (lf 954862087519273109) (lf 1490998) (lf 954862087519273109) (lf 954862087519273109)) (lf 846776247694688404) (lf 1810525) (lf 17114816731)) (node (lf 6375612447) (lf 140200551833759) (lf 15772442819) (lf 3514795)) (node (lf 30239724216359) (lf 129206509461699) (lf 62129722712165) (lf 3506487)) (node (lf 1433647) (lf 14698586323) (lf 9372026984762365821102) (lf 3482023))))) (node (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (lf 3154468903) (lf 1728659) (lf 1657386792661942320)) (node (node (lf 100615582834835) (lf 131953610063926) (lf 100615582834835) (lf 100615582834835)) (lf 11437512780695877238806) (lf 68725718605909) (lf 1711436586065690716)) (node (lf 6375858207) (lf 1144019320927797406) (lf 1603340847750594628) (lf 3244301)) (node (lf 11342766243) (lf 1053962173398221003) (lf 59930565189709) (lf 3522875))) (node (node (node (lf 148439304618014) (lf 3473789) (lf 148439304618014) (lf 148439304618014)) (lf 16040583343) (lf 121510330671253) (lf 811091)) (node (node (lf 1261025489527668744) (lf 136353669906516) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101717107875993) (lf 139103053717661) (lf 69827243663455)) (node (lf 10805821596) (lf 6778560579) (lf 15638225095) (lf 3277079)) (node (lf 101716168335525) (lf 14832771277) (lf 139104127639781) (lf 3195211))) (node (node (node (lf 12013707411) (lf 125354526933016) (lf 12013707411) (lf 12013707411)) (lf 450611) (lf 118761350283414) (lf 25233924214)) (node (node (lf 86871888846994) (lf 138554169589866) (lf 86871888846994) (lf 86871888846994)) (lf 11585104751533025017882) (lf 14967070879) (lf 140204578693311)) (node (lf 8338730055520019054755) (lf 125358554316997) (lf 16712081641) (lf 3162407)) (node (lf 129204361732267) (lf 14027448523) (lf 9298240007367613317292) (lf 3318163))) (node (node (node (lf 117108257235091) (lf 139649252048936) (lf 117108257235091) (lf 117108257235091)) (lf 101716973740197) (lf 122610379350219) (lf 1024123)) (node (lf 10805813397) (lf 138551150149788) (lf 6778806307) (lf 3162371)) (node (lf 125906229436579) (lf 58829040083011) (lf 109412288176133265261609034) (lf 3244337)) (node (lf 11879686315) (lf 7583965261) (lf 16175194319) (lf 3391851)))) (node (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 51132995625029) (lf 141303419314353)) (node (node (lf 100615985488019) (lf 1736788) (lf 100615985488019) (lf 100615985488019)) (lf 101717107859607) (lf 8389369941) (lf 141304224768237)) (node (lf 14966595743) (lf 5570601027) (lf 1603340847750348836) (lf 3162383)) (node (lf 11745419427) (lf 7315497035) (lf 68727060930661) (lf 3195205))) (node (node (node (lf 13825851550) (lf 3383707) (lf 13825851550) (lf 13825851550)) (lf 62125695688745) (lf 990909030104334484) (lf 2056419)) (node (node (lf 7969822186296669536392) (lf 128657491050586) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280873) (lf 1135028616763637916) (lf 14093884496544902529086)) (node (lf 2885984291) (lf 6778626117) (lf 15637995687) (lf 3490073)) (node (lf 128104447402121) (lf 15906611405) (lf 139104127639725) (lf 3162451))) (node (node (node (lf 7748434236364146507923) (lf 138548666662936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 14564368537) (lf 141303956185305)) (node (node (lf 1946378261) (lf 139654083887216) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 1144036915530023070) (lf 1153061709118423230)) (node (lf 55528894275619) (lf 13893165251) (lf 132506789388457) (lf 3408169)) (node (lf 128654538801323) (lf 13893198023) (lf 62129856929839) (lf 3473761))) (node (node (node (lf 99516339658901) (lf 119858847760436) (lf 99516339658901) (lf 99516339658901)) (lf 99517816152213) (lf 138003676356763) (lf 8255266907)) (node (lf 14832345237) (lf 4228309023) (lf 1876195) (lf 3227907)) (node (lf 125906229502117) (lf 12175256455500821782594) (lf 9224444023324234498250) (lf 3424565)) (node (lf 11879686309) (lf 6107603027) (lf 17114718443) (lf 3211631)))) (node (node (node (node (lf 1245321) (lf 3506553) (lf 1245321) (lf 1245321)) (lf 11879702695) (lf 1531274456545771540) (lf 9445818464107209818288)) (node (node (lf 819742003801809042) (lf 1966192) (lf 819742003801809042) (lf 819742003801809042)) (lf 855785096552530086) (lf 68725718556749) (lf 141304224653533)) (node (lf 12819095703) (lf 13356277955) (lf 128108474179749) (lf 3293455)) (node (lf 1384489) (lf 6241755205) (lf 68727060930605) (lf 3211591))) (node (node (node (lf 3422724115) (lf 3506559) (lf 3422724115) (lf 3422724115)) (lf 132503030849705) (lf 14967054487) (lf 1859763)) (node (node (lf 6107144219) (lf 139652607492186) (lf 6107144219) (lf 6107144219)) (lf 1116994424628740264) (lf 8523604059) (lf 141304358985967)) (node (lf 87650737709102135901454371) (lf 117111747289283) (lf 130857454813382) (lf 3277083)) (node (lf 8560118005452542083208) (lf 7449747535) (lf 139104396091597) (lf 3391829))) (node (node (node (lf 46732801122323) (lf 1376296) (lf 46732801122323) (lf 46732801122323)) (lf 12282388627) (lf 1794139) (lf 140754200363224)) (node (lf 4093911069) (lf 8389107757) (lf 193520355475536) (lf 141304359002353)) (node (lf 55528894341157) (lf 5436399685) (lf 1925227) (lf 3162411)) (node (lf 3020251173) (lf 16040714439) (lf 69826438324271) (lf 3309923))) (node (node (node (lf 810733705035423890) (lf 136351522422836) (lf 810733705035423890) (lf 810733705035423890)) (lf 846777897163571364) (lf 9224371956933029609626) (lf 16980599019)) (node (lf 2214846491) (lf 69823216672815) (lf 1925347) (lf 3416479)) (node (lf 1026919682631073957) (lf 129206375243971) (lf 9224435015574619766954) (lf 3359031)) (node (lf 15906218149) (lf 6107586579) (lf 140203773485231) (lf 3408241)))) (node (node (node (node (lf 1679517) (lf 3375485) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 117112149942421) (lf 974947)) (node (node (lf 18143619751945) (lf 119860995244116) (lf 18143619751945) (lf 18143619751945)) (lf 855784546461073558) (lf 121510733455517) (lf 1153060609606779068)) (node (lf 1318945) (lf 14161633475) (lf 1044961022799544484) (lf 3227925)) (node (lf 1333091880732508196) (lf 13758980293) (lf 132507057873125) (lf 3424585))) (node (node (node (lf 5570256915) (lf 100065759117336) (lf 5570256915) (lf 5570256915)) (lf 1466419) (lf 14161600663) (lf 8121147447)) (node (node (lf 87421711769747) (lf 138553766936676) (lf 87421711769747) (lf 87421711769747)) (lf 4228358171) (lf 69825364451407) (lf 141304358887615)) (node (lf 15235063971) (lf 116561924366530) (lf 130857051930790) (lf 3391779)) (node (lf 7181017131) (lf 6375989319) (lf 9298240007368016167116) (lf 3539285))) (node (node (node (lf 46732801187861) (lf 128654135607336) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136125476) (lf 104576584825608357357961242) (lf 2056315)) (node (lf 10805813403) (lf 139100905971885) (lf 193520221159456) (lf 141304291885304)) (node (lf 99517145063587) (lf 180325276237832) (lf 59930565173291) (lf 3522861)) (node (lf 7315267629) (lf 5436465229) (lf 140203907735787) (lf 3457381))) (node (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 6241869909) (lf 16846250203)) (node (lf 2080595991) (lf 105015575691422) (lf 15772442787) (lf 3547567)) (node (lf 1324083581899038754) (lf 129207314800843) (lf 68727060930667) (lf 3522871)) (node (lf 3288719403) (lf 14295916739) (lf 1974385) (lf 3359091))))) (node (node (node (node (node (lf 548899) (lf 3539315) (lf 548899) (lf 548899)) (lf 4228243499) (lf 14698569923) (lf 1657386792527724592)) (node (node (lf 10268893331) (lf 136351656640566) (lf 10268893331) (lf 10268893331)) (lf 101717107957927) (lf 68725718605901) (lf 1711436586065690684)) (node (lf 10805829787) (lf 1597507) (lf 1603340847750594596) (lf 3260685)) (node (lf 100617059377319) (lf 1679437) (lf 59930565189677) (lf 3350935))) (node (node (node (lf 1433759) (lf 3506557) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 990910679573217476) (lf 811059)) (node (node (lf 119307817394325) (lf 138552693194836) (lf 119307817394325) (lf 119307817394325)) (lf 136901614297257) (lf 1135028616763703500) (lf 69826975227999)) (node (lf 10805821592) (lf 46734412128323) (lf 15638225063) (lf 3293463)) (node (lf 128104447402149) (lf 15906513101) (lf 130307900350669) (lf 3342667))) (node (node (node (lf 10403111059) (lf 128653061865496) (lf 10403111059) (lf 10403111059)) (lf 3691405347) (lf 122060287819926) (lf 25233924214)) (node (node (lf 119857371898002) (lf 139653681234026) (lf 119857371898002) (lf 119857371898002)) (lf 11585104751533024952346) (lf 140202699612367) (lf 140203773386943)) (node (lf 1351717) (lf 1630279) (lf 16175145129) (lf 3211559)) (node (lf 129204227498147) (lf 14027448519) (lf 1957999) (lf 3375457))) (node (node (node (lf 99516339626131) (lf 100067638165556) (lf 99516339626131) (lf 99516339626131)) (lf 101716973740181) (lf 138003676373211) (lf 8523833451)) (node (lf 12684894365) (lf 138551150084252) (lf 7181459523) (lf 3187075)) (node (lf 99517413531813) (lf 58829979623499) (lf 109412288176133265261609002) (lf 3309873)) (node (lf 11611234469) (lf 925777) (lf 16175194287) (lf 3457387)))) (node (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (lf 7449600047) (lf 51132995624981) (lf 9445818464107210014928)) (node (node (lf 10671546515) (lf 1785946) (lf 10671546515) (lf 10671546515)) (lf 105015642841239) (lf 6241820701) (lf 141304224768221)) (node (lf 10671579287) (lf 6644342851) (lf 128108474425541) (lf 3211535)) (node (lf 12282290339) (lf 5436448837) (lf 62129722662989) (lf 3227973))) (node (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 14967054547) (lf 2056403)) (node (node (lf 7969822190145161576584) (lf 131956025983066) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280857) (lf 1135028616360984732) (lf 14093884496544902398014)) (node (lf 6644080675) (lf 6778691653) (lf 16040878279) (lf 3162395)) (node (lf 101716705222821) (lf 1695823) (lf 139104396091621) (lf 3195219))) (node (node (node (lf 1220629) (lf 139648178307096) (lf 1220629) (lf 1220629)) (lf 12148170915) (lf 16711884953) (lf 141303956185273)) (node (node (lf 4093878299) (lf 138555109113976) (lf 4093878299) (lf 4093878299)) (lf 4094074925) (lf 6376104017) (lf 1153061708313116862)) (node (lf 29140078370853) (lf 13893165251) (lf 136904835899561) (lf 3424553)) (node (lf 128654404575394) (lf 14966972619) (lf 69826572574799) (lf 3490145))) (node (node (node (lf 117108525703317) (lf 125356405981236) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447573) (lf 9224371956933029675210) (lf 1007723)) (node (lf 14832607389) (lf 8523341879) (lf 15772459235) (lf 3260675)) (node (lf 810742502202319010) (lf 12175328513094859710530) (lf 9224444023324234498218) (lf 3473717)) (node (lf 12685025453) (lf 5704933443) (lf 16040943823) (lf 3285391)))) (node (node (node (node (lf 1376393) (lf 3539321) (lf 1376393) (lf 1376393)) (lf 12819243183) (lf 1531270608053633044) (lf 9445818464106941382832)) (node (node (lf 1253401) (lf 2031736) (lf 1253401) (lf 1253401)) (lf 855785096552530070) (lf 68725718556701) (lf 141304224653501)) (node (lf 14966579351) (lf 13624713411) (lf 130307497435301) (lf 3326223)) (node (lf 26940786663461) (lf 7315497029) (lf 68726792429645) (lf 3227975))) (node (node (node (lf 5570207763) (lf 3539327) (lf 5570207763) (lf 5570207763)) (lf 97318457409704) (lf 14564253847) (lf 1728691)) (node (node (lf 6107160603) (lf 128658162139236) (lf 6107160603) (lf 6107160603)) (lf 1116994424628641944) (lf 6376087583) (lf 141304358985951)) (node (lf 11208532131) (lf 125907840311491) (lf 130857454813350) (lf 3178785)) (node (lf 8560118009301034123400) (lf 5302214727) (lf 139104396091565) (lf 3424597))) (node (node (node (lf 29139004497941) (lf 116559507521576) (lf 29139004497941) (lf 29139004497941)) (lf 819754100241744018) (lf 52233044189267) (lf 140754200363192)) (node (lf 4093878293) (lf 8389107741) (lf 193520355475488) (lf 141304358969585)) (node (lf 10773132750418941878306) (lf 180325276237892) (lf 61030211084363) (lf 3195179)) (node (lf 4094009387) (lf 16040845519) (lf 13503521126143666798638) (lf 3375461))) (node (node (node (lf 954848893111279762) (lf 138550545711156) (lf 954848893111279762) (lf 954848893111279762)) (lf 846777897163571348) (lf 9224362949183415074970) (lf 16980599003)) (node (lf 2214846487) (lf 69823216672799) (lf 1859779) (lf 3449251)) (node (lf 1368103) (lf 129207314784459) (lf 9224444022773874507946) (lf 3408183)) (node (lf 15906349229) (lf 12470404363979179180050) (lf 17114718415) (lf 3441009)))) (node (node (node (node (lf 1679533) (lf 3391869) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 121510599237829) (lf 974931)) (node (node (lf 1261025489527685140) (lf 125358553464916) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101717107974313) (lf 139103053766861) (lf 1139548160517701820)) (node (lf 2214846489) (lf 8338874188302428700867) (lf 1062975421309026468) (lf 3277077)) (node (lf 1333088032240467976) (lf 14832738507) (lf 139104396091627) (lf 3457353))) (node (node (node (lf 82814444134824463330082835) (lf 1245208) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691421747) (lf 14966907031) (lf 8523800631)) (node (node (lf 120407194837147) (lf 139653278580836) (lf 120407194837147) (lf 120407194837147)) (lf 4228276267) (lf 69825364451359) (lf 141304358756543)) (node (lf 11476983971) (lf 125358017388738) (lf 16175145189) (lf 3195173)) (node (lf 7181000739) (lf 7449731143) (lf 9298240007368016167084) (lf 3359067))) (node (node (node (lf 10182836931263069331474) (lf 131952670539816) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1387141674136125460) (lf 104576584825608357357895706) (lf 8523849851)) (node (lf 10537361557) (lf 139100905971869) (lf 1859683) (lf 141304291885296)) (node (lf 125905424130211) (lf 180325276221448) (lf 59930564976683) (lf 3440943)) (node (lf 7315234853) (lf 663631) (lf 132507192090831) (lf 3506533))) (node (node (node (lf 30238247673875) (lf 119858981978166) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 6241869901) (lf 1144052860663447770)) (node (lf 4228112411) (lf 139650796011694) (lf 1876069) (lf 3383707)) (node (lf 1324087980348211239) (lf 129207314768067) (lf 62129722712141) (lf 3359035)) (node (lf 3288719399) (lf 14295916691) (lf 1657386792662171728) (lf 3391859))))) (node (node (node (node (node (lf 141841429446674) (lf 3252619) (lf 141841429446674) (lf 141841429446674)) (lf 7449468971) (lf 14698569875) (lf 141303419363565)) (node (node (lf 10671562903) (lf 138550679928886) (lf 10671562903) (lf 10671562903)) (lf 101717107957911) (lf 68725718605853) (lf 1711436586065559612)) (node (lf 10805829783) (lf 4765294659) (lf 1603336999258325028) (lf 3293453)) (node (lf 11745435815) (lf 5436448843) (lf 68726792478797) (lf 3547567))) (node (node (node (lf 1695903) (lf 3539325) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 990910679573217428) (lf 679987)) (node (node (lf 6789122479188201341064) (lf 139652204838996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 995415378645057692) (lf 69826438225983)) (node (lf 10805805208) (lf 55531042021443) (lf 16040927431) (lf 3408153)) (node (lf 101716705222823) (lf 14832738501) (lf 130307900350637) (lf 3440975))) (node (node (node (lf 12013723795) (lf 131951596797976) (lf 12013723795) (lf 12013723795)) (lf 3691405331) (lf 122059885166742) (lf 25233924214)) (node (node (lf 1286173) (lf 136355548954736) (lf 1286173) (lf 1286173)) (lf 11585104750432842235930) (lf 17114587343) (lf 1153061709118554334)) (node (lf 29139809902627) (lf 5302181955) (lf 16712016041) (lf 3227943)) (node (lf 129204361715875) (lf 14966989007) (lf 69826572574827) (lf 3408225))) (node (node (node (lf 117108525670547) (lf 1474612) (lf 117108525670547) (lf 117108525670547)) (lf 103915996995749) (lf 121510733439179) (lf 8523833435)) (node (lf 14832378013) (lf 1564735) (lf 7181459491) (lf 3195139)) (node (lf 125905692598437) (lf 58829979639883) (lf 109412288176132714901618730) (lf 3375413)) (node (lf 12684992683) (lf 14027440332) (lf 140203907735759) (lf 3309933)))) (node (node (node (node (lf 13020446866) (lf 3449251) (lf 13020446866) (lf 13020446866)) (lf 91277957943850287122169894) (lf 46734814781461) (lf 9445818464107210014896)) (node (node (lf 12282159251) (lf 1867876) (lf 12282159251) (lf 12282159251)) (lf 100617327796375) (lf 8389369933) (lf 141304224768189)) (node (lf 12819095707) (lf 5570617411) (lf 130307497681093) (lf 3244303)) (node (lf 12282355879) (lf 6241787981) (lf 62129722662957) (lf 3342661))) (node (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (lf 1369121227842879528) (lf 14564352199) (lf 2056371)) (node (node (lf 7969822190145161560200) (lf 136354072559706) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614182553) (lf 1826911) (lf 14093884496544365527102)) (node (lf 2886000675) (lf 55531042086981) (lf 15235342503) (lf 3195163)) (node (lf 128105521160357) (lf 5436465227) (lf 132507057823949) (lf 3277139))) (node (node (node (lf 29138736029715) (lf 98967321215016) (lf 29138736029715) (lf 29138736029715)) (lf 12148170899) (lf 136903762026649) (lf 141303956054201)) (node (node (lf 6241361947) (lf 139654620758136) (lf 6241361947) (lf 6241361947)) (lf 4094074909) (lf 6376103969) (lf 1148555359906676926)) (node (lf 55528357437477) (lf 1630403) (lf 136905372803241) (lf 3457321)) (node (lf 128654538793122) (lf 16040714443) (lf 69826572574767) (lf 3514795))) (node (node (node (lf 117110136316053) (lf 128654940913716) (lf 117110136316053) (lf 117110136316053)) (lf 101716973625493) (lf 8191345281055680184474) (lf 1007707)) (node (lf 8117414157133615939732) (lf 8523341871) (lf 15369789635) (lf 3326211)) (node (lf 1026915284316102818) (lf 120410416455883) (lf 8781713157805590528170) (lf 3506485)) (node (lf 15906250925) (lf 5704933395) (lf 16040943791) (lf 3309935)))) (node (node (node (node (lf 147339658756124) (lf 3187075) (lf 147339658756124) (lf 147339658756124)) (lf 16040468655) (lf 1531274456545656852) (lf 9445818463007429755056)) (node (node (lf 18143619768341) (lf 2064508) (lf 18143619768341) (lf 18143619768341)) (lf 828762948696850582) (lf 121510733455565) (lf 1153060609606910172)) (node (lf 14966841503) (lf 15235326147) (lf 1062977070778040516) (lf 3391763)) (node (lf 22542605918217) (lf 7315628109) (lf 68726792429613) (lf 3342663))) (node (node (node (lf 1812127763) (lf 92369177608216) (lf 1812127763) (lf 1812127763)) (lf 131953275027628) (lf 14967005383) (lf 137454121795762)) (node (node (lf 6107127827) (lf 131956697071716) (lf 6107127827) (lf 6107127827)) (lf 1116994424494424216) (lf 8523604047) (lf 141304358985919)) (node (lf 11476967587) (lf 125908377182403) (lf 127558517047462) (lf 3211553)) (node (lf 8560118009301034107016) (lf 6375989323) (lf 139104127590605) (lf 3473749))) (node (node (node (lf 46731190542357) (lf 119858042454056) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 51133398278171) (lf 140754200232120)) (node (lf 6241361941) (lf 68723570810925) (lf 1585318752055590944) (lf 141304224751857)) (node (lf 10773348923201055662114) (lf 1477224662940811272) (lf 61030211084331) (lf 3244331)) (node (lf 7315234859) (lf 8781650092566125297862) (lf 13503584176538449985582) (lf 3391845))) (node (node (node (lf 954862087519248530) (lf 139650057355316) (lf 954862087519248530) (lf 954862087519248530)) (lf 828761849185206420) (lf 9224371956382669815962) (lf 17114816747)) (node (lf 4228128799) (lf 140200551833775) (lf 1859747) (lf 3482023)) (node (lf 30239321546787) (lf 120410416439491) (lf 1941613) (lf 3424567)) (node (lf 8707709976289488486564) (lf 1745107) (lf 17114718383) (lf 3457393)))) (node (node (node (node (lf 13691617436) (lf 3416479) (lf 13691617436) (lf 13691617436)) (lf 12819226791) (lf 121510599237781) (lf 974899)) (node (node (lf 1261021641035644936) (lf 128657088397396) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107974297) (lf 139103053766813) (lf 1153060608667254972)) (node (lf 2214830105) (lf 1613893) (lf 1062977070777794724) (lf 3211543)) (node (lf 1333091880732508168) (lf 15906480331) (lf 132507057873101) (lf 3539273))) (node (node (node (lf 10134659219) (lf 116558433779736) (lf 10134659219) (lf 10134659219)) (lf 434227) (lf 122060287918278) (lf 2039929)) (node (node (lf 120407060603027) (lf 131957099724906) (lf 120407060603027) (lf 120407060603027)) (lf 4228276251) (lf 14967070927) (lf 140204578824415)) (node (lf 12013854883) (lf 125358554259650) (lf 16712016101) (lf 3227941)) (node (lf 10994736874783114616866) (lf 7449862223) (lf 8855504637150434525356) (lf 3391835))) (node (node (node (lf 10182981046451145187346) (lf 136350717116456) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1387137825643986964) (lf 104576584816600607743361050) (lf 8389615723)) (node (lf 12684861595) (lf 103915929829532) (lf 7181475939) (lf 141304291852528)) (node (lf 99517413499043) (lf 1663051) (lf 61030076801099) (lf 3178801)) (node (lf 7315365933) (lf 7583965263) (lf 132507192090799) (lf 3539301))) (node (node (node (lf 1252017190694215698) (lf 125356540198966) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11437512784544503578662) (lf 8389369947) (lf 2072701)) (node (lf 6375596059) (lf 139650796011678) (lf 59930162520133) (lf 3178765)) (node (lf 1324087980348203042) (lf 981897982156300482) (lf 62129722712109) (lf 3391803)) (node (lf 4228259887) (lf 1794259) (lf 1657386792662171696) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x247a553c547154b060c29a4aa392f21922544ca8914452a8629f8534953f171c4148a50953b19c436347f78ff21fda54dc4eb0a2d2a661f28354952f0f9454ac5fd0dea1fd24efc64113be1042549c3f7087d2a4627581690a82146a547c57914892a362a085168e1f1c3c01148df91be1902545ca87151325e43204a438a7a145a3e7c5ad14851f363e787cc950f197c542c57b0d052a0e03d82809503145c293831c94ff198c3434a238cc6288a476c00711da1cd2414c5fd105220ac3f84a7d93a21a1a53dc9d10d5129e61a7844294ef25dc3e34a75854e02b2406ca5f0f921bd637a880d0c91255603d895494db013453646f78fee1bdc3e584d294e713ac31b4a71856601bc15a4a6f8892266a536c31f0851276622689d894d7255c5284a698cd21aa2528c66514a1299e2768a658a7e145a531c5770a0524ae49580228dfb190437e8808933b297c4ce86408dfb1bf4414871494c3016412f4a5f87ca134a3bbc80f0eed29760a8825b128e248250eca1d0c8d296e279856a94b302240564a57839215d24cec99d10192956196841094a70a945044a518b8e1aa2527c4070185270626f85790b8e27042824a4d854a0a5a525c2cb0d3929261558654948f18ac3ebc18d0a751bce322880b0de61f5c2824a4589be1412521c6710da61a62520c6710da61a5a51fc505138f271c3eb48dd91ba1f6251ec3e50bf928ee19585029473197c2c08a3789161a0a51ac479063e10aa519c5770d3928c632f85810d0928be1f683ef11dd28b62a186d70ca928ae13f87770dea20bc3554a2989be15e428146e790321b9a47bc8f70045289e11e828086d7159c2b2838b06d5289602a825c943f15e450f46ff8dfe005a46fc8df1019288e1688686944301642094a1f865a140a372c2d10d091b8e37286e2943b204c37c84129437016412e4a198a06237c3ec4a178a061f6c20849818cf60ffc4c043698046175438987c30fdd06ee0dd81bd08b6116405980b706d20d944774a1582a2097a3d0c8170f410b8e18a839b06810b86171801905c1284e09a828b04ed28461fc8470941f1a6c34c8a0d8946263a505c047012528260c481b4940f0e941d08516940b17940c58534940724241bf49ed86a227b2500c0bd08dd27fe1d3833a93fb10041a789f90a66111c2f285e313f7024401549f9801a0d3c4fbc5330a6e17940c849f5874e0d024f9c5e50c2927c6275851a8147004405148f9893e23e24f7c5e10a65272e31c86408ed3272c3b4496d889625b20c0c181052d1e763fc879c93db178c29949eb8aee145a4f4c9570d51279e0ba853a93cb063414b49e3868a14ea4f0c64913bf252c40549dd83e2007a4edc4dd02ea14d24ecc2ad0cad275e279853293ab05d414b49d38d0627464a1881a939f113432c49cd8a2e1a4c21249cb903e1d2a4e4c4ed0c6d271e37983b3901619221d8c3b107651c5617686ac8de3008c3788714938b0b4416149c387ca13624e0c9b50d5126fe12689bd89ee18da4c9c99306b91ece3d9881f0f8d1346268835c937719ec31b49b9854219624dbc5af003d1d4640a819d0df71bec3a8474d901e1d324dac9430fa926ce10f8300936326ac34349af8a8e25224d6c4b70d61263e2d9898e935723743b549a991ba1ed24d3c1890a69269626389a38bea1b1a4d0c1890f71267e10f802a933b1bd43e4499b8a86194a4ccc2a10cad265e25b84d907670ecc3544995903e1da24c9c7991323207c3eb498f8b6a007a4c6c8130e571f3c395498b8dea2032396c8170e59262635683bf0d55261e3168440930b008c05c870d0e5f2064397498384960a8414a474f8dee1d3a4c0c4bf06f611da4bfc5b9003d25f62f086c892f70d3c2234979901625de40f881c92eb13ac29f853292e7112432c49718892195a4b7c53f0cb125b61fb844292d709fc4b4c8eb0ecd259e33a847092cb12cc3564963895e11024b0c74b0339257e121827e92bb130c22347738ee61bf4404864892b70df423b495984be1dc637d877092af251432247b984960a7414b46f98df21ee24aac3450885254e20a87db8fb61fe43db495184be253e3dc87cf0edd25363cc894b903e1eca4a4c2ab0cb1251e47e876c928b20244a1c82b1051250628389050c8d24fe406880f0fe924f62608446927711fc34349398f3a1fe44084747900e1d1a49bc2c10efb1bf43be4935889224ce29f86529263168c497c6730d3124b6011834912571c3c3cac8070f2924a6323890392061da2493c24b05420a5a492c23f05a2096a491c3a7003d2486196850692130e74484491f87ee1124220491d8a3614641d485b1003d246e28d851907520cea48cc3d31219245e2fb83d30055245626f85790ac9244e0c185470a6d24462ec8574921f18e435547e190561f82486c2230055242e36a86c692130e7c34b49078bce1b4c36349058fae240e40f880a91c7238c0034901809a104a47fc25b028a147247ec6f70fb523ee279863691f3127400f48f78e1a23d600b86e98dd21c02479c18704491b8e371800691e313e41be857291df001c00b86e3102e1bfa476c8170dc523ae415877291d316ac2d4801e91cf0dec262846c91cb18f417686aa91c7008c37388190e192386386802291bf1a0c46ec6f51041236e18b83150ad52366044844291af062429b48d580de10a2469c0dd003d) (q (ReplayFast.packedGroup 6 0x1904557899d002220442e6847d0f3a0d6c1ae8b1b060e0d243c88788971f19cc2d18b8f15d21a5a471c3f307e202d44714b9387ca224a5c8c3e5117d2e3e2dc84ed0ce61a640f881e70a3a15b42b98337079e280a5c6c425009a144412e82cb0d3d2e2e27686730b4615ac34b869912122e1a5c4c4ed0ce6168c34b86990a2e0e9c5c3c0ed094d2e1602c847b08252e0e05c805f0e361cc25c0c5c7155d2dfe1fd833706392df6115860296f71414470858311e92de635686a90ba2160c2c282cf16ef0bc417788f696eb06740d081fd0dd31ba41184b738a8619525b8c657054e20f25b7c44f054e195a5b6c0b711dd2dae240847d0dfe0b345644b6990ae22bc0a8864516ba202a5b3c2a70ca92d96334866f11652d8e390870e96c31c543d5882c96bf0484377873896bb08fc4a589950f56097c56484e109c6016c02982cd0dc61bfc244832f865e10425adc0c910811f0639a812081930fac23d84d309aa0ec4382873902420324068845b08261ed43e0499789aa265c24488f696b319a459b4b57838615c25aac4290626110a5a9c47f115d2d462638b4f899200aa5a6c3e307be23da5a5c8810b0221fa5a4c6410c7218ec4444b47802206825a2c3390a392d0e10e822102852d060c5853a967f167c2b54b3d80520f342ba81e903912cee1e883cd06392ce61768878966f1c5443c4b31966223142c088bc966b1c544418a5111012cce08880c29663231455a88bc965f16042814ab589be140a403c807117e160445b47158c7a1c524fec3e500220d6a4fcc3d5099604542938442905713ec40fc24d0c6d20661fd84f90c6d205e27a8532901f09d413d824d02dd201e2bd858b116920161fc84ed066e0df4215856b03d211d42d288d2900710a407584249003093c1fe86368fff023c14a47fd8cc6288c341858b10d91fee2a885348ff30b44331858b0fa226ac34247ed8036030a3e9c56b03d2170a3dec1370f791f460a889248f8709dc13a81f102dd1efe1be831c83d315ac0f485748f7b07940b647af89ea27f23d6c4f513f11e162008ab4802f1e1400b40078f0a001a011c7c300451c963e187248e0b1fb438246ef8fda1bba376c7ed0dd91bae40386ea8e7f201c39f4721900e1c8238dc8070e3513a640c84e88e27206438947a390321e8a3aac8190ea91cf640c873c8e33206438c4711902e1c423a9c8170ea51d0e40b87428ebb203c3ae47ab903e1ff2099c81f026500f640f803c8f53207c3df477f903e1dfa3adc82b0eb51e1e41587bc83c31e1c0f047838f0e1e0a1e0c7f9078118a640286288f4f200c314475d8ffe18a23adc7fb0c511cee400862889d31f4427447178fa613a21fac7af07e91c4e3d683f48e231eac1fa43c18f520f02384c7a70781083e3ae820e83c31d6c0f041338e7604ca01ec7170079008e38980228e0b1c4401140178e12005a381c703002d1bbe3828016800f1bbc00346ed8dda001a375c6eb000d06ee33681ba938319944e04abf8b162afa540c4f51501265e31c8996955f18e45574b158c7a2c5240ec4ed1039284e1288a1295ef094457b4a0589ee2812488c4f31221239633488e491cf19ec473491389ee244a596c67711f52cae32e890e91e319ec4784acd87362b32594c54d0cb12c9e1bd846c964b0dec2b94b2386a214ea1e4c60f0792185a590c37b09e617b42b54b1f87fe10fa58ec3130a6d1f963fc87e48b4316843224b1992861aa23f1c175068a14da3b5c80f0ed51c3640f87e28e03197416c85d100461c3440c8701163216242c38016903b16942b5839b0a2d168640e880a813b013c04e459f8b3e168400f470b8e16008a58dc35b06ba0c1c19842d989220b643434b198d0a1a0c16c82d7091e005a58bc20d041609fa58ac2f5162712e43564b1180aa0b6412e40d781ae0972383c0170f861c1a587c65f0af61a12586c47f11352c2e32e86848dcf1b9c00346e9802e1ba43b0478d900e1e32584c1ff03fa09fa3c5c8190f152c1e2bc889e960b010406e80769607198423f8682903b207c40e8684955f12cc5574b0189821b3a4dbc3ff0c6d16f64bb87f28b6316c44db45bb8b7600742de4791902e1e4257fc67b0ad92bf60c4829295f7090c17682c295f3239443c4af7831a0a6a57ac01b003216fa579c3f909321a6c5088af188da07d4577c0df1212007a17fc113022e247a17ec2ff004a0bf2576c8210f92124434380d309a920a641488e495d71914481825a95d3128c250801e95cf006c00e82de95cb1b543294ae384ee09cc0748074874b0e941f34ae18a9e292250bc3eb142d1ff63fe8628929b10444a68358920f241c33886d50bc22ac44cd85430d92132456fc43115bb267c29c49078ce2131c4834adb87d6295256cc5490a3d2b5e1ff847095ab0fdc224842695a7044c2234ad180160034556431b88e211cc18d8380959f037c23a470b902e1c2a566c31507012b2e074898e959308fc12d47db88221f6c2834ac78da22a72562c65f0b021a0a561c65d0d052b062c5832d13531a0c4d484108f6b203c3da4abf8d06237428247d9901e1f62394c80f0e512af617682808f37203c3cd477b8f0e1dea55dc6650d552ae602480c291bf197446f4ab789d62aca55ac00b069e024c2234ab3849618da558c6d30bc22a72557c66713d12ab612a863695572a0c2204aa980f6) (ReplayFast.packedGroup 6 0x3c008834f168f279c0ce4af19012250c408874f0fee1aac47282ef110e238438588f50ebe2eb45788231168e212a5bdc72f0eaa06fc163803101712d6e275859b16b52de627685a70a392dd6008835c96d313ac5adc53d0a312bce1a7853a95e316341f185fc959f137c2e98b7a9553048426b4a9f8b462b32537c15112522b22517c1510a1527e6003889706ce222a4c2c2071309254633a869b0d2e2bc4238490980622e0a207c8e90d310d9e33a84990d361a5c0fa83f915e60d9c2d185b7003e037c0748475085610361e68acc86cf19d424c869b0d2e07d41fc8af306ce03a400f890908ea0104599436783ea0fe424c867508560ea419e801f062a2b3a003c00710cd06ee27386e711c20bbc2e9890e806b17642994007913200d45b28853000e06ec25984b9096e226c458840f1152191440588091026252c4ca89430f9a0d9c470870f0e161cd4206878f125e2884208841300b623d41c68934925f123424488f48f1f08fc5cc440d913608fc1f683ef0dd6051c12f8ac900b6016420682cd024223d42c1c3e109b506ee429888b0c8a202440989430f9a1aa40dd840f115222c42e28b8b115629443c788ac881f19144058995132218fc11f815116d20ebe12f8623081e141a0ddc6ad05de0bc40f080c8800f225c5b28007174e06ea1b3c2ef0d5617142e98b8b11550d9622689328623051c0a68a2e84530cb420b41bb911a2d9435485c50d5a0bbc178823f0376228c1f5847b03c203243e487c70f6a1d743d4841108b20cb42af88b9171623020ddcb650d52171435682ef05e208fc44583eb08f606ec0f089f9089a210c5ad8b8b0f921f1c422875d0f52157c22c41e188f60fac11f805914421ec43dd87870ee2116c15d825c837705440dd844d016a2d6c3e4832d0f6a10420ddc0b516e22d6205ac05912a22882003c8330f9a20b43d4882f0f6a08fc2c188a3115e0fac23d84b30eba288422d845909ba02cc05b80b506be001c45c81bb118219cc5c585a30d321a5c2b980ed03ce087425381c9074e04dc28e41bb862220b43d488350376139c1b283670ab21b9c37186ff11c20b340a6822903c1001e18884df09c61b9c00387370f4a048426b8387075e0db22c1cba70b062232476c3ed07de1b8a2c1c8330f9a20bc3da858311da24bc1f5847b144227e422684d3108a210c1f28b890a92211a497c89d113e24bc5c44a0794be211a476c82f0f6a20b411f8ba510661f343d4888b07d611ec3ae845b1442135427380b3016e02d4476812093f3194c4e0c53f111d24be29f889c8b07160c0a8882f0ed608fc56482cb125e20b4445862316b924be41787d9105a1eac28283eb0aee24bc44f458382a220bc3ec882d047e137c3d583eb13f2113441f8011138214142c1876b0e9a2b2416782cd16e927e60a886531382150c450478f89d614f44f6899d140d1d1e2578aa8806b00d4433417d87e61baa01ac8990f1e00d4429817d111e08fc321880b112e05444ca825b0596224433986fd8d321a6c25188e882fb223c5d38897112a2d940a8823f08921c444cd865711260f940be8799105a1ab435482f105de2ce42e68b7107eb0044387835b06ba1e54183c307069105f622483f7132a29b412f84dd009a2b5421484a1067a00341898b55152604544fc84cb0a7600a414581908267190c42f403591321e3c5b2803510b2215c259813310be11244cd885d0af20f9454f413389661bf413e8aaf0c820fd42e9874702fa202c26f823f0f562e941f986eb029606f409946fd8dfa21421fac4b3155e19042e985d110121c3c4a182f10d5900d644c878f16ca00d445888bb096605444e088c907ea29bc46643f582a2137c321880b101226444ca89430a0a2de45644035847e0fdc01a83f5096622a445784df02a2112453687f3133622b45d8c579175f0f942e385fc8e23112432943f5806a223c0a889c1112a11244cd8892806b08fc2048b6507ea12cc45484df02a2190c4058991132a1eac282850704b6097c01a85830b0a0c2c16787110dfd0fd65b2823f0812190c4058809132226544a186ad0d520bc417785d1175e22a426f81510e0a1d6c283825f006a0c8c1fa4baf8c86202c4ca87a91322223c11f84df02a2141412d85770aaa0b2c15d869f08f211721a9c35309a529b64c889950a0e29b412f4bad87ee112c5d5c08908811e3e3c78ba991322e9e259888c974b13941f887aa926b048426d478f913224d444b878f10cd2e8e23e8b9e974302240394b9f87c2134a3c7cb950f1e2d9435686a9112a171427585330a6a0d141a8899d140e224c59c83e5031a1904408879d06aa2e7618f8b9b8a36145c0f9816c971b171c4494a078b5a18324ceca0707cd1e3e3c7853d11260fdc11f88950c82202c4ca8b8d08f226725c6cb8d084d2e564178b819316190444a4b6b94a2224a535c08905291e3e2258b65172a14f43c788af14d622b23c7c78f10be2e0442e478f89fa10245b5882f106220cc3cd898b0fee1f343208849118e00441f285c709a62e5c2fe848108fa1e3c2bf801696d708fc27e84090d5a1aa444a8a5105e20bbc2e88641108e2384385880b1022204c008878b132a1e743e68b9707c22dac26a811f11ea2e66166814d04b52dae24088f5029a2daa5cbc4d308fa2c6a5cac4fd081214f44498b8f118222ac42d8b91108a))) (q (q (ReplayFast.packedGroup 6 0x191440589950f1e00f440987cd1012250c334814704b2254417882ef0d4e265a003c9f9000e065c3348898832f065c44c4bb984a2094c0074bb787fe2e242238bb5897e00aa5c4c3510055265e5c48121132d080611f86451016265412f80590f1e00f440987cd1012250c408874f121e1ab425c84b704021c2c47087350dfe24bc2c14b5d82fe066a105c32d0822188c49042018402082c0cd4717840e23da376c7ab082a0c3438b45678c8a202c4a5856684b3191440489430d5a12dc25c86ab1016265401e877f1296051c11f86ed0efe252c0a6814702a208fc244892f06221c1c47087ab0ba6081c38b830d0582096420a46ed97161bb41f68411061a1eaa376c6ed0dd61ccc38780b9040e0b224a8c6451016265401e88091286252c35486ab097212dc17785678e161c3c47086ff125e0c945c586ea832f065c33a845310a62e542b384af097212dc44a864510162e643538b5d12a22ed25aec995132208fc0a883af16b92ed6322880b132a00f43bf823f0d321a5c165847905860b045c589849733191440589950f1e00f440987cd129608fc35582ef0e161c3c47087350dfe24bc1928b8b0dd6051c12f80590b0704842c14b8b87de014c50e432587da0c942084b6385022c5c5b1807e95af104426e831f0a39159e5ca8675047e1ab417882ef112a19144058813132226543e6803d0f1e265c5c4812100b22b5c2b3825c97131cd439b870b125e2bc61d884d295af016412f814717151c4e3e38a5e832f214c0cb87130cea08fc57884af0d4e2e645c48781176a1a6c16582c301622b5a5dac49f17652e6633a85c50d321a5c24f82df03da079c5cc85c51126171c44884f315fd2e662a1860e95e3214c3898af1171220bc5d9849f176a2e644474bb58cea1a6c1658ac90eda23f42bb832d0a152ece4c788e90e412e2633a87d90ed62b242b3c2cb0ace1a6a578c5c50cea1a6434b82cb08f2127c56482df0ece1dbc0e881ed12861f3459b86ad05e20bbc5b884d509a6047c1ec8b4d0c26224a4a8c9510b7223e4578495187fe254424f898f17112e662d185ad16d72dac4484b8b8d321a5c165847900b209743b786f90f9a288420b84d509a623b408f838d0dfd2e2647487fb916e171c45a471382a2223c38985a30b5a1c865c688908e2705444478145138213ac28c419790a61fec25784b9096e065c38987209707016411447218d560bbc472823f15f21c141ff8b710e46254402c847904be02d43b783ef0e560204008809e8e2719d441787d90ed61c4a0cbc7fb096e12e4257885302a2051c0a681970d560bbc33a823f15f2223c38788e107fe24bc4a888f90b721a641658b7100b209743b786f914420fb41f786ea832f214c3fd84b7097212bc417876b007a20b43bf87d9029a051c33a823f08a61c84177870f11c20ffc4a885670d320b2c12e805316f6065c3754721905e1f64390856715e30ffc4a84721905e1dac01e882d0efe1ddc33a823f08a61a64165825d0586014c02c80b90e621c8403f8281107a2bc443c4b7f8a7e24723fdc8530cea1aa441787d90ed61e3c3fd871305e21aa40a38151105e1dac3c7803d047e20cc3e6882d0efe1f6433a888f16fe159c2d185ad0d36224444982cb032e0974161805301e61bac381848907c6135a5bfc82d0efe20bc3bb823f0d322dfc1658879058603ec14047fb90a61fec17786a9105e1dac01e87d90cea08fc59c8b830e272b241658712970720c43fb8151111e2dfc2bb85ad11262d342fe4b7f905e1dac34c82cb04ba01645b8c83d15e311345b847fb88a61aa4417882d0efe1dac01e823f0ff60b2c12e82c300a6016405c87330e5a1cd409088330f9a1bbc24484d48ff7214c354882f0fb219d4389c69b0ace1a622bec5ff0bfa08ac5a645678aee127c47c88e90b72224444784df03770544282419787da13943ae40cb91d2026627d81c515fd00f611f82cf00b60972002c8a510c223343fd84b7097212bc321880b132a1e3c40488eb10221e743a7877f047e00f43538005059e015612e80cb058500162e2899510c222940cb825f000a221c140827f162e00bc0ba88e10e3223d4275853b00be0d1404c8566800b265412f85c5114a0fe42298bad1096013c00288c30cf613b45c18636800b22942e9805511c2001427387130f55065e2e28861028e06ec443827f162e05d40cb88e111ea13ac29d83450acf0f841ad41bb87f221845788055975a212c13e85c70ba61c2c011875f0e9208c40bf8011033d00f643088cd114a190c40589950f1e204c3e68809128620443a7870d0efe114c11f86ab11ca0bbc44388e10e16008c5d6875f0e92212c01e825b04ba051c027805516f61b9c47a836309ca158c1cb857d072208c426d817f0136067a01ec8e5110e22945d6884b0d560bbc47082e710c223344ca878f0e1a0fe411f82cf05760ae447a803d04be013c578856709ca06ea01ec8e5110e0fe4466823f04b200f4578c8c30cf613b431b825104a6003c1be834f16fd00f647288870e1a159c31184e5037600b401e807b088e2bdc537c34f001d159e2b2838b0acd1fee25b84b9095e218446683f90c86202c4ca878f101223ac408874f132208fc45d815114de0b3c57885c50d4e2b3c461867b09e618dc5c1888704fe2c5c0ba80230ff61fbc2fd85d497072eb412882531096) (ReplayFast.packedGroup 6 0x4ac018848f0e061c1c377873f0eb21ccc0ab80b9146200840df472d80aa08fc16884b9096e1cb4410881b0ed61df44a1825d05860b04355803113091cb625b84b9095e015411f82d114461a1423c848f099a1c5c322885f08922b542128a93009a0c7c1a2825d0eda1e741aa4717847e202c40489950efe250c56482c10d56077438b472b8cc6015439444cf899e015611f82d100a91ca6229823f05a21ca4410881b0ed61df44a1825d05861ab401884b901721cc438d855b00bd1ca622984cf847e0b445118685091e133c27286ad105e20b4394876b0efe097416186ef00622f6438e80fb01e61cac02f405585b2208440d876b0efa0152395c0110141157616c89ab1621156e25b84b9047e0b44272882110361dac3be894304ba0b0c16086ab009e2612272c4b7097208fc1688a230d0a123c26788f50e0e23843f384e50d5620bc416876b0efe2f6416144e5847e0b442e982070b9e0b042cc87810ed61f42267c23f126d0f06451839993960d8e11f82d1101620244bb89950efe250c51182d905861ab424784b917b1066e0cd8852861f123c5cf408185de0bc411f82d1061e19144058809102625dc4ca877f12861cac51182d90d0a2b2412e848f03ba013c04088f50dde1bfc38386a911c21ccc3a987e70e02173405c8599058e052c0df430f85a219144058809102625dc4ca89430f9a288c16c86851592123c0ee830e8337016c003866303350c3e47a839911c1075e39b88e102420f7426c419b868e114c0cd8b7102ff0b4411f876b04ba013c5888ac9028e1e3c3a682ef05e2075c411881b104a1f943be89430f9a0c3c354817f17b21bfc1638753100a1c2a0bfc2ef05da0bc42478af109aa134c011809b169a1d243b2817e861f0bbc178823f05a212dc353870f11c21bac47a8b7b06c6161c272856283af0b4411f876b04ba013c58887d10f1e2b2417782f114461a142478bd90dfe1c1c5ef870b0fce12dc0eb82c70f0620d435487010b9a16620ebc76b1622123c37f870b096e1d4c0a381d7037e1d74380855d061e1aa441883dd07810e6625b8af10762123c5af84d883af156c0df419b88a61e04410882f16ba1db43b3876f11fa1d3c395872d1446123c168868505b2114c04086a905a21a142bb8a23091e11e416c82ef05e2114c38083990b9a075c1fc82ef05da066c2cb89c10e21066e37f87070e861d943f382310b3205442248425063e066c5ed850683af227c33d81d687330bbc178870511c21ccc5f141d78b8a0eb42e688a109e6150c306856b013b0e641f3408185de0bb4178823f096e133c38288e10e661c8c47a81d7058e02e4040809c8e5b114c5ae87671042288c247847905a21a1416c882f0f020bbc178872d17022f3c3548be39446123c168868505b20bbc178823f11ea1c040eb8597058e02e401d800109d3000c274875a97030bbc17682f1047e0b4425784b711c22e0447a81d70b120b1c0588a110cf622425c0c87b179220fa5aec82117c10d1e1a38b811041205604480aa900b17440df417f846205fc0cf434794460b6423c848f100a1dac3cd898b047e1e3c168825d009a23d417782f10c8a228c1fc88e1084e10ac18f83dd102a013c0088bdf068e0d5a40ac8a308962122402c45317c21dc440a876d0e9e20bc3c082d10d0a288c247847905b20bbc17682f10c8a228c44283f917c61aa42e28701118219ec5ae8597117213b44028be5977218da5aec82f0d5217143c0857705de0bb41788453047e13cc57f81b916ba0b1a5f1c2ef05e208fc16884af096e238447a81d70b120b1c46080b10cf628425f0c82f0f02288c24782d905de0bc411f82d115921e3c5ec814711ea1c1c16388e10eb212dc0df87010d512f7617782f117b92f7e564878f028e23ba5eec645101626543c788f511c212dc5e74bdb826205fa5aec8f50e0e1bbc3a2876111c21f9c39985cd017208c42cc800102a22d725ecc23f0f1e097437780310e6602e25e7c82f0f921cdc5e788e097ab24a43c7472d905e1f24399872d0e0a1cd425b8bcf8762048426c405b800e016c431848b144620844c5876b047e0b44320825d0fa2233c02c88bd06ca213202dc0070cc62f3c02d4495847e0b44382870b0e662f5451186850926125437f89378f1e075c49b876697ab08fc410881b0ed61df45ea82c297af15840df405b8916288c40d89430d5a12dc25c86ab05a208fc3be82c1040e0b0c410876b0f6a114c5e8870511c21ccc05c805b04c2104c09584d097930ffc2268baa864b051c19241338972122c511882113162f240994bd5847e00f412e805301712f4e1308413028e13425e8c3ef00a6104a5e4c48b144620843da88250f9a206c4a1876b17912f3e00386631796214a5b8cb7116712f362458a889797122c51188250f9a206c4a188210ed61ed417782f1179308fc1688ac9007a1e3c12e814700a60c961928af1896e2bc2192c70b064a2382003c00710cd2f1e26f886e978b0f241f34bc38cea1a6c34c85b911f1287638588e1125e2f0c2688a1c9787015c02883258dfe0c943734bc189c613843734007800e225a5dfc92f144213461f683ef0dcd020601b808081471dbc39586f90eda1e7447e805900220cb410584d101452ef62768518977713ac4ba89f9869e246a4b1c13d039125463ba882d05021ab403d8962832f)) (q (ReplayFast.packedGroup 6 0x1c2668004832f2d3455440ff88960d8a002c007032e001407f83870712223433486ad05de0bc4322880b1026262c4ca87cd091a2f7423e84d515e2048609087050e710e261fc86690d5a0bbc17887150c8a202c409898b132a1f342468bdd07121c1439c812109b20e3c26a438990f21aa41d684c307110e1e33486ad05de191c5ea880b1022204c4ca87a90f3a1f3451284cd072622341d883bd11ea11f4269838708b2117415d88e3028e2b221d8c6a900220ec21c9c3f90cd21c5435688790c8e204c3e6880b132a2894408879d17aa1aa426184bf07120ef447a83e116ea0e4c26943898cea17142e88389112213cc2ce86370ad6094c128837d001d0e2645f84f30c6e094c128800f069e00ac100c18f0a7503fe33480050d5a065c07f82010cd21ab4354864717aa202c4088813132a1e743e68a25111a00441d88ba316ed03fe1fc86750932284407f86690e2a1ab443c86471016265451288110f3a2f541c486a88ac303740208072871319a4008838907622dda246c6690d5a0bbc178823f059e035c068825c81ff19a410086ac800b22542598197081219a407f8005116103fe42980ff0c8a202c408879d0966065c3348bd5091a1aac2b0888c860f00441834561932a28943bf84af0cd208fc33a8499142202c41648207002212dc25c88e10e1e23d43ca83e1060f0d6c183835c891b2f54322880b132a20443ce84b3111a289424644cd8bf61b7a246c4af093219d450883f905da12dc43c8b770713025400883e106b60d741a2831f088e10ac04780dd00e50c361fc8675093210942138a1108da013406e804101860c541cd825d004e0b2c1c0825991d21a7207fc4b7097212bc0cb8669047e001c07f86d9109619142fd8bad10162024443877f11d60bb44728b1716c60a040118039006e1fbc3d582c90ac2175207fc3890966223423c80ff095e19d450880b107f211b433488370c8a2eb4225880b10a21094213877f15f60c541cd806d00c60b2c061869d004e23a41c040ff8c8a202c4ca80d7101223ac408879d0efe26445ea84af08f219d450880b1099a12dc25c84090cd208fc12c86ab05860b2416582070d3a238438787190eaa23d43ca8393061a03fc2e381bf0002051c02f825e81ff03fc5b1835500060d2206bc23f01ad0e26259888d095e08fc1fc8389109619145d6844b1012221c47582ed15550e261fc84af093219d4508846d016212dc25c84af0cd208fc1c488370c8a2eb4225880b1012204c4288427084a1dfc47587cd11ca2c5c57d806d07361c1416582cf059a007c39c869d0b6a24a442e43898c8a202c40987cd0efe2f5425b84b90cd208fc12c86ab05860b2416782070b062382186c5ad0b3a223c4488151159d0966257820185da21e45d6883c81ff20f45d6888280a708fc12e82c30582014c07f8984832f065c5d38853126a222c33486ad03c22c34457848d09121bb2064c7a307d603243e487c70f6a1d743d4841108b20c341c4836c832f08040cb885304b21d4c44549978b461a723a9c48d09122254376c0590cd21ab417782f10d5208fc3238bd51016252c4ca825f02a2051c4cb87070ba20c44376425984b2222a06bc2cf01ad096624688950cd21ab417782f117aa1d4a0cbc85304b2222c44a84b708a62f5449783bd032d08061008abd10a6222c586c6690d5a0bbc17888950cd2191c4cb88130f9a2bc255ec25910a529e627985a30a39096612c888a944b08fc1678a2484b3114c53c8259112913a63aa872f047e05440a381bf09a22efc16487b109d202e212cc0590cd208fc323880b132a096412f4a7985de12dc25c8997112928762288440864b19a411f894b132a2f443c7832504bd265e02c823f0c8e2f54405894b132a097c0a38a1c8403214c1008935911624d444a493787fe022414a829915ee094c0c7800f176e0d3c4ae49358cd21ab417782f117aa24d43a9c64510261f344cb420191161d4c2298895032f19a40cb8200926b1914481803c92532d3449a47538d4e12dc25c8669173222522c1c70b11ea1cd42c1419b833620ba272c5cf16f90ef617882ef11c10ec61d883bd06b50e461218abc800f001c43343658d5a0bbc17886870d06134c57882d3072223da003c00711310d8e1fb8089052a0944129817f94f2003a02dc48b1619001e429805b000e198c0bf80550eca0d8c4e588af06ca1d9c3b88943104e139435643658eca01543a984090fa222a41b288410ab620d6356882d12ee133a0bfc17f0ee2209c402ca230fcf11fc446417f8ea6201417782f1047e0b44564878f04ba051c0bf847f0966288c40d88250f0e250c3e687c18fce288c41287cd1036250c068caf109aa1c2c06887c082ff0bb443e8b5d16de05fc42048058ed211fc51188211316272c44a47e78aba013c3f2c4b315e2134c47088f50dce0e1c1f884588ed322bc395892903362f823a9c23f05a21d4c3b2889b092b122c511881b0efa250c16086ab0d5a262410384b909291d9623f84b31446274435647539796222a3a6cbcb1136228c39bc47f0e56288a398c0fb006e02e2396c2d1047e09740268a2308f22b5202dc05b1131076e0a6878f03b61da40d0472b9042066e4c589ca80b7016c22980070cc6066c395885507f208fc16880550e5a1ab4417882d0ed625dc3bf8ac904ba288c16182c103a6) (ReplayFast.packedGroup 6 0x19a411f855d05a20bc4177811b111a11fc02f8a228237046c0cbc54312e5046e1fc82d1047e193c326811b04ba24943e8804d028a223c213849b09d6247208dc6690ece2c642e28b3905de0bc43b888270e02224433d828481e7247c56a803f0731032e5118a7709a501b623f8a2280bf208440d88250ed61e1c4a187cd04ba24943c7804f028e1f92017c853000a001c01788970dae017c449888b111a12cc23d806d019320cc3e68a5e80db11ec2598669047e1ab43548a5105e20bbc0f085cd0192238202fc05f00da224c4178777047e222c41e80cb095e0ffc5e4844d08822ce45418878819719d40cb88330f9a20c43fb882d0efe20bc3bb876b0cd208fc3c7803d01960f9452f84d90c0617f423c892f045615dc0eb869d01e60b2c16140cb907a17342e780cb002a0f9426c811b01ea0a0443c81db8112113453a4197907a0b9c59c82a70781032e4708705125e1ce40cb406d912601b425784b9096e19a411f888b107a0ffc5e4844d16722be443c84410b9e01ec38588e112a20a0439a89950ef21e3c01e87cd125e24a2036c6690d5a2cdc17383e31079017e334823f1126017c417883110661ed43b587f70f9a1e3c512888b00b2097c0a38bbf00da12e425b88e10b9e08ac1f2860280db01643b587b504be160c18f8151111e0514188875d09ba270428d405f88a619a402f86ad0d56262425c85cf0b8e01b43b5879b0f1e289406540ff8a7e2eea065c88b0e161bfc5a680ca80db19a43c0888b0de2238400883e50f2e01b43b6879d16ea0d6c190834880db016411f803d0f1e13a412f405f85e20bbc44583e500da12dc35383bd00be0f9402c87c90fea180c116892f09b6047c19288f50f32032a036c3e5002219a435485cd077a01b402fc76b0f36017c065c32916e901b61f287c90fea297c497822d03b61812017c0cb005e225a02fca250f1e23d2017c005000e0cac07f84090dae20bc3b5889310661f3441887f70eee08fc446883d0966113c0368b3910f20a0413f878f02ea00541f2802f02a206544e081330c0500be03d823f04be2b24026802f059e02a402f811b0e3a135c23e86ee826717142e3853509e62242036c44f09661dac153865900da00541f285fd102a15dc026813304c20b2c18684790d3a19cc4488579138104ce0a889c080db113c15386590b8e270444881510ce600541f28815009a01b41308bb305961a7423c813281ff00141958669111a20f425986ad166e0b9c15380fe8657001c00286d7065622342598893105e1dac3c78a25047e0fdc1f0432b865619a45d386ac86571b5c204866905e20bbc44688930966294435488910b8a17341de878b09e6004419583e50eda1dbc3a7879d0f9a0d6c5cb834502a22d1a195c0110b8a12cc512878f11ea2d345d187c90f362dd41ad832b068a2704299428589e6193429a8285031a18dc40c834787fa003a065c0cb112d0c361f2813389ae046c52c40cb86c60fe40028669047e001c36b86750932032c355882f10621dac3bb87f7112604cc41e844f084e1094026830d10f209fc12f825d032a0b2c51985fe861b113c153840b0cb104ce11f8449012a126433a83f9084e1094186804d0ac2097c12e847502a20b2c1e6888f153e1a72065c4990cea00141fc8669047e171409980cb105e1dac41e844f084e0134036825d1766292a065c3f9093219d435684af089211b45088427084a0e6c18a856100da018c46980c3004e003c0658acc8267171424c8675000e001436b8669047e025444983470b8e21e444884f300220f94099882f0eee1e6c13f838f06b504ce35684af026628421a3c34711250f0649b883c86c7001c002836310621fdc417879b0ed6225c17782f107f208fc36b867509322ce444983c1107a113c1538427084a1964026840b84ba097c16581510d3a144444743c187f2126433a878f047e02545128b4d068e15f42bb869d05960974026842b063e2dd21a3c4990cea0fe42e3834686c70b9c33483c106c612bc3538669107a2eb457c436386c62cdc1f1c2a7126d0f06334809506c612bc353889715f21264224891f1526023c1ccc44907f22b54212856100e60c4c508846f003619ec1e5838086c70d8c24c889686c70fe444b8b370dae19d44498a51068f2244279863704a60944007837d08ea04ce2b08ad481030d8c2364005800a020409942078b36145a099c85f05a219a411f8207068e228c2458a2310361df44a182c10d5604cc356420790be0b44334823f081622bc5a984b30eca288c17882ef1042206c412876b0f0e250c3e6892504ba1e3c0a387c08267081c0994081833600141cc808110ae11fc54440818cd2114c04086ad131212e44e5866900aa0b44405897714461a142478716873300145e6866907320d1c3b283c0868f19a43a68bcb068d0e66002866907c612cc20587690731102e2048669068e01542048669068e1ca21f1c4090cd21ab41a387370ed10c46188840b07c6134a2c1c417082a122418844cd880e094c31b448d87ca2dd222ec53d09d616b428c439389020e4a1f0c40910661f34417879b0ed600441f28ba316ea134c381831f08f21e342158b1b009a2852002cb9500090ec612884fb0c6d0e4e059845a800b225400380050db50e3e0ba89e28713044402543878ac211d2002c00510a50d8e0888474800b)))) (q (q (ReplayFast.packedGroup 6 0x30a617c6cb18521b1a54cc32d153130b626385f10d8d30ae10a81b49853044c48c4c25844200aa1ccc66307311ffe0c98c248e330fac38c400584ae00123bac5850ee912a612987fe894b129400d84a8984f064c0f04c258d4207824d4c65f1351205633188148e3308fc38c40058d42001259ac6691669242611f890896ab0fec5aa4af98cd22be25e5c6390d51158e26f8562871f198c1c746d98b5e1b62195c66306550e4e3378392974b19ac5d24b3d87aa2cf2372c6630dc9287e26f8a1e96e317945b84b4189ee2d0238ac6690e292bee3348afa964319ec59049638432258a287c50f17952c4609b8b10877701141dd49178bea245c4cf85369847051406849b78cea26da610c00902c62b8a60fc4b308fe134a60ec42f0ca5306e1258089053e0a5a60cc00900e51cae245872b15852b962268ae4982f198c55186e4982b198c168895498270ab44e7426180b20b441304c1195aa00fc48f4c0f827e0642606c63d03c1302e15789289813054451789471591301e09b816e927b0ffc49e4c058a8e1952601c009026a2b8a600c32d091628623a1c17b0e861d7c1174bff862614ea379c4df0af21bca5fec00b00e529f653e86aa97f7122c5614bf984961ca25fbc13502dd2fd62c786fe97e7184c2a186da97e3167434b4485890e121447a4bef8012030a5f6c493065210425f5c53f0ca92fa60b1827897cf20bc41687b512ee104434189eb863e27aa5f1c12b058d2f86551868497bf0df423648d78a82235a5eec53b0a6606a42a84bdb9012250c41a4bd9823a13525eac29b03520a525e9c5810a09125631c84949433162c50c49a98af626a25e7c31706811ce61f2832d0bfa1ce42814bcd862e0cf25e5c31716352f260378426977f092c43c4b5d8a822d7254fc54f054a195246dc677153d158e2bc8562850b236c1424bbb81d627fc5d9c00b00e90f8e13b827301d207d400f41ff83fe0f8a5cfc6830d0e164416a86fe9733088c18180270bf12e061fb8b80972f13c428e4b95880e130c0608470970311242124b7f875603b400f417d87e205f25bdc67311d20b7434d4b718a8a2d7e0c38534861f165451d40d3861e134c26a83dd01a623da5aec5450b852d3600b87e90b312d1e321890514511e0e1fc878314212c6e1d4833c96330e6c1bf4b1381be030a588c1e503912c36317827495d718ec11e8aea957f13cc2f5853a957b09d413c82ab02dd2aae1f288288293053c0a488ee9553052c120825e899f016426740d181a2249254fc5eb0d91254e2a289a6899f0cb44a984ce9243130c220462581220a6a267c151099e1894490422787b2089c3084a8f87ee18da4eac07b13a92a2633886d30d951bc62a386f09507062414b4a7788da0f542b54a7581ee03e43564a598522111a528c6630d090fbe12383ef0f55292e19088ee948b120c3308686946719c431b4a1587d6120c20949e38916288a085c0a9021611024d6c5450a6926ae39f8156932f171c55d4985864e1baa051c059014525fe0a88abe92ab01543424937832214ea49ac5d10e150bd631e82f505020404356432585ae0c92497c3f9085524a62a3865892130fac48449238c5a1b1a484c0590e31240e321875b1011238e33482f11625234e2e689ac906b19a4356482795461a0a40ac2d10b411fbe331868285e70bcc58b890e89ff25dc341894b0f5613fc20847e58bce131c36347c18dea20ba3cbc95506b11e5627084e30dc5028e0a880a304bd1e3e0d981b7042608da267c151065a248412f8623099d1e3622682af0cad1e2e05780ab020e048a3c1c3cd08e91de608782fa8217042c091477582a629123b7c5a70b4a007a3b4c06f04e91d9616d82dd003d1d5634c869705b60b7449147538d321a5c28c80ed13b91d360b485188e7326443f9440b865a0fac20585028e6f09043ae403589e600d22cbc2d70b2e1a1239ac4e304821eaa394c2a10525040e47a81028e330b44241871784ba253c2094701898e17d436743bb821a024a081c3bb02062382104c28104120a0a378c189054a06ca376c5d90a691b6619c8a428c8f10c4299464587d6116a2ffc647120609722eac12b03a606fa096c12d02ad164e242848716ed160e40d878708b115f63c188268abb1be43d3455b83ea0b7a274c313067913661658ac889af054454744cf929e105224aca29081f26d4528440b91fa1cea1fec66905de0f8e2e786aa87c316dc4bf43c18ce6103a1ccc32b071e1bfc24785910d050e3e24882d50d0d0d8e198878d0e050cae16983258b261a12188c425061b0c54142c39b067908b62b0842a83c3219c00288988237013421540f38896109a02fc3f90932109a017c673132d001e4bb8774800b214c01782d1000a19a411f800700be1d9424a888a81a326ac511405f85a219a411f82f105de222c59c848b1446208440d88250f6a1dac4a187cd143620f457883bd17a6034425784b31792223202ac9ab04b9001e01782d10cfe0014334823f000e102436e805f095e12cc25c80f302360154267882110361dac3be825d12120b0a08dc669047e1574259855a81e72ce444683f908922eb4549891f01e6023c23c849b144601cc41084290ed60c4c3e88925001e223c0a284f116fd017e204866900be046c59c883d089e0a9c0ebc5430cb1017e204866900be046e3b2883480bf) (q (ReplayFast.packedGroup 6 0x288c15b8bad00b5013e09b8639192a1acc35a86b70c5e18b43158b2300562e2466183ad1946111c21f853302ea003c03d808910ce18e46538c950cf219c4324880b12ee013c42b806d10c1013e31c8c950c92202c4ca88110f3a1d3c4bb83050c7219e4338863f0fa214f422883370236232442583e5060e1d4404f8793028e013c373411b8c5a187c1688a2304ba11e408d47d18fa222a403688ba8fa305440ce80110fa2212a64acc95098e331c35e86b9169e330626484c719a6063c66a863304a2330266ac18f0536330c21e8b4099a7094c015818f18a9331e64a84c70992331c36482f70055331e64a85f716a132566638c9519a5331e65a8cc705ee0be45c44cc7996a094c367853118a9325664a86cf18a232ac57b8a6f198d325617b82f90d762c8c5c4800f09ea3254148853a99a726943658cd185ee332617c802a8afb0b44372857d0585200e214880300e5329e31c81890c7e332465f8ca709ee2c8c4d682f70bee2bdc29d843d18a21b34667c6710dc1329e0c48cc9194d333665f8cc305ee1b045c4853a9993094c1288cc8999732d42648ca2992b325401549ad8bc226b24aac05912a91c6602c8719112d332653782530c66062429d85f71956331e648800e998b15e439c4cab81222cea653ccbf19860bdc5c48ca3194e32ac29d4ca3994632d2661ccbf18aa2cec6548cc195e6003a65fc2f90c4918e631c889891af13ac46b4cbd8a8214da65dc4f7071a14ea65cc08f195132de10a8612921b0f5408b890c996b023c20184469967100c200800e872717bc2f6802a871b178c2f2802a826f18e409b88988647185430681ef046904de1c9824b026e0be404884c905360a540ba829d107a214c57b8caf0d9e18b43388677088e225c4488345069e14ac007802d00221d443248145101620444bb879d06b60d6418f838d13e2223c518832305aa0522658c73f0e0532be264809105f2009457b85311922111c201800e995b16c43084ca58bc217c2650c37d039125e64bc893a9893092c14e8afc9647063427b802b0bea2c8a09bcca105ee04dc65286bb0d7a00ac1a88c91088e18c42018c490a75329609b8ca105ee32943058cab8bea00aa652cca105ee328a305c9230c1532861258137053632840c78ca3898e00aa650c24b026e0a6c0c7802b0bea1b3c3168b01831e182e5c484468be319e4580443b836a06cc0f58236838319dc2f886ce826f023c03d8393049618fc59d8ca3195214d429d8435069e0d4421d843d001e00ac64282f718a20a743668671194219dc33c86710c7e15443058225038204dc3248ca5101601344bb827905960b940768427112e186402d8686995313dc653c4f5001d328e59d808f00f60e4c125828b0522063c0c4818d00562e240078701098e19c433c86770d9a328c3e1804d19492b8e5718075003205ba652c853013e210c4258841108a26362c08c9c813f0044324898d013d328e40b863f194314f4370475180221d443244c9f8af63276324880b12ee2c0a64dc18f05ee31443158534993318ac29d439381120e4a64bc18f05ee0a4a59dc5f50bee00aa1c9cb3b07260a7c1258297052a063c0c682f9001e267c64ac34d1921324e37086c699232d44200844696770a7c1258083052e0a541c982f9133e0bdc2018b89098e111a1c9c29f049629ac60d8089031e06341c9800f08060184025810f06010e4e31c818910c6063c044861d0c36186418284f5069e10044b68447114e12bc08b899f176e0f5459d88b3102e0c7c23d84110f621edc4a5878711fa1f1c322839314be02dc465853d117a0d0c28383850291323e09f8139036124d62e98934991b120c22f4c8b88922a4a644ca0f0976321e34c869709421d924a3c4d7128e1f42642c2f7031e314431782928b27169429f89750a6a316409e8574897b1a6c34b84bb8b661d92242c6390cde202c404897712860ff424284bd0b9a12ec5e544bd85e20cac33785930e162e7a242c80912860ff44058977065619bc3568989097a1c2c4708485173d071e0e3802a990718d40af82db04f12d162fb86c894e32d1416d82dd14e12d1631a862d04f22d1420c83e10d392d1631a807104f129c6318801f07c22d12487c27314e209e21b4c639121e26241b4493b8cc624ea640c49b092e007a63fc3f718fb112c2144c7b80de039407387690c6a109a5e9c4df17a531e61e883d5148d31de33d856a87c705a43a6851b07520f8a63ac1f503e609ea639c8e90ad930a614b8537185214d2638c5bd0bf931be1ff8477127a11b4636c0e1186131ae634844107ee100c03a4c69807e024a633c2210321319624b847498c7318c46886611165318e32e8667116107262b9856b043a0722630c56b0ae213ec62fc21b0391317632d8b7b18b619bc4464c5b893a127c1e0c76507812dee5bd869698b30f2c18c837e98af151c29a4c55811e0a6a629c15d168531462fb86ce986304346184c4f8a820782625c1171895313629e8534906b12bc41a4c4b821e259a624c18d001d240e26f890287870234007409d87860272623c1e30469311630d86191431310e2f0890a9883060c0d94c3f831e14d253dc65f14f62b1261ec9430f0e1ab43548459041a0ee41b44b2f89be2cba61dc24310c930e61ce8380986f044c17d4c3588ee11b407080c2986700642564c31808a) (ReplayFast.packedGroup 6 0x1e0c6724cc38c6e11c423680490f070c54007415b8f062aac1fc82e702b619d4653869706de017c325830d08da12bc35e8cf511322fcc356882f1316192444a4bf3809e22525efc61b0c7a140c43f417f9792109c634806902fd2d264828b48900f092c13b463b87f23414237415b99861e0c55580ad05ce0c0417e8223043e2f7c5f986dd095e33b418f815b15aa11244cc8547009a225c44c81e1100e186c30f857d0c76140c60a886c8c771f544a186af0b8e22422becc1510e1056e2578ced063e33544038d03086210cc31d853b13421374315815b194e02c42be4d03863e12bc66a880707f2340c6538d0586de109a681c4af063e18ac29d84270626003c026806919b6187c0278c1510e52fce3c18aab19860c0410a8223005234045f94aab804e2aaa5efccc30f060fe40568029004a088c10f8acd08da11bc3158d031a092056403881517bd34161b782e705fa2b54058831f0aa214ec189800f008a26845a3457d8c3e013c2be88729283250467b81e09a071e0c1fc802506de109c10a82230052330c67fcd010c26192c36d4cc3898233fa5a3cced198608fc5a388070af934061d083e699ff1e0c33c8cfd87f233be186846c928322f446284df128124de2a3893699b7335c6778b310d5a20bc4c5864319b533e62628c9908d91e0e3c1810f0fd91e0e3c182e319f211ba67dc8bd114e231446888cb09be300267cc117176933d6334866d11891e0e3c180ad19e90dbe020836e99eb326401282e30fda11d2676c6630cda230a64cc405080e003a3c1c21f04461e0c64c4685900e1a12674c67911313376027864096632cc446847ed867e0d0c00587ec85cb006c00e82e48f070c4c19f415b900e2264356882f0fb2140c44740ad815a33b4555802b0436088c4cf83f902b613c42898aff11121e0c566846d08622d02555c117021e2844237867b1599056e0ad84fb0cf633ca3c1c3f9001222243c18ca6911318ac67441738af61b920adc4f7015a2b3467a821f0446009467683f9001a0024173831f067a006c00e83a119ba030c0a28ca708de196c33a84af168210f4218842702b6150c2a38173124e01bc4448aab19b3201c66c88ba95572f4c28588b710fe22d42e38aaa97a71f544c889430fe61ab431e899391022ebc4414889917a23144688863109a232c5e983e5092b00444c9415b8cea196c09c8145043e0b9c67c855102b606bc14b888919ee1ab4417882d0fb225dc67d88cd1176230c24a88c899f7201c2858aeb8d0a0b4443648898cea233c44488d110ee0b445754cf9842a088c36d861299ef013c31e888499eb19e467a84fb19e533d6056867919da0fe456684c108d9336646185791191335e66b8cd899db02b46764cf38446086c2b64cf187fe11d266cccd911a133be3ea88fd128620443568643119d33b6006833f067613c4289801b0736337666e8ceb822e043c237c46f0c5a11ca66ec02b133e337410d8ce98c5e050a66ec0090056267c061821b08ea18d40a14783884e0dbe06e80c2815b009c014836f060602b41fc878309e2144c63cc2510052009c0048b21031a18dc0a18c7903960064061846f07960f3c3eb4783804e02b41fc800d00120cf400d839b018612fc237436f815a0fe401380090cf21314236878306de0f2c06180dd19b928a645d8a291191271611f89c4945328a44614ce3917e22dc464885d0b0230261688c0899bb0fe4006833d09e233742134ce18a7604fc31b4cdd8cf224f4547844b04a2282a056c00d19ba0dbc19d40ab815602b4071807699bb3374014802719c2338c1814ce7801a0024672c3ff08de030c00d833a99c7094428984f100520034590818d0676050c00e81ca99c319e426283ff08d9337e245889c99bb00a401382e3001200341a0801b018633741818cdf097e11ca66fc62d18f211ba66ec679098a11ca66dc8c111722cbc4664cd98cba1994461494190ee233c43188bd009e05444a04cd78cba197c4624ccf918e230466788a299ab232446888cd1186125445d49a993522302667c48b135133362458a8a998f14ac0a14b47968e2332661ccc310e52d1e02788c911862d1c45d4cc3809e2f7e438886f168e21b24f7c49b15a915c6315854313dd15be2b8862b0add047633d840517bd040617482eb11c1028608e84d50202028265ec2db0b6a1a62653c3f90f062b3423a45ff809e10ac02685fe978712641fc8bc30d2e168c1f080df01d21e0c23a8acd085531060ad8c408c7f17ac31f4ca38c6e32261268c7d849e003a5d6c4eb030632f25b6c4eb0a6614ec2a0819094ab016443249fd8806023422349eb89d615040ae891a8fa31fdc3ce85fd13d60d52361c16504f51b0621f844106a2021c01546bf87ee112c5e446958d9a333c367463f8cee1b3a31dc53b0a7213ac2a8463989d6150429a40b381662db2305c3f700de31f2027c63b009e21e21d6c21f03210c1630e8a54856f32a429d41bb8ce21b4c64441478c3606ea036c69501dd013e31c8c950c5618b4317804f00da04dc17b82f90d82182c5918291199904de3668cab053632bc580406d8992131c36186bf198200aa027c639026e329c64a862f0c7e1adc35a806d009e063c642829b01120ada08dc861109627f4464406d8c7232543388897154604dc31c8ca7192a19e435b86b5012218bc14a88670c7e))) (q (q (ReplayFast.packedGroup 6 0x33543ff89b5035e14a43204b47938e109c257801b098612fc5a38ba18ffe336a294c80b0a5233fa5a3cc4917aa334c5d043d7867a006c18f8d29138e0c3419f83d708de30c44c38421016218bc0d78b39168d06be1728275035e09e2694cd29074e1b1427482149a530cfc33c84c119f9349e44285509a4b33f46538941084d348e1e78acc9a4318bc315815f0286079c13c4a47948e003a68fc04f13d1347616882c69a2b13ec0e38afe910b34544424d1b821a030414d813d001d345e236894108e9345618685d909e631da61dc36f04f12cf611f8c3a910b0ffc442494182220dba442c941176a33bc2578675167a33d4056830d067a11d400d869d01622ccc61882cb0092149444c8b37105e20b44c5877f0c922bec44245258c6e149414d4cef8cea33ba4dac8b91182233444285810e2a26d455a4529932214a2598c18f176d250659e8941015a2cc25eac62f17a92cc618f84af1662342e3ff89c719b7342c44282ed19b5342e3ff86411016336c4c8852905da221a294c2ed0a5132ee25f84c30866334c57b800e966312fc2618cd3001e063457b843d1975271e46789c716612d2e45e88c511a22cc446e8ac48a5314a443f4b49919e2d24598452991022d2c55a43d78c5e0c3419e846f00360e84618829b15ee14ac294818f001e0f5c060802a92832504652c30d067a0e9c2364941863e2cf4056830d067a0cfc00d83a705ca11bc61889870842329422585450c5e250415a8274994b18bc186833d00360e9c2378c31088e14ac14d4bb5893227d259ec0ad19492c964478ac511212c7e5da8c8a955722442bd8892943322e446084df143122265ba8844850b231446588cf1516234210ac4c1163d046e440857b110502b605682850a1a046c33d8cf3111214fc10a48898cf6003468581f6842b0ffc10a46c5883a27fa10ac215023619ec142850d015a27fc21186c5060633da362c67b19e62c8468a802a842b046c142850d015a085423186c518ed07de20281f6860718dc4158c7c842b046c33d82850a1a33cc05683ff0c6e07dc4ff841d190211040898047164a003a0fbc67b00160df459e411b850a07dc189811b0a1a2aaa0fbc285015a345c24c8c810236045c23284610a26143425f802b043608540fb8ca305c1046e14280ad1112002c0068405062a0c4c19b8d1b0a7e046c23b867906052e665118871150e21ba181c50d088e044c68e8b990606267c29d4d1d88d6111a68cc4ad164f03ac076827891130a140568d17164e2222181c0270605222617e841d07f2144c286843f08820d442958113051a023c007802b0c6e086c4444b279a2e0a141fc850d1a32346c1fc8679164e02b424c82850a7e1b8417d82230d8d346e29e82849a3319e45f24d1793fe02b268ac67b07623452592c67b038a00ac27d8b249a2b044c087800f04a6012a689c2d110cd343e1ff83a70686107421f4285850a045c05683a7097e267c015822309d2343a688c4e9071a343e5e6853a996f088c65b4285815a0a1420e83f9074e13a421f4d0d8dba2662181c029060534261d3833c967b046c23b4b27804e043c5668476943322e44668a19118d2aae08b8bb5043e088c29d4285815a0e9c1a1411b81c2043c06140ad850a342419b80ad1556046c33d850d19e62cf433d8cf3164e003a684c11b0cf60a142868cf3015a3424685c117167b2cf40154d09823619ec142850d015a04745e74b278cf6101c593802a98c3043c007840708e12f3e3c18d0906750a1668580ad02362f3c555867b19fa3184005802b07aa0a12630c0ad02362f3c55583f90cf60c3423a80c3003600645e681c8850b0a14630833c9a17046c33d84f319e52f3e33d82e319d6341c0158c9908da2cf41ea8bcf18c300746304d09803a0722683c22316ae31820b9c8c1119a231c0b988729a0b111c21f844d077533fe676880b101225dc4a186ad11a221dc68286e497ff2ffc4684cf78ffe313a666c57b175d2ffe46288a7119e333446547ff809e33dc46747b991a2001443a478387360c5419d446b8112023c007845106262c7a180cc3108dd0b1646888cd10c2013c3ff415b919e0014439411b97fe056c28680ad0f060bf4180802919322b3408d86750d3a11d406f80c304a626da08dc11b17fe1e0c18080ad1932085410d82fd02b6144c28682c5066e0ce40078651084e094c31b846b0866012a328c06900ce0b840fb801e858b056c29f82c48b43225402781e0858b1e0c08d8bff0602085411180290589155e032804a858b12bc68086db0c260b9c18f8cf5199e2254324880912861ab444c411b97fe1e0c1808029159a02b464c82150436087c11182fd02b6144c173846d08de18bc33a80b106de1944213833706722b540078045017e0a5c00f81f705960b843dc829f088e33fc1a28bf3112a1924408879d023633d432485a1101620243bf8943058a3414355855711213416462857b11951e0e0ad850d015a19e43c1833707f2329c31b8d038092003a3c1c4c10f052ffe0138acd19d51946317878305fa056c05683010052087c566846f06de2ffc0058045052e18bc289831f0882194419d82e50a7a150413c81e1199f18740278ccf11992ffe180821f044614345ff800e8f0702b433c8783193211c4236810f159a339601482fa8f0719e40ad850d015a0be46618405080e) (ReplayFast.packedGroup 6 0x28f20bfc17f0a5333642948986966712fc261802a963f130c58f4b1387aa17e253bc4751a2e27bc5994a2f914a218445d80a310952056245887a8e73230c45287391175190666c882f0fb2223c2c0c581156a21ba2c0cab5145e216a292c67b14ed11ae2a181ca878f19ec17141cb811602b41e38581062a101423686790cea11bc08e800b06260c7c235855116ae111c21f81cb0fda112c0498c49111e2254292881509be230a235c315080a11b433c862f001a11bc00583130a260cdc223846b03962c4c67b458181160f1c18a840508da19d433c862f001a0474237800b062614f42a289e9063e030c00c816f1626078430d804f119a230445c88730b021902589cb13187527a60e581ce92bb223c5978896878f022c18a840500160f1c4abc67508ea0204589869c878f022c05683c70cb619e433d895d12ae0c7c2578317062615444e384bf098600ac0c3853b0b8a27a45abccd90c36013c3ff88b91892140c46e817292af19ec33c84af063e0cdc667889517fe255c5b5495d81160f1c29e831f0cf619e44e384af062e0c4c25f84c30056179429d818f17410f1e260808b062a101418b8a77010225741e384af19da0c5c1898551113212fc01581870a7617145f989e9863e27a420743c78116101418a8081062e11d40058b3300320c4c2a286db078e00a42f28d0116ad25760058315080a11d40408b13062e144c19b854112ba2adc2d04b6f8af21ce626f85c70e712d5e30982130a75103e46088b9118e15e446088b9118e103c55a43c7805608d41e383d50c2529de202808114ee2d5a5a1c3d107aa14ea523c18b0055143628688a0928f223c2c088908a43122c44f408b948e148433a8bb50d3a022c428cae70679022e04585210cea291c5da86970c961a743b2839b16860fe468b805e8a43291c290808b015a0c7c5a185430a8e0c3419e801b074e2f4c22488508a532edc31e8bdf110e14a4432485187f2109c68b867b0dba33a40f0863d16de2f3c428888710fe21944a3888096df2dbc039856108de130c25f8cd297a70c3419e801b074e150c18f8449035e0fe421380691a2e0c0426184bf001e12bc015818b0e522f4a604cbaf11692fde66c88bd1196218c42688c507ca125455a4bd38cf6336432d8ce917ee2f7c59c8bd297ef336459a888f105e1f6455a8890835f18bc0d74bcf99c621c25dbcb350c4a20bc3ec8ab5000a21b24c3c8bd11a2232c431898710ed2d0e523833e95d72fdc1728272948f14fc0454a0187f2345c6538acd0d8b009c1b7430186021102290c08b015a19e429f830d067a0cfc00d83a707f206bc68b8637084e148436249878b16302249cc15101a11b1632586c88277092c15088070c6e04ec3e1450d891623220f3c27904e60ab403a41af8c6a11d40408ab88117022c0d7849913fd06be44a8a01035e022c4ff84230d8a144c28680ad009e150423c893919020fe464482790c6e07b40f38465130e10fc295852706a20894690800f011a00aa500c08b0d8a02b410a85270be124e6321880b12ee0b1415ac6630567344c343423995561a0a045c1af0a7a0acc045867515d5022e0458bcf056606bc11c82b5140118ee49c8b74856b144c28685410ffe33b444a889903c20ffc35f82b50c9220244a18b37095e18ec487827701d210846354a0186760ffc289850d05ca15044aec7830ffe33b444a889903c2190c4048943166e12bc2378c3b0c7718bc1268cc28473022c5e781af07fe144c28680ad0472023c007825118f22b340158b43168e10f421a863b19cd08e611c8bb68ca300144384625800a21ba11ccaf7031e003c129829a811706bc29e808a839f0ffc4ae408b835e150404541cb822a32ea045c1af015a0acc5e781cb004e2b341fc8081067200942fc85130a1a08e404587ff098611bc50080c1021a007c0078447088214ac2108d2103c1022e317808b0a561892045c62f07f200943eb8a47039e030404586510095331e08684469977043423741cb804e2b34289850d0676009400e81cb07fe020431784c308de0304086800f198e111a5e7c2b3035e144c2868cbb179e2c8466d854119dd288e06b8a2299df1ffc0f08c89121d036e06d8ab897ab0b44472886494ef19ec1bd8a76979f19ec0d7850d015a2f3c1fc8be4979f2c8433d8783179e2f542b9825115ee346c08a847299b719ec3c18bd507fe020265dc67b035e143417282e106760fe46514c6585822d2607e80b8837f0b1c1618205037d0f5e3318d1c85670acc05684c10c7d0ace5a483f9015a19e41eb40a78566029a5a4c3ff16912f563c18b5785c600aa5a4c67909821e0c23641af87fe06ba5a3c02b1682003a514c03f001d221615a87c2835f06bc5da8675110a28a4575c6df0d2d28a60d78bb5098233ba0d7c3ff035d0b8e2b5821d0ae506be17181ae93eb17cc5ab414382b2050a4daca2310e10d06060800e85c719ec59084f305c60c3419e8ca518ee31942f7811100550b8e2798b210cf627d41a082e3003a15cc04081c7039106be1ff81ae8c83140c294c8dd0dc90f5e26083d68a4b33646768641101626444bb8a290a062baa1ebc6cf1a4611b20d7c885015a349c6848d29063e0cfc1eb8cfd194e3494257811108420cf400d8c31157214940d78b4887af18bc19f8d29063e0cf44e383d7095e2d1c2108cbb035f)) (q (ReplayFast.packedGroup 6 0x30ca5cfc00b001a09522b3c04f0acd0cae1958b9e991b0bdc6464c738bee326a4b2c04f12c931be1f58c7298ab19e4637452586fa14925bdc67316f52e3e1298c5496332c645c748db8bd62354279867711b6269436384c9133e14ec015821b0aea33cc1cf8c5880a70efc0294c3d8cce30f2567c5d1159d254631e8950973f198c5cf459389ee164a180c3ff0601329e66b8cfa8473198c11c48298cd220a2646c5f719812e2e27b8ce093bf013c002465f809e2e2a2cbc04f13bd131632f8596881f13142074a0188462802630c11718c127ae00689ea92cb199c4b24c738cc23232637c4c118dd305611f8c148de7013c3794a27809e289a292c4f90a490a1633c828487af08fc1eb41f783ee04724fac67713e9271633189c4970b0fac5c247d789ee1f5a629c4f118a530b633b8c2c978719cc63943918c7a0e425ddc18f17112d2e2788b4a963319d45e146d988462eea082c4eb0db1036e08280da862b0c5458c4b7f83ea2dfa5dec5a31779311627685a30a2e311428c45658cea13b42d185650a313286662889098f322dc438884701462172610cc2111792f165e2861694bb22d452e885a98e30ffc220867b09da166c31b8519008e04e4007436b837a0daa636c39f0a2d31ae1d3851698b7058c48d4c458f060b8e1718b110ae530ce157865495830ddc3674a8b88e211dc1ce838118662a2a53bc2a10ca90b9644e886911421fe442a4277848621e206ecc010c462b02020c04104ea09dc1728a768083010406e80749203240413a4b83970620f261dc86d0af221ba619c00b080e2ab423b4c2190ee218c051884c980f15742084bf783e631d45fb827297ff19d436b8cbd11f212f225dc4bb0d352fde021807497e70eac2e1481f89e2207a5f8c0e115712f7e1268c2097a728a43e14bcf98e21a0a5dbc135001d2ed60058092974311b4636847696af04741a089668fc31f843f84b4b8b72058428e4b1f82d6147255bc88b10ce298441e4aad879e0e02545c00d09de2ab2542c49913a50dde0138ce48187009c0058377018611da53bc1f101be007a478c87b10ca288441d41e583ca23c2231c37d023a118c3284a4f8ede271a3e9c37b0fa528be44786830b16224a50cccfd13a511ce00d83ab08e52846082802a93d3176c2cd89c6878f198c1e3492f942224bc087836e93a728441b7892e938f13b4679856d16221472207c67906f60b1420788e693531b4c2ed8a9c858b167c162495d8cda1ca24abc2f70d91237e5928cdf0a4228e444548dd9a26294246ac67909821b1a320c4050c812306042800e904f12641fc86750d361a5c3b283a9073e1fb668b892e8f7f19d462d8b7a8ebf31d4640473981c6039413a42118422184a394c23f0eb511ce2368a4f08e51aae33a8499141e2fc434b898f1596037c653892e875f26444ca83af0f550c3e187862317d9165e3ba88dd0b2d1a1624785951585194633d800d09f23282321c7650d39190627c87be8b43079460345658aca05ac47c802e8acb07c42d184ed02c61d941ba81c88a5322fc5c885fc88d72394441446388ee03843b740838106003a230c3f911a9103e0708476845b0d0c640822c878f0b4411f82c0868732045084285850a33e218bc9d30d550b161bd85dd18ed0a1e385875f04610a161bb800e83970ddc015416f803a30ca056c4ef09e2003a045c16f074e072c045853f042a13a4645408b815a072c045863f0cf21b3c691852718dd022e0b7828501160c4c24f8675080a072c18a84771862002c1434285839605bc18b862f0cf6022c1898d0f0a7a0cdc23c831f050a187402788a3118e26a446642858a7a0cdc2a08513074e11e41428d1902b60b143288a8b0c490c5e0e5816f074e0d0c274808b0016101418a831686870d0c19b808a8687072c0b783a70f060cec005840506260c5e23b80e118620a1e0e780c283cf2ce444c40a7802a029a0e5c1e7039605bc1d382158a7e0d0a0f3c16f093210740e584c30982079c231846508c212bc1d38479063e0854274833d179a2c7c221800b0c6e0f1c2a386dd0cae0a1c04982ad169619045b5888f0c7a220c6228886842b14fc0e541e78a86072e260816f08ca072c10a81e7074e0d0c2a085a10dbe1d5215cc21d043214ea0e5c1e7039605bc2328461095e11e418f82150982335c15c8cd91432209c66a42b999ae0c7c6678bff0a82078455b8b35105e20b44c589770c8623344608a85118d08560b783a703ce14f41a141e78396022c189816f095e11e418f8337083a126467682b91432013c10a81e6857305bc24c841d01160cdc0e5831706260034005846508c212bc1d3831f042a130c15c8ab31a150ae655684430c6e0a3c68841e799b2271c66a88df081d072e045831702de118c1e38b3282df022c0058405062a0c4c0e5895702de11bc0f3853f13d21fb20f3c313191505fe517887482df130423584af01160c5418b852503960c4c006800b015a2ccc0bf853f063e0d0c00d81af0a8e33b467d8729003a006c66c816f05ca079c294864103c2063c30d853b0b8a1abc448895d0faa23f43f088230aca0ae4342472999b21ce4464417f966612bc18b8313062a1014006800b063e0cdc53b862f0a8e2b540268449088633640128ced02fe02240c78bf70a761ca42e286410d52187c44b88910afa25744c889878fe6) (ReplayFast.packedGroup 6 0x25dc46f8896956313ac6264a99898219e469c80db8cf2130455880db0be6026462884f3043e086c29d8aff068a168c45ac89319ba20443ce888b1532223a06dc3ff004a00a426080990cf231442fb82f7043e2e5c69a8c39127a11041b7834508a2036c449888b19ba20443ce8c551169036e27586390c6e328c06d80a698ab19244058991186b287c4474ba1923a059c00f4b97801613d429d8405063230d25bcc4f30a8e2d7a5a4c48b056525764ae88669517135c4474a858542092c64b4a1987ca2282086c69b021a1a5a4f4c025005218fc2798d1a93a7048c05448d591aa11da49cc99f09d214ea497c6790999239e021800e91ab0f2c18c8c389193058c5cb48b98af6305242fc4dd0c6d156e573869c88d305ac5bc440f8cf2324a163c70b07310a365a482c6850b2674308416189e2058428c422d87c2007c34e81f10a31043657a855a813319e4260810d0c7e07dc1168099050a14f44f4841d18e10266086822d09e60fe420784c1135218fc0fb85eb051a19e4652846908f2126c64084970b3e0f9c57f809903c6003c30888010a8a232445c88cd10be24e443948c999ba202c4bb87e1856a225a234c63f0cf224ba116c10d098208b46a382858c7e13cc1fc867911ce11c4497810f1a7a346a116c10d098218fc0fb83f90cf232946a4410d89820fe408684eb045a178429e85f113da350c68d422d821a13ac26083f90cf208b41428c81093211a46a281f3174210742204469821a08b42fa867909820a1424c8ced051a320423c85c509d60fe469e852718aa111c2348cab151605ac28e857711911aae3f085fc850b13ac1fc863708da11c46918d3f0092274c5378cc6845b0434260822d09323502116c5f10cf213ac1fc8637098211b42388d3b125e043c024802b1a7a0a12086c10d045a11e4355828d1a29072e260867900520d445608cb5039508b608685e10be213041fc867908da0c34497410d821a1264676828d19b2235423c8d36821b235426083f90cf211b4238830d13a62e540868ca9039e11041a7800f08962ab400e83f90c6e093411648d591aa13041fc86791a8628641a68ca5150a350250cc3f90982350c1468679005634e424c8d3a91ab0a3450c84790932336467688d51a6f171446448d589320a3437088d4943313041fc867908da11c41868d370a4e331c50c4d37898234da6a4c63f0cf224bc6a3c6790bd61b1c14684990dc135162758cfd159a145c6678cfa9a2b225468a83b29a87009c69848c9919233744638d1111992326405881112ee1fdc4644d418cf20a346494d3f801a04e4556839f0a3934f6288808a9a770fe42368029004a2b344e948c98d0628f44644d398bee324a69bc679125e1b3a68ac977185f2c9444b46ab8da61aaa54ac57915290d3627a834c850b33f427b82848afb061c31c428d87f219e42608449123e322c1a8834f185e1b4436a8d3509e617ac596863f04763224023800f05fe0a344cf8d1b1a2a048c0498c570c9a15dc00a80af009a225c2be89c110a61fe44334d3597420e0461c801b18610d9e326808b06ce16ea699c1870a7134c633c86cf021e30e423b8d2f8632205a49bc0250cf21b3c0878c3908ee003427a8319126d2b062fa8ac096e71b545b94d2d89ea18da68ec2511379072e0e58c349a2f062421d41cb83963474007422d87f208b2091c12301c6039c2134c2b8016003412a8818836b00ac61281b497930ddc17d899f18551d7e1fc8d1688c3113c1fc8bc900de0ab43af844f055a118404586589a2f345c2134d2b849e18da5afc5ef16bd1f4e33d85ed0fa505b648d8b9b02da007419d4d2983120a946148afc9a4f33f418c8cfe842b08540454ae395c61f0a692c5770a2e3362690c5ef0ae9185630a886c8e731ce4091434d8bea0d342994a05940a00aa688c3e5179d0f561e883d50a6522d645a889e842b0ea410a4213842e084c29a421d8432087429a485d916e211c267885c9a1334244504615913a344430a47fb8ff622f268ec3cf07961f5a68dccff133e246429a48b5917e2a6445a4815902a23c268cc4f7001d3446436823d10fd343e453887710c6213426788bc844314dc29982210bf1342e2a381870a6d34262e3889e9a03222c650c88f1122137c6504cff8a6e30942994cfd879e0f2c29943d38a6a0f4c29b4c6d976e14da18dc46f06360e6c6364a7d8cba29f267dc1f30a2e0e7c00f43178cba0c5a67cc23d143507ce28d81f30a2d26d61578b288ffb1ff44da4cf7803600642e145c187561702677c875110e08f443a8a611095334e04482a719a629aa674c54f19bd339e319829a99cb185c3068217046922ee43c883d10a6223c4338861847a028a0bfc8a5109605fc43a88bb10c2189c2674ce3810a110a670c6d7153d337e15789ce9843229c43b823f184130e623b8c3908e132864498ca1111d30ee61d88708a3f059c28f4cdb893e23e41f08cd582ce14620dac21703690606044818099a7267c14b405580aa1a1a4c2c55d1441091e3da875d0822091c1228984999f006c00c85c0998b00640b5891c87c7153415583e2998714740458518823f047c26a4cc182de2fca65ec6630cd223425b0c66904862d8225dc4bb1481081e2768206946f198c51b4cbb9436213230aca1b1085183e30a83a5874a183a64dc4ed0b3633ca619c6d70a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x145c4f68c13049e0f8c662899d19ca1b5c2a7825d03ad153e046824f0892193c218833b0036049c02081188a63023429881910a9e27f22f1c4eb0a86145c2f285e30e9a0c4c015853703221ebc048854f822e260a12ecc8909d62da44f6816304de003c12e802b0bca0e26109828484bb100c04683890881059e2a7894882bb059c257891f00f6097415a847915aa013449b896902b90976349882082cf197422483f702ce013421384790a5901ce22483f700e6109c21483a7067a002c1898b550126045421f407388920fdc12e84af1916247c01f880300e60c4c00d833c84bb010c026889902cf19a459b882f0ed6225c0aecb3d10ce0b4412e404388920fdc45a892f0da2151c32c8cdf12920a940ae816708f2128424c868d008613cc27a84f7179a10a4514891f095e226431c88330f9a14be52f8892808711241fb86370a5e0f54265811508860d3c19e84290086200a297c44907ee322c48f834f008e0cf440143878966297a11bc7470721059e0ae854719be24bc36884490cb20a940098949116a0fdc5c08ad5061a0e1c0b3836f06260d4419e801b003a01cc6088043095e132c0128237036205d429786370ce6226459e8639105e1ddc43c863d05da09fa349c777126d18e65b5851f8c7a21e21b7c3f7088610fc08a88ee82cf068c0b3833d179a2c720b3c01b003a01cc004817082bb151c66f892f0da2112432c82a50026252445a83f70a3e13ac19c83370c722b541b7891f08860f44349816702ba007c49ec067001d1a4e19b84eb07ee2ef428c840d07c216e4345838700ce29cc265800f191e009411b463995d21a4c66a436f945231a40ae836f030600945de85f90c71147e2a3892f17022ba4349851e926f0e4443c438780be126433a8386925f151c38848ef98d2024c213800b11ab128419e48b58a9e1f4e36b87108ebf16345fa4743882a104402c848b109a30cc46846ab811202aa240c5170c961a7a08fc481023d016e02d88b108f62292120c7350482166433cc4e70f5519465bf8c868c2f151c69445f199fa0e02253c6330c6a0c721d5c3ab094d158e317862b15fa062461443c98066035447740af80e20ab42278c7b015d085e0ec8029042e267430641d98792267430b4129825207f40ec87428a5b2cdc4e882b48a4f18bc2248b81061a1d7a260c6e510c904fe09f862f0c6a18cc1e985350bde15a4040802a88e71ae435d8118869b13b43b7851d02d6058c0e4839d003d0c6e33a8a0083cb079432842b794de111a07bc077097e10c411040f581ee03d414041f780ee2262075c8a7065a22f206dc16b0a3103062a0874c81631eac4ed827e813313ac6514077813219e426080b100ee0304075863f0bd613cc0fb82b701b62e5c3bc83ff01fe328c238814508f2225c068c0d110cd0ade03b86790982026407585eb0d8e13cc31f8c43018202c415b8779186e0ffc23884410636192c29a431b82de33044b18afe856f13cc31f8679172e0be41bd8b2108e61f4a075c679098201dc62180c101d614fc2758d4507fe18dc2368477056e2fc206dc09909d614fc1a683d301b6246c4978bb6856f026403b80c101d614fc6a284eb098219e4236847702de170405e8c6b003d03ae060809900ee130407583ff056e178466c85c50cf2149c23c808106be328418d4527813201dc26080eb07fe0adc2f080c119b217146768ca1081d11462a38a48881f22944508a19179d0ade33c86cf05f2009c49b8d3081d702c4075802a818301dc26086790da22b1c36585eb01820ada18dc89f1142227450c866d0d56158a15bc077098219e436889a3016200aa03bc0771129072e6578cbe821f13ac29e853281d7009c1ff81ca80ef01dc05886790e020d442fa893d01d6332c14882b681d7130403b80db8cf22b02053cbf30ca101de03b84c101620ffc01580db013219e431f85eb09e62e5c17381f702260424087840f088211dc238845106ea12b40758303186a029c0ba89ac81b71304058807713520ffc01580990cf218fc2f588db03ee044c625893d093a1a4c1a2833b138e22d203bc4c1016200ac06080770cf22a62060c3ff0cf2044c08788d5127901de058802b0be201dc6558caf127a2bdc5c78a6e80ef02c42f884c1151219e42e283ff0056026406d85271a6a30e449e84411422030405e852d14de11446268077014e0c6c6504c4d849a26da293c0b109820ffc01580991899036e05885f109822a2433c85c507fe00ac04c88a118aa34d449e83450a4e14b450c864901b61f444084c5581320ffc626c34f039e10fc043845097c702e45f14c35809e2cf466e880911d609fc43c4bc9827a06425cbccc90c7d2df6027890295331b3c36585e10dc1182627b87c28be7172c5be45e9831218e218dc4eb0a82336c18d80bd07c2156c11645c3986a22421b7c4f703060f4a10dc32911ed036e451889f07ca2a5444e40b18982026433c80db18a217dc10d890b158e1b1c1ff80b109e627a467985750a7e192c660839f0b8611042388019186102c606d84c107fe026433c80250bee314410f8b970d8e2b1c17b82e7005234d461c844101620dbc325844d0c9e346c009863309d613dc5e487c302fe237c40d877d138a219a06dc895098219e406d85f3153217c436384f313d2182467940db8132036c54c85e90be2087c5588cdd1016) (q (ReplayFast.packedGroup 6 0xbac174847f19ba202c40989770f9a2c0c1c7893b0b12161c06988f509620402185c77302ee22642f08077111a19dc4488671112e21e4027895f02ea2ac44c6888e82ef189c43c862d0c56196c02786a11672337440888090f3a250c4758af90e2a2624046839105ea171458b84af02ea01ec01c8b630e1e111c1a285350a8a214c0bb80110dd60c2c1ac4247848e223a3d6c13503211e4e334866f11321e2e03b888c8e8f258c2ba47398a9a235c2758d290e3b094c1288a6e8d6332043f6420d8d52083435646af87ca11fc5e746938fc60d62348c4ed0b4619cc34b8517074e1d4a306c32d045211e420a86970c46298a20ccae90832320a2f2c2a104e9178e494896f0b4116c617386b10c321aba2ccc47b14be1ecc56d457f8b162c0a0d5cc1303b6306c0d580148abb2c1c44e44bb8b120b5c58541e392962b5c3d541b183c606c224ac47b07d602d2228c5ad14810f661558196874b10a41d38ad4810b021c0428a05001d019603282130bca0e921d5c43d022a33fa1a4c63d00090ca657a83aa861f11ec1f589d908a20c3c45e884310b20f9433384b30022297c3e487c70f961ed43cd87a90fee2dd41ad845906520c841da83490f261e8c1b68baf0afe23d402b8412861f11ec1f589d9065a0c3c208884d129612cc38943b7831a00fa187c47b07d60cb41f284110f6e252c3ce87c716ea0e1c4314297832e0a5c150830e872b0cb41f28495143d02be22482ad015e01bc3c541db855a092c0ed8a6b02121ce2191c89b1162016c63180dc850b151c12589a1197234a2120c4eb12ea035663385368067235c1a781890a8213ac1e985e9171e003c1288af718a627ea018c977129619841f58a450d0610440ef80d5072a1bfc37780170e3a1fa44a583eb08220e5433087a9065a0c842cc824100ba00cc01887ab0ab231ba120c94b08220e545e882410dc5000e3308003006231bc32283b706d905264ba834f09d614fc07f8135034605b203ec149095e01f40cb82ab0542150c36a85e118861b3431583771a36009413bc3230c1e0f9c00e823480fb01f444c414980fa226414b80070a8601dc36a814904ee22a446d8ac5115509de2a18007052e05242f086d5160615dc30683d909a61f1c3d4827707d6236c388828484ef198422c835f164a075e33b8a5a82931b5403b88210f6a1c44447888d15b6222a03ec19705560a8433f86a100fa19740eb83f904ee0a5c00385430d062c942bb803509e617640a4831918ed09de4bb82770d42079c32e8879089225420ebc1970542150c14b8007174e19740eb83019036082e4a18b3683af19743508b2510f213cc2ec863d0a6a2cdc0ba882f0eee02320cbcb7303ae2ea4516889704160a5c0cb800711162c9441087d9111e22441968b2e84170ffc2a184ba83af065c4458b731132150c003829703ae28b444b865d06021ec44a587b512861f1c4108aed111e2c94609803509e620f41a7842f0e2a0d9418188790c3a158c10588528603150c0038297145a065c44b865d0aba105c180804d105a25dc34382cb04ea09341278b2514de00d22aec32d111d0c066098411082e187402686ad05ce2cdc125898315fa2fe42548a1315c50a5e2a183011372112418085431372113418082a1145a016c12585431372157421984c316620a5a2aec54308f20c044dc82a1049628b402d804107fe0e84003847108de18ac33d8cfd0aba0a5c0c68ae3001617c400e8aea8abb092c15080070a8600fc502818d02262fe201fc7c3007e2b8a1d0c563150610cc23843018a860c044a484490a620e8225dc035069e05221d0c301055628b444b430188f212ec1d08301112d155e27a8556860311e425d855d08fe150c00387ad15aa2e040348071001e13dc18689ed140a223426183008abb112425d4557862627da1d0c0070a8628b436b84bd0c5a155c16d826d0d221d9467283a10855155e36b84bd0c5e18b434f85b5131e16cc038842b157a003419e44bb897601f45ff888b08f622322a7c79b16e912ee23c80770daa016c33884ba861f01f40038bff0a86304c41e888f10f2214c44c888b111a18f433483eb04860cb41058c07006a091e26f889080fb01f463188971132016c0038543182620f4447887910a6222c446863d09660fac10580351122137c51c8a7b0ba6208440d85d1048e250c58a870e84170d14008832d129901f62a1800718261eb41ff854f029201f44108c2e80fb01f444b414989e619ec181407d9132222c3bb87b50fb2079c41e888f10f2214c31e8243050201f4196822904160c3c208805707da05222a7c8970a63122c4454285913a2b1444f425d89be1572003c25d09d6150c0038163001a1c4448d425d800e058c5b4854309d624741268b270c0e03fc0388ad4800f001c12e834f12e9097612e80070c0e178a12ec0070a8629dc52487ac811b079c4af4065842627ca003c54309d6003c12789ed080634ac12e808d19fe00ac6128213050a15dc2d685b10b36019430786d5000e193c21a827501be012a003c0651776093c298807b0cfa27bc43c8899112e222c1c8800717f514c6201804b088202fc265408d8806150c27589ed049e0f8c6628025011a08d4298854f133a32b212ec54309d6003c20185350a6e17842f28b89011a249c2a785b105fa09722a7c24f0176155a12ec4eb0a86) (ReplayFast.packedGroup 6 0x6d62a3888b170a11ec4338adb036e223a0d9c5470c5e18d44c880e511261134009888b036606dc1558c410496093c2e181b514de003c68287ec8367151c3178635111603944498991046a1134009883d10ce01640d9822919b61ce44c0825501ee01244b342298a8e222c0728893132208d44a5844d0026223c2e1860d045203845af864f08f200ac0da8b568367151c317894b1322222c4f581830272223c0d9864f0c19028e03b81930476222c0728893132208d44a5844d107a091c43381e10146016430e888f13822e7420a424781ca224c11a824b049e29bc06a864b0a7e1efc2e1423589d613cc2e14217905a1e641f288d307e9076644b86631692222a072c54301c9074e2248154835b1a64573823482f7215c1f5885482ab10fc221836f022a31a4214412f82aa21f2072c6d70ca6112436b8653089a1b5c0728671025e2b8414b412f8dae039433986750ce206b40e9817b025e189c0ec82171152215c42080a31135085e1f5888a82ab22a442b886b1082218444d412f911e04bc445821710ae21ac0aa8840842f214c23d832d0fb6054443341d38cb62a7c59e8899111e21e431e81d3107e2104422878f07d6137c23d8c0683a721e40e9820391160fac44641d990d60fac43441d38c7a223c0e9886b074612cc5b041d38c7a2cf4448888b111a09745c2412f8c3604ba0bdc1ad120e3082072c7d30dae194c0728217097a06b4226888f10a620f4433888b02ab08fc051412f800a0e8a07dc83d10ce133c44540e58dae2a7c0ec82170d362b2c25e85b3035a03941f485b50dae085c25e81d9131e1a6c54f80e50b3a16cc06f83e901d6091a025c04b001d03ae23a8471079a0e0427a8ad081cb07644c786d7042e1a6c54f890703ce0bf42ce8cf50ca630cc25e8b3d0326039406f82cb018e15dc0d688b501d621e431e80fb09ba27b45b8802b025e1d9c475828104fe01ec0ba8119086214da097c3a30c2a137c4228a1b113d03ee59e86290ee203ec30a40eb90ee229c0758cbb129e1d0a07dc1e7167a1d7431487a70e761e043bd86f911fa21e4140827f05860b0401b80fb025e080c0bd87450e921cbc39e87250e6201fc4458509170a074c0aa4509865a14222dac42b16362f3456843a3978e21b210bc1d90b6a2ba447c86d7042e091c1d1440b8d92045c54e43a3842e0e8c11f88668747076436b83a316ce085c2da8ae911f206b42ce84790aee223c42981ed081619b4433440b8c36188c26f840b113d19b60a885050fbe1dc455b43a3842e1b5c32a83a30561102e336886f081621aa336c66d10b620dc26f89848cdb054405a8841108a102e26f840a8747113432942178dae07642da8ae912d107b6336866f1155076636b86970d3203b40ec801f03da2f120ecc6d701da00741d18ce515c20b7a0d6c6d70a9216b40ec82170c56195434b869901da07b400f83a707462b640d68ce4842f07642a485ad0a321b5c32a81ad042d076627585ad0dae15240ec421783b2085c28c49bb943e21a24dcc3ff13751e3e196883e84b319cc12c40d581aa14ca0f7c34f194506de27582ab02d203040db81ef02d21e3a4d6c673139126a600684f118b5268e19a851c862b0b8c67e8314931b0b741f042b78da22b1c365822317d60a8461b84eb0a7e256c40f8d2b056d26063398c44846b1a5c5c38698842f085c0f582349263076410b82348eab13ac5214611846a18421a6c6730b462dec498875501da0d3206dc5b901b525a65708907052d256e2758cb30802316a4a8c7bd0ad92536339853f1889153e2a787c8926f14fc67d492f96ea21322efc4ed0a2e146417187bd062a0f3c2b645dd8bba177c015491d996629ca481c4e302f523be318840107fe23a62b68575073e0dfa45bc35107aa322a0dac4bf098610c40da8d3300552276310862307d622b44588c0111510c8e456832311511e3656d88b6848f222c483878d19c2219c4468879107a226411e83eb170a199c31e87b10f761d6c3b88cf905961a642ce85ad048d1c4e510894b0e2521664d286cb168a2d3a401c23d14c10b1e25c82c680af229c44d8a19183d01461f58a1508222fb402b805114951fb6202895a8b0711fc2c18b028363226431f889082b310ec01281b4828705640d881428fd3041c07742258056062c0e385ef04490eae22183ab087d1f8e28c851702d60ce400f47cb909a171c42247c3805606445a147b387aa33fa235c46b11951dce27980290bda295a387c54719bd1566537853b0ab2267a376c53507a617e22acc11715a5139e1fb842a858b06242a2830a81c326041bd867b097e0ffc23680e10bda13cc59081e9058a23a45f9430b89e61bb20cdc29f14d5040608088930336226403b86710cee223444b8c9f1121066e4e58b390202224c02788091286265c44886730cf6225c242888c820321e432d804f02020c2c44680770cf6226444882430ee602340ba819b15f217145588903111d066e185888d00ee066c44c430b99ba0c2c44b867106d322640f3880912862592185c5fb10f218ac32d804f0616224433b889903ce090c3b985d9011a05d429a854519ba214c404817912860bd41b4430b88fe2a8c08088790cb6013c34185890b0e090c66e880b0f521eac5d284e70ab202cc22f417787aa0eaa080c177113219dc4488671112e01dc44688790616))) (q (q (ReplayFast.packedGroup 6 0x1cc439440580ee168c2bb840510ee21d43958868880b168c44b8577182d0f5605f800e87430fe433d837d066e1ac21c0cbad16d90dc600a80ae86370b7440742a78da2194a12dc9b104b5017e02f803e84a700341a7824082e30a9c04481710c6a08a64f28cb282e30a9c2268bab11b20d440b88117045218cc6694171895205c2114c44d11b20d445d5811719a6246412882530ab107ae2958bf88357187c30d815114da25820b8ca6f087a2bda0b0c47b065a285a039c44d136a02ac03980e116f200aa075c0430dba1c42039c075089201d449482a5135e030c03b80728187113c60540ab87fe1134043892080eb1c3c03a803f111e225c46f88210f6a219c445848b1705028e2a382a50ac6347400986f1141207ac0b84081807e336403b88931132225c46f88230fee0f9439085fc80eb151c52483d9007e01dc36e4049849a08a201fc075007e127424f88f901ca0c6c03b86750a7e13ac2dc851702c2326431b804907aa088418989fe8093326403b80490626030c1104049993217c4007804908ed01d60fb80e506361c8468040459952148c671403f808a0c6c01f82a70cea0ffc226870f011223640d589cf002a02ac29184cc808b00fc18d867507fe1c3c022853f09d629cc6098b9f123604e40b6404580ee0c6c0728891112601142e18074808b079c3ea89431132011431e899680eb15741b8404590fe21ec5b78882807f0c6c0408045135e01dc33a807501d6002c644803f014501160758077063603944498045111622442e38ca0808b229c4628405119500fe203800b00120a841c0803f008a151c1d08948870301dc4c1892718c226ca040c0eb00ea101c18d80770cea223c1c08475010211b402480450a122cc452681e10c3a03ee07d88528a1312bc07280771132224c447863910621fdc5d88890870301d4203800b0cea14241c083cd0796259c02284468a130e7c2ad40eb80ea101c33a84eb099a34ac31b804908ea259c075840d003624da202c84d117a0e5443143719142229c50c887b1a1220a203ac31b00ea0dc4202800d195214fc4db81391235101629f8ca90cea003c64c808108da0d3c3d9437181ca01d433a837115ea1a7406f8cf08807006c57a864286e301d433a81af06e2003c2028d2c86e301d40d784f7136d01d6072807700ea100c1b8800f09ee19d428f869d15ce32244db40758cea147c34e82cb00ee039418d85470a7e142403a888f03c230ec30d861d0c3e222c52e857910b901d633a851f0d2e193418d853f0a8e01d434e45098cea147c34b864d063614fc2a3869d0a1201d632182dd06e201d46448609136d147e072831b0cea01dc2bb839f0806151c29f85bf15ea07d434d864d17ee1426072831b00ee223c0f0861d0c3e343c445832d0b0226443f98c79175e2242201c4031a5e34642f844cf869e205a201c3cf0bf22ab40128ca91a4d0b7e07481f104e20b7a18dc49908060c6c56a440389322e020f6c1ed00ee33d2115c4cf196618d4153822b03020052115c44d07ee100c15386aa843708ac10d8b7489bb32cc489842f1251133e43383f7025e133c1ff83e91132222c41e888d1126093e23d824e899f0fdc1ff840107d218c444580e5112e0394433805b099e12f42a48c231235133e072805b0f6a208415a44bd944210443c78842885b18d43188616874720843f0436f8826104402c831f0f1e293c421432991160b96510883c856f19843574275911620f44338719111904be65986350c5a04bc42c870105ca31440158275031a32fa13ac27507ee100c200863105620adc29f896f123610bc63642e58806100421b84c90d722d1a15bc8bb111509d6316812f10b20fdc36a8cb30c6227ac4898183086e315c31f85c51a0104be659863104ea1aec0bf8aa7025d05fe66883510fad04be13a86bb056e0ffc1fb86d10daa0ac44b7817f025e219c172890910790ade318864b085e14ca13ac62d134a334413a82b10cae10b446d862d1246310c2e283ff04ea0fdc15886550a7e04bc0f68b3d0c5a222c63c82b7035b043419481ac856f05fc66c86ae84eb32cc2a38c1d1225098e43889bb10d9097623d8b850f1a287c42141b38366227a127c4b30e25091e29f805f8b4619cc0ac8bbd048e260422483f70cb226b4131813911ce017c2ef424789da168c28b8673066e31120d9c84511562e14437415989d61534021815912ea342c46b8913196626040d9415981ca010c2a68cdf09d60d3c48d814502d2093c1a88aa1002605641528b3d156e1d9c4a1888b167a171441e8867092a1e2c123424f808613ac2a6834f123606240d18c051652253436880a381ca21e40518899105a1c8447241b38b8a0394127843f0086028c41681b3048d093e5a88b12848f2be444c41b389fa113441e84491116039444980770da219c4563888d0d960adc4338b850f6e1eec47e8771138208d448b865502260be411f82b1156e27ac0a28cb312f6246a051c94b1322039444983e5089a20f444582350366028c44683eb170a11ec433841108262b6c18f804d111e270428b89a9130215dc1f08cb305ba08a431b82750ce20a8444c88790e4220a2114c24b049e29bc06a40a38366214c44580e51126264411a8077136e2264051824d04a2147c0f041b3911603944498991046a252c2268013107a06d444681b3136d) (ReplayFast.packedGroup 6 0x6862248530833f1b7453b419d8e720e4a069c891112622e443340b589fa2702050c2570c7a21e40ce885302a205c441e861f0c3a186c30c85fb01ca150c44b80b5111611240088a6d03561c9c3a587c702ea068418581fd112202842628491091e1ba2050c25b05ae028414384b701a502d624580b4833b05c439c80a3885a028a078c89710a603c444a86e10db6337429e80770bc2202c408888d1562043c4bb874f0f3a198423f8175068a1a0c2bb819e81e313ac44b853f033a001c078831f04e32e6c28d8517026a181c550419d912e224c36e83e500ee2234330847f033a17142f588910af62f3a0cec89700ee223423f889307ca14fc2758853002225d41a2835b0f321e6c4bb819d009208c45968238846314fc1fb895a833b225c03b888d08fe0e8a078c53f09d6214c00880070daa219c44c8271068a0d643cc879f0f3625dc37d80f1154205d40ce81450a3215dc46e40f18cba0b642fd84eb0b8a0e342ec860701e2224428c84bb028a06740d081fd04620a1c3b083dd096e1c241b088f484e3001c433853f09d6214c08785370c0e05d428c8145033a1d2c137c995124905a612585e4813f027c06dcae905b6108a04fc297013e0f8403882dd0856145419b82f8813f0a5c21e804d00de20f406d842502d614740a2816904de09c4135885309021a7444a8101013e27543a8416b89e20d0a06dc43d00de20f4038804d052e0c7c19c83370842190c3b2801f191218ac34f816b01b609cc32688950202192414e881110a61e740088797013d10f614b842708560c7c19c83370c861d94644862b161a1a7c13c864f028a05a4289889510a6040432483b1102220f43ce80110d261d42211c4a315d20f840b5842304f218cc64483370a39108e574816b09460f84211851d16960d0a21cc58f0a090f6e258847d07b6134a203c44d126625bc275844109922d4435c86b5154229cc0a4818b11ce274a0a1c183028510166348bb5067a10a2200c4870e050146241805087f7210402c889a87b3151c4d34031890600c21e9c3a717990ec614f8768844f32345a8419f8022067c113835a85231f5c047829109ea14ea100c18f19ce08021d7c38d15b9065e1508196848b091433c4085869e0d4404243a18dfe1d7c0a9850a85e7013c1794393850a028a0f2c04700e6079428c436582922a82039c4f300e50d2e18f835c868f092c68e863709ea003a1a1c4ef001d059e37e865116f5057622480e502ce0572171c2e3198509560a582550e690be6644827885df19244828ab4852f29c40b18068852b12e453a84d484c312e45ec4031929600c450a42558c42188c31383ae84a318b431585190fc605ac03884270946320433e4229822a0e4a049c093009508962bd85c7056d07ee36886710d91075e0348636838319741b24053807a014a0cdc6630a59060631e8a2a811b09f4046415b801a155a09fcc8917a5031e20080c681cf09440c040c587b20a5a05dc5eb03ad01a61fd8346801f01a400740938176003a047c08f001d018e031800e80c30184007402d805a003a005c00b018900260048092815b092c0568c9716a102b612580ad01ce0a540488c850055039e17c899e815b009c09f8bdf01ce01dc0ad808f0522003c05681c106962acc3388b3b12ea043c44a8cdd101625dc44b805b0471056e01380e7160104fe12580e70336022460d82f905ee2d4458040e78c6a08a404884390c5a039c59d86ce81cf32cc17b8b228197213405e8a06818f2d4421f40bf9002206400740bd89662102033ca371115011e02385a707fe19ec276806706fa118c1a78b3305723482033c67b09da26e440f8c7c808f02f4276804707f2169c1d08073190219ec3b7853f0c6e04fc12a806713dd02f603b84ed008e0fe42d383a100e61ffc0f085a7008e32041fc867b0b4a168c5ae80bd027e29ca05ec5a7008e0e8464083f90cf61dbc276843d001e02fc0338343084e10c45ca8cfe80e719ec26683b1001d011e03b85a3197a15dc2028073008e233443988a310920b4411f8954808f168c44b857700ee01cc06580bd008e208205ec6e517f621a2023c57700ee166c03980cb11261dbc0638823103620943fb877d0f9a011c41c81fb107d011e3da857700ee168c039804703c21874276853f017a19ec073886909160ffc2088d1d1739039e3da8077008e078430e888b0916288205ec0bd0196303426081e110421ed40ad40cb914e21340658876817b23443dc863d110d011e2bb85a300ee01cc27685a70a7e0bbc65e867b0ede2de401580bd13d60ffc4dc84c30476118c23b84711236003c5dc856908f2039c0a2804718ae04640ba82e7044a2344452888719de18f44b542258d0620843b5822504c2229c426880310ed098634188210eee1ed40ad827e844b219441d826110f5056e30e863d1029032e02c8c1480e701cc20280770b46166c65e8577044a233446388cf02b621cc451848b01950896039867b0b4e13b429f80ab05de346c015821d04263484112837d02d90bbe33d837b0bda1d1c1e940cb87ca2f3c35280ca80e710142d1840705de01cc466443d8cf60dec3b942ef80ee0bbc03988ce85df0bbc03988a285df15dc2cd86e5104a1f3440d877d10461fdc04a876f018e01cc46381fb89160f9452f84db097212dc09085cf05de18040fd83c6880f)) (q (ReplayFast.packedGroup 6 0x20120e9c1dd196204b20dac1b5132a25dc39641b592ee19fc12b81d8825b140409641b380ee15dc0238cd70d05067e1ef84b109a5059e1fb867302c3092c47d414999ba24fc302413b8dea20843f7412f8ce6059a08ec4e304921d6a08bc3df0b922a52089c633047623fa069c00d09f6034a07cc301145d024e1e1809281ef32cc31b40f187ee11246458443022a1012069c56d0ae60f3c1bf40bd88220c7c0654099958e07ec36882f7022e1954015828907a214e2022c4eb0e99010639080450b8a067c44b8045013201045f586dd12e601dc02d89cf047220843da86dd00ee004c446883d036a03c2020c045013225cc0f6865502c201dc368805b19b2010447e882301f10106022809912e60104449823511150106022809900821962040c53306a2110436781131a350106022844d013225cc0f68655008202040b086d119b2016c43380d30346225c0d98c15111609741fd4041813201142e28533086a133c2268535017a25cc0f68c890c6e300c0b086710082012c02680770ce2016c66c81a3023a222a05ec6310a6610bc32c4099912601142e288910b96172409d81d302c201dc05e80990c6232cc29a8183026a04bc07f80f6813302f402285c50132079427581490a69079604c816103a601dc05e805b027622440f68cd901a6098c0d1888b113a12f20d1c7b5104203e6341889681a7016c3ee88fd0df2208c34188b110ea212c5c288a4813305840e980bd027601142e280d305560a8426784eb12ea03fc04c85350f5a087c07c86b50862194a07cc2ab03ca1b32069c2ab02c201dc0e9889301f2224205ec1d3008a171426780bd09d613dc0c3804d001e034c44b418787ee112456a83d3085102f6022871102c204ec2e284cf0a6614d405e891f0d6a13245a88a8f1776061c64482b0817b058402285c5099e14d438881d300ee04ec44988910b92172c14581a31452060c158883d112e214c078857b0179068e224816107ee01142e284cf0a6a1c440e9807702762b5421483a709560cf4667851903460796078883c83a71c8402285c5033f22640bdc2a70ce21b4456381fb0816269456f41618e42226209dc0450e42113409d82a7113104ee390813b1131051e36e8932827717141578015055a224402284cf112607b403b885302c213ac4ba853506a205241fb8407010e291c460410d89ea13dc00740458e420112045c47b0f19011604585c511322b1c5a886d10ce214fc2a3813b008a27640868b411966074c091c88f1126214c448883d072a222a086c34f086e148c65140458116171444c81fb158e1b4433884c70a8e14fc09d840b167a0434449812307ee112425086570562011449c8429009a219c44781470eda23f442984d71121051e12f815110a5048e3688671007e06b2031c44f0246018c054413b8b8a226404586d10ce22b1c4ab8b50811704ec0fb8b8d027601dc29f87fb1186151c2dd808b19b2051c23c8b810a41051e45f8077118a173c42d81ed0d0620944bb87cd028e1f2c52f82610d4e1a9410b414783da22fc06e889f0d0620843ec8077118a216c230886f028e189209dc8910a7e151c0f688930276214c0b0c16102df223423f889682c3223c44b886709be25fa09dc53f0a8e03e62e485cb01ef214c66c8897017b1f9c00a888f111a137c0b0857f07ca222c4108825015e1e6c3e6883d14be0c1c25a892a814f0d1c09d40578a7e094a008c077034211342758739014e015c4108823103620943da879b0fee250c3e680bd0022224a053c1a1002e11243318057104a1f3440d894310461fdc410879b0f6a19fc2268893014e14fc27580f709d614fc0658d4503e6333c2e080f908de2e6c6188af719d62fba07cc53f033d029e33f8ca7128e3024053832d1a12103a065c53f153502f6331831f1126029e05383e509a6136c07c80bd10c620dc42a85c7096e104420b86010c3a0fb404d81ff125a0d5a05ec3e5175e24ba053c85b17222222008c67f0aee15ec66c885b1722211429f80110696145a02bc67f04720ffc27980a6802f068400b88ad017a2a1c02b88ab0f9205ba05ec017116622b441188250fee1f340b78ccd1155015e00b88ad10ae0f94226884100221e6c1ae831f0cfe11241918c6303421a0c543857714ce22aa00bc67f18c60684224844d00ae0c7c00b884d017a1e3c4238a5f10861f1c1128977108a1a0c276857714c9005e4498449089a068402b867f18c622641f284b3183e1f243e387c50f6a1e6c4bb87a912861a1c3418a870afe077c2c880170c3a0fc40bd83eb0d520cc42e687890f220c1a00bc2cb08b61164066830906c60f945c28a15009a05a4427801700221e941ad83b506d9015e065883f143221542a7805681970fac20887b712961e743e380cb031a218c24688ca831b12cc297416f834211340658857115a22cc1f28a5f096e05bc5ba87990f3625dc3fa84e5058d05be33f844906460c7c276867f18c6068429f85170aee1a0c22481a110421ed441287cd00ae1134065816f054219fc36e8bea82df0784449861d144221dc43583e5183d047644e8412814f112408e821500e605bc0f280a6823b0ffc10a818d0bde2ccc08e8072842b0ffc22481fd842a01cc1a78640831b19ec27983ff0a6a133c299818d08622eec1a08470835713cc4dc8c8900920df41a78215094d) (ReplayFast.packedGroup 6 0x351465e80451352015c120833b13fe0d441c2846f068200ac0fc80fd08d62394440811b04e22eba07ec4b9096e122c416897715861a1c1c781df11ed03362048115017a2234023889909162cd441689770471011e2758046817b045433f8cbd09160fac05e853f09d62f9a05ec115019a226425983eb0cfe102465e848b0a7e13ac09186a90b8a25d429a89f9026a03f42bb80bc81fb2264259867f197a083435486ad07d6122c58185831042206c41283b90f0e1f3422d80fd11c21c542e2889909660fac2048a5f099e10444418c3d005a0c84062855f0dce1cdc4324123822a13ac29f889909660fac24584090c7a104418f85170aee2c0c41287cd14be220c06288f119d2113410a8932819b226425983eb09fa19fc2048cbd09161ec44a587b50f0e1f1c410845915861a1c0bd863d14be220c06680c50aaa2f5208ac88f0916045441087b50cfe32f406e83051132102409381e70cfe32f409186ad15f2122c08a881b0efa20843b58893018a344c029c05310cd049e091848b111e2b6c3da8821113219fc65e848b0afe2b1443c84b307d618f458a8c3d0f622b6a091c48b105a25dc08ac67f081232f43438d13018a28ba05ac13d11d1011e02381af0f06032a03cc2d516ed01a644b8657022a01a432980e500f22dec15580b5024501e6445883d112e0394449886700f203a434d86710cea22644468203049d01a6212862d00d21a6c13680e91831045644b86570ca603940b68673022a049c03c8bb304da0cfc288869e824f225c093816d8cae194c34d869704da03a42888bfd1635049e329853f112e03943298673022a195c093869f04da2ff44284127912e106c1d48b1b09d22ff44cc8154822b03a434f851115e9038e0718126817317144eb804080eb0a9403a8c05058a1b72004c3f71526110c08a800881571d8c11740858a1e18da031c4eb1a52269c46b842d01722ee2003c17100ae11342a484eb13da001c00a83ff01560eac502808500c605b209fc219179100260048bb5027d019636a85430bc22dcc4cd827b00ca18ac48587e5099210c41d7406593da14d4032860f034e09da13dc6d50bc2266c4be86cd086215c2067c867019e261a126c24d17d109ce2d78c6a835f011c33d82e2808b14fc6a284eb008a0f8c5488ccf19120cd425681ae83d300f437f41c589da19dc29f85eb0c7e25d440e8c590ad607a42ba859318bd034e2508ae9093219cc0e280d284e31fcc3f8897712860e64471870a84df17344704263802e3432130c4eb07ee2f940038b690f7a19f4096c53d025906c644b81b10af628f211bc2370e29097620c806881e70fdc079425b87ee2aca129c0290bce1842124c24b076108d615486c283df148c0f74229809218da112c3e50dee28f210bc3f717c9084e2758a530426345a099c175026508562758270840f1784558420580e205ac58f801e83ff0b7c28e41fb93da0e3461f802a83ef17142f440938c5e18b404941e5918211020eec9470d0506a66688292834b3224125853b099e303c0d481a504f507562ba83cd11d100e66448272806f1dfc027824311ca1c54176839105e60bd41df8b63004600e401b87590f562bec16481d517ad07662bd82b6830719dc36486c719e62d42073c2a301cd0336330847f16061a1c22c845b03be0e2c0668b4c82f7116c15d86ac8103198c33788b080ab13cc5bc85470bd60f6429a818300a9016e173863e80ab13cc2f585330cee01dc0bd84cf19662d445c4863f01021de408482ff089a03dc18184a500b6225c331823b11ce344c43383a305c203bc02a888b0f6a0dbc1f583fa83a72d4436041bf89260cba0dac0db08560ce419b876505f105ce0b5842a82af1994356412d8b36081c01ac4f30bb22bfc2b7839b18b200d2095c5a30a2e2ef433985650629035e279834f0a7610fc1148442804300841d940b98632181c1898a80807718ec3244021836a095c0ec803b119e013c0f080d7032607640da803b119e013c137877f12ee198c168823f12761b9434381dd072e1bbc0e987330f5602e4010800102560a3206bc99512ee288a01dc0d713be00ea06bc9770cc60b4434389950326035c01d804f12ee1b9433182d10d0e0e5c13781dd0efe08fc37781d30e661eac05c82f1025a00840008be2817325dc33182d10d0e09bc3bf83c7138a04ac22b8020807706d444a402184de25dc37281dd0cc60b4434383970e0e1d64381873f0dde1ccc3bf823f02ae28c40df803b0172008407e81fe825b09bc4bb86e503ba198c1688687072e079420040cf932a0b4456480cf08a625dc33182d1036a1a1c096804f16a504b6067877f12ee0b440ec8b0f0cc60c9434386e5072e121c383875903f6115c3a0823f04ae1eac613812c819f25dc33182d1036a076433f85fb0d0e11e4372857704ae05cc613826f04ae19fc4bb81b503b217ec37285770b16198c168868708f205cc1928b0f0efe033a0b9c04f0ffe22bc0b983ff0a4a01ca067c1f7019e0f5c0fd812b13561d5a0fbc9770dca162c33182d10d0e0e5c1928b0f0efe08fc377870703a61ccc3a087590f56055c0fd803b025631920f2c9770cc60b4434384870dca0e5c3bf823f03ca07da0ffc5d5078d07ee33182d1047e0b0c1eb82050ba907de0e987aa83e719dc27685db0ad9079622b817d02560f5a0ecc07712ee)))) (q (q (ReplayFast.packedGroup 6 0x76c03e80ad044e11241fb8971014e10fc35b81ea80fb01f40d1854700120a8444b80070cc6051c36e899912e2068445081ab01a100260d1853f0a8e01f444b86630012226436e89d9015e03e451784790342195c0d981ab11bd06ce29f80f11702149c08689b906cd03e643c882110361ddc4a18af9046e06ac02040af9132198c446847f096603e2004c1a30a8e005444b8007001202bc4454009912e01dc446847f034601f433180090c9a224c46d80d0801301dc0d18547035e0fdc224888d0a7e01f444b800903de19dc0d841a3912e001c0d182ab12e6222a0d1c07d112e068c03b888d035e0fdc0d884f300922cb20d8c893020f010408341af912e069e003888a8347225c00386dd0e22222a00bc633002d066e0618370832f14fc275829701b618dc01b8c8904d60cdc4f8418b87ee112427980d70ce6328a03ec07d112d060e45b82ff1a3505ee4298a8b1121024e49e809281e311241fb816b08520cf418980f082e714fc2798aa1103a04fc62c857482db11ec445416b88920e92051c0c30145051e1318896827b05ac01b412799ba20244a1815110a6049c0f3813592ca2262093c8091286013c0c48545113212cc4b286a905ce171429a863309ee048e27a808f053500de21581b5067214543214001809e2624121803700022d8a08ac63101b60ce40b940ff8c66322413389a281fb122c5518a7e819f322405f408b8bb619dc3698c2d01161b22066c65d0f9220844178aed0381022e03b859d0bb6102c0c1802b09f2280c6834061847a0822022c8130f9a20244a18294802f13dc27a80610c1100462b68c470c25001e0038077111a198400880650089004604580070a8e005c0098065036e0044003408b800e01dc4468065019a0104045853f02290336003806500ee223407e80070bd619dc066806501fe033c2998431024618fa08ac0cf000e019407f8077024e04542f586470389049e0038065112504560038065008201dc446810783b22242067c00700ca01dc44680cf11b624cc020808a819f033c1a78351000e033400b806501fe01dc32c82b10092041c33b85eb11d22cb429a813d1965041e00380cd002e019407f86590562012433f8077111a1a842458041011608c411c88930c6e208c35b86b50fee06c2045c67f0cc2122c04540cf800e019406780ff8cfe001c03b888d0cc2122c27984eb0082022e4a381dd0346208c04587f71479033e06680170cb20ac4003806500ee2234330840901aa26a40224017819e001c00b827b1125005e003848b002e037633b862d0c5617ec03b888d0cc211340e980d10bee194c29a84cf0d6a062c0f240178bf6001c03b888d0cc2037400380cf00ee005c2f584f30c7e133c5a8821d03a9005e66f85fb0082001c03b888d0812005c60989cf024e02a62758364802f001c07f85f50bee1ae401580a9020e17ec020800700ee22342458409089a304c0e984450c62005c4fc81268153001c2fb85f50056005407f8409089a304c04380a9160a11ca07fc0cf10b2001a067c11519be045400380cf0daa1aec03b888d0cc203fc29a84eb008903fe00380cf0daa102406686b70d761af408a81230082224c03b888d043e1eb407f8127928e0ada091c4f313d214cc29a83ad181e26f409e835111dd045600380cf0daa01dc44680fd8cc2037629f804481a314fc02081dd0b7a14fc06840cf800e033c2a18ae4819f001c449844d11b6276449989470082033a066c171019903464a38a3c819b102400380ad002301dc00840c58bea17dc6558cd100562bdc6578cb3197e1c7422340ad950a2d440568cd10bea02f2056c2a10496011c4c18bf9015a0eda05eccd100eb05fc1a88cb300af0a4422340538bd62cb431f817f19650116245889301ba223a008c4090cfe09d2003c053008a122c00884090a86001c2758057095e1ebc48d8017828a0342003c00702e2011424580170c3a19fc2048cbd056620843da84bd060a21b202bc0070022150c02980450916226400b861d0cfe32f427581fb13da00940488be700ae0c7c20887b510420aca02bc4eb0a8608545cd827715ee17142d84053800e011e21681710339011600381970021005e0088007081219fc00b888d018a078439c8074802f00442fd88990cfe32f424583eb0966005c4a187870d5a1aa4471845908b60afc3ad855f1879005e003867f197a122c3d8881b0d0e0ad4165824b05422402008c007002e19fc142804504c6001c2048285091606ac0208011128e08944494045800e102400b8285113212cc44681ab0022010465040118022014a00bc045002e20843da81e10c3a219c003817109160b9200bc045000e122c02380170ffa014e33f8146808f10245cc80470ff90116003822b033a05c4003c8990cfe102465e848b022a02f44468047008a18f400388930082046c6884007808a226431e861d081202f444681150916031443289e310421ed44788ce9000d011620480bd113219fc65e848b008a03140cd82b31a262ce4410881b14fa1dac3be8052808b102408a80bd111a011c275853f1132122c33f8041008a032c69281b3062e208c17687f7132501162048115017a223402380410a7e2264245831f008a07845cc8cdf1042206c3da8943082e239452a883a808b226406684b7095e102408a80bd111a011c020853f0cfe) (q (ReplayFast.packedGroup 6 0x19ec44640af89ea00341a780d4815b18cc0d240038906000a03cc2d300f102a61138136814f152c5d0403781b600da029c22700a5028e2f48380814313d457940998ce2102a049c47b15b502362798d2080ef0a8c03b408b89d60302044c10100b100a662e8028810311bc44640778112039c659818915060a643198bb9069e2bcc486844680e711dc446406b8c6613dc0c78122800f001c4424069800e2872032c007121d018e003869480bf001c5ee4059800e225202ac0070dbd012600386da808f001c2a8404396a232cc52c86ce808332245474039800e022c01c8894807f0cb42cb4039807200a40278077111e225c0b78649007e202c40482031116252c08e859701fa104c0df84ff064e0b4c1e4403f80ee05bc44b888d0c92202c4bb82b51276225c16984f300ee05bc01c888f0052013c2ed8677111a202c4048977160615dc2ca80bb0ada0d7c01f827d048601041f48b2d137e3224267834f15e6151415c819080831ea408e845f0f561384059403f89e619dc5df8a8e807319dc2ed803f0d9e326c01c8b1116b500fe2ed803916a2086455840398b3607ca014c08100ee32f200cc11f16ed00260ca8128800f00a401c80090092001c2268893008e01dc44680190a7e25bc15380a9112e17ac0d840198052006446d86d1035d006603b888d005200e400480430031001e0048049007e219c01488790072222c449883d10a6001c4308897111e270402f8041111901260148009007e21e401c85470092015444b81590e1e224c447888b10ce20f4196805900c61ec43b38b83082a33e4554848911da0b340f44063807e21e444c863d128623ac57c81330119015601481a6809300a402a81af00ee00a401c800902b2010e3688671035900a601c88930052010c2a3889701d601dc4468055020d00a601c88930012219c01f8853008e01dc4468029112e1fe40d8888f138213cc0e286770bd613240b987b28053011c01f800910ce214c01c889308922cf436882a712e224cc46d89c1056205ec0a880290fbe01344ac4047807e21e4004886706922262014c3f7089200fc0048427030e05ac2148479067a00345cf834f16aa075c645808708ca1f0c01484cb01ba28cc44b403f8012219c0b8883d00120124204822b02e2011c003889700c600fc44683eb01f6270201fc1fd007d018e0328009009208ac003889700c6223401f84f300e603841a78cff0122073a031c009007201240b8804700ca01a4003889707d611ec03187130b8a12cc04c889880d321c411f8c7880cb05c40238049000e225c01c853f00be223444980418072001c44b8409129a0104004886700c711ec1f58409047e20f4194885300b2125438987b707ca1c5c0a684b1096a1fdc3ce8603059e086a024c88b0092089c0628c8b123e02f436786cd06a20d3c048808f0c5e2c8c5dd81a90c9a31ca024c063089200e4004804900ca225c36e893310ce223c3fc885280cb00e402483f708920024032804100d214fc2758933116e27341108337068a085c346868b084e1464026814510ce00e411f8b930fa21db412f406990ce02b43fa87d902f501961fb844909e619cc47d8be5069e035c147844280c700e444940498186004c15280390012151c10980a280730194004803903c2039444b80071116002443380090072226431e887900920fdc050888e8093150c38883f701ca13ac10a81fb03060cdc012809117ca247c57b8b33012609842cf867c8073039444b80071116150c00480390146018c54f4039913203940ae88968033010444b8cd9056d002600480e50092171402084f300d2151c053853f055a27640cd81710da203240f38899111a2d942598b59105a1dfc01c8bc3003201ac18d403990f2090c0dc813f0b420b0457982cb0071029e004804900d2151c07280410ce6091c05380d1015e1b44004804900d21714072804109e6091c33980a70a8e0344057864b0c9a032444688990cd212cc445847b07d6297c3e487c70f8a1ed43d489430826116438a804d06be21e440385e30ae901a62e280e5008213cc33980b9099e14d41a88c89136e02d407b40498012039403481590a7e13ac0958049007e223407889a9123a19c444c84b301f21874449863d10f229dc347868b02d2032c026831f028e1f240b68a5e828f1ed420a888a81f322342598a6910661f34445847b0a5d03c627581590a7e0124095844907ee065c3888a330d160942034c00901ca01a444940a787ee112402189bf014e03c40aa834f001d034600480e5112503260d5803e80d3002403480c913b21c3c0b886d110f22264472883110661fdc3e68a3d01f206ac44680d1111503e601f855d111a034623d83868193002406480e500d23402064c00901ca004c279867301920aac2a384dd033a01545bc863710f2079c44c843b047619a40ba81808193002403481ab111a02bc36888990966222c2cc888e815f06ac44688db061e222a034c009008611241fb819b00d2062c279867302c218dc0aa852b009101a600480690da2226402180e503360fdc01f888d096602b43fa87f10f36250c31c80a710a61a341f28b81063e2dd441e40ad947a01f64478579112101a6004819b07ee112433f882712e22664446887901e204341328069146611e444c84b301922392004c1a30a8e14fc00a80090542) (ReplayFast.packedGroup 6 0x6600c80f101ee112c2b0830d09cd009606c8ace803302e418880f6802702e40c1400b817203a406f80130855001e005876509421afc003824b02ba001c0058765094204541c2805900321924404881312861f340b3888f1132224441e84df12ca12cc55782e7023e1744624814f16ed006600383f700161d94250811500b202d444c801902d612bc012818b01ed0066173876504960fdc05a863709420454012806b0856023c18680f6800f002c3b280190b52001c33883f7105613cc05d8373019d006600381bb0ce2002c3b284a1022a01641fb888f1122018c177831f004a139a003c059010a001c097805500161d9433984a105ba02e406080f701f204442ee84f3167d001e0f38059000e0194324400780b2002c3b284a1022a0fdc0f3801905fa0b7416d80b5137e0734012842b061a004c199818101ee03ac003808f071a08cc479402584d2043431b400f8172003c2134019913200dc3248945030d0056044878a802703e420680f0801f02d405c80a900fa1092005c00b15d2128406d80190b56004c06380130032014c007800b01b6004c251801915d200bc64486330bd60d3c5e181c30159003e00580db00322ba42d580d30ce6097420f800f09f22acc1a781068027002c5748019025e036c12e84a109460154009806f032a0054305844b067a009c043810a802700640058ae90b56034c3398013049613cc05f40138016006400984a3025e015406d8ae9005e32240138025191217641a780ac802700640058ae90b56034c339825d001e13e4559800b00322ba420f812f00aa036c009402789f219cc2ee8b3f17860de40e1802a8033002c06d84a115d200640dd802700de09240ca80470c1602bc19e40278016036c00c867104ba016412b8041004e092c021885f04f2051451f888e804f010400580db15d200bc64484a101aa009c1a7841d020d010600c8671032e006400586d90ce2128406a810d004e010200cc00b01aa016400c8249010b0da466e40659012250c09a405f83da204c3e688091286202c4c8804f0966011444788910d522b3c08f883c8033002c02c8ae90c92074406a8479113207b440987cd1012250c027896509662bc441e8ba3003100be13c815f005d009e00680fd004e0f343c2401380260434083834f1912003c0af80650a8a050a01bc8990c9220244a184b30c7100be13c8165000d002e01b8673005e017c35f819d001613e412d400b8f1609640388673005e067427384f906262a3c09e8c91004a049400580ee80bf00dc339869d0b3a01540974037810a19c40cb80850ce21a742bb81bb006e100c02c86bf07ee1924405881113221fdc04f831f16360c4c083842100be17142948ab5111d027e27383f70f1626fc007800d073e022607e83770e01021644c8085016a016404481a1013e1924124862b1012204c4a187cd111e224441e8aaf09be12cc4b285c50ba22e8c08f8b7712a6053e2c28853029e28fa0d0c0590e422aba0cdc7210d510216044824b0d361a741fb80850335022602c809f0112223c448869b0d3a137c2bb8cdd10162644281831f03370fdc215807103350676339869d04b22c6c03884e6822b1d9414b85b7067204540ff842a818f182c225830d067a0c4c4fa80c6827b0eec3f48a0a80bf10ac09e83a916360c4c00f805f18e904f6287810d085500de06d82970ce200dc09e807107c2190c34e833903fd066e4c78054832f092c0a3419585b608d20c8c64900b1063e00f8ae9084e03a434e418b861a10aa0c3c0d501721a840278055106a060e05a86970d3607d407b8aef01e1060631780f901ee044455c417f8166030c27c856a82f713dc552408d819203040e480f901ee0444046417589d62a320b9c5cf04dd032627985ed0191023601581c7011905c62fb857c819303242b5416f89d627b20b5c04f17b61922006c00d09ea0d3c659831c82d313ac29e81fa81db03b429e8b6904e627720aec671028f015c0a34075811613ac29e8b69040e17840b1819100ea0e220adc4eb0a7a056c28b415983121bb20aac4ef066e145a0a8c4eb0a8233520a6c0b5018904de208831f0ea9031605e8a72811f032c062802a802f13d400b808f00d102a607b894101f101f62068acd0d8a03c2031c07d1125010e433824b026e010c315862d0ce2015c05486b300c6251c44b406380ae31242bb8063040e14f403a818f198a2674308406380ae089c031410f863e00ea03ac5f500ea043a041c8a1161e227a03ac3c50105015e66885f5044e01d2021c8670496010c0a389a519a1010e0a686bb00ae010a041c08b0a7a3314129404385ee33441a8817f0085015e35d86bd19a218c41a88056802f13dc27a824b053e020c5418016829b219c1258147844e1c043678c51039600aa09bc86700a7092c0294043808614ea099c66b16f904ae03d808705062cec4f3412987ca270c22a84da802f13ac00b41238f261ca2083c3f702a900de14b8036814715f4051410188a619f2005c453001503f6229838281f7114c1bf40f988ea223207bc46d111903c6238888c81d70d0444640e787aa2232072c4971119038624d888c81bb127c44640d788ce223206ac4991119034624e888c8197130c44640c986f62232062c4bf1119030e1be888c81830dd444640bd87fe223205cc3f9111902d633a888c8167))) (q (q (ReplayFast.packedGroup 6 0x5b2003c0051115000602c8001000a0064453847b07d6001c004859d0c92202c4a58411063e1d540008005004600660278001000e00242a985fb000a0062011c8a7117a0fac23d803e803312cc3338cdd1012222c1f5847b008a30f200bc5d91561000602c800700120004027859d0ce6176427982c50ad60784060816101ae190a000c899000a3374404894303ce19a457c8b37095e02f443c84b90001002602c8017000e00242d680050032222a00dc75100b900661f5847b0c92202c4a58136802f224400b8007001202f40a681691772032c048897a802f22643328007001216b429e875519ba20244a180bd029a05bc5668017095e2cda00bc45d027213ac05a85ad01ee01cc06e80d11a06029c0ad400980b222643248009000a202c4a5888b0126223a004ccdd0032223c4488cf5000a005c02788091286055c354820d05ce174400480228033005c66e8cf504162022004c0bd016a092c004863700d6023a00bc4b3017a12e425b84af009e00144458cf51122223c26f801919ba202c404870d1286005c55d895d077a0fb426887a306d5005e4458cdd101223ac405899510ce223c44884df097212dc257804f0d4e174c38288e10e46005c43c895d13be08fc268807702962ada00bc04f144e0fbc03d801700fd006667a80bd016a001400481e700321f0457c401990f23374000c80b1012250c4758391000201ec00bc09500d100264df824b002e18da003c059009e001c02a8009069a313c3484009913219244048943003600243348bca801322640028893111e006c55780070012015400c84b70c9220244a1804f07fa008a00dc009000a224c44788990b9a173c00d802390ce222c32488091286202c4ca804f0cd2238c4ef823f007a095403b856702a62ada00dc89311321734002888b111e1924404894310161ea4027800700aa2dec014801908f212cc1f589650c8a11642cb83bd023a02dc18486e680131924404894311322be443c80051116224c4478649101223ac4a1880b1132006c4338715047a173c2e685c5009e12e435186a702e6008c12a874909a2002200dc00700aa2264014801909662cda00ccb7b01ba03441e0400780b2013c00c87c111321c840f68af90d52001c25981e10496053200cc0051132222c0f6804f0e422244449888f022e337440588090e1a250c48a88e307fa2aec15e81bd11c213445be40138b8a05fa007cc8911922472004c27f0f5602c44818193008d001e27585410bd200cc1118158800b0164003800510ce337440987cd101223ac408879d101626544c586710f16013c00784eb0026224c00485a30bd615b41fb802714e606e459e88791856006400d8853004a2c241748b1702f2083a004c00f000a004c44983e509d6001c4338cdd10261f3440488eb10221e743fb880b132a19c43c5804f112208fc1fb802714e621e4004801910a617cc0128113063e0d5401d8345107a04ac4b6402587ca0b2c167869d08f220340cf84db096a0fd4090401989d615040a8851915d2051426c869c8013001c002800f0f16219c009889311220fdc338802714e62e7c43c8cdd1016013c11f8ba507ca202447588110f3a26542bb85b9152e052457485c50b96172400c88530012097c02680f30856043c41e4009801206644af835b05d624b2009c4eb0ce21b4c2d68012803713b44ca877f02260ce43c5866f0bd602ec2b680fb03720f3402d82c0803316e457483e10ce205c42a080a316a205ec5c48a9d0d9e24f4681810900d9004e082853d0ea5002e0ba8950800b013c0038867113200143c9800f19ba20244a1800b09662cdc0fb86a88017013c44c8cdd1012250c3c9800f0016035400780551632004c257819a801714f42d6875508ba041427580b501aa02e434e822d03e2002c06f818f006a1764078843112c614e2007c059111e003c338801907ee009a00cc00f004a00e400388670ce21e2c59e8c2b005a0fa431183f307e22cb400d88e7112621e466e802b101620444048813107a0f944c889950f3a23ac3e68a25003204a40178153087100be02786ff0dc6052c5548507012e026c18f820905020d6c215810308f20d4a016c025000e003c3388c2b167a13cc01c8553009e219c3c586a107ee2a3c00d802d11ce33744058809102626444ca88eb0f9a00ac4498879107a048c512879517821d7c3f58a97162e175c1ed819f146a0e82015cc7f11aa03ca00dcb2d09e617ac338878b02822e2c5e1857500360f2c07d4025800e003c33883f7004e00ac012888e8057001c007867107ee009c59e88670da625f42f08a0f134a026417d82cb15ce267c050833d07ce17fc5068cb6804b219c012878a804f051c113805717721b3c1a78cab088d0096449887907ca08f44498cdd101223ac4058991009e224403186f30266135c3ba8a950292052c0be8b17015500662c68a3a801f0fdc44c8059001e001c259801910ce223c0c889df155e05ac2e280250ce60624015402585e220244a1880b132a264455789df009e199c0cd8891024e01dc3ba8ac9004a017a00cc4b30cce1f0459b400f80b2001c05a80d50032009c00784af009e023c3c981e11a3e06142e2802b89e602845f2400f809e023c25780d503da003c219843119ba20244a186ad0d520b9c2e28200804f016400380b501aa006425781e702d5) (ReplayFast.packedGroup 5 0x5dc0404003804200c43c587a912ee252c02785770086009c08d808b0486003c53f81df05aa001c2bd885b113e0cac38183eb142a00ac3d0871b002a165c00181450642006a003c04f000d003e24186810105001e007800680371bac098801a801f22fc00788a0801b008433b800c804f16442c388be802717ac33b8012804b008405c8469040a00b421540239912247200bc53d007604b44b18016800b0014011878a8017337440887f7113222445d78892800b002c4a3813b19ba202c4bb8a5101b222444048943009e0b4c44788990d0a001447180350dfd008e01b800b804600a400540238072226466e800b009e00ba009c02107ee13cc4df81610ada033c09f80a08017002c66e880b12ee0094009802708f2010401080bd016613cc4df8637019e030c0c04013801602cc27980130042011c05e82288027002c66e880b12ee00944048943007a02cc01f888f0046008405e878b016613cc4df8899019e004c57c403f804213cc62489a119e627ea005c04519ba202c4bb803f0f1600440058066808b1e2c16282fd004215142ec84f3017a275c2678b7102f62e24644808f078603ac220811900960294071403f804202f42ec80b309e600fc41580cf0142133c0618545027e2442014ccdd101625dc0144041911e008e033858b004500fe01080b302c1007605c80b309e60074072808c807b02cc064403b804213ac6624007800e2282014c47f0049003e4bb894b09060fac01480510b12003a01bc947193900ce05e84ed016600ca00cc2cb003100d603c8935165500ce5598020801f0b4c007403184ae008602c886700420022017c47f131612cc066402d81c2007a002c793000900ae3c981e28003000408040298f260912013c00119ed00963c98a2e8047000428640198f262f8200ac7930f5500460008048801f1e4c344400b8aee251c27980b30bb215b42b5809d04220042004c001112d001e0278cdd0062202a002c4b70ba2347a000c059001e00042758005002a1f3a002c0010ce2325400280010f1600244338cdd1016252c00383eb10261f3440488eb009e05b443c8893170a197c208823d033e0c7c00588910cd609145d286e7003212d407a84d480331c7c470807f00c1002e00784eb0012000433885a30bd6002c53c401588a216b4076400f80320162004c0590012092c0ae80008013000400c8671000a00242d1800d89da17ac05d808b0ada04fc55f83190f06003a004c007001200644f080010f160fac338841108260c7c0268023123a322400680150b6e0e7407f869c804709344c688c88033223c000878b000a002444583eb007d0026000878b000a)) (q (ReplayFast.packedGroup 3 0x2aac01080b3000a15dc66e8809128622640198af90b8a05fc007401182da1fba003c001000e002e5518066800f0084002853d007613ac2bb808b002224c2000c00119ba202c4bb8b03000d00060008cdd10261f34003889912f21a040c64001800e327401080050a7a001c00b80010aee2da40aa81630045001e00c8015000e002a00cc015000e2aaa00ac0210172001400a85770ede01c4070842b066e1454644801904f1005601080b3000a00740128337001f32240624007804202e400284eb0a7a00ec00b8105003e01c4070842b066e33744058977000e058c1268b69059615dc528400780423224073804b0be2) (ReplayFast.packedGroup 2 0x2c800900620014000878b000e002c66e880b12ee00442bb8043001a000a005c00b0042001c00080050aee022c0098aaa800f001400080070017000464e878a800f00c40108577008601d2000c899000e3374000848511250006000800b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458208 : (runProg 6 (evenMask 217) (s2458208,get4 s2458208 0) p2458208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h28 h29 h32 h44 h48 h52 h58 h64 h96 h100 h107 h112 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3839,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1120 7),(R u121 (R u107 Z2104 107) 121),(R Z2883 u64 64)⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z4072,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R Z1345 u28 28),(R u48 Z2333 48),Z3178⟩,⟨(R u7 Z704 7),(R (R Z1584 u93 93) u96 96),Z2548,Z3373⟩,⟨Z926,(R Z1901 u69 69),Z2758,Z3593⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3876,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1155 71),Z2158,(R u57 Z2924 57)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4119,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1405,Z2372,Z3211⟩,⟨(R (R Z760 u8 8) u32 32),(R u36 Z1695 36),(R u115 Z2621 115),Z3425⟩,⟨(R (R Z977 u28 28) u52 52),(R u70 Z1944 70),Z2783,Z3661⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4023,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1225 57),(R (R u107 Z2219 107) u123 123),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z619,Z4159,Z619,Z619⟩,(R u29 Z1450 29),(R u107 Z2420 107),Z3252⟩,⟨(R u65 Z835 65),(R Z1744 u66 66),(R u115 Z2677 115),Z3495⟩,⟨Z1031,Z1979,Z2803,Z3737⟩⟩,⟨⟨⟨Z450,Z4046,Z450,Z450⟩,(R Z1294 u58 58),Z2303,(R u57 Z3111 57)⟩,⟨(R u70 Z668 70),(R (R Z1529 u93 93) u96 96),(R u57 Z2496 57),(R (R Z3316 u96 96) u112 112)⟩,⟨Z878,Z1855,Z2713,Z3546⟩,⟨Z1079,(R u48 (R u36 Z2022 36) 48),(R u115 Z2837 115),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1127 7),Z2117,Z2896⟩,⟨⟨(R u107 Z510 107),Z4076,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1353,(R u48 Z2340 48),(R Z3183 u58 58)⟩,⟨(R u71 Z720 71),(R u1 Z1647 1),(R Z2566 u58 58),Z3380⟩,⟨(R u115 Z933 115),(R u6 Z1912 6),Z2762,Z3632⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3880,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1164,(R Z2167 u122 122),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z575,Z4133,Z575,Z575⟩,Z1415,(R Z2378 u112 112),(R Z3232 u64 64)⟩,⟨(R u1 Z795 1),(R u36 Z1704 36),(R u115 Z2627 115),Z3434⟩,⟨Z986,(R u70 Z1950 70),Z2787,Z3684⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4029,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 (R u29 Z1234 29) 57),(R u107 Z2252 107),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4163,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u29 Z1454 29),(R u107 Z2427 107),(R Z3259 u123 123)⟩,⟨Z849,(R (R (R Z1772 u3 3) u43 43) u51 51),Z2684,Z3505⟩,⟨(R (R Z1051 u69 69) u93 93),(R u71 Z1994 71),Z2809,Z3760⟩⟩,⟨⟨⟨Z457,Z4052,Z457,Z457⟩,Z1301,Z2311,(R u57 (R u29 Z3118 29) 57)⟩,⟨(R u70 Z676 70),(R u29 Z1545 29),(R Z2511 u51 51),Z3320⟩,⟨Z886,Z1869,Z2729,Z3564⟩,⟨(R u70 Z1093 70),Z2064,Z2841,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3862,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u71 Z1139 71),(R (R Z2138 u44 44) u58 58),Z2908⟩,⟨⟨(R u107 Z519 107),(R (R Z4097 u32 32) u96 96),(R u107 Z519 107),(R u107 Z519 107)⟩,Z1365,(R u48 Z2345 48),Z3193⟩,⟨(R u71 Z727 71),(R u1 Z1659 1),Z2579,Z3386⟩,⟨(R Z945 u67 67),(R u6 Z1921 6),Z2767,Z3642⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3884,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1187 u8 8) u32 32),(R u107 Z2201 107),(R u121 Z2942 121)⟩,⟨⟨Z580,Z4138,Z580,Z580⟩,(R Z1422 u96 96),(R u48 Z2384 48),(R Z3236 u64 64)⟩,⟨(R u1 Z808 1),(R Z1718 u2 2),(R u115 Z2639 115),Z3445⟩,⟨Z1000,(R u7 Z1967 7),Z2792,Z3707⟩⟩,⟨⟨⟨Z425,Z4033,Z425,Z425⟩,(R u121 Z1257 121),(R (R Z2275 u100 100) u112 112),Z3098⟩,⟨⟨(R u6 Z644 6),Z4167,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u29 Z1488 29),(R u48 Z2450 48),Z3291⟩,⟨Z860,(R u115 (R u107 Z1789 107) 115),(R Z2699 u100 100),Z3515⟩,⟨Z1057,(R u71 Z2002 71),Z2820,Z3767⟩⟩,⟨⟨⟨Z466,Z4059,Z466,Z466⟩,Z1312,Z2325,(R u121 Z3132 121)⟩,⟨Z686,(R u29 Z1550 29),(R u121 Z2523 121),Z3328⟩,⟨(R Z896 u66 66),Z1883,Z2750,Z3570⟩,⟨(R u70 Z1100 70),(R u57 Z2081 57),Z2846,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3868,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),Z2150,(R u57 Z2919 57)⟩,⟨⟨Z529,(R (R Z4101 u32 32) u96 96),Z529,Z529⟩,(R Z1373 u123 123),Z2361,(R Z3206 u122 122)⟩,⟨Z735,(R u65 Z1679 65),(R Z2589 u122 122),Z3413⟩,⟨Z963,(R u70 Z1935 70),Z2776,Z3653⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4016,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1214 u72 72) u96 96),(R u107 Z2209 107),(R u57 Z3000 57)⟩,⟨⟨(R Z602 u5 5),Z4150,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u29 Z1430 29),(R u48 Z2392 48),Z3245⟩,⟨(R u65 Z826 65),Z1736,(R (R u115 Z2645 115) u123 123),Z3472⟩,⟨Z1004,(R u7 Z1974 7),Z2797,Z3713⟩⟩,⟨⟨⟨Z437,Z4041,Z437,Z437⟩,Z1286,Z2297,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u6 Z653 6),Z1500,(R (R u48 (R Z2460 u44 44) 48) u64 64),(R Z3311 u112 112)⟩,⟨Z872,(R (R (R u36 Z1823 36) u44 44) u52 52),Z2706,Z3524⟩,⟨(R u6 Z1069 6),Z2011,(R u115 Z2833 115),Z3778⟩⟩,⟨⟨⟨(R Z473 u66 66),(R (R Z4064 u32 32) u96 96),(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1320 u122 122),Z2329,(R u121 Z3143 121)⟩,⟨(R u7 Z695 7),Z1579,(R u121 Z2531 121),Z3337⟩,⟨Z903,Z1890,Z2754,Z3578⟩,⟨Z1110,(R u121 Z2096 121),Z2856,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1122 7),(R u121 (R u107 Z2106 107) 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z503,Z4073,Z503,Z503⟩,(R Z1346 u28 28),Z2335,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u7 Z706 7),(R Z1586 u93 93),(R (R Z2562 u52 52) u58 58),Z3375⟩,⟨(R u115 Z928 115),(R Z1902 u69 69),Z2759,Z3596⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3877,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1156 71),Z2161,(R u57 Z2926 57)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4120,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1409,Z2374,Z3225⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u36 Z1696 36),(R u115 Z2623 115),Z3427⟩,⟨Z979,(R u70 Z1946 70),Z2784,Z3663⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4025,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 (R u29 Z1229 29) 57),(R (R u107 Z2220 107) u123 123),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z4160,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R u29 Z1451 29),(R u107 Z2421 107),Z3253⟩,⟨Z840,(R (R Z1745 u66 66) u100 100),(R u115 Z2678 115),Z3498⟩,⟨Z1034,(R u71 Z1988 71),Z2805,Z3756⟩⟩,⟨⟨⟨Z451,Z4047,Z451,Z451⟩,Z1297,Z2304,(R u57 (R u29 Z3112 29) 57)⟩,⟨(R u70 Z670 70),(R (R Z1530 u93 93) u96 96),(R u57 Z2497 57),Z3317⟩,⟨Z880,Z1858,Z2721,Z3547⟩,⟨(R u70 Z1086 70),(R u48 Z2025 48),(R u115 Z2838 115),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1129 7),Z2122,Z2903⟩,⟨⟨Z512,(R (R Z4091 u32 32) u96 96),Z512,Z512⟩,Z1356,(R u48 Z2341 48),Z3186⟩,⟨(R u71 Z721 71),(R u1 Z1649 1),(R (R Z2567 u52 52) u58 58),Z3382⟩,⟨(R u115 Z937 115),(R u6 Z1915 6),Z2764,Z3633⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3881,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1170,(R Z2168 u122 122),(R u121 Z2939 121)⟩,⟨⟨Z577,Z4135,Z577,Z577⟩,Z1416,(R Z2379 u112 112),(R Z3233 u64 64)⟩,⟨(R u1 Z798 1),(R u36 Z1705 36),(R u115 Z2630 115),Z3437⟩,⟨Z987,(R u70 Z1951 70),Z2788,Z3697⟩⟩,⟨⟨⟨Z417,Z4030,Z417,Z417⟩,(R u121 Z1246 121),(R u107 Z2253 107),Z3095⟩,⟨⟨(R u6 Z638 6),Z4164,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1481,(R Z2432 u112 112),(R Z3260 u123 123)⟩,⟨Z854,(R u107 Z1783 107),Z2686,Z3509⟩,⟨(R (R Z1054 u69 69) u93 93),(R u71 Z1997 71),Z2810,Z3761⟩⟩,⟨⟨⟨Z459,Z4054,Z459,Z459⟩,Z1303,Z2318,(R u57 Z3122 57)⟩,⟨(R u70 Z677 70),(R u29 Z1546 29),(R u121 (R u115 Z2516 115) 121),Z3321⟩,⟨Z889,(R Z1874 u5 5),Z2747,Z3566⟩,⟨(R u70 Z1095 70),(R u57 Z2070 57),(R u115 Z2843 115),Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3863,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1142 71),(R (R Z2140 u44 44) u58 58),Z2909⟩,⟨⟨(R Z521 u67 67),(R (R Z4098 u32 32) u96 96),(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1370 u123 123),Z2346,Z3198⟩,⟨(R u71 Z729 71),(R u65 Z1670 65),Z2583,Z3388⟩,⟨Z951,(R u6 Z1923 6),Z2768,Z3644⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3885,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1196,(R u107 Z2203 107),(R u121 Z2943 121)⟩,⟨⟨(R u29 Z590 29),Z4139,(R u29 Z590 29),(R u29 Z590 29)⟩,(R Z1423 u96 96),(R u48 Z2385 48),Z3239⟩,⟨Z814,Z1724,(R (R u115 Z2641 115) u123 123),Z3446⟩,⟨Z1001,(R u7 Z1968 7),Z2793,Z3708⟩⟩,⟨⟨⟨Z431,(R (R Z4035 u32 32) u96 96),Z431,Z431⟩,(R u121 Z1258 121),Z2276,(R (R Z3099 u122 122) u123 123)⟩,⟨(R u6 Z647 6),(R u29 Z1490 29),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3292⟩,⟨Z863,(R u36 Z1800 36),Z2700,Z3517⟩,⟨(R u6 Z1063 6),(R u71 Z2003 71),Z2821,Z3773⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4060,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1317 u122 122),Z2326,(R u121 Z3136 121)⟩,⟨(R u7 Z688 7),Z1552,(R u121 (R u115 Z2525 115) 121),Z3331⟩,⟨(R Z897 u66 66),Z1884,Z2751,Z3572⟩,⟨(R u70 Z1102 70),(R u57 Z2083 57),Z2847,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3873,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),Z2152,(R u57 Z2920 57)⟩,⟨⟨Z538,Z4114,Z538,Z538⟩,(R Z1374 u123 123),Z2362,(R Z3207 u122 122)⟩,⟨Z739,(R u65 Z1684 65),(R Z2591 u122 122),Z3415⟩,⟨(R (R Z973 u28 28) u52 52),(R u70 Z1938 70),Z2780,Z3654⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4017,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1216,(R u107 Z2211 107),(R u57 Z3003 57)⟩,⟨⟨Z607,Z4151,Z607,Z607⟩,(R u29 Z1431 29),Z2396,Z3246⟩,⟨(R u65 Z828 65),(R (R Z1741 u66 66) u100 100),(R (R u115 Z2646 115) u123 123),Z3479⟩,⟨(R u29 Z1013 29),(R u7 Z1976 7),Z2800,Z3715⟩⟩,⟨⟨⟨Z440,Z4043,Z440,Z440⟩,(R (R Z1291 u28 28) u58 58),Z2299,Z3105⟩,⟨(R u70 Z661 70),Z1525,(R (R u48 (R Z2461 u44 44) 48) u64 64),(R (R Z3313 u96 96) u112 112)⟩,⟨Z873,(R (R (R u36 Z1824 36) u44 44) u52 52),Z2707,Z3534⟩,⟨(R u6 Z1073 6),(R u48 Z2013 48),Z2834,Z3780⟩⟩,⟨⟨⟨Z474,Z4066,Z474,Z474⟩,(R Z1321 u122 122),(R u48 Z2330 48),(R u121 Z3148 121)⟩,⟨(R u7 Z697 7),(R (R Z1581 u93 93) u96 96),(R u121 Z2532 121),Z3339⟩,⟨(R (R Z921 u3 3) u51 51),Z1892,Z2755,Z3579⟩,⟨(R u7 Z1113 7),(R u121 Z2098 121),Z2859,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3841,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1124 7),(R u121 Z2107 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u107 Z504 107),Z4074,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1350,Z2337,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u71 Z714 71),Z1640,(R (R Z2563 u52 52) u58 58),Z3376⟩,⟨Z929,Z1905,Z2760,Z3613⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3878,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1158,(R Z2164 u122 122),(R u57 Z2927 57)⟩,⟨⟨Z566,Z4121,Z566,Z566⟩,Z1410,(R Z2376 u112 112),Z3228⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1698,(R u115 Z2624 115),Z3428⟩,⟨Z981,(R u70 Z1947 70),Z2785,Z3670⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4027,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1231 57),(R (R u107 Z2221 107) u123 123),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z632 u69 69) u93 93),Z4161,(R (R Z632 u69 69) u93 93),(R (R Z632 u69 69) u93 93)⟩,(R u29 Z1452 29),Z2422,Z3257⟩,⟨Z845,Z1746,(R u115 Z2680 115),Z3500⟩,⟨Z1037,(R u71 Z1991 71),Z2806,Z3758⟩⟩,⟨⟨⟨Z453,Z4048,Z453,Z453⟩,Z1298,Z2305,(R u57 Z3116 57)⟩,⟨(R u70 Z673 70),(R (R Z1531 u93 93) u96 96),(R u57 Z2505 57),Z3318⟩,⟨Z882,Z1860,Z2722,Z3550⟩,⟨(R u70 Z1089 70),(R u48 (R u36 Z2028 36) 48),(R u115 Z2839 115),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1130 7),Z2124,Z2906⟩,⟨⟨(R u107 Z513 107),(R (R Z4093 u32 32) u96 96),(R u107 Z513 107),(R u107 Z513 107)⟩,Z1360,(R u48 Z2342 48),Z3187⟩,⟨(R u71 Z723 71),(R u1 Z1650 1),Z2570,Z3384⟩,⟨(R u115 Z939 115),(R u6 Z1918 6),Z2765,Z3635⟩⟩,⟨⟨⟨Z368,Z3882,Z368,Z368⟩,Z1176,(R u107 Z2197 107),(R u121 Z2940 121)⟩,⟨⟨Z578,Z4136,Z578,Z578⟩,Z1417,(R Z2381 u112 112),(R Z3234 u64 64)⟩,⟨(R u1 Z802 1),(R u36 Z1707 36),(R u115 Z2632 115),Z3441⟩,⟨Z988,Z1958,Z2790,Z3699⟩⟩,⟨⟨⟨Z421,Z4031,Z421,Z421⟩,(R u121 Z1251 121),(R u107 Z2259 107),Z3096⟩,⟨⟨(R u6 Z641 6),Z4165,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u29 Z1486 29),(R u48 Z2437 48),(R Z3262 u123 123)⟩,⟨Z856,(R u115 Z1784 115),Z2688,Z3510⟩,⟨(R (R Z1055 u69 69) u93 93),(R u71 Z1999 71),Z2814,Z3762⟩⟩,⟨⟨⟨Z460,Z4056,Z460,Z460⟩,Z1307,Z2323,(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u70 Z679 70),(R u29 Z1547 29),(R u121 Z2519 121),Z3323⟩,⟨(R Z892 u66 66),(R Z1875 u5 5),Z2748,Z3568⟩,⟨(R u70 Z1097 70),(R u57 Z2072 57),(R u115 Z2844 115),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3864,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1144 71),(R (R Z2141 u44 44) u58 58),Z2910⟩,⟨⟨Z527,(R (R Z4099 u32 32) u96 96),Z527,Z527⟩,(R Z1371 u123 123),Z2348,Z3199⟩,⟨(R u71 Z730 71),(R u65 Z1673 65),Z2586,Z3390⟩,⟨Z952,(R u6 Z1924 6),Z2770,Z3645⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3886,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1210 u72 72) u96 96),(R u107 Z2205 107),(R u121 Z2944 121)⟩,⟨⟨(R u29 Z596 29),Z4148,(R u29 Z596 29),(R u29 Z596 29)⟩,(R Z1426 u96 96),(R u48 Z2386 48),Z3240⟩,⟨(R u65 Z821 65),Z1725,(R (R u115 Z2642 115) u123 123),Z3469⟩,⟨Z1002,(R u7 Z1971 7),Z2794,Z3710⟩⟩,⟨⟨⟨Z433,Z4037,Z433,Z433⟩,(R Z1263 u93 93),Z2277,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u6 Z650 6),(R u29 Z1491 29),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3295⟩,⟨(R Z866 u2 2),(R (R (R u36 Z1820 36) u44 44) u52 52),Z2703,Z3519⟩,⟨(R u6 Z1065 6),(R u71 Z2004 71),(R Z2829 u51 51),Z3775⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4061,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1318 u122 122),Z2327,(R u121 Z3137 121)⟩,⟨(R u7 Z691 7),Z1553,(R u121 (R u115 Z2528 115) 121),Z3333⟩,⟨Z898,Z1886,Z2752,Z3574⟩,⟨(R u70 Z1103 70),(R Z2086 u43 43),(R u115 Z2849 115),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3874,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),Z2154,(R u57 Z2921 57)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4116,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1403,Z2363,(R Z3209 u122 122)⟩,⟨(R u48 Z746 48),Z1687,(R Z2592 u122 122),Z3417⟩,⟨(R (R Z975 u28 28) u52 52),(R u70 Z1940 70),Z2781,Z3656⟩⟩,⟨⟨⟨Z391,(R (R Z4019 u32 32) u96 96),Z391,Z391⟩,(R u57 Z1220 57),(R u107 Z2214 107),(R u57 Z3012 57)⟩,⟨⟨Z610,Z4152,Z610,Z610⟩,(R u29 Z1439 29),Z2398,Z3247⟩,⟨(R u65 Z830 65),(R (R Z1742 u66 66) u100 100),(R u115 Z2674 115),Z3489⟩,⟨(R u29 Z1022 29),(R u7 Z1977 7),Z2801,Z3733⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4044,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1292 u28 28) u58 58),Z2300,(R u57 Z3106 57)⟩,⟨(R u70 Z664 70),Z1526,Z2488,(R (R Z3314 u96 96) u112 112)⟩,⟨Z875,(R (R (R u36 Z1825 36) u44 44) u52 52),Z2710,Z3539⟩,⟨(R u6 Z1076 6),(R u48 (R u36 Z2016 36) 48),Z2835,Z3782⟩⟩,⟨⟨⟨Z477,Z4068,Z477,Z477⟩,Z1322,(R u48 Z2331 48),(R Z3155 u93 93)⟩,⟨(R u7 Z700 7),(R (R Z1582 u93 93) u96 96),Z2541,Z3341⟩,⟨(R (R Z923 u3 3) u51 51),Z1895,Z2756,Z3589⟩,⟨(R u7 Z1116 7),(R u121 Z2100 121),(R (R Z2880 u52 52) u64 64),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3854,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1126 7),(R u121 Z2109 121),Z2887⟩,⟨⟨(R u107 Z507 107),Z4075,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1351,Z2339,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u71 Z717 71),(R u1 Z1644 1),(R (R Z2565 u52 52) u58 58),Z3378⟩,⟨(R u115 Z931 115),(R u6 Z1909 6),Z2761,Z3620⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3879,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,(R Z2166 u122 122),(R u57 Z2928 57)⟩,⟨⟨Z574,Z4122,Z574,Z574⟩,Z1411,(R Z2377 u112 112),Z3231⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1701,(R u115 Z2626 115),Z3433⟩,⟨Z982,(R u70 Z1949 70),Z2786,Z3683⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4028,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1232 57),(R (R u107 Z2222 107) u123 123),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58)⟩,⟨⟨Z633,Z4162,Z633,Z633⟩,(R u29 Z1453 29),(R u107 Z2425 107),(R Z3258 u123 123)⟩,⟨Z847,(R u36 Z1747 36),(R u115 Z2682 115),Z3501⟩,⟨Z1043,(R u71 Z1993 71),Z2808,Z3759⟩⟩,⟨⟨⟨Z454,(R (R Z4050 u32 32) u96 96),Z454,Z454⟩,Z1300,Z2307,(R u57 Z3117 57)⟩,⟨(R u70 Z674 70),Z1534,(R u57 Z2506 57),Z3319⟩,⟨Z884,Z1866,Z2726,Z3563⟩,⟨(R u70 Z1091 70),(R (R (R Z2059 u72 72) u100 100) u112 112),Z2840,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3861,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1132,Z2126,Z2907⟩,⟨⟨(R u107 Z516 107),(R (R Z4095 u32 32) u96 96),(R u107 Z516 107),(R u107 Z516 107)⟩,Z1362,(R u48 Z2343 48),Z3188⟩,⟨(R u71 Z726 71),(R u1 Z1655 1),Z2573,Z3385⟩,⟨(R u115 Z942 115),(R u6 Z1920 6),Z2766,Z3641⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3883,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1184 u8 8) u32 32),(R u107 Z2198 107),(R u121 Z2941 121)⟩,⟨⟨Z579,Z4137,Z579,Z579⟩,Z1421,Z2382,(R Z3235 u64 64)⟩,⟨(R u1 Z804 1),Z1710,(R u115 Z2636 115),Z3443⟩,⟨Z992,(R u7 Z1962 7),Z2791,Z3703⟩⟩,⟨⟨⟨Z424,Z4032,Z424,Z424⟩,(R u121 Z1252 121),Z2265,Z3097⟩,⟨⟨(R u6 Z642 6),Z4166,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u29 Z1487 29),(R u48 Z2439 48),(R Z3263 u123 123)⟩,⟨Z858,(R u115 (R u107 Z1786 107) 115),Z2691,Z3512⟩,⟨(R (R Z1056 u69 69) u93 93),(R u71 Z2000 71),Z2815,Z3763⟩⟩,⟨⟨⟨Z463,Z4058,Z463,Z463⟩,Z1309,Z2324,(R u57 (R u29 Z3124 29) 57)⟩,⟨Z682,(R u29 Z1549 29),(R u121 Z2522 121),Z3327⟩,⟨(R Z894 u66 66),Z1880,Z2749,Z3569⟩,⟨(R u70 Z1099 70),(R u57 Z2074 57),(R u115 Z2845 115),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3866,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1146 71),(R (R Z2143 u44 44) u58 58),Z2911⟩,⟨⟨Z528,(R (R Z4100 u32 32) u96 96),Z528,Z528⟩,(R Z1372 u123 123),Z2360,(R Z3205 u122 122)⟩,⟨(R u71 Z732 71),(R u65 Z1676 65),(R Z2588 u122 122),Z3403⟩,⟨Z954,(R u6 Z1925 6),Z2771,Z3651⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4015,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1213 u72 72) u96 96),(R u107 Z2207 107),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u29 Z599 29),Z4149,(R u29 Z599 29),(R u29 Z599 29)⟩,(R Z1427 u96 96),(R u48 Z2390 48),Z3241⟩,⟨(R u65 Z824 65),Z1727,(R (R u115 Z2644 115) u123 123),Z3470⟩,⟨Z1003,(R u7 Z1973 7),Z2796,Z3712⟩⟩,⟨⟨⟨Z434,Z4039,Z434,Z434⟩,Z1269,Z2283,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u6 Z651 6),Z1499,(R (R u48 Z2459 48) u64 64),Z3301⟩,⟨(R Z868 u2 2),(R (R u36 Z1821 36) u44 44),Z2704,Z3521⟩,⟨(R u6 Z1067 6),Z2005,(R Z2832 u51 51),Z3776⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4062,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1319 u122 122),Z2328,(R u121 Z3142 121)⟩,⟨(R u7 Z694 7),Z1578,(R u121 (R u115 Z2529 115) 121),Z3335⟩,⟨Z900,Z1889,Z2753,Z3575⟩,⟨Z1105,(R u121 (R u107 Z2093 107) 121),(R u115 Z2850 115),Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3875,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1153 71),Z2156,(R u57 Z2922 57)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4118,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1404,Z2365,(R Z3210 u122 122)⟩,⟨(R u48 Z752 48),Z1693,(R Z2593 u122 122),Z3424⟩,⟨(R (R Z976 u28 28) u52 52),(R u70 Z1941 70),Z2782,Z3660⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4021,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 (R u29 Z1223 29) 57),(R (R u107 Z2217 107) u123 123),Z3052⟩,⟨⟨Z613,Z4158,Z613,Z613⟩,(R u29 Z1440 29),(R u107 Z2419 107),Z3251⟩,⟨(R u65 Z832 65),(R (R Z1743 u66 66) u100 100),(R u115 Z2675 115),Z3491⟩,⟨(R Z1027 u5 5),(R u7 Z1978 7),Z2802,Z3735⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4045,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1293 u28 28) u58 58),Z2301,(R u57 Z3110 57)⟩,⟨(R u70 Z667 70),(R (R Z1528 u93 93) u96 96),(R u57 Z2493 57),(R (R Z3315 u96 96) u112 112)⟩,⟨Z876,Z1852,Z2712,Z3545⟩,⟨(R u6 Z1077 6),(R u48 Z2019 48),Z2836,Z3783⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z4070,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R Z1344 u28 28),(R u48 Z2332 48),Z3158⟩,⟨(R u7 Z701 7),(R (R Z1583 u93 93) u96 96),Z2547,Z3372⟩,⟨(R (R Z924 u3 3) u51 51),(R Z1900 u69 69),Z2757,Z3591⟩,⟨(R u7 Z1118 7),(R u121 (R u107 Z2102 107) 121),(R (R Z2881 u52 52) u64 64),Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
