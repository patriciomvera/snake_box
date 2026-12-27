import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3375481) (lf 286727) (lf 286727)) (lf 102816082649251) (lf 14832738507) (lf 140203907735727)) (node (node (lf 1695919) (lf 12080021511) (lf 1695919) (lf 1695919)) (lf 417827) (lf 1549304248956157976) (lf 210015244501054)) (node (node (lf 4093878299) (lf 10201382936) (lf 4093878299) (lf 4093878299)) (lf 103366643761306) (lf 1153045214430625952) (lf 3162395)) (node (node (lf 29139809902627) (lf 15704342618) (lf 29139809902627) (lf 29139809902627)) (lf 5033746499) (lf 1941613) (lf 3244363))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (lf 7315365933) (lf 7449862223) (lf 13577312605488510795824)) (node (node (lf 10109040946669330530323) (lf 15704342535) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 103366241058964) (lf 68725718605901) (lf 141304358904033)) (node (node (lf 14832345237) (lf 136350717116456) (lf 14832345237) (lf 14832345237)) (lf 8389107741) (lf 1603336999258325028) (lf 3424553)) (node (node (lf 125905692598437) (lf 138553766936676) (lf 125905692598437) (lf 125905692598437)) (lf 1630279) (lf 68726792429613) (lf 3391835))) (node (node (node (lf 368657) (lf 12080685108) (lf 368657) (lf 368657)) (lf 4228243495) (lf 62127843418185) (lf 811059)) (node (node (lf 10256524826167014998022) (lf 12482723857) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 466985) (lf 69825498701915) (lf 3326211)) (node (node (lf 14966595743) (lf 12482936890) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 13208364209366475784230) (lf 3506485)) (node (node (lf 92370185240710) (lf 139654889193596) (lf 92370185240710) (lf 92370185240710)) (lf 128107132035271) (lf 139104396091597) (lf 3457381))) (node (node (node (lf 253969) (lf 15704563818) (lf 253969) (lf 253969)) (lf 62125695688745) (lf 5704818709) (lf 1711436585126035516)) (node (node (lf 828750302635262088) (lf 16107044881) (lf 828750302635262088) (lf 828750302635262088)) (lf 101716973658265) (lf 1843297) (lf 3326221)) (node (node (lf 725166411895472272) (lf 131954818023496) (lf 725166411895472272) (lf 725166411895472272)) (lf 140200551866543) (lf 61030211084363) (lf 3473729)) (node (lf 6789194545579406164104) (lf 129206509478091) (lf 69826572574799) (lf 3285391)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 837765199746654370) (lf 15906513101) (lf 1144046262788374702)) (node (node (lf 270353) (lf 13422362631) (lf 270353) (lf 270353)) (lf 1482805) (lf 1558297154291458122) (lf 141304358887647)) (node (node (lf 6241394717) (lf 138548666662936) (lf 6241394717) (lf 6241394717)) (lf 4094124077) (lf 6778806307) (lf 3178785)) (node (node (lf 29140078370853) (lf 17046683738) (lf 29140078370853) (lf 29140078370853)) (lf 55530236715075) (lf 62129722712109) (lf 3178833))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (lf 15906218155) (lf 16040730831) (lf 141303419363561)) (node (node (lf 29139004497941) (lf 16643981319) (lf 29139004497941) (lf 29139004497941)) (lf 4228177943) (lf 68725987057693) (lf 141303956250849)) (node (node (lf 2214846491) (lf 109963242962996) (lf 2214846491) (lf 2214846491)) (lf 103916399665325) (lf 129757943210180) (lf 3195179)) (node (node (lf 8412490009117514285188) (lf 16643981414) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12027628456416746422278) (lf 132507057873125) (lf 3277151))) (node (node (node (lf 630829) (lf 13422862408) (lf 630829) (lf 630829)) (lf 11879702695) (lf 101553901283135817486237712) (lf 141303956185273)) (node (node (lf 18143619768341) (lf 688145) (lf 18143619768341) (lf 18143619768341)) (lf 8120639529) (lf 69825364451407) (lf 3482023)) (node (node (lf 12819095703) (lf 12483084346) (lf 12819095703) (lf 12819095703)) (lf 516143) (lf 136904835899593) (lf 3424567)) (node (lf 26940786663461) (lf 936859236700815496) (lf 8855504637150434525356) (lf 3408231))) (node (node (node (lf 385055) (lf 16644087928) (lf 385055) (lf 385055)) (lf 7583703085) (lf 14899789974) (lf 141304224653501)) (node (node (lf 50029859676187) (lf 16912449553) (lf 50029859676187) (lf 50029859676187)) (lf 101716906541208) (lf 6510338081) (lf 3260687)) (node (node (lf 2885984291) (lf 737364) (lf 2885984291) (lf 2885984291)) (lf 139650796044446) (lf 61030076801067) (lf 3424579)) (node (lf 8560118009301034107016) (lf 5436448843) (lf 61030076833839) (lf 3408241)))) (node (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (lf 3020251173) (lf 5436465227) (lf 1974385)) (node (node (lf 1319057) (lf 737287) (lf 1319057) (lf 1319057)) (lf 11363446580124630417428) (lf 1558297154224209946) (lf 140754602934462)) (node (node (lf 10805813403) (lf 109962437656616) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 7181459523) (lf 3195173)) (node (node (lf 88253503491431971867082756) (lf 131956428636256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55530505183301) (lf 68726792478797) (lf 3375445))) (node (node (node (lf 1630343) (lf 1187845) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 14966972615) (lf 141303419347153)) (node (node (lf 83418980732527781374738436) (lf 17046683655) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1396146674166186006) (lf 139103322218701) (lf 1157563659344281824)) (node (node (lf 2080595991) (lf 125356405981236) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 1062977070777794724) (lf 3178801)) (node (node (lf 56628003282983) (lf 136355146301546) (lf 56628003282983) (lf 56628003282983)) (lf 1646665) (lf 139104127639781) (lf 3408225))) (node (node (node (lf 1679505) (lf 1089626) (lf 1679505) (lf 1679505)) (lf 12819226795) (lf 132505178579145) (lf 16712007864)) (node (node (lf 2214797333) (lf 15033171985) (lf 2214797333) (lf 2214797333)) (lf 8120639541) (lf 15101321423) (lf 3178761)) (node (node (lf 2214846489) (lf 138550948364346) (lf 2214846489) (lf 2214846489)) (lf 8523341855) (lf 136905372803241) (lf 3391803)) (node (lf 10920724715757726105608) (lf 1663051) (lf 1957999) (lf 3359083))) (node (node (node (lf 1302673) (lf 17046741118) (lf 1302673) (lf 1302673)) (lf 132503030833321) (lf 8120868937) (lf 140754468831420)) (node (node (lf 50031738707987) (lf 92369177608216) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455804051498) (lf 141302345490653) (lf 3178773)) (node (node (lf 3422871587) (lf 15704342612) (lf 3422871587) (lf 3422871587)) (lf 4228259873) (lf 13355938164155175485482) (lf 3227973)) (node (lf 58827831894059) (lf 6241787981) (lf 69826438291503) (lf 3539313)))) (node (node (node (node (lf 565253) (lf 3473789) (lf 565253) (lf 565253)) (lf 4094042157) (lf 5302214727) (lf 62129722499121)) (node (node (lf 1812111379) (lf 15301640199) (lf 1812111379) (lf 1812111379)) (lf 103915996881045) (lf 53332555816989) (lf 141304359002353)) (node (node (lf 10805813397) (lf 125355600674856) (lf 10805813397) (lf 10805813397)) (lf 4094074925) (lf 55531981545509) (lf 3227943)) (node (node (lf 125905424130211) (lf 15301656676) (lf 125905424130211) (lf 125905424130211)) (lf 97926681079912863791333380) (lf 62129722662957) (lf 3178841))) (node (node (node (lf 110512261243017) (lf 10201636888) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 1712209) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 11274616849) (lf 1237015) (lf 1237015)) (lf 466997) (lf 138553499295900) (lf 3219847)) (node (node (lf 6375858207) (lf 136351522422836) (lf 6375858207) (lf 6375858207)) (lf 1135011022429913260) (lf 1612349146651181126) (lf 3375413)) (node (node (lf 6912598055) (lf 138554572243056) (lf 6912598055) (lf 6912598055)) (lf 4899528713) (lf 139104127639725) (lf 3514795))) (node (node (node (lf 1417373) (lf 15301910628) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 8855378520966094717072) (lf 68726792364093)) (node (node (lf 720660063086346376) (lf 835601) (lf 720660063086346376) (lf 720660063086346376)) (lf 3825541145) (lf 140202833862815) (lf 3195149)) (node (node (lf 6509830169) (lf 123158724870216) (lf 6509830169) (lf 6509830169)) (lf 69823216705583) (lf 1080992018976014504) (lf 3350935)) (node (lf 101716168335497) (lf 58829979639883) (lf 62129856929839) (lf 3309933))) (node (node (node (lf 1433735) (lf 10200743943) (lf 1433735) (lf 1433735)) (lf 3959857203) (lf 6510157849) (lf 2089087)) (node (node (lf 10604478619) (lf 10201235480) (lf 10604478619) (lf 10604478619)) (lf 11584834533905444192282) (lf 1153045214564942032) (lf 3162391)) (node (node (lf 11476967587) (lf 17046683732) (lf 11476967587) (lf 11476967587)) (lf 1441185969377509408) (lf 130857723322538) (lf 3227975)) (node (lf 96218878664867) (lf 7315628109) (lf 140203907735787) (lf 3473779))))) (node (node (node (node (node (lf 548871) (lf 3408249) (lf 548871) (lf 548871)) (lf 129204361715875) (lf 15906480331) (lf 140203773485263)) (node (node (lf 927837191354318982) (lf 12080701492) (lf 927837191354318982) (lf 927837191354318982)) (lf 417811) (lf 52233044189259) (lf 1720444884026638398)) (node (node (lf 6241361947) (lf 128653061865496) (lf 6241361947) (lf 6241361947)) (lf 104466155389082) (lf 6913040483) (lf 3195163)) (node (node (lf 55528088969251) (lf 16107044954) (lf 55528088969251) (lf 55528088969251)) (lf 6644392003) (lf 62129722712165) (lf 3342667))) (node (node (node (lf 73735) (lf 3408255) (lf 73735) (lf 73735)) (lf 11879686315) (lf 14027448523) (lf 1657386792661942320)) (node (node (lf 1220629) (lf 15704580202) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 68725718605853) (lf 141304224751857)) (node (node (lf 14832607389) (lf 138549740404776) (lf 14832607389) (lf 14832607389)) (lf 68723570810925) (lf 1603340847750348836) (lf 3457321)) (node (node (lf 125906229469349) (lf 139653278580836) (lf 125906229469349) (lf 125906229469349)) (lf 56629748359235) (lf 110016382146554406048989228) (lf 3440987))) (node (node (node (lf 630801) (lf 12482723845) (lf 630801) (lf 630801)) (lf 7449468967) (lf 62128917192781) (lf 24831082546)) (node (node (lf 10671562903) (lf 12483436602) (lf 10671562903) (lf 10671562903)) (lf 466969) (lf 53332690034719) (lf 3350935)) (node (node (lf 10671579287) (lf 12482986042) (lf 10671579287) (lf 10671579287)) (lf 516155) (lf 136905372803301) (lf 3522869)) (node (lf 95668787273862) (lf 128106595147913) (lf 139104396091565) (lf 3506533))) (node (node (node (lf 385041) (lf 16107044869) (lf 385041) (lf 385041)) (lf 7583703087) (lf 1531274456545656852) (lf 1711436585126035516)) (node (node (lf 1269787) (lf 16107315312) (lf 1269787) (lf 1269787)) (lf 136901614280873) (lf 6510338141) (lf 3162383)) (node (node (lf 1008894837821505680) (lf 136352864600136) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 140200551866527) (lf 61030211084331) (lf 3522881)) (node (lf 8560081976655523119240) (lf 13826097355) (lf 69826572574767) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 14832738501) (lf 1080995317913600174)) (node (node (lf 401425) (lf 13422878792) (lf 401425) (lf 401425)) (lf 29140480991253) (lf 12765570287955624935450) (lf 141304358756543)) (node (node (lf 4093878293) (lf 139648178307096) (lf 4093878293) (lf 4093878293)) (lf 4094124061) (lf 7181492323) (lf 3211553)) (node (node (lf 55528357437477) (lf 125359358771296) (lf 55528357437477) (lf 55528357437477)) (lf 55530505150531) (lf 68726792478821) (lf 3211601))) (node (node (node (lf 1122439) (lf 3539327) (lf 1122439) (lf 1122439)) (lf 12684992677) (lf 13893198023) (lf 132507192074449)) (node (node (lf 46732801155093) (lf 16644104312) (lf 46732801155093) (lf 46732801155093)) (lf 11437260579666500304918) (lf 68725718556749) (lf 1157564759124410592)) (node (node (lf 2214846487) (lf 12080283700) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 129757943210148) (lf 3244331)) (node (node (lf 1368103) (lf 16912449638) (lf 1368103) (lf 1368103)) (lf 12027736546106405347334) (lf 139104396091627) (lf 3318163))) (node (node (node (lf 9887797121271134814212) (lf 688133) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819243183) (lf 123709085573321) (lf 17181909224)) (node (node (lf 1677910037) (lf 1187924) (lf 1677910037) (lf 1677910037)) (lf 8120639513) (lf 69825364451359) (lf 3514795)) (node (node (lf 14966841503) (lf 128655343566906) (lf 14966841503) (lf 14966841503)) (lf 516127) (lf 136904835899561) (lf 3473719)) (node (lf 31339370061863) (lf 1044945627757707400) (lf 9298240007368015970476) (lf 3424615))) (node (node (node (lf 647199) (lf 16912449541) (lf 647199) (lf 647199)) (lf 7583703081) (lf 6510256201) (lf 141304224522429)) (node (node (lf 50029725442067) (lf 16912621692) (lf 50029725442067) (lf 50029725442067)) (lf 136351858458792) (lf 6510321697) (lf 3293455)) (node (node (lf 3422855203) (lf 15033172052) (lf 3422855203) (lf 3422855203)) (lf 139650795946142) (lf 13355938164705535475786) (lf 3490115)) (node (lf 1400875) (lf 5167996997) (lf 69826438324303) (lf 3441009)))) (node (node (node (node (lf 73733) (lf 3391869) (lf 73733) (lf 73733)) (lf 4094009387) (lf 5436465223) (lf 62129856946257)) (node (node (lf 1450129) (lf 1106010) (lf 1450129) (lf 1450129)) (lf 11363464594523139899412) (lf 1810525) (lf 1153061708313116862)) (node (node (lf 10537361557) (lf 11274977320) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 7181459491) (lf 3227941)) (node (node (lf 88255274378863047984037892) (lf 136354475212896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042054213) (lf 68726792478765) (lf 3391829))) (node (node (node (lf 1122313) (lf 1089553) (lf 1122313) (lf 1122313)) (lf 3288719403) (lf 16040714439) (lf 141303419314385)) (node (node (lf 99516339658901) (lf 17046757502) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973103722518) (lf 139103322218653) (lf 3162371)) (node (node (lf 4228112411) (lf 12080431156) (lf 4228112411) (lf 4228112411)) (lf 139100905971885) (lf 61029808365607) (lf 3211569)) (node (node (lf 6912548903) (lf 138554169589866) (lf 6912548903) (lf 6912548903)) (lf 44535120453701) (lf 130307900350669) (lf 3440993))) (node (node (node (lf 1286277) (lf 15033171973) (lf 1286277) (lf 1286277)) (lf 16040452267) (lf 132506252353741) (lf 140754200363192)) (node (node (lf 3825410069) (lf 15033573472) (lf 3825410069) (lf 3825410069)) (lf 31339638497305) (lf 17114603743) (lf 3211529)) (node (node (lf 6509830175) (lf 139650460008506) (lf 6509830175) (lf 6509830175)) (lf 4228341807) (lf 132506789159081) (lf 3440955)) (node (lf 10920724719606218145800) (lf 50033081294923) (lf 62129856929895) (lf 3391851))) (node (node (node (lf 1433745) (lf 139271) (lf 1433745) (lf 1433745)) (lf 797232803100295312) (lf 5704851481) (lf 140754468700348)) (node (node (lf 10404224882845128286226) (lf 98966247473176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834534455804051482) (lf 123710025212065) (lf 3195157)) (node (node (lf 6644097059) (lf 16107044948) (lf 6644097059) (lf 6644097059)) (lf 1441185969646010416) (lf 131407546245291) (lf 3342661)) (node (lf 58827831861283) (lf 7315529805) (lf 110620845065368920025317422) (lf 3359091)))) (node (node (node (node (lf 1122437) (lf 3506557) (lf 1122437) (lf 1122437)) (lf 7315267629) (lf 7449731147) (lf 1657386792662171728)) (node (node (lf 3422724115) (lf 15301927012) (lf 3422724115) (lf 3422724115)) (lf 103366442524836) (lf 51133398294605) (lf 141304359002337)) (node (node (lf 12684894365) (lf 11275124776) (lf 12684894365) (lf 12684894365)) (lf 4094074909) (lf 59930162274341) (lf 3326247)) (node (node (lf 99517413499043) (lf 128658162139236) (lf 99517413499043) (lf 99517413499043)) (lf 125907840344261) (lf 68727060930637) (lf 3211609))) (node (node (node (lf 6198790635083801870468) (lf 11274616837) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3154468903) (lf 62127843434573) (lf 9445818464107209818288)) (node (node (lf 1677910035) (lf 11275477032) (lf 1677910035) (lf 1677910035)) (lf 3825639465) (lf 138553297830044) (lf 3227907)) (node (node (lf 10805829787) (lf 138550545711156) (lf 10805829787) (lf 10805829787)) (lf 1135011022429913244) (lf 1612349146651181094) (lf 3391797)) (node (node (lf 88859811084653856798556166) (lf 139654083887216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5436416069) (lf 139104396091621) (lf 3375461))) (node (node (node (lf 1679517) (lf 835589) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 8855446076609906966672) (lf 208915598770268)) (node (node (lf 828750302635278484) (lf 1187942) (lf 828750302635278484) (lf 828750302635278484)) (lf 8120639529) (lf 17114587343) (lf 3244301)) (node (node (lf 87046200935750735069642768) (lf 125357748158536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216705567) (lf 1117020815994978472) (lf 3375425)) (node (lf 97318121808009) (lf 58829979607107) (lf 69826572574823) (lf 3342701))) (node (node (node (lf 1695879) (lf 10201653272) (lf 1695879) (lf 1695879)) (lf 3557187619) (lf 8120967193) (lf 69826438225983)) (node (node (lf 1286173) (lf 10201284632) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 1013431976714698912) (lf 3211543)) (node (node (lf 11476983971) (lf 15033172058) (lf 11476983971) (lf 11476983971)) (lf 1441184869865881632) (lf 1071986469458493610) (lf 3342663)) (node (lf 102815948431523) (lf 100344827939109294114947140) (lf 132507192090831) (lf 3506547))))) (node (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (lf 129205167055019) (lf 14027432133) (lf 140203773485231)) (node (node (lf 1187857) (lf 12482723847) (lf 1187857) (lf 1187857)) (lf 3959840803) (lf 52233044189211) (lf 1720444884026638398)) (node (node (lf 2214830101) (lf 131951596797976) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 7181475939) (lf 3244315)) (node (node (lf 55528357404707) (lf 16643981402) (lf 55528357404707) (lf 55528357404707)) (lf 11880144576919061954627) (lf 68727060930667) (lf 3375437))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (lf 11611234469) (lf 14027448519) (lf 1657386792527724592)) (node (node (lf 29138736029715) (lf 16107044871) (lf 29138736029715) (lf 29138736029715)) (lf 4228276263) (lf 68725987057749) (lf 141304224751841)) (node (node (lf 8117414157133615939732) (lf 139649252048936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810909) (lf 130307766132901) (lf 3522857)) (node (node (lf 125906229502117) (lf 15704342630) (lf 125906229502117) (lf 125906229502117)) (lf 56630151028807) (lf 110016824881924623630434348) (lf 3490139))) (node (node (node (lf 368645) (lf 12483338298) (lf 368645) (lf 368645)) (lf 7449600047) (lf 62128917192777) (lf 2039929)) (node (node (lf 86871620378758) (lf 13422362641) (lf 86871620378758) (lf 86871620378758)) (lf 991289) (lf 69825498701903) (lf 3416479)) (node (node (lf 12819095707) (lf 123157785346106) (lf 12819095707) (lf 12819095707)) (lf 4228341791) (lf 132506789388489) (lf 3359031)) (node (lf 95668720124038) (lf 114912455598217) (lf 139104127590605) (lf 3539301))) (node (node (node (lf 647185) (lf 16107217008) (lf 647185) (lf 647185)) (lf 3288703017) (lf 1826967) (lf 1711436585126035516)) (node (node (lf 17044376608787) (lf 16643981329) (lf 17044376608787) (lf 17044376608787)) (lf 136901614280857) (lf 53332690051153) (lf 3211535)) (node (node (lf 1335331) (lf 138551887888456) (lf 1335331) (lf 1335331)) (lf 105015844126878) (lf 59930565173291) (lf 3547567)) (node (lf 8560118005452542083208) (lf 15705145547) (lf 69826438324327) (lf 3342703)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 15906480325) (lf 1144046262788145326)) (node (node (lf 663569) (lf 688135) (lf 663569) (lf 663569)) (lf 11363464596172608782372) (lf 1558297154291458074) (lf 140754603065566)) (node (node (lf 6241361941) (lf 98967321215016) (lf 6241361941) (lf 6241361941)) (lf 8389107771) (lf 6913024067) (lf 3277089)) (node (node (lf 55528894308389) (lf 15033221216) (lf 55528894308389) (lf 55528894308389)) (lf 55531042021443) (lf 59930565189709) (lf 3244369))) (node (node (node (lf 1237127) (lf 1089543) (lf 1237127) (lf 1237127)) (lf 15906218149) (lf 14966972619) (lf 141303419347177)) (node (node (lf 46732801187861) (lf 16912449543) (lf 46732801187861) (lf 46732801187861)) (lf 1396149973103820838) (lf 68725718556701) (lf 1157564759124345056)) (node (node (lf 4228128799) (lf 12080332852) (lf 4228128799) (lf 4228128799)) (lf 139100906021045) (lf 127558718357668) (lf 3260715)) (node (node (lf 2751782947) (lf 17046683750) (lf 2751782947) (lf 2751782947)) (lf 13893181639) (lf 132507057873101) (lf 3342687))) (node (node (node (lf 1286289) (lf 1089620) (lf 1286289) (lf 1286289)) (lf 16040468655) (lf 132506252353743) (lf 140754200363192)) (node (node (lf 2214797335) (lf 737297) (lf 2214797335) (lf 2214797335)) (lf 3825639465) (lf 12913153249393756454942) (lf 3547567)) (node (node (lf 1318945) (lf 131953878499386) (lf 1318945) (lf 1318945)) (lf 1040447) (lf 128108474212521) (lf 3522871)) (node (lf 10920724719606218145828) (lf 1044949476249747592) (lf 9298226494919463764140) (lf 3457383))) (node (node (node (lf 647215) (lf 16912523388) (lf 647215) (lf 647215)) (lf 91882494582086001678942224) (lf 8120967253) (lf 139104127525053)) (node (node (lf 50031738724379) (lf 17046683665) (lf 50031738724379) (lf 50031738724379)) (lf 136351858360472) (lf 6510223393) (lf 3326223)) (node (node (lf 6644080675) (lf 15301640276) (lf 6644080675) (lf 6644080675)) (lf 4228358193) (lf 13355938164705535475754) (lf 3178821)) (node (lf 58827026571307) (lf 7315497035) (lf 69826438324271) (lf 3457393)))) (node (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (lf 7315234859) (lf 6376005711) (lf 62129856946225)) (node (node (lf 1712273) (lf 15033171975) (lf 1712273) (lf 1712273)) (lf 11363464596172608667668) (lf 53332555817045) (lf 140203706269886)) (node (node (lf 12684861595) (lf 11275026472) (lf 12684861595) (lf 12684861595)) (lf 68723570860077) (lf 1876069) (lf 3309861)) (node (node (lf 88255274414894044026257412) (lf 138553498501216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55531042086981) (lf 68727060930661) (lf 3424597))) (node (node (node (lf 40134926082057) (lf 1187973) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 16040845519) (lf 9445818464107210014928)) (node (node (lf 85772108734596) (lf 10200743953) (lf 85772108734596) (lf 85772108734596)) (lf 1396149972701069334) (lf 138553499295948) (lf 3187075)) (node (node (lf 6375596059) (lf 128654940913716) (lf 6375596059) (lf 6375596059)) (lf 139100905971869) (lf 56631493189671) (lf 3260721)) (node (node (lf 56628003266595) (lf 139653681234026) (lf 56628003266595) (lf 56628003266595)) (lf 40136939708425) (lf 130307900350637) (lf 3473761))) (node (node (node (lf 1417349) (lf 15033475168) (lf 1417349) (lf 1417349)) (lf 12819226791) (lf 132506252353737) (lf 140754200363192)) (node (node (lf 2214797321) (lf 15301640209) (lf 2214797321) (lf 2214797321)) (lf 66524279119913) (lf 15101321375) (lf 3227913)) (node (node (lf 2214830105) (lf 13422461000) (lf 2214830105) (lf 2214830105)) (lf 4228341791) (lf 136904835670185) (lf 3522875)) (node (lf 10920724719606218129416) (lf 50032947060803) (lf 69826572574827) (lf 3441003))) (node (node (node (lf 1695889) (lf 1187847) (lf 1695889) (lf 1695889)) (lf 1080961229026328720) (lf 8120868889) (lf 139104060407996)) (node (node (lf 10404368998033204142098) (lf 102264782405656) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834534455803985946) (lf 141302345490641) (lf 3227925)) (node (node (lf 6644129827) (lf 16643981396) (lf 6644129827) (lf 6644129827)) (lf 1441185969646010400) (lf 130307900137643) (lf 3162439)) (node (lf 10994520702001000833058) (lf 6241755205) (lf 110621361578709332567638062) (lf 3391859)))) (node (node (node (node (lf 1220741) (lf 3539325) (lf 1220741) (lf 1220741)) (lf 4094009381) (lf 6375989319) (lf 1657386792662171696)) (node (node (lf 1812127763) (lf 835591) (lf 1812127763) (lf 1812127763)) (lf 103366442524820) (lf 68725718605909) (lf 141304358969585)) (node (node (lf 14832378013) (lf 128654135607336) (lf 14832378013) (lf 14832378013)) (lf 8389107765) (lf 1603340847750594628) (lf 3375401)) (node (node (lf 125906229436579) (lf 131956697071716) (lf 125906229436579) (lf 125906229436579)) (lf 112163609419908) (lf 68727060930605) (lf 3227993))) (node (node (node (lf 7379454313395251101828) (lf 11275378728) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228243499) (lf 62127843434569) (lf 9445818464106941382832)) (node (node (lf 2080579607) (lf 12080021521) (lf 2080579607) (lf 2080579607)) (lf 3825639449) (lf 1826911) (lf 3260675)) (node (node (lf 10805829783) (lf 139650057355316) (lf 10805829783) (lf 10805829783)) (lf 1135011022429847708) (lf 1612345298024710182) (lf 3424565)) (node (node (lf 96218610196643) (lf 138555109113976) (lf 96218610196643) (lf 96218610196643)) (lf 44535120437257) (lf 132507057823949) (lf 3391845))) (node (node (node (lf 1679533) (lf 1089638) (lf 1679533) (lf 1679533)) (lf 62125695688749) (lf 6241820741) (lf 208915598770236)) (node (node (lf 828746454143238280) (lf 15704342545) (lf 828746454143238280) (lf 828746454143238280)) (lf 8120639513) (lf 17114587295) (lf 3260685)) (node (node (lf 123705863954585) (lf 13422608456) (lf 123705863954585) (lf 123705863954585)) (lf 8523341871) (lf 1117024664621220008) (lf 3408193)) (node (lf 101716168319113) (lf 12175256455500821782594) (lf 62129856897103) (lf 3162479))) (node (node (node (lf 1433759) (lf 11274616839) (lf 1433759) (lf 1433759)) (lf 3557187603) (lf 8120770585) (lf 210015244632158)) (node (node (lf 2214830107) (lf 123155503644696) (lf 2214830107) (lf 2214830107)) (lf 104466222637226) (lf 1153045214564941984) (lf 3227927)) (node (node (lf 93469629776035) (lf 15301640282) (lf 93469629776035) (lf 93469629776035)) (lf 4765294659) (lf 129758144315562) (lf 3162443)) (node (lf 129204227498147) (lf 14027432139) (lf 132507192090799) (lf 3539315))))) (node (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (lf 129205167022243) (lf 14832771277) (lf 1144046262788374734)) (node (node (lf 139273) (lf 12483354682) (lf 139273) (lf 139273)) (lf 3959840787) (lf 52232909840411) (lf 1720444884026638398)) (node (node (lf 4093911069) (lf 136349643374616) (lf 4093911069) (lf 4093911069)) (lf 4094124085) (lf 6778806339) (lf 3277083)) (node (node (lf 55528894275619) (lf 16912449626) (lf 55528894275619) (lf 55528894275619)) (lf 1613893) (lf 62129722712141) (lf 3440973))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (lf 12684992683) (lf 14966989007) (lf 132507192107241)) (node (node (lf 46732801122323) (lf 16107233392) (lf 46732801122323) (lf 46732801122323)) (lf 3422871575) (lf 68725987057741) (lf 141304224686305)) (node (node (lf 1302559) (lf 102266661453876) (lf 1302559) (lf 1302559)) (lf 95509714816837451367415836) (lf 130307497435301) (lf 3162411)) (node (node (lf 6641602578041397330052) (lf 16107044966) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 56630151012419) (lf 110016824868412175078228012) (lf 3277149))) (node (node (node (lf 368669) (lf 13422362629) (lf 368669) (lf 368669)) (lf 11879702699) (lf 101553310987325458780586000) (lf 25233924152)) (node (node (lf 1253401) (lf 13422960712) (lf 1253401) (lf 1253401)) (lf 3825541145) (lf 69825498701855) (lf 3449251)) (node (node (lf 14966579355) (lf 125356808634426) (lf 14966579355) (lf 14966579355)) (lf 8523341883) (lf 132506789388457) (lf 3408183)) (node (lf 1384489) (lf 1044949476249747652) (lf 139104127590573) (lf 3359079))) (node (node (node (lf 647175) (lf 16643981317) (lf 647175) (lf 647175)) (lf 62125695672361) (lf 1630359) (lf 141304224653533)) (node (node (lf 32437673631771) (lf 16644186232) (lf 32437673631771) (lf 32437673631771)) (lf 136901614182553) (lf 6510338129) (lf 3244303)) (node (node (lf 2617548835) (lf 139651399532616) (lf 2617548835) (lf 2617548835)) (lf 139650796044462) (lf 59930564976683) (lf 3391811)) (node (lf 8560118009301034123400) (lf 1679437) (lf 61030076833871) (lf 3375473)))) (node (node (node (node (lf 10872733828) (lf 3219847) (lf 10872733828) (lf 10872733828)) (lf 3288703019) (lf 15906611405) (lf 1144045712696787118)) (node (node (lf 1187977) (lf 1106004) (lf 1187977) (lf 1187977)) (lf 11363464596172608782356) (lf 1558296054712582170) (lf 140754603065534)) (node (node (lf 6241624093) (lf 102265856147496) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 6913024035) (lf 3178789)) (node (node (lf 55528894341157) (lf 128657893703776) (lf 55528894341157) (lf 55528894341157)) (lf 46734412161093) (lf 59930565189677) (lf 3342673))) (node (node (node (lf 1368199) (lf 1106053) (lf 1368199) (lf 1368199)) (lf 15906349229) (lf 16040714443) (lf 132507057856721)) (node (node (lf 83417800140907063963435012) (lf 16912539772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1396149973103820822) (lf 105180088500219139439820828) (lf 1157564758855909600)) (node (node (lf 6375612447) (lf 123157382692916) (lf 6375612447) (lf 6375612447)) (lf 139100906021037) (lf 129757741613220) (lf 3309867)) (node (node (lf 3154452519) (lf 131957099724906) (lf 3154452519) (lf 3154452519)) (lf 113263121064070) (lf 132507057873069) (lf 3375457))) (node (node (node (lf 1417361) (lf 737285) (lf 1417361) (lf 1417361)) (lf 11745452199) (lf 123709085556937) (lf 17181909176)) (node (node (lf 3825410071) (lf 1187930) (lf 3825410071) (lf 3825410071)) (lf 3825639449) (lf 12913288357932668928030) (lf 3383707)) (node (node (lf 2214846493) (lf 136351925076026) (lf 2214846493) (lf 2214846493)) (lf 8523341871) (lf 136905372803273) (lf 3359035)) (node (lf 10920688686960707141640) (lf 1044949476249731208) (lf 9298240007367613317292) (lf 3539303))) (node (node (node (lf 9961593105864873607174) (lf 17046683653) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849705) (lf 6510256153) (lf 140754468831452)) (node (node (lf 50031738740763) (lf 17046839422) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 12986944728738600452128) (lf 3391763)) (node (node (lf 2886000675) (lf 835668) (lf 2886000675) (lf 2886000675)) (lf 4228325425) (lf 13355929156955920744490) (lf 3195205)) (node (lf 58827831877675) (lf 5436448837) (lf 69826438291535) (lf 3482023)))) (node (node (node (node (lf 303109) (lf 3441021) (lf 303109) (lf 303109)) (lf 3288703013) (lf 7449747535) (lf 62129856716849)) (node (node (lf 1543675923) (lf 15033491552) (lf 1543675923) (lf 1543675923)) (lf 103916265447573) (lf 68725987057755) (lf 141304359002361)) (node (node (lf 14832345243) (lf 123156577386536) (lf 14832345243) (lf 14832345243)) (lf 68723570860061) (lf 59930162520101) (lf 3211559)) (node (node (lf 99517145063587) (lf 139653010145376) (lf 99517145063587) (lf 99517145063587)) (lf 97926090784102505085681668) (lf 62129722662989) (lf 3490133))) (node (node (node (lf 79791760533807327459983364) (lf 10200743941) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228259887) (lf 8781650092566125297862) (lf 9445818464107210014896)) (node (node (lf 98966516703364) (lf 10201735192) (lf 98966516703364) (lf 98966516703364)) (lf 1515577) (lf 123160135041180) (lf 3195139)) (node (node (lf 6375596055) (lf 131953475846196) (lf 6375596055) (lf 6375596055)) (lf 851282596235411612) (lf 61029808136231) (lf 3309873)) (node (node (lf 6912532515) (lf 136355548954736) (lf 6912532515) (lf 6912532515)) (lf 5436416071) (lf 139104127639757) (lf 3490145))) (node (node (node (lf 1679493) (lf 15301640197) (lf 1679493) (lf 1679493)) (lf 16040452263) (lf 8265082710607389065360) (lf 2072701)) (node (node (lf 101715631349911) (lf 15302008932) (lf 101715631349911) (lf 101715631349911)) (lf 66524279119897) (lf 140202833862863) (lf 3178765)) (node (node (lf 6509830173) (lf 13422510152) (lf 6509830173) (lf 6509830173)) (lf 8523341883) (lf 1117024664621449384) (lf 3277117)) (node (lf 101716168335525) (lf 58829979623499) (lf 62129856929871) (lf 3457387))) (node (node (node (lf 1302663) (lf 1187975) (lf 1302663) (lf 1302663)) (lf 434227) (lf 8120967241) (lf 1153060608667254972)) (node (node (lf 102815008792731) (lf 109961363914776) (lf 102815008792731) (lf 102815008792731)) (lf 11584825526706189451290) (lf 141302345490593) (lf 3277077)) (node (node (lf 11208532131) (lf 16912449620) (lf 11208532131) (lf 11208532131)) (lf 1441185969645944864) (lf 130857723322570) (lf 3211591)) (node (lf 10994736874783114616866) (lf 7315497029) (lf 110621361574202983892762670) (lf 3424627)))) (node (node (node (node (lf 1351813) (lf 3359103) (lf 1351813) (lf 1351813)) (lf 7315234853) (lf 7449731143) (lf 13577312605488510795824)) (node (node (lf 3422773267) (lf 1106022) (lf 3422773267) (lf 3422773267)) (lf 101167217803412) (lf 51133398294557) (lf 141304358969569)) (node (node (lf 12684861589) (lf 131952670539816) (lf 12684861589) (lf 12684861589)) (lf 8389107757) (lf 1603340847750594596) (lf 3408169)) (node (node (lf 99517413531813) (lf 136354743648356) (lf 99517413531813) (lf 99517413531813)) (lf 125358017388676) (lf 68726792429645) (lf 3359067))) (node (node (node (lf 237585) (lf 12080021509) (lf 237585) (lf 237585)) (lf 7449468971) (lf 62128917192783) (lf 9445818463007429755056)) (node (node (lf 2080563219) (lf 12080783412) (lf 2080563219) (lf 2080563219)) (lf 8120639541) (lf 53332690034767) (lf 3293443)) (node (node (lf 12819112095) (lf 109963645616186) (lf 12819112095) (lf 12819112095)) (lf 1135011022027194524) (lf 1612349146650951718) (lf 3473717)) (node (node (lf 783718705347707014) (lf 139654620758136) (lf 783718705347707014) (lf 783718705347707014)) (lf 110514274869385) (lf 132507057823917) (lf 3424613))) (node (node (node (lf 918828892453732484) (lf 15704342533) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719401) (lf 6241820693) (lf 208915598639164)) (node (node (lf 828750302635278472) (lf 15704662122) (lf 828750302635278472) (lf 828750302635278472)) (lf 66524279021593) (lf 1144037465621381278) (lf 3293453)) (node (node (lf 123705863938201) (lf 128656283091016) (lf 123705863938201) (lf 123705863938201)) (lf 8523341855) (lf 1925227) (lf 3440961)) (node (lf 128105521160357) (lf 12175328513094859710530) (lf 62129856897071) (lf 3211631))) (node (node (node (lf 1695903) (lf 11275395112) (lf 1695903) (lf 1695903)) (lf 483379) (lf 1549304248150851608) (lf 210015244632126)) (node (node (lf 1946378261) (lf 125354526933016) (lf 1946378261) (lf 1946378261)) (lf 104466222637210) (lf 1153045214564843680) (lf 3277079)) (node (node (lf 1351717) (lf 835674) (lf 1351717) (lf 1351717)) (lf 5033730115) (lf 130857655943338) (lf 3195211)) (node (lf 129205167038635) (lf 13758980293) (lf 140203907735759) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20dc00b80151462216c13b82910e761cfc36286c90e3e1f0432a8ae310ae152c54d883a942317e45084a31802e0054173883b04ee0a4439d86c50e3e005c0098a30950316043104741902e196a390c8150e3d1b2e43386cb039e20fc328884b0e42211c23588530d4a21ac18e8741093a213a3cbc8210f751d0600b801515011b2e0678837039e20fc00b801505ce20ec13b82910e761d0436286cb0eba1e5c57588530d4a1aa434f886b10c621bc18e826b069a0dca575c019002a212c2318495109d2ba618e8a44954b0d343404a9b802e004c0d981d0946328c40e84a6584d60752390caa50e410aa62a58ab310ae216c15485030bb629945714a8994521eea534c86f1442214c235884a8e4315245348a88839f033c41b82e50ca2193c00b8013039e21bc5108853109611ac4238a9d154a152454d883a839f0d3400b8013039e1a8c352886310a62acc41d826b03aa1c7439086cf0d8e207c3af868109d20de2559c54b10ae216c57185db15471f0433f86c9104d073e1a68679002e004c0e7883b1546218c356826b03aa2acc38e4aa3802e004c551854315370744534c85b1536215a0e7c6790a96154442b885b0d5a2b8c0e78a6895cf068c572c5470a551bb619a83330dd92b3e0d18547157f16a42954abd882a2b3a376c5c100bd1b0e03786c30dd92aee18982f29573216c5718856956b09dc1484ab38d9e207c55e4a9b95ae2b8a54cc5bd00bd033e0678a9b10cd1c963668724952317bc33e4723900e1c820e7ca4b0f75033e39180cf06820d34437869109a62aea067c0b9019e21bc55a885b109611bc2398853108e192c269854f0a921554234886310ae20ec1d08503039d033e0678ab515222aca391c0cf019a1c8c1a68abf10dd2a0614a8a0b95c2197a0e7c017002609ac0e78a0b0a791c8e00b8015150221bc34f8a990d3a216c429886b10c611e4423872310762a7441f831d06ea2b4414a4723802e004c0d9872295032b9441f8ab910a61a94354886b1502218a572c85b15ca20ec55d8a690d52207c43186cf04d61d6c1bc4ae58032005c52985510a96218c42b885b0bb6140c33f881f0d9e1eec2904ae38032005c5214ac78b822b1a570c9c70e792b7e2ed8add8a0614e256dc5030a792b6628185db0a752b5e564871e95ab19f452587ae94b71a3c52d869095a7150c3254ad1959a1d72567c4170cf92a2600b80130aaa2a22566c8150e752b2e556867c959320543de4ac78b86017a527c6470bb6293a562ca3b0cfd2afe34f8aba9523193c325854f157e2a42541c5db0cfd1c8e0e8826b0e462a0c1bc4ac3955a1a02560c54f0c952afe00b8013103e209436786c70e3a1d240e882ad107609dc171883e957b29a442d4abb90a62ae6237884a956f1d14410875a956b192c5528ab3908e11cc4254ab18d8e2012380c80d0e012abe33f8aad903e2aae3678aa99002191a553c805100e1d7a548c863152219fa551c5511546216a552c85b0aaa2a8e0d9883a95431d7c54fc6c7100a191a54ec55514a52a6e23a884a95331a6c34b885308f6219a54bc14b06d52a5634084210cfd1c0e4078702952716545114a8d951a1ce2548c5db10b52a3e5268680951b1b3c40f868095170cb417f4a8983a220ea543c81f0d9e1f9c30e4a81802e005418e82950e721cec540873c950b1c8c1b98a838d921d82540c6cf0d8a1b1c40f875d102e19fc1b986150cb929fe0d1854d0a5529f6186865e94f71b243914a798c861ce441087f294ef171c02f4a75900629ce40a881294e3125c36288130cbd29be39d86c50e3e0742536ca09103d29ae34f84d309fe11a4212864b07820eba534c6a90cfe176c4314a6793b61ce2532c7bd0a76298e36287c894c313043404a5f8d9e207c33f4a5d860e0bc23a1c6cd0e85296e26e8601010529662dd863e94af1b2c3cb4a558d4a193a3c9c8150f25294e171865094a327bc39f4a4f8cfe29364008a4b9042207a524c59510ad291e40288070fd5291624b865e9487140c29047198ffe1c62520c2f10e9f1b3c3a74a3f802e00541484a3d8b6219c251dc807104928e626a84fe946f1b9c3bcc7ff0ef128d6285864293ff27fc39d4a338d52192a518c1b310b528be383872d8fc21cb2516c27906260a32515c277057606cc148853d0e7228a641087c6944f102c02f4a2587261482511c5030a3d288634f864e940f10045034a1f84ee207c41286cf0d8e1ce43ad8749051e0dd406482ae943b08cc0fa4a1b8a5a14ac20685bf00bd2866296852b081a0e72509c4331425285e103857e942b14142c1856c8fa320843e84a1384b2020a508c69d0d19283e2828570941b0734505c7c71413208438e4a07880619ba502c36306c2020a501c5ff0d321a32500c7bd13ff205440149fd91fa02ac49749fb855a14ec4fcc74b13ef1fbc3e649f582fe14ba4f9c36309ba1a524f8c51d13df1b243e049ed83660ab24f0c009031e27824f5c33113b11b962bc857f045e100c02f46d98dca1ae602586b90db127a62e9898c93cf174c29d49e58d6600224f1c00913c3012c359880d0dad277e15689dd9002276e410874493b316e42db805e93af0d5c33f49d58b2a274e18e865c93a30e4c4ac49cf836e06e44e6c00900de1adc40786e493971b9403749c98cb6271e3638816938b190c32387f3104220024e1c1a30a59) (ReplayFast.packedGroup 6 0x22fc6028c078c4e192a602cbc711ae0254049869d0c7a236c2a888bb04ee300e15c8bfa9803020c50284dd0d212fee0c68bfb0f2d2ffe281850513492ff656b81d08dc7203437149f193e21fe25fdca5105192a2629c8a890a391bb642c86ed12611f7640687dc97f309e41464bf78d2e1a325fac69d0c952fce135862497e3124c53e4795900e1e523dfc8070f7d2f0e5e1882697df0d345f5c27716120ae45f546cf8b2a1b3c56f4bed8a1617943414aab85661d16555874497d7205c3a482ae8e9b1d943a64be98a0616545864bcf904a29a25e6c46d1195014627880950122013402884b7097613fc3538bcd179e238c4778b7991ce0d345bc8be78cfe2094402c807100a2f96162864697c70d341628ac297c3025404985d10bca18ec2d588de97bf2f443b04b6b8aa22daa5eec5030bb628ee321867d14761fda5edc2c517b32e6c53e4bd7869a2c6a5eac5d10cfd2f4e413862317a31fbc3f64bcf8d4a13fa5b5cb6b0a752f3634d84fe97970f8c2be4bc98d4e13fa5e3c5bb012a024c35185430c7d2d362c18b4c978b190415646e78dce01ba5e1c7ef0f9a14e25e0c5bb16952efe2e8863a977b29b415747b78f721eda5ddc5850cb52ee6189865e8d8b1b144098b08976f154432546cf8f8e1b3c408865a976b237c2fc863a94131b14409865a8fe7190c0e88a090fe52726323859513912ece5cd865e976319f45c1853e975f140c5964bad945220425d5c65f031a2ea640e874305192e9e30d881f903e2e9641087e697471b2c32f4ba18cb62e7e365867c973b27243234b9b953e205a5c9c647172620025ccc5d30a1614e25cbc27705192e1613b81cd14122e125c7c341161e18725c2c7450f8e0ab429d8b7386822c3e2e8868e94b30b6c32388010d9e1f1c3414797831a288a307c7970e8913c6028804d09e2134c25b44f196e6232c25e84f111a62e14471860f14b211b4473854f08d6231a52cc5ab012a024c31f86a31729183e46f88ef161e0254049881f0d9e1eec23688e70d46183c46b854314b1183e2af8095012601d403985050c96153c463860f07262e3c31d4b8589e22e144694b9588da239a363c7cb0d8e209433e4b938d9e207c5bc867c970b23bc46584bd17092e3e2c0851c946f0ea451b806e970b236c2ed867d104a1b1c3e5846b118e2e3c23688e7170a19425c7c5db0cfa207c367846b118e200415b8b8f117e2e4432388e697230b9423788b6971f0adc2ed867d104a1b1c3e5881f0d9e200439c8093011e09dc32388e7170a2e1c0d581b311760b9c0f188b702fe2e360558290970b15242aa88d711762dde2818683836614ea278c8ef119612f42788b7711ce193c32588db0d0622fc5c68b8f11760b9c2aa8b85116d2e3e46d88d70a0606345c788e30a9e231c5128b6d0f752e3e46d88d70a06176c13b8a638366190c29d8a630fe92e362a588bb056e2e2e13b8b8983662e1e1a68aa516cf0ab4536c8250e93201c3a44683856e073c17188b711760d3434188d70a92150c46388e3006a176c5b38a6d0d0d1a0e0d9834d0a061a0c471854f170b11cc46346838bb61a0c29d8b83904a2e0640387ca96ff06341468a5114492df615f864696f7190c3f986cf0e721eec14884610a412de62ed88da96ef23bc16284bd15521b3c40f8aa496eb028c2314b7380a2013425d4b71860e0bca592cb2516df0ab43fa88150e8d2db613b873a96d706cc45d4b69860a197a5b3c54311b6238c5b2c1b316c709ac0e94b6180e601c45afc32d06c92d762d5863a96b709ac30e4b59860a0a325abc66f11d52d5653382ae96a7175433e4b5185c619325a7ca010a3d2c3e587867c969b141428f4a61868e29825a5c6990ce12d2634c866e8ec70dd4366c6cd0ec52d1e3dd851e968b179429c4b4384fe0aba5a0c1c90c39271e4e387be967f111430d4b3d888a189259dc5e50a752ce61568b3783920dca59ac3910a392cce1a182ae9663129432d4b2f8b0219d2596c1b30a792cae282858d072a1472594c58b0cb92c9e15881b311b52c9613f864296470c1414d4b218cd20bf258fc5050b06147235bc80f0d6d1b6636c806e963b087410b837a963709dc1574b198ae215b41f683dc962f17945344b1582a60d2c1bc4b13860e0dd2588c2d104f20c1c14646d78dae012a4e4c9c910092c3e2f288da961b0e4c28e49e584fa1ad635a89e49617162c32d4b09863a197a583c0ab051d2c161c98b038a3a2c064e487be8fc701bc2f986eb0f561f8a57fc1ef03e6123424480ed01e20f6c1eb89e295fb0d1c341477d901a1df219dc3ff073d0ce619d805906712bee28189a895f32044367881f13ad2bde50383e28b9b103c02f84b30b992bd6205839c95e7102c1cf4af18cc62bbe408873b8d9e1fcc32147218e421cea576c8090c8d2bae0de81e494bf297c39d4ab390be162c42b4a9b8456017a534c34d0cfd297e36287c19006191a0e7c2e50c9d033e43380cf039e1ef615b864e86df19a429541cf819e219c0e787c1059a20ec2a585550aa2215c42d884710c62b8c3de87bf0d8a1b1c3f4881713aa21ac34b86a510de214c2ed84450c460dbc5594a318d96196a3e0c2b70ca11b2e52588108d93176c52f41cf90ce033c15b883f039e1942154c5491571073e15b82c110762a742a8884710c60aa453440cf90ce1b2c0e7883f019e)) (q (ReplayFast.packedGroup 6 0x1afa36ec7e10db91b063f086c08d7b1f8435e47358fc21cd235dc7ff0d751e1e3ff879c8e271ffc38946fd8ffe1bf237ac7ff0de91b563ff86d48eff203c3bf4729901e1ca2388c80f0e211bce40786f28e4f203439346f9901a1be23b3c8070ecd1ba640386e8870b20541c240a1902a02823c2c8150f411d4640a87508ecb20843cf47558eca1d52370c7b90dc11dae3dc87a48c871ff432147698ff6190a3b3c7f70c851bbe3fc864287f71e141fd46eb8f0e0fea1c2c76707091ba63b483848dc31dac1c240a18dde0282037c6eb00dd1b76374806e80971b8402546db8db6012a360c6dd0095002636080088d7f1afc00446bd8d7a002235dc6bb0011300e2828c02943f0af450f4a898a062a224e7c027139d1ace00b86b28ca70b9c32940c1804a0302136c08b04d9056e044815a816300540584195802e06520c8c0170321064e00b81928377009c0dd43a980520ea21d5c02907550e6600c8398872f00641cb4447811a111a01bc013006d11260468448815f00540574c6f8a92194213ac09304e92bd60108af495e7008457943af80620eba01ec02b0079116e04a845a88b3025422c40b5803a02d205bc01d016d09ce049827282c302440b0403b805600ea50ec20f1439284e0188a12818b00b406241c3805e070a1cec0210739058e0488162838300bc0e041c5805e07120dfc02f037d0e7e010839e8353007c0d441a7803e069a61bc01d186d0cee010833a8d67140c286850f0012064c359880d0e1d31b632082810322147a13ac22304e931ae2d9852a98d30564167837498cf017419f4a35903e19fa3fac8150fea28d21d9c3b30c351fbe2a586508faf1fbc3eb4c65897a13ea631c03901c13186146873d900e1cf23e9c8150fa5317e1cd853098bb204c4014c5b828e0bfa2d7c5ad0b5e017a62cc9d90ce11b8e371806e98af08a41054c5589a61a42629c4a918a30c9432f4c4f848a090c1564c4d86be312e2638680815302a4192828e9893043414746df80961eac36f4c478b0a197223bc95508ee25aa622c49712d11fb63f687ef0f69306e60d861a9887304c4b94c418a0625b235bc6b7001130fe24b8bba8ee31ffc3b84c3d846e08d41564c3b840a0bf23b7c80f0edd30e62c18970986f044c05b4c3582f60bf2619c4970cb5204e40a88130cb930c62e88694985f06dc287853a985b13042f2867c9857081c17e4c298b0a25c2613c387074210e41e44c258a961932611c3050cb930862ca865c974b165460e47c7974a1f1a329c5550ca5307e2aa8650983b187460dc65d183329cc3f44c17873614a254cc30305fa045437245bf8b7e2a623bac80d0ee9304e2ed896e8f97201c3e5853a8b9309fc1ab82f286d3016c02c85c886cf0da403e8366974f2e9c4eb4c118a7e2b1656287ca96c3245c4c88997128a09ac1a3837296bf27fc1464a6b896212cc02f41dd83be07741e74a1980b6017419b47cd888a174c2c2861a8c4f2864010852c88af1a745b08a6b08ae01dc03c882f11061bb43138b5f0ce62d2c2e18ac7024216ec417800d03520a82313c457113e29ac441869d0dda21fc0d9868f0ba217e4451850b0a761f343f7874b17ea189c5a5832d110e30361608c0184fe296e1a182ac8ddb15445a8445798222d8434e8a5b18221a745608b6118021804125868d09a6115c2a88c010c021a7434684d315821bb44c68c0592ba2816235896e8ddb1a745b08ac11822281460086010d1a134c3768c06978f11ac4a046ed8d3a2d845608c1114d60d045028c0104621804125868d097a134c22b86ed178e18ec13f8c0d0b5616046024c0d8d3a1ef40d98c010496180434e8b610d1a134c6088ac108ae2f1c31d85ab17fe0d041568c0b8e8e302640a87f50c851bb62a18bc710b225f442b889911aa26644a389190c762b1c13f82c1036616ac37680fb055a266c33987470e96142c24988150fde1d443d087cd091a2bfc244853b01de0bc420d83d706121b62600cb6118221a74560808309ba05241d7846896df06642954a6b8d3a30045358c1318222d8434e8a5b18222d845028b6e9803304434e85ab0bf22d2c3478c0b05f62bdc2bd4a6b97fe304434e8ac116c230242c08b4b060a29ac60a827718022edc6064c0998221a745608b6116de302460ac60106c21a3a604c27718123002608c4db140530265ff8c08981f09bc300863c9813222c601888e96df1a745608a6b169616ec2d585810c961544313868d0d1e134c1a0827716de30241838c07928224fc235894496df251c183827916dd29ae6038123181e1a745b08c0b0bfe180413b85f9060a304402e8a6b113e228c2858c0d18272b4c44d4a6b81061374348813f029229ac25b4c0d9116303443f4c11980e048c1448336980f1a746058c071691303e34e8bb698171a74605864a88af18dc31e85c108ad302e34e8b610d1e1a3426d84dd09a6150c2a78551178e302a606c2cd16fe223a605c341060a0d94125863b0b0216ac13b8b6f981226644cd89190366142c32182b916dd30265ff8c0505762fec4b78b7f12b930165ff89111226300e1c989f193e2190a5e3c62f08ae101c3374b618d3a024c04a8051178e2d2433988d70b020c1460288c318121a3c31e88db0aa222ec5b088bf04f2300a5b0c05116c219ca604c69d180d301634e80510ce60c145a48581065a) (q (ReplayFast.packedGroup 6 0xbc40ba856903ee011c0c480f5014e0a4a6a7c2790626353454a882510461cf453987511a320c3c5dc82f30956352438086d69a9b09e418986dd0dc61c1c6a68bb90cba12ac25686d714830c3c10a8a410e71353613c881710221cf43a78d4905e5352e2b481f69a9309e468c828f014e03d26a3c9f70ddd35162818b7e9a8707dc17b4bbd81722ef26a0c46f11e534fe49b8d3d8bb624ca69dc46d125d34e628485070d6d34de2f2898e8f5b0c1c1a382790e721d3c52582f305e219fc3408135047e1084266c6c30f5a133269acc99026e0aba699c46f121134c60bd82089a3f0c1c68f4b478e762d1a697c0870116075264cc2af189e32640604d2d860a19ca695cd2103ed34a61c98522945f03d451781f690c321642d885bb10c217544324d278a92192a692c0c1055d348e22184ee9a4314443b34d1f815631a468ecad1051d346e183815306e9346613c83111a2f02b41474d13806a074a688c7030e5207dc17b809901e9343e39489ca9a1b17944d54cef8b2e110c30d4cdb831a148a59ccb39171324f4495890d125e2e242368938971324bc49684c10f7a09fc5c4893296732ce44ca89171a1a264c16a8a5f122e343c4c582d5132e09e46898cdb051e0c1451e8cee99b725ec26584c912d6245c687898b05aa2344429889504f2029c54f88250c8e200c6048d11131e336c2e8867f131a0d6468ac50d0a1e2732688c4cb099233c428986b71a22272a689c91719ea265a688c3590bda19fa687c2d504f2323664686469a1b2ce448b8d0d194f262c3258543131a329c4c84d0d922e09e4436873919221cea685c5431a1326342ed899096732ce44bc8d0908da26fa684c925195e33e44d14d0188de242a67cc64b0a86338a657c279195d2ce667c8b391a02130423689689a0b0b54187c279061d340667c8cf585aa33d259ccb39115613044c28d011a0a25f2683c46f11f53416325854312fe260c681c5db13ad340626088cd1122213c26284c704f2193c15b89d706ae21b4183873913b61d3c39d82af189e0bcc28385091396027435b4cff94ce21b267ec44519c133ee2358956967320ac36688250e921cf413c8347060e0b3459c4cf9922633e4236892099f324544898495098221f441d8279068e0c1c3408825104620ac3a487670ea21e1436682f305e2122463480f101de05d41c186b70df6193c06082b7055d2b0e1a382db158516962d2804b0fb533de0e48c8299eb191c52688aa99e7236444e86d899df263c323880319de2632678c511181133be13c87f499db05fc5884ceb82fe14aa674c921198e26da673c26b06e50c3e1878ce583120a32671c9bb194e26b2670c26b0c45337e4d7844512bd33762a18cc5088a269a66dc5b119b315dc3378671140e334266bc7530f462bfc1784cd584f22a941ab8307104a20ac39e87490d9a2ce659c8bf899a716c433786710a52102c668c123096d333e35e86fe999b1b344154ccb91560d5c15d81b314da320a664c5430a55331e13582cd06e533162a4895c99871bd43824cc186ae0aba51dc50b0bca28ea65fc50b135932f665989929977266c28589989973266c2f28998996f0d6c1ac86d8996b17944d44cb385aa191a658c27f192532be43687390e7632b628189ac995717944994ca981e2278a467c8cf001a1e72653c307194b09ac4174ca3873200243b94ca18e9a0ab264fc503126532763b287d115fe15b2643cc8701e5326e35d870499331bf43734c978a06246a64ac8ab192730244114c918a062632647c0090ef53236401898d1917140c6044c898a0625fa546c347151a21b2643c7031395321616482bf121921b6183886c990709fc1564c819326125c4c24431884e10c41e64c7f86860c341b94c7d840e2a6263dc443087e1b62165c2cb059223c20a3c14701f131e64cb8497131131de129825702f931d610385af0af131ce2d7857698e305642774b3b8a162cea636c98f092e26025d7c9b50b16268a4f4c5d30ad522ce5ff858b0a3922be282851c9117222c4d7858b133922ae1ab8680914f252413f835705e1228e4d18925175e26b244fc07d0c19226e00f801d053d225e314862d0aed224e4f4898e807b023c01e488f85820b0c478488b8b0a16544cd48879316125c4be4883892e24b243fc79d092e1ffa43dcae10cb920f60bc883c90ef0634516486d84f20b340c6828c90a30d0c1608372907b08940d3482f84fe0d0c16081b3055a2adc1b94821928a125c4a148158316288a3f6c4ef0fda1892407c27718d9003e432800e901b2134406480790da201a3ffc8550ffd1ff643487fc8ff721c43fd47f990c21fe23fbc8490fed1f8642087e08f7320e43dc47ab90ba1eaa3d2c8590f491e8641e87a08f3f21143cf479d90a21e72041c83501051d6641a87588057006c0154275848e09d201ec01b007900ee00d803a806f021c0118036810720bc041400d801a020a007c8a7001d2036447800e900f22bc00747ff912e003a3fec8ab001d1fee459800e8ff3228c00747f79116003a3f0c883001d1ee643d800e8f57227c00747a59136003a3d0c87f001d1e7e443800e8f3b224c007475990ee003a03cc079001d01de03b800e806300c4007402f805e003a015c02b001d01ee03d800e805b00b4007404b8eb2012a004c75900111c6e3ac871a80df1eac03746bf8f56) (ReplayFast.packedGroup 6 0x1b346e6c35719d137061668279136e229443188e1068e0c1c323880310022b343a88a4b061e2c4414782f305e22a5433f8181026a026411f806f13961adc3978cf103ed2b0e1668ac3068e33a4666868095872b0c4db488391060c1c6a4c75f0eba1d6c39e875114960c3c5fc82f31a920bc2674c30719cd2ce6436897c91070c1c67447ad8f5a24f44978b391b820d1c4978681104629cc4418a7c89d713ac1ba4d6d85b235b25e9c5e304c22f4a6e5c4a91b930c5c32f4dc788d624aa6e2c3151b87167432e4b4195b216545a08a229b7b08e412181d298f7087c32e4b398f5a24f44978b39127636f4351893718f63706260892c97a72f4c33f4c7b921a24bc1608c7a9a7b0a1c1794c7b868e1a044138bd1121a09ac63d84451a7a188a63dc3470d0220ac366890d04d60de40a9837306120c2c6df882717a2209439188bd110220fc69e8623088631ec35c86d3006e074c0d889329b7f0b640ac83789b7b1eb4497893919ef11b44954ce388f624ba653c347194d1eb63d68ce3124a0aec67b4db988d6265a67bccf70e86207463c8bb899ef24941898997145a25e42528bb9102e20743a486cd1b720d0c67b4d538d72054c12f89ca96c32d844cb4ce38f5a2ce44e08ce31aa536ee235896699c724943518ce29b7321444924d538f5a32ce4cb89bf16c311b44bc4a61812e03021aac35513951eb613c8b391966298444a885311a2245c5b08995062636e41a382cd12d636f43408a950cfe354c6dd87ad102e204440e873d0e9e1b3468c82f306ea04d46c6cd8d02b51eb646882cd062622545dc865d093a16043d6886d145a262c0bf8cc89b7b0b341898279104a208c415873d14e61d443668d1917720bcc1ba849d095604a46aa4db994c22ce46598b61132a26441ab8db91b0b361433f4dbb862609e41698db10e721d0c3a7881d05e62ee409a849d1a9936e64b5882314e62ee46dbc49d12f5356e0ba8d5a9ad71cf41474d678dbe1cbc18982791acd2d8648b88d1112a09e417786a313220d1c18382cd16c21d7c3ae875b0e7a1d44525830f17f20bcc17886811a932a5433f8181026a08fc65ec9cb0baa35f2530c27914c20c4c65e88b910fa244c2528bb9102e204439e874f14960d5c6b582f305e21a0454a867f026a08fc4e58703057235226bacd750cfd35462228910997b2984189827906ae35ac65e84a51772205c408881d0e921d3c52586cd05e61a0454a867f026a36dc6a8808b10a136de01280270569354613c88110e9e0bc411f806f0dba1cbc3838d509b6b14ac2978549073936ce2a786509b630b4c5834ae195c20a3a6d2c46f1191359e5168d671b492f0e2f783a517862a426d7c2670b3a18726d6c015002e0a4a6d5c08b0c4536a62f181f70e5e236436f4da7811a31ea6d2c2f7030207da64bc85b19e5298653089231226325c6d1c4c11229347e1678d1e992f0c1c1a3887d107622e413c8681104a208c3a8878505e207ac48a84950ece122457f83d1123a15f42d88c971231046606e80df0232058a530ccb31672298466a8da18982261a66ac2cd19a93446235896494c309e43518a61068e0c1c166826b06e61d7c3ae875b0e7a1d44525828f17f20c3c17986810cfe2a5407f8181026a13042f185d51122233468889ca94c309e44b98983114a218c4708a61098212541a3830710462a343a88785133a0bc457f848903d626bc1e885b10af9367e3bb83a89b3b11143114d9b868e331e1838cc694c329844c14d998eea0ea26c0c47912c935de1138578997b35ac4b44cb39b0220945588cb3197a245a659cd811966248415d8d769b1314bc41e857c9aef36044128cb312421d2413c83571b1132ce4128ab1196635da6c7c72703ed126624c8d8e9b2f26c4282899e9b2b0c1c6344d938882161c30d4d91836626326c7c0ed0919363636e870c9b171d443ae4d89855a06cc4d44d878bb625fa4eec1b30c8e2774641431184f20c426c0cd811326245c16a82790c8e200c4008c0913b60d5c33f898d0a660ab26c2c5db131936066c088aa9b07304c33e4d81898225a42368984989316c433a4311862231226bfc3f90d7135f639481f69af710ac1d74d798b6214ba68fc2791a3d35de23689129aeb176c48d4b8983d615e259ccb39171135ce18a865d042a0bc26b8c5a11029330613f8cc09adb0d1c67c49df8366277c3234cf9861a329e0ac83748fc322fc00687e096732ce46538925059a249463c8bb9102e2ac439e88771346191c67c89be994f2ce46b682bb194d31162528c44994f2ce46538d6d922e24541ab8d6a994f2ce46b683571ae225ac4bd849d1772329c40b4d7192f6264c5cd831304f22ee4323880310021d4452582f3090a1a026b6cd6d167135be08e80e09adb09e418983571ad6213c44888cd12d212945dc88110e9e292c178867f0d022a5411f84c71a9935ae24b84c117721b2c340487387be1e0c0258873001135a60d9853e9acf04cc6aa4d6584f20c4c5dc865d07f229046b18103021a0bcc147873d0ea5358e25786c10f4d35860868a5f94be0a3a6afc00d0f41357600687fc96ab033c5aa8a3e948309e452048b38abe22ca65accb51361356e2b281f69ab32fe41878d578302278a6aac279061e0a3c36080990e0e03d2653c73d10ee329a6a9c5f11319354613c881710221cf43b3874f05e6)))) (q (q (ReplayFast.packedGroup 6 0x10741c880290cfe34d409c85030b2a36ac30d86e30d861e243bd8b410a3a27bc40c865b07e213942234b41883a0df41d443b38bb6140c2ca88251046209c3df8b8114e62f44511851d15c62b645a0865b0cba36ac10e816707ea043c36f871513a606421c8c5db0a0616541c8867d104a209c3df8bd1076614721c8c5db1a86176c2ca8391076e186a1c8c0290bb6140c2ca87eb0fd21f9c3df8a731496288c28e8ae30cb6197433f821d0722043c69a86b91a31350e6d587eb0f7e2fa44644d358bb61654120823715b234ae3e3861c9a43050c0624d19883a343e09c89ca99e70abc12082b099d3029413e828e93cf142c4f34ccb801a00b265ec4c915212d562398962958711f44aa4aad8a062172520c4c90cf91b2623a88fe80d71eb43648067123e0d5c03549ff82ea0bc2035c06b1aea208c5398bb9061f127448a40d393fe0a3a035c87d107622e427080d300d6208c6ba417582d208440fb40d3907622e418982790d022094411873d14e61d445dc865d1b8a0bc417981030b3616546b186c10dbe1bdc38a876702ea064c516829301a61be2130cddb103101b60b6819280cf1b243d68aad04c229041ab82bb00cd01ae189827914e61d445dc865d1b8a3524179859b0206358a033ccbd15862d54189827900ce0c3c5618b5500da1ce4035406d977212b46e284ab0dbe1cbc189865d0b0a127413c874f149634d41788dd1000207da035cac319d22ee2033c06b00ce01b42648d4e95872d5465e8ac296ab191413c8b54997b23642ed8a351b552b0e189827909c22b0c65e830f902e204439e87490e9e292c516830f05e20bcc6e8867f030204d42ea81f70e5e01bc01282ae997b35944468d489587132454a86cb1ac92906130835711c2218c452897305760c4c13c8a41102e204439e874f149628b4147830f05e20bcc33f8a950302029c09a823f0dce01bc35d872f1a55290618982791772197425584ad14821b7c35c87d91586168c43b87390e9e292c17882f30cfe2a5409a823f13952b0e13c8ac30e7a348414780a71ab12b0e3a988251a1d0986189827915860d5c34088251046209c39e8a730ea22f446d68bb90cba371417882f30b3616140818cbd0576098265ec06100c601946658cf284c31cf413c8313051e28b40c081031b5a1c8c27086c10dbe1ae437b872f0f1607dc034806d0bc6098411d8d55093a1be431181d3006a111a561c31304f2229443188e106ae1a04412882314e61d445dc865d1ae60bcc15d810307f21b7c3ec86db0e7a0c4c13c8877145a0a3c2d181810132348435d4aad8d921eb456182bb06ae2ab468c88e51152219c18982791a8613242658d49102e204439e874f149628b418782f11ba219fc0c08cbc9a93132c264831304f22ee46e284850942128c17986b90eaa272c4158dd09a872ab468c89849a6b0c4c13c874f14960bcc6e88a95026a3532692c5950c353466189827905aa191c4018809100229cc566875117a2292c5dc865d1b8a36b41468dd10622166c2c281811a320bc433f85db1b5134661888279062636b433d8dab0dae359c39384851a85343e17885630cfd2ab64db82d511c2218c452831304f213841ab8aad0e721d0c3a78a4b103a0bc4179867f177208fc09a84851a9e3592556c9b706ae2384452897305aa2ab418982d504f20a3c0538db10cfe2a546878bb9102e1d2469a4d0f85aa33a613c831317a7117c1474ac38d920c4c13c87ad09c22b0c1ab8681104a208c391873d156229cc3a88bb90cba371417882f30b36161415d810304f20c4c6d68a2d051e191c0c088e50d721b5c360878b0e4e1bdc0fb806900da09845e9823b1aaa111c0e9849d006a1be265bc4a1094632da66ac8110eca1222583c75510391be607880ed01611b263d686c9123e1be443e88b904f213841a383070572245426484cb12262c1c39c8acd0e9e292c39d875d05e2374433f817506e6272c2ea82691af92c1e183834710fa22e413c828f1a3202ac0538b070e923264157867f018220ac37f86cd0dba098c1b94b07868e1d7c41283751ba23632441c2cf160d1be6183834704f21a04411875105e620ac36688250e921cf427082b9051e0dd407f80990252244c055815b0e121be469246c9910609e43d68cd50d9222b447489b9068e0c1c1668d488d93379435287bd0d922b343ae8dcc8d931b2426584c9061e09e41a3830719d22fe43af875d0eb606043b3875114960bc46e8867f0ad2176c0fb889d11b2343a364c34719d21d6c364897e9bcb0b34183834711c2229413c89830992132c6f28739159a1d3c525875d05e219fc1b9823f04ca1cec4e5856902ea35f26f2c2cd060e238443188a504f22fe41478181134e25cc053882f0366097c64189cb0e8e1adc6f1c50d1811378611783369bbf1cfc4f78b4c990b13f4280842708b12d360c68b4c9107220c490891f190a0d1c5568d7491070b3413c88829a9335246744ddd93de1bba6edcbd10c3537664ad847112d9375e238896e9b5702346d54dd592be11c44b84dd186b2178c33f4a778b8a29da58fc393163d360e5258d8289e33744048809509e214026e9c47112e53746048809509fd373e2ea867e9b83111c025878e99eb124424480f101da126c4f14cdb872a165c66d4ac399ea26da441cac31b82373c45488e5068e220a6e7c6471016) (ReplayFast.packedGroup 6 0x373441c808300a6058c02b801d0036119406c405781ba020c029805705560c1443088690d2e12dc3394861909a020c236885490bb1c4c0c942ab81ba020c029816310aa002c1558e3d1c361ff2424c41d0a710aae0418dcd107209dc15c801d0036388442a800b0e921d7c1b982ab0ffa1d16236880c8557002c22b8e01001e0b9c6f240dd8106014c0b1828900aa002c403833f10c2020c6e6883904ee0ae400e801b0016380406c80b901ba1d143fe40dd863a020c42a8dcd1072002c173884d0f42129458482770572205c40e873d0e921b341468b370555020e02a80530512020c19f80dd10e2134c6e6883910ba2124430c05500160d041a1879f05fa390c34a485d803a006c0ae80c301b1212613b82b90016020c403831d1b9a20e442480b9055e2fac3a38acd17a62132424c31d003a006c00580d9029a21343ce8375093a20d6362875c81bb002c0418807063a373441c8277057220cc416801d00360d3406e82af017203640a683750ebe1d6c39e8a4b051e19fc54a835f012e326206ec31d106620b400887470e9229cc566875f104a274c584828d1c8a0dd4340867f152a087c1fc8109047204bc36c40839b9a20e413b82b9003a006c42e8871069a020c25e80dd09ee2a945de80d889e7190c0d98ca081bb21744388083097a0d346e6883904ee0ae400e801b154a209441587490d9a0abc05c80d9029a13cc696837481072174438834d00160ae404186a50d4e1ff400786471002292c0058a830f55020e13b885d10e20ae41a6808301720abc3a488250e8e302433f8aad0042007c4304083906a21744388dcd1072002c00e801b01b20374234814d02ba0e845ea8083084a0eb43d58849069a373441c8055001638543d08273036630442ed85e510ca2d743fc4e1580160b9c70a87fc97ab2174438800b069a373441c827705720a2402b808104620f8c5ea87fd05d6071c3238833105a200c4008c091496276c33f8a95055a0d7c29986e702e6387638c81ba97ab0204438828900160b9c3d08bd5001e09ac03383790f3e1d7c3b38e1d0ff208142bf4bd595820eba41ac85d10e20d346e6883900a6007400d85d117aa03642348835029a057407c84330106094c33f8303105621146f6c6cd16252f5642e827710e20ae41a680b9055e1d244128bd493f709641b5485d9b9a20e4005827709a61a6c3468691028e096442e87fd13f620d406b80c31c7e13fa41ac835003a006c06c846902ba284a4fdcdcd107209dc15c801d0036037405c87458e8a0aba42ec00b00ae007c51082e70f4221745568e1d10b237b43fc414780a6002c1a083430d221a3c3cf84d709b2051a42ec69f0d1a17444fd885c9c8f1cf43a486cd051a0ab40e48e45863a0dca6abc1891aad345e18d8d1696270ae41a18b129c87094c0418603041539063408a95099937360058dcd1c321ff271fc429010538be18e80ab094a38da6e6ce2f1b9a215271ec05300160d041a1834d0f3e21c434b868f0d22136c26e8147828e020c12983029c7715441744e318c9e192c2a582e89c5f213471880c70512002c3ce849d100e1a947174e31801638c44038e39863a09dc15c80ab1c6f0a3c39e8e35902e2c22719c5950cc938c606382890d4a2134717c64f0c960ba42aa8473109138b62f586e286bf0d7c1578e2b826e1a02714c3f50cb5389e04c80f29b870c8c6e14e2586be388e05e82ae90ff002c43f47578d821d5a710c2af0172036270fc4ab0cb53876285885c87bb0dfc1ee4e1b88da213270cc47510992da65b482a09c2f11b43fe4aed93ee2bb2709c73b100127ee0d98e1313f53856238884c9c270adc15d889b108138462e9850b14c5346e1a28d1a98970d6c62540cd819a0dd2083c379020e0dca707c69b0d19218642c88610a5d313e1318c4f0c393836186865c9bbb008400f8ddc9c170d74627867e819b053405c801d0036033406c88389c130d341564e078c8e1ff2702ca4b14d1380e3d081b310b92d3e5a786469c03014c00e801b1bdd37fe28385090d6937f62858dfb8ba634ae13581b31a5614ea6fcc2e70c9d37de13581cc9beb176c60e4a0994121fa26f9c14d09f521ee43d828e9be309ac4284def81c2037409e81629bdb16c46da4deb8b2a003a6f4c0ad1bcf0e541c689e29bcb09ac3d04ddd8b02165429788589bb705141b24dcd88de21320a0c14102c536c62d0831f0cc936b62da85b300bd36a6199833500bd289e338866f06660cd45134a9b8ce219bc2958123153535f61a18c0b055d359e1158d669aeb205c3df851c9acf045419f4d65822e0c026aac81713a9353e13b831d17f535361868ca4948f186c5238646847708ec0b781f498af0bfc180825118ad35260d1852a9a872d6c69acac90fd134662828ddd16992d06190815506f52af632e865b06420c7c1f88dc095131efc39e851f13c3190414647ff95fa207c5ad478f89f214040a08160872f0fac1cb476f834616d42d9829b053e047c02f46cf91a600343ff44e5830e278222ec3230777168432e43b38a1209ec60443918b2a140c2ed83b30cfa0e4429c8a890d9e1f245c0801907ea2b2453987eb144619746d5861b021e08740258abd09ca1e3c1dd84468723176c1d9867d0a0616541c8841d16821fac3f487bf14e6147432d837d1b3e0fd43b7845d072d2d062ed83b30cfa)) (q (ReplayFast.packedGroup 6 0x238c2a8834d0126023c039882503c20a6645f82e303d2079c0cb81c483c3232c3a4873d0126023c15c8277194206ac0f181e702fe0b9c5c688b6809f2de430884f111a619e40498091011e01cc027807500a2232c73e88b705ce038402681cf153a1ab446388db0c1a176c2818d350b02160c46f85790cea0a641968d3103c139f646584f108de234a278c4f1119527d62c089f49cf704241ba4e79863a09dc1474e778946128435c4e75864239be256865e91870e1c23144f19cde23bc1a680911cde23bc028809509f612f434088230f0a29cc278404d8122023c02680b701c113c60488051012a13ec25e8e6f09e223ac039807100ea0dac467849d055629f424683051186038c17f4e73858a0aca513c263144d39c62ce82690c3939be04a809100a239b626984fa9ccb122432d83d11cc939ae2f1835d0cfd39a60ce82a09ccf0d3c2f8867e94cb00d416c8a649ccb16042bb4c65863e0dca5c9c4150842186a278c0950122014427886a50d4e1a6c4738c651725398e1358b8f971e0dca730c26b06f5226e162889a9cbf16045ad4b9391de2e4c4714b2f865a2cba5c9c2c51725397610d83729cb720245f24e598b16147a72bc59f0cb539562ca88e2960716545814e53893a196a728c14106e9393e2528bba9c9b09ac22286230fd6392e5c086829c931f3425287e914e62eea69ac4450726186c69a851c96d72b145b54b05894a2c125dac095012616042c58bb49c870cb417e4d8b8b0615aa428c34304fe21446c582f09c7f081c2be4e19853e0a6c08f8e189c7b0a6c710c3290656017a70dc29f053614ac296811f081a3866117805e9c2f1b0c3f24e15840a0bf412c85789c0f196c32f859b062e1b5a701c76b10513806207812300bd044608880f89bcb37742598a6b158e0cbc3384c87892212240998103190d3776339866f06622b1a6e6c9d9066a19ca6d6c7bf0e7a2784290457183e215c26d4c45509f12cd62cf8b349a9f19fc54a879f0472272a52dca5b12a134b600c80170a45343e00d82810d75339602587db0b45332e28b89e08f7322dc00687b8994309dc15c82ac9937174c49a4c7d921a24cc49b8ca5124d289e13486d88017002c5134c75801636a2639c00b199529de0058a7698b3002c6d64c23801631623b7c00b0edd2a6e0058a9a97d7002c63a4bd5801631f203cc00b00f12f4e0058c7280ef002c03b402d801600b203dc00b00f500be005802e8063002c01845bf801616fa535c00b14d52a660058a988b5f002c2d745cd80161732563c00b158d286e0058a1a80bf002c02f46e580161b924ecc00b13b127ae00589ea977b0aec6a74b6987fe0f8a5afc25b03c52d761128208966f170c3384aaf822e03e2556c2bf04ee2d7c3234a83882a343a44dc34d155d21fe14e82a105c606a2438c69b0cdd199618e866489cb0e541c684e490d3288c40a818313c5219634c868e90c3050c07c48598d4a192a42ac26503160732426c3210946197a422c4cb0d0121061c8800e9073179433f483384b618e2416c3510db11ff634c86908f43143428786ba8f3f04b409786808f3b176c3d5446584d60c7460e414786e619740a0ca730eb9008662e8646803b090400e401f82e2059c146401d846a0dca00dc2831811004604b89e28017002c00d8841002209fc3cf801d100e0084426849d0f39007600e801f019b0cb415040218016203400d8841003a007c2328b6910aa008400d8841003a007c40b881d0e922ac4366864710d2051c1508141060a033415944658016008400d8841003a007c23288171562191c43487a1053d119600d8841003a007c5b440118036210400e800b003e00441a1879f08ca0a84182832d100e21fc32f846500362104005801d003e213442a829f0042205c558864710d21e86172846f0f711196008834d10e2002c232869b0d42201c0078ddd0016051c3fe80210c8e200c539801b1082007400f8c2305411196008834d10e20d0462a4147869a21c434f814680230044010c01b10820adc44d40118036210400e800b003e11943a3874b0e921d34564879313ee1d7c405864710d20a7c15082e305ca0c143d087b906ea0dcc12f826b04ca05440aa886502821eac01088590a062034419882d002214f429d841f13961ae41ca851d07f2034423140218042007c2a1852c88cb002c15684650ffa006c420801d0016007c14f8e1910720b84701446582820ab2155c49d0cbd050600d8841003a002c00f829f05c6380a06ec31919c9020e18c828d00af085c1b94055894a2ee2029c5f90d61006e6e688390106015c061807d05720a2402a80530042007400d800b003e03640a68141027e04ec23483a101ba21c434886950ba21194589879f06060aac1058573101214bc4fb87ab15ba2162232c0571b9a20e4061801b003a036409f80530106050406e88710d22213442a800b0f3a125409d82b905121d7c3ae8ab114e60aac4228bb9100e1a5c70b42ab80aa014c00582ff067e1a5c70340dd9b9a20e404180570186213442a800b0036007406c879d092a05340938277057220b4008834d09822a94412882310561cf43a487670f0a1b3468b82af055a05cc244848d16260e0c04e8c9b01e5015e005805710e20d34041885500a6058c6e6883904ee0ae400e801b01b202e41578749104a1a04260879c80af) (q (ReplayFast.packedGroup 6 0x357e0268d5e9d83013463a85bb182d3afe1b082fd04a61a5262dc14b18b51f1615d81b30a06063429087bb0f8a276c3928743055a07341b6828c9d7b09ac6df890905ca0dcc182810711d222b4435850303660a6c0bf81cd0e3e1c745648a2913b6288c290853d055a165c2cc837d09e21b6a75dcb8310e91a162ed868515b108262be857704a6082275cc6f30df537360268dcd0cdd3ade21583e29d6b161449a4eb3907224ca0f3c55303cd3ac618682aa9d5f191c2828e129d5b06cc0db81909d570c7c13483729d531b5c36d86e30e26203c6274d8f90161b3440089db10061d44539830d04fe29f47068dc519060bcc17883f90206161436b801d02de363a713c48f091204d47134ea789ae3a962ff868c841f083c1364ea385ce318a15ac35704fe0ad2750c45909f13a7e32d8e9d8d962a92749c391126d38be04f80f29b6f275c3658e0c973f3024411868696172e7c5854d8b927a32ae65589349ab71b2c4554d478bca024a687c27f124d2cce15c8b3299372bbc32d4c7d928e06344874c73924e0c3463e4bcd82920d925cac94d0b2a251a5aec2c3068633e25a2c04d18e52a0e0c68b2691df239c4b748eb8a061472473c98d11b711bc48048d7926e326c49948d3988a36dc4b5442388460ff422d48cb9a8e2e62463c4db1177180c34648b784b2182a403c04d001a201a3d5c3cb079a10141cf41e78072079a304cc450cb5019e0e3806680d719e40354607809a044c02f44b98c0e020430444b5896a016c25c44f18c82343a033c67900cd139600b84e480d70a2403543978a0a362a14cc2cf1c5d037616680dc812b142c5a24091811a2a0a047c37f072d01d610a8d5a80e705e45ae404f809a00343d5404d89e2234c02788d70122231c0268549179a239a038c1a70a5d013674984f111a6013c46b804d11d6024446388cb012a023c23783cd116e0e8463788db1a4e0b9c34b88bb11de06cc1a682991821013603a807300e22e543f0804f11ae13c4469804d063a160429588cb02fe1294748ca0b164d3a3e13f87f4972f0d5c6414b958122231c02788d709e2234c74788e7119611bc45b8b9185ca31ba5c6c31d164f0ae45cb4a6f892e29f23acc6970c950af601a8a6f1719024646584f108d6234a026c8cb09e2234c5ca804f11ae0134048819d0eb10a5e2a18bf48123232c27888d301220a5c5c8829e852f232c02788d709e2234c14b846b18de231a048c8cb09e2234c5c8829a809b013415b807500e601c43f082bd1d21013603a807300e21f8446584f111a61294237804d102e1992026c7490e7a3a3c473807500e601c43f08091011e22dc13b804d05ce22ec18e828f0146036405c8b269d370c346f84e9985ca194274bc2bd171939f62a58a089cc70d3450f8aa49cab13145484b5785c20a7a582c3130cb92826173865088cf0d346504219843a08640e6405194e6274a027c04f11de3a4c028869711d62d5c73e88b709e2234c4658e5505ca194423388bb0aaa231c46d88e38a062c12233ce93009e23bc028869711d613c446988cb094a2d5c5808e931caa013c47780510d2e23ac27888d3119612945ab8a091d26013c47780510d3a238c1358e7d116e0b94048808f01be2d5c27888d3012a2cf446388db0a0614741c384670791395602788ef1d26014434b88eb09e2234c46584a516ae39f445b807300e201d43f08e63009921ee18e887a80a301444758e9300ea01cc0388e550fc22d5c73e88b709e2234c465804d094a398e15b82e711760c74332818d1512205a028ce93009e23bc22b807500e601c44718e550fc2013c47780510ce60c145ab8e971176063474c82b715121d7c3f58e629d33193c7494e979d2639f46fc88b69cab3a4c73e81cf116d2ed65e88bf296af01442c08e55176a2d5a72ace93009e23bc34b869d1caa23aa0d4c17903511d5e1968674864f1d5c1934e95840e15e262ecc5d17c93a4e74788e69d23013445b4b4386862d0a747c4f1179a234a5dac04f11de16545da88e2846f0dd41bd823704d93a36186882e9d170b8c3274e8984ee0ac2743c31f0cb93a1628481670a3d385e70b85f69d0717c433f824110e90eee18a83ba8d0b2e0c3424e81974619fa69ac5510ca134c610d822106f52f8610c826c96d70d4434048bf8da600da43ac5030a7520c60bf829a810b0b6c323404f809e22ec042809311b51aae2cc86d681270d3428181b3158a14ea042c085009e22ec1608093104a2ac432388e711b60a662ed88e30d462f82049c07100e601d42788d3111a5021602788bb05820d3427888d30cf20254049807300e201d44758d35117e165447182990c7218ec35586490a9e236c463850303662dac2f785f1010a20946984085869a21d4048808f010a20c43a48b811c120acc29e8281050602e41d180df0d7622dc05e86e696d72dac46d4a358baa28d45ad48bf80e201cc03a84f111a622fc4754d3591d6160427888d300e201cc03a88bf9cfe233a31ec2c1031a09dc18e8ba913a50a662e8867f11b620940f0c5031c95013e04a8093011e01cc02788e3117e174469a88e70aa218f431c86a30b0223ac0f082989cff125c5188b7883c30d340f0881713a534d6038807300ea13c446982c50c8e20045258d31919e2de62608aa4917f22fc44d88e6917f0d3445f867e91bf16ac33748bf809e) (ReplayFast.packedGroup 6 0x25227cccf991e793f8e2ea894a9fc326ac4d089b912463f7e2ed80929fbb0e444a34d4d9a9a27027edc68312193f664d28ca5123935364a989ad137635344924fd79332246c43689329d7b0d0c16087490ebe3af27eac95f1eaa24427e9c9b9094a26427d3cfa713553f46150829b05ca02d27e7c0b908d13f3653e88170e9230326adcd5b14f93f2e4a78af995f229f2606c1b318193f2632f8fc7861a0c744934ccd999a275a7e2c347127d3f0e084837a9f83161430e4fbf929a01ac49b4eb59d6a24da7dec34312a5208641089509083210433e4fbb85e204cc07a4fb9922e39844c84fb79cc2246a7dac2f705e608f40fb4fb3947e20fa7d8cf3313653ebe4a78921135235344db4fad9df606427d5c26b12313ea613f8c089f4f12944c642538aee094c2be4fa593ae251a420c8410bb622ac4a64841915625223fdc807009e003442087fa9f470c4c17b4fa185922b2a7cfc1fd0af9277e162834313bd3e761a182f89a1f09dc6874f9b9326241c23789749f330d1c4a34f97868e25427cac18d127527764a889bd12460b241a189dc9f2725c4236898e9f233e442ed85d513493e464d385e5135d3e3e2c285d308c93e361d784689f172adc7744c7398e624ea7c4c2c913bd3e1e23c88f89f0b265c7c1cd0112f13dfe4b88f7f12f13e0649b8bbb12693dfe41c896e9efb048409182a09ef725044bc806b12553de613f8e109eef0c1c7ba4b07960e0bc24eec951135626f44ee89229dff096477f4f7592a226ac4dc8ca512453dce71082a09ee300b4018846881a7191c13c80d29edf2e0c41c4f05929e26c44de89b71e0a24e27b6c9b313562fb44914f6b92e2311c4b94f35929e26fc79a8920873b0ffc1ce4f69932226344c78f55122d3d9e4a7893904f20bca7b2c951138201ac49d4f63936a16144dd4b7184f22dc27b0c50b1ebf324c41c4f5d926e24cc494892f126a39244954f5b81020d927acc5e50d0d31f663e89269adb35b44554d0d9a1a26ca7abc2e105393d560d989e69ea7222c32e4f5188de23d27a7c97708da26527a6c05b00ba0cf27a5c31d12612ef64d1893d124a26b45d78bbc9adb33346b64f4992ca26547a3c47912113cfe4458f3f13413d1612a8f43840205f27a0c36106c6003279fc9b30b0626e279ec9191332266c41c8b8317d93cee04289249e7305242344f3784b209442bc4f3580ce24e20cdc19b00bd2aee13c8aba9e67142c29d4f31931a25244998d9512013cbe4a689371322347c4824f2d92e2142c4b74f2b937a26e44d989231356174c794c50b14b13c9e6c889169dcb0b8c7724f2585c60a6a65dc9a11356248c49d87c584ee1f125ffcbff19753c8e040807f06d53c86168827713bd3c7e13b8e10908321043d24f1d8292050c1814f1b8b0614144f84aed935612744bf40e181c21fbc01e41d1831a0b340e8435595da21d21a9c35306a93c660d885e90a753c5e26a84d10ff700343fd48cb8a16232a59bc333166d3c561688b9b13a93c4e03e807f0c153c4622a84fe9e1f151c7684f0d8332189a151c19f054532a60768ca89e170b6c6734f09969a160c6a14f078682331c4a448658c022192782c313188d3c0e23a847111ed3c0618e83749dff092c31d4efd886a052c12c800c9df71c4c36d4cf984d63072538c30d19f229c43ae4ef98c061a52722c3ad08d109be2fe826f0c712b5656a84ee9c5b17b4716466d8cda391277bc0b30539391614e80b3158d35fe24e848e80230d34299850d0021086e18e875f102e2094722837513a62c2410d8d4f021235fa77ac32f0ce208a45574ef388da25ba568c37315a20a32778c69b18a9007e2a78bf480230c7415c82770cfe2094411882b0e7a1d2453986cd055a0abc58489d301060a3c00f810d07f20042143c2f905ea0a141438317062a278a777cb151b4d3bb60cc852c8d8f17943638b3a9dd72e241784ee984d636fa773c3051dcb065c14d4e778ce619bc2e08c74994f329c6668b78996f21b42818a789483200c4008a731496374473b8cb70bc2290265bc35b1b8a32dc3718e069cef20045258dd1100629cc6e28681152a132c37189cb1cee381a6c7c3431b1d080e101800c9dc7142c4e2463389f618cc27e4ee18602051407c4edf85fa3b76180836301f13b6e198832f00bd3b66339866f066229da72ec3d70db1227e03f889e9bcb1a9c6f247e38cfe2a543f14e018442397202bc21d00ad06b61608281035a3822026c04d1c0138660268e189c7b013471e4de5809a37926eec04d1bb9386e0268e1a801701340054c75809a31d253bc04d14ed31660268c5898470134611476f809a1dba54dc04d15352fae0268bea97ab01345ea4bd3809a2f4a006c04d001916fe02685be94d701345354a99809a2a622d7c04d0b5d173602685cc958f01345634a1b809a286a01dc04d0075284e0268a1280bf013402f46e5809a1b924ecc04d13b127ae02689ea955f0c0417e8145155d3b5e13c82d1138939662828e589dab045407c4ed38d4231526aec04d1ab93b4602681a31a9214b42068e189d9f0d344dd4ecd8c820ac2765c34d055d363e1628d8e88b313f427f840708b1363e6c786468783134c62a868d04b20d945e6813f08d20f0427f4ec9809a134c62a868d06c6284c06284689d8f1aa45604e21809a3882762c6f30e153b0e02689d90af1))))) (q (q (q (ReplayFast.packedGroup 6 0x3aa2434cd2d10d12af60468abc8023009c0084d4f8116353a407cd2d101d038663780e080cf0a2403351398a1e44e278cc50b1e312cce13b8b32a173181485c4fa384f23e8a815c2ef20553c5e2698f1687bb0fac1ee411182760442026c22f009944fe35c86d7139644e435a513d8112022c1bd513b8b6214aa89cc5df036a14ea89bc5dd139544d62f481b91e6544ce2dd866ea26302647da511d8b6214a488e852aa25f0a3c84b873896ff266c4af8b7f123944b64fc8beca25730344915129981a245a70dc19d1c35449e2378944978b06cc1608bc50d0519561738654a22f0d1c88b512585720b0c47951238fea208a890c7250fe1447e0ce8626a23b0e7488dc25300e615f288cc2e718dd445e18682792219445634f864aa2272adc7744c0b84fe302c60650a5932a262c4c690a5132d444684e896ca21f1d9c10d510d859e02ac6b5cd6b0435442e08980b4a213330449251079316265c48b8d47131d33fe48f894d134e267449b8cff21a144164a3890f124e3c244a551039262160c49a4f2f92e63b3c7974d1f928e24c44d1896d131623fc1a38d1e946b160c51a5101928e3f7c48750ff9316265c7ef8916a1fb11ac4ae50e5887237ca614cc2921c9418e1a190629eef3ddc4a850fb86ca43e609f8458a1ef204433150f584aa0712879c9b90bb62702878c99d0bb6268a7d2cfa5134543be7c885d3136943b6006800ea1d711cc48450e985ca02cc0af80e0a1cf0e4c4b3426184c2196a872ccf912253f764a98fdd12992ade55b8c0c82ef29b4159402f82ee00ba871c357128143864af85e512cd32e665c89a2a1bf25c42f28978a1bb1b3432150db8686347a86cc7d10fcd435e3a982f2974b098c2ef8ba4a1ab25345ad890ea1a7269c868cc0d123d433e4d28c0d123943364c78159120528be1b98375046604a4517507187ea41c264fcc9f12613d6e03f8f5a93d3142c4f450cb8dca089c19e50c98cb6197c1868b949bd700346f587a4a18f30344d44fa792de3e9c84550c58686430e4a09027190543062fc85a91e6e15e4039852e90ef0b5443b42a78a7a0a9c39d50bf90da244a85ec07f010217fc1b28692a177303448c50b986c22f5403c50b794fa251211ac9f717a2177c43a82350c3936666cc8446991f323c1d444e58a06139285ac9eb0ce5139651184e50a3936666cc8788a1670b7432350afa15e2402858d0b108f623e2858c47508da23f223dc47b08ea25aa857c47512dd42b6127817b0389034e168830701a542ae4a2846d1281318e17080b302be318a854c6751eae02cc4ec50a3a14625ca853c713032142961c889908d931b244b650a388ea2412850c20702f9340e4dc8d0312a1427e47a8a7d121142764b9839112ed426e2908a51164d426612882fea12f09e439d44f384fe13ca84ac7470559424e18382d106e542464a28279125d08de0848236a11f117436b508d925211c4495508b94fa2522844ca7d20ad421e090805e88931e2c2245085902e086c416c34f1059420e13f8766938f35c42d089c68893272c224815309dd2cc62cf9067138f271c59850819ae2271c743507f806e075283ec08901160de283dc4130a7137262568dc8a0f309b40835077825e0de2743c5a11d0d41d6464846d11a141ce26284c713961ae4254c4a90642197a0d8c1b10be221d2838c3f90a3941be23a8908a0db022c043906b8366074a73dc80b0d9a200c53983211cf6197a714ca731592167c71488eaa0d300a4013853c98cb09946324e6f864a39ba72bc4a71cad06a611281a8905b39d44165067872a167c28e4f0384ee3022561cf03158623e2832c9490bca252a81fd03f12cd337e4d7898f19be186a831c27f16e22ccc098809d139d41865ad891ca0bf1f5c413505d895a12ac36b4cf9861a33e23b7c1a30ede14ba82dc5250b66386282ccb93083a1fac5c08094a0af24fc2388940a0ab34fc4eb49f5959a29cc58289f51459414e23a88f2a0a309fc7c4504f862609e4178504d818e0302825c1550db1277e13f89dea09311f44844a4d8c8e2934823cf910cfd41161a689bea08717fc3495041907a15e281fc47112f140f616681b317da09dc4fc8e08a0773cdc3064a31946219fa81cc9b3173226e281bcf911135359e6b38302a06b151423b50339b76265a818c2ff0602094410542bd857609dc0d982bc9e4326ac49189bd1e4224ea817c31d127140b603f813d08b140ae1ab8fbc94eb29d45f24fcb9f9626fa814c96b088a2552813c1b3122540965848934a0471cf45c6502192d63e1c4aa501f935a24944da8f7912a54076489897112da3c24495501b927e2444606895c9ba7374c4b0501988d6258a6ebcdd712b9405e5ad89229a6725dc6998994a02711ac4c84477a02611da80ac92b031a244a809c46d08e22562808c6831231403e34e8c14a01b1a742fc868ea01709cc31d50099f2219f2803c979200b11d448550039f2229a2543cb530baa2a1a800c1fb02f93ffe4d189250f8a24f27fec9bb1e3e24927fdcc770c153e567ca89229fa73f4c4b94ff9863a311a730c9af1cc224727fbc20706053cf61a68f3c9e8700340de8f429feb174c5ad4f5394e63d4a7f9ce830db13fc64b789131a8e25c27f7c9b51ec63fb62e98cf89e873d0c0064feb858a2b2a7f4c57704a618327f3c47112c93f964a3890f0f8a) (ReplayFast.packedGroup 6 0x207c4eb425f86e60dd412f904aa49b017c53b8c16a497103c25b49e7936e26a44f389b08f57065c70d8aeb001a0eb43d5450191a6197a204c66f081214024f1c429086a13fa085c09b0216278a506c2c10366283434152498d4a19c43378cad896231d252ac47108e611ac4df890b132e0b9452a4a5385c624f44bc827705ce242c4c48f83132e21644e0831d11061ce439d8a5305ce0adc9248e31195a268a924c93d04ee25e448580ab1f06265c35289c1063a127471b46cb954a1b2c7e44835863a09ac41a83729c8f0c741a68b090436391c40e52478e92086a922c603075d082662c852f034a0674104840100bd071601c854d0389490e87789aca48304b409582aea1cf25e487389a2a47f486c4ba4c29985225ca91ec2c3120d48ee134821f0c3942563fa909496eb2dd414f52398e5e07d207ec12901fa363291bc8f5236a249a91ac5910b261b6a3fcc00d0ff1387e2cd8e1ea4672af45f9523182b60de2917c26b035e36341bc522d98aa0964346522b84f6064c14a5229909623246c78940a047408c40b522792ee25044b989130cc30c3474d81410cc130a66148976a40b3df47e84bdf97be3ba2661ccc3015d44a69028e4ea0330eb480c4f3186863cc282ed1291319381e6e2905d1c0d014e34a80530d21487e2ef921e837f05ec0df422581ea0bda105c225041548960d1922385c20a6a910c2690b12187290fc1b910e9099e2c482670c3948760bf80a30199486e4b18393133d27464b589d1131548661a18944a42f286c0d0805ea42b0c2435c507f84d641fa909cc01128940a681489729bc319cc6f0866ea14f429c3955211a176251a907c595126d48364d08add1355482e5d68adaa4130ae416289389ddb1534776520788460f1a402c19d0a5d1d064028740a40b161440c87d713d1480e49a8937188e24ea900c5811a9109c66e281411d5507a6138819f03d147fe8fc893aa3fb00341008f4105f93b461708ed09bc30da46f04f539ea6200a8fdcdf1122147e65b88950a3ef24bc49b8b3d1251377e4d8899f0b1626f2436cddf10d947d6570892ea3e7055c1ba4ae184ee0c7457051f1925e23cc23c8928a3df0c748d751ed8f7e2a4a570cae10cc9204e18688130e8d47ae7068665124d3f5e7eb8948a3d316042948f3ea3cf1d2458d4ba3974619f28f2c1a9060147668ec8972a3c726ec5ad892498cf016c63351e18a0a175482f41fb83f60c02673cce71249417e2b5905f0cfd477e89291d6a3bb09dc49851db88e6242a8ecc5d512e1475e1a68b66a3ab0e6c76d51d385ca28828e8c6a90ca9473e8d98908a39b269c4d790038a1615b25c1c9ab138226e449189b320062e0c7aa51cb9356270449d892321e6461413b91c983662d9a8e3c277192508be2e5822ea38b06cc8e1c5db16cd47064bb90eb12c946fe281910ea37b251c4a48953129a0e444a851bb9bf2156432551b98e722c9a8dbcdf90ab13ff64da8ffd127946d613b8882a3672404482839111fd46c63cf8374a35f09dc15c8e369bf737ec4dc4fed9e7e3fb44ce51ad937616544d14e93926624f449d8e931261173e02d80590b9d437e86f896e8db3217c45088dd0db146ae42b889911aa1b628d4c93b04ee24ec74b89089f4f3e9c4d55129a2522512895d12b12a1469e2a88a08a133263c23789028c7f3fc44b64635a1320c02126c63f0c6a093413950e1a1c2256a8d2d1a51f0e11cc47e51a59f0e2562870c95d21c2024c48851a392ee26844b28393197546862c58934a33f23e44bb892b233b0c7450f4f879f0e25548cdc46f11ed3e1e2358f86a21b09dc886440587423dba1e5c3cd0796101422d50d3a1a62532342d0e312da409c3425199928a25ac47e892f060e220a8cbc2c311f1465658d892aa32711ac4b0519188d624a28c7cf91201220944138b8117a22b748c489a4a31b11bc47f4f6f9ede02528c5c46b12bd46264d3891b230f160c5ad518585720b044865103a20624da58dc2b91635460e3e38f54a30340f44d7517f97462a92117c22f067d45f62aa864a96cf2d9c33f517b83520bf2792c1a31e4945e61a68c4d154a272c83986b9103a055c19087629bf726cc6fd8922a19b43347304fed933224644d08fed133545de14186baa02f405c4dc4f639ec626b28bacf3d134534d61718d34a2af455c4b745bd8b7a305a2e5c05b00b2172a8b9c19d2141448689081cc9ec727044dd89b5124a3d8c8778f5522e31f1c5ad516d85ca45b28b7c2e31da145b67108e3d053a0694059805e84c70d241318378a2d711145138622a2d31904704401184ee0ae4008910ea2cf0d8c348516592260b3481382771c1130662cd8443094e186c60c86649a87350c3cb516397e6186c2e9891ca2c3098c30e515f9e821e928aec5551411456e340867d068217445ea510f84ee0d3415c910ea2b309dc64d5157a22225e28aac2c11c1132562a58d48849309fc64a41e58a9a3b420e2c1a31c3607a40f282490389454e17187eea2a30c744e98e751612370c1fc91468023004470446558aa219528a7c69d0c021a3a3fbc00d0fed30961738c24a29b174c4b8514b8fae1bba8a4c39b00bd451e36b86db0d6a1c4c053828f05260b340c95145868a2dc28a1c599031e288a886c31d2219381e6e28e069d83151476050ef8c2243ba8a0c6a7166e29ac73b4ea99a5a)) (q (ReplayFast.packedGroup 6 0x19c2957cd0712f54ab61b1836100194aae302914ca04340846fc88f8a04345f40639020a5530c6c51352a7a2fa37e48d252a5869a292c6c24ba189822e8274bc2771d2d4a8e4c4890b063a0aac92f8816a543016c633886105fd45a64d68925181a254a685d2a1132e342c4c681c717021d2479382c122d21a0a950c61104d626340e38b810e921c8c0d982c120ba3da40e6817f253f42e403b81c321414a761038300a16317c41ac867e9f97125c66a8c329d4f1a8475347f982fa0bf40d587f89f373f2c4de4b55a1623e6a561cac3120e2d544ba529b8cb6270294cc4c112d54a5e4ac84c112cd4a564d1898b098225f2949cd2d10ad4a462ea89b6a4d306ec1564813902649a2947c49d12f149fe4bc9273893a2622916c975093a2612908ca7313961b0c35c87e50b3e38a42f9865b1c470fc45f94c3d810a243a21ec27f0c36187421e8c3d06a6388c4e552058d42134c3494c8785020a0c35d83db190d1d1601c8744a39b49fc27c433d81660cf20e2c2e10389453626e84db001943ee01280271d1143b633e82450d014366222849704c122ee00684d7117541868188ef109a648b47ad90faa063494453b84b3066219ca7d0c5b1153719bc294840b15353dc630a837a9e2f19cc2598c2296732ce448a4e4b88e624fa6b5c6a50b56237c25884b30ce229ac11386e50bf62f2a6afc7490ece140c908487fa29a25ca21acf5b0d1e10d434840b5a03e26ea03dc87f0d463574196807b0eae357c6b5829d1c9602d26b5c87f1abe01ec3ab86a30d2e357419682e31ad60a847e88e4ba2160da46f5c3011b13081c03b4d6b865a06a4721830124e632dc0a2805b06d20dac2bf808107c5357e6af807b0eae16c41968f250b0221fc35186970d4a3574885830105fe07ac1a088ef1ad626ec4da892521de400c86c8ff49ad73e4433f8823104e1f4c5e8900320c247326afc0cd155f067403b407b865a2abc03d920490ff0cb43388673081e2f4c557822900be4814090817910fd357619682e5053a02cc65b829b00f705e403b407981f218d41b582fe80ef01ec03c8077001932de1968ee11c8530e621883ca97a70cb43388673147a29dc2e381171efa06748184b858b2a30ca5a2c4d324592bde1998670919f256c2c1895e901b30e44b648078956164432d47fb9c3e1ae23fbc69b10e232b433847e18b6236222dcc5b924a11ee624783ed0cb51e96168821a8f3b12745d9474588aa154c1e645b993d616e2367c1b30cfe2d9c27bc8250c82392a26fc279196d013e39d8811161100c61a682b904ee35aa015c7490ebe0de2006c00d101a0034007802b21da00c43548ec714661fdc2a18551009e11cc3d28d5f0f720e4c32782e50f8a1f82018c00d001e3dc436784df08d61a7456087f680571d14006800f1ee200c4015861109ee1e7436784df08d611bc3fb87b9079645742a482e50c92013c6af87a50fc206cc1358503031a2e123fcc34119411e76006800f1ee23c5c27b8745097a1e743fb84730f720b9417387e11abe09dc5c381b3009d1e76006800f1ee23c5c3ce84d30c2212f4018802b0c1a19f44138bd10ff2192c2a485550f4a1fec6af8af716b616042c1928e8ff3192427a83cc89ef1844006800f119e3dc40158b450c9e1fe478b86a509ee1e7440380df069a12743dc8a3108e637ac63787f68ff300340158b450d9e11bc08c87b88e8b00340078f71056e193c3a286cf08d61fdc60f82c11abd1d1615b800d00562d1427b80df05861ee2007c00d1aba1d140078f71097a203423686cf1e2e1e747f547459aba0034018802b0e8a203423684710d9e1fdc7b885450aa62f4c25e8f17009e0e7c19d8d5f00b61fe47d04bd388aa0f223fcc5d10bca2f4c3fc47459aba00343a287f708e22032947c5770ff11d166ae800d006200ac1e684550e8a1b3a946c5bb16914a2e02c81ff1d854a261d084688f5700e417080c30f5600c2943c979094a270252dca5b04fe2542942c30505554a0e0d1852700760f3a940c4f909fe49fe08e8160a4fb0f642f3856aa4f7055c080837a860705ec1b58c3506060cac07c527983e20bc290ac30b242936866d089c098f331e44e0527794962de2653c8f912f225046538968a3cb11bc4bb4ddda34a25aa563c6a31bba0cb43388ac71efa045c8f252758e923262939c30105fa05144fd527186820bf47dec34d1f792ebe5d789c0a4df25f44c3858b130149b64b28393134149ae24e8a30a4d340ac641526789a613e268ec2771a39034e49d80a3137a034c4a84163823604ec0b151e7954a0d348f388249a3b0c1c68e8b129c0b38143f352658d46192a541c979150611c44df46ab8b2e1aaa541c7bf24ca2a0c93489c0950725e4239890b08d6265c4d1873d24ce2a0a934c979134626ec5f489ac95071a946fc8a831249499e4d1897908e226fc3df8305063a0c1c4e0895324ca26ec58f89b508d6265c35292530b7319cc2dc8a6aa4cb25e46dc926512f2268c39e87bf23b6474449282cd031a27845125265863a0c1c4e08de512a5498e8ae890aa4c306342ca8a88a4bf1cf48da8978a4bb1f344d643a587460e944e6525b94461874742821703923eb292cc02f0535495e4698987132a12544bb43c3878600f292ac4d11c89494e35292518ce219bc1978a6aa49f144c6044d6b863a35aa825cb5b103f) (q (ReplayFast.packedGroup 6 0x2a6c9328551209a290c35186e110b624cc4cc889d123626b41a6827707262cb40c684cb1fca357c7eb83070ea61ce484d82f313b6141c0788b588dc32a6c9328551209a290c25e86a30dc224c48ee8919252a268c6f2834d207a357c4a3864f13361d4c18382e911be0bc425981eb1d8618ac2fd815d17911b8628192650aa24614370893d121a13041a681b3125e2c946f289268dc349942a891850a060e4c2a78a9b04ee3ffc41d88b9124a1324260834d0c861da448b874d0eaa37941568fe5060e418c6b58b7f07460f6c3704fff84ee46140d983b51c123ffa826c97d122a25fc4c4892d04ee06cc16083b51c113f6e95391549b8f4a644b44c0d88f22402546d0e312f1290e932855115361a8c22b8a43126224644be8999134606cc81e834d1942266c3a488df0b5620943388b790d0e048c4c585d114d6089c3724a438d462a6c93285510a9e115c3078a431266246c4d68b2d151a25225acc34d035a2c6c32786bd05d21bfc8264b2d9bca28144c64a4388ae290c596850324ca154422b854f153640848738ffe965b1a8c54d92650aa2153c307890d181a249c6f28dc7125d290e281926508ae15443a5874913ee2094521893d125a3f6c5bc8cab1ad624ba521c6a3153649942a8854f08ae183c3a4882508ae49942a883b5122a24941a68b790d0e179448b8d6b12390ed63a589f714f61d1c564850303662cb40c681d1076a290a307c95b125224444ae896704ee063415d81b3069a382430787470b022b345ac8670995f24f44d18953195e2492967c95b125224fc48884df12b9329e4b58941060e329a966c3471285219643284d70ff948de91b8940a597045c17f52c9873e0f1a7acc3571eb1357e687873d1abe3f5a54dc5bb0a861a8c54d51f784d618448fb4cb7865a03341808113196d3ace1a6858316b63c243f38a4b1d654b1e4948b1f12553a8622c805b023a3a822dec5450b794b1648e858b12314af62e98a0c9b8310446e0524b8ce6492c33852b1866a4ac2924cdcd1e2e013492450618d2e21642a490608b6f16dc95e4d6f8d2e349a61cc0b31add0f2e61c83cb08d201fc0624e039c061232961cc0d12fd4b06352924909b20cd453b4b518a962d42668c66f19a219c295fc2730c714a9e3a492a686674afc199833514ee21c2019c03307914afe34d84d890e329ac438420997a616c46e68a3d0016048c10444d98ce219cc2e38a6a89af135c26c51559226409c8aa4a8586821a3a532c2d904d60c341a38a8514c93bde1728ef6999316a466452bd8b6228f4337812300be41061158db4903f207c76d83e3189210bc56a9040903f15f488d883d1db62b5462447e1903e33f22dbc5b70cde281c20587e089b3136400652bb82820dea95cc5290a56446c41e92b796d210bc2bc52b5840e14a48b58b691c7d339e18e85810b5231644dd89d3103a1b3467383411856045608a8ff68bfb1944327854f0d5917ee2fd85fd00194aa6352866ea4b7335432d507b8bba41ec30d51e38c22478c492841717e51fee3af88171d5639d43fd51938cfe3a04411849d14e6260c610897c87171adc1c586b88c1f09dc3cb860f13d92c9613f8b2480a30144411516b8af210bc2be4145828a020410282fd04b2100e2bc857f08060f8a0a2cd8905fa0c0495981451a42003426d860308d210ac2bf5021a38e2a9256bca9315ae37da6c2cac12349360e24a8988950f15545298c1e8f03140c1c6839500322e0456c85db15be1d9c834867d02e2208c41387850fa62f4424684891b56027c20c86bb0e561e041ef8583150e285457f8a1c99f705c4281849b093e341c6f38cfb0a41341e8a1859924b533ee0b882771f592b8e4c5895915c63772667cdcd195a3c5a571c1c70a061d9c3df8ae3170241a41c98a250a3a16642cb8d0719f6333c235892e9a0f05ac24a849f11a2265c7d686db15be09f41d186ba93cb0e4c0e386110a2a1a7c35289c110d623a445689091356176c2818a69104a1efc5c087670a3a1484906816b0b32165c1d18d07093e1aac4f28fac9a0f0e4c28a8ccf1d2633ee3df87950a42118c0bf80a316ad2f5e4b0896512b60e444ae4ad5896a01ec56a892b125e2f0e235892922ba350256ac4b520421a5c3518493038e2b545e18895132e33ec47e82cf1a0e2094415873d0e921b345eb8277069a3a5c05d876701061acc4c64d07978612d481086a30d2e265c4c8834d1b0933ee4cb899105ce45744ac87ef131627444c685db0a062f3c667c7bf0f2a1d9c5128c8f8516118a5e1cad51786341c24984b520422b545e186971a02323c7c3846f10f220dc60f82b7154a09dc8f3882510462e1c3b3878502e6122424683830262027466780c0991f13046834bc395aa12d481086970d46124c173915d0fde2f0c6dd84c119f52f0e6dd8cfb154a464c4118785091220945c0846b1112211c4ad895d0a062b7c1d9876708320e0413e8c8e95ab12d481086970d46124c44688c9109625ac4b4897312f213046c182e722ba255481487ef12da25bc28185db17862b5433e815302ae209c5e88cef22d5360e4b58969096a408434b897909821a8c4b984932552360c3d752a991f20b3c4b581590982212c464888d18e2110c21f834d16f2479c41580bd0d9a31a49548378a5670c0417e814506d54a9e4128b78a0434a9c81052b186d2) (ReplayFast.packedGroup 6 0x6f434f8e9322ae30d44e08967150635544d14c3584ee176c15c834d0cfe2d9c4128823104e009c39e876714e62f447d985030a1a36ac8a889a08237044406380770236469c6fc81bd05ce2664499898d12fe25bc4d3895d10b6236444e8a210d4a27944d68aed063a45fc4ea834d006209dc15c8e810992132c40b80a724e9046e4c68c3505a6269c48d811b1a43216416990610ab1046e49986a50c9e0adc35282d31a4240c408d4d2184d609dc69090e7134606346af8ad121363ef428285b91369357e18283070ce6254c77a8a6a9a4309dc1a6806b1a420c1478b867314d63bd47f191049a4309ac5688373031a31f43ad85b91496373c4cd4c35931a30d44994ca7869a204440e8a4b0d9a2a9454a867f06f2041c26585e31b1930d648d8c35134e329c4b789ab10b6236444e8aed0579329e15d896f13562bb44d6883509a61a7c633c3410d2130d651986a90a8625bc4ae89ab1332216c46c889d15da0c741c9818d057a426c4d68bff16ff17e456ac4d30d190af613b8201859a391a0fcc277069a2b420efc2cd13aa0c749308816837b152c786411182220d9a08dc9ad00d62522088ce5d0222134426a800d00ee046c2a58551037a392c352864f03be05f47a1820303f229ac6f0411b82361aa4653411b8222134426a855902362b5400684bd00ee15646af8201045f01dc54d8efd1fee3b5461542019abe080415e817d045e3d1461a42bd9abe05fc7b18b83154a0af441288230e9229cc3c28b7f060a0c04071848d093a0c744954b7f97063d8c155920322ca25ba088cad500ee39745bf82e90c9e1aa435285591abe34842348d7b075e109403f808108663c8c0e18a17022205f46b392b2822320f411782ff022203e496584fa845f319c1174d21818a34840a48f1d05fe3fdc950883d045f08bc6da4b7f9cba152c2a88e4b0d4a2dfc234902d0189392e56a91571d26392c95189c09cbb2b5403b8a3310b219441748f0d1c96294a54cc077208e19fc10385d108063c8c54c4e4ba2ae37d46ca4d039a0626aa0b0c16113c610a48e64e3ba1f2058271cc49d106937d62398bd69b2b473c485425980ee081c71f857922d635ec1f1860d04b24a842344d8388e624a26b5c59d063e37d26afcf651ef635ac6af8fc9102e204439e8a4b1b0624f482a89269b070c7444182791c9535ae479890b00d623d20b0c4591d4205826afc49d109e2244466892d1312445c4a14b7f875e109403f928095ab2b545bf8d5f168a134c7648bcd1eb63e326a8cb5b1aa2458a6afc07715aa2dfc6af8f4109b61a341b180c518b5357e4778ad50682343c6af91a512d623e449589411b2a437428188ff12b611e44c54d5f95aa2dfc7184ca78c9638ec3274c8589b63a925bfc6970d3e2dfc34f88ef0d2e0d0489291f10e921cf492b8277163643ec4f68d33063a2c9c1478b09012e1d9c40e86b30d9a015a56acad500fe136c062869518b710cc2344b7fa4ae205c8f88b091e912b5603b83af15aa1a4434a86970d3a1a7c92b8469018a34847898ff71a1e2d647e488170e7a3e1c8cc4b59921224ec4ca897721b62542596c31d1d212b5603b84dd001a453c56a868f0c96193c63b81df05d12b5626988ef09ba1a5c3449257153634cc7ae8ad512e625ac4aa897112d221fc2c290d895ab2b5471c88fc9643245c4c78f1f13212b568cd846f120a39244814a9b80ee080c2014a678c06181400647f3a3ca2652334c98b131e160c4c842bd91f625fc4b48957125a0af448a45c7926e4b1c49843c59b0625e208dc3c50b8e29dc2e2811b06cd19364c8898d131e24bc78f8916897311bc4b9411b85a61a945358673023632121e2c3670d4a4aa433884b1208229aa1b7c973122625c4708896e86cf3e1c6ee41d7878a152c32686790fe645f460f81d709720d9c12a90f502f60dbc95944b9878a307c0eb917d0cd2152c03b817b09722c8429547f38fde0f142a587f28c9b19a41e2854b14120f947c186970c9a1fce0eb86268cd3152c42c82d3078a06ac5049153125e09dc3348ad51db21a5c017899722763e448ef4669925e09dc892919914ce484a1e2c2d30a96282442c83c522a619a46878991131a466439c92a50e760f94285911d131d19a61e280770973454c25c8d0f05a6152c5048859033244ec313909907ca3e4453488250ece142c47344b98a9628248cb88591256329c33c8f8707cb45f434b8a86878b0b4c2a58a0910b201dc0cc817d200244ec29686270a5607ac13a820122fa307c926839b0b0219a40f1869714a60f941df83c509723e443f9800d086e12f480488230fa62a6c473900321312a6e4b7900312e11fce07b8c5b1e720bfa351c4bf0911183e7a8894088af0f6472e42d38fe60b4c30792650a9e154454d86a312da25544898457039e25e449583b522c90b4e16987f38c1e25ba169c2d300f6183c9328551153625b448988f91282409c28182c7164a115c54642d38c1e49942a78551165a2554489896f11f224ac80a90270a060b4c01a82770fe52cb63078a9b12d92b1e3388a1919a11b861a18b248c1f115c351860f1b0a49942a8854f0dc2244430788f705b2259c4ae8a9b12b6140c6f2893f1f8a13ca307d2650a9e1b8454d85510d462cb4563860e965b073c96746e18dc2450459686a31b092cb637086a3039d290e23988fa8dc3)))) (q (q (ReplayFast.packedGroup 6 0x3a6449b911503a105ee4b9807912c205ec809807909c2474c08d417b9376260c4b989b9093a01e44b08ecf037a05ec552917f1ab6208c182894d03fb1e1424680e31bd505ee03c896112e6260c4dc849d1d9e06f44dd81d1126e00be25e8077005e0ebc23480c3001a2a6c63b8197033a1562017c07705ca00bc0bd41bd9376269c47088a510c626bc7c890471ede3d847408a3110460e8c19084f1246905ee0bd81fd02f2081c14f833d053505ee117817d032e1562017c08100fe01dc0e1802f02f60c0c92c81bd1e9a0c148c98e1922d63e420e8c9bb130625cc4dc849d134e238445288631612205c3a4801081fb125c5d04079a2ba074403c898318460d0407e849715c6264207ec91f134e0f4c4ce81d118460d241a5834100f2260c07e81b305de2eac49b82e512e6107c155830522f60a6a20fc5030682260c33c88e1114a218c40b881117021d9c3b2887515b6174420f86950d861b9c25e87e5190e17d25d5c2c117550f4e61183490696074403c8983123e0b0407e82ef134e238445288630a2a15245c89115126e264418e8277092e46bc5848a0b102e20440c481810e7a1d944b98d17014e1d9c28691470d761c1437383d31c4d308e0e88079123e269c0d98657184624dc18e8ca10e8e29cc5668b27031a26742a491151fa62c22611c1d100f2260c07e891f134e2384452886305ca2e448e9899d1322125c6a98e211c7a3bdc6114d5380b60f9c5fe83050536308e0d48ede97fb140c0d982c10cbe205c40e87bf17021b346b8868315b60dd41b9841f02ae354a03cc91f134e06cc16081d111c2229443189bb1d9e01e42a487991d3224da3ccd247194101e676781d10cae26ec48f89a701fa0ec432280c711c22294431899d012617bc2f88855126e0b944c185fd09c242743cc830505363bdc0d48079145701f49594799893a45fc26586e30f32120242ac2c104ee378239fcde9052903f607e89bb0e7e26448e991150a9233fa39fd0d30e8e29cc4c181d114de253207ec1d1129a01ac49b82e50cf20c3432b80c70bfa13844a68347123e269c47088a521a609fc16081b316ce1d1c3a485ef0be21d443af82f301fa0dd20e8c9b922ba247c0e88937039e357434b86a5129a26ec4c8827f05821cfc260898283a309dc4dc81d10d4a264434b89bb130613048ae891f059a1cfe4dd89a71d9e2a942d2ca6d13d907464dc915d123e0a244d380c71a4e267467f8b7304ee06cc39087c5070e26e40c68503059a0ec42af8973072a169407d8d17015a308c4ec873f14563b6c3378a7b0742101c01981d08b4b238443186db0b4a1b54511803717f91c8616680dd0e42215219ac335053937860c68d549b1b09dc0c68d7b8e7646e25a3c277031a2d1a6b3c31d04ee282a5d5c31d04ee2eaa505ca0b0519355610d831d18c134de4b085550ca20b9c25c8904943b1db43b987270dc6012c50e84c3093134864c68cab9a6e265a5e7c34d12792ea64e9831d224a2ea25dec9bb1346439c78d4b8b86c600325b9c2d3126e247c4d7918504ee1fd40d9903d0a161d1c3e489bb13da14ec34b8b7292b31a948184633921a384449a44598e921d9c28590cf12950ed608d84e10d2e11641da897912d224ac4b782771fb511664ab89671252244494b895d05722e2a1dac46b0235095612a81c2845f05f4292916a8237046c0888077045e0ed48d38df9037a264449b8863114a238434f899d0d4a26ec281910f13710ed6117811b076a0b4c4c88937123e1a946908c35230226ea1dac11b045e04444ac83b5126e260c43188a511c225cc4dc891f04ee0ae424e82bd036626ec269869f14423154346834108b242544d743b5822228cc35485430c9e2f3c1da8925107621f448688b9124646fc48c43b583662f3c15b8077076a24f44988c9f069a024c59285d11956249c5f58bd5142e016c79183e2876b2f3c15b82770c660ed42fd862b02ba28e21dac2b7179e09dc31983b5075e2a6c06184d508d10ed615b8bcf04ee18cc03b84d11e460ed45ea92ce8c6706cc5ff8c090e8e38245de91a2876b2f3c1da8469075e1094040843309fe13e40af84bb00ba103c80543b583660adc05c80d71d1218cc1da84931346268442b889911aa0af25e7cea709a62d141d7800d018611a24acc85311a222544b58959125e264492b8995122e09dc15c82bd063a35144cb829713152b8e34f8c54845f046c0888077045e35546fc81bd0d4a1a5c4b5897b132e2b8c2ed8bce9aab08bc308811b022235543528d210c9e46ec61a82b72062343c80f86cf1abf1844187806b0366243a6aac611125e3c9c13b82b9164230d434b830f132d30d632585b70ab10c3e2ed91d6845f046c3088111018e01dc0b2822f10a622544b58959125e495c4ca827705722c2418e8817103a38dc3df87490ece1b3405680a717d2143435b898b0e1606f47dc924102b508be308811100ee30d4187864f056e08bc26986910d1a116445b89e30866355222cc4d3118e491422c8d5581ae11a2117c611045e1b3e486893d1a7e1b3a187c077022230d4308869f061e339e486893d1a7e4614367c34d0d9d0c3e34f8077022230d4308822f845e176c12cc27705720d348e58b67063a409c0d9830f1d0108be3088077124a27047b18d4d0576077c10389a319ce09648b584d5045d30d630881651bf2) (ReplayFast.packedGroup 6 0x2e545c28fcb102e206440887bf17a21d945498d7121aa3fd424681830bba177c1ef87830096002407286c299bb44044a9482d905a3b1c4a2482d8982007c4a941a1834229aa403ce75100e1b5c4168e2d0cfd321e7148ff298e73f1c5d94c5989ae1a420c3cd390a3e14740c3838a986b0e642314c298a2615b21a9c27f0d761adc373835324f1308e4f484830cb5306e34b868e978733744c64ba9858248ba596d069227d097e16c825e963b0124683479985721e62570c5031bf50c0e32b830295333cc44a44a718cf243820fcc2b903f122ee281907a82170054085487b8a0634aa41ac2cd1069208615c8d1c8ff342448cc46cf8a1649f2332c96f128221fc614462791f223ec15589088b6b245424e89128ae731648b545279f8e1e7226ed0af1351066623484dd09b62a6a069c0510b6a31642d985b10b5216044dc89bd135625dc162864708da11d423888091002202c4ca890912ca2f4452589db0d9a034c491901709e20d0478581991e41034e631893b01a6047c2b984d30a4d15ce3028603001d149e34a8341163602e492a8a9a823f270487983390cfd034e0af803918c6030c06c811f0c0e37ac06944f1a1e61744618868f09a61ac20ccc5d10b6201444de82c5135613c403b8199086113c627889aa8a4b45cc03b4199860a20044ed85b10b6a16cc278807703324a7410386070ff20a8449d44f19002276c40489f712a2296c5a185370a660a9a25ad04912c9069e4c48979093a2cb208aca1f0cfd0146000854b0b6228240288d330b62014492b80010a9628240a585a90b0244941b383b1022a189c5e191250c4e071c69b88e70a4e206440e8bd10d9a11bc43c8b2d04ee2b8464d80a70d662c7413484ed0c490456000854b141216042d8814b00a2449492b81c712de24ac4b4888d11f2308c4b58c3304ee05645708811103a02943668b1d0d661cea028c0010a9628240e3814b18b216c42d485810a2a445432882b714a601dc0b28199096a069c2788207022a014454c44f1834e343c7de8fc70cba2ea440b8811103a1cf43a48a4b0d9a020c87d837506e6064c3888d4e896b24ec4d590f312120ce413b91df0cfe06ac50f817d060e081c4a841a7979e069a22dc0791209096648a91c512fd069e4968d3f24d624aa000c5b10002052c2d48581024a069c8e58259127a26244928979057638e212cd1cb230a096469f85db04ee227446c885b1236107c7234259a30a28c420f82590d9d069e0d38339869a27020d3c34d034d085e04b8e88834f22c443788ed135a24f44c4892512f2127413b91ef069611941a48c9b014e177468a412590c6229447089b9137601e449b89051d9e44344b94115868204549384001834e13c42d4814b0ca20ba441085b118e63ddc7e3858124ae47ac15b88170e92489c82e8d0f141605fc40887650e9e20645e8887b014e028c19c84b518b2049410b80008463246c6f88948842f1744001c08100fa2a6a000cd0f1f8e282c0bf858110f6028c00a807901f6157c60d90d51b561874221843f09ce085c35c86c10dbe1c1c3978125046205d48278f9d026603d44e584890002000c43941258386453422d869506ca376c09f812488b715cc22d44f1834e16c4410814b0b5216042a4925718e6489c7bb8fc723d6205c40e87490d9a41741b3807908d613c20d3c1a70a4a4a7a313c92f11fa02ac8fa41a79042052c31381a7253d149e3328c331259069e2da8c590b52149c0d388bb0c060eb49038a16917742e40068f4114e1189e2d4814b0ca20ba403c82b70b62208492b85810c4e046c0bf8c23117624b44c390230cc922ee6888c33102e206439e8bd1171a22ea611c9771ace24aa5d5d14d1743459c0064b73932a05644844ae3902e1c8c5b14a7181ee3fda45dd1f712192086101869f18b216a421a8d2709a63a82344c34314e10f4e1a18a7111e105ee4dc8991129a24141a18a711305052e0bd85b322a6052c71083d300ee10c60ce917317aa3d140e143d38c0a180c2b9800d06c60bf2101c69f084e0d8c1b088ba8297454c0bd83d320b619242d9843507c610c403b868f0d1a15fc0a5820287a70f4c88f807689e347ec49f44318c0a15cc0e18077033a05f2213c69f0d221a3c30284d687a705ec88a8651056e454c1e9817b0b6616c42d4842708620d0401d858125060f3c1c3925709e217d423180a305420c147ba865d102e20743a486cd20ba11bc47a89051d3623c22fac97712d2250447c8a7112d513c692b87910f2a276c40b8fa70cb644aa218c5a90b6605ec213915307a600ec278864b08621a2426e8a9a89e3454c1e9817b0d2a18142b992830386116e0be8076884f116c2138f5b1df10f4e172882082f705ec2d98e2100ee081c0ce8c2b1e8a4aca0bdc5b118b216a42c08fbd0bea15242a58d4d067a0f4c92b841f21d213c424e919702f517d68a985f50ca12a366d189169043416c32845f5856e3ef46a6833d07a6107c0bd849d09e105ee813817a89e3260c48a89430bb6412a20fcaed12dd0f4e32d8a31102e20743a486cd21a6176c4a48e9b12350cf64d5912b14da340a181ce0d104108be87989aa83a3386c03b41bd882614fa0bdc94112e625e4546896f04fe470a03cc17b12e601e44b081bd0d4a404a0dec17b00f2269c6fc81cf186a2dca0bdc17b12e601e44b0846b1322)) (q (ReplayFast.packedGroup 6 0x20b64d587ab134d16de10485b68f57195c4d2841f17751e9647d80ab12d11cce0d986e08b1724ac729892c8727195c2548ddf0f562ebc39987a5150a162c46e88a11566222c1a68393105a215468843938cae12a46ef87330f4a0e4c49f888b0a9e3a623d5c6570952377c1c9893f003e222a399c7331295138e2718aa48e67195c2548ddf072624fc445846f1d8e2e52254c65709522ebc445894b08da2e5435084d3168a3214006865709522ebc44586a1072624fc22a847509fe05743d244a9872624fc6038bff1116195c5f288031012200453989f7149612a42a9865324de4b1408a884d16d512a61c9893f111612a45ca845517ca202c3668801149620244fb8803180e2ffc2c086570e664b1442487ab0ca62dac1a8879f0cfe0de42e888328f572f944018a731cea252a399c2c50e6512a66038be51002292c733880314e6304472a8c4d09522f1a399c1c7180e2f944008a4b101227dc5ff8653069a301c5f288011496399c40586cd15663044445861120fa39ec70086b9178e1ccc3cf8c7c801f0eb401c87ab01be01dc0ae819715d6003a1c9c6570726377c238894a9a8b0d448d84d379ca2197a674c69d201e32145d54393872633a43d2439391160e4c41681cf0d52252c2358b9487272a1469b8393129534de18e8a8517fe222c84d818d1a23469c9624ce988e6252a65cc2a518112dae5ff8c0720d22acc6088bc716d63c644cd4c5189463142656c27714f246d2653d277102132863508c1509ae1a323b1c3210cfe3a0441581090ec531f613683789823167c2c8899a89f32bcc27c4c079332162c4d24a858c8a2a141738c06950b4b144cc81b30cae377c4cc899b150a304417291dd0fe92a1632b8ddf18221f243a3899917fe222c17382e5202220b42e88cb919421a745424c118cae377c603c88b0cae193c328869d0aa23cf45d74be98502493a5cacb9513152f1e5e3899b0b421b625e3c5930b1646aa5cac58b131d2dae2c585a111ba321c4d2494b92e2162c4b6493f92be162c4ad484990920b04491484985824b12416d1a112611e96481858b11fd194e54885ef1091183e15f827706bd0e8e1a687a4822b132c5b540e5863a0aaa054c0a91282250c1d1854901ca127424a895110b22512072c94101ca23d489380e511ea183c05483a30a92252488a89530bb604547de8a69058620943a48b8109ee45bc48744f793da19043414115822a03963078bc7121e0e8c05485491292039488a895314423a6449340e581ca183c5e3890f04d60e8c05482c10a92250c4a48945098213a474c8953124e194c4a88fc91f8e4aea072c3a30152183c3088bc7121e0b044a48549128213dc4a28e9901ca343c5f489511f8e282c708817f1296000429544f7874602a43078bc7121e0b044a481b30a9244544a985db154a13dc187460f81520e8c2a4894312822534169882d12a21274307801f12a63a64365460f9282183c47a43a3980e138408d8b951a6e243c0548a37129a09ac1608949036624fc06384e11286250442188c1110a073c8e986a512a63ef44a885db061e329c6b58c1105060a0473a8e1f0dae0e8c35a4115815228dc4a688f51292249c71886a50d3e04547e38950972b23d449f8473128128de2a18a329443176c674411592a63ef42ed81148c1f11bc4a284731d8e24fa054c60f11ea02a44a989491282251c281912708e624fc51089271a1e1cec39c8e97246e31f42aa8fc710b22542510ca9d1d8e243c7ef894c8c1f02a44a98941128625244a385030c1e25142608bc72042243c4938fdf1d3211ac4a6854f127d183e4a48503108623044428d37121e3f7c4a682d30d5225440e7910f124d02a64a189410c1e254424e8d45076225244a38503118222146568a21128a02a4327869d129a2e548648b03102e206440e838d17022f443668a9d121e435413585df0bba0b040d98b15146e2b6a656cd45195a251434f83c10c9532b63078d451282251c65680a9924e007c0544cad85ca3d42307c9471a8a34444938949195a25141698be90c1d34464a08949128e351465689450d2e073c7a84cad8d2e140c688864b1e2e1554182890f1b1a249c6568dcc9a8b25046a2893f08d611cc4a288f5222a1a7c8db4d45927e25044a3894908e623d416989510d3a2fd43278551056e0b9448789271f8e343c6a24bc79a6e25148ae8bc7127d34de4a48d3712a2353e3528df89a6f195c8e8895105ce288473e8fdc9a57190429a82b099d30b3413b834d23912fa64a684e105122524329895322ba243c1668d0f1abd194e1448697158e16046b789470ca6243c2818b46815325244a6851512a22e547ee831d13aa077c5d288171032207448787bf0e7a2e045e886cd17d234ac4a2915d22860c7414488431182221447a82cf18d233a4687834b015222ec0c389ca9a571a7c8be4be9929225444a689d5102e1efc49f8be9128134766878ee29a2b154c6074d119a221a6c2698ef1168a182c22a8365179304fc5e4460b8d363bc45a284d30d1a3d6c3054d119a22415c4a74d119a22134c5fb4d118d360b4c21a8b450c15341e2ed8a689a07108411c86e299bb2f443668bf316823bba072c94d124e11bc47a915d039e0b946378949128e250c281849519ba1a5c4a88b03072a0e344a18947121e073c4a688431182221466e869712a2) (q (ReplayFast.packedGroup 6 0x454c171818b102e1efc4da89bb1346307c4b38b1f12f10f2625c8978831725e44da818b079212e68198a87135a02d403d8ffc8793265c4dd8e4f1381062e0c589c110b20f244ac854b01690f264da89bb079224f425c8277177912e64dd83c90aaa3ff44d643c980f629544b38555203d062e4da89bb0b0a49cc32d40339f22062c92183c9174200cc3ac43c987923e440c5924302c2224c47385e711ae174c25c89030ae61eac8ae895e8f573e440c5924302c2266c44945e78316174c01985e71d32240a2f3cf910316490c0b0889308de2f121e4c9a507921eac2f382e716bd1eae0198e9911ad179e48d818b134a17647c8924302c2224c47385d1063a2c2441a82cd102e204440e83410e7a1d943668fb702ae054c48d889d11b2216c4bf827701ba1a5422b84bd09110f260c585d30792246c01d87ab03163e4492181611126240416c826b02b200cc2e8881d0d9a11e474d837b0bce252418283cb13e60eb48fe80768793062c2e989010792062c7c882e3183e2ebc50243c9806628244808f910316490c4bf81610792224a5afc0330ca1239e4498c6d092e174c4bf486d82fe2d7a1e4c8d70316125c25c83c9177512e649a8b0907930b3c40d881d0f6e1b342e8831d02b23c041bd83410c2e1a5425e84ee8317116c7c889bb02c212e44c840339f2200cc2e88b9518360d0434b816113ca02a41e481d70a92281443688e70316116a473cc110ba6301c0e78307126921b61e48549140a00cc0eb8b950ba2306c34b89e501520d040b089a7134a26345e1891b10da235c0e78c0c90db09ac1838cc710a21d842b18bb487932e5401985d10d2e279405483c911ce01e46fc81cf11ae0c1c7ec8c0710da246a473cbff172a00cc2e8869713ca02a40b08bc70aaa193c17492b111cd304644985d3123a444c48148e7911e2f14925830511ce301c399891e980f174c7ec4bc7972a05841b34bc590fe25ba502c5e712c1266e235887e879326644cd85d3133900ce0198f910792179c9218161112628142e9846b12e12ebe5e28baf13592f168778baf82c211e444945e792ba174c4af43c99f2200cc22d89bb12c205840c5c479132100ce2a485551f222ffc5d08f3f0066267403c89af1376247c4d3803b0bd2179c0b089830366264424b845b11c222941d8865b02b2205c40d87bf17021edc28e8adb070e0e841be83a907921dec21c86c3098613ba019c5491e7e2e847c8818b136a058444989a50aaa24742a4899b13022e1440b881917a22e04391816118da2ffc5818387036614f41d082c117e609ac0e984390065062e2a48f3f17423e442aa85d30bb226b44cc891b02c225fc4498b85102e206440e87bf17a21b3472c818b1236227442d82c104d62fcc58a8da702ae0c847db4ba1935626e42e989b2972b490c4dd4b6b913a236442d834d10a92bae35285b895af17541cb4323864631ec4f04ab3816200148984a858bc21324565407180ba171403849e58d1a1a3c1b0914c81af243406b8939126623cc8c28be51002292c49c8a85097a2794552893c950b24e440489f71002276c54280b903662acc1568641251214f2559c341179e1a542e892890a7d2a160d982b305620d045e7864113ca30c434149e589a6338a4a5c4d71741035e17480d7127e31bc494493f91e611cc49540d7925623cc6c1893305d223cc8c2890d126206cc41f88810ca2193c2a7893704d63f7c49e80d70d2e24b4497893b170a2b5c2ca8819103a062c11a8cdc91bb05dc5bc44278cf2109a2dac46f08b515ce2b98f8f0b6a252a2b9c611063a0a244b88981123a2374450893f05560b3441a826b1032204440e8bb317a2292c36689b11cc204b44f290ef0ae62d6c3118e6b174632f42cd84c10dc6263c3c4844715070ec422549e58c2225c449f891d106a0b3418e8981055620743668e61025a2ecc4d888170e7a077c40888a111ba217c0b0898f02ae09dc8f78b8d01ba1cec05381810a1a0c748a386b7078230624a5c5850a16456249fc5b5093a260c7c789809117047c4d544319382268c4dd81df12490cf67108144805f112c0e786a505ca01e40b0802f1cfa43a42188d4d067a1f1c0288077033a0a6c7a68db4886339f40e786a500f205842184573924a3fbc4d6443188621f1c5c1443180ee0674103843118ee15cc30647c79ec63e4434985b5083e09ac3e3849d1e5a409c4b8834d0d8e1614241905e8f8f26047e087c717d91a4e1a68f91208e28c441285850e922e044d28bc5123900be2258e99039e1a9403c80c702c215648ab869f17ae0d34349802f133243c48c983051dca01da017c34d1d3201e41c88595083e28c474f802f1f211a7e4e089a3135a439c4c48503093a2c0a349c6a5134227944c3414182823a6a348ca83102d112e270811a884f339c4994203944226920b0c4e10d3e035c88a854902c2073c08d416181ae44542a4869f146e0584101842700a23d6c79b84d71c75058606b91150a921a7c51b84d308961a4c789816088971a7c76443c18bbe44da06bc88b0d3e134c327893f078201fc225925513c6035c94043c1927e134c88a869f00ee1a447a083c0927f1a7c4459115127e193c270855905c6046a49fc4d30c0217fc315800d09fe04fc62a488b8d3e2b52426c5951c191a4e3498f5b1c752126347868d06c2135a419c7c71fe9) (ReplayFast.packedGroup 6 0x5a422d86df13aa23ba562c8c914e62ee424e88cc80db145c0364a8d89462eca368c6d10da61c0435c83ed07ee2a0e713846294ab039c49282d5137d2816734807693370dfc1cc441d8752106420e848891df1c540c948d98b623e846bc866f0a9a2bd239fd0b50cdd1a4636d86d520fd0c3e2c5830f0d5a073c8ab90a5082711bc6ca430f89c2162c1d880e722ae0c3c47786910cfa20944118827170229cc3c28bd10e7e21ac45688e9124626844c389ab241a09ac5ad88e70c46165c2cc8413088e1e243c586e30d72127c074848c8e7f39d470f873f11aa25f44cc88571f5612746b586231b821222348d1570baa08bc2ed8aed12fe216c46c889d13321654348873e91df455c0738079130626e424e8d5b015223bc7c88145060a45fa477c9b901ce356c054899d00f22e8c5858305028a26ba187c58b22ae039c18788a510c6238448f899d08b6260c4dc89a72102140c16c84cb0992127443488e70dc61b5c76785fc91cf06c42f8834f158921a62cf8b0120cd17f60aa83211a6d0c3e2c5915701ce13841d8881f061e2bb448d897f10b6236444e8999099613242ca873f102e2064408879517a21d945ad8bf30bc61b8c4e58789088e0e541f485fd1afd0c3e2c580e70bb60e4448c834d058206cc33f830f104a19045c09010903f162c7f080e68f8f0e444c3473f87221654576865a8d23496c40887650bc312342ca865b1022292c40b87950cfa1a0487685e10266272c3bf85fd07d60e341ef45fd9606118c04c8d388bcf26ac49189b912763c7c4d9458b8b1601cc2fe45738ae625fa2c5c0e70b163e442a481af00e61a442f38b830f8e260a348cb830f8e25ca2f3cb83111e1274349891f120a3b3c4d3867f146206cc41291e90f2a1d241c382b30196118a227c44f07360f3a2c5c0010a9212e6557852a80e706bc2a484b90b1600042958529073645b4217911b00e602045b4458b835e12e41e2c549040700042958529107a0e6c21741af8a92039c1e284590b1617f421381af12362a342f3891c835f01e434881af04051a464958a2112dd17f61748c6e8b1744ec2d8883d0a524adc2be44598a9221621e2c54900f6039c17a8f9101522e4496088ef14d2209413f845885eb44ec2d8911b0a522da41cd808100e610ba073c0e7132e0bd41e289790b162e44680458b8b160bd41e2854903161a442fe852b0a520e6c073881f25711a461e282f50a92162c4cd45fd878a162c000818a8b170f142c5893d05ea152474c80e71f09162e16989c1078a0bd4073831d18f22c2440b925f121609dc2c543c5924a17f449e82bb124a268c2fe893d01ce0f144e082d3137626b4281818d16da09dc0d98c09168e1c740e687c90c2a1a0a1e2c997078a25e4476886f11621a42218c43117091a460c682cd063a2c2431e8a0b102e168413e827b0e7a1cfc6d645fd81ce0bd44d189ad0a0624940d982c11f0a0b942fe807b0dc202a2218d1ed102d0bd64bc896701ce36e20a7c17f1acd039e17a893d029e26ec4d680e7124a28dc4d190e70f890bd64bc814f13761aa40738967039e476a0a7c0e712ce25e48ed8611005e039e34886a9137628144d186a51382165449283b109c221bc07389ef159220643f491e32465039e4d68a050d221aa43528431127a22c443788ed124a13841d889a3138226ec0c5855f01ce16542818a931ae214740bf814f0cba0c140fbc29b05ca05120a7c925137609ac4e08595135a23b443788b1103220745e886cd11ce18948f185df07de111c3c4878b0dc61ae40a7832103070b041bd40e784d6165428180a9061a383467c8ba5102e206440885dd0f7e2f443a78a931ae21474312818307de111c3c4878b0e4e1b8c35c81f7068a039c17a46918c96153c5028691127a062c9248925135a268c4dd81cf121625e4160826b1382165428188ed1162262424e929b1606326c40b881d072a0e3414187bf0d9a2d0443446918c96153c0c58a05051210c45758691015128162a4864b0a921a94354899b9382062c000852b02fe069c557893c885f15e42be842f07c520b6763864b0a9202a40b086918d2232ba306cc770c191eae054869180d6109a126c05d081e09322c5ca370a922fd42c58e991279162e2a48bf5132e0b4c15c831d0b1633240bf92871415162e18e899705a626d4943865f102e32fc3b344b98b1612e44c3807922321f1a2c5c977031601e401989710b0a0d3433f882314e6274c5c8858a8bcf09dc51d44b9831612e424e807922ba1a4a25ccb91031612e4019893b04ee0ce433f882314e61fd441644b9806626cc24e834d1d020c745c88934835f071c0c581af07930b341a6827704b106be1e4818b006612542609009104a208c415873d17021e1436684891eaa216c46c889d069a09dc15d8b6704d606bc58a80831a2e115a1e4c1c7164226320c5c9bb136a062c40b87bf097224f43d585e712ce2a1c4928b4d1346152442c83c88bcf26d40c5881713761a444928b810bcd1a464cd84b9127a1a440c5499b83ae1eae3d589b5097224f40c588170f7e2a0c4b3899b140a268c73e8f62940b26ec5a6915d1249266e4e0893d12160c7492f47ab936a26ec4e0818b10322f444cb87ab24ba259a3d5c7ab124a265c4bc846f24c5239e5ad89ba897312e449287ab8316205c5c089b51376179e7aa89ac8973)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23344688293117a085447085d105ee1ec43da8a7317a22e1446a818105ae1c8c10a8c6f0a920adc11282be85ef234446684970116022404684ef097a1a541a0818105ee18943f487f114e61b345c2837911aa0adc63742f78b2a23545c88da5116906060c088c485af0854470806100c60104032803f0086325c0458089011a1d7c3d987eb0c4617442ed88ed119a0584468849709de12f434a834105820de2149c21511c20184031804100ca00fc0218c970116023414987eb102e188c2ed88ed119a058457488d085271c8c14942d5863a44f215fc8e10116023431285810a550a4e03080630082019401f8043192e022c04382bb20d508561608215227a41f418688c1069a33a4476422582fe34ba10ac75f0e460184031804100ca00fc021906d192d069e02080650086018c01f80610db2022c0468d2f0e3e1c8c56487eb1cb223a416988e10066160c30f418ba27616c4294911b05ea0e720c0c8d108d62322086c6a52491040e1138a6a81cf0b8480240a5814a128c25086de814b197c32d83210b3e1b7a036c0510a55019e0338a8701cd019e03680e700ce040c354818b014a24f40a58c94814b019c03681030d52062c073854b014a27040d3805119d50296073854b00da1a941698fa10315019e03389bb014a040e327897912ce039c17391da814b25e403686a50d3d01d65b6881080db265c0738979150e36ea033c0e70aa2294c328405580aa0a240368103137e02943d684e1159a0c4c13c8a55051e01d449281811a0a21dc458801700ce2b145398b050cbe0fe408686c119ca1e9c1a98485095e14448a340a594e60c4c32f8acd038e029415c8310820729cc58283130cbe0fe403a821f002e019c562875104f20d1c8278abb02061b7c3ec8c09043e145c2b285a28267135400640a584f22b1403a801714e60c4c32f8b0507f22bb203acacd04f20c4c149801517f2019c562875114e62c1432f83f9021a01d428a80a50d82339438386f7042a0b5c604856505e20bdc099809905aa03d210ac27900aa2b140338a730626197c58283f9159a0a4c00a80750a2a043405289d519c90296566831317f20afc539805504f21d446b9806d06ae26fa03acacd04f20c4c1498a730cbe043458283f9002a2fe402a8ac5181201d416b80a51152267c6ff908e80eb09e46048a73160a0e4c2af8acd06260a4c32f810d07f20054033806d158a1d4411288991346339410a8d7305ee266404c850f0a1a1af435f87070dee1cbc03a82d5855602c2112ca730626197c0868b0507f20054562875104f211741d986c10dbe1c1c37b872f15663ed424e835880cf29cc5628055044a219c036861112ea381c39387011cde26fc26e8313160a1d44566827900ce0c8c14980a706b2302403a82f2844b1374539806d0c222c142ca8dc30626311c32f8751044a0b544bc80670646040c7d18b0102d221743954323802e29cc58283130646197a16ac225002e29cc58285950626197c1fc8dc3188e2b143a88acd04f239bc70386df0e021c9c38a8b0106b20a3c16a8193000a05a47dd435994e639bc582875104f2029c60480f50266178a112ca73062601b432f8b0507f2370c6238ac50ea22b3413c8bf905260b5c00a810d0d821b7c36d87070dee1cbc55980a71812178c03a88b10f4226b203ac35906b601d411245e3a09e2aec2f1807489bb29cc189805500da184432f8b0507f2370c6238ac50ea22b3413c82ab094648b44bc884b0d821b7c37b872f00ce13745fc829305ae2aca26eca730626197c2518b0506470fe4562827915d901b602a8ac50ea22b34539831304f20c8c582865f07f227d41688a3f145a0a3c188821f0d821b7c38386f70e2a1cbc5858c471602026459080f505561be44468c09018e01b46ac850d09b92c86034834502ea413a585c983055625ca580c31304f20bcc7d1823d02e927d61a189f495db0b3c60449f594e60c8c32b8055160a26dc2ca899f05120bbc78285810ea2413c0f585790afa180c5b482b913e923be4b9859512d90d4e5398313160a197c1fc8ac5062609e44778c08864729cc582805506462bb44d8859300aa2b143a8831304f20d0c8278abb03e60d4a576ca73160a16042fc8aec864729cc189865f160a0fe43088ac50ea22b3413c82d11622302451f828f06220c8c665816d0db633943fa85110aca0bdc04c889d0d7523be289859311dd2bf64b68af5893a25f24e6c8a910ce27321a9c7d30ea222a44338985135233c407780f119520d4c2c886ce95db1d441a18b89209d27563fa89a891df1d44678856519520bda167c21f1df601b202ac05514e60c4c1678989055625e2167ca730cae058416746278d522eda2f1c06901e90b3e92b8bb880ab09e416785e30a2a0154645896e80ab2b34539831304f2015444182ab159a29cc1898657167225ec8e886268bc729cc4e982cf0c2209e43a883471ae62c241fc8ac51576040c56682b9147e1b7c3ec85a3209e1594242c27918110b3e5398b090ea20d1c55d810313a60fe482782791ae62b14566831311de005404c86df0db61b5c38a872f0dea1c042f189d5090a2fe416780b11d6203d40348075181112160b484850325178e4b9888308b512165848103068e0a2417781c71f7e3fe466381750eb601a42f18a4b01ea121457e48ef851e0a4c16682cf002e) (ReplayFast.packedGroup 6 0x4212224c023007e1122266c03f0046133237cc03f004641ca373c03f00461f8a143c03f00460a1a372c023007e32a210dc03f0046086a371c0231bfd1b7e01f8d8e8dbb00fc0118a408db700fc0118ea8864f00fc19346d7804600fc64e409180460242361c023007e33d2360c0231a711afe01f8d628d7b008c6d346bb804600fc64c46b980461afa004c02300111ade01186bc8d6b008c35b46b3807e008c66b469f80461aea30fc0230d69178e011803f13951786011803f0dcd172601f80230dc5168e011803f0d851596011803f0db901be011803f00dd145e01f86c089bb00fc36f404b807e012a26dc03f0db512be01f86b8895300fc36b448580461aca22cc023007e2bfa1adc03f139d0d6601f80231252259442382bd12210d4e01f80231262477442b891904022682191c93312362dac4d543038606196a173c2e7133d0c4671f8401085d0b9e4d4850305ce26a217bc9db20b90b9e4a78c0b12410b5e1968d6524950afe13f894e856b12a45ce4213807e008c3a8827f13ae22ac1ab8cc11c160d7c2108c9900de02743978c090b920be41098d4a8267260c24e8972805300fc011849d0b2a496c32d881114961d945a985e0804f13440994023913a0afc15a80270052008c28585031142226402882e70a7e174401288b10bb62b4c45240258d1e1a3479b914c8047008c16b906880470afc15a88811d16220483487cf10fa0ad415f81cf10f21d3439280270046009416382f685cf1f3c3a68725057e0ad40138023004a0b5c4408b5110fa0b9c17bc2b1056609fc0548b63069a229467488b085cf0ad43de82be85af1f3c3a682bf056a193c15b90fa857f0afc45442d589b6410a15fc2c5057d0ad615a88a9058a0ad445482bf804e00943238809100227dc16b42b5856a0b5415f88991162009c0148adb0f9e1d3423342b585aa22c415f8899004e00a444082e7114a1aa444a83110bca228456d88b1004e00943e789f70e9a209c17b82b511090bde03b82f722b50c462818027005215044fb88270cfa0bde260889085cf0b5445882bf1132009c1c885db15b222b44fb807b104e275c44242d5857e226401380290d2e058434e8891115a2254452920b17090b26372820721950afe0138023057e21f416a8881059222c434b81610d3a22444568895114a125c1668ae316110b5615f887d004e008c01282c911621a7445282d510f20b645b1871d14520b5e4ed8ecd20d10b560b0889517222224235888c85930afc43e8027004600a416488950d5222942ed853f0f9e1c941608b6285932244013802509820b2432882b7069a2372164c0270052150c45285db17610afe15f915311010afe0eb88ad057e22c44468891093a075c456802517dd0afe2a58a0910f2445444a846f1119002e0d1800b0a610a4e01f84971866197c244848d04420fb40808ce4844b0a048bb408b926e18cc4994089a55e25a2043c5e51ede0e0482f40659322245c7938b6280c70d8c030cc2b00ed010e4c182d3130901063c183de807f0184031804100ca00fc021808b11ca021c45c8089044a0b8c17388bd116a09dc14988e903ae46ac46480ab1042369446088d115d6494c35286d90b0245f460188c48527021c45c808b11ca089417188bd04ee0b9c45a82b7063a0b543af873d11062322112c22511a22324149846b11890a4e04588e5010e307c45c4225844a022c472806100c60104032803f0086325c04388b902c21a9435488ed11d223843f7839123550896045864f11c907862e98a468117022c4628471119102362c18a46811741d404588ed069a0782045c08d010e22e42a98455011623a43538865181e08541b284d71791022e1628aa1011508563508ca1182a17fc4a5408b858a022c044837918fe0d041a688c111da1a8460a8c58811b0b1404388b9011602344709075044a23a4323880910162f44366862505aa16042ca821511790896162808b011a07843238343069a202446088ed17a21a6c31185d11091085653f88d483c30b145f28aa720f9069e34d925083030644290410d8926103c5df8e80810f043447282c9021a239403080630082019401f8043192e022c0438647101229ec835410d821a2314464818103c223b20c0c18111d20b4c47088cd00c2018c0208065007e010c64b85db034e36ac46a87e71496275c33e88c10982256446841e182c211ac468410d830223a40f088ed0d2e233408688d105a623840458089011a08542e8803317ee12f446484950fda160466c4215830223a40f088ed0d2e0184031804100ca00fc0218c9705a623846d587eb1702349c5bb91aa83c3060447482d3038e19e40d3858b11a9069e03080630082019401f8043192e060447482d311c2176c6d581e10fd504360c088e905a62384032806300c2010c01f804102c2116447691ab034e22f403d810d0db23ef451a41a7830223a435281c708b2193c15b8041008601840318065007e46ac144818d034e2bac4164181842a238403080630082019401f8043192e06040b088ed0bb638146d5418185ae1c8c149821511c20184031804100ca00fc0218c97044a23b41c888d518de0602112c18111a2233424b82d70e460a4c10a88e100c2018c0208065007e010c0468c6f23561654112826085270184031804100ca00fc0218c970116021c15b906a844b)) (q (ReplayFast.packedGroup 6 0x20645e88b5b0ba2089414f80b305930b2403b4273860a0c340a280a8844b04344c180e112fa1654021816112f6096448a803316b61fa45398608821b096448a80e112fa0b4c4c3810d125a18f412c8915021a24b416680e112fa0634169898704ee2e3439c897f13b62732086c225015225fc169898700861a740b0897b04b2245408681cf11f508966748042821b2adc5ae4043821a02a40338259122a03844be8645109e08940218987259a09cc496818d04f20b3443e427392d208944c1887912f61aa40e788fb1d8e11cc4ab410d80ce1ed44c388550f8e271c172814500ce271c070825910f225ec3e3834d05ca0adc3da898712fa24541828329065638840a389830d5216bc229897f0f1e024c08684010ba209cc102857a828f16541358146938f038443c897b0f6a261c033897d12fe0e444c186a90c9d044e14e829b03520c04515811301f11f1e4c080670f8e25fa3dac87912f6019c322804300f62bac3da485590aa24b231ed26f0c792156070897d04b22454427834d10a921e61e489688f8f096448a80e11a8e25f23dac61104b22454070897d130200cc759422580ce096448a82c104490f2603386450f6a010c12c8915079201ec05482c114590f2603386450f6a010c12c8915079224b23dac067130e138492b80e112fa096448a884f069a0af4160897f0a06271c4738093166217942f7887913021ed4182830d0642209441180a909b61e543a4801b028a1bd40d687ef018e02bc23145738daa178212cc96904b223ec8ae89570ae611ac4bd457384b223ec6a7825911f647444c1816100ce03844be87c712fd096612c857312591e9675d867e8ae711cc2b94259909e02ac239846f12ae25ec2aa816110b2019c018898681c309644ab808900ce05844bd80e1125a2e4452088fa8ae72a744ab42598112019c0b08a2712f5038651f808900ce1a744c1825911f639f448a826b04ee0ae434b8987063a1e945848a0b23de20740bf80a30d9a0dec0a680e10c9214b4044806702c225ec51f86970d3a096447d898713060ae473e87a5063a25a4235895704ee282c0bf839b0ae636d23d2c16124ad15ce000857284b30224033816112f628fc34b898704ee0a644b4408984b2260c2a180890f4a2454523898712fe3a6452142598112291c33c8a3f0c221ab412c82b718de00ba12cc7a50449022651f87a5122a23ec16c80890d52260c112c97f0bb624541a681b304b2089433f4a43925a213c1a681b30f311e9673e89690f4a290c4ab47a5948e261c427915d22a624b43d28030948f295403d80a9147e1a9432280430cf2075c48a8a5312ae291c3f0897a94ab1914021892d03ae2454510897e94a7075c169858a948f19146c38042947f28fc033897f14a6075c5234a5394a62b4c4c14a53947e019c4c3897f14a623ec161834d0bb619fc4128749170213dc48a8b51233a24b2529c97f184a245451f8067069a213c0d98a47130e1e640e7892c948f2454160864500860b4c5168a21015201ec2134a4188de25a2456c2c31dd222b43ad4a3f852e28fc4c0897f0a1605844bd89830066290448a8e4d1a4e255a520c54b0c9528fe028897f02c225ec2db8987004a349c46386050bf2255c5d5898301520c3423c8ca511f6309448a4a2d84fe0d5c12c4a2788d625a250ec12106690b1e16389ec8cef221425445c18b8219da4fac1f103de115a4eac9ab131a24046b6891a939f23f448088e911f527360d989ed1c120d04806806690a30c3442849cb926624d446b91831f81252e03c80331c9923b62e885db1836019a1f4c38108322f442ed861b07d23662474c1b311b9239604085ff257d0a8e17082a291c3219417948dd96f229b470448d58c961aa469948d182a61e9a466c50b0bb6416433e882510462e043e98539083227a242fc03311991afe437885b0bca217a175c10f0d7d07661c9865a81b7036c06c81d905d5233694889b09193177c8b048c59c1e3bc430286031715230615f873a8b23164c2c884a880831e1453992571776196c32f848d091216742cd8101070210640258040917b1a7c2f048b993da121245ac31b23e516de669854b0b6d22c6620896e805300a44cc48ad9452276c27b48a98572086c452c7490021228630f84a8913b172425448999332246451089308f972bf41a9432386462662112c8250c821f2a052c91b07222462011c023044900fe01f80a4912b00fc4e642cf807e0b3a448c03f19c91b4601f86d08d2300fc34843a3804600fc1d1488d804600fc72043c1804600fc1e04889804600fc50e4457807e008c22b4187807e008c0c34885807e008c6814881807e008c6434855807e008c42a4799804600fc3cc487d807e008c6aa42bd804600fc15e4879807e008c5fe4807804600fc4034877807e2c72432c03f24292126011803f19f51aae01f86aa871700fc011838a8ff700fc3fd482d807e008c6ab43a5804600fc1d24821804600fc908443d807e008c21e410b804600fc08547f1807e008c70b47ef804600fc6f34031804600fc018425f804600fc12f4201804600fc10047ed807e3eb23f1c03f00462ea23ecc03f24691f3e01f8b2c8f7b008c65147b5804600fc8bc47b3807e008c8874011804600fc00847a7804600fc51347a1804600fc88b44e5807e008c272472b807e418a392c023007e) (q (ReplayFast.packedGroup 6 0xc14557829a80d7073c1b34043805601ac1fd81110882058403380a9068e1a9402189292492257c4ae850b196220e2021c089127e1a94327864502c2019c15b80a905a61a94924803313ae20943a48b43019e209c5e888230f0a1d441a3827f16ce0b8c02180890ece05cc1b7890311f223c4678904b04ce364c1c7436f82c2019c05482d30d4a492401989d7104a1d2417190cf02c2019c15b80a905a61a94924803313ae20943a48b43017619140678043104609fc67882e30ece144c35a882717a21e143a8843d2442364c1c7836e822300ac035828901120442220c02b00d60b4c22043fb805601ac044816100ce0b4c03d8aeb24a625640198581008644941a683e907f6110622d896108e625ca1fdc277069a19fc412873d1f660fec4af890308e625c21fdc34d104a1d2458d827710561b3439e8083104e2f443df8a4b10460fec4b688f9146a478450f8e2507b20f5c18d86da87f709dc6788d171812141428988ff12b602ec08f88a087d324d455185c6871f058403380a90dca0e3c2b381f10d86123c26584c9093e22721c7c16101523ef417c411f89360e3c22083d707f5022604486a502c20b4c6fc81cf00ce40c43d540898d4a0b4c8dd406b82c2019c01586a505a621642a485550112073c03c889905a60584033842707d2058403382d300d602a457592530066047c2c08d4287d30584033891912360d3413b85030bb6324c33f4089811200aa08fc9991236269c49989a504ee3462044c1610d4a193c15b88590aaa15241d8806709c20b4c174807b249202a47de8033011212f408f89991236269c51a89a4823f047c4d790d1225a247a08fcfbd13ae20947cc874917022b7c86783a1146a11a405c910881131a1c4128823104e1d243e990d3219e2f447cc9189231e2b5c2c183e88057179c08f8ec7005626546d08089134226ac28189c10e3a1d9c41283390d011c7613b85e7023e153c49d8e9911a9047e2f3871d153a24ec0158089134209dc4d585031926047a38ec02b103e179a2d7c5af02b5179e8e0808912ee49b44b289a1135611ac4ca85e712461f1449d863d839e1aa401745e792ca25dc23589952382474401745af8aca1c32201cf230805080e04c848c811316bc49182030a8628cc4ca802b138226ac0448e990ca224ec15b827711d2261a044c9090406150c5198995011236022d7c2030a8628cc4ca808912ca469c7a342038112259431e89770112259401790ea811300ac10185490ca20adc28a89c110d625dc2c581c722320b8c19c893b04ee02242f3849f093616bc3ad8739010646a426d8713032605960b280768bcf152432882030056162c171893b12ee446448480ab0b5e1e4439c846323520e1c0bf852c8b5f292c44542038a9228cc46a8b91127609dc8ae8923005627044ca85490ca20adc04488e9135500ae3da802b22ba1f1a015c5af0f6a349c34e802b0f8e2e4410185e68b9f06747a0806d1ff61a522d7c7b5003e00ac3da81610b5e24248ae865105ca1c7228dc7c90fd22b7461788bb049f1ad46cf41bf8a063024377876913e21f243f487d7046a1dac047cc2f11764884047419b849e06fa015c7b50a92153c0158f3f135626842aa8ae0805700ac3da85551246153c4dc826b135615244d0850302c2265438e819b02fa495c4bb85d10d0621ec50687c90a3605fc3c98b7483370b040d980a91d7a296a0bec077040e2f5450b84030af209541f085cf033605f238ec923058226e413589ab03662684281899510d624ec7ca8277141a37dc39085dd0e3e1c7453d8cbb15922b3451489db0ec21e5c59382910a7a3a2458a859706360df404b87ce8f8f0584699464986560b22015c7b50aaa248c160854f137209ac4d581b30a9226840b089950c921f1c0e7890916e600ac2e88605115a4534633402b8d1e27941a0802b14b51f1e49189b904d626ac281893b1f2a3ddc50685d113c91ed64b281610c7b265423589768b5f05843f945238e52178a27bc5850faa205c6114451814e02b4450443397fe326a1b4c991122e45c47b443299d6e0ebc219857684b3154c22883ce845b191c50085228287137439b413b8276050c06f408f8ba627a48018cef0c3a222404742258bb613da090c88506f10436236897a81f725ec42786730ce23c5c5358581130208b41148b5b17e62c7c59585d7196e111c4a1878b10ca37c2070c10d1306096448a826b008605844bd8225130e1a5c194867324960484070892d00f60a7405482e5068623ec6df875f0e924b0a070c225130e010c34b832902c2492c07d86710b0225a4086898304b2245413580e112fa213c0c682cd06d20c642d787bf0e461cf466d8d291d2e1a422d7c225130e010c34b832902c2492c070897d021a260c4bd8259122a09ac3388581031a0b341b4831901f6213c3af87eb162a2d6c5f986bd0bbe25fa1b4ca890ebe1fac5c74329860a04344c18259122a09ac112898712fe0ca4496807b105e02a2194c0e112fa08944c3897f0a060c14086898304b224540c682cd04d609dc5068ad1068223b214fc67106d2492a112c04302c225ec4b4846f11f6010c0b0897b021a260c070897d0b2a182440b87bf04b224540ef892d05ca25fc549817f0536010c0b0897b021a260c070897d0b2a182440b87bf04b224540ef892d05ca195c4bf8a9302fe) (ReplayFast.packedGroup 6 0x44a03ac001004a0a2407084a5015211ac23780750b2a16742cd81871d323ac440b88110f7e1e543b281010912123424c80f10a2e136c37b8771015e266c23141879f0e240454e830d194a23c203ac025000211bc05484a500ea3e1c54e866111e101d607080a90002129430488110eca123407780f1093220645e888170f2a1efc7e5846f08d600941448e990202077c0f68075030e09463d3862483db12940ef83eb0886118c1308625015e08e437a85e083bf104420d826082030aa44234075804a0b94000860910321f5c40b87950512129403a8463015e1bc437b86f30b92145c12e8315183a04041e0895c830f000427680e11f96104422180a9094a18244088765091a03bc0788499102e1efc696818709521af43be86e316060dfc1ef85d90dad061e0008609102e1efc696881d0d9a0c543d3834306ed0406637915d13323a3448c407586fe0e643de876d0ee61df42e4804b07be17640f6859d185101b64ae89111ef2257a020c029004a1a740e78d84804b00a4012829700820094000893700da39f4080919080db00046a08041804a00a414b8075004a00040368041018e01e473e82b9094a2c2413b88170e461cf43b38fb30a1a143c25291ef014e1ad4369846b122200dc5b24041808201b603a8025000212942a48c6f056e061c71a827700021cf43b3846f171a142c0bf806d1205061e2a4807922320f14019827716120c7440b881914161d9c5e8817f0a1614ac72f891c80eb00940148001094a216c13b8b09063a0ae48f782991032207450580ad12022f44366817f052e39f403c891b1f6e20d4135818902a60d2435e90fd0a920f1429580331501009600080e1058e009403a84a504a2216c4d38277170a11ac2ca831d03be0ae48f7829906d2205c40d895d1416246c05180ad014e240428485070f7e1d243db818f1d46061c228814d06b2348a128c00101c20b1c012825100e90da600084a508de326c2ca845a80eb12944cc885723ba01d415c91ef0532205c408881d014e1d243b387650d9a143428786b50d3e1bec3828359091a0da4920834b1e010da60608b3305750d6637d84bf0986178c0608cf284a3000425285b50a0616548ac4025858e00a400084a5004a09dc1ac40258d3a03845ff8a110bf212f48a689e5004a1a3c1288fc70b0215fc33183d119a90d6600084a5009d0b1e01480e1000224cc41f8c9f1262044c49b869d15824642089c4a5170a11ac2ca8431102e20645398c9b160605ac5c08bd1046a0a0c1c6839500121ad445d851b0f06178c2e984c307be3f2a080c90d078a09ac4e540759866197c584920f1e9501067c38000805300041e48001094a019c089882314e6196c260878509120fb432f8221091a040403a8515058e0d64089882517021e54411800100ce130403a80290cae1294231846b1f0e005473e895d12c224442ed80411ad10d6603a802900ce000425286570a8611ac7c38e7d1d320d62163c01906fe012c3b982c68227044c00042c788d60e6215dc09901fe03ca03ac02900020f2403a811396f2019a03ac0e1094a019c2608d5b0152195c2528067104629cc32f830508d62f5c18e846f125223dc8d3806b85ca044a014c00100d600a42a7861100ce038426080750a2a31bc15b82c71d322a9426084a5104a208c3a48a730f0a196c1558489091a08841f6810109820c741a6883f121a24cc4f682930576136a163c07518de01ac00080290c220adc03380e10a2a13042528aa5104629cc3c2865b05561224246846f04420fb4080883711e2224426d89cf05770f6c0114075800201ac03a918d000201ac03a88db000201ac03a806701c21304281824901522de473f8823072629cc942814480eb00a42a7806701c2130432b84a51d320c8c3e586cb057617c42f78075002a47bc41f40758a06129426086cb058e1a045e7831d00ea0aaa163c4c1094a208c53987850cb60aac72b848d04420c14071810105fe18d4257836b024e178a15dc4c10cfa208c53987850cb60764244858107a2029671f80768053019c07084c10cae162c1878e9304ee0b1c03c80a5057623a442d8028858f195c20942679d3a0762035c00100d645740008a9d1a8101ae03380e1094a329c5844001858e24bc133806b11a6000488c89fd23dd0006163806b04ce00041e2864c858f0b1c000806b04ce15241b4838f955e01b21b4c991131e00cc2c28368858f454c133c98b131a234c00089910a06165403583b110a6196c5818c9b102e20641c6839505020a0c01187bf17022f4430f878d11761c3c2238bf30c4a09a44074001858e09fc054806b0a9e1944133892f05c6245c5fa898d1d32019c000898b220e0514049832b0ba22fac03b400180d6153c5fa8267125e234c32882e300ce0d3425c85810002348451842c780d6153c5fa8267125e0384469865105c63c9c48b898d1d3223f4033834d056e2d9c1638cab0e8e29cc60490b71ca6140c2c0898b06df4ad403b426780d6153c5fa8067069a214c14480310f3227f48ae8f2681133744446406b823601ac07080891322150c088ce9906cd01ae32b898b131a03842818089132201ac1b382e5039e469c74c89170c52441c79382c10dc202a4324811280d7264434e806a81131274044898b13a23244581408986ce12748a9891705ca3a6468588170cbe)))) (q (q (ReplayFast.packedGroup 6 0x2d6c32c837b029a338432b8acb24fe10e492b84931cd909561908fc2848b0b6c323880917a207541358a7b00260d2c12241d58b36388a009c013002e0752122c24505b6191c4048bd1100629cc32b823f17e6167425783c1083d090e16d864710161b3440089db149620245e888030f0a29cc1358c4506e63aac08383790cb22d6c5f983f1082e09544258969246612a425784db0fba1c2c12180690f3e04ac097812924820acc01181b309220f6c2fb425585b6191c4048bd110161b3413583730cb22d6c5f98417100629cc24e884f08e248ca121c2db0c8e202453d880314e609ac0ad823f048608c211fc613082e19742e4831f095108e60ad837a8433167410c865c84630b7c68941ed858a0d34271882b0d9a13aa0efc011008507664b7800113561a5c06381d91332269c0e78df90c9e24cc48d8759056e15641d881df0ebe1fac0f685d1161e279478341ed84d624cc4b7800113561a5c0b08f09134a2d6c2c0867119a20c1450c837313ca4aac63341df926609dc48d8999031a216c3df87230e7a336c06e8d170d2107660b0898d12de00044d58d6f21f907060598a1a830f3b6c62481a12275060e1eb849b091105f60338011063a0004088c8f91b8e398a040c9f71702209c27b9008802305840338001109625bc0088081022204ce813834d0f3104460b080670a9628dc09985db00020a2432b834d0cfe28248cf408182c2019c000896f109625b428187b28083045465e85c8802300044b7816100ce2c2440b87490002212c008400180820204000802f02220104040817c827b025c157411180820204000802f00820204088800102c2038424e81250102454c0338693005202a4758830d15f220742ed86cd046102060008a370102010409280010d521bb40e7816100ce04f4229844d001a049c0c187bf030e070419e8bff1e7a2c3453841c18002058407086a9027a114c040844d001a049c3258183030e1d2426a862f0c9e0adc24e804101523ef413f843304fe0abc05c832908d1061e0c18749024a0004070849d0d52073c37680410cae0e4c19e901b030e208c5398473213d061e00081611f7a019c54a8a690152049400086a90dda058403381870be208e411f88511235061e1c9855f0306000409286a90dda18442d187e50be61d2405490bb0a06420a0c1c1250002038424e86a9039e205c155827303b104f6040812500021aa40e7804100ff060c03f84d509fe04f47c64183801a13449404081824a000435480e1093a073c0b0806700fa02042e885fb03b22044525867d097a28cc31592808103049400080e1093a1aa40e7804102c2019c03e8081018a0ebc2348a9b097a099a0bec00102c2019c32b8df523650496020844b00010446482847312c101060708657000205840208a37022204942a4849d02fa3f2432d8bbb0b020dbc812417d8002058403386570082152451b858b022212748ae817d024a0d344088a4b102e1cf433f85db12020c748da417d979e05f44088a4b1a7e19fa0becfc90cb63e042c0836e82232a74187404180023b1c32b8001004a038424e816100823a4c584831d102e1cf48ae91b51b2902be0e081c304aa095c5ea40418cae000401281611d26019c0208323000205840338657004a038424e839106a5010613b89a700f224144ce891f031a140c53c8e96804b058454e8ec7061d00060008041004a16d203ad153005301440be4025804a0384000802900ea454c235895b08d6257442380ae80eb01d40148041004a195c0c185590221060e028817d00ee06746da805b1e9a3f420bec077040e45cc2bc82570385040605188c280eb00a4000918b008200cc014800101c2161403a90d912b901d600084a501c2393c40b879502262e0401480251c923d54057895b22a62442014c02500ea2a7400080e1098612fc02084a50052197c40b881d0f2a2e04366811302022e442a4803b111e0f2c1d0838f006643340be890102b23eda0bec585094a44a41ed850b19361504141835a8203000425280e10052197c40b87950226009403a8a9d0201044e00c801508c50406252865f103a1b3440c8bd109d2139c0808fab03062462080c59517e60972014c02500ea12f454e8001005203840208657061a02a40808113170a20645e884e702fa3492089c029004a010403a84bd061a02a41828101153a000432b8919058212f40808999153a24640d98fab08de139c47f817d05ca0a6c311817f2241040654e8b910a9200ec1e583ad0b9e01da03ac00108de0004080807508d623da03ac101004a00040708837120202bc47f915311e201d444783b10a92044c2c0858506de240a089c1b304d612943048fcb102e206440e81df0e462f4436681d311922c542b980368203009403a80010082038432b8e99022611ac0c38b850b2a205c40c87bf17a204040f6915d02fa2d6c12ec0af123505f62e8817d006507b605790fc830f044c01282e5039e01d4014804101c200044ad915d030e0c1477b829b03520bf4180868b22be21847224187933224640d982c11f56215c17784a50cae197c7f688171032204440e817d0f2a1c8c5e887650d9a17440e9848d0c3a39c401b927b0da1044e0128e9905ca01d400080e1094a454c5c88077033a0a6c182846b0cbe331440b881117021d947ea848900a20f4471f40af8a06) (ReplayFast.packedGroup 6 0x1304497811b04ee0d3415c8b670c1a3c9c0ee8c1e8797004c10383110cde1a5c0338e3f07a245ac74a82d322b6208c3c2849101c640ec7fb43c9881e10042bd43c5925233f448643c394ce27ea19fc123067d0e96008892a872316d44b9438f83be24aa1bfc00100862634237890100560b4c4d3899921fa3c248ae891a86df09e4077876721ad0d8600a801705290bf677082fc86b70f946fc836686371e9c15c837b04c60c6444e42df8152253a16bc067137d0a661ed83d71141099e70a92b2846717648b0422586360a3a09ec3c301b1026e04d813c84272a5413f8213000a1aea086c69904cd03ee34c827281c317e434c82990d1d036e13e869e811315943d44013802625a2010c35b1d11004e07089850026043200ec077040e45aa009c0e1130a0084009892d003a250c04482d10c8e20044ed8803159a29cc308823301f623ec11289871ff239e45c68981014605fc16b869514ce030c0ae80db214201da16bc969002624b4070898505a200843238803159a08cc308801d128620044ed8089044a261c73c80a7171a09dc4bf880b0d9a0d0475588b9138908964628ef11c1e3c4c1a08a131f9e2c6a07dc0e1130a11d44b44089931200841b0897e802703844c2802105be245416d8647101220044fb89db12fe004c4c4834d0449004e04482df01c2261448a82db0042191c40489f712fe3d544c080af06de261c009852512f90226070898512d20b7c48a82db0042191c40586cd10122f444018ac909c2250c04482d71be2261c18280fa86df03844c2896905be245416d80210c8e202c366880917a2200c56484e1065a03ee34d833301f625f2044c94301c2261416d80210c8e202c3668801149609ac2708989259a02243cf837885bf00844bf836f05be0ccc1b0898885bf25f416f894312fe140c070898517ca0bee13f8e1285bf25fc281836f01c226144b4832d05be200c564819f05360b8417d419f82fe067c28f8a6b165d0dbe010898706de004c4be436f81c226144b4836f12ae153476882fa86df03844c2847112d10a8e05182a2862b0e4c70641e788aa4a02010c983062a24b4070898512d211c44ab845505be200c5399141130e079c4c480210d42499c5f8894283cf25a4070898508e2255c23a88fb05be202c366880113b6292c16284e1069a2a944bf8e67111a1e7c09b8379012239cc12d891503560b840f34315930600744a183151bca261a18ac01d128603844c28983109e008418a897e86db1c440c94369874a14f21b0c0e1130a0b141a9c34d149d08fe31b84f50c7108ce2698989069a12f454782de83770d046e741859982389405d835a81eb167c25740c98a06194c4404021842a2622009c0e1130a0b144278595019225fc009864713de2f444fb81b70502200c40088eb144630bc53989db030a0ab41a583c101ea008471940f586420db425783ef0c4903260708e5b130902361a585e2802703844c28be510062b2416289c9002632248384013909e03844c28be5100629cc2ca89d30cba0c7c16289c9021e20245e8880113b603246278ac9095e1c5c0098a23011a06ec156836d0696187411f8624811b03844c28be510122f442ca8b5b17e6105c04640c981c226145f2880314e62b2416285950c82272432e851f021e1824064408d81c226145f2880113b6292c4048bd110061f4c5398ac9109e1b7c1628595011a0c8418f823301ea39ac1a68aa50cb60bac1a986410a3e41c437c80c886a70b14156835f10420ca670e85e085d73a1414082ac846716545dd8e59115e14142ec83f509521c9c3be83dd0ade05a40fa40f5858a27241628be5011a0c7c190831d1002276c4048bd110062b242ca80f50c820a0428f90710027004c3f640f58b2a313c2fb87f10fbe1f941a584af0e360ab40ea8e850375032607089850c8e200c564821d0b2a213c320816b0506272428e87ef20e20baa046c80314e6308200ec343060e03844c282d106c2202c366837504f2200c566828f020a0074663837301062c443a8884f05e22dc40b48129013208cc51780f50e0a1c1c38985170aca064c21d85d701190076183827901c22614168835306860d8440188011016095c56689db0d9a2c441478c011686020c1b9801d0392025c064832886c303845be898486b301543e0435381c2261416886471bda202a194c0c104da1cd437f43238a1e1a7a18ac8a507450c3e1c6851900461cea17dc47511f50b7e0708be513090b5e18680e1130a0b6c0098bb2858f44942fa8b5900022d5212ec4a104b90ace53987851cc90aa63b386b285330d8c1b0800d0bfe16ac501842d0af60bec3384273990a30545d542679cee2f4c1968b4b249619b416b8f7d05c206a212ec7a3102e1ee2122c1b906920ab2010c24501c200844c2425790161b3440089db069649041ba424581c226140098969095a12ac42785810cb216742ca84db0e26191c4018acd0489095630a812d078109164be891501c22614238845f12ae15346a4892d24560a3a096c373025a0dea121ce710a76136c0b3885c8483217426d42318bc20a0c37e80c081230b6c0d98aaa8027090c16d826b0c8e202c366825510122f440ea8a7b002631141228daf19c22d6c25786590e160dec096815b04ae1e2c0488415048208c4223425785b609ac323880b0d9a20245e88255048a)) (q (ReplayFast.packedGroup 6 0x1d7c3ae87610e4629cc5e88b6314fa07540b381950e2a004c25184dc807b010c00089130cae009431e88f905b20014054830d02c2019c1a3884b146e25bc4b680132186024c0d990810e9217bc409875f104a167c08a825e805f176c666402982f2082a008c52303e90016002802f00520b4c015800119d2019c008863e80530044017800500520584021806722ea00047f84029800a00cc008802f007a016c000802b00f60ba4326864f0d2e00a202dc97312de244c4b6880d10f500f60098011000a01e402d802b000225c44b78913007a25aa02dc079000a00cc008802f00f64074008800500f61934017807900662ffc014869703b20a7c32783051db60adc1f3805b121a440c43d893080b709dc53186ef0c8620ec48e891913de27dc3eb87431196160c8a1828f185e27a41c084508053004c008802f00f600145ff8067084e13048104011805e00a402d81610086004432b892b1a6a455a02dc029005e25b44b7800512e2212c009896b00d600cc4b9880d00b60ec454e892b04ee06fa02dc00512e62034019896b0026255402d892b21b201ec015406b805e00141698ce90056019c1c98e7e80b709dc0028bff006625cc814880d0c361d9c3f54029800a00bc5ff80010056010c169807b006600a449a898f135e09dc2378c0912061fa48ae8cdf00a311ac4674029800200ac00282d3006601ec017802906fe24ca014c0010056010c01780290cf21a5c1ad4029800200ac00282d3006601ec5ff806700a2155401482771812208c58b4029800200ac021807b005224ba028cbff069a0fa48e39046805f004c002805b005e05840218067000228dc4b8896f1e5a244c4b990df01021a0a017c051005e0d9a02dc051005e001432281d722a600ac000897112de24ac4aa8011063a495c4b581110cbe0b5c40c8ce917a21f344b94051805e001402881d722a600ac00089711e5a24ac008827702fa0c7492b8ce912e61614578405198de0adc0178013000a0ba403d80250056495c000884b12e225bc489896b007a25cc674806721be03f46e38c2d11d2164c5d1882305020a0c19087850532122201ecc3f175a3d52017c051005e00f473e806b005601ec03a85c508160ed43374051805e39f400286451722033c0159257024a212c4b8896f122624ac13b82011f1e0b5c6748972805f39f40b08a3700e600ba01ece7d000a191401e805b22da01d40159257000201ac42589131256014413b82010b9633a416b4075a2da39f403a80cf05a601e4002803300260bbc322808b12de2634499849503b2019c07bc4c10235033e16980979ade06ba045c64d01160f1467e82771c22257a045c1b304d60b043f587231702074c29f83b91fa901d61698079000a00cc8b68e7d0026191448e891b121a245c28582770e7630243f3882316f20b5c34b8d6f19a216046a8403d9cfa001403a82d300f629dc03b852f0a5202dc0bc817f0a920bf401e83051bde0adc045891d1236243428582771af5022e03c8005006609ac045893303b207e4033408b836628340e686410e3e022c56689e080ff25bc79689131c9a255203ace7d000a00ac92b800112e225bc489806b1722014449585bf1f1e01e2035ce7d000225bc813891312aa00044b7896b000a3cb44b8894b19d2019c6e386c680a300042a48b9118de14c449582b7029d00a6000802b00f6004c1778645092a130423780cf141223ca002c06b00a200a4002804300020e92028c06b00a200140218001192a0e92035c00500860004575816100d6455c00886a90dda24aa035c005008600044b7800500860004489896d02c2019c57591110d520044763892b0126073c2e88145067a0cac2d684530f1e18ec03f82470791001607b802b000225bc04b8305000a03dc015800100d633a44b9896b002601d44b6843102fe07da04bc00501ee00ac000806b19d225cc4b5801324ae197c40c8bd100ea25bc4b68595086205fc04b82b70582465c14d891322ba0cac4aa8b3f0ba20b2204bc0f700560004002806b00ea25b44b7801324ae197c40c8bd119d225cc40b8b810b2a22ec3df88eb12d610c490f884b012e0a04141815906960a942f08adb06fa008a0acc65f103a1b3469b805702a6055c1c585e2812f03dc015800124ae197c40b800500ea25b42818766800b03dc015800100d633a44b9896b1096004c92b82ef0c8a24ac13b8b09063a0ae48f788171032204440d881d14161d245e887650f6e1b344b7824503ba081c1a08159097a12fc34a85e10bc617443898703057600143b3848f02da0e0c34f40058e920ae413b8005012e1d9c7448503036639c40c9415984060c441128c7102b2110c21f831a844b0894058431181fe1232112c6f10de617243cd83c1087e11fc27783711b39081e49582b9232a22d404d8c6901623ae406041dda4820d2c69b406b81ee00ac00092570026019c6e38aa5104629cc584892b0cbe0c140ee82071a6a01ac0a242079e4a00a20eec02b00022c24495896b0d5a25cc0e78b8511f225b423c8d2712a9046e00980cf84ee0ae455291e720422e1c4128823019e05cc39e8785091a122404e813107061a7c38282bb044a03ca07bc077040e046c4f589d918564a7408b80f70e7e1a5c1e184028237081c03d82d3002610bc1888e3f1d2a45ac3378b6907fa174434b80670796) (q (ReplayFast.packedGroup 6 0x19c46e68c75080215da01dc001058a48f201ac6a116fd00ce2fc80030bf216a42bb802f229a1a540198b69218100ce2fc86950b523d6c017ce9500ed00ae0008b54804b481416a86010019007e0008867129e26c407880ed0531001613f8d7c8003007c01280050152000401587ac800300042a581d71412016a015c00100a200f400f80051a1e00ec0178025015200d401586970b6e010c0198581072218cc6a883071fb21fd43f44001807a00ec032800100ce15643ac406780020194033803d00f5000600280a9003e00bc012802b24ae00047e38501068624ac40b881d057247bc3a486cd1a36081a033c6971bf101960028013007a007c687802f00ce1304552882501fa1d9a028c03d180a00ba01ec051007a004c00f806500561a5c693864f05d2004c032802b003e1a5c0218581230a00140548d0f007633fc0ec806d121a327c399406d860e329441d89131232140c4f8811118121b841c687530fd61d1c3e488bb0e55019600280a9068600ec00f802f0002125c4b9892b106a244a028c005015200f40098679003e343c01783e5005600047e38497148a205c40e873d0e921b341a1892b05720a3c0ee8206807b00147de8025003e02a43d6915d007a0b1c5298d1e807b00ec0028025003e3cbc0338fbd1a1e00bc00984c1108220ac3668a990bb6140c5cf403b85a600ac000801f005e009400280a90c8a24ac92b8a7d0026205c39e803b05ae016c34e82d30056000400280a9052e195485f896c807713046ad401f803e00ec8d3803c8077007c01d82e518de073c03a8bff005e0014054801300a20004015869700ce130412440518026007c172803b22ba31bc0e78075006601e401780050152199440689130d2e019c26087fe8077007c74c803b00ea007c03c8005015201b401d80750066007c03c802f08d601fa01dc54b003e01e40178065088a01d4009803b00660014054808100ce01445d340818102007a032c02f00ea007c03c80130076020403a8bff0026009400280a900ce4a5c124403b806600ac79f800121b2255200fc07b153a007c169805a803f007c04b8064803f01d401780050152007c4cc890106860b0c54e891b00760b4c015868912fd00ee4d28033134e2f7c8c3401f953a004c00f807517fe0014054827f0c861d3439d87bb0ece1fac000802b05a600cc01d90cf21a642ec46585830c36309c28e401f953a0014054827f00ea0ec401780d51076246448e801f0066247c2c181be803f0b4c00f80ce81ab00140548343111e0014054827f00ea00bc4f687470e9629cc4fb80d514de00aa06acbff05a600cc3414075805e0014054807500b60b4c08d812501aa25bc47c897306862a744898f8b21850356092811b00ea016c06a8005015200bc2378a9d120223fc1a188f10a0613ca092c11b00ea0adc60f888e823701d403d41118e921d9c28190ba80b700ac02d8001232d0356002854905e9033e0028fbd004a019c01580a904fe223c01780130982275455285a507a50196032801280eb01d41728025000a033c6d98c6f22ba01e40e786970056495c000896d0b2a489a067c0750abe020400280a9002600bc012802b24ae00044b7884b12aa0c3453e88171032204440d87bf17a21d3c3db8e99006a15448a98079205225b44588a93174a34942ca8b03166a17442ee8b3d0712033c27784bd09861a542f187a706821ca40768175050d033e0ab88d080eb00bc01280050152019c00984c101aa033c0a58c9500ce2e44017800501520b4c03c811112de176c03a4111800a00bc03380cf1722052c64a82d30026130442088250e9211ac80d40cf800a02a4033802f019e457400984c1049203f6458846b21fa140c4ad40d58056495c6ad40cf800a02a4033802505ca00bc0e7803d0d5a3ef403c827f0026130455288230ea21e1406789d901fa125424483d101aa15f207ec68512dd03560f581a916460bc2067c0b3066901ee7c3802e80eb25cc4aa87e112250146028880c80d715b44fa856a80cb00ac0178497111e009400280a902f60f4c0a08a7c80b700ac0008025000a02a41a185f4805f0014012921900d6245c02d899104d600bc16c905d0e961d2453d875f00ca03541bc405b804a0b4c02d406b805e031c012806b183e3772035c02f018e0094035802b00ea19e41f2836680eb00bc06382e3000a0094035802b0ff21ce41698991254a019a017c02f00ea0b4c01288fd000a02a46fc81d7131a1a5c4c580670a06342465889d6805f01d41698025000a02a448b807b212224bc18382cd005e1a5c0218581131a19345fd85b7131500be012807b125e245c03a82d308b600140548067005e2632045c75f104a041c1bc8a95022a16ba03dc075004a23f403d80818d2e073a03dc02511fa01d403d898d122e0b4c22d80050152019c2ed89d7104a342c74c407b804a01d4169845b131a23f40e7869721fd00be0178d9a80b7016c015407580d600aa039c74720b901ae012805b800225aa021c025000a2b1a01ac001004a0014054896b006a244a01ec2d3005600040128005015225ac489896f006b31147e640258086000401281df1256010c000865702c2189c8a99156804b010c000838f00860004489800501520c340b08067068e212c32b8289004a255431e88f905b200d401e8973028e09ac1388a6506e6) (ReplayFast.packedGroup 6 0xc0c16f8515035e16043ab832d04960a6c50e807d01f20c0431a802886572e045f6806c82df20e4036407d80fa00a4515409584960b5c036830301da163c2828767104a20e416b811b01da01b40008a3b098a131c2828c090f921d9c3ea831b069e178c394809503ea05bc59d40958bc61dfc2828a0f16320e0404a431b8236130451d430384960b5c18180ed0a0a0d1c7af806c862311ac054430385de07da0abc15702a6227217cc2f105f2219407785e28497025c28a81af058e1a6408d8581005611ac13980a906061a34347914d049618dc2a9807486071a6464282730c02453400680750ffa030c01c813f16922d2c06f80d902460b8405b42f5883a1b944708776850b1e1414283db09110a163c28c09091a0a1437242ed920a25cc0b3c30d02cd0b1e07680e10b06019a119c80d12e50786076858501c1059e16e879c8137026c17240a187521ddc3bd86b52272168a04dc1e10102080c3238803193e026c6878c088137028434d85b90135028610181e1010224c404d8003126e24ec00980a11391026e04081e10026080c04d893b07262e74050c49d1255026e040893303c2080c3238803126a004c3fa809b0d320284139892681430bbc687409b926a02044998931193e20fc49b88d72206191c1aa8b4f10062024400816715921f4c5e8823513b601141cb8a150d9e2d6c0c883db0e1e1c9c2e4861f03ea03bc1a28283013602fc05041e19266078411982c7040624ac49d8081124e004c174c49d17b10b1e1728927000624d42858bc1251a28642598c0b058e2432119c23303c10b8e3c28be90fea0a0c14c803c8467085417241e19266020441f893705d20b8c49d82f5060624d41018eb50a160bb432381e1173a0c8418f880310120fc43e98bd113ee13742b68233185e48e2181c2f5124e0b8c49d80810026080c323880314e624ac24e82ab173a0c142c082fd80ee00749568c2a85eb24dc171893b107e1b7c04042ed92760204623820317350b8e1718937126624bc17689350d3640c404082031a390bb634d84d9060a40c449385b110e208ac65288d912190ba6171892f0ba2235c174869b0b6221c46bb8a3c85d302041018647100629cc17489371266177c2ee85d1097a1a541a0880b0d9a2ac449d883f0026080c495849d0ff6196c2f1861520ed0ba646b85d105c624bc00984d31c1e24ec1748803056624aa174cbe501010ace24e82b285cf14a4297854d10790b9649782e399ee020216acaef05550b0616282c102490b4e13c912e848718741f98622808b011c0224017802e090a022c04510ed0b461a688a8801f0b8400742a794520a9a167c64111710b36258840885932f9404b42c78a8e485a08fc587023d0b0e00a8450849b101c12642bf802e20b200cc0190fdd0a9600b87ec853f00643de42979e760b5a149c2b91cf10a1e00b82ce84e30b14070425fa1460382123d0ab05bd089682b82de84473754076420f9de601b2105c93b05a20352103c16f145d00060008cb4840700049044201800223020fcc001196507de00082be83bf000444a41dd8002365a007c001001d076600084f083af000456141d58002279a0e7c001247d06fe000921a80a7000402941af8002377a0d4c001218d05f60008f2082f700048224179800240ba0b0c0011ecd056600089dc829f00047d7414b80023cd20a3c0011e5505160008afa8283000417641258002248208dc00113250446000886681fb000435740ed800226c2070c001136d035600089bc819f000435840a98002258a04bc00112e90206000893880ff0004483407b80021572036c0011351019e000899e80b700042ab40518002000c3088993137a25d416b84a5135201444a78f9b1ab60d1c1868a7d084217c427484c7102e204440e85c90e921d3c3668731057e431c1bb820f05e101460008975132626a400189bd0c22004c16b8b7900020b5c26082ef094a219c2af8825104629cc3c2865f1cea0a4c2468305063e395c28180e305fe12a43b386350e02027c079812706d500f6244848f026a38ba001c5f900a200bc00140358a0600ce13b89c4800718440198035007a000c03381c7002601b45f288031002202c5648a7313b61b3403c8ab900fe016c03d85a1128a486401f830d04fe0b1439b8373048a09b203fc035006600f4033801300da2f944018a7300f2140c7d4895080f700d4033801317ca200c539849714fa42aa03cc98d1356125c845406d9342251c4438bda80cf000401a803d0066267c0338001137a3204000894f14fa20444d485031181019e02885f9005d000e2fc8003000200f401a80330bf2453434a806700da4ab44ee925700ea2f6c855407580020b9a036c00100a200cc2fc83ad085610942ad857b0c72088c47240678bf2014403b8e95229a1a545e6819880a300040288581007a00d4019801300ce26f44cf89a900b6140c460881080cf2f944018a7306063d3a02dce0d18662512028c5ad006a00cc02882730c5a18c402d806588ee0eb4964405b8bf227cc54d4051800200cc4cf8afb000200f44de80130b0200d44c98c3310221d9464085ad0bf2326c139863104ee24e471080430d2a4ab40288575086e40644ba40518602038c24783d10afd010e8a6868b187500f62d58b4b0d32237c01e80e10bf2048c19b82271d8500f62d586990bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x46008813905ae03840df85b100da176c0dd82df068e275c41288230e7a1d440ff808104f20c1c17881eb0afa0e7413d41ff8272038416b806d0bb606ec16f89d710461d444128795068e06fc008911d00f6025c0d18d79070e0e740ff8c49092629ac23182a303ad07fe2d8857d03d60b7c18281f705e106ee09c801105ae06fc070806d0bb616c4129808103fe06ec412817b0cfd07fe81885b114d619ac0ff41bb8e7a16c418181bb04f735e40bf8b2684a70cb413d41bf827205ec09c8067012e06fc07082d70152044403682530102004c28185db0cfe209441387bf0f2a2e043b38bd1144a21d413e828b031a212423142538272019c036850301c20b5c2ed8097037e0044129867f104a07dc3b34253865a094c13dc75714d607fe0ff826684a7176c2c08aa311d5094652589db152a39ac08a832908cd04e609c903e83770e742bb82531fd238fc016802718b504e61a68be71ba604e460941b58d56111c12841398bb611c44ae4083822a004a008c223002240fc16b40118022020c2ea813905be275c41181f70369020e6e980e080230ae401480ed05ae038442f8011002606ec07682d710be038405480290105047e5c083b71731020e040809705ae0444101817b1b9e09dc4128823104e20ac52587f516ce1cf43a48be917a21b3408f8d170106313c5ad8e1d09b506ee19682d702f6373c4138bd116b6049491281d680230ae416b885f012e0384076802905de06fc03381dd115e2b243f49221037602044578ac90fd21eec3e88a4b13e209ec00841bb857203b4070806705ae217c0148097037e22bc3dd87d1142a07ac52581bb1c850ae6111903f1ba604e62ea889a80232d4c6e785d5172604e400842a18e8e17443a88eea853b020c167424382fe44ea06dc27b01b503be077914482db05b424280090d6a09ac3ed83c10c3a090c2d342919d5e263a142c05b078d090690f89f90489022604484ce843f0514810415584062932008c011142905461b9837502a20552106c343129908160318a67251507ce4cb8d21113505560aa87a683e3130c2f1408d8692023202ec01f0d4e07c47ac84bd1b51007e03685e50a16004c04b8a6b041a124c2af8029022208143b387530faa15ac80183db1bca0b7c1a3805d03e6132c00f420594d6170c353925114d60b7c13c8af7010107c6033855f0052142c0e789f080d7046c61682d6803f0b7c07680290ada07c42b5811100d60f6400f830b1a7a077a0e5c49d193507261ae85f103721e920d7cde31869069e10286050af106962ed806c82cb00e42a683ce81d7187c355405d868e1a1c411878503060a1202cc05d00b212ea014c01301d6025c01484e101da04442c0816501aa06bc16380e1034e0b5c0bd8dcf104a1e5404a80810eae124c53584b1034a3dcc0518463070e14ba04acdcf10561b344118be9104a1d2439e85870b1209dc15c8467163630246788d170586025425782910c3e1c2c14381c9017e02ec91841af81d6059406a8de5005104163ca810508c505960b282d70002059404b849d01d60bbc076806d05ae164c088817b1d0219fc19088230b221c04171416583c203ac10a802881d703b4075820302ca0b1c07085890b0e145416f8081060e0d0c04b811100da142c605909705a62c9439c80ad036e0904593416580260b7c0758081060e080c1a181f7012e03b4088858102ca01b428587f504020dbc1698767164a1f2439c80ad0ea606e40db8b2705e205fc10f8563035e163416184a90a720e9c2e441af95ca019a075c02901d606bc8a082c681d70b7c0768581039603ac573812483970b7c1a181f7005203b40f080e101aa0ccc16b8dcf104606d63fa806c82cb049416f80ed01d701b4066c50b181500a608d8097062200a4066801301da01b4285800b01c216242c3811b012e12540f080d500ce04442c087f50e761da43b387c90fd21e443b587d501d6118c0518165098612fc03b81b5012a02b404088051cd20e6c63a41b58762174c28587010eea17240da848f07b60a720dac4870ae20aea0b2c013092a0444244848d013203fc0b2829881d703b403680e10762142c3b4876b0e761ce424a85d300ce04441c384610396122424683db07b20e643b687730eea012c1d480e901d615042e481b5053d072e076806d01c2174c2738077100a3bb42978081024a0754311817f03960a4214ec3a9173108f614e82a103460502005c0ed00da142c11e82d70052019c2c0831b01aa1a649468bc1024612dc13982df1432302c092854700150c6e066831b010203b400980cd0052019c2c9811b012e01b428581110ed2302416a876b0e8e0c141908591066a48940154335812e12540888125058206cc84a82450696172422b86a28637004c04b80ed00da142c18e82d4847b033400980ed063601b2008c23d00210c0e182831d0cea0352066c02b012e19040148067023603b42c0846b01520c0c0fb82770102033406a81e10657151425c430385ae00a4033811b08d602a4000806d0c8203b40bd82771072020441281c517021a0c092424b84060714160416f8e0200f2066c32d0eae48945e0812501c203340598077096e102c40240cd84d603340bf92bd00d902562c48587095101f62608e030cf900a604a827701da092c0bd82d7010200a401582e1024a0cac412816e8053) (ReplayFast.packedGroup 6 0x7e407e801f0092046c02285b1041219bc040849300c20bbc07b801280c3007c00280fd008a16c43378a3d02460824024814b00c20cda022c04900da01ac04b80e1000a046c088801f0abe07e403380870026125433e8bdd104a208c413807d013e1efc3ca8b810f021e145e88ad915be118c2448cef008a05c404180ff070221ca043c049000a046c0fc84c1002501ae02480e1000a06940fc40618456236202ec5b10cde28f409185790aee089c503805e809300140fc8013009213042368c431fd5012600281f91a12226a00fc01f00da00a4070800503f2217c0768049104e2f4441188251702142c08d811102f6006c2858b3f119a2e640438c2f049d01260358012803f00140fc81f308da04e2008c279060e27fc5884005802201840bd801f012a450404082770406157c04b806700da140c6f282df060e004c3b386430dc20014656836f0ea61d0c0dc816105e22fe407880c102ea1cb437f401f80c20b5c00886a701da007c899806101da0b5c008806d00920b7c0fb87f510460172038c5eb0d75018600880612282025407389ad127a268c6f2895309be01c44924095a28216ac3538de5147a025450c842e81cf004400980612282080c2af86111bca3ef468780b504062aa205aca4b13b602245348ecb055a14dc29982a6812b1a9c46f81031e2d022652589db022a382c3734061802201247de801300c225e44da8953135a0b1413f80cd0a161cec3218925164a001439c8755036e01c428a9141127a0c1c58880ef11060b4c1788a6103de0db437d407192f20044353847112ce11d422a855312161d1401c800f079e0e7c579808880c3004405a80710b76004c02480610c8e200c4008095159a292c2a38a690a5641946768d8a812b3ef44018801012a292c4ed8641022a29a454a8ecb055a382c83286bf042605cc2f090cf0176144434f40b5809201841018bff0c8e02564018801149629a47d49064811328642e04071a282080a030d141002101266f2801180c2038416b8049002205ec03685db00e202041018277144204942a680890b6219fc89d81a1104a05fc1828c60811303b48918dce80e3018407082d700da176c0bd8049002201c42d8867f04a6209416f818b0e9206a42a6812480e30184036817b01c20b5c008804901da373c412882317021fd47aa81f702920492030c011009201840388fbd0316004c2a682c10c8e200c4008a4b13b645a48698a691082293c62184cb01122522038c0611f7a02540388d0f040605544da8ee3135902567de80b505822932038c011009201847de81c5007629344da89ad12a609fc77140618092004404a85b104a6039c44f83c30256018476d8331073601c407c8ff6812b004402480950406052416040958302061c04a89b5135a24f406dc64704ee1fd44014095833e3e440c38011009204e41a9854d09c2269442d8933069a09dc33f8b67104a209c0d5873d0e922f4458d84750172240401c844f1db6025406d81a18cea068429540dba06229dc06d815f004e036461b8634833f3e440c389af1d9e269c49b850b238e19fa0c3c011009205240c0d037136a26b44928b951e510526196854d038a068c11e910b15160c0431a8f23152e09d4856800d03c6052423483bf1dda315c298412b8b62153460b818681d7153412140e985be07140d4812481cf16c4945857914d60b9c8ea8c4881b729dc333815f01b213ec0518439156a21b43104049809205ec033809701c20b5c08880110762004c06d867f104a208c41387bf17021e145e8806d0a063f7c0e48adf15b230bc3b3801b1092011413b80830142132c244848d0f020e0407480eb0a39028628185c901421c3c1c6818081b7069416b4049858a0122041c4c908321222024c6470092020c4d189ad0a060bec4a940838092020c323880114963ef45348a4f0c8e200452589db10062524621827f06be022623a82128093036c4d189ad0a0625e4323880913ee0124341892510062b242818c0904ee11d449e890b065a067c911404981b6268c0088083135a25e400983b10c8e20244fb921f0a0621bc40586cd10061384604801b04ee0a0449e804906960224492826b012204ac1bc4089865a200c564819f01ce0a6a024c5dd10122f4440187850f262b241e0808900921ad424f838d091a03fc23140db8026004404183b109c2191c4008a4b01b6341c4cc40db8c8e20045258aa514d2191c4018ac915722a144008a4b1cd604542f087790bc6202c36689db159a176c621867b075606d449982770766036c68b8b1b08ce094436080bb0fc506d633d85db0c8e200c5648ab91002292c7358a85022a172440586cd036a246c13581070d5606ea0dac67b0bb62a143238801149639ac08a85e10e32178c38889db10062b2455881c708ea022c30a826905d6203c934408384e226ec0098647010620042648a4b1522269a041c0830c8e20045258ecf0cfd020e767899d12e6138432388091002202c4fb8a4b0d9a020c4d385f100de172439b8709036a11d40ff815b008e41e20ffc37917c20dd20dac091036602e456d8aa5074212f423440498b9206fc02481b4837f178c2e484af0d560e5447540db8f262b2460480db071a0e142908483191d06ee323880310122b243c98bd1252606d41ca849b045a487423141b58f1206d209cd1d91135)) (q (ReplayFast.packedGroup 6 0xa7203ac06b0042001c002869b09b22864016806b00e7182c002406b800e080c0108005013601940158477001616c40d3914d00ee3a5471f801d05fa299c21192ad07c60cbc19880c31fee0ffc92680b708d2058c0b2813c801709dc7c9806b08da002a035cee31319019601080050d3640c202ed14b0ad900b62d8805d10e2180c1138bca80430014003809b0026010c0168111012e046c24a8021000603ec07681dd05be343c1a1830700c60126154875d09d22c4a010c11b012e11ac237806701c2019403685030136080c13b802114f2345a010c04904ee09043f487c90f621d1c0098495022201ac35e8021097e177445d84ef15ba188c014837107420abc05c8199255611a2035c2770f921ec43ae8747092a130c0a9834b162a13bc15786170c3204c405f8add0a3613941c087bb0eca122a010c495037e1af42f185c90bc21f0c3df84af0d561bf452b83950dd6118c1ea80a714c20082032c06d0136140c781406380da09dc3fa4049a2862944024402d800e010c1018005013609dc016846d191a262a016cbe5013609dc0168802809b17846f18323181101260c78319164d010e002869b0086134c7788ad5118e0f0c03b813f059a3c5c27e83e314d601347cf4043800a1a6c02184d31de22b545a28435116e0d945e6813f08d213fc22a83ae8087001434d8de51de22b540478ec9255a01dc21489e324a2499c0af8a6b009a03e40fd402d91623022005c97101b625ba003c0050512012404b80070a2a0ccc015811b018e11ac05481c5024a01b412581b30016000c2d880e100d609ac16f80e9105e1d2c1848c0b14f6143c5b181cd006e065438886d2801701240028007066600ac04b811b08d602a403681c5024a06cc01480ed019a0b7c04380e110660752003c04900ce0014009809702220a24005855f000601cc070811b092a11ac0368503005a0b7c0fb834318161cec3b486ef0ece1eec3d7875b0ed627dc3a9921f0086165c2cc8063185e2b7417a8007074e0e0405084c30911018e2ee86150c26055c277837710ca0192021c5030ece1d4c37789f70e761f9c3dd89f10a3e22ec1ca82f902ea08440b490a6805b012404b8005001601cc08d846b015200ac001832d00c6299c4f280431d7e01dc006929d142e0eb407c811708460cec85482848017012403380050026025c01480ed03ba002c16f81f700ea08043b486ef18061f9c3b587d7015201f4015811b00720b8424a802d0d3239dc61c809d096d00b60368067022203842e98a150c36139c22c400b809201b4076802900ce025c002832d001600ac08d8087011e11ac07080a90ba621ec092803905c20a6c08c81970059002e34d91412562002a047cf1313e5019625f81f080b737f40364049800a0124039802b08ee016c0e285b100d6091c1a1827f01822f9423682f71001016e002804900e60b1423b802b17ca200440589db0d9a016c123834304fe2d0c05c806520ba11b4060406585c200e406f814d00ee3b9c1ba405b800a0124039802b00060cb40318a6713ca010c75f8077001a4a7450b83e1040a181c2118f5700b60192039c69b199d0126002808f066600ac23b81c5013e091c1a1827f018211b40248072818325bc7c48912813f00141998477005607147c98087012a11b44c689171322142c4498a58812b25bc4898f2d10fe2962047c07d058a0254123834304fe023c23682911315023e23b83b11f2600ac002801312de023c7c48699122639dc59b82e1007230e402f809d8816096204ac07d08ee0ec47c9802b00260cb40438be51006202456489f7011e11b44c5898d1ed219a451182e11061023e5f2880315922ae440489f717a21f4c3c2896b12da25bc119897311d608d443f808e810f0434002407d800a1a6c8a08ef115aa4ac40058435116d01ae19682fc8093263c4c68e8f1289011618785e080171fdc34d832d0ce629ac1148edd1c85001600980050092080c005811102360b5c04b8081098212545bc827708de479c810882311ba05cc3c28489091a0e0c04e81310d6e007e37f80c0801700145b080490406002c0228013003e16ac002847705ca15141a6827700d611b44c68f8900c2245a035c27712d625bc46e902700c32dbc03b404980160114009801f0b56001456782090092046c16b8097098212545bc88230f0a12241e8857d112e066c292818a8093012400f800b008a00141779035031501260058045003e16ac0028477048e3b046c48266808b004c00f800b000a0124022806102360b5c03384c1028a0922030d02b16c20b142af861104fe2f9405a88008093012408d82d700ce0204260821e80932d845f182030abe1844260898b125e09dc5f2834d10062004604850301110116009800b000a011408d82d7012e0b7c260849516f20cb40fe8822808b00145b08be3000a2d841448013000a130426484cb10a625ac4c582c5069a263428186470392200c400880b0bc61784564801b1812276c36687110dfa008c1c6847b11d614840608e011d5a39ca005c01f000a011408d8097001603b4235806d0a16004c002811b012e125416b84c10222007c308817b0d020924810882310520b7c04087850fa6006c5f487b7065a060c246848901c60f6c1ec83010d6a07ac22485ed0ad901160028b61008a11b486f889a808b00140f9401f800a) (q (ReplayFast.packedGroup 6 0xce42583a28023004c308801101aa044404082d700da0b7c13c805506261d1c3ae882313ae0d1c43e85f106e6015c0208731035209b2008c011017e03bc49e40118022049c0098033009a03a407180cd01ea09e4323880310022b343a88de314962c44032812b216232f40b480f1117901360198013000e1454308804d107e055c499404d86b200ce05689271086191c5588fbd0435004604e84e10022020416b806d05be00cc04b40118026013405f80e3019a02b4323880310022b343a88a4b216232f400881150a450136026849318e505662a28abe809b004c00385150c22013441f893d01c624cc4938157868e191c5ec88031002202c73d84a1024729cc52586cd02ae3832026c04d017e03be1ac8952809b004c0ac80e9019a02b407a82790c8e200c40087511496048c0778cbd216203c4026415982b200720b0c47d01bd056604e84550026058449e80e3124e24ac7e3849d068e356c0ac8d3682c3004c0b080bf12a60ba44bc4161800e0274009816102c609e42a28455019a03d41838aa121260dd412d814d09f612f451d80e70b5217ec11f416380260d640b0c0ad0a4e25020acc4bd1be500ce06a805510461d741898279022200cc3d0834713ae35141ba8a950be216ba0abce01107222420aac04301b903fe09c80fe813b0274028c0d505ae046c04b84a500a204d6014800102f628c204ecb61013a2634497885305a2030204ec46d1256037418e809c80b304d42444053918e279495692ab00a50016002805882a7001425d414b800a46f2028c00500a101e600280788293001425a4147800a0cfa0a2c0051741050e0028d94827b00140ec4139800a0ce2098c005207104b60028fb080a70014029412b800a47e2091c00523fd04660029016822f00148ab410d800a4292081c005213d03fe002817c81fb001468640fb800a3db207cc0051e7d03de002815881eb00147cb40eb800a051a074c00510d5039e00289b281ab001406a40e3800a24ea067c005019d037e002890881bb00144bb40db800a26e2066c005135503060028994817f00144e040b9800a259205bc005134102c60028922815b00144a840a18b4203d204fc12d047102760f68bb2802300147cb88390021023e2cf84a71739021e3238801149620244fb8e83100638a42818ac914e601f440586cd010e1e7c1a88e7b028607fa043c5030ca63a0c064806f06421cdc11b8bb280fb168432e821d0a3d01d63238801149620244fb880300ea0c5c546407594e60eec2818653110201ce1ab884480d7191c4008a4b008212a41908a8c80cb09e452e4011800a25447cb801080c7166c2508b9c80930d3410d4047808e062413280dd052a0dec13e815b1d8a02c2003c0070092019c070800501aa025c009806d0a061654040800500c60352024c005000e0124495896d12ee3c544b94049800a01244d08f4b04062bd45d94049800e0124009809b0406191c4018a7301ca001432388011356140c5b64049800a3a4c1018647100620244008ab1159227dc5258ab900923c54539845d1376269c71485030ca61c92024c203000a191c4018801149608bc4e089ab06aa19fc2818cb8800f001402480d5012e001c040805100520774009806384ee072a024c203000a001c031896b125625b44bb804912f2004c001849705690126002897712d6212c4b78647100620244008a7313ee292c4ed845d18a639540244063800a001c69d846d132a0c743ce8012800f080c003806700da140c04b808104ee001404080d502f2018c53c828e80c7117c0274035895621a2019c325095a02b471b401d86b20892003c007116200cc495400b864a35845d94007800a0074009800317fe001c4d0839323ba072a003c01d00062ffc350809b000e010c1c982730406343c11289f1062611841694007800a007400180070726004c24e845517fe1a8404d847509a609cc6d484ff00b21734005815d217a00960128eff0019002e00588f4800f001422a801d0d42000c04d89b3006a134c1398da909fe254408e827908ea12ec00389090816248c01c8258806b0014105401d806a268c00e80051342215c10180618c8e2ac41d14043800a3f9a01ac01d0086080c030803513590186101864710062ac45648ab9074501263078880808700144d585030067080c019402d9e06200a010c00520dd00760028931127a24cc49d883f0406191c0e48803100229cc7148a4b00260aac72982211cea0104254400b8626425c87b4007831a14145bd400580860084002800b17824a340918007096e03ec50c400b80420014003809b0016025c070802d023611ac054801d05be0c1c02485b100da3294092805d8a9a0182024c343060e004c04b811b092a09dc08880ed00da018c2858048803b025c08d846b0152001401580070406008404d801305de01742d881a7229a01dc00e82fd255a003419783311fee030c92680b702c611a42a6813c80bb01b413b8097022200a407680630a16174c3a3873b0dde017412287390fae345c4f4806506320844593406587ae115c254834b0e4e08ec156402d8042001c002869b09b2019450c802d00ca01ca005c00704060084002809b00d6343c03a8477048e0d0c183800b00fa11b406080eb155901f6183834312d62f944c68a5f155a200c400880b1dae029c56689db0d9a) (ReplayFast.packedGroup 6 0x467de8013001a00c40088007061a184428a855f159e0074042891304fe0aac05a88108063001c0068031159e419444d40118c8e0d1c4018801101600445398a4b0d9a383453e8cbd107201cc8588e0107f21b6200ec347061a200c405801114e61b341558e0d14fa212c00e40318026210c4a08c3d093a00c2019c86f12a61b7c4dd402d9f7a003428a8a4f129a218c527864717b2200c400880b002229cc52586cd1c1a20e400ece0107f22242008c3471cf500360408fbd001a26644d1894710ae00ca006c0811f7a00344d6897912a6140c186827f05aa191c4018801101639ec5648a730ea2006c4ed86cd00fa2ca417882f3040e320a006c0811f7a0034008885b00590046040800d0c8e200c4048801159229cc4fb8a4b13b62ae41dd8011003a01d2006cfbd1292210c0068647210202444018809100239ec4fb8a4b1c560322040c0cd015a02dc281827f138901d61ab827f1496276c4558e0b152a0d7c266403392da293c3238bd9100620044058e7b0956048a016c96f061a191c5ec88031002202c73d84ab14e6292c36683bb1156275c6a2867706e5005e086846d022d00460398075197a3e9413f8357172e084c6f18184801b052c4a4884312a6251c308808680170a24003c00d0016004c04d820300220354088817901c201b413b8007012e1454072849d05aa205c40c881d23de282c286850f0e922f4436680a70c3e1ad438780170a1e00cc0c982cf005a1192019ceab1ce200b62ee808c802f166c2ce82c28023002c10180070022033400680db01ba026c5be802d01a6145413b8ee31006378c6048017060e02b418282fc802f143c5be880917a209dc0748aad04ae297c05386b502da0f0491d40118406002c04d8013063a00cc005809b063a080c0038515002600445be80631766200c4048801101612742518a73159a2f444fb89db0d9a212c6e189d3171a0a4c13b80ab002e378c15f81b3042d0046005809b063a080c0084017850e005a030c5d30b0a400c89a8c2f03e900b640489f7019a002c04d800d028a04c40968535005900ce3ce896e8023004c006879d12e5002e008800d0406001c28a8033017e24f44d689bb10de2df418e827710062024400880b04ae2ecc556800b14e62f444fb89db0d9a370c4e982450b3602ac26d84af185e1c4c2f18193036606f467040338102080c019809d0182216c03040c184060d4a040c203006602740068863153e0202055cf7104aa04242574033801a04e4019409d801a24cc5e78a4f126d02060068ecf043501c64c7858513210196619865b093a25aa02aca8500c62272027c1b7185e0ac405e83c080670334013ca4f01b50036101800c803b29cc6e58c4b019100360068003003a03b4036850b01aa05e404d827700260b5404b401d801a026c00e80330d4209cc056830704ee000c07384d3000e033428580dd212e0b4c2388739015602e414680df0a8a36a4788817f000a057c013401d801a00cc35084d3003a075c024c45503ce28e409f8ed2803b003401986a104e63f1c269809b000e343c00e85451b523c44249800502be282c0bf8026808f125c4b54033804200cc107898c806700340018f930a16003404d827700260c7416a896b092e013a013c5bf18be017a010c0dd08da030200ac50b04010036006801181020b5c036811105a20352006c01300660034846800d00260554323880314e6039400a400d801a004404e800708aa151401090af0092011a010c09d000e151422a800d004e03fc06e80490041009e04e80070a8a11540068011004e015402380d680ab24ac0249052804f02740038013063a009c3ce8054808f151422a84d502ba030c27d8469000a051c0238a2b077e20f429640278a8a115418e864717661274013404989aa0574061803909f60014023c44f210e0362006c013001a00ce05f893d063a4a3c5d9400d801a423401980ff0c8e200c5668ab1063a0d840244033801a375c0068013013a00cc05c8647100620044058acd14961b34733811500821c243988161038e138430880c7027203740ff82771a2e056a019c01508e2211c1684015953e00ca006c01105de004c00a883f01c624cc495849d001a2434042803197662e744018801063e0c843c987851496399c65e811500d6178c1fb83ed0e062a0a006c09d000e00544958933001a362c49a90530a16004c04e80071256038c24e883f08aa1d140b28bcf07420e1c58b8f611d021d8c518882505060a0418f87d90d3e0a643744015813a001c0098015215e00c407f804700ab212c09940318062013601080dc806300c423a883705a100c600688f912e20c741a68a1f162d00362a284550b5205642fd826f0aee18e4006842b03b60f32013c84b100620044058a7314961b346288b0913a6399c0208493094216042c884a912e234c4137814d004e13ea00ac09d000e004c00a803110b603344b7891b093a0af2018c007013a004c00a80ff000e02740098015018e138401880478c8e127436288028063212c489831d010a2ecc4018801101612845668a4b0d9a399c08a804700d50056063854508aa1d141d6800d009a00544d2885b019a25bc1a6849d063a086c13b80311a6e3a043a480a7248201c200ac0150272039c41c82772245005602a849d05a200548f7405590960b42026c5a904dd)))) (q (q (ReplayFast.packedGroup 6 0xbc0164039803e374c2ca8dd8805f017c01c80771d2a180c53392ad02763fda016c01f235a007c00280f90b020d345f28801149619fc2e8802e804339ac02a4017803e033c0028017002600840fc8053012a11b400f80710059008616286471002292c00f834d0cfe310c2368d08802f005c0698476802f007c06780050026005c0298042802f005c00fc005003e0854010404781860242010c021003e001410a8046800f201400340df847a001a06ccacf000d035e912800681a7071400340c38382001a060c9c3000d02d60e880068167281400340ada23e001a005c00b0549029e0f28006813b45cc003409b8ede001a04ccb57000d02467b98006811f002c19340899c42001a042c0b3000d0206005819080f3067400340658346001a02fc2e1000d011e009800d058a2e742c08007008e0cac23b4047800a007c10a8021003e000c0098043872600b653a8064803f010c0aa8005003e00b402180b1017e021440489f7008e03ea021c043207e004c021801f005a145430882c50c8e20044ed8a4b101227dc01e884b122625544b7834d022a399c0d981ad13da19041418368805b001c170802c8087001c00f800505de07141628013008621bc4928979135a06cc24e808517662e74401880906421e144fb8047136a1fd479985910ac205ba025c15b025e04a42464047800e071405785248087001c00f81c5058a191c40089db1496004c28a8611018e00f4489807912dd00f600586471002292c401878514e61e4c55880c7000a0bbc24e81131ca60aac11081151cea0d3454a8807112209741fb83ed08c6389c04c8cc2803f00f405b8043008e02c432388011496200c05f80c702722a540098115019a399c28180910aca006c00f403d807a40fc01e82c50c8e202c3668801149620244fb880314e6012c270801301022ecc5ce82211bb22b2455c8dd7022a017a040c0c7093a128c250884b12da3a1c08a851709520d34552870d0cfe056c090403d8086001417783b100260b14040886f13460a5c4bc880310121274539878513ee36c45ce8e750b3e02844d688a30a2e1ddc2818707083a30241c0803c81030ec43088073858a031c323806b100620244008b9d159229ec4fb8a4b13b60e4c55c855f00e624644cc8079836604547338cbd069a38241188e7280e70b145d98221018e045419080a101921b4c1a6891b0dce00dc6de867e80d71274250884b122625b4162896f2102239c035404b80962d8202fc3210191012e02182c50c8e200c5648ab910161b3440089db149620244fb834d154a39ec54a804b00e611b4632898b1b22263473981371101012e323880315922ae440489f714e6244c4b6896b12de420404781b10df1010e02580dd0086001c002808100960b8401c855308aa318c03c81e9079e017c073833b081a0292040c0210097012c81f81c70c220b146ec864710062b246eb8ab9010d012e007804a80f302fc3a28139080a0332025cb61038e184402580738c2211b416288531316021c4c6404b838e212c4b682c5010e25ba008c01110c50096012802a809311d408b400f800e1d142a9800e800b0b14002404785b602c2019c11500a9009e24e86591ed500766e98585044500465249292801b12740234005800a01340028155000e001406680ad04fe191c07b8803038a302428180b6800b00340098647100629cc002849d21110016002800d2452374a006c013000a01240088033001a1534914849d1736001c900865a80230bb44a6400d802200342698013004e191c4018809101629cc5e886cd003a127423a8102803b00740098063002225bc42589411c1a0c341358bd91b8a02ac1bd849321ca338200ec005002625cc24e801c8093001c01981c5018e0ec40028515002601cc32388030f2629cc03c8dc5009212740898e1f055637248458305009609fc5028773014606ba024c04912dd01e600280730c8e202453d880314e625244218941121e39d470f8b650366086403ac4af117d01ce4d3894d041a414448f4033800a004c323880314e6432424e894112da21344b940319ea6191a008c011005500765ec894c802300840088477000e001400981c5048e191c4018a73219212740184005800a033400e80b1001a000c073850b181602b200ec033000a0034039801d029101ce003800500e607140aa40738066001400681550d4211542a980391a2a0f3c26b84f880670014010402791e2244c0b3890e800b003400280250056001601380050066375c009822505d201264ef89128067151c7868076806329bc4b5402d9e1e001a013c007000a00342a281c5004e115435084d324ce3c44126811d02a5009e0038005038a00460098647100629cc03c880113b6417423690c5048d0016006800300220014012c1d7003b134c3508048800b1f04006800300220e4c00e86a109a642f4002401d94e63834112400589a61a8400184551b523c4400285cd02ba0092008c0130726191c5ce8803092e29cc18a8944801b004406680bf01ea009c0038011017e003407b8acf01fa226a008c01100660044009802d10b6252400e89a6805b0044016401d8dba191a008c0070026003400889ad12a60c347de827f1f12249456789b50a160b544bc40118c22004c7de801112920c3413f896f093a0aac16a8af910221d3c0448569114d) (ReplayFast.packedGroup 6 0xf6c35a877708920ea42f481b90a81002e002800700da125c32d80151021000600280070026025c24e82d7026a002c00f80008017001416f8011000e001416b82df068e0c34000806d0b52036409282c103ee06a40d982a116cd00060028007001a01b4033850305ae000403f80130016049484088e705b2025c24e803500320d340d9800f095e12a42f18041017a05da00cccbd0bde20944118b810f0a020c29c400b800a004c000801700da184400281c700fe0bbc033850305ae025c01d817b0016132c26481c9000e003424e800f0bc201bc2f187370142072c7298023102e20741c687950d9a118c06881fe801f17f4003400b800e003424e8aa51d3e2094411882b0b42167c3ca876714e61e1400d86cd050200fc73a848d0e6e006428b84630e0e0344079806903fd0006002800d000e01b4033850305ae0084270800b024a42044738097006a004c24e82c102f6024c2e880010bde009c0e7800f0996178c2578e750642205c0828d36801f0014003800f05ad009e00280c70762009c26585e10f0e1202013c007001f2a94159882280170014010806d00ce0b5c0e380130016132c264800f000a001c04b80670a0602a40e781c90bc2178c38980271aea394a013c00d000e16840508e750642205c16a87bf05020204512400b800e001404b849d038e140c5528e9f104a208c2d0859f0f7e1d9c539801b050239d400580190a4100860028050802f0014003809705be0c3403680670a0607dc16a80128023001400382d7005200046db400d800a0442003c0d5000b001c02680050022004c0068007002e00845f2880314e6009c18280df22160bfc1b192ad018a00ac92a81d6804f197c013865c8043001c0128010802f00140068007002e037c8858dea802f0044001800717ca202c366880314e600ec0068013000a0c1404482ab0cbe19741f385b312de212c4b984a30b3a136c055802d00ba075a008c0110042005c3238801149600c4683802e8063001c12f402d9226001c47c86471002276c40489f7204e2964617853f0a1a1a7c05d8d2a802f005c006802d0042191c4008a4b08ea001c4808b17120500b6002801f81b2007200bc0170c8e20045258979069a3dfa00bc007001a03640a081d70a8a02d2006c00d000e0132006c00d0026005c00382cb0c8e200c4048ac914e62f444fb8ab9003e2e74619849d12e623e44b6896f122622ec23e9232803f001c12f85950059003600f8013002e001c002800307260b2c5ce8215001900860039006803f004c00b8007059600845d98b9d0442191c4018ac915722004525880913ee0c84016802f003e401a017c007215d00b600386c8804301ac947401f822a032200bc007000a0bbc009801f072600ec00b803117ca2e7408788031012127425087d313ee212c4b9896f12e20c7c26e872f00c1005e00b80070049007e00b80130006007c24e800704be11d401d89c911fd007e00b80030026071c003884b11f225cc477896d116225bc85982dd00c627245a78803101220042518ac914e627dc4ed807d095e002c0b5804e802f001c00b80490285005e0e380070c2200ec5f2880315922ae400b800708ea242c47f80871201005e00388f912f225b44b782dd010d004601d8007800a0044003801f002e007407540178022001c06981548023001c00f82c50c8e2ac44018ac91002292c40586cd002202c401080db10122f445f981190ba2001c00f80db04d602dc16280c7000a004c01689e5019e134c34a8341019a205447583ef002d00b605f81391cd62de40454021800e0044058801f058a191c40586cd101227dc05b80db0b2e166400b8341019a140c09e8682802f001c00f80db04d603a400282ef1e16041c04740118022071c00f8007058a191c40586cd101227dc5e88801100602dc06d80e901ba033456485031176288c475873b00360e3414086b90d6a1c540468057010100462c0801f01f20b1432380130022001c00280dd08e200bc05c40119002292c5588007058a007c06d80c7017e04e47358b790cfe18540454007800a007c0088007002e0b145ce8013093a025400ec0af013a01da00bc0070022035c1828c5c800f0074008801f000e01ec0568076800f001400b80110b02004c00e8021058a2ecc18283b1005a134c75f8077038602cc03c8007200202148a4402d803e005c00980c7003a0b140108bb30c8e202453d802d10061e4c089880b0d9a1e1411084e10072166c19084db0a2e1b5438680370096098c01989ad16ca2492019c6471002292c0194039803e004428a803d137500b6110884b12e6244c4b783210b3601d45b24021858a005c270801f018e127425084a30cb2212c4b9891317ca1674135880b0a2e1b34386809e803b001400f80110b020194069852f073a01dc71f801c8023004c00b84e1003e004401682c50e82191c24e802110062024425897312da22c44b7826b159229cc5e88a7b13ee2fcc28e90271176074c1de8abc805b004c00881c70e82008600f849d0942128c425897312da0b24458896f058a200c4048801169e2b245398bd113ee276c03e88bb095e002c04682ea8023007c00980050b0203e4477849d00720ec401682c517660c14110801105fa46b2008c01f058a191c4018ac9002220045258073022a0c84010402d803e00e407c8581000a)) (q (ReplayFast.packedGroup 4 0x40038005001207840088001000e001400481e10b02002c04b80650a5e0e74009849d0afa07ac0528005000e0b7c0fb830d06862c1c53e400b800200140038003001a025c004851500da0ec400781e101da002c285812501a601fc01d8013093a072c32d82830502205c40c881d0f2a1f5c36686cf13d20f6c1eb86b5053e02342318eab02160542007c001000a001c004800f002300740a7400f800e0014004809700ca029c2a6805d01a60adc0608c6b0b0201fc1c38013093a196c40b87950e92118c05180cb01222d0c16f400b800e0004002800301da078402d4009801a0014003800300da019c2ca85030026005c1778097093a072c581865b05060a041c68395102e206440886b900122e045e887d7046a1d9439787831176077c00583df0ba64884030400b800e127402c8d7e8007000400280e08003001c002800100161a8413982df061a01b400180ed0a1600a432e82011021002e00280010236025c2358025000a0004009800301da00a408d800b001e02a42a2807700f216f4023400f800a001c0068001000600a403680670236025c471801301da125c32d88190fae1b3c40b8b810f7e2044308800f0986396489a80451165003e003800d0a16072c1418281092e196c40c87d70d9e206c3db88110eca205c5c08fcb0306) (q (ReplayFast.packedGroup 1 0x2c054809701da174c009849d0cb6098408f8816801f0014003800900ca003404b8013093a196c40b8795001e017c04c81010135003e00581d6801b) (ReplayFast.packedGroup 0 0x2001c00280090006003c0084003800a001c001800d00da)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h32 h44 h52 h58 h59 h61 h64 h91 h96 h105 h107 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3858,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1041,(R u70 Z1940 70),Z2841⟩,⟨⟨(R u71 Z313 71),Z3947,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 (R u27 Z1231 27) 57),(R u44 (R Z2248 u43 43) 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z641 6),(R Z4026 u115 115),(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1479 u89 89) u125 125),(R Z2487 u108 108),Z3441⟩,⟨⟨Z847,(R Z4135 u109 109),Z847,Z847⟩,(R u1 Z1653 1),Z2753,Z3665⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3881,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1077 6),(R u7 Z1978 7),(R Z2883 u64 64)⟩,⟨⟨(R Z391 u41 41),Z3969,(R Z391 u41 41),(R Z391 u41 41)⟩,(R (R Z1320 u89 89) u122 122),Z2337,Z3298⟩,⟨⟨(R u70 Z677 70),Z4045,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1497 32),(R (R Z2565 u52 52) u58 58),Z3510⟩,⟨⟨Z884,Z4151,Z884,Z884⟩,Z1746,Z2771,Z3735⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3908,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1127 7),Z2023,(R u57 Z2927 57)⟩,⟨⟨(R Z496 u43 43),Z3987,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u32 (R u27 Z1380 27) 32),Z2385,Z3327⟩,⟨⟨(R u71 Z721 71),(R Z4079 u106 106),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1534,(R Z2620 u59 59),Z3569⟩,⟨⟨(R (R Z948 u91 91) u115 115),Z4167,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1831,Z2793,Z3780⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3930,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1170,(R u44 Z2132 44),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z579 u108 108),Z4007,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1415,Z2435,Z3380⟩,⟨⟨(R Z786 u96 96),Z4109,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1575,Z2703,Z3617⟩,⟨Z998,Z1881,Z2814,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3862,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1051 u69 69),(R u70 Z1947 70),(R Z2854 u115 115)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3955,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1269,(R (R Z2297 u41 41) u61 61),Z3245⟩,⟨⟨(R u6 Z648 6),Z4030,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1483 32),(R u57 Z2497 57),Z3469⟩,⟨⟨Z856,(R Z4139 u109 109),Z856,Z856⟩,Z1696,Z2757,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1093 70),(R u71 Z1994 71),Z2890⟩,⟨⟨Z433,Z3973,Z433,Z433⟩,(R u27 Z1339 27),Z2345,Z3307⟩,⟨⟨(R u7 Z688 7),Z4051,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1512,(R (R Z2588 u113 113) u122 122),Z3519⟩,⟨⟨Z894,(R Z4155 u115 115),Z894,Z894⟩,(R Z1768 u43 43),Z2780,Z3754⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3916,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1142 71),Z2034,Z3096⟩,⟨⟨Z528,(R Z3993 u106 106),Z528,Z528⟩,(R u27 Z1384 27),Z2396,Z3335⟩,⟨⟨(R u71 Z729 71),(R Z4084 u115 115),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 (R u27 Z1539 27) 32),Z2687,Z3575⟩,⟨Z952,(R Z1847 u108 108),Z2802,Z3786⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3934,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u32 Z1178 32),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3199⟩,⟨⟨Z584,Z4011,Z584,Z584⟩,(R (R Z1422 u91 91) u96 96),(R u44 Z2442 44),Z3386⟩,⟨⟨(R u1 Z798 1),(R (R Z4114 u106 106) u109 109),(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1583 u91 91) u96 96),Z2713,Z3625⟩,⟨Z1003,(R u6 Z1909 6),Z2819,Z3827⟩⟩⟩,⟨⟨⟨⟨Z35,Z3873,Z35,Z35⟩,(R u6 Z1063 6),(R u7 Z1962 7),Z2859⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3961 u109 109),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1293 u58 58),(R (R Z2302 u41 41) u61 61),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4036,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,(R u57 Z2505 57),Z3489⟩,⟨⟨Z866,Z4143,Z866,Z866⟩,Z1705,Z2761,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3900,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1110,(R u71 Z2002 71),Z2899⟩,⟨⟨Z443,Z3977,Z443,Z443⟩,(R (R u27 Z1346 27) u59 59),Z2369,(R Z3316 u96 96)⟩,⟨⟨(R u7 Z697 7),Z4056,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1517,(R Z2593 u122 122),Z3545⟩,⟨⟨Z905,Z4159,Z905,Z905⟩,Z1799,Z2784,Z3759⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3922 u109 109),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1150 71),Z2049,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u44 Z540 44),Z3999,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u32 Z1388 32),(R u107 Z2413 107),Z3351⟩,⟨⟨(R u32 Z745 32),Z4088,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1544 32),Z2691,Z3591⟩,⟨(R Z975 u52 52),Z1852,Z2806,Z3801⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3938,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1202,(R u44 Z2237 44),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z599,Z4015,Z599,Z599⟩,(R Z1450 u61 61),Z2464,Z3412⟩,⟨⟨(R u1 Z806 1),(R Z4118 u106 106),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1595 32),(R Z2726 u61 61),Z3635⟩,⟨Z1019,(R u6 Z1920 6),Z2824,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3877,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1071 6),(R u7 Z1971 7),Z2875⟩,⟨⟨(R u1 Z373 1),Z3965,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1312,Z2333,Z3292⟩,⟨⟨(R u70 Z670 70),Z4041,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1492 32),Z2551,Z3501⟩,⟨⟨Z875,(R Z4147 u115 115),Z875,Z875⟩,Z1716,Z2766,Z3725⟩⟩,⟨⟨⟨Z187,Z3904,Z187,Z187⟩,(R u7 Z1120 7),Z2011,Z2908⟩,⟨⟨Z474,Z3981,Z474,Z474⟩,(R u32 (R u27 Z1376 27) 32),(R (R Z2378 u106 106) u109 109),Z3320⟩,⟨⟨(R u7 Z706 7),Z4060,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1529 u96 96),(R (R Z2615 u52 52) u59 59),Z3563⟩,⟨⟨(R u27 Z916 27),Z4163,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u44 Z1808 44),Z2788,Z3763⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3926,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),Z2060,Z3178⟩,⟨⟨(R Z575 u108 108),(R Z4003 u115 115),(R Z575 u108 108),(R Z575 u108 108)⟩,(R u32 Z1392 32),Z2418,Z3373⟩,⟨⟨(R u32 Z758 32),Z4105,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1549,(R Z2696 u115 115),Z3613⟩,⟨Z985,Z1866,Z2810,Z3816⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3943,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1223 57),(R u44 Z2241 44),Z3211⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R Z4021 u106 106),(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,(R Z1454 u61 61),(R Z2482 u108 108),Z3422⟩,⟨⟨(R u65 Z824 65),(R Z4122 u106 106),(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 Z1612 32) u64 64),(R (R Z2748 u113 113) u125 125),Z3645⟩,⟨Z1031,(R u6 Z1925 6),Z2834,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3859,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1043,(R u70 Z1941 70),Z2846⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3948,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 (R u27 Z1232 27) 57),Z2278,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u6 Z642 6),Z4027,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2490 57),Z3443⟩,⟨⟨Z849,(R Z4136 u109 109),Z849,Z849⟩,(R u1 Z1659 1),Z2754,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1086 70),(R u71 Z1988 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z421,Z3970,Z421,Z421⟩,(R Z1321 u122 122),Z2339,Z3301⟩,⟨⟨(R u70 Z679 70),Z4046,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1499,(R (R Z2567 u52 52) u58 58),Z3512⟩,⟨⟨Z886,Z4152,Z886,Z886⟩,Z1749,Z2776,Z3737⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3911,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1129 7),Z2025,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u107 Z507 107),Z3988,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u32 (R u27 Z1381 27) 32),Z2386,Z3328⟩,⟨⟨(R u71 Z723 71),(R Z4081 u109 109),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 (R u27 Z1535 27) 32),Z2684,Z3570⟩,⟨(R (R Z949 u91 91) u115 115),Z1835,Z2794,Z3782⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3931,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1172 32),(R (R Z2142 u41 41) u58 58),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z580,Z4008,Z580,Z580⟩,Z1416,(R u44 Z2436 44),Z3382⟩,⟨⟨(R Z789 u96 96),Z4110,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1576,Z2704,Z3619⟩,⟨Z1000,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2815,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1053 u69 69),(R u70 Z1949 70),(R Z2855 u115 115)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3956,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1277,(R Z2298 u41 41),Z3247⟩,⟨⟨(R u6 Z650 6),Z4031,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1484 32),(R u57 Z2499 57),Z3470⟩,⟨⟨Z858,Z4140,Z858,Z858⟩,Z1699,Z2758,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1100 70),(R u71 Z1997 71),Z2891⟩,⟨⟨Z437,Z3974,Z437,Z437⟩,(R u27 Z1343 27),Z2346,(R Z3313 u96 96)⟩,⟨⟨(R u7 Z691 7),(R Z4052 u106 106),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1513,(R (R Z2589 u113 113) u122 122),Z3521⟩,⟨⟨Z898,(R Z4156 u115 115),Z898,Z898⟩,(R Z1771 u43 43),Z2781,Z3756⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3917 u106 106),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1144 71),Z2042,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u44 Z531 44),(R Z3994 u106 106),(R u44 Z531 44),(R u44 Z531 44)⟩,(R u27 Z1385 27),Z2398,Z3337⟩,⟨⟨(R u71 Z732 71),Z4085,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 (R u27 Z1540 27) 32),Z2688,Z3577⟩,⟨Z956,(R Z1849 u108 108),Z2803,Z3787⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3935,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u32 Z1181 32),(R u44 Z2234 44),Z3200⟩,⟨⟨Z587,Z4012,Z587,Z587⟩,(R (R Z1423 u91 91) u96 96),(R u44 Z2448 44),Z3388⟩,⟨⟨(R u1 Z800 1),(R Z4115 u106 106),(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1585 u91 91) u96 96),(R Z2721 u61 61),Z3629⟩,⟨Z1004,(R u6 Z1912 6),Z2820,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3874,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1065 6),(R u7 Z1965 7),Z2862⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3962 u109 109),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1294 u58 58),Z2329,(R Z3261 u125 125)⟩,⟨⟨(R u70 Z664 70),(R Z4037 u106 106),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,(R u57 Z2506 57),Z3491⟩,⟨⟨Z868,Z4144,Z868,Z868⟩,Z1707,Z2762,Z3708⟩⟩,⟨⟨⟨Z141,Z3901,Z141,Z141⟩,(R u7 Z1113 7),(R u71 Z2003 71),Z2902⟩,⟨⟨Z459,Z3978,Z459,Z459⟩,(R (R u27 Z1347 27) u59 59),Z2371,Z3317⟩,⟨⟨(R u7 Z700 7),(R Z4057 u115 115),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1525,Z2607,Z3546⟩,⟨⟨(R u27 Z907 27),Z4160,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1800,Z2785,Z3760⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3923,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1152 71),Z2051,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u44 Z543 44),Z4000,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1389,(R u107 Z2414 107),Z3352⟩,⟨⟨(R u32 Z749 32),Z4089,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u27 Z1545 27),Z2692,Z3593⟩,⟨(R Z976 u52 52),Z1854,Z2807,Z3803⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3939,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1210 u96 96),(R u44 Z2238 44),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z601 u5 5),Z4016,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1451 u61 61),Z2465,Z3413⟩,⟨⟨(R u1 Z808 1),(R Z4119 u106 106),(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R u32 Z1609 32) u64 64),Z2730,Z3641⟩,⟨Z1022,(R u6 Z1921 6),Z2829,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3878,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1073 6),(R u7 Z1974 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3966,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1317 u89 89) u122 122),Z2334,Z3293⟩,⟨⟨(R u70 Z673 70),(R Z4042 u115 115),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1493 32),Z2560,Z3506⟩,⟨⟨Z876,Z4148,Z876,Z876⟩,Z1731,Z2767,Z3726⟩⟩,⟨⟨⟨Z188,Z3905,Z188,Z188⟩,(R u7 Z1122 7),Z2014,Z2909⟩,⟨⟨(R u27 Z477 27),Z3982,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u27 Z1377 27),(R (R Z2380 u106 106) u109 109),Z3321⟩,⟨⟨(R u71 Z714 71),Z4061,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1530 u96 96),(R (R Z2616 u52 52) u59 59),Z3564⟩,⟨⟨Z921,Z4164,Z921,Z921⟩,(R u44 Z1810 44),Z2790,Z3775⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3927 u115 115),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,Z2061,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z576 u108 108),(R Z4004 u115 115),(R Z576 u108 108),(R Z576 u108 108)⟩,(R u32 Z1393 32),(R u107 Z2425 107),Z3375⟩,⟨⟨Z761,Z4106,Z761,Z761⟩,Z1550,(R Z2697 u115 115),Z3614⟩,⟨Z989,Z1869,Z2811,Z3817⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3944,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1225 57),(R u44 Z2242 44),Z3231⟩,⟨⟨Z633,(R Z4023 u109 109),Z633,Z633⟩,Z1456,(R Z2483 u108 108),Z3424⟩,⟨⟨(R u65 Z830 65),(R Z4132 u109 109),(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 Z1613 32) u64 64),(R Z2750 u125 125),Z3651⟩,⟨Z1035,Z1926,Z2835,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1045,(R u70 Z1944 70),Z2847⟩,⟨⟨Z315,Z3951,Z315,Z315⟩,(R u57 Z1234 57),Z2280,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4028,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,(R u57 Z2493 57),Z3445⟩,⟨⟨Z852,(R Z4137 u109 109),Z852,Z852⟩,(R Z1661 u41 41),Z2755,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1089 70),(R u71 Z1991 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z424,Z3971,Z424,Z424⟩,(R u27 Z1333 27),Z2341,Z3302⟩,⟨⟨Z682,Z4047,Z682,Z682⟩,Z1500,Z2580,Z3515⟩,⟨⟨Z889,(R Z4153 u115 115),Z889,Z889⟩,Z1752,Z2777,Z3739⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3912,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1130 7),Z2028,Z3052⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3991,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,(R u32 (R u27 Z1382 27) 32),Z2390,Z3331⟩,⟨⟨(R u71 Z726 71),Z4082,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1537 32),Z2685,Z3572⟩,⟨(R (R Z950 u91 91) u115 115),Z1838,Z2796,Z3783⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3932,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 Z1174 32),(R u107 (R u105 Z2209 105) 107),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z581,Z4009,Z581,Z581⟩,Z1417,Z2437,Z3384⟩,⟨⟨Z792,Z4111,Z792,Z792⟩,(R (R Z1581 u91 91) u96 96),Z2707,Z3620⟩,⟨Z1001,(R (R (R Z1903 u69 69) u97 97) u109 109),Z2817,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,(R u70 Z1950 70),(R Z2857 u115 115)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3957 u106 106),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1291 u58 58),(R (R Z2299 u41 41) u61 61),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u6 Z651 6),Z4032,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1485 32),(R u57 Z2502 57),Z3472⟩,⟨⟨Z860,(R Z4141 u115 115),Z860,Z860⟩,Z1701,Z2759,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1102 70),(R u71 Z1999 71),Z2896⟩,⟨⟨Z440,Z3975,Z440,Z440⟩,(R (R u27 Z1344 27) u59 59),Z2348,(R Z3314 u96 96)⟩,⟨⟨(R u7 Z694 7),(R Z4054 u109 109),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1514,(R (R Z2591 u113 113) u122 122),Z3522⟩,⟨⟨(R u27 Z900 27),(R Z4157 u115 115),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u107 Z1777 107),Z2782,Z3757⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3918 u106 106),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1146 71),Z2045,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u44 Z534 44),(R Z3997 u109 109),(R u44 Z534 44),(R u44 Z534 44)⟩,(R u32 Z1386 32),(R Z2404 u43 43),Z3339⟩,⟨⟨Z739,Z4086,Z739,Z739⟩,(R u32 (R u27 Z1541 27) 32),Z2689,Z3579⟩,⟨(R Z973 u52 52),(R Z1850 u108 108),Z2804,Z3789⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3936,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1186,(R u44 Z2235 44),Z3204⟩,⟨⟨Z590,Z4013,Z590,Z590⟩,(R (R Z1426 u91 91) u96 96),(R u44 Z2453 44),Z3390⟩,⟨⟨(R u1 Z802 1),(R Z4116 u106 106),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1589 32),(R Z2722 u61 61),Z3632⟩,⟨Z1008,(R u6 Z1915 6),Z2821,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3875,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1067 6),(R u7 Z1967 7),Z2863⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3963,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1295 u58 58),Z2330,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),(R Z4039 u109 109),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1490,Z2541,Z3495⟩,⟨⟨Z870,Z4145,Z870,Z870⟩,Z1710,Z2764,Z3710⟩⟩,⟨⟨⟨Z161,Z3902,Z161,Z161⟩,(R u7 Z1116 7),(R u71 Z2004 71),Z2906⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3979,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2376 u106 106) u109 109),Z3318⟩,⟨⟨(R u7 Z701 7),Z4058,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1526,Z2610,Z3548⟩,⟨⟨Z911,Z4161,Z911,Z911⟩,Z1803,Z2786,Z3761⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3924,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1153 71),Z2054,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u44 Z545 44),Z4001,(R u44 Z545 44),(R u44 Z545 44)⟩,Z1390,(R u107 Z2415 107),Z3353⟩,⟨⟨(R u32 Z751 32),(R Z4102 u106 106),(R u32 Z751 32),(R u32 Z751 32)⟩,(R u27 Z1546 27),Z2693,Z3596⟩,⟨(R Z977 u52 52),Z1857,Z2808,Z3805⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3940,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1213 u96 96),(R u44 Z2239 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z602 u5 5),Z4018,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1452 u61 61),Z2469,Z3415⟩,⟨⟨(R u1 Z811 1),(R Z4120 u106 106),(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1610 32) u64 64),Z2736,Z3642⟩,⟨(R Z1025 u5 5),(R u6 Z1923 6),Z2830,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3879,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1074 6),(R u7 Z1976 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z379 1),(R Z3967 u115 115),(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1318 u89 89) u122 122),Z2335,Z3295⟩,⟨⟨(R u70 Z674 70),Z4043,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1494 32),(R (R Z2562 u52 52) u58 58),Z3508⟩,⟨⟨Z880,Z4149,Z880,Z880⟩,(R (R Z1741 u97 97) u106 106),Z2768,Z3727⟩⟩,⟨⟨⟨Z190,Z3906,Z190,Z190⟩,(R u7 Z1124 7),Z2017,Z2910⟩,⟨⟨(R u27 Z480 27),Z3983,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u27 Z1378 27),Z2382,Z3323⟩,⟨⟨(R u71 Z717 71),Z4062,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1531 u96 96),(R (R Z2618 u52 52) u59 59),Z3566⟩,⟨⟨Z925,Z4165,Z925,Z925⟩,Z1812,Z2791,Z3776⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3928 u115 115),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1167,(R u44 Z2128 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z577 u108 108),Z4005,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u32 Z1394 32),(R u107 Z2427 107),Z3376⟩,⟨⟨Z772,(R Z4107 u115 115),Z772,Z772⟩,(R u27 Z1552 27),(R Z2698 u115 115),Z3615⟩,⟨Z991,(R Z1874 u5 5),Z2812,Z3818⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3945,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1226 57),(R u44 Z2243 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4024,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1476 u89 89) u125 125),(R Z2484 u108 108),Z3425⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4133 u109 109),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1644 1),(R (R Z2751 u113 113) u125 125),Z3661⟩,⟨Z1037,(R u70 Z1935 70),Z2836,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1048,(R u70 Z1946 70),(R Z2853 u115 115)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3952,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1235 57),Z2291,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u6 Z647 6),Z4029,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1482 32),(R u57 Z2496 57),Z3446⟩,⟨⟨Z854,(R Z4138 u109 109),Z854,Z854⟩,Z1693,Z2756,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1091 70),(R u71 Z1993 71),Z2886⟩,⟨⟨Z431,Z3972,Z431,Z431⟩,(R u27 Z1336 27),Z2343,Z3304⟩,⟨⟨Z686,Z4049,Z686,Z686⟩,Z1506,Z2586,Z3517⟩,⟨⟨Z892,(R Z4154 u115 115),Z892,Z892⟩,Z1758,Z2778,Z3746⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3915,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1139 71),Z2033,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z527,Z3992,Z527,Z527⟩,(R u27 Z1383 27),Z2392,Z3333⟩,⟨⟨(R u71 Z727 71),Z4083,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1538 32),Z2686,Z3574⟩,⟨Z951,(R Z1846 u108 108),Z2797,Z3784⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3933,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1176,(R u107 (R u105 Z2211 105) 107),Z3198⟩,⟨⟨Z583,Z4010,Z583,Z583⟩,Z1421,(R u44 Z2440 44),Z3385⟩,⟨⟨(R u1 Z795 1),Z4112,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1582 u91 91) u96 96),Z2710,Z3623⟩,⟨Z1002,Z1905,Z2818,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3868,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u6 Z1060 6),(R u70 Z1951 70),(R Z2858 u115 115)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3958 u106 106),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1292 u58 58),(R (R Z2301 u41 41) u61 61),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u6 Z653 6),Z4034,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,(R u57 Z2503 57),Z3488⟩,⟨⟨Z863,Z4142,Z863,Z863⟩,Z1704,Z2760,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3898,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1103 70),(R u71 Z2000 71),Z2897⟩,⟨⟨Z442,Z3976,Z442,Z442⟩,(R (R u27 Z1345 27) u59 59),Z2351,(R Z3315 u96 96)⟩,⟨⟨(R u7 Z695 7),Z4055,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1516,(R (R Z2592 u113 113) u122 122),Z3524⟩,⟨⟨(R u27 Z903 27),Z4158,(R u27 Z903 27),(R u27 Z903 27)⟩,(R (R Z1795 u97 97) u115 115),Z2783,Z3758⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3921 u109 109),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1148 71),Z2048,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u44 Z537 44),(R Z3998 u109 109),(R u44 Z537 44),(R u44 Z537 44)⟩,(R u32 Z1387 32),(R Z2407 u43 43),Z3341⟩,⟨⟨(R u32 Z742 32),Z4087,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1543 32),Z2690,Z3589⟩,⟨(R Z974 u52 52),(R Z1851 u108 108),Z2805,Z3792⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3937,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1196,(R u44 Z2236 44),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z596,Z4014,Z596,Z596⟩,Z1428,(R Z2459 u64 64),Z3403⟩,⟨⟨(R u1 Z804 1),(R (R Z4117 u106 106) u115 115),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1592 32),(R Z2725 u61 61),Z3633⟩,⟨Z1013,(R u6 Z1918 6),Z2823,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3876,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1069 6),(R u7 Z1968 7),Z2869⟩,⟨⟨(R u1 Z370 1),Z3964,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1307,Z2332,Z3291⟩,⟨⟨(R u70 Z668 70),Z4040,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1491,Z2548,Z3500⟩,⟨⟨Z873,Z4146,Z873,Z873⟩,Z1715,Z2765,Z3713⟩⟩,⟨⟨⟨Z163,Z3903,Z163,Z163⟩,(R u7 Z1118 7),Z2005,Z2907⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3980,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,Z1375,(R (R Z2377 u106 106) u109 109),Z3319⟩,⟨⟨(R u7 Z704 7),Z4059,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1528 u96 96),Z2613,Z3550⟩,⟨⟨(R u27 Z913 27),Z4162,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u44 Z1804 44),Z2787,Z3762⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3925,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1155 71),Z2059,Z3158⟩,⟨⟨Z559,Z4002,Z559,Z559⟩,Z1391,Z2416,Z3372⟩,⟨⟨(R u32 Z755 32),(R Z4104 u109 109),(R u32 Z755 32),(R u32 Z755 32)⟩,(R u27 Z1547 27),(R Z2695 u115 115),Z3602⟩,⟨Z979,Z1860,Z2809,Z3806⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3942,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 (R u27 Z1220 27) 57),(R u44 Z2240 44),(R Z3210 u122 122)⟩,⟨⟨Z609,Z4020,Z609,Z609⟩,(R Z1453 u61 61),Z2471,Z3417⟩,⟨⟨(R u65 Z821 65),(R Z4121 u106 106),(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 Z1611 32) u64 64),(R (R Z2747 u113 113) u125 125),Z3644⟩,⟨(R Z1027 u5 5),(R u6 Z1924 6),Z2832,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3880,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1076 6),(R u7 Z1977 7),(R Z2882 u52 52)⟩,⟨⟨(R u1 Z385 1),(R Z3968 u115 115),(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1319 u89 89) u122 122),Z2336,Z3296⟩,⟨⟨(R u70 Z676 70),Z4044,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1496 32),(R (R Z2563 u52 52) u58 58),Z3509⟩,⟨⟨Z882,Z4150,Z882,Z882⟩,(R (R Z1744 u97 97) u106 106),Z2770,Z3733⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3907,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1126 7),Z2019,Z2911⟩,⟨⟨(R u27 Z486 27),Z3984,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u27 Z1379 27),Z2384,Z3325⟩,⟨⟨(R u71 Z720 71),Z4078,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1533 u96 96),(R (R Z2619 u52 52) u59 59),Z3568⟩,⟨⟨(R Z947 u115 115),Z4166,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1829,Z2792,Z3778⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3929,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 Z1168 32),(R u44 Z2130 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z578 u108 108),Z4006,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1395,(R Z2432 u109 109),Z3378⟩,⟨⟨Z778,Z4108,Z778,Z778⟩,(R u27 Z1553 27),Z2700,Z3616⟩,⟨Z992,(R Z1875 u5 5),Z2813,Z3820⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3946,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 (R u27 Z1229 27) 57),(R u44 (R Z2247 u43 43) 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4025,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1477 u89 89) u125 125),(R Z2486 u108 108),Z3427⟩,⟨⟨Z845,(R (R Z4134 u109 109) u115 115),Z845,Z845⟩,(R u1 Z1647 1),(R (R Z2752 u113 113) u125 125),Z3663⟩,⟨Z1039,(R u70 Z1938 70),Z2840,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
