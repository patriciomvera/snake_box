import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2448728 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260675) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 15301927012) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021037) (lf 696349)) (node (node (lf 1695889) (lf 3211569) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 14227767336) (lf 4094009387) (lf 4094009387)) (lf 97926090784102505085681668) (lf 129757741859012)) (node (node (lf 47832447049751) (lf 3277149) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170915) (lf 139652204838996) (lf 12148170915) (lf 12148170915)) (lf 120410416455883) (lf 1071986469458690250)) (node (node (lf 237589) (lf 3506559) (lf 237589) (lf 237589)) (lf 3825639465) (lf 6107586627) (lf 140203907735759))) (node (node (node (lf 1089541) (lf 3326221) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049348) (lf 1187880) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8523341879) (lf 69825364418639)) (node (node (lf 1712273) (lf 3359035) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 125356405981236) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 130857387704518)) (node (node (lf 7896026202252887867526) (lf 3211625) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11363464596172608782356) (lf 126459138850916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 630859) (lf 68726792429645)) (node (node (lf 4228112407) (lf 12214255621) (lf 4228112407) (lf 4228112407)) (lf 136351858475160) (lf 1540282755446358086) (lf 13577312605488510795824))) (node (node (node (lf 1368199) (lf 3375385) (lf 1368199) (lf 1368199)) (node (lf 2751782949) (lf 15302008932) (lf 2751782949) (lf 2751782949)) (lf 860289795624386718) (lf 193520355377184)) (node (node (lf 29138736029715) (lf 3391811) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819243183) (lf 136351656640566) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 8121098341)) (node (node (lf 7969714099905612644488) (lf 3441009) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 846777897163456660) (lf 138554572243056) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 139104396091597)) (node (node (lf 2214846489) (lf 15704342533) (lf 2214846489) (lf 2214846489)) (lf 103916399648939) (lf 119311441764505) (lf 2072701))) (node (node (node (lf 1417349) (lf 3309861) (lf 1417349) (lf 1417349)) (node (lf 10994520702001000833058) (lf 102264782405656) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644342851) (lf 15772475619)) (node (node (lf 99516339658901) (lf 3211601) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849709) (lf 119860189937736) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013063) (lf 59930564976683)) (node (node (lf 120409073885339) (lf 3506553) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552530086) (lf 7583965263) (lf 69826572574799)) (node (node (lf 87650737709102135901454371) (lf 1105960) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8389107771) (lf 6107521051) (lf 140203706269886)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 15704580202) (lf 55528894341157) (lf 55528894341157)) (lf 851282596235411612) (lf 1826911)) (node (node (lf 1433759) (lf 3375413) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 15435874344) (lf 7315267629) (lf 7315267629)) (lf 125907571876035) (lf 129757741613220)) (node (node (lf 87421443301523) (lf 3440993) (lf 87421443301523) (lf 87421443301523)) (node (lf 12282388627) (lf 128657222615126) (lf 12282388627) (lf 12282388627)) (lf 129207314784459) (lf 1071985919098699946)) (node (node (lf 12684861595) (lf 1089543) (lf 12684861595) (lf 12684861595)) (lf 66524279119913) (lf 5704818709) (lf 131407411994799))) (node (node (node (lf 565253) (lf 3260687) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 12215001142) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705583) (lf 122610245099679)) (node (node (lf 1812127763) (lf 3522875) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 136351522422836) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 130857387475110)) (node (node (lf 18143619768341) (lf 3391851) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740197) (lf 138553766936676) (lf 101716973740197) (lf 101716973740197)) (lf 14027432139) (lf 132507057873125)) (node (node (lf 10805829787) (lf 13422362629) (lf 10805829787) (lf 10805829787)) (lf 33539064422427) (lf 1540282755446259734) (lf 16175177905))) (node (node (node (lf 79791760533807327459983364) (lf 3490073) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 15704662122) (lf 26940786647049) (lf 26940786647049)) (lf 4228358177) (lf 6778806339)) (node (node (lf 46732801155093) (lf 3293509) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 116560715481146) (lf 16040452267) (lf 16040452267)) (lf 8486466154191170060422) (lf 8120999977)) (node (node (lf 7969822190145161560200) (lf 3539313) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437260579666835947558) (lf 139654889193596) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027448519) (lf 9298240007368016167116)) (node (node (lf 270361) (lf 16643981317) (lf 270361) (lf 270361)) (lf 105015911276699) (lf 136903762026697) (lf 16980476092))) (node (node (node (lf 1679533) (lf 3375401) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 119856968712216) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 15772442787)) (node (node (lf 6641530511650192507012) (lf 3424597) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 131954818023496) (lf 3691421747) (lf 3691421747)) (lf 7969930299079227113608) (lf 13355938164705535279146)) (node (node (lf 120409073868947) (lf 3375485) (lf 120409073868947) (lf 120409073868947)) (lf 855784546461073558) (lf 132505178595529) (lf 69826438324303)) (node (node (lf 15235063971) (lf 12214919222) (lf 15235063971) (lf 15235063971)) (lf 68723570860077) (lf 14899962010) (lf 16980582641)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 16644104312) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022027194524) (lf 8523604055)) (node (node (lf 1187857) (lf 3506485) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307651620) (lf 16912449576) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 117111747322053) (lf 7449927751)) (node (node (lf 118208171548823) (lf 3309923) (lf 118208171548823) (lf 118208171548823)) (node (lf 1482805) (lf 139652339056726) (lf 1482805) (lf 1482805)) (lf 129207314768067) (lf 62129722712141)) (node (node (lf 846764701413228692) (lf 1089553) (lf 846764701413228692) (lf 846764701413228692)) (lf 8120639513) (lf 118761551593620) (lf 140203773452463))) (node (node (node (lf 1613957) (lf 3178773) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 13422960712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96114251522628260181950494) (lf 140202699579551)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 109963377180726) (lf 3154468903) (lf 3154468903)) (lf 98531217785703672605851654) (lf 6913040457)) (node (node (lf 10330428900450345582600) (lf 3178861) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 99517816152213) (lf 136354877866086) (lf 99517816152213) (lf 99517816152213)) (lf 15906513101) (lf 139104127639781)) (node (node (lf 10671579287) (lf 14362001413) (lf 10671579287) (lf 10671579287)) (lf 11584834534455804051498) (lf 122609976533143) (lf 679987))) (node (node (node (lf 237585) (lf 3244315) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 16644186232) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1441185969646010400) (lf 6913024035)) (node (node (lf 83418980840616371454885892) (lf 3375433) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8781505959783715651750) (lf 126456320278586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453701) (lf 7583899689)) (node (node (lf 50031738740763) (lf 3506547) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579116744491030) (lf 14966972619) (lf 9298226494919463764140)) (node (node (lf 88521156264080) (lf 17046683653) (lf 88521156264080) (lf 88521156264080)) (lf 855787295844221082) (lf 1117012018962530504) (lf 210015244632126))) (node (node (node (lf 647185) (lf 3506473) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 131951596797976) (lf 129204361715875) (lf 129204361715875)) (lf 15235342531) (lf 7315693605)) (node (node (lf 7822230220957885309060) (lf 3359063) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959873587) (lf 117661971955796) (lf 3959873587) (lf 3959873587)) (lf 972891882211803272) (lf 131407546245323)) (node (node (lf 1286173) (lf 3473789) (lf 1286173) (lf 1286173)) (lf 31339772813337) (lf 1080978823225868432) (lf 110620845065368920025317422)) (node (node (lf 12013887651) (lf 13422878792) (lf 12013887651) (lf 12013887651)) (lf 8389107757) (lf 745557) (lf 17047683312)))) (node (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 17046757502) (lf 810742502000967812) (lf 810742502000967812)) (lf 4228341791) (lf 69825364451415)) (node (node (lf 663569) (lf 3424567) (lf 663569) (lf 663569)) (node (lf 15906218155) (lf 109963242962996) (lf 15906218155) (lf 15906218155)) (lf 7822338331541218279556) (lf 131407143526599)) (node (node (lf 118209782145171) (lf 3457381) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538661834773) (lf 131956025983066) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173263995074) (lf 59930565189677)) (node (node (lf 6375612447) (lf 327685) (lf 6375612447) (lf 6375612447)) (lf 136901614297241) (lf 118761551593620) (lf 9372022478413690945710))) (node (node (node (lf 319495) (lf 3162391) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 14362484822) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866543) (lf 1144036915530023070)) (node (node (lf 12013723795) (lf 3473729) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 125356540198966) (lf 7449468967) (lf 7449468967)) (lf 127007486189767) (lf 7584145449)) (node (node (lf 119309428007063) (lf 3285391) (lf 119309428007063) (lf 119309428007063)) (node (lf 846777897163571364) (lf 136355146301546) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436465223) (lf 139104127639725)) (node (node (lf 14966579351) (lf 15301640197) (lf 14966579351) (lf 14966579351)) (lf 11584834533905444192282) (lf 999917878962077846) (lf 2039929))) (node (node (node (lf 1286289) (lf 3457315) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 17046839422) (lf 58827831877675) (lf 58827831877675)) (lf 1597507) (lf 15504023779)) (node (node (lf 117108257235091) (lf 3195211) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703017) (lf 138550948364346) (lf 3288703017) (lf 3288703017)) (lf 12101424440460528091144) (lf 1925227)) (node (node (lf 102815008792731) (lf 3408249) (lf 102815008792731) (lf 102815008792731)) (lf 101717107859607) (lf 16040845519) (lf 69826572574827)) (node (node (lf 2886000675) (lf 1187975) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 1117012018828214424) (lf 1720444884026638398))) (node (node (node (lf 647199) (lf 3260715) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 12080021544) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530236715075) (lf 130307497681093)) (node (node (lf 30238650343447) (lf 3490135) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840787) (lf 128657088397396) (lf 3959840787) (lf 3959840787)) (lf 58829979639883) (lf 131407411962059)) (node (node (lf 237595) (lf 3383707) (lf 237595) (lf 237595)) (lf 8120639543) (lf 5704933395) (lf 132507192090799)) (node (node (lf 24741763391523) (lf 14362402902) (lf 24741763391523) (lf 24741763391523)) (lf 95509714816837451367415836) (lf 8389353557) (lf 3195139))))) (node (node (node (node (node (lf 286725) (lf 3326211) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 15435874311) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 1024077)) (node (node (lf 1302663) (lf 3309873) (lf 1302663) (lf 1302663)) (node (lf 7315234859) (lf 14362001448) (lf 7315234859) (lf 7315234859)) (lf 97926681079912863791333380) (lf 129757741858980)) (node (node (lf 84022336846697872777953286) (lf 3318163) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 119861129461846) (lf 12148170899) (lf 12148170899)) (lf 129206509478091) (lf 1071986469458690218)) (node (node (lf 499741) (lf 3539327) (lf 499741) (lf 499741)) (lf 3825639449) (lf 6107586579) (lf 140203907735727))) (node (node (node (lf 73733) (lf 3162383) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 12080021521) (lf 1368103) (lf 1368103)) (lf 8523341871) (lf 69825364418591)) (node (node (lf 1204243) (lf 3391803) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 126455917625396) (lf 15906349229) (lf 15906349229)) (lf 43435608825923) (lf 130857387704486)) (node (node (lf 7896026205551489900678) (lf 3309929) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11363446580124630417428) (lf 128658162139236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315497035) (lf 68726792429613)) (node (node (lf 6375596055) (lf 12214902838) (lf 6375596055) (lf 6375596055)) (lf 136351858458776) (lf 12617996332616565440534) (lf 16175194349))) (node (node (node (lf 1630343) (lf 3408153) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 15435874321) (lf 26940786663433) (lf 26940786663433)) (lf 1144019321196232862) (lf 1859683)) (node (node (lf 29139004465171) (lf 3424579) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040468655) (lf 138550679928886) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 7584129097)) (node (node (lf 7969822190145161576596) (lf 3457393) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1499191) (lf 139654083887216) (lf 1499191) (lf 1499191)) (lf 7449731143) (lf 139104396091565)) (node (node (lf 2214846489) (lf 15704563818) (lf 2214846489) (lf 2214846489)) (lf 103916399648923) (lf 136903762043081) (lf 8389500989))) (node (node (node (lf 1679493) (lf 3162407) (lf 1679493) (lf 1679493)) (node (lf 10994736874783114616866) (lf 109961363914776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033746499) (lf 15504007363)) (node (node (lf 117108525703317) (lf 3342673) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318457409680) (lf 125357748158536) (lf 97318457409680) (lf 97318457409680)) (lf 119311039013061) (lf 61030076801067)) (node (node (lf 102815008776339) (lf 3539321) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552530070) (lf 7583965261) (lf 69826572574767)) (node (node (lf 11208532131) (lf 12080021511) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 12765570287405265141786) (lf 17114833145)))) (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 16107044871) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1135011022429913260) (lf 6376087639)) (node (node (lf 1695903) (lf 3391797) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 15704342568) (lf 4094009381) (lf 4094009381)) (lf 117111747289283) (lf 1892455)) (node (node (lf 100615582834835) (lf 3490145) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824099) (lf 131955757547606) (lf 12550824099) (lf 12550824099)) (lf 120410416439491) (lf 1941613)) (node (node (lf 10805813397) (lf 1106053) (lf 10805813397) (lf 10805813397)) (lf 66524279119897) (lf 1531270608053633044) (lf 140203773485263))) (node (node (node (lf 1122437) (lf 3293455) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 12482723857) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705567) (lf 140202699612367)) (node (node (lf 3422740499) (lf 3178813) (lf 3422740499) (lf 3422740499)) (node (lf 3288719399) (lf 138550545711156) (lf 3288719399) (lf 3288719399)) (lf 47834057990211) (lf 1071983720075411622)) (node (node (lf 10330428900450345598996) (lf 3441003) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 101716973740181) (lf 139653278580836) (lf 101716973740181) (lf 101716973740181)) (lf 13758980293) (lf 139104396091627)) (node (node (lf 10805829783) (lf 13422862408) (lf 10805829783) (lf 10805829783)) (lf 34638576115739) (lf 12617996332616565440534) (lf 1085498367919390896))) (node (node (node (lf 79791760605864921497911300) (lf 3522841) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670245) (lf 16107044881) (lf 3288670245) (lf 3288670245)) (lf 4094042145) (lf 6778806307)) (node (node (lf 46732801187861) (lf 3342661) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 117660227125306) (lf 12819226791) (lf 12819226791)) (lf 8486466157489772093574) (lf 6778593321)) (node (node (lf 1269787) (lf 3359091) (lf 1269787) (lf 1269787)) (lf 11437260579666835947542) (lf 14966989007) (lf 9298240007368016167084)) (node (node (lf 88521357631641) (lf 16644087928) (lf 88521357631641) (lf 88521357631641)) (lf 105015911211163) (lf 119311307448473) (lf 2089087))) (node (node (node (lf 918828892453732484) (lf 3408169) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 125354526933016) (lf 129204227498147) (lf 129204227498147)) (lf 13624713411) (lf 8634112179769926238370)) (node (node (lf 7822122132367603810436) (lf 3473749) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 136352864600136) (lf 3959857203) (lf 3959857203)) (lf 936859236700815496) (lf 13355929156955920744490)) (node (node (lf 837756402579759250) (lf 3391869) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515577) (lf 132505178579145) (lf 69826438324271)) (node (node (lf 11476983971) (lf 12482723847) (lf 11476983971) (lf 11476983971)) (lf 4094074925) (lf 122060489179290) (lf 139654890193136)))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 16912449543) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 6376054815)) (node (node (lf 139273) (lf 3522869) (lf 139273) (lf 139273)) (node (lf 11879686315) (lf 17046683688) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 61029808365639)) (node (node (lf 118209782161559) (lf 3375461) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638579237) (lf 125358956118106) (lf 31339638579237) (lf 31339638579237)) (lf 981897982156300482) (lf 62129722712109)) (node (node (lf 1302559) (lf 1187973) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 14497259668) (lf 8855513644349823500462))) (node (node (node (lf 1105927) (lf 3195157) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 14227767313) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 1144036915530088654)) (node (node (lf 10403094675) (lf 3375425) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 116560447045686) (lf 4228243499) (lf 4228243499)) (lf 118210990497987) (lf 6913040425)) (node (node (lf 101715094462613) (lf 3309933) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916265447589) (lf 138553901154406) (lf 103916265447589) (lf 103916265447589)) (lf 15906480325) (lf 130307900350669)) (node (node (lf 12819095707) (lf 14362386518) (lf 12819095707) (lf 12819095707)) (lf 11584834534455804051482) (lf 122060287959238) (lf 203416228479026))) (node (node (node (lf 368657) (lf 3277083) (lf 368657) (lf 368657)) (node (lf 1400875) (lf 16912449553) (lf 1400875) (lf 1400875)) (lf 1441185969645944864) (lf 7181459523)) (node (node (lf 83418980840616371656237060) (lf 3457353) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1450033) (lf 128655343566906) (lf 1450033) (lf 1450033)) (lf 5436416071) (lf 8120770601)) (node (node (lf 50031738707987) (lf 3539315) (lf 50031738707987) (lf 50031738707987)) (lf 101717107957927) (lf 16040714443) (lf 9298240007367613317292)) (node (node (lf 1335331) (lf 17046741118) (lf 1335331) (lf 1335331)) (lf 855787295844155546) (lf 977398781112287384) (lf 210015244501054))) (node (node (node (lf 385031) (lf 3162411) (lf 385031) (lf 385031)) (node (lf 129205167055019) (lf 136349643374616) (lf 129205167055019) (lf 129205167055019)) (lf 15235375299) (lf 6778560549)) (node (node (lf 1237015) (lf 3408215) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 119860995244116) (lf 3691405347) (lf 3691405347)) (lf 1663051) (lf 131407546245291)) (node (node (lf 2214830107) (lf 3506557) (lf 2214830107) (lf 2214830107)) (lf 66524279136309) (lf 5839167571) (lf 132507192090855)) (node (node (lf 15235113123) (lf 14227767303) (lf 15235113123) (lf 15235113123)) (lf 8389107741) (lf 745549) (lf 16913465584)))) (node (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 10200743953) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8523341883) (lf 52232909938719)) (node (node (lf 1187977) (lf 3473719) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 116560312827956) (lf 11879686309) (lf 11879686309)) (lf 8412634141899923931268) (lf 131407143526567)) (node (node (lf 118209782210711) (lf 3424615) (lf 118209782210711) (lf 118209782210711)) (node (lf 29140480991253) (lf 136354072559706) (lf 29140480991253) (lf 29140480991253)) (lf 1053962173398212802) (lf 68726792478797)) (node (node (lf 2080595991) (lf 1089576) (lf 2080595991) (lf 2080595991)) (lf 136901614280857) (lf 1761367) (lf 1974385))) (node (node (node (lf 581639) (lf 3211543) (lf 581639) (lf 581639)) (node (lf 819750800901554310) (lf 14630469649) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200551866527) (lf 1144036915261587614)) (node (node (lf 12013756563) (lf 3506497) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 126456051843126) (lf 7449600047) (lf 7449600047)) (lf 127008023060679) (lf 8121016393)) (node (node (lf 101715094446217) (lf 3309935) (lf 101715094446217) (lf 101715094446217)) (node (lf 846777897163571348) (lf 138554169589866) (lf 846777897163571348) (lf 846777897163571348)) (lf 6376005711) (lf 139104396091621)) (node (node (lf 14966841503) (lf 15301910628) (lf 14966841503) (lf 14966841503)) (lf 105016045559987) (lf 122060220711062) (lf 25233924152))) (node (node (node (lf 1417361) (lf 3522851) (lf 1417361) (lf 1417361)) (node (lf 58827026554915) (lf 10200875032) (lf 58827026554915) (lf 58827026554915)) (lf 4765294659) (lf 15772459235)) (node (node (lf 99516339626131) (lf 3244363) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583703085) (lf 139650460008506) (lf 7583703085) (lf 7583703085)) (lf 114912455614661) (lf 61030211084387)) (node (node (lf 120407194837147) (lf 3424633) (lf 120407194837147) (lf 120407194837147)) (lf 105015642841255) (lf 8781650092566125297862) (lf 62129856929871)) (node (node (lf 3422871587) (lf 10200743943) (lf 3422871587) (lf 3422871587)) (lf 4094124085) (lf 1794139) (lf 17114718431))) (node (node (node (lf 9961593105864873607174) (lf 3309867) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 12214255656) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 130307497681061)) (node (node (lf 47830836387863) (lf 3539287) (lf 47830836387863) (lf 47830836387863)) (node (lf 92484965266054652776169490) (lf 131955623329876) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 58829979607107) (lf 131407411962027)) (node (node (lf 2214830101) (lf 3408255) (lf 2214830101) (lf 2214830101)) (lf 31339772715033) (lf 6107619411) (lf 140203907735783)) (node (node (lf 29139809902627) (lf 14630469639) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 8389353549) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 15436144742) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 1024029)) (node (node (lf 1433735) (lf 3227955) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 14630469672) (lf 3288703013) (lf 3288703013)) (lf 97926681115943859833552900) (lf 125909249589412)) (node (node (lf 84023517438318590189256710) (lf 3375457) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550856883) (lf 125358687682646) (lf 12550856883) (lf 12550856883)) (lf 120410282221763) (lf 1071986469458493610)) (node (node (lf 10805813403) (lf 57349) (lf 10805813403) (lf 10805813403)) (lf 8120639541) (lf 1744981) (lf 140203773485287))) (node (node (node (lf 172037) (lf 3211535) (lf 172037) (lf 172037)) (node (lf 30239321546787) (lf 12080783412) (lf 30239321546787) (lf 30239321546787)) (lf 8523341855) (lf 122610245099727)) (node (node (lf 1543675923) (lf 3440955) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 128654940913716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47833655337027) (lf 1071983720075411622)) (node (node (lf 7896026205551422750854) (lf 3342697) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464594523139899412) (lf 131956697071716) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 663629) (lf 110016382146554406048989228)) (node (node (lf 6375858207) (lf 12482723845) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 1540282755446358038) (lf 16175194321))) (node (node (node (lf 1122313) (lf 3424537) (lf 1122313) (lf 1122313)) (node (lf 3288670247) (lf 15436226662) (lf 3288670247) (lf 3288670247)) (lf 1144019320927797406) (lf 6913040483)) (node (node (lf 46732801122323) (lf 3178821) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 139650191573046) (lf 11745452199) (lf 11745452199)) (lf 7896134315035445444742) (lf 7584129065)) (node (node (lf 7969822186296669536392) (lf 3482023) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638307581975) (lf 138555109113976) (lf 34638307581975) (lf 34638307581975)) (lf 7449862223) (lf 139104127590605)) (node (node (lf 270367) (lf 16107044869) (lf 270367) (lf 270367)) (lf 103916399583387) (lf 119311441666201) (lf 208915598770236))) (node (node (node (lf 1417373) (lf 3211559) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 116558433779736) (lf 102816082665643) (lf 102816082665643)) (lf 6644359235) (lf 15504007331)) (node (node (lf 117110136316053) (lf 3375445) (lf 117110136316053) (lf 117110136316053)) (node (lf 131953275027600) (lf 126457259802696) (lf 131953275027600) (lf 131953275027600)) (lf 114912455598217) (lf 13355938164705535475786)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (lf 828762948696850582) (lf 7583965257) (lf 69826438324327)) (node (node (lf 11476967587) (lf 12080701492) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 122610245001371) (lf 17114833137)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 16107233392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1135011022429913244) (lf 8523604059)) (node (node (lf 1695919) (lf 3424565) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 16107044904) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 7449927779)) (node (node (lf 118207768879251) (lf 3514795) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824083) (lf 136353804124246) (lf 12550824083) (lf 12550824083)) (lf 129206509461699) (lf 62129722712165)) (node (node (lf 12684894365) (lf 139269) (lf 12684894365) (lf 12684894365)) (lf 3825541145) (lf 119311307415701) (lf 140203773485231))) (node (node (node (lf 1220741) (lf 3326223) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 12483436602) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672815) (lf 140202699612319)) (node (node (lf 5570224147) (lf 3277117) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 139650057355316) (lf 4228259887) (lf 4228259887)) (lf 56630687883331) (lf 7584145509)) (node (node (lf 10330428896601853558792) (lf 3457387) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103915996995749) (lf 128658296356966) (lf 103915996995749) (lf 103915996995749)) (lf 15906480331) (lf 132507057873101)) (node (node (lf 12819112095) (lf 14227767301) (lf 12819112095) (lf 12819112095)) (lf 32439015923739) (lf 122610110881991) (lf 811091))) (node (node (node (lf 684626317392527492) (lf 3162395) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 2751766537) (lf 16107315312) (lf 2751766537) (lf 2751766537)) (lf 11806195463340117327904) (lf 7181492323)) (node (node (lf 83417800140907063963435012) (lf 3227975) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 119859250413626) (lf 16040452263) (lf 16040452263)) (lf 8486466157489704943750) (lf 8121098313)) (node (node (lf 32437673631771) (lf 3391859) (lf 32437673631771) (lf 32437673631771)) (lf 11437233557518980268054) (lf 16040730831) (lf 8855504637150434525356)) (node (node (lf 88521290514576) (lf 16912449541) (lf 88521290514576) (lf 88521290514576)) (lf 102816351084699) (lf 136903762026649) (lf 69826438225983))) (node (node (node (lf 253969) (lf 3424553) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 126454038577176) (lf 129205167038635) (lf 129205167038635)) (lf 15235326147) (lf 1876069)) (node (node (lf 7822230218758660702340) (lf 3490133) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187619) (lf 138551887888456) (lf 3557187619) (lf 3557187619)) (lf 972888033719779464) (lf 13355938164155175485482)) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825655861) (lf 941365585509941392) (lf 69826438291535)) (node (node (lf 12013854883) (lf 12483354682) (lf 12013854883) (lf 12013854883)) (lf 4094074909) (lf 14698496154) (lf 17047716088)))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 16912539772) (lf 125906229436579) (lf 125906229436579)) (lf 4228341815) (lf 8523604047)) (node (node (lf 270353) (lf 3359031) (lf 270353) (lf 270353)) (node (lf 11611234469) (lf 100067638165556) (lf 11611234469) (lf 11611234469)) (lf 125908377215173) (lf 61029808365607)) (node (node (lf 100615985488019) (lf 3391845) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638579221) (lf 126458467762266) (lf 31339638579221) (lf 31339638579221)) (lf 1053955576194228418) (lf 68726792478821)) (node (node (lf 2214846491) (lf 10200743941) (lf 2214846491) (lf 2214846491)) (lf 101717107974297) (lf 118761551593620) (lf 9372026984762365821102))) (node (node (node (lf 73735) (lf 3227925) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 14228267092) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309471) (lf 1004422578034032798)) (node (node (lf 12013707411) (lf 3408193) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 117659958689846) (lf 7449468971) (lf 7449468971)) (lf 127007083520195) (lf 8121098343)) (node (node (lf 119307280507029) (lf 3342701) (lf 119307280507029) (lf 119307280507029)) (node (lf 103916265447573) (lf 139653412798566) (lf 103916265447573) (lf 103916265447573)) (lf 1062963875027697860) (lf 130307900350637)) (node (node (lf 14966579355) (lf 14630469637) (lf 14966579355) (lf 14966579355)) (lf 11584834534455803985946) (lf 122060287959190) (lf 1859763))) (node (node (node (lf 630801) (lf 3490079) (lf 630801) (lf 630801)) (node (lf 32438747504683) (lf 16912621692) (lf 32438747504683) (lf 32438747504683)) (lf 1441185969377509408) (lf 7181459491)) (node (node (lf 86321931657363) (lf 3539273) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719401) (lf 131953878499386) (lf 3288719401) (lf 3288719401)) (lf 5436416069) (lf 13282196226605658472488)) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107957911) (lf 14966972615) (lf 1957999)) (node (node (lf 2617548835) (lf 1187847) (lf 2617548835) (lf 2617548835)) (lf 846779546229620890) (lf 1117012018962530456) (lf 1720444884026638398))) (node (node (node (lf 647175) (lf 3195179) (lf 647175) (lf 647175)) (node (lf 129205167022243) (lf 138548666662936) (lf 129205167022243) (lf 129205167022243)) (lf 1017924579749298371) (lf 59930162274341)) (node (node (lf 30238247673875) (lf 3424599) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405331) (lf 125358553464916) (lf 3691405331) (lf 3691405331)) (lf 58829979623499) (lf 130307900334251)) (node (node (lf 1946378261) (lf 3539325) (lf 1946378261) (lf 1946378261)) (lf 3825655849) (lf 6107603027) (lf 140203907735787)) (node (node (lf 8338730055520019054755) (lf 14228185172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570810925) (lf 1024091) (lf 3162371)))) (node (node (node (node (lf 1597603) (lf 3260685) (lf 1597603) (lf 1597603)) (node (lf 1026919682161262724) (lf 10201735192) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 4228309039) (lf 69825364451407)) (node (node (lf 1319057) (lf 3506487) (lf 1319057) (lf 1319057)) (node (lf 12685025453) (lf 117659824472116) (lf 12685025453) (lf 12685025453)) (lf 8412670172895966150788) (lf 127008828350631)) (node (node (lf 6715326495144419672198) (lf 3457383) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538661720085) (lf 138553095848026) (lf 33538661720085) (lf 33538661720085)) (lf 1679437) (lf 68726792478765)) (node (node (lf 4228112411) (lf 12080021509) (lf 4228112411) (lf 4228112411)) (lf 101717040857240) (lf 52232641470487) (lf 62129856716849))) (node (node (node (lf 1122439) (lf 3227927) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 14630920282) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 140200551833775) (lf 778273)) (node (node (lf 801725406134829203) (lf 3522881) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879702699) (lf 128655075131446) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 8121016361)) (node (node (lf 119309428007061) (lf 3342703) (lf 119309428007061) (lf 119309428007061)) (node (lf 828761849185206420) (lf 139653681234026) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449747535) (lf 132507057823949)) (node (node (lf 8191210140627843104918) (lf 15435874309) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 119311441764553) (lf 16711884985))) (node (node (node (lf 1679505) (lf 3178789) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 98966247473176) (lf 58827831894059) (lf 58827831894059)) (lf 5033730115) (lf 15369789635)) (node (node (lf 117108525670547) (lf 3342667) (lf 117108525670547) (lf 117108525670547)) (node (lf 7583703081) (lf 116561655005256) (lf 7583703081) (lf 7583703081)) (lf 119310502125765) (lf 61030211084363)) (node (node (lf 102814874558611) (lf 3449251) (lf 102814874558611) (lf 102814874558611)) (lf 105015642841239) (lf 1712209) (lf 62129856929839)) (node (node (lf 3422904355) (lf 10201653272) (lf 3422904355) (lf 3422904355)) (lf 4094124077) (lf 6107586635) (lf 17114718399))) (node (node (node (lf 1302673) (lf 3457325) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 12482723880) (lf 3288703019) (lf 3288703019)) (lf 55531042054213) (lf 125909316706469)) (node (node (lf 47832447000599) (lf 3391835) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 136353669906516) (lf 12282405043) (lf 12282405043)) (lf 12175256455500821782594) (lf 131407411765419)) (node (node (lf 270365) (lf 3441023) (lf 270365) (lf 270365)) (lf 66524279136297) (lf 5839151171) (lf 132507192058063)) (node (node (lf 55528088969251) (lf 14630838362) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 696397) (lf 3227907))))) (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 15704342535) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 12839492371139302883356)) (node (node (lf 1695879) (lf 3277107) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 15301640232) (lf 4094042157) (lf 4094042157)) (lf 117111478853827) (lf 1062975421309026468)) (node (node (lf 84023517546408279781031942) (lf 3408225) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 126458199326806) (lf 12282388643) (lf 12282388643)) (lf 129206375243971) (lf 1062978719843958954)) (node (node (lf 10537361557) (lf 1105925) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 5704933397) (lf 131407411994831))) (node (node (node (lf 303109) (lf 3244303) (lf 303109) (lf 303109)) (node (lf 30239724216359) (lf 12214255633) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705591) (lf 140202699612375)) (node (node (lf 1812111379) (lf 3473723) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 131953475846196) (lf 1433647) (lf 1433647)) (lf 47834058006599) (lf 127008761233574)) (node (node (lf 1253401) (lf 3359083) (lf 1253401) (lf 1253401)) (node (lf 11363464596172608667668) (lf 136354743648356) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 893005) (lf 110016824881924623227781164)) (node (node (lf 86441664369572614550798358) (lf 12483338298) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064487979) (lf 1540278906820018198) (lf 16175177937))) (node (node (node (lf 40134926082057) (lf 3473689) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825541159) (lf 15704342545) (lf 3825541159) (lf 3825541159)) (lf 4228358193) (lf 7181475939)) (node (node (lf 29139004497941) (lf 3227973) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 109963645616186) (lf 12819226795) (lf 12819226795)) (lf 8486430125394151096454) (lf 8121000009)) (node (node (lf 7969822190145161576584) (lf 3506545) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 93694038668630720082395158) (lf 139654620758136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14027448523) (lf 139104127590573)) (node (node (lf 270365) (lf 16107217008) (lf 270365) (lf 270365)) (lf 105015911276715) (lf 136903762043033) (lf 16980484285))) (node (node (node (lf 1679517) (lf 3227943) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 117657945423896) (lf 129204361732267) (lf 129204361732267)) (lf 97322144410151951708749891) (lf 15772442819)) (node (node (lf 117110136348821) (lf 3391829) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 128656283091016) (lf 1466419) (lf 1466419)) (lf 972891882211819716) (lf 13355938164705535475754)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (lf 855785096552431766) (lf 101553901283135817486237712) (lf 61030076833871)) (node (node (lf 12013838499) (lf 12214255623) (lf 12013838499) (lf 12013838499)) (lf 68723570860085) (lf 14899962058) (lf 17114800369)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 16643981319) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1135011022429847708) (lf 6376054863)) (node (node (lf 927837191354318982) (lf 3473717) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 16643981352) (lf 7315365933) (lf 7315365933)) (lf 125908377182403) (lf 6913024039)) (node (node (lf 100615985504407) (lf 3539297) (lf 100615985504407) (lf 100615985504407)) (node (lf 6863008549520194945170) (lf 138552827412566) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129207314800843) (lf 68727060930667)) (node (node (lf 12684861589) (lf 1187845) (lf 12684861589) (lf 12684861589)) (lf 8120639529) (lf 14497259716) (lf 140203773452495))) (node (node (node (lf 1351813) (lf 3424531) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 13422362641) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672799) (lf 140202699579599)) (node (node (lf 82814444134824463330082835) (lf 3277119) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 102266795671606) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 8121016421)) (node (node (lf 10330428900450345598984) (lf 3539307) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103915996995733) (lf 131956831289446) (lf 103915996995733) (lf 103915996995733)) (lf 14027432133) (lf 132507057873069)) (node (node (lf 14966595743) (lf 14228168788) (lf 14966595743) (lf 14966595743)) (lf 94902964506261946789871642) (lf 122610110881943) (lf 811059))) (node (node (node (lf 900799099506311300) (lf 3195163) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288670217) (lf 16643981329) (lf 3288670217) (lf 3288670217)) (lf 1441185969646010416) (lf 6913024067)) (node (node (lf 83418980732527781374738436) (lf 3342663) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 125356808634426) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 8121098281)) (node (node (lf 50031738724379) (lf 3424627) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579666835849238) (lf 13893198023) (lf 9298240007368015970476)) (node (node (lf 88521290481808) (lf 16912523388) (lf 88521290481808) (lf 88521290481808)) (lf 855787295844221098) (lf 136903761928345) (lf 210015244632158))) (node (node (node (lf 385041) (lf 3457321) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 128653061865496) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 7315693637)) (node (node (lf 7822230220957683957892) (lf 3539285) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187603) (lf 139651399532616) (lf 3557187603) (lf 3557187603)) (lf 972891882211819656) (lf 131407546245347)) (node (node (lf 981886983952629915) (lf 3441021) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339772813353) (lf 1080978823360118928) (lf 69826438291503)) (node (node (lf 15235080355) (lf 13422362631) (lf 15235080355) (lf 15235080355)) (lf 8389107765) (lf 122060489179290) (lf 17047716080)))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 17046683655) (lf 125906229502117) (lf 125906229502117)) (lf 4228341807) (lf 8523603999)) (node (node (lf 401425) (lf 3408183) (lf 401425) (lf 401425)) (node (lf 12684992683) (lf 102266661453876) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 13208364209366475784230)) (node (node (lf 118208171532435) (lf 3424613) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538661834789) (lf 128657491050586) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173398221003) (lf 59930565189709)) (node (node (lf 4228128799) (lf 10201636888) (lf 4228128799) (lf 4228128799)) (lf 136901614297269) (lf 14295793812) (lf 9372026984762097385646))) (node (node (node (lf 188423) (lf 3277077) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 14362001425) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866551) (lf 1144036915530088606)) (node (node (lf 10403111059) (lf 3440961) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 119858981978166) (lf 4228243495) (lf 4228243495)) (lf 118211393167559) (lf 7584145481)) (node (node (lf 101715094462601) (lf 3211631) (lf 101715094462601) (lf 101715094462601)) (node (lf 103915996881045) (lf 131957099724906) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 139104127639757)) (node (node (lf 12819095703) (lf 14630821978) (lf 12819095703) (lf 12819095703)) (lf 11584825526706189451290) (lf 118761685827734) (lf 1851570))) (node (node (node (lf 9887797121271134814212) (lf 3391779) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58826892337187) (lf 17046683665) (lf 58826892337187) (lf 58826892337187)) (lf 1441184869865881632) (lf 106993846205060452603936802)) (node (node (lf 99516071190675) (lf 3162443) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583703087) (lf 136351925076026) (lf 7583703087) (lf 7583703087)) (lf 5436416009) (lf 13282196226605524254760)) (node (node (lf 10404368998033204142098) (lf 3375481) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015777091751) (lf 16040714439) (lf 62129856929895)) (node (node (lf 2885984291) (lf 1105937) (lf 2885984291) (lf 2885984291)) (lf 855786745484361882) (lf 1117012018962432152) (lf 1720444884026638398))) (node (node (node (lf 385055) (lf 3244331) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 139648178307096) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 13134568224772871192612)) (node (node (lf 47830433718291) (lf 3473751) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840803) (lf 126458065109076) (lf 3959840803) (lf 3959840803)) (lf 58829174300739) (lf 130307900137643)) (node (node (lf 4093878299) (lf 3359103) (lf 4093878299) (lf 4093878299)) (lf 3825655833) (lf 5704933443) (lf 132507192090831)) (node (node (lf 1351717) (lf 14362001415) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 745501) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 3293453) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 327697) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228309023) (lf 69825364451359)) (node (node (lf 1450129) (lf 3522871) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 119858847760436) (lf 12684992677) (lf 12684992677)) (lf 8412670172896167501956) (lf 131407143297191)) (node (node (lf 7895918115861830975622) (lf 3539303) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363464596172608782372) (lf 139652607492186) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5167996997) (lf 68727060930661)) (node (node (lf 6375596059) (lf 12080685108) (lf 6375596059) (lf 6375596059)) (lf 136351858475188) (lf 47834326425623) (lf 7583965233))) (node (node (node (lf 1237127) (lf 3277079) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 15301640209) (lf 26940786663461) (lf 26940786663461)) (lf 140200551833759) (lf 663585)) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 131953610063926) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 6912811049)) (node (node (lf 6789122479188201341064) (lf 3408241) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846776247694688404) (lf 136355548954736) (lf 846776247694688404) (lf 846776247694688404)) (lf 5302214727) (lf 132507057823917)) (node (node (lf 1318945) (lf 15436128358) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 136903762043093) (lf 16711876792))) (node (node (node (lf 1286277) (lf 3227941) (lf 1286277) (lf 1286277)) (node (lf 58827831861283) (lf 100065759117336) (lf 58827831861283) (lf 58827831861283)) (lf 5570601027) (lf 15369789603)) (node (node (lf 117110136283283) (lf 3178833) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494582086001678942224) (lf 117661166649416) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 110514274869385) (lf 61030211084331)) (node (node (lf 120407060603027) (lf 3473785) (lf 120407060603027) (lf 120407060603027)) (lf 105015642742935) (lf 5436465225) (lf 69826572574823)) (node (node (lf 6644129827) (lf 327687) (lf 6644129827) (lf 6644129827)) (lf 4094124061) (lf 6107586587) (lf 17114587327))) (node (node (node (lf 1433745) (lf 3178801) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 13422362664) (lf 3020251173) (lf 3020251173)) (lf 55531042086981) (lf 130307497435301)) (node (node (lf 47832446984211) (lf 3178845) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550840499) (lf 138552693194836) (lf 12550840499) (lf 12550840499)) (lf 12175328513094859710530) (lf 129207851638955)) (node (node (lf 4093878293) (lf 3473791) (lf 4093878293) (lf 4093878293)) (lf 66524279136281) (lf 5839151123) (lf 132507192058031)) (node (node (lf 29140078338083) (lf 15301640199) (lf 29140078338083) (lf 29140078338083)) (lf 139100906021045) (lf 1024085) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p2448728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xba4191888911162044403894b12ee21ac45a834513a2321c210859d18061f443d9822304521d5432186a313790d1601380230fce271416e8251068a1f8c612844e9913184464347ff939200044ca89b10b8e1ffc3df4c058052009c012888b11ce30123ffc001132a171c63e899d01e6009c012839913420ba41918889102225dc2da8609190e27443f186270ffe2732643c4210fa53216254861119073184640cbd10b4123d64ae88f498ff25e44784c7d98fa26360008995073631fc4e887e3139a1efc2e6898c98ff00044ca839b01e631fc3df8b8b8b9a26b460e8b8b18c131fe20984211832268263ec9b10002265463dc39b18f3171c3df4c51837e051a457c829127222ba118c23104a1311e32d87b6984b0fbc4e64bf3804e00941748bf29843196c5eac7290d0514f635e86d317a900060008c47139114ee29d853c97ab2f544de482d8d7a26f436984bb1351201603d880510591e763eb84550f3a1902000cc510001211e1f383b2901315943204001800203f407d80f31342211c3de81c9004600940988845101222dc420881112ee308460c8363133a0c1462c83db13493086209845118c227443f18437139a0f844d248478392008c0128131108e202c437884510122424420881112ee26840138c77133a31641f789cd0fd21f8c4e289d10c221f4c32087cf0846111c2b0875f04623092000cc510001301619187b10b1521a623484c6800326c40798c05000216fc3de89ad082617fc4e687e313a2106c21089a518422682000c9b101e600044e887e3139a21a45e1898d8bfe26b2434c6270fff17d44da4001980a068420989b101e6263400089850836108421189a51342041c1828c19107a0da44ce87ff04462664413886900f620445fe89770eda26f42db869d0f6d1db63b687ce980b26c40798029004a008c60285bf0b8626b44d481c90262211442388091016242446985ff139a1fa44e285650c82136430484a10b7530160128023180a27443f389c5039204c44228809116e115416e8998980b26c40798c0498ef0e5c3df4c05804a008c0e48131108220444bb8c050b6931d6613884098e705a41eb4c718e7a01aa637c7290f5521b64ae886c90d3009c012802310d222241288447064d31b6165844298d7313c1934c698c2a1f5a633c4950d0131263a08c4896c72d8c4464c65860a0f42631c305086e0f42630c6110fa5311e0e48c4698bf196462ec4bb0d41311e1c880250046311a62dcbe7120931660138025004604c41938c579896210a62ac2cb011d314e404890898a30e344cc4b8b971625da627cc4b1169313630a86410a7b14f43e74849909220344b087ba989725b4445491592da2452624c74300d5311e3dd8131188b2584621c90d109131063b28696987f12442c74c3d912a30ee4bc88b2987320244ad4c3790fe21364b2884c986b256c4ae88b6986706ec2224c318fa615143e84c2f85fe0f42412c07b02ae2094427c967109d30b628885ec98571eec5f487d2985316842a187ce984f20444bb87d2984b09444cc4c2387fe0f42610c30506c5307e19b8686983b00a40128c1b8ae6162a60cc2fd072e0d8a60bc80b10dd3056312850f0bdd304e245858e98231d1c0354c0f898216ea606c959181725b44b54c0997ce2222603c5bf0f7d301630487d29807009c01282e906460d24600cb7911112ffe30687d297fb18242da4bfb8c5216ea5fcc7550d452fde5f8831e97eb255c3dd4893901e224a5f9c32317e3222c5f7c80717db25643dd4be397d21eea450c889102222845f14beb92da239a5f4c95717cf25e44bb4be58c4e16ea433c309060e007a118c98d0006261403d8231104e25544334be387b60ec25f0c3b117bf20444504bdd85ce1eca5edc77b0d512f661758bd7804e00941914bd593522f3e25d8bce97a712542784bd191ea25744be48cd92aa23325e7c5bd0b6d2f3632c86a697472e8c4454bcb85fa0e5c1b24bc98976170c2db4bc790a621e649c8878978b0bac1f3831e978716fc2da412985d225dc4be881110122224459889906421144094834a97830aa41304bbf8d0a1a0c299873f00d52ef634286830a6612625d8c55717612eee13a87089773191c38686e6976f1dcc3844bb58c8e1c543724bb392d2249e4bc892697630b3c0474baf8cca007a5d6c6470dd92eae296829900d52ea61e185e8974f09941e94ba58cbe1eda5d1c96d12b12e8608080ff16d124764a2891c973f0c7c5cec1f70d0d2e6e21d86310fc12e660dd85e8972f05a42f44b958942156a5c9c0fd06952e461148348971f201c4458320971b19843db4b8b902223925c4c2190d0d2df6005820916f92e1e2018b76970b1c0c38482a30a5a01aa5c1c5c50b6d206641287fb80ae1fec40c47f58fea002a5c0c6670a221c1a5bfc00b16fb015c3fa8965102d2dee4ab8b7992f222525bbc7390e6e01aa5bac50f16e718ac2f34b71884e1f425b7c3ef0f892db625d85b296d7142c23a4b69845608b45b3c00b00f61fe44b3882496cb209403d4b63901225ba5b0c46d08d61c025afc1130b6d2d7634e836896b703942ca4b5986f21eea5abcaa30d6a2a9a5aac37916a70e3c53d4b5195ee1ad457d4b4f86f20e1454a4b4d969a2c9c59886ad167d2d365a68b210d6a2c925a6c6af0d822cba5a5c02d0166061c0b5807d00d5) (q (ReplayFast.packedGroup 6 0x1efa6a1c0c9064535062108c87069234fe4be889992ba226248dc95d123534f61bc8a289a770f6c1d94d3991f2243444e4d378032006c3354d3591e625b44a64d338142026c04089d900ba264c266849d09d52ebe4ec89930cc62eba698c6af1481314e629895a9a5f28c4696c6d3144134ae050809b09e134a62788a309a4f31fc4ab4d2581fa169268bc7550f5533ce600834a99df1f8c52a49198eb21f3a475c4a109d5202e67787aa900f104c3e944d5889a292432380bf09aa287468b8a55100e28d467a85c70b9e28e4518857308fa162c475880b123233cc33b4d2387b21f2268bc5ff146a201e2e685cb19ee294226ac66d00ba016c68b880714aa1d4467d8a511a4628e4050809f0bfe28d42e48a310d8629343d587e70eaa29640e484d49a4716fc67444d59492113432386110f9e25dc40889051226190433b85ff09aa28d42e48a309a43070c3204cbd8fca32f268fc2370d55347611b86a69973028404d86cb1971346e0e48808900f201c336805d00b633ec52887e90e9a1f2268cc3910f75345e4038a490e161c543e48a549a2b106c5ff4d13883634460e48450900f201c67accfb14a1339e5f88326900f049c05f844d1492191c040805d00b2264c4038a390b7e339c51a80eb003602cc28a8cf50cee246440588eb0b1615d42f68a3c99eb33d45244cf38e1a33ca687c66b0f6d22f64c18451101f203c45e4d0b8a2a17b2403c3d9100e34263f48cff949a33ae3628a2097bb1d643394807949219b4050809f00ba016c52a87510bfe28d42e48a3119f225a440889770d861ac45268a450f5633743aa8a590ce718443e7444d949207dc33988071086225c45a8cfb14a234245108207144a2f7417f833d067202fc1ec83ff1a1e295451c8ceb143a0e3468080f301fa28a41b1841303921132675c5cd19d317fc51a4bdd8c8e07dc5108207144a016c02c8a2d1a1602fc6878a3919d628742e685cf026a28d4518857308fa162c4728811129633b45ee8a2906720d8c674840e99d728845168d0b017e343c51c81f700fe01f402d8059071a340467f80f301fa0ce4514840f19d60d8a226c38d026209242264d0f8b86171c5188a1d1a1b0724023838d0261342e0fb809d01360cf41a082e705fa0f645148375082a0d2c1a480f3047e04fc22681c91439342667d87bd14a1341e178834a9993332452c4d05869208fc2274d038afa1fd2680c1c9025533fe17382fd145233f607e8415069533ee3648a208ce7288433986c914a133e638a87c499ef1b1c5184cf18aee15e45bf48e786020c0c00f46739442081c512894d11ce07dc33987bd19e228e42e18cf699e329246788a350b9233de3658a30912b22544bc884099eb1c543868a5519e71fa45264cf18c8e15cc5ee858b017e0cf2677c7e90ea133b617887b299d301fc03e8ce899d71f8c2214ce98fc60ffc2214ce78b8616fc518847d1469339620983688ff3259c3fc4ce38392115a40cc81900f50a16142844e99c312842d34cdf81fa169a66ec0a1013e017402d877b0fca1d443d54cdb85d20d2a291c6ed0dce148c27e4cd98e2a2dba66bc765191533560e2841f08a9334e06383209837032460d4cd183921902667c3db08a1333607985ba99970e1417583db063d33263f28a4c902f205c02b4cc38c1218346614c0d981a1eea663c393144133161c587ba9987179c51e4cc1900e25ac5b747f788260f3a3fac7f70fe932fe25485a0997b1b045264cbb81920c8265cc4eb146132de03d87711056240c49d4cb588361f5246bc96511ad1036235852b0939102e2068065081532ce0f18359067932c6322864716621dcc59c4caf81720472656c5310a5e1a02655c77f195308d435144478986111a653c4c1194a1a842dd877f0efa046c0474ca5803a130435086a70efe08ea64acc95194a29fc3628ae2994b1b443618a8699472c143568b0699432bbc3658b2a992b32545924c9f805e00c44d586bf0d9632764df89bb193719643424c99870e011c0984c97962216fc5804c9595d21b2c5464c05980a2b943658a88980b1ac45f7c6b314fd13862da84e10b75234e25c86a0911717042db486f882a114229ec3850f7508c61a2853d046120b64a288d28a7b0e3c4cc4231868a20b44ce8231135a2fbc60244478efa1a82118c345105a26745f98027004a008c4cc853d13621eec367895712b2257c4e28811100e202c4788977111621bc19183270f620fbc4e687e513a2184463087cf0b42068421184470d7a150c118453d868a03cc29e4c938ef61a8a648c415191f088c1a44c8d884e318263ec9c10e2a26e24d4c2af08a920b61a28001132a266441687bb12b2201c4738c7d136230744d685cb135131f61a28001132a17144d4482d868a00044ca89990f76256440388e7105a26c460e89ad01ca31f44d4c6d31351322e21087d098fb2e2c36489b8984b190c601c2230d452e2e24a8594905b0d14079882d0b6d263633086a091db088c1b247ff902223c42d04345868a1ffc1c08998901b2f9c4b447ff93920d141b5899d000226543df85c7131a26c22cec70b0f410d164e487ff18fa26740008995004e00941a285cd0b9e26b44d48c1d180a17fc4768807139a203448387e90fc622444e289d1064e15945c58611089219021a2c7bf18fa26740008995004e00941cc89a11332) (ReplayFast.packedGroup 6 0x20d2409c955102522a64b388d890eb259c43a483392ce20ca439c96510e5218e4b288629073259441c485792ba215a417c95d105d02be4ae80ae914725b44a6446792da119a414c96d1051221e4b688fc910b25b4451485592f22152410c8bf104121f645f88a8909722fc42541a7921a069a42dc90d11f10a464a2829083c325140f047b392a61eca42cc9510f65215e4a787b290ab252c3d946579222195a233c8c108cd20be461846685f7221c17d482b910a0bea148c87d0521078642c81e09053215c0f0482190b607820d3c855034d02be41780ae80f720ac03d481d905201ea02bc82100ad206e40d80569007207402b400b9006002a400c80100151ff63fe800a82530dc40944e518cc635b2653c017194d329600b8ca4974300dc5d04b6980722da26f6c0431bd9354605d8d509c67196c7194d938b92364a659c307196531063268c409bd7010c6f54df1860e37c2611c2ff184532ae3328caa97e70dcc5f94105806e04125dbc661176d0b7e04b82de819f009406740d1804a0342107c027041d082e013820a841b009c1064107806e041a081c037020508be01c822e896300ec25844838052120a240c0290901121601484848093008c02440d3804a034a2b3c0990acd012e011804a819b00940664d5b8b8e356a434c04310d132be01f8cae899b010c26644c580861312264c0430991132e02184ca898f010c263404f807a013a2b8c0a10ae115b6050856c8adf02842b740e9805a03a2076c02d01d903ae01680ea81df00b407742e3813e0b8a172c09f05c9073e04e81ce809b00f402641d1813a07425e0c27d17812ec60218bb0823b00fc08e411f807e047a091c03f0245048601f81208477010411d4125807e049224cc031093103c601680f0844300bc11041cd813a073211ec04104791276018849c893700c424d449f8062127a10fc02f043d086e017821a843b00bc10e4219805e0862709c02d1c25372e2958dca881b00c42064e4f869e0d2c11187b119c333843544e4d83920e0c2284e4b80d21042724c50f0bcd391e26186aa9c8b143c3804e438d4e088c720c3491a7e1f42496c945125938fe6068cf89c7b1bcc3414e3b97c619ca71cc6f70bd938de18f888d92ba223271ac61915e524a64b6892892b725744ad87ba9c671ccc380852b0d0125ae3dd896b12b138c60da83d09c5f1cb4397806a9c5b09b41e74823904601ea715c29904f138a615d82b90691389e2178e258c2e1f4a711c0c707ee0c8240fc0571206207a710c6190af6168270fc70f0f8938762fa8af29c370ba407e8371069a34e42d448af915e01ea3fcc7f90015232648188c8918f2554463498d8eaa1d7c3ac8af715f212ec4c64e19855a0aac1a44e17817e0c8270ac7b11a49384e059818701dd38460f681eb079d383e25086a09c1b03f45324e0b97a23492704c80d0f8925ae4b6896b0f89381e3068e058eca1f3a701c275079d380625985b29bff189c3f04dfd908204ba6fdc25307ad37e61ec87c49bef15ec5794df58ad213aa638c4930d012e161eb83cf03122e123a5c73f18e11d263a480690e9537ce1788427076537c611b83689bdf019c032874c987706dc0dd8bc291e330ec4784d1d8cca34726f6c4c50a92155c3d54deb886a2ec26f4c2c904f1379e30786410a7216826f2c06700d210226f1c1bb0885378619e8339031e03aa5decbbd1bbf00c43424ddd86ea0bc46edc415069125364a687b298ab010462a4dd9805a00c42ca4dd7853a102262bcc570641375617582e9155d374e2df85929ba328440474dcf836e16ea6e6c01b003a364269ac6450c8e2cb2676cced1a6a3492411c9651045372e23585149b932c6c2e48ae09b8f1ecc69a85a09b8b00b401885969b871f2c3f64d319a6229426e0c07b020620a449c883e9b7f104c3f04dbd85d60c7a6ddc43706d136e63f18a589b6f0ba45c94c6f8142027c3b98c6e9b6b17245e948e992ba23a26d9c3cd0f6d36c65168daf860a1eda48bc95d122d36b64be884592ba21126d5c39d0f7d36a637f85ee9b4f16f45b6489f917e227a6d2c65b1699368e37f83d69b43108452c4d9f80fa01646cec0bb02d5219e3db899313b2219a6cdc6591b330bf43db4d97860e1eda473c99313b2239c3db4d958d5e29126c9c0a10136276404084ef09e2121c2664be997d21f3a6c8c30f0f6d363e4a188b89b1b0dac3df4d8b8142027c38587150f561dcc5244d898eaa1f42632c4130842106c6324d878af632fa6c2c79b0fe12f4e050809b17a5250e4a289429b071adc5184d81829228726bfc3030f6d35f620d87d09af725b412988a3076135e63af84a919021f3a6bbc0fd06ee34942108d39069535d61ed82eb064135ce1a58ba10691209e413807a91d723ac2d0490b921a242a6b8c6c314612ece5d986e69adf0e8419d4d6d891e1a026b5c6fd0a2935a617f8c469acf0bfc3db4d6598fe24126b1c08100fa18ea6b0c07d13b204cc058811c9abf25d4449831e9abb1e5c3804d298142026c3638d28920f302c4834d5b813a026c0898399028d2eee3348bba9ab30ba418f4d5781be0cfa6aac1131115354e1cf80e50741354669b87b69a9f1bec1eb4d4d8d7a2882632ca2d18ca28a267dccfb1481352e3af87ce92ef291435c8a20902320444bb8c869a93028404d8d478976170c2774d458b86))) (q (ReplayFast.packedGroup 6 0x12ec2db4657846e130c79044618766052c2f4431d8f76255c5f387d30c2a185c3e8895918963c944428beb040607ec103802705d617f47888cf1103e2d94451876b0ede0ad432b846107620c742c54f419e222d9279fcc39114934164ab896316f2203c6824eb1869638a475881049e7b25f44468983101e106c1ed844f049636f243cc85110a61ff443c8f3704c52f1e0ab8bc704c53cee592875916453b262fe8587102e3b2442b4f398b8613c279bc5770ca6215a79ac0c91c9a3cce62783209e632ddc135c66904d61c0a794c41b1e521f4a797c5730b493cb61ed81c508a13cae07e8a5a9e5325f44468f2512f62214175841b07b60ecc19080a702ae214c2fe88029e4f15cc42b4f2585d60f94791c0cb06413aa64c1880f12f622144be888d05d6106c1ed83b307620c8422780a702ae0aa47544f21802e004c0204f1f909e21d413183b7014e055a5eac65917a93c7632c86829e3725644b18c4b110a203c0b9c2eb08360f6c0b94edb9306203c4bd888512fa2234175841b07b63b6a412c2b5104905ce19083b3089e393422880a702e60b540678835104d3b660538ed89e3315446e54f179e260eca78ac7730d413c4e43e89829e2318042fe87fa9e1f0e241f1c2eb07c533c60fd820319e13c362db85b5098212f431c8f0b811208f2784c5770af21fd2783c5830ff93c165218a0310313c0e3698ae29e03261c4e78a7707322b1277fc5c11dfb044c2da4efb8ca63be62c088a29def17042c74ef58be6205a779c3890f753bc6342868105420862656ccad0ad93bbe16e844e9ddb044c1b143e387c63bae101831e9dd30b744c34ee7966e159457347ff8ffe255a772c23b003a078c5de4ee397a21f3a770cc611c9a3b7e40789829dbb0b741c0844e9db70c841d98e4d08a205cc05381951db3055c067883510a13b5e213834a9dab19343b288a312f61f3a769c831019d3b462ab84c49d9f349455f4ecd8cb21a82765c6830e761b3c5a14ec990e61fd432982629d8f123c23a4ec58cb21a02761c5490ad910a6215842910313b063da83629d7f033c400883685230bc47564205840a0f7416c825905213af60a98b7e9d7720d440d4eb9813202543204a3d947a005c0098015118525b616e896c9d6f0bac4514eb59d520552759c7fd10a10a4638c82909d6320f44134eaf9cce3ab6451897a8a7f00ec29f84b10016233a755ca9f0c162a72604cc090fa53aa64278b649d4f15ec2d24ea5871e0e1453c49dd87b62772751cea30c1a18445814ea39622182c58f4ea185e20d2274fc2670e093a762fa8b1a9d3718bc31880169d33152c2aa84ee9d2f39fc23885b6970b09d45c245638ac6158440c4e95882a0eca271c4e30f553a4e07e85a89d233a4453d839314bd3a461bf837d14b53a3e55e871515713a362fa8b1e9d172cac3648a929d131d2c03584970d0d3a1e11a86aa9d0b09d471787029d0738bc3804e81811a1544384898b04ed39fe021803f0b6d39f60dc81229cf715542664e798bea2c5a734ce691cef106c3e94e75967a1c545954e738eae1b92738c1b502d539be26a8a409cdb2cf45958e6b87c233e2734cc87155d286650c8b370e2a2c926efc02f1bbd399e21387d29ccb2b4455d82f1084e0ec2731c0890c753986017802d0679397e334863786021eda319c637011618ca72ec087010618ea72dc6670f6d39660dc811e89d3121c2744e578372049272ac6630d41394e36286cf164d329e18087b703d20ce20fec09b009d07861788647044a07f412f834d03c2226a652cb6314f60ddc52d4b63871a0dd452f4a198e1e1c7c5914a158bea2c4a508ca6901fa2ada506c6670cd2007a504c11906c528162fa88c293e311ac24589f093cb006418189e494030f9c38f89e913fb2d8c3e249f9861e00fc020836693eb010c02086aa8b3f167c1a649f18e02262c3a9497983ca25e2437c36b07360e5c5388abf039221ba4f6ca5d07322a524f4c2071789279606f89e1867a0cec14f821a93bb0bac1c089d9840e0c7a4ebc5cb0f7d273e20a8375089d26de2888474932717243df498b8e020a64384498783920e3422b4979852a08624b6c2f1082a0dd4114834912cf30f422749658cc6329a4aec6631949007e4e3801e92ab26cc4aa4953935e254a4a8c9a312a1253e4e7894e929b272c4a6494b93a6252a4a2c9c3128924e64d589389223267c488490d932e2432481c9bf120523f64dd88fc91f3266c47c48d9934e2362461c9b71185023e4c9808e9183264c46048bf932222fa01ec02b007900ce4c4803291630084458404f8056013a026c02b0099012604980488097024c0254049806a0122025c0350095023e4c5808e802f005c0474015802a023a009c013011d007e506801e92ab27e400f495393ea007a4a8c9e9003d253e50a801e929b284400f494b9432007a4a2ca09003d24e64f8801e9223279400f490d93ba007a481ca05003d23f6500801e91f3278400f48d993da007a461c9fd003d23064ec801e917f275c00f4085810a007a041c083003d010e021801e8083010400f403d807a007a019c033003d22c64c3801e810f021c00f403f807e007a02bc8b100ad002e458800a902b22c440a407b920601ea40ec9391039200e49c8802900324e4400482b92aa20aa3fec9550ff9217e4aa885e907b255441e483592aa) (q (ReplayFast.packedGroup 6 0x106c2ed858516963f5c3e84b4b863a176c2c283a50eaa3fd47eb8dc50fa631843048f8d0bce17a42c9858f0a5611ac3f580e301b22d2c0b5805b0116020c7988dca9feb176c2c28fd71f7e1f4c0a586090bd13fc630486111fe13fce2e48f829fe33dbc5874fef9ba61fac2f44fcd9f9a179a18ec31d1f8f1f043f64f3d8e521a0218ec31d1f8e2a3c1c08f3c9fdb25e43834feb92f21a0a79ec31d1f8e3cf45474fe9898225327f3c48507653f1e7e3897c9fcb0c243db4fe38cb21cec3414fe19672191c5934fdf9306203c7eec41b1fb70f6c7264fd98aaa18e27ebc3811db53f561838fd38cd21eda7e8c30717490c7618e8e769f9f1fac2f64fcd836a17b2292c5250c813c6e11c86aa8fd7061c05980e8863b0c7417583a50c1218343f58a8f168a2c6c2f4814b08363efc78d4fcb830e165a7dfc2eb07b639341d98fb5910a22d278dc60d16361844586860900f229cc1b785c118ae312c5fe47eb8fd60e2c3dd8959110a183430482eb1e362a142f4814b083634ea78dc7eb07161eec4ac86150c2e183418e858508363ed44fd8a3b1e353ed6442860905d617a40a58d3a98af37142c785930bd2179c05f8187016605ac235852b0642022c03e83d90a2a2ddc3e447eb8c22185430b8609063a0bac62b8a1314a62a443f58a75161e0e24779879b1dfe25644ab8ac3110a2de42138b711c523ac41a5834900f602b405482291276228c1dc86e30ee1315e30a86170c1a161462b89fb14763ed262bc6110c120bac1d285e90bce052c62b83891de63efc4ac8a1b146e312c4428eff0b82289c2c785931be614ac05f8b4b07b20c8c3e482070e8e28fa62bc6090bd2052c2f38dc50c220e945108c571506296c3dd8eff0b82256453d858f0b2622146f9846b0a56038c06c83d902d61f240458b770a293ed67da8a849f7f184430482eb07123bcc4ab8b791f7e00dc01c89db13ee0d3477f89e69f7f0e2477986150c2e161478d482585d60c841d983b1018a067c412431d9f7e39dc30689fb14762a145798b1b08360c727dfcfbf1ced3f2639887c89f7f0bac3048fbf151e2a042f4814b13be266450f86150c2e106c3e88fc3114a3f1e61c8fc59d4a1eea7e1c3b907660a0415a8f409f83149c3fd4fbf8c7a182417585e90296106c1ed83b317be22cc1c08450863b0e24779895918960c727dec1fb06453eee398868699a70bac1f28cd29f73106c7a7c2eb1e9d3ede12987029f6b0e2478d87ba9f670e243dd8ba31e493dde1c48f7687d30fa43e2828307613b5e1788ed69f63106c7d34faf81ba06427d6c3b1076a0be40ab4fab8d921af43698aa11546231c54c4fa98a5215b27d3c3e11a213e965128013002e00544884f0d9d422a524fcc11306ce0d8c18383091e1a27e27d1c5ff1c39231e32c8c6688bf1fec40d88c708bd19be40687d2890b066c054815688bf3e6c5b284a70abe1684337845f0909157e2af84a709b13e6e0d2860f16c92fc65f883e716021b2459582eb064202fc2cb84950da62bba7c8cbf1064133ce00a88f898af2d3c1c58f9914b52f8605380ce971f00544a6407995823e4453940058c0a0bac1f387c50c062f8400287d312fa25ec4c08845111a22144858bd71b7a0c841d983b103f6029c75c87fb1036207c03c40058f720bac1f3861118ae33cc0028a27146e16fc6e98bfd017e2e3a679c34517ae33cc4d040058c2e0f9c3e28be10c0618141758f9b1006001401b89e710a60d2c0ab889718b322141d94c578c7a184430482eb07ce31647d18093146e3bfc6e98bc3143602fc0798c57025d3e8e31e86110c2e18241f387c517c2180c30282eb1f36200c0028037006a27dc4298eff02ae276c1d9812f108a229203ccf7911c220d443d807897e72fcc4d0407980ee01e40cd8195019e098c3878641025e011c2b34c5998b226c477f89949f4328cc4d685db05d60f9c7d087d312fa25ec4468899110a0d2c1d9819b0c063de27d0c9f3146626b42ed82eb0c223e6c7cf8af1181629942e38bfc9f3f185430b82eb07ce3e6c4b78969111a2f7c5f3832107660ec43e88f9d818220927cdc6150c2e0bac1f387c50c062f843fd881f16ca24cc7cd87d112fa25ec44688851ef20eca7cdc2eb07ce1dac15a876307621c94452888d13d12f861758be09d773aec0674f998c12184477f8a829f2f02942bf85a49f2b1d945984f938abe19027c8c6090c223bfc5864f8f817e374a7c6c5bf0b9a299a7c5c025004600040964f898f6a1a8a7c3cab314ca3dbc5784f85892a1a227c1c4950b1d3e066de83e31eff07ec5bf4f7d8afe02a42d24f7b891e163a7bcc2eb07c60c8440180a710a6055a7bbcbf11e1d3dd6426881697c30f8c1418be111113dce37182629ee3032c1924f6f8b8e3bf27b6c2eb1e4a0c840628156985318846144f6b8a8616823b6c62119021db27b4c64715493d9e553875f15453d965528759154d3d8e0e48a5c9ec317142da80f30226341c54a4f5f8c9619243fc4f5d8c223cba7adc5770af21fe27acc65b0d053d5e32c8ecd09822ef27aac1eb04ed3d4e3fe819b10a2055a7a8c88918962f9c63087d3161e18242e385b517fa044c5614bfd912e25ec1a587d301e62ff218ec31d19953d3e1ed8f349e9b15cc5884f4b882a2b127a4c3070612252a7a3c1131e853d1632b82370b7618947904f438b8a) (ReplayFast.packedGroup 6 0x30c62b44678b0e119c32a885498af00145498b471de6256462589570fe22c044e882eb07120f6c19080c51f66295c7bb8a17199607ec0fb873b1eb22cf4233c5fd0b0e206c42a86530ff9030e0028a93168e0e245a482eb0fe20f6c3648b2b0f7625644b089631896310c4078ccb1f3a18247a48a7701863bfc56284151a09030e53b860907b60bac1c48c4b064202fc66581fb03ee3c3c442873b0b0a295c50b89d1074a3a8c58885db18ae179c2f485970f92172c279814b031211dc5778ecb167a0ecc78f841701863e6c3fc84a50afa194c2334ecb8cb63b2a78fc14b0c260e941d984171f3620cc78f80cf0db2028c6e5808b02d53d261ed82eb15262d1c1c48321017e332c0fd8a1713a20e9409381c91c9a261c06083a30826105420c8249158a04bc0798fa10b36041c1b1883b1e9211643fc4fa18c123a8c62b8597092a175a7cec00515262d1c7ce8fa09fe30bac1908fd7817e164a7d0ca7707120f6c1758fa10b82164c05f832117463bca7d0c3db07120bac53b8585142e2744588853d12b2255c6258c7f19960c840fd80bf1f2e164c2e58aef0302033c41887f51f3f12947944f9d87b633144ac89631896203c665824b130d3e6605f85969edb16f42c74edb814a041218ec5c10b2505ce4468320800b05cc002831d0bfe2a0218ec00502e60f9c18e82eb083617d45428edb0fa631843048a83178603cc7b68a5b1f3229ec1b6834b16f218f445984509edb049c7f74edb8b0a3b6c1b5838314b63d462e687be800b05cc18e8005083617fc7a885f515e60e0476d86050fa631847d086091f0d3d462ff83870bea3d4476d87d29ea30e1c76c86050bea26b44f98f9e9e9f0e1c65d4ed98bfe28ca002c17307ce0c7417585851e9e183430b841b1ea20e04302800512de25a44468bdf06423b641d94f518c1a16141c38005070e25d44078fa69e9f161420d85f51fae1f4a794c57d0b411d8e6058bfc833702642b14173863a0bac0b98a1f13be106c1ed87631502066c304860d0c2a18445418ec914b6171c7b785b514f603cc1b68bfd0696312c442889f1e4a20944c187d09d930e0c7a7419b83363aa62f88a848337106c3e98983101e3f7452d82eb07b625ec44283b1076625f44ef8999143e176c0cd8a831d52171c1b5836d14f63dbc08989f90c5207f40a2814703160732754c2eb07b6106c3e9897b110a0ec44c1880f12fa22346de8f2d04fe3ca24fcc5cf13af0e643df419b91ea22341ed82eb0ae616847be8f2f10ae11940cd81df0ff21ff441d885102060db47b64763863a05cc1d287630c1218343088a85150616fc5e185e90b2606c405b87eb01c605aa3b1c58502e60c74548841b0fd22a344ef899b13320e943e9897d12f626044c1888d11ea242c4078fdd14b617343b18a851d5229ec1cc89d703fa29fc2b28ff515063bfc4fc81130b6e30ec7ec4ea985d60f6c20d88850766054c0a783b106da35046de83210562076413f8f9c93af0e644eb47639306203c7ee8a5b0b9a0bac1ed841b12f622141d9814b0b0a176c76d85ed0bd2164c2c7836d08d6154406c8dcb14f63f5447c4173863a0bac0b987631426294c57f841b07b60e047a78a751d92183430b86150c222c3c7a88ff10b8e3c945618ea916e22ff444288249d930e0420d83db139a294c50982eb0fa625f44bd8983111a221440783e31e4a36f419083b30762113c0fd80a705aa3b227fbc39918f121e62b985a08ec70bac3f488791696106c1ed838105ba113c45b88b5116622344428be7064236f41f183b30fa61f44618817503f6067c30687630eb227ec51d8f1f16c92d2e57d898d8be22c6243cc5db131a2d2c4be897b130622144078ff710f13ee62e787be90f322341758afb1416271420d83db07023cb422783211b7a0ecc1d883e305aa029c0fd88791ed92d2e2ed82eb169639dc30b841b07b60e0416e87d1089e1d8c3ac88b7116a223444283e3064236f41d983b1014e05d40fd8bc69697176c1758afb1416292c538841b07b60e043e98c610fa230c43048b0b1ede171c55f8bfd189622147928824931b0e1c5a58fdf070e263420d8c610fa21d543af8fb9111a0f6c7a789dd1b7a2bc457b8af503ee3d5a7dcc8b71fb926361c3841b18c21f447a7898d15e12db62e18b6c96973ee457d417385d616140b98b4b1426273458e860d08360f6c1c087d312fa25ec4c1888d110a203c6de832107c60ec41d98fdd089e07ec0a7815305aa3e727fac57b0b4a19040798c509e630e1c66983e30ff52d2e2c2831d0fd22d2c798897d12f6260c446880f1fea3fde20d8edd87b63b727fac88505d62c6450589c508360f6c1c08451089e0c846de83b307620f8c0e382d5014e07ec7cec0cf106221cc3fa8efb04c53cc65a5831d0fd20bac798841b07b60e0416e87d3089e18243068ea3116e29a45e188991dfe03cc1a58ab69e63345458c4b4b863a3f7c1c387e908360bac3e987d11862183430b89fb14762c641ed8fdd1f7e1d8c45b881d111a214c66983210182055a1a9c6610d460d4c3db4173863a16142ed841b16963f5c5298a130b0a0bac3e98c611862182430b8b0f0b7e2f0c0798f3114ea3bfc561836f06962ff47a88b79110a22cc0b94f318fa6185c61887d114a6284c2ed82eb070e0f6c7ee8fbf116e22d4446888519a60c847ce83b09697)))) (q (q (ReplayFast.packedGroup 6 0xc7a834c95108360c1446c442d885a38a43e8506784e61c0a819cdc512a5377e008800f001a40cc4a687b51bbe26ec364899aa0cb10841a4506389d624e2830c77318b9417e3dd894ca0bb06ec0da83d2a0b703cc0df813ea0b3072422888b71872346264fcbc9193d415e3da90558d42414e353877f04754146324864b0fe940ce3da8ddf137640cc018802b0022003c00690510b8613b425d89030d6623e2828c011001e003464f88f893fb27f419049cf85ba273a827c149028a06ac0e6504d8e561c02825c6ad003d41263f1894ea08f0d6c35550458fc6274a821c47f08f62dfa819c00d001e00448199041929e40fe6e2903d8bfe26ba81cc2dd11f140d62f888c2a0671f8c4e989b31b8a26bc81989a30ae618441738d77132e017c016802b0022003c00685f1118640d481c903b827e1ef40a050399cae049481bc1b10bd140d60e681a9205a17a2819c7e313a60044007800d05fa0c144888005134d40c62a885eca05f06cc220502d835e0732815c6111cd11cd639a873300d540a61cd902781ca0cea812c06700ca1d42811c4ad095e2d9a202c405080e01aa810c89f0f65406e14f901aa03f05842f6501d88d2133280dc1890821406607e8a76a02f0f4414b83d6a02b0ac40ec8260a02730bc1ea82c71c5540463d7831e8a3f10dc1e744818a3e1202807c64b05da215a5bec20116f93c563308f14a01b0fd439187c4a017192c17688a2a0130e5c1b0500180761fec80050078c5e1e3c3f0500583620472801c6630cca2512800c541034a2d927ffc34b056e0d327fec0c105de0c827fdc4911ed93fe600a8017007d3fd63b986a29fe316dc2aa88689fd7125c340461d8c3a1f3a7e1c0b101d13efe13f83b0974703246628ba306413ece1c180ce84ff075c13f82629f431b045434f9d8ae616947bccd270f753dde42588fa9e0315cc0628f009ee315cc3ff4f6190fa25d27a7c153029e033a65dc38319753d262b98a8098231d146084f318d5a2bda4f4c03b006e169a1a9c64d1145030e17583e51ee1013e0278aad13d2030c79883530c1218343088a9f153a17fc54d85bf1ba62f0c7f781330f7d0d4e20d83e114f21f4c4bd89831816203c3e285ff0e162a6c1a98a991e1a29742e6858f0b2603640718a25133e1b2c35f8aa115461964341848f092e2444109806a9e1b0e347d8435392f6302c2ff8a9b07c225f444c841b1fe62a8467c8aa51e1a1dcc1a94f0d8d662a8a1a9c9930cc21a8c1b5835304463c32798c9e91cdb1f043f749e9809e2ab453c8aab01861fa455389e90c12184454e8e6d1e1f1b4454c4e6d8b8616cc25d86b9154527a653c89e90da239b2780c1030b4939b61b5841b05ba1f4c4c1880f1c4629747dc8a9893d329e4368841b0fa6260c4078a7905ba11540e2844f07ba0f7c711897f128625f447a8899153227a47368a9b14ba106c35c86c515462a847dc865913da0bc46a0834b044603cc3538bc9094221e454e4e6d95320b7451189e3133a1ae43628aa31542264c46389ed0e160bc46a087a1044e158a4f4ca7913d21b145504e23871a34160e484548187013c53c8aa90da6030a62bc2f106963ac40548fc28187013c5548ea5009e2a645548aad0f76255c5bc8be70186297420d87d318c218247b08a9c97e308a475040c3809e2aa40618a9b0f76258c407895717ce2ab451189e3133a29e420d81c91a261f4c618845507ba185c16a8f4093d31d543ac875f154a2a8c330873112673fac381488f8b1e20b6235852b0935030e0278aa914f2030c3648aa08187013c5548ea5009e2aa45568a7901860f8a392c5e908bf1fac2cb40c395522f8c06143e38da62a62061c4951eda2a7420d8c60809f0014549804f07022a4c0618b4707ce0f8c5958a0113d22d0c44888931896310c4858975116a18143e28e6d0e161c9422f8a768e4b17fc58089d30b9a164c2c780d90d662cd43b986610f6e2d8438181f113e9117e2ff8b0113a2180c52b87230ff6285c0e48fa7130e105c20c8b6508be325c2e4860f1f262bba22fc5ff1602164c05f824f02610f8e54980c3168e0f9c1f1888f111222444498c4b105a31fc6218975116a18143e285ff16021c2c52c89d308be29dc2e685930b1e0364071848f092e252c03584a58cbe084c341445f8bfe2c047f98aef0c060f9c5498a57142e274402384a5192e3e9c4c3841708320b6422f44a58bfe2c047f98aef0b2602fc0e48c9887c70f8c233c5ff16010f8e1f18a9301862d1c1f382eb0b0a295c50b89d108ce173464b8a770c16184c3078e230c063cc47bc8b65082e3efa233c3e71fe10f8e3e087ef0f362a4c0618b4707ce0bac19080bf08ce2bbc2c283e30cda295c50b89d11fae173464b8a771c460304301881f1f0224cc2be84a50b42371c479865318161c943e244678b922e2a061c3890bfe2fc2027c00515262d2406187e916863c7c54987e916860b741ed8f0115260e041ed8dbd03ee0bac19080bf0fd22d0c52b8a1713a234145808f4f14ee013c4598f0f05d60c840628f2507c6119a027ca9305ba013c2e78c569a0b34145494f1f8d8a2caa780cc4b116a261c7808a771f72315a787cb3d1de71cc47ac404f952629644c384571e0229dc0df81491f72013a765c80f121d34162cb849518af1b4457740c3800a2a4c5a380c30d922caa061c0051692) (q (ReplayFast.packedGroup 6 0x416c0478563132e00b40159071824a40ea831c7bd027d416e6ef806100be07340d681a92145315e4d18563132e0ba41b6805f005a00ac1a580f318ae050281cc9a3011e26cc008800f001a25341b687bb12c2242c4ab8c7f16f2158c4cb82e9062237144d7899b073e40e482d841d044e0d2282dc9a306da0ba404789b30f7625646258eeb12ae2de420f8991131200847a050398ae600b4015860f1bce416c7974eeb87d63baa142c3eb050a0c7a81ac3ed03020c8262bc1bf039a06b40d48d6a934f268c2b1899706da0044007800d082a0f6c4d3895318ae17344a687bb12ae258c5bc880f1d42423c2274c57801a004400789a71bb2254a4d3c9a70a7a272c008800f001a1f8c2ff894e934f268c1b683db12b2312c6de841512ae2de47508963101e113c11f899a811f158c4cb89a306da0044007800d214a26bc83885c7129a1eec4b1880f011e269c20a83db18ae333c4e981bf2071023e04790350352418a84fc7750fe5418e2b1899720e2171c0478111062200b40159044a06b268c1b68563132e023c85289af0022003c00690710b8e25343dd9063087640d44e95063811e022418889a31bbe018402f800f07ae0f4413c8411213e108483189d2a13f158c4cb89a306da0ba4008800f001a41c42e3894d0f76258c407895716f235ac1a581bf213d418e2b18997011e0044007800d20e2022c03185c50ada18c43f087e50f0a007c48184c720c532766ef806100be0044007800d07ae0f4413c84110eea1e143f1801f193a240a6b5c9a306da377c008800f001a114466783d91ad541c62b18997011e044402f802b005a050481685b4811f158c4cb8011001e003404790a512a540d64ab8be7134610842cd8e270fa230c44d1836d12ae2de41748e2912b2312c2108563132226240108eb116ca031478883eb0641023e4d1808f13a610842b1899705d20db44c889890022003c010800d206a171c4a687bb12ae258c5f38b79101e389c3e987d1186218f4714845116ca0fac7885035801a003c008903f129e268c04789d30842017c0e68563132e0ba41b6802d00560504079834b1132227c4be89630fa2417c4e98ddf0022003c00687b711f240d44a28c470cc226ec3598902a06b1d643f489c6811f158c4cb808f001a004400789a305d20db46ef87b70c8640d42e385c1129a26bc3dd907120f140d6018802d0b2a40d44d750a387a21f8c2085035801a0044007808f0c4e40d2850c2c50d513bbe13983d6993b1ad44a6408f9dde017c0e68c9d07b2023c85190a0a14b17046ec50a38f72158c4cb89a305d20db4188802d00561eec4ab8b79069603cc822c39f027d3276777805f039a0044007800d207241144a687e5193a007a81cc9a305d20db481c909f069540e6008800f001a226444f88b712c6113c82f8011001e00343f39039003d42863f189caa13f158c4cb8311005a00ac0798141027e171c1cf4eef80be07342b1899706220184008800f001a253c208808f1dde170481e4eef8ac6265c4d182e906da00b40158011001e00340a080f31dde25341a5909d913e258c5ac4eef87de268c174836d0022003c00688f9069622643f388b71dde007a047c9a31bbe0184008800f001a104c20a88d9079e023c3f0509b84e61c2284cc2cf0889425e139843907ad42561f7842105d20db44be8983111a2264407831f069208fc849c3ef089d424613c83d4883f0ba41b6841f02020d2a7bfc2031efd3c8e1f68f22a11f09144cd4c358f7630d422850338c42129c2d04ccf86da1054667408f8592023c3c58278a0031d643e84d6b87a223620d5c1ab0249158e008800f001a158c4a689a305d20db40e48cc512ae25844b18b791886203c6b5834908aa23e41218131019240ca6b5c00d001e00444d1841511b210844e9841f083a104c2b1894d05d20db46ef8991131200840318dc5135e40045d185f10bfa18044aa83d907d6230c3fd8627079e2d942f387e10a6e35aa846c60b1a49158e006800f0022158c820508b8fce271a79ac60f1f25158e0068011001e422c4aa85630b8626ac822908d135e03240e489a306da0044007800d0fd2007c47c82dd1932115462188ba8ac7268c1b6800d0022003c8458955211a26bc82282e91e6a0fb41f587e313a61fa400f81c9211e03cc07c8991131200440078021001a17c478888c30b6e16d42aa86090c52023c153856316ca190462d8c68a08b41144d1508f801a0044007908b12aa42344d780c90392268c174836d025621045bc834b208b1084822508d8b7e3762845c011001e00348199001934603f40e482e906da264401080c90ae604ac421884118962de463f832106963ffc79785a70bfa18041f59000825b04b444a834ca11308a4843c4a91c35421611d86aaa0f71da441147f7806200bc35e907a885f094c3fb41a3885e0d2c0d187d2a1070b1413c5081885e03e41a548ad900622b262bc4271322262401087bb12b2255c4428be716f2318421587d11862315a83fc1010b4941f62dd85bd098d3276018802f0d821ad464e507b993626fa83cc85512ad41c6008800f001a15d42b99070a0c700c40158011001e003435b90629e5b179c5024e2588323cb2215c42b1c4931a63b08c68a0ef060c83ac17d08a141ce2e285b4a0e3255431388c2a0df0f843e2506d87ce25aa835c20907d6) (ReplayFast.packedGroup 6 0x14cc24d45a7801a2df44a68ff31272169c39d801f0f6a010402186a70d6e240a5bec5a70e7640ea4cbc6190f9d222e2e580e88fab00345be45a7801a222c00f87b5007e010c3e48fbb118640fc3f1894b2072169c6ef85bb0c1a1f544aa897d0af623d48208939132e1682820c00d129623042e485930b1e063c197849100d62444200800511b1265e00687b50082010c2548996a07f2534445903ba076007a81ec52b0a2540ee00687b50082010c35a89969f77003404187c91f76222c00f87b520721f8c3ed894d13ea1ad44815039801a020c04387f10c762df62df8e7e91170034041803f0086021c3e487e50fd20f644a5894d1bbe2df47dd863b11162434819c39120b13eee2f48ba91cc306240b54b7d801a23044a58ddf0086230c30687d312fa30e429e891105fa2df482b88fd0d5e240a6efc42120d12dfe3aa86aa92b725f41bc895a96fb1cec00687c9080a0cbc24b859693770a5413b45a7801a169a4cbc6a7120523b6360801e8d4b19843c286aa8b4f1d543af89f51205150610d833e88ff1b1447c408f88fe11ec5be402f801a010402186af120619843b986a48043169c2a085a4802308041768322801f03f4095400d805e26ec0478011001e003401088ed132e0e645bf499f8cc21e2483348ed805e26ec008800f001a008404788ed133e0e5c5bf49c78e460fc43e2499b8362047a476c00d0022003c4cd8953004223b44e34dd98c3224624e3c12706220e8c010499b93360084188812707460044006800f1bb2271c2ff8dc49bb300bc36289ba9b8b1fa44a74c9d87d608241934c0d8952274e2bd860b0b41272e08d89b38c5216d24d7c4c70b7523b63de8dd8915f12844764431915e10c24d5c95717ce2ffa4c8c11b06d1262647a8f5c805715ec015490f8eca1f42169c55d05a61eaa476c55d09d500c6169844e80430044007800d0042272a016c0f311d900ae30c85a4804300844e9800f001a00447304021801a003c008903f129e00bc4dd87e9003e00844cb802d0b9e26aa010cfbb136618446e289af0ae60044007800d207e253c3f4801f181a244464e80c9039218044878641004204ac7bb8f5c80430044006800f0aca24e42ae8611181a24440478c9d1bbe00c401580f301f60d8c2098021116e23d44754021839226240108e4d08aa0fac16b819a921f37144d78fbb1366003c0068011181a24440e480c9207e253c3f4801f011e32746ef8991131200844848905121e21145f3880f025603cc07d83630826393422a8c6907d60b5c7a04fbb801a003c008903f129e1fa4008800d001e007c01789bb0f7e170c4d5c6c31355398681f90489c9f18643e949cb9396253202fc57b0c161692016c05f005a00ac8274c9d801e0034008836b181a24441c088f8981b377c73049cb933600bc36489ba938715cc2d341998bce15643804197832e06643e9442f821e0e8a030cc0d16dd00be018802f00c210bc4e3873b0d1110be008800d001e327415bc9030d7223e2031c2cb047901860318fbb13a600340078011129e0adc4e58e4f1222377c030805f006200bc34484110e161ca43428c9b16de270c321890312e225a43b2892d17ce35f437387d1085e23627ddc2b71396422c3cd80629c9f023c6ef802d005e0e5c19e406380c200c4031802f0d121a1432d874e9ad71f1464fcc0b11691fde3ac8d7c856f0044007800d0fee23e2155c23d06d1076e15b82aa83ab076c0ea831e85570aac2274c578cb63eea047c99b002200340078c571376023c3fb894c993b00c40178c9a98af0044007800d011e2dfe4a686c911f126fe17a8579114522760528b7e811f2274047899f1bbe00b401787bd067926a607e8f2e9347226447a8e4e913b00340078011011e267c4d1889d05e223644d4894f1bb240f24d4cddf005a00bc4d3c3ff067d2276047899f1346377c0168011001e0034017889d082a236419f83ff2081227644e808f133e377c1b58e60913b023c4cf8ddf005a0044007800d005e227444c889f116e258c3dd89a6913b0044007800d113a22dc61c905f13460d241a580f3011e267c6ef802d0022003c006802f067a0e6c47c890d045203f44df8c9f12a9269e4e5833d067e0e6c1ec8d11121922764d1834b01e6023c4cf8ddf005a00ac008800f001a00bc19f83d908a206fc0a081c91219158e32187b6811f268c4d389d30842158c047908f1306203c62b408f811e26cc4d389d320e2268a2b1c08f1366269c4e98611134610842b1899705d20db44c88989005a00ac0108c9d207614f44e585cd0b9e26bc4d585731ad6225c44e88991896216c45b897d20ee3cbc81985fd050a1f5c07981010ff604fc5b281bf135135ae4d182e90ac6265c64e89a713a640e4210836d00be00b4015834b01e604fc0df81cd0352423c4c1880f1ad5423e4d1808f1366269c64489d2a077268c4d389d3011e40ec4d950719132416e4be8c88a077255c5f38c88a07340ec0d68563132e00ac01681b7207140ee0478563132e017c016802b001a07340929039828204fc64ec7bd2071269e0478563132e0c44016802b0022003c00689a711b240e482d8c9d087641c264ec311001a004400789a711b240e482d8563132e00b4015903b211e02240068011001e269c46c808f0622395c0d88c9d0fc1423e188800d0022003c4d388d92072))) (q (q (ReplayFast.packedGroup 6 0x28b268bc0a1013e345a875ca2121d61b1452650eb944236cc050809f21cf439c3d54db394aa19b402d805d0ea61d445148a210e16357c6d98a249abf0dd410382e907de357c5b74db380fa01fc04085f51b6628f2874c60919b9439e3b986b3148936ce3d190e5089a016400d85110bce1c242f68db31ce1439622688e6a1c7183464350e188de131a3cec42111f623d4407890912fa1e7282dc8f520b5437e5f187cea1bb0fbc86dc2e9064127c624789f0a1b300640b550d78fa63dae0d085a49e53027404d80590292051c05880ee9cdf0de41a74d9f93aa02444c78d9585ae3ca26c9c1eb07ad35365e584449a7b11343aa875912662922698c0fb0c461692694c5451ed530a663f8be7185133de10a833e99bb11342f487b705fe367a664c7b70176367c18588c099870fc42274baf85fe0cfa4bbc421172523ae28885e6901709dc38446f981922872226c44d1a9a290437c8a5100ba436c694805d0102337452286610cc614544bb8a5511d6330c4058cc891d734c450e8d4d19ba29143308e6f1a7a2ebc52086f914a223ac7a18cf691d71be45288d4d19ba29143308e6f1a62287469e87bb12ae31fc02e844d21b628d4050809b147217442b988ea975f33745228baf089a28d437c8a5101e604347ce8a389a7b33745228baf0df234f45284d3199ba291402e8d4d089a436c37c80a10136049c2ea85d9097613aa66ecd4d19b933ee19e80b11bc133ae23884c6998f11c42664cbd86ca0d8c0f7806289ab0a24227444d889a01746a684d521a21be45288a410142026c65e8a3909de12ec6ca4cbd8df229442268cfb14b235345208977197a2952226c05d1a9a135486884770df22944520897714aa190c2de85cb14722874675844d198e1eec4ac8957122a2f9c33b870b1a6232f452c4d318df229446a68a410142027c30886c1149a345c3e74ceb8df229446a68ceb148113566a685971482163c69884d49b17028404d849509d5360e0b483d49a7b027404d836b027e042c69e497792ee353637c8a510cb2353452249778f8225da699c3e7064134c637c8a5119d719846ca43f798960fdc0c0832692ef290437c8a510d821abc5268a4512ee1fb266ec6f91a6125de330865919b9238647085669017202c4bb8a4090171be43608a508df31be44058a4119d628c47f985c3146a34cc6b187e321a934ce4058a410cb633ac518865d01023fcc51a805d0a2a01fc03e85e71a5717c451e4ceb9016290432c8cb9948a1afc5104c6598fe274a405c66d0df2017463285c914624344358880b1489319633686f90142026c02e90db101629143588a310b863192405cceb149a19b4330880b0d3232e4510480b8142027c02d805d10153196699847109d51e661ec83268df31be4526879919d629023ccc6f9149a34ac51a86591fe6360c52246f99a5628d42c780a1013e01fc04087e70df2290432c865b0cf21e6237cc7e714b21fa452a8d2b146a164c3df836b0df22ebc6c58c648df301746958a350b1e11b4336849b0f7e0dac3f38a590fd229542c980a1013e01fc02d80811b261be463288c10cd21d443ccc7990f55319652a807f00fa016c02c80810166036406f8a1d1f4a10440e483ef16de319464f84508df3028404f807d01021c2c38a87ab14921be433488c1016602c42f68d718c7216d2695d0d721b229046b8805d0b0a436469590db88da127286cc97721af29343f490d58bfe2952869c1690bd925de32c8976a1a311b424d50cf88da2df2866c57b1d5a393a865ce110475432605c87b69f7b0bb47de422585e6089483242fb90020bea707c4c50d41360670785a09a5f05240a380b1024933ee6978cfb0142027404d8bd309de13c451a84a108ee15cc86488f310b62fac4b0858b0f7602fc1b58cc71b0143262b986110b41431e2b38640a18b03942c950c389de407427850c187fe42fe17f83cea17b1c34372459f8f62167a85dc36500c60d8a85ccfb5076142de13a8706a16b0bfc19c90b387f60ff403550b18602197c19e83390d061a140c78533054601aa857c6110f9e16842a184b0a15b0c2c1868950a1570e6c02650a982c20642853c5d3009a13aa852c62902ca17a2783c5bf0b1d16062c08f06a1470bfc813508f89762f3c62e86a91caa043433280409d6b178c0ce81791d69422e51480150026005c4a850698d9e29ea82fc63d1869416618083030fa9415e3e88c31032e0abc5b2504f8d461a8425a82370085412e4df82f30ff9412606f80e702d940c681885e8a083287400a80170026243281fc2e906da0d2281dc18f01d140e65f88349069608a407e8a6c9ff329e45518a95154e25b454b4bf1960e2fc45654f2985b62062202c45b1e51003600684049f7700347fc4c11801a304239ac00d0e69195e00686569e4300347904f45801a3d12744c00d1d113a160068e84970b00345c24085801a021272ec00d1cb93a0e0068e8281070034041403f801a00fa043c00d010d010600680409cff003473f4043801a010a4fac00d13e93a5e0068e968e9700343a54e2f801a38ba6f0c00d1bc131260068c48975700345d54bbf801a2efa5c4c00d171101ae006806a96ef00345bb4b87801a2e1a6efc7550dc9169e006804100861ed435389030b4e23f46ef894d0fd2412a6efc00d0082010c3da86a71206169c35788fc96fb) (ReplayFast.packedGroup 6 0x24404d8cb90d05026e040807f00fa1e747d28cf5148207dc33f911a8123020403f807d0f3a3e94514836d013a294437c87bb12ae2de404f8a31144228d447385c51472107c2b982e912b2312c7918963101e31fc67a8a41089a2754050809b0122263c342868109d607dc6c584a1063e29342d083eb0bfa3c44307863d1b3e2d9420e84549443020403f807d0f3a3e94514836d013a29443dd895918960ba404f8a3119ea290422684950d0a07dc7cc832291cf1e7404e8a1d010201fc03e8fa514520db452887bb12b2312c1748cf5148211340648d4303ee1a1423b88e714411be604e8cf51482027c5188bd30142026c2788477010201fc03e879d1f4a28a41b68a51146a1eec4ac8a21073e239c79486f8813b017452a87e9149a288404e86b9148902763ce8cf514821134514809d03ee1a0c6b0805d14aa1fa4040807f00fa1f8c3e38445009e1e5451690cb0d45027602e8a55013a25f467a8a410fd2293404f8a310f3a288466e8a451a9228e43f18a59084218445ee87d71492358469e409d810201fc03e879d1f4a33d4520809f146236d451a82e906da027404d888d11320c8c6a180bf143a173c0a080f30fc636841a54cdd8fd21ae45264cc1813e27e45184a25989636f2473cc4b17d6020403f807d0f3a3e944ea8091131e162c3d885fd0c0233c4191479d94421e74512837514511e763ce8a39013e28c422680a10136330427584b311cd1e7667a8a41013e28c4226879d146a125487986850662165a3cec79d14a2027c51880a1013615cc3dd895718fe330427584a119ba1682660ccf51482027c6608a3080bb0174385809f146233d4520844d0d0217fc24a8a348f3b289467a8a41013e28c46da8a351a5a28e46ac8fb9143a1e7486a4d5994720e6c50e8cf5148211343ce8a5500ba1c2c341832921e51e7667a8a41013e28c46da8a3514521fa45268db901fa0724308879d1eb934b667a8a41013e28c4050809b0b8613c4660c48921c932e66c58cc0944b0bf487948c1817e32622cfc3ef19d1027e8888d8b089a33d4520868303ee446452a805d013e25f444687c30bfe28d44608a2919d228942cf8cb899d30db46ac48c199ea2904889911914aa17fc51a848f089a219a04fcd2d14a244446c587e714b2027c05087ab0eaa11346be87d1145a1084674459f9a5a294467a8a412222362c2268683042a1f9c52c9113099e01fc040848f1182037c6e98593098a167c11d86a6a237348c18f5119a2221fa46968a50a22f0c2c3db44298c0a10a288ac71b1031444e67a8a41089a1a046c59111949a1b44510510f8b2e0cc43db4cdd80fe01f404086090c16337451e4d6199ea290438587311ac1442e182843706c143d617e8113072a0d926d6c01901d1362e67a8a410e161cec6b0c05d14a933a66d78a289993006c0b54cc1949a1b3c510405d80ba33a2637c3e713f9091e1f387c480bb33d4520844d00fe01f4040805d1442442c522824714a21b4c3678a31149a362c63784b50a2a17d46648a3c848f28848858a4519ea29046da8a310da229343f38a59048e28a42cf87bf073233022cfca21089a17342df8a1d071a07242cf823710ce288467a8a411b6a28c450e80471472113403e801b091e047c7788597183202fc20981311b5a31822cfc5bf0b9a33d45208db5089a01f404086a7098a006c00e848f023e2f2c77842479442442c5228cf5148236d451886d1149a1f9c52c844d068635842cf82230d461a9c3aa84a10f9e25f447a82470b9a16fc87a8a1c848f28848858a4519ea29046da8a310da229343f38a5906863584226859f04461a8c3aa87cf1306203c122824700fe01f404087bf19820e6c7d284212125167e510910b148a33d45208db514621b4452687e714b20d0c6b0844d00fe02042cf87551d9a1a8c11d801d098a321c2df897d1132443a6b0c6090c2228e46e985bf0f7e35845e1459f944233d45208db514621b4452687e714b21f3c4be889911ea443c2e685bf143a28e41bd859f1d25443e5108cf5148236d451886d1149a1f9c52c807f00fa02043df8cc107363e94886c421207d442e67a8a410d7a1afc5288db514614426605906ea20f07b411d4fc78f963f1a874c1ed0f6d167e2cf8d2499831f9c52c836b144233d45208db514622874023807f00fa02040e48cc1144a0e5c514910710822f9c8718c8721d228f2883c131025e02fc07e8dd31471330650e81c906d633d45208db5146228840238b6f12de21147eb8130927f330449f510587361efa881c1e5043544061ff87c8915b22b41fc50ff8f361fca87ec5cb0b2543ee0728596a1f309d43814d07882a341a67fc45108ae0ab416f488191020b7a67accff19e93426174834c99ff342452c87e719fd332666485eca1ef228c47950f59d2628e268bc01b01d1342668487cb1a2e43ce22687b6a1e3109463050ef85120a3c22b50ed850e0b7a875c39506713e4e30a8f92a1cf185c85fc4250fa5356e6ad807f00fa0164040830506120bf45168fa501d2106c7648dd31469402630687ce9b670bf48044d5f83c6086a68bc30505fa013c5164d0999ea342451080a1013e29546d98d170e3e1c5452690e71491345e6d98a55144228a4210807f0f9601f42228d5f144a43ac52486470d8a293468b87d112f6302c49487c50dce0f641f08253217e)) (q (ReplayFast.packedGroup 6 0x46243189196897b005c25e8e9aa3433b24536519f887e04541b4513b8f1e44ea8cec5110e01466e2608042a333046c8b95197a31218bc009519593220da4801917322ee463c01f4991887e26428c9c3ef08a146462618deb086610d489c518f89821aaa8c6cbcf023245da274cda70b7a152c274518b8026005c4a55189823216ea8c3c77d0efe33d28c2c85f1035460e318811b0d3e16ea8c0c511219d3a1e74383cea2ff130426180130085391e11b8665002a1e3c723517d802e004c00a8954a2f708e432b85baa2f31b3c54451778cca198c01f4de19bc203ac032821aa2eb08e421e8360a2e71e3c3c88cf49d373a6c2dd517183fa17440a2516f827e06140e65093886e1f8213bc7050e0207cc13b507b8ed641ea44ecdd31e0e063c299806a90c717a42f381610a1201aa11fc3ef03b6113c18f8285047e08bc431820c8d2b108434a864f11393f061f788b712de25f4849845116de0a2482b817d1f8145b644c88570c9e35ca8b5c44f22d3313c18f5167873201328b2c5bf0b6538b62008e2c913b0fbc1b682e90fa225f44bd8983111a2264605880f06920d2c5b78285064207540c085271139458e16e8e229da31a8c76886a684e309c400a51618d922a0a8afc9591896332a8aec6b5160d456e3f2804ea2b30f540d9816ca2af1b3c54151558f92454e2019151880201aa8a7c4031821453627a8818a297108455a4d538672354c19f51498d7a2a0a8a3c38f150532de3e88c31196d135614784d4844b0dd4112514592f622146f950b7879642da8a1c0d921f9450689f8a870d7a2c8289fc6af0d922a22855cb290d922a4202cc059215542d602c90b4a14f016485350b180b242c2006c0590019304602c8c108e6b016439a465780b2195a7a2c0591e893a2602c8e889d0b01647424b8580b22e12741c0591d05005602c801480270164009401780b2005a74dc0591d351d2e02c874a9bd701646f54e2f80b238ba4b2c05912c9312602c8c48975701645d54bbf80b22efa026c05900992ec602c8bb080d701640354b7780b22dda5c3c059170d41e62b990790f7544f62bb857916d144ee25c86a8a273016403e8013002e005402186a8a26f1cac382414d90360534413513587063ff2899c6650cc62532898c65d0cbe2532897c2a1067d2e3e02c8017171d030606083209ba30164315862d1ba144b63fc87fb05da2752895c5330b2d44a62108b42a24f16c473e512588420d2a891cbe31c9d42ce02c90b2a243016427584e70b9e013288fc05916ee1c0a88ec5b30b76171408e4cf380b2005c679511980b2003439d8c70a227154c2f3511181620472718c1bb1c6143ce3da86a71caa4396166823aa1c328f440d50d588421f5a867c7070e020b2413b50cb80b20054009801711b142f638087050cd242de1638276a097197c10c50238a9e11bc2895005803a143413c500382320da27f5c01b023d3eee3c887e09ab306c46ac4f9983763d5e0d985e89eab05841ea4f29896e16ca790c7651549320e2b98c829e0b2aa41bc8a949e031f94553486390c62172775c64d0dc90d4621382f106a1042608480829d8f1ab45534e8784a61b9a740c5c310cd36e611c86a28fb3228c4bd87d89b6f0a7c1e74db5a0de203473b4db19cee2a5a6d0ca9705e22a526cfcacf14fa1acc5684d8b959e081c53e4d6386da0e0453d4d61952e0f847fc4d5b83920ddc0974d59816e05aa6a4ca9514ba2a5c69ec377082a3e9a696c6b10d5a2ba2680caa715461adc54c4cf580b2004c7dd4cf18d661ab45464cef8bce33762a385290add330620685e6997303241c18d0098ab063c2084bd387ae07ac11e4ba38ae6371c3d984af095a227c6b94b9386da0ba407e80c903922e4c44a812a94b3016400a80170026253a24ec4ed09de14bc24e4a558d662a0a528c2cd00fb016403e4a4d80b218c474d80150026422c020803f06d129261c58ba2800b0c44002497786ee25da522c3711b6d28261848a08948301640c3806a947b1ebc8254a3981923c0251ac7cb009d023e013808e946300ec8114a2d8622013a002c7cb000928a662f8f5693e311b44f84a21937a3c1250ec647217927561c08eea93771cf47f5453f88c614fa4cdc5591d01263e3328e86890319a485b445d88ba120228fc3050a3d239e32e8ec691a70b147aa48678a9e43823cec679219d1be60f289ba889b02dc80240a18cc2400a04fc059002a004c00b89028137234c0404091816e266a040c0590026005c00a89f480ff016462a407d802a3c8202ecaff16923d74587405b803a086202cc08100fe01f43ce8fa5012201641c2838314a2330450e40598122113437c8a511982287402e8a5900b228e46ad87b680b3016402d405d8df2294402e8cee80b733d4520809f14621be45288db5146a020403f807d0f3a3e940488cc1143a032404d888901420c9a02cc59b19ea290402e8a550df229443f48a4d010201fc03e879d013e28c46da8a3500b601645f387e314b2358c5ee8a490be23f2451e84091752311a37cc09b0122020403f807d0f3a3e94226853d12b2312c6658db081430244040807f00fa1e747d283db145a0c14879409d8c260684797409b889a33d452081f70d0a027c51880910912219a048c05d14aa020403f807d0f3a3e9467a8a41089a28a41b682e9013a29443dd89591896) (ReplayFast.packedGroup 6 0x4c8656a8005154d4c7e569800515494c7605b803e9e973d2c56d531b95b217fc56451e7a3ce2d1a98cc1b10b753d367a68b00a5c34b843e752959afa4a5298bc1851b394c5607185928333143c0cc531388364c463088acaa61f0e14556530da19639dc8c5530b831236721dbc5e90bda18ac6e5419d876e0ec40ce8156a6132c1c6928a6ca60f1ae452d530594ca3ba454042b3876e0ecc1598262a607004c0af92d900d54c0655886bb15754bfe5eb899c97e32b2c55a841517e14bf65588cbf15754bee57b8af1197e2b728c2c5ff15e1082e8c2820aa5f3105455f52f7882a2aca97ac2dd150d4bce1788ac0a5e30bc445152ef845a4bb607f8a30a5d715cc1788d76a4c3498455752e9816200fa973c3a113c14b9638082c90e0d4b8e5678b7115714b86970875f157e399c56a52e195a2399c55d52df95722a841b98320a5bb2c3c57f8aab183629d296dc0890f2d4b663c682670e054b5e0b28082a3570c248d552d58fc24b4e2f392d18aa6372a967c41b1cee3c4c1da52cd88422aba965cf13076109c633482710e0509ae0ad816504d601aa8d7c36906c246bc01f52c98bce4af42f6426b84d6020a963ccbf15a14b165878b33197e2bb26d0cdd51b414b0e58492af18c14b062138ab2a57f3b7c68952bd836a48520d5c23906d105260a489e50356051295dcad916662cec561876516e14ae657586cb151d4ade20d8acea56b106c56852b3905a179a958c41b15b14abe20d8ad2a55b081c55552ab802605aa954c08b1b954a9e953875f0eb22cb2953cb2f0eca2cda952c2c705820a92904d20916154246219830521214a1e236846b0e0e487c5b083cb0bde06ec94352a384da1c1a950c611161149e60dd9278a53f1edc94ec30d061639fa94dc90f23e94a0e3da866925054a665878aab1586291453a52978c4e16ca93ac2ff24e9421e5578a7d15b62a5c5638ad1159629841148611210d4a563398acaa52730f48b14d619ac22aaa948c7b71cbe0c0c041528f95fe15cc587528d86020c0c73f528b95f22c044878af6a5130e5492a52878ab2005a942c3db24f94a0e05e8082a5032ccc5a2927f8d7a2a4293ecad915862ccc5a0896d152149ee32186ab23d549e604581b31b9617ba93bc2f120f149d6859833ea17b39240094e9f859e3a7c85e5273972e49642f3527180261544869423f83aa08fa8d3cad716722d1459f91a71551355e1818d56a4df17fc57c8e1f15f549b617591aca4d716ec2d985c7089949a63ca80809ecb3d9455652678a5611ac24c526595a21d7c56a4bf1956a2fc4541526395ae2aa417583b29f172bac59886b7167d26567c58994a4c3481c5658d2514c134ee1758d3aa4bf193483c525d809e2b6a5eccbd91349496e0468440a4b3372c2358086a4af0ecc7da8d12a4ab0bf419e4d8b9b162a5a929d2530bd53c867908aa2a4a748542c952518c4a005c0098e7ea45748ac73b524f88d21312926cb3b0eca2cca925cacf15ae49263608ad4a48f39fc72e5245807e42ea921c38506da2b02920c1b3088548fe0278ac8a42b02cc90a523da3d22d1291dcb2b15de1ac459a440f80ce01a4207523987de2a8291bcb2b152648d63598b34a4670c2c8f1523195da2ccc35b8b40a1132cbc5468ae9157e29c48448b0aa45f16b4262522d95da1aec599522b9dbe3c32913ca19244e2ca20fac26f03e948a621c843b0029489e59d870d1681489657a8af724471acc54052218fa61f448f9875f23e9487e16782c70e05487653d916314bd486e0dd81b30bd5486621f843d0029485e045808d088548560c3816aa4270bac42350e9a1d21aaa908cad115463f6c536520f95aa2a9c7648a70a41b2bec2b98b0aa4172be43268af6a4132bec5538c1b14e1481e5658573159148162ff8af4a40725f43e94f959f2a2ce2900cb230eca2c828ffcb2923fb2ccc8fdc6b3152147e65a48611161d47de3088b04a3eb184458351f39686184458551f19dbe458a8f7cb2f09522ba28f6caef16861adc59a51eb9a6a2c8c3268b20a3d317fc57e51e78c222c328f2ca8d164a1b2459f51e38cca1eda8f0caa923bf2a9c3608aa0a3bb100c03551db8a5e12628ecc2ff0fd52da65b48348a3af01ac2848e82a3ab0bfc381872d1c5e3d568598f54a3a706dc0d883d6a3a30b2c22251cf836202dc09251cd8cb216dc2da91cb8aaa33aa8c5c0152315269e17f89a6a3930ffc56d51c7a062372c2f64f918b2e02fc7c851c58f0a1f828e1c7b706020c0c02151c18f6a0cf28dfc6592109249e4938840822f045c2dd51bd8cc21e1462e4ebd8b8243120a7c14f1d7946ee20684eaa36718c48d951b99b4e2f3c318862f19e946de332866312a146d6355917717c946ce317807ca363196404d51af82160e8a8cac309060e169a723c307046e37c42178360949b06d418283d71c620a5c13c44bd897a18c431787df0fb6391c52687b50101391e318862f0d3e08e472387b5060e466c3554e4784720da48ca85b1131d1a7e18480130472400a25ec4bd0032462434f843d087e45fa34fd18906121f8434f9002897b12f43f091991be2466c2dd44bd887a10fc3ee8e4722fe44e40438663097a0d7c35551ad87ce091c7b0cf61076546ae1838082a3530f5c1628368a34f0f9c70f4f298b7a3ca28d2c7e5165d468e2cb81350b1d465e0f98e2a9d37))))) (q (q (q (ReplayFast.packedGroup 6 0x2acaa3dc5e90b2e06cc90a5393a8f617a28cecdd10f0610e49c9919ca8bb143ca2e54979bba2b027dbc3e11816221483783b10e163edaa4ac36b13c1524e00a801711f9524600d8514a91f510488e5367a6ce2ceaa46cb051572520c535548b95862c3ca418a74a90b5214584548995a22b2c5639207197d521e98d92051cd64d9aa42ca6f157a520e0e4800ea903011c16f547f87b60e141758f90a8fb10e45c28084986f055c61b82dea8f748542cb41998cce14440cc4da982d236a46c154798656396aa3bc10d007d42de3ef90b70bdd51d607190fca8e74b242cb5471917a243a465c59328de163a40ac815119551be3f591c6a8db09b46c1546b82d2021aa34c5cb0b1d519e211819aa8cb144404254638c224352645cd7d19162abaa30cb770f91517e1c28aa29c73058471c8f54899b140428284cca8bb262c431545b9a4a2b12946c18b031a0cea700ce0125194cce530933314e151663568afaa8af172c86254558e5a1202a29c00705ee075c0ce54519c5e50d2a27c30b07a9513616383d0a8970bac42a5449913e0d3aa23c265079d51168e38596a88715cc55954419a6e4e0280ac873202950fe1ed8385089d50f656582eb153950ee3088adea873052c69d519d970a46744a68e2f0a22407a9f1c4a91d250c6e18d858aa7bb35649f144298c2a185c3028429102e4f743e85437810e1452a1ac66927c250d400a5181803a199c8c054358ef209c2a19c6670a22262a240c509090150c62ff89529eab0bfc7aa806aa85f0e34689542d82ce17a28cecb85129a199c8ce542b82d20c345cb8c1507ae50a6314827300252e16334830b1709348602b87fb11c62d942b38d20a84f10d421993e4a7d7199c28893eaa82f0bfc8599416a84b1cb428494238ad6124429a5421812a025c22a541f809e2b3a679c01319e54776a0b8e2d23b9507600687c8a837237c2b3541787a20f3c0b09416936f199c4db54198c2a185c5b286050ff5505e136806a87e7258c40783f320e9330e16c8cc2a2070a54881541587da1142a09c5970b961faa9f3c92927ce2ed266ccaa319b22c82a08c1190966010aa07c38f0722296aa06cad10eca2b4aa05c0df0b2d50267e4829f0e62196c10a800d0a12433aa03cd7d15915016496897e96b7172c5ad5403821600fa5cecc4b1816091c5e2870b173950066bf8950a7ff039c2cb53fd809e2b421c9c389072629729fdc259102d4fe63e987cf26da1d7c9b55363a6c62d1a9fbd3f315d92e3e21d843900262e3a9fac51521a54fce2ff8adca4e349c45cb53f185d22a6435f8a78971f10e421d8b8ea7b74f6c5b94b8f813e2e3c35e8cf2a7df25e438153ed886a10cc00a52a197ce309c8fa890f25410b4618583d705a2059c00a4d83861a360a9f5c4b308e94fa62f485e702c2141403553e789e6179a80dd01b07ad222e2cb888b0b1d4f464bc93d104314f960098b8ea15b0c1485650678ef2419a6dbcdb704314f8e43385ba935f005c67a89aea7c3143c3bb8700a7bf163c2cb80e50bad4f763b78822a7af46249eb53db8a16021a9ecc50b002d4f5e9e785baa7ab30bc1ea82c704f14f4e14f8410a7a30a7c1e953cf8cba197c01f53cd802e059c2f753cb96622a3c3598b26a7930fbc55453c788363d2a822c1fd20894f162b28adca11347cc84453c3950208a455953a7a4ea0bfc14a93a6a783010c01f85b8a77f2a043628af4a77b4d7c92e53bb958e29fc5728ddd15614e8e16493a2974f10045d353b98f9217b47e687b7078639829dbc6250c52005a9dac5590f294ece5768a910d962ca29d8c5ff15654ebe1d18362a75b2f9c63f932515de2c4459a8f4d197d4eae20a8acea64b4c943e751518f92122c8a8539fa73e2b9a9d4caa515f232e453753a7a1660f3a9d2c7d3273224649b653a3858a1aaa9d0cc8715714e7e57c8b2d16124e762b98cbea73708ec9bf5399990e2af20cccfcd03324b9400b539783e61eda9cac3cd0e0d368e3da85e51b45380e1858e02a6d30c2c9b453938c5a0c340b4909724e14e46544876515154e3e2b98ed4a71b4a9c3e7538b82c210429c4c5e70bd214ac0b0806aa70f108455e538582ce0f5a9c1c4010f914e0618687b6a6ff15542ac86aaa6fb0c2c33281f5046a00529bdc30b24d14de61749377957e4dd63628a7aa6e72cd49b8ca930d7e2bba9b7c6b915252ece3878bb31c3d4ab69568a9088ff11fc00f5269810a021c0419268a6db44a455f536b88422aea9a0d34115f54da613a83d6a6cf17fc57c536596721b245454a5594aa2c1a9b1c421158107d60fa80148f2f1c049728796a6c33d74583535f809e4c849aecacf0d8a29f2731c08d1cc54d6e9648592a3f747ec594535984720d829abd2e921754d5669f903ea6a72afc76e8a7aa6a31f3c4be88e90b154d3e96491c71b964d3604592149abb4b940cc8d5ca697079c3db534985fa0e5c92a87b703d22782844d089154d4d0e1f09342a68f4cfc57b5345a30a2c3a9a1c96d15654d062ff8b40a67f17fc599533d867e0ce41cd80eaa67717b47e68d9ca6732a046ee8ab2a66f1b3400f533597a232fa999c75f1af937761148ddca6630f841f78a96a32b46543db532fa59639da996cad316762a2c7868a6ea6570d840998368a653106c56353258fa64c94957532780fa33d41b353258eca4ad2991c555098d) (q (ReplayFast.packedGroup 6 0x106420b88891122312c63f890b116a379c22b8b6505b63c42a44ca750b9e4eb635b8aec9e2f4d1cab087ef2ade5584aa684292ae63c5c5658adb0c2253b45e894889e2f10a4aa6956f2ae655842ed8f17072e1efc2ff8fe795e22c0456e83e108361844a768c85275a25ec3d88969110a181430183e91fcd3c5e2ff8f16aae7196c39486810d06499c10b8215219d55c644c8ddd150555beab0956d809e4c6aab5c421190955862ff956092db2ad41f0896d150555a644c88570c9a5352ab3c215177955969339563a5ca1be43835561aa9a2b743f386b715f55536aa685ff2ab22b24aa283972abf0bf4207554da63655340274f179e2e2bc2aaecaf116022a6c532841b1fba556e76f8c60aab30e6c7dc554daa9a1f9caabcad52aab1ae453e554d8bfe5532aa9c39705fa3ee4207c40f0bd1554632d8d98aa9b1f9caa68429294f529c32d88eb0f6e0c1c1848952a94f0f849378971125a529aaa7d25b0fc155363f385ff2685552ea7f954b0bd2103c3da83031b3a019c032874f0bce4964340554ba95e55267ab87e088c30f842305545a5ee2acc53283772a89551e32d88eb252155165788ab314ca3e9c93ecc3d19fb0bc41bb8cfca4472d0456c83db244629d41cc927ca4470f6c175836b03920324aa244298852488c5948b330d5a2d02aa2c321189622d422b82dd1521550e57b94f915f5550653886c314c5547ea8f8974aa5f4bdca978ab2aa7f17fc57b5223a68e17fc91155338d6e2b8a911d22315e910a63f38428a35b2bd45da8af890030dac1cb839b235910a69a391fb2a662004a9f85ff08522c02a9fc3970736542c2f4953d8b8611342da5531aa622b22a99c8012a664d1aa9dc8571f8154cea998ad915fe2ca45a48b0f23f219142b98e7712fa25ec42b8eb705e22aac1cb8ac2aa6754ec2ff9532aa770dac1cb839b2a6b4c6c8d6c5ff2a6105ce0b98fc0908f0bc4451889712ed20069a395351002211c56c8aff16924ac45558ec918f229d2423c467100217fc214cac9135a28cc4f98af515360bac20d85e90296211c8d688850e421c8c4bd84291ced54d69a388012a6a2b6457f8b2916922c3c8fc8aab0c8a54e62b995379cee3adc4bd553388ce2b245788a9b05d60f8420d8c6112f6221423054bb95922bd457883e10c2218143018db50e463f9a400d3472a662002207c0eb06760cf420794baaa671efc2e385c32a66542a400c5db2a6a2b644e68a1314a62bfc5948b49161e47e495886450ae639dc4be897b11ea215c44285fd00ba168417882f705f2180407984ad095e2b0c60c8bcb10021ff416588531036110c24283dd03260ed412a8826aa6b176c98d9345240a17fc3028603160218441f08db50e463f9c3df4f178bd2052c78b4fe7935a28cc40b884d16024d143088e7712f622144be88f508363f9c2e794489fcf4d149fb92fb09521ec47f385a8aa6717a407593489e2f17fc9d88b0125ee0bc464483e11e2d03ae059818701d554c657f8b0125ee2a045329499187a3c32975d2eb14e954be1bb8fa6a8932bfc5808a8115e25124532552d8d7e2a1aa95d1f9258954a65658af11d92299aa93ca811d92296aa92cb052a471b14541552195421b1453c520fa41e2beaa8fc80f2609547608c90baaa372bbc3658a92aa332b3c5508b2b15ea29aca8bc41b1d913f7e95a8ec89f0f2b2454d8f871fbe35f2a8ac57319090a465498a871e9229ec3af8d7d0c8a0a42a89cb2b23ee2ae4178822906ea3502a88c36f070e297a4b3c967207d543e1008bc6a50b4a1456c4c0198022772a86c01311f9542e2f485e710ce49aaa84d3211685541e5a0875f16914b6e04592daa5c72f9c971550595b22bfc5a48a751556540e9588ec8aa0325ec4948e72a9ff197c31b52e3a5c62caaa7ed2a70eae2cf2a7dc2fd0f6e11cc2f354f98d6e2b72a7bd2e913c1524e0099492a6872bec9a18a80a9eb1f2c3f754f3987a3772a24c61124550526072839b0b9a052266fccdf01fa0deca2488faa9e3078c0204f499e922a0aa77c3971cbe0bf49a487b72176199c97454eda5861d9494a54eb80360472960d2c1159153a62d988670bcd539e588876516113c867908aaca9cb2b9c3b28aeea9c7480459554e195f21d9458054df95823d8617883e120de10547b04f279e4e2c32a5fc2dd297d53765648a9719722982a6dc5530a29307e2cb93ff1822307c3e454d9965e535e55f8ddd151953565968abd1bba2a2aa69cc110f921a1c14f8408a9a3019c28a54cf839229baa66cafb154e32e45385249a4922b3aa65c379157953268198a70a98f2c1c3ab8b0aa98b2abc565948314c1530e6f787c8a4b7022c92d54c1887a1f82a5fd43f1ec611527fcc31f1ff152f67e485e929770a7c0c4806a9eeb3dd42425413a826163a5e3c44f08a20aa40ca8bc6a9732a843228aa2a96f0f6c55354b5966e1b3c54554b380ca0862a58c5570aa611d404354af811602243c954ad95a21aec5634e458f163912a53d341268e4d9c2f3870f294d52ae05b85e8a9530a545c054a789e639caa52c64f0ca21fe45188f9b0b41528e9a093f70d6e4d1a981c27126060212739c64d1ce5262e287898aa94306b40db8146a93f48349788abea93b2b6457f8b0f158615cc1788854a92f525c598549b972e020a9f0c65b27c14aae0d481852555526656493c31d42) (ReplayFast.packedGroup 6 0x12b43fc88e08f33196c39886810d0607dc23b8f130f322444aae8f670ebe106c8d0479995922b2c5308a9701920e0c60d88ef11261e647e449118e62196c340868303ee122423b955d1ae63f943db83071222545c4864d73aaba35f49e3897d1ae623a444688f52b0e306c52f83db19d13c4eabb8ad486ab38040228e0d08522cd45a183552a36133632d873128121a0a1aace0124b901167068e01008a0d542e38c790b6a16cca74839b096612dcaba93bc86ab01147068e0106aa0e643df85cf23da13347a98f131fbf2c845978f878d862b927a9c2fd216242ec08593cf1b313c4eac08ecf95aa48345858ae908363212266ce0127fa01141aa83990f7e173c7068e011a0247b4266804f294d3a0620d8d7d1e2634ea266cad505d613321aace011c1a249c953835515a226f45018a4315ee2c1c95a91f5165a2aec6be857305e225f44bd88f5110a3d742d085fd0c02040407f85e902960ecc1dc83dd04ba097c40d8a2109561ff21aac04506aa0e6c7dc8e0d1e2d333e1cd86b71f722b7251ad49f12f5249e5a188afa6de2cd21aace011b420d549188e01146a0d52266d20d166e47cc76a43559b422c445808b3515b6274450b8a57167a3d347a58ac5155a19341b68ba3289622cc31e8cce808b10a47008e0d2af201142cd85e90bce54f42798343099a03cc6ac80b703124f3c3e487b71b321c2c1aa8d45115e4a9c7c3892715a23a0456a4927aaee4a9c4938e811fbe2a8a740ce810fa225f44bd8845125239cc9d44e818d6e4ca2493ca6d14de540499948af96022cd453b8b3d16862ab47398927197113362da8e810b750116abc84291c1a3b3c7a984cd2ade2b445648acb240e2b545308ad3152e18445ee81c901920e0c6bc897d13022b1c474884511ea242c60d81310b42190423b8045115d13361cb82fd0f7e17a42f38d9901d6337492a833b0cfa003426690a6aadf38040274f539d9e3804abc8e0d2ade0e5c17e90b10f6e17a432e894b016e42ea767ce0d1c023b3cac78ada9d9f380470693c72b0a48844be898311ea203c7678f5314ce458c5414f539c0238349e39585244225f447a8ecf113256244c1880f0ae648741788cfd1ea629b2ac3ca5d152a03f47ae4ecfa41a2c2c53891f31d9d56165888b3514ee2cf47a68ac50c9a5612abcd5792b0e17a407593492a7b54f4a855587aaf2561c1cb82fd0bd2179c3db80eb08e619ac0f4833cab0f38048f58e0d2b0e4a9cac78d7d12fa25ec44c9589293e563455c8a6b19fa2c12ac6cd7d12fa295447a85732b19563e565920715aa29845578ad30c22382c5ee558d8d5a47d4ac5d309157556265788a6519fa2acaac3cb1115b629dc7a68ac52b0b0bc48108cfca4632b4456592072461560e296874cab031ab4a99557f94da458c544557d94da55ee3568a6aa823170c2da94110b6555be580956f15b555e67068e01277955de20d920eaadf2c444e88a1714ae29dc55682db1685557e7068e012a6b5424027955527f954a620d9470aa27544c543551b8d5a2caa95dd51b165538363f484289c031f8c2144d73aa522a726b0c84d02ad22467068af0885322446b984291ac201643de85b3257633bca7485e71e72380425b8c471b954aee44887bd1ac20e5c6b984290fce557ca9a8ad916924aec69f956eaa6b22443f38d6107360e5c1b59535268d557e475955eaaeb55dc2f354f395da4f0635f8a90a50b29dc7a58ac5152653cc7d34d61912235cc6b087bd29d1488e57f922315553586448836b1ae610a42e185b50b6603cc25b84b32aea1fbc2f395770cb61edc173835501724f040f386830e161bc43f084131ac24a146b093472af22b545578a7d07de08a416e8966aaf341bc4b789751132203c1a59352aaef52ac6e58515279e5532abac7e72ad9557e2da865b0e521edc34180b903ce4f02aa5cc9916013c5e78b86bf0d6e2a3278bcae90d7229fa448cf17112235cc21487bf0b8e35143f795732a962b645a4924d1afa25f444c955f2adf2cccab0cac32aa73774548554b885235cc3df85c71a8a224478b87ef2ae6551e2ff8ac915ee29945808af907c2106c0e49471071a2a0278bc8911ae610a43df85c70fce552c32d95512a8e23ac3db8caf23862f9264cc5ff1691224678b8d730f7e171c6a2955315b22aac53a8aed07b60bac06481c9197622446218c991521554e2ff8f16a94f1adc5634f179ae610a43df85c71a8a2bfc5648af7153629941f081c90706529c3f78b011e2e106ca388af8a94f2bfc5648d73085235143f394a72a15553629686809a0715fc68150b1842a42c27a9cf5314dd53b658594898d722a0a918cad31ea7184476a4f178cb61ca4340868324ce3fb26bbc36d06ee29726b9cf1715b22ccc57f8b0f0ae648c45a491f9256239dc642897d15da226447a85a1095a12bc6bb8d73158535de78b923116662c3c5a48aff0ae64ac46428aed2aa63d4a6b9c57314a6284c4e682f11aee35cc53a836b1f7148c678b8f530fce48c45a08b0f15b2554c5619489082a33f444c88b722c62a42a44d55914e93d4e78b8aff161e15cc5998a13139a2b642ed8aab05d652245a491f9256239dc4be897b11ea215c442860100ba193c3288d3b01523d4aa44cf1715b22aac57f8b0f1666294c50989cd0fce2d0491187bf29120b6e1ed82eb0ae607241c18ec91976))) (q (q (ReplayFast.packedGroup 6 0x2264667958890031fbc02285db10022bd46ea865b2ae61ca470586810d0618ec2498489042a085ca2481b9035e020c035839b0b9e03540a14dd595fe37541cb87bf1fce3ee4a244dd59602182473b897d11324ce2400caff1602176c33694bb10021efa6bcd3c50fce516457a86518ca255449a1465195f60f84a7c926f1c4a547a060c0c115fa2b5c2ff85db0622194442dcb4510b31f941aa47998fca2d3234acb2b0e622cf20efc69520c9066e2b988591146216c4bd939d1cee2bba060c0c10c12176c0cd87ad0f5e1e645018af7137a2c1c5688d7907b61f8c59a92b51cee18044be897b11ea22147ae85a107660ec42328f7d090a077c7594d798f324d1a483cd3914891e66483864d0c8a1eb43048311278e2b2c56d8acf15a6527c56a8dd51af22b1c4fc87992635527e3f4931aa8b71cc477993d58df21c0a9e3c90714594e962ff8b3aa447481459449078fc61f9c4839557274a17fc91153a58bfe4f52483cac924161f9c57d8907278a1f9c9d28afa920f1f8c4838afe833703040cd8b0715ee15cc5688609275254dc59a53a995ee4dee2ff87e316654bb6a2d8a76a1ab004c00b93a883374dec0cd95569bab1d7c51589a51baa2abc210836d21aa25f444c88f5083e0d241a585a1045a08ac97653ad8fc62b620cdc311009e03049bd819b278e1f8c911c3111682488c7dc93aca8fb004c00b801512714f1e060819b26f64f1c3f193d4a7c30e0c52f53d5939a294c5878b4114260b6c53a53c78c122bec9e38b01083639dc4c1880f1dba2a029e3c19b278b1f8c57f53a9802a254a75fc36d19d20c841008ebea60b0f6c5409305189e27729bdc0c103364dec3f48ad8a74f196c394921ea6f703049bd819b0c121f9c3f48b0f2a722d229bdc19b0fd22bfa0cdd37b2aae17fc9bd860915f6066c48393a59c4a53e26cbc5310add241e188860914ca55140e486ad15ea196c7f28d9712a64e940cc93c50e161904483906ea74b254c5d9c4891de1066e57d83e124de53e457c896f12e625d43ab888d1216203c5d9825d04b2066c712c9f92685066e4f989ad14ca0e0c0e48cd31c4a066c320537b8f824c6c3f385ff05d618242ed8b0114662bc44d68e771b6a106c293860512fa25ec42b8c0b110a15fc90983e90296205c2f6884d0aa2055c0c9863aa6bf15cc9a240c186220302999c7ad29494c5e3e5935ea4431f2c910530980324c2292fc30d24bd49463149250949b06ec52652838cce4a0a8adc79b22b5467e184919ea0070c248014b698696040407f8b68904b15144124d219d72348274ac7b11d2945be90a916e87270e4ca5f4e399c7201aa985c7cb27491a5601c8694a0af025c82b496786da259a3b6c4af0ed94c26184951ca4bf1ed49bd525585fe4f52874c66521d129360448a4ca0270bfc809523180d24e9a0fac30b03e913a625b84e8a1e70074879522f8c4e179a637c2eb18dd40ae1d2902a9e8b08e47a251a18f1a51f28adc68b29f92276151889c9a3f199468f4fbd8cb21a8a1c4c3891f79195e11c86569d0b19a4742506d874a4f1a81ec555245d40160469004937719644dd4f6787864c2a7a9c1a9262d3b3e235903c9c1b10640e28c349b87025404b8456818303040228355967e0ace59886b9151d030602280c106aa1f9439582b3134a28ac5688ad71596481c54b8adb0a7a18441c2895912ae312c5f38c7f0b4229246e182ed05de31842128a309b871abc5678f5903ee446a524c4230ede1f5a328c9c9141e2cc457e8b0d15522d1c8f3857305d60f6c20d8e7712fa25ec47a8857110a3d74327865124c618042428f7d1d650d56060804505662b4456b8acb15a62a5c29e895717ce0d4c3f28ada86a7184470242b3a2b60306022931b0182370c15940c1808a1e6c98d835301810ace36c8355024e01142ed8a490565382e39493e0949310a444083850f7617fc4ac8b331896332c0fb86af18422ca2159cafd15fe26b45198a9b070a0f8429e82eb12d6256462588850c0a0c7c1908603051a200c40b8853106e21cca2980cf014e0aca1a9c127008a0d4c21482eb11020e142ff8b33161e497c59d48818bfe2d121a9cafd15fe2bdc4d68a3315e22a6c57c83850a7a41b41f082eb12b21c6c38e8c4b06a61814190857f1d750d56022879b2a964c6c060877506aa2bf457f8a6507c236fc81940c181820d562068355085317fc55540c195fa2bfc4d68a3313e62bc454d8a6515f2482c1c28cc520da0f8481981c905d625644b1871b0e3a105c62588a3101e1814060857d08ae1fec7c0888086ab0bac1aa440d8bfe29d21aac5ff07b629245a240458852383402283552abe133420694ef2a1538066968b2e881b170c3df85e700b2337420684f09ae71b0c56348ef95323f74531430f83ce0c3a1aac429008a38341aa88ef122235cc7008ae50d862c82700ce0d085201141aa88ef122235cc35b8d2d15c535ce7678b2e9223196c39886812aca1a0a477d55f2ab210a4022955f099a133c1aa8e011c1a23bc6b9891115a22b2c9038a61155e1d7c3088e0b21a924469e3891124422bdc58391f5157625f42b988f5261135ce2148045099a53ba488cca30ebe35f44be88992afa33f43568ab891df2b544e28a0b165e2bec9068b0b14e247cc5928645039239dc4be898111ea215c48585fd0b420bdc17c86411bce) (ReplayFast.packedGroup 6 0x1fa45258b4323e632fc2d08ae9095e12b44fc91e9157d4e765298b4923f254ac2d089f9095e12b48f48ac2a6f71f9c5a042458f7203042148af7048a4bc457b534387060724320879f08ae11541f583ed26731094a3353338f361fba978c6b91501091654d8afb0fd22bfc3f38b010c2209144b7897d16de3224339870b156653840cc865b1e7a3f94a18424595f61f9c3f48aff07de223412294e10cb61ca434181f719d236bc5594245923623d44468afb0fce2c0430887e915fe0fbc4f98a33135a19cc4bd89811306302c485880f16de18143018a810702425455986bf15ba27e453281c91ffa261c726864121de0b5412284251a424ccc911c5390d2d10a6214922316422c94937c6b9150d488e911926f25df1b1454452eb838a1902937c6ad244710a442dc85b165d4876209936d060a477472d87370a121204869801ea3d30ba4210836d16d134de69b8fe49d8f3b1c55151a18876461284bcb751d7f3afc8c294930cdf19bc1868169212d46160b393691c153afe21c92290876005ca864e0b811218b4a4d8ba38a224f3242dc6b3151919be3c682732342199c233c5110e1110a63f484290cde1f9c2338b2915fe2c3c8fc86010ae62ccc3228a53142627345a48537011a022c3dc80c10bb6216c18285fd24e220349268b3b0f9e3b544be897b05da0bbc47a89291c15119e9a285ff08cd203628787771cb62eec04344678fce119c33787b901822bdc57a8645101a3afc2878777060a2eec72d90d3010d19be21487b901821f9c3378e630c7606d40dc81bb17a62e8c5a48b331652191442d4fe7861a38c480b8c5501792f4e1828bd306d12e8e23393450bfe2bdc57a864517464da475f830505553afe1f789f3146626b455982e91912108475781290c0a25f42be857f111a3afa337c66f085310a454d466f8fce19bc7f38b28a2db0db444c88f5083e40fc1a592ef0b413f9e57f8b0f23f21804599864516921ee4060885b060a2e5c7f3897d06a62cec79e8e5b129d3f9e5cb8aff0bfa0c143228b0f0ae6294c50989cd11d2223447a900f10ae01742d082ef01e612b43fa881704f64fa44a793ed06c60dac1cc8c9d0b124b72337c5ff0cdd3cf63e987cf08261d545c24eaf85d210841b6953a8cdf1f9c23387b901822bc457b8af5101a19bc1828e5b1d5e25ec6058b6f0e162e5ca18943504ea10d49c24eaf98c219cc2098755172e2e144a9466f95e2184455984210cde2e5c475870b286250b4a1a466f8cde2dba705c5a1095a1ff446d881b09fa1c643724ba3a40a17fc406d4e115f20fbc339880d19f1216e5878b3315fe2b0c4e68a1314a647e4210836d05d22e8a12aca590bfe43520cdc2f11d5d03060cd80c115522b5c5988afd10b60954322864d0bfe2c9c59c84cd168909565868b4723ce2cc457e8573083639dc4bd897d11ea16847ae86011306203c2ed825492db1cec88c87c884ab12b44428afd0ae6283c52789c90bfa228c17c82f70fea1ff440b885107ba12141da827d04aa114c0e28a3090b7066c4b6885a931307241bb8cfd112a003a4b6c19b23d1194654786bf15d5119632d8f3c8337011430480c103361eb43288a0315ee26f45218b0715a22a8c4c48b2f26f6398c59a8de31cee25f44c1889911ea203c7ae85a10bfa1804079846518322aec07f8a89044a273c3fe83dd1035200632590510ffa205c42883dd090a37ca328c19b018219143268651152e2b3c56984cd263519460cd864d0c8a1ebc3d680450c12030440086511cc6378c02787ef12da13349058b09167a4c944be88f51eba03cc60c956892db398c6f1860915ea2c145958e7712fa23d47ae80f31832544a328c8011c161f8c02286430c1219445858b0f1b3225b2328c6431fce19446cc87ad0bfe2b0c69c8a752ab24b1447d889f2aa519463288afe9fcf19149114e0b9536333e2ff87e31555200632280450c121f9c7318de3199e1fa44008d79268a382c3d787ad20da17fc4e68a5314262d245618a911cee1db41ba916d12f935e62ff8b28999f2a6c659c7e90851066e02286090182066c57b8b0715a22a8c2b993a91cc62cd46f18e7712fa25ec47a8f5d01e630649788aba93131fa49a3419b8336262251acee31eb92626a4f9556915f1f8c98d419b8182333c0cd80451fce398c6f1804f072e36cc60c823d003232cc72c81350f7d0a464c4897c83370304667819b1fce0114304829116222ad49fc957112f90a460608045199e066c7f391850ae635e483686090bb60a442668a35115e456c9fc8c850eda25f44bd89811306226447a89291216203c9dd94d51eba27a42d08eb90bfa0d14256926f2ab232945b4921ca4df0be417b87fd0fea236c30093fb0a4528d65a194d71a7e4fe2148c0c1008a333c0cd8fe70c12544c51a86b3052128d65a18a3527f146162b98609155a36847568db09fcf1f8c6bc4eb394d62ae469ccd251a7233f26bcc19b0bfe35e2712d55129dd375641880cc9af32d0467dc6b91521066e02287e70fd2398c6f18429033630646d982fd072e33ec9fb86b11baa488a67dc7bf0b9e33ec0f1823c833718246bc955920da066c5878b492a2a2bb20cdd18503360bc49d84d798bfe2c3c5a492eb1585333e022860901822a6c6bc8e63160239dc4be88010fd22bec6f1945915ea333c705c3971b663756858823c999f)) (q (ReplayFast.packedGroup 6 0x47e45098b3b249a3b541a9897d12f623d44948f5d0b421b9c05584ad03ba0bea415cd7923d60c442ff8573139a2d248fc8a53167649343b687cf1daa1c6438b897d12f623d44948f5d0b42180405584ad1036205c41588d703ba148a8adc1d5214f429c84bd097216f4bbc5905097a12e429e42d8b24a12f1ab49375083a4de2c827aacf5516493e1e17a87fc9eab54cc5904eaf95ea2bec3628a809a9b1ab47c3480d8f7203040258d4d17321f9c4064b9985fe19a413a8eaf23aa1ddc00a816707aa5154859480d809635343f487b901820bfc5cc880d07fa398c6a687b90182012c17f87e9173220347aa9270a0cf0b8c3d54f5587fa06ec6d190d287fb05a46d483fd0bdd3abe3bc827323a9382e0e48a76901b396c4068085010609526a6c1d50f7203046a6866f212e2dd471c8e0b1732004c04f86ad141938e63378015245246126a6c7b90182012c5cc86670cd21fbc659c2ff07fe32cca368e2d00820214041803f1a9932ce88087371c710ff628490b283ab07543f383fc92671cf463843fd8f7203040258d6907fa2e6465989329cfb2bdc9788afa9267197c32e87b90182012c73e8eaf073624cc03490d3172e154428a4eaf8cba1ee406091c1216a1efc06b85d3172e124c73d86890a62429a659cb990cbe0ff43dc80c1009607546b4805d196639f632f865d056f0adc00f4cb3842e1ee406082ff02d22e5c92a862d066e02f4091955929452e663dc80c11ace012a214c06700ca1d3a1fec7b90182012c0ea8d6905fe0e5c21b910b18320ff432e865f279e4ba40b4923121060f5a1fec7b91b5e0302126c65b1b5d07563dc80c10096017417f81d5085209345cc8cb307fa197c73e81691266405c39f821707f63e6495292709cfb197c32e873292670bfc5cb81691cfa495419a80bc87fb36ec499801d042a2efc03383fd02c23d54617826f088a022c28a921a926736ec4998cfa9b77019410b8bbe99f742cc035816124a932ce5cc804b03aa10a43dc80c100ba42c465989330cba1efc2e984930ad6429c73d8b97008532ce17f90b3216a0cec10b80eb24a924ce39e89329733012c0ea8429049a2e6457b8b0115f22acc644897d123655649e18add095231025ccc04b17322cd4aac9370973310a43dc80c100960754126805d2ab228e49a38573084232149fb4a39957629ec35f8ab092671a04295848d21a61ccea18894e849b1ee406082ff072e42c43df8daf0cba09342e98733042e19f402690bb01224f3c92a8b97216639ec3abc56b09d51cce85a86958e7a124c344424d872e42c46d782ff049a42ea0eac7b90182012c17f865b03aa10a4232872920ce1a0c10a8695282e42cc94384451c62526a34ac4930a121234869895312a2252c49c89030ae655aa214c04b0f72030402e87ee85af196c39985091ab9091617f90b3216a0cec10b80e100d5075632d83971fca396c858924480bb1f8c02e81d507fe440460887450e8e05847aa8c23202609bc5cc844483ab01741ff83972162440460881612025017639891008097012c9a2804b160e1fa4a76404b885209140258aa327521ee40608b3500ba4d1c3aa87e9254e196c39887010a12455202ed347166a1fa4597805d0c2218042b9946308420ba41b6897d12fe26044c1888d113223d44a1890b101e107c81f834b0bfa0a1407f81d505ae16720eaca43137a206c2d08a03144212ac6f387fd0b3a112c0ea405d8c2218045218a03137a15cc55d8305188e2cb45ee897d12fe26044c188e911ea250c485880f1eba16842fe86950eae365402e842312661676227845507b218fc2ce87c892670e045444757838a03ec3208a6d0aca27e45724695894e379c57281c913f229b202ec5730b4218045218a03137a28846ca88270e2620f446687a1147215942c584050961012e3dc80c10852012c34a824500ba1d5a464c07d002e33d484590ad1b751d5e12285ff0f720304214804b0d2a1d54a838b49249a196c39489328d2b1d543f487e30d2a2d0c953865b0e62232234ac7e30eaa19b43ab875f22b61a5432d88c991921c04381926704da09d45c44923a16e1c22464c7310cb61b5e340849322a9120e80b82788097012c3f1824500bb17fc67d937a8097012c4be8483048a012c4be805d0dae133c3f48f1680bb0914025805d12fa1b5e3398c9880bb012c4be87b90182017436b946326dd1b5e48488b70d722a4c36b899913be296c3089342902b107416b8454890719cc556405d8fd22d0c8f983530fae487459b404b80ba248c02e86b70d72091446488f5113221144748573085219b460e8a93143e18442d084af095a47a436b930701920e0c0e48c1b026217f402588150905248e35c8a7891931f8c02e8cfb0bfe091236bca7f13f229ea126c10b279d0176122805d19662a9a02ed39d048a17fc21482450dae1afc47a889911d215cc60e8eaf0ae623d44f488e9183a0e0444688450cda01743f48a71241253348f9824c80bb15cc47a89e911d230741c0888d108a01748fc8a7525ba093607b8405019207242fe84830262231412687f505da350a36bc8f5113223a42b98c1d1d5e23d447485730cda1ee446487e9241247cc36b48c991ea23a42b991f925ba1b5e65f84050bfa1b5c24188c912454e7612287e30bfe4dea757d3bb11ea22649ce41df85d20db40ef8eaea777) (ReplayFast.packedGroup 6 0x12c02e8627008a3d542e192970b6a12dc25987e719de46145cb8a3d0616426c6608f39023a1efc09b84f09e7314a40268f389eab01743f3923b1eaa34b47ef518581162e6c21d9185295d48ee025805d0c4e0114a85909b0c4e36bc5cb93d70cba010a893d4e115ed3c4e4e08a07148e206260ac9b913fe28fc40c4a3d808600fc2dd479f86e2350a34acd3b2a1e0ec2294c113073228f477640d588864c9a02ec0d5008a182402e804b0a521fa434a8f130f3e31ec60a8b35151229b4568922b1665305691d836b2a6230548939284982b2d2460a92879a7e39a291dcd452a8e53ca789cc7b268e3c4c2e187bf06d654c491d9287250b4a1456d5287a68e0dac8939530a477449c5a44f13a68e48ec734897d1132449c9608f132931449e734897d113217fc60ad56115b11e7e32d87292ae61edc34185c306521efa34ac5290096035402286290c4a0e5c3cb85af0f7d14a606a805d0fd255b21fec7b506d1035602e93070096170c3f487bf0a52035417f805907361edc34a8e87096e12cc1fe921b288247fc33586090c5200540f4879f07b24a1c91b479f85fe4cf40b08e9687fb0bfc3db8fd3008605a41fe8629224e004c05e83351d2d1a561cd82ff0b8653fc32e921b248e1894314816900263a5c85983330d290356294930700ba012c2e187bf0fd20e743cf80d523fe17fc91240d58fd2170c60a86250c52035484d8e7f0cba2eca84dc65f222d03561868169021a004c05e80d50e963a5c9e990d31b961a2274bd44d07a930562da85b3021a12cc9e791171cfd1e7e02593070b8601743df8529073a1fa43cf8fd3182a182474b8e7f246e50ac20991ff0bfe4ec43e98a81212a2a6a74bc6670a224edc3bc909a982b33042da93eb28ed14a602593070b861efc1828daf072e459c9b78c151d0e510425b84b300864fb474b85b10bce330428a85291e71305618285c30cba197c73f8c1528214dbe182804b0b863f4c72d9411248e305660a8cda97df2b8c5f78ae4a687298c35f8a5aa60f4c1c57b930995021afc56e530780ba1fa42ff9305a9e62cca978c6bf15d94b862ff93b2a5bb1b2c576529d8e2a2a92943d20512d22f9c92252058f8a4d9c38a92049fa70c2c7e9526f94ea32e455552518d6229aa922c367243b4dac3e9521ba3d216d23cfc5c308ca311c244929c86cf38149cc405d924e486c1b3804b00ba011430492e112fa26044c188991216203c90e9245241235141b5955508361ae452d81c90c821e7c22a524d89de13b4297856ea48b4ad4abf521da9b22b5290dc05d24125564a9a4f1394ca0ddc5594d8d81e22a6a1b3c7ef00ba012c1b392090b863fdc63b925d1b1a3c4c90d8af715f2299454d8ac903920f6ca94521ba436013caaa4797979601fc60c4367809601740228625243a170c3cb94ef24ba0174025921d0b860114312879729de18a466d83671e2654649228a9b260a2b22922c04b243a170c02e80450c52336c1b386250f2e53bc78995190d5a486a1b3c5c302260e642db8367261212cc11980408f2f196c39887b71fca1e5c18385111cfd487602e804b122253bc7fb9519009e119e56386cb14f90d9e1b283670f6a0c1c1848443058e0b3c2338084a4374ad45368aa31d922b4202ec05d0fdd482678b8b2f15121b4457251e9889a17a28eacb410d8a2a42773d4cf1dce19027b7cb25164629ac57181c90aca316a74bce9703de0da2743c4ed08da1272678c70b0f8e3a1a66dc6250c520054928405d80ba429a4d7ccf1128b4bbc597490d965a1acc545490386da0dd453c42d78d8a2a4a15bc7c90a6a454a078c36d19b501767b782b70cbe19743da805d05ae012c2e385c3120605a45cb90d30c4a16bc28a80bd00ce03c2481c945003e252c4818087010a020c4868939135e07242b2860918b7190462d8e049edf0adc32f865d0f6a017416b804b1cfe3dbc3128629002630546d5865d0cbe39fc0b48f6f0c4a1ed408691cd017a351409d90d31b96337479c4c1582d2305408c8433017a0f440c780f0a2b72a5465c8a5e9edf52ac2da42b780961edc1868daf00ba456c2e380ed23d218a40e782b71ede475215bc30d06160ada8f4c5c32a15456e02582d700ba1edc185830d22b618943db830d061639fc02e91d5182205842f68dcb1de147569dc87c90a0a454a8adce7f0b6643862348ef0a1531a043e4848d22a53dbe60887c7215136a614f822085af39b416b4ca3886610d403e8364901b0a8c208449f8a66127a16bc2d7009620348ff4c15860a3dbc08983991dda18949f690ba901b20343da90e102d2328c60a83d5285236a2870c6690cce4382406c7b7101a0c3418590e191f2240c35988fc9947454c28490d2947b01fc1b2482b807e01041b2480d8a22066480f8b7685af1fbc16b873122a90bee246868083ab440c1e7404b83aa4d140ea87b90182012c3f4805d03bb328c58541d583aa48948ad87e703aa012c8ad87e9101a1ee406083a50bb6077417d934683bb012c8ad87e9101a07543dc80c1074a4d1c1a185db23d60c4441585ff03b90bee8f582fb0bfe15cc4e68b4923f2284c59d8ac3191249343b68ed512fa25ec47a89290bfa168437284ad09fa28f446d42fb9af220ac2ff8573139a2d248fc8a5314262cec6448ed50e321c5c4be897b11ea168430084ad21c107762b989cd1692)))) (q (q (ReplayFast.packedGroup 6 0x17bc333946aaa57004c00b803caa5307340c58592aa3f1f9c904551d95762ae43598a7aaa3717348824c3d81fa30f2a8ccff3241134f693e8d3caa2f20b4a898704936f26dca058084aa2b1afc5635513905a1e743844c3d869630f48c9550d94d62ae456789891609542e5368b0715a2262455d54d18b2e4b24074847329a1541e2478ef0aa0340ec1e954ffa6fe4a142f753f5898a4ee224ccbbd1de208640348498a70b2b1c56a93678da229f28d6d28508de4ee26f0cde113c145ce3c48708a0c7010c020808528521aa433087949b572b547508abe81371a7c04d8d7982ce18b42f4409b8d3e1f9c04d49398ef644e204dc69f008a026c1a18305086e35e449c801b02d22e5c1e8862b11921f8c8ba866f072e4fd26bcc4370cca37c411b91730d4524e604d83430d3e011449c862b11921e4404282390cc61a8a478c01d002a13143c8898e81371a7c04d862b0c4e18240228e131b56006c186816900263a5c3c884390cde0f6463987e304a60b14a5393f50d52190c32c84a1098a55647579227268235e49b39063161e2a445618a7505ba261c4788e92a0c733e44b8892d0dd613cc8694e138cca0c2c00a92290f224e126d5c69f013618ac0228dab0cb250a49dc8d6721c136ae34f809b0c4e53fc092862b008a54043c880851caa198c2378d6703fa17b46d581611c2646b48169062aa03005ca49947d0d86007aa7fc69f013618ac02294ed29fb1f6c89c54ed8f22021425a8e5481371a7c02293bb172e026a9ddc4391f75026e02289390cca1a7c00a878f250a1f849c58939002a0114332869f0f1e026c64a51ad82c2384c0e681409b57174c6d549398d3e011439986630cc2196400f8085010e524c36193bb12711ccea1486d728563eec00b46d78f1e12fc350469f808a1b5c61686630cca198434f816703763f9a34fd4ed235a1fa40228c2d0cca198c36b94fd0c4a1ccc00984330d3d53f673192711cb953e611c86a8a9db46b43f48045185a198433286630f6a1b5c3998169270202343bf8e631d2e4fd4a7686a900fe475aa76c5b10b5a02f419a87bea7eb392c9fa54e58cb212ec2e18e870b6e1efc09b804ca9c322640785381888a120a8d6c045185a196436b91ad0aaa18ec25d8c94a6f34de419051ad808a30b433086650cc61b5c8d6808d24e2021a8d6d1ad00fe0b3c35451ada35a44e4354808523af0b1463951ada76a0b2463980849fcf0224041830d0905342e6558014985b1b5c0228c2d0fd24dfc7f3801d061632ac00a8167037638c49b48d671c96342a7f3c0450dae30b49bf87e91ace46b43b98f150e5e475c0b093811fce50a4a6ac5111f9952ee2108ac2a8b32ad47aa85a0a70350aca5d9138a35b01146168d670fd21b5c9c081671fce50a48d6846f1f9946b602286d7185a4e040b38a4d0fd2359c30486a10d4e1d5411185ed09e63c64a2c954b0f9e25f44bd889912525124a6a85ff235953568868aaaa7034dfca1593812852004ca538c72a7034dfc00d94bea6ff15542ac86a0985b0114919938126fe53540b38083185a36bc9bf94d5008a02243ca823b0d455366585920d0b4153560229381297e1b5aa66c5e508e952fe31d919b27713f9e0dc81bb1fcd120e24183d6a9771e24139870918e6144402142c385860afc35154a7858a0b24351537f8dae0114046937f0f6e36bc88354a5954229165828ab9148a29aaa51d52516154f1e9e38afa8e5f09b43978702a93f2ba43ac8ae6a9373cec595546d8f461a0a725c0671c95518e3088e08a8b31e8c34054558a1e1e1c5dd544d8aa6153c68f5449a7622b0aa15d3b900fe2ec435142cf859e1e52a02c7590e1a191c88bc6e5280a1f4236bc6d70fd22e5c022873328561df435084bf222e021aa21caf119122aca399c6630cca1ccaa15c045285632aca168014a8572e5ca088044a853010402186a6a823179c2f48167277211bc0214b6b897e2daa8ead1d516514fee00b801514794ea6331866514791b5e02286d72752198c33293eb972e021a9d4c6d7275201129f0d25f16854f4e16e8966a79f023404593d90bcd4f0e55082e91571497e78f8a928daf1b5c3f751218d4e1a8416687948daf1b5c92f80450cc219943318b970bce49cc9e1804319ba44829e6c4b521e54f1e3ac8af8a4bf01145d4925ea70b1a8c11a81eb270a44e29ddcb970bce49cc021803d19ba13aa92fc7b70bce17a49dd925e97531edc4318ba90e721f229e1c6650cc6007c47e86c312714eee237816727731a9c52886a08daf011432c86d71b5e426c3db830d147a466c87946d78dae1fba9dbc01d11d649ca36bc0450cb21b5c9d4c5e7250b154c2a786a0a29f1a8c2ab86a6a1534a148a786808daf011485486590bd2058460886d6a153011432c8b970bd2058460886830d0242a492794f10d4d4e766bb93e0a71717bc0b483c9252e1eda9bdd4e515c90b4618582d1079e0f5c14e938aa6e3193437345358a0a14d29b7c2291c814c1e74b8d8306160212756c2e91d594b0632e865f01094a5e32e865f010d31ce1868c72a50b1a147788979250948ee114875f1c813016602923b15c54a1618583cea47754b45904e099c121f4a171c4211d1d0a4e1718293053a0f3a8c2c01d1de13f7e67786810a5a01aa7aad44315693ce6abd8a7099df1a141508680809702240458ba2808b) (q (ReplayFast.packedGroup 6 0x55ee4ee8a8e84d723ac2f385e90a12056c717826aa7ab1ca49ea8682a8bb06cc3f04b8f971e1f825ddc78b0a1e2eeca2e53838e724e0a328c70b0e090d6e3a7835b0ca255ec35d86bd14fd55ee1ad8ae50da62a22abccb3315a23d8455d5573954651fc5685271a4e255cc35a8ae8aae71aec938cae50d9a2cba8eec7db0fbe18b433792711fa6547c2d387b723ba368c39b87050bda0f143e4556b842e1cfc3444fb59552498c7da8e4c8ca319445984bab8bce17a40b08bab212610dc86092d108bd55865ac8abaa6574cac555554995862aac56c84151e7f4cac79f853ca8231abca0854d3982201ac3e4829f0d052eae1e28bab0f9151ae9608680a89b1abca4953a9a7522c84a08c6bb15c54ea635786c715c94c6657586b11661336666c8b2ca5bf524c959c6af013d3f6e185801504de48a41e74e719aa23984a618e7097472b647ed8aaa86b70d6c5d18627214b47143308b750bd206cca154ba3a14a0d6c3138ba3256619643db85e70bd24b44abd80bb2726466c98c52b38cb21edc313909b061a28f42479560974742941ad8ba31bfe19643db86270bce17a4abc81b30176557c89c51898c4e0234261954723125132852d2b306b6189c2f385e9105a4e4c85281b127522fec2da84c1008617043db83010e494ace1ad862717461e3c5cb93a90bd250440b38e129747189c9dd8b9b2ad644e21adcba306b651ac47587850cc255225d1c35b17464b7c95994d2aa932dd470754d3a8f6471296fc35b0f0a19845d1874f0c5a5594ab9955486b72e8c96f95850cb21edca69877b0fc25524351835b2b0d534ea6989f0ab2b19649428dcb0d0210a47ef54d3ab0a196496f8ba30e9e179ca6992851b95564e74887baab231dec3f9558f8d9a2b8aac3c7e12a8e561c331942aab1b3a945f655878fc21104aa382cb098a1aa2ac2d2df1746179c416947b0fc21dec3a7957d0fe556063618b26aaff198c3328082aafb1f9464a557b803a079ca6d852d0d0d534e2f493df2726056ca6955798bce02340448dcb272555de67c8ad2aaeb51ec3f052dfa8d64b7aab4d53506fb1eec543837d15714b7eab4862d0c561dec89c874f0fca23c45d19573098a1aa415f823925be126c5be852f0f5555ce0fe801b0cc646b472a86a3259217b423482390b2205ac8e793df073e175c0c2813eaae341bcab7cacf2adb1b2453e5569992a51ae315862d11e21964a35848f2aa94cae69d8ad897472e8c99555658c5618b4040555781be4c9a5b5c66316d6005a9ecc30b0b4d4cae99594fd27b24acaa7ec659091e426caab87b6a7b34cac315862d1e32384c92793b90cc6434c04294fca6574cac9dd956527b21dec3f0843b22721b5cab4556b8bce2e5caaf5569a27248cc04381690bde153c11d86a88daf198c36b53d9a65655849ec5565a7760d0c849878f285a2322ab0c659213633bc3db93e92aaf0c34a1453d9a6564eec2f485e7172e059c9ec95572abf4a1433293daaaaf384c23fc47f29254cae3a7862b0c5a384ca358c950ef644e43f287df0b2e163c96f85d7060a08e499552dfa7be165c2c780bf0bae036404286630f6e0b9caab92df2abb2ce459387151689555ea8992df969e1eec4ac8c4b2a6a48e6594923925bd54d636386c914fd54c69568322aa272b045a28aa912064f244fe546b8e9e1964677868527be08624f8c7f30e9f1d3c2e4946b13e219843c28b8d0d421a8c25a81ed008202d42c9527d95862c3c5488ad924fa29d24f8c74f13e21724a9a953093e31d3c2e4946b0fce48cc4f893bb2a261e3c89d90930475544e5cb858f090e00f4021924c93e3555ca3592330e9e1724315862d0fb644e4a768169238e163a3a7d46b0e9e189c5e19165098613044f894650cc2471461d942aa8cb179c28a85e900ce35624f8d46b0c4e459426085bf24662e5c73f474fa8d627c43a786610f0a555caae862b0c5a5194040924f27463b34a898702aabb1e1433091c52a8e23ac26286a521d20b2c84254658e9e555ca358b8d0f0a1984315862d11e202042cb92c9016a5192aabd46b17472e343c286611fa619bc186945d13ea547c5d155558c5618b49fa5507a11645f4820898921954c9e17f927507f60a541ea474fa8d61d3c9938659091e1edc8e380bb285207b48a7924f0d4d1d3ea3587e72a0e4c9c32c8cef0d021f8c2cb874f0a5a4b22aa9c1c914d555462378e54aa9f2b0c5878a9115b229d420a927da4fa458aaa3c78f2a9d54f633187b6aa0f51ac91993270cb2359c77853278fce32527c4c6c311f927c6a35953b1f1219843c28fe51b5e27d428887e70fc627c4a394f89a8d654ec7c483972a0e196499355079f1253ec41695070f7a4d6aa83c82d28d654ec1a18daf0cc64acc315862d21a6021446441ab887a06aaa7dc7bd0b1d3e26a35953b1f1219646cd93279fca541ca144f89a8d63d447c4882d238e179c7e68b730122493c9dc87df1d813e26a358f5129f618ac31687df0fb64c9c11c8f8926b153eea35953b0e4a0bf44f294fb105554ee18391e2a89b179c9ec944d286d54e65488b2915b22aac16e820707b60bac8b5501da03a4932a9bd2f514d6261c5435535a69e164aa99c09106d154c62e4858eaa5b0e0452d49d78b9a275aa8fc62b0c5a005aa35d46b1fe6547aa35c7e7214d4dde9bb8ab8a8bb18ac3c5850f28ba) (ReplayFast.packedGroup 6 0xb46ac98e9112c2310c89f948c80b718b4315839306b61d3c02d849505a23744a4986af1272027a168c05b238e052c1ad8487010a0e4c3c184950e9e1f9431382d11cb2222c654823318de2b5c5a2955d29bd08ce21e8233060e0da2637d5492b2625644ab8c0b16f233643578a449117471c3f583930f060d6c316862b0fca3f6c0b0880d08220b84272c4e30b250b4602d91c706b6121c0428f190b964d6c1ad85cb07261e0c316862b0c4e1f943a784391fb60584137880d082240b416882e104661eac1cf84e51a5d016e316862b07260d6c02d951f002a010ca9584eb0ad614542f68fcb1115016e315839306b631bc9608f830d0a24cc67785cb0b2e1fac2f6805b0a2936463598a8e82870e7c0a14c6f87261e0c31586270fca0d6c3a7858f1116565c2cb85cb017e40ec0c385ed0a2a0074239846f214a36448a08aa915ae2d14aae8a73070631ba8d0d5730d5e5432852c5ed09e6165c05f835b0b1e172c1c987830e9e1f9421c8e9723c2318c1738253058a49ec65290a52aba544a852d59312b225846258929188648e4a4594850e2a1baa699c2a30542355a3efce5f01090e4e8528d3306b61f7c24a83930e9e17a405d8b8d169944ce3648a8c9ce718ac31680130f1a39ca852cd330c5618b4009874f07261f7c3c68e7306b612545a64f05aa6e2c92671cce314c139ce1ad8661171a02d42c984dd0d4134ce3a7835b0fbe12546998e73169929165228aa082d701ac9c1816a9ce742941c94d338e9e0d6c3ef84950726121c5a689f58cc21e14ab28ca913e92eee5dd91a100251f7e3ef839306b62dd447585e91a66515c9ff940b1eda165c05f8e7306fe4e4c72f808286ff1d3c0b3837f27c939ce044866f02d534ce1ad87df12e127c69218f048fbf1f7c4f848ed9b422d3c47694c51a66522a3efc62d0c56189c1c9835b0b1e165c2e591dd259214443ef95a693132b5c5608b0d131229ca60fc0b50b4d23b652e8a952b722a723efcb8d0cc21e1405a85a7195202021c9c7df11da0e4c92588ed0fbe39cc1c98c1f0e9e4aa417e87b7281644ca954c3930fbe307c476874f15ae0d6c5ad8a731b4e2c345608597017e262260fcc1f0fbe23b41c9924b8e9e0d6c24a849124961fca93cd2d524f21102925d34f0bd2179c95495ae9ce717a48d39392983f27c41c988ed0fbe17a49c991a70bce13cc2cb80bf06b63db4a3d940b27262d6cabf87e1183e1edc3aa82fd065e3a443e4870b0f7625644b0892918865234a4286470dc90e4e3a788ed07262b5c5548e73269e1f7c1ad85e90bce43f40a592d114e60f6c6df8fb4872739cc3ef835b11da4d3c2f4814b21fa12543a792d508263a943dd924b12b2258c442880f23ca34ec1c98a789e7f3cfc555545d8cb233ba8d3d4af28b939ce1ad87df12e131160338505010605aa4b8d4690e4923b64b888ed06b612549ff89f117573044880497193e223b41ad8971092242cc17f87df0e9e4404a2b938905422eac6a9497193e21d3c3ef88ed06b62d6c17f83ff22022eac2f395830542354a476c35b0fbe23b424a85e9172e058444548ed8fbe1d3c2f3835b172e17a40b0888b25a249cc6e5854f2b391f7e4768c452b6625c41ad84950e9e2cfc2cb87df259256541594971988a56cc476874f16722cfc1ad84950c56165c96484f329a2006c28a852d2b6a231c5a291a716621c3c4b8892d1ce553461ad84950b2e4b243a78f830b962cfc6e8862b2b2e534428a801d08de1f6c6c882b2ab671d3c6228dd106b623b424a95b305fe502cadb55b983920ddc0074df99086302c49486e704a637e41e755b7a5821eda622c8ed2b6e1f7c4f8437fa2fa4104464837f03922d64622800eaa0f19643db47df8c4e0d6c7c185cb092a502c72c93ff0b2e02fc316862b183e30443ef87b50cbe1974960910100820da4a8355b791da0d6c24a87db2b6656c4ab986b5154e51fc56a55b58e8a567aad8cc9b1f7a078cad855b386b623b424a86270b2e3e0c2e587eb0bda426cad895a6a3c331cc8f055b18cb23bc2ad7d41d1bde1d346ce912eab4f3374ad355ad93122b02476c74f11da56ae5938b3f2b531b1454748ed8fb623b2a80d0b31fb547862c785970b961faca804ca9a90632a2476c62d0c5623b41ad874f23c256a4181940b01be12448e3815f00d61fcc897d41d001a44baad4c74f06b647845a694ed290618daad3d5992b4b11bc73d55a395b2512c555559b9676191c5945379896a11d28f0d37906b6566c8a195a3238e02ec31380910e9e47849d7c43d275d4786ac991e112ae2de452286c123c9291655c93ab1489568e3a7801b0c56165c96485150a5a567c3f955a1981655c2acfcde50f91566e9bc835b0e9e566c243934f010a164c26e959da1d22d32acdc35b0e9e165c445818f1bde1f243f95599809a13aa6c8cf1b1b21565e033849111154de6316862b26f223b6a8f8013002a23b4a4955858f6e520e33186650109504e06c85918b9616429bcc74f0fe6504c21c862706b644043e483d922a6100c248888b2b0a165c00c830d228631cc05f92e9058a0da4748959312b225846258c43291a4de454e8a5d29062a52a09c4390e9e1d246f7941305fe4304611826f02d202143db86631699504e316862b06b65614a09851522a6434c7ed8084a827124429694130bd9561600d84871115))) (q (q (ReplayFast.packedGroup 6 0x2b7435b8af680631eec1c78cf2805f00c401783930eea09ac0a18b7506b60a74a2b9041217a0054475874f27ca33d40218be522fa1f9452c88bf006622c41c8821103921eec4ac89631816203c0d590cb20de18147d3860321de0b863fd84171f350a760188b75028600bc1c9877504d63e943f28a590e9e4f942f4814b0a7a256444281ab219636fc90941ab80622dd43a78143005e0e4c3ba826b22722e3a0a1c02f072600c43ba866f01120d6ca1288eb0bd248540a193930b2606ac0af87de828700c43378089005e17a490a835b053a050c2de8592853b00bc2f4814b006223ac1c98775298219bc044835b0fca1d3c56b8b45158210541bf8c6e82870d6c0a183930fca00bc2f4803111d61dd4a6082690cde12540449215029650941bf85932b2606ac4ab815f16f2021452294350e161abcabc4269811202348e286612855050e018866f01124e4c017c62d0c56189c304874f06b60e4c0188775005e050c6e8951f227233d400a952b1cf6084482080e50b9654a40a04211802a54ac89c809f072207243dd8961121619042ae84eb092a51320a1c02f06b61d3c0188e5f0286125424380851ce6222a0d5ce2f00d60b8427141439cbe19bc313835b0b2e502c4db92c929da5692017c1ab06b6050c24384950e9e0e4c316862b006237440098015005e524a0d5c3930fca06ac205835b0286121c24a862d0c4e00c43a7821106fe073c14e8ad7161a139413489f5279513961ad8393090e0dfc3a78a73284a1dd4717806b286a138c96c80850b261ed405f80b1275e56b214ec62d06b60e4c0188143090e0dfc0e787e50356102c10884950c4e1d3c272826913ea02143348fd5053913963a7862706b60e4c018862d0286121c1bf81ab092a50943ba8e2f00d650d427192d9010a164c3da8661017e02c49d7950d0d5e542a1bfd14328ea51440424211a84a1ea4170943500d60214a3a81cf04d106ae1ad8143092a18b4315874f072600c43ba919d0cde3afc89c92b28287050c3a7862d0c5606ac6e88fa528fe432a0d5c3930fca050c205862d06b600c4a1281ab042238bc035943504ce4b64152865b04390a762058c3d12b225846058c4b188623b405f81910bca4b943859571250109a60af8fae842300c410881430c4e1d3c1c9877508ca165c05f92c901ba14440428fd5195246849e54211a8d20d6a0d5c7a905c250d40cc806b010a03742cb41438c5a18ac304874f06b60e4c018919d0cde38e45dd951f119254ac02183790f7613ac27689610aba172c4858cd12081016e02684f0806300c402d835b0bce17a40a184951b96022c04681ab269e084496a8d510882496473082fd1b3207a419f4211a69e0d6c2f38dcb0a9e0234968849524f2347c89d92d505fa0d5c4f041ab8e9e00c41ad805b0bce050c968849105fe49cc9c49093216608446a9414380620d6ca2b805b0bd2179c3a783930fca502c9ff85971eda02fc04881430ef61e0c3c0837f28f606ac7ef865f0cba3114a1b41ab8ac60bf46cc836908e607bc335414380b655d4018835b1eda4ffca05805b0bd2179c1c982ff02ce050c7ef92972a0e197c32e92c1198e54ac3ab94368287016c018835b28ae179c1c981430ad2153cacc41438bd2059c3a787e1087244e4a4992b327c900c61ad81ab092a0e4c3a78cef0356050c9a783930fca0d6c3a7805b0bd2052c13492d508260a7463784950b263a947e2895912c6302c40795710e161f0c01884e2853b3cfc5a2426986b606ac0a1934f21f9050e0d5805b25a6016c849835b035612543a783930fca179c2f48b971b96557c0b381611e52473c0a187eb04d2104c14e8aa9168a2c345398ac124862d6a14ed59312b2255c6058b79294a4a643578cd884d34e24939826906160e4c1ad83cf05460a742724143828602fc8a08aa92aba2b041749512987b1eeca2f8c3d0d5e2a82677c77b111531be9e48fb514e530f63578cc514d52f6e13c851e96b707241748c3c931310ec3f04143839a172c0a1488ba2824f2a0d5c05b12e20d6a02dc35b0726016c315862d002606ac3c18f19111612448e390d326b6057c03582e11a66138a445c3930c5618b402d801306b606ac24891c702be01ac17080b70176052c445874f0fca125478c878322864d6c271870b275e26245548ad7168a2b0420a926c9313564c85595a112b106ae02d940b00b606ac315862d00260e4c00d80191116165c06e92c90e9614543448069043106ae02d940b0c56016c316801311161d3c313835b00b6504c315862d00260e4c3f28597017e02c405a8563035634da445c01b07260b463f2816921a60c3421c83d11c96145202dc62d0c560e4c1ad874f05a21254243805b1ba201f400a949300861abc348cbdb013d016e168805b0c5618b41ad8491090e0214a80934f0602189c3a791c728ae39641198e611add0b4602d862d0c560e4c1ad93ff05a2547c03e8015008654ac5ed84eb0ad601acab5862b0c5a027c3a7944d1ba10b4602d93ff07260d6c16892c10e96319a168c05b0b2e02fc1ad8b5b0c4e39643a7860907261f9416892c90ac6366411984730109158ea8689892b263a444ac89611816310ca42948b1cd65312168c0bf08720bfc2b1958505a20d8c1b48335058a0f3a168c2d116722d14586955d158229cc59895b9108237e463f86911d25) (ReplayFast.packedGroup 6 0x2bfc1f783850a7a25ac4ac895712c61c7438d8c4b18fe203c3028803103e205c41b888303f621542d082ef05da084625687f483f71ec42bf8d03063e0c840fd80cf039233fa05cc02f0c4e06140d587e5017203044768210817306ac3f2826b1102061431380b9160e1aec56f40b984d61dd417f8439005e06ac3f28627030a18b4315860927520e4c3dd836b216202e463983cf258202148598cad0e7a123429a40b988720b1488580b92b250e4e2b9895718fe0e4a478cae50d8e2c82135c02f030a09aa476c5ff245922be3f281aa8eeb06140d5802f04d61f94440802f03561f9431393451f8a06ac01787e5030a09ac4ab8c7f0ee9222e16892c08eeb189c3048573072717fc962426b95fa084657b86bb15b90616017862703561e0c316862b0c12084432c8cab27721a8c3f284a1044608e40c2839329da0b44135877510523f14440477595fa2a6c55992f71f8a2dec81f41858c4e06ac10887830cb21a8c11c802f0c5618b43f293b90942182492787750f6e326c17f8329030a1d5c414959311011d5e3ab8ac88eeb18ac313862d0356084432c93b9249e32ac7784757aa8a2bfa108c02f035608443f28757195653b418182bd0eea1f7c440482992ae31fc43c93448fbf17fc855477595fa2b2457f83e10eea0dac1bc917515650af63c1843902d231cc61782bd216615ac3d5852d21a51d5e3ab953525711ea657e8af915922bd45408aff071e0f8471f477595fa2be457a8e3f15fd1d5e59385a39e062a1a108c1ab0c56189c304802f042232aca76801b05a2168c11c843d061246ba2d1c5a30f0636843ba87570bfe1f9459447578f524d9432387568f53458458647578ae61d5c451958d15811dd66d085a315ae2b4c5658acf1d4a1ba6323907884d72b5c9038acb152e09ac2d042d180360b42108c02f042206aa0c2c1fd0c4e00bc2e8862d0c5634bc0e681850316019c8b885ed2922395a2f2c6c7158d168e57e83b795ea0d6e3648a8084231f949708060817307f42e88d2f039a06140c5818d22e202e41e8406195fa2be457a8a9b15fe0e1438a80608357189c304802f0356011404d83b7192a08449068b0b166e2c9456a86470dd22c9456a8aa7151a2774446896f0fc6521c5a042118c4e06ac0178045076e325404d860904221794aac835b115e54942b985a30d8a3aca2d1ca5b1a7229ea1adc35b15910846108877516450846108935d0c121e442d1421184222b22374c5e52ab22afc6768a70876f00bc02287910c56189c32c8ecd0dd21a8c11a8ef1249e1edca7680bb076d1dd65698aa515160e0450087e31675168e3ba8239087a1a8c35487e30f6a1284913917506d20dac1cc80f30fbe1ea42d147df953a2c145418a01161d168e2b985a28f5323cc47d8c0b109641bc93747759b421dd4a9284150ae61d5c32186470d462a8497a822307b6259a3bad37515711d5e20a89031b8e1ecc250889f191e1aa23a7c7e315851ba601780450f22026c316862b0c4e19641c98ecd2aaa493c8d686810fc61edc214933a8bcb0e5c17e917486b755149e242118f222a6c1ed93bf0cb21a8c111823915664bdc9e98a808357189c01781ab042217940608439169a0bfc3db835b226117961088563853a1396597840b8d7a2a321adc16918461fca108c1ab0422102c56b8b3f06b600bc57e8627161a15cc316862b0c1219641c985d115d615946cd87b71582105469c8a73151e07f416e837509ca06fc3208ecb08a91396181812502820cac697440b835618b4315840b22662c941c984df95d21b4c546440b8c5a18ac36686cf0d822a1c1c98a7e817302e472b43938cb24ee41bfc4b52385084621c82ff0fe6308c0b49584835706ac1aa8627035600bc3048b4d06fe2bec9068b0b166e2a9c597853d0c9a25644ab8c7f28963cbc56a80f304220e4a0ffc1ff14622d9412b8f10842310e41748211157d0e4e313864d005e48344514211860a08443db41ff895e107c07f8a3116ca20a40ff8f1086ff06ac14ec6b522f1084696091d706d106ae3c8821103562cfc5548ad707b656a45938fbd044608e45608a8f082a4f4a0d5c2110f2206ac01786270c5a18ac304829d1f7a19641118239046a4ee46d08b4f073e3f14a7684a112ae2de463f95b10f6e516426f84dd016a02e41a48145082a498214ed1df053a483459b8b2515aa14f4323944b12ad0a7636086cf150d08460d5829d042256aa1adce53151d0a76316862b1c2653b41869506842310e43c881ab005e189c316862b0c12477c70994ed18e60b1435484a104225364135cd270a7908463608af5160a3dc429e41ab805e189c0d5821124e20302108c7910c56189c31688f1192a1964350924f1de106ae3ed84390c5606ac108801b02d231cc8698515076e14b4a2089790d1108460d5821103564b045a642118fe608442f683b70f6e13cc21c8ba70c4e00bc153860905ce0c2c18280850a0a454c03591550e9a0f4c0b8870b0d0a094c7c581f7169e4c043dd895912ae2584625892916f231fc48592ff1a024e7c75c831f06461ba41f580bf298e0644aa1841f037e15cc2928de713d22062108c6270c56132c3f9802f0bca05843db830b078602143e484751822127a0d5c4390c56189c0d5801b18e6131485041ab8c56189c31688f108721fcc04294831caa493c8548c948287)) (q (ReplayFast.packedGroup 6 0x36645534b5b965e193421e808d0112530452890030eaa256449486e50e1651ac5a64b5797ca16cc08995990bb12d4e05c808d0ac623b44e782a7005e291457d8a0b138a2cbc56a8b37157e4be432682f106f22d6435e895912ae258c44288a316f2203c6d5834b045603cc7848be50b6a21fc31685e9098e052c2e283af14e20b7c6824b51965a1af45454a45853a273e47685630112023405c802f1f761e4421e82cb0e7a51942f48be50b6a485425d85d9139e26dc4facb250d8e2ba24e7c6590f6e470c7a99044936f1b04ac748ed842202e4585915d1f761e441658fbd0d822c122b1c0b9087226dc3f980b927761f942b143e989664472108c02f042248f4476802f042202e42ed89f5148a273c3c194c1268e17fc2b9859b054e294c4e68a1315b22b0c1788379082a1eec4ac895712c622145bc8c7f101e376c1a5861320ee08ac07f8a3107d2183c59dc823103a17f44298817090a0eba522c59b135a28cc4f98af715fe2b245a8878329824bdc5598b5907c20de482f83930c9a06721bec6af06f928061bc905e93eb02e421c89b7139f08443f949b78f061f82309c61320fd23b601782110b3602e47dd93bb0f2210f41658fbd04d2219491e88af96aa1eea432c95912ae302ca43959b293908463f2821086ab0224046878d0cb61cc471992d923024c0c2f4422f92ae2de44ac8379082a0bc46ed834b114603fc32986550ff22194367822e842308441aa82110ac5102e35a840a8cdf02e43f0421f83d2087a315ccdd237508463c880b91f760b2c9dd8fbd0c5615cc21e84130fca0a9c33786130c1e23b44e48a0f149e2b5c59f8ac1164e2d94178821101463d7c42a88b30bfa22bc49cc375151d23b63c882cb1f7a10f420982a70bb6084405188ed105122be83b88ae91db183c309857306f21eec4ac895712c62fac4428c7f101e30744f4907728422074411885302ae492417883af0bfa205a1d7c3dd089e09f41d748afa84236543fd83dd089d222e1ee87fa8e7b198c31686aa8cdf18ac05c8fbb087a0b2c3f287911f7a1cf43378fbb087a2b049dd8ad705e21e441658fbd164e15cc44582691671222e3238dc68e7b1cf4414cabf0d822ae239ec79106f21eec4ab8c7f10f219be25086a88c5b11bc2f3462b81723eec16587e50f2200bc57e8afb1f7a1b0457a421181120234a41942a817300bc315862d0172547c0098015046a1f8c10842d18cb24ee2108c62d0c5602e400a951f002600bc1088235a8622962108c0b90c5618b400a951f0026084405c8dd1046a18ac31686b5013d08d605c8dd10c5618b400a951f002608d449c801e846b004c00a804300fa1b045e6949284231f9400f40b98172084411a802f008a19843c68db8846b0b442ff82348c4f00dc6e042d1846a02e4108802f008a1f8c330878d0cde189c3048b0f15b22b0c54882f1082a0dd416884a110f223ec44f8c0306910b4601780450cc218b431593b8846b02e4108802f008a19843c68db9005e084402280b90fce2bec540866f15921f8c57f83e10cc21e3455992f705e2273c7db88b4842300bc31380b90cde0844060823505a21cf23bac6bd14f91cf60178627017219bc060853595ee1af454042d185a24d1a1f4c8290f761af41bc93b115210e4e5788aff15922acc1f092f706f22d6417883f312b2255c4b18c0b110a2de463f880f07d20ec41d98ea103b23df45e342358fca02e41088da5046909ae0268e86846b02e43378627005e0844060878d0c5a18ac5a68731099a3bcc13892d923022d5c0fb80850f6e3f247f282e707b22d3c5fb4211805e08443f2923d01723c5425087e50cc21e343138609005e08d441487bb06f21a8c11c8b52846b1f94330878d0cde00bc57f8ac915020f841c7896b0e161c0c1628c9284231fcc05c86610f1a084459f94a7151e1c0c3988e52842302e4330878d04221eeca5386a31f8a0de43848239046a1444a0042118172198401786270f1a19bc304895716f231fc1088ad529b212843528f1b04464be455f83791b5508464ab8c7f0172198401786270c5a18ac30486cf27723d2425085a1150506ae01781858d9e2a02080c3791d4102e60d587e70356189c01780b90fca4d1205cc1850c4e00bc05c80c10c12176c4578101042209ac3dd82bd05a31af42ff8a90857b0e3c544426b92b2255c4b0882918fe242c9a38f2f1d724e945f58c1d0ae6193445185ff01560b9c07982a715b2527417b843d14620d8c07d839514e908464d68a3313e62be49058af715922bfc0ce81ff8f7607ee1c78a80833b0f844ac89571816221463f860520de1c7438d8817033a228c2d082f905ee08420cec84d0f6215fc681825f0339040601788af030a189c05c80c103561e6c30481fb0ae63f144ab9347274a19342ff95a2817306ac01787e5247a00bc0d587e50c4e4d140d580b9030a04048a082bd0c5a18ac96089331b76540467d41019f8a00bc30481ab0f3606143f281fb0bfe06140d587e5005e18243cd81fb12b22fac60e895718fe21e42b989e912c2242c75c8f2f01e612845bc80b9099e0a9c59d8aab1666193425784ad0d5e2ca413582d1158603fc0808ba103fd0b46315888b08720c1411982d106d202141628489299a0f5a135c4ad095e0bbc1768a310fea071446f85fd218d07ee4d68a3313e62be49058af71536) (ReplayFast.packedGroup 6 0xb6e017853485670b6c01780210172176c15993410ef61f842098b8f0bfe2b64561837905e21eec4ab886516f232447de42b381720acc3bd87e10876104c017802104220dfc89c86d70fbe46c47de842f169e1eec4ab8b790bfe0e7a217c6591acd0e7e1118659158640fc555956704750dfe05c877b0fc2104c0178ab316b2255c5bc83b70ef600bc32c8fbd044640fc6b38a9a85b7008487f42b380421fca120d0930fca1e4a117c38f1515083e3db820f0bdd012614a82788043012401087e5167d008601080490565083e0b49296830b1e4c4c493e48093008402491a50d7a1f945464125895e0e7a024c29d00431f94017812500422bec5858b3f15aa2cdc02481850ac501264e28a0b149652dc55383850a7a0bac300895920f2312c3298321018a2a342fe8f8080430124108802108fe0614547820f27ca1e3c8d886d115d5083e54786591fca10fc72386d115d62ecc4a6402188fe06147528020830b366c02440218fca52d4017847f00920d0c09280b90422083c0c9843f030a008411786cf0f7625644428a7d07b634eca938c350296043c0df81bc80430084117c6cf14f100863dd895712b2312c3678c7f035629f45418f491332287c17583db05b6105c010420f8e661e3c8d889ce835700ec01b89c313ed0086a2583210ca6195406287fd0ff2209c41d81030041012609287e5005e176c0248afb1496282c4e28b0b167e2b5459b92f9157e0bc41bc87bb20f225644ab89630ca619544428b79101e0d2c83b80ff0ffa214424283af0bfa206a024c1ab158224e40d58b39024a2b5c560841505e2293c50780b90422551c2178733045e0c4454782dd0092083c4a089491132203c6ed834b089e115411180f307b206fc7de87dd037a056c60887c8841f2a3c16e8ad70cb2083c120856515d60dfc35342418f421b44385868115d6124ca0e420f951e0b74560841504463a8444c88b70b39012616e84150172084439981930cda1d543ae875b1f7a209c111823b1026217c75081d31136226460b88b7089e458c1ee820f04a21b44024422f95ae10541788aa907b62a3c16e8967048245aa0d5cb550dd206ac1789068835741a4092842f017208443f295470e6606ac374873d0f76255c5bc868b1bb60d2c11182311f7a1f748ab87bb12ae2de41a580f31bb600e44b1880f12b222142b994b5045e097430788148e7b105483447338cb2004c00a87328dd304943678a7c8c1f0ee40df814b037910be09287e5005e11fc57d8b0b167e2b5459b8abf164a0bc41bc86e8873f183c43c42c1a7562ae2092c0b9042204941a19093086e0c143c788c902ce308c1eb848303d637c4217910a824b02e43f28211005e0b04209843b0e7a19643ee91b11ace0e7c09288ed139e2bec5858abf154e2e4c53848ed91da2bf2092c1fd0ba234bc0e6818b172e04948b849cf8d9a1b3c53f49b786164f3c04348ed961a2b045548b9314e521669e791e3010d1cf63f286a588fe47922b1d133164911fe7298fa1151d0b0605c8b97058211fc84d86591ace50a424490a888ff02e43f08b970fca0844a16878f002e005423f42c181721f843c78b970fca0844160909b285a4f9400b933728f90d563678cf285830b044fa8b3e858326dcac08aea84d32bac23e8b26842302e40178211008a09a410880b9058200bc0228b6d01121e4404d8fbb05961cf43f187e7087a104c04694650bd216d40a592150b8e1ef4a1587b50cb219944f093b3241e521c4b4897517be203c4e792131a910b0605c802f04220114134808d005e0844022879101723eec165808901363ef43f187e7244e10f420985e902964854160942b0f6a199498d835516823d8455f435586aa49f4a43926d1ec225d452f8a95101e52547d343559f7255641b5953924da3d8454a42c181121e447dd843d2b0d0846160802f247a0b041aa80b90fca0844586802f011202342b194c1087a1e3452890030bce23b466e8dcb08de2d5a2b1c21105822c342b1878d1bfe1a9432d8731243d1a961608211161a1f9459f8563169a2c9c3c68dff05961a943c1c4bb0f05158e160835501721f9459f8211161a21641598089011a00bc7dd87910ac6196416586ab0e7a51942f491c3073e07f42da916f0bb1216659f8b2710b22d321f4c01b07d121662b187838d862baa2b1c08d1f761e4425d82cb17ca1cf4a3244e18d6e2baa1aac0b927762164160c783148a1e34017821106aa02e4a6093451bfe4e9c134934706fa256460580b90ac60d5401787830f1a291410893451bfe0b04044808d16f62e9c837870b286a3a7c3d58b531f5252ac2704ba784d24a025bdc02f26351e0e05c8a450f0653044578355005e02e4522878329822dec94093b1148a158c05c8b7b0f0600bc1088355268a37fc209931b12b24a0444282f108c12e3e4d68a3315fe2b2457c8ab307c22d64178837912b2255c1f9896b110a2de438d871d07663dd41a54b7b805e02e4108856306aa4d1452287831bfe0b2ca60808d0e7a51945f284bb1f7a2dec4b78c392ad12deea4393f70d8e2ca25adc6c7159d29161aa87f291db0234a32823301090d5605c85630fca23b4522835516992d4e4758084948b02e43f2826911d9273e6b98ace91db022404680b911da273c5a994c1087a294480185e709e6372c5228b3716b61eec5a683852582)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3060608021024a04043c0811d1bfd03060308b270042084405c8101011603040c28b310d622bac1f4911d003218da0c2c0b90422008401781250202022c6608b6b0c6e199422340c1964e030425b9318824b1fcc0308ac1005e2bf401082110172012c3f28125213606143098be501e60674280850b0aa6454ca1b92e91bfe360c0b4810d082609e45399327155203c444a8cb8833b426c3078b310c26022c59f85ef02d244742704185a13602e410880610fca012c9f28b97030a059c4a685ef27d2372ca2e412580962c9c59f819d17ca50b409286c3291e2baa092d3e5024a47a20cecb3f009603040c286c3096e2baa060c4c30339018601080b90182444c6ff840b00c21ba45f293d706ba1eda37dc73f0f55018603080b9004203042058e490df600bc66086d717ca48bc08985472b3203ba37dc08b23121404917440b81720084060866f00c3102c06080b900c21ad484940618042018420580c1023a37fc35ac7810fe5047605c938b2136142c31b406181822dd401080b90df616cc5f280c101161ad4a20811d026a04e488e840b005e4f6c18587b703d20cf40309411267d1bee06086e981721b5e2a785e68d6b00bc01080b919820304045821109861e3c5b590e90c6f02e49f5440b818202e472480b90042030420586371fa2084435a85e71d36140428594368d6b02e401080c1081618dc10786990fca12dc90446998116462428085e6841f424c1828553041d18de0608021017218dc337d11324b637fa31bc40b0182008405c808b0c2618dc5cb911c8c6f0084060840b0422426c30787e52411184e2ab854f271637fa307c4c30f1e46fa25ec50f245d102e3f28b4d01820084108900709861e3c5f2840b1d360d7c8da440b804202e406084c317ca022caa38125172e04720fdcd8d156504962618be5021a26dc42c40ef805e1764a7440c1804202e4108812501de03047ab860e818302e41088021024a3e6405c8211004203bc060802f1bfe0b6c0fd865b1de624443408493297907ee0fd87988727044483942db8de2179a0fdc0b90422008407781251f324712077c0b9042200840928f571bfe07ec3c987a301de046c5f285b505b60e4c25984dd0bd246ac344816529e20da216dc1fb228103be2ed802f0172008410881251eae03bc0fd810105b617fc940439399d621a43404255868612f20fdc021017208440928f5703f603be05c8211004204946ff87e50f2603bc8cc918317ca37c4801919a81df08440108dff01721f943c98101024a00bc12a94650bd22f942da92ab02ca056c25d86992336176431b80ef2089095610880211bfe02e43f28793024a130481b8bfa824b004c9fd40c190c61ce413684011b062e040608e0314790406010821101722e5c6bc93fa818310ec914801714790086108802f0042095408080c10f0a19841c9850f131604943848b3f11a61aac25c8aeb0fe61b0c22043938042095405c802f020203048e284130f0a198456b821101022b041788393168a3edc44b86a3044624e46ed43938cc247149f288eb08261e1456b87e5167e11049488aa908160e4a220d45b164d102e625957a872722d476e8a8e8203008405c8e49020104962878661176e262c2204101817208440108101005e102c30788eb243210fc52c801328610406010802f0816095436c85db268a0e4c08093470bfe2b6456183790249040601082550816040432d82110f0a4f543f941018172084401081010102102c307843f25bd04062ed802f00421b6412a840b02024d149a383930ca604941bc837e824b15cc3dd895912ae258c5f5888516f231fc4078c1d289206ac092861305e210546ed942120ee0d2c1168b3a8ca71abc567439395fe0e4c5648ab325ee0f845004101805e102c12a8021017247143c2866108261a8c111931b115e255c5bc8101289111fe0f5823a88170084205847f0cb61cc4722447f8fca2d34010840b0f160954287866113161c24220c8d30d45102e01080b90fca09541088441010211fc2668ef303ee102c568945f1546158e8af87ba88ff008405c87e5042211045a68081a38a1e14330843f0101110601087e504aa11043c2847f099a3bcc6d08b4f03ee1eec4ac8c4b1f920f647fc447f80421f9422087851699110612a8021042211043cc865b28b5110612a802104221984a2d8021017219bc1088255088223ac20987e5105219841bc87bb12ae2de43518223207e3a849488a9680972dd49f2804b0876158c4c4425580422dd4329843b005e11fc10882548ca711fc05c80210c1f427c3f0456382ce4da45d480830df631ca23fc0b9004211fc32d8ba888ff02e401087e504222d348e287850cc210ec040850f28aa262c49142e18d6a2d020ced42d27c900860178021033a48f20fdd5910fc106760ce85ff00420e7c0ce85ff03f50ace33289e083f7008423f82b3042202e43f9877b0fc2104c21f8a5903f61eec4ac8885215619646cd94ff02964caa0fdc38f15210676010847f056600bc2ed89ad146627cc5788aff15f22b242b18af72416180c30281fb07c21eec4b5819d0e3a0b8482f4563805e084405c87f30ef61f8421f90d50f5219649428b7283ff30e40ff447f85660d0c01082110172424c3f987811af2232216dcac925ee2e3a159c02105660b6c2ff839fa4fe2cca1bfc6af1571) (q (ReplayFast.packedGroup 6 0x23f670a89768ba729d45488ac3169247e45878aed084207241bb804701fa309c6fe433d936e16fc2e487e9023a0cf400e866320aa11a4887433d867a1984332821b00d2126c2cb80df129e3974a1b8f2c867b3b446af81e305360a846f69054814326dc2e485bf023a1ef40508337065a0a7c4f082b31abe007476840a1936e04743de89e507b216fc2e687e9067a02fc2e98b6b0cc619948db80a11296255447e87150842518a5b5c9b70f7a04744f2833d065e1eda2e9ca7515862d241bb85d2867b0cf48e083010b2e4154234942896c711a482a49b78fce1fa4206c40d0fbd19be78a86611cbe35fc021440d8136284408e840d18f64c6c3378899136e4ec45b582f1116a0f8460592050cc21dcc7db49b7823a103463d8a9115862d245948b631dae03cc5e486cb27ed19be50888b712fa2dac5618aff169229d4548866f1426273452989b71c4e0f746188f4096d717fca978a64881b103404d87e90fbd1d5e6438ab4881b1fa408e8b7316d655643ab840d0eae28449a28c990c2231844be88f51a4a51225b9ca111e921fa494786e90bb6481c7aa8b530f624d7c578944315ea0f841ba857f0c2225f44bd89831b6a4cbc44c8885101e1c543918605044a2f1c1d94b6b823a1fa4aa5934514221844630897d12f623d460585a109423c5452294872b36066c56c4b578c22320a5a9cf4d00421ba25a7c3d5079e06cc84c4b3b95662bc4580889115e600ac5e887d08dd32cec3748af0948b2ae4514ca7b0d962ac2508cf4b20da4b32500cacf2aee2b624e1ce8f1585262e73a8b4893132c4c58e8715162d18b65088b028397108455b411d823a085478e81cb0f463b322e9cac3084247e463a948a8397128408e82151e3a1cec858839b072e19645df87e70f7a1e8c7de8223039628a40738dd28397183c32c954b140230b43ef411d8cb2262c00d8a450c5a31dc1cb89891d9a3ef482784c108d212fc11c85d303fa1a0408e81cb0e9526264c587a3131118b64c589c30982262c4e184690c5928065a78ac314022c3a5a7c5ff0ead2d3658785f5160518b64c58a450fce1fa432c868113861e8c7de823b1cc618b43ef4b3b8dd237da522c98b0cb236ec4dd848f27fe01aa500ca7515222bfc958857319bd27d68368ea0938719648298ecc936f29d4548942f15b12646766877d05a1262e32c8d7f2851262632c86810efe1df46dd84690912123400b86a703fa01ac11d8c77072e0bf4946898b1312259408d81bb1831262e087898a8397043c0e5898b81c204fa4c4ce510912174a0d4d01718aa0f420c6c18d035207324a6cc87084253844be4941990e2a52434c869222121668a9885907a124e654a8a5f1fba2aba491c60d162923b67e78592919f16fc7f88bc290d3022c0dc886922c923261748b2b169222341b683ef063e081c5494895842e01aa440cd39158921960f18ed090bf1cec6334859861a4f62414c1f7064d20564468b0119760bac56d869f0815204e2c285cd2032325a3efcfa30e651f762f88afe8fb71fd41f6881682e70fbc0b947a9801a12442cc4799a2060ce23c9c5cd0f0717c457d475d992a173c63b475ba50a145239fc1b90c6912c640288cf0ae63cbc2d08dc1001212c2275c4b5091213aa39ec06b182231c223ac7b508e91cce57f85f1163918d631a80210c751ba62ba857316051a6658c805f161519be16a84171c4518de57786138da22d0a307c0e70b25142e2f38fcd297d138657786d1152512f65628a7706ee03f43f48b43097a138456d8cfd113222dc8b18a9289c31fa45a18a7703920ffc34f87c909c214043de8a930b26458c05f88b7108a04aa280c2ff067642d407382a100d5138634f83ff0f921fa453b85330b1e165c2e483e923d912f63f484131e960bfc8608c2307fe1a7c0b08bab0f922ddc14c874d220614cca7d833888832c04205c5f1163d0fa605f83e902563ddc02f43e9963e1a7c06f8d672466198c4a5435d8f461f22187c383084225dc16dc8991f8109062bd908c84231f6c3ee81bc841f52a48c0419d8042189425d9120830b09a457e416580421fc2080c2170d0502e63c694c08103228c612834880c319648e1402f87b2097c1d84021805e008404d82110172011403091c5010240bc2f440819c920202030c0b9004200bc02287e700c20404aca85e6824b2234674411d802e4fd2080c06100421f9c0178eaf0bfe4752077d3531529030623784c480c31f8c010404b9b1e458a010c061005e2bf44408021018212f4060804b00c2008410880b9005e4f94077811b010210fc5f285b51bfe0b6c3cc865b1222137434040ef95ae2b049f2802f15fa105407784cd12222aa41c98ec914e503be3f28b4d27ca1f9459f91c50f0a19840db84410f062f92060c061009600bc0108211017203043f291131bfe19bc34c810117ca179c74d835d0226142c4a680ef174a013431541018fca2cfc34c8b31096e1382060c0610042084405c93e51eae37fc3f287930182046c8c18be51be2467c7f440c180c202e4010821127ca3d5c6ff87e50f262cfc02580c1164e19643db810117ca04448f441018cb200bc25d84c10bd22ef48e18165061d03063618aeb072612ec8f48be480970184010821101720304849804b0d6a0402025d09300961f9408e878f041e2d3208ec30521264f9412091831321) (ReplayFast.packedGroup 6 0xd565838af7046a2aea00fc2ff07fe0a84881821b21820f545a7801f003a07a40d980671bde1114384808d0a250a5614a91010e8e1cc41ff82ff00b6010c0758ba524a90a5617f9101134e19ec3db405ba2020ffc02d8c110e8a039c28089a70f7a19fc2cc405b852a44043f482ff07fe0d5424e84ff00b601ac3a680e704ea150202dc0430a6614c402d44ff8fd2325224ec2ff07fe1ef43cc4355852a44043f487e300860bfc1ff90c107aa104c0d983550676140482487370a5a14cc2f38f070b1e1824731863b0b9211149da8555194e20ac72a91ed254224142068d2d1edd10365368b2f1a362b921aac2ff07aa1ef4168c58f0b2614cc5204295a2021fa43f182ff07fe01a403282990e8e140486083d5003e0e5c0b384450f6e520c853409f8cba1eda021c2ff07fe0e6c19d80e12146026c06b801f0672079414a87e30086027c044827902d72ddc880409f85fe05b474b8445185d007e17f83ff003d010e1cd83ff05fe0ce419d80d701c2010c1228215182220ac32e82fa80fb1b1454240438fd21d72018d10307a9007e8ac90c0802f16fc25d8da7002b3a649264013802a005c0098031013e007a018c07d0062462c00a80170026010c348803327ca1af467941498af6186475a85a108c613fa06acd890d5100c601993e50062255c5f387cb01aa4c3400b8015002633d403e8c870fa625448568ce481ab005c00a80130c121844206409f80660d549f2403d80561864771403380661f8c52c80330042005c00a8013140900ce0098015002e00cc04f947d20c600cc00a80170026010c01e924d0b9228f44a9409f802a004c00b8033003e027c00a8013002e00cc00f804305a23e2204fc6b7013d00ce00b8015002600cc3ea88f88067005400b8013008600f40a4947d01aa422c31a849d0b921f9c276918b088a12445dd88c30ba6005c00a8013117e22c401985e90b26061c05f921502d6505c5db8a589777005c00a80130bea371224ec0d5211645f400a801700260524a3e8953093a173c820823523160084695449d802a005c0098953008600f40a4947d093a264451ec0451a5523e60a4947d002a005c009804319ea2f242e18045147a16e211ac0fd20b63d720a4c017002a004c47c8013002a005c02181492926264435f809e8293004c00a8017046a1f548be814920821f9c8c580d505ea422a187c2e9061d052633687e7231608d406a908b002e005400985cd1cfe45f43f48a591912004c00a8017046a173473f87e723160354845803d19e6052484a8fa491b30ba487b4235802a005c00987e9046903563f380d523162eec82081c919ea01f45e58fa507060d0c00b801500261fa43de8a591cfe45f400288d9215a0da42098c611dbe464a5ddc3990fce03525dbc1731f49035600b8015002620ac18280d482e710841b682e902e528f63f38638929f0194136911e881b28f48be432b86561f7c34f9505008a10343f7432b929e1efc1958592976b16cc2db86290c4a113467a8caf1d2d253e06991ff0b7e3e0c982432b8656037c1ce432b8656198c332894e86570e7419587b681a7034c5874bb39872564a5d7c111021a342c01f4ba98b6206e49dc4ba78976351c62e854d22412e4e32c8ecd171f43943534b7b8f6a42cc93a8a4107aa3a5c37a919696eb3d0c62e8111230d2dce5628b1114ee34e456d4b6b9476008452b4b638c22182c5628021156d27964c58021131126de1208a6a91170f7c445494b9692183458e40d394ea034c5614797aaa204d49428e0e826b1994abf9483010e44e2050d29512fa25ec4c188451252203c99680a1176a29ac5438f0d159d028653a8a911a1a2bb2020c0a1072e047409a89e5008255fc6cc440f9d1a2d22020c0a1072e047409a89e518ee16fc7a882fd023e1e5c1b2877d046e010425f8e54826b02843f487e7023a103c3ef809b05fa0e5c63b9349026a0d9460c894b047249024a5c7df01360bf41cb8365183208e46f185e8881f02841cb87e90fbe026c3f382fd18ee0474207894b0b5e18a47a28364881f02841cb82fd0fd21f7c04d840e92ab27840588de092970bf41cb8e631bc636cc60c823729ee006c72c466f961e17d458193e9172e2552069cb4923f2034a17ac61101a719bc64440af991234fc67e40a18fce26dc3f480a10f7e0dac1cd80af14ea2a4456180d305e920d6420881397ce438a17acb49039210848fc8b0f184e03f463088b3108225f422a812f1132090c1a740af81421efc1cd85f505ea02bc7518b1f156e2c0c53481cb0fa619be4be889911ea23f2057c9b70142181430185f505ea02bc3df85930b1e037c19584870cde478c2e9d259248e020c9399252815f1efc1cd836b0b0a0c4405785930b1e0cf406f83e90cde491c939934e87d3198c5b1433d8602478a057cb1f156e02bc58142f5936e0284069c95d20b2374c06f91e31cfd02864db87e9023a17342df85c901420cf42e985c90b9a16140698ac51526325c53b8aef102632940e48047025e21045bc8cfd15b60fa45d740d39aae16fc2e68ca501a62ad453d8a5f236e18449158d67155d034e30186050b9216fc2e68585062202bc5828a830d962b7a057c421191218444be89811306211444c88f51216203c4ca8eb911fa296c4ed8a63044a330c7cf881b102e20d43fe8d0301a60bd407f8f7d015d))) (q (ReplayFast.packedGroup 6 0x1fac73190310c763e6418680e92076353403283d3213609e2186c01906193536074903b29852e5e2e985c90b9a16fc5cb87e90042471c0b0816902ce2f7c41685e70c12398c31a93b50aaa37149c68981121635326e2d2331caa020a6a6c40d1a9a3dba2e9c7e90b1e471c0b08bdf212e163c8e3816702d2008491992730ba6198c6b2c46917ed2e5e0108b970b1e471c0b08bdf24bd2e5e01087e90b7e17342e48aef0d6e2cd49198b9697bf125c6089154972f0c3404186630f6e2e5c2349259276e3f345fb4b978106198c010859717be11bc458430d804205a41868b972062398c31d8f99090534963208d651a4937061ea8e9704f136fe2708b429b6b1b445424dab95f6369656e86d1150136563688a789aef35dca968a5c9aef0e0c1c68a7899bf35dc9ce8a948f171e2c3c68012983f3bcc66f8d8f0b7e311c0f38c1f0b25363e32d87310d023bcc4889267003e3fb266fc65b0e621a04779848f08d6244400f8cde86070bf4181919b171d363627c914c9b072a142ba8a809af329fc5418cbf1511220656d888114ed35ce58280310af62c4a6b8c9dd189e3f726b7c41b159935767278a9c817b02f4041405d80ba17b42f485510a2a198c6e6493992722b126abcf691541045656d82eb155900fe08a803e9aa72af48718b1693b32a5455c89d914f535462e184bb16da15646174d4991162d9269cca8b0e2a2a1a3edc011193a1f6c1934d378c3239da5c7cb8f0d4134ce20d8d151dbe388a677c30119dd08d65358ab9046a2c14697c5c30976013400a4d2d953a3aac308802115590a461488bdc9a1b12846864c5f81fa00f200ac0150b6515362e18d470976317c2a6924c9a57007432f9566891b12343434d0d8eaa3b32684d563250a3b3a682c4a118f62c2c1cd90b10fc6007c8f786591d9a1a9c16689112242022c2218c1917251d1e1808303010503860708395067504063a3810099ff136c8ed4cfd949a18d267dc6d115b933d62ac8634912b225419c4cf389d612d42b7854d1d9933be17f8303219e11ac0414ced8c1634e2672ccdf0cb6026c289855327dd337e32d8fec83e34c1c74b81f119b30c340414c9f993e115a33ec67d0b2d334639487ee998f3b3c2a9870299870c44595865b1fa6311c778830d091e020a068d4fd1de102960978131014a0342660d14f0d4e3b4492791848ef3007400c94f10d051dde3bb8779002532ee2598b5e996729c455f8b0b01fa127208bc08b022d32ae17f83d499530bc48108ea0994f1c0c384852d0a2532663de85b499233ab46434c8f88663bba641cd5d0a56534c41646ad95d22b8c3568ae499030f541e781b3088918c6318801298eb0374041479f85d21e7a639c8eb18e32e5c0414c6f85fa0e5c85d8089036e08f46d94c45891e1a1261ec275289d193e3278ef8986b12d4273c48709cd30be2db8ba90b65085e3418681042e125c0354c2d94ee1d645374c27a736004a612c65917ed2fee150821a97ef4dfc9dc4be594ee29a401e8a6690171984046878710152eae330852d20462eaa5efc6a1296244825e6d19b0d56116c03f4bbb8d46453c3ca4bb78b7616d425d85d888b706ec6e740878f6a0c041819268810b15ec22d40838106021c042801297571bc4350415b82b617b25bdc77f0efa004a52cc6611fe928f63308e82940b1b1452d407d80fa2c4a4a9cb1912a317d45a048f98fc61f7a461cbe31ccd22fe7838dd30f6e20b4458d2c923b217b2415cacb05e22ad23eac3951dd91d763aa8e428a63078c11d449d9c9e2f44015445b8c323204727417f8402001c008831f02fe3aea14ac7f91eb6116c2c540b7806e00e468489e681631f3c15d87d280b310fc0094031960a3acc567401f87fe0bfc3f187e9003e006400d80310d1620ac29880b101be02dc19d8541072e01643de80690b2a555c24d8163203a045e0468444816320ac29880310d1619ec00f80190fd21f8c02182ff07fe1f5407580b11d2e0a543db849d0eba11140458e31022e16d42e18cea8ebb010c00f803110561f5400c80eb052a1a2ca77449d8d161d74a77849c9057007c00c82ff1056311c14a482b803e05745d5429585fe0ffc1ea882b24a900c633d82ff0f6e00c414a865902d72bdc06dc5f1162900c601882ff003e006402183ff016e1f5407580db07aa20ac0b5925490570a6488047d5803e006417f83ff0a820d56034912e816f14c400f867b0fc60bfc1ff80df1aae16fc61d9349220611141ea808d016e35c2018c7e900622c2c58383552a491d76581874d8be22bc21aac74d003d00c60188295803e0bfc1ff829480630ffc17f8043003e00c400c835506720cec10b80eb188e49521aac0430fc6007c018801b00320e5c1aa806117251d3632c8d7e80631f8c33d801f0fd2010c17f83ff0a62104c0188b1f052a1a462f88b008cf7007c00d80190fc61a7c5cb90d3281632cc78c4531803e006417f83ff184602cc9188540806300c417f829581be0cec02dc7bd0b2500c617f805b14d22bcc11a8ab7072e00c202dce4f1306203c2f88a6515f6458c540401f80860bfc1ff805b052a007c018c339067603ac018449d86aa110424e8af315f62acc448875f0079127624e85018be22ada24ec2351e710d5653683551669007e14a805b013644043f487e305fe0ffc1cb801f267a019c0328b7b0f6d) (q (ReplayFast.packedGroup 6 0x211c0f691f3019a2c943f781cd15f62a9caac8847168607b4585804315aa244420d8e7700622d5c4be8b191a0a23d4079802a819b192c0f68145039a483457d884723e62a9caac8ae916862c2c0938a0b138a11f43c9858b163218049a0869f00622b54330841b1cee2d5c4be84a111ea1a843538f5d1f2e1e1c0668a511062064c41c90510336040a325c1450f290736a8d8aa6828b0c440a28b25028e2d2c42388811685051e1888847168607b42e687bf07322afc17487bf06d62c2c0a3822320e241920a3c6591f0633020a2c311108e2d0c4658afb0b9a4c84085c64b157e0e641828fb903fa051408591771b5d05161b18147028a528407181cc8c9707b44238afb10b62d048f98a8d0702081c5a18b0b024e282c4e282e9225220441ec83ed12a22c6487190cd129a25f4324864b01fe22343fa8ed3064525462e680310b26038ca304811840e33a44088888924f1a7c4c648cb8b0a0c444238b430be22c64440c69f2641216e4238e6c8eb7081c3ad484780422c643cbc7e312a11e568828aa683db07b43f18b4103da1d76010863b8bea2c62086cf43026a04348bb41ed98f614a455f8aa706da44a41748b430b8e292c50589c5151a18ec3da86610cb219940f68b25021a081c2da85b70eb6130c5a08031262e18e404481b50376120a31dc5290b8e18ea3adcfc107de38da33dcc1f006118ee5a193210f6e4a7c26090f28c573e3c0b945d3803a13045c945a789761d7462e45298732171c77e8b5f0986169c0dd85d30f6a14a22d3ca090b4d174e2e38b5f09863bf40dd852917620c1c1848bcc8b4f466c2d88df08a2b06eca15450b8b1e164c8e38491148112f60e3864088cf00c43f7440d96f61aa21bbc42115590c3652e82f515390c0e5b18ab4846b2ab44c58b6e833b171c08889b2826b354462e40dd8062018601087ee80bb0c04181403180c20174018804500421a7c09a87b705fa037209ac39900421ed40f6810b06c6169c1b240dd80c200c4022953b00421a7c7f280dd0bce4dfc28540dd8fd2103406e40618042017409a87e90062011434f8c950cb24e140278d2b171e35fc030846f097e142a09ac7e90062008434f95591f720dac1cc8a11026a013c53e925d26424c7c043875912fe260c16e8943101e167209ac7e9006201145b694e50339021e80092c280bb00c43f48045026a017423380210036021c2e98d7f00321a7c25e87bd13c24b2407585e90c12154428a852d0f920f6411a92bb02be4c2c4c18ca5101e3c146899540846b0134508864329ca18ac1868377094208d475744bd809a0084018869f1422190c3f48045192a539474384a11d5e0c3411a84bd162108d611a8b572a45174e00c80210d3e0e5c4aa802118322f2c2d3cf9918d9119e01080310d3e01743f493bc881b14b4acf405d826a00c402280210d3e19647f28d7f0f6e02ec2f685e900ba3c64aa6437796a62dca186cb4315aa2c2c5388abf241a211a0afc467159d04d6018804503da04d4010869f02be4cec3db415f806201140f6813502be4dfc2f3415f8fd200c4022813502be0c3400e81ed009a019c2b783770f6e351c0f38bbc86ef04d42f3813506833f3431a430d83da020c7e685e717ee4dfc260863482bf0084018869f0fd2057c9de41ed8cc61994041415f8fd2057c0338def2839057e09a8031008a008434f933b02be54f4041415f826a0084018869f2676478c02241358fd20084018804501ba141404181350f921a7c6f2808723c504d63f48031008a008429680dd81ba554409a875a81d3130472a40dd8aa61e54a6d8089290646b2018c7e9004203a4018858f1e0e165c2e685c9259213cc0af87c90e1607b460880e701ba1c943048e63276a1e5c8f692a7271a25ec4c0892912163b9c775840c83db1fa4018858f0b9232520afc0310b1e172407485970fd21f1c0578689192902be0c7829f066e1022018c0e90fd200849a791c70b26374c0a585cd0f7a17240488031092e07b40af87c7001a0624680840929a612943da90bb015d057e01091c703da123c0a5934f0f921e74608867f0f6e057c1a085a71a023f44057c927210e4a9c740403181d24d3c2c985c9238e1fa44168fcd0bce39c4074934f0b26172441685e71ba63f3431a85590042485c30491c70b9a02443de814b08ee16143f4937f0c861ed43ce90d106c61f241ec8de5238207dc0188b3d15a62c2453780af157900c60108a1100622b6c64b888114ee2b1474a837701fa268c4524031a61625ec4428031061a2b546f98abe806300c45678e9515710c364be89170e1a19da0f6c48f092e196476894d30f6e07b40af85a681d319ec3f4802101d2174c592863b119616fc2e4830d1a9a165c8e3882d02ce179c7318635276a15546e28e008c7703a43f485d3164a00845a1867b154e17342c7859301b218ec546885b010649cc23684690c1236bc2db8abf01e6253242dd2330d662cba31dc0e90fd2174c592863b2466216a31dc0210fd203a45a18b0b23e617342c791c702ce164c06c867b154e292c4e2808324e6116423686351b5e14dc9858abf26da25f41b682e911322da49bf8b2e8ba7174c2e6858f0b26038c5ef45d38cf61fa4553802114e2232c2df830d168616fc58591f32136020c32e8daf157e03f44a640e98cf61fa401085d30b7e17345cb85970e4a) (ReplayFast.packedGroup 6 0x268e58487151609259e57c871515e9251e573871515c51f1e3e3836b244e259c548838f070255744a38aaa92cf1f1c1b592271a720e3c1c0955d117e251e02088ed9f7230123e3c7c71a720e343cb48bfa53a2a823e3ca91071a29d23cbca6f0e2a29aa3b0c9ab0f75187e30f81b10031187e98e81b102d914b630f90be841f1e541a0820f0d050d06330880a844f172424a84ed09e212e42b7417d85fa54ec3db86630105057e0db811e828b397c04140a19a9a2b244d1817d15aa1fa40208ad90bea2b3401080a1028a16fc0af414581422abc0be8ad50fd22b642fa8acd00422b6c6a68ac91346010454b89a5145627ac0a2859282bf2b2c5578adb152e1fa456c89a5145627ac2e6830f14c102860be8ad50fd22b642fa8acd134601046a68ac9014216fc6e98f070a523fbc66d823914b24d3a050cd4d159205f456a89a30fd22b642fa8acd00422b6c02080a102fa2b543f48ad91a9a2b244d18041152e190c32c8661159e2b4c38a8d8b16de057c4b785c9122e163c23b8676814354ec3f487b70682037c3b08065044e14b4279846b08de2e242cb858f0d4202fc07185c90eaa02823b0d33b08d61d462cb858f0ac3173468b452d8f6e037ca9d822708d614b47788750844f3f34a398d650bcd05f66a68ac913461d8456d817d044e180c2f98ad9159a00c433088ed0e7215845578fd5232a1e5c475851126b63f345fb45618ec22b6c0be82270be62b346a68ac90c062b6447687c712a2298401887951346198417a8a7d1596158445f48ed9a9a2b244d1876115b605f4113860315b217cc56680310cc21edc28e81990f92507406f83d9152e2abc5088a7d05ba1b144b38acf04463fcc463cc1f198105f64d181710c0a17dc0be818303022b6456680310cc22ddc3db819905ce037c3a38aaf14222a5c1b68f3308a11d860108d0115990d0640588eb0a224dfc1a042278f961e6c6a68ac926ce2b1c3f7822714fa158653081c90f3617244d18993134a27ac16e804d002e2b2c30882f5155e0e5c54b841f0ac2157466e8641118e23b448487550eb22b3447a8ad30af619846c0456193260e5c2e484f1092a4c5a20fc2dd0392251c4a4890b101e19044c3916307d64ce2113c9a31a9a2b244c9836b0f9655641cc8a7d152e36845578a1105ba107c11385610ec231a44bf8943118f1e84362870b118e2b3a113cd4d14fa0b743e089a5145627ac5e48455089e18f41f587fb16ca089c6a04bc9916e22cc44c8be720ca438c1138cbe883f268c66a88b71132449420f80f317922b2a6bfc1e3043135362c285f1263635345664d518c2e4baa6a6c7e915aa4d740188fc91de6133414f89a30cc24d2c10c4d058e8e1eda4d1ca7d134634140228acd15922b543f485f915b1341653e8ad11a0a54526a3c119119d34167f98d9e8adf12546cb856f18ce1a24034904a99871d7c6614d018bea4eb2016ce0512fa23d448d85a9005a310266cc65d01053346ab1868299870e04174842126dd057e32c815e997f208c47f8606997b1514157882299671d1c19f4b7f8c1216c45bf87ce992f00843f64c8f85de03141914c838cc6199497444a5894a01aa636c5bd1f05129625280d897ef16fc31a4bdf8aca2d02400c037100120967928824828f0db40a34bcd8f82521a5dec7cb27f12ec606f91ae9367166c4d94b9785ea3a324fac34313e90fa600e83e8972706d48d34a3d82c63f9a070c2fd01c11f563b98a3c86130c1464740ed85fa1f5206fc30701d9020e06f808282bb0574041416382c6020a08cc1190105036606c808281af035c041416982d2020a05dc0bb010502d605a8082816702cc04140ed8612020a051c0a30105006e00d80ec82db006c0b64019803205b208fc019023d16e625b85c50b7102e604680890c6a02e25b9cb1d0c162c3a5b4ccc324b92d8e3e78e7724c929c60218a7096a72a1491d8b14965f52ec5a4437786ee2a52504c7950e6228243ef4ae9839229d2520ccbf15c128267f98a08941b52245834a098e524822090d0c9024126ceac592fd0b4a32fc07e8a6293471ae456849558bea2a12493ce1d15fd239630c914a91972cbc5688b15151229b4440c2dd1a65216e3068a84905332cc58c4811a74645ca405cfe51faa020a3ffc04f155d1e5e287880a8f2b1cc40108cd08f2715cc3ff87ba8eb7192c623469f8ae630a2325c30b19b1173e3e4868907b220a216dc59b0c160b6c8f944058646162c2028f7e819b1ed465e4043808603340228b4a819b192c58c80210fde17343258b19262a00842e780cd0086164c0188b7701b22834641464b93ae2afc2e780cd15d2010c597864b181a2c2c4678c790266374a325c8f512fa438c3cb8b428b9f17342c742db80422c620f6c0e52511073608988ce828b02fc0b940cd819a1d740a2414785b640fa0a2ce6d0199042e1ba82e90eb503360668b0b021631ec553410b96820c443f19509019a2c2c08582e91fee2afa085cb410fc62d0c021810b163218340668b0b151a0e047fb8b43165e2afc9b693f91a7e2e42085c5cf008a163c4a8849122a503365a09559154e166c0218b2f13f21f8c5468abf26da2d0c8f9822926aa1f4a021c0cd039a17342c281ed108e47cc02188e517ce2d0c0a38e77164a042c56a40cd83da211c8f9804311ca2f9c5a18afb1cee249c56a4043828a)))) (q (q (ReplayFast.packedGroup 6 0x486a0e1c3f3128e1f042a7955d0b9228643df836b0fce262c01f87c30bea374c783898903860b8c45e92448387172463b946e819f1f042a7955d143207243f3898b019e268c15c8d390386157462d843e83871f042a7955d07e6251c30d89670b92049c026803f09de430c2fa81c31311186e3e0854f2aba00fc2c28cdc8afb15ec30d80fb0b49153e01f914089cf12cc27344c5872a409a21fc6b316450fce267803f18090ae650c87c10fce2fa206ac62f0c61033e6a6803f8f8200fc4e18a1901aa1dec4c5875508421f4406788bf212a34e2067c7c11432033c020955c81ab28643e080cf2aba367c06a898b007e270c15c879705ea268c2df87bf00820e721c4c16901790ae63e080cf2aba367c06a898b007e0b8c4e18f511a720e6c45f804f212a028464490e30fa6268c4c4860901d208c69198c7081ab28643e080cf0fce5572067c7c1007e270c1bc823116b2255c5f38b79019e03541ab898b05c632247138c8707e61f4461889a30c121c8c15382b9002639bc2618ccc86af1f041ab40cf8f8200fc4e18b5912ae2f9c1bc80cf071103563e0803f138603544d18b5912ae2f9c50c843f131617d464389890c1250b221fc77b173503565ac895717ce1f046448388819f1f0401f89c3019e0bc421387bb12ae2de421680d4821f2dec07481690cca111c68540d598621f4c11886170c0a1c8a067cad30e2a2b3a01fc0d513461f04087898b007e1f1c0678bf72ab908c6390871b1645070e2aa86d6819f043c50c804111c608c450c80cf007e133c06a81c30cc636ba0e1c4c51a3e1aa468082390142070c009423194321f0406782311a3e395468080a11b8a05a48184231943201043e0810f097e15542a7804f0bea02844c485ef246605a2087ca190fce08c206ac0d50982037c087857d02360da469c869d007e286421f8041117e35946d780a08afb043c06a84c101be286432b8c6906d110fe3e086d32ab908c63e08230821f03543e084c30afa004c21f84351432043c3f6457d81aa130406f8a190f8208e421e857d18d20d9464c87ec8afb03543e0843d131610cc11c84130982037c30485b106ca0dac50c87c118565574087c0410142359445f40d5819e1aa4067810f0afa16dc2dd87c1047246cc06a87ec8afb347c08c835f0cc61aaa087c0cf1a3e1f04087955d01d21a8408c8ec10f7a16da206c7b5208d0ff611c83fd1e35033e3e080cf04635574087c03f0da634e2067c0cf143103562ff85bf12cd033e02088bf0f821dfc5bd8d6501420c1421a85f51312059c9198482807f00fc3e08fc7071100fe50c803f128e15a425c89f9009a17fc27785c912cd00fe4a3803f197e268c50c87c1019e198c25a8e5527721d543bd898b01aa0104308804f0ce602844c08305086a242c1b183990f2e17fc0e489670c8217242ae8c3481ab1f0450c84b51caa1dec4c5955d197e268c3aa87c71c75033e50c8947019e03545bd94f90025035608787970f82035445f840d0afa55741188cc48afb3594050440d9a3a070e21a8a3c81ab286468e87c10f8e0104aae81c30f76255c5f380d5147a08c60c98cbf13461f043e38d3904620e264c5835780423712118c9591816149c3e18963101e255c5f387c1140239dc20d862107e6113c16a872281ab104c21f835701aa262a0e1c7c114320104aae80df007e32fc4d187c706c6104c0dd843f0366262c89185e91311043e68e80df021e035c1ca89e0821f286401f810f1a3a037c3e088bf03860d8c1b483990472557400987c10a7a256460585f5179a262406c92d70179070e65f89a314321f042099331038610fc4c58c61009e25ec6058a0083872dec03f86a8821f037c0878ca306c5043e68e80df021e0da411c81a1947a004a087c357086a1032067c0df128e1284087803f197e268c3e087c71a7227e409383430f8255743dd895912ae312c5f38c7f13a62624010898b0c2231843c986050b5216842098037015a08c40d081030afa0d8c41d839510661fe445f80cf0711043e2508947197e268c3e087c71a721e5c087955d0f76255c4b08be718fe242c4e989890042262c30886c90385043e65f8a190f82010445f8d65014217d44c4923302d233f42f4403f997e286401f84b9096a043c04887c10e7e17a46e24be98c22262a087c10f1a16500a01fccbf0f821f1c50c8d1d1b8e00fc3318e550d4e1d543bd835901e6268c3e0898b143218445f4803d0f762624aae899319a9371e50c8d1d0f822dec3548e5504724c7400990311b8b17d44c44cbf943212ec68e8dc5023632fa6e2cbcf1b3f17fc4b34d818c5218940094d659aca28b26a6cb210e2a2cb2680c0410fce013a646cd3f191923b63dc8d01073223b2680cd390f8255745908a1913863404114839b117e35343e089c3147e26e44ff82e3028d35963f38a189a9b1f9c4c54d018f8255747a8896719bb01142fc898899ab0084022804113cb026c471c04f0141070e591871b0e3a28fc4dc8a190f361f043028057102e238c0e185670a7214ec4e989e4838728fc4ff8b230f8219042fa81c3131200844c5907b0ce532fe5bd80e9023131a626084c30236342c08c4baf8982130c5d74bf78c221eec293895717ce1f3c3028bf70ed21b1c5914bf78f76255c5f380b121e21c8e5e48b230e463c4a5e4c71d0e2a3052311c62321ad) (q (ReplayFast.packedGroup 6 0x18dc3f4954a89872a4c5778a77008e16fc50c84c30b6e4594079811b0c1207245468843108a302c4848809143a1fa45a4899100823c5411a480990122d0a261ca9315de130c50e4a8d83920e3409744c394323c1c23480df0b7e2a4c2618a8d0fd231a465085b50cb214541b4823919b6103a546c0df171a0b5a50ccaef14322a4c50ec6bf1669286695d85bf14020b5c60f87ee94031efc08e839c8c5f16fc8b285b7037218ba4e2cb691559270e06c85928aa7123c3ad45138e061c1c2a9851292ab0f3c5a78c8105961a8a2dcc3cf086a10cc009446785d23b52205c03105ae07e42f88ae113f20e0455b81cb05d239045a982230cb21a9c2d384a116ae2c0a09bc4bb174e448409b937f0b710b5e233840b05ad07360e6858e85af0b5c58044e181f603dc5b342d796862a4c3688aef0b923e0c78f41f985ae005c0fc8a93004225520fcc9c30042271416b81f909c23fcc3628a14938b270c16b80211f45270e73682d690df037c3db42d7802e0b5c010803116910b5e43787e3138607e400b82d72935270e27080171fe61f8c22048c18e464972437c4e123aa211e7f987de89c3138401087e3108e2b842fa8aec908f13844238021150a17d43f18a90908f1b440fc44e183f2005c27048218f6a19943318083056519562508bb489a700843ef4347804223e212bc41505e24a4c1a341f9802e211c5a14017940229c400b8abf03f20bd458541f994022a9c5a08031138628645008aa7168200c44e1860d002e2afc59b87690ed629c40218a4b138a282c603836b073a4c2c00f897d1306028444c880f0be60bc443790811a91005e5008a710f962a9c5a08031138628740fc8f65070618340e48b370ed21dac52589c5141617dc2f980170c3a237c40b83eb151a0b641018987116e22ec44688f512160c9c05f8dd31616388432084d30acd005e50092a704ae2a34021804d1302242c4be88f5108a1f2c5538b41143a00c44e181f91eca183453881c90c82157432a8b0b002e374c460949e8cab2804021804d154e2d0401889c3254e1d5471084a11d9a13bc64a42579302242c4be88f514022a9c5a08031138628743068a71039216fc2e486411616527c2698e2083f328045538b410062270c50e860d166e1da43b58a7114962714505801f18ee02842df85c908363454585949f12fa260c2fb85f30af6127447a8a5d01e603dc7cf882316ca2f2c3fc8817151a088c32a825705ee07e44104a1d94022a9c50e8b40954f1f2c7364a5da1e22f446984a478cc619940414a01a9ea1d640188a1d254e1f2c5238c2d14022a2c0268a5d0b9231dc11386c5293529763ac8a8b0da2527a500cd53270e260c4078a00948f00c44e187cb254e287430687590eaa3d441b5839907362a2c55e8f650d8a0ba479d8d41148719646014a1d8062270c50cc5f1278d28068b18a8a93db25f416c861d0bee3bd24e1cb190eb22c5a483ca7116322c2c5538abf120e09024d1c5cd2a5203640a0417d82fa4d224b3c3051cb6259a4bbca03148626f455d936b0215259e6d78fd518e605a418485ed2062004c7cc8da2928f16fc2e185ff1f46026c050804527e62a0402780410da22bea476c0410fdd22fe3b9870290671d6450e461d8a5a208c83d861c8ebb1fac0d4456f8eba02840028b4289db12542e484f109da15242b747a5979e12ec27783590f4a1aa2396d4171732142439685ed033205a23e3cef10d0a1a040f187a30d451f0e32595068f2f197c66c467d85fe4404608874501ce49d433e87b68ec729ec39fc6d115611c867a185c5022230942d943e392ba192a087ca790e422aa408786bd1545043e08783e30dad1c8e32587b68daf17d455543e3821e1c845548a790be22a6c3648aa10d9e3eac39d8aa6821f1c845548a5d152a240c54f810f07c6227c4b18d1887c72a5452e80fd1552008455686d70eaa0ddc4bb834f0f62088cac9895718fe3382087ca9d0e422aa453c8a9f00422ab436b8755021e19843698c5d1531043e54e875515522a7c0108a791eca0f8c0108c5d09761ed433286a9009e08ec54b8089058a0b2c08783d68e430e7454a8a790e462a7439f8721153e0e743df85bf13c91c861ce8a9514f21c8c54e8a5d0bb61c8455387e90f7e2aac2df8fa28e431c84787473f94ba1c8454c87e70da22a9a391ca9514ba1c8454c872300421f9c54f8aa70af6182c0e485651a491c8e52e8a9505ea2ab2390c9930f7e2a6c2e18a9d05ea333c55646d78f960ddc3e88bb312f918c65518a790d722a9a317d11129d6126c2ca462185d210843b18b6e8c37063c1e9437baa2229741bd8a948a9f3b94660443f94d2032457941f59b5207d21f9c6611b5d0d5e331811885c72ae41718a7b0d96264c55842e395720ae41ce8a7b0d66010455d42b9807e049c2e689d715722af43238f5106d60e6c53d89ed07de2dbc10381c392de245c44680cf8cee0c9c23b80bf0b2900fe3e083f3128e153caae80cf0f2e00fc4fc89c2807f1f042a7955d06ae262c01f80cf0f2e23b438a8a47140e31f421081c3117e042c69c41c38f82153caae80cf0f2e0fccaac8946819f049c1f9894714321f042a7955d0c36259c3f385c91316072406781c30c1218344c482b918ee3fba15cc7c10a9e557450c83f3128e186c4b387e71316049c0e480cf038618344c486090b92) (ReplayFast.packedGroup 6 0x19843988681042604046779506855b3bcc39886812ac614aca0e42138c7628fc15686610e623bcc109897900421c0c3b987f0855b1cc477986610fd21f8c266821312f215345c082ad002e363a266c6610e621a04779801f099a34222a6c7311de6198410989790e062e043c486710a9a14c2338c6610e621a0435384dd118d18ee31d86c5149518ee3f486378d92293a316c22314b1184e87090f28b4f2c747108b0e888319848304247848e28b21f3ca0f13922d9a123c5f50042103c74e8385004211046058605136a0f9c12385270936312c5e2828d102e213440f886103ee103c74e8a150e162214a298f1d041a15be35e8b14888300842078c4b181617d458d82470ce2332a207c56f0882103c60582470fce18ec38f8a148adf11040028e8c881f103c220c0050881103e2fa840f156e15bc3e087df0b7e17345a68d3d14d114569bf8514881f00143e0840f0ade302c1f387c10622169c70f87df1cf2173432d85c31aee2e722e1c48f10dd169e3f3863a8adf00140c980211896302c1f383a50f7e1f9c1b5856f048e2f1470f870b03ee3d6473c459d808a1f7a2afc3112739153632d880a8a27198445f449b8bea00145b54481804227ea031c2fd21ea018c7764467890e345c2ca44418042064a21fc6bd152510c62348e54883f49cc78c85ec88171d5452144058f6a0b9c5cf415b831e056c28880bc870f03642ca436f803a19a428942d7853e063c03542ad8f6e079c05a8592846b196c34195630a1200843f794090f6e534c0f394b2826f1f3c09b87d08387183458c413791ca072a043ce3515e1005e3f78015832600540438213002e070c4fc81370c6208d4544885b14f6360c2338a8a846b010c4fc84cf081608d209bc1371a8908d66a2836b15362acc21082e919862bdc32c85a6838701342a68e7d1d5201342a6898d0d72036a00bc193002a021c0e18213002e3a8c11a8d770dd20ab42fe86010be228ec4fd8a85160626d458c8b17153e29a421f82dd083e2f74148897d12f6260c31680f711d2223447a86b91252203c182840518362c542ce87af08ee3b142098cf0855b35dc3748afb15f226b44f98a8115362bc45328af312320b740e48a5d0bee26044c1841f1216203c3208ee90b3a0faca334235810e3a8c0c980150426005c26789f900864c2c4bf89831286203c11a8ab315022a6c210836f05ba167211ac0430be22a142058a9e8427196c779873112f21a0466387068387005447141378cb204da043c9e5002b007c00a84cd006100560c9801f2ab2070c00b80150c861ed432c865d0cbe021c63b83972176170c07992e90dd23a8c5f2833b16c60f644be898311ea203c2d286991dd22a0a043c193002e028464588cb12fa2264a6b86b910b629ec6c1819a802b005434284891a090056080873d00ce556402682151a0a33cc00a82fd18ee0e5c63790bb0b863faa00ac01f0386556402680150326005c0508ca5010d00562e184b30029021e5088829010e25f44bf89831132250c40795890be2167416e8a848387196c77987312ac61a0476784930912023437c85128327064c0e1823505ae196c1c384310d06084c156801f28121102156ca93046a2d0c0c981c305ae0b7432d84310d0607dc340848909260e1c5568ce50702028408a83db22d628444fc82ac8863070c11a82d70e621fba1c3c65b0fde1cc463342358fd2084e0e181931fe6552a0e1ca93165648d49f087e92a96084c55693e10fd22d241f78a930702064c59582070b920e1c59e898b046a191c0e1438783264f8478a84b50cc2084c46042ad96862ab453b8441013602841ed8815116e3ba2109d2370426010416b421383262e340e6c2fd279a1d1a0c9c193155a2bbc54992bb143a047430941af8cc236620c9c637039a29dc57781af162210c416b87e91692064c01f8212832710c416b87e9039a29dc57781af162212040c9870b04272d2454983870622011c52b8a1703920fbc5b7896f12e625d4422890b101e3cd48c98987055a013c109448188620b5c3f48b49167a2a4c0e68a77070e2bbc02381af1622295c4e88a1710d621c460b8c0b1886242c45c81c907de2dbc54686051e6a464c4c3871b0e3a03ec1568818832710c416b87e916922cf454981cd14ee0e1c1888aef008e06bc5888a5713a2285c240897511aa1afc59a86591d8a330478e8477091e088c0f181f70abe0864128827b053637b44c8860503262dbc16a91148903224c21882d70fd22d2454981cd14ee0e1c9b98ec51e3a07dc5e294fd014110c65778a930c264aec32d8a9306222bbc3948c2112f21c0c3b98a1c84270fbc5468e4d01f603f421841cd839a2b1431b85cd2a362ab46df87e916924974109866d119225bc1f78cf9167a1f14385840f0332164c2c780d90902126a109c6372a362a4c6df87e924ba17345958809138a084c57786591439271698a874a84271a0c340848f092e103c8e3931502d2084c03548098c6e546c4e244c38b26163c0718b7722a107364eb8636835f130c2e38809160206bc29481cc835f2bbc54981af16921fa430941af89862024580951b24ba4dcc26188091602546c55685c7143219642e9929e828302fc0d7814094330fbc3e08ac50b8e2cac9f088c912de257467c8b3d1087198494f41338266233a404c5850c6d130e26186379526))) (q (q (ReplayFast.packedGroup 6 0xc2e10787e90126280c18589ef1a5e0c2c4f7820f0fc6285c3068093140600dc2949559085e279a185c20f0fd2282c09686c313fd083e10785bf142617fc4f9420f841e282c4ef812d13fe024c50180410d9627bc25d8d45026a04342db86630cca04641ce420f93be04b436289fe825b04b43de820f0126280c4ef8659026a27bc3688a0b088e095e61784c110dd083e12b8a13041e27ec4f380370fc6285c185860d085f25344f14257841e27ec4f3812d06d6095c4f180b7112e312c2fc90dd1f1e27ca12bc12d06d6024c5018039006e04741cd8a0b13b6277c217825713d50c2e09689df0126280c08e8a0b05ba0e6c4ed836b007200dc210834f113222dc711420f8126280c32c820f00ba1eda107c0931406196409a867b142604b41b589e3016e225c20780a10f6e192c1858612825b35144f7812d08ca278a096c0931406301c24d89fb013627ac63c89db13e6196406482eb025a279c107803106e317fc509412d807200d401b83710259126e60385f113e511960498a03023a282c150c6d113bd014601a803703920142049c09305410f8e32e8d98844316f45c54093812627fc35989de8127277c2a683e309361f2c4ef868b007200ec35c8a0b009e02840498c41140e28242328c2112f2196c383846b0eb5024e11089f713be278c1c08a130d16247c44f80b7128e17fc04989f31e0e3dec84d8d468937126c4ef43e393be0f8c509849b8fd2126a1f1c9df07c6153650b87e709371ae450543e38d160f8c4fd80452a36276c11089f70b7e00e401b803b180e31dc1b589e708420d3c44d8899123a22dc6208fb1140e35a405043e393be08844fb8035006e31ec4ed83e3072e279c41a8a8c87c708844fb89df1a8a1afc4f742218442285c15087e714161ae44ef4221854200ec11089fb0af600dc30c85ab11ea25f46a58a0b0fd20d462fa8a1284430884150ca0f0d7a277a110c68b008a008450b80390076184411088f711f623d448e889f12fa31045038d4b141609444ed8c6108260a844f38e7712ce0282150c021142e00e401b803b1c360d444f1872d014109464eb8c8913cd08860108a170c2200dc01d85a88433197c32e838684270bcc7c3412f84ea09b40b181590a0e01aa080c089011616e4640409996321fa458d4095826e026c64540238096008c01a881880e3108424e406f89761c82036c597092e123c0068cb280ab1e5c2cb405382ba01aa028c849025d012e50f806d00de014c038805100aa012c51080950d7a293a04ac06d00de014c038805100aa012c510809514a61fa435c8a4a812b01b4037805300e2014402a804b144202543598c14812b1f04036806f00a601c402880550096288404986bf145d024e7f9859c809701c4037806d00aa014402980931e2618dc17386710096288c04a8a4f01321fa452983ef0936370c12888b703ee38da04cc04b0c6e1ed452586c5013228fc0f3821900d2019408094d314a50406049804b1446014c038805500de01440368f130e1e126a04cc095149e024c525804b144619c431b87b50d8a088451f8949101e370c1ed8a2b246636bc309864a812b18ec0258a230ce2040404a854d1e3a294c38583ef054102560258a230ce218dc17381f7012a294c1f791691b85025602586370f6a19c43f28a57009e02545158a371b5e0f8a025c04b0d0a084a04bc48f21f5012e049863705fe28ac50d804b14a61a6404b80310fc628ec6998a568097014c038805500de014403680931e26025c04c86990082292c0fc870f00961e8237cc4870b1d1a6652786858c6e1b4c0e68a2e809718dc17f8a2b05fa289c20a804b143519c631b838114460bf41ba8a268c6f541c31b8a4f0203014c02a806d00de01c402881008c6f024c029805500da01bc03880512a0e305478986c514961fa45298bc90fd2294c020849b1445025604a80990c2218dc320463b8d9e292a31bcc530f7515363678a4b00a601c402a806f00a201b47f18100899b1f8c00b449b87de0e04150cd6b1b850946038806f00da0154028870b1e3a2f22110c05300e20154037805100da3c4c3cd81f9012e02643d0870b0e1a3c7451f4213949e0e6c7dc8041145e1b4452541018d923052049c10114a619840498a4f071e084c51f86cf14961ca423286d3145e12246338a330f7617e44b18b6b101e0d04a108421144d084e31b80938202294c049804114961b143688a3f145e3fcc76c409380e201bc036805500a2014c0498a4b04261b1460a4213842604045298a230cc2025c04a822107b21a0c38587c50702327a110c2210126292c109810114a6288c33080970132094434187550e1624fc3d0425184261984341879517561c22110c0931496084c511810114a61984a5382510d4607ac11d849b0d9e1b445158a4f145e08847f98c63002d094610986611c79088633086a104421cd40ae8159097e004a110c6890e0211a429581692045024e109809317aa28fa049ca230202294c52c822301260fbc60b88b90702370a049c207012e024c1c0825084271984038806f00da0154028805312f2084c60a822105421b1445f8a4a842725e40fb810114a6288c3308097012602541f783810426292c3678457149e22dc45a886d111a103c128859f063e28ac1118a2705ce1a8c8a786a70b7237ac80d42138e52144a080c63b147e) (ReplayFast.packedGroup 6 0x2643e58a8511ca1fa447bcff3002d23963688ae091af311c58b45f987de0724302860312de25a44b9888d11ea2f9c4858ffd1f3e02c48738f350bf20dc246ac4750c95219604680890c691a0e32c88650d051df662e8da7179e1df45d448cf966629b49158a888bd718242f58ea290d321a44674307919a0d82049c3070125234606f81192175232e46b82169193417431c47638ec62afa463c0df06d1230611486fa917f1974a0180cc917302343c09066915b0bf4262489b886e54cc63148938106164a445c08d01124fd2438c2f514d521be98a8b7685b70b6c58545958f7a1652436c08d0f6e441c8a7486b94ce346c56f4861962626dc55c485b873a301a426d2a5288d2126247864a861b0c3454a48358cc64de2414c7412845209e304860d0bce2c6a412cadf0da22c2a411c5f516291f1e56f86bf160d1bee8718d3f20c90cae3f3832a86b3037c1ac80bc8537019437d829b177d10f632c87c680b310f402c4687815e1a1a40fca931a2a29f240ec44716f636e4009481b9b622ab240cc0e3032118de22a82870c6d205e54f90c11599107e0b4841e90130c144048012901702b4082480593a226f43b289c082b702240b3815b003a202c40282ff090606ec2f784730f6d2016405815b003a059c40b80311f9a17a420f850502ca20148a987430f91205e405815b003a059c40b841f0b1d205ea168c970b9a3f34405815b0116372c2cb880500ca345a40ac19323f22aac0698b2f15862ca43e9836d0b9a25f42ca888d017e54c2405d4d502b5202621a848282b7059c2f488090c9606ec0dc815b1f992026325942d0376059c1eb93971479056e0b383d1202e14249b4815b00d5201600e808904f23f342cb905d0a0a454c62a480382d217b2400c395280642ea3fecb0d23ce182c0108b1a8ff7178c2c085f705011fe6a3b85b48feb071c0e28d61042d0f9e0c98ea3177a25f447a86e90fb6215c1f392fb0be2290458a43e78086064c00b83e70c8a4bba3edc193160e2c2c54e8cc3150506ae0d58ade8f670fb483a47a1881e085a3c4cb250fd22ca22afc351042d0f9e5908a8719862a82096c12d16410d362af934305d203f41f386450f66228c44f88f3069a4f8c1148a7e87cf2a1c35f8ae284272c1c58a8c5f14d900d601a82128097012c1f344e1806a012c270461d806a012c30e475b809600d44f6473d809600d46c64735809600d465e410b809600d40854147806a012c0a3462b806a012c3154295806a0a52396c04b111505fe025817e8e43012c01a87da8293012c01a8148896300d402584b08e3f00d4025904282e700d40258172861f012c01a830e8417012c10546278096189a38ec0351a051c6e025916c8e1f012c40041df806a012c0ef4699806a3482342c04b006a506233dc04b006a32da0a7c0350096053a339c03520a119c601a804b20f505360258035029918ee025913c8c6f012c45645f9809600d489645ab806a012c75a4581806a16022d4c03520ad023e01a804b011d168e0258a308acb00d47ad454d806a3c222a2c04b1e21136602580351049126e01a804b1e81120601a804b1d61002e01a800a88cb00d43fc442f806a1ff2207c0350fe90dc601a804b16c90d8601a804b104d0d46025803510450d1e01a804b10090c2e01a804b103901ee01a804b00f50a8602588028523012c40f40578096015a140c04b1035094602587fa842f012c40b420f80962e820d1c1a312f906ae17a8a62834723d49f1925081df028483687e901dd05de3a5821682bf4bc4599412d95462a244bb8b32816f54d42d1409386ca057c1b0407594e233b45854073a5e62b5a037cad715961e4c56440518b8a2dd425d895d0b6e1994a3b403b809600d444282f116e2399c2138ed7085a068c2a28eb100f602b4054887b114637cc1dc82811ee500e61d883b902ee121201bca810d9e2bea01ac06f006a283c01d89e706f201d405b89e3007200dc02889db1cde108450b802113f601cc75e89f680eb00d4507803b213a279a039c57b006a283c7bc89e8807700d450789df071e04b401a8a0f007627dc4ef809314063d1c03a403b806a283c4ef838f1ef200ea037c9df006a283c0398bf5041e00d450786c913fe1b4c4f789f30126280c63f806f0355083e01a8a0f00e604b602889da80eb1b4c4f74073806a0e3c5074035806a31fc096803b13ed00d6420807313de04b44fb8039006e01d44f3803513b655644f182e906da0d3444c897d041e322450b420f80421f8c1a889fa807700dc01d85a900be18441074035806a00dc6ad4075908201cc4f78035006e09444f1955900e9094612889f3108201cc4f78037197227e44ed4251908200d401b89d700eb277c54689da80e70a8450580730fce285a039c04b025a27dc14880931406282c3f48a1300ea01cc01b8985007618442d488f311ea302c4be860304a219cc4ed830b13fe010430289e3201a1fec1f7893719f21dc2185c7e9142604b44fb8093140600e401d8659023a278c2078e1b014236bc4f3429193e60a444ff86c306150a464f982910617282c3f4837085231e6c0498a03025a27dc4f98035006e00ec2b2830b09b211dc7628347142e1fbc1488731140d0c2e01b88d118fe3d742f8820f8902285a096c12d13fe024c501820f0fd2282c18589fb0062198409a86c313dd)) (q (ReplayFast.packedGroup 6 0x264594800f16922a4402686cb15da1724126899306562ba41b583970f4a2aac95691f91fae008a07dc671042d008e3cd86cb161e10f46b88ad9060a2734098812b049e03cc01185251212241444688f517ce0c8c0088c6101621ec42098c290b4237c41b484e1094208e422c8f150341008e587843d025603ec07b80f3026235c456c89cd004625f44c08983111a23d4485880f06460c9c64e8e230f620fb42118de70d31008e1828b0f139a3184058841304ae0da432082391212004c44688f502b60c9c64e87210b4e0fb42558022887b21044228be7121243c405886410a4a095e29d822786a2506a0eac6431b5d067619e80828283323476b40d393ae2a4404c8b2901a62c3c3598b33021a4b72069c09915222ca406986b31665034e7a8839b001e2d24561809906d6034c5a0804f15b22a445978aab05d2050458e859b23f248cc40a894d07d203cc32580d90711050646090cd0df62ccc316959a81a7003c999409983aa2bb404c93c1166502660a08ae9001e02640698a7503aa2bb48fc8b490cb236bc05092b11cee26044c1890b101e19045d1804117bd050600781411586275c3f7859d0082134a0afc09b0fbd05060078b49084205040078099161e07545768b492a361fbc947811d190a2cca0a0c3430132075400781411666196466087ef087a0fa4445854f0a62173498a8bbe82830754a79409989e2057c08e809914ea2aac32c8141033a16fc19589cb103906760078b49044e2bfa0a0c7df09e2057c04c8659088e16fc12b832a813313c40af811d155607540fe800f1692171c2948c7915860dac174819d0132252c87186fb129a25f411180f3111a3ef45bd87a31e3a17c40fb8aff064605045e1419d8a52174c2e38659088e04740fe819d185e342c5d789a30931057e54881d502bd13c600787ee826b011432c813483ab07542ae811d1fe613c22aec00f11ed13c600784d3809e11fe3ef809b15b1089e04d9503014107560ea85c9008a1cca0eacf83008a211a007c7e716822a4400786b91665003e00784d282770b1423f400f8b32003caac87e702764752007c7e716821664010807d14ea2ba41138d2f16e62c3c269857b0b92264c548804d039a31dc1b58ac32a9e090469288fb0aba212c40784f1001e458c7748491092a02fc20983d903aa49d2113c59900421f7c4c9839d0b32264c3f39167044e475245fc437170916663f3859890d3463c94f459995222bb43688b4089db3bc49a58c9a827712544c984ed0b92013409d85988c5721943f044618cba11ac3404301860233da118c79519a10346919865901a1024e04985f500f9042e0c4861e818b031406587a08127024c050810b06060bc401081930f821fbc33c804f008247d46ee8897110a106c3048460821700840c9809301421f043f782310c56042c0108e25009d08c633c80210326024c050841b046201148fa890f12f6091c696839713261afca1d42318042064c04980a10f821fbc085c041000a34b2049c0210326026c46b810b0cf218244eb80930f7a0e5c434850b00ca119c11891f51f061acc8fb48698cf200840c9943b117e21a2049c09b0216275c6d788e503de024a472c6090bd20c1404881690cc642ea085c7c100421fbc0c9809b11ae0c0c47291f5008234b43e087ef032619e408594fd0879042e1b682e907de10848fb803f021600944fe48e58042064c18184210136235c315815b0c121d94487897b27ce47dc84d88e52a360bfc6b381230cba1e5c1c448e5860634b484a867891af18247e98c72917f0084304804f01420c143db909b0cba31c2434c6cb23ed1d7e2b48b068cf315a454142358f2a08d2315cb090ad318443058193004201f20e1c1c30ebe248a277c4950432319a25cc41b2199093625c856909dd033e1f890ef12d501f6126807d16321f9c04cc099014219e4027409983261ee44348099163a0934589862b15e62a1433c8a9f040e0e041f788d7117e2c5c4c4864719f225bc3658917111a372406748d7849a2c4c54289b5156e072c08548bf849a2c4c54283050d662e3458a467990d22c6402086788c5709343dc862b0b0a1f7a33cca85049a19e45894869849a01f233cc6b3162918ae03e80988b8747c473b434f9e0e21a46e9430f8fc63a8a126c24d15c23fcc187424d849a064c3f38db516310c3e12688f9032509364da88e5163a2a14126830f163218ac1a7811d153e19e42e18ab68cf342540a3840b0fa10d3e58a891f049a2a144728b1d2a36275c1a78a9e8c57072c2e1c9d70bfe2bca194c65f0cb222fa187c8e50f964cca126c8e5163a1f2c3f7891f049a196408e8a9f087a170c187424d923e23943e587ef14d20724542838d163a2c541948a9f07de013c050834f060a093458b9471082618ac32f8679126e3e1446b493792f236da33cc65d0cbe1d2c33c8c750b2d18ae47283290f962c5402780a1163a2a1454f834f049a2c5c315870b16de25a45f38353160631b446b462b962a2a1463388d6869f26d455b81cb0452051a194cb1511ca1f2c58e8937156e072c5cb8b030b7e301c1a787b50e8e0ca4622434f950a08a41c6862b1132246c1a780f3188e16dc58b84a1188118ae4be862a926f2c5454287b918ee1afc6e4491f91ca1f7a46bc6bf15c118ae48788d6861f29a455b89b5061e18ac58148e58f72) (ReplayFast.packedGroup 6 0x258c407845508a21cd414388ab03060fe21f0c0a7159a0c44294807d16360f8455b81cb08521f04225867d080a2c4a225c07d16360de40538529136a2bcc5ac895712c62f9c4078c870c0218f42fe8637093110a62a387de87c32a1427587df072a029c56684d30851029e03e8b1b094a029a1eec41b0b52112c427825104fa3eb2070c39505fa00340708894833f08dc4f08c0f01ad00ee61882f10076001c24040a7833e2c7403e8b1b0a52106c615807d16360f841ef83dd07b2029c54f841b0f9626d43048ea30c2e185431e87bb12ae25844b18be71886203c6be8455055e1cd41b8883110fe15145798ebd14d202942a78b130d5e2c546d385a68a9f3f246368b1715c24004a4043e188362f8c82f8e76833f14a420d807d1636067c1f0905f1855123658a807d0a9e2c6a02ac49700a9105632f8659100102a6178841512b2255c4b1888516f2203c68383b107661144227827d01521fd2196c7b50e8e0cb4246409d838a027422845a78d8e2b82294cb1f0b4e14a458e45cf8f920f647c845c390ca53022d3c5471f451666177842e8aff172c0cc456f8e3a21722aec58f0fbd153e35e8a848a8f13ac542453b83120062298c6c9162514a6542807d16361f943678b188a03192438741998df20662278c0d901060e8a277c6f9112508fe18285b90217042c1eb414787de051c174823e89db15fc451412f85d210b2029c27304da04bc0098503200a014a275c07d16361b4c35e86c915c22c540e68b12849b304c449419f80fa129458d419582160f3a053c0a700fa2c6c3678a84814f0f6c17583a500fa2c6c1c284eb163e35bc0bd8d7d1cee30c40538451089e065c39a883102ea256462588850642136469d81c703922f820bac07d0a7a2c6a053c3db05d622dc45a888d110a0c841d88d3b056a067c0538175049905ee1ed82eb070a25f44bd8983111a22144078ccb06420ec469d8451050a113c125817b055206540538c3689d72c6403e8b1b070a1eec4ac82470fca2c72255c87f05bd12961c78a84885310a4589443daa0e15ba214c07d163610163648a8485732cd40108b14846b12ec2dd41cd8cb23e0c2e585c918da125464d81f718ce1c2c26781cd0e7626ec39482b9042a07940f181e7192608d42cb838b8fd60b5c1ea42e38c1225c47514235809e497498882348573196463381cd0e9612549ff8ef0839b19647c185cb009a125464d8c67071607346088597269631d20e6c2b9039a2e34171438b892a196463384eb26f2151c6cb42e3892a326c10a865918ce10a42cb8fdf26f2020a15cc659092a13b211acad715b62a5c56c8ad3159629844d2838a8333163c2c9849118ea01aa08ec15b0332192c0b483d7206209cc00940ef90921012060c0ef01825472077c0c105723fcc51c40c181822afc53d811d0e7d030606080ef0fd22b0c2ff804110b62aca08ec0c101de35141ce804101de34bc060c0c10f3608d408e874e846b03043cd843d046a0b8a21ec303156610f404d8500887b2b1453d80ef14be2abc50885c285c70b8c5618ac501820c0c53d80ef14be10f400f8a1123e239a221ec0ef148a0dee1ce899285c703043cd811c8183030455f87e9158601042ff8ab30fce013c050815b09dd04ee45884aa818304ec06093768277030408e8ac3157e29ec11a86d1099a2ac208ec7c10879030607787e916f62b0c2ff8ab3023a0b8c3308a591e2a04ec020839d180e264c1818ab515620304328837a823b1fa456185ff1566047432c8ff313763b347de8ec3053635fc78e870b0fd22b0c2ff8ab301de28042df8ab506063fcc558811d06f71fa453d80ef06f62a545618a5f13422dbc3f385f9158910f627887ee81df0ae42e680ef0f7d0ae655985ff15861f8c55985ff15861fa455f8a7b0a622ac400a86c5157103be0778a7b0a522afc3628ab9046b3fcc3b140ef8b9a008498a85930b1e03bc56187ef046a3dec3a58497094908d6010839b15720ae4514843d0ffd03be2e6859300420e6c1b587e90062254443783d9033203647e98da101de08d462789d88a63133c3f487628a531fa42778ac289e30084277c5f5156d12ae288866111d6165c4cd84691022004a230c5cb09dd107624b90fa848b3004a4b422d845a10741a4416589e22cc412284ab0f76255c5f38bff162a161473b860923ea4cfc0b2873b08c225b42e2865f0cba1fe2230cd2b0bce118443394770b7513c6a8d804502d509169b592b509e22ccc1228b312a3654fa122d36b256a104c07684f116660e5412287b90bfe2bdc86284970b964f7a278c39509a709143a291008957134c57b80db09a6011425544d3aa3612ae544838f166112661bc842117c6417c643447f8f1a03521fbc2e91ffd0fd62cb80bf0b9d0e2e662838b12b225844b58e3b07ee242c1fa876b0ed21d643018698887b056c0718e2f284a50d43bb806b286603621f1c75d0b250556177815486df09d47018e4b06dd07060e0842528e105ce7eb817281834a1406042b38cca198c06b82b286572184582424f87c62342095c0450cb2026c095424d82ae213c1b84231a1c62ac20d0cc47248904d609a8045023a0c32095c7950462499c76240d387ba126a04cc5f11535008e0c581d0801f003c5a484f1004602640208aab000a11fa04ccb33013247ea011c099165247f427880d314ea))))) (q (q (q (ReplayFast.packedGroup 6 0x45c37f809104e61f8c31981d10ab606f4019407180322e1472d82e5022e016c00a87b70cc21bfc321809100fa03042df85c900e21fa400f87e3032617ac5de90890c6225f44c082e910ae242c2bd886a80e300645c28e5b022e01c40d480bc80e316fc00c8b8500b6024403e80151cb60b9413680f3024606e43f08193002a0304038866e835305140d4411780322e143db8661002a396c059805b04da05740358dd3188e0f142a0827302c6004c37f86f50c86024403e80c105ca164c3e485970b92003c29780930992156c31987e712a65494087857b11b226ca048c27304da056c43180130aa240c440183cd1cb5016e00c8b8500b6024407ace5b01660f5a048c05b00321ed417f864b0e1211ac2c785cd1a2e1fac30d405b8b26165c2e485532a2d006600a801907920f2c0d98e5b1fa602cc62380910b26165c2e4951680333f4c00c8015022e396c33383c700b630ec048870908de14348b282c70c71016e08b8e5b0776016c00c807d08260a943f18ea305161f8c0c980150fa625f444c888d1cb60b9c22c80c128c23f2407a428b835a54a42e681ce81eb05c40c88819017e337ca5292ff06960c342f9832100220c8c1458281085e03fc07a8a66858f10ec21c8032822f016c209864b0e46045c37f83d5058e0a941ec87230cc2005406087e90fc6454c0c9852b05ca48842cb8cdf12fa02fc186888d21b50b1e3258723022e1bfc1ea82a522a614ac7834117803201f408b82758fc606de2fa800e822f09d4391864b002a045c15282c7002606dc9418c7516ee51841de8704858f0b1c74b8b870e090a9600c821c84eb1c8c3308019002a024421d92db0fd208760a1800e80b70bfc72d80151fa6359c6b48145017a06dc02d8091043a09b41de8540843b32ac382912b216502463c5909880b71bfc65590b30a56165a00cc0150042056c2228019058e32ac85985090bd900667e98021002a045c2f485ed0a221c8c172866102b6005431a837b069d005600c8967003200541828031043a0e5c1cc805b0eba511400c8031060a00543db821d07320e5c02d875d1ba602441b481ef02d211b42ca405b843a0e5c00c8399002a056c219801320621fac02d421d802a264c00c83050f6e087432f86590cba0334974841f0b2e005210ec019060a00543db815b180a19943318169043a10cc8188032843b0c149ac84828173120c30f806503122f6a00cc21d086e0c143f18019017222fc701936904ea1e2c0c491d3183220341b740b9802a087418280191cb61f8c21b87b705ca2e3462394ef0eba0f8c6e985970b9202e4868823d1c96226a00cc21d086e005418280190f6e0a94246811908da3c1a246c48d263a024423691a2891b0f5c80b84831bd218aa152c21d002a0c143f1843718320d8c1cc87bd07c5006610e87e7086e0c1491982a506d208cc7088bd303122e4c00c42a5843a1f8c3f38437002a0c1414c910b1b660e643ae82a51ba6047a152d4af0372424a14cc1eb0216384210ec07d002a0c140c98143001e1fa400f85310f6e153c10e83f30cc607e415294a305ca00f4079848d0fd6168c3e483d507a20a6484845a38a9e050c00780150a62168c3f48401033232522d1c143001e00542a785c909fd123600a83050f6e164c2cb80bd0b921e743de87c9077e0d8a172c5cd13850a9600a83050a621edc10e866307e616fc08c8bc30b6e29347ec421d8286003c298854f0a8e005418287b7003e1fa42e4821d03320194152848d0cd50a96200873904da0a9442682e48a9f00547f98143001e0c143db86590a8d14c61828ba50a61151e3f492088a6348cc0a18529801e1fa44d790830f1113d61828e5b1fa60462275c55b0025050e2fa807c802b026c3ef84eb0fd213b475787e30fd202b400a814289db026c25244eb81361fa45a544d3a6c22bda25ec6670dea05741ea44a58be201f224cc1c5084a1142246c7b708da1d42225c0a115ad10f63cb83e08853064c5a3440589f613d43d042078f76255c5f38207103d0e161c2906a87f3149481a821687c3165c03684970cfe50721acc25111c1072e33490f882eb168c17784ec80fb01f424640ad8cb236ba053c567097a181a03ec529015a072c0538acd060a01f458d8a852a0e14c2083ccb90a8a041c1f59134819f0c146d78b8d0cca198c51e811922f60da2056c529019e2a7c0ba895717ce258462180a7159a31843e98b030c1202b455b813d14d2151c03e828715e504f608983051dfa16ec26091911dda0da46f8813d06b2058c32b4287824e32e40798bb6815b01f429480cf153e05d44ab8be70fa618246308b0316f203c407980ad0a8e2eda056c52900fa2c6c0678a9f02ea255c5bc910d0446258c407838512b2312c174828501e22f9c0978c6116061f443aa8c3121ce029c56689b5024e1204056849b11462bcc32185c110d1033e03e8b1b07c229a41c88bf507c229a40e4807d16360e4429489b517ce439c1438423080a2c743dd896112c6242c4078c4d019e0d441fc86050a4a085a202cbe7050e104c0538acd18460c4440b83e105fe10a420289a688532a1403e8b1b087a440a202c54701d50a1e29490e707c229a405387d30fa210141438b1c880b072403e8b1b072214a44da87bb20be258c1f8880f08aa0abc1fcc6030d090a1e0e4807d16360e4418887c10f76) (q (ReplayFast.packedGroup 6 0x1f9c00b8019021a01f40ad9233026e050c603863518e2005c00a801b0fce043403e815b003248cc09b8143180e18d47a8811d07d21c920a1c015002e006c3de814307d2163a0a1c015023a0e7400b87bd02b600643f39233026e004c5bd87e90c9605a40f885e9070e1edc7258e63211e434209bc08d10da1ed433181692701043600d87e9036d006e03087e3021a005400c806100623a8c0fc81930f9e25f403e811d0182528c00d857b0086548417488570c86108464a8193003207e408e8017002a03044c9836b1c82088c8a786a7177612d404494a70c960b940fa895480c3018410e410d802e047400a8c95132604341ce411d803e047447641218042050a08ec01f022f008410e409594b60904541401b802a030466f87e3032600643f481f9006204dc4be8899061a0ba48328983101e25ec49488f5111a01f4195801b0af6090442b864714dd006e1748bd716122c2c5338bb91066108414287b321020ac439e401789da006c00787e9012a2bec5408eaf002e33ea04ac01b0fc6003a00dc7c102bd006600d801902bd016e2608b8e8037016c2cd801b003e1fa400c809b00fa005406087c907b2100c8a987e30a3a064c21080950fa61f443aa81c30cc21edc1e0911e812b260c407897d1132223421085f70be226b454d81fb05d20db4142812906421264128883b1db5016e00d801f0fd2006404d807d002a030402d87c907b21f8c0c98421190e241c4c1880f1206113c16e80918be22a02038c7e30851016e00c809b061d00ce345807d0326016c327897b1779006e7e98b8716ee045c3988019023a192c019801b011a01c2019c11d0c961164173801901361f8c00a8731170e007c3f486f10de600cc4648095012213045b6849f08e9025600a801901361fa400f87e3023a192c22c875505ce01f40c98fd3170e2ddc08b805b012a25f447a8b8f094238843a6403385ce022c2ac85570f0e00cc02d411d9fa62e1c5bb87b7022f1ed425e401b8e623f4c00c801b04e61c8c038c7e3003e1fa404d801500e21edc173809109824212048c07d032618340608bbd12fa2d2c04880f59e622bd2048cb4b00fa15d442b94b9216e0db43478d4080e311640c9807d018201c402d82e91d8e4f0a038c0c1210a12843a684210109016e75186e9032603041f38bbd19be25f4422889911ea05ac4ca87db20ca16943b6820e8037006404d807d0fc6064c00a80c116ee2e1c7e9801f0fd2329c464870909e611bc3db801b07a6052c93586e91d46178c443897b190d006e173809b002a03041e4805b011206b422d8191003642141f3405b85ce030403f86ab00660f9c0e7801b032100ce2d985bb0b8e32ba00ccfd300660b9400c80b30e46164c2e480f502d2016c0b1878b0326005433087770eaa030478b82128067006472d8667079a00cc383846b1f96006472d83cd0cce00cc383846b05fe1d42019ce5b05fe006401985970b1e061c2b040339cb6121c24780331c5e3252019c05b0de2006417f80f50eaa0054060901f00e205642e6878b0eee064c75187cf12fa23d4210832b03561b0c483401980b600641918e5b05fe00cc37983d305462e1c048848b091e1e8c3a940918b2e163c0c785608067006402d83231cb600cc048859709160a2c03540918032016c19180331cb60bfc68b85cd012209b4609806a8123199c383846b0b1d00ce00c805b0646199c7e980f5002a02440c780e303160f4c08e87c9024209cc37e815d090e123c08b800f01261d5406081930c6606f43bb80330f0e1f3c10981dd03461ab20aec01900b60c8c72d80f511aa163c2ab85c90996004c3c282a48123006402d8323012211ac2cb40918032016c19186671fa61c1c048807d1cb60f043e481b6822f08443c540f580b6006400a8fd301ea045c0ae8322822f16fc2c78067090e123c23493150c5d03d608b8fd300b6006407a806b1ba60b1c16883238c96353c39142d19fa6045c07a806b1cb6199c245850705fe23545c484b309823012163c0b31cb6199c283939481eb045c7e985bf003209b42c78dd301ea0a2e3da864b08d64a8a08bc5bf00b6006437786f3113a1c8c1e9807116ee38bc2df858f08d216cc23f87ee80e30194168405b803200545c2805b04e601c43da864b022e16fc2c78487091e11a42db85b30372309c60241a996c2163a08bc05b00e20f341e0864b05fe1ed400c8b85012209cc1368015022e1c045b08b890a0e11bc286806b0066163c2e485cd02421f240078093035218cc0de818b0b2d06a603e800f002a03043f389531caa5494087857b069a208a08bc05b00e20f3432587b500322e140488273002a045c019828b08d20b1c3f18b770c66165c0d4818b024206f2163c0710c960a2c234805b04e6045c01983cd05fe1ed400c8b85012209b400a85970b1e17242e684cb0242345c01181bd00ce18cc3f386130ea50a2e02d8019170a0244145821c854b18cc0de428b80e2192c02d86f711ce00543e090f30a5106a62e684c2822f016c37b80710c9600645c28091022e1f043f487e30e621cdc31981a908ea156c2438570835312fc294411780b600645c28091043901c600c8b8500b609b472d87b7188e045c1e880711126163c0cc90d11c9600645c287b70cc2005472d82e500b609b40388199069e13242c992e918ea311c2c790d10a5e) (ReplayFast.packedGroup 6 0x4ac3ef951b2ab21fa46d580352ab2546c09584a4806b009c01a951b0b3900d601387e92a36010c022807d0be203d2013c027006a012632c805d2a0d01062f987fa806b009c63d8027006a1fa469784fe804f00d43dc8071004e2a0c01a87e91616005405087cb0836010417e808714ce01248b18ea311662f9c65a8b8d03f1021e01380350fd2021c5414041804e00d43f48a830082299c043d559104901063f48b0b002a0284060837508360b743e591631a6622dc459807d11322f9c01889f516e219841118bf8807b003c2ff8926806b003c02081210fdd009e01380350fbe009c3f4803500fa1e0c013803d006a01f400a80a1010e29943f1819311022a02043c035094901d63da82b2807b00d403e87e30326009c2cd8015007a28442b480a1010a128437480c10336190c19e8b8e807b1f8c3f482fd171a064caac839b002a00d403e81f9132e00f44be80f311ea2f2c60c8e21046e08e490b844303fa128416781ad027e395406b4035804201043f78015004e00d4aac80410062244464a40358042064c2b48015014223b402480351ced01260d78030806b25ec442897d11ea2264474859b004e00840c985db0ad2005405080c12b1217fc60e85731e5e26a42fe8601001e066c07f85010062190c1568a6a804f010401380152a360374330833d0f6e1d1c2888fcd0275009ea8d8035004e01f42bd85690b36005405080c101fa010403a85f5001e01245028d72809319643db83e10e8e0cc42478c9a804f009c01ac2fd2a0e05f2013c07d00be23ec44f8015014203046528d06803700544714019802a1fa400785ff00362bdc60387e703264ad400c85ff15ee16fc00a80a11fee31dc5519211048e22d200dc7e9001e009c00a80a10fce301c02783970035009e2ff93088037006c060401f802a028406082f120723b5c7958bf080370054050801b2a36013a00dc343069d00662df85931e0e04cc1a7401783ca012200ac017003e047400d8a55023a021c3f4800f0126006400f866d007e00d400d8d35002a030404a87e7032610846448bef0bea38244be85c90c06181403e83ef07e2245c2c78477090e107c33b81d3004e1acc1054095806a1ac400f4087803626bc00f40358036007c4a2801900362cb400f87e9001e1c5408e8b07002a03043af87e70326108470482f507de29b4a8d8aa2803f1ee400f84290067008413a807c803f006c00a811d003203043e58421006a003c3f48031003e4884751897d11ea021c37487db0b4a02541f3803301b6224204ac035001e007c3f4801b002a03041748630810f047400d8019006a00540608421001e1fa400f8031120e283401a800f0fd2021c00d95191641021e01a800f003e1fa400d8631003200c403e857b023a006c00a80c108421fa4910897d11321f2c75187b905d240fc078822b068a1c6a01ac01501821084096897d1306223444c88f5101e00d4043809501360ba41b683ef212a40fc5eb859f050a051c094822b03be08340b9856f1f19026e00c803f0e1600540608421023a006c551830d08c229e448193f117210256096897d113223d401a8087003200fc7f9801b2412005400c8035007e0304096897d113223d4043951b05fe04740b581ab024604b44be801b113223d4043807d10460054a8d811d018223d435f8094810f17fc00a80c108421f2c08e801b013626b457b86e9010e077c54d92fb0032006c893809b023a0054aac8b3a806b00d4096412382b61edc84d81230cba0e22096c01b002a047400c8093248900d64bd8c0b0bfe005406084210f96006c08e80190f8a060c1f8812d0136449c57989ad15f22bc490591170bf613ec8668035050104b64bd8c0b0f8a0fc40c183d916de24a44be891b0f82005406084210f9604740ac82ff205204dc2e4809302ba0cec3f7812d02d7039c3cb817682bb047400d801501820dac0ae815f8f8e2a0a0aec8f5113210844d988fd0f62296c5c88a6c82b31f2c00d811d00320e947908aa3154a2a8454e899d0c9a4dc47f99117153214842548217202a310209bc01b05fe40a409b8ff31ef64824449865f0602039c0bb4137823a0054060812d90e22c1208ec01b00320054060811d23d604dc3f487e7001e064c01f81590b7e04b4a718a87164210841ba82290fa21884603897d15420e6c50a8dd312360cd432a8696825b05642df8019023a04dc3f4800f0fce064c00d8015018205740af8b2d025a4dac3b5876905fe301463d8a6d0bea072403e850b243609ec1fd86091b02321c74b89810c0a180c0a58a2101f2069a0afc019026e1f9c0c9801b02ba1acc9c8415d82ba04dc3f4800f02b216fc00c811d007e006c00a87e7032647ac06084210d6624343e89117133225f44bd85211e0e05cc48b8c0b125211dc3e289c70dce19dc0c181d70415057609b87e9001e05642df8019023a00fc00d80150fce064c8f5812d15124dac3e8897d13063c1c8628917101e11dc53686770496388a0acc11d026e1fa400785ff0036489209bc11d0036429a08ec11d026e0564007411d823a026c0a1c1430fbd056608e81430036151a0a1c7e9099904de2ff811d15022b7400d85ff0d7e2bda08ec5bf1ef6426c2df811d25d2164a08ec5bf00362f0c2db85551fe6131a086cec5091e1c8a068c88b0475006e00d8017023a034200dc0150036))) (q (q (ReplayFast.packedGroup 6 0x916284807c80b7198c00e805a82ff0b543ad4003800605fa097c373025d031600e8682804b00940624063872a018a000c00109c100a6014871e8483458408b423f8e8e105211bc65b055908ce331918e843b0c142dc42138b7a139a108c6591041083e3bd8fbc841b2fcc09c420ba3be03d20fcd4cb026907d6987842883e311a467f41ef81e63a9a0f5c5ef00f9073e3da86650472198c0e741e58cba197c08c41e3825a036c35c813a83bf07241c8864105a6115a0eed4771705073e08c83688387039c03041b787b64b2a007c00f050d06c60078f94835b003c12241ab801e13c20d3c00f13e1068e00787fc832b003c4134193801e4b9a039c00f00e506460078bb68097003c025406f801e01ba0c5c00f1fc106160078184830f003c134417d801e55720bbc00f284d05ce007949682db003c793416b801e41120afc00f26c50576007926282b7003c5d84079801e01e20acc00f1961051e00785d08287003c1d0413f801e0e8a09dc00f151d04e600789c8826f003c2ea4135801e2ce2099c00f158104b60078b3e8257003c3f64123801e2d1208fc00f15d5047600785d6822f003c586410b801e176207ec00f15f903d60078aa881bb003c53940db801e2cc2060c00f164d02863308cea8137439c0588350811302c431340878d5e5582030c5930b2e16f45be405d801e1f940434045801e3642010c05d086e0c140108045011201841b48233058a08e41e783d71a1e06240b64061808a023421b8021047e0b24137909300c204646d785af08da157204ac00f010f008474e8b4480c30114010808d086e08fc16480a0808b0c140108437008a021c9cb8060810f120c0438194808b0c1421b836900ba00840228749013607ac04a83d7036a1e8c849409b80ba01148128305086e0d8c0108e2b079e203419a90b322561f7a022c305086e0da43db81ef047a198c34d8a3d212644e42a5804505261eaa049c00f0d49017602e8305086e0da404d8e110a3e0b140228305086e024c1b4409b860a10dc02e8369013607ac16283c50905026e0228305086e0f5c0c4805d06d200843a5809b0182024c06a801d1be2078c04a8689011616ec2da84dd098d030602e81890e960c1421b836306d2023411982cd057e036c3d586890a5e03042b684db0b6d036e1998936818314bc271856c81370c1421b83690136024c05cc2cd01432194849409b860a10dc1b4865f0ef1024e11e877b1d9a424c2aa8a4d2271017621b83050042017408583ce80bb017421b83050042021c164909310ca046432e8dae810f120c13c80650c3d017621b830500420184137805c80c3474c04a405d801e017403090930126046c043409380ba0c1401084370532442c1b580930f76255c63f8b4d01e6008402f807c8127003c0108e9c80c3003c1828021086e0a64885836b01e6182406a8e9d004201f43dd895718fe3a9c5a6405d801e10dc182802100fa2d1402e80932126018404a826f03d603541b4910b161e047c079839500be349c7e24061813602840078b45060a2a4421b836904720182050c305086e026c049909300ba004c2aa8ecd0555026e21b8305004202e400780f30126424c304805d168a10dc1828021011a08fc162826522160dac04d8dc1263a187c033851701422c3c7f58f9d02723dec57f40a1804201f42d888e70fb9026e0108437011a08fc13280932126026c2088d990cba0464432409b81260084046909300ce145c0108865023216c447387de8127017421b83050126026c050848305920f5a050c0210c3e01940c48de90a3d026e0078b45086e0c141b48a510f021e3c1708b328127017421b83050042024c04ac3cf0a760f5a049c00f00ba0b24043c6b5002501c6177840480bb003c21b80210116022402e81b9036208fc8498809002e07cca3687f280bb10dc182836900ba424c52681b51b2501760078437168a017451e8df1073d018635e8b3280bb003cac88305003a10dc785836880a71c0c0298700808b003c3f94043801e42ac5a2403d868e24f201acdaf060a00cc05e816902c6004c2198369047218e483e85b480670c140f793ed06d100c63638aee805b3a2c2144027801e1fc200fc00f1b09006e20d8ee08033053c020400f8066006c013800f0fd200642ce400f801e0e6c7dc800f0086009c00c804500fa17c46d24019aa36003a00ac02100f9003e03087e7007a003c013803100c200640498035002a02840c9801f264a017446782fd1306203c996815f005a12a45318f0d14fd01860138031241100f601880270a8d00c60138031007a0e5c4c98045028500f6018831100c21fa43f381931fe604d401e4061806201847f984cc806300c4038807c806300d40138015014200840228031032617240078993007e0dac1cb80c11422021c178910917f901c601381b70f8214a201ac027002a028401a8071008a025401e87e90136036c57b8a6515f64bdc54092932931036e0138071008a129204dc035194a02560138e24810f003c090801f8126007a038c0710b92397c277407180e2397c6e98c0728f2020a038c0710fc6064c3f48035004e3894060801f035619e436882da80e3009c08b87ef0032045c0078093004e00d4712801f832600545088ca5003d01760c98015004e0dac1cb80191422024c00fd287003d00d601a95592a36) (ReplayFast.packedGroup 6 0xcae214832b083622841a2432b8852106c12f86df08521c6438b864706550d164ee813a829b053421441b78266109c1d281b71cd10496092897c829b04cc38c87170c8e1c2c0a6825f084e399c4bd88850663348c1d8414d8266109c19587690ed61b7c0cd81390af215dc2a6842f042e05341ef92ce865704e43ec854d0c02085a017c66d02fa04d438c82b1000e1c2c38b81b301b610a409c8ed51c0a15e42bb897b110a106c30082170f9200bc20741b3826a06cc187c04501b50bde09c811716ae180425687a083670bac07a82f7074a01cc17c82e70b0a10a41878983101e06cc192c0750f6d06ce21480dd0f920f640d943238c12068c3db833d05bb198c16e430f883639dc6be90e7186218240d1876b009611643db833d05bb01d408c8190837721f41dc41b9836a05ba003c66d02fa03f415880990e16001c3e482dd003606e42cb859305c209ec03e81b5031243646648f671a1d06e622583d9061a0c042c78429083604d406d890f1306203c03b811f0b9603740d9c2ff1a25006e214844b08361f241ec866d05be063c18683010b1e06e413c814b242a35640d9819d022e31844bd8983110a203c0ae80e5003506762e085bb0fd613040ce41b988960f6421486090aa206e45bd8635002617042d785ad01ba06ec7348ca5257d06ee1fe82391e3610341b28a47027d06e6214844b083609a40dc81bb022e31844c1880f00360394027401b87b2037400d8d1301ea0dac652832f06c50c3613d92bd00f90c0678c8dcb269a09e216fc4290f920f642cb859305c209ec03e81b50312332416f42ff871a04ea16fc07d02960654225841b05be1f4c099897b13064654442880f02ba01d410882e581ba0dac68942e19e3214ac41692d104f2507427181891bad0b7e03e8195029645143e942dd8f920f64336910122a6100c00c80dd0592068c168811f00ee0b6c2cb8593105a122c13d807d205a40f40b3816916f605ae68f91cf02d50b6e21480bf05aa36bc0af8c0905a50b56332866301b10b4e07a8133034e436a168c5cb187d0b262e08ffb063a163c08f848b01b201dc0a8c665253d00662148019082605440af4155860a04d408b83530592036a0a8c305024e054408b8155059336bc332866302d2096e241886504f1055609a864701b606c41a986b112f6047c4948829092213cc2cb86ed0fd637ea0a8cffb023e010403bc6b101b501066d780cf0cca073c331824b02d2202200cc0f5024e10a472688b317ce1f4c304819504f214ac22f40078cda05f407e813505621c6438b870b00320544020800680e30c141ff84c4800704cc306813901ea069c64880030f66160414040418852183421187d712f624a4443897d089604d409c85f722020a8414080f510a617dc32380410bba403c0388856808301dc376825b0b0201040aa8856800f0544336817d01fa006422582b10852183409a87190e2e191c09c870b059213e43e7897d12f6223449486ed0bee1f2488082a105220f6407a883710f6098400382ed03ae0c7c7d983248593054416480fc859f071c0e2855e859704e42fb87c922020a4412883d901ea220c1b88425038a1264229838105bd0b26336817d0032112c1588429026a1c6438b870b05910b1e18282c68593183409c85f70f92440412883d906e210940e287d7056622f2163cb5f02262d746d74151826a0ac4214876b0ed219b40be80fd0032112c38c87170272054421286710bee085a0a8c4290c1a1c2c3e98983101e440409c80f502a20ace07a828b870204ea0a8c7b304a20dc4691849880330ac421482b3056210a420d866d02fa04d4385888500321b842f087c907b20ed200cc2b10852106c3068139026a1c5c38c82cb0fae25f44948887110a0e94336817d0132191c38586ed04ba097c2fb801900821f24128845902a20eb41d48371058e0b2429b800d023e0a2c41442cb910e221430687690ed61b7c36e85f704a20dc40a885e30f620ee2164c7170e320a04128864707620ecc370825d04be05440a7858106e211e4251882e858f10a4225841b0c8e03d417582c7110a0ec469d86df0bbe1f62163c42908960ace4bd8d14856319b404c87e502f9043e3c7810f1d9909564e784de821f1524087420b8da2047a04cc135025a1c34060403f807e02640eec7e5012502666cd8098821f36ec45c4075872a01d201fc10f03ba196401f41dd9b32026201fc03f0085043e0d780998132082c07a8ea5002a09540878a9d0af61eec4ac82c71aae228a087c09905660ac454c820b01ea3a9400a91bd0976355c1568959114615d454d91b90f22263c72a81dd021d095607a8ea517da0264159820b002a0b1c6ab88a30af6095454e42c785660ac454c80f51d4a00543308785237a0ab43508a9d12ae1284632409985660ac454c8015039a0262158c0150dae3654780420b8562082c15982bf85ce541a159c63105631f9436b80148213042400942ad8f7603d2155cb5502660dd409d40758cb201d2152d0f5059603b2001c2ed000501467a3805080a7072c029423f8cba08fa151c5db0c710a662ed85188517176c28d416f8bb605ba143c5db0c6501f62f6807c84f7179c03e42798bd201f213ad2d700f905a60b4807c82c3058403e416782ce01f2137c50500f909a6314807c84cb143c03e424b8c4a01f2123c51100f9)) (q (ReplayFast.packedGroup 6 0x5c214870b0836112c880812a802f001c010813305d203d4039801f002a0b9c0608143018a19f41ff833b067203ac00b408982761ae409640218042007c17380070182022407a82eb089636bc21b81e5012b04fc1b14089804201e400380c1062200fc06d813b18da026203cc0590029008600a80070182008402cc5f101f9008604a82e7004219f407a82e902661edca838ba50cba016405c823c80b310dc0ad4021889601cc17580f5087a366200fc0070182007c07e808900f200540108059018b17d4091405985ce051c21b87b70cb2197432f940306d208f416685c280430b9c2e08d551d7a3bfc089855501ea035402c82eb06d2112c16280210a3e36bc8a98497043101e604480070182007c07e82e7018a01e42e08113239a1eda062c01f01fa001c060870b08c101e608b812701120d0c00f80fd085201e43d88007018204d408f812b018a036c056814788960bac07a80cb883a0382062d33506a5022600f80fd000e0304099807305d203d433e80950255007e3d782e7000e030409a81390e16007c0448429018a048c29385f10c021f24a83802701b606c43cd80570196104c20d815f0896044c6d78fd106d2197411e82c502d20f5a065c28307b2243c4bd8983110a24a440786ed09aa13cc1b5807d02960ed422583ff077e3bb40d340c58112027e3e0812a81331afc08f401f803e10a4044c5f10029007e09385ff011203d4003812303461c2c00f897d1cee4404225401f8246068c08b87b10e1623d42d2910101e6149c3e5812303461614060844b00e6106c73b8395047e03844c18601101e007c0608139025a015c4998289051e051c0fe8c5108a5022600381230346045c3d882e7018204d409c870b06220bac300844b0132237c498809f025a1f9421485270e4e0224062897d130623a447a880f0b4214e42b384d10b1618fc18a90ee818b045c8738c610f9e02c420981b104ae3c7426780c5126d022617482ef05d6112c09987e5085202240d181170be235443e49153019623d44be8c6108260552065c2ef05da0ba43d881390b421694081883b08ca3e7c256811f01b6124c7624089822e1ec4484890511ea2f9c61486230111027e3898711042d026617481a3022e180417781230f62001c09a809907d60a24389812d013e1f94214409f813e22cc0658425038a114a065c839020619c451a409f97ce30a404d4099827217c400a801f0a4e015e02b89350e4d02263d88117034602242d2402f9b36093a012c7eb0b2e123c0b4865f1b5d004604f8168800f00443d8802f0896001c09a82b1085219b404c817d0e321c5c323813906460d1c17482ed05de04cc1a6897d12f6260c47488f5123624a4407834f06320c5406580c9004a1264227845105420a4410b80dd0ce220fc43d810317823d74376811709f613dc23181b3059e036c0ed8c40869f1804014858a869b04e42a2832a868f1c2c336817d005e112c88080f486571f443b5832a802f32ac74b80168657439c618837086470b9c22584290cda04d4209815f06460cac07a83ff072a0cd63cc90c0865704e417682ef084a108c24d87690c2a1f3c4bd89290c020a4410b887b081e098427b8bac8647109421184130b0a1ec4173844b0cda04e406e82b301ea032417682ef0a8a18041b880290ed218549a842b387fe430461180eb22060cfa008c011061d09d630685751da9004600385f1002103ee25d80bf1e8e037406480f507fe269c881804d1bea0872008c007026a0ac421487190e2e191c09c8011022e068c2b9885712fa43c430080fb0f9d0046336817d005e112c158870b22020044209804102bd00463368099000e0ac421481350e321c5c07a8011116e25f412ec0f502721f4461882510ed60b3c10b82b32829094687386710fa1004638c8717027223a444681bb01ba03241c18f231a86004410b86750a9a162a0ddc051023e1b2c09d41b3827a0d2c219877f039e36e20abc88d1ac6215c2c380110a9904462c280dd018706440798cb8805f19b40038135056210a404c817d0e321c5c32381390e1606cc01786090c1a185c30a811101ea106c13a888d04a215141b8825d10ae191c2bc85770186015c15088dd10a6148c0ab81bb125d030e2bb85790c8e0f9406183b10402229c005892d11ba148a128c88d0c8e1dac42b8f370af2094213ac0f5026a04e4452892b06460ec413a83e501f50c8e09a813904ba126a13ac3b90dda052c27981ea84a304e41b8804b04a2080406141118852185430b860d036604d432381390836035c06d81b1121e25f44bd88571e6e221449485790222097412f804a82230ec429183df1195035e214841b0346183430a86170c121614336833d01da04cc06b8747098216ec07981e10eaa2dec3e8811112fa329444c8d0683c3116409986470466088c11d813b055632a415381e10af2012a06bc33d0b0a04e43db8663029a06442dd80d7017a09d48bf82a7093505363db8663067a51dc641819281db0bf4191402f8e1604d4336817d0562001c0d98647005e053419580f5068e1614214841b05fa0e94385813b01da03741c685f10f6e0cf4331811903220d2c11c83650f920f6419a8d13017a22d40a58c58869709a41258012833f08e41af8de3032103b617e839501da0a9487a81131bc6067a1a3c429022e15cc20d88572405) (ReplayFast.packedGroup 6 0x112c0d283d9022e068c815814112fa25ec4c180ff113223d4442880f069237cc1d88451089e07640e3827d008e2f1a0cec7e502be10a400b872b019a03740999101283a1f24039844b07b2344c45a88b3110a2f9c1d990e30296091403e4017802e10a40cac7e500d301a404941838fca01a464a414f948e1eda00bc0170266060c08b82f501ba01a40a787a328ae030408f807701ca165c2188b7c829f04d40998183022e32244bd888512fa23d444c82f501ba03940d184210f9601a40608139019a4404a0e87c900e6112c28e81a507b2419408f8df3076201dc7cf81d904b2053c00d418383e201a40668ebd0266108409a81830fa6438c487819504f2036c2268bcf0b6a20b40ce859683e304cc21086090fa61f2c03480c1019a060c08b828710ca0bd406e80e528ae165c08f882d00ee01f40da801303e21e749bf41f1a2020b7a0c1c983101e030475e80dd039211441ec87c906ba31243d381c3042603a403b811e80d30f8421e867d01ce3044a0e87c9092e1a1a033c73b283a0f8421e87c900ce01a419b8e88819b03340c1940e83b71ddc89b41c5883612720c1c18301ca0694066841d016d07061c78a92834b12442c84183819a0aac00688ad281d0336155818305fa0dac06680f3034a07b4456829f0367357c1b2418381960692066c2ab019a04ec1c680dd01ca22b42e587a8819b55f415582fd06d6060c08b87b702760844066838d022603720d5c7c901ce3124013418388520aac1b5818305fa1274209841b08960ffc19a4183830603940d2c2ff01b9060e2cd811f01820aac17e836b06760d542cb83ff001a20b4299807d04f606d40138cf510ca09dc16f807682fb06947b5417980d6164c0c787c882db121c41a41558c0e0a8448041478c860564381414380fa09ec0da8d9c824b05840878e8502d1043e12386670e01043632c844681d7058440c40e1848a09ea06ac16100f903462bd89970162188c8578d29060d03168a983d0817305a413c40b59d9a0a4c0f887aa815f02c430e40a58cb22072044c60904f101e606f81ab26ad01763e48007815e165a002c00701b60224002805d0851016e0a1833a80af35549918efe803f001403c8428800f001c0608659000a10a4385801f00b63c74107877b0d023b34036854900ad01b614d8d7e80b7001421480070182005401f81cd00b100fe08f813b0da204b200fc00701820014214870b062200fc02d812d003e1d1c762813b0912082a02dc6591e3a083c3bd8681042a08ec766810f05861eac02bc4db1959007e003805a800b001c00f80fd00da001402b80f4813f19641f4868080b7541c060405781821c2c2ff8123283a1f241969506802f1f2c01340058f96009c03680070182196409a8017003e04ec002844b013e03f402b85750e46016c4b282691039015e06086590276027c02b860912ca1c8a02bc13b00ae03f204fc0fd022e068c2b980578a4e027c44486010f3604e42ff89d500ad027e5f388550db61f3a04bc1690f92197417d915280db06c406d801f01fa04d400b8007018201b42258099012e09d41828daf213619740f2816904f2092c1a581772351025e09d87cb0266057c04b4011860a36bc84d80111d2e20241a593d703d612dc4334099822e068c9c7406d8276036c0d8801700da04cc2138097845204cc1558e4080db04d400b801f01fa06c4003852702761f2c0608139009e01b41ca80dd1afa106c4c1880f018901b606d82fd0c9a025c4be8e0500da068a04bc2fd02da01b65d2802e804319746b6401f800e008400f80db01ba03043858461023e009635f813a803f008406e801f0246001c060870b0cb20434225802501ea0f6c20d86590f961c2c3e480271bca3f8c0fb82d70d020c742478117232a31840928132808f047c09c81171f3e17cc0a74025839a1964072841d012e01b418e80e1042a034476840218f96009c0038017003e008407a83830a4e072409180c102721c2c3cd8099004a015c146916921dd009607a83830392049c09a87cb02e205e43e4802522a6125c4dd859701b61fac68b8dad016a51c4209815f07ae120c162815a804b03d42258fdd083622d4442815c8043149c09187cb018219f4225841b004e0bfc01081790306495a010c79b0272008414780568043106c09c879b05fe015c68982832171007e3e5809e802f009418880210b0a007c06e813b071a005c2148007018204d409c85270172112c20d80c5116602945f38047121e047c0e680da818b0e340e490ef22c63e9c22883df00ad02960e488b7116621145f3813104a2060441880a48173001c06080250042005c33e812a804b001c06080210276005c214801f01ba07243d7813502721c2c07a804f05d20bb4177844b0266149c06280db018e02e4304860d004a09e2063c3d907de1f2409140c581ea0ba40998017009e112c00380ad018102e61c687651c0a51c40e0897d12f6260c2118845111a24a440790ef08ae02e40638281042e10bc439835104c213dc37640b982620924193409987d60fb402b4021803e037409d838d002e072400380fd004203d406480b90a4e026205cc28d051e31ac8774099804e1e6c2ff81390131008600b8027000e030415f879b003e03f406e813b071a005c21481c9000e04d409c80db004251c414785270bfe026630080568043)))) (q (q (ReplayFast.packedGroup 6 0x32c75287bb12ae2f9c02f8bfe801b006c00692ba8037006401380010e561f241ec8de50116102414b80830b2e02fc0278d8b08962a5c7528ce6801b0064013800100ce047405b811f01ea030422581a307b6106c73b807712f6006c4428c4902ba038c0a5800c8033009c00080190e561f241ec915308060494011811f0852030408480bf0b2e20b43ea80768213000408f8109060a2e3403b410985a604cc4098888804704941438ea50f76255c63f802315de2c440a08c0d0af62cd43b983f30faa072c0a192ed105a03642cb40239d4a1eec4ab8be7024a2ffc80484130eaa2e140a1864b0046164c2cb811d105a14bca8b87d504e60f1426480bd0ab60422011cb8501b2008a0a1c6670a0e1c02011c11d00461fac68b8fc30b1e06f4416852f2a2e1f5413984c909d50496122807d016704940b387768033009c00080b7023e10a407a81170182062c0d1807700320a1c2bd8c9102660c146d786630cca024c2c98597023a20b4868879d280614bc3e480bd077e058c5bd8148812736bc3328663060a024c6418c750166037462480c71dc2104c1b482390905006605b811f018201dc0d1800101ea009c0a18c4902de031c8a9801901ba0b6c2c98597105a06748a8827b031a059c0b4903d19ea05aa0a4c3051b5e199451e940306d208e434e84ea828b4e843638230828705840ce85970b1e038c08e40f795421b1c54c40e59532033635d8aa2819710a407a81170896062c17584b881432a7430c881a81270b546d7408b831e06242cb882d00f902163e4840322a61fac2c68fc306120adc2818013086a06f2041c82d21a21c1a02dc88f04f501561bb8d5c808f164c3f58047031e10046d68198808f518461e8065033100763f5819c802f063c0c4800d833a165a000c05b001a0154000801d0109000602d80010fca01540494001808e016c00680011ff6133c02a851d07fe0f6400b80cd0f7625644ab896112c603dc4438be718fe242c40780cb01061b64050802715b62c443cd84171c1a15ec0a081c91bce089c320408397ce3fec0418b2b15b62c4459e80270c8e15ec414814110aa13cc1d585e28107402407287550f9a1d040ef404780b600340008ffb092201541ff83d9002e03342cb830d048a09bc041833d0f76255c0238be700e22cac35782b880e3106c9889324808f255c4b18be7101e1144a678e0b00634a6c992400180b601c400080310116033400b87bb12c2310c4ca8963101e255c5f38c3907fe0f64023814315de005c02d805502e1050e957841b19c605fc40f408b85fa101c1ff8fd51cb605143db8119011602f2023c95712c62f9c407845117fe382a018c05b07fe0034066801700aa1eec28e83d9008e00c402fd3290d8e4ada023c95912ae25844b1888517ce310c4078995089e114470581970392071c1ee8a60800301c402d800d0a3a0ffc1ec8017019a047412681d3008e1eec02f86d912ae31fc5f38959110e03dc06580010143402420d80a10a863884565405f92ae31fc5f381d301ee032c0a1800195b62bbc58884170c16274c02f8f9f094e00020a1c4132012060c20d87cd1be207bc56540f792ae258c5f3880f1a22032a023c067008e164a065ca6714c234dc53b40a1884a108c20d8371159622a401580f7029101c602d805507fe0f6400b80cd00e21f9406580a12991032e16086c101950286ac98963101e0282065d2f915a9028622886c12aa501c602d83ff00aa005c038802d142226acac9407180e2016c00683ff00aa101c122830d028609ec03e81b521b2064a038c05b07fe284400683d9002e03340388ffb0f76255c4b18be7101e02848198a76814331846888a6680e3016c1ff8055002e0334038801700b60ffc0068055004e1d04203806727520cf4050859705c2050c0c940a1865e053a033c0a10b25016e0ca805b28ae032a02dc0cb0356009c03380170f920d743a1805b05fa0cfc5fd8d5f03d21a8c8a0405b8b2e121c3a3805a833b01f478c827883074c949898bfe82df009c62487c881430c34180858e811706e40b785bb011602820b8c6c716550506305860d1621032e0c180ca81cf183499240e581ca2c2458587f71595039630c8e4f1cee4abc6ec8ad48197019c042c0b7002d01c63dd895717ce01c4018c031165501c65088bfe80cf019c013401d81ca069200bc195002e00740138067018201a60d7830e80c31b2c08f4055801a0ffc3a2849700aa1a1c2cb401d802e0bf400e81ed01ca01c41ca88ad01960c7414f800d022e069408f8061025a1adc19280da80c30304225801705fa1f943a0842900ee0b7c0e280f30365007603480dd019a1f942148141003a0f641ff800d08963fec20d8d132ab6045a00ec14100ce030426787e508521e6c06e81c9026a005c17e81390f921d0c624874102e2039c19f813b0436440c00e81d300c2045c0d1819d08960d743d38084833b39dc4be897f130223d4102890b0a4a190410b83590e3a379a042c21d195643040b0841305320a1c5ca8084828304d43f2842901ba0724066814107b20ffc006844b0e82106c68994711166036c5f389bb0182345400d4141828204743e4860f18910506033801705fa1f243a18c4901ce070c19f801d0435011e122830c802f01a400b86d9019a1f94395842902be06740728133220250743e4831d00e6) (q (ReplayFast.packedGroup 6 0x1f3c8738c870826057c0d8876906e20d841828daf0cc6199441e805f014615ec01188f3005603cc0818363024e04fa006c0011d4a2f8c006860d000601542de800117fe1f3c209875500b601f4023405b9ff6454c2de800100b60c146d783cf03e60664032808b0cd632ec233408b86ae2f3a02dcffb248a4c2c3be8bcf211e198c226885880ab00340008ea50006133c14387bb12ae2f9c5ff900900aa016c013807d008e1cac3e4915308060216248856b03a202142cb405b85761f343dd89611216255c63f8be712b2221c62583a500b6022c4d88b09160a539c29680af0ed22c1c1b883611b5e198c33280a300461ec42c0838504020fe4224831e8047221c80580230b55022e15d87cd18fe2f9c443857b1c4205f46148361119a0024857868b0d264804402900b02e9002600484630b55016e15d87cd153a2a941a9876900b501560008ea50f76255c5f38bff20120aec3e68c7f12b2221c1d28003099e015410693a10eae15ec710817d201630a403d893b01161b64013879b01061dc2045c3672732016e2bd80d10012016a041c64502e9016e27d85aa801b000c000803300fa00342de801d9eda00742c9400d800600cc0008ea5001a1eec4ab8be700b60c14403805e806b0fac01a407d8b960b442c9915301c605ba02fc0330002017c8a9840309220b442cb87eb1b5a096a02fc16f02c20f4202dc0011d4a1eec4b0890b12ae2f9c00184cf0f9e4e643ac87690b0a1f04643809b11be23fc053851d0a4a454c0df81c902de03ac52f4033804e1cac3e4812522a50036000860904f205840b7915309220b8a001d2bb000600340008019809e112a006c001000600347528019158e2f8c68a40198002000c0068ea50f76255c5f38d1516b50036001800d000216143e080190c1201f401980dd027203d4060844b070607241ed8fdd116e22ec446890b19a636f4104803480670034001807d00023a943dd8963101e00cc4778ac680670004752800d00061eec4b1880f12c2242c4ab8be7003200cc02d860904d201f473b805f14c101f618e8ef7105a0c3202fc6cd15aa1ddc39587c907b2077a02dc0011d4a0d2c30480670b5e16b43dd895717ce4c943e987cf08261d541fe40338002003400c86090006069c6d08a11006603d4225813307b639dc094897d01ba223470b831c806700040d3800d0032182400180331572230c567403380062844000800d003218243638a99158e39dc360817a8007000c95d401b9b5e199402d400380360034019805f00fa000c6d783f30cce015a001c00d0002006c019805f018201f42e08127004e1cac0af80030a3a4552001c1a701ea04cc8718983101e1ecc174897d111a0a1409c85850006085c0ac8673039606a4051407d800203d408f80270e56037405b830509ea01f44c1880f018e022c726407d860a1834000808c80bf00cc013800d00be1704a0888f10ee603a4421405f80023a9401980270e56006c00687bb12ae2f9c02f87d30f9e104c3aa87c922a6050c325807d09ea0252019c01b001a00042c280830182062c06581270b82033c6d78eff16be044c2aa8471054600cc0bb8a3c819f03d40d3813302be438c174897d1306223440782850be6000a065c01b010618340c580050182000407a811f001a03741c181c9192a1e6c05b8daf019625f44c08983122e2114485880f0be619047c984d7026202fc2cb84770f3a19dc06382091c9a108c16540cb9b5e0c1430681351c0e036c33186650232023205bc1c90706183409c813302be438c174894d01f204a44be898113060fac44688991216203c7c983f908aa38641a8408d8fa6022e2098094810700047528be3001a020c2e0805f0fa6104c0458daf1dfe2d7c16391ca8117006c02f81448107017c0008ea5003600343dd895717ce1f4c209807d1b5e020c04587eb060a000475287bb12ae2f9c3e984130b2616bc04a408b860a0f5c0f98a4d090602341514083801a000400d805f1d4a1eec4ab8be70f9e1f4c209807d019e4dec363920080fb3a943dd895717ce051202fc60d0035016e6d780cf0cc610cc21a811922fe16ea011c4fb08c9006e95d800d00020064134834b00b618243e080230272047c07a80c1000a062c00d897d1302245c422890b00fa017c06e407d863a038c0b782c922a5017e2c283830392190426b8131017e06042cb803508ee082433b401b8f9e1f4c0d884130036057a02dc273004e076c395824522a900d6292815480470004752800d0032092c13486090f76255c5f380230b26165c2d7882d033a0354013816f189210041e191510f6e00d40b4821f26fa4912011c00d000200643048ea50f76255c5f380230b823bdc071816f22a6122c06c815100ae4912011c0010032182475287bb12ae2f9c3e9841304961fac0ce807d0b1e16bc02d80232741016e6d78041006611cc03c402380023a943dd895717ce1b1c6438ab08037073c6d7401980b609e413d85c10fd620b42cb400d80020064006801b155a10a40fa8adb165614f41ed8959040e289200dc00d0032009c000801b0e56008c07a81170182112c0d182eb07b6106c73b90cd12f635ec0a34023804e006c395800d0032000475280f70f7625644ab8c4b17ce31fc8048bff26524adc3e68023040e446a011c2e70f6250f41758b8d258d006e00680190002) (ReplayFast.packedGroup 6 0x15e39887030e0225e49338c5680ab04f40618a6a809b08344ce403f983a26c201ec15f0fa100d648a8beb11460c6c33b403385d60f6c7df8cca80571abc57b4025885a19ea011c40b0691007693b8ada802f0904582400d88aa43b4228400989b235f2002d0c10566440c8754003807a1dc2000c001000a000c3f28009039a078a004c001000a1f9401f40018006002400087310cb6319a000c005000204d400c8005000600240e680db092a10a400080f5004e1cec42f84611f0a1ed406e800d0706045c1a9897d111a0fd2004c001000a0064002811f004e005c01280da800f1dd456840058006001400387e50012073414e4009839a1392003c0050fca0952002c003004e1cec0048005092a01747c240058012001c01380050002007492e80011d4a2fd400080030c1a1cec7528be701ce39a462382e701be123c2e7401d8012000475287bb24ba000400280070012000c013873b0f9200746f28ea512ae258c5f38b79101e008c015860904d20d2c1258e77264a1ddc9d382710cb61c0c0878267058a05e42e0815b14fa24e46d08a11172100ae13c827b03124f72011c95717ce25644428ad1256a34ec73b814b0111007675287bb12b2255c4428be7003a39dca564009800e000c013873b00023a9400484950f76256462583f4801b08847fd897907150026002800915de1aec59a40098002000c752802700121eec4ab8be70e7618343e987cf001a104c3aa865b0f923cf4381872f08060f0401a400d801a002430680050f9e1aec9bd400d8012183400080031d4a0014013800700461eec4ab8be70fa600342098daf0cba07947608057027d008e39d81410f7625644ab8c4b17ce31fc011802b0066196c39d87d30f923cf420983d90802100c0778035926e3a22015c7bb12ae31fc5f38141166a26f45728b0721ce40243e4857b1a523e7c058915306c2125c01085ce80471eec4ab8c7f17ce0504011802b1c0e00ce5778c0d162100ae5848d8715cd008e3dd895718fe2f9c0a08b35137a2cb45728b0721ce40243b485f30bee3e7c0588a2106c20fac3e49153092e3e44010c2ed0b31003690e8b348013001c00180270e7600140008ea50f92454c24b85cf0b2e0b9c17486810f76197432f895701722f9c304807903422b12003c0090006009c000873b000a1f240728495000e3e12004c003004e000439d8aad000a3a94004860d019a2a64633865b1e42437a004c003004e000439d800515462ab475280330f922a941ec86bb1532319c230800d0f6a3d8c02f841328e100160008ea50006073401389bb1fc607dc0048017000a158c32c8ea515b618343dd895717ce1f3c3aa86a30d423b0c036401780061cec01087c28013000c013873b137600047528aad22aa2a5c20d8761000b1cec0108fe3137619640e687c929a60a7c00b818902f2144c3b98279207a234c354400383ba0014001800124b9000e0008003000a0062001c001000a008c306802b1d4a1614001897d12f6260c4468c39110a203c5ec8d192ade0bac20d83db199634eca1f83210762075c0a982a91e9e20c4439840f1df609fa001c003000a0024011860d0fa61f3c7348e77256e1d5401a80478d5e2b4201acbcf1b4e12ec7a3811b1a3e0a8c08c804d09d100ae7528be31035008e0118003001216f42c98005005625f44468c3900023a9405f8005055a35d4ab7402b8c123db424385bd0b26019c734802b1faa01e2011c003001216f42c98005000209e490a83930fd500260008ea5000a000c26787bb12b2255c6258be718fe008c0508bff20122f6495b82bb0f9a221c73b852d1596274c2bd8d292016002404180d08047000475287bb12b200144ab8be7110a007400189611216008c3e98e69256e00ac35792b480572e3406f824702d9008e26780010b0a1f0403392c30b9600743e789190ed239dc04d8a6111be23fc0e48525014d00763048d2d262209e420d9438801b00cc00e4005805a000c00680c1004600140138441061d00160018023001a0304000813503160074306802b12fa260c4468899101e00146d7918d061d00163068135000a03d409c81a702be04cc3d982e9129a4434648828501e6160c5e780db036208ac20291168057321c702813301b646346d7401d8b7a000403e801c80470034060800101ea04e400181170346008c0198027050e15ec395802b12fa25ec4c188f5201e203c01a813307e6036c322807d018e03742be8e4d1c42108c0ba40358e560bd464880dd0c8605642e5894f03960662015c0270e5600043e98f3d0826057c18287c91c5a454c201857f010a0662011c00d0346045c060800101ea0e940018005026a062c011897d12f6221c49480350af6403c42b82ef0056108c212804709f613e402540478b561da4372402b800203d4011897d026a045c01a857b10ae0bbc17381a3192204cc8078983101e25ec4948917000a04e41d284cf0b0a00ac0d886e70dca13ec217840f10ee23145e0845d0cee0c5c189844e8057008c4be800101ea045c01a857b201e25ec44388f50346133c6d786650cc61a2c2bd813502723884015853f01e6178ca02814b025a024c05e40359306203c4c0890b0346045c00080f5027216143e0807d01ba0e0c17a81c902660c1402f84131c9a1ecc01a4023826a068c08b800101ea04e41d280b10fa6))) (q (q (ReplayFast.packedGroup 6 0x2e0008b01000a2acc21083790f76255c5f3928b190e439c64487d11862182457887550ed60c2ca8380e9107e1d1c0364005801e000407e85f1001e001406d804501810016007818b026a009c000801f01fa002c2b98117000a00a4027844b0036092c0bb8040805303d407e8573022e1ec421480c10272057c0d380290fa625f44c08983122e2234485880f0c020a1401a80dd00a2061c2fe8677042e08042a64035911a04e40e4815707f100a6099815f01fa15cc08b85790f62030421486090c2a185c014812700a2061c01a82010cee244c5f38b79090200f201ac5790ae615dc09c8565009620ec195810512fa22641fb402981fa04440c8884101e62de40784005801e000407e800b0ae6045c34580c1031604d4013801f08521e6c02d80290896057c01a800512fa26044c188451132242c40781bb02661ec409c80dd194a07241a48d1308aa190429285870e5a04c4490824309ae1b5201ac13302be000407e8429027200d444b897b06561594112813a806b000407e8573022e03040138929037610a430b86150c12057c00080fd0ae6045c19e80c1032203cc0a6844d0e8e07ac0f084f31bbd00a6060805d011a092c134807f16f604ec03084bb0d51002e03c800f031604d40138001003e03f4214800b00ea03d4041802912f639dc3e9805f089500a606080fd1896228c8058eb7006a06ec30082ef089611dc0c2802901ba03ec1c18c9c80eb003c0138001003e04d40c58079001610a406080fd02721e6c002805b067a25f44bd897f1302260c22588571252242c40785fd05ce01cc30087b700ba02340dd86630696067c06e8119054e0d941b5813b1a26081436583a70d321da4373400b8d1610a4060800101fa009c3cd811700ea03d40418c91001623cc4bd86230f9e39dc3e980b10ed2112c2098305011604ec09386cb0961002e30081391896228c80580350bfa0bbc23d847d011e002c49286d5070216243904075822e10a4060800101fa00144be897b11ea215c494887905ce1284042813b0d96047c3db8075026e09aa042c4a10852000407e8f5d01560b9c3458139026601cc17983ff02761b2c29f86eb0dca094c3aa90c1020247443544079801e068c30480c1031604d400080fd00f203d4041801b0896512c4448344810703d4214815f0266069c17488a310aa22d44bd8889050a17f412e4079801e068c3048429026a03040c5800101fa04e4013807900ba016c4bd815f00e6112c1958857114a17f406b872d04b20ec2002cc87026639dc3e9844b0826001203cc0ed00b601cc451400f805a003c00080790002003c2f8835a80f317c457a4055881e37542c5400fa282003c03c808500aa34643dd8a6b1d4a01d46cc4055801e015403c8b23010a00044ab8be71cee1f4c3e780b121ce2b3c2098769000a01045508ea5061620fc1b8895717ce39dc567830518fe2564625834313722c140418f5d024e189c6478a870406126a042d3a112b62ae203cc055001e01e404287bb1d4a0bf43db8075281d0216007805500f2255c4b08be7188639dc042800f00021f4c3e784130eaa0234044834b0472073c1198b7f118d023617e805d0f6e073c1a54085801e255c34580270f3602145848be70f9e02c4873869f000502164ab8be71cee31fc00086470fa61f3c05890e708261da41858371107e0214752808d01060b9c1829079159502363238343024e45847ae90790156040a041c95917d600fc4ab8c7f0686022c54e808314cd022e7ae80f301290216002956c80f3009c03c80850d8e2d64ac98051156102164ab8be72732255c5f380790b36009c3e98c870f9e02c473490e713421da402d830b06e20ddc41f8083010a297a041c96118862564625810680f3009c3cd800100f21b245ac8a7a80f3255c5f3939912c2242c4ac895718fe2f9c32387cf0162321c87387570ed23d547ae88a30bfa02ac31386c70392095c320405f8826010202ac001076d001618283ff0009003e306800f2281005e210837f26d5003e00b86170c221824000800f1646017c75287bb12ae2f9c02a8d7d0fa22b3c210801b1571015657a87bb12c2310c55086170c2a18243e6876b00f20154a0f40798f7625645508c4b12c6203c4dc93c300cb0a1424d405f8002009c02d805d159e4adc55c837916b2255c02f92e2801f005c30480270002003c03c8ea500ca1eec4ab896117ce310c6be80891d4a1eec4ab8be70fa210840414089803602247a385e48113064407994dc81073a943dd89611886020c042c0510d8e2ac2041d15b01e60642032c027000201944ab8be70fa2501c210801b156501e6013800100b60174645806792fa30e4457400f8d16005c30b86150c221824013879b00021f340338ea500f21eec4ab896112c62f9c5bc8c43101e020c0018aa5055e04bc007943f157a29bc09e8ad281071f3430b876b0ce221fc3dd8963101e1e6c364807d8c7a003203ccaf90c8e1dac185883f00ca48fc00d806d92ae2de44ac8a9b03f62acc07982e90322228c093880a80cf009c02d800100ba0aac000805d0eaa1eec036805f0d8e03a40338ab080db000402e86c701d22b1c033c747029a08d2032cd190d8e29940288adc80bf25644ab8be716f23b5c01d80f3024e064200bc611002d017619e82fd05ba1eda02dc33d22020ffc62481612025) (ReplayFast.packedGroup 6 0x1c00080fd0be2001c0138001003e001400680110896013c214844b083604d407e81391b36036c0d8864d121e25f44bd89831252203c373825f04b2180400d854d0bfa085a00dcd9b01b6106c07e885705f20e9c2fe82f700820d2c7e882a505ca00ba008c00d000e04d42148001003e03f409c8005006a03d405680db036201143268117034602641a9857312fa25ec3b688f51252168437284ad0042236c2fe84fc801b001c008844b009e001c09a8429000203f4006897d002201cc79b844b000a009c0998983101e23d444c88e902be04e439d831102760aac0b982251a0e3b140248477022e068c83b88fd0ae603fc02a4011800a009c0038133085200344be8899111a1cec01a80f5221a04ec11480db1fc607dc0638ce8801b001c0998429000a009c01e8c89190e06c408b86090045001e00380010d2200340038001001f17c45648d1503fe25f2006c00700021a4400385f1000214d4003860d001a0c1401380050e76000432c8ec522023a943dd895717ce2ffc3e784130eaa36e405a400d800e00043488007115e255c5f38001001717c48718ab2800f001c59e800b001a2b4c00792c30022013a007c97d187208bc3dd400d80160014022800b000e000457c8b3d1382009c002873b161202b43088b2d22023a9455287bb0f2625644ab8963095e12b46258be718fe203c524804b06c22a2c01089d50935002e0038b3d004e1e6c9c38abd03f22d644ac895712c62f9c5bc880f18c2002c5698c8b1862439c1788e2900760d4400186bd039221fc006400b800e009c0028b510e76541c04f864a800f001401380070c861934007801b001600fc6cc93fc8017006c00780070c9a002c00280270f36007459a8ad1256a00c44be817b18722a8c3dd8165281d007632180270e763f8c6cc81f71d4a1eec4ac895718962f9c3e483d920222ab46968db08037003c0ea8006801f001c32687af0f5a0014013800f0036284400e8ac5166a0de45ac802312b2255c1348b7916f6020200ec01b001e001c326800b000a009c00e8ea50f7625644ab888517ce322c73486e30c12008c5518e6507b62b42011c73b1d8a541c0868dcb00450076508864d05561eec4ac8957110a2f9c6458c310ed61b8c02489bd1cca2b4487380d28037001c3268027000a1cec8808ea50f762564625801b166a0074556401b800a009c39d800b000e440475287bb12c6203c4ab8b7917ce2564625804d001e19343d7801b248a2aec551936b21ce185421680648037009ca83801d0c960ddc6c480e8801f001c326800b004e001439d800f13a22b1459a837916b23f8c4ac81f7189617f43e483d9202202a48e48aac801f001c002801b001e22bc50887af004e1cec4ac8957110a2f9c6458e690dc60cc4988400f804e1cec8808ea50f7625644ab8c4b17ce003c00ec73b1fc607dc6919010801f34b44a04007800a003c003801d008a49740038005001e0074013803f008a2b6c59a8fd113a2002c39d800105fa01046cc80630c120d2c0e08a9303ca29dc15387bb0392257c4b08963123a242c40787c90c820f644c3845105b2104c20c854506d20dc4111876724450076003800b001e0074014404b9a46027200ecb11000a19640568d99022a3a9483c4007801e0014013801d007e0044022804f000d01167e883051b5e19740f2816901720d2c21991a88023009c002803f0002366411f801100821824992897d1872503c3dd40419b32079411f8fd10e7616ec2da810b09ba00bc34483330f9100461ff8010807f541c05280df04d2046c607401d801e0d0c0058005000200740208ea50f7625645f5803f12ae31fc5f38045016238143e790e7160e134c551876920f21e4c055862706e20bb40648294808b47d430891488083003c002801d006a009c000803112fa30e43dd838f00823d241b588f50e761f24a078329223235e2020c611228d00c60388030806b009c002873b2201007601380011fc619646cc81f71d4a1eec4ac895718962f9c056801d0f9e39dc686806e803b34b46659310801f002c007801d005310fc59a401d958a2d644ac8c4b06f2009c002873b1fc607dc00e8aad1a4633a200ec0491622440400e400f801e00a475287bb12ae2f9c92286170c2a0134005803515761af453d40358f76258c407895717ce2564625842119ae1f44551876b05d20192014c00f115e255c5f39245115e003c002800b0036166c013873b0f3600a455d87652202322a014c963101e255c5bc89590c2e1854210837919ae26fc3e88251065626f43b5887f00521ec42b28481044a0724006402992b2228c17891012819006e00d80672489006e18191f506f22f8c66b400f8016009c002873b1fc6196476281f708ee003c75287bb12b2255c5f38b7918fe006ca83810d03ce372c01186090a2a39a404b93d080473f8c0f3873b03d6027c05d401b98962fac75290e70036321c3e780b10eae2a543b48f5d1836323c313401ba1ce312c3088615060634b421089bf05d21e7c24087d0801f009c39d804905561eec4ab8b7917ce256400791011cd1003e5f5803f0c220c0c5418421044a0cac2b288a3220220aa005c00500022c040078ab3001610841bc87af24161eec4ab8be716f2008c3e8400f8002001429a8001004e3f8c32c81f71b323a9454d87bb12b2312c6658daf1591)) (q (ReplayFast.packedGroup 5 0x34548808ac8800f000c00080590006000434882ab000600043dd895717ce002a001c027000a000c0038c470026196c39580df048e558c7794007800a000c006823700320014001800d046e013c7528da114220014013879b15b62abc5ac895717ce2de48328223000e2b4435e822d190e2d644b1880f0045001e3b98fbc800700140138001000603f40608007001203d400b828b0026112c1ed82eb0852106c36c801101b61f4c322897d12f6260c4468857110a203c3008285063e15e434a4017800610a40138005000e004c225841b000203f400480f51d920374060860903463bf42e2811f00ee004600980170895002600180c1000a01a4003c0030182000407e8429004e001439586d902be04cc00380f5034e0ba4004800d08960f6c3e981b712fa25ec4c18253111a2214407814719d23c8c1428df3137e543a006c027000a1cac0928005004e1cac8aa4009800604cc00380f505d2069c0af80c1000203f42148139000a009c3cd86090c2a185c00680db0c8a004422581ad07b6002445288b712fa0ec42278d7d056a09f439a84aa80231cac0598278801b007c00c40078556000c2148027000a003422580c1000e036c32280730266057c00080fd02721b6400d87d3033625f44bd89830aee15e444c8885101e27d476b822d0c0208ac217885110ee00e424283af04c5002644c88570c7627d2001c02d004e001400880130006106c95b8021008d000e001868b2281000e00e8027000a004400980031d4a1eec4ac8957189622145f3802115462b441ed80091ced00863958773021e0d02001c027000a0044009879b035e2b4415e86d90f76255c4b18be7101e39dc6be8c31085647d400182af1cbe11540e4806314d9007601380050022004c0008af5159200ac00bc1af009d004e39580b3024a0c24182915307a20f5421a826d002601ac13280d4802300b400286d9004e1e6c000801d0042005c50892251d4a36843dd895716f22f9c4ac88851896013464590e7186200443b783710ca621d4346803311462a5431d83488047185430b807b110601f200bc005004e008400e8ea50f76255c5f380170e561f443e987550c12043c0e580b88043007475287bb12c6203c4ab8b7917ce009c00286d90f361a2c00f8a111b423a9464590e70cf638a41578aaf287e2a5200fc005004e1cac3b986610e02091408780b3133e072c325915307a230cc05c401d800e009c002800d0f36284436c801106fa255c5f38e690037009c002872b0c120384a0e401196422aec568808706f20bc446189570c2e2f9c5bc8024801b1cac8804007804e001439587730cc24134122941c800b) (ReplayFast.packedGroup 3 0xe00040038009000a00540038003001a0734007400980161b4c004400f8be2003a006c007001a1af400440018002048a007c00115fd00360008b3280170004576400980022a42001c005002a17d4001400782420016000812a8007010c000c003002a000402c80030fca000c00a85f1000200da001c0010006016400180010d2200040048ea50f76255c5f380070006009c002872b0016196c3068bff0f9e104c3aa800d001e0c1402980c4801b196c4998056801717c41db40098006000402c800300021a44004838f0006000404840098006009c002872b00021eec2f8895717ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448728 : (runProg 6 (evenMask 217) (s2448728,get4 s2448728 0) p2448728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h58 h59 h61 h84 h105 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448728 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z854,Z3966,Z854,Z854⟩,Z1516,(R u48 (R u46 Z2342 46) 48)⟩,⟨⟨(R u71 Z303 71),Z3546,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),(R Z4037 u84 84),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1715,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z493,Z3746,Z493,Z493⟩,⟨(R u121 Z1251 121),Z4122,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1880,(R Z2747 u125 125)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3885,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u32 Z1386 32),(R u57 Z2081 57),Z2840⟩⟩,⟨⟨⟨Z35,Z3380,Z35,Z35⟩,⟨(R Z897 u84 84),(R Z3982 u84 84),(R Z897 u84 84),(R Z897 u84 84)⟩,(R u32 Z1541 32),Z2399⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3589,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z4056,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z524,Z3794,Z524,Z524⟩,⟨(R Z1292 u58 58),Z4147,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u46 (R u6 Z1914 6) 46),Z2770⟩,⟨⟨(R u7 Z703 7),Z3909,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1426 u84 84) u96 96),(R (R Z2191 u44 44) u59 59),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3432,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z955 52),Z4002,(R u52 Z955 52),(R u52 Z955 52)⟩,(R Z1581 u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z424,Z3623,Z424,Z424⟩,⟨(R u71 Z1144 71),Z4074,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,(R u52 Z2658 52)⟩,⟨⟨Z575,Z3828,Z575,Z575⟩,⟨(R Z1321 u122 122),Z4163,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1976 7),Z2793⟩,⟨⟨(R u32 Z745 32),Z3929,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1459,Z2253,Z3158⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3495,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1025 u5 5),Z4018,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1650 1),(R u121 Z2525 121)⟩,⟨⟨Z459,Z3690,Z459,Z459⟩,⟨Z1193,Z4104,Z1193,Z1193⟩,Z1830,Z2710⟩,⟨⟨Z616,Z3863,Z616,Z616⟩,(R Z1370 u123 123),(R u48 Z2019 48),Z2814⟩,⟨⟨Z814,(R Z3946 u84 84),Z814,Z814⟩,(R u32 Z1485 32),(R u46 Z2285 46),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3333,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3970,Z863,Z863⟩,(R Z1528 u96 96),Z2382⟩,⟨⟨(R u71 Z311 71),Z3563,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),(R Z4042 u84 84),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1722,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z501,Z3760,Z501,Z501⟩,⟨(R u121 Z1258 121),Z4127,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1886,(R Z2752 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3897,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1390,(R u46 Z2135 46),Z2845⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3386,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z3986,Z907,Z907⟩,Z1549,Z2421⟩,⟨⟨(R u1 Z379 1),Z3596,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1113 7),Z4060,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z528,Z3803,Z528,Z528⟩,⟨Z1297,Z4151,Z1297,Z1297⟩,(R u70 Z1935 70),Z2780⟩,⟨⟨(R u71 Z714 71),Z3915,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1436,(R (R Z2195 u44 44) u59 59),(R u128 Z2900 128)⟩⟩,⟨⟨⟨Z163,Z3437,Z163,Z163⟩,⟨Z963,Z4006,Z963,Z963⟩,(R u32 Z1590 32),(R u57 Z2496 57)⟩,⟨⟨Z437,Z3639,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4079,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1796,(R u52 Z2662 52)⟩,⟨⟨Z579,Z3832,Z579,Z579⟩,⟨(R Z1344 u59 59),Z4167,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1991 71),Z2800⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3933,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1466,Z2263,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3508,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z4023,Z1035,Z1035⟩,(R u65 Z1670 65),(R u121 Z2532 121)⟩,⟨⟨Z468,Z3710,Z468,Z468⟩,⟨(R u57 Z1220 57),Z4109,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1847,(R Z2724 u61 61)⟩,⟨⟨Z625,Z3873,Z625,Z625⟩,(R Z1374 u123 123),Z2043,Z2820⟩,⟨⟨(R u65 Z828 65),Z3950,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1490,(R (R (R Z2325 u105 105) u110 110) u125 125),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z3974,Z876,Z876⟩,(R Z1533 u96 96),(R u48 Z2388 48)⟩,⟨⟨Z315,Z3569,Z315,Z315⟩,⟨Z1079,(R Z4046 u84 84),Z1079,Z1079⟩,Z1730,(R u52 Z2600 52)⟩,⟨⟨Z507,Z3773,Z507,Z507⟩,⟨Z1269,Z4131,Z1269,Z1269⟩,Z1895,Z2756⟩,⟨⟨(R Z682 u110 110),Z3901,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u32 Z1394 32),(R (R Z2165 u105 105) u110 110),Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3412,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z3992,Z924,Z924⟩,Z1560,Z2427⟩,⟨⟨(R u65 Z396 65),Z3613,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1122 7),Z4065,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1769,(R u52 Z2650 52)⟩,⟨⟨(R Z553 u44 44),Z3810,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1303,Z4155,Z1303,Z1303⟩,(R u70 Z1947 70),Z2784⟩,⟨⟨(R u71 Z723 71),Z3919,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1450 u61 61),Z2214,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3445,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z4010,Z972,Z972⟩,(R (R u32 Z1610 32) u64 64),(R u57 Z2503 57)⟩,⟨⟨Z446,Z3652,Z446,Z446⟩,⟨Z1158,Z4084,Z1158,Z1158⟩,Z1800,(R u52 Z2666 52)⟩,⟨⟨Z596,Z3840,Z596,Z596⟩,(R Z1348 u59 59),(R u71 Z1999 71),Z2804⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3937,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1477 u125 125),(R Z2270 u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3514,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,Z4028,Z1043,Z1043⟩,(R u65 Z1682 65),(R u52 Z2554 52)⟩,⟨⟨Z473,Z3716,Z473,Z473⟩,⟨(R u57 Z1229 57),Z4113,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1851 u116 116),Z2729⟩,⟨⟨Z633,Z3877,Z633,Z633⟩,Z1378,(R Z2063 u112 112),Z2829⟩,⟨⟨(R u65 Z835 65),Z3956,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1496 32),(R u48 (R u46 Z2330 46) 48),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z892 u84 84),Z3978,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u32 Z1537 32),Z2394⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3575,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1093 70),Z4051,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1741,Z2632⟩,⟨⟨Z516,Z3780,Z516,Z516⟩,⟨Z1275,Z4136,Z1275,Z1275⟩,(R Z1903 u69 69),Z2760⟩,⟨⟨(R u7 Z695 7),(R Z3905 u84 84),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1411,(R (R Z2169 u110 110) u122 122),Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3422,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z3996,Z942,Z942⟩,Z1575,(R Z2432 u112 112)⟩,⟨⟨(R u65 Z408 65),Z3617,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1129 7),Z4070,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1778,(R u52 Z2654 52)⟩,⟨⟨Z563,Z3823,Z563,Z563⟩,⟨(R Z1317 u122 122),Z4159,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1965 7),Z2788⟩,⟨⟨(R u71 Z730 71),Z3925,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1454 u61 61),(R Z2221 u123 123),Z3052⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3483,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,Z4014,Z1013,Z1013⟩,Z1640,(R u121 Z2516 121)⟩,⟨⟨Z451,Z3663,Z451,Z451⟩,⟨(R u32 Z1174 32),Z4088,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R Z1821 u44 44),Z2700⟩,⟨⟨Z609,Z3859,Z609,Z609⟩,Z1356,(R u71 Z2004 71),Z2808⟩,⟨⟨(R u1 Z804 1),Z3942,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,(R Z2275 u112 112),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3522,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1053 u69 69),(R Z4032 u84 84),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1696,Z2573⟩,⟨⟨Z480,Z3722,Z480,Z480⟩,⟨(R u57 Z1235 57),Z4118,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1866,Z2738⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3881,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u32 Z1382 32),(R u57 Z2074 57),Z2836⟩,⟨⟨Z846,Z3960,Z846,Z846⟩,Z1506,(R u46 Z2335 46),Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z3967,Z856,Z856⟩,Z1517,(R u48 (R u46 Z2343 46) 48)⟩,⟨⟨(R u71 Z308 71),Z3550,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1067 6),(R Z4038 u84 84),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1716,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z495,Z3756,Z495,Z495⟩,⟨(R u121 Z1252 121),Z4123,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1881,(R Z2748 u125 125)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3886,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u32 Z1387 32),(R u57 Z2083 57),Z2841⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3382,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3983,Z898,Z898⟩,(R u32 Z1543 32),Z2401⟩,⟨⟨Z368,Z3591,Z368,Z368⟩,⟨(R u70 Z1103 70),Z4057,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1747,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z525,Z3799,Z525,Z525⟩,⟨(R Z1293 u58 58),Z4148,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1915 6),Z2771⟩,⟨⟨(R u7 Z704 7),Z3910,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1427 u84 84) u96 96),(R Z2192 u44 44),(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3433,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z957,Z4003,Z957,Z957⟩,(R Z1584 u96 96),Z2488⟩,⟨⟨Z427,Z3625,Z427,Z427⟩,⟨(R u71 Z1146 71),Z4075,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,(R u52 Z2659 52)⟩,⟨⟨Z576,Z3829,Z576,Z576⟩,⟨Z1322,Z4164,Z1322,Z1322⟩,(R u7 Z1977 7),Z2794⟩,⟨⟨(R u48 Z746 48),Z3930,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1460,Z2257,(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3498,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1027 u5 5),Z4020,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1653 1),(R u121 Z2528 121)⟩,⟨⟨Z460,Z3696,Z460,Z460⟩,⟨(R (R Z1210 u84 84) u96 96),Z4106,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,Z1836,Z2713⟩,⟨⟨Z618,Z3864,Z618,Z618⟩,(R Z1371 u123 123),(R u48 Z2025 48),Z2815⟩,⟨⟨(R u65 Z821 65),Z3947,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,(R Z2302 u61 61),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3335,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3971,Z866,Z866⟩,(R Z1529 u96 96),(R u48 Z2383 48)⟩,⟨⟨(R u71 Z312 71),Z3564,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),(R Z4043 u84 84),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1724,Z2594⟩,⟨⟨Z503,Z3762,Z503,Z503⟩,⟨(R u121 Z1260 121),Z4128,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1889,Z2753⟩,⟨⟨(R u70 Z670 70),Z3898,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1391,(R (R Z2141 u44 44) u58 58),Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3388,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z3987,Z913,Z913⟩,Z1550,Z2422⟩,⟨⟨(R u1 Z382 1),Z3598,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1116 7),Z4061,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1757,(R Z2646 u123 123)⟩,⟨⟨(R Z550 u44 44),Z3805,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1298,Z4152,Z1298,Z1298⟩,(R u70 Z1938 70),Z2781⟩,⟨⟨(R u71 Z717 71),Z3916,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1440,(R Z2196 u59 59),(R Z2908 u116 116)⟩⟩,⟨⟨⟨Z164,Z3439,Z164,Z164⟩,⟨(R u52 Z964 52),Z4007,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u32 Z1601 32),(R u57 Z2497 57)⟩,⟨⟨Z440,Z3641,Z440,Z440⟩,⟨(R u71 Z1153 71),Z4080,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1797,(R u52 Z2663 52)⟩,⟨⟨Z580,Z3833,Z580,Z580⟩,(R Z1345 u59 59),(R u71 Z1993 71),Z2801⟩,⟨⟨Z766,Z3934,Z766,Z766⟩,Z1468,Z2264,Z3211⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3509,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z4025,Z1037,Z1037⟩,(R u65 Z1673 65),Z2537⟩,⟨⟨Z469,Z3712,Z469,Z469⟩,⟨(R u57 Z1223 57),Z4110,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1848 u116 116),(R Z2725 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3874,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1375,Z2049,Z2821⟩,⟨⟨(R u65 Z830 65),Z3951,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1492 32),(R (R Z2326 u110 110) u125 125),(R u128 (R Z3311 u112 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z3975,Z878,Z878⟩,Z1534,(R u48 Z2389 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3570,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1086 70),(R Z4047 u84 84),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,Z2606⟩,⟨⟨Z510,Z3775,Z510,Z510⟩,⟨Z1271,Z4133,Z1271,Z1271⟩,(R Z1900 u69 69),Z2757⟩,⟨⟨Z686,Z3902,Z686,Z686⟩,Z1395,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2855⟩⟩,⟨⟨⟨Z88,Z3413,Z88,Z88⟩,⟨Z935,Z3993,Z935,Z935⟩,Z1571,(R Z2429 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3614,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),Z4066,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1774,(R u52 Z2651 52)⟩,⟨⟨Z556,Z3816,Z556,Z556⟩,⟨Z1306,Z4156,Z1306,Z1306⟩,(R u70 Z1950 70),Z2785⟩,⟨⟨(R u71 Z726 71),Z3920,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1451 u61 61),(R (R Z2217 u105 105) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3446,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1004,Z4011,Z1004,Z1004⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2505 57)⟩,⟨⟨Z447,Z3656,Z447,Z447⟩,⟨Z1163,Z4085,Z1163,Z1163⟩,(R u52 Z1805 52),(R u52 Z2667 52)⟩,⟨⟨Z599,Z3841,Z599,Z599⟩,Z1350,(R u71 Z2000 71),Z2805⟩,⟨⟨Z792,Z3938,Z792,Z792⟩,(R Z1478 u125 125),(R Z2271 u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3517,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1045,Z4029,Z1045,Z1045⟩,(R u65 Z1685 65),(R u52 Z2557 52)⟩,⟨⟨Z474,Z3718,Z474,Z474⟩,⟨(R u57 Z1231 57),Z4114,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1852,Z2730⟩,⟨⟨(R u6 Z635 6),Z3878,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1379,(R u57 Z2067 57),Z2833⟩,⟨⟨(R u65 Z837 65),Z3957,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1497 32),(R u48 (R u46 Z2331 46) 48),(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z894 u84 84),Z3979,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u32 Z1538 32),Z2395⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3577,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1095 70),Z4052,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1742,Z2633⟩,⟨⟨Z519,Z3787,Z519,Z519⟩,⟨Z1277,Z4137,Z1277,Z1277⟩,(R Z1904 u69 69),Z2761⟩,⟨⟨(R u7 Z697 7),(R Z3906 u84 84),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1417,Z2170,Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3424,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z945 u84 84),Z3997,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1576,(R Z2433 u112 112)⟩,⟨⟨(R u65 Z411 65),Z3618,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1130 7),Z4071,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1780,(R u52 Z2655 52)⟩,⟨⟨Z567,Z3824,Z567,Z567⟩,⟨(R Z1318 u122 122),Z4160,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1967 7),Z2790⟩,⟨⟨(R u71 Z732 71),Z3926,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1455,(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3486,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1017,(R Z4015 u84 84),Z1017,Z1017⟩,(R u1 Z1644 1),(R u121 Z2519 121)⟩,⟨⟨Z453,Z3665,Z453,Z453⟩,⟨(R u32 Z1178 32),Z4089,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1826,Z2701⟩,⟨⟨Z610,Z3860,Z610,Z610⟩,Z1359,Z2005,Z2809⟩,⟨⟨(R u1 Z806 1),Z3943,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1482 32),Z2276,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3524,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,(R Z4033 u84 84),Z1057,Z1057⟩,Z1701,Z2574⟩,⟨⟨Z481,Z3724,Z481,Z481⟩,⟨Z1237,Z4119,Z1237,Z1237⟩,Z1869,Z2739⟩,⟨⟨(R u6 Z644 6),Z3882,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1383,(R u57 Z2076 57),Z2837⟩,⟨⟨Z847,Z3961,Z847,Z847⟩,Z1512,(R u46 Z2337 46),Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z858,Z3968,Z858,Z858⟩,Z1525,(R u48 (R u46 Z2345 46) 48)⟩,⟨⟨(R u71 Z309 71),Z3557,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),(R Z4039 u84 84),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1718,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z496,Z3758,Z496,Z496⟩,⟨(R u121 Z1255 121),Z4125,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1883,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3895,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1388 32),Z2117,Z2843⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3384,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z900,Z3984,Z900,Z900⟩,(R u32 Z1544 32),Z2419⟩,⟨⟨(R u1 Z370 1),Z3593,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,Z4058,Z1105,Z1105⟩,Z1748,(R Z2643 u116 116)⟩,⟨⟨Z526,Z3800,Z526,Z526⟩,⟨(R Z1294 u58 58),Z4149,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u46 (R u6 Z1920 6) 46),Z2776⟩,⟨⟨(R u7 Z706 7),Z3911,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,(R (R Z2193 u44 44) u59 59),(R u128 Z2893 128)⟩⟩,⟨⟨⟨Z141,Z3434,Z141,Z141⟩,⟨(R u52 Z958 52),Z4004,(R u52 Z958 52),(R u52 Z958 52)⟩,(R Z1585 u96 96),(R u57 Z2490 57)⟩,⟨⟨Z431,Z3632,Z431,Z431⟩,⟨(R u71 Z1148 71),Z4076,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1794,(R u52 Z2660 52)⟩,⟨⟨Z577,Z3830,Z577,Z577⟩,⟨Z1339,Z4165,Z1339,Z1339⟩,(R u7 Z1978 7),Z2796⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3931,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1462,Z2258,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3500,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z4021,Z1032,Z1032⟩,(R u1 Z1656 1),(R u121 Z2529 121)⟩,⟨⟨Z463,Z3707,Z463,Z463⟩,⟨(R (R Z1214 u84 84) u96 96),Z4107,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,Z1838,(R Z2721 u61 61)⟩,⟨⟨Z619,Z3866,Z619,Z619⟩,(R Z1372 u123 123),(R u48 Z2028 48),Z2817⟩,⟨⟨(R u65 Z824 65),Z3948,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,Z2317,(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3972,Z868,Z868⟩,(R Z1530 u96 96),(R u48 Z2385 48)⟩,⟨⟨(R u71 Z313 71),Z3566,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),(R Z4044 u84 84),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,(R u52 Z2595 52)⟩,⟨⟨Z504,Z3763,Z504,Z504⟩,⟨(R u121 Z1261 121),Z4129,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1890,Z2754⟩,⟨⟨(R u70 Z673 70),Z3899,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1392 32),Z2158,Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3390,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z3988,Z916,Z916⟩,Z1552,Z2424⟩,⟨⟨(R u1 Z383 1),Z3602,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1118 7),Z4062,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1760,(R u52 Z2648 52)⟩,⟨⟨(R Z551 u44 44),Z3806,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1300,Z4153,Z1300,Z1300⟩,(R u70 Z1941 70),Z2782⟩,⟨⟨(R u71 Z720 71),Z3917,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1445,Z2201,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3441,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u52 Z967 52),Z4008,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u32 Z1608 32),(R u57 Z2499 57)⟩,⟨⟨Z442,Z3645,Z442,Z442⟩,⟨(R u71 Z1155 71),Z4081,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1798,(R u52 Z2664 52)⟩,⟨⟨Z583,Z3835,Z583,Z583⟩,(R Z1346 u59 59),(R u71 Z1994 71),Z2802⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3935,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1471,Z2265,Z3231⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3510,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,Z4026,Z1039,Z1039⟩,(R u65 Z1676 65),Z2541⟩,⟨⟨Z471,Z3713,Z471,Z471⟩,⟨(R u57 Z1225 57),Z4111,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1849 u116 116),(R Z2726 u61 61)⟩,⟨⟨(R Z628 u69 69),Z3875,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1376 32),(R Z2059 u112 112),Z2823⟩,⟨⟨(R u65 Z832 65),Z3952,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1493 32),(R (R (R Z2327 u105 105) u110 110) u125 125),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z3976,Z880,Z880⟩,(R u32 Z1535 32),(R u48 Z2390 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3572,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1089 70),Z4048,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1733,Z2607⟩,⟨⟨Z512,Z3776,Z512,Z512⟩,⟨Z1272,Z4134,Z1272,Z1272⟩,(R Z1901 u69 69),Z2758⟩,⟨⟨(R u7 Z688 7),Z3903,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1404,(R (R Z2167 u105 105) u122 122),Z2856⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3415,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z3994,Z937,Z937⟩,Z1572,(R Z2430 u112 112)⟩,⟨⟨(R u65 Z402 65),Z3615,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1126 7),Z4067,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1775,(R u52 Z2652 52)⟩,⟨⟨Z557,Z3817,Z557,Z557⟩,⟨Z1307,Z4157,Z1307,Z1307⟩,(R Z1952 u110 110),Z2786⟩,⟨⟨(R u71 Z727 71),Z3921,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1452 u61 61),(R (R Z2219 u105 105) u123 123),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3465,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1006,Z4012,Z1006,Z1006⟩,(R (R u32 Z1612 32) u64 64),(R u57 Z2506 57)⟩,⟨⟨Z448,Z3660,Z448,Z448⟩,⟨(R u32 Z1168 32),Z4086,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u52 Z1811 52),(R u52 Z2672 52)⟩,⟨⟨(R Z601 u5 5),Z3854,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1351,(R u71 Z2002 71),Z2806⟩,⟨⟨(R u1 Z795 1),Z3940,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1479 u125 125),(R Z2272 u112 112),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3519,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1048,Z4030,Z1048,Z1048⟩,(R Z1687 u105 105),Z2560⟩,⟨⟨Z477,Z3719,Z477,Z477⟩,⟨(R u57 Z1232 57),Z4116,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1860,Z2733⟩,⟨⟨(R u6 Z638 6),Z3879,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1380 32),(R u57 Z2070 57),Z2834⟩,⟨⟨Z840,Z3958,Z840,Z840⟩,Z1499,(R u48 (R u46 Z2332 46) 48),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3376,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z895 u84 84),Z3980,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u32 Z1539 32),Z2396⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3578,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1097 70),Z4053,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1744,Z2636⟩,⟨⟨Z521,Z3789,Z521,Z521⟩,⟨Z1286,Z4138,Z1286,Z1286⟩,Z1905,Z2762⟩,⟨⟨(R u7 Z700 7),Z3907,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1422 u84 84) u96 96),Z2183,Z2869⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3425,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z947 u84 84),Z3998,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1578,(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨(R Z417 u105 105),Z3619,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1139 71),Z4072,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,(R u52 Z2656 52)⟩,⟨⟨Z569,Z3825,Z569,Z569⟩,⟨(R Z1319 u122 122),Z4161,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1968 7),Z2791⟩,⟨⟨Z735,Z3927,Z735,Z735⟩,Z1456,Z2251,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3488,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z4016,Z1019,Z1019⟩,(R u1 Z1647 1),(R u121 Z2522 121)⟩,⟨⟨Z454,Z3670,Z454,Z454⟩,⟨(R u32 Z1181 32),Z4102,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1827,Z2703⟩,⟨⟨Z612,Z3861,Z612,Z612⟩,Z1360,Z2011,Z2810⟩,⟨⟨(R u1 Z809 1),Z3944,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1483 32),(R u46 Z2281 46),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3531,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),(R Z4034 u84 84),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1707,Z2577⟩,⟨⟨Z484,Z3735,Z484,Z484⟩,⟨(R u121 Z1246 121),Z4120,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1874 u5 5),Z2742⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3883,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1384,(R u57 Z2078 57),Z2838⟩,⟨⟨Z849,Z3962,Z849,Z849⟩,Z1513,(R u48 (R u46 Z2340 46) 48),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3331,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3969,Z860,Z860⟩,Z1526,(R u46 Z2354 46)⟩,⟨⟨(R u71 Z310 71),Z3559,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),(R Z4041 u84 84),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1721,(R Z2592 u122 122)⟩,⟨⟨Z500,Z3759,Z500,Z500⟩,⟨(R u121 Z1257 121),Z4126,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1884,(R Z2751 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3896,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,(R u46 Z2124 46),Z2844⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3385,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z903,Z3985,Z903,Z903⟩,Z1547,Z2420⟩,⟨⟨(R u1 Z373 1),Z3594,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,Z4059,Z1110,Z1110⟩,Z1751,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z527,Z3801,Z527,Z527⟩,⟨(R Z1295 u58 58),Z4150,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u46 (R u6 Z1925 6) 46),Z2779⟩,⟨⟨Z709,Z3912,Z709,Z709⟩,Z1433,(R (R Z2194 u44 44) u59 59),(R u128 Z2899 128)⟩⟩,⟨⟨⟨Z161,Z3436,Z161,Z161⟩,⟨(R u52 Z960 52),Z4005,(R u52 Z960 52),(R u52 Z960 52)⟩,(R u32 Z1589 32),(R u57 Z2493 57)⟩,⟨⟨Z433,Z3635,Z433,Z433⟩,⟨(R u71 Z1150 71),Z4078,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1795,(R u52 Z2661 52)⟩,⟨⟨Z578,Z3831,Z578,Z578⟩,⟨Z1343,Z4166,Z1343,Z1343⟩,(R u71 Z1988 71),Z2797⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3932,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1465,Z2259,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3501,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z4022,Z1034,Z1034⟩,Z1661,(R u121 Z2531 121)⟩,⟨⟨Z466,Z3708,Z466,Z466⟩,⟨Z1216,Z4108,Z1216,Z1216⟩,(R Z1846 u116 116),(R Z2722 u61 61)⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,(R Z1373 u123 123),Z2034,Z2818⟩,⟨⟨(R u65 Z826 65),Z3949,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1488,(R (R (R Z2323 u105 105) u110 110) u125 125),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z870,Z3973,Z870,Z870⟩,(R Z1531 u96 96),(R u48 Z2387 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3568,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),(R Z4045 u84 84),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1727,(R u52 Z2598 52)⟩,⟨⟨Z506,Z3764,Z506,Z506⟩,⟨Z1263,Z4130,Z1263,Z1263⟩,Z1892,Z2755⟩,⟨⟨(R u70 Z676 70),Z3900,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1393 32),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3405,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z3991,Z921,Z921⟩,Z1553,Z2425⟩,⟨⟨Z391,Z3610,Z391,Z391⟩,⟨(R u7 Z1120 7),Z4063,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,(R u52 Z2649 52)⟩,⟨⟨(R Z552 u44 44),Z3809,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1301,Z4154,Z1301,Z1301⟩,(R u70 Z1944 70),Z2783⟩,⟨⟨(R u71 Z721 71),Z3918,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1449,Z2203,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3443,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u52 Z970 52),Z4009,(R u52 Z970 52),(R u52 Z970 52)⟩,(R (R u32 Z1609 32) u64 64),(R u57 Z2502 57)⟩,⟨⟨Z443,Z3651,Z443,Z443⟩,⟨(R u71 Z1156 71),Z4083,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,(R u52 Z2665 52)⟩,⟨⟨Z590,Z3837,Z590,Z590⟩,(R Z1347 u59 59),(R u71 Z1997 71),Z2803⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3936,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1476 u125 125),Z2269,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3512,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z4027,Z1041,Z1041⟩,(R u65 Z1679 65),(R u52 Z2553 52)⟩,⟨⟨Z472,Z3715,Z472,Z472⟩,⟨(R u57 Z1226 57),Z4112,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1850 u116 116),Z2727⟩,⟨⟨(R Z630 u69 69),Z3876,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1377,(R Z2061 u112 112),Z2824⟩,⟨⟨(R u65 Z834 65),Z3955,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1494 32),(R (R Z2328 u105 105) u125 125),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z3977,Z889,Z889⟩,(R u32 Z1536 32),(R u48 Z2392 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3574,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1091 70),Z4049,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,(R Z2620 u59 59)⟩,⟨⟨Z513,Z3778,Z513,Z513⟩,⟨Z1274,Z4135,Z1274,Z1274⟩,(R Z1902 u69 69),Z2759⟩,⟨⟨(R u7 Z694 7),Z3904,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1405,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2857⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3417,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,Z3995,Z939,Z939⟩,Z1573,(R Z2431 u112 112)⟩,⟨⟨(R u65 Z405 65),Z3616,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),Z4068,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1777,(R u52 Z2653 52)⟩,⟨⟨Z561,Z3820,Z561,Z561⟩,⟨Z1312,Z4158,Z1312,Z1312⟩,Z1958,Z2787⟩,⟨⟨(R u71 Z729 71),Z3922,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1453 u61 61),(R (R Z2220 u105 105) u123 123),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3479,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1011,Z4013,Z1011,Z1011⟩,(R (R u32 Z1613 32) u64 64),Z2511⟩,⟨⟨Z450,Z3661,Z450,Z450⟩,⟨(R u32 Z1172 32),Z4087,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u52 Z1818 52),(R u52 Z2673 52)⟩,⟨⟨(R Z602 u5 5),Z3858,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1353,(R u71 Z2003 71),Z2807⟩,⟨⟨(R u1 Z798 1),Z3941,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1480 u125 125),(R Z2274 u112 112),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3521,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z4031,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,(R Z2566 u58 58)⟩,⟨⟨Z478,Z3721,Z478,Z478⟩,⟨(R u57 Z1234 57),Z4117,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1864,Z2736⟩,⟨⟨(R u6 Z641 6),Z3880,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1381 32),(R u57 Z2072 57),Z2835⟩,⟨⟨Z845,Z3959,Z845,Z845⟩,Z1500,(R u48 (R u46 Z2333 46) 48),Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3378,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,(R Z3981 u84 84),Z896,Z896⟩,(R u32 Z1540 32),Z2398⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3579,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),Z4054,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1745,Z2639⟩,⟨⟨Z522,Z3792,Z522,Z522⟩,⟨(R Z1291 u58 58),Z4139,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1912 6),Z2764⟩,⟨⟨(R u7 Z701 7),Z3908,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1423 u84 84) u96 96),Z2185,(R u52 Z2878 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3427,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z4001,Z952,Z952⟩,Z1579,(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨Z421,Z3620,Z421,Z421⟩,⟨(R u71 Z1142 71),Z4073,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,(R u52 Z2657 52)⟩,⟨⟨Z574,Z3827,Z574,Z574⟩,⟨(R Z1320 u122 122),Z4162,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1971 7),Z2792⟩,⟨⟨Z739,Z3928,Z739,Z739⟩,Z1457,Z2252,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3491,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1022,Z4017,Z1022,Z1022⟩,(R u1 Z1649 1),(R u121 Z2523 121)⟩,⟨⟨Z457,Z3689,Z457,Z457⟩,⟨Z1186,Z4103,Z1186,Z1186⟩,Z1829,Z2704⟩,⟨⟨Z613,Z3862,Z613,Z613⟩,Z1365,(R u48 Z2016 48),Z2811⟩,⟨⟨(R u1 Z811 1),(R Z3945 u84 84),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1484 32),(R u46 Z2283 46),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3545,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),(R Z4036 u84 84),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1710,Z2586⟩,⟨⟨Z490,Z3742,Z490,Z490⟩,⟨(R u121 Z1249 121),Z4121,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1875 u5 5),Z2745⟩,⟨⟨(R u6 Z650 6),Z3884,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1385,(R u57 Z2080 57),Z2839⟩,⟨⟨Z850,Z3965,Z850,Z850⟩,Z1514,(R u48 (R u46 Z2341 46) 48),Z3322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448728 ok2448728)
