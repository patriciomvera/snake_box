import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2466004 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178789) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 102266795671606) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022429847708) (lf 17114587355)) (node (node (lf 1695879) (lf 3424599) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 16107044966) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377247941) (lf 128108474212521)) (node (node (lf 819742003734659206) (lf 12214902838) (lf 819742003734659206) (lf 819742003734659206)) (lf 12550840499) (lf 15906611405) (lf 1957999)) (node (node (lf 2214846491) (lf 12483436602) (lf 2214846491) (lf 2214846491)) (lf 94300641405253634983526424) (lf 990909030104334484) (lf 16980484317))) (node (node (node (lf 303109) (lf 3195179) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 125356808634426) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 1859683)) (node (node (lf 3422724115) (lf 3457383) (lf 3422724115) (lf 3422724115)) (lf 15906250925) (lf 1646665) (lf 131407546245323)) (node (node (lf 720660063086346376) (lf 16107217008) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464594523139899412) (lf 13893198023) (lf 1144046262788374734)) (node (node (lf 12819095703) (lf 16107315312) (lf 12819095703) (lf 12819095703)) (lf 32439015923739) (lf 8120770585) (lf 2089209))) (node (node (node (lf 79790579942186610048679940) (lf 3359035) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724715757726105608) (lf 17047289928) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 4765294659) (lf 1876069)) (node (node (lf 46731190509587) (lf 3457393) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 1663051) (lf 59930565189709)) (node (node (lf 120407194837147) (lf 12214919222) (lf 120407194837147) (lf 120407194837147)) (lf 105015777091751) (lf 16174948553) (lf 16175145169)) (node (node (lf 3422855203) (lf 10201382936) (lf 3422855203) (lf 3422855203)) (lf 855787295844221098) (lf 999920078253867210) (lf 3482023))) (node (node (node (lf 1417349) (lf 3342661) (lf 1417349) (lf 1417349)) (node (lf 58827831894059) (lf 16912449622) (lf 58827831894059) (lf 58827831894059)) (lf 55530236715075) (lf 1062977070778040516)) (node (node (lf 7822122132367603810436) (lf 3375485) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030849709) (lf 1679437) (lf 139104127639781)) (node (node (lf 4093878293) (lf 16107044871) (lf 4093878293) (lf 4093878293)) (lf 66524279136309) (lf 14698569875) (lf 17114783927)) (node (node (lf 1351717) (lf 136350717116456) (lf 1351717) (lf 1351717)) (lf 8389107765) (lf 14832853149) (lf 3326223)))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 119858981978166) (lf 125906229469349) (lf 125906229469349)) (lf 4228341807) (lf 140202699612367)) (node (node (lf 927837191354318982) (lf 3490139) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 131957099724906) (lf 7315234859) (lf 7315234859)) (lf 8412670172895966150788) (lf 136904835670185)) (node (node (lf 18143619751945) (lf 14227767301) (lf 18143619751945) (lf 18143619751945)) (lf 12282388643) (lf 5436465223) (lf 62129856897071)) (node (node (lf 2080595991) (lf 14228267092) (lf 2080595991) (lf 2080595991)) (lf 101717107875993) (lf 5839052823) (lf 17114783983))) (node (node (node (lf 1351813) (lf 3375413) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 136351925076026) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1144019321196298398) (lf 6778806307)) (node (node (lf 82814444134824463330082835) (lf 3441003) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488486564) (lf 12101424440460528091144) (lf 131407411765419)) (node (node (lf 828750302635262088) (lf 16912523388) (lf 828750302635262088) (lf 828750302635262088)) (lf 101716973625493) (lf 16040714439) (lf 1974385)) (node (node (lf 1318945) (lf 16912621692) (lf 1318945) (lf 1318945)) (lf 11584834534455803985946) (lf 12765570287955625001034) (lf 2040049))) (node (node (node (lf 7379382255801213173892) (lf 3522875) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 14227914836) (lf 128104447402149) (lf 128104447402149)) (lf 5570617411) (lf 1603340847750594596)) (node (node (lf 46732801187861) (lf 3424627) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 12175256455500821782594) (lf 68727060930661)) (node (node (lf 120407194820755) (lf 14227767303) (lf 120407194820755) (lf 120407194820755)) (lf 135802505322647) (lf 6107603027) (lf 811059)) (node (node (lf 3422904355) (lf 138548666662936) (lf 3422904355) (lf 3422904355)) (lf 855786745484361882) (lf 999919527894007962) (lf 3211529))) (node (node (node (lf 918828892453732484) (lf 3162443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082665643) (lf 128657491050586) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 1062977070777794724)) (node (node (lf 47830433718291) (lf 3473789) (lf 47830433718291) (lf 47830433718291)) (lf 1080961229026295952) (lf 6241787981) (lf 139104127639725)) (node (node (lf 10805813403) (lf 16912449543) (lf 10805813403) (lf 10805813403)) (lf 31339772715033) (lf 51132995624981) (lf 16712130793)) (node (node (lf 55528894275619) (lf 102266661453876) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 139103053766861) (lf 3277077)))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 131953610063926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 34638576148527) (lf 14967087265)) (node (node (lf 663569) (lf 3375461) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 136355548954736) (lf 7315234853) (lf 7315234853)) (lf 56630687899719) (lf 1117020815994978472)) (node (node (lf 84122774184073) (lf 14630469637) (lf 84122774184073) (lf 84122774184073)) (lf 6863008549520194945170) (lf 6375989323) (lf 13503516619794991923246)) (node (node (lf 6375858207) (lf 14630920282) (lf 6375858207) (lf 6375858207)) (lf 136901614280873) (lf 8120885333) (lf 17114587327))) (node (node (node (lf 319495) (lf 3506485) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 13422477384) (lf 100617059360931) (lf 100617059360931)) (lf 4228325425) (lf 7181459523)) (node (node (lf 10403111059) (lf 3162479) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 114912455598217) (lf 1071986469458493610)) (node (node (lf 32437539397651) (lf 1187975) (lf 32437539397651) (lf 32437539397651)) (lf 828761849185206420) (lf 62127843434573) (lf 1657386792662171696)) (node (node (lf 10625473221738958618640) (lf 98966247473176) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105016045559979) (lf 122610379350219) (lf 3195139))) (node (node (node (lf 630801) (lf 3375425) (lf 630801) (lf 630801)) (node (lf 128105521160357) (lf 138552693194836) (lf 128105521160357) (lf 128105521160357)) (lf 15235326147) (lf 128108474425541)) (node (node (lf 99516339626131) (lf 3375481) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 120410282221763) (lf 68727060930605)) (node (node (lf 981871590655615122) (lf 14630469639) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653869361651925142) (lf 5839151171) (lf 2023635)) (node (node (lf 12013838499) (lf 102265856147496) (lf 12013838499) (lf 12013838499)) (lf 8389107771) (lf 68725718605901) (lf 3244301))) (node (node (node (lf 385055) (lf 3178833) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 17047437402) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853827) (lf 1612349146651181094)) (node (node (lf 47832446984211) (lf 1089553) (lf 47832446984211) (lf 47832446984211)) (lf 3557187619) (lf 14027432139) (lf 139104396091565)) (node (node (lf 10805813397) (lf 10200743953) (lf 10805813397) (lf 10805813397)) (lf 8120639541) (lf 121510330785989) (lf 136905708339384)) (node (node (lf 55528894341157) (lf 119858847760436) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021045) (lf 14832803997) (lf 3277083)))) (node (node (node (node (lf 873787397950718084) (lf 3424553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 109963645616186) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309471) (lf 14832771233)) (node (node (lf 1712273) (lf 3539301) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 17047683192) (lf 12684992683) (lf 12684992683)) (lf 113812943986883) (lf 13355938164705535475786)) (node (node (lf 88520954912905) (lf 835589) (lf 88520954912905) (lf 88520954912905)) (lf 33538661834789) (lf 14027448523) (lf 140203907735759)) (node (node (lf 12819112095) (lf 1187942) (lf 12819112095) (lf 12819112095)) (lf 1116994424628641944) (lf 8120885273) (lf 1148553160883421374))) (node (node (node (lf 1368199) (lf 3424567) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 128656283091016) (lf 819750800901554310) (lf 819750800901554310)) (lf 1441185969645944864) (lf 15369789603)) (node (node (lf 7748434236364146507923) (lf 3342703) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468967) (lf 936859236700815496) (lf 62129722712165)) (node (node (lf 50031738707987) (lf 11275395112) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579666835947558) (lf 114912858317001) (lf 16175194349)) (node (node (lf 725166411895472272) (lf 116558433779736) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399583387) (lf 122610245066955) (lf 3326211))) (node (node (node (lf 9887797121271134814212) (lf 3547567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118005452542083208) (lf 835670) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161633475) (lf 130307766132933)) (node (node (lf 117108525703317) (lf 3473785) (lf 117108525703317) (lf 117108525703317)) (lf 62125695672361) (lf 129207314768067) (lf 110016824868412175078228012)) (node (node (lf 6241361947) (lf 835591) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 14698586323) (lf 1728691)) (node (node (lf 15235080355) (lf 119858042454056) (lf 15235080355) (lf 15235080355)) (lf 68723570860077) (lf 12839352759550854397980) (lf 3162383))) (node (node (node (lf 1433745) (lf 3391829) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 136354743648356) (lf 129205167022243) (lf 129205167022243)) (lf 125908377182403) (lf 132506789388489)) (node (node (lf 100615582834835) (lf 11275378728) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 14832345237) (lf 12080783412) (lf 14832345237) (lf 14832345237)) (lf 3825541145) (lf 120960574963908) (lf 208915598770236)) (node (node (lf 95119098552483) (lf 131953475846196) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971869) (lf 1826911) (lf 3178785))))) (node (node (node (node (node (lf 548899) (lf 3195173) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 109963377180726) (lf 125906229436579) (lf 125906229436579)) (lf 1135011022027194524) (lf 14967070879)) (node (node (lf 1433759) (lf 3359067) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 16643981414) (lf 1417261) (lf 1417261)) (lf 7822338331541218279556) (lf 136905372803273)) (node (node (lf 1253401) (lf 12482723845) (lf 1253401) (lf 1253401)) (lf 12148170915) (lf 8707854109071898132676) (lf 62129856929895)) (node (node (lf 2214846487) (lf 13422362641) (lf 2214846487) (lf 2214846487)) (lf 101717107974313) (lf 120960574849172) (lf 16980484285))) (node (node (node (lf 565253) (lf 3244331) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 12483084346) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 6913040483)) (node (node (lf 1812127763) (lf 3539303) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 44535120453701) (lf 130307900137643)) (node (node (lf 828750302635278484) (lf 16643981317) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363464596172608667668) (lf 14966972619) (lf 1144046262788374702)) (node (node (lf 14966579351) (lf 16643981329) (lf 14966579351) (lf 14966579351)) (lf 94902964506261946789871642) (lf 1794139) (lf 2089201))) (node (node (node (lf 79791760533807327459983364) (lf 3391803) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920724719606218145800) (lf 14227783764) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5033730115) (lf 59930162520101)) (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 58829979623499) (lf 59930565189677)) (node (node (lf 120407060603027) (lf 12483354682) (lf 120407060603027) (lf 120407060603027)) (lf 135802505339063) (lf 8855378520966094717072) (lf 16175145137)) (node (node (lf 6644080675) (lf 128653061865496) (lf 6644080675) (lf 6644080675)) (lf 855787295844221082) (lf 999920078253867162) (lf 3547567))) (node (node (node (lf 1417373) (lf 3162439) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 2080854) (lf 58827831861283) (lf 58827831861283)) (lf 55530505150531) (lf 1062977070778040484)) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132503030849705) (lf 5167996997) (lf 130307900350669)) (node (node (lf 6241361941) (lf 16107233392) (lf 6241361941) (lf 6241361941)) (lf 3825655849) (lf 981901281160872082) (lf 139654621749430)) (node (node (lf 29139809902627) (lf 138549740404776) (lf 29139809902627) (lf 29139809902627)) (lf 8389107757) (lf 121510733455565) (lf 3391763)))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 125356540198966) (lf 125906229502117) (lf 125906229502117)) (lf 4228341791) (lf 140202699612319)) (node (node (lf 139273) (lf 3277149) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 136355146301546) (lf 3288703013) (lf 3288703013)) (lf 8412670172896167501956) (lf 1117024664621449416)) (node (node (lf 2214797333) (lf 14228168788) (lf 2214797333) (lf 2214797333)) (lf 12282388627) (lf 6376005711) (lf 61030076833871)) (node (node (lf 4228112411) (lf 704529) (lf 4228112411) (lf 4228112411)) (lf 136901614297257) (lf 47834326425623) (lf 17114783935))) (node (node (node (lf 1613957) (lf 3391797) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 138550948364346) (lf 96218610196643) (lf 96218610196643)) (lf 1144019321196232862) (lf 7181492323)) (node (node (lf 10134659219) (lf 3457387) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 128106595147973) (lf 129207851638955)) (node (node (lf 1269787) (lf 2080773) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 16040845519) (lf 62129856946257)) (node (node (lf 2214846493) (lf 2080785) (lf 2214846493) (lf 2214846493)) (lf 11584825526706189451290) (lf 12765570287955625000986) (lf 139654890193136))) (node (node (node (lf 7379454313395251101828) (lf 3277117) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289447) (lf 128657088397396) (lf 128104984289447) (lf 128104984289447)) (lf 13356277955) (lf 1603336999258325028)) (node (node (lf 83418980732527781374738436) (lf 3473779) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226791) (lf 12175328513094859710530) (lf 62129722662989)) (node (node (lf 120409073901723) (lf 14228185172) (lf 120409073901723) (lf 120409073901723)) (lf 135801968320663) (lf 5704933443) (lf 679987)) (node (node (lf 6644129827) (lf 17046896664) (lf 6644129827) (lf 6644129827)) (lf 1548349) (lf 1810525) (lf 3293449))) (node (node (node (lf 253969) (lf 3244363) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 131956025983066) (lf 129204361732267) (lf 129204361732267)) (lf 97926090784102505085681668) (lf 61029808365607)) (node (node (lf 47830836387863) (lf 3539325) (lf 47830836387863) (lf 47830836387863)) (lf 1466419) (lf 7315529805) (lf 132507057823949)) (node (node (lf 10537361557) (lf 16912539772) (lf 10537361557) (lf 10537361557)) (lf 66524279136297) (lf 6241820741) (lf 16712130745)) (node (node (lf 29140078370853) (lf 109963242962996) (lf 29140078370853) (lf 29140078370853)) (lf 95509714816837451367415836) (lf 139103053766813) (lf 3211543)))) (node (node (node (node (lf 1335443) (lf 3326247) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 136351656640566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 34638576148511) (lf 1827025)) (node (node (lf 1187977) (lf 3391845) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 138554572243056) (lf 7315365933) (lf 7315365933)) (lf 56630687883331) (lf 1117024664621220008)) (node (node (lf 101715094462613) (lf 14630821978) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 7449731147) (lf 140203907735787)) (node (node (lf 86441664369572614550798358) (lf 15301640209) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614280857) (lf 5839167513) (lf 140204310388927))) (node (node (node (lf 581639) (lf 3522869) (lf 581639) (lf 581639)) (node (lf 783718705347707014) (lf 119860189937736) (lf 783718705347707014) (lf 783718705347707014)) (lf 3825606689) (lf 7181459491)) (node (node (lf 14161207443) (lf 3211631) (lf 14161207443) (lf 14161207443)) (lf 3154468903) (lf 128106595131529) (lf 1062978719843958954)) (node (node (lf 50031738724379) (lf 10200743943) (lf 50031738724379) (lf 50031738724379)) (lf 846776247694688404) (lf 62127843434569) (lf 13577312605488510795824)) (node (node (lf 10805829789) (lf 100065759117336) (lf 10805829789) (lf 10805829789)) (lf 105016045559963) (lf 121510733439179) (lf 3219847))) (node (node (node (lf 368645) (lf 3408193) (lf 368645) (lf 368645)) (node (lf 128105521225897) (lf 17047388244) (lf 128105521225897) (lf 128105521225897)) (lf 13624729795) (lf 128108474425509)) (node (node (lf 117108525670547) (lf 3408249) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 129207314784459) (lf 68726792429645)) (node (node (lf 981886983818403986) (lf 14630838362) (lf 981886983818403986) (lf 981886983818403986)) (lf 9076626847213796245654) (lf 5839151123) (lf 2023603)) (node (node (lf 15235063971) (lf 109962437656616) (lf 15235063971) (lf 15235063971)) (lf 33539064504365) (lf 68725718605853) (lf 3260685))) (node (node (node (lf 647199) (lf 3211601) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 15301656676) (lf 102816082649251) (lf 102816082649251)) (lf 125907571876035) (lf 1612345298024710182)) (node (node (lf 47832447049751) (lf 1187973) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 13758980293) (lf 139104127590605)) (node (node (lf 12684894365) (lf 10201735192) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 121510330785941) (lf 2072701)) (node (node (lf 88253503491431971867082756) (lf 125356405981236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021037) (lf 139103053717709) (lf 3522845)))) (node (node (node (node (lf 1089541) (lf 3457321) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 116560715481146) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866551) (lf 1810593)) (node (node (lf 1204243) (lf 3359079) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 17047715964) (lf 15906218155) (lf 15906218155)) (lf 109964519030918) (lf 13355938164705535475754)) (node (node (lf 101715631349909) (lf 1089638) (lf 101715631349909) (lf 101715631349909)) (lf 11363464596172608782372) (lf 14027448519) (lf 140203907735727)) (node (node (lf 10671579287) (lf 15704342545) (lf 10671579287) (lf 10671579287)) (lf 1116994424494424216) (lf 8120868937) (lf 17114833137))) (node (node (node (lf 1630343) (lf 3473719) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 131954818023496) (lf 1384489) (lf 1384489)) (lf 1441185969377509408) (lf 15772442819)) (node (node (lf 1220629) (lf 3375473) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 1044945627757707400) (lf 68727060930667)) (node (node (lf 10404224882845128286226) (lf 12080021511) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579666835947542) (lf 14027448521) (lf 16175194345)) (node (node (lf 1335331) (lf 10201251864) (lf 1335331) (lf 1335331)) (lf 105015911276715) (lf 122610245066907) (lf 3350935))) (node (node (node (lf 1286289) (lf 3195205) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123400) (lf 15704342614) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235375299) (lf 130307766132901)) (node (node (lf 117110136316053) (lf 3539321) (lf 117110136316053) (lf 117110136316053)) (lf 7583703085) (lf 981897982156300482) (lf 132507057873125)) (node (node (lf 2214830101) (lf 1106022) (lf 2214830101) (lf 2214830101)) (lf 3825655861) (lf 14295916739) (lf 135255098540210)) (node (node (lf 12013887651) (lf 125355600674856) (lf 12013887651) (lf 12013887651)) (lf 68723570860061) (lf 14832853205) (lf 3211535))) (node (node (node (lf 1695889) (lf 3424597) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 138553766936676) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747322053) (lf 132506789388457)) (node (node (lf 100615985504407) (lf 12080021509) (lf 100615985504407) (lf 100615985504407)) (lf 3959840803) (lf 15906513101) (lf 8855504637150434525356)) (node (node (lf 14832607389) (lf 12214255633) (lf 14832607389) (lf 14832607389)) (lf 8120639529) (lf 990909030104334484) (lf 208915598639164)) (node (node (lf 99517145063587) (lf 136351522422836) (lf 99517145063587) (lf 99517145063587)) (lf 851282596235411612) (lf 52232909938767) (lf 3211553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227941) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 116560447045686) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 17114587343)) (node (node (lf 1695903) (lf 3391835) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 16912449638) (lf 3288703019) (lf 3288703019)) (lf 8412634141899923931268) (lf 136905372803241)) (node (node (lf 1677910037) (lf 12483338298) (lf 1677910037) (lf 1677910037)) (lf 12148170899) (lf 1695823) (lf 62129856929839)) (node (node (lf 4228128799) (lf 13422960712) (lf 4228128799) (lf 4228128799)) (lf 101717107974297) (lf 5839151175) (lf 16980353213))) (node (node (node (lf 1122437) (lf 3260715) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 128655343566906) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 860289795624386718) (lf 7181475939)) (node (node (lf 3422773267) (lf 3359083) (lf 3422773267) (lf 3422773267)) (lf 15906218149) (lf 5436416071) (lf 131407411962059)) (node (node (lf 828746454143238280) (lf 16644087928) (lf 828746454143238280) (lf 828746454143238280)) (lf 103916265447589) (lf 16040714443) (lf 1080995317913600174)) (node (node (lf 14966841503) (lf 16644186232) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051498) (lf 51133398278219) (lf 2072825))) (node (node (node (lf 110512261243017) (lf 3440955) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724719606218129416) (lf 119860995244116) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5570601027) (lf 55531981545509)) (node (node (lf 29139004497941) (lf 3359091) (lf 29139004497941) (lf 29139004497941)) (lf 11745452199) (lf 58829979639883) (lf 68726792478797)) (node (node (lf 120409073885339) (lf 13422362631) (lf 120409073885339) (lf 120409073885339)) (lf 135802102669479) (lf 1728595) (lf 132506789224625)) (node (node (lf 2886000675) (lf 131951596797976) (lf 2886000675) (lf 2886000675)) (lf 855787295844155546) (lf 999920078253801626) (lf 3383707))) (node (node (node (lf 1679517) (lf 3211591) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 125358956118106) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 1044961022799544484)) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030833321) (lf 7315497035) (lf 130307900350637)) (node (node (lf 6241624093) (lf 16643981319) (lf 6241624093) (lf 6241624093)) (lf 3825655833) (lf 1744981) (lf 2039929)) (node (node (lf 55528088969251) (lf 17047027752) (lf 55528088969251) (lf 55528088969251)) (lf 8389107741) (lf 139103053766869) (lf 3490067)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 12214648886) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228309039) (lf 1144036915530023070)) (node (node (lf 270353) (lf 3318163) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 138554169589866) (lf 4094042157) (lf 4094042157)) (lf 1630279) (lf 1117024664621449384)) (node (node (lf 3825410069) (lf 704517) (lf 3825410069) (lf 3825410069)) (lf 12550824099) (lf 7449747535) (lf 61030076833839)) (node (node (lf 6375596059) (lf 1187926) (lf 6375596059) (lf 6375596059)) (lf 136901614297241) (lf 12617996332616565440534) (lf 17114718431))) (node (node (node (lf 73735) (lf 3424565) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 17047175226) (lf 100616656707747) (lf 100616656707747)) (lf 1144019320927797406) (lf 6913024067)) (node (node (lf 10403094675) (lf 3309933) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 128106595147913) (lf 1071986469458690250)) (node (node (lf 32437673631771) (lf 2080901) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163571364) (lf 8781650092566125297862) (lf 62129856946225)) (node (node (lf 2214846489) (lf 2080913) (lf 2214846489) (lf 2214846489)) (lf 11584834533905444192282) (lf 12765561280206010400794) (lf 3162371))) (node (node (node (lf 237585) (lf 3162431) (lf 237585) (lf 237585)) (node (lf 128105521160359) (lf 131955623329876) (lf 128105521160359) (lf 128105521160359)) (lf 13624713411) (lf 1603340847750348836)) (node (node (lf 99516071190675) (lf 3539315) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 113813212455107) (lf 62129722662957)) (node (node (lf 120409073868947) (lf 704519) (lf 120409073868947) (lf 120409073868947)) (lf 7010591510958326464662) (lf 5704933395) (lf 203416228479026)) (node (node (lf 11208532131) (lf 98967321215016) (lf 11208532131) (lf 11208532131)) (lf 4094124085) (lf 68725718605909) (lf 3178765))) (node (node (node (lf 385041) (lf 3293515) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 136354072559706) (lf 102815948431523) (lf 102815948431523)) (lf 97926681079912863791333380) (lf 56631493189671)) (node (node (lf 47832447000599) (lf 3383707) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 6241755205) (lf 132507057823917)) (node (node (lf 12684861595) (lf 2080775) (lf 12684861595) (lf 12684861595)) (lf 3825639465) (lf 6241820693) (lf 136905775456441)) (node (node (lf 55528357437477) (lf 116560312827956) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665325) (lf 14832804045) (lf 3162395)))) (node (node (node (node (lf 1597587) (lf 3375401) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 138550679928886) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11732412989545260630046) (lf 1826977)) (node (node (lf 1319057) (lf 3424613) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 17047617648) (lf 11879686315) (lf 11879686315)) (lf 56630687948871) (lf 1925227)) (node (node (lf 101715631349911) (lf 15301640197) (lf 101715631349911) (lf 101715631349911)) (lf 33538930286643) (lf 6375989319) (lf 132507192090831)) (node (node (lf 10805829787) (lf 15302008932) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 8120885321) (lf 140204310257855))) (node (node (node (lf 1122439) (lf 3359031) (lf 1122439) (lf 1122439)) (node (lf 819747502366670982) (lf 125357748158536) (lf 819747502366670982) (lf 819747502366670982)) (lf 1441185969646010416) (lf 15772459235)) (node (node (lf 12013756563) (lf 3285391) (lf 12013756563) (lf 12013756563)) (lf 4228243499) (lf 128107132035209) (lf 1071985919098699946)) (node (node (lf 50029859659795) (lf 10201653272) (lf 50029859659795) (lf 50029859659795)) (lf 846777897163456660) (lf 62127843418185) (lf 1657386792661942320)) (node (node (lf 10805829785) (lf 102264782405656) (lf 10805829785) (lf 10805829785)) (lf 103916399648939) (lf 121510733439131) (lf 3227907))) (node (node (node (lf 368669) (lf 3440961) (lf 368669) (lf 368669)) (node (lf 6789194545579406164104) (lf 14630469718) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161600707) (lf 130307497681093)) (node (node (lf 117110136283283) (lf 3424633) (lf 117110136283283) (lf 117110136283283)) (lf 7583703087) (lf 120410416439491) (lf 68726792429613)) (node (node (lf 981886983952621714) (lf 15301640199) (lf 981886983952621714) (lf 981886983952621714)) (lf 9076653869361651826838) (lf 6107586627) (lf 1859795)) (node (node (lf 11476983971) (lf 116559507521576) (lf 11476983971) (lf 11476983971)) (lf 33539064504349) (lf 68725718556749) (lf 3293453))) (node (node (node (lf 9961593105864873607174) (lf 3244369) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 128658162139236) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 1612349146650951718)) (node (node (lf 84022336846697872777953286) (lf 10200743941) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959873587) (lf 14832738507) (lf 139104127590573)) (node (node (lf 14832378013) (lf 11274616849) (lf 14832378013) (lf 14832378013)) (lf 66524279119913) (lf 117112149942421) (lf 68726792364093)) (node (node (lf 88255274378863047984037892) (lf 12080431156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021021) (lf 139103053717661) (lf 3408159)))) (node (node (node (node (lf 73733) (lf 3522857) (lf 73733) (lf 73733)) (node (lf 56628540153895) (lf 12482953274) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866543) (lf 1712289)) (node (node (lf 1543675923) (lf 3408231) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 113263121064070) (lf 13355929156955920744490)) (node (node (lf 101715094446217) (lf 15704563818) (lf 101715094446217) (lf 101715094446217)) (lf 11363464596172608782356) (lf 14966989007) (lf 140203773485263)) (node (node (lf 12819095707) (lf 15704662122) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 5704851481) (lf 2089213))) (node (node (node (lf 1122313) (lf 3522871) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 136352864600136) (lf 26940786663461) (lf 26940786663461)) (lf 1441184869865881632) (lf 15772442787)) (node (node (lf 29138736029715) (lf 3408241) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 1044949476249747592) (lf 62129722712109)) (node (node (lf 10404368998033204142098) (lf 12080701492) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437233557518980268054) (lf 16174948559) (lf 132507192074417)) (node (node (lf 2617548835) (lf 119856968712216) (lf 2617548835) (lf 2617548835)) (lf 105015911276699) (lf 122610245001371) (lf 3416479))) (node (node (node (lf 1417361) (lf 3227973) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034107016) (lf 16107044950) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8338874188302428700867) (lf 128108474179749)) (node (node (lf 117110136348821) (lf 3187075) (lf 117110136348821) (lf 117110136348821)) (lf 7583703081) (lf 1053955576194228418) (lf 132507057873101)) (node (node (lf 4093911069) (lf 15704342535) (lf 4093911069) (lf 4093911069)) (lf 31339772813353) (lf 14295916691) (lf 17114800375)) (node (node (lf 15235113123) (lf 128654135607336) (lf 15235113123) (lf 15235113123)) (lf 4094074925) (lf 14832853197) (lf 3244303))) (node (node (node (lf 1302663) (lf 3359063) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 17047519332) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 136904835899593)) (node (node (lf 100615985488019) (lf 12080685108) (lf 100615985488019) (lf 100615985488019)) (lf 3959840787) (lf 14832738501) (lf 9298240007368015970476)) (node (node (lf 8117414157133615939732) (lf 12215001142) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8120639513) (lf 120960574963860) (lf 1711436585126035516)) (node (node (lf 125905424130211) (lf 138550545711156) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022429913260) (lf 52232909938719) (lf 3244321))))) (node (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 12214517814) (lf 125905692598437) (lf 125905692598437)) (lf 4228341815) (lf 17114587295)) (node (node (lf 1695919) (lf 3440987) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 2080870) (lf 3020251173) (lf 3020251173)) (lf 8412670170696942895236) (lf 132506789159081)) (node (node (lf 2214797335) (lf 13422862408) (lf 2214797335) (lf 2214797335)) (lf 12550856883) (lf 5436465227) (lf 62129856897103)) (node (node (lf 6375612447) (lf 14227767313) (lf 6375612447) (lf 6375612447)) (lf 136901614297269) (lf 6376054807) (lf 139104060407996))) (node (node (node (lf 1220741) (lf 3309867) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 131953878499386) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019321196298414) (lf 6778806339)) (node (node (lf 5570256915) (lf 3391851) (lf 5570256915) (lf 5570256915)) (lf 15906349229) (lf 5436416009) (lf 131407411962027)) (node (node (lf 828750302635278472) (lf 16912449541) (lf 828750302635278472) (lf 828750302635278472)) (lf 103916265447573) (lf 14966972615) (lf 1144046262788145326)) (node (node (lf 8191210140627843104918) (lf 16912449553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455804051482) (lf 51133398278171) (lf 2072817))) (node (node (node (lf 6198790635083801870468) (lf 3506491) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 125358553464916) (lf 92919941079177) (lf 92919941079177)) (lf 5033746499) (lf 1603340847750594628)) (node (node (lf 46732801155093) (lf 3391859) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 58829979607107) (lf 68726792478765)) (node (node (lf 102815008776339) (lf 13422878792) (lf 102815008776339) (lf 102815008776339)) (lf 135802505322663) (lf 5839167571) (lf 8892402629997261095088)) (node (node (lf 3422871587) (lf 136349643374616) (lf 3422871587) (lf 3422871587)) (lf 846779546229620890) (lf 990912328639266970) (lf 3178761))) (node (node (node (lf 1679533) (lf 3424585) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 14630568026) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042054213) (lf 1062975421309026468)) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (lf 1080961229026328720) (lf 5436448837) (lf 139104127639757)) (node (node (lf 85837127663781805736280084) (lf 16644104312) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8120639543) (lf 51132995625029) (lf 25233924152)) (node (node (lf 55528357404707) (lf 100067638165556) (lf 55528357404707) (lf 55528357404707)) (lf 68723570810925) (lf 121510733455517) (lf 3522835)))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 128655075131446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228309023) (lf 1827037)) (node (node (lf 401425) (lf 3514795) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 17047568490) (lf 4094009381) (lf 4094009381)) (lf 56630151028807) (lf 1080992018976014504)) (node (node (lf 88520954929301) (lf 1089622) (lf 88520954929301) (lf 88520954929301)) (lf 12550824083) (lf 5302214727) (lf 13503521126143666798638)) (node (node (lf 4228112407) (lf 14630469649) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 5839167561) (lf 17114718399))) (node (node (node (lf 188423) (lf 3473717) (lf 188423) (lf 188423)) (node (lf 100617059377319) (lf 116561655005256) (lf 100617059377319) (lf 100617059377319)) (lf 4228358193) (lf 6913024035)) (node (node (lf 14161191059) (lf 3342701) (lf 14161191059) (lf 14161191059)) (lf 4228259887) (lf 128107132035269) (lf 1071986469458690218)) (node (node (lf 50029859676187) (lf 1105937) (lf 50029859676187) (lf 50029859676187)) (lf 846777897163571348) (lf 1712209) (lf 1657386792662171728)) (node (node (lf 2214830105) (lf 92369177608216) (lf 2214830105) (lf 2214830105)) (lf 105016045559987) (lf 12765570287405265141786) (lf 3187075))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 128104984289445) (lf 136353669906516) (lf 128104984289445) (lf 128104984289445)) (lf 14161584323) (lf 130307766132963)) (node (node (lf 117108257235091) (lf 3252619) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 120410416455883) (lf 68727060930637)) (node (node (lf 837756402579759250) (lf 1106006) (lf 837756402579759250) (lf 837756402579759250)) (lf 9076653869361651925158) (lf 6107619411) (lf 2023651)) (node (node (lf 11476967587) (lf 100066832859176) (lf 11476967587) (lf 11476967587)) (lf 4094124077) (lf 51133398294557) (lf 3195149))) (node (node (node (lf 647185) (lf 3342667) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 138553095848026) (lf 129204227498147) (lf 129204227498147)) (lf 112713432342723) (lf 1612349146651181126)) (node (node (lf 30238650327059) (lf 1105925) (lf 30238650327059) (lf 30238650327059)) (lf 3959857203) (lf 7315628109) (lf 139104396091597)) (node (node (lf 14832345243) (lf 2080903) (lf 14832345243) (lf 14832345243)) (lf 3825639449) (lf 12544200348022960848916) (lf 16712016057)) (node (node (lf 55528894308389) (lf 12080300084) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665309) (lf 16980353237) (lf 3244315)))) (node (node (node (node (lf 1597603) (lf 3408169) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 17047142454) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 1810641)) (node (node (lf 1450129) (lf 3457381) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 138555109113976) (lf 11611234469) (lf 11611234469)) (lf 98530627489893313900199942) (lf 59930565173291)) (node (node (lf 101715094462601) (lf 15301910628) (lf 101715094462601) (lf 101715094462601)) (lf 31339638579237) (lf 7449731143) (lf 132507192090799)) (node (node (lf 10805829783) (lf 835601) (lf 10805829783) (lf 10805829783)) (lf 1116994424628740264) (lf 5839069209) (lf 140203773386943))) (node (node (node (lf 1237127) (lf 3408183) (lf 1237127) (lf 1237127)) (node (lf 819750800968704134) (lf 13422608456) (lf 819750800968704134) (lf 819750800968704134)) (lf 1441185969646010400) (lf 15369789635)) (node (node (lf 14161240211) (lf 3309935) (lf 14161240211) (lf 14161240211)) (lf 4228243495) (lf 1044949476249747652) (lf 1941613)) (node (node (lf 50031738740763) (lf 11274616839) (lf 50031738740763) (lf 50031738740763)) (lf 1499191) (lf 12396576851988690042896) (lf 1657386792527724592)) (node (node (lf 10805813401) (lf 109961363914776) (lf 10805813401) (lf 10805813401)) (lf 103916399648923) (lf 121510733373595) (lf 3293443))) (node (node (node (lf 630829) (lf 3522881) (lf 630829) (lf 630829)) (node (lf 8560118009301034123428) (lf 15301640278) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235342531) (lf 125909316706469)) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (lf 3288703017) (lf 129207314800843) (lf 110016382146554406048989228)) (node (node (lf 1286173) (lf 15301927012) (lf 1286173) (lf 1286173)) (lf 9076653868811560468630) (lf 6107586579) (lf 1859763)) (node (node (lf 12013854883) (lf 11274993704) (lf 12013854883) (lf 12013854883)) (lf 68723570860085) (lf 68725718556701) (lf 3326221))) (node (node (node (lf 1302673) (lf 3342673) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 131956697071716) (lf 129205167055019) (lf 129205167055019)) (lf 125907840311491) (lf 136905372803301)) (node (node (lf 87421443301523) (lf 10201636888) (lf 87421443301523) (lf 87421443301523)) (lf 3691405347) (lf 15906480331) (lf 9298240007368016167116)) (node (node (lf 12684861589) (lf 12080021521) (lf 12684861589) (lf 12684861589)) (lf 66524279119897) (lf 121510330671253) (lf 208915598770268)) (node (node (lf 88255274414894044026257412) (lf 128654940913716) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100905971885) (lf 9298154428528259072156) (lf 3522847)))) (node (node (node (node (lf 172037) (lf 3162411) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 119859250413626) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 122060556337312)) (node (node (lf 1812111379) (lf 3424615) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 113263053914246) (lf 13355938164155175485482)) (node (node (lf 6789122479188201341064) (lf 16107044869) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363446580124630417428) (lf 16040730831) (lf 140203773485231)) (node (node (lf 14966579355) (lf 16107044881) (lf 14966579355) (lf 14966579355)) (lf 33539064487979) (lf 8120868889) (lf 17114800369))) (node (node (node (lf 40134926082057) (lf 3178809) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218145828) (lf 138551887888456) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1597507) (lf 1053967672365564066)) (node (node (lf 29139004465171) (lf 3441009) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 1044949476249731208) (lf 68726792478821)) (node (node (lf 102815008792731) (lf 12214255623) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835849238) (lf 14027432137) (lf 16175177961)) (node (node (lf 2885984291) (lf 125354526933016) (lf 2885984291) (lf 2885984291)) (lf 105015911211163) (lf 120410684874907) (lf 3449251))) (node (node (node (lf 1679505) (lf 3293509) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 16643981398) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 130307497435301)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 97318524526761) (lf 1053962173398212802) (lf 132507057873069)) (node (node (lf 6241394717) (lf 15704580202) (lf 6241394717) (lf 6241394717)) (lf 31339772813337) (lf 14698569923) (lf 16712130743)) (node (node (lf 8338730055520019054755) (lf 131952670539816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4094074909) (lf 16980353243) (lf 3260687))) (node (node (node (lf 1433735) (lf 3408215) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 15704342630) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377215173) (lf 136904835899561)) (node (node (lf 711652314142883974) (lf 12214255621) (lf 711652314142883974) (lf 711652314142883974)) (lf 12282405043) (lf 15906480325) (lf 9298240007367613317292)) (node (node (lf 1302559) (lf 12482723857) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 117112082825364) (lf 1711436585126035516)) (node (node (lf 99517413499043) (lf 17047126068) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022429913244) (lf 14967070927) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p2466004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x230c4604baf976225e256cc6790de12b3e2488b4a955b1ae45d045638026005c2b147dd86762b9c19c47bd8fba01d202ec05d083625f43c7878b0b9601ec02f805b13522ab42fb87a10f4626944d0836717ce26543b388d30f7a238c35387771702267435b89790c6a1ab418084db0ab61d6a556c7a10bb626944cccbb313111a9e35d877680bb1e843d18ad90b96268435387530782266412f805d133a1c0c3158aad0f3a26a2556c6bb0eee2296452869a80bb1a9c3b08ad90ea60f0c4d2874f0f120f0456785b700be017435687810dfe2ab454f8766955b1e044d486b70b962ab2567c5cb00f601e403b805f00ba016c0a88013002a09f426d86ad0d6e1e044d486ff153e2f62353cad90c1e01e403b805d00b61e645f983c107862b3c0a88baf00261a9c3ad4acf8b6a0534567875a97e726942e58307060225f44bc83610f3a26a45f7cbd717012ef6238868a95b3017402d878515b20c042014ad98f0a017402d84030f0a26a41e585cb0f421e8c4d28ad90ec225f41b38be495b3183c03d805f00b61e645de85f717de017c02d85f700f601e449888f315b216d41e482790e492ef64d489a50b961dec47187bd11a62ef25f8c6c90c8d2fbe3ad8acf002a05342e483c90d521372567c07b00f224c44798acf0e491a9e353827c97db0f5c3bd4beb86e21d9a5dec76717630d9c1be8bbd12fa25cc07c80db17612fa63de88e317012f9e3b386c915592f965eb877a97c7188c5c84be1960223825efc8eb10660c6a45dc8ed11752f7618083c297b7036c0944bd9955a1d9a5ebcb3911cd2f56381862b0cdd2bde31e8af697a70bb418d4bd181aa0cca5e7c39701b60e625e6cbbf0eb52f2e0f78afe97931c9c3564bc78d6e191a5e2c21d0ce12f0e10e874d0ce22c7e58f88c69073235c41c489f91ae227a5e0c3cd074d231617687c58f8a23143a64bbf8026005431f4bbd812a024c1ac837d024e25ca5ddc1ef06452ee610e8bb785ba090a5dac48d09712ece2c8898c976302540498077126203fc080838502512ebe03b805b175b02dc0a84bab85ba1cc25d4c561029d2e9e1c58352974b2bac3244ba38df61e1a5d0c6250c912e7e26e85c890af18fc3ad47c38f86215a5cec8910c912e6e5558b8e97330bd419d4aab955622525cbc4910ce52e560768b93880e0cea5c8c21d0ce51b0631286c108d2191a5c7c6bf0ef12e3631286b90c8d2e2e002880d0f63237c3d847db8fb601d25c4c2ed0675139634f869b09ca13225c3c3cd086d2e161b882ef079a0c6a3e6c7cd00b12ab655688d495a7119c32347af8f5e2b4a5c1c6bf0eed2e061f0877a818f031c18e4b7f8c8e2ab444a486991ba21a21ffc44d09e612221fec3ff00c60ff25bec5590b852dee27e84828bd713f424445e98bd617a240dc7550afd1f06120881b0f822de646c876696ef18642c14b7184560962415cb7110552dd623f858296e72c2c1224b718f7a2dbe469876696db0d643b8488191ae220243ec8ed10f92dae16e824496d32c044484b67841219ec3314b658c562d8e248866e96c318d43ad47e1841219ec31a86db0cc51eee03a87bb0fc12d7e1eb83a696bb1d5c3574b5b92322d3c48a4b5985da0c7a5abc3870ee12d560a683c896a71bac034481d8f86207240cc8d710312d465a6877a969f008c0108b0c8de311fc33046ef8dde1bc25a6caab10592d2e311866e9693188c3394b47860e106c1e14b459126205a5a1c2cb01112d064298b3f91ca20aa449c8e511251bc63788068967b17b459dc47b0af120d641a88ed10a11efe3df88d48fdb23743f64b398f7e23543b34b378d122c6259ac6c915fd2cce10486810cc52cc646c88a10ce12cbe2408068965b1d7c17f838706a12cae1e8877a96531f0440d4b2788ea15e2592c6f500d12c8e4698b2191ca238a58fc7bd11392c2e585881a963b15642ed85c290671f0c4194b1b85fe0e0c1a9487991ca21e258cc3910ee12c5e44b882e962b1b2448a4b1396022342588c8d511ae22fa587c48f0cdd2c36311864a9617230c46c480f919e203a420c7c510812c26010801f063d2c1e315874c95d32ba44154b0585fe1d7c1c38352904b1fc445a882496070bbc1eb831a960323b444d4aff8c46192257ec0d50af92bee155826495f3199433184ff09052bde13c86b495eb189435c869a95e707841994af18c4a1afc34c48a591c223b44524aef847e226c476881495db1d641db85c295d7224c574c8e511a52b9e07980f1156520ee41d88a191862282572c1e10ccd2b8e0a685c2912f1f0444b4ae181da0cea56fc21d06712b763de882b06391ece3d980c30f62001256dc6670cc219fc1064acb800a07c45654ad98ac2157c00c45e98bd201a256bc6af0d6a0a9c27b80688fb71f6c3e7c0590f661f3a56ac7030ce12b4e3d6800495a318ec26c86b2959f18ec31e8018959b0014565c0590f5a23743e64ac9800a21c446e87ac958f0ce4562c8d1158723b441a4abf957e1f62560c869157f23744384abd8dd21b9c0344abb89ae18242e04ab98d922ade1f08778956b126426a845c956708841118ab1800a01d43d888df0fb52abe3ed8074955b1ddc555c7bf11cd2aa63a68767118a23b44684aa788a211343564aa58412199254fca9d153e0d9c1048aa386f6273a550ca030b2a281a54fc359065a2a761b3837113cd) (ReplayFast.packedGroup 6 0xc1448e4939969a1de2188c311006e00e41a6493580ca053a498c623043a162e42486730b160cf2497c6ad11e61bfa494c66711e3073c478492183de2c0a48ec0d512270cc419782a3041d243e20383630869241e26c845c920b19f43b848f38d5a0a6c35a48f1852e0832477c2f5080e0d8c10e8339106b20d421a48ed83da2bfa472c2ed18f10066490801891bf243c47748dd921623b246bc90111c9233e49488de919b249446e48cb925a235a464c91d119d22d648388cc911f23f4465488d91ee2322444c91b1169221648b888e910723e4446486d920a2222427c91311090af64798882842723c44364035804a00d200dc01b109d025e014821281130af404b404b804a012a023c025008d012601280488087022c021404181160102021c02d00850106016804080230044044400f801e0222006c00d011100664b1801891df253c00c48ed92960062472c9410031237e4b5801891bb259c00c48d792de0062467c95f003123364a38018919724f400c48c9926a006245ac95b0031223e4ab8018911b24e400c488992860062442c9530031220e498801890db24bc00c407f80fe006203ec07d003100ee01d8018807300e400c4035806a0062427c8ef003102060408018806f00dc00c4059909e0162002c84f0009202642788089027213c40947b7911a1eda42cc88d10d91f2e44687ca80eb22d403a47b9916a1ee23dac8cf0f69201646788049043237c410480391be200a426c8dd1099207e46e881e9017237440547e591ae1f92424c8e5182902a647280a89087239444247f791ca210a3fac8ed1105064e42c819282cf21640b347d790b21f5a3f9c85910911f4e44787d28fcf223c444474d919a1d323f2c8c90e991f8e465874c83271fdc0c947df8fea064a0b3c7f302cd02a63f180a88faf1f9c05447d38fca02a203ac7df00e901663eb80588fa31f4402c47b98fa60162002c7b900091ede3db80048f6b1ed40024b698c462da2573c02f15cd2ace0188ab2979b02d45e64b9f8ac22e7a3d6c0210f59307e3118c1e96f71c0c5b24537872a312a0d8c08d0361032e00f80ca83ef00840fb41f3804207ca0fac02103e903d601780f4844f00c4113422580620892114c0310451125e019849688db008c236446b804611aa14ac0910a6d010e00e8042808300740204213852e084a04bc09705292bee0158b7a8bd700ac2f5449f8076127a24dc03b0935127601d849c890f00ac243404b806a012a2a1c0990a85037e01380de81c7009c07140e1804e0382072c02701c90ba604b82e8837302540dc4047806a011a024c03500910a161428afa81ff00dc07f4237807208da080c0370201120e015848285cf025c17342158052085211ac039046908e601c8238846700e4119448980561222242c02b0909122e015848a841f00a4107421180520842106c0290419313e0138c4e981313cc60443ff80560ffa3d6c6230c5a18bc00281f50f5a23744004c798e920bdc0f98648852b0a541734c778c6a1b8c3314c7580ce100a639c4d70b812c1e26b86b2918f23944638b0698e3135c3564c6f808a12f2636c4d70a5931ae33f877091870d7c57048ab918622aa634c045025120b646b882c914f23944534c6784d20b42632c8e311a5318e0cf83c28dbf153c52146dd8dba1b7c03447d98fb201d2630c29b04f9317e1f4877a98bb0aec15c8338818b03141f4831c98b331645174c5b82c60c723eac059111a1f5262cc5951485315e0bc861e98ab1adc3334c538d761de2616cc2d0e5d31463118a468f631ec4002485f911a217a5aecb5d07812176467885c90b7237c42d4c4f815a05ac0724213839e084a08fc045023d313624684bc83af075c0ea83c0989701140934c49808a12fa471c8e511c61de2623c297078131163808798988708843178670988314fc30f4c3f89a6170255fcabf00e930f613c83c09877117c3254c398d76292a61bca430b3226e261ac3cb0ef130ce364877891771b24617489b9176226a618c54f148930be3988c2d8ef22c8445e4c2b87920f040b68ad696a71b8435746f98dda2d4a37bc6f700ce1be25e6c0b71799218e46e886288531924326862708d5109e03280630df50d562148083084d0d361aa875306992eb6183875b07820f1c20c8bac98530b2413e4c2795d20c6a612c5f50be601a2611c06500ce0fea610c1a50855307e3b38b130ce53076198832d02ee038260dc3d114492be657c802b0cc930661b182f5182f101c19c4c15918e1d3241dc21d107619ba5a1c0391685304e013802b0afd304617782ed14012c5e0f78b171795303e3ae8a5e981b170c2e2845909b9302e311862514fd2c7e248874d163e19ba3ecc8dd0fb12c5e58b831a9813113426e4b698cde2da43234c0782ee15f2458c8dd1161301616d873698070bbc18d4c0188360d5a41dc83b06712ffe16e873697fb188c5f84329865219925fdc89d0cdd21ee46b887a912b235c44a4bf983c21adc333899497ef1aac2e4486791ae219a41ec85910792e7e00a80b1173d2fd635583c897e702d40a74bb385fe1d6a569c6230d922b4a5d8c3070eb526665d989a49303269446ac7a1135917de5eb8b2a80bb10141a7405b80b6017c4cc85f71352172c4d687a100ba26944c08b2b11ce235c46a8767175f0dc45d749998f4a26942f789989183)) (q (ReplayFast.packedGroup 6 0x2cc43b34bc38e0618ac5e1415d8876057421a4dff85aa31743984df985a614bc39b4de5805600a46f241078352039c0138025020e048447b4df58016002400387591bf237d26fec541097d37ee0f78ba5974a1d9a6fcc00b0012001c6f588cd1bef164446f4df598262372030c061004a00a412c825d057e0b9a6f9c2dd043a364c3384df191821cc26f7c2dd047d37b610e823e927324e418e490f85ba243a6f5c7a1125937a636480189bcf11a42328acc9bcb1adc3648667122d378e3e288e09bc3148c2e34ddf8daa0f8c3bf4ba183e22e826eec6e50dc601a26edc21d0c5a0cf407887b49bb30e4c6ebc0db065d375622a851b093d374e2498495156137461fb83f900d136fe1518dbe9b9f165c4e54dcd8b26272a6e5c7e511ce1de26e4c5410979371e225849e9b8b239c44a86469b87153c3f24dc1909220da6dfc16d080536f614d83c695bb0cec56e88369b771d4c1e183c90532100a6dcc3c305320f226dbc2ed07c22c5a6dac3d110c136ce3978b110ecd36c60ca861e85670acc0e282649b5f08243314dad8c421d546bf86469b572eac6d4c893117907b614a81ed10e5369e1f281af0879364619d8d91081e1f62676c7790eee0f941f184e919d9369644a882d1b4719246d0c7490635367e20d83c09b3b138c2354d619ac2191a6cdc62905e21f92565c1e9159536661f386d50ef1365e31482f1109136561c3834e9b27226c398419183222aba6c8c33b056e0cf26c7c0bd05e60c72597c57d0afe05ec5974d8d951e2a1c56ac62b15a9362e0078011006d333e1ba8cce9b1311fc67a85830ea21d6408e811106a1361e013802b0b05360e2d08d829b0b28f46c1c59714bd36062cc8a309237245c311891a9aff117c2bc4d7d8a9216aa6bdc7a714dd2ba6574831c9af306fc14382669abf357c47441c3838607d23d9c62d0fc9152e2a586330f6535de364872e9aeb29346b9c59114b935c647087f50b5135be3f988ea9adb1d9c58582429ad704e409980ca9ad30b5421a40c786de031a6b3c62d109135962ac85db0af92ab60f78aac9ac716444ea4d61912e1f8a6afc8c10e5d357651c859b14952c963798b249ab716445174d598b2a28ca6abc58f149d3556013802b121617bc2c14d5394ba28ec2ca8a909aa31f1c0214d4f8b222932676c29500b221da1eac2ef07aa33b26a6c37516dd352e2cc8a5c9a9329846a3c595147d35161e68cb29a8716645304d418bb6156467a4d19861234621ecc3d91a7f1b443bc4d3d843a326a69dc62f043219c269cc44d085313cc24241ed90b61f3c0f68428903719f423f881b0cc934de204840b156134d65bd8a8699fb03642be407580ea06c20e5c1cb19f934ce59088369a63198c333867d09052d365a68bec9a5f2d3418e4cbd88fe15fa16cc2d90da21cc248cc919197934b663f85c69a572c3453d4d298a42137268dcd1b0b81349e2b0830b0eb5349640f82669a47153c52f4d218612347e31e875a9a3b132c2d740f581ea163268dc19f0b8d01d603a87fe9a3308c41a74d1782d602b406f4d15843a1d9c5628c9a9a230bbc6884d138dc21e1a688c3d518b5343e12f86ae9a1b1b544764ac7843a2b1c3b3497992f20034008800f111d06260c480a30279342e2e5857c855f0abc1214d0985de3332683c5d90f72222a682c82b0639340e00788829a03003c4664c7b8d2a31ea67fcaab0ef133f634b826699f711fc3344cf9949e33de2ac857c99eb11fc2bc43d398060f4c679c1e3159933c623c857899df030c1904ced81920c82675c8a10fc5189e31486270f6133a631a866299cf075413d4ce58a8e298a671c407142d2e763e28b9c99c30c2418588ca99bf022c047824499bb04ac2e14cdb85620ae411f4825827a2094133454b8a9618c43f24cd98c7a09bc3574cd785de0f54064831c99ab0044006803899a700fc1214cd18c6a1b943334ccf83de20ac6014ccd863a02ec2be4ccb8a463022664c5590bca15f2663c62d0c5e2ac2662c37507a70bbc1e94cc38a9615343d74cc18aae1ed265fcca10ecd32f64cb89590fb532ee3188cb98aaa212265bc21b04322ac265ac6650cc20a941064cb385ba10d21e9c3d3196307ac18d4229848a090c0de8228995f155c2aa8137156132b616e8734995729d43158a729953188c543499182722b32477c99100220034007884e90c30b74477446d88da00144304ca78c4627d2652c7b510d5328e3118a6699430dec1b889cc993f1d9c64ecc9d06d60dd44f34c9d939a0d844e74c9b85ea0ce2293c26b0d61147628e85270979326613c8c2a992f289420383a6992b296c52e8a590e061a6a649ca0f0d7e282a648c19f02a1323e2408666991b0b2416681de991709e436e86ae9913021c29186b511e609ea643c527093d31f663e8c85951e1afc53e4c83951e2a545438c818e061a6263fc19f029d31f65478c4b14f931ee60586bf0c8d31e6464888518971894323494b92962a2435f8a7697c729f44f28a8717c6285a60ac0830e4d25be0148027066125ae31e83030eb5259e39d873f0d59258e2ad863b0eb5257e0d180fe92b711ec25c495788e212e24a9c3030eb6074c196404b8126012a4a7c94f139e0d944d7494f86f20d8c4d9494b8d761b2453a4947937a03b450449438afe05e42bc4941860a15743ad493d889a11d4497491d8026) (ReplayFast.packedGroup 6 0x8540ef409385fe365203dc6bf0c4a2e3c32483cb03c20cb203cc1cd041d01de1bd876680bf1b343e6405b930226b473389a9012a016c04c89991312187c2fc82bd012601e403b807b0f46263430089a111de2ebc2a78957091a017c3b388d311a22c8459f887d0b1a16640738973024202ec06d897907c22ae455b8bf90645261635b8ae480bf2ebc3d189a1012a016c04c8999131226944c2861f0c021e3473382bd00f6017c22f847f08e226524abcbaf0f46268404a805b013226644c489a5130a187c300878d1cce0af4049807b00be12e44ab845f08fe265626d8995125e38ec4ce4e9d82be10da5d7c999175e262274dc3e105da0c724d2c9ad0f42269274cc1631a0d26964d28595131924f623c893c80b726644c485db00b53a5e1f28e958bae1dea749c7c3087926664cc89ac9d230e343b84e8f86ce0cfa6c5c2d51b153a3636882db0e6126663d089989d17198433382510d253a260ea83c89d0f157c3ad4ae38ac22b8a742c20306652dae01f837916d53a0e1e887789d0313642e04e7f85ba10f273ec7270d5d39ee19880ab1839115e22b849e9cf30d5c1268350857b0af44d48e678f3a26b246ac1ad086d0af646a89a51cce0af2736c14d078d399e02d8e6713190af604c8095057a187a643c6bf0c910af64d682bd0eaa02640498579131239b44c284b908ae321a736c8d50b3626925bfc6c916fd0af602f8e79132a39d415e87a313410af646a89a5131a114422f87570eaa1d3c31086c90c8e225c46c87670b320d642be89731cda033c15e879103b20d3a73cc8d5134a26342288099012619446438595097a261273bc89711d22ae273ac451091139ce0a685c69ce311442424e6f88a22492736c095012601dc735c129024e02ac0804e6981b615f2733c5db0b2226226e3c4bd1b8e12fa732c6e308ee1ab4294845c9cc71ae434c4429954e10a2004c00906a5398613c86b29cb30cc419681771cb1397e180832d1cbb0fb41f780689cb70c0c31c8331065a198c332817709fe396615380689caf1eec45c4e55861a0c3c46b4e53883a09dc38f87990e9e1aba728c27707820b3c35743db8eee1dec36783db0f99393e3a983c3079205ec14c80689c9b0e441c980469c970b743b38b110e6139262b0855f11ad391e280817b00d133062aa8cc09c8b05a40a8497d92fa003c006801111ad390e31b863911ad390601180210c9938fe02c88af0dad38f63218da09c771d9c5758b8c9bc315646f08b7c92bf02cc4af4e3992e6003c008800d1119389e176835b067137f63ac8751069e0d4c0d080fe9bab12fc6ea84ba9bd702bc0714ddd82ee037a6e8c70313ed36de52c8d3d1439362e16d87da800f001c6e84cdb800e362a592c007164933560038ddc965f001c5974c99800e3352645c007191531960038c9880ff001c03f407d800e01f201bc007006d0c4600383108103001c0404039800e00e201dc007007530960038c248df3001c37c4c2b800e30aa36ec0070db930760038c1c8ddf001c37745e9800e17a256dc00715b501a6003806895af001c56b4abd800e2af2613c17b02de0f12565c35d1b6d249627f84849217165445a48fd89e6136a47cc29f05cd23de1b8831c8a1705b40a74191852e09ea030c36105da309c3b3402b8a160642014c79d1195009e23484651595009610d8cdb0ce1002e0038039006e0bac17682ef11ae21b43b08c008013389c1a840078052002c0048007004a23f40138387070a31944664027804e00960058009000e00ac1ac8371124a0dbc47b8025121638e445a836d11f237f434480608057002c00480071bd623346fb802a9c73002c00480071b0f163c46f402b9b0e00aa71bc59511bd361e003800b001223746c38e37119e172c5f74e378bde361a5a6cb4d160538d6082858c9c67066c07f4df58b962e02679c1370816064a58bc3cd05de2c5a4b7c233059a33ca013c96f11f9009601380250252186c6c3496f9bea25ba718c62d0c5e1ed2717c5c11c5b14ac3564e2b8e3a18243cc4e298e761e62713c2cb046538961c680fe9c471c0c710c2dd07c230ba70bcb2110a53796381873098cb385c4464c3598ca1d9a496c80d04490ade15b82ad0869245e2a68848805737ac4924029925a001c00580090f3a1e8c46780190016002400380290d761b246f288c90c6a245a014c00b0012001c6f588cd1c421d9c4698b21005623f46fa8027005230d41994e21805623f46fa835912dd387e2e6877a99630f746584e1d883a0f0270dc0c30fad386613b83c89aab20140fa4be997d2214a679c2c50d5d304e167842c8057001c005800911be37ac0154b8784ee10741e4491b84fa0f1a015c02b1216002c00480070b222332480c2ed06b6103c079833a83d707ac679484f86b6101c5c3402b8016002400385651aaa233c6c385db109e153c6098d870b9600aa083c197020100ae480835b05da2fbc492875507c22e0447388eb10721f943e1891b12020bb41ad802b0016002400380290cca19dc33f80191112220c16e821d087a041c19e4e178b32237a70ac2c90791384e364877e9c230b1413e4d3f87ce34fa6fec6871bf9383e35b8bd89bfb00ac0128dfc9c1b15642c0484b8f72212a705c5d50eed144e2898e0988861322703c6b70efd3816561833c9c07182c2e04e0191422de2598c21d06d6))) (q (q (ReplayFast.packedGroup 6 0x314c36486cf0ba6295c3e887d50f721f34402880f104e1ffc79b84050812102c3ec85050e0e127c79c823b05ba32b421e852f0a6606c4518810308fe011c25c4f398376275c0fa822d16060d3c1c189ee9e6f10d416a82dd0e5a089413386710e920e9277ec4071df93cd613a800e9e67097c0ef482b86e220ac5c24f238eb207fc1fb83329e3b18ac5544c958c563c32648c22d0d25323e64883f707f2323a648c759066613ec2b98b250f0d04260848a6289f71d6406e833282131e8c64a8a571e46236c3e188d11586236459488d3167e2c84790855d0ab6237c2ac87590ea21d5452e8a631e5629840848f1d0d6e1de43bb83cb0b963cd479b80650dc613ec79982731e720f0c0a88c91010a1c943cc4f398aba156c46f87590ab23ccc139841f001e181455b89ef0666036c0dc861e9e6f01a437e827903be0f041e38289042e10140b58a070666389c4f74f3580c609b4799c3c1078e107c0a84f1d8eb215642ae855b11be3c8479188d316422cfc46c8b2911b61f0c64a8a5714ba298c7958a6102121d5433384810aea3ccc52d86bb18a62adc1e58f1c9e6709e43578d9f0e3a136a084ca55131624340f081fd0406275c4f78d3f156e0b741f08b810d9e091421a843d0646174c3dc818502121ffc0d84f318eaa199c24085711e5f1e1c796c3f507e601a25a9c75516a5323e3aa8069164a323a64acc9514c530560428c14992b32543ce8a60992b325479188d31642224c2ae85590eb21e8c52e86c90ef21ddc1e585cb078e0f040ce815102d62ae44f7833303c2193422f8582992b3c8c2ae855b11be097c13c8a631e5629843d18a5b0d7e189446988a719293cae3ce8a629e530cb45e783329e4f29743818a589e4b18945c786bf11493c8e3b38f219e420d9c5034f219e420dc44f74f2186b215742ad88df0eb21d4479083531bfa036c7888f1e9e4308b478fc37b13ad3c7619989ee9e370544034819d07e63c6613683c09e2f0d641988c9c9e2b1c5438b800c9c8f033c2be405b80b6391a726c05b1c99393e02d8e4e9cb3016c72c4e5f80b6397a72dc05b1cb5001e02d800699b7016c66d4b2580b62c9266ac05b19a92cbe02d8b2e9917016c6454c6580b63192007c05b001d003602d800c8023016c0084c2580b6309237cc05b0df130ae02d8c2a8dbb016c36e46ef80b61bba2f4c05b0bd1011e02d80468093016c024406980b601a256bc05b15ad2af602d8abc9e27016c2f385e300d13c463ac855b0aba0cc40fd80369e1f036c0b981751bae1d642be4f0d85de0dc45544efb870a036c77d4c878c4a321a785c36f1b1d3c2631b863911993c1e15283329a03016c0088d009e0b016c1048daf0cca13fc72c4f038b22298a780c3670ecd2e465808ac317221d2419e4eff8e9e1d447764efd86ce326c3b34e5d80b6397277dcdd7066221d6151817b0801087e15382a506690306438887310ea1f643e7821f01821ed277cc40719353bde02d8abd0d5d340e02d80111a05318e0b78ec0913310741e082c90f3120ce0d28c62903b0d7410e862303de192c4488899158620744198339047e10bc18d4ef580b617b42f880689de71acc35682c904f53bc602d800f001a00444364eef8d5a1ac431e82c704f53bb602d847f19ea198433289430a020a9403447d780b6134c03485e10282170a098c7cf0f62030409887d69dd70c3c186888e9dd3005407f4ec183363b02773c17103713b9635d89f69dc706940ce85c29dc305141e34edf84e21aba76ec3d11c3d3b6e5eb8e829db30f8c16d84348eff236c3e188d316420f9474e877e9daf07cc692c7b7100d326e46d87c311a22b0c46987f716420f4417a8b2b1d060f6464d83a7074a13bc0ac86bb0f9a0adc0e28d248277011425c40a5814a04ea76ac25f0d353b4e15183c09da307241334ecf89222da2766c9e905ea279a765c4f509b93b261ad8b929d8f378c3bb4ec58b9217040b7814e9d87289c3648a209d8302c40a74ebf80b6003466d4ebd8c46191a6e8c9f91ba227d2675cceb17a93aee117834e9d7305dc2014eb787160f240ea82329d6b0b3c3924e6f80b6003c008800d119d3996160825a9cc7011412d4c99859a2e8602d8c98899b18ec26646c38d862e82391c05b02d601a2390c721010e1c8a0f6c09103d9009e01080269ba700cc6e94cb7806232da266c4cd1cc937ee1ba8dfa927b114449e4e618c4a398a58bc36d162d32c61b68cb0991314ac644402b812200aa6cfc63d1cc136762218d9c85130c1c6cf41cb8512072a673c2c519cd195632a8e6e8323073c0c84eb38976146c25f4eb180b6003c0068011111138ce0588e329687016c5a14c99801e3262757c3070ec21d6a756c75f071a2412755c1e108be19a2754c40508693a9e1f08bd386b62f4a752c30d0eb53a8e3b0830708360d3a750c01301bd3a7e17f8c1d1cf6004c0044e6787ae24e2487c3d1121d395e06d8bf9871e0cc25efc3e117bd2ebe1eb8778851b0a3c146823e97330c1c5b0420f839e083a425c3f10f0d0fae42583ea971709e43574b7981b60cca572c89716f126b6116834e9353101c5cc49a5871e036c63449a18d922b2a4cec689097d26662388578932b0bb419e498d8c5206f432449899cae1c424c0cb8b044925ce449864691870bb44614957967e0c8a15ec7c9008502663118670812b) (ReplayFast.packedGroup 6 0x19ec1a34f4d9f8e092c00b8f4d0d0612142798fda972329044f28a8f153629f45318a87142e272c2488c7b043a03b41b48b9111213d362ff824b1f8e37841d987870f4605141df8559002e004c2e084cf09ae121403486871e9a07fc7e8cc0b1f6d3f265758c7c9f8f17fc1258fc70cf21cec7e84fc78bfe005c12583ff0e763f227dbca9b1532279453e8c851bf627fa125c30d010e092c7e38de10ab20efc7e986390cba19fc7db875a9e570e447954fe787220cb240eca7b150a278c50a89fd05da20724d0c9e514fa2a1c4ff89a1142d3f767ee8a629fcb28fc530859713913f8e540849114753f766e78a409f6f1d7c655c23703bd302e6058caa868f077c11b83470eb5092e125830d010a3f4c31c865d1f8e378423f83bf03be32447db4fc78bfe092c7ee84ab095e3f1c7f0cd9f0e4214b27eec24b002e120c7e884f31b3e1c827e9c24b002e3f4c6f08fdd099e16f47e384849fbf18946fd4fdd9fa63f6e2ac8fd98bfe17027e9c5ff04960ffc00b8d9f0e423f227e0c32d06660e3c0704e7194ae29745c68a5a84970c340438017083618247e9824b0eba39c431c867d0cba19fc3ad82370ab2077c24183bf09e61712738c6091fa6092c3ae830d00263f046f08559077e0ecc0a285c10eb6133c0e98e710d123d327e0c0170c1212241ff84f91f823f227e9cf45099e3cba7a2c5c507661e1a125c30d1e8a18e432e8fd31bc211fc24083bf0766051434981df00d2092c1544fd39fa63d127ebc9ef13f63f562ca89ea9fa7197431c860908360c3404384050f1e1e2c3ad85451fa212ac257868108fa187c29682370352135c0ef83b104da01a40b881b706663f4c7ea8a97142a2a144f1837105da2b1a7eacfd514262a0c54589e115220bb45e14fd599421d9c46d87c31ef93f4e4d889ef0b3227ea7e8c017090613cc27c849b0a593d163048f45076617146f083fe9f9b3f344fd4f458c12005c3c78f451f9317042ac8489090e13e4255852c9e8b1e2c304841b061a0214202845f099e135c28c83ff1bc215646b283bf0eb6187c773872301b6074c0d482a905a63f247e68f451f9f2a4c5468a7b06e238ea7a2c94b0c423f3c44b8dad14163d141b8843a9f9f23a455b4fcd93ce27e44fb89f31f970d9c71d4fc993f62a0c5458a7915222a5c1f0870311753f1e267830d002e004c7e285c3077e0ecc0a287870f561da433e86890eb6074c7a64fc58ab2122433e8f2f0f553f0e30181990c3d3f061678f770c3e06643c7800f0e42135c6cf4fbf86b20d841a9897c9f7b05140bb83c682eb018c0ba81790022003401a8ebf024238e42cf8ef511b93eee55983389dc339747704fb98342066c1e44fb7859610b27dac19b016204027d9ca850b9a299a7d8c12918d6012a7d7ce0101313a062af8e809f5b1a6c7d3c8a711393e9610d8f798e1a19c2675c00f1ef1273e3158cea8ae315646f08c090b8d03de3cc87010f3a1e8c50a8a110ae23ea45028a07154216644d981b51f4a03dc46b84711f5903de06780f7034e04840a380451402273c1e882dd0afe22ec23f8a0a9f4b3ea45028a111f4e3e927d6c5790afe172c06d89e71f462e027d4c591140d3e967d285cb1f521b245058cf515413eae1b88bd715713ea63ad857d05d60c3418180bb1402279c1b88e669f4f020c042863d0e493e963ad830d060628044f38bed1f470dc45eb45718f4628443ce8a150106021450385990b222a844d98a05036a156c2ae88d71f46187c2e585711dea15cc7d28be71416080466887249f4b0d641bd8c69139d3e8e2ad855d11ae15640da87550f4628443ce8a150e02021429786170a7e136c7d280d91f4601a27d2c52f0b0611fc2588a0b02521b241ac8db29f47284438080db13ce0dc47d0826f0d661adc6d94fa1810602143924f9f85fa1f127cec75706613e6e1028334932304cc4c84f9986f632ca7cbc0f9073501d60c280749f2b108c30387989f271aec7104f9181f60e6a7c7caad0d7236aa419c19f060e0f24419829904f93e361eb8baf1adf35bc1d34f8b861201f27c4c3d718a53e1e210842300213e162bf894301bd3e0e117834c9f03183c2bc4f7f884603f41ab4f7d87c210da7bdcf77034a14ac1678f79801a00444654f778a560694167800e9eeb3afc1a94f73900a1f427b8c4d91de53dbe16e8c2e9edb0044006800f11bd37c646c86bb1be13dae59583a719bb172c66e4f6984b6096414e82e69ecf0bfc1c18eba9ecb01a424085789ec7150c30f4f619dea15f27afc20306613d765918b2a9eb710841a74f59841639643334f57809604927aac41b0f311f5e30187d69ea70c1418188ca9ea3164452b4f4f8b9a16b27a6c087010a01a40a884d71e960ba437b82a89e971d0c39f82a89e8f3d1c2e14f498ab22df47a3c5c1028a134c0344f4585da0f841ad8855105a0c7405d885316421f0c5c085cb0e9a15142b4857d148d1f7641c87e50c5a1f727a1c55f0ac222225a0c43516820c6a7a0c68907161dc279fc38305fe396279ec37d06ce26ca79dcdfd045a00e279cc1b5084603ec0d34f3783fa1992795c1fb065936de5038db713ad3c8610186668213298c7958a610ab229540848a1d0aba156c46f81bb1316253448687590ea20f4479087a314ba3bf45038a590ece234c46c88db16422cfc3fb88c111421f0c3bc877b07b2)) (q (ReplayFast.packedGroup 6 0x5a42418d3106661a04090839a95971d6c2e185c1016a4172342cc790ab233dc04a8571029a41742e083b30f0e0ef40a283bf2042117c82c9061085a0b0403f847108ea01a415490270d0a1a3c1028aca8d0b1a141088dd9172141862ac85c1083a41143ca801110ad416620b841b20b14176604844d0101416e17f8330a0af3b3c543503f972e359281ecb970af9400e05880fe9ffb252c5448a2714ee40bc6434cf798f215c40ce8b9719ed31e663c87a520060ffc63c8f450f22294c7a28791206d31e67fe900307fe3ffc04a8c7920ae416c82e903d207e417e2ff8010a07f117c81f8486a07b31e482b83070ebe417c2af903ca0bf18fc5d8856111952ec63af8bb0a0bb0ffc57185c10abe232a82dc09520063ff482b83ff0d06121c2af84510b8e0ef480b505798f20ffc7ff905720b317fc675505795c617042af904120ab2374829c8cd20a316447b64c7987fe3ffc22f841b208a25f4008800d1cde121c46e88c9110a1afc7b68c7911222c042c88d010d061a2400c8d031d62413e10e8ad49ffb400c1ff8095083a0b1c1608417206a171c0a683b3028a0ef403f87871ff9401e1b8835b14253ff6228845f200e11bc0348ffd055141365478a95204a298c5438a4111222c045bd5007a02e401c54c904ba08e41261b38a04a08f16442cd8a30a00f401c81250178ed21d6a801c095202e0ffc7ff842b07fe411449a9002a08b18242e090418abe158404049358022003449a8488a02f0ffc04a90350b8e170480b879101060d54820875f179a410e2858786a0830ffc04a90350b821e44806503794c6164454c4b8d94fa2a3c5c68a94a02f0ffc04a90350b8e170481b9016a07f1a248004b97815a2e5a80bc3ff206a171c2e086010106405c3d58689201d40f6228875aa0770bd481cc547178540de041901708be1a1c34187911f9140d62af856100fd40ce4a58778a0632a6c6429025205f2aac741502d94a21644530502598fa2a6a80bc4870916005449a4e77895e13e42454de19ea2291a696c5911495254e03280670801092e255844b090d025612580952042003c6968e771bc2254a73bc6390cba405a4a9cd2d04960254810800f083a15c41d987870ab2105c22f902512a62b2e56586851cee2a6a815c3e113e539de53e89ff152a39dc63e4acb903a29f44ff8a1713ca2a1c6428acaa05307fc15449538ede1da44a950259a5a02542b883b30f0e156412581452042003c20b841d05820b1c22f8a99204a39a481490010d1611ec03481f9055140a681386871fa1409e80f8a98a04b2a6c79e900718f934b61258095204234b40075023947a297c2cb89c6a04306940ce8b7ca03f29042ca8a62a033252c80c8a7a9a5b34b46f0c63d202534b604180950ab2004c6f08570812b092c00b8d2d012a18e432e9005202e003c0a581a50b8a3024269827909061abc33c8726a02f0c34165901584e6077a802c41d083e003a04acd2d061a092c00b845f09120ffc24380671b3e40140d2800f168609cc20e8417202a1a2434190011096405c04a5019951a1ae45495015834a003c20b841d04e62d0c6cf830d202a212c80b81df042a1a1c80c501d94be164c4e3501b9e7a1d9a80ccfcb1531405e3aa87870766171a80acd9f153240543438fcb94fa2a3c54a8fcb142d40566cf8fc995322a6c7e48fc2a00b367c1868f450b8a17040a583bf0eaa003c5a1841d082e077c7fec1e11ffa1a24341900193ca2a6c5438a8f152a285c63e821d11222c0456a4ffda0121a1c3d54fc380ee2792696c01700263f0c3aa865109120ffc0328d2d0b813f0e1259001095e401432e86810cfa3ff460490131f86003a809c2cf058e1aba7fec4051ffa404c0d2800f16860b1c0ef82eb06060c2430089e5153227fc1ba89e5150e2a645638a16a02717140a0800f16860b1c0ef87590b8140161259001002e12241ff8fff00ca003c16786ad200a403434486830f4a403a808c3d118a5403e4f28a9b14fa2a1c5168a8f152a0b7438183d11175403654c900b9e06294a804cc0b14fa192c44b88d913ca01dc54c5007912e23643b38a98a00b004c0a790038c021712800c017090e120c31c865d00ca13cc7fecffd1fff06940ce85c49ffb004c0078b43029e0b1c2e3875903bd3fbe2118421001d37862be8b9782d6053a088c1110af90d1e5318a87172e2902125c347049602140098de1029e05ac67b4fdb85de2d7a773c9f513de27dc5bd89ea9ae71d6c0ef8761046d0d1e1258087010a005c1a386390cba3f6c26784d70a32148c69884830d0219e4215861f0f3a1e2c21283090eb615147fd8ee7192b35cc5258a1b149e292464a89ec9ae735cc7fe8fef0b2228a41e88ff69ffb2a5c5158a8d13fa2a1465082ef1e393b9e1968333070a3b9a7fdc3cb1ff2292c5268a4913aa3fd45284ff99ae63fdc2c889d714c229647fa8a5a9fef2a0c4f08a8b152e3fd616e87030d7630ba6b9cd7315213fce092812702e203927f8c62b0ce13fbe52f8a1d14b2296c64a89ee9fdb29342a38a5c9fd7292c3158a489fd32a5c5498a8d13c628545428b318e0618ac5984fdb849617fc0428017002617147e9c14f00ca05a42418fc7895e187a1a3c24b010a0ffc0098017091201940a783469e9b18242e243478bfe1712125c087061a092c7e38de10ab20efc7a686390cba) (q (ReplayFast.packedGroup 6 0x167c2c889ba9787177c27e8d310b96101422f85e1178602ec8388cf70a8a1d6464a8fe9213a0f44514509d9fd232541e58c1b153e34f43b388e711a61a9c43c856f149933de8298b9719ee1722838c0bb0b96101422f84210ec241c42a287590ac203940708385065a0f2c64ac7950ef6239c475887b0f8615bc5268a4f1f3227525e1c4fd0bc201a42e58405192a3fa485185450eb22f0c78b8767214223441e58ac3066636dc2c8909c978728a454589e11506284c54882f51785428e8298fe92146109280ed01d149d428e8298405010e0b1c1608c09055217241e583fd029e02d48508359066142863bd8d3d11cd3256210876120e215143ac8c94a13f27845488f9313f53fee1c2905a992b3fec1998c94a0e341c4843875aa13b40ec1eb8a1aa13714ac008509994f22a0c311903c960f09bc007863d160d34565158a15150a2a5c68a89e2a1232cac5104d3d90721efc3b38a2913c22a0c69e8a12a04302542ed9020a11f11341aa508786120c2c0405071a0a63024006835586aa1722829c085033a30242e4503d94f22a5c5bf8a90a0430254307809507fe17ac00a83550abe17226d6ca4b0b22296a3caca5114c2164454b46858eee239c44a902486ab05bc0ce814e812b025434283551b5a194432e9013207a11e42ac902108fe1e548299083010222d484686770e4e1abc1dd9016a0a71e548098ae31e922df4040827107661abc154873d0e4d1e562ac90530f2e1e5435783bb0eb5414e2ac8f4916fa09c41de86af0f262d8281ec6851b5a19448098355012a40f40d2908320a619f42398df6a0a740f40d283550d0a36b43289013210641c404a9067211e14ac00888b5210e423281ec6851b5a1944809865d06aa02547408ae3207a416482950719b5a19441aa868520e21e5c3ca908f0d5e16e41dd8b60a0e30d5420f86851b5a1944809865d012a3a04571903d20a7237404084d31a62414a7bdce5d066536b684c909120420d546d6907121061a1404a8f7b08e2232a7bdcd391ef6423a84cc6011b5941c6848855906aa1a1404a845f059e10741638417202641c48478757029a134c69c83c71c8e39742be80d300d20fcc84c86830d1220744d0c9a11529426654c909794c642562cc89ca9b5b42441aa8685012a3a04571888511960254342835515c63a0403f808120422df41d987871cde0ef47a4827108be106c4be8eb10c4642546d6889711b23c043d088cc9b5b36b432586c903c23d2c00c50958ab21abc849c7930eb542461aa8685012a0ffc7ff8e73207a41c484787970a56004424380811bee1a0c393508f8d5a1ac43aa83bf0b8d41c61678aa700fd40f62e085c50eaa0efc359435586aa41c481086850ca2404c81e842aa11b0034845503da07a41c2843c6770e4d41c634283550ca2404c04a9071034a32240088f450cfa069400680111bed41ee006907b1a0141c634283550ca2404c04a8e811e8a19f482c8df718e71584639800ca0b3067403e85610b853d168338f4509053bbe0b4861e86ab0d5404a86851dde408421580950d0a3bbc81ed02115971804214c559207a170a1aac0950d0a3bbc8108559059e0b1c160901315962a9c214874f0eae134c03f8e470afa2e5c06a8b7d0c020d5434482110f4a41c21aac5590afa02ac06a80bb059641643c383cb06aa0d4c840c359153241be51689ff0ece0bbc574505986aa02ac06a82c1058e0b2c1a9907104a20e6a777c3ff1ffe2b2c82c90410b8232242958e7500ce3bba82cc3ff126a00442e384890eaa3d160338ef295970b3c2938eee8d0b0254342865d20b22b2c83790870f0e0ecc1f983f5075e15c403484f308fa11dc7398f450b8e00e401b87910ea210b41a9876f2101421e04a86851596194484384790ab215c4842814d077a1d6c3ca88caa117020446685951ed9421e04a86850cba2b2c8379059210e19dc33f867d20ce39cc84588cb0abe00442ff9084a11739cc20d904512fa00447378eb11a06232400c9089a09e364e16e87030d76364a843c0950d0a1974565906f20b2421c841905f1bed421e57190850abe37da842cae320ba1702837c087058e0b0481a8c091ce6171c03f83b3028a11dc8375083801a148c7395081a0ce39cc83a507f860e157c23b875b0686397a739c5611ce5242e48588de9bef23346fb88dc9f1328a45458a9715223e244fd4bd1860a2f4241dc35d107540ee4fc89e913ce27dc4f689cd207627d283ec2ef1f1941ee2ff8011001a41e67b690778b22237283ac8df12162332823d04718b1419e279844d09052b2e82c86850ca2025456583550856021c81a8c0920ce1e1c2e3816d172e053c185901719924032839ca2913f60bbc1d35067a0b22b2c2158095206a0b0416386850cba419c23c848100fe15f4838c0d501a60ff4837c2a900d1419e565868520ce41b633e9068a0d72944530858f147d41a65298a410b1e298a833cacb2019376651286bb144d2e4654786bb15292b2e3428651012a2e442ac86011bb21d845654b918c022e42517ca43145e165c4dc5065943a418e2cc89b4a0c30f441d35059810a30247ff4bc185de2f025c8c095172237642af8561206a01f42124dd98b8617040ce8cf7981231e6043842497231a1432e8651012a108c3b08acb0eb2157c2b08039006a00dc82e83530b8a2e5c0a7806502da) (ReplayFast.packedGroup 6 0x31fc3558f151a360ffc352857d179e180c2e1816b015a3b040ca81270ec642c406f4f158d562a9c3488f1508f6431c2be4f1587fe346a355cc7f154e1aac38087171e2a1c540078d031d6234044be888506f63f9610e8fae8d572a9c34887a318fe0eec04a900d08f615f467384d71fca433431e86ab2156432c11a806905c20b4263fcaa70d22025463f847b0afa41fc39d90c78c06431a867c76721272bac586507f954e1a443d19093012a31fc2be8ce709ae11ec8678fe5219a0ff43a7863d0d5641fc1088f4b00d1433e38b8ceaa19b1abc7f28f35219a09ac8658e6ea19b01a413d80d300fd3f9606e80d500d233644654ce78b823f942e34c7f89120ffc03280670b82171c0cf8c7f17e63b040098f151de61ac43a78ce706ad432e0068d031de234044bc888507a2333a863c5c308521c8c05690c599b201f284dc889110621b446688d706ce426a860cb97066542ae03284890afa036406e80d3129e3b34444888310da233446b909b880e2b1a849c2ff06120c2c44788cf1106221443683d1199e233283fc065091215f406c80dd01a60e6c8294ecd98223b32553c45f0f462a9c2ac84870d0e1e9c7e4505f8eb21d441ab834f070a257a829c351069e00dc1188ebea07f17146d8814e954f1e9c55350098ae233247f2c19f172d2a9e3d18aa70d0e117c7e44cdb86b22ce2553caa70d0a336c2434d15937616544db4cdb8bfe3024301903f0b8d324e0068cdb17420d5a48ec367200e279a083c129123a041c0924c5994fa2a3c54d902515562e0a5deca0b141e324c6254aa78d0a246e2e0834307fd20ee69c848509fa17023cbc1ef13f91e4e2f285ea8c2300340a743bb94562a5c4f18a1506d6101c68a43438b8210a40428c08858342443bd8b831835025604a84fd0f2e0d0c3c980150abe11342288aa720a6246c32e84730cee19fc5d88bbd211e0b0421643499dce2f8485542c180962ec42e5840505820d241dd83cb076639741f9875b0b921db43088101024e3f943bd88e7113e20ec773491b812a176c3cb8793154e157c8298451089a0d0c04a84fd08be122c3418689002e157c5de891b176231648004d3d8bfe14b262ccbb107e610b41a483bd202d246e2f48069028a05ec48d9000977b157c863875d21891e4e04a84fd06861e4c328865d1a7920ee5438a41152a285c5318a8f13ca18ac248870305da20ea3c9c0950d0b13f42ed8488877f302c47388e9112a22ac3238a7514ee320453943bd860243021d7c6770d0612121a1c7930d0a19743cb855f154e414c228844d012a13f41df85e100d22ef41a187630eb60ef41d785c920be0d2616382c105510d0e226844b08a2157c829847308f2178400a8417060e41fc008875b0e422a6407285ff06860d24296861902462f0e64a8c58977b157c86385c9077a2f0a1dfc6850cba1e5c3c9844d012a13f42f080690c1e157c2e483bf07663d2a48dc417060e246a342c7970f262a9c8048bbd0d092a9e228844d0abe1acc8098aa7077e17240d2909a8d0b02542ef87970f26157c82980951cee4024228844b089a172c22f90190c1e424c3428a9aa07b29e454586252079424e2af85c9077a107400890930a5943265238a570b2229e2863c41d0c120042862c5c9077a1d6a804c0950bb64022856c2710d65402680485df0129402604a84fd09161e5c3c9844d089639dc862868708a2157c00a85cb08be42b42e485e1077e2b4480450b78a5a0042804c3bd07661d6c54c8763201242dc0f090a8a18b107420f80110c121c642964793812a176c3c94bf194fa2a545f88a9aa18719ec3438484a0a7069482950c1861a0842838ca8b147a2a0c5488a5f152e1a9c5f08b7a98db182438e8c6c9ef70c047bd4793812a17ac57d86790f2641c285fd01304e242f635786b32177135c39350b799421d9c4698b2114a616444f78b8114c142d650786bb142140865c090aa8f2702542f58afb0cf21a0425784ab0cba19443cb84fd083a0ba481085e100d209c41dd86af0d661e4c2d98b60a043106c20e82e9083e13f430085e10bbe01a41dd8bc30ac216cc810878f1fd214b4711900520f1408672e82a904da37da711ca8b13c22a0c54889fb19131aec71143bb87760ebc1544bc38f161d6a3cbc09509fa4084328865d1786404c6448d3d0f2d322600b8355191206940084797812a176c04a879720422bec33c9070960f16c4356852b0e4d1e5e5e190210ca2197404a84fd0f2e0d545838d3d8bb634c23cbc5b10f2e1ab2583cbc32042194404a84fd0b960d542f085db0bbe01a457d84b30d022c1c2b085b30d6609bc6fb4b0780d2404c20290b5160e42dc0d08199072e049c4a78d151a7a239c85c8c9514362fb44f650b994522fb44fd50b7a0261092583d01308461d84583875b210e0c2c82a50b5a15e10943c590b086ab157c1aa50b386d62b1a858c75b12d60c1403e50af8ec22eca1aac01509b20d525e1cbc3215b183c04a508f8bc201a27f1c6bb1fc537668568dd90eed41ee03f907a978702545e180150abe423a856cbed215727e435389f6a1530ccc196838501c1429e5278a5f214b163c51e4bc3812a176c5e150a38706416a773cee713f142865468a3f14c22a145bd8a92a13b2fcc2e44bc3a0421974328809509fa2bec69886810cf22f0c838c5df0f5533de0ef807e992b))))) (q (q (q (ReplayFast.packedGroup 6 0xe344af4fe98f42006a7aec2ff070e416c3ad81d3122536de38f800e962f1b2458b461186660cb41c980e086871d642e38d1b17e5006e30885df00362a6430883431b6e176c57d4db78b9611fc340902d18323d7488a4c199b06286a59cc21d18312a7e1e8887987c227a207bc3051199006e30884fd06861974328809508be176c57d84b3095612bc34086790036178403485db149e297c2a38a91152e28a42e5907b1fee2cac86e8c6d11ce21ec30d856f192a02ec09080fb1d7d006e27e85e100d221e42e585db205a1784300861b003603dc0d38fe90427239c6508b3881ef0eec0d388e70f7e406c3b38d6306b22a7c1b58e6b0ea603da0d3c77b0eee306c35d8b2b144d006e86e8c6d05d20aa4137896f003632843b388d11586069c1dd8c9b0b2236da0d3c7610f322f3c35487591f16427200dcfe9034e1e2400d85612162003200dc07d0035069e35687990b6e1d4c199832d126a0e640d380cd04253fa63b082ff17661584854487989fa178403482990796176c30085cb08be186c1fe90df221e21e485785c91fd23ed43bd88e70f7e406c3b3911786b2049a43cc5450ea21d643cc90090e4a41040ef8237186e3fec05d887911a644563b3911386f6358e6b189d690f321e4590856f0ef62942887c5cb0b66302485780851fd21dec47387bf20361d9c1ac8e6aa1bf31b435986af0b661e2485790df0eb518461a18611221e409a888ca190b2a2872887c47f2019360e2c88a1c868f28b45478a8713ca285c67282f5043a18ac1a387e29b030d3c08983569a2b34546c18d80a21b057c21e510b801a242a884cba11d7e0d32883c3851929441635d8730a2072a5454c8a8f150e27945988a16a2033fdc54850ff8ac23d8a87ec0b1006d3b9677289f89fef3fdc51483d1152d338e6718a2c868f22841a350f9834643e287dca2d15362e4474150f983361712672cce514a5423684688b49c5f135c71750f58ac237da79acf3519ed38b626b8e2ca1e70dc44ff50e985fe0e0c19650e59a22341a7a2d06709063d1435686b321d6019400990f5010a1c9a86fc75306060c14858807f0035435e7ec860321be170a7ecc4d71fb133de3578c9919ee1c9a840c5c30b8e1824604501d874a062c09e46118f3a18427fcc8011fa7207c7e34f638eb21d441ab8ba1210200e2565c79921961712308c6110c162b2c2ac85611ec612bc30f81b519293a4e16e8e9311b5325680e8c37992a30da7e3c3ab074e0ad41334f638906419c03284f921ed380e354826f0b8a05040344acb8c22182c2e18e0309e60d0c5658195010a3f1c23f8f629f8f3f1c8334acb8c16021404a8e290ea2380c2e184f318121c4c63f4611959618420a1c00d028643740344213a1ca006e680800f1de239bc4be80190036084c77e4c978f260f446298c969b6f287450384071b6d18461a1865d0ca2025430086110ea21d642b087991c5240247e985c520ce14943408c991a06003c75f8ef11d6239bc1ab83d10032218472446118c020d0c32e86510b82170c8338b97096612bc34086790c3e05a40dc8ec117e604943ad83590ec218447f4839706660f2c86b87671ff2326e4c389091436293450286ab1935435e7fb8a90a1031d643a8823106ad40263ac8c8d206918463288abb201211f42e1878921561abc840806921ba1842840c063028601fc13d507b945227845418a911b6a284a804d0671e8a43ac0074f838c1241ea723cf7303e51e4e2038a108d57101c502434386861e4c35585610ab239dc1ff848900ca43dc7234ef785ba276a723c3430d5615641ff87930ac21224032814f21ae17125e6c2f514252ba617a88488d570d0c3c986ab1a3634e425786031b62170a48dc0f11ba51aae1a187930d56025448d90e9179a1e1c21483cb0bfe359405d8ce702ee134c69c8069000e12cc14f82a305321a347c190ab1dee24d43a787571cf22a647668ae91c8e3cf48374f839932420412a4bcda1d20d0c3c98489090e0ffc03284b30b82171c6738ec10c2a048484b901c95d3235c4478beb06ce2ba249ac0ab006d246e1a187930d56025448d86010bfe30242e39009091224d403280670d1a053c7608787179a1d8c1fd83831f050d0e1a190f30eaa15642b085eb091239dc1ff806500ce1ab43598ef321ea43de301903ea1eb053c79a852b0b8943ce35590e90f5543c64d990ef93de43b62cc89b0a1d71ab416486b293670d841bb89b2a1d31a14300883b0b82170c25783ff0c3e06542144bf194fa32a45f8426b84d601fc11581dea1cf28444fc836106392ff60068bfca1cb1c7c871d0ab00fd2ff67378eb1001e22145fe8018a1c307e40ef50df81061c9c63f50dd8e3e09ac35750db829201f27c5c30b1f1543663648bae86870d0c2ac85610bd6122473b83ff00ca40fc86bc6012019324e8018c9295572aac5d75003845e0d3c1ab8389200543563cc90cb0b810d0e3558342a1a7081419650d1a00e3f321a1c7ab0d0a0d0c2f583ff219b18042e050cb8a4a3022863c603154f17fc0074343868615c42be860b172d1aae3d38aa70d561d542ac83ff12cd43161eb83aaa15718f479a86ae8d571a14355507f8c7a09bc35946ab8d56430c34384f3090e3e5e673857c9e2b346c2698c7f0c062df263fc141029243140344bcf86ae0d3c7cb80368d571e8c55386910966) (ReplayFast.packedGroup 6 0xd0c04a8acb0f421c8462345bb8eb21d541e181d70b763f8480a4c478eb21d548648d3d202a100c0eb48a58d7622946294acb8ac21d643a88545111e00e445a80371e86237c00c88c906ae124472482ed139d093e56587a700362b2c3c38559188e0ffc2b08755049e1ab435990f70f1a3572127cc470d1a006c2ac824b07fe39dc2b087590ea20d0c04a845f1cfe3f8c39090c91a7a354c0078097049e428612482d09fc71e745654e7f919a223c01c803700fe2214040807d003223247df8e3a9597025400d8c471596156424480670686121c343821500ca092c1ff8e771cfe3f8a3cbc79713c53f8e2ac90f49597156462384870966092c1ff8e770ac21d541a1801b012a1a3456588cb21ee1c848648d3d19d6354c139822b1f93093c1684acb8ab20ffc2b091230ea21564244806700ca117c5658fad181615147e48d53010e18247f18a9714f227ec54583e117353f8e30f81b908060b9c0eb825506b20e243b38fcd11a63f3c449884905da2ef27e4c759012e100c1e04fad8ac21d643a88545119a223c01c803700fe02047a1800b11923efc78e4df79f8a2a526aec3b90b89311e32e85610ab2311c6fb8d5d1b0f23746c388b49abb006c2ac9067090613e4033806509360d0c04a8d5d1cff100c86487590eaa075c80a873b1a7935762ac90670036367c8648343090613e4033806509361d6404a86931aa634f438084031fae0f0412f8d5d152e28f452f8a8315222a2c3158b7b0d763eb26aecbeb11a6236459088a7114242846ae8fc90c5639fc34d86bb14b93f265408fc587c2314a73fc62b0cde3f8c34d4df78ab2311c24184f90936419c32e85610eaa006c3d3879d21921a4c87b87211a7a41d46a9c7590eaa354a623c559003611f479785611bee19e423e8681095e19743288343003602546238fc50035311e3ac87510c02187c3cc81a90e02311c6cf85c5028a01a413683c103be0f2c10b87951c4632843b388d311b2236c59088a10f8639fc6298ff1150139fe5448e7f13b9311e3ac90cb0b7e2bee13c83c88687006c04a830106862bec27e85771e2639746238f7a95f70d0c57d8d6501aa037404a87a10ab2006c895845f1f9234e4465884b1b3e1ea48264fc9860211ec7e4512b8602194432e84810eb61db472f4b3189023dea57dc343003602542ac857d166203547348afb225634e434880491076346c2ff9075060207ec007827304560b8c1e0832704a944ae2ac857d15f6035406e830108f61e8c7e4ce5d00d20f0413688ca95f72cc406a80dd0ab20c04345847b15f52cc606a80dd0ab20c042408afb9cba01a41e0827104da42142f5c60111950d0e00d8095068613f42f58afb1cba19f433c8bdd029a2cc26a9c00f045640521a1c01b012a0d0c6a984871cee092c7e486830d1244aa896c70317552b2e0a5860b159544ae739884b06021e8486488cb1b3e1c8469e8ceb04e644a61e091278796446a892cb2120652e6e5cd8c7aa0ab003c11890149f93117c00d80950686212c7398d5320aa121c34391230f463f22891cd9f1bed415600d80950686354c24384b30912019c032824b1cee117c3469055201943260a586030b894156739884b0c0217042e2861f0eaa1d440a587990372415486481fb206a411439250c9981640641c787010eaa40241738255042e432432388911602026454191219492164452c505598da43ac6cf90549aa7006c04a83431ce60c04328865d1aa619dc33f8d3100ca18441e58e7310961e8487b911aa23f40d413e511d91ce227c56a511b95362a1c54a89e5151e2e4488cc7031edd405680a800e9aa7354c33c87a3204d443e51b859514b1354e00d884b1aa61eaa87bcd9f0102437e35690eb0e4d354e00d8095068639cc598848300ca13e40338095068639cc349865d06023f041e5884b0ca218042e085c50c3e1d440a583b903721e64359838f17f2402408c810f05ce39e412a82171fd235746a9903f152e4376528859b147d42762ca8a5ca07f314c473889f0f7e2b547808a829abb35745454fe99542284a598c65d06021a0423e8e5d1ef60f045ee81450e4642a4138826d119a220c464888900322cc446b4343860213cc1ff8e5d0cba0f045ee8f7b029a1c8c138826d20b9006e00d87a506853e5e87c80fe99cf15647cb434380360d0c6b283470d0a15647f4868319cd3fa61a18d65068e1a142ac8fe919cf34e46734fe99fd20d1c00d8689207e427286bc9350011427653e8a2d15362a1c54a8b1793ca2c5c4ff503f80360d0c6b280d50ab20d1c342847b1fd21da467090d71fb225ac03f8cea8687006c1a384870d06122403283ff0bd63fa404a845f207e1d7c3b7834306a243e476085c50b8e17fc2b09052a07f29f45168a9b150e2a5450b86230d920bd46728d60868f0d1c3d2801a90c328b45438a9513ca218450b4347803619fc33b8fe9068e40e2670c55919ce15c46048085172d0d1e00d8fe90ca20d1c2ac8ce0a0733d1454d4ce18ebe33843ad4a7f941e29fc43089dc979343ac7178bc89e8b28b45438a9513ca36d450b4347803619f433b865d0ca23fa404a8d3115f63d141a34ff7950a2a4c4f18a8d14c2294481c8a14868f13e433e906715f6194403283430cfa19fc7fb875b0ebe0d1a7fbc3430cee1c8433e867f0ac2126c69e8347207e43dc3a890531ec6)) (q (ReplayFast.packedGroup 6 0x223c389849b012a006c447824b0686148c2de84f907fe15f41da81771b761d6a24dc0950036223c06f824b0686194433e8e2f15f6419c1da85bd07922d841388dbb02ee2cba1dec22b01be092c00d86770d0634e42e383b90e761ac2115c0df0496006c04a8c3d04560ef45718f4700fe02041388b5d0f421c9a1dec0df0f42025400d8c3d116a1c4a115c095003630f406f879f01be19dc00d86831a7239cc040807f0496346c67540df81be092c00d8095077a223c115849b192213e473985c700fe02041dc86b10f1a1c9a24dc0950036037c1de888f093613e42f5449b81be092c717822b012a006c1de888f191908ae04a801b01be0ef4447824b180e126c86184f31ce6171c1dc822b0d61126e60380950036037c1de888f0b76092c1a1849a911f367c2de8aca89370f2c24d874f0eae13e473988cd111e00e401b8883110a0d5c0f7806111ad13e63ab85bd17e9126e22f8afb07fe126c57d85bd09f20f2413b86a9188e3c548414c07877a037c00d8095187a301c86184f30bd530f61868c3c980f16ec1de80df00360d0c04a845f180e126e24d8c46980f117c38985bd07860c3c62345bb877a037c125801b012a194432e8e2f0b7619ec6038c9195f613cc300873d95f616f45658e2f076a0f24138827700d205dc465873d21050ed618783b500fe39f2603cc07191b1804572d0df116b16f427c83c28b77197432883bd01be006c04a8ae50b7619e445a8c07861a09e40eb81de916b180438985bd07860f14187827700fa422c45a47139ce6232a2ddc0df15ca092c3288e2f0cba0ef400d80950d2611fc38990df0b7a0f0c56587530b752b9632883bd01be092c00d809515ca19e43008afb09e616f48338acb09f22bec2de83c904e2301c0344afb8b8e0ee43594ae58cba19441de80df0496006c04a869308fe11f47968e2f0e261eaa565c30d15f51cf60d180b88e27182c24d8f83061a323224dc60b061e05345c39082877b037c125801b0686025422f8ae30b82170c7a3849b09e6135c0a582710e260ef48618ae507820c3477588cd00fe2b2c39e4ae584e2052c5718aed05462b9467b863d11952b960a58e531a0225e41b8873d95ca2ff21dec7130686037c00d824b1e8e09c42e1814b0b82135c04a845f0d1a32441e08b5d077a1cf41544c9195c62bb41518c470c7a32366328c8d001d311e466888f110a22244418cbf03de424a389c0df0036092c7a3827115c60254328865d0e261a0462383c1061a41d2623c5c109ae170c0a58f4704e21abc64c8ae315da09ac870908c8e27006c06f824b1e8e09c432886af0cba1c4c154873d05860ba2389c0df0036092c2e084d70b86052c7a382710ca21abc64c865d15c62bb45b0824f0e2619e43c48cf68e271944357869304571c4c46540df81be1e9c125801b0456332c68d8c47061a025455380df1922430c03383430036092c1158ccb0b8e33360a28402973729f45478b9b153532466668c9106863f42115c0df199a006c623830d1922302c1258343012a20ec724868704da0f041f98fb681bf3244666801b188e092c1a1809501be332c68d8fcf0f0e025400d83431922311c666824b01be332c68d85c70e421a3418683b91aba1d3c2ff800f0ec608ac7e490549abb006c1258095068632446238ccd01be332c2e381450d16346c7e783f300d211ec1dc84b30e421a341868d5c9fc308b41a7825103bd357600985ff001e324c1158fb505a2094c6ae4fcf861a117c54d8fcf20660f2c553c3c104e62a9a7e7c8e7112a31f206fc68d061a117c2e085c31c920ffc0a2826d07820f2c1f9829f1532037c3a790e1045a3f348688d5281bf2a6434681f90d1612cc22f80130eb615f40ec80df04aa36041ac8d531f9933363d1801b0496311c6488343012a1a343008ccc9e871d846494e7f95162a5c5cd8a789aa7406461a8fce999b0c3422f85c121aa3924260874f0ec209b40fc824f0782085c1e583f320323f346a98fcf077f0efc8194c918ca219746238c910cf6333473bc679204d36365298d878b3e272a6b9ca5b0b2a28e2666c01b0496180418685c11c92302413680871ae5324600d824b0ca2311c186875b0cba0d0c04a8ccd19221e1c1f98e490bfe180c82a876299231944186875b0cba361c3408d8d1c92332c68d8c910bfe4052648cc910ec539262e085c309e605140344d8d861a09b412783c1042e32441e58d53123a1d9c54a88d9114236326a9cd53142537de4ff8a8f1bee2a6a6c3c651061a1974349847f08fa361c66585c7028a01a413691289b0f1a4c259830d0eb6004c2e085c3181205140438069049e08dc1a583451abb3fcc64a4ccd8036092c6238343012a433484081450ca20c343ad87610cba13cc6048069010e09b41278d730782085c34083cb07e6419c7f48d53123a1d9c46988d9167e228477382ed1999354e5458a91207e2a5a623c24b0036421466585eb9ce617aa565c03700720d641b0834d11ad16ee3ad84f9861e232a243c48700d1126e125801b1e8e121e1f98786849f09b40ef424b849e1e9427c85610936156412784870d06232c244806706861a2410a806504960ffc73b801b012a432420185ba89f31e84127449b8ab2093c2b0801b0cfa419c24d8d9f1b0d126e12787a50eaa093c2ac865d1a6213e403380650cfa126c83386770036) (ReplayFast.packedGroup 6 0xf1c163827c85d31ed441142e19e121d6c333855f0406233216fc2a308050a0615183c4812b157c008814b0b91006e00d85df012a1e84140409585be025400d84fd0912157c00a848b09660ffc1db85cb08be17242f0828105c23b040a781950f461e5484c8c191656239c3df8767222e3252170c01b09fa0b7c04a84890abe0a042f0806907fe005473a85cb08be42b43d1868d00d20b8472e820506910b867578795207a3f3486883e11aa50a0600d84fd05be0254244855f076e17841ff85c9002a39d42e5845f0502053c0428c5912ce437a140c01b09fa0b7c04a85e100d20ffc73a85cb08be42b462c421187c227ea04ac01b0bbe02543d0801b09fa0edc16f865d04220d1c2af844d012a1a0c33f8017002a19442e4816f1d82053c03480850106437c119828105d20aa41e583fd160a218204ac01b0bbe08441a38473089a157c00a82df076e006c2e580950b9204ac0b7814f010a020c170834309062b4412f8795214e306425583d116561d8447085bb10820bac1d544ab98322cac1a28aa089071c943cc876120e21e547f481a7068b2c8c78043438f460b86108834708e6409a108c3450f420842159c7590b6a36e2108c2110bbe006a109c7d500b2209c456886f05661b64264869e84230d14170865105be0edc00d84fd012a120c25584af08e61a041a1821318da394c2f08069215a16dc1088db9061e1c6a241c2e10cba194416f83b7003613f42e5906709061a4c00a855f0b9205bc03490ad0a7a39741a4c3011f810d16170865d0ca20b7c1db801b09fa02541a2867f0cfa34c483380150abe112c5d885c902de052c03490ad0a5a177c0b780691f6a0d22296ce5d060218421a4c721002e08d400a85cb01ca1864296801104d20b4414f83c105d60d247fb46198096172c30c8121069229442798a6086930d241f0911a868b006c2ef82df076e006c27e8095068a01a40a2817b184e0f0c3ac830d061e172482e84d909ae09dc38dc07d0e350d1604a801b0ca20b841a28473076a0d0c34082df0427172c10987948e37340433bc00f20f1084e711821320410d1616f801b09fa018c17086510b96419c24190ad002a157c1a2853da14e1e547eb8fa320410b8616f83b7003613f404a86770cf619e429e9067090638a400b844b0ec2393c3b1823502de052c00880690e360b84633453d8cba0b7c1db801b09fa19e48338483002a157c22585c902de052c03483450a7a0fcc3a0873b0e863d2a1a2c65d1cba0c0485483448a7b0b7c328867920ce006c27e83b70906157c2e4816f00d242b433d865d0b961e5429e8701111e1d1454185911491223e52f8ca1111d1d163a288a111b232fc8528a4e911f297c5f789ee8e8b1d145b28d5b14791d166968a8a8a7b006c27e83b70abe17240b780690296112c2e587450a7a004413482a907961dec47387bf197e2a6229ec53d1a791d163a282e1216d207610283308f3f0a7c16847638e321d0429643b5a15a09c42db84d7042236e41da83c48e8709a485b46918b9208446dc830f20b91a0e33b8683091517ae14c86b28a1727545258a471f1e27b227cca1913a628dc59c8a02876f183c00d42df8bb6006a108c30d04da0f2200dc01b002a157c226845104220edc16f85c0876f1e1c2e38d1b202e0edc28542df84221e8416f44779756278a16fc2df08ee006a049c75f01250efe2ff860300210ef6180875a875f293452e859313890b7e00d855f089a346c2ff801108a2037c04a82110f42171c0a284f905be0ebc3449068875f157c3d0845108be0efc5d8900085bf117c23c847108ea01a434782df0e420ef41d744f98f520842279c58f0b2626da108c01b089a157c10885c0890f142c8604211803611342af80150422121c2e38d1b2085121e300801b042211de226845101be11dc22f9031145911de23c83bf88e641a2108c01b089a157c2e3814504220efc23b846f0d161e9c1084477803611342af85c7028a121c10843bf88ee121a108c6010422006c1df868b08e240321dfc01b089a114406f82110e42157c2e381451a36025423984770d2617fc034801105be0ebc13482d1076e08bc1a2c7630b75084600d844d08a2037c2af8d1b0b8e051404a8211076e0ee41a2845f077b0f2c5cd434b845e0b421a2c7430e76157c00b801508e611e433d84770b7617fc72e801101ca0b4411a834506963d5c64a4211812a117c1de821106020f0454c9025112e23643b3900b06b211d4196829700d108463a1873b012a08442ff8011075e01a423a900c875f09a485082a884230ef400b8691042211bc1d743bd8cba11dc1d7c5ff00d200441348f4a84970d9c551422b8b22294a06fc55f1a3638bc87580108037037c125801b0686025422f822b077a0f2c27c8ae30b82170c8428e4915da13042798c0907720fcc15183af010e17ac41d83ff20321a242be849b1bba1d3c0ec8d81077e20722f5c6510cfe126a27cc0df0f4a037c3d084f88b7719443ad44f98036092c06f83bd0456332c2e383b70796117c5cd8651202d126e5d88caa877b08ac06f824b003602541de90851c920c3478c43bd8f42332c68d8713061a2a9a115c0df0496006c04a822b077a2b8c2e085c31e8e2bb40a582a309361d743cc86a5202d126e27983af09ae232c31e8f34877b037c3d283bd0456037c3d080950036))) (q (q (ReplayFast.packedGroup 6 0x177c00387830a7e2afa665c8f319953b8659087791d2e21241f187d1038220140f94ed39382166452c44af8c3e12bc1e24eaf8abe158479d4e9d84f2077a74ac63d03bd05ce73b87aa82e305c40b9832e9cfb3f047de83329cef39dc34390269cef02e453e8a870c462a647e188d3112622d41e2900c9ceb330c7cf87ae9cdb2a6472ac5a11481093e186824e9ca7000417d81bf074a0eac205813c9c5f0c341e34e2d858e0f0a714c2ef0f892ea62e08ba90b89388e13483c09c23255c46945278dba1c5c2934ddd85de376e3f2854714bd36ee50e82ef13dd26b618489ac9b0f0e3c4e34d6787da0814180832c9abb13dc2e04d5b9e260ed42e084d30e4638326a9c0170c763dc20fcc1f904de0aa26a2c63b09b223ca696c4d31b3d340e68084d30d6534061808ee100d1319631e830d18c91a7e187869e99ef026410b834e99973c4c7a44c9184de40a2646cf130ab203742be4c83801a340a633c5090cdd31660038786988f16444c54bf59cba0c041e183c1028a2fd2483c63b120d301e277864697eb09c40344bef8bba140a5e3c8db0f86234c59083e51d3a1dea55fc4d30a0526de1f48e94916b117c5e3801a841f0a5c107488f88d21b4c323407b91262c8403d482b832a05a40dc4763975e3b9a270c0671eb10fd679f895321d103061bd837d135d02e654c83f50e7e030431a86e10172199c51681e117de20ac4ff444981aa3832208c7631481030645a8a8f15320fd439f80c108222c9437a89b68823104454a8a870e0627942248a2d0d2612843158a9912da26ac1fa888f0796001c2708d41222a236446d88c111421f0c6568fa517aa3e64284829508162afa224ca9907ea1cfc05c8b250de6196c37a87431ef6294c06b8d868183104454a89e505ba2a641bd869309422a1c547862b0e0625b449589ab07ea27fc5f588d911b6230445087c3195a1cc45ea8ad509d6142435b86bd0172223c51683cb1e1a0bbc6a28d410892341420582950182294a5f7cbef041617a46894bef85461b8431a8203000e134c7794ac78f7e227c5f58ee6923702143018c0c8827130434c44118f4e0fd645a841107ea39dc54c8a870d26104c48d8a63158e0e1484a4ac78c6a298c17f873f154e2ad410582031de6134c03487430455246e4f28a9b145a2a5454c896d125626ac4ff82ef06ea0f5c6828d410ece294c46980c901862c8459f877917da1b3c2b48d6707a5104e4f28a9b145a2a545438a8f17221c0c57d441195321044340901e88230fd45168a1705ea39dc54c8a9b152a2a1c4b6892b13561a4c4f2836b0ece2b1c469841308222c841ec891b0e0e1f641ed8d4114a62e6e2eb85d50f99246e543821d06d628b417a876711a22b0c19e88d911422b1c2088413125626ac62186751236298a5aec5c902de335257dc3d11edd2bb685d86ae95cb03e401b4ab585fe199c198874f0c6e18e486b4aa78cb61b8c72c4aa39f522812550c62d0cdd274e35b88d316423a0a485c96f121608c485e4985967e2c845d7898516050d263b38aa10b360d244e94aa193d60d8450149d393da0d8450249b78e86402a4b3c2f521651d0e2ac80dd0e85242e0ea896e90970f5c17783a4855f18bc6ed421b84360aba3cac5590bb639a239fc65900351cf62ca89ee8b7b1de454d44a58ab215e21fac7ab0e7e02e21dacf1316f90d1e8418ae284270d1c82240b9803602e410986350cce129439e85bd076a17a468983f500d2134c73990f6876b18d415190bf076a344a39ec6350cf61cec47886ae842702e400d82130eaa18dc31c88cb0e7a1a043ca8ae31f0241a23caca41153217943b1c59b14a51cf610986390c6e232c0a687570e9e1e5405c85df10961e1c57183f30bfe180c881873d0ec5084e10988b58d02409a109ca990172006c33384a513fe2a3c5438795152a1c0c315869313ca0dd43b38a6311a6236459f88a71182228456a866f092a124c25289ff06ea078449589ab0ee60e7432085a30bbe35043c38a5307960fd41f9832300d20b7406484e10e621af410948ad8832105c007488f8bbe1e1a3cac7a701711d8e1e48e11179d1cf620b8cea8b730c341e482d10296003a2d8c30f1cd91296425820b0bd102e600d8e77094a18d42dc85bd1196158405c8e2d0b62404c0d28cea8b7b157c3ca45b98c6a0c346cf82790ec6134c26b86af040201a4393814520262b2a2d8ce2d21be13642de85b90b62134c565873d15c902e6187814d0d3e2b8c2e490bf2026134c26b8069017200323cac4d908ba1ab429490de8ec7367c13c81df09ae1abc1668726894b39dc54c8a9b094a27fc18087630c6e18e432988cb0f2a234c3b38359201603541984795950e2a3c3158b91152a2c8445386a71906172c2608e728ec72a6425289ff0036199c10486931a82402a252ca8f150e2a54381862b172212945908fc4894b227445e88d30cde1cbc3b384a506ea290434089e48e8b216441347439e2616023a0c6390c6e242a36cc6d90d311c8624585c28e37157c2e185c1028a134403446d98b9613042e0469f829a2b8c6dc848a8d073c4c2bc4619956a0202140c8f10502083205cc1a1017105e60068d00817305e405c45b7801e0044885453d89163d1a255c3071ca9122e2ee908e89073b4c10643c58ab20d221dbc55900360d262ed8578868f1354040434397ba) (ReplayFast.packedGroup 6 0x122c3eb85c082eb02e412886350e7e3044340848b1d02241c78a817518e615847bf871f0b6e01f40fe866719aa1a847e4c1410b893dfe63987510172094439f8c110d02122c4838f1502ea1e647e685670dc62f0e2a18bc31ddf06dc30f4c738172094439f8c110d02122c4838f1502ea17042e184d30a863bbc03441758e7e0214043871d1fb2135c0ba891d18e61d642e287990d6e196c0958405090e40b460c907d1e693c5639f8d41187e1a4a5cfc62b1c5102c60588b9f09eb172427a85c29bd31d543ab86530b9217045cb85cb0ef60f2c1998dd89ab7172c67a4d53943a26144f74c818ab22d743728cd1052e2b425aec4d91d022d746a94c3f8ab2356c608c20719a105d63a88085010e2aec48e817519a9162e2c58a8097c31ddc35b86670412376248ec6351f91050e855814300fd23ce101807c8db318ac640458b94ba2a24508858b13bd186e26b88f28acf33547e644ad97c20262209c6d90eed0b0e26b892e84a3094480b902c85833e542108e6e84a302e480b82c1120e1a3489082510dee406400d856705861d8460842c38172241c346868b0ace1d9c1ac8c0b2242104c3cc87010e4a0b0c04182cd095a04ec79d8c95096a18747b38e6a895b1234256866f04aa22740f0889316423ff459a903307a22882209c76706b202e44838d75183236b479d8c950e063a0c0228f15207a23a4818861b1156104c5d445679816448411d85a311a62c845da81a70982172c2e085c50ace1d443ac855f123a3ad439280831e8524767ca90290f31094605c90170582241c346891d0e3e1e3c3c482510ece0d6464a8f3b0d5230467808aa2916b3c044be46a9a21203ec17f8e7884a308ec2d188d311b2224c59088a10ace378438f87010c46026445a866f042e12342208de91f160d3c73c8f7f04a200dc31e81df0d5209bc24590f8923b02e480b89070d161a3411d85a318221d3c3a887530ec2159c3b3901b06b2247478a8299065a08142458c3f00d10a6656b82990801159e5a7856711a52d3e48a899314ee288477e8a0a8acf2c844498623169e159a608c0b9202e0b04483868d04761a2c3cc8c110ece32541ac8f3b008a3c54818903d0c3618747408ba9093e0ffc09d503da062049c73584211d7d40c60cc81a1024d30463cc88d31642304448a899314ee28848488efd0b96282c7408f95205310846f44c119642224c2d18623169e3fb42e58e81182237a42108567a0522c847f68a271572159a608cb211fda172c31185a3033a108c2e18545109230442b3902995d240963648e828acf188c5908893144e25fc7618b350ef2159c75e4de99de237a47414fed8eee1dec1e88ec29bd300340078de911092ba67f68ae91421408637b83b6a02f241c34584af8bb612bc58e500d912e3fde46c8bea9a7b15642ed85c10d420eda257cc6d032a12ba636c5db08510b0605c89070d1614ec69e8c6d0dee006c346902d05823fdc800c53b010a3d347778ba89fef148409dc13b19292ed659088a70ef2306c34c87031d06289a160c5cb0582239c44f8d751b5a448464a8bd5008a2ed269ec90718da1bdc00d80851f6d31b605c84d70e3a241c0428d3d201a24bc7fb868b0a7631b42569000a01b01942808ba8a003021426b8755157617242f0861b1d822e5c8004d3d920e3fdc26b80b90e3a021c042868b0d5a1ac43aa863d04f62aec2e480630c2e3b045cb8d3d0c3612b4800c12119293fde05c85590bb62aea7d4cfa915053f8e20f869f00f9162e315858a9cef288c50683d11ced3f4626780689f9f1cfc1e24efb8eaa194c86085c29c1b0bfc77d4b7d96fa38340ce8b969f9b18d48098fc98d5e0644333451391262c8445385129997135c6654fb78bb62fda7d4cb391425343e1e88b210fee3a0c1d286b71a1d3b86210817898f7165451a458b91a22b0c46c88a111a60dac10e82f50b1524861ba89208acf13b414781651a0e159c7704513970631ec5c786bf190e008c27683cb02ca0a3c1e087cd04be21a434d85130d393e7e00a84dc9eab1d847aa4a0f9836283c73bc2f5074d05d60b785c909ae003c0ba4d8d883a319403f4c8d91a62c8474188d316422adc4f44bf78ab2170c5cb858081bf18ec26c80de922f1d540a68bf70b61241e3d180b88e87018c3a148638ea60cba220c55f120d093645088c10e120264156873082e709c47ab8ad11195009e0618026817302e453e8a870c4639dc54a8a9912da26ac0b9868b09421a3411d824d151e1ae4381891713fe43cc5f58ba51c763ebc6d988d911a207a427388c111422b0c3988bd505aa11044314917951e177c54a8a7d153240342ac83c51cd2117c4e5837d1c75218e284829510e2202c43187d9044a240424b424d817229f45438623153225b44d581731f3e1adc55e8157049a27fc5f588d3112622d41e28a531f060bcc48b424d82e602e473b868b15323e7c3748abd0d1a09346468d8c9f4728b41e6906e9f3f006c1e2900a9f07188c57f80270c8d3e0668b85709ee30df43b34f6f9382167c5244f5993d20ddc4da4f5784e216c27a5c14d01013d2611682549e7f03646b24f3b97d63cd64f6859113dd3c6655e87869dd70dc44fa424d9e2a3baa068ce8100ca31641fc832d06660934068816b0052171431e86a303bd3bae2ef8abd00363bac3c34f15871e035c0db8c689dd7)) (q (ReplayFast.packedGroup 6 0x83665389f2816b17a43c2820521d102ae48380b501561a4c250820d1526249c4b489a7150a28ac4f18a8d0e0618ac1bd82dd0ece236446d88c111421f0c656873117aa3e9427586bd0a120a5443888730fb21f3c205815c841b094448380ab0d2602d405c8249041a3504188827f08ba15842af87590ea23e8488a88d31642069c2e583451d6a414c87f8349870a03fa1a2c5610eb2149482085c50406121a13fcd41062211747d082ff215e445431b88d31642069c6f485cb0a4a3bec4a984dc841b09241288907015602d439f80b904fe328465f820d11a61d5459089851dca3a0a106cfa1197e234c59087f71bb23a0c2e586b70b82170c292812b1d6a32641a2876104190d1674183d11d9a42d464b83a6841b0d143ad866706122fcc031820c868b1d5c31b8639179d0926128890701561a4c05a80b906921d543a8855f0ac21e642028d4104920c4439f911511a6236c59087c3068a404400c8e83040631521a2cc1b06890d2605c890704a202d405586931a820c441a4876108bb4454469858b1642404460d8a7e869302e44838251016a02ac3498d4106221e642028349222a234c2c58b210fee069c2e585c10b8613040958e77141e18ac35d8bb4869302e412880b5120e02ac3498d4104921cfc857864f0ca6441c55a434595123e644ee43119446289c4e88a250e06445416e8df084931cfc13f82490eaa0f446508cbf11a62c844c28310849309fc6a0873f04921d3c3b08c9f193a234c4c2903b1aa509263cc840507a232fc4698b2104920c464fb8c5313f109fe5118a2713a2289464489e884930bbc59087f71bb233745af40ab84a21a0405a873f120e02e413f8fa101561d3c3a887530ec23fa48888d490e422472055c2510e7e241c05a827f1f423edc34090dd120e02d413f8fa104a21a0439f80b901561d543ac8561049208242df848720121714292872484933e84888855f0eaa3eb464681fd18a902ae128873f120e02d413f8fa10d0202ac3ad911104923fa448e820906060c1433383110e4a127403f845d09a21bf40318bf3068a170a188c5290a4a11740404249920e02d4128868101721cfc13f8fa11f6e4444857830906162b1c7eb8567191a239c5f684050d6e172c3338e8b0b82170c1098249069a0c442688bc31d8102ae48380b504a21a0413f91110c6e1d5c310873f1f6e02ac6d683490e82149433b47418ca61d5c6f485c911ce2e5c3df8bf920350d261a488d311b22c8457488a10d761d8a055c251120e02d434087410ca61d5c13f8be121460e0c0558b9706a217242928eb497c3094448380b50d0209fc3a091110eae2b1c2b388e7080a37a473c8525016109fe12886811a92094434080b50e7e241c05c827f0e9e1d443a9876122223fa448e82090b7e199c2e084f71cb20e3c68a47218412199c2df85c109ee170c3908f9f090d24761a488d311b22284773836113091c8610486670b7e17042e184cf172e1bf415383328b7f172c2458be109c2336c473427f84a21a0405a873f120e02e43cc81b304fe16fc3908f95033a24743ac855f0ac2444403e81fd0cce1adc6468c9b1ffe13dc6064c9b891617841538fc0991b2b1c4738e82923b0674128873f0d0202d448385c3068a3fa2390c2510d0202e413f85bf016a2d0c3908759123a0b1c81a8b7d83fa077a48ec55f1686109475f800f16363eb2390c2510d0202e413f85bf0e7e101405a89070eb61c84210849d22223fa42b3820906060c14333807f08ba134437e806317e630341a2c5cb068a2f82390cb43080a109475f8ef11636159a2dfc251080a02d448387550c6e18e43a091110ace16fc0ce90590b92177426e45bf8c6e1d5c2028907017200342108fe905ea16fc33bc4dd0bba254c77d45bf8eaa37a42e488e102562104830427f8172094439f81b3080a1a0405a8907010a021c21285bf0cee1d6482081fd045a199c0ef829b04fd19de0428087084a10148578567222116fe1288681016a241c3aa86530e8244442b390a3019a32522b3cac71fae0f4442288e70ef633747ed41b38bb62df20bac7fb036102d61288907016a3c5481640b5817202d43c480b9016a1c7c1288635120e05d43498c731e2a1cfc16085670abe158403e831f0cce080c0d9431f99aa1a842f08fc88367157c2b0807d0eb21c7c38086350cce07840c88201039a1acc24584d30b7e01a40d9878f194232fc1fe88d311b205f459f88c1017637ac6c0861f1d9a14bc18f89f9195a27322b3c6350eb61f5c3728cd1052e082c5688f8b193e32744698d53193e32742c88c9a858300440068676816b02e41288635120e05d43498c730ace02d4160876107750b063cc82c10775159e31a873f0106247432d8cd50dca17840a087d71d0217143a887590ac21a8c7ca8cab00f902d605c82510c6a241c0ba869318e61cfc05a87510ea61d842b386b70cb633542f085c3172e05b478b8333191a1d9a2b3c6350cce1ab4357891d09a6136414b81430e4102d605c82510c6a241c0ba869318e61cfc3cc84051f9a159c5a186b70cb617847408f7f016a1d642b08aa7090e0d642e287670d46234c0ef8b211d0621b205ace810eb6170c17580b512d60bfc84d4f7f997e234c46d8b210f863a0c51389d113d20f847cc4c738e3a135c30d848b200131c62e4907f21b5304638e8c708faf) (q (ReplayFast.packedGroup 6 0x24d401c8b0490a3408417f83870ebe15644b5814112c61a2441d88cb08920354789820520b50d162ef80ab20da0d12404c51909e2150a3ddc46714811ba614e829f06650d1605583450bd31e8454d43458bbe0d1453e45df8f4202aa1a2c345026202ac2ef868914a62904233904c8bbf04c4807834581560d142d9c7a114f90d1605587a1068912d616d88ba868b02ac1a28689026228b425282e98d92294c1748a40894b2974526858f1475110e032806709a617743eb8ba8868b02ac3d08344875b357c3bb43a395f627521a2c0ab02621a3c2508a2d20720c4631181410eaa15142b0855f119606ec18886b7152a2794495896d14a62bec741870711ce23a444a87e511822fc444782fd17fe1194564829486230bfc3af890b160a36540d0901308550ba68178ad285c3163c52c410781b60e4c08341418ebe0502155ca35148e163c52b427f839a00e20a0c38712d60bfc7ae875b001218ec49a41318f5202aa068c08500ca17742678ba8816b0bd431185470fc61d346b088a108d211943378671188612541118ae702622aba055c907015602d40688a9114522a2c1a281410d0228f454b86bb15061c0c3158a5f16ca124444e8b21114e1a6434d84c104fe15642ed85c084ff2a5c527854718a60e7c4e741b38b82318c2e441418156241c06883452201034605c879d016a18d439f8907015602e454b80d10ea21d642af8561119a05040d987010e3a1c7c0bc89e114522a4483d8afb08461adc33382e1039a0d3c7c88356828302d406880ab0d0228f452f85591aad034605a873f015602e40d9871d0e3e05e40688e810b8617040a4814109a62334034820119a1034605c8907015602d439f8a9703661c7438f817904fe293c3808a2907a218d45488a831346259449185cb0ef6239c47488e1105a227c4608e8d14be151c068907b13c242bc57d8d3b13f61b3c1b682ef19ae0c743e287d1018618b43da427f8c6a30fc640907b0ec23e2c3ad41b3816a1cfc0d98c3f015603420d9c0ab152e02d431a890701721a4c83d8c730889034634090a6816b241c346823b015628a454880b90b46110c05581b314f2241c345868d14522a4454180b90e3a1c7c17480b50eaa1d443ac855f0ab215845278a5f119a09fc15581fb0f1e03441888abd1f82284c00d8c59079623e417a840709a62afc35985c5096a097c0ea812b04aa0e8c1ac838f108a271c41c8ae0855723340dd8a5f0e3e1c740bc817f0e02188c51489a312ca248c4fd82ef079a0aac5099007080e20245078dd30cde22744518893167e20f45e98cd71c4e07847c182170d6e077c3c38c231c0509fe2f485b30dd241fa05ac2e9015606cc05c871f0e3a05e45418a790c46241c3468a29094a1e244b58a7f0bca17a43c080b5149e09fc50984d915a20bd420385c91bb6097c09588450759129642882e9015606cc05c8a8314f2241c3468a291522297c2ef89fb079a0bbc38f871d02f205fc3808623134625944918e810b8617047718a7f0282066c26986a103761eec034801b1426401c14184a5080e20245278a0f1ba62da4337846508d222743da8b3f19ae1f42428c2e9015606cc05c871f0e3a05e43808a8314f2188c483868d14521adc00d88510f1225ac52f8a7f0bca17a405a8a4f04fe284c2a3844105ea21242468bfa94ff3a0486d85c290a31adc00d80ab036602e438f871d02f22a0c53c8623120e1a3451489fb05de214474085c31dc604ac0cd84a50f76293c5098ddb080e21145e048518bbe0ba2404c2d5044610d404c8b0110a11eee3b08f8b1cf10ba605581b30d2a2a0c53c8623120e1a345148a91152e1b2474183d111ce23843b1889510822cd432382e91a7a02e438f871d02f2108c3b08a8314f2227c3808a290f760e0c17f8cf68f77293c5418a790c4637744fd41b38156241c54881b314521a3411d80b90b46110e3ce8442804f0324013444394f22a2c35c8a830e06188c4d1896512462a5c74183d11176239c4748e7f114a1d8c16d8895118222ac1318b350e5e1b6427384430a0e3824437880900b21eec00281f3081604b41798f8c941f03c40618adc83670d140558a8314f2188c483868b152202e454b86c903661d542a28a29152e3a0c63988e7123b11145e687e4836702ac53c890715222a5c3648a29017206cc55d85c302561114412ca130f0b0bd41e88e83080e35ba222c7611f2a3b843cc41b3815629e44838a91152e1b2451485cb0eee426447388e110821e1454b8a7915062a4444a8b3514521a5431180b907a21d8c0d990af05d325944918a1305ea101c1d383a50fca06fc6bc8445014e0ba20d9c313152e29e45418a91112a2cd422f8a290c461a3411d8965124602e43a7863d0c761e6446681b30136122c527828308ca376c17d8ed68f0b2a5c53c8a83120e2a4436485cb0eee239c22f862313f60bbc1e28ddb149d1d8e16a870911751d0637a82010ccd1c865cb85c88d532a045088b3913bd1a9659287870cce0a8c1fd46778412428a2dfc08518f1162e3b084210f31159e24a8bd489ab021400a84d5029e172222ec2a302da01a2055c0ab068b1e7405c43118ea20e0c3548eae85571c741558abd0d4217140a0878f19250aae38f871d0f0e1e3c6118e791d7e00dc7018fe084ff42c43528c7084a310d421b82ab03022092124c4ed180d) (ReplayFast.packedGroup 6 0x194a341ca7d0dc22a3a329c601150e180483486230c02294c30187a914c62a6c53e867d0ca6164c75686831e8a1dac02286151cd5031e04d8601145a1e9406342e18b1e2902063c09b0c02294c531854705de2a6c1eb87c511c220a42c78e830d6e29043d48b91152a1b240638a7d13963ab433e863505c2285a3a6c00d0022003c46e41898e06292a04dc09b01c21e7454c409b81c22a0c3a6862b1516188c53c862f0c5a18845148a9714be293c2a380390b1e325451e8bb51522062404d81570192175c74b8cd511ce21ec416856f1d560f520c4c62314f20bbc14186d105b60f6424588e711d220b44608cb113c2011439b852f0c3e12fc0db847d00d1026e54c8a8b14f22a5c1e682ef12ca248c2d1809b0baa2e0447388e1105a20e442087e3104606247e38add0256284c55a87ef09ae30442e285e119a91fbe222871f02f11f8e40287e30f6906263f7882303123f1a04dca8b152e0f3417789651346248c2d187f30f721f34414882d0fe2207c3d78ac31082239c7e3809b0ef22cac09581890d6e172c56e8c111d02284c4668445156a36da5dac0e10f462a625d9c54118dd1fce3e687d10f5e20143f1c0c3063a0c841b681f48e9b03845148a97079a0bbc52f8a4f0a8e2a0c4d189230072168c3e2874d0fc6238441487f31142031c4e3877916563a5c277856d0b1e0c741908a3d06b20db40f0829113c21ee43e880450fe2201412c8e53042e07d43648a910ce615046264ba988162f025cfc6cd03e22bfa24dc30d09350f6e1ec83da96af004c5ab4b2d9d7e2cb25cac37b1c9520ce0d2883296d315247a7454d85e615325b2c33b01e603c47dd41ed9c8207b25afc09119d92d760088bfc82630d6c0984b579e36054a596cba11f7d239672088e486870c041a14b178106400a419c08310652be64828fb0863f180c18f4619a0821862574c57719c12b9e186901495bb0bb4764454d8a9a386a293c0630a4d2b4638f8d8c95930bbc862435586aa3a02563c3031e552afe3b08f94956b181c79c4a7f8c7a322a3a0c6390e81283e3aa9008939f1d9468a490786063d7a47ec75f1e81138e2718e0891bf065472248d7889a23f202dc2a700b522ee046808f087922363708ce890a31c2415b8670906b1c1c557470d8e1a088c7f8481d813e3f1a070c7a501c11db629084bc8e7f082487445e98c6a2eca2efc2031cb5047e1048f050cca11cc7a940e18bd200e408f84af0f4228b401c80e1023e1e843d4873f0bbe40e23a1c493140d177e31a83910bbe3c143a98b368e7f33945438685942e2a3c87d82f50c9d047e3d08039023e298c24e86539b9a294a08fc7a90f4203843298a2d150e047c53142e18cc607845e9411f93fe00e476685a314a6151c31a83d10b261a0c3a884430d2a1dac54a8f45142e338c4e5835b141e0b8435b86610cc607f4103848b00d23bcc2e181b720ce313c7da811e85c30d6c1e88e831cce1e1447388e111d603243f288410f8618bc17083a48d073d1425289ca8ca71e8451687a90f42298c4ff8a8714a6151c87d8a8f173e23822efc6350bbd193e3158de28bbf08247828daf15f21d643728b5c832343ac0c886b28b6738a447042e19db20942070c5e90b660384155c7a1145903862ef80e105c203843d487a1055503860708039093a03843d480390f4240e402284e1072a0ffc3b844e18c2e138425f43ff8ea217042e183ff1f6a011429b861d097d0386070863f8f422a1a1a2c2f506ca2e52070c7a9007203843af87a10ee20e2c1c3834481c303843d08a6281c3188c2ef87a9007203843d0876b0c7e2c6481c40e18bbe1ea401c87a10c7e1dc401c87510ea603842e185c90c2e0ffc25b84530a42127a31fc5471d9a1f944738e830d922a522efc7a114a5138625e844b0d0911766f18ab881c30384197833112a6117226ac2a300d112ce17f85610abe37f413f8c1c81c302b40b580e0895f1d7c5ab44a5872a1dc224ec75f1d2111261b989ca888327cc35c89f681570e1c74f403980721e940554429951e1ae45d58da915fd00e62ef803885c30b8451b4039950e02ac3d080388747275c7c98a5a86d330e41d14131906a389a01cc0390e7e0f14055906d007300e425780390ab2176c1e284291a72346a01cc5df007202ac344813120d60aae51684a505d20aaa01cc13100720d1654a8a9b145a2c5c53e42998a021bfa135ca53036737345314039868a3f3c2ef8039068a04c481080ab07221a242ac8131036634e441d801b0b8211d437f8577043d06ce055868907221564098874303660da4465863d060607ec79585790bc63c4c72c826b20fe42ec14c436988920c1406a881d1e2506ce22084d5093900e601c8345015604c434781b320421d742ac896b078a117c00d847b08e212cc35b86ff054e0a940838bd111be2214441888d10da235c311864706d203b417a821d1c0a22420d9c345026206cc81041d38e062a3a0d9c1310d1e156405583c5003611ec23886ff054e0a945e888cb060625ac3b68e5880730d142ac80ab070e0bfc01c873f0cfe06cc27086828367194c3278ab480730bfc05583870ebe0d142ac813110a21d6c01c86f7177e006c3a181b30c7e07640e98b051b2a416c21180db01fd06ce17f875f0eb6135422d8f8703662cb201cc2ff0ebe15644b5814112c61a2441d857f01aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x93c10a81b285bf404c85f842d0916180c7a3424f81560c048348b370e9e2f4434483910f4a23f425081d9049e40645438a6312562a5453e8a8f03a601ec44e88bd17aa1cbc24684950a5e2d7c25b88e708be2254625424f966e294c3a88bf505be17747ec849b036507663d28a9a815702ac0ec84050f4a093c159ca9b02632a1c54a8a1713fe27941f082dd043a04c2127c1d9015641a41358215808a0e54818842d010e126a055c1d920d21d7c20c841711fa0acc1ff8ceb0bfe02ac20c841719d60c1c3af82e9192e135c12787550ac241041a090f704f208540ef43ffa0d21e9447e81d9082e10643af867d19260c1c31a82e91a4e0ffc372848b19d617fc26b8bfc87ff18d433190f711e22bb2159d06911fa076420b84191d5a0e343d28ceb0bfe093c80c8a87152a2a6c4ff89e503a63882127c75f192e135c3aa904115ee301c38086b7150e2a5453e89ff0fde27920ecc26b0566020c04381d9049e41a43d283ff09371a2402283951b8e187473542b384d6076412790690f4a0acc1ffc9a115350ace3448045072a13843b88f6907fe431c11c41d9849e41a43af88fd03b20acc05583118106021c183875f04ee0ba41e4814d191a30fc03f42b3860e1d7c1c687a5069e0d4468c82c501f2232c1e082e9224d076647e83070ebe13dc3d284dd19d617fc29d869f01fe0c441ab8145105608cc0eb81cd03aa100c30f81d90566126a27bc8fd060e1d7c1c687a5069e0d4426e823303ae03e45da81d907960514600890b223513c629d861e89bb180c63c424f849e09aa239c61908e6020216fc6030129093e3d290690cfa3ab465584f1049e021c16f84f7002a0c3c0a68c4d1b720f242018065091613742e244f791061784186827307820f2434881451802198a16fc0870c6a09dc16f82cd09ee17841878b5489ef13dc61e45e1996a11cc03f42df84ee18d4615830f05bd13de186869115cd0b7e13b863518ca1ad465a844d00fd093e75682370cfa1e942788ceb0bfe1a7c12784d717fa178464f848a849f220c16f8ad109ee11cc23e865f049e020227bc665196a23c427b4ad18cc2198c23988f118360f0216fcad10cca19845e582de95a311cc23e8c1b01021a44331824f849e1bf2348c8f115a20b7a278c603029602540da869f09e2220c24582b30d22322a655cead0cfa01141ca8cab010639ac30a869f02023fca655cf69047207f40eb88f904b90b4612f82d08b8b09cc1dc911f0b8d13de18683c0876739741d9805b09ee1712308c30117ba0f040a2814d041e1842653c7530e9e09dc615452d854a14b238dc48b0e352b8e3a88e4f0b850386571827304d21c6c03f40c7818e038264fc63504e233543594c9d8d9e14d41d64c9b9f4e1a625fece8115c618d487b8bfd0b892ed618383c904e607541888e251769325e18382e9187e232c0a6869f0b92135c6064c93a2362a6c1f089fe991b1d648298f63071a38ca645c665054a1982278c14b09e2432248dc2ed06b62fea04ac09502961a7c565807c812b020c042809489e3187c278891a99030e546354c798296020c183841906220f246dc869f078603ec245871b1f2e01f417081d51236024c032840297e740645f98a7698e72e847ba4c71952a1b2453e4c6f80ca018c37f47db922a25544c987da8a03140437e4c63871631aa62ac6391d49313671683c6919323243584c3f861a347a354c6a9144d30e62e48ecb0b85142e54689fd15263e3c4f144298a162932055ca8714fa2a544f28a8f03a63e3c21489ff03c202aa611c307082e3aea60ec35b06c62732220c44113f12e261ad8b8898370c3c18688ca981b105c20c8cea980f09e44858d9f0d5e2ed426b82cf0e4d0856152821498030a9c2014bfb9a5e1dea266cbfb09992ff60a28cd4899b18d437184d3099a410486f4bfb8dc634b25f9ca7313b629ec88c8a7497e3106c4d64be185f21ed223bc47715252e465c88a86922f05343aa89170b9223262698e5c91131c0c44d48838c7218dc72180191192233c441908911112f2e03280630df92f2631a830104063a721a1ce5d00d205141a14b9195362a545478a1713ca2e440e9889ba09e226c5d54b0787262f2a266c6350dc6134c87590df17922c1c26685c9029a43da5e8c67f07223c125e5c3011cba397c197820b01ae01a25e1c6670036198a255cba100223afc4be84ab18012efe6dc827c976b1d7c183834e95bb29047568a169543124c5504ad1828a0f22466c2ed0fc91fbe6d58bca8fc70b54398460b883e182a342c685061e05345c3460b82962b2c041860b012a3f8a252c6890949025626c80948d0b1c7c13b8ad10c76136435a43118ebe0c1c1a88eb706ad0ba631d8e8685c3136413c807c81c303843008a2d01c218043f182e90f4a2a1c070860114a6339453187a905c21d7c1c3890520d10b8634290390c6a0e4433f811f05c10ba617480e10c022a1a174c7e30f4a03843008a6301c21804174862314f90ba63f7854701c218043d488cd0ebe03843008a9b14fa2a541e882e909422cdc188911a919b2a5454d8a7d142e0f4436482f51b951fbe070860114a51f8e070860113fd03de10486810cca177c782847301ed0afe10485df057d1b066ea875a857f097412c82bf0471194e1c88c6a8993398436084c88137031c04d86011531031e04d80c70f4a) (ReplayFast.packedGroup 6 0x2f02255c017187109ee26b874f0ea2186c35a891b002609ea1edc3d917360f6a04cc7090131121e2438f4c812b0cdc3b0841b1c5602542554239839a08e21dec66509ca0ef23ebc4230c391afe857866509cb080c820439f828a3f42130c7c505fa0bec69b82fd05f61ec4002880d10de1394130839f1f32089235ec29704f91a8616d86bd0e61026611180988c3b0bfc07d861c8d2316444a64467947a119c53c45bf9e0228122bdcb210fee0f447b544d387963412058c2ff06920d5c2b080b086930bfc1a7834906ad12ce4bc8b1b190512c6384809888873a0c50d4397879a333a1a5c5530e960d9c2bd8b6485a31cc434d82d305a10b8e560829482871e8c0a142318d2228a20cac27d051105a63b0842104620c241ab414f85c60d2a0a1c601163a050c0568d64828705a42ac86010bb6170426987a1028635043ce8b1d02563a0455d81950f2a0f142be845f029e182c03e896b125e1e2463f86b70d7e16fc0fcd01b11a6224c75e8ad0829f053c0bc8b9717ea106c5ae8aeb116906560b48601163a050c6a0879d0ab2176c55d8e81029e1e841e2845f121601f40ca861f096218043ce855902d2176c55d860b02862c740ca83fd0c3e14bc3d08d411556066c3eb85c10afa24bc05d8d171d9a2a740938767072e234c46c889316422cfc46084430fde1c0435081f905a61cd425990e6921725e40bc900d16b9053e041871f029e01fc31e890a95a32d3c53d4ab3808a371a555ca9114f22a5c3648aaa8fdf18f466c86b71d7a27cc51087ef14f52aae4fd8a2914f22a5c5418aab1d7926be02d8f06934329ec5a58a84925f1d84690491b810a135c762414f81061a140a74917a00e2a744fd490b80ca018c49786ff09b2438a290c6811e6d05a60a185590bb6180458e8d410f3a170437b83c51812006c042853b0a42187c25e8169037204646b248c98a76148430f81190971230e7d0819d0f31150e20e8e22899f038470e44b3952627e41eb8a268887230c542414993ee27e462989fc82871e8c30084cf0ab212cc22185db1576150c58e8db1099e18042ac84b30886176c55d87a102921e7454b8b1d02563a0451481790e3e111450988c90c6a050c35b878491931e840a48559099e176c55d86010f3a11145098a97163a04ac54884b3145229e436487848967052426787a10d0a12cc41dc60b02f105263d1883b099e18042ed8e81163a1564464803912161f5c0a486e50caa01f2485c60118da232630084cf0bb6156455d8b1d0d0a052c2db483b8ab2133c2ed8abb0c0217042698543163a36c441d48c3950227d451190d914e520ee30085590bb6230c41d84ce9187133c2ed855915761a142db483b9d0220ec5fb488384163342412c635191512ce38e84d715ee12ca3f7cbaf17da1adc2e586ad1d02170c2698c7e8d7f2a145118785141912ae255876112f91ac61ec8e171db118761c283508c1305dc30e44cf8ab218042ed85c109821e743d084cf147a2a2c5418a9714be18243d18a908c1318ac38186bb19362dea267c4cf0ab2176c6b28ae90af1133e3d184cf0f2a273a2bdc40f1565133e6b986b1099e28ec4f58beb16463f12267c5590f4218042ed8b1d0b82052c2bd86b10f3a05140a685650b46133c14186088af71d841838f55083614948658c99069e3d0c1ab839b022615ea304ca9d1fd21d9c46988d911b62c8459f88a10f863b9c55b8b8107c23f1417686c51176439c48f8e98899f1c6c2018069099e182471b46b18f3a3522348ca131f520d146c389e08cab18e410086628c3b2c9403487870546198a30cc3710b691846172825d054a1d1a304c30d001e09cc80283c08bc3449446945c594f627f46fd89e28b7f2a5c4128a288b732a2c53c86bf152d16d61f08d048a5b2a4453b8a8913f23f7c4ef450b83de27ea27bc3011ef60fb414b83c689c338cc1ab44dd86da26ba268c3e1123512ce2ac84b2899b40ac5f944b38c121c7426b8ccb0b9218ec7a5449b8c6a3bb2237c5bf084a2d0c73243ff819e15fa1dfc8e3106d0ece69c86b11a72195435a43418722359a188c4791f090ba6041807d061e0b865df83c885bf298c4ff8a171186272a163c50b14f5093e54a8bab13c908560328c74821f09b41e340f999662792055c7a10155031e18685b907820f2414f8ccc81571d9406387a90156085407c810f049e1e945c8424f8f4a0b7c12782c71cba1bfc0318f570a590b1e2ee84d3219239cc609842d15ee0b1c465863b0d69093e180824f0c7a18ec465814d122e17fc3018ceb18260b1c4648c4c85bf18d4266824f0dca122c68082770d464324216424fa02642fc16f8d03085a122c2b082e12191043e07c821501560c04087861107e239745c885dd142e134c739824f0d6e2a1c54a8a7d13ca188c6f9870118ca232c74082e9194e0efa127c4d31ce634b406f88ca821f03e410a80ab0f4a043c5c841418c561a6a087c4cd17e903e610a80ab060241a43d2875f070e137448280f9181a14ec087901915362a1c54a8a7d13ca2a3c0e98bab00f622f2087c5ff070e1d7c180814105d2135c3aa85610966410487b827907660cb41e3832f039a16d4582810f0c3d03e63af9069070e24143d28301069e0d443088e5d07da177429f80791cf60cc407c810f0c3e17fc6759053062211bc26886f717dd085683488fd14a6)) (q (ReplayFast.packedGroup 6 0x3afc5d084b283931d9c4698b211d061adc36485911eda27bc0e48a56838b084c30080e10ec207141b8837d0b223db44f787d71375071610983d10c0203843b086950b461d9c46988db16422cfc3fb87c31d060f6474b88bb0d6e1b24828817f0b22243452b83db0c6a1fb440f81c513de341418d80c31ca604f47e342138c0203843b081430e9a108c109837106fa27b430e89b88427050c4c389090ec2168c3b388d316422cfc5958e8307b213bc35b86c91a0e291c6888635038a27b20e4c635038b17a42af856111e6198a070c71f0b15025630086850129028e0a187a3016235d43ce80e10286168c34a902d154609fc05182f51b05028e1b3876711b61f0c4688ac311a61fdc0e483d1080e1ac460b8b93178e0e941d381c5014609420e4cd8304fd03860a186850c160b02058c0e115161e7454b87a315221aec5418703050a284c05889e105ba2eac57d8c2f117a28a41e588a70512097c0a040b181c20a1450989231346050c5278a8b05a21e8c548879d152e297c54182610e061aec282808512ca18042d180b111ce23a444a889f11562dec36c8141147a13040e482131452026c17e89fb09ea0e0c53c80f70cee1d54390421381c2248c4d18143149e2a2c16887a315221e7454b8a5f1506098435d8703050a284c05888e9115605040e4825f11ce227c5bd8a3d0db2225417585050c02168c1ce841b0d3e084c53c8f0908e608b45be421391823af41268e8d09c61d1413240b18ec203843ce8a9715161e8c54886bb05a202140588fc50d4e3a0c4fd85cb14520e0c1a38bf104250a1607087a315222a2c54187030f3a2a5c35d828511362782142c0e11246268c0a18a4f15160b443d18a910f3a2a5c52f8a8304c20bb44fd82f514520bdc17c82eb0e061aec28289650b460a1447388e9112a227c4558b7b0db2050451e825f099213d453c82090b0a0fb472e839f08fa1d543a883bc8b0b050c2d88e7c8af7209c13244f59d7a2a8465284e289932dec51e870312ca248c3408aa114f23294264428581c2248c4d18143149e2a2c16887a315221e7454b8a5f1506098417a82f705f2259462985671d2e0f8c3e6881f0f5e124c38186bb17aa227444f88a7117e0504142910484c31c0c31585470d76141446387e51d8e227445e88a911ce175c2ea8b7b0282314c741826116be0f8c82087330f9a06ec40f8284895714bc5ff42d181c22a2c3ce8a970f462a4435d8143149e02c43008a5f0a8e0b445148e8311ce2a0c392862b12390b4605880e102f2107c0a5879d152e050c3d18a911516293c300872505a21e643a884aa882718042bd439f8c020e7a1a4c6c50d8e1f42130c601082503860a18dad09ea1e8c0a185130ee618041308a43143a29741e886bb18a6239c474889f1182167c2cd89bb146200e4070834914b23c9c1c28ad5175644146b1821705a6398a130c2610f46050c6a7426189ea144c05887890e360d9c2c885050d76050c2d18909130e252450d8e8311ce23a447088eb113e22ac3e18feb14921c0c56a8bd515421614130471b8a2613d438d478982861c6c1ac87a30ee61c940708349157e1d8417f8c728e371aec0a185911db6286a27ac14309ea36b22b3c6cf1c1513d627a85050f46050c2898567121a290c52c8f2714ba166c35d878906b20d9c503841b0e35159e28287a30ee6050c2c885951212292452685670e061aec20d878906b21c6e7518217223a1c6a3c4cdb30ece2c8c5af471b8c021a7c3538c530b960f2c0eb82128d6b03cc19f45dd96be2ffa27ac7a3028602c430087250582107c0a584f50f310e7e24585c1073e170a27acae30ea213d2289c79d0a25150e2ca8a188a27050c81643a385e207d4191427f9212261c50d8efd1409031e3378b131e0102c60a1879d0f46031c13f80b10746026c4fd43a3828640b41d183491b590e8e0a18d7486931aec79d88d316423a0c43c8c52816318042c582cd08421d840418087016109fe30080c70b160b34164870108421d843ce87a301060c1c34f83c906922c5c13f8a8b213e2a5a13fc143205a09fc52e83a313dd09fe0a185911496292452689ed19122752063c1430f3a1e8c13f8a4f1516297c5098a83152e2a442a3862b0d76031c51482f5099f378c74140c784fe2a0c54587a315221c0c3ce8a970d7618ac5098143149e180420e869f018e1e2416884cf1132239c474889f1bb622ac82782ed0d3227844fd84c11cba0fb42ee871b0b8201fc0fd8a0e85a32a0c31582eb0602376c4fd88e71f89031e20e8a8315161e8c54887030f3a2a5c35d862b134618042d180c70f3229e43a98513099e227445e88e91fe222ac10b82d084ff050c3ce87a304fe0386070890d1316287452e8a611dfa281a13fc79d0f4609fc52e8a5b14c2281c78088d31642133c7e2830113dd09fe3d181430f3a03862c88566818f107430087990ea61d443ce869f0f46031c16283c101c209fc02d82a71aba1bf213fc74f17850386300827f0a861c6a063c41d0c021e643a9879d0d3e021c35a85430e36122c03f80e10406031a2a1c2a30a85133e30086a718a6172c1e584ce8d6b107430087990ea61d3c041808715ce01fc38d854304d21e7a2b3c90914a2292c5028a49149a1aec1b387670b2a1c0c46988d91b662c84450856716bd12ae25582e086d30da452844e58fee) (ReplayFast.packedGroup 6 0xc44ca893e89cb2abc3838baa86531a0437842c38cfa003423f8e4d097e185c67a85830eaa0ca210dc72d0879063e211800a8313062452640818cbe160a03fc5790afa13fc391407d810201fc03e800a82f301144ce40e98ace1f3a05ec8d1158608741b588d9114219c43a4833d0672063c31686751a762ca42ca80ed01e2374c3d78d51043500ee0f48cc1109100d62e68be48053150434384bc803304dc0d6840b0bfa03ac27287de80230bbc2a7813901d202f46c787d31061003e64f8068801b0b0c482400b80161e84675400b99d605e4007800d0022180400c8f6d0b2223742cc8e39006a00ec2db87590ea23afc01484b90f3a39bc0058b770241002e008800f001a02ec06d8979165a002c2da4029801e003400880351d7e117c23f8575024a0d643b388d311261e745ae401982f2182c007800d0022180400c8f6d0b6e16442cc88dd1c72186c01489788c370044007800d1cd2036c2e585ef0afe39bc23f8be7110900a6342897d02f23db40078011001a164446e85b70c16180400c82ed0ece234c5908029110a186c34c8ab91cdd1a662f7857c8c3702ec2da861a8d0b05e47b685991c72003c008800d0b2223742db860b0c0200ec01a868507120e1464189790ece234c4498b21005222140f7868d0976117c5868eb080530044007800d005233d46fa8e6e8d0b05e47b685991c72003c008800d0b22237430580351d7e2e840938125069a06a406d840512f21d9c46d87c31efa186e01488ce8c17003c008800d006a3afc1ac837106fa25e471c81251eda036c83b460182f2003c008800d20f218040bc80b9001e0044006803b006a182c2db85410971182e3058e390b323db2305c45f11de3ac4008800f001a00d475f861b0c1615d42db8121024a19e4343847b036e237c1ac8885190601a43b38011001e003446988d111262b0c58681ef12f20e1427b897d167221b230dc45f001e004400680351d7e172c2f785771cde04941ac8f6d0b6e153c33c88850ece2f9431188d307960f84449884912f22c341758af28c17117c008800f001a39a44bc85b70cf21a1c4428c8306ea07bc867460182f216dc0078011001a00ec01a8dc88bd7165414545e98bde33d22e4c74f0dca3b7a11cc23904b916c60d180ff12be2bf204bc097011209522cfc5ed1881162e17f8f048b0b011c25f455f821215f22a3c75f18c51316262870b0d31113602d817b0c7613f422685eb00d114f62ad84790b02016c333451381be1c4a27ac5110995135e672834780720d1a259c4050782338a1a3c4b3068e290a264cc85153512d64a38a5489670d1c618448f843a123c3838674891336e475c83c2890f27fc50b8e9b1535043e186810e87ff15741ff44739b8629c202fc6cb00bd11be529854908cf02ac5384445950e1adc75e4413913e0f844168bd303c20d6c176831d0176104c212c27b1395104e33f8c810e9e1d44531857d0cc62a1c3d48a9516f63bd43728a8e877b1954034439f83de1b246d24369820609aa145c1090af108f657f8731131a0a2c11e8e4686cb11ec2c1435595222a0c56a8a8a817300e405c43478a92151c52a431f83f608b412c42d1802a04020b0c0a102c22b32142c0dd050a11fc40d894304060afe2ad855d11950a1614282bf1fb90a163a7875317a20a14161c67d1dfd0a161428fdc857f3204142c04b04ff03741c98f0f025109ee2cb8a6284c30d8c10e8aef178909462a48a7084630e54135411f8d120e4408f42138eb233c20e9c3e105ba2fa421a41c5808a1a0415f414383a62a1a068c18503060cea05ac039201502c669288e48147294c3dd8a7c8137119c5274039828602ac01c409586d2293201cc601028602c434a80951246259452780b5010a021c38e84d701461e7413d87991452034454b84050f462a442128a5f07a209842a388e711c222544208a830072026c4fd81c514f20b0c31186c90ec62cd43aa86470fca07047ec85c908ca0bf4245812b0f6e0a0c1d488271da102d60a18095149e18043d1879d15222a5c1288a2907a202d43a787510ea61d846078a83007241ec04d8a130a8e27ec20382f5082620dc1188f0514f2188c3648dca816b025412881430162180405a844501c21e3c0bc809b13f6187464a419986ca271a05ac7a3012a1e741288a9720f6180401c828502f228a450982f5080e050c52780b114be026c4fd80b50f32084c0cc8837068a08c44e38a5f04fe40f205ac17f07a22a4438082d114f212d405a42d1863e0b0631a8dae816b2a0c54889a312ca248c53c86c901690a1604a879d04a228a450982f5080e2a5c0a187a3152202c430080830e3e1e64109883710a6243c4f08039142628a45278a5f01360d144fd89c7046211bc13fc0452149094604a80b10d0a20ea0e4c20b0cc5025605880950a26072412888d3164209867418b2b0d6e172c60887551575094605186010072021c042871d04f638ac212835501a2050c79d9115186e071424490470a763122109c4130eaa343a0e4c0b1012a028c0a18c18838b028c30080870e3a09ec7158355210e135c04286350bd2304430d86bf0ac2197c24584868147135c38e860115ee410429e85c91a8a3d2a04ac1430f4635d430080b10146038404a80390ec2050c60c85130426071417582ef03920d641bd825108460d4407d8c9484a3))) (q (q (ReplayFast.packedGroup 6 0x1adc3708a9b13fe250c15f89e50be2160c1f0836d017624e41df80fc81a71d7c3b889ff0dc22a6c45482de801b1b8454d867d0566003445480d285673ab413542518dc202d43d080810dca335436d86b704a20acc67189ff153627941b683bf057e0ed2128ca9509662a6c4b6892b13562a1c4ff8a7113ca285c1288a530b9a0bb4268840f1c42103476380c30e0e331a259ca9b13fe29c44f28a1714a6173460e81d2891723ac05d87c315f206a421e413f827e2b2a1ffc5cb0b050ed62f887d28727281c5308a59143a36d44eb40818f42020213fc94112c601f2040c27f060202041c38aa7095d020631a827f06022f443718b07008e397405a86e519aa1b8435b8081072610142598bdd04ee1c8c09f800b1ef6197c32d8eb31fb90e4e54d8a87142e294c53889e51396298c076821d129e173419f8d330eed020606e85f101023dea13fc27f0dc21b6c1da82ff072619fc81c43938ca60e4c3b843b584fe1b8436d863517a20e4c553877087270e1c81c43059f66292213fc6e10db60dcc3af9038816b335407180b51a823cfc39040b581c600e405a8a9881c71b9424580e3002615843e980aa81c7335407180ab01ba3592071ccd501563cfc6b2827f0072038c7e782df81a627fa13fc27f05be02aa13fc27f19aa051401c86e50916180c2ff800b04ee0c1426c81971f7a2a6453185911aca294a182c305206a171a182cacb1eee2bda16fccd5028a1b942ac8f130b8e13643518197078e3ef4597427f99aa051401c86e10db61b941da80ab0f55065e18682de820f1bcc24085f30a05040606d8393009609fc5ed87df032e0ffc0808107060a12046eb84d506610ffe3ef839317b6065c1ff81008c2b036c7fd46099a7224f449286ac8ae31e8454a453781b2160a28ccb5106350ede5ef8b8086871ea400dc0ab0f4a1bdc1db80ab00360e541c886091ac9006e00d80ab1aca0f142ed87710ea61d7c5748571015a14648698ac7068611d403e451981560f142ed85711f6a1e9401c8a6308be359480c85591a2e14642e086150a6e2a3c54a8a8714fa29043818ece8a3334e46048519008a1db200dc0390f4a2a6c3d286f701560f1400d8d650bb615645748571029602b4341879507220cac6b38e5d1c9211ec23a85ff009201f45b8800a8d0702ac3d286f7078a006c6b2803920320f2c05d86830ebe285c4ff82ed06b624e2341cb190ee227fc1ac838b12720bb450b461799fe1932304c3c50bb63e021fdc17705460cac1fd45bd878e313413e42cb859608da2dac2790eb21d540ef865b10610e7e1b68ab907c20e7c473459d8b6a16aa29ac59d1481137629a84dd136114d61b78379139913ce38e871f00151396531854f14e1112630b84f3145d076e0b78c270786076c13e40fd945a0bbc4ff403781fa00da128c25114a5104e1c8832e877b0c0c182807c81af035c1c2832e861f181418743738e9e1d4c5e8430f8c0e002a16fc30f00f903e60d1800a81a703e451682ef0c821a5406989e505be1adc3418cd50dca2a6c1eb8baf11ce20b47b080bb01b2112418e42df81a618d4189866109020b7c54d889b0bca33243048d1285bf18d433181e101a6279407c8a2d05be272c1b68b4d0b9615f406c80cf07790b7e51683d70c6a198c0f080d313ca03e424d8a4105de0dcc18d882f16521ea45b58a9481a703e431a856505be1984331848108f2081c0fe806900fa034c3eb857c85bf03e424d8a41145a190434a86b70d062a6c5d788e710722a6c16f875f0826285a16fcc8118d60c4c1c58ce305bd03e651686350ea20afc53180f9190207f44e5888d0cc62a6c35b83d70b7a151c4738a1710720d1207cca2d0ab21d44177863506261c5c54d83d711361adc07c866503c216f4473882d16da0c6a07cccd502ae1b6c54a86b707ae27943a882ef135625b4495847f14821dc41ac8ab711ce23a447582dd105a23043e18737196210f407c8535030a10243e784e5150d226e31a86610cc6064447888d70a4a1aba38bc6350dc22234330819111e2235c2928b5286230c4c3b5869514fa0c4438b8559057e226c4548683153522a6189876b0e2e156415f889b06b20efa44dc2790c6a198441888d71b3d0efe1f086b70db6335454a8ab711d61f0c07c8405187a05b4565431186261dac1ac8a7d19020e2c4e583bf187e2d84187831100f90efe50b86350eb20afc531827903fa03b4446866303be2a6c35b821707c20efc4ca47178c6a30fc5b08cb5061e11e403e47158e2a1c5c00548999ae21dda442c70718ce1cba43cc6230c52089a436c729049e27942868bfe81d321544738ed91d2e03a2231c7b108c61f3a41dc301078d20c63aa86af0a4a1aca3f7c4171c311f7e1c980db02491f5e2f88a52877b15e4678848119aa0ef4465423d973e1b3411e442d878e0f040ce842c883b107c20e800a8fa71c6c2be8cf10f77034c03e479f989e12223c4ca87142e279459c8a2c8e9b09e471747458c5a32e2399c55d0ab601f43aa852188fe1482392cd4b13891c864e790228e373bd47b247138cc61984105848100d11b1606e85f10af91afe72089148d3f294c2e68a708d0b293c2e68a6c8c3713a45ff4617937628c42ce8a428c172a045088fe513bd00a602280288c03036c34c45b78a923b1a2dac7f511c107161c781c486231d64188402f805e) (ReplayFast.packedGroup 6 0x9dc1d980b18e02415a049c7a9152a06cc53e87a515361b244f284a11256024c44b889311d222f443685dc81272a1c0d987a90f4a23744ff896d125626ac4f284a114fa2a6c54a801b0d2a04b418086c90c462cd4686864703c2117c049877907960cb43b5876f1c9a3acc25d84570d81024e18089e5152a0b7454d86c900362a1c4d5892b12da23a447588c10f8602c439b886d0e021c24273829510e221cc3ec87cf02fe055c0d583e5087a10e41ac837906c6101419889cb142e024c63280db019a08cc0558151061504b616e86c90c460aac1e88e8315f61d8c47388e911c21c1c44a88c110822cd468686470e6e0794273829510e221cc40f87d90f9e099c205812d0751093e180827f04f22b5c3a641b38cfa1e943d48a9b003618d400686610d06198c23e80ab14a607841599039057e27fc58381b282eb1abc359852509b5056e10a807b8782106420b800a80371e9403d88e7113e2a3c54a8a631a6a29041278a63003627fc54d807b11d61f0c4738839105a2a3c54a83e106d2272c14389e511ba0b741b68add1d5a10f424382ed1202056c2a58174850f093c1b489cb049e135c00d89ff151e01ec47388fd094a047c31587d6849f298c00d89ff15362a3c54a86bb00f6239c416828714820f8412788fd142e0bb45e9835b1272078405d8d65103611cc3128a7c849f2a6c1278a94850f298c03d88e7113e2a3c69a8a94849f27946448a86823f233450b401b952a006c4f2807b11d2230454785710f4a2a6c35d80b197562a5200dca8f00f62a5400d88e7113e298c5438b7b166e290200dc07b11d222ac473889f112a24ac4b68a8f152a15c43a7875f150e285c531862b16f6413c52089e50f4a047c54d901914fa006c5788141166a29c423984c7050e06fc17c80b080f7093c2338a530ca601ec3a886c505861e9454d8a8f152a29f435c90fb0eee314c1a085cb079601a427e857d158e11d403e407b8ca60b0c3d28a9b151e29f4312857121f60c041278b370722290403d8a8714c622745b1424f8f4a2a6c54a82c3151e314c1f18a7d0d721ddc0b2865321f60c043128467135624ac4b6857113ca093c45f88bd112a229c03d8c8704922bc41c381e50f9a341c26385a5142e1ebc17c87e48ca71e946fb42c38f4a2a3c54a8a9b05863f144ff42c39236194c2338a530586290454a8a8715362a3c4f288c314c5246e3af8373172109ee13d8a4088cf07645478a950d76159423387768a9724ac4b684d714a6152c3f244678b9a119a075c0eb19e5194651b8703147118fe328857e8ae315c431f87a1151d18fe381863e921f2a1454987031519050e0a18a9492171d642bc481d9a2e122229ec33504162cbc2bf832f08f20ef219ac3310a7a0cd2065c0cb00022072479c5fb0bfa1ef2477c1e1161914f63ab853d077915de61283f70aed19b631c866c8aef17d46128b25041615dc1998757077a237e23c86668aef309410585f5164a15dc33387410cd9237654d8a7d152a0e7c4f240a3953629f454380a314e2188c46bc5cd16fd233e0c481970792004c05680b70af9232e2e987d0918f229c2d286d89187364c5bd48358e1220d245aca090b9a281242bc0b710ad22a635d912c8897252c3b987a309910c7e022831f0a822ecc25f844b019a2b94092489b8ce60ae4337488d870a375a442c0cf024920be2e98c5e8fdf3bd42c147df8fbe066c00947dfa1fa066c0a847d78eba2a1a27ec7510af10fa627e848486c30bb41b083e918b62f923e9c62311262c844248b3506321de23cac3e11c3d1db63998eec8e47198c389820b04060ed238bc1a101fd1b6e4b5807c8d472b7c3a48bc48d0719f437840e781ce16322efc58b0cee177c336c63700f919563a4866d0679189e1de83328b8f323c10180e487bb1b341ee81f11b45118e31386490c8e07a4231456199aa1c4a2a8c6990bde03640c48b250e361954067423d8afa0624067405780ae08f21a5c5510695157606a8bce855f1d24157455b8c4622120b0c01f02c1144e01c8512899b1dcc26645358c4637ca0b9c03902e5135607287d283a70db40e944c5833e230a1dac0e5076912ce31584c485d3051c17440d785fe035a185c3070fdd06262ad8cf081cb156c0c440d58612039203ec0d500f9051e0a3807c819f033c03e40cd819a01f20a6c14d00f902de05b807c815f02bc03e41898aba01f2056c0ad00f90396185807c816702cc03e4015802a03920a9c01502a5054600a81508027004c0a841558026055207fc01301fd02565248a1b0312025224dc9d90b9a27521dfcf6f15050ede0fe825504ae1a0402443118e6633d211cc6e114c2020454b823905cf16644e442398dc2020454b823919a909ae06c85f116e908e6530902d01b217c42c1847f1a8d020666a86e50db6003404087a10cfe09ac1ca849d036e08e40229068857f29c450b8a530b9a0bb41ad83b6847339ac04182e704723da2128c19716c10206128800d0cfe02043728cd50be20ed42be807f0f4205dc3a682de84a31e84006867f0ea231ac040864113fe034e18882de816b19fc03ac7330935003612886e1016a1e840408cd502ae1b6c35b89ff001a034c5298a71153617344ff8a9b0eee23ac3e188e911822a5454389e5135625b45ff83e11c420db416e81d30a1a1c2429a80750879034e069865919aa)) (q (ReplayFast.packedGroup 6 0x401d8a9880030acc01d800114a5029e053815915920ad40df8d551045029e0108b21175e1b241eb877b09de34fc62982130fee0bbc3dc87d5050a1fc44038827109207d415a80a703150006133802116422ebc36483d70ef613bc69f8c5304261fdc59f82ef136e0f6c3ea87ed103e201c15a813d063a0dd40fa8001031706fc80e413d964226dc1eb877b175e1fdc17785690186212409e818b0395099e59083d700761dec5d784ef1a7e314c10987f7167e0bbc601832106ee007c0b187b90faa1f443f48827019615a4061884912da38c454341cb90963f6c13381ca85672c841eb803b1c3e294a04fcb2107ae1dec2e98baf09de084c3fb82ef05660d2201dc05d04261fdc59f8b2107ae0bbc01c87a3175e1dec27782cf06e22c24581831d1a220a443dc87d50fe21fa440388270076042c62982b5013e0d7409e8e1f0b4e35ac4a488490206070c1e9862d077d0d76038840b1af2212a085ca6b1c3e293201dcb3f05de2c843d182cf06e22c241eb877b1a22084c5d784ef16060a4402c88af0fa21594683810b12c20a1c01d86d682172c841eb877b167e0b3c1b88d1104260bbc5848baf09de2c0c14885651a0e1f5441388070f721fa418e87f718a6032c15a85a71092042c0e18e930ecd0ad61eb82ef074e2b2415a8d78859f0b3c59083d70f461dcc02e877b175e13bc491803914da174c1098a911a7e1a143648a7906260e747c486350faa209c3dc87e91f8a387c3fb8b3f05de0c744c280cb08fe3612167c05d16420f5c3d1877b007229b42e98baf09de084c4918a911a7e1f5441387b90fd23f1470f87f7167e0bbc1b6836f01960c841678349850a2122198c59114a90b7e52686c9148d0a1e1098b2107ae2ebc3bd85d3050e0d2213acb2107ae1dec2e58274850f13bc10987f707ae0bbc14382b310910a1e31986c7050d0b3e01c805d059e2c841eb877b175e13bc10987f7167e0bbc1b88b85161234441488d070fa2153c4a682b2859f348c53642c392ca248c55842878fee32ec34b82868567169c66081bf15910a1e4c883aa80772cfc1eb82ef06e22e1471e803a80bb1e8402e428585223dcc0e1405d850a2c8453e8baf0d920172142c2850a8e0a1a142cb3f16420f5c177828505661dc41ac8baf0ef62c0c18e86b70b96078405d86630eaa18d42be80ab02021aec3d0805c856719fc14342978eaa18fa143c7a100290a1659f8b210e9e1d7400a8a170cfe2ebc35b866303c23a9a133c0710279084e10989a304c31e844d54213967e0f5c1778213017623da109c213131e0144026806d00de013c03582610fb60bbc142826710910a1631189968427084c4c38b2107ae1564685877a84c31d941098987167e2c841eb82ef073a09844c78559175e1dec35b85cb017215f4140c0bb064207845e186690c6a2ba213acb3f1a11098613082678a9e262a130cb21175e0bbc42486210426261c35b82670426261c4c2847f04c1099e1ba8975065209864c185951315084e5908bed0aca17344c78c470156268a0e1c6430385076623f857f0b061d542e58e070ccd074e1ff8b8083a300544f28375153106ce58887368353037459241a1892e143c28a85a882eb32a442441738c52056e17d87c48263033c2bf4129854605dc0344121938a28441a28a5c820329a42e68a4a81bf14fc23e84be8147036c29e409387ae2fea00ac01500bb1ea454a404b918a285a00ac1010e52006c0518a7d0f4a2a6c02589ff07c227941b6801505ba18d4006809303c223c40e681d101be03f481c82df16821d7c3b7805c81bf07446cf86af0a4a1c9c1678e511b7e2b2a049c015002e1ca400d80a314fa18d45e186670902024c13c81748127028c53e8729003618d433384810cc61dbc3b48bc3002a005c3d29039061205d413a81d5069e0d4c0d0842a80970054394801b014629f43d286350126290402582030606198c3b78907065a037c06d842481bf18d433380171a62419c6cf8952802b1ca400d80a314fa18d400a804b0202039414287230e361dbc105853d0cce11e403e404b8e52006c051800d14f90056394801b014629f400687290036028c53e87a51536076400a804b02e629c405580df1ac9012e394801b014629f431a87a513ca0b744ff836d03b20054098809315360f8402581210176037c0e984d117f6101450b82eb02b61e7a06fc0ab0bb6037c067412187c20db416e81d31702101447587c3087a06a409481210ede0e347da82810cc504c654d89ff07c203f4098866317861da43b78a7102e62e042458bfa82e7172c2e68a5301ca11e4067857c8263078432e8b41093a338a00ac7290126028c53e81d914c6040c00d87a5153627fc1f089e506da0b7431a8a41009632d456d86670ed21dbc543806305460a5c0f0849102620aac07e9039130a2d345a0881710a6172c202823f087a085c0d4834f0252035410980148263018c54389ff15362794495896d02e61abc5388bad0e02285c0988261043a103c0d9867483b3272c049827a82b71d7c5d8830712c6039413c81751062056a0d9c3e106ba22744518b21107a1f0c5c082af087a174c3fe81b08203024c83440a381460762058c45f0c82006c520874f01621822051c6410ee6024c394868f0146040446e89fe8203024c25781011fb9028e52980ab014504b622f86411482) (q (ReplayFast.packedGroup 6 0x1c0c6d9404d931601342ca898280a315dc2c0848108f2001c313404d932e01343d189aa809b01440268975011e02444cf811f134e1d9c46c88db11821f0c39a8737021a1c0c35b86c9014e25da058c66d0b01029e4cd89930d020b02046c7511ec2036438d407f853601fa045c3830d02177a035c06d00d501be340858a80db395c0fd80e480d7036c72b82051ec10146026897506fa0d9c1b8897112f625dc17f898b0b2202c44c38e5703f6081405c404f81aa11c4485404d809a269c053899f0f3626aa026c261134601dc13089a306f603144bb88db0f86236459489ab00d601b4027806f009a014448c808f011602341218217043a25ec17f8761117610ec1e583d1080a25fc1a78357168e0e1471940c591b61f0c13089a306ea0432053c9ab00d601b4027806f009a014448c82611346023c048811f134e03144bb837501c6032c05380d30ece264c10b821d12fe266c46c863512f6106c18388c10ec21cd439b83570e021adc35786ad1eaa09dc29180f8818b0c4c13089a3023e269c035806d009e01bc02680511232023c045808d01220dec3b380c511b2236c4608b290f862ffc12188bb08761b2410c821d07a207dc20a884d1001047e3ce89aa821b0f8445d40e380d601b4027806f009a014448c808f012207bc3648b351b521cda069c08f01221aec06940c5818a1d9a069c1b30ecd032e047808b06ea35b2062cb0b19bd02d6238857e816316642c8898701b625c2055c6350391029e01d8d4c813f01f42be40998132174c2e887d481331dec3bb83e50da61f52040c751167901760348ef51675012e52990370037005402e86890f4a2a6c04c83e1013e294c05587a908de29c400d8e1f11c2029c3a7875f057e012c54381e10c4629f40408662814f017400a809f0f4a2a6c04c83e10f52294c0558a711c3e239c1b489cb008a23a44608895152a1a24118890514fa1b245438ebd166a117c0f081791bf2097204fc05d002a1ea400d80b514fa2a1c3118a630f4a2a6c54a86c9013223f450b835b05da0f8455b893911ce02ec6b284728133005402e87a515361a244ff8391166e12bc3a8875306e6285c5438a630f5229f43118a950d920264362809f1ace08145168e57025a272c5618344813f3bd4034847b09f9026600a805d0d1227fc3d4801b0d2a2a1c59b837314fa2a543d28a9b0d92188c53184af142e1d4c495896d1356294c055846f14e204b42e68b010f8a2dfc3bb809905f20bdc234846511d21ed4460886b11e6156c265889880bb41a4520801500ba1ea454a809f0f4a2a6c062874f0ed2298c2728a87019629f405886c9014e27fa065c6610cc612040fe8207076a01a2062c7a515361ea400d8a95002a032c58c877113fe031455c80d314f9031600a80cb0ee20e2c50b8b1913fe1e9454d87a90036027c473882d1d4e078467487a5153600540658771072a272c58c89ff06b20e2c50b82ed11ce20b406283e11b1e3a9c47488c11072225402e87a9152a08ec495896d135629f436481f108c6298c2728dff101a03b408f88791329032e3d28a9b00ba1ea454a8a41002a19fc53e8a870c461b2453184e5014e27fc06588e704f6225423989cb166a0bac06d81e117f1032e3d48a950d92006c00a8779204a0f2c5168ac70602258c03e841281632a1c53e86230f522a545208a6300ba13943af8a170ea200543d28a9b0d92038c05882f50af228b41a08ef4813f0054520805d152a027c53184e5019627fc1c88a870c46124435b810d142e1d7c17f87a5153604b45808b490b2e085c4e58ba701b63c4410f8f60825b224447086490ef207841e58fe6821b027c31186410d6e005407182f5145a1e941a082990dfe13fc2c180db1b9d038e3e28d611122117c324859703c2272c06d8e570eb215fa065c09f150e1adc053c6230922005411d892b12da1e9454d87d3156e0f8444e88e70ec62d2444a84731b36191c17682f308c2260204fca7d0f52020400d405d80ba29f404f80e3014d027e00a85db013e04f4053c7a90035027e0fe820709a901761e285590bb6005432083431a723f646738d1b0016298c09686b71b3e144a01dc05d00762a6404f8b3f07ae0bbc0e8831d014e27940f18cc5124225b4010800104262c845d7877b09de058c3dc8e3f11160a1c06585d90c621fca04fc03b00ba2a64189823b021a43cc04f410d8076017454c8b3f16420f5c189877b21e63442065c0a700422c845d783d70ef613bc14882130f9a0bbc14388491986341a04fc2ef0426029c0108b2107ae1dec5d784ef050a21242a28291167e0c742b48d07013e09d44a4409f814e2c845d7829107ae1dec27780210426027c46540b981ca3d82053cb3f170a00ec02e8a988003084c3fb8b3f16420f5c1778baf0ef6314c69f84ef0002159405385d30172300c190801f0f721f543f48827021a032a05cc0a70fee2c841eb805d0076314c69f877b175e13bc10985d300421f5441382b50b4e201c3dc87e903c200042b286c9167e0bbc42481c30476074453e831d0176032c0ec8e6c814f00042b28b2107ae1dec5d784ef1a7e084c59f80b904ce0084053837521c9029e05c826716422ebc36483d70ef634fc62987f7014d04f631a8bc281730e74590805d175e1adc36483d70ef6172c0008565167e0bbc5368a7901720a0467c400180ba) (ReplayFast.packedGroup 6 0x131c388437f86f61d9c46c88c111b61f0c16e84350eea2eac5ff850d11a62c842e689110b36177215cc37b0ece236459488d316420b740d884fd05720dfa27ec72b0a1a1de40d983e302b113be0d8843c851b1b44146877886ff0dfc66944e5937217344de44e1819a3e72103c67908fe150426a84bf040e011a1f5cb2501b20faa26ac67908fe150477a83110b090cee1038cfa813b027419d4127836a03ec09342cb93de08de52b839f13ad08d611a823705960b346324279845a09e202cc29500b221da25dc6f9019512be33b8008894b0734119448b88363192243ca9715162a44541862b0e062292213c24b0ecd0c0e1818e84878b05b43ef40c9818603240534097890e17bc3b2879d078a025c39080d91e321bbc3b388d31126109c22f85eb1481109e7388595147228d471d8a3a878b17bc3c34097890e1e742f786b70f4e12941e285790eaa15143a8810901ca122c213909501b629f454789ff0c4a1d9c6fd88d313ca212402282ed01fa285c5d6822d0712025a245c5990f3a122c55e44a58d6e121c22f84a5157a03641c8876711a6224c75e8ed2894b117c3d384870f3a12763b388d311262e3224bca5b0b32270a243c79d0176121c1e58177092e17a438d83f707e612742ca8a40893b36ec68289ee892f2c943ce85c70aea120c4ff44878bde1d9424384970bd215e439085510cb21e1a24bc79d0eaa04242ba84970ccd121e3ce85ef0eca121c0848787092f1664592848b81b2272a243c5ef0bd215e4390865d0aa1120e1f580bb0eaa15cc333878703c20f2c708876688fb17cc61285e51e5a2d5c08740cb88fe032c56c44758eaa15f2239c38915ca0d4a237c0e50af90a763b38aeb0c99074e1f083231b4202ec325845f03a5096e022838908de01a4759847104b608b4572888484b7096414e825a88df11ec29c84be863f1a1c18f446d805e29b4233c3311489118e478848288c3236c3e1877f0e5a057222bc7990e9e30aa184c1c3101e089208fc309023d10e61e482c505c110ae23f84bb097e146c22b8dd51dd910960728580883318d42b0441585fe2232209c38f1f350ffe20d84e1168d028e06d80a3120e03921fdc78119fa2af21f5c5830afe30943a080e4824b036c1c780451cd23c44092406d8eb201b219ac0db071e082419a439589020e521edc67b0706177a0c7c421031d0f4e0e88340877f1d5479080e4876b08243408cfa876718d40c8866687570fec33343a98cf233ea0bec0d902f90e9e31e86b2819b18dc31c80cc870f0c1c1c3800a872b1bac3344391937e166452b438d851e0e2e0b28230870f10641704113822615fa174c44b0eed094662a825105d10dd638487e284f309e474a437381aa0a8c0ff8205070a0334572886300110dae3a488d115860dac05e826118ba070a1b4cadf02610d764f7854f13e10d2e6288a4886932c0456186a2814f072c0ac409983660562006c00d014d01360268098858701341614285809a0a121a1c04d1c7d0d06006804d11e50c86006804d1069015e026805680bf013402f40e9809a03a20f5c04d001a07aa05ec00d009a02f20b0c00d009a058218ac04d001a2622168c00d009a379a167c04d1c8d0b06026834a857f003423642b5801a01346c542b3801a39d2013c04d001a009a157c04d001a3e0a14cc00d009a2642143c00d009a1f72140c04d1df909ee0268ef884eb01341f54267801a3302015c00d0055098600682ae848701340068d90848301346e94231809a341a10fc00d0f6d00160068004842700343d841e3801a013465741d1801a1ed20e5c00d0f5d0726006804d155d070e006804d0f7906ce026800d0fb1069602687b8831701343ea4059809a01620bcc04d0fa1058e02687ce82b301343e6413d809a32da098c00d0f5904b653c8c871515047e1a98717069d04365e68a2881f33fbc1a740e38c1629da062ca6b0b9a293205ac1a50c1900c61de875901b602d2006c959001a2532016c83d11b63c0200ac9430e35003601680e312a2153c34889490b2a16644a289330062227445088d912da00344aa8623002a1e744b48b210ece0d643bc884907960c541758dd71275005600a879d12d100564aa86c90f462582006c0150c8211fc0068033818a3bb2018c015006200cc5a4867312aa188423f800d1dd9038e01c896c805f1e8400d4015802a00b64b287a112d900560188033005a24ec00a8955169222847fb40158b3224cc2c889490b2a2514016893b0cf21a0423f8015005d00b601880330b2a16442cc8945129224cc01689551692228446c80d300ee24da069c0db134a01ac022838f036a0ef417f82d1024900b62c889490b3224cc2ca89450d0211fc00a802c805f00bc3408595128900be4b08765126e1a4c1ba847f0b3224cc135802f0cce032e3aa80c58c7218dc098402f806633544ae8e0117a900b606d857f052e160c3ac8667135e3bd200ac1e1002a24ec10180db01ca15fa00ac937006200b41ba87c0801b1d443aa89551baa1984332800d01ca25242c8859312ca24cc3d084a5002900360f087510a8a255410181fd127624dc02380c512ca24140068ead06b2257449f802f0c560bb46e040c5806200b4019859106ea2524120826b102a1be466a8b0112c22f544ae40a785ee2f82048c083010a01ec216404d935601343d089a2811f))))) (q (q (q (ReplayFast.packedGroup 6 0x3944f885e9197a2fac53780bb11a613861f08956896b0cec4ec847f0de233ec4128755041629a42f489f1191229ba19dc68106750f663d18a70871b00bc53681e70ece234c59088930c82244453482e9190e2e3c124838c83df033c03e839a816b02d453841d383de074a13dc0e51332027a0c1c02f096a29b205ac7a314aa02d40178a6d14e20c3c13d87610b2216542cc8a45146626f40c189f100620f620c1c18314d229c4535879d14de3f1459184e087b33d9c06d8ffb070a2234151834f014601e20c1c02f14da29542cc89bd0b2a28cc2c88a4514e209ec53584fd0f3a183c537804f09c2234c2878a1f03060f644ec450f8ec2122c072857d12c6033a272c2770c6a30aa236c50f0306276213dc02f14da29546ac802f14da28241b38a710c0e0c3c5358a55016a244428a8a6f09c209ec50f810114ca11b42cc89bd0c1e1394072826b04e6233a236ca6b14121454537810114ca11b43078cf48a2b1e745384513860e01ec1e2c3c5079102d63c88513010e02d2289c30f14e113f63c68a7089c7154c42444e183ce1452000c00116dd12d6519859514a9128e369816288df0bec159442f834a1ffa110c5611379079e0f385130442291219cc0e5164e027a18ac1fb065611ba110c02f14da0dec1b3837d13b228244de82ff00d5079e4f8802f06e229b20e2c681041213842c581c4830303c41204101805e29b41b389110d92119c53381810ece225c46088a10c46000c11082f711a6234475e8aff18862d245908ac303ce0ce4207832110b610bc709810104920c542b284a308d510be1f2842f02c6139c39b43158d9200bc536846711821cbc3808bff13b21cdc44b8aff03822634311831513e2078475e8a7109c6234c4688b211586409450f830109fa28241b3833d067210bc0808e57096913f63b083831eaa308c18744e3805e29b47b88f010ad626f45048a4505fe395a233c02f14da23644748077204a27642338a1e862b1b241b881e91749089e20781c8830300bc5368f0111a6224c1b38be70302328c1244181922200bc5368281143e3c044698b210d922adc4f883010ef20f8c1e5836717ce059446c88c111a22b0c2718dff11260cdc0b1880d062a2bfc0c08227067210bc207873109fa1cda0c0c02f14da3c0446c88c10d922eac5ff850d0301138e0178a6d1e02234c590889306ce1b243a48be70ef219240b2856c830300bc5368f0111a6229c590889312220a0450f856907c20f941f189f10602138c0c044ed931a0bdc19c44e38d921a9c6438c4b0c4a1c142768159103e21a4271869d037e09920c0c36717ce0d9c780856907c60f941f083cb11a22b0c46c88c111a6224c19b86c903021d2417b864904920c5616781e104763ca400e41818d9237fc3888315116622e4207816310260ce40c0898d044d15b60178a6d0ece234c449828f0d9224443a481c105f22f9c32382d104920e2a2b4c8d3164230ca2b0c02f14da166452a40758d0201d22a8c6210c4629942a5c6810ed9151e55081310ce219bc0de824104262404496453d878a0f0229cc03b16dd14861ce802f14da0dc429c8a6b0a421d9a29cca710a7a060c29c453d94e2276428785398f3a29ba290ca1f11a600ec6bd451b8c5e074228ac02f0ece29b2289c02f066229b2233c02f14da1d9c780837106fa28244f889bd060e119a287c039005e29b4488828114120f64469876706e20df44f889bd05fe119e035846687b30f4401c802f14da2c8401d8c531d0640944f88a690d6e129c10483830c6a199c33b90af00de15d4823418387a200bc536891105ba0dec5f28767003a234c46c88db0aca2c8446087c307b206040c1823089cb164452242238b3226f200ac3010c6a0cdc01c802f14da24441118595046a02f45198bc90e0211fc072827f0b920052253ca65007229f221dc30d1d390e8e35986af182a149464c437f8c721482182c211090d0b6607285790afa11ec3dd8068813f039404f42b98c462d2444d830884530e248238a5700de27ba111c9d9007227920c3c223081a0ce2080c101005e30d45364101805e29b400e8a450bae175448886b70eea1aec36886c9020205e45328635100a1d9c4698b3f030d086639681850641061e53289d9005e29b42cd856d14661a046d789f107460c720c2c435030a10f2068ce8d0ce205e40de8d5480e30dec10e8767158a3a3a00ec37b0ece0b7446c88db11822ca43e1801d0302060c06884351db210ec03883cb0eea0f841e88163116a2eac5ff87fb10e61c042868295057206b434f84e50ec2061c4f68a1b05fe0e147aa828908360d3c162830e830f173419840d186f60b743b388db0f862364460818301a22eac3ba843d030a0604594801d05b2058c3fd81b1020630da0c1c3e52219034615d837b0ece2364460818105ba2ca400e88db0f86234c59080d100e60614207843d0eea0f8c1f08bff0bba05640bc880b100a129c1bd876711b22ca4469889305ba2edc1228229043216540fb8ad314850606367861a803b0074010824481a30aec1bd876711b223044698b210ee613f45ff86d102c60c84182407186f61d9c46d87c311a22b0c46c88c111a6210c59082dd086a3b640ae843b0eea2eac5ff84e90a1a0dfc4848a450bba05640b1817911621fec15c80710306061c0c080d1067e1d2c006821d0b5e) (ReplayFast.packedGroup 6 0x2a5c5458f2514f105be20d8761135a0e244af8f55060e00e4195811503ba073c0cd882b02de109457340ff85c2067c29e40b9816e106c183876100720d5c05c822d05c21e8c2628857032a054205cc761060e106c1ab80390466075405c83c90f461312062d019058e10a40ed85cd17b102de20d83070ec203141ab80b703ae0a241628233005e0314183841b0ec20d5c05b81d705120b14630843b06a239e41c48669021611fc39040b7860e106c3b080c506ae02dc0ea82c507720b8205bc02f00720c1c20d87610f460f2426280b902da054405680b701fe0a9c37e84ff0a021adc1e580c506a20d640bd858118021de41c188e9003a23045458a91150622a44f040ff805e03143d1830708361d8407f8e79079205b409583cb06a20d641ab817b0072131434980b902a208cc05b8087059a16ec26f8f550bf2183c309850319ea397413440ff805e0c1c20d83c902da1d84062835101fe0e0c1c4840302160cec390410b805e325207fc02f0f460c1c20d83c902da0f2c3b080c506a20d641ab817b0072042c26280b902a2326407f80ad1eaa183c3318475003a2a2c54889e11fea2a0a134c4d7003a0cc2085c41b060e00e40428087017208ca07fc32508c5031620d8307007203141e283c0818b1e8c0178761060e00e420d80ff033e0b2416280c507860f2c7518f5504d2097c0bd860f02163d9c1c4848912be2cbc64a410b805e0d6401c838d15ca0624243801d8ece234c590877b003a042a1c6c02f01063ba41cd809f1929031607f80390fbe05bc87e812b060e106c0cf82c51d460d641648f550bf205ec3b080150f46062458b8e3309ae0e14198876711a6210c2d580c5003b007424d4331805e00e400a8a8b15220844342859d18a5076e017909f1515068e31b844f0ccd067e170827d00c61f7a07fc41b060e00e408a827301fd04567dc80b881ff1e8c19883070072106c1958ea3022a0e1407f4115861e3d5413683070072106c1958ea3033e03ec08a81a30015067e3d1830f1eaa3e8407f417b88360c1c01c819f03b63d540bd80b904e60c3a0bdc41b060e1d840bd8357087200bc183841b0ec205ec1ab819f152e00e41c682c5078205b40a880b7015a29842ca8a3f197a40b21c6c1db070f0c3c7aa417b88360c1c01c83d9005e2a5c20d83070072021c289826902f616f487e87df02de0e320bdc0390836021c28982c51d4609a40ed8f5502f6100c1c28327070d05ee01781db0072106c043851304d23d5454b817702f60e1c572838d831240b21c3c95f005e2a5c597902c83b7106c18381db096a0e1c70a82e0870f00e43ef806302da30a414441db833e106c1838761007202e40ea81db06ad02e61e080b90791076e183803908360cac751819f04da0b2400580ff070a04540d1c425071a076c0098b46833f106c01c80850106067c0d1819b0a263d541c3843b03ba3e8439c873b0cc5067e20d83070ec20d5c25a8f551066067c74444b5805e1d84183841b06a20d641ab8217152e2a343808a851c023fc21ffc761060e005c20f90af0c3a113c333820912de3a8c19283fe895f117c4b9447d860e106c236c4e5082f0c3c3cc414f84ee105c0a744679a862722230c0390029115e3118de3204910ee0e786bc884b14ac28f861e87b30b843ef819580c605b40ca438d82f6100a198cfa103463d52195c1d5078a075a16cc63d08750aae00f802106450a6e1558a288037006c54c40a7898e130c05341ef984a07ba14bce510d661abc216852500f5088e38287e280a3160402884810cbe3162110c63d1715028612082f309c50276050809c840319b432b8b3081631d542bb84810161033631c874f019a2b941c284ae81af0c043b083850836035c5a387df06a1079e31b88de8307117c75e410185e60742076c5f508f9031e55e878309f502e60b68012816b14cc383872e802b00bc53683310029028e72e84810cce080c195842480e30e14051403d860602e200ac183148a299c01e801507b229aa00ac02f14da28241b3876711a22b0c53880c714aa005450f8521068a2ce44f889bd01a6276200ac02f14da0d9c3b387010e0629a452a87090e0e236c3e180b503ce101403880f301da06cc3fc879d14de04042308a65036201d400a8f7d13e1079e3cc8c650ea6115c1388ef503dd01c652a88d1158600bc5368b8900e227c40f389d8818f00bc53683670ece2444063855113b202f452a40c7805e29b41b3876711b222844688ac311a624440638bc50ce2276452a84950582212417689f103cf034c111403d94ce0f6401e8a650c46079c28a838d14dd079e0178a6d14ca299c5358337016a145453781e70d92119c44b88c111420934538855b08da287c7aa870109e62e547d7817f131a0c220f7c0e513320b6201ec3d914d629140f7803d0dea0a9c14d8a6f14e211b41448a1e807b29141ec8a6b03de1adc23f8a671dea0c4467a89d901ca00f410089f10c2a0882100c02f14da14845f58a1f11b223048968bab14d21c042458a70807b0b740178a6d06f60784101865b13e237545f5803d16e507be23f802f14da07bc77a831119ea160c4ec875501ca02ec1bd866703c2080c4f88beb0906234c2708a6e83df11fc533802f14da0cec4ec837b096a0804333874f0eae18e431b8297126a07bc0044201805e29b40f082010416)) (q (ReplayFast.packedGroup 6 0x16544e6807513d5048e31a811d13d21e744fe8355033e27e447d84610ec2106c183847d0e3a13cc091876711a62364590884311823a3409589ed12c609440728c3d027e08542018cd5078a42b2095c41b0d2a11842a485cd1c3e3a5c2b383cb02b22d1c61e88690256051c2d585ad087e13d208ec79d13fa067c4fc864111f611841e8828113ce10e44fb8635023a27b42e685f719420df44d88591045104764f788fb0f3a27f40cf89f907a210e44fb8451085217dc3b388d316423a0c35b85cb0502279c070839d1faa18d4230847f00ea33d402784310312199c2c183b3094a0394418849f078a03e429f895b023a0b12228c9f90f3a27f41e8843913ee23ec0cf828113ce181430787910c2627bc0c48595093e27ac23f807509723624023443993fa067c34a8c5301962f5a214c19f005e0384073435593de10a46e88701033e0d5466a859113da09ac87643558c6a067c357843106a910ce33086670d0223c2218c63508fe01d4494442993d61cf40cf436b81e60daa212c31306ee064c01d89c8884715246f18e1e86c7092c11b836305110ffe39884eb0e690fa631a83fe80a7015402940a58e9602921eec523119103ae0d680ea80a3171c02840cd8c6e03321ecc5a30c19004e2d1801282ab168c0aa41518b4605421e4c5a30ac50f162d184da8777168c26f40158b8200521dcc5c3002905360a680148743178c00a439b8bce00520a2c1450029052e0a580148733180c00a43978bfe00521c8c5db00290e3e26c801481a3156400a405780420342029c05300ad0da63a4836881c7038c119418181e60602075c5fd01d50e361b883dc870f16fc0e7435d8b8a07721adcb4f02f504b67e5801a81af04b413940518aee014201cc03901ad032600f80c88663035423940f98ec203e218fc385063d07ae01081ea85a3008c16842cf80420b3a188c06709ed0afe01182be861b3f0c00d40cd877a033213cc30d04f101be1c1806e86130d6c74d428580420a1203dc30700f507161c781c4855b0e440bd40ed861a03b2131ced3032906d6551823681571b9405541939eb20a6a0b5d02d03b9054e879801a82931d847ad40e7829200bc650837d1362032c4f783311dd60d6401c8761002a1e8c1878f5513f22afc54f89791faa14144f4835d13de08ec19b80450a76054c47388e1112a220444f859113da01d44f9820d0d923af40b987e508be0bac25c848d16920ae410b85fd01ce0d4a0a9c9e90ef63b7481285cb13da0c444f9414993fe048e065837d136200bc1ac80390ec213cc21180fb036a2ad41a8830701aa054c0b581228197052406589ff0f4637420a4c03921e5032e4f7833106fa26c47758ca1005e00541ae89ff003a27a454f8193113a2c847418e1f0292165435b844b13da032c4f5419393fe00744f4823b066e1e8c4fb862b13f205247728c2d0cde3fc461788a511ce23ac28482ad086210cc13187e506120e842fe858903250d562c889ec866327f41b881dc805f00bc48b410d805e0432161c02f0585026e017809a81ef00bc07b413b805e04ea195c02f1bb508460178210864b00bc8394319805e3e22182c02f07750b9e017902285c300bc85c42cd805e41ea165c02f1e510b260179026858f00bc1cc42c5805e0e6a153c02f0f550a2601789e084e700bc4914269805e2a2a11bc02f142508ce0178a9083bb00bc54b41db805e28f20ebc02f14bd073e0178a4e833f00bc4fd419b805e271a0ccc02f0d2506560178a82830700bc345417b805e29e20b7c02f0d1905a60c18578825b24242c8890c814b16a42d6818d0149027e072807d013e0fa42bf4117805e2a5c5158a7b072e278a08ac6871565044e0178f3d0332284a07fc02f0e4103161838d81103902e6017889f0f7e1d9c1aa401d816e106c1838761007202e4041801d06ae05a416283c10792215c0b68150803b00bc05c8039010e106c28982c91eaa0b1412f87a30c1e007454b8305005e0314751401d805e02e401c80870836144c1648f550c1e0b14751801d018b0e142d88c94803b00bc05c80c50ec200e4043841b0a260b247aa860f058a3a8c183801d162e0e24244857d192900760178761060e02e4062875b016e302c01c80870836144c3d19019058a3a8c1ac827304be00542ae839b0a5a17143b38451099a0b2c469819f02262e942a788491ba20c6400e40c5805e02dc01c80870836144c1648f550f46406430982c51d460d64139825f002a02cc072844f08aa257c82f8117071214b425c80c51fae194448782370b2a0c1205cc02f060e106c0cd83c3079602e401c80ff0ec204540ee875b02de097c19580b7032a2a5c53c85b913c205ec3bc870111ce3d5444a812d20be142a0cac3070072106c05c80ff06563a8c0cd83c307961d8408a81dd0eb6097c05b81cf070a257c7aa8701032a158a0e7c02f060e00e420d80b901fe0cac75183590ec204540ee875b02de097c0e7839b01f62b9c0eb841683370c1c01c841b017203fc1958ea306b21d8408a81dd0eb605bc12f81cf03361f7c573806502d63dec1c381d7805e02dc38087192032067c1828a96833f302c3b388d3114e1a6c4ee8a751bf627da0b7c039033e2d1c0b787de833f106c3b089ad0712257c7aa8701060e00e408a825f016e0f2c2b1817b032b042417383910b323c944e1417b805e) (q (ReplayFast.packedGroup 6 0x1ea047c9ff02a63e8a040c0a7151d018e3ce87a700360b240318007005e17bc4ff8a1705da02c453e80810ece1a54469808f025b05d409f8f1908be14da058c5e908fe09ac5928482811f17bc34c80bb01b2134c78c408596760fec797408193fe2a3c09680a71afd018e84b801a80a33cb40cb833b1b7a1e1a024c58308be04fa016cd17005a05dc1f98ea103dd00b678c874d00c607ba003c79d00a2001c2f98207005a096406d80b107e20f2c02481570352160c23a87a708be34e4430861503221272016c79d005a0bfc02880070be60fe41fb80ff08f6017404080850672160c3aa89630f4e1b9c193808f03aa0e8a087c435086e06b40d740c78f26289a016c79d00a20fc41038a17005a272c50b8a2d068a298a042c0070be60fe41fb847b00ba14fc19c80d1002e1e0c28183bb0a4602140dc859e80a317bc3ce80511e3203743c386b71a26081c02486990b06031c22f81e1053a29f204bc6490c8e07cc403885f1b3a16a42ab8555043d014602880970bde097413d857d0b063c8c23d87a717450246136810f0122004a12ec5c70bd1025e0248097040d08be20f815080a317bc3c3805101fe06a606d8601045e160a090c121144d01460d4805084b3036c1b240b1800e0fc42e386f3090202c41d58580845f113c492418392c61b6c199406584b20954343808880930cbc2f7804901b6160c23d879d059101261bb85ef040e030418a832f00ca019c1ac825f040e03041af805d06ee1e9c38d80490306097412c822f11f10dde2f7832f040e097c17f8359082a0cb41bb80c0865f081c12f82ff06b2001c20a832f065a0374034820501810dde0fd833884bb01240c1825c86bf1d44072806d06a708b408f4323867201a212fc11306c6055e03686008287087c40840a78626054c53e8625003615143b388d31092224c4538b210d2a03b405389e5155a050a053c31301fa0bb450b82f314fa189405381e10c921ae40a1c7a71529029e072822d14fa1b0c00d81090eb21d443aa81df04be029c1d889ad07124252076c4c9156e2a6a053c62501a21a5407281bb125603b43c386b70d361a7405381570dde050a09fc5ef00362a3c09f8a7d0ece234c4498175088a1e1a0bacb3f062603942a283cb064602ec2c1847b1e5a03f40ba43238626006c6828323177603f417681e113ca09e450b413f86262a3c0a9801b0dc204fc520847f090504fe09f801a835f06bc15a4227881a089a19dc6fb00d230942be81770f0d095e12a82570d0e012213bc5cd0b6d099e0a2826714fe0532133c38f0c761ab203ac0750001091e13b871f0d5d064e13387b303a103ce07980f1058502fe13981b3058602fc0ac409d808a1a0429d8c690a3a315a019c39101a233d2000c7330bd21ccc67a86810e663bb40198001003602740198001003610c423380330002006c2e58ef51c1e0cea04ec35906fe18dc3998cbd126a02b43ab874f0c421a0421585cb0066000421890f106a6085c117824719f61adc02d8c61078e027444e8263028619c204ecb21084a1ddc4fe40338d021ccc23f83b5154a1d5c3368581135e1402000c4610862000c1d9803303260d7c000854f14b6297404e876711a6231c5ec435f8862098a000c1930066000c21883b30e660ddc1af801d000210a478e400195120004512437785da3c7424b435fa16a100a0c9c00308620ecc230873304d2088c0ca81d70c56153c0c9801d046e0bb46ad8ec68327075c2a7819504d218ac21884291bc60c62019c00308620ecc23084390a9e0ddc1348195033618ac1af8033003a064c2d9831886ef000c1bb89b31382270c4e2801d0c561aec0c985b3175d10e60eb8377137510c63408045085500ce340873308fe08dc01989b288530bbc6dd90630535100e6ad8bd8876711840ee8a61151a2a144e4854f06ee3c7417682ef0753285400e8a2a856739a407f415b82b60aca1aac8e711c211bc3f241bd837a066a128c58f03ad08a62298d288447088c3d1801a8447014c106c1dd040f1e7400d4129854604a43f741e783ae06f62cb81da83170cbc1998209058d051e33d820916ce0804334413385da0a6c00e823681df079c03e40e79076313421d40cb84ce05e204cc133013100d64e28a4d07a200d204ec09d14b902a607f8071208d027652d86bb14c1023e08f80b306a5014e13486bb046500d61be803480071e740cf80530f4627e4047820d13e611844fe86c900060d640178ca108521d840738791184608bc4f7834f13d2153c17584ce800723ec047819f13ea27cc3d189f913fa1b241068ba508c22f9c2e685d10ba61d9c4698b2111b2230444986471142156c3bc83e30e7a05e442e85dd08d6000c1674053811e118406587a313ee067c4fa89f3041a23ec4fc8dd108821d9c7d78ba511a6236446881bd1126229c460824d1586014c7308af509662eac0f984c71002202c40f81b30396089413281370816155c17c809d01de02a209fc5950211032e0cf879d019504ae31582b71ef1048e315870b161d047608e826b0975047610384d50dda0ea205bc5cd0bed023e3d189f5033e23ec4fc83550f3a27f408e89e9024627dc06580b71dca18ac21c8767011e279c5ec83e507c6234c46c84e9114e2304450818b0d36088c621857a82470d540cf89f5024600bc4f387671e6a27bc0cf88fb017a) (ReplayFast.packedGroup 6 0x2240bc8aa100c6186418d80bb03c207642a1415f8222000c1b8802d001e00a429c8a26801f0c1c003841b0ec211844b1804b01ca122c61e8acb0e3a07a40b683c5001d044601481a88113086c10c815f02c5005601483890312068c06a822d03fa00541a689ad01121d440888254831f310c0c7419f841a067c14d83d705de19040ca802905c22d3447388e103c21f9442086630cce18bc23f8199047604c40fa81391ff1068e072823c831f060433a409385de024a09ac21d11a6234405e884915861c1c1b5833c804316640b2401f803e00845ac88fe80e7153c03985fd026a347208ac5391445040684e8a3a80971d845cc800680531e8c00d8029031e43ba014c18f13de012c0178ca1020200a47ea4101809632840c789ef005e009c7ea81010d0e096c2f88114831f0dc40254137845a0eda025c7a30095037e2308165034605ac2a7862b026d02762c8818e805319e42a08101005201141c4852901be184403481b70139089612881ce844716540b3404b8096006c111811d203d088e3d1802d003504562a08687008a045412d851d1ddd00760c685a8800f001c00e4215800e31ba103c00710e90256003809483f3001c1c941f1800e07e20f7c0071a5507a6003821483bb001c23b41d5800e38320e9c00707e9071e00390188373001c18c41af800e0c120d6c00712a506ae00389268353001c15341a3800e2a320cbc0071429064600389c8831f001c5284175800e2a4a0b5c0071509059e0038a3e82cb001c5304153800e0ff20a7c0070801051600386fe81db001c53d40cb800e1bda062c00713c502860038a2a811f1b54251402d800e00b448a8a7b13e629cc0508a770ece234c46c88db16422cfc45087c31a7e023c230812f105e05e40d281630ffe40ac55b821914ae153c550806315520c6c08382851e160b74053c18509dd02863d1808f94fa00b60138565005a118400180cb01da1d9c469889316422cfc5ad808f105e029c6cc804d156e2044369817903a6059c52e408f805a000c06580ed0ece234c44988d916520314003823b0ece234c4498b3f15260e345ad88db0f86236445088c10c461184530854f1e1a212409b8d9714560bac1768a150ec2106c08b830f082e31142798acf0ce226840bf8495011e028208bc41b0ec22c5c5c340c5800e2a4c3118003004e278c3cb835d022e37bc6959019042e087422f8a150ec2106c1838ea3018a0d5c16280fb0b0613cc307879881db1e8c01640cb800e2a143d18144805b009c2b2813f005a27fc3b388d311262d6c0a28a95014f188c3b388d31642366444986c917ce1f4c59a8779049207a40b280cb071500b6003813f02a6009c2b28a870c461d9c469889316422cfc5ad815713fe00ec0768ab7170228b436985cb02d603440168231014e0ee41b08715072e285c0a7800a82d71d9c4698b21156e1b4c311889302ae08ec417804d02f2204453181678ece236445088d30c46153c6cb884905da018c2498c1f113608920abc6d50ef20a3c32440a18ece234456188d91142234c31180a1183e0ae417682c11091054e4ff813f004e1d9c469889316422cfc0e989e4828b3eac5404137800e234c46888491c520bb41d4412f8d9e17445ec4117800e045a013c137028a05ec0cf82330036009c00381dd039e11842e6817b032a188c364877711ce225459a83170655009e119800703ba073c23085cd032a188c364819f16fe1ddc23288e711d223ac44a889f11822cd40f4802704220dd449c82f30ab60abc16181ab025e059a0a5c3e703e236920a2c007026e05144f68a4714a23eac5264145800e051453d89f320560dc45f285cd094d051609b814508c2000c1b8876711a62c843ca812c828b27fc09f8fab152904fe0038a9a826f1e8c09b801a8267001c1778132826f04dc3d18a52826f1e8c781402d828a1b74016412d800e05aa08fc5490dbd046e203884f086a06c416d842e8233088c6f28268820f1d1428d88488203150408a40fd8ec21814187818f1ecd03664448194800f1e7400340af8cee08240d180ae80bf119416881cb05b60f3c0c2805e819f119416881d10532173c1a08d7c81630c7c82340a782960e641dc409186ce285a003c0070095023e16a82b707be01661ff8058810b071c112405f90e2017a040c23b0331016602c873480bf017c14a82b50e6d01fe104819880f700340e1406385e20402028c1371751013e2048d68805b099c0a58714802b08b41c489ad0e9e077a003c79d0f4e018c2f780070592013c00a87550ea20394016847f0b061d04028826b07d61a940348f310a7e07340838d8107ba22b2028c2c90bde00b423f858300ea0054072875100c6013c00384dd058a345c750811f02ee075468983c70036151407e8a871e3a2a3a016c02d003501260f08c3a805b001c00a8545059200b44ff815314fa03f45168767079a234c0538849167e04fc3228da0805b005416485ef000e00b44ff815314fa1d9c4698081014e04b2016c01501ca1d442f780630592001c02889ff0102029c016804880a30d641a98ca0802b006c00380630592005434c80bb011d00562f7857908e211ec34c85e9009e3cb43c3807f010a03640678051067601ec04882a5054214ec1cb80150c3e08a408d8119097a3d240b7407f8af211c423d802d1a2e014203dc78700fe)))) (q (q (ReplayFast.packedGroup 6 0x3bd4191401597ce1b242e58168801f0c4c001c02902221184001800f005e00541068273042208cc0ca823705da006401381cf0c821e542e6842311ce23a447584d10a3218b4317883911821f0c06181cb0426200400f862f007607d41b4802d1c4100ee76c8e8d005b1c1c113401f8d9e1b4406440198222000c0078015046e0bb40ca8029046609cc106802f08c2075c2a7801902f6007c47388e9105a20e4433889f0fca23047538309030e2404310862d0c5e078401681db0922165c01d80b5038603cc4028261132a07d43358e8c8077076c0f0817b032a08cc10686b70d9e1b44333803b017e117c403848f0a661f2c02084a8805b188448082ed030e09cc106847f0cca199c34086b70512388413087070385007e00a81110006003c10680290466065411b82ed08c2075c2a7801902f60844139802f1a7e2adc5c0882f0d6e014c367863502f20564402801f03b61244016862d0c5e0744078803b17a620a4561887d048617ec2c6403b83c207d40408662805b1f9458f88550111007e00a811108c2083400180291702003c1198195046e0bb40eb854f003205ec55b80530c6a172c35b801f08fe33d403a86f10866242c0c480e5046a16d4359841d078a07a41e0401f802a0444001800f041a00a41198195046e0bb423081d70a9e00bc166829b047600ec20388370d622b845c4890101e2007c473882d0fca04c4753401f8222000c00a820d0076214c0078237005208cc1088273005e118455b882f0d9e046a00cc62308b9005600a812d020e0056007802f005a04440018461005200540d5816b02ea065c5f582ed02ca037c2a78595047218d409a81670652031200ac1110006003c00a8a0d05da0f84017802d1e02018430c88d303c202ec59081d9221d005600a811100060f84007802f005a19042308beb025e2f9446988d911b6174c5908b3f118222843e18d3f156e007c0b1817901121fec00c87450636013c16e81eb087a061478581b0809f0a1402b40198e920bb403187430cdd005608880030052003c50882ed07c200bc0168f010c32018446980bb03c22c840ec810080231c0c35d81410e1a310c132400f8222000c0508011001e0d641b6828906de066c00c829b05de1a540eb8195005208cc106821108c200540e784230f2a1734316862f11ce2384475882d10821fd4028804f00e604e42a685871af901ce1068029046600ec45e8e8d0c5e18b413981cb02620f540ac86cf06ea0eb429882c2809f0bbc3848707022a33bc16140198ec2106c183811706a2105c07d84f2802b02840888003001e0dbc0cd836d0512004434a846103ae153c0ca802904660834108827305360bbc01d8457117a05ec21881db0032239c47087e510821fd4316862f00a20054746815f193a0a647e385ab0b5a209c2fd88590995005614d80290466083410887090e0e0c84161882102723f1c1928283080a3bd400a401981420444001800f06de066c0eb820d05360654230836d051200a4119854f05de115c0bd8431002218d455b8b810d6e172c0c481a3002a035411681fd0f221e3c7e681df0d5a120413788091dde01a2007c0110142075c0ca80290466083410881110ec2000c230800f004e073c3ca85cd11ce23a4475889f11821f0c2c9819b00320a6c20d830708da1c042798aa11d1a05fc07d804f06a2108c5fd83890c5e032414482dd07fd013e550874905e20bcc428866f092a0b0a00cc11108c2028410685cd03ae000c014879511ce164c47587c311c22104440854f032a08cc1088273066e0bbc0498051009e108c061862d0c5e064c120821306821fac07a40118222118405081d70a9e0654001802904d204cc003864f0371003e08884610142075c2a78195005208cc106821104e61d84001801108360c1c007817b0c461b241cf8ab90ec61f4c14488e7106e227408b87e51b4a052c20b82f30e02151a008c11108c202840eb854f032a00a4119820d042209cc001829b05de00ec429887f113a013c039819b002200640a988e7105a1f9418e862f032609041a08e3482a702840eb8195005208cc106821104e6044400184611a7e2adc5c0882f0d9e02240b18159154207240e584950c5e19ba039c0a1041a00a41198195022211840eb854f0536000c177845702f618d4108803b10a6013c45e81530d2a09cc03988e711c220b43f28841160618b43178051022a3a340af819f0d6e1b9466a8bab1dea06dc0be8289034605540ce801482bf17442e9815905323f4a08ac20d0e0e0c841618821027235e4564407382060284106802904660654088846103ae153c00182ef08ae05ec01d889d10a608441398d3f156e2e0441786cf0112172c0b181591542068c3fd881f10d206ec14c81cb1f8e2114423882d0fca1f9c581807305090286050812d0142041e8908029022211840018d7509ae0f841b88beb025e2f9446988d911b617342e98b21167e210c45087c31486242469f8ab71f8a058c0ac817901121fec4348aa100c6212418d8107050a3c2c039c07305ba13ba050c11100060dc40168461001e0454050816517d60f34177854f11a6037c4248b3f0c6a08e46d081e10cce11fc11141158222000c1b8802d001e057c08a811100060f841b8802d08c22fac0978be511a6236446d85d316422cfc01d88e311421f0c69f82ab143a) (ReplayFast.packedGroup 6 0x1c3c0f0802480c7000c06d82590b063dec22f88ee80af005c80580278006185420a82a307de009a01ac0172016000c06d80d11cd215fc1cd83a108e201a47bd81ff029a0c42017c003002e0c04035900a805b000c0fd82788047015c48f40178006005c1ac802f0182044c01182090cee1cfc0e98177029e0a7c09b810b01de000a011c00f00f2005c01780c1047600d4230808100c6008c01686c90066112447388e911c212841be807f112a227c46088f5136a26e4311888f166a3af42ad854908ca05cc1aa8084804700bc07f8003001e005c017811301820d641af856500f2018c04080350ec208ec23084a100fe0d4c039906500761c94311827b003201742e590a305063fb45bf807d11ce23a44708023087e225412687f506fa26ec2a78ec702e60bf41e9809680f300bc00b837d0321018e3d18034805f005c03c9113002e01e41258063005e00d203cc00300c6071419a809100f2005c2cd8367140502460018063038a02a203cd049002d018e00b80632226000c031801704960bfc01a835901b6185420a891303fe01e4103814f029203e40b88049061e13c2031c01700c60244825800301b601b403580931ec215f42bf83bd089a104a049c00300c6005c03b844b01b601b47b0857d0afe104c2e5845f07961df4473889506ce2ef2048c01700c601940444085900221c40f9829518090196069800280c7000c17f806b208e000c17f806b025a000c01a87a305fe01ac2308d751832018c47388e911c2225444f88ab16b6378400182ff00d630641e8803522421e8c6ba8461023e0cdc11d801706b205cc22b86c90c462cd475e876305fa078422f80651b5a2b5436c8085098e050a032c003008a049c07e82ff00d61d84070800b0a7604ec24684990ce6085c19880651d29018e76e8062806b06a400b8035012102261b381b480ef0d9c0cb4035802e0d6403b80c1006a444a043c37b13a900d600182ff01b6105430a8071122606b41518207039a3d8403480490ea203440db8541069e187c01a8c2080ef000c17f801700ee0df40c8806b016101de03b810b000601dc058408186fa26fa03bc003002e0bfc035807f0006005c1ac83db06be0bfc03580ff055a01cc03b80190d0e150402e85cb065a074c17283cb04ae1d1c3bd82170e0212b203fc37d138101de001835f05fe01ac07f807304f6017400c822d05ca095a03ac075000500ce019877680eb036c18181a280e71b140014063a04a291a02dc00307060d7c8574057962a1afa01dc7250d920ab201ac08701060f62019c5cd0885009e0018ef504b201a200bc017004e0082018c493048204f42584027802e05941118017025a000c00b816b006200fc01387670c2a105446981e1035a224c0f7845f0251009e001806b035d005e0198017004e042a016c035144d009e00184a1005a015c00b802708c2040c0e2876711a6236c59087c31aea018c02d8edd0075018e0018461019a0e1460c8edd00061d8417f8461012a275474183d116c23e6435b83c9080a25bc1a7403b8076292202dc02d00b61d9c46c8b2911a62c8400b8a231206286c50089d11d2e159c5dc821d051a01860b182bc80b72a0451380c713be259c5084057802e00b401384610ece234c5908fed0b9a286c5239025149900ce823801780ae03fc0018033005a015c3b388d11586005c19a84f90d5216540fc40338006015c019801680af005c016847f0ece234c590805b00ae000c23f8cf513a60efa02dc0030b963bd444181a680af005c01f9064802f00b43b388d311a22c845618fed0b96005c02b835b00b604843649025005a288c4da8a1903e2165c22f828a80b7000c06d8e690abe01b42ca84f880af005c016876711a62c847f685cb01fe012600180db082a39a42c181ad089e121200bc02708c200b43b388d316423fb42e985d10b96224c4688ac311b2228446084a1003e06ec00b835b00ae0124090405780060d6c2508fed0b9604943548049a04a012200bc02d0ece234c5908fed0b96007c0dd84a1004e11842e985d11126236445088c1002e1c94024805700b64094539405b8ece234c44985990212005452b4057a04a26fa028c00307060d4a024c00f16b6288c5108ec30c46156c59a81570bba0b3a00bc003003e005c1de8615082a39a4092825906e60e1410781cd0796051407c88310091013e77a8cf4809317843b340419666000a017c761005d00fe001847f01b632f42c180e5077e016c181403b93aa28143558966805f000c1c282ff0c2a105406d8203040e0024072858108f22b92016c7a3004f04fc0018027005a00bc4958a2d152a0a042fb8a170b9a294c0389096805f000c0168027150e28b41e8802f142e338c17a90b313ca1f84547862b0846294c19a89cb023a3952017c02f016e294a017c00307a224ac394864107b6279403b85f711a6236446d85d10ba62c8459488a10f863a0c038811d1396290401f802f00760d0c0b1812b0246072201dc2d705220912019c07101fd00b6016900a805f102c46a402d8006009c068803307220aca010c021032100a6001848100ce18d43718029077e0172014c0030e2601fc3334027827e298c1158a7d0ece234c4498a2d0bee234456185cb00062a1c3118a630b2a166452089cb01a6036c3c4858300923fea00fc27b00050066001820503f6)) (q (ReplayFast.packedGroup 6 0x1d8461e8120806f02fc0498028805f019c04880b4804f021433d812f072a1be405880d0802b00540118020802b00bc0128461004e008c00a80c10ece234c46c8893164223044508b5b006e2f642e68a4d1372291c52489d50ab616842ee403780460ebc3648de08063025c064841b0ec230f40728128802b009c017816f0046011c060876711a623644498b2111822d6c0188015137e276c5398a770b4201d45d5401580461c9407f82631d7a005422f8dd48063008c01d402f8f460092013c027005b008c0854027804a1184013823b0046005c0168c0b000e044c80d8bd911a623444498b21114e0ab42e985d10c92055c00781c1037e1f142a785a50d3a296a016c025004e08ec0118017005a0ab4011901b11a6224c0898b21005e188c131402f88c22f642e985d10c92055c00781bb01ca00ba016c09700fe00b402d841b0ec2045c31d8351082e00dc279402f97b21d9c2e588d3095e15e2013c023004e1ca401d4027804600943d18724804b425c011c02302ca00942ca8167007e0272012c02302d6008c013802500ee1d9c469889311a2236c3e1802f018a018c0ba88d911822ffc0ee850d02ca2b0c45080ed032e06ac10e8aff007224c45a481e5081e0be4018403991da3af4273803880c7008c01780c5004a009c03b876711b61f0c4688ac311b2228446980ed032e05d40d586cb0d9a00e4206840f02d6188c10e8bc516920594383849300f624c201cc023004a05d416e81ab002e0e747cc815d018500be01181650b2a059c032812c804f008c09680170046018c01a813e8047005c011802f004e04f409c80391212021c52189d51492294c3b3803511a623645028b21118202f42ca80758e0e177201cc13d005e008c2e685911e3e2f6201ac09700f2001c20d876106a203c4279848b082e2b94185803902da0542013c02f0046005c054802700e2092c5ec85cb00ea160c24080be804f02a40178023004a005c04b80270262092c2e587670b06234c46c845f16422ca43bc83cb023a078414e8a7714e63bdc5058ded13b500be0118017012e08ec0358035005e0234099808917b100be00b8097005e001c20d8761022e03c42798416811b118401740238206028404680230496109c46988d916422ca406b81390d9e1b446b180a7036a44842cd80619d2e0182053c0250142008c125808d019a029c5f2842711b22ca40818a430b2a04da066c08d08c2402a011c08d0142008c35b801700f2033409e900b000e3a8c02583c912dd02360508023004a005c038803f0332038c35d8d7300ae02ac04640e3804a0402050c023006b042408a904680471adc0128017012e071c09d8143004601e4751841b0ec20d4407884f3044225bc31d8ae4804704f409d80250206092c3b388d311b2234446d88931652228456187c3004600d436486d11dee295c5058a7313b6153c2ca8bb9043a04d4021823f05ee1f2440180a0806b224c0118b21038e1a5453b89df1502284452e80e30daa1b4c02689310c46087445b86730a2e124c387800d05620aec0ae8178804f005c013803482870094638413d88c2018c805413b804a005c04b806b05be04e43648f50827300946ba4137852624245268a0513aa29241f286cf00c301845dc40a78496009408185cd0ba2174c3ba8909149a28144ea8f010da20b7446d81a50f861ffc0534133804a17342e885d3121229345028a47070e0d2c524836711a623644688ba511262c8446088a11586055c2ad8163001e089c276413184962f62057c4930019000e057800281cf039c001412f828e000a095c3bf000504a60c18002824b0d7c00141238316000a090c27f0005047e1f48002823b2de4001411b8402000a066c0cd000500e601c80028147028c0014115838a000a01ec03d00050446552800280e301c40014109866a000a083c883000503f6209800280df01bc001408b8116000a035c06b000502ae055800280db01b400140fb8cda000a07cc24f000503de20c800280fb01f400140f58c2a000a079c3bd0005003e00782ce81e3187400140ef81ee000a070c1d50005037e6b3800281bb2a9c00140dba1a6000a06ad0a30005034e734800281a33dec00140c98596000a063cf670005030e0078274817f397400140b79cb2000a05ace5f000502c606e80028153036c00140a585fe000a050c00f03ed027e0078380812f0c04001409587da000a049c3ef000502461058002811f080c00140858412000a040c1fb000501fe1c1800280f30e1400140258f46009480f405780060c0431a8235179209fa012c025007e402a012c13f004a1044001802f004a015c125876711a62c84449801701b601e4734858301ca117c69c844f124a367c63e407980060c042e58ef505d20fb44d786e904e232442168297013e116c293406380060e440688e6880af00940178411006b000c1c280170602036c30a84151226078410782a30796397477a85830abe117c69c84ff074e112c30b8c7a804b00bc00b839d094200d402b824b004a24ac53e830d14a6234c46c85490b9a164459088431142377c5ec8e970da6023c5438be3034a219431187f10342212422380a4804b000c0178057049600d4394801701b61d9c46988d9125629f44f28a17150e224c5908b291142188c6868bc517c6013428b88b700c6172c2f68b831ef6) (q (ReplayFast.packedGroup 6 0x1adc0cd845f005211841a385cd0eee239c43d88390ade02ec08280d113520a6a000c02d002a001400380090512000408482e68013005c0168015005e09a4029800301b208da003c017005a00540028003000e0b34004819901ee02ac0588093007900260168017002a000c00382cd000a015c3a8847f020e013a003c015000a04240cd86350a96079a002c021002a005c0178003046e06540bd801b0d92188c2308007073a00240e785cd04ee2dfc3bb82f905ee119423488e711d2238410f8005113e2304455824d0fea209c437855b0586002c26587030d420042005c0170b9a152400e8b68801300540178017000e025c0bd86c9000608dc0ca800904d21c0c29a828900d6003400582e6801b005c0178015005a000c003809702f61b2411b8195001209a43818535051201ac089875501ca06ec040800d11ce23a405c88ab042e3ccc0a0400d805e005401680170042006c23081d70a9e05ec3648003046e065400482690e0614d43118b832066174c2e883e302f2003c3248b9d112200345808aa0801700bc00a8017004205ec3648003046e065400482690e0614d414484a1003611840eb854f0c4601cc00c805d0506002c4498b21109223940268806801700b400a802f002e0084003809502f61b240ca800904d21c0c0658623113a22f42ad81191aee0b4c5af82a9004e23a2004c017005e00540038097032a05ec31186c90036000c11b81d700120a241b182dd0a6a0874380800b0026078406480bf012a024c2f6805d01a606f2009c017005e1b243248b45047d002601180ff002a001c0ca817b0c46006c00480e501020b6410b800b0e021c74338841d113a2c8400f400b805a03943a8875508c23194110841f042a004c07c4009812e01cc02e801904e20254094878b0781001e00a8017005e008400d846102f61b240018237032a0a6c086902507a2101c3c2845711ce23a44708763112a227c460884115fe156c1d281bf03c5000e00a800303b60894001800b00e203fa001c017002a00bc00580a5005211843b08025039e1734001877711d22304004829b000e106c31a806f05122eac380846c801300bc00a80170052118401281cf0b9a000c3bb88e91182002c0ca800904d222a401982888013005c1e8802908c200943b0800b014a2d841e48031021600bc00b801500161b8c012802908c202943b08b610006073c2e6877711d2230431a806f05120f245ff852f00f2037400480b715ca197c22a84b6806300bc00b8015000600a42308025039e17343bb88e91182002c31a806f05122eac38082dd014a1d845b088eb0f861ab44b78459016600241ab83591d51000e0168017002a0094014800b0d6e014c0188003053500c60168017005e0054010800b00a618d4037828905ba065401486cf0da21aec35b8461004a073c2508edd11ce23a4470889f11821fd4018873503ae2a8401a8d3b053100d600b85cd16d235f428882e3099500ae0b180590056141c2d44031805e005c01085cd0a921c0438387090d5a13045b485a9031a0262012c02f002e00540148761001602940ca808b08fe0a2416e80350062046445e8b21000e0092018cb61020e00c40954035802a00b400b86b700a604ac5b04033822a042a005c015032a05ec00d862308c2002c01980ff08c200d407080488067005400b802f02f6073c04d88d6804b3a0c14d400b806e042c0168015005e005c0058289006e066c1bc804705ba05bc250819502f6188c364801b0aca009414d80070836007c47388e911d6225444f88c10f86191c2ad8bff1b4e139c0f6401f802a00bc00b817b0d921de43bb83cb0b9630f400f4025802e00bc36490250066009201bc017005e008400a801b08c2075c2a7800b051206540bd86230d9200d414d902507a2009422b88e711d223843b182fd05f6225446087f515fe34345ff81e109ce03d406781ce806723a422f88c1095612fa005c00b0216005c00a802f00361d840058051033611840eb854f00fe06540bd86230d9202940928073003e017400c85cb01b6037c06a87771d8e0f2c14d807d11ce23a447582fd05f61d8c075843f113e23042ad82c28017005c00a802f0042006c23081d70a9e00dc03f823b094206540bd86230d92029419b8103006a01ac022829b0066073c09383d1004a115c47488e111d6002c3b1846508d20bf417d88c10fea056c3e18505019e20fc02a809f00bd00de3b08421018d00c666a8ef50162160a017c02d002a08ca016c7a30053005400d402791563b52012c0171b8a3a0a011c0a900da01ac0698f6101e615fc22680fc804300541394017802a0832001c46100960f2400140158046008400a802c8007012c3b0841b0c6a025c123800312de105c1ab84f3023e02ca00ac025002a008c00b80970052001c0138755023603ec09185810bda02fa013c029004e005c0128007002a008c80d88d3164200c4017800101fd00c61e580bf0ef217b435b80a2804f005c0128007002a009c0178023022600c2017c017002a00940038023058e00bc230809702460324058808f006e039c11780ac806f118404b83c1078609f4056808302a100c600a8017079602fc5f284810dd6172c09585788053009400a8023002e025c31a87a3006e00e409180b1005203dc66a8069012209c401782a904a600c201cc0970836) (ReplayFast.packedGroup 4 0x2a000c0ed80010449000e0168015002e00bc0108001039e00143208003046e0654250800700a609a4004862b051204540cd8113005211842a485cd04ee1ddc17c82f711ce23a4475887b11561f0c25986d9098e130c10982bf044e15bc76c8161021d001e00a802f002e00842508001039e000c11b8195000e0a241b1821d005211842e681d700161ddc47388e91072227c4608bff17560dd4286800d0386098413b80af0ce5003600a8003046e103c35a400b802a075c00081cf0b26005400b802f00420a240ca800306c600a436786d103ae00041a38461039e08dc005800d0692238440a8060801b00bc00a8021032a000c11b821d05ba10340068839113e2f1433a818f0ca9003600a8017004200bc0018237081a00040e785cd110e22fc47387351d2e00aa005c015005e008435b80050c6a000c01481d700020d1c0ca8237051208741b187010e0e1c2435684c1001a002c41c889f050e0cfc3a482f7030219ca005c015002e0084017802908c2000c1b18001039e065444380e900160c82006c0150042005c01781950e121c1c36786d100060d8c1448001039e08dc20782270366058c3e38e970086239c40c8bb8800f005c00a80050c6a00040e78003046e02140778681008204541ac811118ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466004 : (runProg 6 (evenMask 217) (s2466004,get4 s2466004 0) p2466004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h63 h64 h107 h112 h115 h122 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466004 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z878,Z4063,Z878,Z878⟩,(R Z1531 u96 96),(R u112 Z2411 112)⟩,⟨⟨(R u71 Z310 71),Z3719,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),(R Z4154 u115 115),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1736,Z2689⟩,⟨⟨(R Z526 u107 107),Z3910,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u121 Z1249 121),(R u70 Z1951 70),Z2806⟩,⟨⟨(R u7 Z688 7),Z3988,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1399,(R Z2168 u122 122),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3519,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z4083,Z913,Z913⟩,Z1578,Z2488⟩,⟨⟨(R u1 Z376 1),Z3789,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1099 70),Z1799,Z2729⟩,⟨⟨(R Z575 u108 108),Z3932,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1294 u58 58),(R u71 Z1997 71),(R Z2853 u115 115)⟩,⟨⟨(R u71 Z729 71),Z4008,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1445,(R u44 Z2243 44),(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨⟨Z162,Z3589,Z162,Z162⟩,⟨(R Z975 u52 52),(R Z4112 u63 63),(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1644 1),Z2541⟩,⟨⟨Z428,Z3829,Z428,Z428⟩,(R u71 Z1144 71),Z1852,Z2759⟩,⟨⟨Z610,Z3950,Z610,Z610⟩,Z1353,(R u112 Z2054 112),(R u128 Z2902 128)⟩,⟨⟨(R u1 Z800 1),(R Z4026 u115 115),(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1476 u125 125),(R Z2323 u125 125),Z3335⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3641,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1019,(R Z4130 u107 107),Z1019,Z1019⟩,Z1696,(R Z2588 u122 122)⟩,⟨⟨Z469,Z3873,Z469,Z469⟩,Z1193,Z1905,Z2784⟩,⟨⟨(R u6 Z650 6),Z3971,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1379,(R u121 Z2109 121),(R u121 Z3038 121)⟩,⟨⟨Z845,Z4045,Z845,Z845⟩,(R u32 Z1494 32),(R u112 Z2359 112),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z4068,Z886,Z886⟩,(R u32 Z1536 32),Z2422⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3739,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z4158,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1744,Z2693⟩,⟨⟨Z538,Z3917,Z538,Z538⟩,(R u121 Z1257 121),(R u7 Z1965 7),Z2813⟩,⟨⟨(R u7 Z697 7),Z3994,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1409,(R u44 Z2179 44),(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3563,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z924,Z4087,Z924,Z924⟩,(R Z1583 u96 96),(R u57 Z2497 57)⟩,⟨⟨Z391,Z3805,Z391,Z391⟩,Z1105,(R Z1822 u52 52),Z2742⟩,⟨⟨(R Z579 u108 108),Z3936,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1309,(R u71 Z2003 71),Z2859⟩,⟨⟨Z739,Z4012,Z739,Z739⟩,(R Z1452 u61 61),(R Z2297 u61 61),(R u128 (R u112 Z3307 112) 128)⟩⟩,⟨⟨⟨Z189,Z3596,Z189,Z189⟩,⟨Z981,(R Z4117 u115 115),Z981,Z981⟩,(R u1 Z1655 1),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z440,Z3837,Z440,Z440⟩,(R u71 Z1152 71),(R Z1874 u5 5),Z2764⟩,⟨⟨Z619,Z3957,Z619,Z619⟩,Z1367,(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z809 1),Z4030,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1480 u125 125),(R Z2328 u125 125),Z3352⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3661,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1032,Z4135,Z1032,Z1032⟩,Z1710,(R Z2593 u122 122)⟩,⟨⟨Z478,Z3877,Z478,Z478⟩,(R Z1214 u96 96),(R u6 Z1920 6),Z2788⟩,⟨⟨(R u70 Z661 70),Z3975,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1383,Z2124,(R u128 Z3083 128)⟩,⟨⟨Z854,Z4049,Z854,Z854⟩,Z1500,Z2363,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,Z4073,Z895,Z895⟩,Z1545,(R u112 Z2465 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3775,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z4162,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1754,(R Z2697 u115 115)⟩,⟨⟨Z555,Z3921,Z555,Z555⟩,Z1263,(R u7 Z1973 7),(R Z2832 u63 63)⟩,⟨⟨(R u7 Z706 7),Z3998,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1416,(R u44 Z2226 44),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3569,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,(R Z4103 u107 107),Z935,Z935⟩,(R u32 Z1592 32),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z405 65),Z3818,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1120 7),Z1838,(R Z2750 u125 125)⟩,⟨⟨Z586,Z3942,Z586,Z586⟩,(R Z1319 u122 122),Z2014,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z761 u48 48),Z4016,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1456,Z2304,Z3319⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3614,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z992,Z4121,Z992,Z992⟩,(R u65 Z1676 65),Z2570⟩,⟨⟨Z453,Z3858,Z453,Z453⟩,Z1158,Z1883,Z2768⟩,⟨⟨(R Z628 u69 69),Z3961,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1371,(R u57 Z2078 57),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z826 65),Z4034,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1485 32),Z2337,Z3375⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3689,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,(R Z4139 u63 63),Z1039,Z1039⟩,Z1721,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z490,Z3901,Z490,Z490⟩,(R u57 Z1225 57),(R u70 Z1935 70),Z2794⟩,⟨⟨(R u70 Z670 70),Z3979,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1388 32),Z2148,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z863,Z4054,Z863,Z863⟩,Z1514,(R u112 Z2368 112),Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3510,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z4078,Z902,Z902⟩,Z1572,(R u112 Z2476 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3783,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),(R Z4166 u63 63),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1773,(R Z2721 u61 61)⟩,⟨⟨Z564,(R Z3927 u115 115),Z564,Z564⟩,Z1274,(R u71 Z1988 71),Z2840⟩,⟨⟨(R u71 Z720 71),(R Z4004 u115 115),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1426 u96 96),(R u44 Z2233 44),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3575,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z950 u115 115),Z4108,(R Z950 u115 115),(R Z950 u115 115)⟩,(R (R u32 Z1611 32) u64 64),(R u121 Z2523 121)⟩,⟨⟨Z417,Z3825,Z417,Z417⟩,(R u7 Z1129 7),(R Z1847 u108 108),Z2754⟩,⟨⟨Z599,Z3946,Z599,Z599⟩,(R Z1344 u59 59),Z2038,(R u128 Z2887 128)⟩,⟨⟨(R Z786 u96 96),Z4021,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1462,Z2313,Z3327⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3620,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1001,(R (R Z4126 u107 107) u115 115),Z1001,Z1001⟩,(R u65 Z1684 65),Z2579⟩,⟨⟨Z460,Z3862,Z460,Z460⟩,Z1176,Z1895,Z2778⟩,⟨⟨(R u6 Z642 6),(R Z3967 u115 115),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z834 65),Z4039,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1490,(R Z2351 u48 48),Z3382⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3708,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1048,Z4150,Z1048,Z1048⟩,Z1727,Z2685⟩,⟨⟨Z503,Z3906,Z503,Z503⟩,(R u57 Z1232 57),(R u70 Z1944 70),Z2801⟩,⟨⟨(R u70 Z677 70),Z3984,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1392 32),(R (R Z2164 u108 108) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z872,Z4059,Z872,Z872⟩,Z1526,Z2382,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3489,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z4065,Z880,Z880⟩,(R Z1533 u96 96),(R u112 Z2412 112)⟩,⟨⟨(R u71 Z311 71),Z3733,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,(R Z4155 u115 115),Z1057,Z1057⟩,Z1741,Z2690⟩,⟨⟨Z527,Z3911,Z527,Z527⟩,(R u121 Z1251 121),Z1952,Z2807⟩,⟨⟨(R u7 Z691 7),Z3991,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1403,(R (R Z2169 u108 108) u122 122),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3521,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,(R Z4084 u115 115),Z916,Z916⟩,Z1579,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z379 1),Z3792,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1100 70),Z1800,Z2736⟩,⟨⟨(R Z576 u108 108),Z3933,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1295 u58 58),(R u71 Z1999 71),(R Z2854 u115 115)⟩,⟨⟨(R u71 Z730 71),Z4009,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1449,Z2276,(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨⟨Z163,Z3591,Z163,Z163⟩,⟨(R Z976 u52 52),(R Z4113 u107 107),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1647 1),Z2548⟩,⟨⟨Z431,Z3830,Z431,Z431⟩,(R u71 Z1146 71),Z1860,Z2760⟩,⟨⟨Z613,Z3952,Z613,Z613⟩,Z1355,Z2060,(R u128 Z2903 128)⟩,⟨⟨(R u1 Z802 1),Z4027,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1477 u125 125),(R Z2325 u125 125),Z3339⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3642,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,(R (R Z4131 u63 63) u107 107),Z1022,Z1022⟩,Z1699,(R Z2589 u122 122)⟩,⟨⟨Z471,Z3874,Z471,Z471⟩,Z1196,(R u6 Z1912 6),Z2785⟩,⟨⟨(R u6 Z651 6),Z3972,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1380 32),(R Z2112 u107 107),(R (R Z3050 u107 107) u115 115)⟩,⟨⟨Z847,Z4046,Z847,Z847⟩,(R u32 Z1496 32),Z2360,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z4070,Z889,Z889⟩,(R u32 Z1537 32),Z2424⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3746,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4159,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1745,(R Z2694 u115 115)⟩,⟨⟨(R u44 Z540 44),Z3918,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u121 Z1258 121),(R u7 Z1967 7),Z2818⟩,⟨⟨(R u7 Z700 7),(R Z3995 u107 107),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1410,Z2185,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3564,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z4088,Z925,Z925⟩,(R Z1584 u96 96),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z396 65),Z3806,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1113 7),Z1828,Z2745⟩,⟨⟨Z580,(R Z3937 u63 63),Z580,Z580⟩,Z1312,(R u71 Z2004 71),Z2862⟩,⟨⟨(R u32 Z742 32),(R Z4013 u63 63),(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1453 u61 61),(R Z2299 u61 61),(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨⟨Z190,Z3602,Z190,Z190⟩,⟨Z984,Z4118,Z984,Z984⟩,(R u65 Z1670 65),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z443,Z3839,Z443,Z443⟩,(R u71 Z1153 71),(R Z1875 u5 5),Z2765⟩,⟨⟨Z622,Z3958,Z622,Z622⟩,Z1368,(R u57 Z2072 57),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z811 1),(R Z4031 u63 63),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1481,Z2329,Z3357⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3665,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1034,Z4136,Z1034,Z1034⟩,Z1715,Z2607⟩,⟨⟨Z481,Z3879,Z481,Z481⟩,Z1216,(R u6 Z1921 6),Z2791⟩,⟨⟨(R u70 Z664 70),Z3976,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1384,(R u44 Z2128 44),(R u128 Z3085 128)⟩,⟨⟨Z856,Z4051,Z856,Z856⟩,Z1506,Z2365,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z4074,Z896,Z896⟩,Z1546,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3776,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z4163,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1760,(R Z2698 u115 115)⟩,⟨⟨Z556,Z3922,Z556,Z556⟩,Z1269,(R u7 Z1974 7),Z2834⟩,⟨⟨Z709,Z4001,Z709,Z709⟩,Z1417,(R u44 Z2227 44),Z3255⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3570,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z947 u115 115),Z4104,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u32 Z1604 32),(R u57 Z2506 57)⟩,⟨⟨(R u65 Z409 65),Z3820,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1122 7),Z1841,(R Z2751 u125 125)⟩,⟨⟨Z590,Z3943,Z590,Z590⟩,(R Z1320 u122 122),Z2017,(R Z2883 u64 64)⟩,⟨⟨(R u112 Z769 112),Z4017,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1457,Z2307,Z3320⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3615,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z995,(R Z4122 u63 63),Z995,Z995⟩,(R u65 Z1679 65),Z2571⟩,⟨⟨Z454,Z3859,Z454,Z454⟩,Z1163,Z1886,Z2770⟩,⟨⟨(R Z631 u69 69),Z3962,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1372,(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z828 65),Z4036,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1486,Z2339,Z3376⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3690,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1041,(R Z4147 u115 115),Z1041,Z1041⟩,Z1722,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z493,Z3902,Z493,Z493⟩,(R u57 Z1226 57),(R u70 Z1938 70),Z2796⟩,⟨⟨(R u70 Z673 70),Z3980,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1389,Z2150,Z3158⟩,⟨⟨Z866,Z4056,Z866,Z866⟩,Z1516,Z2372,Z3458⟩⟩⟩,⟨⟨⟨⟨Z35,Z3512,Z35,Z35⟩,⟨Z905,Z4079,Z905,Z905⟩,Z1573,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨Z368,Z3784,Z368,Z368⟩,⟨(R u70 Z1093 70),(R Z4167 u63 63),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1796 u107 107) u115 115),(R Z2722 u61 61)⟩,⟨⟨Z565,(R Z3928 u115 115),Z565,Z565⟩,(R Z1291 u58 58),(R u71 Z1991 71),Z2841⟩,⟨⟨(R u71 Z723 71),Z4005,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1427 u96 96),(R u44 Z2237 44),(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3577,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z4109,Z951,Z951⟩,(R (R u32 Z1612 32) u64 64),(R u121 Z2531 121)⟩,⟨⟨Z421,Z3826,Z421,Z421⟩,(R u7 Z1130 7),(R Z1849 u108 108),Z2755⟩,⟨⟨(R Z601 u5 5),Z3947,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1345 u59 59),(R u112 Z2042 112),(R u128 Z2890 128)⟩,⟨⟨Z792,(R Z4022 u107 107),Z792,Z792⟩,Z1465,Z2315,Z3328⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3633,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1002,(R Z4127 u107 107),Z1002,Z1002⟩,(R u65 Z1685 65),Z2580⟩,⟨⟨Z463,Z3864,Z463,Z463⟩,(R u32 Z1178 32),(R Z1900 u69 69),Z2780⟩,⟨⟨(R u6 Z644 6),(R Z3968 u115 115),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1376 32),(R u121 Z2098 121),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z835 65),Z4041,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1491,(R u112 Z2356 112),Z3384⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3710,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z4151,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1730,Z2686⟩,⟨⟨Z506,Z3907,Z506,Z506⟩,(R u57 Z1234 57),(R u70 Z1947 70),Z2802⟩,⟨⟨(R u70 Z679 70),Z3985,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1393 32),(R Z2165 u108 108),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z873,Z4060,Z873,Z873⟩,(R Z1528 u96 96),Z2393,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3491,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z4066,Z882,Z882⟩,Z1534,(R u112 Z2416 112)⟩,⟨⟨(R u71 Z312 71),Z3735,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),(R Z4156 u115 115),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1742,Z2691⟩,⟨⟨(R u44 Z531 44),Z3912,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u121 Z1252 121),Z1958,Z2810⟩,⟨⟨(R u7 Z694 7),Z3992,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1404,(R u44 Z2172 44),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3522,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z4085,Z919,Z919⟩,(R Z1581 u96 96),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z385 1),Z3801,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1102 70),(R u44 Z1804 44),Z2738⟩,⟨⟨(R Z577 u108 108),Z3934,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1306,(R u71 Z2000 71),(R Z2855 u115 115)⟩,⟨⟨(R u71 Z732 71),Z4010,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1450 u61 61),Z2281,(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨⟨Z187,Z3593,Z187,Z187⟩,⟨(R Z977 u52 52),Z4114,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1649 1),Z2551⟩,⟨⟨Z433,Z3833,Z433,Z433⟩,(R u71 Z1148 71),Z1866,Z2761⟩,⟨⟨Z616,Z3955,Z616,Z616⟩,Z1357,Z2064,Z2904⟩,⟨⟨(R u1 Z804 1),Z4028,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1478 u125 125),(R Z2326 u125 125),Z3341⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3644,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4133,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,(R Z2591 u122 122)⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,Z1202,(R u6 Z1915 6),Z2786⟩,⟨⟨(R u6 Z653 6),Z3973,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1381 32),Z2117,Z3052⟩,⟨⟨Z849,(R Z4047 u63 63),Z849,Z849⟩,(R u32 Z1497 32),Z2361,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,(R Z4071 u115 115),Z892,Z892⟩,(R u32 Z1539 32),(R Z2434 u107 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3756,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z4160,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1746,(R Z2695 u115 115)⟩,⟨⟨(R u44 Z543 44),(R Z3919 u107 107),(R u44 Z543 44),(R u44 Z543 44)⟩,(R u121 Z1260 121),(R u7 Z1968 7),Z2819⟩,⟨⟨(R u7 Z701 7),(R Z3996 u107 107),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1411,(R Z2196 u59 59),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3566,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,(R Z4089 u63 63),Z926,Z926⟩,(R Z1585 u96 96),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z399 65),Z3816,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1116 7),Z1835,(R Z2747 u125 125)⟩,⟨⟨Z583,(R Z3938 u63 63),Z583,Z583⟩,(R Z1317 u122 122),Z2005,Z2863⟩,⟨⟨(R u32 Z745 32),(R Z4014 u63 63),(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1454 u61 61),(R Z2301 u61 61),Z3317⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3606,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z986,Z4119,Z986,Z986⟩,(R u65 Z1673 65),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z450,Z3841,Z450,Z450⟩,(R u71 Z1155 71),Z1879,Z2766⟩,⟨⟨Z625,(R Z3959 u107 107),Z625,Z625⟩,Z1369,(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z821 65),Z4032,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1482 32),Z2335,Z3372⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3668,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,Z4137,Z1035,Z1035⟩,Z1716,Z2610⟩,⟨⟨Z484,Z3881,Z484,Z484⟩,(R u57 Z1220 57),(R u6 Z1923 6),Z2792⟩,⟨⟨(R u70 Z667 70),(R Z3977 u63 63),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1386 32),(R u44 Z2130 44),Z3087⟩,⟨⟨Z858,Z4052,Z858,Z858⟩,Z1512,(R u112 Z2366 112),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z4075,Z897,Z897⟩,(R Z1560 u63 63),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3778,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),(R Z4164 u63 63),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1763,Z2700⟩,⟨⟨Z559,Z3925,Z559,Z559⟩,Z1270,(R u7 Z1976 7),Z2835⟩,⟨⟨(R u71 Z714 71),Z4002,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R u44 Z2231 44),Z3256⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3572,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z948 u115 115),Z4106,(R Z948 u115 115),(R Z948 u115 115)⟩,(R (R u32 Z1609 32) u64 64),(R u121 Z2519 121)⟩,⟨⟨(R u65 Z411 65),Z3823,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1124 7),Z1844,(R Z2752 u125 125)⟩,⟨⟨Z593,Z3944,Z593,Z593⟩,(R Z1321 u122 122),Z2023,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u112 Z772 112),Z4018,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1459,Z2309,Z3321⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3616,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z998,(R Z4123 u107 107),Z998,Z998⟩,(R u65 Z1681 65),Z2573⟩,⟨⟨Z457,Z3860,Z457,Z457⟩,(R u32 Z1172 32),Z1889,Z2771⟩,⟨⟨(R Z632 u69 69),Z3965,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1373,(R u57 Z2081 57),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z830 65),Z4037,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1487,Z2346,Z3378⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3691,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,Z4148,Z1043,Z1043⟩,Z1724,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z495,Z3903,Z495,Z495⟩,(R u57 Z1229 57),(R u70 Z1940 70),Z2797⟩,⟨⟨(R u70 Z674 70),Z3981,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1390,Z2152,Z3178⟩,⟨⟨Z868,(R Z4057 u115 115),Z868,Z868⟩,Z1517,Z2374,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3515,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z907,(R Z4080 u107 107),Z907,Z907⟩,Z1575,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨(R u1 Z370 1),Z3786,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1095 70),(R (R Z1797 u107 107) u115 115),(R Z2725 u61 61)⟩,⟨⟨Z567,Z3930,Z567,Z567⟩,(R Z1292 u58 58),(R u71 Z1993 71),Z2846⟩,⟨⟨(R u71 Z726 71),Z4006,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,(R u44 Z2238 44),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨⟨Z141,Z3579,Z141,Z141⟩,⟨Z952,Z4110,Z952,Z952⟩,(R (R u32 Z1613 32) u64 64),(R u121 Z2532 121)⟩,⟨⟨Z424,Z3827,Z424,Z424⟩,(R u71 Z1139 71),(R Z1850 u108 108),Z2757⟩,⟨⟨(R Z602 u5 5),Z3948,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1346 u59 59),(R u112 Z2045 112),Z2892⟩,⟨⟨(R u1 Z795 1),Z4023,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1466,Z2317,Z3331⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3635,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1003,(R Z4128 u107 107),Z1003,Z1003⟩,Z1687,Z2583⟩,⟨⟨Z466,Z3866,Z466,Z466⟩,(R u32 Z1181 32),(R Z1901 u69 69),Z2782⟩,⟨⟨(R u6 Z647 6),Z3969,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1377,(R u121 Z2100 121),(R u121 Z3026 121)⟩,⟨⟨(R u65 Z837 65),Z4043,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1492 32),(R u112 Z2357 112),Z3385⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3716,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),(R Z4152 u63 63),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,Z2687⟩,⟨⟨Z512,Z3908,Z512,Z512⟩,(R u57 Z1235 57),(R u70 Z1949 70),Z2803⟩,⟨⟨Z682,Z3986,Z682,Z682⟩,(R u32 Z1394 32),(R (R Z2166 u108 108) u122 122),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z875,Z4061,Z875,Z875⟩,(R Z1529 u96 96),Z2395,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,(R Z4067 u107 107),Z884,Z884⟩,(R u32 Z1535 32),(R u112 Z2418 112)⟩,⟨⟨(R u71 Z313 71),Z3737,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),(R (R Z4157 u63 63) u115 115),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1743,Z2692⟩,⟨⟨(R u44 Z534 44),Z3916,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u121 Z1255 121),(R u7 Z1962 7),Z2812⟩,⟨⟨(R u7 Z695 7),Z3993,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1405,(R u44 Z2177 44),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3524,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z4086,Z921,Z921⟩,(R Z1582 u96 96),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z386 1),Z3803,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1103 70),(R u44 Z1817 44),Z2739⟩,⟨⟨(R Z578 u108 108),Z3935,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1307,(R u71 Z2002 71),(R Z2857 u115 115)⟩,⟨⟨Z735,Z4011,Z735,Z735⟩,(R Z1451 u61 61),Z2283,(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨⟨Z188,Z3595,Z188,Z188⟩,⟨Z980,Z4116,Z980,Z980⟩,(R u1 Z1653 1),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z437,Z3835,Z437,Z437⟩,(R u71 Z1150 71),Z1869,Z2762⟩,⟨⟨Z618,Z3956,Z618,Z618⟩,Z1366,(R u57 Z2067 57),Z2908⟩,⟨⟨(R u1 Z806 1),Z4029,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1479 u125 125),(R Z2327 u125 125),Z3351⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3654,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),(R Z4134 u115 115),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1707,(R Z2592 u122 122)⟩,⟨⟨Z474,Z3876,Z474,Z474⟩,(R Z1213 u96 96),(R u6 Z1918 6),Z2787⟩,⟨⟨Z656,Z3974,Z656,Z656⟩,(R u32 Z1382 32),Z2122,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z852,Z4048,Z852,Z852⟩,Z1499,Z2362,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z4072,Z894,Z894⟩,(R u32 Z1540 32),(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3763,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),(R Z4161 u63 63),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1752,(R Z2696 u115 115)⟩,⟨⟨Z554,(R Z3920 u107 107),Z554,Z554⟩,(R u121 Z1261 121),(R u7 Z1971 7),(R Z2830 u63 63)⟩,⟨⟨(R u7 Z703 7),Z3997,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R u44 Z2225 44),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3568,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z929,Z4102,Z929,Z929⟩,(R u32 Z1589 32),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z403 65),Z3817,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1118 7),Z1837,(R Z2748 u125 125)⟩,⟨⟨Z584,Z3941,Z584,Z584⟩,(R Z1318 u122 122),Z2011,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u32 Z751 32),Z4015,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1455,(R Z2302 u61 61),Z3318⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3613,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z990,Z4120,Z990,Z990⟩,(R u65 Z1675 65),Z2568⟩,⟨⟨Z451,Z3854,Z451,Z451⟩,(R u71 Z1156 71),Z1880,Z2767⟩,⟨⟨(R Z627 u69 69),(R Z3960 u107 107),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1370,(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z824 65),Z4033,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1483 32),Z2336,Z3373⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3670,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1037,Z4138,Z1037,Z1037⟩,Z1720,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z486,Z3896,Z486,Z486⟩,(R u57 Z1223 57),(R u6 Z1925 6),Z2793⟩,⟨⟨(R u70 Z668 70),(R Z3978 u63 63),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1387 32),(R Z2142 u58 58),(R u128 Z3096 128)⟩,⟨⟨Z860,(R Z4053 u107 107),Z860,Z860⟩,Z1513,(R u112 Z2367 112),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3509,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,(R Z4076 u63 63),Z898,Z898⟩,Z1571,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3780,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z4165,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1768,Z2707⟩,⟨⟨Z561,Z3926,Z561,Z561⟩,Z1271,(R u7 Z1977 7),Z2836⟩,⟨⟨(R u71 Z717 71),(R Z4003 u115 115),(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1423 u96 96),(R u44 Z2232 44),Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3574,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z949 u115 115),(R Z4107 u115 115),(R Z949 u115 115),(R Z949 u115 115)⟩,(R (R u32 Z1610 32) u64 64),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z412 65),Z3824,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1127 7),(R Z1846 u108 108),Z2753⟩,⟨⟨Z596,Z3945,Z596,Z596⟩,Z1322,(R Z2033 u48 48),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u112 Z778 112),Z4020,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1460,Z2311,Z3325⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3619,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z999,(R Z4125 u107 107),Z999,Z999⟩,(R u65 Z1682 65),Z2577⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,(R u32 Z1174 32),Z1892,Z2776⟩,⟨⟨Z633,Z3966,Z633,Z633⟩,Z1374,(R u57 Z2083 57),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z832 65),(R Z4038 u107 107),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1488,Z2348,Z3380⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3696,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,Z4149,Z1045,Z1045⟩,Z1725,Z2684⟩,⟨⟨Z501,Z3904,Z501,Z501⟩,(R u57 Z1231 57),(R u70 Z1941 70),Z2800⟩,⟨⟨(R u70 Z676 70),Z3983,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1391,Z2161,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z870,Z4058,Z870,Z870⟩,Z1525,Z2380,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3517,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,Z4081,Z911,Z911⟩,Z1576,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u1 Z373 1),Z3787,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1097 70),(R (R Z1798 u107 107) u115 115),(R Z2726 u61 61)⟩,⟨⟨Z574,Z3931,Z574,Z574⟩,(R Z1293 u58 58),(R u71 Z1994 71),Z2847⟩,⟨⟨(R u71 Z727 71),Z4007,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1433,(R u44 Z2239 44),(R u128 Z3295 128)⟩⟩,⟨⟨⟨Z161,Z3581,Z161,Z161⟩,⟨(R Z973 u52 52),Z4111,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1640,(R Z2537 u115 115)⟩,⟨⟨Z427,Z3828,Z427,Z427⟩,(R u71 Z1142 71),(R Z1851 u108 108),Z2758⟩,⟨⟨Z609,Z3949,Z609,Z609⟩,(R Z1347 u59 59),(R u112 Z2048 112),(R u128 Z2896 128)⟩,⟨⟨(R u1 Z798 1),Z4025,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1468,Z2320,Z3333⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3639,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,(R Z4129 u107 107),Z1004,Z1004⟩,Z1693,Z2586⟩,⟨⟨Z468,Z3868,Z468,Z468⟩,Z1190,(R Z1904 u69 69),Z2783⟩,⟨⟨(R u6 Z648 6),Z3970,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1378,(R u121 Z2107 121),(R u121 Z3029 121)⟩,⟨⟨Z840,Z4044,Z840,Z840⟩,(R u32 Z1493 32),(R u112 Z2358 112),Z3386⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3718,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1054 u69 69),(R Z4153 u115 115),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1733,Z2688⟩,⟨⟨(R Z522 u107 107),Z3909,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u121 Z1246 121),(R u70 Z1950 70),Z2805⟩,⟨⟨Z686,Z3987,Z686,Z686⟩,Z1395,(R (R Z2167 u108 108) u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z876,(R Z4062 u63 63),Z876,Z876⟩,(R Z1530 u96 96),(R u112 Z2410 112),Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466004 ok2466004)
