import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141303956185273) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 14362386518) (lf 3422871587) (lf 3422871587)) (lf 46734143692867) (lf 53332555767885)) (node (node (lf 385055) (lf 3162391) (lf 385055) (lf 385055)) (node (lf 128104984289445) (lf 14362484822) (lf 128104984289445) (lf 128104984289445)) (lf 119311039013061) (lf 1585320401457250336)) (node (node (lf 47830433718291) (lf 3359043) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 131953878499386) (lf 16040583343) (lf 16040583343)) (lf 14966989007) (lf 62129454243881)) (node (node (lf 981886983818403986) (lf 3359079) (lf 981886983818403986) (lf 981886983818403986)) (lf 1414163272302936090) (lf 1540282755446358038) (lf 13429788190295175299116))) (node (node (node (lf 1597603) (lf 3129438) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 16912523388) (lf 55528894341157) (lf 55528894341157)) (lf 125907840344261) (lf 121510733455517)) (node (node (lf 270353) (lf 3178785) (lf 270353) (lf 270353)) (node (lf 58827831861283) (lf 16912621692) (lf 58827831861283) (lf 58827831861283)) (lf 58829979607107) (lf 9445746397716005191888)) (node (node (lf 1253401) (lf 3490121) (lf 1253401) (lf 1253401)) (node (lf 1080961229026295952) (lf 125358553464916) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 101553901283135817486237712) (lf 136905372803301)) (node (node (lf 14832345243) (lf 3441009) (lf 14832345243) (lf 14832345243)) (lf 8389107771) (lf 123709622509721) (lf 132507192090855))) (node (node (node (lf 1122439) (lf 3227907) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 14228185172) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 56630151012419) (lf 1826911)) (node (node (lf 82814444134824463330082835) (lf 3244331) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1417261) (lf 102265856147496) (lf 1417261) (lf 1417261)) (lf 1053962173398212802) (lf 1876069)) (node (node (lf 119307280490633) (lf 3375445) (lf 119307280490633) (lf 119307280490633)) (node (lf 1387141674136125460) (lf 126458467762266) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 5704933443) (lf 1925227)) (node (node (lf 10805829787) (lf 3391869) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 9150593986187708924056) (lf 7583965233))) (node (node (node (lf 368669) (lf 3244301) (lf 368669) (lf 368669)) (node (lf 783718705347707014) (lf 2031751) (lf 783718705347707014) (lf 783718705347707014)) (lf 8486466157489704943750) (lf 105784551419033653416149022)) (node (node (lf 86321931657363) (lf 3424567) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 119858847760436) (lf 3288719403) (lf 3288719403)) (lf 14832771277) (lf 57731273252903)) (node (node (lf 10404224882845128286226) (lf 3342685) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 20804059158) (lf 128658296356966) (lf 20804059158) (lf 20804059158)) (lf 12544200348022960848916) (lf 7584178253)) (node (node (lf 53328528777241) (lf 1187845) (lf 53328528777241) (lf 53328528777241)) (lf 21475229728) (lf 122610245001371) (lf 1153054011328954544)))) (node (node (node (node (lf 286739) (lf 2072701) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 15033475168) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 46734412161093) (lf 68725987057693)) (node (node (lf 1302673) (lf 3375385) (lf 1302673) (lf 1302673)) (node (lf 128104984289417) (lf 15033573472) (lf 128104984289417) (lf 128104984289417)) (lf 128106595131529) (lf 141302345490653)) (node (node (lf 2080563219) (lf 3178821) (lf 2080563219) (lf 2080563219)) (node (lf 62125695688745) (lf 117661166649416) (lf 62125695688745) (lf 62125695688745)) (lf 16040714443) (lf 57731139051561)) (node (node (lf 4093878299) (lf 3506535) (lf 4093878299) (lf 4093878299)) (lf 105016045559963) (lf 122610110881991) (lf 7584211051))) (node (node (node (lf 172037) (lf 141304224751857) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 1187975) (lf 99517145063587) (lf 99517145063587)) (lf 8412634141899923931268) (lf 139103322218709)) (node (node (lf 1319057) (lf 3178789) (lf 1319057) (lf 1319057)) (node (lf 129204361732267) (lf 109961363914776) (lf 129204361732267) (lf 129204361732267)) (lf 113813212455107) (lf 9445746397715736690848)) (node (node (lf 10330320810210796666888) (lf 3244363) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3557187619) (lf 16644735060) (lf 3557187619) (lf 3557187619)) (lf 132505178595529) (lf 136904835899561)) (node (node (lf 12684861589) (lf 3539313) (lf 12684861589) (lf 12684861589)) (lf 68723570860077) (lf 136904298930389) (lf 132507192058031))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 3154452519) (lf 14630838362) (lf 3154452519) (lf 3154452519)) (lf 98531217785703672605851654) (lf 53332690034719)) (node (node (lf 84672462880915) (lf 3178801) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703013) (lf 119858042454056) (lf 3288703013) (lf 3288703013)) (lf 6241755211) (lf 55531981545509)) (node (node (lf 6789122479188201341064) (lf 3490133) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447573) (lf 138553095848026) (lf 103916265447573) (lf 103916265447573)) (lf 5839151123) (lf 7181459531)) (node (node (lf 10671579287) (lf 3506557) (lf 10671579287) (lf 10671579287)) (lf 1135011022429913260) (lf 51133398278171) (lf 132507192074449))) (node (node (node (lf 1417361) (lf 3162383) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 10201735192) (lf 1384489) (lf 1384489)) (lf 40136939708425) (lf 123710025162959)) (node (node (lf 117108525670547) (lf 3359035) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 128654940913716) (lf 7449468971) (lf 7449468971)) (lf 5436465227) (lf 13208364209916567371814)) (node (node (lf 102815008792731) (lf 3375457) (lf 102815008792731) (lf 102815008792731)) (node (lf 136901614280857) (lf 131957099724906) (lf 136901614280857) (lf 136901614280857)) (lf 121510330671253) (lf 7181475885)) (node (node (lf 123705863954589) (lf 10201636888) (lf 123705863954589) (lf 123705863954589)) (lf 5033730115) (lf 120960977551514) (lf 203416228479026)))) (node (node (node (node (lf 1204357) (lf 17181941980) (lf 1204357) (lf 1204357)) (node (lf 93469629776035) (lf 15436128358) (lf 93469629776035) (lf 93469629776035)) (lf 97926681079912863791333380) (lf 105181121531399715726917660)) (node (node (lf 1433735) (lf 3522841) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 15436226662) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8560226109437932765320) (lf 141302345490641)) (node (node (lf 87421443301523) (lf 3162439) (lf 87421443301523) (lf 87421443301523)) (node (lf 7583703081) (lf 126457259802696) (lf 7583703081) (lf 7583703081)) (lf 8781650092566125297862) (lf 128108608659657)) (node (node (lf 6241394717) (lf 3539307) (lf 6241394717) (lf 6241394717)) (lf 104466222637210) (lf 14430036119) (lf 7584211023))) (node (node (node (lf 1220741) (lf 141304157634800) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 11275395112) (lf 125906229436579) (lf 125906229436579)) (lf 1630279) (lf 139103053717709)) (node (node (lf 1543675923) (lf 3227943) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 123155503644696) (lf 102816082649251) (lf 102816082649251)) (lf 129206375243971) (lf 6778806339)) (node (node (lf 1261025489527668744) (lf 3178833) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 417811) (lf 125358687682646) (lf 417811) (lf 417811)) (lf 132506252353741) (lf 132506789159081)) (node (node (lf 1302559) (lf 3473779) (lf 1302559) (lf 1302559)) (lf 8389107765) (lf 136903762026649) (lf 1080995317913796782))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003266595) (lf 15301927012) (lf 56628003266595) (lf 56628003266595)) (lf 118211393167559) (lf 6510338127)) (node (node (lf 46732801122323) (lf 3375413) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 128654135607336) (lf 11879686315) (lf 11879686315)) (lf 663629) (lf 13134550210374361710628)) (node (node (lf 7969822190145161576584) (lf 3424599) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103366442524820) (lf 131956428636256) (lf 103366442524820) (lf 103366442524820)) (lf 1744981) (lf 13355938164155175485482)) (node (node (lf 14966579351) (lf 3408255) (lf 14966579351) (lf 14966579351)) (lf 12819316910) (lf 12765570287955625001034) (lf 141303419314353))) (node (node (node (lf 1417373) (lf 3293455) (lf 1417373) (lf 1417373)) (node (lf 10920940892388331929636) (lf 12080783412) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 99135754491495030974873608) (lf 1008928926440472734)) (node (node (lf 117110136316053) (lf 3522875) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 109963645616186) (lf 11879702695) (lf 11879702695)) (lf 5302214727) (lf 16040927463)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (node (lf 136351858458776) (lf 138554572243056) (lf 136351858458776) (lf 136351858458776)) (lf 118761551593620) (lf 7584129101)) (node (node (lf 1008894837821505680) (lf 12080685108) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 6644359235) (lf 53332555817037) (lf 16644882646)))) (node (node (node (node (lf 1335431) (lf 16980345020) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 16107217008) (lf 55528894275619) (lf 55528894275619)) (lf 117111747289283) (lf 139103322218715)) (node (node (lf 1695919) (lf 3277083) (lf 1695919) (lf 1695919)) (node (lf 32438747504683) (lf 16107315312) (lf 32438747504683) (lf 32438747504683)) (lf 1663051) (lf 141302345474265)) (node (node (lf 711652314142883974) (lf 3375433) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132503030849705) (lf 138551887888456) (lf 132503030849705) (lf 132503030849705)) (lf 53331750395977) (lf 132506789404841)) (node (node (lf 85837127663781805736280084) (lf 3342701) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1548349) (lf 136903762043093) (lf 7449960495))) (node (node (node (lf 73735) (lf 3162371) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 12483354682) (lf 125906229502117) (lf 125906229502117)) (lf 47834058006599) (lf 9298167940976811344028)) (node (node (lf 1812127763) (lf 3424553) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 131951596797976) (lf 837765199746654370) (lf 837765199746654370)) (lf 129207314800843) (lf 6913024035)) (node (node (lf 101715094462601) (lf 3293521) (lf 101715094462601) (lf 101715094462601)) (node (lf 33538661834773) (lf 16644751446) (lf 33538661834773) (lf 33538661834773)) (lf 8855446076609906966672) (lf 8855486620552901755048)) (node (node (lf 2080595991) (lf 3449251) (lf 2080595991) (lf 2080595991)) (lf 103916399665325) (lf 136903761928345) (lf 7584211025))) (node (node (node (lf 7379454313395251101828) (lf 3211529) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218610196643) (lf 15704580202) (lf 96218610196643) (lf 96218610196643)) (lf 7896134315035445444742) (lf 6376087631)) (node (node (lf 46732801187861) (lf 3506485) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 102266661453876) (lf 12685025453) (lf 12685025453)) (lf 14027432139) (lf 127558718357668)) (node (node (lf 50029859676187) (lf 3359067) (lf 50029859676187) (lf 50029859676187)) (node (lf 3422871575) (lf 128658162139236) (lf 3422871575) (lf 3422871575)) (lf 1531274456545771588) (lf 130857655943338)) (node (node (lf 2214846489) (lf 3539327) (lf 2214846489) (lf 2214846489)) (lf 4094042145) (lf 12765570287405265141786) (lf 1153054011731804336))) (node (node (node (lf 253969) (lf 3178773) (lf 253969) (lf 253969)) (node (lf 128104447402149) (lf 13422960712) (lf 128104447402149) (lf 128104447402149)) (lf 114912455614661) (lf 53332555735073)) (node (node (lf 7822230220957683957892) (lf 3440961) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 123157785346106) (lf 12819226795) (lf 12819226795)) (lf 7449862223) (lf 62129454243941)) (node (node (lf 120409073868947) (lf 3424613) (lf 120409073868947) (lf 120409073868947)) (lf 32439015923739) (lf 52232641470535) (lf 8389435469)) (node (node (lf 2617548835) (lf 13422862408) (lf 2617548835) (lf 2617548835)) (lf 13624713411) (lf 68725718605909) (lf 16712016089))))) (node (node (node (node (node (lf 155655) (lf 141303956054201) (lf 155655) (lf 155655)) (node (lf 6644097059) (lf 14630469637) (lf 6644097059) (lf 6644097059)) (lf 55530236715075) (lf 68725987057749)) (node (node (lf 647199) (lf 3211543) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 14630469649) (lf 128105521160357) (lf 128105521160357)) (lf 128107132035269) (lf 1585320401323032608)) (node (node (lf 2080579607) (lf 3391811) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715651750) (lf 16644522042) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16040730831) (lf 57731273269289)) (node (node (lf 1286173) (lf 3408231) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 1540278906820018198) (lf 13429788193593710182444))) (node (node (node (lf 873787397950718084) (lf 25636487262) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 139271) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 125908377215173) (lf 139103053766861)) (node (node (lf 401425) (lf 3211553) (lf 401425) (lf 401425)) (node (lf 10994520702001000833058) (lf 92369177608216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12175256455500821782594) (lf 8302034753247350751392)) (node (node (lf 18143619768341) (lf 3539273) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080961228892078224) (lf 126458065109076) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 101553901350691461298487312) (lf 132506789388489)) (node (node (lf 10805813397) (lf 3457393) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 136903762043081) (lf 132507192090831))) (node (node (node (lf 1237127) (lf 3260675) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 14362001415) (lf 1368103) (lf 1368103)) (lf 56630687883331) (lf 53332690034775)) (node (node (lf 10134659219) (lf 3260715) (lf 10134659219) (lf 10134659219)) (node (lf 3288703019) (lf 109962437656616) (lf 3288703019) (lf 3288703019)) (lf 1679437) (lf 57731139264581)) (node (node (lf 119309428007061) (lf 3391829) (lf 119309428007061) (lf 119309428007061)) (node (lf 1387137825643986964) (lf 128657491050586) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 5704933395) (lf 7449960547)) (node (node (lf 10805829783) (lf 3416479) (lf 10805829783) (lf 10805829783)) (lf 139100905971885) (lf 1794139) (lf 62129454063665))) (node (node (node (lf 630813) (lf 3260685) (lf 630813) (lf 630813)) (node (lf 1035920284480454790) (lf 16912449543) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1646665) (lf 123710025195735)) (node (node (lf 99516071190675) (lf 3473719) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 123157382692916) (lf 3288719399) (lf 3288719399)) (lf 14832738501) (lf 61029808365607)) (node (node (lf 10404368998033204142098) (lf 3277151) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 170427658059798) (lf 131956831289446) (lf 170427658059798) (lf 170427658059798)) (lf 1531274456545656852) (lf 7584178221)) (node (node (lf 6509830173) (lf 1089553) (lf 6509830173) (lf 6509830173)) (lf 175925887369248) (lf 122060556427466) (lf 811091)))) (node (node (node (node (lf 548883) (lf 8389369917) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 15301640197) (lf 11208532131) (lf 11208532131)) (lf 55530505183301) (lf 68725718556749)) (node (node (lf 1433745) (lf 3408153) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 15301640209) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 119311039013001) (lf 123710025212065)) (node (node (lf 5838659603) (lf 3195205) (lf 5838659603) (lf 5838659603)) (node (lf 7583703087) (lf 119860189937736) (lf 7583703087) (lf 7583703087)) (lf 14966972615) (lf 62129453998121)) (node (node (lf 6241361947) (lf 3539303) (lf 6241361947) (lf 6241361947)) (lf 103916399583387) (lf 14967054551) (lf 7584211047))) (node (node (node (lf 303109) (lf 141304224751841) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 10200743943) (lf 125905424130211) (lf 125905424130211)) (lf 8412670170696942895236) (lf 123709890928797)) (node (node (lf 1450129) (lf 3227941) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 116558433779736) (lf 102815948431523) (lf 102815948431523)) (lf 120410416455883) (lf 9445746396616225063072)) (node (node (lf 1261025489527685140) (lf 3260747) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3557187603) (lf 138552693194836) (lf 3557187603) (lf 3557187603)) (lf 132506252353743) (lf 128108474212521)) (node (node (lf 14832345237) (lf 3359091) (lf 14832345237) (lf 14832345237)) (lf 68723570860061) (lf 123709622493337) (lf 131407411994831))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 15033171975) (lf 56628003282983) (lf 56628003282983)) (lf 113812943986883) (lf 53332690001999)) (node (node (lf 1220629) (lf 3244337) (lf 1220629) (lf 1220629)) (node (lf 401453) (lf 123156577386536) (lf 401453) (lf 401453)) (lf 630859) (lf 7047258181)) (node (node (lf 7969714099905612644488) (lf 3539285) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101716973625493) (lf 125359358771296) (lf 101716973625493) (lf 101716973625493)) (lf 6107586627) (lf 7181459499)) (node (node (lf 12819095707) (lf 3539325) (lf 12819095707) (lf 12819095707)) (lf 1135011022429913244) (lf 51133398212635) (lf 132507192074417))) (node (node (node (lf 1679505) (lf 3211535) (lf 1679505) (lf 1679505)) (node (lf 26940786663461) (lf 11274616849) (lf 26940786663461) (lf 26940786663461)) (lf 44535120453641) (lf 123710025162911)) (node (node (lf 117110136283283) (lf 3391803) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 131953475846196) (lf 7449468967) (lf 7449468967)) (lf 5436465223) (lf 13208337187768711561254)) (node (node (lf 120407194837147) (lf 3408225) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614182553) (lf 16644915306) (lf 136901614182553) (lf 136901614182553)) (lf 120960776315076) (lf 8389484621)) (node (node (lf 123705863954585) (lf 11274616837) (lf 123705863954585) (lf 123705863954585)) (lf 6644342851) (lf 122060489179290) (lf 2040039)))) (node (node (node (node (lf 1335429) (lf 17181941948) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 15704342533) (lf 1351717) (lf 1351717)) (lf 112713432342723) (lf 105181121517887267174711324)) (node (node (lf 1695879) (lf 3162395) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 15704342545) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8560262138234951729288) (lf 123710025113761)) (node (node (lf 118207768879251) (lf 3211591) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494582086001678942224) (lf 128656283091016) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1712209) (lf 128108608659625)) (node (node (lf 4093878293) (lf 3178861) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 999917878962077846) (lf 7584210991))) (node (node (node (lf 1351813) (lf 141304157634784) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 12080021511) (lf 99517413531813) (lf 99517413531813)) (lf 43435608825923) (lf 139103053717661)) (node (node (lf 1812111379) (lf 3309863) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 125354526933016) (lf 129204361715875) (lf 129204361715875)) (lf 129207314784459) (lf 6778806307)) (node (node (lf 88520954929301) (lf 3211601) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959840803) (lf 126458199326806) (lf 3959840803) (lf 3959840803)) (lf 132506252353737) (lf 136904835670185)) (node (node (lf 2214846491) (lf 3506547) (lf 2214846491) (lf 2214846491)) (lf 8389107757) (lf 136904298930377) (lf 1080995317645164718))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 110512261243017) (lf 110512261243017)) (node (lf 6912532515) (lf 15435874311) (lf 6912532515) (lf 6912532515)) (lf 127007486189767) (lf 6510338079)) (node (node (lf 29139004497941) (lf 3391797) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 131952670539816) (lf 11611234469) (lf 11611234469)) (lf 6241755205) (lf 128108474179749)) (node (node (lf 7969822190145161560200) (lf 3473751) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101167217803412) (lf 16644833376) (lf 101167217803412) (lf 101167217803412)) (lf 51132995624981) (lf 131407411765419)) (node (node (lf 14966841503) (lf 3441023) (lf 14966841503) (lf 14966841503)) (lf 12819316894) (lf 12765570287955625000986) (lf 132506789224625))) (node (node (node (lf 1679517) (lf 3326223) (lf 1679517) (lf 1679517)) (node (lf 10920940888539839889416) (lf 12482723857) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 12101532526851584983048) (lf 1004422578034032798)) (node (node (lf 117110136348821) (lf 3350935) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 116560715481146) (lf 12819243183) (lf 12819243183)) (lf 6375989323) (lf 15638257831)) (node (node (lf 102815008776339) (lf 3309923) (lf 102815008776339) (lf 102815008776339)) (node (lf 136351858360472) (lf 16913465468) (lf 136351858360472) (lf 136351858360472)) (lf 120960574849172) (lf 7584129069)) (node (node (lf 1008894837821472912) (lf 12482723845) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 6644392003) (lf 68725987057755) (lf 17249018089)))) (node (node (node (node (lf 1597575) (lf 140754468700348) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 2031621) (lf 29140078370853) (lf 29140078370853)) (lf 125907840311491) (lf 123709890977949)) (node (node (lf 927837191354318982) (lf 3391773) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831877675) (lf 2031633) (lf 58827831877675) (lf 58827831877675)) (lf 58829979623499) (lf 141302345474257)) (node (node (lf 963853893275631750) (lf 3408201) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132503030833321) (lf 117661971955796) (lf 132503030833321) (lf 132503030833321)) (lf 62128917192781) (lf 136904835915977)) (node (node (lf 10805813403) (lf 3285391) (lf 10805813403) (lf 10805813403)) (lf 4094124085) (lf 119311441764505) (lf 7449927759))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 13422362631) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 56630151028807) (lf 9298167940976811278492)) (node (node (lf 5570224147) (lf 3457321) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 16644243480) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 129207314768067) (lf 7181459523)) (node (node (lf 101715631349909) (lf 3342673) (lf 101715631349909) (lf 101715631349909)) (node (lf 29140480991253) (lf 138552827412566) (lf 29140480991253) (lf 29140480991253)) (lf 8855446076609772716176) (lf 9150634525732254580904)) (node (node (lf 6375596059) (lf 3187075) (lf 6375596059) (lf 6375596059)) (lf 103916399665309) (lf 9150593986187843240136) (lf 7584210993))) (node (node (node (lf 237585) (lf 3227913) (lf 237585) (lf 237585)) (node (lf 127004935774371) (lf 16107044871) (lf 127004935774371) (lf 127004935774371)) (lf 8486430125394151096454) (lf 6376087583)) (node (node (lf 83417800140907063963435012) (lf 3522869) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 109963242962996) (lf 12684992677) (lf 12684992677)) (lf 13758980293) (lf 15369535652)) (node (node (lf 50031738724379) (lf 3391835) (lf 50031738724379) (lf 50031738724379)) (node (lf 20804157478) (lf 131956697071716) (lf 20804157478) (lf 20804157478)) (lf 12544200348022960848916) (lf 15772237994)) (node (node (lf 53328528793625) (lf 57349) (lf 53328528793625) (lf 53328528793625)) (lf 21475328048) (lf 122610379350219) (lf 1085498367650955440))) (node (node (node (lf 385041) (lf 3195157) (lf 385041) (lf 385041)) (node (lf 101716168335497) (lf 14227767313) (lf 101716168335497) (lf 101716168335497)) (lf 128106595147973) (lf 1585320401457348688)) (node (node (lf 7822230220957885309060) (lf 3506497) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 125356808634426) (lf 16040452267) (lf 16040452267)) (lf 100949364644900102929465414) (lf 57731273498697)) (node (node (lf 837756402579759250) (lf 3457381) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584825526706189451290) (lf 52232641470487) (lf 8389435437)) (node (node (lf 2885984291) (lf 14227767301) (lf 2885984291) (lf 2885984291)) (lf 13624729795) (lf 51133398294557) (lf 16712016057))))) (node (node (node (node (node (lf 286727) (lf 136904835801273) (lf 286727) (lf 286727)) (node (lf 3422904355) (lf 14630821978) (lf 3422904355) (lf 3422904355)) (lf 46734412128323) (lf 53332555767837)) (node (node (lf 647215) (lf 3227927) (lf 647215) (lf 647215)) (node (lf 101716705222793) (lf 14630920282) (lf 101716705222793) (lf 101716705222793)) (lf 114912455598217) (lf 123710025212121)) (node (node (lf 47830836387863) (lf 3424579) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 138550948364346) (lf 1450033) (lf 1450033)) (lf 13893198023) (lf 62129454227529)) (node (node (lf 2214830107) (lf 3424615) (lf 2214830107) (lf 2214830107)) (lf 1414162721943142426) (lf 1540282755446259734) (lf 1957999))) (node (node (node (lf 1089541) (lf 25636487262) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1187847) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125908377247941) (lf 139103053766813)) (node (node (lf 663569) (lf 3277089) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 98966247473176) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12175328513094859710530) (lf 9445746397716005191840)) (node (node (lf 13745439023113) (lf 3162443) (lf 13745439023113) (lf 13745439023113)) (node (lf 434227) (lf 128657088397396) (lf 434227) (lf 434227)) (lf 132505178595533) (lf 132506789388457)) (node (node (lf 12684894365) (lf 3482023) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 119311441666201) (lf 132507192090799))) (node (node (node (lf 1368199) (lf 3293443) (lf 1368199) (lf 1368199)) (node (lf 2751782947) (lf 14362402902) (lf 2751782947) (lf 2751782947)) (lf 56630687948871) (lf 53332690034767)) (node (node (lf 10403094675) (lf 3309867) (lf 10403094675) (lf 10403094675)) (node (lf 3020251173) (lf 116559507521576) (lf 3020251173) (lf 3020251173)) (lf 5436448843) (lf 6778806341)) (node (node (lf 101715631349897) (lf 3424597) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464594523139899412) (lf 131956025983066) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6107619411) (lf 7449960523)) (node (node (lf 12819112095) (lf 3441021) (lf 12819112095) (lf 12819112095)) (lf 139100905971869) (lf 52233044189211) (lf 13577312605488242360368))) (node (node (node (lf 9887797121271134814212) (lf 3293453) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035923583082487942) (lf 16912539772) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 44535120453701) (lf 123710025195727)) (node (node (lf 117108257235091) (lf 3506487) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 125356405981236) (lf 7449485359) (lf 7449485359)) (lf 990906280989769924) (lf 56631493189671)) (node (node (lf 10404369013426501156891) (lf 3318163) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 101716973658265) (lf 16644882534) (lf 101716973658265) (lf 101716973658265)) (lf 121510599237829) (lf 8389484645)) (node (node (lf 6509830169) (lf 1187973) (lf 6509830169) (lf 6509830169)) (lf 1597507) (lf 122060556427418) (lf 811059)))) (node (node (node (node (lf 548899) (lf 208915598639164) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 15301910628) (lf 11476967587) (lf 11476967587)) (lf 55531042054213) (lf 68725718556701)) (node (node (lf 1695889) (lf 3424537) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 15302008932) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8560262142083443769540) (lf 123710025179345)) (node (node (lf 5838725143) (lf 3227973) (lf 5838725143) (lf 5838725143)) (node (lf 3288703017) (lf 123158724870216) (lf 3288703017) (lf 3288703017)) (lf 16040714439) (lf 132506789404901)) (node (node (lf 2214830101) (lf 3391851) (lf 2214830101) (lf 2214830101)) (lf 105015911211163) (lf 14564384967) (lf 62129856897103))) (node (node (node (lf 565253) (lf 141304224686305) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 10201653272) (lf 99517413499043) (lf 99517413499043)) (lf 8412670172895966150788) (lf 139103322218701)) (node (node (lf 1712273) (lf 3309861) (lf 1712273) (lf 1712273)) (node (lf 129204227498147) (lf 117657945423896) (lf 129204227498147) (lf 129204227498147)) (lf 129206509478091) (lf 6913040483)) (node (node (lf 1261021641035644936) (lf 3342667) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 483379) (lf 119861129461846) (lf 483379) (lf 483379)) (lf 123709085556937) (lf 136905372803273)) (node (node (lf 14832607389) (lf 3391859) (lf 14832607389) (lf 14832607389)) (lf 4094074925) (lf 136903762026697) (lf 131407411994799))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912548903) (lf 15033491552) (lf 6912548903) (lf 6912548903)) (lf 118210990497987) (lf 6510338135)) (node (node (lf 29138736029715) (lf 3260721) (lf 29138736029715) (lf 29138736029715)) (node (lf 368677) (lf 125355600674856) (lf 368677) (lf 368677)) (lf 5436448837) (lf 7047258149)) (node (node (lf 7969822190145161576596) (lf 3359063) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996881045) (lf 126458870415456) (lf 103915996881045) (lf 103915996881045)) (lf 6107586579) (lf 7181262891)) (node (node (lf 14966579355) (lf 3359103) (lf 14966579355) (lf 14966579355)) (lf 1135011022429847708) (lf 52232909905947) (lf 141303419363537))) (node (node (node (lf 1286277) (lf 3244303) (lf 1286277) (lf 1286277)) (node (lf 57727649128485) (lf 11275477032) (lf 57727649128485) (lf 57727649128485)) (lf 12101532530700077023300) (lf 122610245099727)) (node (node (lf 99516339658901) (lf 3440955) (lf 99516339658901) (lf 99516339658901)) (node (lf 11142328842871013457958) (lf 16644472884) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 6376005711) (lf 13208364209916567142438)) (node (node (lf 102814874558611) (lf 3440993) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716906541208) (lf 138554169589866) (lf 101716906541208) (lf 101716906541208)) (lf 990910679573102740) (lf 8389484589)) (node (node (lf 123705863938201) (lf 11275378728) (lf 123705863938201) (lf 123705863938201)) (lf 5033746499) (lf 1810525) (lf 2040023)))) (node (node (node (node (lf 1597573) (lf 140754468700348) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 15704563818) (lf 29139809902627) (lf 29139809902627)) (lf 117111478853827) (lf 123709890978005)) (node (node (lf 1433759) (lf 3195163) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 15704662122) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8560262142083443769480) (lf 141302345490593)) (node (node (lf 118208171548823) (lf 3227975) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524526761) (lf 131954818023496) (lf 97318524526761) (lf 97318524526761)) (lf 53331750412361) (lf 136905372803303)) (node (node (lf 6241361941) (lf 3244397) (lf 6241361941) (lf 6241361941)) (lf 103366643761306) (lf 123709622509781) (lf 7449960551))) (node (node (node (lf 1613957) (lf 141304157569248) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 12080701492) (lf 125905692598437) (lf 125905692598437)) (lf 47833655337027) (lf 9298167940976811344076)) (node (node (lf 3422724115) (lf 3375401) (lf 3422724115) (lf 3422724115)) (node (lf 129205167055019) (lf 126454038577176) (lf 129205167055019) (lf 129205167055019)) (lf 120410416439491) (lf 7181492323)) (node (node (lf 84122774184073) (lf 3244369) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959840787) (lf 128657222615126) (lf 3959840787) (lf 3959840787)) (lf 8265082710607389065360) (lf 9150666052579048063176)) (node (node (lf 2214846487) (lf 3539315) (lf 2214846487) (lf 2214846487)) (lf 8389107741) (lf 123709622395033) (lf 1076488969238724782))) (node (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6912598055) (lf 15436144742) (lf 6912598055) (lf 6912598055)) (lf 127008023060679) (lf 6376087639)) (node (node (lf 46731190542357) (lf 3424565) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 16644374568) (lf 12684992683) (lf 12684992683)) (lf 630853) (lf 15571132612)) (node (node (lf 1269787) (lf 3490135) (lf 1269787) (lf 1269787)) (node (lf 103366241058964) (lf 138553498501216) (lf 103366241058964) (lf 103366241058964)) (lf 46734814781461) (lf 15973834954)) (node (node (lf 8191210140627843104918) (lf 3473791) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819218590) (lf 12765570287955624935450) (lf 141303419117745))) (node (node (node (lf 1679533) (lf 3424531) (lf 1679533) (lf 1679533)) (node (lf 10920940892388331929608) (lf 12483436602) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 12101532530700077023240) (lf 1843297)) (node (node (lf 6641530511650192507012) (lf 3375425) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 117660227125306) (lf 16040468655) (lf 16040468655)) (lf 6375989319) (lf 1071984270166769830)) (node (node (lf 120407194820755) (lf 3375461) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 990910679573102740) (lf 8389533773)) (node (node (lf 1008894837687255184) (lf 12483338298) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 97322144410151951708749891) (lf 53332555816989) (lf 17249018073)))) (node (node (node (node (lf 1335443) (lf 25636487262) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 2031749) (lf 55528357437477) (lf 55528357437477)) (lf 125908377182403) (lf 121510733455565)) (node (node (lf 1187857) (lf 3522845) (lf 1187857) (lf 1187857)) (node (lf 58827026554915) (lf 2031761) (lf 58827026554915) (lf 58827026554915)) (lf 58829174300739) (lf 123709890896033)) (node (node (lf 963857191877664902) (lf 3424585) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 797232803100295312) (lf 119860995244116) (lf 797232803100295312) (lf 797232803100295312)) (lf 62128917192777) (lf 136904835915945)) (node (node (lf 10537361557) (lf 3342703) (lf 10537361557) (lf 10537361557)) (lf 4094124077) (lf 123709622509769) (lf 7449927727))) (node (node (node (lf 319495) (lf 3195139) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 13422878792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 56630687899719) (lf 9298154428528259072156)) (node (node (lf 3422773267) (lf 3162411) (lf 3422773267) (lf 3422773267)) (node (lf 1053944578930204834) (lf 138548666662936) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 981897982156300482) (lf 7181459491)) (node (node (lf 119307817394325) (lf 3227987) (lf 119307817394325) (lf 119307817394325)) (node (lf 33538661720085) (lf 123159932829786) (lf 33538661720085) (lf 33538661720085)) (lf 5839167571) (lf 9150666052579047833768)) (node (node (lf 6375596055) (lf 3219847) (lf 6375596055) (lf 6375596055)) (lf 139100906021045) (lf 9150562459341049888920) (lf 62129856716849))) (node (node (node (lf 368657) (lf 3178765) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 16107233392) (lf 127005338443943) (lf 127005338443943)) (lf 8486466154191170060422) (lf 6376054863)) (node (node (lf 83418980732527781374738436) (lf 3359031) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 846773498580123812) (lf 116560312827956) (lf 846773498580123812) (lf 846773498580123812)) (lf 14832738507) (lf 127558718357668)) (node (node (lf 50031738740763) (lf 3490139) (lf 50031738740763) (lf 50031738740763)) (node (lf 20804157462) (lf 16644866148) (lf 20804157462) (lf 20804157462)) (lf 1531274456545771540) (lf 7584178277)) (node (node (lf 6509830175) (lf 1105925) (lf 6509830175) (lf 6509830175)) (lf 21475328032) (lf 122610379350171) (lf 1153054011731607728))) (node (node (node (lf 647185) (lf 3227925) (lf 647185) (lf 647185)) (node (lf 101716705222821) (lf 14228267092) (lf 101716705222821) (lf 101716705222821)) (lf 110514274869385) (lf 1585320401457348640)) (node (node (lf 1237015) (lf 3522881) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 126456320278586) (lf 12819226791) (lf 12819226791)) (lf 14027448523) (lf 57731273498665)) (node (node (lf 981871590655615122) (lf 3506533) (lf 981871590655615122) (lf 981871590655615122)) (lf 1414163272303001642) (lf 47834326425623) (lf 13429734147099646853164)) (node (node (lf 6644080675) (lf 14228168788) (lf 6644080675) (lf 6644080675)) (lf 111063963566275) (lf 68725718605901) (lf 16711884985))))) (node (node (node (node (node (lf 548871) (lf 1153058409375531192) (lf 548871) (lf 548871)) (node (lf 6644129827) (lf 15033171973) (lf 6644129827) (lf 6644129827)) (lf 55531042021443) (lf 68725987057741)) (node (node (lf 9961593105864873607174) (lf 3277079) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 15033171985) (lf 128105521225897) (lf 128105521225897)) (lf 128107668906181) (lf 123710025212113)) (node (node (lf 5838675991) (lf 3457347) (lf 5838675991) (lf 5838675991)) (node (lf 3288719401) (lf 116561655005256) (lf 3288719401) (lf 3288719401)) (lf 14966972619) (lf 62129454227497)) (node (node (lf 1946378261) (lf 3457383) (lf 1946378261) (lf 1946378261)) (lf 105016045559979) (lf 12617996332616565440534) (lf 62129856929895))) (node (node (node (lf 73733) (lf 25636487262) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 1105937) (lf 95119098552483) (lf 95119098552483)) (lf 7822338331541218279556) (lf 123709890928845)) (node (node (lf 1187977) (lf 3522851) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 102264782405656) (lf 102816082665643) (lf 102816082665643)) (lf 12175328519692063703115) (lf 9445746397716005126304)) (node (node (lf 18143619768329) (lf 3195211) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959857203) (lf 131955623329876) (lf 3959857203) (lf 3959857203)) (lf 123709085573321) (lf 136904835899593)) (node (node (lf 14832378013) (lf 3506545) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 123709622493385) (lf 132507192058063))) (node (node (node (lf 1630343) (lf 3326211) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 14630469639) (lf 56627600613411) (lf 56627600613411)) (lf 98530627489893313900199942) (lf 6510338139)) (node (node (lf 10403111059) (lf 3457327) (lf 10403111059) (lf 10403111059)) (node (lf 368683) (lf 117659019165736) (lf 368683) (lf 368683)) (lf 5167996997) (lf 6778806309)) (node (node (lf 119309428072601) (lf 3473749) (lf 119309428072601) (lf 119309428072601)) (node (lf 1387141674136010772) (lf 16644784218) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 5839151171) (lf 7449960491)) (node (node (lf 14966595743) (lf 3473789) (lf 14966595743) (lf 14966595743)) (lf 851282596235411612) (lf 51133398278219) (lf 141303419363561))) (node (node (node (lf 1286289) (lf 3326221) (lf 1286289) (lf 1286289)) (node (lf 1035923583015338118) (lf 10200743953) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 57729259987013) (lf 123710025195679)) (node (node (lf 99516339626131) (lf 3522871) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 126455917625396) (lf 3154468903) (lf 3154468903)) (lf 1695823) (lf 13208364209916567371846)) (node (node (lf 10404369013426501148690) (lf 3342687) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 136901614280873) (lf 138553901154406) (lf 136901614280873) (lf 136901614280873)) (lf 119311307415701) (lf 7181475917)) (node (node (lf 87046200935750735069642768) (lf 10200743941) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4765294659) (lf 999920078253801626) (lf 679987)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224522429) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 15435874309) (lf 11476983971) (lf 11476983971)) (lf 55531042086981) (lf 105180088500219139439820828)) (node (node (lf 1302663) (lf 3490073) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 15435874321) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7969930299079227113608) (lf 141302345490649)) (node (node (lf 84023517438318590189256710) (lf 3342661) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7583703085) (lf 125357748158536) (lf 7583703085) (lf 7583703085)) (lf 16040845519) (lf 136904835916005)) (node (node (lf 4093911069) (lf 3457387) (lf 4093911069) (lf 4093911069)) (lf 104466222637226) (lf 14967038103) (lf 62129856897071))) (node (node (node (lf 1122437) (lf 141303956250849) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 11274616839) (lf 125905692565667) (lf 125905692565667)) (lf 8412670172896167501956) (lf 139103322218653)) (node (node (lf 1204243) (lf 3162407) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 119856968712216) (lf 129205167038635) (lf 129205167038635)) (lf 120410282221763) (lf 7181475939)) (node (node (lf 1261025489527685128) (lf 3490127) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 417827) (lf 123159664394326) (lf 417827) (lf 417827)) (lf 132505178579145) (lf 136905372803241)) (node (node (lf 8117414157133615939732) (lf 3424627) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094074909) (lf 119311307448473) (lf 1080995317913796814))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154436131) (lf 15301640199) (lf 3154436131) (lf 3154436131)) (lf 127007083520195) (lf 53332690001951)) (node (node (lf 46730922074131) (lf 3309873) (lf 46730922074131) (lf 46730922074131)) (node (lf 499757) (lf 126455112319016) (lf 499757) (lf 499757)) (lf 6241787981) (lf 6778560549)) (node (node (lf 7969822186296669536392) (lf 3408215) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103366442524836) (lf 128657893703776) (lf 103366442524836) (lf 103366442524836)) (lf 102157552558725185994768402) (lf 61030076801067)) (node (node (lf 12819095703) (lf 3383707) (lf 12819095703) (lf 12819095703)) (lf 1135011022027194524) (lf 50033349713947) (lf 141303419314385))) (node (node (node (lf 1679493) (lf 3260687) (lf 1679493) (lf 1679493)) (node (lf 10920688686960707141640) (lf 12080021521) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12101424440460528091144) (lf 122610245099679)) (node (node (lf 117108525703317) (lf 3506491) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 138550545711156) (lf 11879702699) (lf 11879702699)) (lf 7449747535) (lf 13208364209366475784230)) (node (node (lf 120407060603027) (lf 3490145) (lf 120407060603027) (lf 120407060603027)) (node (lf 136351858458792) (lf 16644964464) (lf 136351858458792) (lf 136351858458792)) (lf 120960776315028) (lf 8389533797)) (node (node (lf 725166411895472272) (lf 12080021509) (lf 725166411895472272) (lf 725166411895472272)) (lf 5570617411) (lf 53332555817045) (lf 1892567)))) (node (node (node (node (lf 1204359) (lf 140754468700348) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 16107044869) (lf 55528088969251) (lf 55528088969251)) (lf 125907571876035) (lf 123709890977997)) (node (node (lf 1695903) (lf 3244315) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 16107044881) (lf 1400875) (lf 1400875)) (lf 8560262142083443753096) (lf 123709890961617)) (node (node (lf 118208171532435) (lf 3342663) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849709) (lf 16644636744) (lf 132503030849709) (lf 132503030849709)) (lf 62128917192783) (lf 132506789404873)) (node (node (lf 6241624093) (lf 3309933) (lf 6241624093) (lf 6241624093)) (lf 104466155389082) (lf 119311441764553) (lf 7449960527))) (node (node (node (lf 1105927) (lf 141303889133792) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 12482723847) (lf 125906229469349) (lf 125906229469349)) (lf 56629748359235) (lf 8265136760400524181660)) (node (node (lf 5570207763) (lf 3408169) (lf 5570207763) (lf 5570207763)) (node (lf 129205167022243) (lf 128653061865496) (lf 129205167022243) (lf 129205167022243)) (lf 129206509461699) (lf 6913024067)) (node (node (lf 101715094462613) (lf 3260753) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482805) (lf 131955757547606) (lf 1482805) (lf 1482805)) (lf 8855378520966094717072) (lf 9150666052579048063144)) (node (node (lf 6375612447) (lf 3252619) (lf 6375612447) (lf 6375612447)) (lf 68723570810909) (lf 136904298930329) (lf 1974385))) (node (node (node (lf 7379382255801213173892) (lf 3178761) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811084653856798556166) (lf 15704342535) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 118211393151171) (lf 52232909938719)) (node (node (lf 46732801155093) (lf 3473717) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 138549740404776) (lf 11879686309) (lf 11879686309)) (lf 761933) (lf 15571132580)) (node (node (lf 32437673631771) (lf 3539287) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777897163456660) (lf 126459138850916) (lf 846777897163456660) (lf 846777897163456660)) (lf 51132995510293) (lf 15973834922)) (node (node (lf 1318945) (lf 3506559) (lf 1318945) (lf 1318945)) (lf 105015844126878) (lf 12765561280206010400794) (lf 1153054011731804368))) (node (node (node (lf 918828892453732484) (lf 3522835) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920940892388331913224) (lf 13422362641) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 12101532530700077006856) (lf 53332689952801)) (node (node (lf 7822122132367603810436) (lf 3408193) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 119859250413626) (lf 11745452199) (lf 11745452199)) (lf 7449731143) (lf 1908841)) (node (node (lf 120409073901723) (lf 3391845) (lf 120409073901723) (lf 120409073901723)) (lf 33539064422427) (lf 1761367) (lf 8389533741)) (node (node (lf 1335331) (lf 13422362629) (lf 1335331) (lf 1335331)) (lf 13356277955) (lf 51133398294605) (lf 17249018041)))) (node (node (node (node (lf 1597587) (lf 3129454) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 16912449541) (lf 55528894308389) (lf 55528894308389)) (lf 117111747322053) (lf 139103053766869)) (node (node (lf 139273) (lf 3522847) (lf 139273) (lf 139273)) (node (lf 58827831894059) (lf 16912449553) (lf 58827831894059) (lf 58827831894059)) (lf 58829979639883) (lf 141302345375905)) (node (node (lf 963857191810515078) (lf 3457353) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1080961229026328720) (lf 123159530176596) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 101553310987325458780586000) (lf 128108608430249)) (node (node (lf 12684861595) (lf 3375473) (lf 12684861595) (lf 12684861595)) (lf 4094124061) (lf 136904298930391) (lf 110620845065368920025317422))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 14227767303) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 47834057990211) (lf 9298167940976408625308)) (node (node (lf 5570256915) (lf 3195179) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064422562) (lf 98967321215016) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1053955576194228418) (lf 106993846205060452603936802)) (node (node (lf 101715094446217) (lf 3277139) (lf 101715094446217) (lf 101715094446217)) (node (lf 1387141674136125476) (lf 125358956118106) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 6107603027) (lf 9150666052578913616040)) (node (node (lf 10551960966121102983190) (lf 3375485) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 139100906021037) (lf 9150593986187843141784) (lf 7584161873))) (node (node (node (lf 630801) (lf 3195149) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 2031623) (lf 127005338427555) (lf 127005338427555)) (lf 8486466157489772093574) (lf 6376054815)) (node (node (lf 83418980840616371454885892) (lf 3408183) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (lf 14027432133) (lf 1892455)) (node (node (lf 50031738707987) (lf 3277149) (lf 50031738707987) (lf 50031738707987)) (node (lf 170427658059798) (lf 138553766936676) (lf 170427658059798) (lf 170427658059798)) (lf 1531270608053633044) (lf 8389533803)) (node (node (lf 2214830105) (lf 1089543) (lf 2214830105) (lf 2214830105)) (lf 175925887369248) (lf 121510733373595) (lf 9445818464106941382832))) (node (node (node (lf 647175) (lf 3277077) (lf 647175) (lf 647175)) (node (lf 97318121808009) (lf 14362001425) (lf 97318121808009) (lf 97318121808009)) (lf 114912455614601) (lf 12986944728738600452128)) (node (node (lf 1677910035) (lf 3547567) (lf 1677910035) (lf 1677910035)) (node (lf 16040452263) (lf 128655343566906) (lf 16040452263) (lf 16040452263)) (lf 14027448519) (lf 62129454243913)) (node (node (lf 981886983952629915) (lf 3539301) (lf 981886983952629915) (lf 981886983952629915)) (lf 1414163272303001626) (lf 1540282755446358086) (lf 13429788193594112835628)) (node (node (lf 2886000675) (lf 14362001413) (lf 2886000675) (lf 2886000675)) (lf 1613893) (lf 68725718605853) (lf 141303956185305))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7941f14d0983c6217e42f80869a0f041c2c14d05864a0d72681c7510996128a680c795103d33fe1b3829499fb034c1a04c4181ae310267dc39b07b933e6193839b067d217642e806499ef19043534cf5843e2f62679c0ad01561f82673cce71529168e2d185b9150229a4678c53d1737035c2ae483b90762e6a677c43d0afd33b64e48c0d0ab933ae1d8880c99d3035c1a04ce78eca2a32672c29b0542174c2e8815b02be128424d8b94924b26ec49243cb87f2136c21643c9879601c41e44ce38d5a1abc5b287a116d533864068cdf982226fa66ec5310fc1336e26f86d499b32f5c25e4cd789c6109a66acb4b0b3e2cc2669ccd3161a167c5844cd38b4616cc5974cd18e061c0437e8b5b0a662c3a667c4e30859333605480ad15022a242cf86a899972cc437c8b328db31bdc019803513f21c2436c8a0c9993331c5888709159d331e37d86fd15852e8e3128ba2998b16d43544cc38fc2330617a87d6997f08ac36b484b909625ac33e4cbd84b20a4265cc9a5123d32de321867c992f08c436b4c7798ee284a63dc2e507c1312e16d8076984f21444be4bdd97f626fa4bdc78b1821213e50d8c4b109d234e1cc8812909f2f744f78ca113ce00ac01487ed13fe309c3f58a0f064a0d0c46988d711b2212c4278851116e25ec4a48c7b100e1bdc6428a0b0e4e1ca44fb8cb713d5309e1b589eb0fd6283c1268c2698f716c463d4c4b94362f744f78c971972281c415882f143e312c50b4cbb9096234c5f14cb997ba27bc0158029064a0d0c4688855139a31d264bcc97143532de0158027049a1c0c1394cb58c9a31d4659cbeb0afd32764dc895098572ec42bf4c29939e25325eecc97185632844f38369196a327450385b70fd62f7450789fb189a25044a38855109e27344bd8cad185132761b48c751966273442a8bdd193932d665988069857325c65089e706d232cc3f58bdd141e27ec626894110aa27346154cb38b6216dc4fd8a07189a2e9c63a4bdd93c200940788bdd06a232c616d8352995f2f7c4ba4cad8dee1c543908a0f190a282a655c3c3102532a621e86e6994f187c40c4ca5846e304a651c3a106fd13be27684ee9943328450d4c37805a00a461b487392ce2126043884910e532860838c968f7b20941f087bd0d01327e1d3837e993b250463d4c9b909a158a64cc943138625aa64bc7ed13fd32563cd881c99270ef440c48b9937222e2648cb831019323e6368346991b273442a89750da1322e6058bd8991301dc643c4250db53216016802b17ed2e0e5c188d499072e0c4a24c818f1631fe35686e698fb1ab43754c2b904230ac3268a0698f731344fd4c798d5a1e2c37c86e898ef1d945054c758c9a2082639c81d18e32fec4b44c6f85fa026a426c9450d0621344b64ba7974e2732636cc6b11ed13be277881c98d7270c4694977938625da634cb911169223e4b8888e98cf1e2c40f4c658f2a1bba631c41f0ad5318646e8c5f939e23d2449c9bb112531760e983d498b7208427c881e98b30e6440a486b810e058c4358895937a225262bcc5111a131562bf84f71039314e3c8881c98a321544e68820989f0ef41c84c4b805600a41d8834711a2312c4694c4d805a00a46204c4b90aa212c4e688f7103e31263dd83da988f08dc39586d6988b20b44084c43884a01da620c53d0abd30fe1d0880c9177213c45d4c3d8fd223444e789aa987719b425c85ea987310642b54c378c06158a61ac855139a2072619c853129530c6320881c985f18c440849c193862702616cbfb11a12f9e016802917cd30ae4178c29903e1e2c50b4c27805600a4192834306b630965c888d09847212c4c14c218c8e208260fc3bd1025307611b86d6983712ec2f54c198c2a179260bc86b0f3a021a60ac34311b7214c46d4c138e4a1b5a608c855181f273440f4c0d90a22522605c55f181325ec4d28946980f2524602c97111b1300e48d8c019386250a5ffcbbb11ad2ff621186dc97f7273c4e64bf98be620325fbc6ad0da122c64db88b097eb0df4474c85511d12fce015802906852fc6211849697df21444904bed8c5220425f5c9511372274a48ac9b712292fa635a87e897cf14fc2af455b8ab627ea5f2c8991187266c4614be3864e0e9c19f4be1864a09341a186eb11a22f7e4e7898097bb15bc2b88351035a2f6e271807697b310343684bd789ba20425eac325139a274c42a884d11a223d4470834107ba048c1ae4bd38d5e1d425e8c9cf11692f3e1c48814979b0a9c1c94bcb821a042c5c44bc99562035c5714bc786b61ba45e2c8e3178726944c34bc1819615725d7c85d175d2efe1c881d30bc92ef60bc85e49777213c4bd4bb9820e0d725dbc40d0ab12ed6126835a976716042ae8bb1974e25325d7c77300c92eb642588d306812eae42589430ab92ea6068855c974f21544a04ba58db61b54394823a9727003c1108b929747188c03b485f90d620fe032883f10bd2e863c386e8973f1d745a74b9d907603445cdc839001d2e6625d875a972f03645cac00f1727019441c89bb10b92e464e788dc971f21a44dd8930971b0efc40c4b8b889612d41fe4b8984a609545c3c00f010e20f44de886a970b21ac0434b83909a27125c0c3f90ea92dfe075857096fb08a41a94b7b88461b525bcc0f10ae12dde5ae8b650df22dba5bac031018a06740bd808900ed) (q (ReplayFast.packedGroup 6 0x2f0c3734e1f846e1b6a70ec3b10681350e6a187549c371e143ab4df5881a158a666c9d3103d01a634280ad0152019c0358ccd00d218dc31e8df5153901a60348a9c9c331fbc5404e17887a38262bf86e71b332f0c4a94d81815a029c514808d092a125c20a84609767274c41040699c1218a45448a850c8e36640348a8d199a17b46c08a991c2a1fac54886ad103a274c4dc898519e61bdc3978bb29c2b02b40558db69b032a143238813073220844e989cd1372273c4c2896911ea385440387eb152235ec3c58d8114f138561ee83db03ca0c44534836b14d936666cc8e138fda2a02708c6f91902383e6b688209b3338243148a89150a191c4148a99199a17b42a2896f18ea274c4e689b9139e254447a8d7b14f2380c05680a9014e123c24a85690e6629b418883e11002054c6cc4d678f0a359a4b7c96f12e2275c63a4e0d9ada2072704c685015a3334054806700d618ec35480691c122a72705c14b14d138265508db19b622a32703ca9d1b6320bc6d840699af201a2702c785103d2fc63938bf090ab3784548406995022a1432a854500d22a842f6882113a2270c4ad85d302aa2152034c06915392fc605680a717e1380e218857e9c0312643aa4dff93aa1f144d1c9a5134537d641586a880d337d40348a951b822a646668a850d0a02b405480a700ce01ac3f587ed15222a043c486b50caa37fc3548a890c6e34f44e989b9123a26146fe8e01092e29e437f8ca89c031bdc3948bb397661ba26fec3ff084637f453c4dff950a1fb454086550fd62a446fa8069152a370454c806700d61fcc4158d3d0daa2a2431b89d307fe108c4dc8a79123a37f637f8dfb887a37e628e846c80d3022c03489e5011a01ac3ab8755097a00841fc82b90daa2e941de8df78fe6204a6fac08b011a379c54e8df38fd61eca6f8c71116f537be21e8ded9af637ae6de857e9bd312f43ad4de79b822a726f2c72316f5370605680ab105236426b2c829153933363428dc10cea1a646b28ccd153930164a48c050681378e4e1829711d60df26f0c78b087a377e659881c9bbb041c69c8ddb9ac20d726b2ca9d00d6019c6e085a90c7a16dc5348a7d150a151404580890bda19546a68a7107aa041c69c894f12aa270c4b8895b11ca174c1ae8155065a35926ecc7130da9375e3f2835a9bab0d745e5835a90db21b40434dd38e1a1b526e0ca8500ce01ac31b8a890bda2a742cc8a810a8a190c2cc8dc11501374628e8dcf83ca1a0a6e6c5450c8634e26e5cc710cf937263418dc792e225ba698c01f02f234c26e2c48f14f1370e05480a706d216c46d54dc18b6216a45348d5f151136fe1d3880c9b7b30a44b44bd18fd209cc5e889aa8d0b35e4342808d011219c430a86729b771e2c40e4db9903a36de3c287dc9b6b20846d9c3b11b5136c63b78a989b5f1f943744dad939a273c4cf4d8f8f661d5242ac08b01120f5441089cd10aa26fc40683990742363a6d5c0f102a536a65ee880c9b4f19f44068da5938225aa6d1c7870d6a1b9a6d0c325067d365e0658d969b3f234c19f4d9d81d60d526cdc36f01e20dca6ccc1e514d1365e1ff85709b2b1f1c3aa4d93815a02ac41487150fbd364639087e09b1f0e4453a4d8d8e1e1eca6c5cbdf128136266bd8d8798a225a26c2c3691aae29a26c1c0d70685360637b87270e662a345368d7f8d5a35f612686e89af7147433d46858d0a35e63f68a9c9aef2e9c4104c23849a1fa43748c23135935d61268d73904235c61ad8d6f93a623864dc88e09adb274c6b5c9b9130935a610f833f17fe2f626b3c7890eaa2a526b2cc4f14e91a1604680890d0a19c26b1c39b06fd35864aa897111c935564a789c313592ece1268a6c9097212c4a14bb18a7a10f420688518afe2ec42ac46858d0a2a7453e80a7176602a4428815114d22a0429e86410bda023404486710ce634e430c894d154221544a089bf1a663554619c399101921465d98a8114fa19042f680a9014e21445388d6114d2052c1b580cb14da0c943f58a91049a0d6c4738c331a6530ae6158d329ac321446ad8a7097ef1bdc21880ad014e10f453c8727091e2a341ff821f17ed214629e836906ce29a453681070b02255442888e50fd62a4412683609abf041c0f285811abb253442a89690cf9356e29e8d4c9aaf079433e4bb3953a29f42f686411aae29c407e8a810a7a356c53480d71765356e53880fd14fa2a0429e80a9014e0224514811f064a030c0a9836b14da356c472885112aa16026adc35f049a35663f58a909aaf02a405380891452355c54e811d06d2054a6abc0fd1502032c29e8bb29aab032c06b835114e1354e36a8a8c9aa314f469c4d4f864a0d026a6c0d71a66352e4a0810710aa25342c04d3f9a7e0d026a4c53d0ab1351e28e8d458c8619ea6a1c7850dcd3506612835c9a7f30a44684d3d8f12207269dc61f0bc534e608385809a6f0d1c69ac399103134ce29e855c83b7076c3404d31897e17aa697c9d911fb0f74429c85311f934b63ca86e69a57193440e4d298f2a1ba2693c35b04d60f6a692c0f106a9348e2a3883a9a4320b440d4d1f8bda206268ec6051a3715042a18b9491bb23744e788889a3328944f0809d019e03545ca4d179052204268ac32d0fd1344e30f88109a23207c687c7850fb534362c184690259034e0ef80d3025520f64de883c9a17) (ReplayFast.packedGroup 6 0x20e635686b70d72003c1128839137622a276dc2d1063d3b660d6863f1daf01d41e74be99b5a207a4d6c9c3135a2fa276ac7d90a061f82769c7850fb13b4625c87ab0ea93b3e02984949d9b31c4340498f934a263a737ce6f164d3b2e02981529d932fec69e4ec7867e23564dc88d49d8b195458e4ec3846a1b5a4c6c9c313193b0615383029d7f1d5426d86d49d7b07341c84ebb855e0e3a434c869010d399e21e8e669d73182475bc3b710193ad6175835a9d67194c4104eb1832a0d02432c06512ca2192757c6550a8a15fa756c5f316393aae72f8b209d530c94083835f1ac21612753c3fb0ea93a963568b209d472c94750c75f16553a7e42c883d907a003a486c9b712193a76171835a9d370ad41c74e9984261b7274bc0cb06813a563f38d38921724cc4de890a9d271ccc748c5b9100d3a3e062819d01f13a36106823e9d17083c1c74e8980a616e40a84e878bda19f2742c10715553a0e5f58d389d03014c24b4e7f85a60e3a73ec765164939ee12986b90dd139e63ca881c971f2e3c0434e77856e0e3a73ac4170da939c67388b269ce71d745924e679cce1b9a738c76f165539be3af8b249cdb2c9c730ce61165539ae25b83fc9cd3151458e4e678fc6160a732c9d31039398e21086d4922326ec4884e618ede2c8272fc76f164d26164dc89850dd13976196837e9bb717b430f867d0c862b8262fc10707a7376c68343d187a602541e8494d83ca34e41ee8c5f129938ae4e2896d0c1238ac4064e5b8cbe208272cc7e51c42207a72bc6ed1c47388c4c24e5595962d44729c31107b513fe22c84ff0a1a1f6a728c6330c6201da317c62d0c5e01da727c64b0d0213ac2bf4e4d80e601d41e34e4b86a60d3c0d480f69c930e8457f4e47865a0d6a71ac9ad0fd138ce232867a9c1709345e3c6b5178d31be0228c6e9bfb00c401a85709bd72bcc5788af71b8b14fc5db4d858e421b726aac2d9078d345617987d899e70bcc3ee4c278b3215ba604c6ad0d5e2d82601cd151aaa34e2434c9bb10d12fde1fc84be94531fa46aa857e93cb00c401a857292a3049c54e494984360eb4194833e92870c9c19f45a38ab23024368412792862a643f58a9114522a3437c86ad0b4638c403481270c3e29f429e86191512022c4f2808d00d617b44a48a710f6619343c58e0912a2247469e842d17022a524a4ca8d14fa1be4356853d015a029c326878b176229e47048431123a12541ff87330ab229b44a48c2717ed28a62d189431c6201a4093861f14fa14f430c8a890fd62a442bb80ad014e28a404685ed1c8e29e421e8e350c9a37aa4e6cbc506b5261e37c840d08da300c2ac494583ca0f722d1ce31024e01a430f8a7d0bda18645448943130e29c467989d3139a26e44e7894512d2168c71a8a7899e738c43f58a91024e01a430c8a89128619346dd8a98930f38c43f58a91024e01a430f8a7d12861864544864d15321e2c2f6881d12a314f405480a713a627344dc89cf128a25444b4855d0b0219f46c280cb024603f40a48a68928701a4093861f14fa370454688291c62186454487eb152217b4679864d0e5a2ec453c412780d2250c30a8a891c6217b409385b114d2193448fc1e51b0e19f2093c127153217b40348e310fd6250c30a8a89123e1c8454885771b0229e421e80ad015602a4053864d0fb61e1469589d3139a1b544dc89cf0ad225444b485850cfa03f40f28e0a923f15dc546891f15221ab46c08a79087a261c6c886e69b031cb46c04d91930a26e45f8c9d31a55247e54886f70df6247a4c3c785015a02ac3ed8785015a02ac3f987dc930317b461f492195221bdc37f891f9b0229e248ec0ad014e10c421e8dc4824f17b471887eb15222a844a180690c2a2a24093878b1302289404e89e10ede2a345f88dfd14f2248448e891f087a1bfc4b889b9134a26244b689530dce1bb46bd87e30d6e192c5e585829303261c37b876f151a1c9c3948a7914da10f44c0824d0dd926064c089cf12d238ca68cc99f181f0c443e2412780d2250c30a8a891c621fac54885ed0b6216b45348a790a3a10f437f81270fc61e2c3738981139e25a46e749878ede354a093c7eb1522250c2d68a790dfe38c421e80690c2a2a2428e85b114d215942f681270dfe10f43c58c0f0dcd049e4c08987139e26944b4891912a6049a607c6ad151a1fe436a412788ea160c093868292872a8471887eb15221a1405680a900ce01ac2f68a7d0c7e14f460786a90b6e16cc5348a79087a364454c86ff1c921e2c37386b70d72250c4e1894f1a0d250e4a185590aba10243bb8d189c9314f44c389a512a6341a6c8ca910a7a10f47248a8d015a02ac6c84e49815a02ac356840d0df615644a08943139e270c4c0891b0dce11cc3b7878500962a64536872f0fbd303e4178c0e9c8f1c9c24b8495082e1182607c7eb15222a643c58e310a7a17b43b78a8d181e273c4a0855907fe1fcc36a4e45856e1d6a721c9cf129a160a720c7a10fb538fe2d68bf09c7b320c2ac4e3b9372251271cc4bb0ea938de3b78aa09c6b2a64719c64d1af525e64dc89789c6335e4540488d93722232710ce2113a938be18883e09c4f0c947138cea9c5b26e448e4d438862350a673c0ad01561f743f087a10e1a339a715c18f0cf938a635a87951af9389e4e28e2591c20d72473c8ff11cd388e4dc8ccc9c43))) (q (q (ReplayFast.packedGroup 6 0x2c6c5958b1d0a8a28fc4fd8ef5120a241c35886b30d5e20442f685d30ba2057c42089291e163c36783857e9e1713c426584a48d930c9c77186c91416293c5a58b31167e17bc2a28ef51802241448385591a6617441f580d1098e3c1c2bf8ef709e23c262088909122220ec35c84489e0f24044eb88209def15fc2328ef39b0e19ea774c88510d91b261938ee31dee14fc7748acb14d627ac51785ef1dea300448385590d923bca77fc8211df3241c4e84ee9843e14fc7718ef91dd22d5477f8ef49e0b2f5c1fe84e310213bfe5438a0714960c9c6008c6b120e1ac43598efe9e0717b44084eff864e0d0c4a180d901a20e641d18841102a21842f68eee9dd314fc2f78eff129e25ac2bf85810cf6213c05284eb007e087c29f8f030d621acc77d8941129623fc46d85d30ba2250c0ad815f098a3ba277dc6b30d621ab401f85591a6610340688efa9e0714fc780c3270fd2236c4de4eff98d626f277ec03f09e23bee224800f122d3be610f853f165e3bd45218a7f13fe3bca77bcee3167a2b24596853d043e2a0c5238a031de63bd64e888209de70c9c6008c6b120e0d0c4a186b10d66036406883a310762174778c6011ddf103c2ac4eed894a21044944eeb8d5a241a774c3a317293b9e62b89bc9dcb22545c249bd873626f2771cee3167a19545974ee38c8e19345964ee18a02142c24a4edf87420f6a76ec51b0a2e217a76dc481090e1f6a746c9590eca25ca71ac1070b0934a617d82ff042132063b28b6a94cb0adc3ab4a6183a2047252ec1e50cfd2966285846094ab1ad46944a51839a05ea526c08d011219c251cca3916d21d945ad4a498a1e1ecc522c0950ce12906049808f0ce128f60e8811e80b3029c02c4a398ebe1dbc5ac4a358ede2d72518c107155d28b62b881ab0ad5289e168875693bb00744ee4a219b7e28563b78ae4940b01cc0bd49b9841a26e24fac21f17c527b62ed875493bb03ac4e7c35306a20b6c11e49c3897612cc2ed84290ad526f6193821f067d26ee25d83fc93730b4c11d49b7865a09341ad8c6107b526d637c8c808047286401149b1940226c24d7c9fd135d26ae51089aa934b28244d2499b943a266a4b9ca1512e525c64fc897092cb27c44b2495d93d225724adca1112b52566506895892ab27b44aa493f93ea24fa49eca05127924e64f18938808300bc020403793be00da479c02511e526ce0198e8c81370bbc76d4059805e016202ac02f00a9015e0178056809f027c027404d813e0132028c09f00a1013e01c804e809b00e402640518072014200dc01b0135006600c809a802f005c04d402394ba008a4d8ca45004526be52080229357299401149a5949a008a4cdca61004525ce52c802292e328f40114965946a008a4aeca2d0045256e52a802292b3294401149559462008a49fca39004524f652480229273289c01140918122008a047c08f0045011e0238022808b011401140418082008a01bc037004523ce4ee80228127024c01140438086008a032c8f300c9003e479800e810f2594043484592ca211249bc9651271218e4cd8862908f266c42348439336210a497c99b126d24ae4cd892a919b266c466489b936e226a420c9b7108122ae4db88aa910b26dc442487d936e21f242dc9b710b5249e4de8926917f26f445f487b937a21ea45ec9bb117922be4dd88ae910326ec44048a79372229a43ac9b910e903064dc80c0920f270c71a4877938621da0ccc9c3033124164e1895a91d7270c475489f939e227a438c9cf10e123fe4e78958841323fc10441bf91fe06fa437c8ff10dd219e47f886691e323fc478489191fe224227dc97109f5240e4b8895c920325c44aa43f5934a0fd2176c9a505d91fa64da87e8918f26cc3f448a7935e1fa244fc9ab0fd122764d887e88d7f25cc35f454f927e153a44dc93d0a9d13ee49784fa87eb241c1fa487792060fd243ac90507e921c648083f485db231c1764209914e08220dfc89f037d066644d819890df22740cc40c190ea0302433c8770181021e438808690c721bc043406590ce0192430c86100c9211e4318064801f211c0074845908a003a421c843001d2106420800e9ad31c246b44bcb80762f2a5c4c03d171113fe02384fe907300ac41c4d818b5a3602632c6b518c93a4e1b58e929d130dac744410f8076043a189c0a30625079e05081e681bb00a406e40df8052037a111c02b04450896015822484af00f412b4447807e111a224c03f0891104601684108a3f029428f404f804e013a026c0270099148e05285228a4302942904051804e014206dc02901b53a361698e8c9db702ac76d4cd7806a335a667c035199d1186023846088b3011c22c445d808e117222fc04708bd116e023845a885700d421540598082016229dc0ad0a7514d605685348a7302b429c4537815a14da07ac03101e903de01880f681f300c407c431d81560c72190c0ab06410c8e055832283df02a40f741f3815207ca02ac04100a907d605481f480af010402b41198086046208ec0430239046e021811a84cb01141324261808a098208fc043023d109e01a842681f700c407d431f81560c7a120c033048107c605481f084c701141314267808a099a216c035085910a601a8428885f00d4217423f806608fa11ec033047908ee019823a9d1f00c47474bf789b62fda1e5c0350795) (ReplayFast.packedGroup 6 0x3d2c7d9c64d1f631fb458d4f7785d221aa7a5c3270b860e6c7a588209e8f02cc7a34eed8a0e2fda364cfa106fd09b613686c915da2b745718ae10bde14fc3238eed15ca3ddc7d7cae318422b827bbc9d313ae38ec6e3855907fe1b54393872115b635ec5754eed865a191c51989ef104217bc29f89d313a2275c71d88a7120a371c2ac86b10d661abc2e985d10cf6103c0af84e91dd91b263648f7716a53eb62fb8eee9f4323c44ec4f958e1e1c845a6878b16a11b2613686c91f2a3e827d5c6050c0220fa7bdc3271ef515561a187e30aaa1b427cacf991f2a20827d4cc251379303e28e8c0e9f4f15042a1883a9f4b180428c4fa38e122f625dbc53f0bde2eda7d0cac9158a17bc29f8647145e27ac1938577073620844e989d113b2238445388eb120a214c1bf837d0ba225140af815d040e0fcc41e88831eab043c1ae426d8d9209b43f68b529c370df440f82971c3509b61368abf15c2191c41089d311c23d545764f9f9f12241c7cec54d10813e6e3bf806513313e664e989d911aa2384429839b07b6250c1358e4684db1b241368f978fda2b527c9c7eb159d09b613686c91f263e5632387ed168d3e4e3f68ee716b93e465478a5310bd3e3e10f8d969f1b07940974d9792ee31ac3688d97068509b67bb8b5304da3ddc7c5c647168d3e2635d8f878a96241a7c1c24b048e2e1a7bfc39b06813da62cd856a84db3ddc364826d15ae1fbc7b4426d95da3dfc41089d313b223546b5885315aa0e6c1368f829f0b17c428c4f838736287454e8ad519b22dac1ed894304d6295228cc5190cf53dfe7bf882113a623541cd8f5c84db33e413683da9f030ffc36a4cdb99b614d27bfc39b104227644298b650e1a3df656a8e5316dd316662c856e9ef70e8c7bcc21b067d244648889089eef1fb43644d0b8622342a66cccd91e4339444084ded8a9a152c0ae8b869a4f2da428e8b1299b3204c16d82d50db61d5c3ad841d0a12336262cc0cb18b20d02364cee30d921b046938ded16562d245aa8aef14c6287c59d85ef064e208478fc53d13a6275c71d8c9d1e42229a6f6cded167237b45768ee31bda2d1c5a983270d8220842a289d313ae38ec64e88a71b8e15fc01f8b29143617bc78f4ded9dc637b458d8b2d165e17bc7b887210e1e1c9c59b8b3316121e2c7bacc731af537b67718ded1ee13dce3f58b4c9d330ffc74c4f719022204c36a84e31ea306b431b4ef79086221a6f6c7210e4e3bdc56e8ae315c23d445758adb0a7a17bc6f64ef78e4e1c3c3908ef7163a2c2c5a28b411edf14f46f04f6d97d6207277bc7270e1e1c842a28ef716a22d34798cde116193bde2a283270e4e1c843608ef71e0e15fc2c0884f1e613dae06b85ef0ab93cc62a2803f087a2c1c58a85ef0f1620744e989d71c76229c6e38f1e9def1514387872116463cbc5b185ef1af625b471d8c9d1dee1562693c6c91a4e3cc27b4cf6116cd3d9e3f58b669ecb31d44a28f6390a627627b0c8211ebf09347ad4f5d92863d6610986d69a4f349c55f8ae31eb22b7a7adcd6f1c8d3d6663a8f5793a623847aac7eb15ce3d4e1268e469ea31c3c3938ae7087a2b6a693cee31a4e0e6c41089d313b2235442989431caa3d3e1098f4d8e421b5a797c70f0e4e2c42693c3271dc63cbc6938ac69e5f0c9c2a88f2f073631d47a5c9d313a2276446a88eb10a63d261a0837f128a0f740c280b303663d1e0b180dd1e7f21f444b4f2f864e15442a28f3f13d628bc1cd8c7513a627444ec88d5193a229c47588530afe0df41bf894507e2081c7974f458d6a1e547a1c9071e83274440e4f3f8a8a0c9c2a8839b18ea274c4e889d911aa327445388eb10a6250c1a0857f0b020dfc4a2802b042a02c401f83f102b63c9279ec5130f0a1f5a79dc4230e4e1b52798caed16722b547718f3110422d4c5a389d910a63bd44758c6b064e154450d8a5f073625141a0837f06fa250c1ed815b02be07ec10d830701ba21e445e883b0d760a9279cc7110da93cc61938ef5120e15145a346c99dc61b245668ae51bb70c9c693c82113a6276446a88e110a60e6c69389428d930dd43648ee31bb62b1c7738ade9bb7376c5648ee715c13c9606e884310fd376e79285451e622bbc6ed8c751e6f274c79ac32d114d376e5378a3314e227bc4f885450d621acc63a89d113ae24146e388110bda376c72885d10cf6174c0f182c1098a3cce0af8b949e6315141938ee71dfe28bc4f583270aa21ac4359839b18ea274c4e889d911aa23ac429837f128a3cbe0ad815f107621e406e83409e5b12643ad4f2b90fa2182794c51d08e93c9e05280a10d013c965658ee715c53c8e48285d31e2217426cfcc6b1b3d2a16542801b002e006449e4f219b8e15fc78fcf090cf53c7618889b69e371044007890e9e130fc4275855d0ab2034423284cd1e113c6646889bc9e2f239c1ad4f15865a241a789c327120d37ae3ae8b708d933b8c3648af915e627cc51b8afb15b22bdc57a85ef0a7e3bd460089051bd6156469985d30ba2118c20380d901a23c1c788c57f0b023c2c0dc890702c20ca4787c841112d3c360da80b9030a0582364cee30d922b745718ae513de28cc5378ae115be17bc29f8ef5180224142ac85d30ba21034207840702b6057c78684f11e16241c1998841125221843b484a49e171ab43598efc8d930c9c77186c91642)) (q (ReplayFast.packedGroup 6 0x3dec1a0837f06fa31d440f8821042a02cc174865302c6225c44c887d11860374152874f114e226c0038a9b206d40e62e18327074e36fc3038bf5153640e481e503ba03624cc43e88c5207540e650d9038a07b20844e989d113ae223446a88eb1b8e2fcc4a1834106fe0df441f885d108e0854059901b126622f443f903b8102020c0dc81b301ba0a943af8681025e012c290503994be40d27d9c327074e3ecc7e2ceb9138a26fc46a88e91f893ece53d89fb0b860c9c1d38fb31042274c4e888d511c22704475835d1b7e0dfc0dc8607203540de3288653064e0e9c81a89c5137e23544748bfb06820dfc1be881f019a3dda81ac6510ca60c9c1d38dbf0c0e2fd441f8865170a265c81a881f13a6274446a88eb20360dfa81ac327074e1e64174879306fa1df447688d513e92fd61938bf49e573cac06e45198c0e1462819c0b10a921602818c79516c940be28a8680a05b16642d88aaca0571d2c1524ca18052009c650812ca0532364447812ca04f108c2b5502592863dec811c215172940862a480b90b01407e20e856aa0370c9c7bd8341108e02cc80bc89902c53f961368fe516a6405c19383a7203e20844e989d111aa32744e088eb068236fc1bf85530372160480d501f8cbe406e3f68b2ea02f2d4c56585c320362a1c5038327074e407480b881ea03b0c9c1d387930f3a0ba45a88b4d06fa1c5447688d5128627d410986d71695406e56585c31496281c543901880c30c9c4e289bf11aa229c474837f06fa081c3a782a500c2086c0b180d10689406619383a72012316c80bc9d313a223544e088eb1f8e3dec6df837f0c16404480ac89310b9402619383a710c621a444c90091b7e182c306885d17eb3dec1638bf511a1402619389c5137e2354474901106fd3f9619383a70c0636fc4df88e917f60df440f882105d23f943018dbf137e2fec41086510ca6207c1d3832711d20df4174837f1392371c4e288d51c76170c61b8ba9201229ac5178863170a22640b180d9068a15740fd8ffca02703641a250099c762ea44108653103e0ba463a88d512863f1c7bd82150fda40227f2c6531fca2b52808c3271f8e0d0406881629753150c5d44fe58c0636fc4e28e3b186e27246e389bf17f6235419383a712863f1c7bd834114be2a6c10a80d11fc9403e5e1889ca01b1ab46b44c558cba3152805c65d19663252804ca4314fe3f9620286511fc910164348405170909b61368f5795c62afc57690011eae2082803c33510754016575878b15cd400e06a8130a00319343f68ade880b2174202883c9f331acc358883c910b19347e6426d84da22145aa8f991a262c7a7cccacb150e281c52585c307362d4c4b389bd12862d2c1098f99103e27644298f4d1ca93e667ca86d692cf0e6c19388d111b231ac4748bfb181a23dc1bf837d103e20841ee83db03760ba427c8185061a21a45c288491142217444a896703ce058c33080d70a9234cc269855e910b22147cc4fff9f562e6c7fec5410a8620f27fdc64d1b753d6e7ad881e9ff3083c15c4f9995ae2dcc7a5c7ed16763e6463a48859e9622141364ff790b6091c02782729feb0e6c7e84ff382c60dfa7f8c37f1fdf05542f24fed881a1c242ac87e317b10bae17282eb04e13fae1cc815506fd3f9e4348b8510ba3eac2078562880b15042028558910b170c4428ad51fce194c328864d1fc6207c193839b1fa23ba61938a5f15363ba44688b9111d20d7475a80b906fd3ba61938fc70682034452f8a9b1d6a3fac46f4eb586ba3ad4774810e9fd723ac1bf8f7706f93fa62ac83ff0db53f9e2e18fe310413f96277867a9fc7274c46a8f7b1f8e0c9c5f989d910a62744475839b1f960f6c1bf837d12860d0418381fb01a2058c52f8fdf912e226442088c31fbb3f6c1524fd781a2157a442cfd7110a3f747ef86410c9a0dd43c28327102620441cc8e4d0c4a250c1e388d118d60b6447488f706fe05547f183db06223f827f1c7d90fba1cb429a84fd0bd53f7e7eb8fdd10260e6462b89429fbb3e64410865306ea204c4088625078e204c16c83990c9a087c3c28fe318d623dc1ed8fdd06223f7c7f04fe390260b641cc821b042a087c3c283270b863f1c1a080d11fba3f7c7f083110f121e4c1ed88f711d60dfc1be8be582c62f941524fe18fda2cda7efc7210fb13f763f68b30910b207c7ee864d0ca6274c46a8fc713a223ac47083270b86204c1cc834106fe034406b8163112e22147aa4fdd9fae3e6440e4fdb8a823f6635d88a69faf0e8c7eac64d1fa71fb45634fd181ae25147e7cc6d068123361568756874720844ec885313a223ac4e988d5073628bc4f58a6b0b86250c7e583a311993f3629e85809f970e6c772c1dd07b90e8e1d18327058a0df2466c9d311aa3f1c4ec885313a223ac193839b1dca0f6c1bf837d12860d0404280b303f6058c44b88991156233442382250ee20c4a7e4c53d114d3f1e19383a51f7303641a04ee593b2214c4e888eb13a62354193839b06fe0df41a083db0166058c1708ee49e9709b47a58fb916e5011600d801700893f161a0818706fd3f0e26587508707225445f82a5070602cc0b14fc1917e2e127dfc9b90ead3ef602584769f771c3436b4fb99a262ca27a5c26d0b863d2c7dbcfb50c9a1fb459d4fb590423d264ec885313a223ac4e988d5064e0e6c7a44f4b9a26) (ReplayFast.packedGroup 6 0xd12833cc9d0b0d36966df8da50cf53b760528edca02330a448c4fd58ede2c3a7a5c76f16ad3cb63bd885c96eb1dbc3c58b5687473ba45ba8f2d158a3f541cd8a2f13d629ac193882113a223ac482837d052e0e8c564853f0bde174467284990eb62b42796cee916ea3f542a88b75145e27ac41089d313a2276446a885320ee3cb45648327073623ac1bf815f02b60df46b9894306820b9c0ff82c521053cb62a885c31e912dd6774826d16ea3cb47a54fdf81fa3f327dbc53d0afd3cb619388291f6e3cb41cd831107b623e447b88f511aa23ac5fd834112863dec1bf8821103e316c0c382150376191c3c98789148e2a0c1c18b849e5b0c9c5938b4514b6285c54b90670c8e14fc2f7839b13a223ac482837d19ca174414b8f2d16d13ede2e18fb713a627444ec88eb10a6422446a8327164e296c50b839b1f960f6c1a0894306fe0df47bd8307016608547ef90109f6f170c1938fb71042194c1cd8311103e0f6c3c9878911f223dc46a88eb1ef60d044a1837f06fa02cc0c3821517c93ede63a8fe096eb0c9c2a88b751f6e298c50f8b490c8e0e6c41089d313a2276446a88eb10a6250c1a08f7b06fa0dfc83b83db042a056c0af83072105413647f896899fb33f47bd883e9f6f1544774826d10523edc82689d313a2276446a8853210a42261cd8e52a10f1ab4453508591d60c9c5a28a5b142e0e6c1ee83db0682250c1bf837d1ef6078c18380b3042a420e06e8879117a20ec7c482a4a09b4134774506798422d127dbc26d1dd241e441483271042207c62d86470ca6291c5418b45073641dc833879311f2218c46a889919fa0d04066816296eb3ba42a885c31f6e170c2a88b751e92207a5bacee90b8615441ba878521063d2430f89e5104231d4320902d0bc617942b7856b09b60fe483080ef01ca2dd40bd8097011e23345fb50838c3e170c2a88f4920ce20840aa86410bc941b683685e29dd309b477488091065420643e80dca0ff0b543ab4ee99dd22d4a7f4c6db1fc726e43ad4f8b93721b5a774d07f1dd22ca456a89d1120a274c71d83271fc63e2c5a3853f0bde241c2e884990e923b9c5b58b5d0eb626e47f44fe39dd241fc56a8b290b863f8a83fcee90aa241fc3238f48a0ff3ba456a907f1ec22d9283fcad513a6235483f839b1dce250c5ae82131f7541fe41b826ca0e717d4839507d96d61abc5ae507b8eba2daa83cc9d910a641de1cd89449dd33ba45a95075852e0df2839c15b0ba541c62e984c90bb13ba67748820a0df012c239506d839a17a2835c863114941a634084cf0cf9417e82f8572a0c3067406280f49dd33ba419386410c8e2b545b98b470c3e17940aa906120cf0c9c1cd9065928a0dfc831c8eb11ed41863238b470c9a2ce455d859b20c223445c8835b0fde09345b2505d8bca055482e4f29807e00e47948a3aa0c3187c2b7905f819634d41a04eb1864e3ac282ecd3506fd3ba67748b529eef0c9c1a0837f06fa03440dd8f769dd33ba47c588209d630e9475850359f562e12800c4d7107d22fe45f82a49dd320847748faf16513ba6594864d0ca2194c2e1881f07363ba27fac03b007a0d8a67ec327074a33f27d7c3271fe9328e1be889b852e1d5a136c26d11362b8c6518ae10be63ebc81a89d09947226c1368ae30b8640044e989d111c223ac81a832d194641661d482c706f9328e304860714de27bc42e8893065a0d748228ca2a003226c8009058a0b70cb41ae5001a002208282cc89b15d9415e2d79026a0ab136429a505187422512827ca71002e006c00c8964a00340045715035938230fa756c6031d59226e44d826d206a2b2c8238ac8a06b226c193826d074e40d459e904f11a2236c4748bfb13960dfc41085c51b7d413e5a99051163e0c9c1d389431ef60d044fa8213042a032c5a5904f20a72cf45438a0714960c9c1d38dbf09ae17b42ff8861184e3b8c59788210a8a274c4e888a711d60dfc36b815f0e1e210435b8b4ca0a32cf42fc8dbf209f26fc5fd904d9042412e3f68ee2a06b226c1369047168e411c81a89bf17f631d43f68b2ca06b411c5418a47140640f481a8ddaa093069c0a950478be6191c6df8a2397ba2082007c4a5125a0194511800ea08b06e405c81629fcb1ab437e86d091373f942e1826d11362b2c435ca87140e292c19383a716a6410c4e289bf11aa23a45fd834106fe207c4108c5b030e02cc80e81bb10d5410e19383a71b7e135c5fa8f97031606541bf9041868223544764f978c1e211c4af489b9fca170c136889b1f2d40e600c89549f2f27ac5358327074e40f47cb882113a6274446a89c111d6250c1a08dbf06fe0df416281fb0166181c4308865108e22ac4628899044a058c3b2808105493e5e3268f97158d40de00c899a9137170c19383a7207a40e481d89c5137e23544748bfb17e6250c7bd834106fe0df463a881f1042085405982e90ca6058c44b889910fa230c06e82a50e9e229c44d8007208640da81dd03d064e0e9c6df860717ea410441089d313a2275c44688d511d6371c5f9894306820dfc1be821501663c9c41f886110ca40ea820c3270c9a350482090438fda29fa6a0c84f1a822fca820c653074e2fd46df8607207a0c9c81a8847000600ec44c835d02c6237c81fc8eb06fd40f619383a71f8940e62e18327074e40e44e289bf11aa23a45fd8bf31286)))) (q (q (q (ReplayFast.packedGroup 6 0x31661d383272032406c36490da98230e9c19388e917f60dfc86d8c5b0376402251ac75f16d526de1be8747103d220654d8a1b0b5626da184c383074e0c9c7ab867516de20844e989d1117223544e088eb1b7e1ddc1be837f0eea1d7c0c58327074e420c5f183410426085454d8a35107e21744238933117a21fc36b82a50dee02040428309216e0b9c80d851f04ea17e40258880936f33f455d48bf91e2272a440c15f02b603721c1cf571efa0e0c56b88bf1101259e60688c6917f20ac8698ac90caa3f4a440c327073620844e988d5110216dc2d48aa319d22b12440c39b064e20844e888eb06fe276442989d311c2235433a834107ba22fc0658187016606cc86a8ac501ae079c45088811ea922fe569839b064e20844e888eb06fe0df44ec885313a6235451786750682250c1ee83db0196061c05981fb058a06cc18590d5158a14f406b88a703ce20e445088af04ae35ca3a7c53d15890e0e7be83271eae376c1c18a63153e2dc41cd8f4887070c9c41588bf0e9e16dc2d4859f21a60e0c58d8aad073642246368ce88e9f22fc41590d30e9e31ac47b90888e9f259c32d86591ef60c9c3f589b7182214fc1cd9089128623e447b88f5042a229c4758bfb06fa436c40f874f0f160a945298a8f1f81304659190890f16304447a49b7864e20ac62c4967a1121fac47a897b16810e0e193865f0cba19545238a830736422447c88f711ea23544758bfb12860d047bd837f21b6207c10a8187170a1e241c148bf864e19d452d8a17152e0e6c45f85b70b52167c55c8b27166e33a432a8966917f0e6c54b8a5b10560c9c8698b450cb2196c4db88d118d623a45fd88f706fa0dfc40f83db0b9a0ba4186889f170a1d3c10388be936f20ac1cd8a97142e296c1938943068208543f58c5916c62c9c29f80d1136e09341838e47170a237c41e86b7120d43be23d83f7085143b630a856ea1d71d7459a487390e61982874c3fb0a0a116262cc62918b1439e6b58c9d21754396603855ea1c7207469e878b16c13df67be8ad4a1c3032c2af4f7d864e3df27a4cf492111437e10f8272a1bb029405187c4a1b71e4c40f50d983461aaa868c40908d91a1634290d0a1af00c401a89fd0c5215d2342c0a9015a1a1435550d58c5215ba869c6191021434605480ad0d51433e01f803b0b05433628f90cb80ca24ea809c5d90ba2057c0ad85f717290e9619383a520252e765ce885c9efb432c5b78a5f15363df2865cb6f21934224863cf6310413df67be839b1e9323e447b88f511aa23ac5fd8f7b12860dfc7a4837ca18b214c84450c38c52409a860c9bd167d42fe06b855ea17b169c30a90269efb0e6c7be4f5780c23d5a85dc43d21731b9c3f1857ea16f1e4c18490b2a16b18241d5880ca16737fc40f50b183ca0f82123c6b9048e1ba2857c56b215b0fe4855c4db085142a63b9883ea14f41842b950a58bda34d2851c2a506f9428635d877ca13f20fc0ee8307170942762f6856e90b7216c430509b83ca0372808d01108d9425629f8558a0a710d4845501d83c6065433e4f4f82162102774c0cb0ae539562cb856a90d7166c2b7426d8c3e15ba030c32704da3ba40308a4b140e2a1c5658e5516aa0e9c84a886b163e414c4108c5b103e407484e8f4f138a26fc4e588d511d2214c7e3837f07ba06ec835d06b03cd3d3e5038a87149636fc2fc8967137a2f8c7a78b4aa0a70e9c19389d313a2276446a89c111d6214c7e38dbf06fe0f742fc860b0366406a435c55110d615441d38a87140e0c9c4108ee713a627445a588d513820d045f18f7b2086032c10982150b86414a84ac06104da3ba472a8b5515962d4484a909b103e1e245a787850ede2d2c3ab8f951f1542761d3832719d2234446d88e913960dfc6df81bb0bf2402284dcb1f074e2a1c503832713a6274446a89c111d636fc1bf837d20b217e4305860d0ebe1dbc14b8b3d108e21945a78b4b213322644628b990eb612cc7da8213068a03442a98163114e0204815c2072055425684a855110d721ac2e1904aa0830c9c2f685c5184e0dfc0659040a12f23541a050958aa20e9c5438a0714960c9c41089d313a223544e088eb1b7e41641bf837d0eea1dbc0c58f97169621740af85c9114e081c41d86b7169a1c3c849c6d704262f8a823c76f169539565658a8714960c9c4148b510736395447c88f711ea23544758bfb1ef6250c1bf837d10423d2662d881f042a06ec17483a3970a1e2445f4061864e0e8c40483a700c229ac5178f49158a180c6df89c5137e38ec4748bfb208e0dfc1be882118b6207c0dd82e90c822e1444a8ac902aa2b142f285eb09ba18fc0c18ba902c53d2603083a31dd2411c7a48c751fa53d262a88f48a07b136c2f44fb39382237a7a3c76f159901861d183a71dd20c9c7a390471f66180c6df89c5137e272c47088e917f6214c1bf882118b6207c0dd8ff500c240ee05183da80c30c9c4df88e906fa0ba41bf89c511aa420c0438863170a231444c80610a863ff40b1821520253ece8238fb316393ed636b86db0e4e109a5c1cb831b7d3d1e1d183a71dd20c9c2a88fb50c8e194c849903d207627144df88d511d20d047a3837ea127191c2a8903b2123272c847c85320a13ed62a890471f6938863cd843b1c423252846c4230ae1422e2a3857e99fb1dd467e50858ede2aca841c0290056) (ReplayFast.packedGroup 6 0x441cc83b1135620ac40b5167868223544e28cea9a9714fc67886551a9545963969114a2c704b446e835ea2c30934754c43d1d51439610f870921c9457e3cb8868837b0d740de8820a2bb02cc0b0515b806a00c430f8572a27305541c846d9806a00bc37b91390db1456632a88e5120234e28abc5991bf945563568a28a1af00540098011135e16a486b515385ce21a28a8c3e90945453e473835ea29b1d7c0114c238d6e2f2a3c3c7870d6a308a8a5c015002600442f68619127a452629f855ca28f0f840c783da899f13342678d48a28b450c1ee8191031a34ca8a1c197032634ca69acd3507b5450610c8ffc9d0f075c74343098cba0c2289fc0d10681444601a8033222144f615a875693cb005400980110bda180c4f289ae8d8b300448386c50ab144ee1248b84a27314cc24b513781fa075c0a451359f4e22a41114db78d5a093472388e3117632e45e1827508ee1ba418285131b6d44ce35886b3107543962068bd906861f8c8725131812e116a897c6b10d662e52896c6a70ffe1a8a895c43d2253231c4808d06a24f10f46d14d3f8a7a035c69f8d38a24b0da44f451238caa2082890c153029e070c0f84def8a7a37ba88fcc711af544763ae8022a23707944258cf0a2333ed450651178dd604147c151158ede008a603cc070ab1444e2078407172944463b786db1419443e44f89bea21b1ad4704510b8a0e17a2884cd131279441e0e381f0a20b16542b74f4f849a1adc7a7835ea2070da4880c0f106a143fe2c18d990dd543f61268107087a341c4ab88e706c143ee3968496a1f3110c2228b86a1ef0f0c1e2807697b7204c40883c3078a2f6a625c81310221b5c0d68c4aa1eb2504879cb9106b93c861df8f20a1e3410c1ae50dd8a7e3daa864c53d01ae42de602855ea13314cc24a509387ee1182841c5330d55410e48388de9da70c14769504186ba2eb65d688dea0530e441cb82d5079d38761928e1ca04b0e4416a8396a0370e8478e501983821a8a804c2e703fe0a8a7fac7e5067d270e876861520c217944e185e89fbb071c0f74fd99512006400b89a49fa71acc19488a6972708645c94fc18d660ca44834f9f83920462066c0cd06560d02621c56f0ae206b46214f938e563e2e029849297431ad45d04f7d8da613927bdc41f1ca93d5600c801b00853d2632c8c949bbf00c401a85749a831c8436a4cfd8fc2316616b86d6982310946e94bf588e628ea5f4c659103927d632a8b3092c714fc2e943a3905a434a1c1cf570706085456983a315aa258c40f87850f121e2c5688acf0ede2b343ab870f1f15258e2a889eb14d60e9c19389d313a223544e088eb1b7e1ddc1be837f0bf2182c306876f0ebe0a5c564884710ca2b3484c8ad0874728bc4f58a6b0cea2b541d1896313a2207c3c58f928b9b07ec16282a4874727ac53583a7064e20844e989d111aa27044758dbf0eee0df41bf87750ede062c4328f97115a17244538207044a0cfa184c7910872377a0fec1fd044908561c18f5706120e8c10a85cc92c70e9c19389c111d636fc3bb8f4906fe1dd4330c18b1f2d08565f489f517ea0e9c1938d41042a27d45fa896311a219824b1cdbf0c1a1ddc3058865118a0e9c3af85f9064e23a45fd8c1106fa436c00282a48cc327d46df860d0eee2fd4305884712c60e9c2fc8d41064e19d41a0855319fa406c62c866106fe00fc01d88ed193a160a6a0c08300fe021432c901893eb2fd45f489f497eb0c9c6a04be98ede2a2c5f48a8f0e1e422447c88d521252fa6380878b17d243724fac3a7064e19d44fa8bf5042b27144df88d511c223a45fd8be31ef60df41bf90db103e08540dd8789054a23147fa808697eb0e9c6df90430caa3d2451f9041148527d632c8c5b17ba410a2e6c3a314b6285c54b85cd0b5227d459345cd952e285c52d85cd13eb0e9c19389f5138a26fc46a88e917f62f8c1a08f7b06fa0dfc40f8c5b042a03440dd82e910da021c42088c51fb927d61d383271b7e182c3068bf510ca20fc4cb8f550efa27d446888e917f60df41bf881f18b606ec1748b849eab0c9c4db88d51fb60d040689024936f23b44e989b68b9b2c9c54b8a1714b60e9c19386751eaa27144df88d511d22fec5f183411ef60df41bf881f18b6085406580b303760ba44368087108243b44628b45054a17347ec4f55964e2a5c50b83a71b7e410c32a9041166d376e0148027109e2fcc81489e6910322444ab43a3a1920e9c193867514b6285c54b882113a627444e088eb1b7e41641be837f0316135c432899710c223541d3832713ea2f8c1a0877d042a02cc3a588411f3e3f6c7cb430987063d5c1848b6f0746220454d8a5f14360e9c19386551e922ce44e285a10b2a235455d8ce91651220654d8a5f14360e9c1938ddb138a26fc46a88e917f630441bf90db18b62ca40dd88811709376e54d8a5f14360e9c19386751b7e410c306860b182223446748c591576197c2d08b3887472dbc54d8a5f14360e9c1938ddb0cb2196c7a489c5137e23544748bfb17c63dec1be90db103e08541d14f498cb619641d383271b7e1ddc2e285fd0bfe0dfc41f88f1170a276486d4ddb96de2a6c52f8a1b074e0c9c5a38ddb138a26fc46a8c1106822ca406590ec9bb72dbc54d8a5f14360e9c19386751b7e410c3ba860d1822234462c8cfd837606f41bf8e2511d9)) (q (ReplayFast.packedGroup 6 0x335a7ffc30f10bd2f6e1f3908a802300445ed4f2180223c827aac01121ed39460088f54989700446254c438022310a022c011008932260088c8899b3004466c409180220242520c0111481023e008808e8087004402140938022024a023c011008d392e0088e508c5f00443174cf78022392a5d1c01117452e960088ba480ef004403b405181ae07948928cf702623ffc42c8050a333195440e51978b5e03d28cac5af0295464e26d84bca3230b6418f518f833e05ea8c6c6b5114d462e3148c44a3130b4c15c5187834205f28c0c35106aa0d9c11e517d8cbe20928b9c64d0cf52e4e2078407172545a60f786a69f071e8437a421d8d5a085c10e8f8289eb160c27a85809f073e0c5c28271059620fa10ec24b05d61ba210bc21d042e2e528a5c53d0abe087c892840706860d1c195914310820b3c430512584320ca41a150e58a7a377e06b8c0a97072e0c5f14d858f5a44f2019c04b1f7a00cc2394c0b8e1210346058a0899ef0eb4110834699a310f450ec5450c8615fa0dfc15d037d283637e843d081a41ba4fcc04b13f121be0ef80d510dd27f62a289fc9413087c87287e517b12806121829093fb19542c0412b83ca04aa277c4ef0a4527e621b847293cb180c4f249f183ba217a4f2cc050fce2e6a4f1c6031a91277e29e8582911f178c3e0c50f0ea906de0db88208db3270447b44ed840207e419f42e385c60f6a037c3310a86241a019c4eb0a45009634184ed0a4100560588b94802710045ca4011802a00440098025133500c6341802f8f820f8a012c025005e27c401880330ffa0d4a036c53d21f900d602588df11c623946008cb9111e24046a48fbd025e3f342f6851303ae33da012c0110026005401789f10db20cb449f8d85135600c4019802514120d4c1aa89e5073220344e5885307ba28740f29124804b00440098015005e27c436c832d127e36144d58a0d005e27c4018803306aa0e641a980110026005436c832d127e36144d5832f06621f944f189df004a01b440689c5137e272c6b58bfb10a6316c40f882107ba0f6c50e82e50c8206dc0eb8367105e1fac01a806f170a1aa44aa895b107a334429986eb086e27e2036c02f13e200c401983530022004c00a86d9065a24fc6c289ab0bda377c4fe85f9127a28741b38369105e1fac4aa895d12b6093403686410cc62084500911193a6041c470836080db00540088013065a24fc03686a503de37f60bb85e49b0b00c40198c7b877a0d5250cc10706c12836888802293d317b435046d9805e27c401880150026004401989e911be238c470897718022f0c47c8a1d06a60d541b38369073225544ae83dd07b60c1c188830d03b207940ef8a19141201bc36c87eb12b600d450686ad1bfa278c4ef80250dd61ba427b8b85107e103c7f2821709ae3ff42ac4035806a00cc6c24a118bf220324f4c35b00de287240bc53f0bf21572037c02f13e200c400a8013002200cc1a98367142100be017806f230e2764429917c80df45cc500806f230a2822017d173140201bc504864d102e27a419289e313be00c4017802522d228742d885b913fa27e429e914b11be23944708c0118d624046e388f913a645147e6915b1f4a0b2441280fd021a20fc0a48b8503ae31ea8a5c32500de205c4f49169230201b4018802f06ba03f40a481d703e207048c389d910a6452a8c3c06f22e6280463a8a08a30b23848c1c9d318e946068c181c5102e27a40178031039e46028c1c06f22e6205c4f4806d006200bc00881f1023e46060a5814922d31ff48b4517f8a3a1f126fecdfd135d45f6037881713d20c940368031005e0d7407e917d02953de61d68f7885930eb419f82c907b5219e0688866a2fb075c0f881c50382452a8bdc6031b7d452e00a801300220f7467d8399229545e62cd8570a2e70044009801522e5216e42d804ca2ef22ac112517589ea1b9a78bc7e9049a3c5a037c011002a004c03789b122e71fb44cd517186020f52508c955049a1fac508511987620c944e989d921eb23544708853067e0d6c135916aa1e717e432a8db480df00540098011102e27a48b485770b6e43cc1b5895521ea27f429e832500de00cc3f5895b049a0d6c46f89070d5a44628b7c82b21a545b632a8d72a2d70ec41ed5169802a004c008899aa0470c94086835c8437086c8114fb9875e3ee28adc65d087215fa8abc789103d452e1c8893ea1eb205c4f485ab1bf943ce018802f0022435e0a781532193070c08f4fd1880e2102686c82118b621ca40bc0150026004440b899a980b0ec406b860322cd27964f28a08902f00440098015180a26ac1d88817141207941928fd107ba26bc47c915711c22ee45004c05802200540098c050fda26c2602c81714120c9400a8013002230144d7915b127a15143218ddc980b041c0f2832501ae04ac8798888902f0c9400a801300221fb45008107219220ac86b80d7102e34fc60283411a1a19042f688d912e2223c2d9812b03ae1a9240bc7ed1402432486b80d7020e0c9440b90f5229543263f68a01020e0c9400a8013002226ac1d891690b5216cc4fe89f91a1b035c29e90c90682234446c8c29111e34328b4c011002600544d583b10fda28041928035006245a42f68c050ae226ba602c0d7180a33c28b4c3b10fda28040838325006a00c42ba89fd01ae410240bc0150026) (ReplayFast.packedGroup 6 0x24746a94d79923a2a3437b8d7915022a7439087290e1e2a645368a91087a019c5448d198a3a19343c590b91a3148863268d3ca43f1a142c2521d803a03d281ac78f2069486e0338a890fda31d4540521981fa221290bc3a11ca533fe48e8a8d0e5202ac0538cfea42b03c4909c36506a533fe11b8cfe813b16c41b5809ca29f453c4c55211824e04c409780cb020e309c540520f841a08f2902c5af0add3a7e02680d11d3d475e540853d0862019c544808b0112023454084610afe0fec8eb51e1864a0d7a89dc79d103d31a61af8c6904e540be1928bb89c33007c07a4e15a1f6424c24a43e385960b3c1f14db189ae13443414d938ca240ba6b2c6ad0dd125461208210923b2474536895118622a5635686fd049a388c3744951952a2a746b28951152135963c58a99105238524a8ca951aca2a744ec88530f0a25446c987bb153135966b28a9100ce2a2463a8e189acb2a543c58a991aca385254ac91d14da019c05680ab15421dbc3b28a99152a36c43ed87dd0fe620ca873c7f90ad536c63c287a1103e2a444e986ad0dfa47ba48ec0ad0156439c54c891d0f0a2a7439787da9b030fec22d491d953a207c8738a9913a6327471d872f024e1b040338a89011202343f687eb150219c4548864d0d5a36c437d8a791b0229f429e8d39123a16e45344db18fd62a443f68a811ad6327405680ab014e42ec37386e914f210c41218db0a1cf019c54480ad0156029c6ac8a9d0fda1fac5408a910c9a1be441289d3193a35ac85d89b518f229e421882430e6636c624a87fd052535663c58c31952224863f58a9c8f7b255c64e885312da274c3de4685993a460a034c64d1772358471a406780ce29f40348a790d0a2a749028aa11c7e36c2054cdc314d101a60548069015a019c53e8a9d0b521a8c3208685105e2a646188d79150220744e987eb152224848734c318d0a30c46ac51398a8a19546774ee99dd20d026acca990d0a48143c58d5910611a160338a7d0d0a16a454e406980ce29f430a80689fff0ed453ac60d1019102630584090ab1019e0338a9c813b1fb48f04067815202742db80a7240a2a842a88127015a1a8c320806706d2054407e882113a6274464e8a751f9a2a0253ac905138229d2033c08b01120234827806706d629b4700d1191041019e05480a700ce054c0a880c301f129d60548127015a02742db86a30c824814550808b0112023433183d5150a17e45088c3f12c60e6489c8a749b73079c1f04ce786163ffa512ce010ba11b163628410813b027405680ab0152289454c89510d4e19046738db89c6310f488b891899cf38c405680a9013a25443538641144a2a649028aa10d0a14f44e98c9d153a16cc53c8cef19ce2a42512ca25153931563888f80944b38c404e8685015a02a409385b30d4e14f453c86411bc235624f0d1db209d21467418820813b38c429e8a69240a2a842a8808b0112019c04688510c1a17e43058a85153a20bc54c83d523b629c404e8399074229d41c8817901ee21563fb8350813b041c512809d13c21dbc3bb8a8d107e215460e8a6d06220f6c47c88f511c2327462a83611c6e44ea42ac8550e4e29e28edc0d707620c945d6cbad177138de082865f0b0131566148bfb18a9381e118835490a3214454c8c31905e2a72428cc3114f2214454e87271c6e2a32428ce310a7a02b40538a9d024e16cc8ed8497092a0ffc218885098630224045808d1c0e2a14718853d240a2a842a884630ede2a74546812710aa482c035875f152a1b5421384bb0bc6359c6184855824e1ffc38791db10a9381e9028aa1241e381c546520f9c6202a42e18069015a15dc04680890ce61a8c32a8a9d1c6214f43ff920d9042482e4e98e3b23b948261d983daa40b48144158a9ca40f12ec2f152059022186403450a9a1522e12017c1e5005e1a02901c2cb07b51eee3dd8d34a403187c03451ff83b20f728fec179072947ee133828aa3f3432c29051f7926614828ebc6410c86475a70bc53d1c2d1b6636c83dca3eb07946e54e37905638da8f9cd2f104947c60bc85e8a3df35ac6be51ed9b8e35ea8f5c88d019604c28f4c977129d479e196900ea3cb241c46f8bb8a3c7151477c9122a3c302a4053808923b1477e197824506b547767c08558a3b702b405486410c9a1a8c54451d982a2054c061811e923b022c044808d14fa14f42bf891d07fe0f2c2ac85ef23af178c54251d581e215ba8e9c4952126125a753cea708c1474620d87550a1a0ff28e7c3bd071d42ae5c090aaa39b38a457f51cb8356335c00f80f6a3930cb41ed9063a0c60df28e3c34f238b0ee41dd8076a3870e542f0875aa38320343ba83ab10b946fe1c88397035a0b5403b511797be30a485c857f0b0a1e6c3f185470a92445a85ccbdf185242e28dec36706d201528ddc9631207240c4eb51b98cde05d42f24f9d8a963e728dbc8110c5e46d61df8812a36725e446a8ff59fea1b428d8c5330b4e1a820c7c5190cf619f428a818f10bd46be40f8c5b036e0b945c251ad80de0cbc42051ab80ca26643be51a98d8e3fd2885d10b0bc9469e06c919f193234ca495c4a5125622628d2ca690032006c00b895ca2ab0c948aa51a3864a0d6a8d0c51b0c0245ca8cfc1e30c0a19f28ced0f706b60d7412681071569466e55f8ae715d63c7456c50f796663d4c57a508b890e))) (q (q (ReplayFast.packedGroup 6 0x217a952c76f16754a8e40983bf1c954a861a78d9b06a94a7e3ae8b36a53b1d9459a529b905a46da94cc43d0caa2c2a901c2cf24054a5e40f929593a24a4e4758e5ca52305f403b81cb077e4a3e155838ea40b1e8c3d28016a37b0394902406780ce46f28dfc067237d471e03391c6a36f019c8db401180ce0042790c0671e413d560338f549897019c6254c4380ce310a644c067191133660338cd88033019c00c401780ce005a00dc0670035392e0338e4a8c5f019c3174ba380ce2e8a02ac06700a9015e033805680ef019c03b5187872a0e3c0e59186a51b15042a18b88a517019c310861d00ed4a260d29100a50703c4941415790c2055c436526580ce499281bc067003640da4a4c83d129220fa943c24d16994a1635286a909c214da8e2c06723894a0e880835325030b6c93fc1ad0799407633d901d23f140e6033801b207149f63af8b60a4f706847914ebd83a63af293cc24d0dfa1ab410f86d112ea2e441ad5011a022160a93bc56f0ae6169c214527580ce189c315807684e30c448588abd06d21c1c1ed8399228e2a7c5318a1f0d5a0934880834f1656084c13888b7116a25dc5ef8b910da21bac1ad87710ee60f9c939cb9310c149c6412926f9ada3592936c78b1c1a31e2935c64d1bb949a63ad875505f60ae2441c0670032005c00d893e90f721ec441526780ce188c932cf551025498e0d583509ff72f0c4ea8ffaa4c319346f0525f849a1c0c375525d887a2a046cc8584896f008425b82baa4b7019c25980770c3649660b585e49e4707247915257834607ba92ac1d32491494e0b88394a4a30abc3ab51d1a3a22baa927c79515d149363988d58a497014c8ec51d1a3a22b92924c1cb0bc9491e5fd9122915f22bc45452458eba2b92921c24d04a6088a187c3b3061e0f6a920c75f15d148fe80488bd10b945762eb85d10376457291ec3170fb948ee1218d64822f045c0475239938a38ec6a45237839e032291ac6030c9a2ec429e89d313a2275c71d8c9d1382371c6a48d330afe20348b9840f032611143bd91f89c2b3854919c067050a0152918c36b1d9548be3eb905589fa4152916c9d1103d48ae1968362a453044404752278fb2486e168831ca42302f40b0520184b60a428ebc0af107547463b78aeea35b0b6c1c7519b840a0a928c4c7951529449e3b28ae4a1f31cb42d9848ca1731d94574502b865a2b62809c4dd097d3fe657d821f15813e7e56c83a123353e46038863e9f032c043b78afa9e47031c0bd4f11954a414456c4df98e0a10346fc4ead8df61be458a4e5180ce005c728447f9d5a2c7c2fc8b3c88fb11f423f84e4972f150410c8b969e1713f426c85389e130f2c2f585e30342138c31f4efd83ae3a226d1d00f1b453bee0f2884b173504ae06b812a83e707c40f981a300a6053a71fc3250d5a384e29e8a290fd2111422188e71ba937ae17c87569bcf14f437c843d081a14748088cee9b87019c00c801b002e26aa6e0c493092a137c2164d8187fe124a6b3c76f166d356602982929aa70bfc0224d3f980a2ab2022c067008934b60558b5e9923433c6484d118fc63c2267fc53d1df51e1e3808786842b09a410a4061866e01823d8c3251a7d1ebe033819d00ed18e63d780990f6118d631a80730c7132468108f1098df15147914c318a7e404a5c9c7e5235928263848a08842f00ac10b4aa180562e4a54ec03f21f10e0e19b8382895312a48e84a99941e3e42548c3ed1df92a361f98f0a95131ad46964a818dfe449a53ec59521a929e6163902a94e30bdc7fc4a6d8a0a3602534c20d231128560638f9e92432d8448ec75f16c51ef63b78b62824f019c00c80170036256a056ca1515d502ae6f58b6c8153019c637404580320112053cb2b110a2cea046c0210475022e448894a80d732446d04067953a1fb454e87eb123a2a340358a791c7e29f409380a913a602ac64e8e3b00ce2a2405680a71502475c0458495154216e46e08a69011a2a62055c06b14f224745468727153902a690d8a9c811701ac53c891d151a1b54045842314f9023608381e50c9a1ef4442408b923a2a340338a890113180c7c08d4880d72a74035891d151a1c8436b82131ab22a840458089011a34444e988d50152413c1d88da0815330c453e80a9153a33fc536806b1a22274c6b58e3b14e202ac056891d151a1c843ed87851aa60ffc2ac89210fc635f45484c31953a33fc5368d1113a622340338a891b8629a40f2804b242102a654e8d1113b2214c0338a891ab22a84405860307ba29f40f280a894e301ac48e8a8d153a1c8436b82131ab22a8468889d311aa30c44058da114e130c66888c3113a1344654e806b015602b448e8a8d0e423442618ca9d1ab22a844e08ceb14e329c467f8a6d0e0630c26acc06b123a379c546409d849a468a035c06b00ce02749008811106e1fac54c8a910f161bfc6a98067013a01ac9008811106e2a2428e83ff1c262936326843d08da42e448c409d953235640358a991542019c544851d153a29340338a8901160224046881d13ae371c34081e514d2370c04e904f223229b2526c06715121934709406b9aa601ac231842707f2019c5448a7d153214740458089011a359c9138a85153a049c3f68a4d0bc5489e32385ef18e619ea684c1dd1a1148966389172a447191c2f9867a9af326e41c74d539af2) (ReplayFast.packedGroup 6 0x11661fb8458a7e72db43ca8b66a7e34fb43ee87ff10654fbe1b28350a7db120c26f8534a7c70f2c9f193b507a94fae88a89aaa7d33a344d553e7849a2e829f1c3d107960c0417985e9071220649f153e591c234129f1d3cd1a5a4f863ee87f3270d4f7e7ab93dd95fe2bec3ae8b00a7b71d944ac53d9887a4b4a9ebd18f10314f560cf8f22a76303149d848f191e21fa29e9c32d0a7a1e1a502c42b085e007c50253cd8906137c21753cb89be1f729a2c07300ea0f32141d35724aa00649a28bcf1bd60a0a5e7c6d3179d0a0e9a293570506495400c9321071220645fb85e30c8205c417982f906020ffc9e587eb279a4f4637b93d10e5e34b29e8d36b10424efc4e9897927214f363f580210fe64f3495e8739083e01dc9e7c22d05b94f3639687dd09be10a29e5d34526420e2440c9386a68b4d5c92a801905f202a49a286d304214f2658c8b6d16ce2cec5b8925d157945865b18ad3162a2ae48b08b36a4bb041c92e45898b1211629e3ca3516e54f0e7b19050a68b37ac04a828300420074990817b276201cc9d5842885074d5c01083d105061b4c5e7801902ee074c2f38bf709660adc21387570e221c8c3d94bcf85fa2546158821085070f449ab80210dee10b41e5842b00e601d472284870912178c0e9801901520ac49e182830e661cb40558c9312a102ae9df8a3901550a0e0e98019056202a43208e45003a4e2464980f9042209041418731179e047c0a79345248a2ce455d853d278b0c946ee4bcf8cc617a441b8bcea7871c5c38d93c196de41ec5ae53bf959a2d5c5ac93bd9a0235b471453bb964a2c845938b23158a1e2454a53b99042207c9b2878b26cd37ae1808deaa76f23ac64f53b583a6072c2f353b3a75a3d5c7c053b1833a05ea9d7cae715be2b8c5758ffb274d4eb67ab8b04a757121c2b753a9864e327a9d3cae715be2ba45408ada9d432c947508b26a74b053c0a881a301f14e8e35a86e8a7432d3457e8ae720ee2ad29cfcb0115d62d447d78ab8a73b2c9c29e8b36a7372c9435a8b22a50f4a1c56553998ebe14f459a539795ea14f4579539596da38345b35347a68e2c829c9c9791ad64e3c9c8d35927154e3e5ac8b3116ae2c3c9c6c43d15114e2e368876515d2087c56853899c8a4e1e5b5938596ba1d945b9537fa6b24dfc818d03116d54e0e5ac879516ad4e065b58e0d16c94dfe40f89d312f24df63688b5ca6f702649aa5379863a4dde41987dca6eb1ca49aa5373849a38329b8ca3926bd4af61b392bca6bf2c649af8b70a6df2cc45ab8a81161d4db61b3834ea6d72d7c5b38ad715de49e61929278a6d32cec3268b54a6934d245985367969a19345995365966e19345a85363887a2cd29b0cb4d16662b3c5b08ab524423d8c95f535f96762db45aa8b671ff62a02886c79522194d765b18e0d16d14d6e5b1843d16294d666048b590d6a2d5a9abc099012e0f529aac265042128d651a8b6ea6a72ce43268b52a6a31bcc108534f8cca4d36696934b906e20429a4c64d16954d1e3018b4aa68b2c84592875d164d43ae59890eb166d49069208aeaa6870c943c353419c8a34b651c8d2ca48b2bac9228ae8a67f2d745b7876f16e54cf6240933b89be109a99cc093206d4cde0b881a907294cd65c4835aa66705c43f685e50cde4cc600b9036a65f0f541c85115a22a2562996c077265712cc3aa5253a38a494a0e4c1cf03920e5a994c2fd07a9031e0e480c7023d4c9e5b385f916814c9621e853d08da2fbc463532389be138c3554da38d6a368a5cbcbd91752158c5cb8558a643442c5fb85e8a63f1f743eb82ef05a21c9418e50aba1561d5298ecd490ab214fc59652018452480298dc2ad0eb533162998cc4a6330cd444f5317846e1c4c36b53158b364752989c59b261e03c42b784e31c963d54988c23306ad4c3e07891789e67056c799530da5722cd2985c6d716bd4c2657f875f16014c1e42e889302c14c1620e86d481eb15c451680f4a6071a3c344856aa60343ac59852ff96564bf673e8b20a5f73ebc55a52f9966e4a94598511d92b244744b94c31880230c297bc91510c14bd624c85d0a5e71a3c34687dca007077c801481b8a623d5440d52f191562182977c76516ad4bb625d9268a5d745344b952e98036005c00c89b0a5cf30fc1bf8fef8bda3fba972c76f16cd0c7e149829105ae0c7a971c077084a15aa970c76516254a7e94f8b30a5bf16ac93a856ea5bb08c41a943ab87562cd296dc2390db5496e333925aa5b31e94371c3190fb50b160fc82e7058a1b8a96bcc730cfd4b56083812aa5a714f4514515f8f32457a868c4cf21a14b460768350a59f17e42eb52cd8fa20b728d7c5e50bc605c42598076915f0ec417183db067e0b2413586e384ae22bc11240158dc61adc00a5001876223e44e289d322d60f7467582cb235e064480052cb91c2229c35b8dd4a5930f6c963cc6d067d4b161df8eba9fbb1aac7ee86a0a587204c40892c18c623d5200ac3b1064a207c4e989d113b2235447089c110a60d6c1ae8ceb05920d04276819509ae00521d5c75f166d0ea61c2838106660cd41d583a9172938363ca8e0d14a94afe18890b0a57b08a41a752bb90562fb295cc76516610ace1598018a56f392c40c52b58f9e1a92959c395039605f2958c09907a94abe3af8b34a55b2064955c3c125530efc03b52a78936)) (q (ReplayFast.packedGroup 6 0x4f4a055c3d10b1e50bc14180ab0c3e34b41e887cb0b1e0a0c0558615285e40f41ea87f328c102ae1e8858f285e1f2c14184e3085e1cb4399871b0dee02ac6fb8d2ca11719942884df7877e37da055cba30155163e3e583d10506138c5e7858f21161b4c3878fb528b24a2a845c58f0506138c3e58bcf07a210b4214928b0e3651622c7d03d07aa0f443e5828309c6422c3698fb50ad218542c7945ea1170a0c27187cb179e51b42164bcf8e421cb421447cb979e0f44a17903d21161b4c14187cb17460efca1f83d48f972f3c1e8942f0f964f1aa1fc2f905e60b723e5d08b0da60f445e7942f207a0fdc1fc828309c651a430d8077287e17ac1c6838905ba1f4c3e5546987a22f3ca179468a1170f445e7942f211551b630f8d2ca85f0fe43ad8deb17020e342f581d3285d422e141908b07a251b4a38cba3077e51be30c944ea8db34b4845cbcf07f20f44141908b251651ac141908b0c3e1854a34d03d106651841ea508b979e0fe41e8828321162e8ca34946b855e1d6aa34c28309c6519e21787310e2e2d745b58ad523122d92845c3d1179e0fe484585eb071a2e649c347cba59a0b7467987cb2893144400d508b979e074c9c38deb17021e8c00d4bcf87a20a0c27194490c3e4a2c845946328ce1c4ca2c93c68b1f0f4414184e301322f3c04881790192163c698546785065124271908b28c60f44214871f0c3e4a2ca32d4591a59518e39287310851517659a864d169d422e845828328924a2c30a83d109c65174211873d0fde44c4a2f83d5207b074c81e545f813202545e786711a620242a2ec28307a25124945861f21161cdc6969131855e1bc43ab508b8506512430f945f0e1a108c30a908b106651843f8945d22620f52a30c09927da33ca50aca150b25517e14184e308521c5c24190ef2892187c30a908b106633cc3f8945d87aa073c0e98592a8b72a0467593a6a8a32cec577902f15795126141908b07a2138c6678cd708f61c4439194510c3601dca2494599bd60abc3ab875b28af12e43d9545581261ecaa28d4511bd65114a2a84b90eb60e342f554559bd61fc42c99453839e3942a28d3c717460efca27c837102550365b58ad516ca50345b7544d99d64902a25c837002146d68da8ba2a89318649e354479eae3aa657c8ac115b22bc457e8af5154e09343268ea8a88b176c3aa850f0f65422e2b2908a9f3f3e7c5775443960636fc576544185aa0d52a1fc6650d121a1c679801aa87b186c03b5439a8724c22a1dc091266150e66df924087af38ec1eb543796522c0c5b58b3916ca2bb429e8d490d6a0c9c4b35435835606b41aa543395ea041c55353a7a74e2baa540cb6d16322cec5b38a8116e150c61088090a85f143c00d511580324452999cb0515de0e6c99951159b86005c88a542d8192023aa13cc3f15f5508e4708b0315aa4f467a98b6499e70c046795047a08e2d529dac5931e4617aa999cb0516ce2dc478e8ad69d1b006c00c80171d1940f604b81cb17ee17aa6c6c97d181a0f5e5948d4916710a0e14193d107ae40f43698deb1b1a107492a8423084a4ed4a0d8093284a1c8438785370f661d5c15780770fe64ccc3fc867121b215ba9dacdeb177a46bc2f28093055e0e243ab82dd0f961bc43d9533989b61d6a6c6d3d1207a37ac1eb82832672074ca0d8d8d0e4e105c4cd4d8da672074c9e8903d1bd60a0ca0a87550a1e006c6c69424a6734f4481e8deb0da60f5c1419207177a178c924809309663ed481b5165a38a0d5281ec3d722ca20641df83c1071240f403b5165a76a49541eb94272846506c9e88283285a10544ac89ab22ca4ce2a16d0ad0bd20e343ad542b95a644645755427a4aa0f5c9e88283240e2ef48d785e3055e42b43ab8091012650a481b53b587ae4f4414183cb276a47c42f194270eaa143c00d842b0126266ca14c72d0e361ecaa13c301170202421ebd25527a237ac1eb5425802e266a6c6c7211b19507ea0a941f084d4eae2f185e5215a4ec49d554239bd64f42a10d09713a5507e03a9268a83b25cc011895512b650369f393ff9ada34029e8c28327a21b4c1e8940d27fe0f52a06c09905f20bcc5fb91f10bd202441c4817108365032a0dc0170a0e47c2a0ccbbd282f4fe42f148af89da22ba837cb1315a22d8459a906f156d4e669cc939ca7a72db45b38e2915ad1e1e3c393d315bd1e1e192838315fe4e5c57e8ac10f0e2c029e9caeb15b22ba456e8abf27a62b9a8e6cafd239a2b02a0ac4db07f2109aa09cb0307062bb287bd0f7158d50465a88b4d169e4f9c565540f96062bb4193837ea81b0b7403b540b960a0e0c577540995ea0e0c56f54079f5e2af2837c43d20dd50165b58b1716722d94a01cd01087a35b45444ca19942279aa00d39715ea2bc457e8ac121fa2a9a92ecb2516362c1c5918aab24ba2c9a975d2eb13554ffe04b8bf72769358e1938d62a7fb2ca45818b6b16722d9457683270a7a4f8e35a8ef99df23402616cb2916062dac55d8b6515da0c9c1d38d01185a33a29e8d3e307a20a0c990817927f2178c3208389103205c41c6925507fe0f541798091082a106403b82dd270e1fac9fe873904664f429fec2130dee1cbc9ac8821191a4efa9fdc8330fba1cd29fccbf707f2024a38ec71d26e13fe67fc8ad8a49f493c57353f795f62d2c55993c3a78620829fad2ef16c1) (ReplayFast.packedGroup 6 0x2c0c5b58ad516ca2ca459c832d1c521ad429e900ea9bf2bfc5b68b4f20a22adaa6ec5ab23a9536e5b28b6b162e2ca459c87950d6a385aa66c2b9278d52f633185e2a9770e640658354a4af495c352548796020e0c575541f95fe0e0c574503d960a2be43018af2857352ec23d941f111e0ae4369903d27da521aa5dc47b283e223c21282b90da650ec9f687250e1a0254132943b20da1c8c37b8833297a1e143a994bb0bca190433794b0a97705d4108808ea90f533441994bca07b223ca66875725e640f42f294bb0ade521ca1254bb8d1e1a34a5e503da9763224154903ca9b305bc2f254cd8f4a481481b54bda63e1d5aa58c81f13a632746b58b1716ca42ec59c543b8cce1794a3e81c10f8e1f24353541f88f60ae43919415283e1d543ad87a320da0aca15cc47b0da60ae4a1d87110e263b44a5892a1282552c6a0a906d296150ee15c847b0da60ffc37b94bd0e7a529c212888f287552369f289d2a8775364a4694cd0ce250ec2c580170ade5294074948700ee1d4c17a82dca99b53642f2943b002e05bca66543ba86250eaa46d4cf0a6e535c418948d0b561a82a6cd4d329b2536a447c4b9111d52f6a5e847aa8630acca1847c189721f02a6dcb1716a62d945b78b390a3a1e2c526549da93a4ec2a66c07705520c5416e548d90621794353819b29193ac67588f96a7ab198c2ca93d4a94f5054213941f0eaa1d6ca528073003a529c04b87b285730e6423d82b90e261bc43ab829716062b545b79473862247228c7d2df06e50ae69a2847b0da651cc21383c9268a0e643f894d9057203ac2b7858b0bca05540cf83cd05aa1d5c3c2929716050ae68c7910b057151ce418847b084651cca6653d58bca4f542c954d9812e527433785e4a8e751cca6bc6630fe1535652485e2a9a7533c333949d0bc9534649f838312c9533e25c86650bc50ae6a1882b305aa0ae2a18c7571aa650c43d954cd96e62d4c5b28b2916de1e2c301936399be30ca236cb611626349c9b1846c86e3015c1b8828aa997214c72954c9966634e455a42cb85961f12a63c16b00ed53165f989eea9870dbc0a454c1887a497aa5fcb23163633bc58354bd8e5652daa5dc07102de0ae604882b8a9733c9c54354b796e652d65818ad516ca406c5b754b3965e180c58d54b1a82a507ca528018a95f202c33e549591c223b280cd2f1044512261888acc88f752549e4847b091241b485684870906204441b866720321792a56c2550f97042c54e4489a92a4f243e594ad0912206440893ab07321a3c32090ed019652142598f5520562bb4a108820891352b4a4a93c9085a10ac1e58073090e12242f185e9290a3c8c320866310221a540a58b3916522aec428c53d10a1030e0618042a8f31fbc33847cba92a4f243e594ad0cca198c5fb85e9290a51e4a5787f0a1d714f48755479a8f21a3c40854af885a10ac0398075090e122438f817b1e46007440888190d2a0f1c0a58373139d52b6a4a93c908f64d2aa55c7b1157539ce7398b20a953180c5a654a782f60acc28785e6a90f529425992f30eae0aa4a4354a58eaa0bec3ad54a38552024412c8210a9432cec5958aef18822af2a4fc2270421527604a87b328f951fe2f184b90ade4eaca3f949b812a1ecaa4cc2a90ead525e0ba808ea92b11ec99f549184660d3aa46c8310d4e07040f7507f8a122fda2c7c6670cca006223dc58f08f64f2483f94630e6201cc26d945f0bd241b452892050ea9522e4108fa1070141fe2c79483090e11ec9e4881110321f1ca46841f04da3d540d4907f078d4fc67d0837ca5e70acc3ab447b8b1e11ec2718ccf0ad24a2c788842928c6120c38b93f1012a4bcca4885df0ea6522ca4a808f0192273c0888372a92b08b49aa5491a636023c0ba85eb2913074406452f390664bca9f8c83325e61e9490287a30032266a979ca270fb911ee2c7847b28c61cc4039807509b610aca2f85e9290a41b4528801d240a1d6415c856f01320c6497993f0a8fb05ac0ba947d00ed11ee2c794830e2e11ec243948920da0f2c2b79491292719bc3f854918bca0674791948f8b261fc2a44c58f29121e9490287a3206d52262c79483090e523420f856f290a12e4a44548d87961d52a45cf57160552263ab82b3290e0aa4998548780ee0ae40748090a90b178ca3b85e8a90742b439d94818f421d52a3fc5e527561ebc062947d919a023aa3dcb3b16ce33bc58c502b864a40aaa3acb3518ea2d3a2c7d38727921f2ca3a848728f210b403a83cb0bd201cc528801d057a1c5c39880ab04c61fc40e6866d207a20443e3858ea8f34c841369477839a4ec2a3ad38727921f2c32090ad0bd220640aa839910422744475929d9cba2c0a864cb31253a2cea4eec15313ba43240a75473890e120c35047cb8bc61f2c1e5546d96ce34045b6546995f62bfc7fc86af0da1517e856842909c6178a9e4c61f199d40f600b817a9e23185466747cb8bc64eac04b8bf68b1f1f441814389a84e20343b28e4885073c4457140ab8dee0a0c27183d10f96163c00f83f9285e40f405586d3082e1074390870f0e52517c1c483d48d171a2c3c5878916c11a2e5b1879516d10e2602c85ed287e0e641c491c5077e17ac76c87f90fda1fec320868b023e05449e4946194462032a2fc5ed174601dc0b881ab0bd64594320882113a627446b589c1289a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51c2718ccf19ae4714393839102f2547a0a3c0ab057251fc64991f12682121c99e842b084e01d42c595290e1e1c3438985bb0b7a0c8ca92952710624bac0a386a70cca54f20a3c13d028e4b72a93d1f11da2549aa94c2b9015651fc9a084870b1654a43fc85ba8b17162c2f15529a682121c21586d3057202aca3f91f12a5220142db8cf6a83b0d540a1834ea6830ae4055947f23e2324ca0e842b2a6e1cb49a0553f8c062c92a9ec01904be0ac4a9dc6f1060554e600c89511a520bc43ee53798f6a4de2a9bd41d0572324c055947f2a5747c4a959386aa6b2ccc5639189166954ce5918ac523122c929a0d34127d554960bb86670bcd507615c80ab28fe47c436995250e421c3c39487271f6a0164039847b283a178c83687ed0ff6441c8ec8cf6a83b47c464994bd2a4617a41c586f72a66090c108941caa671bdc3459531123a207a5d0cd6b174124764e98d6b1502295448e553196262d8459a952d887a395aa92c6d3057202aca3f8c932a4a3eec9e386f10ea925464a88018aa4f529481b55258da60ae4055947f23e2324c37b95250e461c94213807509be54a4a96952f0bc619b4a9387b51a520242a93c833263e4de43ee9527012154be9a994daaa5b47c4a95ce45133554a615c80ab28fe52f43f8552785e20842a92c2b9192602aca3f91f1278e548e72280932a431d54a5287b2aa3f1b4c21091c522ca0e3c1c887af29f30aac4cd547f89b60f2c8e286d3071e0e448b281790f5e0abc15593f889072bec560927915f90ae6241878727923e7c15c448385721fac15c94f90f0e120c3968bcf215a51fa8e6c9d31ad64732522c09914895476a6f881f28ea20843ca936689070ae4a7c8787090642b4214947f89c61fe49d9d4850add120e15c873309061e1c9d982b929f251fc2b494fd2515541e5b38b5f16e22b5ca82c78b152953f63fd950705b60d42a3fc48729f215bca3f94d2a9bf4f4c4ec885329be52763b293bea8ff53e420f82b9090e15bc079807701d6120c3c3947f0fda290452488cc89070ae4a7c87871e2216a487684830e364c22241c2b929f216a487687871e22120c396930889070ae4a7c85a921da1e1c7888483261342b4a42448385721ccc24193090f0e0ae4399848329f2107c2d48f1128fe1904410933313a62384a4e8f8089070ae4a7c85a921da03cc3c38f1123aa120c3f98fdca9f353e415c878708561c6c399872d0796333ca8493098dee4c22a7cc2b90f0e10ac399872d085a333c1e58075268a53e4a82478785721e1ca7e951b8fe6344aa7ec78705721c9c66b8f9f8fe62042754c68b103e274c4ec885308da2d8c7298ace88db38b46b5941108da2a2452a8ea926b62cda754cd6b29fa093421e8ac68f0f0ae436987871d5215a4a838f9eaa330e0c575951795ce2afca8ac24d2a271e2ca88cd71103d3466a048f5715e22b0457c8afd160210f468c4f9f8e421ca43878f9f07062b045828afd16021e2ca87d119103d54361268e56aa0f1fec1a954a79afa2afa754d4a70f0e109415c87270e521c3c39086d30dee3aa4984d3d326120e0c1d08aeb15ce3c7455f54d3a90a4c845fb94d1812e4ec2754c7ed1d5216c42d49446a93b0e0c5738f53157d3aa6447856f293a179429b80590fe61feca688f9f0ce2071c0e8815107063aa2a68c88f29a61aac0d181ef01ca50c4a6854a78f0e0ae43878721294e5424a83550b96c23c745685507a0da541aa84d4a5111e363aa53c2b90da61c8438787270f0e1094a538bf7012e541e99093b10ff215baa53c4b90a6e1fe43f687f30ff615bc8ea834f01e652741e68fdd0bca0b5452487568f0f0ae4393870f0e421b4c7da8cd7294e1e1a1d5c53d07551e1e393941519ae1b4c394870f0e424d14a8287ed0f0d5416a428354aa072d5c56789bd15cd09c656b8f5311c223e413855019e962d8a7d9cfb3187d53fe80d8acca2c3458457554fd96264f9c56154fb91a22e447a95047a08e2d42a7cc23d041a1d6c69654f7964e406c56254f5a9522c8aa59d4b3167553a65b8860316a152a6a548b6688f70d541a7836901ed0ae623d82b929d2187c66b872b0e46504c30c944aa9e73d4c56254e9857211eca74870d0e22335c30a8b1716de2d4c28e85ed0fde2d4c59c896f92de45caa74c2b90bda11eca74872516062d9456a8b7329e330fca77c9c529db23847a954eb944630faa74c2b916ca2dbc3c58b73160617b4a7254e79606539666f8c3e9bf72d9c59d8b7116aa37ec58c54cb901a0e841d88ad8a8db116c54053d5a47230fa22dc80d1c921d7c61f8b00857311ec9ea845b05722064389870d07322dac5b78ad50f12207ca6589d8a7ab116c23d82b9103251b41cc8b0316d62d943ca94e5084a4c847aa815515da0c9c9ea54e596d62d943ca86f7282a539439294e315a95396581839916de17a42f181550c824a5469e53d58d92207a22dc47b0572116c386871315aa2dbc581881907320c4472991c911ea0a5c5fd8e050ead116e23d82b9103251b4a728725294e204440c8837111e116c9ea87f0a9cb204440c946d07321b4c39e87c71b2a1d5c26d9415052e0b547aa8c89033e17943208b0315da0c9c9f88820a8db1cac21087231eaa504a9e9d3d31ada51b2a66c10720b50ae623d94cd0e4a1c3415c93bd8dee2dac56a93bd16c9538e7118e28a9c3) (ReplayFast.packedGroup 6 0x1cbc38a842b1c020e3c15880190cda4dac3fc856f01962f845678ae716ae4fa410f897f064a30525f0cbe11cff42e45724be1a7262f844e98e7915a12f869ac939313a620749c18795043e2c4c59a843d17c1380638a872f23e21bdc4b9895b26e6255212fc241057239fc7008bbd0bc617948d7817707160b6c26d8bcf09720ae475d825f28613aee26d8bcf0972024489887569c0309047cf80ab057252247008e7f01560ae4a448ebb29563aec05582b9028e17841e590ad090e15bc9a8c1a920513aee05582b90482051c3938ed1282a17841cb82af0ff240a40d48c429c0339fc12082b90e421cb4856842b0bd20e2c3ac87c71a26380273fc2b90156206473f8ebb235d44c63d994290e1e42b273fce7f01560ae473b913126a252aa898ce7f01560ae4120870f26a2542273fc0ab057239dc40c8e0184821c8415c872d215a47c4397814701260244a2f906d1c01090612082b9015639fca419130a95747c49f554899c8a1784145513184820ae40558e771cfe0ae40559130a9073b4426d947f9da217841458397055e0ad403b81a913365224a0d5131a6a244c2a16d52126a317841c8534f83520322768c5e907161d6a73fc241057246bc15785e502ee178c25c80ab071e2ef416d899b14ca34a400c4241a69e09047689351057202ac37b942d1dda17a4836947f1cfe1cc421588191e420e2c3e387d1290600643369404a90709641814e7fa8fe50b41209351028e1bdc40c864107fe0e645768b6b15aa2d7473f8b64a8ff4d449c3542da69e090415c8ed126a2051c05583ff0dee517c9a0873105560e3c1df9388a7d32d9c9c88b56a7134efc640936aa70314f47a2537b8d162072922c0c7248a052c59494ab16714d4612082b90dee1b4c768934f0e464d4440c83bf078232249a094150bd20e2c10882430c824e029a8c2410da63b449a7872505724d44776906d0fe252f433693ed106654e29a6c64126994d869f69538a6a3178c9a08bf705564dea9a7c2b904824f1c9a58819077e535c9a0534d8cda536a9a0c5e30bca136c0b88076a23b1a2c40f4ed185725064776913092bb2e3403b4241857202ac1208ed11b0a2574930911d056e00640bb8396a4c31c5c38c9482a23b090415c80ab223a1bc440c92c50eaa0f0426d8076a23b257415c911d0e3e42b4898511d8482257415c80ab0e7e121c88e86f122621d5c26d83cb0bc20abc03b856f03520e4288ecbbd27d5257612082b912ba1bc4532495d84820ae46c287110e2601643868ed1028e447440c881126960e641df83c106de46bc03b86410d1e1a543318667084a506c82792e923b226bc3d8895ca23b090415c8d850e263b440a380ab223a44c426d85e107220e5c16a8077035238040e8942c9c031904a0d904f1b86380481c5131a3e2266a88ec241057244c48d742418572051c930911d0e2e1c648568429264247c403a824113364d0440c838b26a14d069309386a5bb012c0838c68a23b498415c80ab25ba4c840bb8179223a4d0438f945f269a096c332801904be0ac4140953aa6834c840b8873f083e01dc155838f077e34b296ed2610572051c216842b079601d438f91f120da178c120911d269e097e4a8825f0031498615c86d325ba4c84212817702f205c403b86f324c24cf61558210a4c3024c93052dd8e221c4c02c82b90e1a1b4c0a38427282a01cc8f885e90bc603e432087ef0de64f1c408881926961a3c34a839907160dbc0a9821112ba26bc4b287b1136149863798951133541be23689d29b174d845b14a819502362ca504e8d96262da49308b4e9cff087c3ca91b31cc909e613c83029b3739149f54a41a9d22c9a2dec1e515690a2e15b8396828f0ae405581470516138c2b4928b0b17471473f916485170a2c3fc828b0fd6051c2b780eb1b360ae4145858b192602ac2de945f0fda290414583ff0572051c649858b23aa02ac2b785bd28be19048568e451a5a1cbc37b93bf2a6a38c43b28ad726e62d9a718ca9314ae2c4c5b08a13156e2b44718906e8b7b03ac079858b0b79366e0a3828b0b5243b407580f30156537415c858b192616f4856842909be366c9f5882f1fb9366e6498e451fba20bc69645bd883e1cb499e458b8da610943fd91c685170ae464981470516121c2b3858b215a54aa2c5c6d3084a4592145c1470ade03cc2de80ab0572324c145858b01d6366ca2f90ad20da4e2404994789b37107c8e28077071e0e4415582af054e05dc4d580931d19162e36984250e26366c8e3428b828e15bc075899b0572051c0558c9323aa15bc07980eb0b164d0426d85e3083e015c39d906d25ba0a2c722866d0dee50129a0d1c500ee0e3c15582af27d1162e3698425191247142c552dda68210948e28077071e0abc15592ea8b7b051c2b780eb01e6475415c8c9301564b742de947f0e2e42b4214945f20da137c4cd86652a7a1f447ee547f81560ae40a38c930b7a15bc96e80eb28fe42b439f945f20da19944cd822904b62542a3fc56f25ba03ac079841f238a01dc1c782af055644722dec56f25ba03ac8ea947f0b7a42b439d805728be41b4332899b051708a400c82b104b20c641c78349051516f62b780eb01e6107c2de547fa5ba03ac07993418e6a107c99ed1c500ee0e3c15593eaa5bb03ac07984250b7b471403b858ba9f20e3a0a3c2b90156)) (q (ReplayFast.packedGroup 6 0x9042dd8ba307ae0af414485dd09c602ac37b8c15085e1c5c3988be129c1305637b84170e1a50125f0c3bf072116ee15e93c717c216ec33693ed05124f5c12084e307ae18fc0d685dd0c8202ac60a839305de0bec9bb45bb8482138c1eb8be10c7e06b40d381ab057a0a242f69387003e0ffc36984170e4a1c342dd805926ea50dc1ab8a3d02960dca9bac0590b7619048b28a3d06de053c5768b291672356c55d4be197c20af49e34be18482138c30d80770d0e1a24144938b057a17b418b87dd0f0a2f849ba864116e620744e889c107114dd612084e30c3601dc2ee80ab20492f8612084e30c3601dc144938b062e1a2434387dd082e1ea43c282bd0cc6190437b8be087af0af4120861f051210749c342bd851209042ed83ff170252943c293d7057a0f5a8f6d44b28253e7e6ca881287af19042f6881d07ae274a15ec2890482176ca52938b0c8217b420a82bd1042275c5a98b1723da2dba15ec2890482176ca5293d7082a2e043c286410dee1e84a5842898482177427180ab237e0ae2120c24107f20a247cf82bd0bc54d065828b1916ce2cec5aa8b2b087a193419692d2a1731d945a74a518b624752502c5a924890af69ba8a0504820fe412f828901560af2191c0f7139d0af669690b907f2008400f87290e1e18e42f48a5100e20af41919340a17319049c590b908da4f5e336866f00354e2e332866700354dd69ba824107f241b4502825f05124e2c04c87ed0ce14e2e32083f920da006c336846d083a10549c54f2fa5c22c3a38ed53f169d11b623687330e521c72236c7eb26f6274c4eb8dc71a5a1bdc6b5941107fe105c2368b631e5e2c8ca548d7aa7171fac9b8537584820fe412f80ab051228149ba87291a594dd61fc906d0cca006c2f481711a5a4dce010870f083618e4131807722630a9c18190e385b20e3a85cc41d1a5928161448d1704820fe412f90b9140a0a24396872f0e421904010801f07fe1bdc871842f00e601d49a2823d08f620847ab89d312f251a2871c2890ff20a2412083f904be281485c87150e5e1c8432083ff0dee4d649df882127a6274ca6f897923aa4e2a85cc2891a2e0a24390872d217210bc03a824107f241b450287ed0e5e19c404c87f3226142e612083f90bd205c420c8077051241b412f8a0501560ffc3f687150e5e1cb439086410dee19c45d991c50fe60e3c16890e297674dac9c98bb2940b0a24417881104820a2485c83f90cce1cb43909373140a17a29b9c5a927654ad65878b2116624f645ab50b98482199c332801b051220bc1fc85e902e242e405594a50e2a1c84331872f0e5a190401083ff0dee4ad43499373085e01d40f7937506d2273c06593bf2a6654d429e8d770abd4dd61e7838ea6e720bc1ff841900ee0c5c3ee878503de53749b593931cc94ad61fc85e902e2199c332801b105e1c8495a93cd0ff21aaa95ac82f0e2a1cbc01085a908321aac03b82630fa61f24760428984820fe414485e2a48b4ad4351428984820fe400f8289248a17a483693d6a69b2dac5b2937315a94916120828907f2097c9c393c7083a0fe432086f70e1a1c94a7094bd182b2c0c5b98b2912bb2d4c39fc60329d51bc65948e1716710a2660a937526963054055824107f2097c4ae85e902e24d34209937510320e2c1cc92a91926007c07c906d0cca198c00d86410e6a1cfc12e8c9310221a3c34a86f106060a2492253758482257420983f90bd205c460a934d2552324c83693750e324a6c9ed809928f14f6e0b8910700b2007c07c801b0cda16ec063814b16ba2c5c5948ad516722bb48728abaa7972b7410f8ac4a553206420c92a8a6eb09041fc85e902e230549a68c9304be19041f286f726b22574261841308324a6c50d8a5f15362dac5b28b5d162e2ca45768b530f2a20744e989d113ae25e46e38bd90ed2467c10c886100de21024aec24107f217a40b8895d18294d3620d895ca29b0ec46b44c1584820fe412f93c704820fe412f906d0bd230548a6870d0fa21f1c3e793e0a29b05c4055914d07164e1c3e887c700421bdc20b841d0e4a4d3400d934184c60c0a8a6d14d270d4a3e29e8cee84f30a9c13c82dca29b1bdc3698417083a106c9a6807700360a9c966513180360c7487150b985de42e2871c5010a1e1f7260ac24107f217a4836825f182a09041fc825f270d42e615382fb279601da60ac1710c821bdc3698417083a1c34392841b00ee4d3400d82a7062e0b748e294d727da1f743c2881d16e62bb488c8ad497c320745b58b1716ca2ce44e986b51ad632a212fd06d111e529400d424184820ae412f8be1182a178c2f294192682136c5fb838b0fd60efc16d8bcf01324dd46964c1584823e7c60a4dff9bfe2072837cb3116b64e3c7fd8b4a9daf2d845898b35169e2da43458ebb9ff632a260ac2b904822f8412f8eed0bd230541c58ebb1a5a190437b86d30e1e1c9c10887ed048624769ae868b21c62474a984ebb84be0ae40a3824117c23bb42f481711dae2f3a60aceed23e230525f0c25f04820ae40a380ab10322f84a0c928f268130564b989ab229a1c849ed4be19dda17a40b8906d23e219045f08c15071e0aac15880190cda19943f58d2d00ee0ffc37b87290e4e109402c80f9023e1fe43fd8e018d16053c40e906f1b15305677691f125d52f86776906d0c820ffc37b87210e5a) (ReplayFast.packedGroup 6 0xe6437b8ea888b709042718289028e14ec3c383f9179e3054394801f0bda1bdc2f581a102f6025ca9093d31d76116a942c7f90fe64a125e7c7f10482138c369853b0f0e0fe420b8bcf003e189414485eb02f6070479181550c320fdc0a393b50b824dc407c93890e4a20dc409839916ca2dbc581878b252d4e2602c94c2a6e33d54a0e536196e62ca458193d5167144c65638b33166a09349d14bcf8a761e1c1fc82890bd6007c12081a102f6025c5e79521278d2f3e29d878707f20a2400f8241028e105c1fb86d30bda1bdc5e78b810f0a30b6a738b72979f17ac0d0817b012a025c3da940509c6068431f80771e46164c34c86970b421f748e58b7305b20d546164ba1a7120e3a540cba100ed14ee29d86d3028e0a2412084e301560ffc5e787290e4e3ed4a0a801f07ee17ac0d0817700ee51ac8458df7034201dc31f87ed018e2a02845d1c508f52a0631c802104c6007c07c8a810a2244c400d4a8180b217b434b869d02962a04760d44d1d7726fc5fd911c979f14ec12094710482138c0558bcf00ee05c48df4bcf8156090429d9360974351ac9e3453b8e421b4c0a382890482138c3919415084e007c1fb85eb034205dc03b8ba10a760efc40987cf0f8e4e249664ba18da645948e380f7028604dca47453b828e09042718723282a0a2421385eb034218fc03b946b07ee008439285ed01561bdc131853b0f0a4f4c66f8ba119d62b9a5d0cba11767260c4e08ceb15d92e8656a8e2916d524761268ac48b7b33ac574453b8bd605dc29d85bd1d82006a2dec52b211514ee3e98317289111761198352828f051c144824108ba1fb430a85bd0c3e188429d82b9003e0fe420a85eb02f6025ca9093708a77090422e85bd0c3e02ac9c5445d828e090430a85bd0c3e4a2c2b486210aca0a2427185ed01561bdc36987290e4e107402c853b05724d7431c902502f2177c0bb87ed08ba4d7c0638bb30a220244153895103e20e3c121814b0732362c48e880d0d164d944e28ba12a612ece31c845d0a2200640938fd925d21a2c011897112e61ad475d45bd828e0a2412084e30e421fb45e7801f0e5a1cbc02c90ad0c2a187c94585690c42159405583ff0dee17ac9d68bb31e4605ec0e085bc9767162c9df953526d62ecc32690b8a75b051c390872d215a0904271872f179e185430f928b0ad217b45c08b9928d61e1416a82d306aa4eb29f0d19d159d4f6e3568ca8a75b4eb466f94caa7b342e45a541478482187c055814727b21cd420a82b927174e2c69653d9828e090430f928b0156107415c9361a78e4d769bb946a828f090430f928b0c42159414484e326ba4d84877814707f24ed49c6d46b270d4e261539448828f090427193610c3e4a2c05583ff0dee0ae40a39463237e177ca359388a6c34d7412086150c3e4a2c2b2828909c602ac3698725083a0ae49c685eb02f205dc9eb82ab04220994419809926c14f5e02380430b254e362ef91bea6bb090430f935d0c2a1bdc9c68415270e2e043c2935329614e36120861f26ba02ac15c938727174a2c157938aa6bb090430f85ed01561bdc211841d05724d749c58b73071e0e6440689c51ad62d9459c8b17271a2daa9c5d28b0eb64dde2ef9024a6bb107494584e3055646fc700c17913353056390872d085d0f5e16a875a85130a243f683d6979b2b4c5b1824d26b927c664c8d488e1f2c4c5a78b611bde2c92236d46b1a590f5e1eb82890482177427180ab08da2e8c30c861f148a1c3c21787330e36511481287ffa7be1fcc008470f848211b430c8ba3179a008452283d705120ffc37b86d30e1e1ca439394450ffe0afc19082dd07323aa23ffc24108da187c1eb82890e1e190439386f70c322e8c5e68a45288a1ca402c801f0c4a177405583ff077e313c40980f9147a1ffc4008e0088db0f5c14482410c82138c4f88c15148a4ddc216842f0e365114236537793e20f5c6968c1504824a2c5e6841513e20f5c32085ed17022e643c282af103e275c6e382bd26e62c646bd8b70a6e753ac7c052a5a54a2cda5e6c2410bba02ac5e64c1593e20f5c12085db1e224e2ca528d2c93e30f5c14482410bb61904271870f0e4e27c45248755182a11b42134c1584821774055841d25162f3681282b893e30a24393870f07ae09042ed864109c617b405586150c36199433384272a42006c9bd89d313a235ac4e0946d0e524dca1ebc2890fda0904144872109c61cb421786150c3e4a2c2b486210aca2f3c00f872f00b21c542ee80ab0dee0f5c8128a3d220e16f60a5951c87af0904144872109c61cb421786150c3e4a2c2b485650e5e01645e787150c8217b437b8b8117321f043c282af0ce207440e3814b103e274c4eb88e1193a35ac6e390f70b760f5c15e45bb95e22b0c7a98b1087af42ec2de867c857b2d54a758af885130af44f880ab048217742dd8ba305124f5c5e683d70c3219042f68c1527812e7e5a58b9f16a1305620b8c1526eb1c4c8f64c1596a62dbc58b8d7b18e24dea4f8c3d7057a4f041448417048216ec30c83d7057a1bdca3888370022504c389940487af0af412083d709c627c4a334be196ba462456a49f1857a09042dd8ba305122f849eb82df058218641eb86410bda1bdc20b870d1436297c54d8b5316d62ca45b28b1710421ad471089d71b8e3e948cf89f10cf92f361df8bcc97c3))) (q (q (ReplayFast.packedGroup 6 0x10dc21d8e1f16062a6c50d8aed065a358c1ae81b901722e229b8c6670bc9263e4c789d4890f31a40a38119090e4dc436d86f1847208c45d19269103212cc7aa448798d2046439281470dee121c36d86f11022204c16d8ba2a71b1834305885c98d32d946348b6f0f1604640a386f7103e274c4e88d6b138223ac73d938d1c3e2c0c5b98b6f1536286c9e38aed28861ddc3a093a926ee135c0c582970eae1d6c43284b9118a1ecc16f82a4a71b31a408c94b6a71716bc5bc537d8d6e1b9a634d3710e461c9408c81470dee4df436d8213047208c493484b3097601dc56a8b171606266c0b780e7019203f45b287f1065a09340898abb009631a27cfc0f31f3d4df608c93710e4a2dcc5768b03064e0e9ca11937991da274c70d5377874e0c9c1be4f4f8d723d3a9bac61529b94dc639293bc890f40ac5b28b6b090e2b529b0d28b0bc94d7625f91f0a69b2c1c3018b0ca5d7506c5de51b5864a2b6ca608abe9f7f37dc1cb4591963210f459d4119815604642c886db1d7618e437891971efa2e8c40c83c100ee12cc8f895229efb0b6ca2c935d10311bc639287c71f7d18e68da88108b2318e4345811901561bdc36d8b6516d61ad42c8872b045608d458b8ba310224d2c40c83c100ee3df44cd8bbd2606190433186f08b232dac5b2811901561b6c37b8ad51d7616427becea9095e1a447be51eda8de206231cc11901561b6c75d8638a35b2fec62893671a02517275dcc9304722e8a60ac5df0729046605581191d7647b460a87c124c246b294bd1c5072149866f581d3266147b672282b721de12cc25c8757045e01dc3d981711bd60a2a60ad197182a266a8d6c7c12a4212ec2ed84b328fe50b260ac1791d362ef42f594591bd612cc25c8077182a005a8cbc4bb07fa1d542869520a1df391415b821109721d5c17f87b29f3f4a2c2b94f91889a0ff275dc119278d3aa62f285e302e212bc03b4e9b82f22ef481283910bd64a2c4e681ad09ba18fa6fbc171057d36362b991970ad52e2e5c58092823304645d087371b1a524c9984d8d82322e8439b872501564cc40bb8d8d0db608e411885e50bd6496c94584b3097646fc31f899b182b073c60a4d8d8e6e2e8499886db02ee26e43ad8d8d096646bc4dc8d8d00ee06b41ca4d8d85b60e5260ac1ab01912f3e3c288cc976727348d74ba18f4a44f2540cdeb1d35273630b943c8fff46b411d473789721e8c3aa46f38c2a15aa08cc6f70e4a0464320934c8b1b15ac2b980f10b7d0c863ce88688233046405586390b1a1bcc2f285e3064215ca2c6c01d02f22ef4075858d0c3a1c7e11c91648de74b6c94546398e4a1bdc5b28ad516d6164657684ab864a121e12689cd1c5111b616d928a86431b6c11c823108da1eba15cc0751f21046615c81190e461bdca9742898c9a269208cc2b90e4a02ac08c8bbd0bc617940b883210db608e41188077095612bc26c809126f1046615c87230e4a02ac37b805905121b6c19082310b1a05e40bb8487023217042c9843116ca2b545b587952a1916362f584dd238a14461c8839505f20aea243c1790342177c0bb807703e21384243858d07fa02440499378890f4f5c1fe859102960d2c0a842b98e461bdc15c940488b72a4c52b8a1320022db215cc2b9177a02aca5e85e502e2116c36d8239046201dc236c4af1335116e392832186422dca216c85324050c865b28ad516d62bb488c8d00857f0b6c1e742b98dee02ac39286170c3601dc144c5ed0db608bc11c89b905b60e541c781790bbe072c5b983d5176602441fe843104f32d945448b6a8157051c3f580aa8483006c0bb85ea8157051c12080ab0c3e138c144842f0e3e1c5c30c827923d90a2612080ab0c32051c13c870d26e909e612080ab0c3e2e8c0a384e305120f2c217946b04f10a2612080ab17460efc30c81470e1a513a055c14701564e1c930933e84f31c5c9e040ab848202ac13c928b083a0ae49bb824104f2051c20e82b925161c3436982890bd651ac0bc86f3267a4baa13cc1470e1a1c44144824109c617b41ff94150bd6068454087ef26c1051e22d82790512051c12084e3064210bc2168733182a0f2c2f586190c4a007c15f817b012e54843ff42bf848209e422d8df7174509e60a3832107960904271842d0512116c2f58625003e09e40bd8097057e54849e042bf828e0c841e5824109c610b4144845b0bd6007c312827902f60254877842f090e4ed45d185ed057e2e6416a8f9e857f10b401083ff0dee4d6415f8d8d286e00447aa92cd04264df213cc14706420f2c12084e3085a0a2422d85eb17464f3487780ab077e51ac0bb846d0e6e18e4288801b062a09e2236c14706420f2c12084e3085a0a2422d85eb02ee2e8c1df93cd21de02ac23688128f0f2d9456a927916b911b63e38ba088b711b40a3824109c60c84217845b0e663054216801f07960a242f686f71e1217ac30d817b012e54849e9868b19be0e22236c1470482138c190845b182a0f2c1448f090c3611b403b445b8482138c0a38321085a0a24784861b079617ac00f842f090e4f3422d817b012e070435493871b2a548229dc3b115d9116e12084e3028e0c841e582891e12186c9c680768643090422d8619028e14ec3c3841705122f3c31283f90bd61fb42718c150e52007c0bd80950642008404b8ba30da60ffca9082bf05ba) (ReplayFast.packedGroup 6 0x4645ae8b29081a2d943568a9b14be286c32082690dee170c4c089c5137e25e471d8d6b11d21de45ec83a90ab2229c306833320310ea689a854103f207ec6b284f9075206ec80b498185820cdc5818731162e2ca42068a9b143609a437b8981240e48147ff899b0ef221940fb88cd115a1e141118c8d103d0a065948b7305121cc458b811916ba2d9454d8a5f1436190437b828115da2e5c5a98e0117652e5e20686ad0ca2194c3bc860329561dec4e289791c762e5aa55c6ad0ef629d442e88690f3a48b4a49c40d12ee30045cb4e0195da0a243988b1702322d742068b650d5a2a6c52f8a1b0dee0b047008ceb138a25e471d8779172d523e2b1855901b2346a700d2530bda180c5de8b5313362334a4187c70f9205dc35381c520490a061448731162e04645ae8b29081a2dcc5b286ad0c821bdc1408b530ef2180c3bd8e0113a627444bc8e3b13822f642b1880d042652ea190c6510ca642d442e8321103d51b615791fd044e266a92cc28700ee4964a6c899a90e310343568a75043221747d38925113e0cac41d843710e213cc2534e018c82494c1408b530ca2194ca3684b31c0217aaa44c3b92921405e3f38543226a07e40fd8d650f3a0e141be88630312405a796c8691e59496692c94838e6e520c00c52ed80424bb2a41c7a525e5350e25d8d4307f950ee03a86151832481ca1d93b124ed089e11382ad05b948162f294cf02ea005c9029498a8ff038c9095467987e2bf2a25c4b31c89504625981ab00ed49864d78603134948de74d9237002d494e25d873717420902924d26300ed48ee7af84b30eb53d7e929807697c32334a4f878524750a060558281050f14c4a08428197c20a0414391c68f0f0ee418d878697c350dc8e2878700ee27340b8839505f249241ea4787855e08cc16e473b92664982144c11916ca0a245f08b6a85130a240558ad502322d745b2873b289651fc3c3861f103250f42b98aed03523b9c03b83bf16051e1e08c873b16ca0a24a3f8ad528ce0a2408c873b0156512c7af8aed16ca51fc23187b707462d4c56a8b5d043e2ca45b28a9b14361e1c1268325152a468c207879b11be23946358dc706863de42ab901c9ebf3d54a1e881317461f1c15788cd17323d7aa3fc0ab07464d4ca3f861f1ca951fe5ae8b290c820e8c9a980ab1f222d4c32986510c9a2b5454d8a5f08c61bdca3f8b030d5a09347a98a95065a237c471879d120e2f0c436854118fa2454223547fa7d20efc15791fd133639dc466839502ee45c2144c11916ba2dcc1448c80a8f30c9445346f394ca38e44cd428985121bca9ebc1791d3630ec1cb866f056a005a379c11915aa2d74576821f16e614ec54d8a5f14363684297c8d520010a265b9811901562d745b28ad50e7614bc9c586f315762d4c1448b0327ae4f0a0edc065107e24ec0ed544f8f36111437341db970a14840ed53d78de619049a985971f2239542b8928b01d64f5c156822d119a08443d2826485130a2441089d713b2371c42986f316a64e2c55d81e5295e0f72144d44f0de60a243c28a948a5f04645ae8b650a5e1ceaa38d1ef13a551be290867aa06f1cdc00d452f96522b54297903728cf3d84581503795aa2dcc3bd84630f6e1bdc81b8b530ef2180c54d8a5f143620844e989d113ae35ac4e08dc704963ffc032883f127649843cd8a94a4c32e1429081dd0cfd40de299942d286e40dc33292609ebf47f44cd452f96e602ac3208f5f096614bc272942d0bda4d4c7c885eb02aa380458183a1187e53944df878511d21d6414b83809c0339147004f5f8c822dcc3bd8b2901562a6c52f8a1b0dee3d7c5a993530c0619443298f910ef251bca33946da8da207aa37c77b13a627446b589c1049650a2a36ca9b14be286c3c2879d170a20fc0c180770c7e23345de899a9ebf190481b8b0328ce18343058f5f07421d0454d8a5f1436316c40f879d233651a646f8f52a33723ac3bd8865107e23145c281bb0702466c1bf5467a9e22c0a81bd1c528ce2ef490385e3133612e415b8ba1072a05dc81b5467939a0abc5cc91fd072a266c2ef8e44a8c74a2c8d753cf855a4f3a7c8c4bb1f2151767cf8076a89f12cc297841f0c3a1392a0dca9515ad305605080a307c10a2632091c5182a481c5de91af1caa2334144941a982b3054945544d9eae2bea81cc017207130561578c150eb1512e259852f0c461392a24c52f09c950f67aa8818a86f4714a18c391071e05c4a11542d81565042a14c6510ca62e1441f8609076a2032125c24b0f3a359213ac24d04e9508e1578076a8370abc4668b9913615046259861709c9503601f803d0dd54fb67a98afaa7d32e8c8d7520989661392186c30d241129d61db8a748de7169c379520f85a6483a8a1c60d228620329eacfab03c61a0a9e3c14727154f061d783dca77b03641d78346a76b07049d6c19b03dd46c630a91b0a3db35f456650c58b2a15aa70fc92116cd31a657e879515fd121e0758572823331a40a384870232387c36d8b6516de1e2c862872b045608d458b9269174612cc40c881100ee20dc0d4819f103e15cc2f289d3165219043318c9d251e2ce2862cad516062dbc8f6881f275a27648628aeca75b0b6c1188f55096649a29d1cba31031387e243868b0232051c37b8b65281a2dac39586b5103e2c5c4e989d111c235ac47582790dd2)) (q (ReplayFast.packedGroup 6 0x17942f18155096650f46b18aec9337103454d8a1b0e8220243db85ed174618641608b531042274c4eb8e3b1b8e158c7d2867d031a3e6a438c87127d126065d185db28d525768f889ae8f9f12cc27287cf10210cf6006833d07464d4a477c8a726f10cf608c8b5d16ca00343208289067a481c2f285e3096612e440887c728fa520c998899b02de526403b433d8e622c5c32085c11652103454d8a5f143609a437b85c30bda2e8c30c82c116a619443298871160623bc356881f13a627444bc8e3b1ad623ac36885630ab2359405b87e70a82405c0fc8843067a036444c8ff291df19045d185c116521cc458b861916a6194c32882c10c4617b4356840d1536297c50d8741101209a43db86f70f0a1e7446688631092021c5c2889910fe266446288cf0626257447688ef12f238ec6e386d10ac615643bf80b71ffa018c6d8821912ff079406d495d90e22c0c1608731162e1704594840d14be286c3a086f70b8625745768327073625fc1be88f7054a00241cd8d6307be078c0b1497f92ee241c8a086d092bb21c458185c31eaa32ac11992cd052e0aa4196838506fa05541cf8c3b0bd6058c99884bb015e023a438c31b24a60efca3645c18156187c2f285e31032481c408857309661f1c3d7947d077e4ec22c6caf5064e2b7a1d4caf9064e2b8a190cb090c9a2c32006c119001a4e1a0f0c1470ad500360f0811905121cc437b83211436297c54d8b6516ba2c5c5b986ad1c420ea45a985c11606003459c843d0a9e20844e989d1193a35ac4e088eb028e1de485d85850ef642d42c6879d107e2bb45c281b92751153e21e85ed25160b0441089d313a2275c64e8d6b1382371c85d8585101a19f43ce81b5031d00362e08b0307522d4c37b828903c22dcc5b2811916ba1ab454d8a1b064215443a085c30aee21c441089d313a235ac4e088eb028e1de43bd90b510ca211c462800d15da15cc24380f3290a350c259807713360ab45f0400d91320c9c9d49377114e02fc0b1854f010200341524871960617b4a7545c187522d4c37b82890e622c5c0f08b7316ca04645ae86ad1c422a6c52f8a1b064221c44e989d1193a35ac4e081470ef2350c4ae85c11672163485d8cef20a62bb43ce85491d721dec430885d108221a40fb81b113364bac5228bbc8b831bdc5b2811916ba1ab443889d31ad6051c6a1897f27ae17044cd497f851204641908b7310e227444e086f716ca2d7435689d31ad6051c6a1895d12fe1e8c3d2933103a637f24bfc28902320c845b9887113a2270437b8b6516ba1ab44e98d6b028e350c4ae83a90e6229944cd8179237247c461d9425096614d418c93fa92bb17b4945880d06360e64a36487183c220821d4c2890e622c5c5b2811906420ea459c843d0dee07845ae86ad1c422a6c50d882113a6181e64e8d6b18fa414c5e5858487531854a5e90ad07511706145817729050ea630a90c486e3029404f8a7f087a11d21abc43d1c690c863a081e102320a2439886f70b86286c52f8a9b16ca2d7458b8b7316521ab4710832115da3bd420686ad12ee27045ec87790ef629d410c885d10c224947d384a7120e0cac420843710ed0c865b98b2906423bd459486ad16061cc458b89c11042274c64e928f167225743318981172d0c865b98ef50f0e1bdc3988b170d5a10344bb8c0113822f64109882113a6275c64e8dc7251e2ce41908b530c06203433e85630732032c1ab81e506ca2aea190c66317650a06298942c83c304645ae8b7319022dcc08c8b5d16ca1ab43208289050207841b8832125164d8490385e3096601dc0b5816f2906266a190cb0315da04645ae8b651536297c50d8641058250ec5a986510ca60c843bc83a90c1221c21d4c9bf11d2271446a8b530ca61944160874116ca2a6c52f8a1b10e20c9c1d38ce11cba4ddc3ce8187010e0d1446285cc86432bb458183271536297c50d8641288617b430385e5064205549db89d086e32bb45b98a9b14be286c320873128c60c6c055925328da0e6416d832520024f9446a88e1114e15ec1a091a31672032c121917906e10786140864105121cc408c81e12516481c2f1945f096651720f0c2890c820a041d48b0316e604645ae8b650e622a6c52f8a1b0dee0b0418d943b01562d4c9a986510ca64c3c55d85c11392371c3bc887103c2337c30486830f0a144c08c93fa90e32174434879d19bd17063bc90b50ca6194454d8a5f14360c8442e89d310d235ac3ce82551ac90ea63c3946285032dcc08c8b5d16ca0a243988b170dee2ca414083a915da1dec50d8a5f15362c0c19386ad0b8227144bc8e3b114e1de45ec85430a82086442088610c1a03646fa45c196060c9c1d3840d0d5a203430585c10da225d44bf889f11b6154c1a245c1953629d450d885d11260c9c1d3840d0e821ab452f85c310e208644a08fa7114e23b41bf81bb1fae058a1d4c5c30dee0a2413481191436297c54d8b6516ba1cc458b8b7316520a04581833707522d4c32085c1172f4bb45cb43a9881a1ab43bc86030ef6380419089c5137e25e471d8d6b11d20ea2700c40d0d5a274c4e889791c7635ac47583a997b20ea42ac4b978156273492c45c185022ca45b9864105121cc40388233172e2d4c9a982b90c0617942f18f2314da164c2e0941d07320b543ab8c8d8f0a33825cbc2c1066e2c0c1448731162e) (ReplayFast.packedGroup 6 0x2bfc5098a5715262cd45a7864d1c42153c7ab8a51166a193421e8ad11526295c5098ab71c62445c20589bf0ef642d463a885d13a632746b58585049604144344e498dee0034390872f29390e26006872125de003460c872f0dee4f4c00687210e5a4bfc9ac86f7071227144df89791ad62fec656940d2a3e39246808b129c931d9457f8a931c922e5c5a7551f9a022d626dbc04b1b6d537e3268bb0a80b18542d49391815615aa714cc011c523522634cc692191479e20693909833003439787210e5a1bdc3f68a05219231a49774a058c2a30642d48a05280a15ba714d4df0abd31a69ac8c692a162b0c5898b0715e214f48f38e28913b2bcc48e832d06c615ec44e4c69a9e253e463487950a7a10f4a6d8ad0aa3b1e5459a550da6b2542e7118ca8a9f31e5458954f18f2a2c92a73c8e11ad6539aa16cb05163250b456b52ef96c24bbc5b354e7995216eaa70cb07285a2b1285cd0b916a9537e0ca8610a9b70cb4807925ea4f7178c93d85ea87df03641f750418216034482054d99f922ce2a6bc509097d530e5b194bd9ea62b4aa5dcb611ea62b42a5bcb4f03ca2ada0cdc19b03e152c604b801f096a05ec2f554af903217945f2c2db033e01da170c3db07ba0b840d98be4a9572b943568ae6a8730e6c5754fef9c92542a64fc327138223aca1c8fef193d5266286850907fa024aa49c9cd24b6178aa3ed20705724bb27a7cf4f10c151b62229016879b1d5c16a83cca8bf07140e78150a8bb20341d08f80a7574e7478a4f9fa7563e7aa21cb2b167633c4577543b8d6a50b621e94259ea62f1492f540583824ec29fdcafd074239729f6d4f315e54f963ab8a690db52e5e3568603101a27144bc8779137e23a471d840d17b215642b1877b0fce15041bf837d030e07ec5cb53d78742328e4758ca2a4e7110c93953b7951e0dc453b537f9746324a98cc10d15394bae85685e2a5cb006400d8958a59b2c3c5ab8b21251e2cc292ccb0716122b6c29e877ea47f2bf457a8af1272e33ba83dcb2316364f6c5835007a7da2b321c4c389268e1d9438e4fd79ea62b327cfc5e5276215ca7a0d25128c5097e25d825e9e2f01c47cf4e35967652cc61f8af48087044c0214df5987e2be21f7c0d1154106d60da81e68233274c4708bb8801b04645ae800d16de0fbc83d4d2f9a5e34021f7c3ef0e8200345b78b651e2e37d441b8fd70732401a39ac53d1e810fbe6fa861916ca00345b78f1702321cd40558e350e8220641cc92ab07dd48262b7856b240b418499051b99e1614e42818754a2830abc8fe50c585ee083c1334f419e263d0282fc75d16c5405e2218bca83c3187c0f050079fe60fbe3c586ad15da297c50d8b03064e207c4e989d111aa35ac45388eb18f226d41f7940f06fa02fc0ff82e7108a23142e68da09fe74aac7ecc62310213f5e4098df4862b026c18a87570eb614243d94f2387360c9c9bc4f178232003439a8b6f1bea41ec70688370c3202ac40c86191eaa38d629692089c1b499c4084e01a51615aa308c06512c218426fec2b7042137d60068119267d350e5b192e516ad34766338b709903068c0d2835097c302dc06e4bb38b5e47525cbc85d1f4e4c6441d499b847a083491d4981855e0e52379c6f30da121c617787dc85130c94356821f1c520a244c147cf85f20e423bfc327113d15560658d3288d70cb478b433d80363f62144c97718d615544834279803a03da006c1190dee0a24398800d067a4d645b28b1716d61e543bf861f0f9e190473c89d313ae22346b58dc704f232a459c81470cc62d4c320856b0ae6166c0658abb03ca1a0423581308f9f00343bf861f067a2dac5b282890e62046437b85e50bc60554856881907321f3c58192951a011f3e30f85e50ae615ac64990610b3650123bfc33d16d62d943ca82890e622c5c08c8b5d1536297c50d9359001a09a437b85c3165210343e7877f0c8239e47068e2113a627444bc8e3b1ad626343b38bd904f232a40fc8769086e2ce43318b53130221c458149819536297c50d837519262bb4a47860510ba22f449285c08eff1bdc08c82890e62003419e8b1716ba2ca45b58b651536297c50d935904d21dfc58183a316a634044e989d112f235ac3b38bd904f229540fc8769086e21c63798223226a22a480389068eff1bdc08c82890e62003419e87cf162e2d74594840d16d62d943ca8a9b14be286c9ac837510e22d4c3bf8e791c1a274c4e889791c7626343b38bd903f21da46498aed0bc6523c24c8605247e1d423bfcb29162e2d4c3e78b5d081a2dac5b287951536297c50d935904d2194432985e30932324c5768d0126fe274c4e882211ad626343bf8a550ea23eac1738b8490e34a6c00647cf96522dac58b8b5d16ca2a6c52f8a1b04d217b45d182c10eff10349ac8d0126fe274c4e88e3b1ad61d9c2ac8a55292607e489a46f3864e0864a498d1d120d17068048d02867b003440482890e621edc08c86f70e8202ac19e8b6516ba2c5c35685c10de62c0c438882113a6275c46a8dc70f9e2bb4193877f20be2ca23bfc9790efe2f623e7c0ab0f9e50f23bfc2cd14be286c1938219114e3e9c29e899316721dfc3318fa516a521c630f899b16511bce055898110e212cc90491f10f921bca438c981255917061448731162e04645ae833d001a170459488711606266c41089d111d6)))) (q (q (q (ReplayFast.packedGroup 6 0x26ce4d982a9013647ea76bc0972935380650f8a9f16e22d7c5958b1916761e2c6fd4a059f02532c4e289bf17f602b419388a718ce4e72291d443157911d65028b5f08ea2caa243c035024a521c291933288bb35aca739130824b11740a38125001a1fe496d8e0088bb00348a98733024a00d437b845d015640d43f6935920de3b5c3b2935e88bb02ac00687330fda0d9c01a8f17247211749f58229257a1fe42b5928b29464c6ca2b83cc88bb121c075845d251548e64dd94b108bd148e3b78522a2a7049401a8d2d015600d4718800d0e7216b481a938b0ad615c402a861d251603ac3fd9153069e0b548dc91970eb6123c25c8460a2a708b48cb93eaa06b18547fcc5a90ad53fbe11886da9c9353dc5794125801a049439486f71c924f4c724800d024a1ca401a86f70d163fe43af8fef15fd3fe65b494e315a53c6639387f30ff24b6c4e685e30d4213f426c85369cbf3b5c59a87e31d1939260068125006a261e3f689869b3336643764987801a1ca43938059028e1fec3fc919725b61b6c1189269097212cc4c38077012a024464080e702de4764714c11d0191261e3d993e484e335ac64e8b1f1636193485d41259c6204941388b2b16762d7c01a8b71153e287c33a800d0dee170c3c58dfb16321ccc4c34dfb8a7a10349ed89830ee61dc47144987806a541a138c271130e2c8262fc43d18be2aca4c3cb310a7a2bec545803516b6293c505800d0f16261c3998b0f0612207c1968b8fa596274a520c78b15f62a2c5278a0b0742207ca728e590eee1dd44e989d10c1a35ac475885d0dda454c1be4987806a246e5ad8523a9fe2bea138c00d04e21ccc35681250cea00d437b8f810ede2cdc52d8a97164e4e7458a935b081a402c9d5832d1306274499293db1cb61de4291879d171d1a0e25986170bc509c601a8e491f01049601a800d0dee04945af8b2b08ea1ccc138447596aa2cec29e86ad16e22a7c5318a1f1632103421e851d1bce37ec4c3864b0c9e246c48c897717be2f649ed82cd206909c60928b5516be00d45b88b0504e20032092c035001a1bdc78c873306ce29045878b5b16422d2c9a38b31087a14f428e9427138a272471d8e2d193a371c2ae84750b061a0c065804901fa04940eb81491565359e00b92e49483359c72f876f162a2904206923928b93c6601a8f81006a3c64a7f8b5a9e3300d4724c6ad0ede35de56993ab28d128165028b0f16b62c845a59347269237bc5984a05a54a39c43b794e9162a4d945d84069aa4a4a94738876f142e2a5c5a89365293900d6006872d0e421cbc02c806915fa2b3c01a8a050fda4d9c7ab89dd10420cb44e988e1233900d60348b67006a0034390872f0a5f2b9c5478a53141e2bf42979502806b0034390806916ae1cb45888b23081a2d9c3978acf00b21bdc6bb882f0fda2ccc01a83690b6e320c2f685e50d4a031c0f593b1029d320e6a48c8328cd00d657e832d16662ad40838035233935de0348b67001a1fb4591800d0e5a2c445a6872116ae10349b38b331aee278a630c43d16aa2d7c3568e4915ad01a6034800d0e422d7c356872d0e5e1fb41c4d42d167501a6006872d0e5e01643908389140a1fb40348afb26923d5c4ee93f680d31cbc390872d0d5a01a457a8ac115e22be421e8e4880d301647ab89dd183201a4586832127862aa260ccb2f158e2ab48288c611ea501a621e92dd15462b2c1968068941b19349e149dd81e20da42d889dc93d335bc1b0489d9b2e260a1c4c00d07121fb4390889d15f61c84598872d161e10f43978acd0dee0cb41268f531cae237c3c293d6913b0034396838918321fb4390872f0dee22744f489f314e62bcc51b8af115b23fe420683b1236640024f4c6ad0e5e1cb44f48ac324b23c6456d49e98e5e43841d086ad105e1d0437b840d225214f48158a0d114e4c942db89c50a2627a4a655129958e2b7c1938d68a1c327ec53d8a3f158a2b7429789bc913b003460c86ad0e5a1fb439780590dee227457a8ac115e64e5c578824d21fa10f420690ff0dd62a9c07e898306d216dc0a78c0121c12276006872f0712306439687ed0d5a1bdc44e8b07161216ec29e8f1511bd2276356889d158e29fc5218b1b284a3d4c21b88df0ef225dc4e0806f17b23ffc10b489d8d5a20bc21e95292a161e1444e92dd15460cb489452dd887a1ab4a12489d86d216dc44e83cd0c3607b4352519b9306497a506c6ad0e5e1bdc21e919b081a14f4805952b113e28344a08c41157d466e562891d27964b745554a0d8a7a103435686f7141a246c48c897718023c4c5ef8c29195a1de46a48a3314de092c677860d1016466aa95caa515460c9c10f889f12ea2f62a6dc40d1b6d2276356843d29b61d3c29e925f13162f0c47389d5113a2082a6dc6ad1916536c5624c8b881a0d441a780cb0426322aa92d34725c34d24a754c19801a1cb460c8e312a3e1ab439786f7269a4b841d095272a4a54a629e94e0a69b4d3419094eaaa4f0e8465a952593fe29fc5218b97163532d621e8cb4aa3f2bd45798af115f240f4a6f549da46a2082970cacb165e2c7c21e853d29b5392663a8d6d24bd1d3e3a78ac69c631fb40064c19801a1c843979347159a2beca7794268713003439092ef001a1cbc37b838927a5102e680947487131bdc006872d0e421cbc60c8389277e4d643f692e11c92) (ReplayFast.packedGroup 6 0x34fe3f38bc106a12e5e54e857e8e9f1edc2f6874f25ca4ad484792e48e9f1edc69f85ed25ca4ad43a7836906d63d5a3a7c74f057217b401a8f0924f63d5c5cb805321f6124c29487d508c20a54010823ea4f70ae493f803506a20d3c0d5863f09ba138493d85eb2762025c04a81c114d205443ad87b50fb609fc18e4d3f8bda4b949a692b498334e2c1938c191a7d4e2e56f8cc715dd4d362f6939ea5c34d3497086fb2a4d4b966348af29a7f2cec9b4911b15793066a6589c5114e14f469f474f8bda1edc01a874f0fda4e449c5939125ca30645aa8acb29de37d260ccf5706d230629cfcc69172e16e4847474f900e1fb49c8874f25ca4e2e4f98a7315ea2bcc5828afb18c22be2972d39127162d545a592e5163d4e2e6348b971d26423e8478b3b26d221464288abca11f53ac61f864d1396423c55653418d5a103491c4b97a72231a41968b9716be1ab49a04b97a69a4b84356840d0df648e41d0853d13fe29fc5218b9698d32cac6638b1a8e9f4e443a792ff231231a495ac9f314e64e2c57a518996962b2c8c48b4e98d34e449ac8c190b7231a4664832d25694e4657e8b6726ce53aa3a7c74f16aa2d2c58f8af925cb2cbc6fa86ad0a7a4b923a7c74f0b7230644f98a7315ea2bcc9c5cb0526672bec630d23518e930666308c1925f7287c5318a9f16be2cec9b486ad065a384a972c32d221d306660c8cc78c9a53aa630cb2b16362834555474f8e9e547c57d474f8e9e2cec6308b188e9f4b84663832d269a549c1d0874f29da4de296ecaf316422c6c35694e085132d2c58f8ae315962d3c37e8288a56b4d2495a52d38c7e49f627087e0a3531c0c5665137a6d251ea01ac00d006a546c23a4faf95ea2c6c5978faf15593e7e5698b0116c62d6c5758fa929793b9e9cf8b2688eb003401a916f006a003423a87ed1a331c8439487270dee34643f98e0c88bb1a2c72f86b508ba333223ac00d006a45bc00687ed08e938c697d8b4c8a9f3d5c56092932a0a521a23ac475205600d400686f70a9e1ccc3978e3115fa2c8c5ab8ae7169a2ccc29e8c7513a62354453839b235138c68158a4d1bf62c3c5908b4b1bce2cc26fdc8090b860c82526cb63164e2d6c356927c8a9f11d40068a4d0e5a37ec2a792929bf73e7c5b14a4d88ea38c457e8b57159e2b9c9b38ee68e6b2bec5728b2116963ebc55946f39c7638b464e8dc70abe44dc23b43218d5a1e2c83d87351bf60c843b98771081a14745268af513fe29fc521881f13a627444bc86f29bf72b7c6bb8ada8e6b281c5438b0d1bf62cba190caf116120c8439a507b96362c7c7fd907aa5273d5c57e527d966e4d949ad92d2a473259c2ac4f9f88ea0034718872d16022d6c5758ad3273a3c063568f009c6300d400687391052434c00680350e7220a423a8811289a17b47ab8af515e62bc4a6f8af888eb00d400686f722de3e7c23a873306ce38c48658b2316ae2d345888b3326ce103428e853d18ea274c4eb8e3b1c5a32746e3855f08ee532489bc8850d02032c0249136a19709a452044759f3e003401a916f024a1bdc39c847508c62bf45918b57159e0cb47188b4d151e294c5078b3326ce4ee429e89d313ae38ec45c8c9d114e371c77888851a721ac4359810b107a2164188919f009e085c13b4f9f801a00d40928b0116c62d6c23a86ad0e6638c47cf8b149483432c19b8e0d10562904587934916423dbc5984a418f1644d457a8af114822be289ac78b0d5a207c4e989791c5a32746b593b7281a41ec37386e9190a44d41908b0928da3f3289ac97917b20b340fc832d226a229a865c12516022d6c58a86ad1f3f049459393ab166e253c94793651c0320ac7064de78a7a32d26bbc64d1bcd29067fd93da88eb003401a81251c62383441584750a9f153c502cafb2a0a2b024c3cb4b2a0a2b2a2a7c54f159a1d3c3c5881f0d5a3cda2a7c54f12374d247b0454f849a3d4c4718bc318f111d65808b5b0d5a35da092c8291c1900d6092847515ce00d40928afd001a153c5ab87290705153e0928b67006a1ef223ac035024a2d9c5b1927d006a00344c38125006a350a092c00d0fda003423a87290e4e051c09280350dee153c81a8d188a9f003423a8729024a00d4a058125001a11d43948727006a1bdc724948728121e2c2a7838315822bc4126952c8a9f14f456c9005157e2b6c4f78a3314de0e8463394e5087a274c4e88e590eee1dd43068c9d1ad6229c47588610b06091c35b837f01722102243d00f195111d600687ed001a049401a84870e664ccc01a800d090e1ccc48d8035024a0034243873308ea16b43b78b0115a62bac10f8b830bda4e42277c21905c1121e0068475006a121c5b88b5f16322cec21e89b51ff62d540a39034890f049481580351f0211d400686f709de121c5ad8b0f166241bc5a58ffb140a1f8c65444878ede2bac9b28487074e20842f289d102aa4a4a277c615206a3e7c856906c890f2cdc50b8a5b152e2c549b2854f16a111d600684870e66049401a800d0dee170c3f684750cea380433a86f709dd28165458a4f1416207c4e98309259513be277876f16422c3c598853d087a3784184865f148113be7c08b37142e2a5c593939d16b62c5457586ad081a0c9c7898a05264a27443bd84d10c1a432c27751fb943e2a7c5b88b5f16322cec6fd91538f162dc2837c78b16b5)) (q (ReplayFast.packedGroup 6 0x14f49b4882113a6238464e857f0886111454f8a63143e0cb46ea440b8f0a1f12141d3910e3a0a0c15e803521ca3d8c57c8af50c9a102c5f5923e9ec700d415e82830e3a43947b190e1165e14f41969262a1cb1b5436b9415047208c493450e18c06438461f89c511c23d4c872471d85060af401a871ca4c7102c5a789ad13a11c7638e8af915ea4e5c65a8af08e3b3d5c7b1871d24271b5436b9415046a08ac934514da82a1b52894c2372425439660e8ac6a1c3180c61f89c51c760222848c8e1114e1ad4a5d4c198dae1b54a0a88bfa94a29a43ad4283857a00d41418c19117e2be481e8e3595ea19349cb920c917f00d415e8283183238d41b48c1d2122055445f8acb07423974a4a8f52917f180c45f5091a4c6179271ac035057a0a0c60c8cc721222cbc29e83a1065a533471a939ea123180c847d091187d38d635a88e126f22d3a60ccaf3163e2c6c63a89d3136f238460e94f28507288c7ab89b7106a3a4c7888cc720563cdc30194cb183227144e587e31c76214c5cd828294472be481e8af52996193451149b7857a00d47ab83a90b720dac0298e931ec61c74a3e87370dae118411a84950f9a1f543ab8a7124991c7681583a1201e532c71a871d0a7a1ad445389b6a01f26fc5fd840a9ec72c7c58d8c690bda4ad21d4cf11198e3d8c1d48f369ec7180c60c87e30daa0ffc6624f378742281c5258a8727a62b8a663cab1155a180c6634f11963e2c6c56e8aab1c7b41dc7b18c74998b38f4a6543d3a99a2ac215ec7ed07a62cac59d853d16ce2d7c3568b05057a00d46628f371a39331659d8b5f16ce20bc5f28b19065a235e29e86ad11ad2f9641785b3100e331466943d38fda0f4a477c32d27c90f4e5f288ef166214f45ab8afb07420f4c5ad8a8b1416170c837881f29ca274c4e887750eee18344758eab908e219444c88c51c2b23841968e5d114e0df48228a7904aa48aa477c3d31f020f4c3de86ad07a6502c1d0832d11de28e26dbc69b1c2a125a62fc5e30bca0f2c06385b300a63a2434f849698130e8419393d287f70f2c24683fb0a0a11825f2c3d31d55167e2188513091914be5998ae7159e2ad48728b1087a71fb415e83d30b3e00d42978afd15f64e5c3568be50b6e0da41b58cc515b240ac560914d15e12f9657a8afd006a2a9c5f28af10b66334a5f2c40d087a43f46838ac1129e0d9c6008c4115b114be15e83d30b3e2f945ab8b33065a14f46048bb9156a0da41b5852e98130e8446f88e1120e4de46044be5857a0f4c2cf803517ca282c5278a8b065a317c1b4836b15ca2b347a98cd591c2400262fcb310a7a317c5598107177223944808583087a334c5874c5f8b6616dc62f8b0e97cb0af41e9859f006a1ab45f28cd5074236dc1b4836b198a44a45844db7865a0e845218a7f13fe20bc01a8aad19a62c2420686fb27a636dc56f8367158d3356356859f105e00d429e8cd506d20dac815890711be260c662908f0b7533164178533198a1a840a290fb1c2b12541fb8f1099ab20bc01a900f19a720bc29986a90d42069c0f780971c2a1f825f2c2bd07a6167c4178675006a16cc2db8be521c227fc53f8a4319a60e8437d832d19aa4f4c1b38adea1c320bc2d985b7201f2f94196853d0d5a47922cfc7ed15e619d42cf8b2115e60da41b590e08b3f170ca1343d3857a20bc01a88070b3e0f4c57e8af315f64e5c41788070b662bc42cf8af50b6e2a9c02b86fb087a1ab40838d0721fa43fc4a78ac1048625dc93f829099ab334ca6d8ac697cb0cb45f24c838d5a237c47188e1120e2f0c4e985470a92513c63e8e5b17112f963568aa9155a14f446bd00f211d0f4e15e8035105e201c2db859f0b6619d42e1942711ae2d5c66a8ab3161e14f4083832d087a0f4a46bc5c3057a19d401a882f100e16cc2cf85b7284e235c55a8b3316220e84196853d1772103446f88e119063004475890711f218342af876527f641641be86b3019e0b8246bc82f100e16dc46b8be50bca17b434b8c3f29ca272c3c288530fbe0c1476f48d78d5a20bc40385b70b3e16cc81588d7154a2b7c92cc53d273d235e1d086ad1bb6510c06b834111ae234446a8bc324b2423c53f8a432001510e5158a6715522ab48008d6b211d509e4fd8a7b16422aac58d83a1065a2ee446f89c111d61de461f8661a0b219841bf527f84262f62931c5eb0572137493f92630c7d502e3b7939ca8131bfc58742bda8160af43f69409160a2cac5af9153103e2cec356832d1f933f244e954098fda5022a05c2bd1a85502615e80691f014fde4539000857b1fb415e53e59c4a40029e9c0d724f7425c80042bd857a49ec57c8b55169a2d2c35683a1163e2cbc29e85e502aa0cb4478c8f11cb94e7e19691e4a72353d49c8534d8a7a4cce4108f1313a13fc64758ff0a4f749ec5b394f528ce26fc5fd8c750fda2cca93dc7ed24f52f963a7835106a64d145f252fb85b601da93dd27b160a4bec59552e59e6e208293dc2bd24f640f4a5992b58bca0554364527b857a1edc97285e502aa22fc4f98a7326662bd245fc3a1187e22fc72e46c9865a31d41d086c8a11f1ab420686fb27b63cf4992474f818a067407b42bd8bda170c847874f16aa292c5438b4b163e2be415e8df50d5a0e84a7284f9138a26fc3ce88e9065a0dfc45381bb0a7a21ca847c5ed0fda4e423a7c7ed0e9d) (ReplayFast.packedGroup 6 0x14f419694cd057a2ad2980cae3154a041c4425267a73a2cdc55c93651a7128063f68283091620ac13d8a011e6b2be457a939716022a9c57f864d1d064882500c27b0506122c9ac868b1056207c4e989d911c2214c50083991f923cd4932cb2f128a2ab27e4cb1b299a2aaa500c2830956206222dcafd15f22bd49cb845a89570a0c245882b04f600d42f68ba3101e12ac7e487ed21d64f741b492650d164d6440f89d31ad628049338b331e6b14f479a526786d24994345881f13a635ac5008e3b06a20d3c0658233123634cca9a507ba0f61be4a04507ba1961172500cb23164241ec9dd8c790466014c50052658d162d8c593939d16d24d9440f8f4523eb274c71d8d3e9f9312ac1418ba3006a3f24875c2390dad3f26245828304f61fb42f6882b27ba1a2c7e490d32602207c4eb8dc713a635ac64e88e107a614f4326888522e63c9c2bf884f0a2e34e480bcab515661be480b8d64a1a72c7c58d8aab164a19348fa92209f932d4455c936523ea207a739cb3319960c845984a4d96020c9c5264dfb903e3f247d744ab85062e8c245882b04f600d46fd8ec3290e507c7ab929315b22b0438084aa9bf71fb46fd89f314e62bf45798a3715f62be457a8ad90c9a38fa6fdc68b26b240ac40f89d3114e1a2c40f935913a24eac8758e7289170a0c869828310220a0c01a862318960a0c13d848b24ce40ac9ac93df1d261fb4526907b0d16207c4e988a70a7a2ccc5988ead1bf541ee59194f116423ab483d448b8506188c932848a9237246c566448ba6b209ec3f6902b24d63c447d7853d120e27449dc427b850600d4414946d1fb204e6414881310222e8c16a8b990c32526c3f682d91daa11843ec87a505b64f2413d8e930b7209944038493027204fc3ad82110bbe0324020427b905220444098ba305aa2e649e4812520561864a4d87ed05b23b5423082db0732189407d926b0eb6177c7ab87e11732122c3fe849304f6084402080c901fa38949bc448b900e122c14a546d850620a48698283024a20a401a946d1a2e526c7ec87ed05133a4c1449359205652544f98a7315fa2bcc51b8af50c9a384aa4dc6231746204c16c947ca92b3a4c7ab428985122d32a36c7ed28d951f63f08ed50a6951b61418125205620a401a926b1fb204944148d171eae2536788935917460c6c40987d907321e14a368adf15c62a9429e864d129951b640f89d311aa229c1a0853d01ae2ab2935caf915ea4e5c9358aa69f5f3ebc56f546986821dfc4684fd99fb2312aa33c89302c53a167428b1a85071fb41414bc5978a1bb2a2bd4570e061bfc5695457962a1c0456154439ea62b5aa1dcf531595473657f8afd183a2b0438191cd1a0150b60f28d2ea7c31c046be4d238a92348a1b1c6e506c509c63c586ff04e10af655882bd156d48c6a5084d30c212eb606b8bac8d0716e4918445b95fe0af63268f4485070af401a82830d062c145b38b2b167614f422d93e122a6207c4e988e1284f3d4c60e8ad6a7c32cec5b3882f0e3a3ac458c8abd183a43f456b445b8d062cec22d8b0515de0e6c1938b2b0a7a2d9c53190411a3a08544e989d911aa229c4298943059220e222dc283105e1a0c5778b3b16562d9c15e80350e3a116c909d2131fc5116e582839b0a7a2db422d86b5157a50b47f8c5b71ec51a0e15e82830d064f8401a8ff115fa2c043c59401903e274c4708d6b183a2b049fdc701273309346eb8d7c9fe300d415e82830d064f849cc8c1d1fe22d8c567832d242e23dc47a93d71c0b2fec7024ff1865a3fc43c2878b27ae237ca5e4ff187423fc29ccce6f27324f96490868b103e274c1968c1d21214f8601a882f0e3a43947588c1d2802463660e8ed311c243dc8c6832d27c146368c68ed311c25332769c3a111f2274c1ed8ed3103d463655b8aa928762a8a758c5b706d2201a64fc0d71c7623546208e99068d1a0e3418283057a40ac64f8eb113e629cc57e8a37272e463456c4eb1874200d49fd8eb113fe29fc52193e515bd502e1098da0a7f70e845078a53151e2b9c9f2d00123af235478ecf591b413ac61d0902b0cea00d42e18eb10a7a4f9457589ef146629bc3c58f1d103e539455f89d30eea1ddc2f6860d114e1b5c903885d0d6e1ae411591d712c94f962e186751d6214f41d0902b27ca1e2c7f8c81f29ca27442f68ff0a7cb285c52d8a9723194eb64f38a2b14ce463680088e1114e00548d14eb1874227ec53d8a3f15ba2c9c3c58ce12002135c46a87771d61327e8158c9f13e629cc57e8a37272e2b648c68afe993f1a0c920868b103e327c4e8527f8d4e4eb42f3468385061a0c15e4fe38daa1b5ca0a8fe291df3964243445b864e33a446888d5113e1ad422d4683806a1c74417902b256a1a0c57e8a0f14a62a3c5918ae707424f4c80088ef156a235407e8341019649fc93152b5a0562c6c57a89ff14fe290c56f83a127a6400455688e10b6e43dc7b1c36b100d1a0e34192631d1e031c7b1927f905e16dc403836b00b2052c0f681eb02f61b5400f941519ae178a931d14d0bd51a0e90986830daa1b5c21389b917313d8e8158f6315e62b648ed8aa69ec70e847b1853d24c6533446f8c6b135a33a45745263954a279c5158a67156e46368c690009ec727ec53d8a3f15ba2aac08388ee8e3b20bc2d985330d4233f44e6428385062c145b38b2b1676))) (q (q (ReplayFast.packedGroup 6 0xe644e989d9114e214c29e9264a397501c5aa51b99e06446a77fc31b0fb1383e5148b2b1fb22c6c3208eff1c1e46e27ecc8290e423f628dcc829066e2c847ab872f1d262c1c09c94f122953bfe19b8f109d9f1ca44034a2990120cdc5118641064e28a46768e998a7a3bfa676c809296653aa514c3270c82170c53d8b1b163e27eca7588210bda135c30489d313a2229c4758549275241640aa885d0bd2224c2838163036219c24bdc72f0fb1153e2a38443145111d606b8c411d320d12202c54f006a2d9423a8337080a18648dc86ad16ba1b5c40c8e4d295d101601a91b916e600d45b286b516d61ae435b86ad16062ce4594853d14be2a6c50d85c3080a2dbc4bd80d90c1a33b47ff497b8d721adc3bb839b064e3b3c305913f12f62342767c39b064e14f467589c5137e38ec64e88e91752210444b837f208a058c0dd8580880b00d45ae8b0316722ca429e8b6514be2a6c50d8f711e4638ec46a8ecf080a0364306855c880b0e6c193913f0c1653945d494eb0f3a197c2024ecf806a2c0c23a854f1e4623545948a9b1436297c6048abb0e6e0c9c19b82c11ef24bb456a8461242616d42998ecea27f217489f883aa383226482251b9806a2c0c1cd8b29167214f419388a7066e4de49fe51b581b218142ae454f866e153a8d3cc1916b9402e014900aa3270ec49e951518eee47020c0c01d03012eb61928baca2971bec9ed51358e024f9a88ac365262543e629f92ce90cf0cac4334cd99a26336283dc82d20bb32ac3178810a03b0d74086810b2669087637e821ca02f31348a54f7789f23dda0edcf2703b52e5e0508b96a0173c9c80e418f9e4e063a7d7c179246d005601e80149a2300fc6884fa18fca46d20c0d29103013dc6222900a9b6f1864a4d46998d3236da7b7c01b22293cd630291a693f31c0c4fc4215866e0852128c6b904a1092e37e824a8b1701d42c54f0b8ad2534a6a2c5ef1a89219e2a188669d3f33647b84e318a6643e22c4c61f0ad5142e2858588896f026425b4dfb898e45426bfc569239535de1fc91929a6f13542084b9783ba19dc5cb464f8c9e29360ee867c84a31e3c12886e894831e345c2454f806a153c58146f38f3a20922a7c0350957170c50d8a5f16ca2ca45a98b3915da4d4c29e8327073620844e989d113ae327445388eb1b8e221435b86b9281e467c82290211e1d11763268e78857b0c4c1ef428393a2340213dd02b114d00d6141916f0fda00d2024cb0d15b641dc554403585060af413d8809006a170c0248c19095611742a78afd16462d34599936716222d5c526851d0a7a4ee4382840d06d2274c37989d68a9f09ec14182bd0092170c01a8809183212ac22e854f0f160cdc40f89d31ad634dc37f90cb148235fc48d4d378f162c3c54a8ead2269293613d82bd0092117401a8c191a35153e5798af915ea2bc46bb8afa88bb11745b144ab895604842a78e7306422bf45078a5316462d34573936716222d5c29e821527721474206870513a638ec7168c9d1fa6157c23b90531d3d0c86739832116424d247b78b0e86433ab4190454f949a2baa024c2bd04f60a0c01a80491c1a122c2a7836907f62e8c4078351069e038c169822d17321d5c04894548a9f00d414182bd0092122c231827b0a9e346c57e8af915ea4e5c553878b0c9a3a0c4124d1b87a64ee45918b3326ce274c29e8c9d29910f4e3c5881f13a627644708d6b10a63f241e989ff14fe290c6658b3124ca0cb473d87710d5a0e741cf8d1b114d0f4e3c5881f13ae371c4e988e107a6327429e8d6b11c21e2c32688851e4e15fc4278445299a405a2a7cb511602285c52d8b63164e4e7459b8ab926ca2d6c35681e51042274c4eb8e3b193a229c6e38ef10afe0ccc19a86811c9e110c41e91f680930a0c15e827b006a153c36a86d70842084c8dc8cf9062a16e4a4389b90eae1d6c3c28509212612540248f5715f22bd4560864d062220945fd92930e0222d413b4cf98daa1b5c10983ff1dce34dc67c8f11200a1e2c7184d3795e62be457a9397154e2b6432680d718823bec4a585ed11b634da67cc6d704263c4440f89d31f5e235464e8cf92601153e14182bd04f600d46fd83150a9e51326fdc27b095712ac39a49b3864e37ea255d02b24d63c449dc8faf13a6276429e88a710a61ab49d0448b8de21b5a18ac3150daa1b5c2108235174652ba18ac36b0b72014c74983fb0c462e8c4078315044e46e44d9849707961d6a15ec7ed057911765a8939d166e32d458a445b903e3e846b142bd89560a0c245882b04f61a2c15e8afd141e294c5478b23169a2ccc5b1936716c2207c29e832d13a627444eb8c9d11d6371c442857f2342467c086810b0bca05541bf8385073a0a7c1508861153210fc42042bd806a0a0c22d84ab057a3c2c15e8035050609ec245882b08b612ac79a823728ae117279ac5e3282a1b72785ce6328790af601a828304f6122c41582bd08b61a2c79a84ab20f60fee2dc85e31e160fea79acb0116d2207c35a93ab13a1116e141848b105640ac22d828304f640ac255868b103e2744475905c940323848158add27da09c41ae8cfb160e03f477e42bd8fda0a0c245882b04f63cd45008283091620ac13d93b913a6276464e885324ce0af45978aad1f5e499495f8399158e4f2611b936c857b09ec141848b10564ee44e988e11f92) (ReplayFast.packedGroup 6 0x2084619cf71171d1cfe5af873f1695291656e84751fb252aa034c0350c8201a45918b330d922bf2034c1af00d22b6457a8af315f229cc4f99397006a19042028b010f1620944e98c9d1ad6221469c923f0afe2a9c2228443038e2f2c56087010dd1101657a8af315f229cc4f980350c821edc0928b05207a208491a8afb0e4238d213dc9d3193a2212034c1af080a09ec01a864100d2291456f8b371042274c4708f53158e12ac6658d1b038e432a601c32d203929d66b78820948b00d420288838c821b22255c367006a291468c8237192e099c1469191069d0f4e0e383d280d309ec01a8641106a11d4255888306d2071c2dc88070e4e01a4a834a59956626f669c8d61299926de60089c1120e30cc69f4851a0362b1a13dc0350c8221440928adf104214f413d48518c8212ac44181c710a23d8456b488390a22cec5aa8de71631214667686c9865a3a62255c4ab10a22cea255ccc719da14f4601447595c62bbc301938a880b00d432081af15ba20844e983a3024a10145908d19136d1016593864124da1b0441089d304e22c1c68d81c712390e8e01a86411042274c1d18b271cda09c45838727136d0e8e01a83a31642190441089d311c23d4c6528ac487472cac01a8641163620844e888eb1382274c4fd8b1f14f6170c3bd8c69216a135c432885d118a224c1d088e1147e27ec58f86c9065a3854822837d1a4607fc91541af827210140d7800d16060c9c5948b390a7a2d94320839b26661ab435a86b70d722d745b584ab0c320e8c8d3825f10222964347869107063c8c24a8e3b11aa014c23a8aba89570e6c1938a5f1536286c5b994eb1042135c30689d313a223544759059227d06be09c8b03066e12aa09cc4050c8204e43338665137a1f940d78afd11061ab435a86b70d7245bc5828af314e627cc51b833714422c043c5881d13a6274446a89c107623ffc675877709ae44fa510c97b14410a2635687e316622d6c6f08b0e835f45bc3f286650cce19d432085c3051206bc5078a8f024e2d9c16f94eb1042182c30689d111d641649bb87b190ca231453c41af8b86190433a82890fc6199419b86ad0d6a06bc51083830f621ca436a94152a422da459a8de1162528863d8872124262cd46628b128f632cc46628b0e8d132fac94741af8d5a170c320867505120cdc1e487e50fc6199433385b31cbe20841c189d313a21ccc46a89c111d61ec434a86890d2228840d7839b19d22af41b5924a835f0e9c36a86d70842424c20b8213046a08ac24a834500ee0104065816f035d288635c86b70d5a1f9419b8b5f1516293c5058b5b14420e9c53a90590c1644fa3d8c8d50e660cdc7498e730f624ad459d47b18f620e9c64f93ac9ce72d7c1d387349cbf0cdc417872d1cbe09f62d9882f0e5a201c299897b0fc21b5c00c82d704fa08ea72fc6ad0fca2d7c5458a0b1da623846dbc01506b526f62028641137a2c8c599934d15f9330e3978f62937b101409c86650cce19044de8af5272e330c4414da5a8f2274a661caf3198634465788cc59e0e4a3a661c33712f62c043c5881d04f709ec4e949bd827245bc4de4a2986da201a511c5b3210526f620281390c8226f2500c107155126f619386750b860a249a68a7f13fe290c59d94eb0736182c306882113a6274446a88a711d6150c2a0855320b20df41a2886103f621024bdc82f0e5a14cc661473599d22aca330c31912f50a261938a7b13f62cac1cd94eb1042135c4e888eb0cc104e620286410b860a243f187e50272294c5a68b23141e2ccc57e839b10423cd44e989d1193a23ac442857f06fe0df41f89021208a081c78743a98f162ae2190cd61205d04e635687e30c820cdc09c8af515f626f47ec8a23160904e652286b50d5a0cdc09c8a491eae0c845988b350e521b5c534875686430cdc09c8f570fc61ad435685c30752202439a81c706421ca460c8e8c86430c845ad4735866e3d5c39a872919f10ea619b8f570fc628a435686410752071c5008f3116a1280635687e3140232d458c43a98fca0cdc8e58cc714023cda09cc6b50d5a1f8c19b83a91fb24d64a26872f02710ea619b8a291eae1cbc1d481c7198a484c8078b6d22f62d3a662cb5f268e4b845a543a9866e1cd41d491ca94532bcc58d8b1f1eae3c440e38cb5160d28063f183370c06532c6628da5138a00b471d8c9d1a2215fa3d8c7b115790a26202828916662c8c29e8afd0c824cca165c017003636da144c4050c820a241658af5272e26f6580878b14e627cc192882513a6238464e902306b60d742bf87cb84aa094c3e549b3a9f626f2165c405051228041938a290c820cdc2e192371eae26cc0e3934d16122cdc53f89ff14862cbc37f851d0f1639cc4109333073634644e989d513ae150460c88d51ad6268c6e38e5f0dd21d84165919f09da44fa0e3c5b900a61ccc770867103a2071c74449b3866e3b9c3c589b29e4b005c00d801912e11ec61cd87b09403190419b8b2710423c444e989d910a628026dbc019135d25366d0834104323c92144c4051452190419b894d15ea2c1457988291fb22bec6db8aa705122bc4707cf03176136de57c8af315ea20a48dc42899fb21cb409c8288929b10147078a290c820cdc7ab872f129a48dc4148e931b6e204291bd34d16752536193833723963f647ab88290e5e04e44a688151042)) (q (ReplayFast.packedGroup 6 0x254c4bb8c0119722f646208473059a216a0edc0bb26ca2d8c3798a5b142e2d443c68463104a1e6c18a8ab903ca251483483ad03b50c5639981c70629331e54b8a170a7a327e4708c9d18d315fc2228c32986f02ec58d8b23163e2c84593878b0c9a1be43568a7b13f620944e988e11ad626d4a278c338886300e192901c80a338ec44688d500a11e3605d91d10176411c3c68b3b16ce2cac50f8a63153e454c5af8b7126d214f435686f91e6a38243de8445088632746b580a714932f2c63c478da08e39b43c6860316ae2cc483789e599d62f746954883897609023dec6ad0a7a1be4704844512da274c8d086f322fa42a23c6c7bd14924a92364cd6b11c20c9481188a70a8e152454e88410dce1e3443640bb80d202ec414863881771edc61b88830d9227fc53f8a43296602ec58d46c993ca1b2429e8c0316964d249a38ceb223627145598e3b193a278c966857f07fe1cb429485b908621232601c53d08ea2d345038a4b150e1ab457f44758c0611d24f2c7b7186e27943208883180652cc6da4c038d9214f46018c3316951b265918b210d5a0ec458f8a3f14f627ec364832518ea2bfc5ea860913a6151c2a488d5129927963db89e5186f29bc4f78ae715be2b745718ae518c22bba4f2c9e51107220c5af4a2191c2327481191a306ba52b42bf488396ce1ab444149e5944230dc4ff8a7f148652cc05dcb33165e2cc467586ad138a26fc71d88e117f627941928aff1d660d7440f8c5b01763ad261bca210a7a300c5a5934918674d1c77d8ceb156627144e48e3b193a371c4f192cd0afe19ec1ff872d0b72167a601cc03169a53d423a4c038a7a1ab45248a0714962a1c57f4b97903a1e145324aff864a4fda524c64d0c0614f467589c5137e272471d8c9d1fa62fec6e38c3717521bcc33d8a45972e19f2510c069164239f436485ed177a481c930863f29050fbe1f7833e92372c6c5918b2129e22c1c37d950c91072cec5b38b2b143e298c54f9369064a384a3d8cdc3002e049c165801b00320cf4974895911e624e4630463f812a05dc2f285eb09ba3b6415c863f072a06ac7d786e5097e008415d46e589760adc04746c996362c7c59584759b6631d21d1c5b30e4e201a1c4c10d02162e1a01ac0350cce0e2457e8ad9272e2bcc23a83a30c822bd4580878b103a274c64e928f15e21c9c2d988e11a722a9c1b48eb10d2a476436480530fca2ed456046c99ad630749f08ac0874700d423a86650e420e8c57890e5239911d601a8af30cca19048b78afd15ea2c147c08d1107471cb439f4389806a19943208475074638041c48b6729d620842f689d910a61b245b1892104be54842598fb5046e485c56746c99c020e2401a8b670cce1994093882f0e421b244bd8eb10e8246321c4c3890d6a1b2401a86411042274447589c10fca199433388830dca29fc4ff8b3b25d230fc1d08fff20b20b7c30587b106f91b96320882113a6327447086b50fc61994947891b1442509c320882113a2274c64e88e10dc9288639387290b751b9647589c10fca1f8c3208c3f07424f5c2f6837f0f66097ca9086d702aa12cc11c823100ee024407380c901fa161c372922a92372c4c5b6872727c91b2601a8665105e1c84758873f21ca46345b64389871200d4320882113a6238444186c91ea612ac5634883965612ac7244389806a199441787211d621cfc872918d183a0e2239fc82f0b6614cc403806723a512ae3948c1c874712ac1d1916f16cd0e8e5918b57006a2ccc29e86670cca049c5478a0f14a61904a7585ed0c1618343b787650ef621745b18b612906097c04880af22660e8a255d16f006a1994333864109562cec59892e910424a943b289d3105e2cd447087a50cc23d4c56344ab806a12ac32085c30a7a1cfc3f286ad16be2a2c50583a129d62084305860d13a6274447590591d551cfe25588830069133e3978ad6895745bc01a86670cca0b2c97f8e6d105e1e94330897b25b911d601a86650cce19044f78a6f15ce2b7482782df08ea1f9435686b50d7245bc5108aef15d640141d094eb10461ddc305860d13a2217447588bd214511d601a8adf0c821b2456e408998020222034c06916062ce49a98b65165214f47b8882113a6238464e857f08862d9454d8a1b1805101611b8c9707a70a5414882f104cd0e8e9728afc835f38ec2ae4069806a19040d785c300d21f8c1d18a53169a2c8c5078a8f16662bf457383d316c64e4441089d313a2275c4ec88e1193a23ac6e38853110a15fc8d0919f07e2042c2028b5709562b3c8ef8e5310820e7443044058d6644cc420885d112e0e748228e5c87a704949c843a380d21f8c01a8641035e1ab435a83a315ea2b645798afb15fe1014580878b1bc220745788727091640f490543a380d21ad435687e50fc600d432081af0e7e11d41d183d31a32122c41089d3095642421e9cb3116b62d2c65a8b0f07a6246a1d1c035149219041d18c690d6a1f942678b4f16aa20849eb89d0899f1f943f184cf143e2a7c5318c331a3911d601a8add08ea3d5ca558ae91a3230640e38cf8899f1ae435b86ad0fc60e84301880d138a272471d8c9d1b8e278c6268d33251e433c7e6867b0162133c78d473f806a1904522812507461cfc634cced16751cfe356873f0e421f943f18c1d18d23d845654c698e42438450f8a9f14c6) (ReplayFast.packedGroup 6 0x1d5c25982af07f5093e5a6824f16ce53d44f2424f9fb22d8c3268f35151e294c507853d1a560c944e989d713b238ec46a88e1193a371c429902323460d742bf91a10592042c430863f049e0c2c42081c707ce352231fca8f141e21842bf8a5315323b7421f8e4f0cf621040e383d909d9184e5ed860186523c6a0e3c5ed1a69030601880690182155c0e387850f163e543ca8b51169e1cdc36b8ba10eaa1d5c19e82d302ee1b94996863f1d7a07449a741c7809a00c406081c70c0614f43268475200a1c8490641c780d200c406085570f0a013429e8aef22a64da439093f31d7e350439b8ba10dae2e043ab8dc3084e26e431f81c7064a377455e45578f0a3f6434585570eaa1d5ca0a82af056e2e922abc7270dae1b542108f7d07f74aac9d140c181823332138c30b07c1091e9b4882481833274026853d0062091c3db80c115c619344428cef0afe03f456d84310e4e0fec3808271157d0fee3db8d6b11c20fec55f94a7049a375a1fdc53d193a2b8c3268cef15b61c9c2bf8431110a03f4138c3fb26010306026853d018209c435b947887f70dac02985b91d123e4c24a81f30842025c29c40c1809a030429e8325193a2384326835b0dc215fa060c04d018235ac1b88271950e281c470853d1ee2300a060c04d018209c21b8c44326f909c629e8e3b189a35ac73d8613064a29ac13841659b8e45ca060c04d1c7631346b58c9d1c5a030421e928f1952399c1b886ed0c96308a060c031009a01a434083750a7a32748678e3b189a46d46b58e2d11c21b042e18325204639ec1fd85ed0c0203042af80cb02ca4edc138c64d144105961b58053038e16e42f280c7029d03066b58e7b0a7a09c42ab84111e36242408580c1112605921fdcd6b1cf614f464e90cf1c7631343608559175209c41fd4681911a4b5471d8c4d193a238429e8a670c9a31a21fdc83b121234da138c44307d61b9a123c04d0a7a00c41238ae315d61c847ec8aef0c06482c695424791c2013429e803107f6013464e88e11c7614f40188c4d0d0209c464e88e1048d1a0630189e48c27238404e43fb940e292c5438b511fb22d5418ac3251b6e2bfa138cfd9152e4d946344247953e4da463440cd8e521b5205dc32519d101360188b23009a02ec4e9878b1a562c7a05dc031009a02ec3c58b22817723540188b23009a09c458380bb048e0332148c09503e5091e0348b1f16461c045628d2b13b2214c4eb8dc704e22c1c393864d0f6e091c55587bf038e0c548b985ed0dae1b541159418848f079434087c307c1033659188e115ba0334069c91d234503360188b23009a23541388b0701761edc56e80cd163e2aac0f288090c9a223436085c3048e0a441fd810701a50fee53d89fb10ca01944cb89610f02184c3a090d2852331cc834424787c630d447a40cd9ad623845918add14f627ec18a939b289e30cc37340bb8e4e2b7459583b11e39013656e8b1f23062c9c7ec8b2b07621c848eb4031817600c45378a3313de2b9c56f8add15c62b94a558aeb0df214f4802864d1c1201344b6919f0f790136221844513de29bc0264031817630dc0188b57269241bc06641db8e023cd429e8c9d1ad615fc1238443103a275c4ec8dc710a64684901812b90ca21744cb883b0f020cac7a240cd9cca2cc429e8a8b1416327c5ab404d993a35ac5248884806330dc05d878d025627fc53f8a4316662cbc59b86ad0df21e2c018851d0ee21dcc066897919ea0132066c96d13421f141858e650ca619445c293d519cd0136206851d0df21ab44bc8e3b11aa38b45ec8df908ee086421b948f0bda18147d5881910ba21641cc883b019a0132018c0bb025630dc018878c80a312cca2581da80632cbc02889d3052226844b688f9166e0fec0f1803087f72cbc3288653166e2ccc37c878b0ee2290c53f89ff19ce1f1433b83e085232cdc6dd8b3283b747c44d84051966e2ccc3c586f9148629fc4ff8979117223546b5877300a22b1c10f83110ee2091c7f28277080e4ef441f885d10b220ec027832b1b0501465998b371ad631e41218b0904d21ccc028805306d6071c148829307f60b5c5d14051965e290c53f89ff00a22ab2095cc3701761e340ed8881169a193479a812b159e1c1c42b87b9081a087c4bc8e3b236642947f64857959e193479a8a8f14a6283c42b87b992da46845f887930f221dcc3dc8a991293077434048578e0e0c4410f853d12f238ec45c88d5193a1dc480b82770afe034406b804f10ae2164899894907ce1b42095cb4d0c9a3cd45298a0f04d204ac28e8705198e25b44e991a10d02077441287930f221dcc54c4cc7881a14f44bc8e3b1c5a3274620855f08ee414c068804d10ae44cc41d821917b104ae5a6864d1622331c4e9922116c20c540958ab4998f2c4439982690c9a2a3c5298a0f0a7a327402888850afe2ad407e843100a60dac2dc8dc1003e4e92440cc37017622044e993b891031ab4239c53d28f100c630283af006104ae083812b11023f320edcc370f1a02ec0ed847315a5216e8f48bd888e72d449b28f35152e285c5b1880908e623e44b689d308ba480c7cd84d109ae45ca239c6fd043e1ab454b8a1712f223846b586d1289e101c60141db817630dc5a893651e6a2d8c3568a97142e14f41348cc711f225b44e9845d16d2076c9ad8ead162a15fc2068fa5129e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a069ff8a888c7f2d8454a8ad081f706a407d45578daa206420d92aa857b0934a88424f92ce2e6a120d20f071d049635681118df6322a034c6030c9a20845d38d32806309040888b3500d22cec95c8241163601a459d94b302222cd459986b5148629fc4ff80311a02274c4e88e3b11c235ac4e0806f101a3ffc3b5876d0732218442e93c9158e09348ef8c6510823e9c1f3855880d309040888b3500d200c40928051253d04461208b2f16662c6c5218a7f13fe00c4034824f29662cec0888b31254a1ab412382bd158e1dec54a824d0ef21e6c3ce855713a6274447089c106b63ffc3f3838710c1155e7598821170a50a441f89cb03c60ed447e42bd96662cc458d8b2f148629fc4ff82690f0e0af21c3ce3b114e1564198832f1fa10af63b786ad0ef21dec15e89d313a238ec4e0806f101a3ffc1cc88612302032c1c38561114e101c5c9438791c21f9c2a0884104a60d6a15ec81f18b63acc410879d28522e1404389cb107e233c42981e3076a0af2088c24100d200c412784ab158e155c39087371a82091c5d090eb0dae4ba40bb863f13620e1c088834b0f6118fe20d942f286d155e599824d166e4ee43c5870107f7274c4708d6b1b5e0d6a127c12500a21c3c02881250f710906018824f04820fec09292ff0c7e093c01883fb024a1edc12087c327ea1f0c8c4855706d21a043b28a13152631823e1d3f311011a065af93490d022aca31fc24f00620fec092824125fe093c01883fb024a0904977803107f604941208367049e155c85c8b4a8aaf155c29e93590f86180c31f47c38a7a287c9b48a9f14c62db463a8f450ed21d9c4e989d113ae32746e3857f233e49ca2abc53d26b22d2c5af93830c06155c69547bf866221021fdc241049e34b41fd806900620ef4649801d0c4a2e8c116847a87f7090412783fb1a591e363c0881287f701a401883bd0482093c1fd93bb1926204c2f687bf0fee273c065864d0f191efe5a6898716a11ef65ab8b5b159a1c049df478d9a6625045fd937a87f701a41de83fb26d9090603480310f1a0904123c2b717421d5c3d1801902ee0e54a2591c4848300c43c68125049e01a45d08857048205e43e187bd012e04443d880e7048e1fdc3df87fb22820e4418e92d324a9091e5d087c3012e05e408887b101ce032c8e3834f00ea12cc1cc932d23e21e142f6824716462c8454a8ac491df14f4615488196ce506c5af485780d200c43c68ba1024a0d9c3c3824102f21f0c04b8111070e1ec49b691c7019606a41cc84b3265a3b443c285ed048e2c7c5958da918e9091e69989411c762fec4e282468f871cdc00b438782f2025c08887b1069a47f475e83868f6305e40648a611f5d044607181110191090603480310f1a2e84092824f0f6e1ec425d90370f86025c836853d048217b458f8b2b1d7a31d41cc8da88f8712ec018878d024a01a481b809720da09042f686411d7a0e648e2932b09c61e144dd84310afe253c64e89c113a6091e40682468f630244049808f0f611f061b38733063d1efe0bc91c5069212cc0648a610bd51ef6907823d05b647f23c6c24f00d21e3487780690062093c3c68229045a266a3dcc2b7003a0ef48e792bd072a05c423d945913351e3603480310e1e1ee43de834f06aa0da43a7839507220abc15a83d50f1a025c04787b301ce4cb23ded1c509661e349f581790bd61f04a9047b980d21ee411e920f05b651641c747b980d20d9c119878d27d648ec1c387c10ce2548475e84b323890e1e0bc91af1d3617ac1c384b324911e3625d9509232e5294a228f088e1f0ef4706870f0f031fdc1a7470f87f608f4a2c92c487f708cc9bf43a9846237f2127c069006201441d4824f0e420fea340c53d0c06357a1fdcc9721d60fec325d1c500ee05c428843fb8daa0fec26d841b09c6257231fcc750aaf26dc4e843fb8a7a1b5426d841b09c647c44d589a524c2482c63a424f875201a401880511d420fec255863f0c9a20844e98c9d0d160fec2558d8b24ce093c2ab43fb906a0da41fd935f1cde1a2c29e864b169a2d445a78b0d0d6a10f437f88ee8c9714f43458d2b0c96180c4e88b6316d21ad44db464b8c9a180c3af870e875301a4018805107521c8439b8d4117421b5c11882390c9650dc8e28077285e0f5475e808f01ce3eba325c4210966106c27191f1135e26944b88de712b50ea601880690956014425484750c7e0ea45938ac51556193486392be8c7f4a1c558911127710ea629e824f07522ad43268d5e875314f4326863f1abe0ea231fc53d0c9a155c6af8ab888eb0da423a44a989665294a909509288a12a42f581792a45155e29e864d1a56357c6f789d1157a2aa4393808888eb47148e38351047203b403b43fb8e4e3a42127c53d106a52a4301915326d2091c4e98c9d1a7244dc55e872706d23a42028cebb009b1b6c05586d68063013456f8b3300620144a598b3b19d60ec44e288d5049e1e2c59b87211e39093e59d94b319be33aa028c04d00622c6c56f8b33148629fc4ff806906ea3f642ab832500a22cd435a8d0113a627444ec88d511c23f6c4c6806f10a63ee48d182c904aa094c42088c110c20a8c7e1405180a218e44078ba3055e51aca2c85df0725014640c825f00a24aaa060c6ff22fd01360608031009a2b9c5a68069049e0fec23a8b6687f71e147ec868b0eaa) (q (ReplayFast.packedGroup 6 0x1f624adc95b12e3332c18e495b8fb21e141498ed50cc340e46b38a95024d0a4e04b8c610f69044609c8031105e1cbc7f880570222190433286670f620c643308367100e0a4c34682ff0fbd198609c8031105e1cbc7f881110c82199433387b100ae31a494d882f0cc11ec69748f25059633140934111806204e4417872f1fe2015c94d8111012a0c643d8836705260a54994825904663a6c04889cd1d511ec609c8111012a00c44178c6902720444018882f0e5e3fc402b929b0cc30c643978661012a026417d8d53072e0e3c6fb828e822300c409c882f0e5e3fc494d81910f620d9c4038ba507aa3a6c67b8233045227347548959136226bc4b8895b1a321ab429e8110974b05dc2f289cd0d2e0c6c3f047b1806204e4417872f1fe24a6c3d889e10a5630123d8c1390062025c3d887b50e5e20bc64f8eff13991ec6018813902ee20bc3978ff100ae064494d85e5292617b418d82af0fc21f641ca85130f0a0e6416d828f0486215c3d88add1d0a389a3d8cbcd0a7a1ec45d24bcd93fe29fc5218adf134a2ab25d2caa515b62b9c5728107087a103437d901090af2cec5958aef175a2af20f4ce9b0237046c0ea81e9205106460188139105e1c845d286650cce215c0c8806d179a32bc67681710e9e162c03b853119823372676c391072e47141778cdc979b199c390882f14521a345e69171198f0bcc3ef419190ae00c45d286670cca190409c8721105e3ac47f18191179a32be8b88d14979b4a6c5e681710dae0afc6bc4bcda052186c8a685e890af04e4018929b174a199c332882f0e423fc402b885713c22f34634d1710cc12f3609c803125362e9441787211fe2015c42b86670cca278418c8cdd18d205c4417866105f60e5a5d2c1390e4200c44178ba5179a026429583d5195e331c35389cd1daa332e16890e2995f14ac390882f1fe2301635389cd06363b52353c6a7276a17925e6c03102722e945e6929b195e331c665806d180a185c30d89cd1a6233b2602c82f177a346460282310472346a158cbbd05620a9c68dcea9012134668e283bb0a6245a2036d2e91e4a0b2c09391a500da40e2665ccc70e424a6c41789e11452498c0b886d70daa0afc4dc9415071e178c34b8cf2998f0164390929b105e16dc758926302e2031c74786d702961b5415f89b9282a0e3c2f1917107aa0bcc34e87de995f00c4390882f1fe2015c42b89e106323374634861b02e21792634c3190e4201dc33082351aa60a3a4f0cdc325d20b2c4f091a4979b20bc6a0941524a6335c21385310d4216dc93f4ba58e4205dc93141918596006c00b801925d23c94093903912e614f421e8703221904e60188191006b04e401a44b5993a332a144c2f505de1d5a0c8c031096a199c33286410cea170c14485ed0bba18640c88f6f1cda31a4a3083990f9d064601882890c32273425a86170bb6177433386650c821b04a3581911a3247143e7801685132e945e68ba5006212d433386650c8219d42e186391ede39b415a8c69051232bc8e291c2995f01d491d42899cda208497c89d30a7a02b419288a7051254025e6cd2d195e00c25d2c4b50c8200c43608caf174a331c34588210322274c2558c9d1ad61ee45e691310ebe332e5928b61251e2c4a0c8ccc71042332c4e989d909ae490440588d511c2214c1929119234636840fc83dd182a2fcc901822503224bc25d2c031096a199c2549509282a17845d24cf591a23682657c82b1fe620524b2d085157112d60188639195e12d469689650c2e2734157945919bf46fc2ef875a92cb2ef4a6791af19ea006454082db21dd12d665780310c72259425a801f02f23a6c5de85eb07aa185c04c84be896b00c431c8caf12ca34642f19415096a337c1188f190dad337ea0a8cc71996447440589d30db623546b582131b424e9a25ac0310c7232bc4b28d19023e12d466f4d19806217b430b861b139a332c676c2392115332e676911c896b17942f1941902e212d436a8729250a3c643fd87f900b207bc747814e998f2cec5b38b711632332c5b64965998e12a40188e9b286250dc6888965051605c415f8fb492cb25944d789ab12e2008c479803712b626c449c86ff0f1610f429e8aff002a395a688c4bb19f3481ca3589cc99eb4fac25d92070c2e10bc3aa89bb2932117a676c9d313a235ac4e0945a99bf25cc4b8802312b626c4665c43d0dfe1a025d2cba5198f37ac1ea41b7836e0f725d2c28b286e40945d24caf806218e404b81770bca17ac30b89cd237e50540e292850daa519264fc17726e131a65b38b5f1d5a31a2645c32522cd31a68fd8b6698c3220c0bb8e9b0516023a441c095012e220a31cc82b0c7130de5b38ad7049a4e5261aca0b149e2a2c42f4c3397324faa53aca75184530aea1d8af89847510c5824c0588f605c43e7c7cf07292fc65b38aef013a2b5a5d1c7e10fae0bd418e4b9b961e2c44a7c8a9515852a2640f8d6d14a929265958b5f163210349b5423f847e0f4a4f2cb5f16322db437d8bd9195e29522decceb224e16f24e7cab70eca2aca4d2c3252325266e1928c04930f207c68085bd27e5259e24a849309be14e24aed4c3160124265608a9515f523f60d48818910303f41ae48578e520d9c20247c39d9a2082022c045063d00c63f680308f73515c5b18acf0e162c423d8c3252a211c3e2f590130bc9) (ReplayFast.packedGroup 6 0xc520f4cdeb050106465b38aef15ae454c19282bc81f700c431c806d0e4e02b433a85c3032207a41438ec10bda327c1ea811d05f209640bc91fd01f60322143c0ad1bd600c4056828187aa51644e68c9e83d32cec50f8a9f15de2af442b902f075e0eb446f8c012462148a0c8c5b300a60daca2f83d501320b2a056c191006201b414081e91cda0a1c16f92f90a7a02b49ac82b112ca041c88e89d313a238ec4708c9d114e01bc626902f1c6e13d42c190cf065e24845378b85088620f2158caef1b4a4472056c191050200c403681e9015a0e6414382b51cee47f461940ada5f239b442b8965175a02b2140c287012a02640c8806d00620ac473682cb25f214f41788641050234b2178d5071042274ca1588e10ede2d5c5058a4f15160c545724281856a0e3c15a82810c2e337a140ce9b240e02441408d2914c90b2e2d9873300a63fc41b591d30d3e4762158c63900610a1e018806d050e07a40c88d2d006201b414381e903220ac47b7866509723a6c6cd84b90062199467c4287832201b40188639050e099469682b11ede199474d82cb1cee0adc14082108597199468893ea850f00c439980531fe20dac34c831f18be163c13341e98b6620ac30c881507824aac2968fdc83230644018863900da1c9c1434191832201b439381e9012a047412c8179019203ec3e74259812a026473a809104b208ac4a841e980da00c40c886390e4e07a44f086651d3632fc5c58417012507a631c866702ee07a2158c66718c10646018806d03221c9c31c8287850e35e436b42878dae0a064dc8fbe84830c94a8a41918e4e00c42d980531fe20dac4158191012a476434a8e9b023e4e920c8c31f04ce08ac7459191052901b6018806d006904e66648241161d044614b830281f32cc45878b5729822b32036c13900624a6c4178191022201b407c82810f4a0bec18082f526b20e3c8e285310c2e10ac32082870dee0ac2143c82f0fc10a060188139105e064408880f900da0b7c94d828105e60be43ec86f717420a1c29891c51ebe0b04a1f821305964d649df8b9b12362f644ba897d17762fec6148c0d17de271c410953518b614f432f8fff219e31349db840910bd0b2e9ac8b2b16ce2b5c12689e4850f04e4018929b00da03e40c88111105e33cc140c0310526471429882870c820a0437b913d26b20ac615893bf2a6a20843b284b513a50ac659d8b2b16ce2c649f98e16850300c414991c50a620a02149c391071e05c40bc920f08f50a06018882f0fad09068d48b5681f301b4088813900624a6c0c880f90f0a1e949ac8a491736246c1208cc9059509061498ccc81a72c8c0698adc81f30904320806d0222016409c80312536064441782b10d2614c4343868d05020264514913d01f2007c9ae40f9947a052c74780f903521f3a158c2410c8201b4088813900624a6c0c8882f0fae0a0637b913d14922e6c48d88210526274a120c06d022204e4018929b0322090437b828105f229243ab8b9b12364efc14988f90eca30545098a5720022ba2140c2410dee01b404c845f022204e4018929b03223a6c14387d30a624f341408a491736246c14989c5056217b42de42b181320ac41818263004212fc2f1429392f235ac8f3938e850f20bc215923d13990906036811100b204e4018882f1a2a00c41208531012a4a6c4178e9b023e0a1c30d869d0d2e03e40a58a28850f17940b88077062e1f62140ca6513760242120c82f0fbe0c5c4e6842a82370bc43ec406d8222064409c8031253620bc143806d02360c8c3e4828107aa3a6c21586170c364714120908a850302ac3e480970526117c3da81c5048e0a044dd912d238a023c8a089cc864700c409c81910222046c143806d0dee0c8c298852b0a5e0f5400b801b00324ba47928127286e500c4b9452fa38a05dc64f83950c36273490782af1a6211ea191c82f0a5e0c8c1ea8660864720bc04b8661038a44b435486170c3627342db88051a62422c11683228cc325c43ee452f848e0a048e294370fba494c1ea831d2282023a08dc03102720a1c036882f023614bc3e483d5038a1fe4354452f823600c409c828700da0f540bb81c50a5e44b435389cd05b20b441ca452f8222064409c803125360a1c0368a4902360f540e281cf012e1bdc02c8531193e17b430d89cd0d2e49446988b9b12364efc07c840d02964e4c29789c513a6261a165cb311416293c5458ae50a7a2bfa08dc03102724a6c0c88111050e01b437b882f02361e143e48293085617b452486610f462e6c48d93bf081a479c4ba897d17be30346a49130823700c409c819102220a1c03686f7023625c401886a70a2614ac6b392e91e4a0b2c093904f0d5a103419293248d4f00c441787dc88571a9c2db86a0823704e4018929b050e3a6c0368177023600c40bb85b703d6491481289cc850f190433286670f6101b60888191027200c4417895b00da0f5404b817713621ed44418247085649540478287139a47148a049b18fae14c48e29227072901b60188139105e256c7588111253625c43ec82931daa01b24adc111032204e4018929b105e26c4514895b07aa025c0bb85e50bd6273434b87d70fc21ed43a982d9072926c60888059027200c494d8191105e16dc524895b07aa025c0bb81eb039e17940a585ed0c2e186c4e680f91a6245041cc82d9191a))) (q (q (ReplayFast.packedGroup 6 0x4540898451008d2e76188821f10420c946b989d32592091446a88a7075a0ebc3b883430d622e72487c0d50ab91d263b78b488e7f138c1aa94350ad218da362c32d0d8a2b1c6ba8b328d8b0cb46ee8c051aea2ad21ebd1d3012e3b8435086a9034e07ba1d1c7ed0fd616cc3938533105e1cfc1d180670fae143424a4339835a1b6c27183f907ae01da005c9c1180214fc5088559059e064c26a885d108e019443f890f13321d2400580db067236346cd89068017002c05a86c48e93300429f855909aa241420684010efa363406d80b50166241c3a490f89b1b30042ac84d51752363441d44f3801602cc87c896309e612926c8c78b0dfe32a432687e31bc132a66c88ca89d33138c31d4e958b5243b2748c8090fda4322628c64118a13a3e32394ea98670e7c61946d98db2203273bce7715793a3655894cd15f13a065978b3b0be62cb273bd3691ced39f657a8e738c9a39cc63a4e77904239ce4e988e1193a39be74a8bb89cd32fec6104e6783ca372e3238dcb184139964148c1e864706841914e5f9a72394e64e89d32245393e3268c7517d63eda71ac395071e072c8b84cbd9c6a32f458d4e499c8e50cc1b04e3d967e2d243b28b42946328c45964e35997a39a2712caad1aae2cba70ac1e51555384e04c831c9c1b482c40f4cfb864a33ea704d1c5083e4c3a700d48d10412f76065856f0bda2f7267dc39b1f9e33ea6fbc82113a627646b588531bf24e846fb8ae51c222baa6fccb0115f626d457e4df79042274c46a902b1efd379e4108e2513a537066828ae28cc316c43304baf8ee22eba6dbce3b17c9220e64e88e1110510ee21b843b170d36d65a88dbb169936ce5908b3f0bde2d2a6d7c47f16922d542f78b2a9b5320ac8db4d9ba26642826c6cfc106521df46c5c6bd120d36061d8927a9af310c46c04d59a20603c44078f55083e15d26a9c1d10ce132de5958b3b169217bc65b4d3f997a34fc2ae4cbd8a7e14f45964451804208a464b8cbd0032047c2288dc09a7f11fc2f78b489a6f140c28786a8972b02d40c98b9482a703cc1b485b12512054a240ccdb0daa026417a84810fad336e36a8ed50fc212062408cda9a6b255c4738f529a6320ac82e4c0b843e168c60580d101b244ba68fc3bd194e0ac2550caa10abd2f764108bdd2995346e1d88ceb200243d44e54d1999aa2ee268ac6db047208c493484dd00ed344618891471b7133e66408b28944f289c3ec4cf78a4e3a02679c1b3030a41aa676c76b0eda218266fc74b06f9170646089290b81334e3918534999723546d0447ba86a11ea664cf3f01b530ae6158b4c87df300463583ef0ab109863bb938d22a1083e10782608417082c1334cc790c22104085835c998b0b4c15d4cc1846e0d941a746ef8dde0d6c2218b9293bf00fc01d89df148532be0658c7a991b3f04208470596de1c1458b4c81962e10345ae4c7f978631f2634c3a125cd318618990b0873b1b5c11a807686f70e741ed82c306f5317e60a8ce7107e0e741ed4c33873a20fa602c9bd15452f9668f855882230c140884bcd969a2c7c586928f165d2e961a08abe97370c6c16e4b8d8a521f5a5c5c053232929262d78f8a947b1c5c00649e5a98e4d820bdc077124205ea4f0cb5f18fe2d9a246c461091926c630f943c92fb25f4956498fa6a20e42269c4d3099a19ea4c3c44f07f925f6039841f1b1915b62d7856c92e72bc457d914b15e925c6534944092b7348c48349218c3e2e3248dc7e706fd227659b94cd1571220e21e8d070fce2ee242bc31b04660a5240ac057051d201603b881905b61b5a387c22f0dad05d60ba870e8e0b1c145ae47d381d61a9a3d8c31b0fb51cd6227848c8e3b078c1ee46a7a2ca0ee416983948d3f1a4c8ec4699a126259a34bcaeb0762322a34ac0cb21391a4e0f881a3034e15ba346c6ad064a497c10f889c8d0f1ab431c466181ca15c2325cb0516aa2af45778e3d167518fe1b394888c73148c3f390fc8b7b540c57e458f819604b2297c523087a1f8c6834523887a0934083914f24bd0bc61788ae489eb32040f844b589c214e2254c31d0fb510be4c78750885736a440e43ab89c610ba191d20f07290c0e0a2805485e32c84143873485970aac1ca42b18fd601b2149ce6300ed0a1e1928ae484fb1ccc1b58d5884b310f48aa41e9a9f22c4207dc82f0e5e3fc2036c7ed006b00c40368034815b259455e406d806201b42d980ad105e1cb4299880703d203ec39f8eb10cca334a0f4c1e90cce071435440fb806201b42d980ad0e5a20bc403853304b22f9433291d301f61cb414287e084b31cb438e86650cce09f20f4d171198e0f5207dca29028a288c30b85dd237d02b601880ad01f609640f4828705260a043de868b0c7e417c3b78a9515a50a4e4158619077a2052143c0ad04b207a40368727050d07a60f4803084b303ec056803104b20a4c1de91c52a0e28e430b84b323e2512c12f93ea84b302b4036872704b20a1e36b86d5046208e4210864a85032d9c5b88ad716da44746b6913484b312a4a1b40fb815a00c403685b30e660d9c40384ab105603ec0f48d2c81f702b4018806d0b6612ac3998367100e20ac6968031286e185c25994cf2a4102b601880ad050e18e469640d395fe2baa056c0ad006218e407d819103d244744e9942b11c2034c49092410ebe0eac5098a571526) (ReplayFast.packedGroup 6 0xcf401b904f004634c44d540238032005c00d817b0046202402090390fd6049c3c587010d0f093440f9511008b274c3f291ee808300dc827817b0036006400b804106ce011439493ea806f1fb49748047067a006c00c80171272010447980371ca21a1c4158dc3127e0c9474d8d19019646941b585b7029d1a1e343893f864a40e400c8017003605ec01187eb2a2a049a343c337008e0cf43f692e90032005c00d817b0046010472887eb024e1a1c3c5893f234a3a4c1b58ff11e4a4e9439483d322123dba49fc7ed25d240bc4708ccc927b1ca46d48c1891af27f432a8f6c87a715141e946878fda4ba400c801b002e011c19e85a9135e14f42d98f2502f6008c093806d150a0f4e32a8de0843b190c0f0c5451abd011e00c8017003605ec01187eb024e1e2c3f68675002e006400d817b043a3c943f5812725d2193402380410d0e207437b89d312ce32742dc81e107a51a1e3f692e90c9a087479286750dbe20744e981e11ad61a1a0f0c7ed25d205ec00c801b002e011c020853d0a8a26bc49e85ad12ce1c9c0f08f6e8d0f1fb497483710c9a087400c8017003624e4479881d1ee2274c64e85810d0e2f2c37446879e4a19d43f692e902f6006400d8017008e01043568d670e4e259c2dc83d39a72469210ec7ed25d2006400b801b02f6008c3f58d91024d05ee3f680190036005c0238041043a3c94743833d0e5a4ba433883d30b5a124c1ea841f0d0e24f434988d702f6505a46bc01b0032005c0208e510ad2465473991a482f7006c00c8017127223cc01b85e50ade067406593b102f650dc7508dc28d0f006c00c801707a60874792872d0082011c2d68e87067a125428992e91842275c6e3922322e626ac2f68d1687a74ba400c801b002e011c020821d1e4a3a1c19e89af07a616e41c491a487a7006400d8017135e011c020821d1e4a3a1c19e872d092a1fac289806d150a17bc9128c208713041c342888485d71cb43f5820a843b006c00c8017008208743f68687234a16c4175895501f6235a175c21d0d0e46942d880170032006c3f692e907a6359c3f58127087a1c8412682eb284a497c49f898b11ce468c8278b79084a11d2175c24d0e0610f400d8019002e24e447980370fc61f9435c86b706b6238c47288bb1786240436b86ed0b06456c10982eb07111a1e3f581270fda4ba44ac90390c7318e43f190fc87a71fb497483d3234a256481c86871d7d256610e801b0032005c0838959135620a46898a850a8a19544fe89bd193a24fc4e9929b1d752566397821d0036006400b893911e600dc739833d105e16a44038367209e1f561928d1887a71b0410e801b0032005c02085b10fda4ba41e98829105e370c19e8c750faa235e1b5869e8fab005c00c801b043a1fb4020903913ba446482743d3802e006400d821d0b621fb497486c100821fac09386fb087a330c81c89dd0d1a413a10ec0190036005c4d783d30e2a01b45428c0712b2049c3979039043a26ac4148f030a7e103400d8019002e216c9a0833d065a1f5210ec53f0d5a103400d8019002e24e447980370bf22a542ac93410f361de44a089471c760cc45fd8bdf11762714410925f1ffe196c21b821c87a7006400d8017135e301c4ac840d07a620a44178dc3067a4984766885b8a7e3b021e9c01b0032005c6038959135e35941588a850fd6049c35686fb0082235c82783670fda0f4c974821310b644e246bc01b0032005c6038959135e1fac093832511ae3aaa6b2c01b0032005c6b28ecd856224f26b2c01b0032005c6038959135e103429f8d65067a17bc760c5591cd225026b2c0190036005c81c8d6513564a6c49f8ec120f6413a760c32d0036006400b8c0712b226bc1cd900d1d7f1fac0934d658032006c00b89af0a7e301c4ac90390e1210342fc8559128e252c5dd88db1aca413c10f83b11fe935964a38cb912822f7c00d8019002e301c4ac90390e1226bc20687eb1d62049c8d2824d1aca3cf47de4c0788c6301c6a04eab8fda4ba2603c0190036005c4d787eb00da2a14603904f0e4230747558dc30bf214fc1ff842709be156403a894117462fec4178ebb98420cf2755c72110521b5421384df1d5301d45d14c078032006c00b87eb00da2a144d78c070bda17e468b89aa980f006400d80170e42301c4d5882900361b5466b8810980f006400d8017135e1fac0368a850a7e1c841d886d7042635046d083ff180d14be1268325020e14bc6b091e09d0f16cc7434ea1a09e3a6e1928d809d0f1cb484c4e77873640326ffc6550f1637fa53ac5a721851f5694d893e8d77151c35d8906899f2d545b38e7713a632746b587d516321fb459d936928f610f43f18a7524be133a3eac7ed0fa939de3f68b5518ea2cea6cdc43d1ff626d25f8c0fd0c82380253acf670fc62cec63a89d71b8e274c6b58d9b0b62193436f87d5163210f492f921f15ae03f41b58a750ade3a1c0a64a758a8e1f9c6b588e111aa2a7c50f80cb01e22bbc60183430f36084c8a5930a8fab366c2d88b3b0c9a19d453a8bf11d2620d4399820b8b62014c749836b0d3e025c04a91d30faa4934105829497e346145f84a7581e215c473b87eb16ce0da40788415083e26ac8818353238a08a453a4e7786d203c48de866122060d4c27181ad25f5366e33a8d8d9cee2cea228c5ab203d044e2d2805306ca)) (q (ReplayFast.packedGroup 6 0x27fc5218e01120e258c2e88d73017206e408783f304063bda21cc375056217b44698635105232f46468ee3180246d45d48d49189a2414192890712c617441f584c71ab625b44708c9d204624542bf8161121a10e44954d5b8c9e19ec0b084e9125532367718a4b140e2cf45a88b2f1c020c948b68de123c62084086810b040623444e88fb9120a258c2e8816107e63c3a469c2b10c6a03dc2f68df311a61cbc3f68cbd191a356c5978d4d1d261fac5868b4d17621f4c5a54d5b991a37cc3f68ddd0bda0ac431a80f7197a356c56f8ddb9df62ab26adc2b10c6a03dc6ad83891549356e15885ed06ea0c946ad8ddb155e28ac637c3251842216c79a8e0113a6274478f8407021632742068c6e9bbb323415885ed0c6a03dc6f988d30fda32f439783751d261fac2628b0b165a2d045d887d3167d131661089d313a2275c4ec8e3b11aa32744828dc710a6258c2e894b9233e19ec33e84c51bba377c5734ddd864a38045f382c9202a3c32646c2b10c6a03dc6f987ed197a2b7458f8b1d191a3a4c3f594bf1b4732744e98c20991b2c6c1928ddd1555234e7288df3056218d407b85ed0fd6323474987ed197a368c4698ae715d62b6c6f78ade91a73a4c3f68da31d0629dc51d89f716222c2c4698b0887df30041f78d329d073a0c74f840d263a25046008c2912d63a846778b411a8e2d8a750cd7b166d3a7e5988b5b1bde2d5a741c7290fa538fe1928f451686284c52b8b351526234a6d1cae3169a2d445978b0d064a10f45d886ff1b462d2c71f8b4e991b1fb46464e3f8e523a7a646c7eb1ca237cc158863501ee17b465e8d4d191a3a0c5528aad155e279c5338a2b11a70c946108e3f1e3d0fbe46983ee9d07357c77d8ade991b2b9c55a8d5b16652436482890712c60fac0b08897121a32344204d4d95c62cbc6a68ab09cbf2b8459e8efb155d39463f582b11be638a459385ed16461fb46decb07163a2c7c58d8cbd1a8e36f46774e29963e17b474987ed15562c6c65e8d5e9be70ac48254de197f6207c3c58f729bbf2b6c9478ade9b8718840364db58b5235942b7901f01d303a40474d83864a360a5ded207177a023a69fcc9d1c7632f45e68d3f297d004e29f88170ab2102406a80cf0025367615b83948dcb1cdc5d092510eaa1d5c011932d0dca2ef49f481ab1f5d359e35b8f8696ff10a45bf808e9acb49d49714d1997fe345e36b86d50472109403b4bff81e618ac2b749598c8e2c323c4c7ab0f5a008a049c78916dd02462a28958811f023c04980910045282606b821f064a360c5ff8a0899671ea43d38022995719545a44c9995fa533455a4c07955a2b1c5848b1b1bbe2cc25cfcb5f0e0e2b5a5bcc32d15e92a16079807694b3169c813457b97f62e44410857b20b5006e2da8053003527f686c8fdc935f03c44d5c5ab21a9262e8918beb13f9256632a8cb3224525569458bb282271134089493984320024892833f03263caa48ac03b007a478242ac72b16f5200e75894dd01e253f493a47d390221b543c6c4e318951e0658a8ab91d262b4a29cca6714d62a6c7498a7688974304564435991c2229c356900683c32cc452c8afa802f005c36f92b700ea440c29c81e12922015440987f323a5078636f92b700ea14e403387fb23a5005e36f81e1256e03ac1ac8017045a1e321acd103082a112c2b58e4b06b2524402a88130fe6124a1acc41500ce124c400881283c3440c07b835106aa09b42b7857100ce392c3198415195608b440080170d3205fe04b817f1c5103de1de8c1f105620a407b801d003e078436f8855122a0d6407587ed06a246040338801100601d42b887d3085205cc958869886b3215460f81e10dbe347c414882b008e1fb41ac878090ab078436f80f7003e307c414882b008e0ef49e4893900aa1fb442a87cf072220643f987f507aa1b5404b869919ad215660f83bd01ee031442a41e18fda078249fcc990ab907860f087eb16651e065968b2f1dc62c6c2f78d871c4907860f08781127303dc60f83bd01d636741a882391006392c2b74781808e307c41580f71a3e3b8c057882906ea1e020f0cc1f1056347c07b8829008e0ef40f0891581ee00741de8c4f018a162c8c041e19dc602bc1ba81e10f0332f43c08b3d1cbe2ac23c0ccbd0f022abc1c48b1c83c3007c00e80eb1b3a0d448c08367100601d416986a70ade38d40aa81730bda0f5404c84bd0eb22e7c4798915168a078455c4915a44227444ec890510a6245456485450ba524563ae92bf156523ce55b81e116851e0689189d313a2275c64e89051b8e15fc2c08e8508f7467c2f78d450c9e174c2e8867d09d605841f681e5112e2ae448a8d47089103de07b8c9286b311ec7718cbd11e60d643c048f395623a0c6da4781963a2c9c742878b11ad0d661c48ab3155e2ae493686ad23c61e2c1ac88d688f72ad45998b2307122d3219ecead0dd103de60f8047077a05ec8c380f71c960b4c3c040f788f6083416980f70356215207bc0f700ee0d448c084e310021b520bdc61f0561011e1de8813077a0da41a880ed22020ac40718047069e08341698127012a0aec00b8077012e20a42588df30ea9049e0be87cf265d005e0498091011e005a023c3bd2566473a020caf1161226f455440378c8e19ea011c0172661006e29987310929006638c8f82802f006400b801b008e) (ReplayFast.packedGroup 6 0x17b4008872d2536052465e87150e5e1bdc206931d1282251c4a58c29177632e446d89df276e0db46778ddf24f22b1a1b6c011195a10340a487150e5e1bdc4148ae7159e0c947bc8c0b098634520f0c0110e2a1cb43978ec103c22b3457d92cd1a6a2d5a0f0cec100221cbc38a8149197a0bd4396828f03c20d644e988270f0a23b41b68abf15b252ac2358ae686db1034815848304b22b3c1cd90751ad21d5c9ac42f596622bd456f8ac71e022cca147cb0f15b62bc45618f01162107865908af3158a2c8c7808adc8293004438a8829027b344c036404180221cbc38a872d1d8220a4020827f17da511a020ccbd029204f40208375253620442f681e1160e2aac5628b230a5e2b720f0c4c51a99010602081e1205604f41478aa515562a9c5518e7715690a3e81581e11a72253c63585bd0d5a148c6028ac084ff20a4495881283372bd45978aad15be41e4410417f8bde216a0a4cb3f16162b245708aaf14122c7209ecc0715bd046e04b80950f690326064808e80631fac1928ae680233b044148811102606b43f587ed00620044271807725560b5416d82d920561f843ec8ed50f0a04f468985650c5215a47718d770236201ca3e875b090a1ed4413828f012a274c1b681f111c222048ca413d89c60eac01a85330c6d00c63f588291022204c0d6803100ea2f5c93e862d0c6213843eb82f5033603dc5d18367100e052427a81f5012e04f43da88bf06a5052607b87851052204431887ed0c4632f43168ee30fd617b4760882713a6274471d8c9d120a05245078b2316662d5c57e8b411f6e16040858dc50ba22a34972414981ee20a440886230c5a3b8c3c2882713a618c465e8ec102922de48438b308293327471d836701ee20443188623197a18b47718bd7102606b42f6858119de15fc07e84311e0a05240658d331c522c1a0a4c2f506a622fc114827f0f6a023c0a4817e833720a40d68ba303360f1a018c7ed0fd620a44088813035a0e6476080771eaa4aac16a82db05b240ac3f087d91daa1e1401886290c3214cc65e811b102a0d644e9882713ea2e9435687e9120e239c4c185bb229643da5d2cb330caa2d024fac9f5167d0d6681588d506b216f240ac0fb1029046e08d82670f6a00846f4403190521f643c2902b0fda1fac760947d006218dc77185ad0ae2032c41389d311aa23845d282eb06822a945dc8ade974b40ac2de8bb5174900c63f588291a2600c2760c72110521f4a3c6c78d10213afe5528ae115b22b7c32a89bc82370bfc08d448199b6120436b4ebb8e46398a62fcad10eca2b32327c31112d222d447a8d450c9e145c28d8c5f10b22e14027824904dd3ab627490cc9d57075c1ef427b84f648826f9c82b1fe137866f08df29d43041c46b4def8c8637ba076c0ed20913a7e48185d29d07240c2e84e5f883601da728c72721d60a4c1e28e329c7f074c3384d1590223d44409448189020b5c18e481b905a18bc40d8ba28e7f1cfc40c499993321e0a607cc1f1022204c00881ad1a29039e073808e88f311e499d470b8e16303a08cc119103d38ce1b492d09be7204c40881ad00ee0b6c19c8fb49bc320445eb84e31fd10a4e39382929bbb334458f4ddb8daa1b5c45f89b91b7b35dc2848756825f04bc09880b101bd36963d187a50045357e92d906c9ab71bf44308ff72225324635686b304ad323655c8b3718e3041c4c54c6f865a410c7234c2f8eae14243ad4ba99b4a20824b3c0ef035a15ba495d2ab105230ba494c5b106d203c40a74461aa12136c40290ac83e716e40298733274a3a2400f81f3012e11844b348d38d5a101c207802d1ad614fc63c878b136a229ca06881d0402274448289630ba202f427888411252234a425c9291095234e3ae84a490971d743b884a48e93080437c86ad0bee17ec3b991130da208041929018896b1dbc59f447b8e922d121c4cb151faa2c62148c1e51095066e3f682b10c6a234c41480f70bda3b8c65e819b05220e2458f8b1b1abe2aaa1c4cee306ea397c6468ddb06ea448c4e989d113ae38ec64e89051b8e33c46268ba9236a35244ef857f12c6174455c8bdb09a611ec7198c91125618047a2429195ba2a94571838915bd066e1588cbd0c6a234c771882901ee17b40cd8aeb15c62b8456f8c2113a6275c64e8dc70b0235ec33e80fd1dfa2b6a0cdc7eb033508fe5968c2118e22c220cdc23f056232f431a88d3101e20a42f68375052232340cd8741197a3b8c6ad8e3f141e294c6378b4083970e541c781cb07a9066e1b5873300a616e425a809701320f548ec819b072112d625a91d285230dac7718b1d164e2c6c59183251b7a45b4700873300a616e412180fd02a20a4418f4d5b8e823b8c5978b0926f631c66388ea088731e2c8cc423f86d60ac465e863511a63b8c41480f70bda10e458f8b1d164e2c946108e0113a2275c07e89051b8e17446bd8499160e3914a3587eb0e66014c2dc8e89047e053c0d1829292573cd44e989d113ae38ec64e89051b8e35245d48bdb12c617448d08d5a88730dd415885ed11a618d44148cbd191a3b8c192843914062a0c5a28b2d1e6a3bd46008c6b1a9231d44e989d713b2238464e8dc710a615fc5ed8d7b234219ec16484eb18064bdc224443986ea0ac42f688d30c6a20a465e8c8d024210e4486c9d1184110e619282b1197a3b8c2f689050872)))) (q (q (q (ReplayFast.packedGroup 6 0x2e3a023c5770b721fac5b18e51008e216c5ad8b0110561ab49b2882113a235649d5485b8fd62d8c7288b5b0d5a011c5808e9312ba237c96193aa8af73cec19b87eb0af63a4c2918f9e8af70c943f58b630aee3cec5ad86ad0b7220ac9b291e3168a09b42c48ca70196107c1cc92ab06822c04468857b266520a649c8d22902b296c50b865521e6448c5b8882b16a217bc78f47c381963a6a3dec21f0a9d1e56192821f113e33d22a7d00107623b1a09bc7ed0cea04da267c0f1224107a63f6951d0dbe01b42cc9383099e0bac0f486fb0a9d133e3f6951d0f7a1b7c0368599270604d43b284ce8d1b166439782b10b5220bc40382b106d60d9c346454f8fd607a4326938326b21e543cd843d1526284c3e1924f064a153c641901c8f871e54158846d0f7b39cc55b446d86ce16c407891d527de11b41a9417599661bd207ac1750bd64fe407a468d9d2a40d430a920482eb007c04b81748b3334b409ac135056115e68ab94748a5f0d9c5be4135826a16243fa8d1283e306a416d834d078d04d609a8d131e161fd413641358fda347c09a861f03e216c42b5826d0af22d64072852f10562d3c0088b69166a1fac5b08d9b12fa2c4a0f8c52f105604d45a78d1f00221a34a5b85990b5a2cd4693864d0f8504d62978d1f026a1fd434641358fda16c413680e5026a00440f88b5b1a3e14bc415861f166e4d943f5937b16c61a2c4e98d6b229625f458a41f18c3e07c42d887158af215aa0f8cd1f00222bac297882b157207c4346c61f241107c62cc8137966e4d940838e00826b14bc3fa852f1056187c68f80110ad609b4990817102ee41840f885790fd604d409b87ed1d1242b42f1864126f6274c6b5875d26dd04de3ae87bc826b09b468f861f0ad64c848308135026e14bc415817702e207c43f691d88af31094956452f9a260ac2291d2a3102113d65a0824115910bf617e8264898b1d7c5a144838dbe2afc802868688d30c9468d43ab920a28921b6cd1d16cd0bd680185fb1756222a147cacb169e4d0c5a8427f956a2d045a68f6b15cd078624f92a682933d5c5604041864e231a008c48300221cb439780590e2a3b0417a81e104fe1fb44ee828f03c200443978ec10e5a016417a87ed13ba010438a827f02921bdc41484690caa0db21afc655159107861af81e102920044396872f1d822c845838b1d158a1ab47d8843d24be50944c48af312024a6c6ee435f8fda0784008871516460bd40a4872d0e5e016476089dd07550bd60f080110e2a20a417a835f25862c8a1afc2f506be20a4961435f85ea03dc0f080110e5a1cbc7608b21160e2b145558af30d5a0cb42918fb085eb078424180110e5a1c5439786f705ea0d7c13f8b07158a2c8c5558add27962474356804b064a2f421afc14900221c541af87ed07572e94020435f80221cb43f682f50d5a40ac241872f06be2b0c563912b15450d7e008872d0fda0bd4356902b090609341d58b091552041c821835e87571fb417a86ad20560eac552852315bd0eae00882f50d5a40ac24186f7043e0eac7808aa6875709340258bd085eb004439687150e5e3b045728acd161e2d5c55987ed0a5e2cc20f0c0110e5a0bd438a84830e5e3b040f0929b20f60a3a0f0c0110e5a052417a8b0b0e2a3b04397848310522c344ac85ef075639940f043ab961a2c4458786ad158627dc57888210fda274c4eb8b09193a35ac4538dc71de6092c19a833314890bd6241814900221c5417a83ab16821fb483d8b2d196a2cf21d5c2f5098a0524008871510521fb483d8ee307562d347078b2e898b03dc0a480110e2a1cbc7608b5715f62cfc7eb88e113a6308483d8b4a85eb120c0a480110e2a1cbc37b8ec100820db43f68ee32536195417a436d967e2b245a08ae1064a09341b6835a8907052424187ed1979121659f853f1641120e13f814900221cb439780590e2a1bdc7608829090616c43f6846913ba15140208b3f16162b245708b410af21a32241c82900221cb438a8ec10dee1cbc13f814907de1fb4234cb3116122b1c5998af51ea60db49618ade87df1f9c3f1854516162b24557852316810eae206817e80831fb4020436d91c62f0c45d88df12ee1ab4126925f043e437c2348fe483c32c3c56d8ac316220c9410f824d06b6367c46f40418292004439687150e5e3b04020827f205607845878b0916162c442dd85450d5a410a0f0c04104fe052400887150e5e3b0441481e115f62cc459f8b571fae23944808cd1102218a45a541e1808209fc00887150e5e078457a8adf158e26cc59941e1808209fc81580110e2a05243978ec1105207845738afd168216f42a2839b11a223a447f889f06fa4d6414b88110eb617b497a41e19d8200443978149008209fc0f0843d0d5a497c5648abf04b3151412c41e1930631ac0f0854515c2112c57b41e193122404677404180221c540a4872d0e5e1bdc7608cbd00822c6c5908b07158a2c8ca5f824d087a31fc4a94041905220442f680110e5a052465e804102421c543978ec103c228ec4fb8b0f15b62c245618a7716220c9493c86ad187a103c10f8f791f720d0c1f780d1116e356a0f0c829102217b4008872d0e2a1cbc37b8ec103c2282c5278a8b15ca0a1c5668b3116ae4b3421e894f12a6255c4778c0118d632e45e188e701b243447bc8f4f01f1078641481e11022) (ReplayFast.packedGroup 6 0x28dc03685370b622b644858b05149a1f0c74a4a4d95b22c144f98a73146e2be43f68af51d3619345ee490b8b6203341b58ca70c3e162413693b303e20f1c05582d90dae0a5402990ac902f2c1441a8ecf1f0114de236806c8a0314dc04b850124ad102657986750fda0dac57a921903e506ce27c82e510d1064e4f9853f0bde157440681930ab2135453982cf10ba249444985d107d229343af8b011606154429f85ef0aba27cc5398011160a1fac40b8af1081206cc3f6923e836717bc29f894f193a2704482896d1c5620342e9867d059e02cc0d99306902f19d429f8011160a118c57c85f30f6e27cc53987eb15fa205c4a08c011c7623fc4b589c51c56174433d880d099613a416791f8902f0044396881715711486208890b0a412ae657d8b050a7e2be42f991dc902f0044582853f15f217cc2ac88170aa2118c3db89f314e63bc4203892f0eca3ffc3bd885d11262494526890512d627447a4900a949b14fc2e985d109e6058404184a4925f2bcc2fc853f0f6e27144df89c91c76327447f8dc7102e15641ff840d081e2bc452285d30ba202cc0c38a4d15f2239c33d816109d214844978898949b1fb47188e0315e929163f6865515e9284e3f68af4941308d43174a0195ee19048d849cd9802002c40b49bd80222c024d9c8b304ad26962d5856f203e03924bec4650ab10bd67e38f7681ab035417a49598ede48d24abcc4d19fd20062bb8800929700a45ca433d8c9a487a175c0fb05d505f6356833c81d70c94820408f81d6023a0b6c16d011d05ce0b9808e81c3038404740e581ca023a071c0e3011d05e60bc808e818b031404740af815e023a00fc01f02f9007600e817c92532aac5578a111579247656485f91589239e2f78a4c91cb027455c4881959254545a0485b997a2d24a288abd22b22cea13fc27f1645214650b8a5b152e2dc404e8aeb15722694593481596661c045634801a99216046778a008e7318ac6da473595f22ac44de8b2e8d2f2cec599885115e91a2611882108d074c9c59146618fda15ee04e857486db2d9c6118d6f06d915d66468b4488c327346af416f82de023a10dcc9701ce0d420e1c4170e69034e1a1855f17b6086a04ec7eb013a01b45a28b2701a62c545b18fe102a719543449122813b02740e18b45015616c43f58b6302a62bac0e18b450a5e2a5c52d8a1708c22dc441a888b100e09341b58ad288c316c40e18b45019a027406987eb026a187c230452f952e296c50b90ed01963a6c5b8882b1a25070e0a98aeb064a1fac5b18a9714b6285c0e1852f16a21fb459b85450caa208442d89d315a623846f9831516e114be0698b150fd62d8c6d18cd11fc1070e0a987eb15d60c945b187ed166e151432a912310b6274456987291dd62d6a066c0ef0c4215ba04ec5b103862dc42c48b4502a62bac0668ad301a6016433083250fd602742978575100e1ce429186db03e2204a2bac82b16a2191c42d409d819a054c57587eb013a237c6358574813b2b4c04e8b628aeb070c5b8815315d6033456983250b6215c40658341068650e4109821f16022d6c29188010db914be8bc90d683870334569815315d62a5c52d8a17038617b423441c382a62bac2d88a9714b6285c3e18574819b054c57585b101a62c543f58b630ad615c42f680cb019a2d6c3f6852f03862dc2297cb37087a18a42c49365168a15148aa41c38d2e054e2d880f10ae2034c08f815301e20da42d89215220214bc119808f0832259c03b41538b62007400f866128fe475411b84e316fd047e078836900b2054c08f87ed13ba109488092fb06a5047e49483690b6236ac0e18661261e047a202d06713a5049e19286ad0dfa3e3a069c1270e66014c749836b0fd622045a280d30d82101479d87ed15d62c9c59b83251029034e4408b45024e014c2bd87eb16c62d6c35680d30d062bac3f68b3723c6195419694611f0228e41cc8a81257a1f0613387c08d07034c2bd8127076233ac64589cb0196214c34181d707b922060938e930af620242dc87eb152e296c50b806d110220d2069c1271d2615ec40485b90fd62a5c52d8a17106a034c5a2806d11034dd487687c315d5034e2bd85ed0fd62d8c5ad86ad0b722a5c52d8a170bf22c9c3f68b370a8a475406944f78d5a093440689c5139635ac429877b1afa31f41ee83db09ee078c84f412795a61fac5b1824d110215ec54b8a5b142e049c393888b15d6398c23a488b99aa468a093c57b10122b4c3f58b63049a220454b8a5b142e2d6c35686fd152a1e6c3ce87bd15d60da4472888b168a231c97c88e71ce224741cc8351069e38cc071920f024e24ae04a81ca923b17e429f9461101a196c4e2838710d9239e704910091cb285c52d8a970af62b4c5ad88090f7a2bac3f58b63152a1e7437e824d0b72201c41a87ed166e231c5a2937500d9231e356912323c6274c197833111c235ac1b0931918f91ef619287bc910315ec58083a10fd604843f68b3712ba4614440488ba78e01b2440cb0115a62d8c54b8a5b12ba0cb4126951111be23843cd879d11d623e41bf8cf307b9216e6ba8b628f0335bc5da457b9fc22dc423187eb16c604842bb804715d615ec9ce885b1d261e041268aeb064a0d6c46f8907135a1ab45b48de116b5216e3f5804715d615ec2bb939d16c62a5c52d8a1710564d947b88821064a)) (q (ReplayFast.packedGroup 6 0x2ecc1cc93d90dfa17b427b4959901226f44b99387143a273c0c787651526295c0f48f2f0b7228e4396935918ee4bf40368e3d0a7e2bfc73f83690fda201c986882f224625649ec4a1d90124e1c3f68809270e28e451b882f143928de4049387147207a4797812112e61fb45098a1da61a39cc9ec4a138e5a14cc2d987e1100e281691983d6899f0d942674a01901615620f4c809270e07a474849f9842e09ca4a3d2390ab20cbc1988947107632e44fc41e988c626f44b99359101210f45008e3d140a274c6b5925f18be1a349ec8e7303d2273c8a5818e940b25cc0368c7510424f6432090350c2a4baa500c9bd087a25cc9ac8a0118be497c5e189d52245280650093d90a8a26f421e8a3901f6273c7298d06940326f421e864d1e0e28724f9c44d082a29224e6c5ff1d6d26f64b993f481770c9461e80ba92e720243f5938692930c4c1f0492f8ef21dac5ac491f996602a437a46ef8fb23b543da46078a1a1f5a0c7c1211516282c5278a390f6e202437780fb06d64f640c792fd00da4d1c71e860718411bbe62f8809270e2d5c377824d06d239fc5458a0b149e222a433c5f913991bbe9c18b5718be20241269387031e4bf40368e3d0bf24d645458a0b149e2d646808ce113a627441da87ed11c235ac67686ef2619063e51c85b10fd6063c41780fb100e1bdc9df418f8fda4c3451c87eb27062d5c0908b590eda282c52793d9269234ac4e989d713b223846b58dc710a6247c1758f2f087a0cf4632810d04aa219c0c7842a923f4c345ab8a8b1416293c5ac8c5f049a3194222844306b6477c1b08331107a04344208b8519da0c1c8a349099eae011a433ca8b1416293c4e785ed268e16c42b791d501963a6c73f4817865e362a3e1c71717191a6633d867d09a23422321cc950f3645d2204c65b10410e8e36b8d17047208c439c419387320f7a067c6531291011e3f5804681170404067855f011604b208cc65d18a5011e023811915e601b457b84090e4e064c2fc85ef160a2be441587d283270e8c02384090e4e2bf43c5940115fa0e8c0c98aa7023201b457b8af315b2284c6788ba70871064e0c9811900da291457b419387461edc0c98ac115fa0934380878b10420114a8943a3823201b457b8af313e629cc51b8b010022291458285f9074604844108607939a27421d1c11915e62a9c1d1806d15ee004458285f9148a1a621d1c11900da2bdc5798011160a17e402384090fda2bd46a583a315b114662f78dee88132bc408c806d15ee2bcc57e87ed02a62bd208cc1191582102457e8519008d102657e811915821024580824115b110262048ad9008e2bf408c8ac10a331fb479d8af515e2047c31c8aa6881300445828afd02322b0412689f314e628dc4454119942610241b3902b15b20dac5538afd0a322c043c581188a332a9c4f98a73146e00443ea8b048813011c57e8f3b15e210243f68af50a3220bc57c8e73196a2a9c2a287c315ed146602387ed15ea3cec5788afd1602146457c8a4d154e1e2c40f888313a514660c986068813011c39488070fda16a42d88af50c0e2be2127c6431aba3342023c7ed15ea093c0088b05008e27cc5398a3708122be42d4882f0a321cbc07d8807154e0d9c3ea8ad88a33093c2048af9105e011c2d487ed00222c1457e8ac1049a205c3968519100e274c88c88e115b20da4724481795fa2bec02385a90fda2bd43568af1087a497c4c4890122722bdc87690350c2a4c2228cc24f08122be441780470fda2bd44109123140110263f68afb049e011c28c8af1102e2b0420487ed23062bd2204cafd049a1bf457a864d13e629cc4708d6b049610248ef810d02162a7463e48178e5a19d457a820b0c0f39cc55345198fda2bd43268afd15f61ab44f98a730df610f4710860715fa093c0088b0515f61bec3f68af50d5a32a43ce864d1c4227cc5398a3712da274c71585191d663cb2204cafd049a27a4410424f95fa2c047c0878b160a093c57b80471a2620ac57c8afd12121f0c3f68e7d154d093e7c08b05049e2be495d8046849f191c57e8b010f1620744e98c9d11c2093c55387ed1cde2bd2127cb0115fa3e04582878b08122422023cafd00da2bdc0238afb15e62a9c40b853f0d5a27cc5398a37049e219c0088b050bf224bc7ff877b0ef2218441f838713a63d24410881f0cb6305a433cf811a622c12127cafd0a7e1ab45398a3715b240ac12780d7114e227c3f485fb13a625044688d831542208407f85c510cd093e1278ad8902f2be42f786470d31093e815824e8d33247c57c40478fda2bd457e8afb15e601b457b869915e216e432a853f0d5a20845d48ad906d2205c582801108122814023481795f627cc5398f8112b21cb457c882f100d1a6632a86ad0df62ec470b85f90f1626f4582419388122c145268af90f862bdc1b586471842205c4e989d10b6238ec4e0890503262bca204ca4d15f21f0c57b8afd002230844e98c9d0d321fb457a8cd115e23cec72884088d332bf43e18af7149a2be40088c2113a635ac580878b15f637e463c843104861fb4526836b15fa25cc02985b90e66124c34c8099063d29363e18af715fa03ec580878b149a2c144158df3103e1fb4749872913a635ac4b94a4d901203ec5828b0113e629cc51b8f810f16207c3f684ab13a62bd456c88e10a8a0c523e1c9f314e6) (ReplayFast.packedGroup 6 0x9ee5938b25158a34f418889d910a6071a0f0c2b100ce3b8c39382930af2118c04e882113b2214c0f0852704f62b1418881c684f702742f78ac9168609ec5704527813a2d3c565859f163d0786033872705260ac42bc8ee31042276442989d1120a274c47088d5013a0c84231852703c22d3c565859f84f62b8a2bcc6d713721b546de875a8a4f02742dc82b100ce3b8c14987271042274c4e889d713b238ec46a88e1193a35ac4828dc710a6078424887eb0c0112466a483ff0cf6167c7db41e1997a29ec59289fb147e2b1456e8b1b163a0c948d19023062217447bc8249228e0782245cee3197a01542458b3d163e2ac45978ae323322e9c678448b903a2e9c40e89d313ae32746e38e250cfa19ec2bf8513086212441ff85591c29019e393882b00cd0a4e39380f70526122c09a42938e4e1b5c07b872721d6142414981831ca2118c10980f7008e34c43f68575197a3b8c2bc873513a6275c4ec8bfb111a238464e8dc710a632847e489df0a4e17bc0e383111591149e7718f270cfa38940f28c050c9e2aba284c6d7117e1b546bb8421082e026453480728a0b03c48808571083e471227bc36900da25540788cb122011386270848e892708bc03b43d78ade15ac07792a886931b6c20e808e85fb497c4db898280e71d5c3ad85090979019e09f80730a5a1fac03391b71a62312c023902b1f3e0e0ca8b40678b661fac03985270a5a201c09f806700da3cec81a8e95082a032ca8382fd1452120c04e876f1516293c5058e9a85fb2ffc1a4834b011e01dc0a288cd1e164cf417e8e8a828b34a43d94067827e1fb43f5806711ca2b4c5b18b45166e041c891824d13d1019e09f85b30fda1fac0398527100e05143c2832114721e2c753875516822ccc5678d7722461b54249911900ce47420a2c7eb00e6144c0a28ac916820c4438090b2828b1fb43f580730a260f5c56b8b6716760c44380814487af04fc2d987ed0fd601cc293852d100e0f5c241836900ce13dc65e850525f21a5c36a91c5117635dc5408d8e8a0b04fc32a919913a632741b487ed0d8a011c8e285050dae1b5411882390696105c03b816d252e1f3ca2980c88a0b25946a88e6c89ef04fc2d98f3b17fe4be44b280770caa46642a2810713a6379c64e832d0b0e011c21884931aee51ac0c743d7827e1fb41eb8f3b25f2466488c8f4687af13dc8cc83b122320f5a27bc3250f010c0e2fc830287af2b1c48e83038caa10aa0a2c4f70f8901ce2d98807027e01cc0a286a10d520c0c24b849507ee1fac30387ed0a0a14341eb8eb1013a19cc3148c4b199d19ce40a8190828b16cc403867300aa019c0a286ab0fd604fc3da91b712f7011c1c184828f6b04fc04e85b303221ed42838d37102b1d5445d47b5832217b4320882113a22704a65880d11760e645408ebd004519ce2d9867280e716cc403813f00e6125c02a8067028a1aac35485ed0c5a19043f5819128c20ec4241407380e616cc40384e326461a847ee81450ce73b84303c5b30fd61fb48e9413f8e5a20bc2998ea9102a16cc396882f100e14cc09f8a230d4205140f58ee112f6008a09fc13f0e5a20bc29980110fd601b431e8071174504fe40a85b30e5a20bc40385330c0e15c409f90fa8c0f20bc39687ed0fd620542d988070a66105420f86071d0e04fc0a28e9525be1aa43da8099012a19ca3dac7d71a6e12f43f087b505a21d6a303c60721252056299882f0e5a16cc02a87eb0fda0f5a3c0cb1b13fe2cb453f8a43158e17e468d44f595ce2b7c5708abf0f02448a147c4f50aa20a3c40a809d09ea154414787eb00da131240ac2b1169113d604e8f3b1d450a3e04e828f0ebe13d4147853f06422bbc192881f13a226b43f58e1e89eb0a3c04e87eb09561d7c140428f813a0c845b685f919c20ec457487eb095622ea13dc269026a09ec59e853f0fd60a3c5a6427b84d204d427a864704f63b244a044f584d21fac27a427b8d820c8429f86470bde1fac3f6881d13a627444708d6b120a24542e985d10936128413d8601902a44c213dc27b1a92313478f80b90c01293607b804688b3026422c4a498a7e26b2522d079184129064e08a108d17396c5f58e3686431fac34541bf91ca2d145a88b3715d60c846e64105820a06fa51cd15316cd28de5298a8f141e1ef250ec7a10ead27e607380c8939f273c3e785e50bd2141c01149cf82ee2efa297c40910d2457c5f44137856214bc472813716a114be2d4852e937b0d4c11c8c4306a125ce21c8d6d18f123fe72583c311fd25662b98425287923fe725823906aa392c11c85690db51cfe6498e4b0c3e08e439f86da89072b9c55f8aeb0e02120a46cc6fd049a092c46348bb8d1644744e9875f11c235ac5b093fb15a1120e2418ae68f1f1e3c520458d87421ab436f832d049a467423588df11c60fbc47588bb165a2c2453f8a43155a1de41bf854b0a9a012c0ad89f885372cd452189ff14fe2b7c2c680d7073633a446888d911d223fc6068d6306fa15742af85c50b960a6c1508c30802717e4009492f8d6a11aa27bcdad233107a641785a9100d063e404938712b225cc50e89cf031e1d945498a5703d23cbc63b8a3909ee39fc3de8c5f0fda0baa27bc809270e25644de8973143a273c0c787651526295c0f48f2f0b7228e43968c77125e03c41b487ed100e0bac1a8882f18be))) (q (q (ReplayFast.packedGroup 6 0x9d437e8a8b1e9a084c126826e84eb22e403c807b00ba01f402d805f0c022a64051809f04e918f620a856a8a130ec453740518dae014487586d5117e142426d94151c9650f2028c0510de1184e3d0831d8eae1f6451382ef0639183e16a862e8c0f20ac40946018fd62a6a2e2ca472332290a2cfd49726e10096012867c8af715ec2ff85fd10c915ee40683b50ef22192293c07724ea318a236c171139d104636a86d7084a08ac11a873900ed0f261b580f12202475423682278ae2259c74c40cd802211b406680e5079201dc18d8226817f270402483a7101a135c65d82cd0056167c20888eb064e297c9bb93a903f6062c432884710ba265c4af857b120e17247d380bf04d2149a2bdc2cd0d8e1d2c3be40bf9976270416683a7101a135c208802b10ca231443088ab108e22644758327044a1d941bf80bf02c602042bd459f93821edc1d3880d11d632ec10a859f03164ea22cfc02b13821dbc1d3880d09ae1ddc20888eb064e2194456822503f60df22bdc5cd26ed15e659085f9167d15d63568b3089c3297c50d8b8683fb0b3497881fc898f032c2b7444b976a09345e2404991d627041938ceb26ee4ea414b84e10aea1b040c7844b143a0124591806d0d5a131c58e404991d627042ba86c1031e15e41938c690c824ea40aa8ceb0bda442c2e19377052e138450e818b09ae41642088c6b12ee0e9c19b83750fda20844ec88530af616a42d685b10ce201249d081b10df61ab4642890710ba02fca33457b9d2e15ba2bcc327138233ac4759377052e13842ba86c1031e17b463583a70eae1d6c3d18d771dd1112e63589c1074e0c9c2a8917b19d228442258a1d00d9112e63589c1074e20242258b3d01f624a22bac4e10f6e270467588eb2752062c26b832720b2104463583a710122fcc5f1834110ca084c4cb877d0e82063c7dd85750aa2154c03693e30d0515d64e084e10f6e0c9c475905919d6135c20893a9031631ac5f98865132e1df45f193770e9622b40fd822504d201944b08527938233ac47593a90316135c1938061120e19d42e4860e89c3270467588eb2752062c26b9377064e41642088c6b074e0d0401480b310ca217445688c5112613842ba876f128607ec29382248aeb2c9c67488e48a4f33ac0c5833706ea09a4a43875f2112173447a80810f262fec0b185c5104513864e08ceb09ae23ac9d4818b064e416420883a718d64ddc1a0802910ca22b442e80cb0bda309c5f181fb042a08940fe876f14b6256c59b4411882229ec54d80a3014227041d38ceb07be17b447a8bfb09c2032c67d44e1984e29fc63a9123150e3a5454144c78b92241a224c76f152d10464e084111b7d07f636381fc882317e403d807900b623ac63583a7064e0d049bb93a901a2154c0b189071132230c53c407180ea01c431e43eb87d617447db84c7151a13c420889110891015e397846d00ae215a262c1790729123e6c2802288ab145c322867a801b1694247849708aa0032245c597261e39542b88a2d00aa023c03b844d09c10fa61f484a485030a040264489a0da19c42f144858c92239a23fc6b30666227a23dc8130fa61b6c40883390e56335a23ac84710c2226442083e922b90db630a8c9e85630084039429385b606a403b4281845608d403b816f26c1076e3d2875705524cb2069c7ed0562076c7718daf00ce0a4c38d904725f20a04a8380d31ce6518406580ad07320da41a842938562076c7718daf00ce39b482392f9104239cc4e989d7015a38ec64e8dc70b7212420edc7eb03b50a3e4fa8ab31aa22cc20edc67500ce118c0368e6d03b60a04147881d13a627444ea8d6b138224144d18293143e298c54f8ad716be2d245b38b9f13c20c4412587c50ee21dcc275851f126224cc434883f0bf605644b142939ffe1dd43b78a8b167e2d5c5668a0b091212142fc87010eee1f1475685d0851f2dd451c42818fda01b42bd41db80ce39b403681db14b6285c54b8ad316b623945a28b7116c61dec32d86590bf21de4125886904f62172125c24b0f3a388a13dc1df076a1b620edc06703b63d2c033878b0ede2b34380824d103e544c4e987e51ad647b20edc0672a0d04064fa865508f5034e7718d431b7636bc65e89d31c761574730406782021c9c15880d300ce1c9c19087eb04f6076c140410185621fb40804281850222ec5a2427b850222ec59341db850214fc2fc8e0c8203076c1908067020209ec5a48b3b1d422af213dc1010aea076c13d84c50caa4aba13dc1db020220844e98c9d0aea1d7c5928ab71aa22cd20edc7eb03b507867628b1a83b71c9c36b86d5047208c40f0842100ee105c9ab81db238a05b41c841db8202019c39386d503c201b402a804703b60db43ab87850a1a140ca7284950b6611fa0f0c06d1aee54820edc04700da0a5c1b683a103b625745938b451482237a0edc3a128e62b3c48e878b29c904060338727051e04043f5806d0dae1b54210841708ea01cc45f8a69013235da080c7eb00ce0a3c393806d01a71b5c36a89b90842105c03940678fda1c9c14982b10af20c8403386c108c632f477181e10916076c5438a0714962cf45658b1f15622cbc5718bc92332235c2fb85fb13a6040471d88d5193a034c3098c4083b72024360827b0bde2a0c5238ac9165a280c5a28b4315c22abc91089d31c76076c6208c551681) (ReplayFast.packedGroup 6 0x35dc3ad45098c2a00d2237c011105e1a942f682870fda12d4238878508dd12d602d800313fe2b7c5638469167511c602d800315b62c644fb846915850a1e02d800315ca0a1c5058acd1a362d7a237c1d108d72b9c5678a3716cd0746711914a839b1fc42db805903d6190433381d303a207340a5898f008e209c4e988d511c235ac87b85bb1bb616f48a58fd6880b07ac41785b702a21014403444983d620bc2db83691d620544202c7c903a21aa2036c06d16b909be0c78c3680db2d94356806d16c9051e93a8a8524ed01fe93a910480db2c0c2358ad4807f0cb4581403d96062d945ae86ad25c900ee1248255159d00e61be838503124112003c6690cd6008a001ca5f00061fac529400394be000c3f68a42800b2ff411a8e4a8007297c01f803d00da291c2a2803b0caa161c4a98bc318ca32744e9894f120a270403f8007000a000c4ed8039149636ec52d801114c617cc2e885d3028e20343bd87790312003a0a3c06d148e151401d803f0caa161c64e89d312a62f0c01c8a4b1b76296c0088a63007a31944a789051382276c1374039807e01b45238545007619542c38c9d13a615dc2e2803f007a01b45238545007619542c389531786319452b8039028e15dc36f87850f16296c417821d149e1bec37e8a3b145e16cc29980fb0793201c50287de843b20bc6a087d70a5635dc3aa403980da291c2a28147007a00e401d89db007e297c10e8a630caa161c4a789531382241465c8bc318fa1bac3768a4f0d6a1e1436a83ff0f16296c1378a4b105e1f5c289853308e228ea137c05b0be620342e885d3059e132c0c491aa843b297c10e801114b601b452385450aee00ec01f882b1dc6101421c421d80da291c2a28147007a00ec01f87d3149e1ab487f406d94be1b7c01e8039007e01b410e85a9206a18541ff826f14b61e2c1e486ed13122fbc09e8a630ede293c8138bf4827b20ac09e43c98df21bfc5279027147509be0368e95019618540088a6304de53745198915184a3872137c06d1d2a032c01e8039007600fc5159163025a1f9c7218888849f20bc03686151d2a16a42998a2303463f7210eca4b0d0a292c326803b007e16120a3c6df007a00ec01f86f714be09bc5278c7d1312240410e8a3f049e291c0a39035149619342c2424f807e00f437b826f149e31f44c489010076093a137ca5f0dee00f401f87210e4e296c1378a4b1e5224645ef8c290dd61f8c867426f94be1c8452d86f7007a00ec01f878b0dda2624480821d147e5014523824f8a8a19542c3421d8aee277a0b9c32f0f7d04a60b780c8814b0adc157817302d212c403b40a3968a00445a340a19b5e3b8c41089d313ae32746e38fb71c49027e023881f13a62744470804928a101f66558b3a80f724b42524079a45e1d5202fc4ab096901763058eee804f016c013803910bd016e02e805b00be01e403d807d04de29ac54d8601043a2a7c1278a8300da14242d4809f14ee1ccc85e83c90891027e1278a83153618040368509206a0ffc74a80cb01461a8453f807900f6017403e805b00be2a6404f80a1014a10f423789231122041c094450981461a843788a7e87932a6c1378a6b03d20d9c29c424f81461a846388a7e8147087454f807900f6017403e805b00be180454c86a114fe2a6c1378a6b14ce028c53d806d150617e432a824f150e03ec54b876f0f162a2c21584ab0a11093e3508a7f1536180453380a300da2a0c32a8a7b043a2a7c2fc807900f6017403e805b00be2a641378a6b014202946a2824f12da29dc71d8c9d0e6616e402989e31af23eda051c537153616c41378a6b043a028c3718a97105e0f2429cc53914dd028e29b8a9b0b6209bc535836b100e330c37b80a3152d14de3008a9b04de29ac541853714de16c429cc21d153e0ec405085390e371a5436c4539843a2a7c1d8903b18da387210ec601153609bc535821d0a722a0c09a861f0e36299c29b8ca70b62242c955826d07ae512c072471b8d4229fc54d853915060874689882b0de339cc54346e38d4229fc03c807b00ba01f402d805f0c022a641e980a314ee1bdc37c8b7b151514e610e8a9b00222a5c03c807b00ba01f402d805f0c022a6405186f90dfe2a2c79d8a7681471a8453f807900f6017403e805b00be180454c80a3014a37fa10eca9b0dc629bc10e8d31150d087653d86a114fe14e454d860100da2a0c2f7821c8a732a6c300806d150629ec0508539150e17bc6e546e3953618040368a8314f6004454b807900f6017403e805b00be2a643508a7f04de29ac05283370dc6035c533853906d62a1c3268d450a3225b453b8c9d1fbe07ca371ca9b0c0201b454186a1197a29ec0088a9714fe02943718539150e17bc49f8d448a732a6c300806d150629ec3508a7f00f201ec02e807d00b6017c54c826f1056054c29c46e3953618040368a830d4229fc03c807b00ba01f402d805f1532027c050813111122fec21c46a18fda2a6a224c44918691a5e47f8573084a3d541aa467399661b8c011464f82da01da324c5ab25be03bc6b2464584461b4213ac0f1242a08cc96f426f953609bc54b807900f6017403e805b00be180454c87010146029413a89a10f161f1213ac26f152e01e403d805d00fa016c02f860115321c0413a426f982a01e403d805d00fa016c02f86011532028c04f88f91172)) (q (ReplayFast.packedGroup 6 0x1fac01a9035013e069c08d90aa813f1fb43f58035206a1424a67909300aa3a1c856906d1b4a1d5202bc7ed0fd600d402b8f3b0b5a027c05580f509ee26c408e8135026e17b42b5856f082a03cc0478077055a08b40ed9354826f1fac3f6805701ea00d479d84f70b5a027c05589b1023a363409b8b2f16662cc45568ac7211e052454a41378fd61fb402b80f5006a3cec27b85ad013e02ac4d8811d1b1a04dc5588ab3156a2a8c3268a9529d605263c28589008d04de08387eb0fda00d402b8f3b01ea13dc2d6809f015626c408e8d8d1ce62d345a58acb250e2a541b0878511be16244e08df4826b411c29c92f8823b1fb43f5803500ae16b404f80ab01ea26c43998367100e20d408e8dc325161cdc31f949104660f3416a83530f9a2e642b4848c823b1fb43f5803500ae16b439980f506ce201c04f80ab136220d42b5856f082a03cc0478077055a091c466949f008e1e141218f5a81eb016c3f687eb006a015c2d680ab013e3cec07a811d0022187c1368135019640aca42890b277212e483089d313b2179446a88e110a61904338835d06b64e840cd8df7036253143e5411d81ea1fb43f5803500ae3cec08e9047106a4be47498538823b1fac3f6803500ae3cec07a811d0e66082c6c6800300b61fb409b8a07165e1f54558413780b6000c1d885ad1e7615443f687eb026e27fc5568e9b03ca1c6a09bc05b00060c9463a8e7313a627444f38ab3156a235447089c10ef21dec18a8eb91052217208ec73315be2b8c8e8820b1ce62a9207ac7ed0fd600d402b8f3b01ea17b430f8287023a541c8e8876f026d04763f687eb006a03d4945809f0c3e3d5c02382af1b8617b4928875b17422e643c28da51c6a177c13281c907320afc99e80c901ca33846c640f58fda1fac01a80570b5a02ac79d856f019603d408e81352772120c02387eb13a6274446a88e10b7a3f5c0938148826b1fb43f5803502f611ba08ec05b00064be482391d12a0e1934700884f1d3503d63f687eb006a015c2d6856f013e3cec0088f57008e16246d2817724aa263a055c61d18c5027e3f687eb006a015c79d818f00ae027c39681350fda1fac01a85ad1e762d9c9b48b5f27e620744e880ab15de049c56b820b1b1902ae27b8d8c813f1fac3f68135006a015c79d8d2c80af0a0404f80570fda1fac01a804d042608e405586d50e421fe49d78571064a032c8d688d1068502ae108828100ae013411a805905b608bc16982d7047201d404f87ed0fd600d4055841d0aca15a414583950192011c146947d0fee117c53080f50239117e3f692290d3d0a361c193ae85171fb43f5803500ae1074140804d046a08bc11c8179121108461408057009a08bc16b8239046a027c3f687eb006a08440559321083a03140bc856f008e40ac3fa8cdb2a310a0604f80570fda1fac01a928b0502013410880ab2642109420e80770f5e05bc0b8856f0456011c81587f509025462140c7ed0fd600d494587ed0fd600d40268231042202ac990841d02de345a108d0e70da9027e02b87ed0fd600d4026809f2516097c4478489096601dc10880f3046204a40b78d5326c108463f687eb006a015c04f928b111e1224259825f009a0a0403b823b1212518c0b88e3f0515027e02b804d046a08e4169822f05b62e64262890880af1fb43f5803509ea16142c887a308be027c03a853500ae1224a35875b2636011c45f90c505aa0b4410880591eae27741aa8d7f1376023a108c72f0fc21fdc146405789ea16142c88da50f0a11b43f687eb0ea6015c0bb8397072a074c1cc85e50bda33845b38b3b26d22d7c58c881d019b35b48a540578b0a16443a990ad097613d43d1809f00ea14d43d2878508da1fb43f58035008e207c4e889c108c215ac2b885ed00ae3d5c06694cb0c95015e3f687eb006a023c116821104ca0d9c02b44618fea1fe43fe87e106360b5c16c834f1ead027e27a85850b2236943c2846d0fda1fac01a928b20da12cc856875308c201dc4f28f1701de4cdc320809f10422b7c56d8ae706ae274a2c8c5850eaa161427a8591265a1fb43f5803520aa42b451687f50ff21f5a2c8c7550eae415416887dd0fe61f6a2c4c7ed0fd600d47a0925113da4cb40b885e9139e06a4230458588da1fb43f5818f16ce2d7c58c8b6d0b221bec34045379ce62aa21abcd6b193a0d5c8a58ab289eb11b4696846d0fd6411c3f692f9071200d429b84f50b6214e673980ac8a6f19343f585ed1042274c4eb8c9d1b8e35ec5b1835711c913d63f687eb006a15ac85590ad29a911b63f687eb006a004409a861f1a261fd42c490ad2a11005e00b85ad07863d547258c62802f16b400b417b878205ec236446f924201da230c5730ade16b48564281850208d41158d530bc201dc07480c888970b6c71a44498fda1fac03987570a1236942cf870f08c1046e3f5811b1b491016855925124ea3fe20e6c7211a2d069e07d813e809340ac02381a7157e012491641a7857a543c573408d95ae2d9c2028b1880e320bc39080710d3a069c7548cfd00ed01c641787211452046c0088d3700460bec36a86d7039a01c40468cd6839b084c2f684710fda1e1493a82db1c6a40ac02381cd15ae2d9c202c5910e06112a0e6cb8309e9046e2db8059105e1fb40088785012e046c0f58449080a1fec0e686a50a1211bc7a686d51372) (ReplayFast.packedGroup 6 0x200c3f6812316622acc31c8b0e824709343f58015027e04e4417805b100600d41af8173161627dc091435f8fd6005409f8139105e016c4018011006a1fb459d8a952a6a1e14202858d008d05ce356824d07de10f492f8983131225dc4808c851a0e2abc091c24b0dc5016e01a8015002216a43f687eb00b617b409180fb034e0a1c25a813908e211ac0b98ae113de2afc125824d0dc505ce21e86ad006a05cc564835f032315145d441738d5a049c8cd4123802a00443f687eb0246283c5b38b3315ce19a455a4123802a016c2f6812300221fac0b986ad2956282c5af8669156505ce02d85ed002a00d43f687eb002205cc5708c71154905ce192817323c628c20b9ce2702e5048e00887ed16762b7c556811f1c4e0ec409186d880b7005401a85a90fda1fac2b5856f07fe032c008811f00b601f432a8a030d0a2b8208fc9ff16761a1456f405b8022047c0b988211c02274c4e88ae115ce27bca558ae512f2238464e89c10a8a1dec2c3805b115a0d8437092430da105ce5b38b5f16922bbc3568545064a410c682411f820e213c008882113a635ac056868515c22b9ca558aa523c603ec0d38fa0815b2d9c5af8b4915de1ab42a29478802b16a401a87ed0fd6005495d92f9020220844e889c1015a47440c883251c0217b4427856f019619ac0b940ada5761fb401a8015020220844e98c9d11c24be408f8a511cde02b208fc3fb25761fac3f68035002a040441089d11382274c47092f90bda49d42b4811f015a5334023857b0c7e541a08fc5a904ea0da408f8505250515ee01a945d0b16063c9ab8d7728d50fee95d87eb0fda00d400a8101104227444e089d311c24be42d48ff90ae217b493a819101e202b4a6680470c7e0ee4a83818f07a70abc1c1ca81039506468e8832519d605ce5b38b5f16921ab48f14015a57600543948410802b3cec3f687eb0f7200545998b37158e1e2c343403b93a61f944c240159e761fac3dc80350b5215ec2c7848303220fec0b9809d0f16207c4e988e11ad639ec8d1803b049a27ac00a859082e73cec3f587b9006a1fb41e9838302e5163e01a85a917fe26f46b2807525b608e420e91c7069e023c02382d50d120cb40398243064254422bdc5a90ff634642bd4383849a0e0a2bdc7fb0fee1fac01a848314520644192809d07f61e2c40f89d311aa2fcc3c583251102544400a91e287f72b3c5a0911922450f4e5638ac9159e2b4c1e98ac287070fbc32a9299168a2abc683878b1b3105ce79d82690fda1fac0b9878b142e2cdc4728b1522c24d6c083804b070626f4444858e82e709341fd881c8203040497c4003800605ca02dc05b0af5138602d84e083fb016c0fe474980b646aa23ac00300b611d239dc00300b6219a39cc00300b6343234cc00300b61a6239bc05b11b114be001805b0a5d1cd600189468e37000c02d878e8367016c00181b28de3016c00187bc8dd7000c02d888a8a9f016c001854e88d3000c02d84688dc7016c46346c980b630ca354c00300b61d22352c05b175d1a8602d89388877000c02d843a8027000c02d80128d3b000c02d894a8017016c001800a8d1b000c02d91128d0b000c02d8e9a8cd7000c02d8d808cd3016c00187d48c9b016c0018b9c8c97000c02d8cf28c23016c80c46018006016c663426180b609822f0c05b19d9171602d8a208b7b000c02d913e8b5b000c4a6459f80063c6a095c05b000604aa2ccc05b18051646001805b0d910e1e00183868b13016c0018afe862b000c02d83148b0b000c02d8ce68a73000c02d8c088a13016c30844f78006016c6ea44f58006016c39d44c580b6000c439448d80b6000ca14401580b60052244c00300b63cca240c05b00064002237c003226511b6001805b22bd1186001805b2595055e02d800302ad117e02d928c8893000c7ce43a380062e4a1c1c05b0006445a10bc00300b6085a1b6c05b15390d4e0018ffc85eb000c7d342bf80b63eaa146c0031f310a2e02d800305e90a0602d80031fcd09be02d8f9684db000c02d8eb484bf000c422424f8006210a117c00310790846001805b1bd9082e001884083b7000c41d41c98006016c5c2419d8006016c436419b80b6000c434417b8006016c42441498006016c43140878006016c043413d80b6211a09bc05b10c9019602d8064826b016c430411d80b620fa08dc05b10b903d60018f1e8157000c41c409f8006016c672405780b62f2a026c05b171100d63f687eb006a015c81a8509009a4c842d48e95027a5014055868d013e04fc85681390bc6190413740ab833a407c6b2870f0189027e2cc804d8fda1fac01a80571d2a032c09e809f009a03d408d91d1064a02ac0238f230736425a08dc3670fda1fac01a85a917fe027c28494cf1d2a04f412f9509011e12cc11492bd238e05141e640f580ae027c3f587ed0a12533c01a85a91d2a03d45ff825f2a12023c2598077045a051446640f5809a015c04f87eb027a47441c1804701571fac3f68509299e00d41b68023056a027c74a813d04be54246f58a810eae12cc4c78293028a0312026c057013e1fac3f68509299e00d481a8e95280a1094208804d074626e414987570f662a044bd409f8fda1fac01a85a9206a142404f9405203e10947a68411074626e4224409f8fda1fac01a85a9013e03ec39781e9049e0d9c4e1409f8fda))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20bc396813f06ce201a039c6ad143e01f459d8cbd16e23474a82926d1c22478c4e989d1088611141988979120a0e8c354884b0ba1016e02480450042005401a87ed0fd6016c0398b3b10b602b40d389d31a3901ce02d8049008a00842d980350fda1fac2fc80730f0a1e2c330882f0e5a14cc0d383c880e733841d8807323a1016e0248045004200543f687eb00b601ce41781a71425016e39387ed0fd62144033878b103e274c4e88c9d1382016c192902b15be2bbc32a8a11248235441cc86d7154a2a04115836b00a6099c18f405b90a21e2c40f89d910a627444e988e111aa019c39387ed006a32f43f588a7135a359c35c805b0daa1b5c2108417046a08ac057807300ee431404d818304fa514418794c50eea02360ed811a80b72db459a90f315d1012601087ed006a005465e8011105634c402d80490e4e1f4a02dcb3711ca2bac32a93c4809334c4415804500421fb401a8015197a1fac3c5881f13a623548db860720560d641cc88a71d261ab4178404580421fb401a80150fd6011455a81a7013a01244158e9300ce2d5c0e68d3115cd01263f587ed166600d45a08b23008a2ad404e8b670ede43cc5ab8ae70956019a022c7ed006a1fac5a08c71166500863f680350fd600840b980210fda00d400a8cbd0fd6012402d824d008a2c245858aa90caa28646b0880080b71fb401a8122808b1fb400a8035197a0084024805b0e0602344ff8b2d155a012c06a8045166e004459d85f901f62cc4356840d0ef61cd4092c779023503ee3f68035165a004459d85f9002a32f4390920b103e1e1410e951c811b43f40a98aae80b72b145558b1b21fa2c1a024c0210fda00d400a8049011a016c58e8e851315016e01a805b0fda00d400a80fb066e476c5d6885b023f0e6430340fb820e09a43f68035197a31c45018b3f16162b8435686fb087a0d9c092939f1a0e43fc023894f04a603dc8e28977180227045a484c322862f641668610811b12ac0248021002a00d43f6808d10b603ec08f8aa521e62aba08fc10723b6262c57040fb93f62aac3348adc811b12ac02480210fda00d400a8cbd0fd600444158da9102624f41cc808d03c24972046cebf175a016e55781531551012613480210fda00d400a8cbd165a2c6c5568b0900922cc42558adf01ae047c6d4893d0536011a024cb2d163627fc65e840d0d5a1bec0248011167617e42c485590ef24d042d1877b1c760cbc4e28fff0c2101263568b2d163627fc65e8b370f16207c4e989d112f238ec6b588a700de4c743548c7880431fb401a8015197a008407d809d011a1e2c02d881f13a6012497c8b3110561ab445391b716f101263f6805b004203ec04e808d0f1600d440f89d311c227fc00a8cbd0fd61ca42558df315be0c54024405b804203ec04e808d0f161fb401a8015197a1fac09c89fb163a2c1c8cc86ff087a274c3408e5911c22c9402d893d0956012418a8adc8273008407d809d011a1e2c3f68035002a32f43f58139161619548cc89d103d21ca42558df315b643cc02441e987122c3c3568ba91e2a293456d41398042023421e80fb013a1bfc3c587ed006a005465e8f71103e054c72c89d314061182046c02101f602741b587ed006a005465e87eb16662d045888b230612262c89180fd021a274c4ec8e3b10a602345ab8729095637cc57390f316cd02365918b41141e16dc2068d490abe1a0c2fb85fb0196181c2c2814d07323aaa010c5b70242005401a87ed0fd600841b481390f6e00444178807009202345078b3316822c8c89180f98e762742046c7eb0fda00d400880490fda00d4091824d0e421bdc65e808d0f3a1e6c07c89ff165a2c6c5848b310d5a1dec3bc81e918fa10dc11d840913a627444bc89c100de2f647ff8216847706740e48003023a229c4e28ffe83d3260c5e189c113aa3ffc204815081f31fb401a81230dee1c84046879b0f3a093465e87eb01f2280c59f8b0b163a1ab43bd843d21fe0bf4086860d0c1605460cd811a81f31c8489189d312f223846b58cad176a1cdc3f280f8811b207c4e988e11ad605449cc808c82a32b1c54a8b30827302743dc8139008b1e2c0a88ac7049a544c022881e82a302343c5824d1cae4a6441289d311c235ac9fd413980b22ccc5a08ba5159e0c444c5882101fa27640a8885303ae0f82010c015006a1fb43f58021013a120c09c8b3316822c8c56790f3042a2d9c6d48046839b32f45078ba51646193456741398482048e563808d95922b0c0a98ac480e32d5c566824115c900863f68035002a32f43f58011004204e4024807102461ab40468adb13ee1622046c08d15be2b840a98adc824715e4143408d864a32f4356889f12ea32142c4407188d62d5a02dd1e302a63a92024cb6716762d2458c81531655008639086d70e4220bc00a86d500920b5c5d1823b0a6200842134049905e1c8466e89b9002200543f687eb0daa1f642138785004208ec225902b0092023200ac0350fd616a400a882f00b63cec3908123039a03ec32486d50dae1c3c20e82d701ca1f64038856e839b048c00a805b0e4220bc2d484111451048e02d80150b522ffc0e6405b802a20bc01a87ed0fd6016c401812302e72ccc5a08c711569048e00a805b02461cbc1b381e882470054417805b100600d43f68123158e2b246388aa28247005409f882f00b6) (ReplayFast.packedGroup 6 0x2d342a28031008a016c57140318fda00d400a8ee30022005c41089d1120a27044e98c9d11c2012459e85450fd62d34503800b1b5e18d45e683151bea20342e985d10b722b8c1cc815509320da471983910f9e0e541a8834f07aa0b4c10680e328be01dc209847d07f9005e00580490fda1fac63a89d313a232746b589c10062011403385f319d6005c4f78ae719a22b6c79d82eb15ca1cdc55f4067808a002c2d8803514062b8467586950d09011600585b10022005401a80668063012463a89d11382274c71d800b002a004401a87ed1dc636bca75880d19d60e641d983b500622b8458e83690aaa0d42018c015002200d44e889c11b5e20341cc80470fda32f448289d31c76002c0908ee30ba617440aa84cb07221f3c1ea81b10062058444b889910fa04f406d802d0ab500c601a87ed197a274c64e89d100921fac198810b120e22140228b228017012400a8011006a1fb47718d8d00e632f46d78071155e2aac55889e718ea01a405089d10062002a039c073002a1fb40088d8d009200d477187eb155e2ad455889e70a8a31d42f98cb513a214dc4e089051e76174c2e8896515661264356877b0eca478ca75880d11e61de419883b50eaa046c6d2889303620582039c049002a00d4038cc711ce62cf2024c015002200d43f68ee31d0220844eb8dc71c4a1fb40088b3b006a00547408ee3104227444e08ceb15be0484024902d00cf440c078822714a101263f68011167600d400a8e811dc620844e889c119d62b7c1b4890513a638ec59687eb197a2c6c61f880d0ba61744023839902aa12641c887cf072a0d441a7935707aa032c169820d039e071469f85610a223a241ff95211a82483a022c545006a1fb400a8ee31842274c4708c9d013500c648289c11b5e1d7c40685d30ba21ddc3ba818907da13c4032807a802f00540088aef0fd62b9c57191d1200a2bac6958d9113a22b6c79d872701122b72008c017065a011c07b83250fda2b7c00a8ae3006a2b843f58011200a3b8c40e89d3193a373455280310fce33bc56d85b913ae371c71d84830e66011456e85ef0921011600b832d008e03dc19287ed006a0054771803115c62b7c3f387eb00224014575881d13a632746778adb09061ccc5708dcd154a014c1b585b91e761a7c572809512e6090c18f401780221fb401a80151dc61fac41089d31c76238464e8017197a229c02280730b02213c024810704fe2a9435c85c480933b8c41089d311c2327465e8e3b00e6160442780fd114e275c6e3809d009252fc5e6857f00ce17bc6a3845515b6274c71d895701e9019e5a08cef1615012604e804900ce120c03886ad039901ce7718b2f165a2ccc58d8b3715be43742f78d0504822ab411f80fd158e01261b581f2808b00443f68035002a3b8c3f580f7009201cc5978b2d163601142f78e51047d01ce0088015006a19843f68cbd1dc61fac41089d71b8e274448289d3193a01cc5078b4d16822c8c44285ef02fe042c6a383ea80e7004407b8049002a00d433087ed197a3b8c3f5882113ae371c4e98c9d11c238ec35c86b70d5a01cc2558e51185632d42dd4073969636cc5908a0b167e146444291a11a92042c2cf4049808e1fb401a8cbd002a3b8c3f5882113a63274470807d1f921b1435684ab051d005e3f68035002a3b8c3f5882113a6238402480f700e601f400b8e8d165d01f664c8b32802f274c64e801111c203dc02387ed00e622744ec88531ad6005401a8ee3002e1e2c03e86ff014642ec556881907322512051c9d71b8e274c2f688ff06ae3744556407d8a6e2c22039ca512582440a00bc011002a1fb400b404980221fb401a80151dc61fac41089d910a6274448289d311aa202402488a700e627fc5978b2d16662b7c6b386b90d5a0b2402f812b099617c42e840738fda00d400a8ee30fd620844e98049114e15444ec885311c223544e881bf00e6281c5a68ae31b82028c8178241021621e416480ab1b420d0c1d780dc80e7229c64e80150fda00d4771807d00e6213c7004073914e327447088d5002a1fb401a8ee30fd601cc0518b4123463414101810b03b60fc475740a3993a238435c86b703b6042c04dc3630b0d01f63f68035002a3b8c3f594ab15ce3cec6778ada80e740bc2a8890506b60d74101810d021621e4164805f023603741a08343073601cc5a085f120e217440b083f3049e2262039cbb50155012641089d910a6275c6e389d311c223544e8804900e615142a48547167a280c5a08b45234634142cc878b04a615f4164805f0a2e076c08d9173099213ea039c9ff165e2cb45998b371ace15348d18d050f16094c16481db049e221c02f811b0a3617c496b8a5d03ba043a02fc3af0e39012656f854515c101162ba8b3280432f7c5c89398802b1fb401a8015197a0084022804913f6017c595805b15ba01f406984ab1cd9017e00a803500921fb40f08045004200444158d31164e2b741208e01158a3a4c7424049808a008401a87ed00922cb402f882b014601cc570824115923a4c557811f175901ce698805f806a280c02280210fda005465e8b4900b62b8403e8b4500be034a02dc48111c20c52024c0450042005401a87ed0fd6012402d807d01a612ac03992f90202198421c85f90ede274c9b99461193a34b41cc828f257a2a0402987c080e701cc5af407d8b66)) (q (ReplayFast.packedGroup 6 0x52d22adc00b2541155600594128a93002c9a545378016338a1b9c00b06e514d60058ad48a3f002c5a9451b8016286a269c00b106d11ae0058b6a86df002c1b7440d80162dba1ecc00b10650bae0058b728573002c58b428b801616fa142c00b1671091e0058b2883eb002c57641d380162aea094c00b0fe1045e005873c8223002c5ae40b380162dda006c00b09a62d4c5b98b290c0620cc00686410c8e0c8405987851b4a30b40bb85eb0bca3384259875305723d7c29d40b3801620cc5a98b731652134c00686470642194c32886410c06286c0fa89c5137e272c71d88d511c223a442981d3160630b41d08247022e05542f585e5022212cc15c81f700ee060c05981c905d200fc1be40b3912a0d4c0b180b30ab9045e005929c8223002c5818b73187617ac60d85e509660ae403b80e70252045c01183d10221091e0058b7316060e845a9864705162bb20e9c24714ca2ef414281d3057211ac1c841d3977a0a1415c846b03a5091e175824705720a142f584b3286e47140e942859c7205e20e9cc3b0f9e306c0e9802283eb002c5a98647064219045b98b290c0630fc3728046801b20840058b290c0653ac023851114361d043db89d313a2275c0fa89791c7622e44e08dc7064233ac4068d570cfa19ec57683b31576075c28984d1048e04743a4840d10b224cc36086cf07fe1b2c67c83d9147a3e442d2800d15aa1f8407182851d95134e0058b5316e62ca430187b716724d4c28884d30c065182269c00b0c06286c1d988211c9e274c4eb8e3b1b8e278c269867b08ca13ac20945198ba2175c0dd92108a230ed40f18da68a0b480c4a4406d801601b2230c46102c1140e24c85d4880b101498a45018e62014c2da91d284b3002c59c8b1715da09645ae44fd80164e1a26fc00b1469133e195844a814b02943ab40e181c20322264c17b1339074e0e981cf0bd6504406444c78016286c5818b6b02be056c2254405a61e138c2029215222a471494044b79c7620642f68d48896b0ef439f423f801620c411f44b1865a43c2256c00b1a722ce214cc489002f005c2f885d4840f0cb472e837d040e082c2448299033912ae3bc877b13a627441378c9d11d6062c48d8cee8937431c4a24495841a3312248c3250b59120e43d810e88730c944108e01175235cc4e989d1109e080c46a89050ba6174405c81b907e6082c44b82670872058223ec50f0a061a8a238c755170212c4516807688d706b41e744619126046a22bc32702ba23c2023c0471605112e250849b01190c7e725831e838327cc0728043171603240e08692888b41a433e811b032a10e61d78340882704748fb43678eae37943aa9055263d09fe1b6832b06cd02d605a827e882316bc846440d980215642b1854301b621fc167813c87b33fb4012804f07b209da202c0f127dd0ff6195820a87f71d8408d40a5814a1d520c0c633030105fe0bf8231190e50f21a6d1c5084a1b6c1a6857287e316546b243ef86aa0d4411b918e863f18f418f43eba4a249d21e4c6cd0a9d0e8e31e80ac87130c641b5c7d90d221f6a088c32d0742391c76f837d048604421b4c3b10dd60c9445743678a92241a1b1c0bf2459029615a82af014a008c25684b70c9d0d863bc811c86bf189c99c856a86b330e40564261a1b6066c13040ed8b5e03b45d9424987360c9c47c88f711aa23ac1a0837d1ac60ba40dd80b3030e09221abc8c906250c860058b46863f15ac2b7841f01d201da18ac0e502010c3e34b85670db50bfe7d493d085fb3eec386823910350be65248b2885ef09541ad42f1826a07e48bb42ed80162d92175c24717790b2e95582b19032282436b429b86560582147c4c70d090a1e2048f49033509fe058835c84fb1d5c90d87dc84c7098c13282ff14c9099e059818702c109260b18895039107d630189d313a2275c71d8dc717ce19f40f2873a8347068c0fa423f93fa137c280412d86ba2374096423b93a224144e98e3b0bf615740c385d2842f085c0f342278f260924a88421d88da046a10bc1491149083e8c2905a840b147c032893a83e7076c35241e985ee083a0f0c04b1f1907361fc86d4838b034406c808c837f13f43d841ab84be26ca0d3c4571cd506261698e4a830318c4725861f25560604165417f8c62392c30f82ad056103b6029836501da133a0b9c4530a5212520a6c19b0d4904fe937881e807700ec40f413993721ffa095c24d0dd5048e0d583c506a1047e100820505d904060f59229029503ee15081da81ef249408d40058e560012069c0f11c96203c06940d5849a0272069c365262102b6047856e815318c420f9448814f2d4c32086471a762d1a051c0f1225102865d1947d1c2614d204ecd711841026e62c87da8127192c1ee408981e64b6c03b407d83e21b6a03dc39f00e701944cc4069864201a2038d1c50f9d01a60498b6a80cf332c4e9404981ea2082022c03f113d00d608b80c880631db43b5811a802f17642ea84490bea04d200ac02301520be4344401183c60774a33811a80171fac3f68035002a3b8c00880490016005c5b38b55169231d42a28cb513a6275c58c8e3b193a371c2dc80311b5e2cac0538cb71a66124407e81d701961fec0a640318022005c3f58b67002a2d5402480351692151465a8b1918ea274c0228f3b0159005e0248015006a1fac00b8a07167a) (ReplayFast.packedGroup 6 0x34044ec88530732147c14d82990ad60f042cd8378878311ac1768d0113b2214c28f8285019a0ae42d78378818f187c40c83990d82147c063829b053215ac20185e502aa1fbc1428c7513a2276447588530ace03c41e044038732147c3208507080619c42cd849b03a5100e06583990a3e18641428c7513a6276446a8853078203c40f043c187320de64a281d28537178ca3b832085333bb45fb94d10bc9031e30f8819073215cc2b780a9014e011a054ceed09b642b483f85e5287a3b6c0cf8d54814f187c19080a702aa4a5441040838c3e20641cc86c10a3e11ac64992ab0782020c0e980a9050a16940c482b9019a0a642b9856f215a10642f18321220e142c0bb8179018e15e438c825b02e90a6606581fb98ae07866a781f4819b11ac176800b019a11720c4c5af18c502a630f86af0d82147c28d859b0b7215ac15c90ad0bc6029c25d861900460b7c3f782ed1cf21bec4ec8e2110a60ddc1ee40838a3e048430f894511ea2fec4108641014e179426d90a6802f1b0427e824708d61da43b3851f0c8e02a40f08083104a275c6e380170312355c16f80230c8e209412389d910a6274c46a804708d61abc0e9800119260ef46928e4b05a624aa0c4c51f0c8e20944ec885313ae371c4e988d5008e1abc04081d3048e4d5c0008c93077a34940c491ce8003191c28d81f51752000402f8449026902066ab851e802f191c41289d1131a24144e9804708d6146c2f685f5192604f409a81f5113217d435780170b8e3f4c26788a6802f02043a8829d0892005c14d88a68107078436084fd048e02a4023851f0c8e11ac3b487670d5e146c14c849f103a274c4e888d5131a1d4404185ed0bea20646498137073207d446282a3065207ec19f408388d6191c40e89d1120a127c04180470a3617442ea83790a9a078c230437988d6127c323881d25ae274428a8905131a0ae42e885d50ea215140aa8297050a16e495583948533078414c437783c607740a842998d8213f428f864708d61da43b3851b053231cc34c42998c8e146c2f685f5103204741cc81c903ba47ca0f0c6c109fa147c323846b0ed21d9c28d87970f321d140f082990baa17b42fa8821103204744ec83990392214c77242998a3e191c4828ef483c311ac3a287990f2e1b0427e82470152011c3b487670eba147c323851b1042274c4e889d713b2223446a89051b8e214c0f08c930bda1a620f0c6470a3607d402f8299026e04740f28945119e07241f0839903720c4c40c81e10bda13d214cc6470002017c08e81350392112477290a50ba102a628f890d06ea147c32386c109fa11ac3b487670d5e146c47589050bb202a43a685cf098e17b42e5881907320e02054c51f0c8e146c23587670ed2176441289d3131a241447583750d8213f426686af0ea2198414f82a10bda17d414c8017103204741f2815d06f20ddc0e4864f0806139c7aa82b9098202a22ecc90511d6191c3cb87990e8e1d1432b85f5023a07240ae85d90fce0e12263c5d3098e3d0a2e7c7e70b9e0e12330c7510ba20a842a582988caf1e5c3cc87450baa05740ad815088672414475907302b6246a201c7670ed204d408e86af06fa0dfc3a6829f0542057424484490392100c21988748c9f011c3b487670d5e147c28d81f5064e027c32788eb06fa358c3a385c91e85193e486851e813f027c4b589d1104a1e5c3cc8698813f0c9c475890506fa358c04f82a10a961222263c0470666131a250c9050c9e12842e8464f920a241c4b1833309111336235840d0eba04421f4c4cd03ba19e433b81c90ba2249c1f44251888e244c48b822f04a205ea325c235173514664828817135a0cc422585188c7f17e429f83aa8c7b14fc8878a108c770c9ca34463783da182c35146358c0e2042000c329000114663f385188a231824288410583b20412052ca650149170e2e1863a8bd3170c31b401d8b86007200fc5c3003d12f62e184bc8983170c26043218bd20c822f1c5e3064117962f283208c4b525c190417982f20c820b7c16f0641176e2ed83208c3b187419046218c420c82311c6250641177e2ef832082d705ac19045dd8bba0c820b8c171064105de0bb83208c3f187c19044af895e0c8230dc6230641186633783208c2f199c19046158cca0c82308c6630641182e30d83208c0f186419045f18c2e0c822f5c615064112e625c8320897719b419044b389760c8223ac4b3064100a601484748bcf1be4469400180021a82279c5f909e5175e2f98e8e847714fc11d41058cae0412045c5430115149e2d38526873b1c941ce45c591fe2562290c4cd0a41071601481c4805b00b434645bf8b6a33da0fec0750d4d05ce38b8172805700ac0fe45bb8f4e1f0a0e1c711038516e63188f7a88f30fdc23c45b78bce0c822d9c5eb06410306206851f05da030415c45b1a056011c28f81f510420e6c7008d7313a2276447588530ace0df402f83db01720b0c0ff82e081c3010c07045ad84a60bd22d4c39b27e1002e005903085ff002c17f43ef80160fba17cc00b05f116960059352814f002c05345a380164e12022c00b008900fe005803e89c3002c270403d801600f22cfc00b20f916460058c2c8b1f002c382458d801633e22c0c00b190115f600593d08af7002ca6c457980164e2229dc00b0a7515d6005933e8acf002ca0745638016))) (q (q (ReplayFast.packedGroup 6 0xf72098c1e511f223d44468bfb02620de40ca8879025d0a4600b81110052048c00e81d302ce147c23584b505d60f6426f880b285a0bb46f8823d9f763044386823c81af0e641d8881905d502a61d683af00e5029e26184d109ae132c3b582eb2556206430f86470cfe41342e8401d8052074c28f81e5002e11ac12380a703ea035c054801d09a2135c26a8c9a81530b341678c8f07c5007605487b70a3e266c28d80730c0a0072054c51f13360bac20685490ec61d842f6801c814f091c3f2846b0152137c20684d305d61d8c3b080a68153005c0888029048e059c28f81d303ca1f9c14e823901521c3436a83ff05220bac1ec860317461564289884c85231f9c28f8403052217b4649803e85230a442ac40a98f6e00a412381d302ce14d428f81e50fce005c235851b05da34bc68082cf13a627444eb89d91c7627046e388531b620f84183834b015201ca1a5c603091a355a14ec017022200a40e981670a6a147c0f287e708d63eec176829d0e460ae40258d2f1a020e644e991eb06a90a76176824703a6079436e83ff053a0bac6978d01073236dc4e9429d8c060a742ac42bf97f634020b3c0170222059c26f8ca50245059e00b811105d6059c0918247002e0bac3f3811108d64c5c11b82ed007e324c63d85ed0196157414ecba71a01059e01f84b5024500a60148247002e0444235803f064a0cbc19881f5014603c425a82eb09be1db43b58de505720f6414e930f02cd0a7621291650da608f611c80a082cf147c28d82850b4a31d428889d3026a3274829820a81ef329429a4029802e147c235851b02ce03dc17580290bda135c30288110fde134c17687b7057e01ca014c01701ee059c088846b053a00a411e834a87cf1fbc176434b8ec610343f3855907fe374c17682bf9a0210b44ec429d8fce11ac26a8559047b25045fd87ef1a020bb2014c2eb0fca147c00e81f500521edc26980a7983e029c02340298fce146c3c180731326265c4ca81e306f224dc4e989d71c76371c2ac80250802000a00ec2eb0fce147c28d832706520cac01487b7003a01cc4e98e3b236900a6023851f081a134c2a491571026274c4e892ab1c762414014861a81ef059c00b851f08d620243b6876b0c0608f41ba80f7065633ac4df8bfb003903de28f8603022211ac0fa87ef05da002c07b8ce10a6a0e6466040f7865e093407b8d00847b1644104c7ef001500a68da855d005215620b3c167064a07d400b82850a3e460c17585a5050a1f9c28f803f192608242f6896e841332742bf84eb1c76324c60f85ed09a615644be87b717b614820d7c4d109ae13544f8917283331d8c1fd41678b4a0a1428f846b0a361d7c3b6876b0a22019409e8135127621fc19286030a22048428d83310006036c69988ef180210d421f896b28dd048e19281f481ef1f9c4e989d11c7635ac4e0855d0ab2319440683e70d39007e3f386471d3e207200bc209064a005a00ec3370a36207c7598c5b10420de4091879906ee191c08d8895057e106406c83af02ce066447b401788d61d9c3b486c109fa005c07b8209008e1d740fa8c93003e007463d80cb192617b43f3851f035e274c6808c7504670bb4117c7ef0509048e40f87990439007602381f5077a11ac357834b012a0d4c00e81a102aa17b428f812300ee186c32391bb1841048e2c5823307aa0b7c091401d83420074116861b00ed048e198832f0a6a068410985ed0d82154428f851b047a01d42f4817907ca000c1178935026a08740f189d313ae25e46e38fa30049007e07b80470d8213f464985ed077a005c1048551069e0d44091809506a61d3c14e80770c36007c00e80e286a70e543e78494853b0cc41978351069e147c28d82d3045a072c07182df07ca08bc8fa821d9d66316c0e44095812a12544954209802e126c10e800b05da03dc23587690ece147c1048651104e274c4e888e1131a0d6c28f86510a82150c00582ed08d6146c12982f50416046c460860520122f4c27481e325ad08262a085430d5e11743b4851f0a360824329882713a2263414e82530416170214ec51f0ca635c4413420988ba146c22f93ff0a7a15043b386af18ca295437d86cd088e244c48b892706a605ec251829d17a608244c8449b843a0bb423586af1df111864e98d0088bb147c323853f1e89087600b846b0ed21d9c357851f0a361fbc14285a50a7a229c4b689d31cb6467c10e881c883307d428d881f18b60de43cc83772782046a1bcceb308da207a07bc01708d61da43b380f706f10e9628d81c909c2047410c83a481ef147c32886530c8e03ec23586af0a36100c176800b1a02274c4e888a71fb623ac4c6854301ee0a7c15084e081ef0df4681839f01ed100e3f785a486f311ac36084fd002e03ec1bc43c18c3212ec01143858b5220821bcc7690ece1abc1bc82a125ca002428f851b0a7e20844e889d711d6371c1be8385073220642f680110cf90de61bc87970f321d1c972851b0a86150417a820b0236055c1cf948a86f3147c28d8f43104e0bd44eb811b1b8e467a07dc375007d02a6302890e814f0c9c0fa87e70a3e146c4098f55102217b430d8647184212844e840839cf227447a1843311d63e242a6811b01f60df200bc6c109fa091c23584cd0ed21d9c00b861f10320e640418047018e0de42b9856f0152029a1bcc46b05da) (ReplayFast.packedGroup 6 0xffc20187ef00e70a1429e8d4901322502033c51f0a36180c17580fb11d61fbc4e88c750509012602481f500220014123851f00e6019c2f6860319260baa039c53d045d019e00b81110022019c38686d507fe0014123801d08d615644a087ef0b4a0262033c04903ea137c17584d3183d01260338011000a005c0888095008e012426f840d00d20bac2a4807309a601ea039c5ed066e147c32380730e223dd415c40738dae1b544dc878d09c6203c2f481a107290126008801708d6007400280670a6a1fbc123851f050a169429e81af0132250446891b500921edc28d86031ef201ca04ccbfb113e1d0c40e409580c2019e00b811100221c4c03384df05d61b54269878c8093147c28d82850b4a0122033c7b70022005c088931703ea09a4002801d0fde091c28f851b050a169429e8f3518ea03d40d78ba913a6180c054802b1995018e38987a904ba0c6437a87db08f21b52008c005048e007400b81110a3e11ac28d82ed0016025404c801100ce018c17583d909be1db43b586030e4a04c416f83190fc2027c28983990856203432889c906ee3722098c51f048e002c23582ed00ce044404c806305d604c4392860307b21bbc18d82bb26c6072a098c111025f1c9465f409f8e4a1bbc3ec830105f60e3a031c6b500f6134c3928cbf00c619041e08e79063227444c6809f025e188c30d880f00ee08d41538b9a825f206419092ab093213643a887db052e0c041cb409f8bba155c0bc40638e4a32fc031817102f2073436a839d09c6178a031c7250bca16cc311861b039a12fca6b81bf00ed004600b801d000a025404c800b05da091c235804704d21ad4088851f0a36027c40f880913a627444ec8fdb114e23ac4c6806f10a603ec008839907360b3c1cf8819102607d4311861b09a608dc03b87b7173601cc14b8fc2802339741be8063053e0b1c1508761041600440ab86510a2e4b5a031c54306fa0dfc14f82c705420bd410588c91326225c189878307be018c0ee816281f720242f684d70c0a204440c84d307321edc1be82c700e5027e17586030b21026623582ed08ba091a04ac00b05da0074041c2bd0a6901ee40888130c364aaa033c2850b4a4e02014cd7b057100963898ec2800b005c235801d004a00a403382ed001634044ec885313ae27444c6890511d6274c47081d305d6044428f851b00f6011c7a98535014607d422d91a31a0a017c1cd82f724063f2c05c825307b60df43a680051022134c3db8de500e60c4c15c84d1119210ec0cd865109f5001635a851b0bda187c00286470ba20ae404182110876134427d407b8d6a0bac088851f0a3612d429181f509a6017c9018bb50f6e01cc29a84c31f864aac14b88190c96392a033c02903a600941758017022211ac6f880670a46134c7dd8c110e1a4aac36a8819083a392c3f782d705a6072c04a838f09fe026448f406780f607d46f8851f0a36011c1cd80670bda392c318861f0c660b04323809f0ec21034386839d0daa01642b4856506de4482033c04700f607d41cd851f102220642698e4d1f76084c149886b050a019c63a40a78572147c28d828520a63e14244407b81e21712014c02505d6005c088801d0a3e11ac090807b03ea12d4961804709a600a4176931718221c347aa86d51a2e10741b9821a805307946978d01073e275c0148dc71b6101ee28f812f128a00941758131008e11ac00b811100f603ec28f81e50a3602a406b84d1014e187c2a28647050a082496b412f88d6005c088802505d601ec07d851f03ca146c47d8dc7025e36c4054412f83ca04ba098c46b0a3e07941cd812f9eca34bc11940fb8a3e07943db84d30a46011c83b839b11f634bc6e382ed1ba237c415c407b804a0bac2f68549002e0074012807b03ea135c28f81e505d6044428d87b7015203ec03982cd258e0f8a07dc5ed0a3e0794235818b103203ec9558c11025d03ee0fa804720ee23dc475856680f7135c17581110a3e12d402392c309a600a40c5819720c900a63db851b00520b3c03940298a361edc0398945058e418a012c0170222007428f846b0a36202426f876d0ed60f64012880b0c1204d443e807b03ca03ec0fa8029025d03ee28f81e508d603ec19f82131f7604be69782ec81f731ac47b894480f7154423581110a36074c03d81f501f60bb435a8d0113a6229c5f0868481f7379440483d90aa2146c608870d1f761b54a3e841d05ae028411580af01ba1a12012c46b0ed61db426f80170222154400e851b004a074c03d81f50a7633ac4e289bf11aa2fec07d85350e4a34041768c111f760e7436a82130456060c20e8345015e420409a40fb8a3611a203dcde5057220241ec846b014600a429a82ed00161c0c705402590120f6423584df002e04442a8851f0a360794012833700520bb403d83b5025e03ec07b412f9bca0ae207dc76d0ed604d443e804b025e0afc444407b90120f6401482ed285a147a014cdf1262e08f2012c1e50a761b6200ec01708d600a40e981670a6a0074091807b066e154428f81e50fce044428d80fb008e12d405382eb0ebe1db436c83b5026a046c032887d06f224ec4e989d7111a371c097804b004901ee0918337003a154401481d302ce14d400b81110a3e11ac28d84d70522011c03d88f502622fec0258d01057237c4176407b83ca0f8c95f905100f6)) (q (ReplayFast.packedGroup 6 0x18341cb85e50062317445e82df0545037e23584db08360c840bc82310d12325c7dd82430dee0bb40058a8880cf471429882970716005426d8320802b11ac6e984e505da002c24c86b5085e3402001c005009200ac03982eb09be13f42358029048e146c06f860d0bc2005414b80671ba60bb400586b527c6340400189d107ca263407f875109320c82033c46b002a03ec07f87cf07224d5c62e806681ff0e340b8817902ee08c470382791d160aac4a8834f283a04ec03b85250c2a1a8a07dc51b07ca0fe41fb8003194a0c849f181e902ee0bb43868174802b146c1c7892b072a4d5c00a817907ca000c9f182ed0e1a374c1fb891e81bf0014024802b00e60bac26f84fd01ce037c1c7892b072a4d5c00a80f782e205e403b84af0a62106c27240df81ce0014024802b00e60bac26f84fd052e037c7dd8dd3041a0d4c0b88e5f02f1037e01582eb08d600a4123851b01bd039e0028049005601cc17584df09fa11ac01482470a3602b411c82dd1f760a5c06fc2ed00161ad49f18d0119c20cbc19889d313a20ed471d898d006215843a8892503b612746fd40738c0e324a015c0490052091c002867508d6146c29f807305d6037c266840d22ae274c71d802b03ea324c2f6862f0c5a08e45e091648057455c4ec88530a7e274440b89d311c223543b08763064a468c68289071f123ee40e28199023a0d0c0ed88a3005609ac08480ff1b71037e024807305d64a6c00240ad85a20c5c0e540738052091c2fc846b09be063c29f804906ea146c039800b0e8a374c1ff80ad00623ffc1da89c50db238ec0c68560815b1e64236852f0cb63a0a039c5f90eda14fc28d807319c2207c17683b513a627446e980311c762384482881707fe224c2b080b508964572039c76d0a36338440f83b513a200c44498518809300fc0238029048e11ac28d804903ea0e6c039840d0ec61d8403491572a22274c46a8fdb1f8e02a627685bc80e701240fa804708d601cc27e82eb0d8202fc47b89d1013f0bac28d84811a0223541b44073800a20b40398634812b184404c4073808e01240fa839b007e00a4123846b0a3614fc04a807305da1ad417c804508ae18ec4538c6f1306234406c88ed04aa094c6d0837d04260b343a3809f0ece1b340e2811b0dce11040cd409f98260442039c09504d200a4123853f008e01240fa839b007e11ac28d86df013e3c4c3bf88a718de274446888ed1b420df416682c50ece01ca04fc047009207d41cd803f08d6167c3a58fbb06fa084c66588ec812b00a4123853f008e01240fa839b007e11ac29a8095125e0bb47dd82131b4223444748cdf0efd025629a82470a7e011c1cd81110b3e1e52024c005009213f483d84cc80e70dfc1be815d02b61d1c14f811b104e19640cd4049808e11ac02480951f7601cc07b409982aa179204ac047007e00a412380050cea11ac26f840d05d61d8c3b0915713a627444ec88e11fb623ac4298095262e0bb435a82f90af6181c30888191fd6179204ac047007e146c29a831123be0252024c047007e00a412380050cea11ac28d82370a6a012420687630ec20c4403491572a22274c4ec824511c23f6c429809586ba0f6c8a383e10d92046c45181db01fe06d2024c2370a6a011c235804900e70bb42be88e108c1012611b82310472011c01f8029048e001433a846b0a360bf4175876d0ed60e8404a804905723aec03b818301ce047445187ef050a14f403980fd020e06d406486d90bf205ba024c46b0052091c023803f046e08e400282fd012a0bac1d0876b0eda14d4118851b0092038c117853d00e603f406481551cba23b44758e3b11c23f6c47b91df228a180204ac2eb1ba614d428d83e508361fbc03b8285030614f40188073021604340ed846d048a5442039d05b096223843a18ccc8093118c6e983ff000a08dc17e82eb0a6a08e40238029048e11ac28d81d3009601241f2841b0fde01dc14281830a7a041c045803109621af40ed404985fa074c6e9803f084e4d1400880cb025a041c1174029800a11ac28d855100520ae4024807323160bac04a8337013230443868fbb262e4c1468b90eb046214d40478183015e01fc1f792df0bc20a148e281d310fa041c01f804b01be04b204cc09500e6012401482b9000a0bb404c803f194a14d404f8239046249d4a6e81d30c720a142ca901f0159027e652855b07720eec6444099812a0124039802905da0ae465285350e060934176846b00162f1a04ac46b000a0124039918b05d607d429d83250eda1b0428d86eb0d0a153c240821303f223847dd82ed1a5e2ed40c6822511561782039c049000a11ac26f840d05d618a48ab89d311c201cc2b58425287a012426f82eb000a18a4235840d22ae274c46a88e100e615ac21289d910a6274447587610ec61b040fa91a321aa032c40c81f50a360e6495583dd07b6159c1a38311030a0bc2039c6290b2a16ac14281d3299a40bc0238c9303e9019e5fb85b6809301240024029800a00a4024c4fd23161332014c0051bca137c53a82ea803b0e6c0234017a61e10742cd930f23aa138c2e19435034208c4070401186a20d5411b8372800b005c00e846b000a091c0088049008e019c0888095081a100c3f7851f050a01cc29e809907fe25a479c8028812b005c00e846b000a091c0088049008e019c088870d0daa) (ReplayFast.packedGroup 6 0x2be7c78d970a6a084c5cd400183ea30844ec885300be0c944e988d50592146c2a88001023614dc237925114ca11c40574189803a147c05381f50572074c0f286470a3630841928e0102062f544e989d713b20eb446a88e11b8e214c6c9844507c23a740cd4143803a031c053861f01ca18641e080030c3e148c15a84d3047a050623a92ac81cb08342f285e30b3607da063c0c703220634053801d01ca07d41428111008e1694193839b1042478c4e88de3039903960c880a70312031e063861f0322063400e80a71022206407283c71aaa0b5416d822b0ae615ac145814102861d5c3e382951eae011a063c191031a007415c82850222147c06380cc8323063411982451c960abc30f801d014e07d414281110b4a07340c842458466187c00e80a703ea0a142cf85a5032108ce0c6801d014e000c40c8399255607bc2d28233019615cc856948104b20bb2119c01d0a3e029c0ffc1e11cd223420f7c475064206be0d781771b4906a638c825b0de9063600e81a90bda06320d4c01d0a91063615c840d0a3e16946c4418983ea0a14023859f064e478a072c1a9033e02562b990ad0641007600180a703ea025400e86291356039406580ef008e2064293839b05aa07843ab8e0511a103960c492ac812b0074053862903ea000c0c6804701ca0a144358f6901de20641e38e4d05aa08ac2288757185e1d6c3c284bd012a116a072c0a703ea0074001818d008e07bc053862910323934228839b064a16ac4d582090196039415687570f0a508440f41ef83ea011c1cd83250b5618a44d5856b019642b41a0829b248e23420c6c5ab0c520f5c0c6828510d63da438a80e503fe10a20c6c5ab014e18a438a85230b5618a41eb81f5064a146c0908551022220641cc92ab03de448c32a91e313a6276470086b111aa214c0858491068206341ee422ba15a1d6a112c611041b42bc2f141ff856e0d7a0f7c475041a3914072401d8c5207bc2d3801d105a14cc7ee86ab034a348200ec1ef0b4e029c31481d3081a07d400e828514fa07fc023839b17aa319c1f3401d83ea0c940e985a70c522ee446f8c6b21aa032c0ff801d068108463f780b283ff20640d483bf243a0c7a0f7c629188a18a405381ff14fa16540f7856b044a407c21280031032084410442258ad6032c05381f5081a074c28d8819073206a45ea81e11c32102462d8c6b085223dc1158e4c83ff029c0fa8325081a074c3148285205e041c46f88e1131623ac4e9915708d620641cc81ff1c36011a108c2d50eb630bc25e41f7a0c207da107c1a9033e05142b941ff8c524aac1088f2083df18a453e861120c217920bfc3db07ba076411240d381a615ba0a2c3211dda1792069c29b053215aa03ec07d0ae5029e06989af01a618a4053881907860f1429340a783a6000c96180d30c52029c0bf81ff01e620641de8f5503e205141428107131611d414d41458b2a15ac1ac90ad0eaa1fbc0a28ed703de11f20ffc62914fa0a14083898b21aa15cc34790ad0bc5034e05384d32585029e00192c30e82462c28f824501e2029c2f6861f1c96203c0698c210c8e14d44e989d111c224140ff80470afa1e843ab82d30ab507fe15781fd1c6a05542818758814f03c428f8c93287a2064435803f008e08cc1cc82850b4a31d410789d313a2275c4ec810b11c232744758dc710a60d6c72e837d07ba0f6c0ff81e30586029c17042458006462c28f81d303ca09142f68dcb0c3d0916649943d103200fc0238399128a23dc47a88eb17f60dfc610815508ea0c820bfc8ff000620642e2817f077a3d540f8830f06b108f66d287588467107c2b6422b87324aac1ed83dd098608960ef85848423083483083210bca136c981420d8ade15cc34784db0bc5037605a80dc841301dc72588fd0add07e620a898683ef42b42b941dd8972178a0e6c5370ead06fe23a875a835f06845328178834312cc3aa413f8f3a095409f41999cf61ba437382550875057637f815d02b6057c08e81350e3639ec10586b7086e1b9a0b1c163032f45342f14009801205820c2d4a50046185c2f14109897251ac084412d8f5604b20b3c1670ea905d63aa925102cf11d403b4163a60a32fc0334099813239720abc10d0216138209dc6ad0f163d0a098c16b0bc904b625c87548213005407fc4b90c2a178a03fcd6501de01fa07dc4750bc503de0b8832081cf1c0429a40df8886076a054c6070bc501a62f691490c0d019e0bc85e480930bcc180836a80630654284402b8caa4a3a014c69b0fb100562f8860b00ed000e00181f5064a00ac23580490052091c002851b002a0bac303929b01ae103403491570ec61d84a8889d311aa3f6c7dc80a8802b07d4192851b0eda1dac29d84810dd61a1446a8fdb09da03642de4003805611ac0248029048e001428d807309fa0bac26f80030bda17c430591c500ee08e47dd835505da002c0658ce101ce0ed43f380310b5a5442001c005009200ac03984fd05d611ac01482470a36000c29e82850c221fbc2f285e305da002c68089d313a235ac4e08fff00620bd40fb8e7b02f21bdc0e64003800a0124015807305d6137c27e80150006032c1aa8e07047203dc1a9401588d60014024802b00e60bac3b684df09fa0dd401482470a360e648e2853100ce037c6e98fef09ca0054176800b095e4f8c6708179065e)))) (q (q (q (ReplayFast.packedGroup 6 0x268c4e98e3b027208ec0c040d783ea00041238111081a13348cc80a901661d0428d919901520bb4356917d233214f486d81190336067406b898306e2049c44f88d11f721a9206bc1c9124e0674356853d1f82241c13f8127080e21dc26584a6818f00041428111081a13343c582ed0152448c012828513a607d44709023050a195420682470a3608ec3c987910299015e23a84e48063513c1b88598804b03ac266401d8002000c2068031003a0bb43c580c7008e207c4e989d111aa23ac01281f5064e0e6c1be82970eb650540c84025803a1034176878b018e207c4e888eb13a638ec01880010006306408b8057050a091c01282370a7e1b6c1ff941517ca1d6c14b8047073200fc1be40c78002000c018801d00ae0a1420682ed0f1603ac0fa80d7018e333206bd1b70c5e203c1e940c791aa38ec12380a70a7e206406b92ab03220ffc0a090bf03a5015e20682ed0f160ae437f82470a3614f421e8309103e39644e98487193a35ac35b858300ae1bb200ec7ef000600c4000824705720a14206801d18321bdc38985550a6a0c4405891230122274c4ea89d91c76268c42980c7038e3522063c53506220ffc23292db018e1f12058c0470c0e01a4a1e8399037e0a5c8e4401d8a7a029c89186550122274c4ea823b086a38ec4d1801d016235242fb81f52246276442989d311c2235432a851b064a2ea48d182c904061802058c3ff08ce119436d8dd9137214d43ab8311081500c601881110002091c2c0858f081a0ae428d800301620bb43c581f703ea05f430386110bca055422d8083008d05f6356878b0a7e207c4e989791c7635ac4538bd902fa0cac19d821f0d5215820fbc11101620bb4356840d0f1600c40008247000603ac40f89d3004a14fc01f88a681d70ef464983d30c5d02c63f7803080e71ac4359853f128223d4468855f02720b240e240318002091c15c82850a7a04442c0840d0a3619d4404807305da1e2c0a9914b13061dcc3b88c011a9200c42af40738002091c15c82850a7a04442c0840d000601cc18480eb050a091c4c5853d2246274c71d855f016235242f681110272024421a88190732448c4e888eb008e146c01f91e3021a081a075c001000610341238581022207dc3b8877300020ae4123828500e6011c0fa839b064e14f428d8675101242dc07580d90a1248e2075c0010572091c1428073008e07d41cd83270a7a42dc06c86b10d66011c0fa839b0a3603ac0f941f78c0e000415c840d048e1604088828500e6011c03483991eaa0f141e1812d08ea06fc0b394a5052e1e14011881f0c2e27442db88eb02aa0e020e0c6b10d66011c5fd8b911cb6436c0ce81571162324491540738a7a146c03981f50152448c32a809113a608ec21a8e3b193a3f4c2af903303e502a630380a880e70ef40399123096e274a0c8d40b0db505062d0941508361d54a5295211c8a010c003850d0b250096303802508ea50f2054c0a90f5a1eac0a0818d8c2e008a0c4c16f0bc906062c28773040a1f120a0c7ad0f56008c0bb81410b6d04e629f8fac81a7451435240c78c5e1eea054d2510152185c30a848e8153181c054847509664aac03b806702e23672053c1090c0e01a40c284752555020e3038141004901f6264879e80d3181c40c40258c2202a200ecc930c5e01a411c8cae8003000400e8025000633646f284d2804b007428f80a703ea00040018cd909a600940238327073601f461089d111d60df414b875b0eae30bc3e393050daa109425e407d814e07d4012804707360c9c00e800100063364269861f01a62064726807d083a031c09c853505da15f4041814391be1e1465141398e4a0e7436b8cbf02de22fc2f2905525b20f02063c04703ea0e6c28f828518ea274c46a8f570e4a3d72012c01d0002000c66c84d30a3e029c0fa802505da031c19280d50a6a1c9436b86d5046a109472592ac824f0ca41fe402580021c349828fbb182237c405392ab1032392c0c0802505ae0b4c3f78139125613fc9ab891e81a71c349828fbb182237c430f8819100a0b6c107819f041228743d085e50a1629c437a40af8d6206aa000c0af003a029c2a8851f024e15dc0a18001024e165c05381f5015e011c1cd861f0ade032c069864103f5034e30f8e55082a165c2b780d30b7217940aa80c50f5e2f3c22d4127814e07d4057804707360c9c00e851f0222146c00085510b4a0a144108f6513a627440e988d511d6159c09391e30866057c3588490824f16bc05381f5008e0e6c30f856f01960782072c4b303f102be00080a7003a044428f80e50b72165c95580030a46031c26986470fde0bb41048819055e060441089d313a22764470885305821ab43db851f0c8e165c0fa851b064a468c5d482f7024e02bc12985350dee11240e088cb18c2074a072c01d0a3e044405381f500020a142d280030a46031c26985451ce62ea40e985370b5e4944532831e818f187c29184d3103207bc95540018002031c0728551014e15dc00e851f0287191c02381f5073620840ff8a4513a627444ec8e0111c210cc42980b101ba3f2c24140e5814e031c30f80e50c82000481581f5008e0e6c4108bd513a6074c46a8e9710d5000606380a70286000c08881890b36048400e851f03ea0ae429184d318420c944e8800109864aac10482af039a1fbc05786fb05d9) (ReplayFast.packedGroup 6 0x150c47088eb1b8e214c723905b05ee467c129820b112e230401c904506f60a9203dc00f000a00dc023811100560bb4356803f066e0004123801d0a3e146c32086510ca6017ca1e85ed0c4601dc160808d11f225b44e9807b22761ab40cd88790236103c91c854308be391c46f8c01050225fc6d8408d91c2229c22f8e46810f186c0f7408580be1794041c62300ed01ee0f1839f07b9007e3288653003d00de0d783bd19260e54311861b284500ae0078005003a1e84096875503421d5c23a8f55287a188c2ed85df02ce05d415682d305520f441aa802301c6030c0d181d4800b007400240258a7e3004482855d04ce258a00fc08706ee233c282400f803a000426980030a3e091c0078c0f102207d42f6801f06ea01ec29f86470871007e001801d09a6003c4088813035a303c0008555011a0f1a007c02b05da02140008247081a007428f851b00061d040888037004a17bc29f881d0276274c4e8801f017a38ec6b585e7120a31e44da85610ba21dc43b98201009e061c1f6800e804b00dc00e80030e82134c01280a8806f00ac08882ed010a0004123840d003a147c00184d30c82191c3288653004a07d401b804700be4aac00e84d31025017e30d80fa806f1ab440f83270736274c4e888a711aa35ac47585410a861dcc63c837d0ee20b9c1d2402b810a103400e851f0006134c01b8c0f0fa607d43888713057214d428e870b134e26a46e388530056422402340378106044436f80850002091c206801d0a3e000c3a0805f0bde00da02fc05f014e007400187410153134c03d85b080bf007428f86470106276442989d111d6274c46a80a703ea0444000824700061d04269807b00be011c193839b1ac60784164833f06fa034427740858006007426987850109020e041881e814f1b7c04181110002103400e80030e82134c40880250bda029c01bc7ef048e14fc28f864713a224142e8896313a638ec5db89d71b8e32744ea851b050a08ec09c8485006e3abc33e855908aa40842c28a8d07d22a4408f88a6814f00742698025233208ba041c111081a0074269878b0f26020c05380a913a60bb40fa8001048e10343f788e1050a14f47e980ae815300742698821014f07d420687910a3e191c03d8047073609246244083800600743c28001048e147c2698811004a17b429f864701060eac4e8408d85b611ea042c811102606b43ab875505aa2f5c03b408398420092020c1a7004500ae408807b0bda00da012c8131022186c7aa401d803a20b400180251022020c3034025a0f607d419287410002091c4168111011a0bb4356929b008e0e6c17f8535004a14fc02088a70fd231bc25880bb08ae240447689d311b609542b3837d0056250c0af810f0b9a230c443402b8caa00ac41382b90f0a14cc39887d6810741ec416929b102620440428e4d010618ba046c7a10eae021641688110c1e204a041c2db185e1d6c19c84bc80d31c6413e4057a76a1792018c1770c2e1792012c607188900762068025003a00c4176878b00ae07d419282410a6a1cac40f86d70562274c10983991d8d015e206803105da1e2c012801d0006207c07589d3008e0144470857d0e5614d2018c7ef004a1b0400e86750002103412382850062011c01f808308d6015c891916d23c6274c4e889d911aa2384475885320b6042c03481f507360854164894306fa02ac1624069808e014462387110afa14d202bc0250002091c00e860700d20e6402b8f5503ea15545d6872b03a61b5c40285b500a607c40d2819f02962fc42f240578a5a108402b40838a7a146c8ab808313a627444ec81f511c23f6c40b885320b65334086810b03b6311c4508d110a6900c600082470a7a146c1ba8003014e00c407591230caa0bb40fa89d313b2380421c8ba90d721adc19288d510a6042c2fd85f705920232041d15713b2214c29e89d1102e274c47088d5064a408c68291a3205e1aec4538fb90216076c12f86b5114222cc04281e71c5e095a018c02501d600743888f390dae108495582cb13720e0a012c1110002091c206801d004a16740188047007e1fbc17686ad18ce274c4708d6b114e416c4da853f01fa10c43088592806304440008247081a146c00e84cd004a08442bb8463010614fc054881f13a627444bc8d6b120a00c417686ad2a0a04fc4da8c791cf6229c03786a90ee60c9402780b10cb617444b183ed02b207ca058c6ad0336094445484070c8902a63c583e6809f196427885d080631fbc012c40d004a00c41428001048e14f4088801d08c619d440f89d910a6274c47088b90a3600fca8888a706ba2ee410186ad0d62042c14688591146013c04281ab0e0e0c443638276810b0c2c1389147036900c6142840d004a1e443c9803113a60a1400082470a7a0444039c8e1007e229c1ae86b300e500c608884cd081a1e4c3c88e5b0336448c0008247006209a418880b10aa901ce3588156806314f428d8031128223d40694031807e070444f40258a36044414280c7004a07d406b89d311c235ac03980b305da1ab40184073850a031c01280d713a62fec0fa8001048e0444266801d0cea02a404284730fca1b0c0394085848e0a1429e89d11f82195436f89d311c210340938085015f14f428d8d05234619345d4810b015d049e4e988e1050a408c231851b081a0a1432a824713aa)) (q (ReplayFast.packedGroup 6 0x29402380bf13a223dc46f83a70dbe1b043db87ef050a416c723810d103e000462d82e300f9012638680570092185c0bb805f229a16ca02fc1eb02ee185c04b870d0a6616d40e186a30be2005403c8e41097e16ca024c0570e1a32cc03180ad0046012400a83170fb21a6c3ed404999661c34011805f0fde065c024817101ee43a437a891f03d20e5a024c70d06d6012418b82ef013a0e3a056c70d0a5618540cb809b002901e616c80ac80bf32cc02f870d0a56185403c87b1002901e6386816280c732cc02b870d0a6616d40e180631d76026c03c801500ee18dc07b8615097d018e00d845300bf018c0114057982217ac2d5856f1f7626940778492800b0014052851b03ea0bb41238057050a14f402d405780ae00d402f8002811b14cc280405f835e18442f285ed0c1600540ba82af0f0a0e0c1cc8ce10149015e00280350cea07d41768247008e029405f89d111ee0e9c193851b00ae14e440f81b707ba316c3ce8216800b00d400f81290bd637942ca91050c22001404685e300fe29b4387805f0b2500162f585950c220012058c12f134902362f585950c222694002403583ea146c052801f006a1c341928f590a9d01e650e89b91f7500d601a806b801a000a01ac01f014a146c0fa82ed006a04ac29a40358a3e01ac0238129014e215400187250daa4c14212803480d7029405f89d118ea023201cc62100ed00d63928079073a32fc6d2816d01d200d201bc6210c3a01da00fc01f03ea0444052851b064a0f2200fc0a9014a14ec00f81f50222146c01c87b700d6011c01b80030a36029434280cb0f4249443f792df00f70a1433481d2806f07d408880a50a360bb43568037050a0c9402d84810a8e23846b5944f09ed00de176811103ea1edc00f8039014a146c01b8325027e1bac342805b0a9e094c05b822100f6152c22481db11960c4c8b588f713822734092407b8b2a17ac147406b864e02fc47b89d1104245ac40f854f036e06cc172821f04420d5a00fc0a90072044400f80a50a76147c0fa851b0aa201ac4e989d113b223544e088530ef61de475c813d0d9a21fc19f834707ba0cac84d406b8186147c052853b03ea15dc0468047014a000c36688210c82191c0d785e50bda01aa00fc0a7014a14ec28f81f50222146c01c801f0b4a0a1405a82ed018627444e080bf016233ac023846b0be601ec03440c3850a31d428f40b58d5a20844e989d113b235ac4e08853289e030c77281c90f3a0b8c938401f8a3e1fbc00f40698f4236143aa807920aa01a2046ceb3014a146c19380bf103e208446f88f709f241dc33580b504d9007e088803905da023400180a50a7607d428d8551003e274c4e889d911aa23844e088530ef61de475c813d10fe07844a280dc803f1edc052851b0ef61de441086410c8e06bc2f285ed19d6272c429913b006e007a061c77b0ef23ae408e409f8eca11aa000c001013d005e0008016817700042e1400d80020032059c001047d02c600085a2815f00042c840ab80020f32054c0010ae9029e00083d8814b0004175409d80020f3a046c0010d5a07d4175851b008e02fc4c189d10c8644ec75981c9074e0c9c7e280878ef60d82042c5eb0bc5020e30e81ee810304b4247407b81ca1e842dd8175014a299431085e501d2354c06440678c2e18541c4802280c3063c3d087570eaa0c7438b905510e209f202fc133248901763d087570e2e14cc3ed8289243500e601c824705da0444091800105d61dec00082eb0ef207d402b851b0a7601742a18541026a082c10c833f11aa120202ec6ad114e120202bc3b70c1a03648b340518c22167429980570d4500e63f78001048e0a1429e81f502220bac28d83250cd612042c4854f1c763f4c358822100ba071201bc00105d6146c378402b8bc612cc033401d8782003e0ee85e502ee008a002c5e30bca29b450a40018056007400080390d82001428d851f048e07d432385ef184214fc1928efb1c022ea44e880f5013a080c48285d112c60fcc05c81b9049e221c0874005800a00e4015800f003a000419b8ca50a3e091c29a86470bde308429f89d313a2275c47089051b8e174404084990eaa1e846d2857d006d00e6015800f000a0074000805f0072147c12381110c8e17bc610853f25ca01444e8405f8a3e091c08881f51842191c2f7853f13a22ea4028c9050a6e289201cc02b003a000419b851f048e011c32385ef0a7e30841de89d113ae24146e385d30102055462787cf07aa00de0d889d311c238ec4e8853f0476157401280b5199100ae002802b001e00740008039006e07d4023839b00c21c9465f8c190dae1b5475d8213046a105c1ce894302de23446288084806f303c02887231b2a11d4a0a943d25b6020a015c1110002091c00780050e8200ac0fa8325006e00e4023839b10420e144e989d113b20a5c46a88eb10a607346d08fb90592397403784ee8073003c0028087000a003c0d7803900be37ac62e405fa5560e4c1578083103100de01581f5064a04440008247003a147c28d8005001e1edc32085a50ca2194c01b87ef05da1ab401c804705fe0e6c04688ed11f2274c1be83db103e0ba416181b306ad00e60d792ab1302021201bc64100bd00ae0078005006e011c088802b05da1ab401f8001048e007428f851b0e8201ec41092e513a627444eb89d90a82) (ReplayFast.packedGroup 6 0xf2c66785e2809b04e402682850a8a195401e404d8a36029409c8047018a05340e983a105da04442ca814500b60ae437d813f009a196c32c81c9010e17fc0ef86d8809b146c17681110df6011c3568821007a38844e9854d0a962384026405b8a36029401f8047074214cc398852705820c6c3ed8785015e207ca8889d104a623ac6b3805a827303140a681390251017e09c82850aa219d408882b902be190402f878503a1057e052851b0742208425594ea827317ac2ca8138818b146c052804700060e8417681110a3e003406285350ef6092c0af81d320a24f0c0f288f70db2270426b848c82bf14d4023851f02be0a1463a89d311c215f20afc0a50a6a05a42be85ed1f65031628f8111018a029428d81d3008e00fc828908f11f223d426b877b0c1223845fd811d05ee0872062c0a50a36011c28f85d70742044407682b90ef2035c14285a518ea10f465a851113a20cf43f3877b018a40fa0add4711049052e04f80a4821b001400140f3824601dc1b9815081bb03cc0a04095839e0372031c123021a018a044c0950ad2022209dc70d00f20014053861281b3048c1c8838f02e2508a00ecba100f206bc00280d9003a0f042d984dd024503962ca814507e100a62ca81450296039408583f0800b00140878028801f003c1908c5d08ea04ea09cc0510449020e04381c88073020c0d781230f9e0e5400e82af007101fe0b1815f00ee0abc115401780fe005a03ac0f1027201d4085812a8273056c93a8166812b1874310812b021601da01bc139006e025206dc4f301b505ae72280e280033fbc0004011802200020b4d3150001005e00b800082cf0d34000416386b200020afc3a30001056e1f780008147028c0004159a5b60002076c0ed0001055e245800082a3086c000414d84ea00020a5c9bd0001023e0478000828f1a2400040e381c600020a2cbff0001050668b800082774a5c00041138226000209cc1fd000104de4db800082670ea400041318f0e0002097d3ef000104ae8b28000824f156c0004125a61e0002091d1c50001047e8e380008233325c00040f381e60002078c0f10001007e00f822281b7007c06d410f87720002086c3bb0001042e11c8000821308c40004101846e000207dc229000103de1b2800081b3029c0d78ba101b20e0c1e087530b6501fe00085a101e24c3c03f84250e3d03860008723188e43ac13180f51d7603441d48da500ee05a407040f580022e8487584a8800b005400240ef800217aca6e4029835e00a4002c005000103ae02e818e800b06bc002402980520e52038c00101e216bc5d985710c42187420a807722ca08b40bc81fc800b0c84002847500e103a630885e281cb0d2400040dd93f2000206cc7550eae0c7423a84b919a64c7a06bc4050001034e30a818c81a31c8c73a40cb8a521e8c3ed40c5827a4702050c0a70141022600092db011200e42b940b38e1a02fc3d08a1d1f761b545388a690fde116437a40ab8002165498a9105016615aa02dc5ff0bfa046c02d8030804700040d0875508ea1d5c011807701560ab40628354804706840b592f302dd00663d08719025a1d543ab81a121d206a400c825d14e2008c18d8a270c4a390434d85e4818f00043f787a10eaa1d5c0d090e903520064047825d12e229c2061d317000102fe8758000816f05bc0a240b5800214cc38b85b506ca014c00d920102e6113c33980e3020102c600a8e4106361e8409687550ce611d40988076815b056c2fd839f10dd02a660e8000813b108c52c800125b649d204dd4dd00010216623800080fb00040788410809b0cb4723835d0206013203dc6110aee19d440f882118b61e143ce81a10eae1d542628475097206c401182b3055200540c4807680f332940004063884a01d429380011a2e1b6c11b811680bf00042f58085096611d40a39277119a023a02dc33503b5016600094dd005e14cc2d38527279e3f748e987c7015500be00085a70745007e19b8001803e1b0402c8285000210340fa851b014a00bc36f8685090223544708369204623dc47a89c117f633ac3bb811921b61dd40ca815080b31fbc01740318bfa12241bf402f800200bc052851b03ea14ec20682ed01521e2c192805b0d0a1bac3af8363103e33842a78553048611ac0238bd50bda084c12381d31bfa2692017c001014a146c0fa853b081a0bb4054878b00b61a1440f8ce10196154c5ea85ed048e074c4358001081a1e2c28f80a50a760a142d28d911a5610ac15c89d713b200c46e38853005e074a024c049014900263a085f90a7e1b7c41287750eee274c4e88137027a229c482863f1132258c2e8878907e606c400486be80931dbc08840358be211d40848184806317b482b4029855e0052002c03101fe008a000c0050092000405281f5048e43cc14240058092007c002803500c60dbc02f8df100b200a2031c01f000a30440248035073a18ac058805f8a36029403d81f48053017c608870d196616ac8ec81ed0dae01dc38782d7013600a44d2405f8b5637c438680590c924c14387831480af31c414240498fde00160008035003e07d417680050a3602940fa82850a8a016a002c2ed0a3602940248005048d012628d80a50b2a04ac14785350c4e18ac1ce40058a7e016a000c035003e0014052851b03ea00043f7804900f500060fa801f000a))) (q (q (ReplayFast.packedGroup 6 0x93400f82b90e06001c3aa87851b4a544440f81b10fca0cc44e98d6b0331001e05282ed0a6a0ae4381824d048e29b4a0a86db0426001c0e98373009609cc45b88b5026e2e446eb4007800e16842c981150082010a00fc00b001a01e400e87230a663aec06880bf01c203ca00ec06b002f000c005801b05da379415c8017050a10f40488284802f0bb4006800b00f214d46f282b90e06006c00b826306e604cc014851f003a191c06a87850fca056a00ec0a706cd006e094800b001a0074001400d8006029402383a100160bb403c8535007e15f412681432a21002e052851b05da0444356800b050a007c2a28655005a091c2fc814b0e82003429a86fd0ef6092c3bc80390036274c4e88c9d138224147ff89630ba2021c03281c9125a06e425284430b0d006e8918284801b029428d802d0222002c142801f0caa091c2fc814b001a0bb45d882b90a66008c1ba86ad0e62006c181919907320ecc1da89d313a21de409e857b120a4b6444c896302aa02f41c8816103620f5200dc0a500160a1400f8655005a091c2fc854500460dd417687850f361e7400d81d30d16052444c802513a2448a00dc0a500160a1400f865505da044401682470bf22ec415c87310296003401180f7011a006c02985b5012e16fc1fb8a651042476406580e313b2075c182812f10a6064a016c00b003e008c1768003022200bc29a8a95022200bc01682850caa15143c28037007a17b493a810f055e0e540aa85d31206448a01bc3eb013500b6088853504960a14016851e805f0a143db8131006e053493a81d3007a46644e988e11ad6452c15c802f01f637f41218a18807b029402282850a8a1e6c3ce804d101a0ed401e404d814a0a142a285ff007901161428655138a26fc64e8bfb172e00bc89c82b8807b029428d81d3050a021c34581c8806f029428d82850caa151428f87790be63dc4288802d0f3a1bcc6708cb513ae0ecc2098164805b02942a28f710be61954052851b0ef6361c34c401f8046007c00180050019007e011810d0046002c142801f03a639cc28f401f822203bc07880710a3e00dc15c81af0199002e052851b05da0444356801f03a600f401685350dfa1dec125800b048e14fc2fc877900720934026811d02360724143810313d100e67a4879b13a627446b58905009e1b9a005c11105da00b429a803900462a543c2800b24a20112016c03d0072007c01182ed005a000c0988044805b029428d81d302221ab4123853f0bf200b432d8659009a01443ce881f0ef61de44e9838702690146052851b0bf2020c026c27b014900b605285f90a7e20844e989d10ef638ec45389c100de0cbc7ff802d212901162ca9275028a15ac03b84db1c8a01fa01ec04d0073029400f81d30a3e00e42f98e66807301ac01180390005007e052802305da044401e801f0a6a1dec1258045048e014454a878500161e6c052851b0bf214fc356877900b2196c0ce81c9023a3ffc1c389c480b3029402ac8210c7e2742028c03d009b043401140458a6a044417680f102d24b7c313810f02562a5490783830015007e052851b007a048401182ed0f6e09a40a68247021a011432d8659003e013439d828308d5007e12381110d5a0ae437d813f033a0724455851b014a1dec0438fff076a271431e8979065e007c5ec404d81ee05342d085330e62006c0298497022611341e5816b029d011628d80a5048e04843db80f9104100f60118111007a052c00680f102d2049406b84e3024602ec191812a807b008c088803d008a00340a540458a6a0bb401c800b152900f606b806a8047029428d82ed02221ab402380230a6a1bf43bd824b007a074c0268285008a195489194eb13a627643bc85ff1ad6041408e944f039101160268023007a015429a80c5008e000c08882ed008a091c2f5805f01fe14cc2d391d3028a3f743e88058809b02940118535007a074c08882ed0496031433a8047074215dc2be806d11be23844e088eb11f2274c61f8e5d23fe172439c403d8046031433a80470222048401e4045814a146c142853d05da1ab43bc824b008e000c3a08045015e53ac61f879b0cbe27144e389bf02f615ec23f892d066a0db427084a7080e0fd2022c0a50a360bb43bc828504961dec306811d008a197c32e81c8807b0294176853504960e842be8a9511be23843cd88eb11f2024c72e4023808e0bb408886ad009a091c01181d3007a4964142403d814a008c02382ed022201340e9803d018a19d41d085770c22026402882b90df604fc02d85ed015e1b643cd81d90989016e0528611008e000c1d082ed0bca055472e88eb13a201ea028c53300a21cc42f68015015e0c6c6874045814a146c14282ed0d5a2084a7589d30ef61de43068c9d0af6046c7db83350666037a01ec0a50a36091c02383a10bf2284405794eb13961e6c3ce865b015a020a011c0a50a360134123804707420bb408886ad00460a1429e803f008a00f42bd89bf0cbe197447689d31ffe0df440f808705d20722011c0a5009a091c0628675008e000c1d082ed02221ab42bb85a1007e18f4308805b05721bec09f8099004617b40578c3f0f3626fc26288e903763972011c6110b4203fc07485e514da12cc2c98043022a03ec6d280228133029402383a1104253ac4e885ed11d6026202dc5330e62006c029849707ee) (ReplayFast.packedGroup 5 0xbb43c585ed09c6047c057400b8016004600382ed0a6a0934073878b0076544a005c085001900060528005001a002c2b18001013a01d4031811706e6050498281508003001c002853506220bb4073800d0f160004010899f0181002e00681010146021436d800b014a001428d8007001a109415c81d30eea1ddc176878b103e274c4e88d6b110623ac14280ab0bd615a4008812b0732011c0ae8e5c8017003408086db07fe02a437b80850572028c0e9851f000e02940f2851d0eea1ddc176878b103e274c4eb89d91c5a371c42984771b9e033c6c982710c12009a000c007014a01f40e985350846147c000815902ae0a1469589d713b2371c429800b1016342a006c049000f1034002c0a5000a001c386800d048e006c142853d003217e432a920c8033000c00c8007003a001200cc003003e0014003807900b90016052851b000a003412387b700360a14891898b13a2041c39d4017814a015412340058222003400f802303a6006c012858d00060ae41428675000a006400b8534804b029400f8533000e1c5c00180eb025a19cc7208617063602c2011c01f02220034123800700360a1429e802300061e8400280190a6a226c0528047074200fc8e4837d060e23b4475807313a2316a00cc005000e1e8438c80670031008e052801f000e02d4075401f801a01aa00bc51b014a0034123804b01161c2429e87b7008e00fca6691e511c611bc65c89310ef200ca006c00d000e1c3405f801701ca0a1400f854501ba195489189d3193a12b496f81d2803f0034003870d017e005c93a8c1100ee037400f8573083a046405b401f800e00346f8801d827602ca00bc00d000e1c3405f8c111be2030c050400d801a074c00b801b00ad005e052801d002e0444002809e803b00340e980070a3e39cc1174017814a146c00681d30222154402380170cea0e8400d8285299a237c47089c111d6274c3bd8c3f1cba448c3bc818b04dd006e3f78006802f029428f8047001a074c0038a0d045d00360018017001a001c3d08036802f029428d800d01de04440038047074200fc3f782850caa478c89194eb0d621acc4e8877b11d600c2006c0a5001a029c0308006801b053400380ed014e00340348002801b0294076851f000e011c1d0800d13a227040c78bf9018d003628f800718ea08ba005c5a50a3e355c0e9400785da002c00d800d002e091c00e8007050a000c00f81530571007e052851b00f21d0432a85f90a7e1b043db87230a663aec05f80f500ee1e140c1830323320ecc4e88749120a132c2e840078006029428d801d0036005c12385f90a7e003400582ed00f22e8429a82650266)) (q (ReplayFast.packedGroup 4 0x441ba800d0d82001429a831100260a140058655224627444ec890510a6451c186800f048e005c2fc87750f0a1e244b1813d001206c444c9210801f00040528007000a14d41888013050a002c89189d910a60f6c1cc89d71b8e274c64e85450caa00346f881270572042c25681d30c92147c2f98d468017000400782470022004c0408d8502ee005415c8019006a034c09181cb1b3a0abc0054019814a001c142851f0b4a31d4301911e802b0004008808102ee00343888f39017e1b5c210841700ee042404a80d8801f0004008800d010236140bb800f0c3a0222009c7ef0001004600380a50a36011c00680050a6a00fc1d08311242e089c8e488f911ee23d414b88e1138223ac5fd91df20b60d6c72e8c5b037a03f41218155017209840a384e1048e0f9404780c8801700540154005800e0294000876f01860442000c011000e146c052800d02021b6c1ff87750eee1d7c176800b05721bfc00082470f16207c4e989d11c7635ac4e089051cf63ffc08d8135124a0bd443e80050bf2004c06d8560800b0014003851b014a000412382ed0f16002c15c86ff103e274c6b58e7b0eee1dd44e889c11ffe046c17a89d910a638ec00684df02021b6ca0a83ff0eaa5484273850f0032074c500817e8033002c0009415001a040407b85e3000e) (ReplayFast.packedGroup 0 0x60294000851b000e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  intro h27 h28 h32 h44 h54 h58 h59 h61 h63 h64 h91 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u31 := (R u63 (R u32 (R u27 Z1541 27) 32) 63)
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3096,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z806 1),Z3920,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1695,Z2340⟩,⟨⟨(R u7 Z295 7),Z3422,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z990,Z3996,Z990,Z990⟩,Z1836,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z478,Z3621,Z478,Z478⟩,⟨(R u71 Z1156 71),Z4086,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1993 71),Z2654⟩,⟨⟨(R Z631 u69 69),Z3784,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1452 u31 31) u61 61),(R (R Z2193 u44 44) u59 59),(R u54 Z2778 54)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3936,Z863,Z863⟩,Z1731,Z2362⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3469,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1022,Z4012,Z1022,Z1022⟩,Z1869,Z2482⟩,⟨⟨Z527,Z3658,Z527,Z527⟩,⟨(R Z1214 u96 96),Z4116,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z2034,Z2684⟩,⟨⟨(R u70 Z668 70),Z3828,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1485 32),Z2256,Z2833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3321,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z3958,Z897,Z897⟩,Z1758,Z2382⟩,⟨⟨Z391,Z3521,Z391,Z391⟩,⟨Z1057,Z4034,Z1057,Z1057⟩,(R Z1904 u69 69),Z2541⟩,⟨⟨Z568,Z3707,Z568,Z568⟩,⟨(R (R Z1292 u28 28) u58 58),Z4134,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u57 Z2072 57),Z2700⟩,⟨⟨(R u71 Z714 71),Z3874,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,Z2275,(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3375,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z945 u91 91),(R Z3974 u60 60),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1798,Z2404⟩,⟨⟨Z448,Z3575,Z448,Z448⟩,⟨(R u7 Z1113 7),Z4054,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1946 70),Z2604⟩,⟨⟨(R Z601 u5 5),Z3749,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R (R (R u27 Z1347 27) u28 28) u31 31) u59 59),Z4153,(R (R (R (R u27 Z1347 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1347 27) u28 28) u31 31) u59 59)⟩,(R Z2142 u58 58),(R u54 Z2756 54)⟩,⟨⟨Z752,Z3900,Z752,Z752⟩,(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),Z2317,(R Z2911 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3158,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z814,Z3924,Z814,Z814⟩,Z1704,Z2345⟩,⟨⟨(R u71 Z301 71),Z3432,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z996,Z4000,Z996,Z996⟩,Z1841,Z2464⟩,⟨⟨(R u27 Z486 27),Z3632,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1170,Z4103,Z1170,Z1170⟩,(R u71 Z2000 71),Z2663⟩,⟨⟨(R u6 Z641 6),Z3791,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1457,Z2201,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3301,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3942,Z873,Z873⟩,Z1742,Z2367⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3488,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1034,Z4020,Z1034,Z1034⟩,Z1879,Z2486⟩,⟨⟨(R Z549 u44 44),Z3665,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1225 57),(R Z4120 u60 60),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2043,Z2688⟩,⟨⟨(R u70 Z676 70),Z3832,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1490,Z2261,Z2839⟩⟩,⟨⟨⟨Z141,Z3328,Z141,Z141⟩,⟨(R u27 Z903 27),Z3962,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1769,Z2386⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3545,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1069 6),Z4039,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1914 6),Z2551⟩,⟨⟨Z574,Z3713,Z574,Z574⟩,⟨Z1307,Z4138,Z1307,Z1307⟩,(R u57 Z2080 57),(R u54 Z2706 54)⟩,⟨⟨(R u71 Z723 71),Z3878,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1529 u96 96),Z2283,Z2891⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3382,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3980,Z951,Z951⟩,Z1803,Z2413⟩,⟨⟨Z454,Z3589,Z454,Z454⟩,⟨(R u7 Z1126 7),Z4058,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1962 7),(R Z2616 u59 59)⟩,⟨⟨Z609,Z3758,Z609,Z609⟩,⟨Z1417,Z4158,Z1417,Z1417⟩,Z2161,(R u54 Z2760 54)⟩,⟨⟨Z769,Z3904,Z769,Z769⟩,(R u1 Z1647 1),(R (R Z2327 u105 105) u125 125),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3928,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1716,Z2353⟩,⟨⟨(R u71 Z309 71),Z3439,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z4004,Z1001,Z1001⟩,Z1848,Z2469⟩,⟨⟨Z501,Z3642,Z501,Z501⟩,⟨(R u32 Z1181 32),Z4107,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z2005,Z2676⟩,⟨⟨(R u6 Z648 6),Z3809,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1477 u89 89) u125 125),(R u123 Z2216 123),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3312 u96 96) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3946,Z880,Z880⟩,Z1746,Z2372⟩,⟨⟨(R u1 Z370 1),Z3501,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,Z4024,Z1041,Z1041⟩,Z1884,(R u57 Z2496 57)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3689,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4125,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z2051,Z2692⟩,⟨⟨Z686,Z3839,Z686,Z686⟩,(R u32 Z1494 32),Z2265,(R Z2854 u127 127)⟩⟩,⟨⟨⟨Z164,Z3337,Z164,Z164⟩,⟨Z911,Z3966,Z911,Z911⟩,Z1777,(R u63 Z2390 63)⟩,⟨⟨Z431,Z3563,Z431,Z431⟩,⟨(R u70 Z1086 70),Z4043,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u54 (R u6 Z1921 6) 54),(R Z2565 u58 58)⟩,⟨⟨Z578,Z3719,Z578,Z578⟩,⟨(R (R Z1318 u89 89) u122 122),Z4143,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2117,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3882,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R (R Z1582 u91 91) u96 96) u127 127),(R Z2297 u61 61),Z2903⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3388,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u28 28),Z3984,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1822,(R Z2433 u127 127)⟩,⟨⟨Z463,Z3596,Z463,Z463⟩,⟨(R u71 Z1142 71),Z4078,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1971 7),(R u123 Z2625 123)⟩,⟨⟨Z616,Z3763,Z616,Z616⟩,⟨(R (R Z1424 u91 91) u96 96),Z4163,(R (R Z1424 u91 91) u96 96),(R (R Z1424 u91 91) u96 96)⟩,(R (R Z2167 u105 105) u122 122),(R u54 Z2765 54)⟩,⟨⟨(R Z789 u96 96),Z3908,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u1 Z1656 1),Z2331,(R (R u123 (R Z3050 u91 91) 123) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3932,Z854,Z854⟩,Z1724,Z2358⟩,⟨⟨(R u71 Z313 71),Z3446,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1006,Z4008,Z1006,Z1006⟩,Z1852,Z2473⟩,⟨⟨(R Z521 u91 91),Z3652,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1196,Z4111,Z1196,Z1196⟩,Z2022,Z2680⟩,⟨⟨Z656,Z3817,Z656,Z656⟩,Z1481,Z2252,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3317,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3952,Z889,Z889⟩,Z1751,Z2378⟩,⟨⟨(R u1 Z379 1),Z3510,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z4028,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1892,(R u57 Z2503 57)⟩,⟨⟨Z561,Z3694,Z561,Z561⟩,⟨Z1275,(R Z4129 u60 60),Z1275,Z1275⟩,Z2061,Z2696⟩,⟨⟨(R u7 Z697 7),Z3861,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1512,Z2269,(R u54 Z2862 54)⟩⟩,⟨⟨⟨Z190,Z3352,Z190,Z190⟩,⟨Z925,Z3970,Z925,Z925⟩,Z1794,(R u63 Z2396 63)⟩,⟨⟨Z440,Z3569,Z440,Z440⟩,⟨(R u70 Z1097 70),Z4049,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1935 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z584,Z3733,Z584,Z584⟩,⟨(R u27 Z1336 27),Z4148,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R (R Z2138 u44 44) u58 58),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u32 Z745 32),Z3886,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1601 32),(R Z2302 u61 61),(R Z2907 u118 118)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3412,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z981,Z3992,Z981,Z981⟩,Z1826,Z2450⟩,⟨⟨Z472,Z3616,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4082,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1978 7),Z2648⟩,⟨⟨Z625,Z3778,Z625,Z625⟩,Z1445,Z2181,(R u54 Z2770 54)⟩,⟨⟨(R u1 Z795 1),Z3916,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1673 65),Z2335,(R u123 Z3086 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3097,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z808 1),Z3921,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1696,Z2341⟩,⟨⟨(R u7 Z296 7),Z3424,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,Z3997,Z992,Z992⟩,Z1837,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u27 Z480 27),Z3623,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1158,(R Z4087 u60 60),Z1158,Z1158⟩,(R u71 Z1994 71),Z2657⟩,⟨⟨Z633,Z3786,Z633,Z633⟩,(R Z1453 u61 61),(R (R Z2194 u44 44) u59 59),(R u54 Z2779 54)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3939,Z866,Z866⟩,Z1733,Z2363⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3470,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1025 u5 5),Z4015,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1874 u5 5),Z2483⟩,⟨⟨Z528,Z3660,Z528,Z528⟩,⟨(R Z1215 u96 96),Z4117,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z2035,Z2685⟩,⟨⟨(R u70 Z670 70),Z3829,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,Z2257,Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3323,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3959,Z898,Z898⟩,Z1760,Z2383⟩,⟨⟨(R u65 Z396 65),Z3522,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1060 6),Z4036,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1905,Z2544⟩,⟨⟨Z569,Z3708,Z569,Z569⟩,⟨(R (R Z1293 u28 28) u58 58),Z4135,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u57 Z2074 57),(R u54 Z2701 54)⟩,⟨⟨(R u71 Z717 71),Z3875,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1525,Z2276,Z2878⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3376,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z948 u91 91),Z3975,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1799,Z2409⟩,⟨⟨Z450,Z3577,Z450,Z450⟩,⟨(R u7 Z1116 7),Z4055,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1949 70),Z2607⟩,⟨⟨(R Z602 u5 5),Z3754,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R (R u27 Z1348 27) u31 31) u59 59),Z4154,(R (R (R u27 Z1348 27) u31 31) u59 59),(R (R (R u27 Z1348 27) u31 31) u59 59)⟩,(R (R Z2143 u44 44) u58 58),(R u54 Z2757 54)⟩,⟨⟨(R u32 Z755 32),Z3901,(R u32 Z755 32),(R u32 Z755 32)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R Z2323 u105 105) u125 125),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u54 Z3178 54),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3925,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1705,Z2346⟩,⟨⟨(R u71 Z302 71),Z3433,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z4001,Z998,Z998⟩,Z1843,Z2465⟩,⟨⟨(R u27 Z490 27),Z3633,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u32 Z1172 32),Z4104,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u71 Z2002 71),Z2666⟩,⟨⟨(R u6 Z642 6),Z3792,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1462,(R u123 Z2202 123),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3302,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3943,Z875,Z875⟩,Z1743,Z2368⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3491,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1035,Z4021,Z1035,Z1035⟩,Z1880,Z2487⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3666,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u57 Z1226 57),Z4121,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2045,Z2689⟩,⟨⟨(R u70 Z677 70),Z3833,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1491,Z2262,Z2844⟩⟩,⟨⟨⟨Z161,Z3331,Z161,Z161⟩,⟨Z905,Z3963,Z905,Z905⟩,Z1773,Z2387⟩,⟨⟨Z421,Z3547,Z421,Z421⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4040,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u54 (R u6 Z1915 6) 54),(R u54 Z2553 54)⟩,⟨⟨Z575,Z3715,Z575,Z575⟩,⟨Z1309,Z4140,Z1309,Z1309⟩,(R u57 Z2081 57),(R u54 Z2707 54)⟩,⟨⟨(R u71 Z726 71),Z3879,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1530 u96 96),Z2285,Z2892⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3384,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z952,Z3981,Z952,Z952⟩,Z1806,Z2415⟩,⟨⟨Z457,Z3591,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4059,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1965 7),(R Z2618 u59 59)⟩,⟨⟨Z610,Z3759,Z610,Z610⟩,⟨Z1421,(R Z4159 u60 60),Z1421,Z1421⟩,(R (R Z2164 u105 105) u122 122),(R u54 Z2761 54)⟩,⟨⟨Z772,Z3905,Z772,Z772⟩,(R u1 Z1650 1),(R (R Z2328 u105 105) u125 125),(R u123 (R u121 Z3027 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3929,Z845,Z845⟩,Z1720,Z2354⟩,⟨⟨(R u71 Z310 71),Z3441,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z4005,Z1002,Z1002⟩,Z1849,Z2470⟩,⟨⟨Z504,Z3644,Z504,Z504⟩,⟨Z1186,Z4108,Z1186,Z1186⟩,Z2011,Z2677⟩,⟨⟨(R u6 Z650 6),Z3810,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),(R Z2218 u105 105),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3313 u96 96) u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3947,Z882,Z882⟩,Z1747,Z2374⟩,⟨⟨(R u1 Z373 1),Z3505,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1043,Z4025,Z1043,Z1043⟩,Z1886,(R u57 Z2497 57)⟩,⟨⟨Z554,Z3690,Z554,Z554⟩,⟨(R u57 Z1234 57),Z4126,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2054,Z2693⟩,⟨⟨(R u7 Z688 7),Z3840,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1496 32),Z2266,(R Z2857 u127 127)⟩⟩,⟨⟨⟨Z187,Z3339,Z187,Z187⟩,⟨(R u27 Z913 27),Z3967,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1778,(R u63 Z2392 63)⟩,⟨⟨Z433,Z3564,Z433,Z433⟩,⟨(R u70 Z1089 70),Z4044,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1923 6),Z2583⟩,⟨⟨Z579,Z3721,Z579,Z579⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4144 u60 60),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2124,Z2742⟩,⟨⟨(R u71 Z732 71),Z3883,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R (R Z1583 u91 91) u96 96) u127 127),(R Z2299 u61 61),Z2904⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3390,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z975 u28 28),Z3987,(R Z975 u28 28),(R Z975 u28 28)⟩,(R Z1823 u44 44),(R Z2434 u127 127)⟩,⟨⟨Z466,Z3613,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4079,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1973 7),(R u123 Z2629 123)⟩,⟨⟨Z618,Z3773,Z618,Z618⟩,⟨(R (R Z1426 u91 91) u96 96),(R Z4165 u60 60),(R (R Z1426 u91 91) u96 96),(R (R Z1426 u91 91) u96 96)⟩,(R (R Z2168 u105 105) u122 122),(R u54 Z2766 54)⟩,⟨⟨(R Z790 u96 96),Z3911,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u1 Z1659 1),Z2332,(R u123 Z3083 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3210 u118 118) u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,(R Z3933 u60 60),Z856,Z856⟩,Z1725,Z2359⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3452,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1013,(R Z4009 u60 60),Z1013,Z1013⟩,Z1860,Z2475⟩,⟨⟨(R Z524 u91 91),Z3653,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1202,Z4113,Z1202,Z1202⟩,Z2025,Z2681⟩,⟨⟨(R u70 Z661 70),Z3823,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1482 32),Z2253,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3318,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3955,Z892,Z892⟩,Z1752,Z2379⟩,⟨⟨(R u1 Z383 1),Z3512,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),(R Z4029 u60 60),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1895,(R u57 Z2505 57)⟩,⟨⟨Z565,Z3696,Z565,Z565⟩,⟨Z1277,Z4130,Z1277,Z1277⟩,Z2063,Z2697⟩,⟨⟨(R u7 Z701 7),Z3866,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1513,Z2270,(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3353,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z928,Z3971,Z928,Z928⟩,Z1795,(R u63 Z2398 63)⟩,⟨⟨Z442,Z3570,Z442,Z442⟩,⟨(R u70 Z1100 70),Z4051,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1938 70),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z590,Z3735,Z590,Z590⟩,⟨(R (R (R (R u27 Z1344 27) u28 28) u31 31) u59 59),Z4149,(R (R (R (R u27 Z1344 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1344 27) u28 28) u31 31) u59 59)⟩,(R Z2139 u44 44),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z746,Z3895,Z746,Z746⟩,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),Z2304,(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3413,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z985,Z3993,Z985,Z985⟩,Z1828,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z473,Z3618,Z473,Z473⟩,⟨(R u71 Z1152 71),Z4083,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1979,Z2650⟩,⟨⟨(R Z627 u69 69),Z3780,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1449 u31 31),Z2183,(R u54 Z2771 54)⟩,⟨⟨(R u1 Z798 1),Z3917,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1679 65),Z2336,(R u123 Z3087 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3098,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z809 1),Z3922,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1698,Z2342⟩,⟨⟨(R u7 Z297 7),Z3425,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z994,Z3998,Z994,Z994⟩,Z1838,Z2462⟩,⟨⟨Z481,Z3625,Z481,Z481⟩,⟨Z1163,Z4088,Z1163,Z1163⟩,(R u71 Z1997 71),Z2659⟩,⟨⟨(R u6 Z635 6),Z3787,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1454 u31 31) u61 61),(R (R Z2195 u44 44) u59 59),Z2806⟩⟩,⟨⟨⟨Z35,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z35,Z35⟩,⟨Z868,Z3940,Z868,Z868⟩,Z1736,Z2365⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3472,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),Z4016,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1875 u5 5),Z2484⟩,⟨⟨Z529,Z3661,Z529,Z529⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4118,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z2040,Z2686⟩,⟨⟨(R u70 Z673 70),Z3830,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,Z2258,Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3325,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z900 27),Z3960,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1763,Z2384⟩,⟨⟨(R u65 Z399 65),Z3524,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1063 6),Z4037,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u6 Z1909 6),(R u54 Z2547 54)⟩,⟨⟨Z570,Z3710,Z570,Z570⟩,⟨(R Z1294 u58 58),Z4136,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u57 Z2076 57),(R u54 Z2703 54)⟩,⟨⟨(R u71 Z720 71),Z3876,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1526,Z2280,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3378,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z949 u91 91),Z3976,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1800,Z2410⟩,⟨⟨Z451,Z3578,Z451,Z451⟩,⟨(R u7 Z1120 7),Z4056,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1952 u118 118),Z2610⟩,⟨⟨(R Z604 u5 5),Z3756,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1415,(R Z4155 u60 60),Z1415,Z1415⟩,Z2154,(R u54 Z2758 54)⟩,⟨⟨(R u32 Z758 32),Z3902,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1640,(R (R Z2325 u105 105) u125 125),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3926,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1707,Z2348⟩,⟨⟨(R u71 Z303 71),Z3434,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z4002,Z999,Z999⟩,Z1846,Z2466⟩,⟨⟨(R u27 Z493 27),Z3635,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u32 Z1174 32),Z4105,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z2003 71),Z2674⟩,⟨⟨(R u6 Z644 6),Z3803,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1468,(R u123 Z2204 123),Z2812⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3304,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3944,Z876,Z876⟩,Z1744,Z2369⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3495,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1037,Z4022,Z1037,Z1037⟩,Z1881,(R u57 Z2490 57)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3670,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4123,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z2048,Z2690⟩,⟨⟨(R u70 Z679 70),Z3835,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1492 32),Z2263,Z2845⟩⟩,⟨⟨⟨Z162,Z3333,Z162,Z162⟩,⟨(R u27 Z907 27),Z3964,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1774,(R u63 Z2388 63)⟩,⟨⟨Z424,Z3548,Z424,Z424⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4041,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u6 Z1918 6),(R u54 Z2554 54)⟩,⟨⟨Z576,Z3716,Z576,Z576⟩,⟨Z1312,Z4141,Z1312,Z1312⟩,(R u57 Z2083 57),(R u54 Z2710 54)⟩,⟨⟨(R u71 Z727 71),Z3880,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1531 u96 96),Z2289,Z2893⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3385,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z964,Z3982,Z964,Z964⟩,(R Z1820 u44 44),Z2419⟩,⟨⟨Z459,Z3593,Z459,Z459⟩,⟨(R Z1132 u31 31),(R Z4060 u60 60),(R Z1132 u31 31),(R Z1132 u31 31)⟩,(R u7 Z1967 7),(R Z2619 u59 59)⟩,⟨⟨Z612,Z3760,Z612,Z612⟩,⟨(R (R Z1422 u91 91) u96 96),Z4160,(R (R Z1422 u91 91) u96 96),(R (R Z1422 u91 91) u96 96)⟩,(R Z2165 u105 105),(R u54 Z2762 54)⟩,⟨⟨Z778,Z3906,Z778,Z778⟩,(R u1 Z1653 1),Z2329,(R u123 (R u121 Z3028 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3207 u122 122) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3930,Z847,Z847⟩,Z1721,Z2356⟩,⟨⟨(R u71 Z311 71),Z3443,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z4006,Z1003,Z1003⟩,Z1850,Z2471⟩,⟨⟨Z507,Z3645,Z507,Z507⟩,⟨Z1190,Z4109,Z1190,Z1190⟩,Z2016,Z2678⟩,⟨⟨(R u6 Z651 6),Z3813,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1479 u89 89) u125 125),Z2250,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3314 u96 96) u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3948,Z884,Z884⟩,Z1748,Z2376⟩,⟨⟨(R u1 Z376 1),Z3508,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1045,Z4026,Z1045,Z1045⟩,Z1889,(R u57 Z2499 57)⟩,⟨⟨Z555,Z3691,Z555,Z555⟩,⟨(R u57 Z1235 57),Z4127,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2059,Z2694⟩,⟨⟨(R u7 Z691 7),Z3841,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1497 32),Z2267,(R Z2858 u127 127)⟩⟩,⟨⟨⟨Z188,Z3341,Z188,Z188⟩,⟨(R u27 Z916 27),Z3968,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1780,(R u63 Z2394 63)⟩,⟨⟨Z434,Z3566,Z434,Z434⟩,⟨(R u70 Z1091 70),(R Z4045 u60 60),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u54 (R u6 Z1924 6) 54),(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z580,Z3722,Z580,Z580⟩,⟨(R (R Z1320 u89 89) u122 122),Z4145,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2126,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z735,Z3884,Z735,Z735⟩,(R (R (R Z1585 u91 91) u96 96) u127 127),(R Z2300 u61 61),Z2905⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3405,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z976 u28 28),Z3988,(R Z976 u28 28),(R Z976 u28 28)⟩,(R Z1824 u44 44),Z2435⟩,⟨⟨Z468,Z3614,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4080,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1976 7),(R Z2643 u113 113)⟩,⟨⟨Z619,Z3775,Z619,Z619⟩,Z1428,(R Z2169 u122 122),(R u54 Z2767 54)⟩,⟨⟨(R Z791 u96 96),Z3912,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1661,Z2333,(R u123 Z3084 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,(R Z3934 u60 60),Z858,Z858⟩,Z1727,Z2360⟩,⟨⟨Z315,Z3458,Z315,Z315⟩,⟨Z1017,(R Z4010 u60 60),Z1017,Z1017⟩,Z1864,Z2476⟩,⟨⟨(R Z525 u91 91),Z3654,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R Z1210 u96 96),Z4114,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z2028,Z2682⟩,⟨⟨(R u70 Z664 70),Z3825,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1483 32),Z2254,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3319,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3956,Z894,Z894⟩,Z1754,Z2380⟩,⟨⟨(R u1 Z385 1),Z3517,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1055 u69 69),Z4030,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1900 u69 69),(R u57 Z2506 57)⟩,⟨⟨Z566,Z3701,Z566,Z566⟩,⟨Z1286,Z4132,Z1286,Z1286⟩,(R u57 Z2067 57),Z2698⟩,⟨⟨(R u7 Z704 7),Z3868,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1514,Z2273,Z2869⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3372,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z3972,Z931,Z931⟩,Z1796,(R u63 Z2399 63)⟩,⟨⟨Z443,Z3572,Z443,Z443⟩,⟨(R Z1105 u118 118),Z4052,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u70 Z1940 70),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z596,Z3739,Z596,Z596⟩,⟨(R (R (R (R u27 Z1345 27) u28 28) u31 31) u59 59),(R Z4150 u60 60),(R (R (R (R u27 Z1345 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1345 27) u28 28) u31 31) u59 59)⟩,(R (R Z2140 u44 44) u58 58),(R u54 Z2754 54)⟩,⟨⟨(R u32 Z749 32),Z3896,(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),Z2306,(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3415,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z988,Z3994,Z988,Z988⟩,Z1829,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z474,Z3619,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4084,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1988 71),Z2651⟩,⟨⟨(R Z628 u69 69),Z3782,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1450 u31 31) u61 61),Z2185,(R u54 Z2776 54)⟩,⟨⟨(R u1 Z802 1),Z3918,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1687 u105 105) u113 113),Z2337,(R u123 Z3088 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3104 u122 122),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z811 1),Z3923,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1701,Z2343⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3427,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z3999,Z995,Z995⟩,Z1839,Z2463⟩,⟨⟨(R u27 Z484 27),Z3627,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u32 Z1168 32),Z4102,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u71 Z1999 71),Z2660⟩,⟨⟨(R u6 Z638 6),Z3789,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1456,(R Z2196 u59 59),Z2807⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3941,Z872,Z872⟩,Z1741,Z2366⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3486,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,Z4018,Z1032,Z1032⟩,(R Z1876 u5 5),Z2485⟩,⟨⟨Z532,Z3663,Z532,Z532⟩,⟨(R u57 Z1223 57),Z4119,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2042,Z2687⟩,⟨⟨(R u70 Z674 70),Z3831,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,Z2260,Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3327,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3961,Z902,Z902⟩,Z1768,(R u63 Z2385 63)⟩,⟨⟨(R u65 Z405 65),Z3540,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4038,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u6 Z1912 6),(R u54 Z2548 54)⟩,⟨⟨Z572,Z3712,Z572,Z572⟩,⟨(R (R Z1295 u28 28) u58 58),(R Z4137 u60 60),(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u57 Z2078 57),(R u54 Z2704 54)⟩,⟨⟨(R u71 Z721 71),Z3877,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1528 u96 96),Z2281,Z2890⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3380,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z950 u91 91),Z3979,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1802,Z2412⟩,⟨⟨Z453,Z3579,Z453,Z453⟩,⟨(R u7 Z1122 7),Z4057,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1958,(R Z2615 u59 59)⟩,⟨⟨(R Z606 u5 5),Z3757,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1416,Z4156,Z1416,Z1416⟩,Z2158,(R u54 Z2759 54)⟩,⟨⟨Z761,Z3903,Z761,Z761⟩,(R u1 Z1644 1),(R Z2326 u125 125),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3200,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3927,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1710,Z2351⟩,⟨⟨(R u71 Z308 71),Z3437,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z4003,Z1000,Z1000⟩,Z1847,Z2467⟩,⟨⟨Z496,Z3641,Z496,Z496⟩,⟨(R u32 Z1178 32),Z4106,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u71 Z2004 71),Z2675⟩,⟨⟨(R u6 Z647 6),Z3806,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1476 u89 89) u125 125),(R u123 Z2215 123),Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3307,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3945,Z878,Z878⟩,Z1745,Z2371⟩,⟨⟨Z368,Z3498,Z368,Z368⟩,⟨Z1039,Z4023,Z1039,Z1039⟩,Z1883,(R u57 Z2493 57)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3686,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4124,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z2049,Z2691⟩,⟨⟨Z682,Z3837,Z682,Z682⟩,(R u32 Z1493 32),Z2264,(R Z2853 u127 127)⟩⟩,⟨⟨⟨Z163,Z3335,Z163,Z163⟩,⟨(R u27 Z909 27),Z3965,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1775,Z2389⟩,⟨⟨Z425,Z3550,Z425,Z425⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4042,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u6 Z1920 6),(R u54 Z2560 54)⟩,⟨⟨Z577,Z3718,Z577,Z577⟩,⟨(R (R Z1317 u89 89) u122 122),Z4142,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2086,Z2713⟩,⟨⟨(R u71 Z729 71),Z3881,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1533 u96 96),Z2294,Z2902⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3386,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z972 u28 28),Z3983,(R Z972 u28 28),(R Z972 u28 28)⟩,(R Z1821 u44 44),Z2421⟩,⟨⟨Z460,Z3595,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4061,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1968 7),(R Z2620 u59 59)⟩,⟨⟨Z613,Z3762,Z613,Z613⟩,⟨(R (R Z1423 u91 91) u96 96),(R Z4162 u60 60),(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,(R (R Z2166 u105 105) u122 122),(R u54 Z2764 54)⟩,⟨⟨(R Z786 u96 96),Z3907,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u1 Z1655 1),Z2330,(R u123 (R u121 Z3039 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3208 u118 118) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3931,Z849,Z849⟩,Z1722,Z2357⟩,⟨⟨(R u71 Z312 71),Z3445,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z4007,Z1004,Z1004⟩,Z1851,Z2472⟩,⟨⟨Z513,Z3651,Z513,Z513⟩,⟨Z1193,(R Z4110 u60 60),Z1193,Z1193⟩,Z2019,Z2679⟩,⟨⟨(R u6 Z653 6),Z3816,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1480 u89 89) u125 125),Z2251,(R u63 Z2820 63)⟩⟩,⟨⟨⟨Z88,(R (R Z3315 u96 96) u127 127),Z88,Z88⟩,⟨Z886,Z3951,Z886,Z886⟩,Z1749,Z2377⟩,⟨⟨(R u1 Z377 1),Z3509,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1048,Z4027,Z1048,Z1048⟩,Z1890,(R u57 Z2502 57)⟩,⟨⟨Z556,Z3692,Z556,Z556⟩,⟨Z1269,Z4128,Z1269,Z1269⟩,Z2060,Z2695⟩,⟨⟨(R u7 Z695 7),Z3854,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1500,Z2268,Z2859⟩⟩,⟨⟨⟨Z189,Z3351,Z189,Z189⟩,⟨Z921,Z3969,Z921,Z921⟩,Z1783,Z2395⟩,⟨⟨Z437,Z3568,Z437,Z437⟩,⟨(R u70 Z1095 70),Z4046,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u54 (R u6 Z1925 6) 54),(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z583,Z3724,Z583,Z583⟩,⟨(R Z1321 u122 122),Z4147,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2135,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z739,Z3885,Z739,Z739⟩,(R (R Z1586 u91 91) u127 127),(R Z2301 u61 61),(R Z2906 u118 118)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3410,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z977 u28 28),Z3991,(R Z977 u28 28),(R Z977 u28 28)⟩,(R Z1825 u44 44),Z2444⟩,⟨⟨Z469,Z3615,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4081,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1977 7),Z2647⟩,⟨⟨Z622,Z3776,Z622,Z622⟩,Z1436,Z2170,(R u54 Z2768 54)⟩,⟨⟨Z792,Z3915,Z792,Z792⟩,(R u65 Z1670 65),Z2334,(R u123 Z3085 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3935,Z860,Z860⟩,Z1730,Z2361⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3467,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1019,Z4011,Z1019,Z1019⟩,Z1866,Z2481⟩,⟨⟨(R Z526 u91 91),Z3656,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R Z1213 u96 96),Z4115,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z2033,Z2683⟩,⟨⟨(R u70 Z667 70),Z3826,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1484 32),Z2255,Z2829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3320,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z3957,Z896,Z896⟩,Z1757,Z2381⟩,⟨⟨(R u1 Z386 1),Z3519,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1056 u69 69),Z4032,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1901 u69 69),Z2511⟩,⟨⟨Z567,Z3703,Z567,Z567⟩,⟨(R (R Z1291 u28 28) u58 58),Z4133,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u57 Z2070 57),Z2699⟩,⟨⟨(R Z709 u31 31),Z3873,(R Z709 u31 31),(R Z709 u31 31)⟩,Z1516,Z2274,(R u54 Z2871 54)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3373,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,(R Z3973 u60 60),Z937,Z937⟩,Z1797,(R u63 Z2401 63)⟩,⟨⟨Z446,Z3574,Z446,Z446⟩,⟨Z1110,Z4053,Z1110,Z1110⟩,(R u70 Z1944 70),Z2594⟩,⟨⟨Z599,Z3746,Z599,Z599⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z4151,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R (R Z2141 u44 44) u58 58),(R u54 Z2755 54)⟩,⟨⟨(R u32 Z751 32),Z3897,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R u32 (R Z1611 u31 31) 32) u64 64),Z2311,Z2910⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3417,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z989,Z3995,Z989,Z989⟩,Z1832,(R Z2459 u64 64)⟩,⟨⟨(R u27 Z477 27),Z3620,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1155 71),Z4085,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1991 71),Z2653⟩,⟨⟨(R Z630 u69 69),Z3783,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1451 u31 31) u61 61),(R (R Z2191 u44 44) u59 59),(R u54 Z2777 54)⟩,⟨⟨(R u1 Z804 1),Z3919,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1693,Z2339,Z3095⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
