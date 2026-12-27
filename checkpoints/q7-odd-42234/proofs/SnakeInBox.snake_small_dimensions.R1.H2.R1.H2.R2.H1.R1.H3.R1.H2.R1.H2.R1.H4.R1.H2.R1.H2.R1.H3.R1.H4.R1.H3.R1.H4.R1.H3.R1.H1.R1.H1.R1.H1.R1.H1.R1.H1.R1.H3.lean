import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13503584176538449985582) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 3440975) (lf 26940786647049) (lf 26940786647049)) (lf 35738356211743) (lf 120960776315076)) (node (node (lf 117110136348821) (lf 2089195) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 3375481) (lf 4228259887) (lf 4228259887)) (lf 9445602264933595480224) (lf 123709890977949)) (node (node (lf 102814874558611) (lf 3326211) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716973625493) (lf 125356405981236) (lf 101716973625493) (lf 101716973625493)) (lf 1477220814650114056) (lf 141302345490653)) (node (node (lf 123705863938201) (lf 3424553) (lf 123705863938201) (lf 123705863938201)) (node (lf 136902151184537) (lf 136353669906516) (lf 136902151184537) (lf 136902151184537)) (lf 6375989323) (lf 61030211084363))) (node (node (node (lf 368669) (lf 1657386792661942320) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 3490135) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691372719) (lf 122609976533143)) (node (node (lf 87421443301523) (lf 16980484285) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 3359103) (lf 16040452263) (lf 16040452263)) (lf 42336097181763) (lf 9298167940976811278492)) (node (node (lf 10537361557) (lf 3326221) (lf 10537361557) (lf 10537361557)) (node (lf 105015777091735) (lf 128655075131446) (lf 105015777091735) (lf 105015777091735)) (lf 8560262142083443769480) (lf 9445746397716005191888)) (node (node (lf 11208532131) (lf 3375413) (lf 11208532131) (lf 11208532131)) (node (lf 11584825526706189451290) (lf 131956025983066) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 8781650092566125297862) (lf 68727060930667))) (node (node (node (lf 1812111379) (lf 141303419314353) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 3539297) (lf 102815948431523) (lf 102815948431523)) (lf 35738356260921) (lf 123709622493385)) (node (node (lf 18143619751945) (lf 17114718431) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849705) (lf 123155503644696) (lf 132503030849705) (lf 132503030849705)) (lf 125907571876035) (lf 69825364451407)) (node (node (lf 4228112411) (lf 3211543) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136297) (lf 138550948364346) (lf 66524279136297) (lf 66524279136297)) (lf 120410416439491) (lf 1603340847750594628)) (node (node (lf 95119098552483) (lf 3440955) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723839311917) (lf 139653278580836) (lf 68723839311917) (lf 68723839311917)) (lf 132505178595529) (lf 110016382146554406048989228))) (node (node (node (lf 29139004497941) (lf 25233924152) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315267629) (lf 3285391) (lf 7315267629) (lf 7315267629)) (lf 106115691389105) (lf 1794139)) (node (node (lf 119307280490633) (lf 141304224555201) (lf 119307280490633) (lf 119307280490633)) (node (lf 3691405331) (lf 123156577386536) (lf 3691405331) (lf 3691405331)) (lf 47834057990211) (lf 140202699579599)) (node (node (lf 8191210140627843104918) (lf 3522847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974297) (lf 119860189937736) (lf 101717107974297) (lf 101717107974297)) (lf 13758980293) (lf 132506789388457)) (node (node (lf 30239321546787) (lf 3162439) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472877) (lf 5839151171) (lf 9298240007368016167116)))) (node (node (node (node (lf 1335443) (lf 140203907735727) (lf 1335443) (lf 1335443)) (node (lf 10920724715757726105608) (lf 3342673) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 34638576148527) (lf 990910679573102740)) (node (node (lf 954862087519273109) (lf 1925307) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228243495) (lf 3473785) (lf 4228243495) (lf 4228243495)) (lf 4765294659) (lf 139103053766861)) (node (node (lf 981871590655615122) (lf 3482023) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101167217803412) (lf 136351522422836) (lf 101167217803412) (lf 101167217803412)) (lf 128106595147973) (lf 123710025179297)) (node (node (lf 1008894837821505688) (lf 3195179) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9150418326558640242840) (lf 123159664394326) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 7449862223) (lf 59930564976683))) (node (node (node (lf 1417373) (lf 132507192107217) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 3440987) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117023) (lf 999917878962077846)) (node (node (lf 118208171548823) (lf 141304224522429) (lf 118208171548823) (lf 118208171548823)) (node (lf 26941189365801) (lf 3473791) (lf 26941189365801) (lf 26941189365801)) (lf 55530505150531) (lf 53332690034775)) (node (node (lf 12684894365) (lf 3260687) (lf 12684894365) (lf 12684894365)) (node (lf 101167352037526) (lf 139650191573046) (lf 101167352037526) (lf 101167352037526)) (lf 58829040083011) (lf 9445746397715736690848)) (node (node (lf 1351717) (lf 3506485) (lf 1351717) (lf 1351717)) (node (lf 35738222026805) (lf 125359358771296) (lf 35738222026805) (lf 35738222026805)) (lf 62128917192783) (lf 59930565189709))) (node (node (node (lf 3422740499) (lf 8892402629997261095088) (lf 3422740499) (lf 3422740499)) (node (lf 837765199746654370) (lf 3391845) (lf 837765199746654370) (lf 837765199746654370)) (lf 35738222010401) (lf 119311307448473)) (node (node (lf 10330428900450345598984) (lf 141304359002305) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607917) (lf 131951596797976) (lf 132504104607917) (lf 132504104607917)) (lf 117111747322053) (lf 105784551419033653416149022)) (node (node (lf 6375858207) (lf 3375385) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023605) (lf 117660629778496) (lf 66524816023605) (lf 66524816023605)) (lf 1053955576194228418) (lf 1603340847750348836)) (node (node (lf 125905692565667) (lf 3277119) (lf 125905692565667) (lf 125905692565667)) (node (lf 95507501207548606221221916) (lf 2064508) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 132506252353741) (lf 132507057873101))) (node (node (node (lf 10182836931263069331474) (lf 141303956054201) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 90673421238059478307651620) (lf 3408241) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 141300197744801) (lf 1558297154224275530)) (node (node (lf 7969822190145161576596) (lf 141303419248833) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538930286643) (lf 131952670539816) (lf 33538930286643) (lf 33538930286643)) (lf 118210990497987) (lf 9371954918371161194654)) (node (node (lf 53330676293663) (lf 3293473) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184567) (lf 128656283091016) (lf 136902151184567) (lf 136902151184567)) (lf 14832771277) (lf 136905372803273)) (node (node (lf 96218610196643) (lf 3375433) (lf 96218610196643) (lf 96218610196643)) (lf 7084401006900703232156) (lf 102157552558725185994768402) (lf 9298226494919463764140)))) (node (node (node (node (lf 1122313) (lf 1080995317913600174) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 3391829) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705567) (lf 1540282755446358086)) (node (node (lf 30238650343447) (lf 25502392428) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702699) (lf 3219847) (lf 11879702699) (lf 11879702699)) (lf 5033746499) (lf 123709890928797)) (node (node (lf 2214830107) (lf 3178761) (lf 2214830107) (lf 2214830107)) (node (lf 34638441930775) (lf 105565330604086) (lf 34638441930775) (lf 34638441930775)) (lf 119311039013061) (lf 123709890961617)) (node (node (lf 2885984291) (lf 3457325) (lf 2885984291) (lf 2885984291)) (node (lf 34638710399003) (lf 131955757547606) (lf 34638710399003) (lf 34638710399003)) (lf 14966989007) (lf 13355938164705535475754))) (node (node (node (lf 647199) (lf 132507192074417) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 3318163) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833759) (lf 136903762043093)) (node (node (lf 118209782145171) (lf 210015244632158) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737416605737) (lf 98966247473176) (lf 35737416605737) (lf 35737416605737)) (lf 55531042054213) (lf 53332690001999)) (node (node (lf 14832607389) (lf 3490067) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558581) (lf 117660227125306) (lf 35737953558581) (lf 35737953558581)) (lf 12175256455500821782594) (lf 6778806307)) (node (node (lf 55528894275619) (lf 3424567) (lf 55528894275619) (lf 55528894275619)) (node (lf 33539064504365) (lf 136354475212896) (lf 33539064504365) (lf 33539064504365)) (lf 62128917192777) (lf 68727060930661))) (node (node (node (lf 10134659219) (lf 811091) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 3539301) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11806208975238779568160) (lf 136904298930329)) (node (node (lf 101715094462613) (lf 141304358904033) (lf 101715094462613) (lf 101715094462613)) (node (lf 1080969475564880044) (lf 98967321215016) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 954875284611965122) (lf 123710025195679)) (node (node (lf 12819112095) (lf 3490073) (lf 12819112095) (lf 12819112095)) (node (lf 35737953443865) (lf 1572928) (lf 35737953443865) (lf 35737953443865)) (lf 5436448843) (lf 130307497435301)) (node (node (lf 125906229469349) (lf 3440961) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557187741) (lf 138554169589866) (lf 106115557187741) (lf 106115557187741)) (lf 1080987069898670284) (lf 130307900350637))) (node (node (node (lf 99516071190675) (lf 140754200232120) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 3506545) (lf 11879686309) (lf 11879686309)) (lf 106115557105825) (lf 12765570287405265141786)) (node (node (lf 1269787) (lf 9482770506746634698944) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 100067638165556) (lf 33538930286629) (lf 33538930286629)) (lf 117661167575234) (lf 1843297)) (node (node (lf 53330676293657) (lf 3227941) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288703145) (lf 139651399532616) (lf 106115288703145) (lf 106115288703145)) (lf 15906611405) (lf 1117024664621449416)) (node (node (lf 95668787273890) (lf 3490121) (lf 95668787273890) (lf 95668787273890)) (lf 9298010295745849426076) (lf 186922681647124) (lf 62129856929871)))) (node (node (node (node (lf 110512261243017) (lf 62129856946257) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222821) (lf 3539285) (lf 101716705222821) (lf 101716705222821)) (lf 106115691405495) (lf 1540282755446259734)) (node (node (lf 47832447049751) (lf 208915598770236) (lf 47832447049751) (lf 47832447049751)) (node (lf 11745452199) (lf 3441021) (lf 11745452199) (lf 11745452199)) (lf 13624713411) (lf 139103053717661)) (node (node (lf 4093911069) (lf 3195149) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835947542) (lf 119858981978166) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 8560262142083443769540) (lf 123709890896033)) (node (node (lf 6644097059) (lf 3178801) (lf 6644097059) (lf 6644097059)) (node (lf 34638576115739) (lf 123159932829786) (lf 34638576115739) (lf 34638576115739)) (lf 16040714443) (lf 15906726091))) (node (node (node (lf 1695919) (lf 132507057856689) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 3440993) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588751483038) (lf 123709622509721)) (node (node (lf 963870386419851410) (lf 1720444884026638398) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11215908654132681343016) (lf 109961363914776) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 11953940565910847266882) (lf 69825498701855)) (node (node (lf 2214846487) (lf 3277077) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558569) (lf 1523770) (lf 35737953558569) (lf 35737953558569)) (lf 120410416455883) (lf 1876069)) (node (node (lf 55528894341157) (lf 3211577) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860061) (lf 128658162139236) (lf 68723570860061) (lf 68723570860061)) (lf 12396716473473078771784) (lf 68727060930605))) (node (node (node (lf 1220629) (lf 2039929) (lf 1220629) (lf 1220629)) (node (lf 4094009387) (lf 3457387) (lf 4094009387) (lf 4094009387)) (lf 106115691421881) (lf 9150593986187843240088)) (node (node (lf 119307280507017) (lf 141304224751841) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557187619) (lf 109962437656616) (lf 3557187619) (lf 3557187619)) (lf 1026937276964864197) (lf 140202833862863)) (node (node (lf 14966579355) (lf 3244315) (lf 14966579355) (lf 14966579355)) (node (lf 94298575369917379513745432) (lf 138551351017536) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 7315529805) (lf 129757741613220)) (node (node (lf 1026919682362613922) (lf 3178821) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 139100906021045) (lf 139654083887216) (lf 139100906021045) (lf 139100906021045)) (lf 6107603027) (lf 139104396091597))) (node (node (node (lf 117110136283283) (lf 2089213) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218149) (lf 3473779) (lf 15906218149) (lf 15906218149)) (lf 141300197630113) (lf 999920078253801626)) (node (node (lf 10404224882845128286226) (lf 3195139) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363446580124630417428) (lf 116560312827956) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 44535120453701) (lf 1585320401457250336)) (node (node (lf 106113677910169) (lf 3227943) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614280873) (lf 125358553464916) (lf 136901614280873) (lf 136901614280873)) (lf 5436465223) (lf 1117024664621220008)) (node (node (lf 1384489) (lf 3260747) (lf 1384489) (lf 1384489)) (lf 35738356244527) (lf 121510599237829) (lf 69826438324303))))) (node (node (node (node (node (lf 548883) (lf 132507192090831) (lf 548883) (lf 548883)) (node (lf 31338833158153) (lf 3457359) (lf 31338833158153) (lf 31338833158153)) (lf 69823350956087) (lf 120960776315028)) (node (node (lf 810733705035423890) (lf 2089179) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449485359) (lf 3408249) (lf 7449485359) (lf 7449485359)) (lf 9445602264933327044768) (lf 121510733455565)) (node (node (lf 120407060603027) (lf 3350935) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996881045) (lf 1474612) (lf 103915996881045) (lf 103915996881045)) (lf 1477224663142154248) (lf 123710025212065)) (node (node (lf 123708011454621) (lf 3457321) (lf 123708011454621) (lf 123708011454621)) (node (lf 136901614182553) (lf 138552693194836) (lf 136901614182553) (lf 136901614182553)) (lf 7449731147) (lf 61030211084331))) (node (node (node (lf 630813) (lf 1657386792527724592) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 3539287) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691372703) (lf 122060287959238)) (node (node (lf 100615582834835) (lf 16980353213) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 3383707) (lf 16040583343) (lf 16040583343)) (lf 46734143692867) (lf 9298154428528259072156)) (node (node (lf 12684861595) (lf 3162383) (lf 12684861595) (lf 12684861595)) (node (lf 105015642742935) (lf 131953610063926) (lf 105015642742935) (lf 105015642742935)) (lf 8560262142083443753096) (lf 8302034753247350751392)) (node (node (lf 11476967587) (lf 3391797) (lf 11476967587) (lf 11476967587)) (node (lf 11584834533905444192282) (lf 136354072559706) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1712209) (lf 62129722712141))) (node (node (node (lf 3422724115) (lf 132506789224625) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 3195235) (lf 129204227498147) (lf 129204227498147)) (lf 35738356260913) (lf 136904298930389)) (node (node (lf 10330320810210796666888) (lf 17114587327) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132504104607919) (lf 125354526933016) (lf 132504104607919) (lf 132504104607919)) (lf 117111747289283) (lf 69825364451359)) (node (node (lf 6375596059) (lf 3227927) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136281) (lf 139650460008506) (lf 66524279136281) (lf 66524279136281)) (lf 129206509461699) (lf 1603340847750594596)) (node (node (lf 99517145063587) (lf 3506491) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723839311901) (lf 1917034) (lf 68723839311901) (lf 68723839311901)) (lf 132506252353743) (lf 110016824881924623630434348))) (node (node (node (lf 46731190542357) (lf 25233924152) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009381) (lf 3309935) (lf 4094009381) (lf 4094009381)) (lf 106115691389089) (lf 52232909905995)) (node (node (lf 119309428007061) (lf 141303956250849) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840803) (lf 125355600674856) (lf 3959840803) (lf 3959840803)) (lf 1468216364308684866) (lf 140202699579551)) (node (node (lf 1318945) (lf 3178785) (lf 1318945) (lf 1318945)) (node (lf 136901614297269) (lf 123158724870216) (lf 136901614297269) (lf 136901614297269)) (lf 14832738507) (lf 136904835899593)) (node (node (lf 30239724216359) (lf 3211591) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472861) (lf 5839151123) (lf 9298240007368016167084)))) (node (node (node (node (lf 1597587) (lf 140203773485231) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145800) (lf 3162451) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 34638576148511) (lf 1761367)) (node (node (lf 1237015) (lf 1794235) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 3506553) (lf 7449468967) (lf 7449468967)) (lf 5033730115) (lf 139103053766813)) (node (node (lf 981886983952629915) (lf 3514795) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103366241058964) (lf 138550545711156) (lf 103366241058964) (lf 103366241058964)) (lf 110514274869385) (lf 141302345490641)) (node (node (lf 1008911880453079196) (lf 3244331) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9150449853405433495704) (lf 125358687682646) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 100949364644900102929465414) (lf 61030076801099))) (node (node (node (lf 1679517) (lf 132507192107185) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 3490139) (lf 1400875) (lf 1400875)) (lf 105015911309487) (lf 122060220711062)) (node (node (lf 118209782161559) (lf 1153060608667254972) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737416622121) (lf 3506559) (lf 35737416622121) (lf 35737416622121)) (lf 55531042021443) (lf 53332690034767)) (node (node (lf 14832378013) (lf 3293455) (lf 14832378013) (lf 14832378013)) (node (lf 855785096552431766) (lf 105565599039546) (lf 855785096552431766) (lf 855785096552431766)) (lf 58829979623499) (lf 9445746396616225063072)) (node (node (lf 29139809902627) (lf 3522869) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738222026797) (lf 1835104) (lf 35738222026797) (lf 35738222026797)) (lf 53331750395977) (lf 59930565189677))) (node (node (node (lf 5570224147) (lf 9445818464107209818288) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 3424613) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35738221944865) (lf 136903762026649)) (node (node (lf 10330428900450345582600) (lf 141304358969585) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132504104607913) (lf 136349643374616) (lf 132504104607913) (lf 132504104607913)) (lf 125907840344261) (lf 123710025195735)) (node (node (lf 86441664369572614550798358) (lf 3408153) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 31339638497305) (lf 119859653066816) (lf 31339638497305) (lf 31339638497305)) (lf 1053962173398221003) (lf 130307766132933)) (node (node (lf 125906229436579) (lf 3350935) (lf 125906229436579) (lf 125906229436579)) (node (lf 95509714830349899919622172) (lf 2080894) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 132506252353737) (lf 132507057873069))) (node (node (node (lf 10182981046451145187346) (lf 136904835801273) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11879686315) (lf 3441009) (lf 11879686315) (lf 11879686315)) (lf 106115557171377) (lf 1558297154224275482)) (node (node (lf 7969822186296669536392) (lf 9482770506747171700960) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638579221) (lf 136350717116456) (lf 31339638579221) (lf 31339638579221)) (lf 118211393167559) (lf 9371954918371161129118)) (node (node (lf 35736342732825) (lf 3326241) (lf 35736342732825) (lf 35736342732825)) (node (lf 101717107875993) (lf 131954818023496) (lf 101717107875993) (lf 101717107875993)) (lf 15906513101) (lf 136905372803241)) (node (node (lf 100616656707747) (lf 3408201) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401697964) (lf 1744981) (lf 9298240007367613317292)))) (node (node (node (node (lf 40134926082057) (lf 1144046262788145326) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 3424597) (lf 128104984289447) (lf 128104984289447)) (lf 69823216672815) (lf 12617996332616565440534)) (node (node (lf 47830836387863) (lf 208915598770236) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 3375485) (lf 11879702695) (lf 11879702695)) (lf 6644359235) (lf 139103322218701)) (node (node (lf 1946378261) (lf 3211529) (lf 1946378261) (lf 1946378261)) (node (lf 34638307680279) (lf 109963377180726) (lf 34638307680279) (lf 34638307680279)) (lf 128107132035269) (lf 141302345474265)) (node (node (lf 6644080675) (lf 3522861) (lf 6644080675) (lf 6644080675)) (node (lf 33539064487979) (lf 136353804124246) (lf 33539064487979) (lf 33539064487979)) (lf 16040730831) (lf 13355938164705535279146))) (node (node (node (lf 148439304618014) (lf 132507191877809) (lf 148439304618014) (lf 148439304618014)) (node (lf 32438747488291) (lf 3342687) (lf 32438747488291) (lf 32438747488291)) (lf 7084410014100092207262) (lf 119311441764505)) (node (node (lf 118209782210711) (lf 210015244632126) (lf 118209782210711) (lf 118209782210711)) (node (lf 62125695672361) (lf 100065759117336) (lf 62125695672361) (lf 62125695672361)) (lf 55531042086981) (lf 69825498701911)) (node (node (lf 8117414157133615939732) (lf 3178773) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772813353) (lf 119859250413626) (lf 31339772813353) (lf 31339772813353)) (lf 12175328513094859710530) (lf 7181459523)) (node (node (lf 29140078370853) (lf 3506487) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064504349) (lf 138553498501216) (lf 33539064504349) (lf 33539064504349)) (lf 12396644407632502292552) (lf 62129722662989))) (node (node (node (lf 10403094675) (lf 811059) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 3359083) (lf 1417261) (lf 1417261)) (lf 11806208975238779502624) (lf 136903761928345)) (node (node (lf 119307280507029) (lf 141304358904001) (lf 119307280507029) (lf 119307280507029)) (node (lf 1080969475564863656) (lf 100066832859176) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1026932878649893058) (lf 123710025162959)) (node (node (lf 14966595743) (lf 3522841) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023593) (lf 128655746220096) (lf 66524816023593) (lf 66524816023593)) (lf 5167996997) (lf 129757943210180)) (node (node (lf 125906229502117) (lf 3473729) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472891) (lf 139653681234026) (lf 139101174472891) (lf 139101174472891)) (lf 1080987069898670280) (lf 139104396091621))) (node (node (node (lf 117108257235091) (lf 136904768684216) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 3359091) (lf 12685025453) (lf 12685025453)) (lf 141300197728433) (lf 14967087323)) (node (node (lf 50031738724379) (lf 9482770504547611443392) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661720085) (lf 102266661453876) (lf 33538661720085) (lf 33538661720085)) (lf 117661570236615) (lf 53332689952801)) (node (node (lf 10625612834976808796184) (lf 3309861) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115288703129) (lf 117661971955796) (lf 106115288703129) (lf 106115288703129)) (lf 8707854109071898132676) (lf 1117024664621449384)) (node (node (lf 100066833784994) (lf 3162443) (lf 100066833784994) (lf 100066833784994)) (lf 9298023808193998979228) (lf 1531270608053633044) (lf 62129856929839)))) (node (node (node (node (lf 11275534473) (lf 1657386792662171728) (lf 11275534473) (lf 11275534473)) (node (lf 128104984289445) (lf 3359063) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405487) (lf 12617996332616565440534)) (node (node (lf 10256632915856673923090) (lf 17249050861) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12819226795) (lf 3473789) (lf 12819226795) (lf 12819226795)) (lf 13624729795) (lf 9298167940976811344076)) (node (node (lf 4093878293) (lf 3244301) (lf 4093878293) (lf 4093878293)) (node (lf 11437233557518980268054) (lf 123157516910646) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7969930299079227113608) (lf 141302345474209)) (node (node (lf 3422904355) (lf 3211569) (lf 3422904355) (lf 3422904355)) (node (lf 11584834534455804051498) (lf 125358956118106) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14966972615) (lf 1071986469458493610))) (node (node (node (lf 13825851550) (lf 141303419347121) (lf 13825851550) (lf 13825851550)) (node (lf 10994736874783114616866) (lf 3473761) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9371810785588483047582) (lf 136903762043081)) (node (node (lf 1253401) (lf 1720444884026638398) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333678124) (lf 116558433779736) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 11953940565911115702338) (lf 52232909938767)) (node (node (lf 4228128799) (lf 3293461) (lf 4228128799) (lf 4228128799)) (node (lf 35737953558553) (lf 128655343566906) (lf 35737953558553) (lf 35737953558553)) (lf 120410282221763) (lf 59930162520133)) (node (node (lf 10773132750418941878306) (lf 3309881) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 35738221977645) (lf 131956697071716) (lf 35738221977645) (lf 35738221977645)) (lf 114912858317001) (lf 68726792429645))) (node (node (node (lf 29138736029715) (lf 3080313) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234859) (lf 3195245) (lf 7315234859) (lf 7315234859)) (lf 106115691421873) (lf 9150562459341049888920)) (node (node (lf 88520954912905) (lf 141304224751809) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187603) (lf 116559507521576) (lf 3557187603) (lf 3557187603)) (lf 1630279) (lf 140202833862815)) (node (node (lf 12819095703) (lf 3277083) (lf 12819095703) (lf 12819095703)) (node (lf 94300641436780481776779288) (lf 139650862661696) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 7315497029) (lf 1062977070777794724)) (node (node (lf 1026919682631049378) (lf 3195205) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115557138605) (lf 138555109113976) (lf 106115557138605) (lf 106115557138605)) (lf 5704933443) (lf 139104396091565))) (node (node (node (lf 99516339658901) (lf 2072811) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906349229) (lf 3506547) (lf 15906349229) (lf 15906349229)) (lf 7121298999747529801888) (lf 123709890978005)) (node (node (lf 10404368998033204142098) (lf 3219847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464594523139899412) (lf 117659824472116) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 40136939708425) (lf 1585320401457250336)) (node (node (lf 123705863954585) (lf 3309863) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614280857) (lf 1736788) (lf 136901614280857) (lf 136901614280857)) (lf 6376005711) (lf 9150666052578913616040)) (node (node (lf 26940786663461) (lf 3293515) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244511) (lf 121510599237781) (lf 69826438324271))))) (node (node (node (node (node (lf 548899) (lf 132507192090799) (lf 548899) (lf 548899)) (node (lf 89462576903014139050622984) (lf 3178833) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823350956079) (lf 118761551593620)) (node (node (lf 954848893111279762) (lf 2089147) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228243499) (lf 3424633) (lf 4228243499) (lf 4228243499)) (lf 9445602263833815416992) (lf 139103053766869)) (node (node (lf 120407194820755) (lf 3416479) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442524836) (lf 128654940913716) (lf 103366442524836) (lf 103366442524836)) (lf 1477224663142137864) (lf 123710025179345)) (node (node (lf 123708011454617) (lf 3522857) (lf 123708011454617) (lf 123708011454617)) (node (lf 7084382990303170461848) (lf 139652204838996) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 6375989319) (lf 59930565173323))) (node (node (node (lf 630829) (lf 132507192107241) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 3359067) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117047) (lf 122060287959190)) (node (node (lf 118207768879251) (lf 141304224653533) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 3408255) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55530236715075) (lf 9298167940976408625308)) (node (node (lf 14832345243) (lf 3211535) (lf 14832345243) (lf 14832345243)) (node (lf 104465954168998) (lf 136351656640566) (lf 104465954168998) (lf 104465954168998)) (lf 1663051) (lf 9445746397716005191840)) (node (node (lf 11476983971) (lf 3424565) (lf 11476983971) (lf 11476983971)) (node (lf 855787295844155546) (lf 138553095848026) (lf 855787295844155546) (lf 855787295844155546)) (lf 53331750412361) (lf 62129722712109))) (node (node (node (lf 5570207763) (lf 9445818464107210014928) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 3228003) (lf 102816082649251) (lf 102816082649251)) (lf 35738356260897) (lf 123709622493337)) (node (node (lf 10330428900450345598996) (lf 1153061708313116862) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751766697) (lf 1245208) (lf 106114751766697) (lf 106114751766697)) (lf 125907840311491) (lf 69825364418639)) (node (node (lf 4228112407) (lf 3277079) (lf 4228112407) (lf 4228112407)) (node (lf 35737953542185) (lf 109964048269376) (lf 35737953542185) (lf 35737953542185)) (lf 129207314800843) (lf 1603336999258325028)) (node (node (lf 125905424130211) (lf 3522875) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570810925) (lf 1966192) (lf 68723570810925) (lf 68723570810925)) (lf 123709085556937) (lf 132507057873125))) (node (node (node (lf 46732801155093) (lf 141303956185305) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234853) (lf 3342703) (lf 7315234853) (lf 7315234853)) (lf 141300197744825) (lf 52232909905947)) (node (node (lf 6789122479188201341064) (lf 141303956250817) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 1376296) (lf 3959840787) (lf 3959840787)) (lf 1468220762757849154) (lf 9371954918371161194702)) (node (node (lf 35736342749209) (lf 3211553) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719529) (lf 125357748158536) (lf 106115288719529) (lf 106115288719529)) (lf 15906480331) (lf 136904835899561)) (node (node (lf 1324083581899038754) (lf 3227975) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 139100905971885) (lf 6107586627) (lf 8855504637150434525356)))) (node (node (node (node (lf 1597603) (lf 1144046262788374734) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218129416) (lf 3277139) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 69823216705591) (lf 52232641470487)) (node (node (lf 30238247673875) (lf 1144052859522465978) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449600047) (lf 3539321) (lf 7449600047) (lf 7449600047)) (lf 5570601027) (lf 123709890928845)) (node (node (lf 981886983818403986) (lf 3547567) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846777897163456660) (lf 139650057355316) (lf 846777897163456660) (lf 846777897163456660)) (lf 128107132035271) (lf 123710025113761)) (node (node (lf 1335331) (lf 3260715) (lf 1335331) (lf 1335331)) (node (lf 1531963) (lf 1753174) (lf 1531963) (lf 1531963)) (lf 14027448523) (lf 61030076801067))) (node (node (node (lf 1679533) (lf 141303419363561) (lf 1679533) (lf 1679533)) (node (lf 58827026571307) (lf 3539291) (lf 58827026571307) (lf 58827026571307)) (lf 140200551866551) (lf 123709622509781)) (node (node (lf 100615985488019) (lf 2089087) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695688745) (lf 3539327) (lf 62125695688745) (lf 62125695688745)) (lf 46734412161093) (lf 69825498701915)) (node (node (lf 12684861589) (lf 3326223) (lf 12684861589) (lf 12684861589)) (node (lf 104465886920854) (lf 109963645616186) (lf 104465886920854) (lf 104465886920854)) (lf 58829979639883) (lf 7181475939)) (node (node (lf 55528088969251) (lf 3359031) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738222026781) (lf 128657893703776) (lf 35738222026781) (lf 35738222026781)) (lf 62127843418185) (lf 68726792478797))) (node (node (node (lf 3422773267) (lf 9445818464106941382832) (lf 3422773267) (lf 3422773267)) (node (lf 1053944579064430763) (lf 3457381) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 96716463925156082222497824) (lf 136904298930377)) (node (node (lf 88520954929301) (lf 141304358969569) (lf 88520954929301) (lf 88520954929301)) (node (lf 864788446912544936) (lf 138548666662936) (lf 864788446912544936) (lf 864788446912544936)) (lf 125908377215173) (lf 123710025195727)) (node (node (lf 10805829787) (lf 3424537) (lf 10805829787) (lf 10805829787)) (node (lf 66524279119913) (lf 123158187999296) (lf 66524279119913) (lf 66524279119913)) (lf 1053962173263995074) (lf 130307766132901)) (node (node (lf 99517413531813) (lf 3375425) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557187765) (lf 131957099724906) (lf 106115557187765) (lf 106115557187765)) (lf 1008921229322191048) (lf 139104127639781))) (node (node (node (lf 10182981059645553156114) (lf 140754200363224) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11611234469) (lf 3457393) (lf 11611234469) (lf 11611234469)) (lf 106115557171361) (lf 1558297154224209946)) (node (node (lf 7969822190145161576584) (lf 9482770506747171700928) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661834773) (lf 138549740404776) (lf 33538661834773) (lf 33538661834773)) (lf 118211393151171) (lf 9371954918370892693662)) (node (node (lf 53328528777241) (lf 3391779) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614297257) (lf 136352864600136) (lf 136901614297257) (lf 136901614297257)) (lf 14832738501) (lf 132506789159081)) (node (node (lf 100617059377319) (lf 3424585) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401697948) (lf 46734814781461) (lf 1957999)))) (node (node (node (node (lf 145138219417609) (lf 1144045712696787118) (lf 145138219417609) (lf 145138219417609)) (node (lf 128105521160359) (lf 3473749) (lf 128105521160359) (lf 128105521160359)) (lf 69823216672799) (lf 1540282755446358038)) (node (node (lf 47832447000599) (lf 25502392380) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819243183) (lf 3391869) (lf 12819243183) (lf 12819243183)) (lf 6644392003) (lf 139103322218653)) (node (node (lf 4093878299) (lf 3227913) (lf 4093878299) (lf 4093878299)) (node (lf 34638307581975) (lf 116560447045686) (lf 34638307581975) (lf 34638307581975)) (lf 128107668906181) (lf 123709890961569)) (node (node (lf 2886000675) (lf 3440943) (lf 2886000675) (lf 2886000675)) (node (lf 33539064487963) (lf 138552827412566) (lf 33539064487963) (lf 33539064487963)) (lf 13893198023) (lf 13355929156955920744490))) (node (node (node (lf 1433759) (lf 141303419347177) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 3375457) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588751548590) (lf 123709622509769)) (node (node (lf 819742003801809042) (lf 210015244501054) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 62126769446957) (lf 102264782405656) (lf 62126769446957) (lf 62126769446957)) (lf 11953868503918762827842) (lf 53332690001951)) (node (node (lf 1302559) (lf 3195157) (lf 1302559) (lf 1302559)) (node (lf 31339772813337) (lf 123157785346106) (lf 31339772813337) (lf 31339772813337)) (lf 12175328519692063694914) (lf 7181459491)) (node (node (lf 55528357437477) (lf 3522871) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570860085) (lf 139653010145376) (lf 68723570860085) (lf 68723570860085)) (lf 12396716465226540220488) (lf 62129722662957))) (node (node (node (lf 10403111059) (lf 679987) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 3391851) (lf 3288703019) (lf 3288703019)) (lf 11806208975238511067168) (lf 9150593986187843240136)) (node (node (lf 101715631349911) (lf 141304358772929) (lf 101715631349911) (lf 101715631349911)) (node (lf 3691421747) (lf 102265856147496) (lf 3691421747) (lf 3691421747)) (lf 1026937276696404162) (lf 140202833862871)) (node (node (lf 10671579287) (lf 3162395) (lf 10671579287) (lf 10671579287)) (node (lf 66524816023577) (lf 131954281152576) (lf 66524816023577) (lf 66524816023577)) (lf 7315497035) (lf 129757943210148)) (node (node (lf 810742502202319010) (lf 3522881) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 103916399665325) (lf 136355548954736) (lf 103916399665325) (lf 103916399665325)) (lf 1080987069898653896) (lf 132507057823949))) (node (node (node (lf 99516339626131) (lf 1153058409375531192) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906250925) (lf 3391859) (lf 15906250925) (lf 15906250925)) (lf 141300197728417) (lf 14967070923)) (node (node (lf 50031738740763) (lf 3162371) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782372) (lf 105565196386356) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 117661570228418) (lf 193520556818512)) (node (node (lf 10625756950164884652056) (lf 3162407) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 136902151184565) (lf 119860995244116) (lf 136902151184565) (lf 136902151184565)) (lf 1695823) (lf 1080992018976014504)) (node (node (lf 100067236446375) (lf 3195211) (lf 100067236446375) (lf 100067236446375)) (lf 1564735) (lf 1531270608053633044) (lf 69826572574799)))) (node (node (node (node (lf 13423018121) (lf 1657386792662171696) (lf 13423018121) (lf 13423018121)) (node (lf 128104447385737) (lf 3408215) (lf 128104447385737) (lf 128104447385737)) (lf 106115691405471) (lf 122610110881943)) (node (node (lf 10256777031044749778962) (lf 17249050845) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16040452267) (lf 3506557) (lf 16040452267) (lf 16040452267)) (lf 111063963566275) (lf 8265136760400524181660)) (node (node (lf 10478020867438799962132) (lf 3260685) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11437260579666835849238) (lf 125356540198966) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8560226109437932765320) (lf 123709622460577)) (node (node (lf 6644129827) (lf 3244337) (lf 6644129827) (lf 6644129827)) (node (lf 11584834534455804051482) (lf 1785946) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 16040714439) (lf 1941613))) (node (node (node (lf 1204243) (lf 132507057660081) (lf 1204243) (lf 1204243)) (node (lf 96218878664867) (lf 3490145) (lf 96218878664867) (lf 96218878664867)) (lf 9371806279240076607646) (lf 119311441666201)) (node (node (lf 18143619768341) (lf 17249067231) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783085) (lf 117657945423896) (lf 106114751783085) (lf 106114751783085)) (lf 112713432342723) (lf 69825364451415)) (node (node (lf 6375612447) (lf 3326229) (lf 6375612447) (lf 6375612447)) (node (lf 66524816023607) (lf 131953878499386) (lf 66524816023607) (lf 66524816023607)) (lf 129206375243971) (lf 55531981545509)) (node (node (lf 10773348923201055662114) (lf 3359035) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738221977629) (lf 136354743648356) (lf 35738221977629) (lf 35738221977629)) (lf 132505178595533) (lf 68726792429613))) (node (node (node (lf 46730922074131) (lf 25233924152) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 3244397) (lf 3288703013) (lf 3288703013)) (lf 106115691421857) (lf 9150593986187843141784)) (node (node (lf 101715631349909) (lf 141304224686305) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959873587) (lf 117659019165736) (lf 3959873587) (lf 3959873587)) (lf 47833655337027) (lf 122610245099727)) (node (node (lf 14966579351) (lf 3490077) (lf 14966579351) (lf 14966579351)) (node (lf 106115288719541) (lf 116561655005256) (lf 106115288719541) (lf 106115288719541)) (lf 12249124497688531386436) (lf 136905372803301)) (node (node (lf 1368103) (lf 3227973) (lf 1368103) (lf 1368103)) (node (lf 106115557138589) (lf 139654620758136) (lf 106115557138589) (lf 106115557138589)) (lf 5704933395) (lf 139104127590605))) (node (node (node (lf 117108525703317) (lf 2072795) (lf 117108525703317) (lf 117108525703317)) (node (lf 8707709976289488486564) (lf 3539315) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9445602264933595545776) (lf 123709890977997)) (node (node (lf 87421711769747) (lf 3227907) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608667668) (lf 119858847760436) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 44535120437257) (lf 193520556703776)) (node (node (lf 123708011454623) (lf 3375401) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288604825) (lf 128657088397396) (lf 106115288604825) (lf 106115288604825)) (lf 7449747535) (lf 1925227)) (node (node (lf 22542605918217) (lf 3342667) (lf 22542605918217) (lf 22542605918217)) (lf 69823350956091) (lf 119311307415701) (lf 13503521126143666798638))))) (node (node (node (node (node (lf 141841429446674) (lf 140203907735759) (lf 141841429446674) (lf 141841429446674)) (node (lf 10920724719606218145828) (lf 3211601) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 69823350956063) (lf 120960574849172)) (node (node (lf 954862087519248530) (lf 1925339) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449468971) (lf 3449251) (lf 7449468971) (lf 7449468971)) (lf 1597507) (lf 121510733455517)) (node (node (lf 837756402579759250) (lf 3449251) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366442524820) (lf 131953475846196) (lf 103366442524820) (lf 103366442524820)) (lf 114912455614661) (lf 141302345490649)) (node (node (lf 864779649745649816) (lf 3162411) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9150449853405433594024) (lf 119861129461846) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 7449731143) (lf 59930565173291))) (node (node (node (lf 147339658756124) (lf 141303419363565) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118009301034123400) (lf 3391835) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200686117039) (lf 118761685827734)) (node (node (lf 100615985504407) (lf 141304224653501) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 3441023) (lf 1450033) (lf 1450033)) (lf 46734412128323) (lf 1826911)) (node (node (lf 10805813397) (lf 3244303) (lf 10805813397) (lf 10805813397)) (node (lf 104465954168982) (lf 138550679928886) (lf 104465954168982) (lf 104465954168982)) (lf 50032947060803) (lf 9445746397716005126304)) (node (node (lf 93469629776035) (lf 3473717) (lf 93469629776035) (lf 93469629776035)) (node (lf 1548349) (lf 139652607492186) (lf 1548349) (lf 1548349)) (lf 62127843434569) (lf 68726792478821))) (node (node (node (lf 1812127763) (lf 9445818464107210014896) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 3375461) (lf 129204361715875) (lf 129204361715875)) (lf 35738356228129) (lf 136903762026697)) (node (node (lf 10330428896601853558792) (lf 141304359002361) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030833321) (lf 128653061865496) (lf 132503030833321) (lf 132503030833321)) (lf 125908377182403) (lf 69825364418591)) (node (node (lf 6375596055) (lf 3326231) (lf 6375596055) (lf 6375596055)) (node (lf 35737953542169) (lf 116561118134336) (lf 35737953542169) (lf 35737953542169)) (lf 981897982156300482) (lf 13134568224772871192612)) (node (node (lf 99517413499043) (lf 3277117) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570810909) (lf 2031736) (lf 68723570810909) (lf 68723570810909)) (lf 132505178579145) (lf 139104396091627))) (node (node (node (lf 46732801187861) (lf 141303956185273) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315365933) (lf 3375473) (lf 7315365933) (lf 7315365933)) (lf 106115691323553) (lf 50033349713947)) (node (node (lf 7969714099905612644488) (lf 141303956119745) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482805) (lf 128654135607336) (lf 1482805) (lf 1482805)) (lf 113812943986883) (lf 8265145767599913156766)) (node (node (lf 53328528793625) (lf 3277089) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288719513) (lf 1638472) (lf 106115288719513) (lf 106115288719513)) (lf 14027432133) (lf 128108474212521)) (node (node (lf 1324087980348203042) (lf 3342663) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 139100905971869) (lf 6107586579) (lf 9298240007368015970476)))) (node (node (node (node (lf 13020446866) (lf 1144046262788374702) (lf 13020446866) (lf 13020446866)) (node (lf 97318121824421) (lf 3375445) (lf 97318121824421) (lf 97318121824421)) (lf 69823216705583) (lf 52232641372183)) (node (node (lf 47830433718291) (lf 2072701) (lf 47830433718291) (lf 47830433718291)) (node (lf 91277957943850287122169894) (lf 3187075) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6644342851) (lf 139103322218709)) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (lf 128106595147913) (lf 141302345490593)) (node (node (lf 2617548835) (lf 3309867) (lf 2617548835) (lf 2617548835)) (node (lf 34638710399019) (lf 128657222615126) (lf 34638710399019) (lf 34638710399019)) (lf 14027448519) (lf 13355938164705535475786))) (node (node (node (lf 13691617436) (lf 132507192074449) (lf 13691617436) (lf 13691617436)) (node (lf 32438613270563) (lf 3277151) (lf 32438613270563) (lf 32438613270563)) (lf 140200551833775) (lf 119311441764553)) (node (node (lf 118208171532435) (lf 69826438225983) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446959) (lf 92369177608216) (lf 62126769446959) (lf 62126769446959)) (lf 55530505183301) (lf 53332690034719)) (node (node (lf 14832345237) (lf 3391763) (lf 14832345237) (lf 14832345237)) (node (lf 1515577) (lf 116560715481146) (lf 1515577) (lf 1515577)) (lf 58829979607107) (lf 6778806339)) (node (node (lf 55528357404707) (lf 3408183) (lf 55528357404707) (lf 55528357404707)) (node (lf 68723839311931) (lf 131956428636256) (lf 68723839311931) (lf 68723839311931)) (lf 62128917192781) (lf 68726792478765))) (node (node (node (lf 82814444134824463330082835) (lf 9445818463007429755056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944578930204834) (lf 3506533) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11806208975238779568176) (lf 123709622395033)) (node (node (lf 84122774184073) (lf 141304358969537) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080961229026328744) (lf 139648178307096) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 125908377247941) (lf 140202833862875)) (node (node (lf 10805829783) (lf 3473689) (lf 10805829783) (lf 10805829783)) (node (lf 66524279119897) (lf 125357211287616) (lf 66524279119897) (lf 66524279119897)) (lf 1679437) (lf 128108474179749)) (node (node (lf 125905692598437) (lf 3408193) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557187757) (lf 136355146301546) (lf 106115557187757) (lf 106115557187757)) (lf 1080978823360118984) (lf 130307900350669))) (node (node (node (lf 86321931657363) (lf 140754200363192) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992683) (lf 3482023) (lf 12684992683) (lf 12684992683)) (lf 141300197728441) (lf 1558295504352788506)) (node (node (lf 7969822190145161560200) (lf 9482770506747171569856) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 29140480991253) (lf 139649252048936) (lf 29140480991253) (lf 29140480991253)) (lf 113263121064130) (lf 9371950412022486253726)) (node (node (lf 53330676293661) (lf 3178789) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614297241) (lf 138551887888456) (lf 136901614297241) (lf 136901614297241)) (lf 15906480325) (lf 136904835670185)) (node (node (lf 100617059360931) (lf 3457353) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401632412) (lf 186922681647172) (lf 69826572574827)))) (node (node (node (node (lf 145140366901257) (lf 1974385) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104447402121) (lf 3490133) (lf 128104447402121) (lf 128104447402121)) (lf 96111964126363120197550110) (lf 1540278906820018198)) (node (node (lf 47832446984211) (lf 208915598770236) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040468655) (lf 3416479) (lf 16040468655) (lf 16040468655)) (lf 13356277955) (lf 139103053717709)) (node (node (lf 2214830101) (lf 3178765) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835947558) (lf 117659958689846) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 128106595131529) (lf 141302345474257)) (node (node (lf 3422871587) (lf 3457327) (lf 3422871587) (lf 3422871587)) (node (lf 34638576115755) (lf 139652339056726) (lf 34638576115755) (lf 34638576115755)) (lf 14966972619) (lf 13355938164155175485482))) (node (node (node (lf 1695903) (lf 132507057856721) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 3408225) (lf 58827831861283) (lf 58827831861283)) (lf 9371810785588751548574) (lf 136904298930391)) (node (node (lf 963857191877664914) (lf 1720444884026638398) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 62126769446953) (lf 105563317338136) (lf 62126769446953) (lf 62126769446953)) (lf 11953940561512800755778) (lf 69825498701903)) (node (node (lf 2214846491) (lf 3227925) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136309) (lf 125356808634426) (lf 66524279136309) (lf 66524279136309)) (lf 113813212455107) (lf 13060772240729089523746)) (node (node (lf 55528894308389) (lf 3178809) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570860077) (lf 1867876) (lf 68723570860077) (lf 68723570860077)) (lf 12396716473473078771788) (lf 68727060930637))) (node (node (node (lf 84672462880915) (lf 203416228479026) (lf 84672462880915) (lf 84672462880915)) (node (lf 3020251173) (lf 3441003) (lf 3020251173) (lf 3020251173)) (lf 11806208974138999439392) (lf 8265118743802991411352)) (node (node (lf 119307817394327) (lf 141304224751857) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959857203) (lf 105564391079976) (lf 3959857203) (lf 3959857203)) (lf 1026937276964839618) (lf 123710025162911)) (node (node (lf 12819095707) (lf 3195163) (lf 12819095707) (lf 12819095707)) (node (lf 66524279021593) (lf 136352327729216) (lf 66524279021593) (lf 66524279021593)) (lf 5436448837) (lf 127558718357668)) (node (node (lf 1026915284316102818) (lf 3547567) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 103916399665309) (lf 138554572243056) (lf 103916399665309) (lf 103916399665309)) (lf 5839167571) (lf 132507057823917))) (node (node (node (lf 117108525670547) (lf 1153058409375531192) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992677) (lf 3424627) (lf 12684992677) (lf 12684992677)) (lf 106115288670369) (lf 14967070875)) (node (node (lf 50031738707987) (lf 3187075) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782356) (lf 109963242962996) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1646665) (lf 193520556818464)) (node (node (lf 10625756967207516225564) (lf 3211559) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 101716973658265) (lf 123159530176596) (lf 101716973658265) (lf 101716973658265)) (lf 5436465227) (lf 1117020815994978472)) (node (node (lf 100067236438178) (lf 3244363) (lf 100067236438178) (lf 100067236438178)) (lf 35738356244535) (lf 186922681532436) (lf 69826572574767)))) (node (node (node (node (lf 13423149193) (lf 13577312605488510795824) (lf 13423149193) (lf 13423149193)) (node (lf 6789194545579406164104) (lf 3424599) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117051) (lf 119311441649815)) (node (node (lf 10256777044239291965458) (lf 16980484317) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12819226791) (lf 3539325) (lf 12819226791) (lf 12819226791)) (lf 1613893) (lf 9298167940976811344028)) (node (node (lf 10805813403) (lf 3293453) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579116744491030) (lf 1490998) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8560262138234951729288) (lf 141302345441441)) (node (node (lf 87650737709102135901454371) (lf 3309873) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11584834534455803985946) (lf 128657491050586) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 16040845519) (lf 62129722712165))) (node (node (node (lf 1543675923) (lf 141303419314385) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 3514795) (lf 102816082665643) (lf 102816082665643)) (lf 1581121) (lf 136903762043033)) (node (node (lf 31338296188951) (lf 141304358756543) (lf 31338296188951) (lf 31338296188951)) (node (lf 106114751783081) (lf 119856968712216) (lf 106114751783081) (lf 106114751783081)) (lf 117111478853827) (lf 52232909938719)) (node (node (lf 2080595991) (lf 3162391) (lf 2080595991) (lf 2080595991)) (node (lf 31339772715033) (lf 136351925076026) (lf 31339772715033) (lf 31339772715033)) (lf 129207314784459) (lf 59930162274341)) (node (node (lf 10773348927599370608674) (lf 3391803) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 68723839311925) (lf 138553766936676) (lf 68723839311925) (lf 68723839311925)) (lf 123709085573321) (lf 110016824881924623630630956))) (node (node (node (lf 46732801122323) (lf 25233924152) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094042157) (lf 3342701) (lf 4094042157) (lf 4094042157)) (lf 141300197744829) (lf 9150593986187708924056)) (node (node (lf 119307817394325) (lf 141304224686273) (lf 119307817394325) (lf 119307817394325)) (node (lf 3691405347) (lf 119858042454056) (lf 3691405347) (lf 3691405347)) (lf 47834058006599) (lf 122610245099679)) (node (node (lf 14966841503) (lf 3408159) (lf 14966841503) (lf 14966841503)) (node (lf 101717107974313) (lf 117661166649416) (lf 101717107974313) (lf 101717107974313)) (lf 14027432139) (lf 132506789388489)) (node (node (lf 25841275035683) (lf 3342661) (lf 25841275035683) (lf 25841275035683)) (node (lf 139101174472885) (lf 139654889193596) (lf 139101174472885) (lf 139101174472885)) (lf 6107619411) (lf 139104127590573))) (node (node (node (lf 117110136316053) (lf 2072763) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 3252619) (lf 3288719399) (lf 3288719399)) (lf 9445602264933595545760) (lf 139103322218715)) (node (node (lf 120407194837147) (lf 3260675) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447573) (lf 123157382692916) (lf 103916265447573) (lf 103916265447573)) (lf 1477224663142154308) (lf 123710025212113)) (node (node (lf 106113677893785) (lf 3408169) (lf 106113677893785) (lf 106113677893785)) (node (lf 136902151184553) (lf 131955623329876) (lf 136902151184553) (lf 136902151184553)) (lf 5302214727) (lf 61030211084387)) (node (node (lf 31339370061861) (lf 3457357) (lf 31339370061861) (lf 31339370061861)) (lf 35738356211759) (lf 121510330671253) (lf 13503584177088541343790))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xefc1a48cce9beb0e9c6f9cd91112937c6665885e97eb2fd45424def8bae37b603285f09bd712c43a04de9869e217a47bcc950e8123d647b88f49bcf1e9c4484de590b601946f1ca8b193217c26f0c4250905377e1df88949bbb019417b4ddb8e8237665fa8a4a9baf1e846eac8911b23364454a4dd38e8229342f74dd180661ff44958a3114c5373e11882370cd619a407980f71b9b14bc2958c089b9732143a14dc987fa22da6e3c065036e0d2c17c49f3951e27ca1f6c4990ac2135a1f5c3ed00520faa6e2c8951526370e4878aa11801370617c82fb065e0e9c2424d398b9234e2650c3e3194136fe2b585670ea536f61b283249b77060c34a87249b7315c401786950fd136de07f86789b6b15b42684db39b662d8c31b8b5e9b6718ec3268b889b6315b426b4daf869636b600980ca8d172e5c3188b848d131a2c3444a53921e294c539878f0cc6215a6d5c37d030a03b26d4c64f0e51369e1ef83069b4b18cc3134da38da61c826d0c2cb08f9367e1a4885e9b3b30c442d4d9b920a28dc37b4d9983d208926cbc1eb065136562f98d93942236464828d8f9506216a6c6cd0510b527be53789ee9b171b4c6c4c4eb0c51361e3ce87529b0b1c3c0764d838d521bda6c0c4cd0c1135fe2068d2c9afb32245414d7b84ee00ba6bcc403116535de1bd88709aeb0dec4374d73865e21c26b8c1dd065135be4488d6d99022a4a6b5c63f10e535a63ce881e9acf1acc6b2c4031169358e63786109ac32a1c50f4d5f9546286a4e4c2b70419105e0198417125229844e44d5d83a21d843aa4d5b89da131467a493f927e2a3c4b14d178af6345a6acc37119cd32b61b88cac9aaf0afc23d4d55879a0c126a9c371059611ea496ca33120700cc481892c9aa30ed41ce4d4f8b621bea6a6ca11152e28da6a5c36310e5352624b84ee9a8f1f540174985921a26124c0ca87130135166408a469a8734cc44a4d41992a316269fc4cd0ea534f63ec87db024e00ba69dc7d9109d34e63ea884e9a6f07741044d0f8fb2343a69ac425196534ce5f989a49a632fcc5094d2f88320c9a696c6b3116934ae4598c0398062a82694c8b11a4f320451a4d25853e00ea691c9071471348650b889512162a7260bcc171541347e36087f9117534761b188709a37268c4e74d1992162a2c42f4d178afa22c268ac37510e1268e54b89a29a27327c4584d118d961892524ca971491343e3ed802e9a1b2a2c4a8ca3f12a1342e3b4886c9a1313243004d07935a2a8c4e64d05920e2a124aaca8f12a9340e3538cea9a03241c542885c99ff1dbc6434cfd916a16244594cfb8dc200ea67cc03301f624944abca9112ad33de67589a099eb14dc24e4cf390be33c664188b499df18442c388b099db1fd44584ceb921e2a8445a4ce987be0d7423f4ce78596120a672caa1121e299c40e49839306113c48489d299c7133c0174ce18bae17ca66fc363064d33761d7889499b724244c14cd990ae26845518a7299af130c3004cd58fbe00ba669c37f10dd33460d1824a999f2184666c89519972a0c664ca971529331e4828a951129331631b8cc391ce21b2660cc81134132fe3188872997b18c44384c3398662a8265dc37510dd32e631d886c996f1ab445a4cb58d4e1892659c35d064d32c636a862498eb31d41044caf8dbe18aa656c2cb090932ae63182f49953243c55088b2935724344d54ca7901200ea652ca11120a328e541885e99430f840174c9f9906217a64ec35f0651326e2f98c999216285a64bc8db10e132562f98a4d949a29bc50a4c938be6324617c8c8f942e323651f89a8991727ac644ca97142127a664089e8990f0de44394c85984a269a641ca8119032a8c5504c7f9862218263eca85150e29aa4bcca7f12f131ee46d8c7986d221ba4dec90f137931d64c1890918e931de3af84cd0a4531d6544886093e3242c4f84c738c8e21b2638c8bb18df287c5438aa698db0dd4635c8e510dd31a649389e594fe2792633c62f0c4d319646a86350daa1ca2631c861185f30bc4d14c6186c60ca262fc8e310d931764ad898d94c2263262dc2d7076a0bd262cc4b10e89315e466865110e1315603c860298a7133c2fe8c518616313e1ee8c4d87b600ba625c5d910ad31263188624988f0b545508aa7121e241c4d089cd13620bdc22880bd063131164f98a8f13b1310e3ab87550ade1f5c0174c418eae1d542b784d0987f167461b4c3d8e5a1e7c3c84c3b952630e65518a52986f0a8c01d4c358e5a1e5a619caa312f930c65248c2f952e2a0a616cac100ca2bfa615c0590be130a602c82f8984f1d04612c9091499308e04a83189843305c50d4c1f920a268c17b4c1d91f6017c60dc8f9000d30664828a110be1305e4878a0e982b1d643a9876503a91a26344802e982715940174c11924a303e01388fb1231303647b805f11eb23d40034c0b80be019c604c007004e23d45478916980f2a8c4d64c059436300e4878a8110b5300620688b297ff1ec45fec3bf11252fee2588b6297f3001c01988f9152224925fbc92500652fd64488bf3920e2a625f8c85710ba29cc5518a8097df0dac0764bed8156189a5f5c07f0c092f9e19e885e97cb07443ab4be397c62f945f381d117d32c441a98ad297cf2f941a0833d03a22b5a5f2c32f060a2f8e5f18b1106922bc25f1c337067a2bd25f0c121005d) (ReplayFast.packedGroup 6 0x1eb40134fc7898212727e2c4cb0eb53f0e54a8a829f83177c5b94fbf8b921c9a7dec805100600ea7ddc7c90f9600ba491c92300653ee62818505091212ea7dbc3c711290a2e146828b062d3ed620a8fb38d7222d27d8c061078e0bda48fc0271462247a7d7c6bd1f5b177c3084fab8f3a1d627d4c7a111253e9e38e884e9f4b211c2b5884c9d6716c47598e329f470a9c1144a6d94da29bc51d4fa1999228727cfc63710e13e7631f88709f3739346b68ec691f323e40034f99804e12d448d89dd94fe27727cbc28104fe0c5a7cac8551cc1276e54889da9f271dbc3298876943f2a1c50f86149f231dbc4374f8f8346076a7c6c01901c93e2e00c865301d93e2604a8aba9f0f35b44494a95952e2a544494f85829e02e27c1c65310e53e062b287e690eb1dbc31d88749eff1a9c4584f7d83a235527bdc6a70c4525264a480c89eeb136c7ba4f79829a047c0c44f77893e3dd62d1851a9ee71dac4374f718eca21ba7b7c3a711253db63b78e8c9ed71dbc4394f6989da188a7b3c54309393d962ef8b749ec723a42e5884c9ec320744498f5f999229a26a3c4cb0ea51f8e3eb8d468fc31f8401687e293c32a3c4f04f5d85ba10341ce4f5b980222cc7acc3fd16213d5e01580290fc910de0ad815f189110d621b803508693d5654c8a391dfa22527a9c4151ea31b1c45a4f4f9d6630027a6c6990d2e00ba7a5c6930d2a00ba73ac6ad1ce93d262bc86109e8f11bc22f83249e870dbc0558f4301da3d1628786269e87049c0c581530c493d060af84389e7f1e8440d4f3d86120c1409680849e77108c05383269e73220c4458b429e6f2cec1d78b529e6b1dac7244dd3896217646e94a7594ea215a799c4f90de93cc60e287549e5f12c45b34c8b9916140267dc6e319f53cb62ec8e5a9e5718ec6854f29836e12c478a4f27824600ba792c42f00753c8e16b82d5161d312e3188602984f12c46138c4a9e4318c45c64e0f8e5a2f0a6cdce0f1b363982491ca8f1245309e6138a789e3f12642a44f1d9746191c5b04f1b90ae366c3084f198066026c4948a6112893c5e16b82f49e2b17bc52687449e2702f47234f11919621b2787c2b7104539c60328e7115393c363d884b11e17224469885ee94272a1c5094f098c1e140a783c9071121292e5438a4a929b2a1c4a64f05919e21c2780c4031e013c0e4728d149e030b546ef83311df53bfe54c89ed950e27b277ec1190ded3bee54c8ef993620c624dac9d713693bde0e8821e9deb1ec44484ef386fa11ea778c5b11ddf05c437e4eed836e0be2775cc8311613ba676f89d29dcf1ec46ea4ee59be23372771c7ed11653b8624f8d7c9dbf29bc5364d7d90b635f42f74edd8ebe34fa646c6ad1d1d285e50b8c8d05ed3b6e24f85ee9db30ff44594ed78f3e38fa6b1cd6311613b5604a833b1cc2100c769ca7306313b463af884e924f249c0194ecf8fda212a766cd270ded3b2e74183189d932a2c37e8a3d947e28f2763c7a1112130ee61d87909d8b0da42414ec3876a2252482c905152a377a760c1a91c513afe6af8a349d7b1e747544ebb90ba1ec45fa4eb9877e3aba75bc895036e3ad654f89ab05e93ace40d8aa195422a8c5334eb180fe03ba757cd6d11293ab64488eab9ada22c2754cbf510b93a9e37b8ea5912a3a8e6648a369d430dbc0764e9f950a3a22484ca6d121228ec37a4e9d85aa0bd274dc0f10cd53a4e02c8e929217242c51e4e9980f20c2a74bc0ab1b493a5622286f6870f0e1c03f838a9d27127c3024e918c7e35da747cc03116131a66348032950b2a1442d4e8d8c7621ca745c06505f13a262d886f49d0f100c6b28e85862e3a0e55389b1950e26c2740c1b705ea321462c4e7f955632642f74e7d815639ee1b380ec9cf3019473bcde310c129c61d4839c921738944858a7094e7288451f89b2921f243c53988569b37287454b8a749423366c5084e7586aa05c442f8d238dee2a166918a849ce70e9c44a4e719216285c7234e6f836e0bf2736c2b7041539ae04a81710c2a286e50d890f146a1bda734c1710ded399e1ab88609ccb357c5404e63994a391a730c0950c29346630a8d191441397e5078095121e286c30a4e4f9c9e0bda72ec2b71039396e25885ee9cb31fb44244e57874e0bd272ac5d70bdd394e2d88e518d521bd2727cd5f134139363f788b09c731cb43cf8e389c97367462c4e4986f221ba723c5d70be139166ce87429c87218c61887429c83175c5f84e398fde38e44584d4f82e2353a71fc72d0e8538f61fe8cb69c770d5443049d59bd612c464a490d921a275271ccaa1121e38de52387429c6b1fbc71949079532241c52587429c671acc4584e318bae17c46988896889b0d440658201089938be5f98e129c5b0254715c2dd06312fce5f98a4a9c530d8c1824e278b62206a712c5b11045388e25787409c43129426e85009c3f178447a4e1d812a386e1fb83189c3323744554e178bb617746044e158e5a1ea42598740935b26b455189489c271e9c4494e1190f22052707c2dd10ad38363968c1b8f3e1d0227dc61709f6031a47cca9111f123ee47d84ab1835304660880329c17136c30b4e09812a185a703c26304ba115a702c2d50631380e0b4840108a9380603082f699c301946704dff875211426fec34905ae0ea417a4dfb8f3e37aa48bc917004d37e60db8c589bef)) (q (ReplayFast.packedGroup 6 0x4246325906386de21c2309c613160527de396887b160924be07b8c088c272b9416b85df036e184c4978bdf1a5a2a9c4fb896c925f0b5c2ef907b121e26444ff896d1e3628d44d08993132a26bc55289c10dea1bdc51586150cd619a445a85790aa2058c09c8b5b01e603dc248907d1b9e0e6c1d383b108fe120448b832f06d20a9c49188f516520a2c0ef892e93ef1cb4398872f0bbe2a9c5528a4b1ac2275c308866b0cd203dc4fb9062a11f192c835508990f62b1a309c1b705ae177c844890f132227fc4b08f1b146a26844c98995154a28ac30a908316b628ac0db82d70bbe19ac33486f707220bec78b80bd065e0ccc309508d926e246a845c369064d420e0a2840f1162161c48e89670cd61bdc0799082a11341ec5e4508780d623d4499508590f62f0a841c39102e60d2c78b5081808e19c283fc40f1162161c63484e2a0fb21ec5e9507b90f6383a83ccb8b0d522e6a83bc34d05ae175c42f8a8315022a2c64489ff1abe41d651e861120e7417c37a507195be2e8c0db834d10be411c541506f896e001c4ef505f892615e42f784f90aae417a836c2d713fd41ae1c08870a0d3271461c8dcf0f2124fe16c88fd12b1184e07980f5143a28dc37a86f702c615442bb8173127e258c4b2861308fe120c4f98923181e12441d382a70a6608d4495c7ab1255419e1b7886ea0cb1cc482550638afe412c29984af0aaa1d22830c57f20bf12dc4ec905d93c2138a82dc40f07fa40ea82cc6110c2a15fc27c86f5146a320445a86e920af103c78c50559286249a829c6e920a327fc552493f827203cc07b8173127e026a824c7310e5e17bc72384b100be4122827c173209b24044b349f982e614cc4fc8966a09715fc824c4e3000e279a823c2d71912268c4ff82f91e2e1cbc398806700be0ec447a8917208b12cc2f749f791fa27da821cafd0d522bea820cac120762afa81fc8f501ea40f64b18172a077176437a86f71a2e24744b381730222045c33585f12073284c514503787fa33dc515503592ae2fda819c5df0c2940c6818835306922b42818cad7069a2bd2817caa71a0a40b642e902ba0560d041a68af0a0572b4419b8ad294570ea45155029a05240ac5cc86bd171140ae35686b3170d40a65da8b970d522e9a813c2dd062d409630284970c4d408e2c8859b0a4140861fb83af089d407e0b3901d8b5e16a4608501b9996384a80cc08107ba0c1a80bc0950c31405680a8ad306ae2aca80ac34306822aba809cb210f4e2c72808c35700260832807c153031140363f1802f099e1d62805cb25167e1ba45ee50098b36165c24e5007956a1ba455950058b22174a7fccf591ff1400e1fe840d16213d6645a86e91eb13ff67fe900197a61e9c5e04fff8dd22c8c7268b209ffb2f4c7fb8bc09ff7383c3d387409ff32cac6b28b0e9fef1cb43a04a9195222f343d38bba8dd3103445a46e58dd200dc3724fe782ba02da7cfc4c90a352a8e30286030ada1a8409580ef0a2e007a54bca9715a60cec5574a9786a20ce45594a918f421ec45dc4a8f95d62cfc5848a7517792a1e58e8a4515e129fe55f8095163129f653d86a10c0129ee302812f0c0129e60588326947f002451f4a779d8622443d88b0094eb0ed43d88a6f948a2986699889294b700ac0834a0b8346282a522c1b718b5290e58e836f158528fe03c8a3186120c1c13b81d694570b5c1a281b705e9289e1fb8339089d28963238a218ec621ca506c17106a2115a505c26d03a9280e4668f9e93970a447f340279396009a003c9cb000d25ae4e5896a928f272c4a3493d939624f2019ca31006527ee51889fa92d328c44b4493b946224ea48eca6112392406530890091ff298447f49f994c227e24afca7f12bd23f653f88fc92e329fc4b8494394fe250a49bca7f126d245653f89148e6f2a4439b4a019522296a4faca9113e926265488988926b2a4449a495d951e25724c3ca8f130d25d6547897492db2a1c4b649ff952e29d20cfca97033d013e54b804e93af2a5c51349bf952e26fa4e2caa3144909a64eb82688297275c0a5499793ae27124a9c9d712a5047651f811c924328fc4904995947e28aa4c9ca3f1441162e537858a8abb29bc2ae428f94de0a3a495ca6f1255215e53e8856932329ec42b496d94ee215a4b0ca7910ad1cde521873692bf291439b45e9941a17a24aeca0b0bd1162e501858a926328042c5455d93fe1572147c997051d24be4ca828e84d3264c134492b932209a20cfc96d033d052e4b0814a9253257c0a5411d92ba0472027c92f009d2486498804e806724ac019491d925200ca013c921004d246e48d80269203247401340079202001a47fc8ff000d23f647e80069feb15c40174ff38e5a309a623c335188d3c1e3d88f069f270e0c7c94ff18eca334a7c5c3831f153fbe1b38f3a9b7723846dd4fed8ec63a327c7c26d1f1d3fae1ba8d549efb0dc47be4f1f8ac23c7a7f4c76510e53f9e13582d09fcb05c41a384509fc700640764fe18b76146a7efc1a103ed3f763938721030a196a7edcaa111653f660c184849faf05fc2424fd58b3e16444264fd3908e164c4274fd1866a308a693cd270df529665378a589f873f0c42f4fcf803203ba7e6c1cf04513f2e6408e4c934b2a1c4d24fc98d7a2dd252aca9714a9249608f847e92333edc3fc8033124a2a4448c88910f5e) (ReplayFast.packedGroup 6 0x275c52482d721da43dc87a8b64a1ef0d3416b872d036e1d0c17a8781072219b287ac5eb0c162c745a7890313be279c27290f521ae2b0a87ac0130dea14042d584ba9d2729244d187451d260be24afc95f175543ce31990f1815618924afc95f179643be3568b9ca1db1ccc2f289fea1cb05cc37e495f92be2f2a86fc2c90b46212a83bc6330c01257e5d590770c262f244af8b02a1a316ac37a495fa1ca437c868895ea1d71d5c3a9827903a943a63e98844a1cf36fc2e6495f91621fb45a8895f0fa6211442382c91e9a36fc86d50d1a1a243961fe90df1169438e57590b917a9438615b844ea1bf2a9c86ecd05178e426c57250d1a1a2421286dcca1115527de4fb8602a1a343445ce50d98c0222ac2678ca0a1a32f1c5a8885b191a2a043f78c81178a22d4374875f07ea2c7c86890d786ce43560558326a1a70ec40d982f4a1a32f1c5ce8ae5158a1de45b3834d10b6323400987d315122a0454587ed0ff61fe466d8c81147a22d43748411006625ec37a85a310960a9c867c20d0416063c0f350778c2641dc5e450cd856e283283bd0771796432e5ce90c98d5a2eaa863c5e70bca03d45fc5077979618c4436875d12be2aac51e8bab20b21bd283acb4506d22c4a839c9f3122d41663ae90b50b622f124fbc60100b21d2c17b83a71155257e8428e4d1789184e81486130e72257c82c8b83174a2ecc5858b9515da2f7c2eb82d720b622d43748411081e0ff45938b5913ee2f6c1a6885f15062a2c6448a3d0be2019481d49f793ee31e282dc5d7154e2aac5098d6120ea25b282cc7392052416482d8bdd176a2bbc5cb8b8520ee2c3282dd059205241cc5b98b9315ba2e1c57d8b890bb20d3442f8a8315022a2c64489d7190228f42f8866b116a019407a905aa0e740a482c9072a18b28f437a507396062e745d582d70e7243142ef8aa71556284c6b08d0512da28f4308885b20e62e02862c8b50822103c1fe85df178e2dec42d8a8b1bca28f481d5059a0b22f2a860c9c11452373c1cd5059971a1ce481490c110f641645828af915fe2bf42eb90c5154e2a945558a131ac2275c51e85f10bde184430a86690cd61bd437b803f091214ac07984f9017a12dc034893d13bd431645a86e907fa2bc463c8af4a0b32e745d5902920b2264c55590c4a0b3177c39c861105ae2dec82c90c5916a1ba41fe8b1f18f22d42860cb0321822e72861cc6f116143064fb8baaa0b32a9c5558a1312da28f483949f78bbe1d745bd90b5178a3a2451c8a37142635844eb85f10bde19ac334806500be03d482c495f8c26257c4fb8bc8a17f243455649f793ee2f2a85ec5a5182127de58189f7175542ee83d8b16a1730adc1a2844ea16f0e0456250b58ec62d9a859c38110ed27de8148b8d13ee2e72858c2f7073a3f942288111008204dc857c0fb00d624dc4ac50ad881a0c624fbc9f715c9429655288b093ef177c16b85eb13ee0ff41a283a91a5a2a9c5528aad134a35844b689bf121a3c5c17b86110c2a0e747f281ab007e124c079908693ef27dc84250a39ffe0da45aa50839cc22c8a4fbc9f716a2420c5e287d30eba1d4c267886d194217e445550838bbe39343f78aa7154a2aa45558d6113ae3b7c51e861109b642948518b670c8e133484150a38e6a1ccc2ef90a2a14b1cd439985df0ec62d9c851c5b109be206c851878501ee19c2841c8770a3e0e0400d49f78bbe0b5c78d89ff121e264450e8a37154a26844ca8615116a420c0d490851c9a2f143e9875d0ea9257e3098739205227dc5d28bb316162f6c5ca8aed17be177c16b834d10be2a0c54089a313ae27fc640895e93ef2c0c4fb8bcaa147001c4f38e8909c527de5c68ae5205242944fb8aa71a0a428a840c4c7093927de84089d713461ce45e38b9d116a103c20888b110a2257c43d8bad0e661cd43c587f90ce2249c07b88fc92bf0d3445a83fd081e1044458885110be2a045458d5f147a184430a84930b0e420c49381ab13ee257a852c2d7214a2bac56f85df215727fc6c750a585ae42044ff909f8bbe2e72840ca832145184e3098bb693ef23f43c590808c2740a430989f7174a2ecc5858bdb172a2bb45ef85df213606dc81b909e93ef40a44fb8b93172e2b7457d834d213606dc16b8a83150229244d18c8110f60bd445a88b1171e0ecc1d88411081e1cb43fc90998e862fdc3d48c0e93ef40a484c8b0d15fe2c2457e85df13ee216c6468a831502275c4ff8d5f19020b8c17286110c2a22d42c38145081e0e644938671092223f284cd02905ae42648528ba715be2e8c0db834d21362a0c540887b1492268c6408b9f0e860bd445a88b10ff21ea43d583b321531044853c40f1821429616b85df121e2a04852885b15d5429616b85df121e2a04851cbc721370d3442e5099a13240a4396907d2136428643d8b9ea1371cb484d887b15cd427e5418a811516268c4eb8d5f190228f43088615210622d284dc72d213a0d3442e8c832135427643d8bcea13740dc0db872d10a221ec45a8bcf069a21745418a811516268c4eb8d5f147a18448418614a1330b5c5708b991762177c1a6885d10f62a0c5d6872d13fd184e81486131719425e05e86f68c27184c5ce509585ba414283dc87106d20dbc55b46139756184c5e4907b160524ae0da83ab056208c4495507b87ea177c16b907b13fe2a94849c8b51795))) (q (q (ReplayFast.packedGroup 6 0x2ac28bbc4db09fd129e48b84a711f145d64fa8bf691f745cc487874505c623ea8b9c7310e5e23e28b8c6b3222945be6f6916d8bb6177447c516b935232644d38c2522a145a624f8756a2cf069412450578822415a8b2c9af154a0c6445a8cb5811632d28b1c4d10eb1445e1d49116a2c3175c5cb515f96b60fdc594515d942e391a71bc90f1c6d456e31f9062a2b3300c45a5157869a2f1a8aac4b10be5454e48a8016a2a312c42f7885118b1453e24789fea29b177402f8e76894f176c25385eea29734144e0514986320a2c82a809ca28f127c3ac51458b5613fa8a1cd170de9450688e823aa27f13e437d513d971e3e74563513b89621d2262ec0fb18ba08ea89cc8b5226f0ff45a8513596a639345aa51338e5a2e3a898c38106d22aca897c065096217da896c76310d93e761c08f9ca2572d2455b863f20f544a682786f6a24f18ec2915125903a206c156901ca2471cb40db8742a24325644ad898d0476447447e511f8eba21ba88ec5db22371ccc4b651199dbe285288bc0651fca346c17b51158bae1852889c3a902d21142888c2d70766443e03382f6a21b054c240510b85ee044c1ce510992ae262411d83a1008203ea883c7d10eb144160098504a2071ecc2d7881aa2031cb43d48790a1331cb43fd9098a1d306dc6318f16a16306dc3a44045808a42be43e8bc8a14f2ab44868aa5137e2a9c4d282d707fa0ea48584cf9850e33e2850c041215d01160228b02a0771b0c36090ed0e6a23e481d8bf6a07f176442f8a83150232244eb8c810bde19ac33488b5116203d42a98583214d40ee2078c918ff622ca022c0451755184e3f78c008553265c556404597960b5c022861315ca0aa41a68c910d5a1ae435b8b75174a40ec5cd885f15062a245408a8b1912268c52a8cdb190228f48508bf7124e248c4b18999207e27fc8698ded0bde17c4247806700be303c47e855703261bf46fe8172a1a70d34838c2d721a540fe48a8b75069a0b5c42885db0bba23f40d58dfd05f23c5c0338065076205cc60786fd0b4616ac2a885af16c2005c5d082bb0ebe081443d90e9032a2e7c3f6879699232b941a68b7b10be2a045458c81147a32445ce503b869a217c54189a31492216416b81b720e2402e17c85ed90a217b43a24c91916a0ff42078411192240ea154c2a917062e945ed86ad201622d437483fd19222c9c5ac8acd06d23e72805c6ad0bb20b5c5538aa515562ab4509896d13ae28f44868ded0cd219ac56680f301ee03d431f903f177e21b4438898b0eba0cbc1fe83a9089e0adc5eb42a9855243bc80550b7891e12da850c40f11661fec850509d835606cc70b494f93de253a820cc8505f1402e5ce88b507fa0fd41c690411702402c5ab8c9121ae2b2a820c8b1116a0ff4207841105ae2dec2ec8c91131618fc820887b147228dc563896d13ae411e3c586689923176416b834b00ca37b45078a19138a26ac335839105ed24ee0328c911bd90aa655289d7154e0b5c49d8b8117461764356896d0cd619a407980f701ea427424a8aa513ae2ab46e787350a5614b43c288f911ea245c5fb83b103660aa4134503f892a40dc396873111f2001c4b289fd02e61be42a885770a6524ee877893b1739290e2ed85dd11e924ee5538a13208e290c49d90ff0bb237b44c5863f2111262e85b887092772ab44868aa513ae26fc55389a505ae0ff41d483451fca0e7478b82f70736113c07980f7035606cc155823b131e262c49d806b0bb219a44b6849511f9290e521903ea1fb3a24564503f954e284c55282d721da2aac51e89d716f617644b6866b1bda1bdc39a80f301ee40fa521caad121a2a944eb89bf154e26c44d282d707fa0ea41a28fe50736113c78b82b703f60c5c521863f157617646e74a4390da21c4521875d1789411e5538a1321fa411c197834b10e218fc31d8abb1e5a2ae2823c1b705ae44045528851208e43fa85bd0b716a1440655289ff0bb243fe43d8b7ca1fb2a9416b872d13fe43ee2ec8b7aa1f302ac0744045808a2eaa87bc6a701163122022c045160543d62f388fc99e70ff41a98cf2808b011481250a390f62ee23e1c7c3004e297a812d085179138e624484e492bf40c442e4045808a2b924aec85d19061ba2022cbcb12be184c5e490ef008917a62d887ef1035067e318886c808b17a45db81b71c720114552819f178e3cac5e2419fa06e22c43fc88b5081e10440db872d0efa067c4d389a1184a27143a187a90f561e045ce866d01e630420cfc95d11621fb416b82f900b22f1c3188c4b0c0a21c434c86971e9a134c24b90250c46057437585912146343c42582c916a101162f48bb7036e38e481b872d05ae29244d189ff0e8a12344ae82f9008a067a4aec32f197a2f1a0cfc1b70e5a29243a187ab0f521e744d1877d05ae0e347498f170c6218cc1d383b316ae2f54455891b0d323d3447e82c9031a08dc0cf81d903c209f45928251006a10840c484808bd30b5c2f5860b069a17a43568b9b0e5a06dc42e8a831492268c4ff87430e8a0bd417c80450f521eac24683b312ba245a2f4c5e90c5e0d3416b885d15062edc39681b71d2517a61a682d70bd6182c42e8a83150229244d18c81116a1ba44588411081e0ff43fc90f517362d8439681b7123a243c3a282f9008a12942f450f587ea0d3442e8a8313462a2c51e8a8913de) (ReplayFast.packedGroup 6 0x223c1c691dd2306400a8edc0c1065e0d14199834d069601141ad89f92372103c20883f5071a223c8ed8b5693f3103c20883f5071a223c8f68ec315322a4c54e89c5190228f48fc86ad116227e48c18b4693f31ab4509841105ae17644b686690cd6160c3c5849501e617bc37b86f50aae27e28fccb1916962afc8c191f5a2b640a28f6c40f08220b5c5c08ba30bb21ab47618a9915262a744b689c5190228f4334866b1162160c3c5849501e6240c48e89fd12ce14cc0b985510df103061ad82d7008a0ed40608ae115be1ab48f88ec30822103420783fd15322a4c54e8ad315ae26946b08d05138a320451e8f1705ee22c442f8aeb06d247b456d909110e22abc31886f715ba02f481951ed8bb2017c4b68669032647b2060cbab06b6011406091f117390306060918193562a7c76140c1a30247d41fe840f08220b5c1da8f1720e20bdc0d580c10d5a3b0c5498a9d138a320451e91f91d862a7451e8a93190240f68a186f71246045c81e40c1881a2c648e1909101822afa8fac3fd081e103420883f505ae0ed4447838d23e63b0c54c8a93153a269468289c5190228f478b907105ee06ac42e91f523f3479402d91f78d5a450c37a8bf7181e23e42a885e50cd147d65ab8b250d5a2b2c1b39182a3e746245d1518185ae0ed48c091f116ea3b0c54989bd19020e6c45988b519fa0a1c35c919aa3e31ab48f351ef9ada22d28c0d18116f541ce8398532a3db160c24a8bf8a35304fc02380fa86b70d6c5e550dd8b4a137c28150a7828246a21adc35b1755256663182f686b70d6c02290dd15ca429c4ac832f06660d341a591b923cd47ae36e91e1884200ea8dcc6b32372471c43851b9964a46e45654959a21625628efc9bf0739442e16b83b52215256633082d7076a3b0c54c8a93134a26f464082f7073a22d402086b901f6256449b91e300d5429e8ef90a7068a0d2c5a38abb1f3a47845b950a785ae0ed48538b1523d2442e7db8a99152626944de910aa3d3479c33082d70d663b0c8f18b7319922aec31f9164a14f198416b90a723ca478c8f3d19d116947967db8d331f61478e35b86b905ae0ed47618a99152626944de8c8105ee0e741cd88b300b633e2853d0a723c3467469650a795760c3c33091c516e61a9c7ce88b5214e2d1a8efd18b1701437686e8ae4a2572a7451e86f69ff71df47fd50dd86b6011489590dd16f610341a5832f163e47761fe840f08220fd4447838d20f6192c8e38ab70d66476e7618a93153a320451e9182a3b32fcc44951d7807e178c30a51d5981e450c5fb51d38eba31e28e5c0590c054376022835b22560d345c0834b21ba472a8e8c1b305f5473e2d286faa39b16945fb51cb881a2c9456591b9081e104454c8aa7116224648e4c887179d46e635386b321e62e4a895d12b238146de1b48870a25719848e1912b01830ed416b89a505ee016c7d88f17035641c44c08ec315362a4c54e8a59137a320451e852907fa103c206841122861bdc37a8033018240744bd899f237114a6207841105ae0ed435b88af124e2fdc47e8c0f221214a43d687330f1d44ae4d283b505ae0bdc1fe840d1d862a7451e91b7022e1bdc35386b3238a44ac8e3c6310c962af28dbcec3153a28f45498c8107fa103c206841122860ed44d28f17035641c44c0891d0066249c5fb896712f6267c48a8c0f02e61bf480e85ab0576005c8db51c5962a2aec8c88b72a3872a6476151c19d862a648dfcd05237546f6266875aa377217c5e351b9857646de0f3820aa36b26a44a880c6a367133430051b19e2e41c48d7c1ab181146b62f180470c2946ae2638600a3530b5c83882f7120201044ad80faa34f318c869435b86b62f2a8cac13b0ded0d6e022835b232a2eaa8d2cfef0075468e16b8a99152626944b689bd073a0e6c0ce878d047600840d980fb2343017c17d519f99fa46768c28aa4a3370ed448e895b1d860b5c54c8a93134a26f48bf839ca33346445a451978f1a08ea8cacec31526320445a86b70d7222cc1da82d7137a0e6c143839d15322694509866119de24745fb895b01f6019c17d85f1032245b28c9c06705f5464631f90f0a2ff0b5c88882f700be03ea8abc06722a30bec2f881ab22d933be2ee805f0be10d6e022915706b62eaa4dbc6c519dd13f62c3861086b70ff4207840d082219841da8ec315322a4c54e8a13129a26946b089bd190228f48a8917f15ae2b4c1b4885905ae450c4918bf7124e26dc4ab894306b601946f682fb0bee391c2ee916d15ba027c0c881b107422b8c07d8fed02da2b6437e84fd018545fe1fe8ad7081a103c20882d71e2e444417b805f00ca2abc6409191036206e48bf515187fa2d448c0834b1d860ed45628a9319022a7451e9143153235844d28a1314960ff420682d7232206dc8a882fb00be464c35985d720ae18528c9cf9d2176194c5af5191a3221acc2eb86f50c22417c4875191a17618fc5c6512ba31e42ec8959002a31f41ec55950bb9f3a42ea8abd15715d646366c88ec2a2af455c5d8918b869a462642e9187950646166648ec2a2af455c8c051838dee22c437a81630afa11fc241892304e6258c1f8810f02e546067618a9d147a2a4c6408a99134a284c207841105ae0ed478b911120e20bdc0d5805f22ff129c8a1c6b72285129e49184a717ed45f63968b04a2f7018c065517982e2)) (q (ReplayFast.packedGroup 6 0x263492691450d6e1ae435683b505ae3b0c54c8a93134a26f4640839d073622cc3fb87ef006624744c7895b23a203ec0108113047606ac17d51d1800201048e8823aa38f07fc41051458d66471c35382d7172245141998ec324bb33248b2524d881a493292bcd490c09493635986a7158a2e348798b1ea40f0acc3dc881ca28b481c564498d8d721ab447283b505ae0d2c8f291450a523b0c54c8a93134a26f417b8c5b20e20e741cd805b035603ec4ad898d190222cc3fb87ef047514a61a582d723ca0ed47618a9915362a4c4d28a59137a0bdc62d907100b606ac3568528a47b312462580512479451616b834b23ca02ec35986b70d5a1a9c5c891e30c62188c624840d23b6136c5918369016221cc91e86830d0e3b0c041802f1532181412989ed093e1424607914516d547de4c3919d24ae22c43fa88b5081e10447269203130e493402291f7087e0ed47618a9915262a744d289bd147a476c4c486f724a648a283fc8b508221ba483f90570c35496e8988381081a47c455f5257808a480c4728bc4a3ef23948fb919d24ae22d292cce891d463b0a92bc40f08220b5c1a591e523862694838901d24ab3b0c75186f4a3ef0b5c1a591e5076a2e848f88ec30822103c54c8a93153a26944e28c81147a0bdc62d907100b606ac8fb524da40601144c3919d2499494e01082d7022e044417d9251874206ac11d524d91ca2f147269249910e2f0a8faca75176d31761a391f4930f2b949018045130e31745e452478bae1842890c0132499317616b88db11ae31748908b5107fa0ea41a282b7089e27444e789cd134a26fc64082f71e2e41c41ce88b5116633f408981ab02861ab43fb917f8fde44245fb512185ae2dfc5d08b55248e1ab42ec83fd07522a944df89d70736373c43d8bcc98bb19849248c5d154e2a9455689bf121a44849258b509d4302ac31f8ea0a243269416b8b7f16aa0ff41d483452226113c17b8f17073a0e6c83882ab008206ac890917e98bb198416b925122721ae45a883fd07520d1415b88b3089e1fdc3f789d1139e26944df907105ee3c5c1ce839b0082044c0d58c5ca4a3198416b8b7f16aa2b241fe83a9068a22d469688b319fa1a9c5c891910c7e2c8c8b289a3137e444467c524f8b622082926d1050a06128c2725249869644dc5a891f516f5261e8578987179149064e28a34a42f0d2c7009071181d261e2f59203008a236c46b921724922a9c5528aad134a24344c3924124970ff485cc3a92171261e4df82d717422d541fe83a9068a114422782f71e2e0e741cd907102de0aac02081ab00d624cc4c388f521da08ea924d217008a480c46b88db05ae491c92483fd07520d1415b88b5089e1a9c356902913a22afc62489b121e6022c18c8b18a49301149209202a48f2e8471e8b54a48b0ff445a5217808a480c46d9217155a24349198b50a487163c2e852178696235c46d924305ae22d44598cfd0d5a1ae45a58ba1075248cc90b87f713a224744d2895b1c020bdc02d80faa3a30b5c1d891d0a4870ff4920c8db16a148fe32391b2a4132adc9048f5aa47b18c462586012436020c24b86790056221c2a4c5950a9148ee3e28752a407480c5e3523991f2476a901d203246f0d345725203a312480a91ac5b12209413637b86f5027205cc2d7904c9ddb0164776523387fa48c61d48fe4a407480c917cc03178d480e9018baaa45b16b43d1881aa44b004c6d792198192016c04f521381e619aa901cbc724062f22906c7f92419480e5729213008a0d3490c9203008a484c912522b8dee450c914c173243b24744b35219916a0ff490e9218a44f004c8ea5225916a0ff490cd219178948761a68de91506268c7008a8b147a469c90e88b4a447022c0635221811e23e42f089ff0926184290fc1ef064948762078411203a1bd290dc12100a6020a90cc8df16a1480e42e8a831516268c51e90d32405485e16b83a91fca0e7490ac9bf139d484e5e486ad242321f45ce4e39802638e2907c103001d38e62818e390a0948360db9098a4172c4455b9209a1e62d22903cb2321e62e4267cc2d705ee0e741cd805f028633e24f2c40f081a104464491db20ae129c493891d181e00144f28a2f0d92175c30b85ef095a138a901c8b5081e104445887f5123a259c1fe82d7240640f41d982f6a40b407437e520382e6407437d520197ee47fe4c4823aa3fb126c2ca84eea3f708ec1d151f983560be2700c2d7076638028fac2d7222d47b64a68a38a3bb0d3442f8c2f2221469e1a691a6a1cb4074872425b876e224c12d839aa3b710442078bf6a3ab345c2c38502a15b0b7485651b987fa27e2022c0451605460e45a840f0822225444886f522860edc2ac8c10950b0e6c1cf82e501f5030654280c093f30ebc1adc17108a103068a1892323aa258c2ac90e4808b01145e540bf8a4e19a2022c35b071a011444780c1065e27e45708adf0d5a47c476183f50822103420783fd15322a4c54e8ad315ae284c6b08c81147a46e456d918315d6424455788710c621bdc56e80bf2065460e56b8ae115be1ab4197834f230546e6356832f0bb237b48c149f981820d6c0228333069a0d2c4fc91db16362ec48dc8ac0a3b747c458c8ba3157e46e68fa91e693f32eac060834b068a0d34199832f06b601144fc91b923b63b0c54e8a3d15263204207841107ea) (ReplayFast.packedGroup 6 0x2ae2960c68f0fde1a9c16b887d21b22d7c5c3922d0d8242a41d98e0105ee2af402c86450c054af635392bd0de221ec9588b6916fa1b0436192bfa22228ba95ec87b21b22e3a95dc40f25731fdc45950d98c5a43646dd8cd58fba335295bc4b11c194ad60c2836708fd4ace43e834d10ba2a0464086bd0d4e4ac43f788b30d8a2a0c4d190d31516254454489ef1dbe10fc3788b61245a42a478491dd157e2dd40c286450d1e1c92958c87b10fa2e7a4f8c9f113514abe093872aa1b31a3c86c458b8b4e137c296858aa55b05dc9125299830a18e473e49e5a5322f144f28bc6a55729a440d4cf98e5a243a4f2cbc9238a279467c4c0d836e4a0c17c85ed181a27fa953c3e11e9533e68e286a705ae0d3442e8a83150232044d190d319f2444490885d9254e18d44ff8a8b0c4a022c954903b21094aa62ec82d700be03dc49052a793fe1b044eb887b171e1fbc81d88b301ee42a4295866ea54b21f45c34cf9869a217454189a314920b5c67c81b705f20164951887b1dae2df2951c64123971a3c3014cf9976e4a1c5bd49e589ee1bc435e89e5239530363978731181927961a6885d150632246f7834d10ba2a0c4d190d3150232046af89e519f24a7e3f788b299f31af436286c7069a217454189a321a62a046408d5f1512336c4df8c8913ca22cc3fb8cf8a3970d3442e8a8313460b5c94f91cb25394a862ab90a8a3971904347887d173606dc8e582f8a53f4a1c94ec87d16e94a1e3209286a5370834104827f05754a665e28bc922a7454c5e35293804e2822134c3b103660acc11887a504d1464e16b83b32325303616b907122220be46068916a50712cc3d990b0a2a70d3442e8a811902393484250e385ae4714941928b1bfb4a4c6fe915316ae0ff4871515390ba2a344869137a26e454a517c91d17ee28bc36485d9181e4a5e25685eea52b050c1014dfda5160b5c5ea8b5507fa0ea442e8a831502268c4df8c8120e237f417b839d073633f445981ab028601040898287006624745fb88f9131e256c11d90ed01f54a4e945928f16a24a461fe9289217e22d2947cbd519e62d52946cd170b0a140a784ce01002641c436386c5251a22cc3fb891d17ee259c90b81770b5a3c24064528d915e42a42d6881b0ab64412945c34d068a2d5a8a9d28916a133e6493915319f1438e87183a90a5327444e789cd134a26fc64090711e2e0e74294839aa5130ea487052878d1e46ca8fdcb4714562de267ccbf71312255c869834d05ae175c8888cf9121e391c16b82f300be082407d819923f5279635e86c5134632248888cef13c94a1633d91b2a1c72d5c1d490e2a50723845e4528186a246e293fd27124fb49e448b927b8f6e224293cc3b91129277625d89dd123549de3dc92758566208a939ca391eaa434448b5271876e49be3dc88929e2735845098f13222949b65538aab212f284c6b08a3d1c8e425c88a526b9d462242934c923124e26644bc90cf05760984933c3b711254996105820904ba0aea931c7af112549861a8817108a9497e31e90f0a4b712642b084d2a38b4714581435b87fa0d6a928d12b1d85493648a891aa47b0be42fb91478352451a90ec5d90bdd482e39988fca40713744c651ff899a47a28fbc0590c0d47a63178600a3c700fc04e51d18c66180a8e2c02117951e5e52a89d70ce221443cb51a3a43a05d28d0c067095a42a28ccc1b7234245ca885c6531441428648f898f076a0b5c8504987881e10448ed90a9245a4422010c021175514a667e88b30356050c143820397ee1fbc8ff4045999226ba010cae5130e480c0228021040647c41da91e70d721adc29490b79d862a4c64088b3214f0b5c54989bd07360a1c1ce8a99134a00cc48e8bf7131e256c8d185dd22da03ec0d591928a5314a48f386b30d4e47c45ba91c50666442c8f4503d8eaa1d643b184d08a5346748f188b484070ed416b8411081e0ff41018b4720063b0c54c8a93153a284c4d28c81147a08bc55b914323b6454481e86a70d664662117c34b1bb9080e20688e504061a9c3598529238a103435386ad0d66429c16b83b51d862a644d28a93137a284c35b840f0822476c493895722a2017c03380fb074242dc117916d11fa25b4872c48f0bdd42de761841100ce1adc207891d12ce2a7451e83fd21c9429e5918ac923222e42699cd3305ed080e85391d11d862a7451e8a93190222c416b83b5153226944f68a1316f647dc011806705f6080c0d581b7241642dc8a191daa16f284c4ed916d12da42dc2fa520ba3aa17c48b691daa3ef0ff420784112455479691486f6a3a33b0c54e8a3d1526320454c83b505ae269417b83fd081e104481e50a7876a0b5c1a58ec31532269417b806516f5428662d90a724a100864c383b5111e480c16b80450bd6008447891450d4e1ab435c86b323a2478c8f2910b1d862a6454989a5137a0bdc850839ca3cb0d14199920aa3c70b5c1a591e50d5a478a8e8c3fd20062d2c5a4863121e6188c55b923d06961a1c7618a99134a291462d8b4f03521d746215145a26e479a551c4cd0c0926362f086108043480c4c383b5111e0b5c02288e523ee1a9c356802120522e84318898d24b62afc43990f315462c6402c840d06660bdc4d19164931b1ab435b86b905ae0d2c8f291e3115e3b0c8ed8a991536269476f921720e21edc892402191ca)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc82b801f09ee3b0c54c8d6112da186c249907e9ddb476c1da82d705f606ac0db8ec31532284c4b685f5091e1cda53ac671069a0d2c565832f076a0b5c53a8ba3233a177c4588e4d0fea3bb402c80e9011618548c28a1c9ddb476c1da82d705f606ac0db8ec315322a4c4b689c50e6e12543344a75869a44f402c82fb035206dc5de928514ea2a9466488930f3a1de43aa4a759c9a4722338d1810ce2479c293ca750bbe467445887f518b606ac83882d7076a0bdc8ed918710ba2e04888805f215223e476185271ae72a4c4e2866894eb467445887f51c9a103c2088c5b035641c416b83b505ee476c8c28a8310ba2e0488891091d86270e4cb8a9e8ce30ed416b82f700b244f433888b5132b46fc5534671a33a103c62d81ab20e20b5c1da82f70bd629d44588e4d0fea35cc8f985df23b624d44c4823b1dda0e844e089c312da265439b84950ce13bb607b80f300d535ce45887f51c9a103c2088c5b035641c416b83b505ee3ec402d8d730bbe3b0c54989c5124e42a405f88fc9bbb00dc05b4d73881e10445d1885d23b62a0c4df9108945f462c5ea47b386ce43e2134c26915c91e3664c89908a530d1c6ee42698f660b5c8e28269145e1e345eb8b5907fa0ea41a285288f1b0b5c5e2878d0ca2190c31b887d22fe2d245b98abd07520d144fb8d1b045d1e365e288d910fa35cc3c689a3139e44da4fbc3fd25111e368bf88d905ae2e7436086c30f1a27dc8fd85d91dda0ff41d48a2b25120bdc1178b8b13a2273402f8ac3136232048ad88b322922c72776c2d7169e06dc88c82f912822fdc8ed806500be027495d907b154e3be458849f785ae27dc1d482f700b2472a4fbcb4f1dda472a3c6c6c30d8241c416b89f716f617645a883fd07524a2478b89d1139e27340d5896d137e32041cd92bb11661e3490049f785ae2e3446c89f7033d45fe16b86c70d8a1af45a583fd07520d1494489d1139e27344d289bf19023c5c17b9071073a4aec45981ab022645fa517ca2f17914b2662586050d1a4b0e28492bf892e134a86cd0d917ed44f633d8602a10b01941a59111242e05dc2d684ad1b5e253e4a79104945f28bc5e24a5396fa2da42eb806522a928be5178637171a1af49084a2f91ce0b5c8db8a2f14a60ccc16b88e7236e28bc9649085154e292c4d292bf2279421616b88e7236e28bc5298c010fde421289ec87b227924b649686c894a72c74961887b16421fbc396879f1dae294c52352c985ae1b1c36286bd258610349648aa713620c64813860d012e078c0f0896d25624b2e3998bf8a5931af460087ef256143668b9890e945f239c6b988e70d4e46dc16b8a2f154e26c486c92c9081a0c64045862517194b2647391b5a36e2c7a86cc9b10d8e1b1435e92b12586103418c90270c1a025c0f181e1124e482c4b64a2f90f644b435388e7236e1bc495d92c90d821b0c35e8bc30fde30045898b1721b218944388b15011644c40098065236a28ba964d2b10fde3004961c87d163109a613492c2a58f004c2eb806506960b5c509894d134a25b42f980c705f2380483884ad091e023c8d752c3a5862f12962c7250e5616442e752c396a24a461a2929093ef1a3c4fb42698f6647145e282691791324e2588c929b8f2ee45638dc716f944f647391b717722c8489e81b706660be402c806523962df295fcbb71daf06dc76b458b991e17ca134c87b256621f455389b1134a2ab45548aa510f64afc473858b04d24b0631b8b8c84d33b7c21f91b7178609a43f782d716ce2e7458f922d21da10341998319204e262c04681e11c0230222c5caa7154a2aa44d8887b257e239c21f86f10b1646dc328864317861fbc5548edf154e35844d2894d16ce2b145bd922d06964b022c5c2d717861fbc58f840d06660c648138b67173a025c04c81e303c243b42c58bf8a58301947009217222a36bc4b2809302ed4afe8968bb7036e21ec9598e0f154e292c3a1879f17854ace7268bc2a25b239c326912ca54b190c43847b38f662b92941ca050b65454e36b90e38da600ea6fece0d13cb351472647b38f664a2c16b8dfc8a5314a494447b393ca438c5e28bc9238a454c3d98bc6a23306dc16b907122220be4607805f250645cc87fcc2512c128be5fb90712222485c51791192459303676f881a8f671a9c00f834d10ba2a0c5448a811912268c4f78c8125664aec95287b30fde22cc6008411181a2e2c58e929921fe2d9495f8b78a1ff18b46dd91cb0c4a02c40414c0d869a21745418a5521d20e3c61e47b3869a217454492a51502320495d89ef1506268c64492c1181a1ecc4598c01082243fc95fd0d3069a1bc48888a2f1a2e161494684ff002612c45618b8b25322c7287fc34d10ba2a0c4d192c121fd1ece1a6885d1506268c9608a8119024aec8698c890de2162495886c3257e0d3442e8a831346434c5248b7921d22fdc1d98c0f0f6612bc8584c0d85ae268c5248b65181a2d72960c34d05ae1a3c85181b705f2016443d86030c5a2e3a952c34d10ba2a0464092bb1506268c8698a8913de3b7c64492bd0fde22cc600841125824b0c91692c510fa4a92961c87d25854b16360834d10ba2a0464092bb1506268c8698c890de24afc5b98b1517ee4a6490b8abaa54b434c1a686f1254a2c645ba929922222afc517801325194b0e5af8b6116ba2c4c2ec92991bca) (ReplayFast.packedGroup 6 0x3b0c8ed8a9915362a4c50989a51dbe26f4640920703fe45443db8986894f0b5c1da83fd023a08048c0840f08220ed416b911118b60bdc83881ab00be3b0c69884a684031b142c2857b1b662af4009822f13e2140a08ecabb16e62d747618a9915362a4c4a689a513da3b7c6408f08804b02fc2508201076a3b0c54c89a5152632044de8a9b1dbe2a7450f840f0de207fc3db87b90f42009436091db21522624033925301e60472012c6f1143e3b0c54c8a9b1dbe2a4c4de8c8103fe1ee43db89a5069622bc35386c90d8a009477f46c9881a0ff43388c1d200643c45a441ff876a269450988af1036345c8ed80250bb21b247b0920703fe464c60746c98aae17ba012c411081e240c519892705ae0ed44d288af23b6284c36485d712da29d42ab80250bea447439a805f11f929d61da92071dd900960128a8e943f22bc20783b505ae3b0c54c8a9b1526269476f89bd1902444462d82f720e206ac02f8a1f10361edc3d090a90d82428250fca13081e104468b84a68403128405f820107fa10341a588af0d4e0ed416b86651d862a6454d8a93134a3b7c6408ef90d7a287c89e867b00b20bec0ff8f6110421e842d18a751f63239c3904a7587fa221c5a94201817e22bc1fe840f081a104425086a7076a0b5c37886651d862a6454989a51902316c17b8059227a287c36086bd23b6248c48e8963128a3be490b8fb10f6e05dc1008a749df3482460ec67111ce42ea53ac94d243108061008f60943f2d2c2498b1893d3239c8474671956e239c8c74665968e124c58a44a1817e19c425086510c862b245bf834b13d1128633284a113d30ed416b8ec315322a4c4d289bd1902316c17b907107360e744598cfd0356017c0a18287124e00cc47e898f22811ece4e08aa7143d19965bf8665068a0d2c1998b5515922c8c47390908ccb2dfc1da82d71d862a6454989a5137a320462d82f720e20e6c1ce88b319fa06ac02c804102860a1c493803311fa44f44c78ba10476199488d46718ce2194432186370c9a2b245bf8b9116d64b1c8e140bf817e194432186370c9a1ecc8f382d7076a3b0c54c8a93134a32045bd822f13d22af2517c0c91317254c51147b3876a0b5c5648b7f17222dac1a5822f0bae4b1c00989a713422a645538cdb1abe22d437488b10c22104420783fd0b0e49a205fd1e70f6602fc948834b1316239c5a840bf881e10441da82d71d862a6454989a5137a27146408c5b05ee41c44588e4d03561fd45fb898904760e840898041181e442447c90c7017d1ece33891e689430d1419984a08ce310341fe84a196462d54249c8e7236d080e13483b5238a124c517918b040619c43d984a106962b2c31c864517262e0436386c5216d1ece8c583b505ae1af47618b93153218e431689a5159608bc5c044a1a31619c41da82d71d862a6454989a5137a320453a8c5b05ee0e7495d8cfd170206ac0a184a117ed19c645787b30ce20d2c565864f0c7219145b68b9317021b147618a991536284c76f92071caa4684723498780ce42a23d9c3fd081e104437886c10d7a476c4918b9312c618d431c862d16da2b2c5c09181210919c645783b505ae3b0c54c8a9b1526269476f89bd18b60bdc83881ab0ce22e0411791111596193c31c8b6d17261b144c346718c5a3be43628b928407462c353867104060d2c1998acb164a307435e87b29e7f13ac01d4c1d945e462c5d18c1d1526320445987ef239130765d183b511261e848e442038ce228bc1da82d7183a1b043618ec315322a4c4d289bd1902316c838839b257622cc0d58202983b28bc8c583b505ae2e8c7618a991526269453a82f71702016489e4a75876a0b5c4de8c81073a4aec67e8143233519c68c586a7081a2c94338834b15963b0c54c90f1134a2e4c35e8a2f23160d2c5658ec3152626f454d8edf15320ff45ab8185081a2c9445786a7076a0b5c5d190f117261b1453a85d7121e307440d87b70f723bfe85491c7232530762eb91db1746284c207841105ae168c39186810cfa00bc1298eed0aae2a3c2fa911d0e6a3072776d1db05ae455c8544a8f92ae0b5c01185570bea017c88480fb033a0e8253acb810cf61c8c2d188871e7e2f3a3d9d0f1172519c6517918b071a2a3c8c0918b07fa2d5c2068b25115e1a9c1da82d718b60bdc0d580591d862a6c5498edf0f661b0435e91db172629d45c0822f0ce129d68798acb0c0a485c26687b716da16b440d47b3937a0b5c17b805920e20ff45ab840d164a103c2088ba3227a2e04117911100be2b2c0c287b317261b142eb91db121e442439988f8943f0e6c3c188b28a4f341484d449384d2471453a8493145e479c8c5852706962b2c31c864517262e048ce89e9a302175c20688b11c9a1fd47768ec300be2a6482b8a1e8a4f462c1da82d72302316c17b81ab0a4e1904316864516da2e4c56580131df21fd42d384df116227a42814ef9881e10448ed84a18942249a293c3b505ae2e04293822f172618e456544a1876a19043228b6d1596016c90b88fd0f6e16b425088931dfe441253ad28b251e4a448c48b568ce32b2c0c287b2892709a424991e707ea10348e0832f069a0d2c5c98b2521aa2b2a30dc4e9001d124e8e28269145e19c41a6834b159606148f391810ce20d341a58acb06660cbc53a8b81233a175c16b88b11c9a1fd4776805900be)) (q (ReplayFast.packedGroup 6 0x29248d38411116212e40db874905f2127c02c920d0c0e2df225ccb79173618b425c8b8a8a4f23743e988ab0d1e2dea179c269238a0bcc5e383fd081a0fd416b838d069a149c1d382030b722c9c5ac8acd11d206141b3848304e60fc4098812d0e5603bc2e5801e8b730b5c1a683a7040643a41fe85b911ba2d3c56183e1194206147a586718b921caa2dcc3fd0b721a4c6508b508b730d341fe8b5110ba23743e98a81190232842e487210e561a9c2388ecf1161149e1a683fd081a0fd416b852721d2080c4c388dd0b7217b65a78b1d256a2b0a2dcc8dd05ae0d3410183fd07ea1f4c45589f10bb21f4c42e8a8313460bd40d48ee10eb1149e5e48817081a103c1fe83b10a4e14d61a682d7036e21745418a89150229244d18cdb05f2017c2f688fb13fe25dc4cd87310ce1149e1c883b1076616e429a90a310fa2e6c2ec86c1215214ac3378527145114d61a68ca311ba1f4c455887b07220ec41d983fd07ea0b5c64489a313ae259c4f885d90d8219bc50f853516a5287e35e86c111ba0ec41d9840f08220fd44fb875f257a28062958c1093ef23743e988ab1e960b242408719109d27c633f88dd16962afc7a5818513b70b24240496793463224032923c8b730d3442e88dd07220ff41fa8a8313ae16e433f84a117361f4c4f88b4a8b7322ac43e87d3173612862ec866a85e70ff420683f504d247141798bdb17022c945ab88dd0d1e180c2508ca107c61724395846d030a0c9c253c0510105128646e88ab094e343a179c269238a12841798b7a8abb22bc43e887b16ea2df4360910121510bce1a682d705e643a42ae8bbf10ba103459386a7069a0ff4207841105ae1bc45418a8b1346254417b8059227a2e9436086bd123a2e544a2896721e6181456684cd1c024ab45b7455d869a276a179c34d07fa103c206841107ea0b5c1d383b307620bcc0db885d1506268c17c80592396261c02d82d713460be402c913d174a1b048ed91731d250bce1d386a7069a205c378855d177e261c05d801b0b722dbc009885d15122a045458cdb13de32044a8928d123a00cc4b3899f02ee0aec06582f32021157646e868f23961c9469e88aa89430d341fe840d07ea09a48e284a121d215745c18b15168e2de446e87d310f627c41f08ca11e961724395872108da11c4192884b0542167c40a49f191ba22ac7a582c909021c6442587ed1a2515761a683fd081a0fd413482d7238a0e342ae89db164e2d6447489f1159a06141b3848304e60fc4348807d0e561c9486a913d01d2170c05386ee93e30d348748bbf07fa103c206841105ae1bc405d801b0b722dbc009885d15062a245408a8b134627bc6af8c8112a2380417b82f51162475402c81ab123a44f44a28967174a05dc2be922493b71a3c30187fd80b225622aec34d21d20ff420683f50ffa261c347855c930f2c9c5ac8acd11d24ad23fec34d10ba02ec1a690e907fa0b5c5418a891502268c4f78c8105ee22c402c87ed23962d645df801b11d216e4301860516de1a44346849f002614143f190df005d1efe164884a8b73172c63b457d8bbe185430892210b0e476a250c34d1a0212822aec8dd11561f4c687860300fa2b0a29ac52b2151129e0938481107a1caa250c34d10ba128455388b114520e441d9834d05ae2a0c4d184a70aba476c49a866b0bce179403591f911f1129e5418a4907ea10341fe83a709421cdc55388b107620ecc208857d094e16e49068535179116e620784110b711cde5c18abb162a2d1c46e92b48d93061423f45b99206299445888170ff912861a6885d154e22c4514839107620ecc2078411102e12842dc90a9120629943fe852b0cd916e6553857d916215763fc90248973177c33544a191620ec41d983fd081e104437884a10e6e15f48ed90a9120624744ed89f5140228244a2896702ee1b2445883b1069a1034208881705ae1bc425c453591ba22ac43e87d3173512e654189a305f206dc5458951151236bc06285b9013e000c02584b913fe14d43bf878b0ab914d63df85350ab919c60f382bb040d15f63fc92b1179112861d883b3069a0ff4207841105ae1bc425091db123a259c0bb857d00b219c439b457d951625445408d5f1506268c17c80c503564882250ca811abe2a244f788b1102e1fe42be85830b0e489c30c8611011e17842508737a53a2e0a250ca8313462a241a684a105f21b2602c86718c06129e347867b174912860d581b711fa23d452e891b13b21efc25c855c84d30094572420380ca37a461782f68403064412b823a833b1fd426f8d62823b303454d40bf8bae3462012c269238a1bc410180bf094200940ce86510c8618dc32682d7076a04741a58abb157a080436386bd216d07fe6548a92823b0b5c1da811d04023b0c54c8a93134a26f4640822f073a22cc55e81430d7a429a08ec11d230a129a0cec1ff068a0d2c1998671076a0b5c0ce81b70f62224c54c8a93149626944de8c810e860e7495d8cfd028646645fb419d83fe0d141a583330ce20ed416b8ec315322a4c50989bd19020e6c1ce92bb116633f40a187ef214e2fdc2ec896d033a439439b46718ce22dec4f48b50894f273c4fb41ff876a0b5c8cf8ec315322a4c4d289bd1902316c838839b073a4aec45981ab2529009625080bf076a0b5c37888af004a194432186370c9a129c1a58abb0402) (ReplayFast.packedGroup 6 0x377a94ec3bf089d46be0d991aea21f0ef488752958d8a137c3084dff86620fdc6ff528f916a33f4496528d8d523982945c3bf250b019494244fb80ca175c85182f7134226a46af895109f54a263b58384942f019450b8deea50b0bdc937c9a524d32a646ef4e5f8bb237bc35e8e5ea2d701948b5525391ca1da443b523d8ff2248a91cc4150632051c45a52278f762242912c04101f1488e1e2926ea443105490cc091063116b62d68c10938f399430b43cb879624044e34da191be368290bc4b1214527c632889f0a41b0c2422c830aa4130cdc8c45207891614c2900c72d17e13b4e04a8ed31cc147e62ec91f8a32b1ad48ca51fb813218521e4c901138e0f228fcc0651a3147de4878a80a2270fec8894fb388223eca101c34f040547ce22a8119089d479e2ab8e54a3bb046c72351d58c7a18928e9c7f50d6e22c20cec6c5033947261da8fc2a38f07b4210832aa387364444951c188260a2c45951bf88060c5a8dac5df17e146c66648891191227fc39d85ee9c870d340db872d1c85469e0db8e429c7705c422889d11a0a38ea8d0c637233f239c68a519b948625bc0dd51998152062a8c9c72f0e6223d28b5c1b722d60be22c5c1b70b15463e76f881c8b1712c462c82f910a2162a8c3ca170bed45fe1c18870a2af262c06351518e4e21943914a6194c20bda8a6c2b7144d393e2eb80651c9e39828a0c0ef01d6053c0c5513782e228446f7512382e244761df86fd1d46226288dc4b30956302288cc90f152530862eb8e61184237b2884c1630ded44060a9818aa1ff1acc7fc4ff584f23fd287cc62d0c0538fe0dc8e3ea1d31f443e7802ea1cb0dec86fc07f060d431e01580290fd142ee3b48522a16f0f941f3802ea14f27fc50e50a38bae019450b85f2a143125c27a509d8bbe25b2844c9ff135d42163f68846983f307c4d74c7d903631f442e507f83a21d5283dc3bf068a06dc77f4efb88060b5477d8bfca0af1cb43f78741207f397481dca4914d1409639690ff1dad3c261e1816b08ad3bfe52589a50e863be642982f49ddb054c0c344b58aa612d2770d0ff0e81371e0e88db38fa21f3c1828309025a00ba6d7c3c51b471ef44494d638e620b644ff4d3d86c60c9268cc3b519530bdc64785f09927233c7ce4c7782aa02d2626c585183b05245fb4c0d86320a2418d4a8f8bc2137430b4a7580b60b6c17b4a5d91ca474a529c6030c0a04c46714a33a032313250fc74d0e9e15ca4fbc4c923d127c60c280ee930f1b4c6a442f385e6462c5e349798592259e348868d005d23ee2e18da28cff189c2cd8d488ccb05f42f6c2c3007514d62ce8d4885e709a48e282f30a6a2f222bec643236d14d61fe840d05ae14d41d3857d0bda194431b864d0cca2adc5a48b4500ca08bc2eb89a9193217cc24f84b1169e1f4c3ae87528ccb0fd432686370ca20e9c378887d194221ec332867f134226a464c895111f62b0c55f8ac70bb233e247dc5eb0696019447d8967121e1cb45298b8e92cf21442eb8e811b6523ee58e8b6506d2004c91183268cff17ac1178dc715862afc55c872d036e31642ec90fe8ccb238c3ae886f08d634e22bec5350afa0ff433f8b5111c632842e4872b08da21c229ac3fd081a0b5c29a85ed0ca218dc3268665156e2d245a2834b00ca175c47d8b4f036e324a47dc8e30fa61d7445587111e96213c13887548ccb0fd432688e30cca259c455466591c621ec43e86650f3a343c0c1847f06d241d458e8b191fe62c82332c75d13ed17b61fe8b5111c610348da45358a6a15f63218b7a8a6b238c33291cb0d1e22ac687886d024e12e641b872a85e70ff42068269102e0b5c8e282f309720e9c2be8b2716b22f6c1a6909b15062a044d18d5f05ea0bdc0d580590a6a2e0c101805f159a193c31c818506ce007c5b78b9501ca175c04591150c2e1b1426e92388a6b426c5408c81151227bc66d8a831346469c1a68645159a380429a457d978e15f41fe8b51069a0b5c1d3909b1506268c8ee82f515020e9c43d8ca10a9e0b5c17b805f213a46c44878733178515f61d3834d05ae426c54189a305ea06ac5408c811abe43a42f68b790c5a191443e8b8b15862e6c47d857d116117b61fe83a7069a0b5c84d8a8313460bd40d487d30bda1d645bd8645099e328455b47378d8222c233fc68f0d2632845a345ed96a20f8c1f0887b10fa0b5c1d389a305ee016c7008ca1201a153c5ba8b7d21da46c225cc4b9179114d61fe840f081a1044320862d16de2e54009853509be249c0198979133e0aec86745358a06140468b92a089732f1c25c83fd234e47741a682d721362a0c5408c8107ea14d438a867f229a17b45a585d9207e21ec4ff903b16a517b646e87368a6b205c206840f07fa469c29a909b1506322446e83f5115621f43e98b9b0bda149e2ec8dec897323741fe8527168e1914347887d156e21ec455879d0fa612e2293c8dd07ea149c4b3c7150e6f12042aec2c91e95149e293909b1506292446e83fd081a0fd4455887d10f61e7425c87370bda1914891908889730d3416b909b1506268c5408c811abe12e487482f516f22e6c47d81ab0c5a22c42be8b8a89730d3484d8a831346380452a8a49234e0b5c1c8838f097223ec0db87490aba0be424f91f691f72de45cd862d0b731af45c544b9869a426c54189a31c020b5c5408c8113ae))) (q (q (ReplayFast.packedGroup 6 0x41928e3c365238d51ce31691ca896b122c25a51678532459a63bc05518ed51c628f858f0a4551be7868b12a8db07543ac546b86de442aa34ca81190238d2a33c35d084a0c92a32c40d204d518e0589320a8c30e9ca2fc059060d517600481cb1e79516e4a68981019235c41044e9d86623a72a2cd3a9155517a65548edf0bd1515e93c90a8a8ab1ab437a545380260d4410654519aea195a30cc6b30c3231bc696544f81560d84194544d8012020aa25cf3d2776002499050979532425c54e54498eba31b2a23c3b514c15116032833505ed510e1d7914ca883100c6238d64a87f01fca1ec377061150ee54c8d051bd13ad61df8eb4a8730ed4449543783a20dc4182543588064d7aa19c8e5216550c6467908ea85f175c786542d8ca61dd2a15c333036e42c46428f16a853068c0eb542783ae0c2aa12c07f0c0d508e03f830aa84307ac192541f90b639949794e2b87ee38aaa0ec3770c9201fc7e7541b8012068479e5419801a135aa0bc2d5063529962588dda900329944005415884a36f2a09c72d0f3e39126d1c3b71b453f4616a8fd0a823423c68a8082a81f002c041540d8bae243aa05ceaf11655026009835102e20adc2d886fb147228ec4c089ed1dbe0834882873f1c49501e05b932083cf25dc0f3426184c2099c22b54058ab21bf28e7c6b7239d500e35c9401880e22d29ffcc0f1226005a97dc34725f54ff63d3872d1c261d0c1d393fb83520c129fcc1a103ad4fde1a9885ca7eb2a9c6b091149fb71fbc7ed8e5ca7e70aac49153f19ade4fb29f7c229044e06840ed53ed8d5a35929f5cd6125994fa63228eb0a7cf00240834f6f8f3a3dba9f2c8b5028b051430a53e3878622529f0c36f10e54d3e157934ea7bf1ee415a881ca7bb175c6be53dba36212da9ecc3f51dc54f5e0458cdea7ab0cec03283bf05aa307c9df53d38fee4f4620988b285fb019417e53cf81261b1c30a44fd8b1213f24dbcd5f190226da9e6c1cb06152726009835113914f2e5538aa5142633242f78d879122127c6c353c99bbe4f1e69892cea78b0ebc44953c38782113a2bdc57b0b12206a9e0c7ef1db14efe2018c22a77b0adc22b53bb8612014479e53b982ce1bda9dbc261089d4ed61968215064d4ece42d8c310e89364e6c985f0a7631e9c3a147818cd21e044584ddb8f62376a785c7a11e154ebe6128a9b17fd4eb696f8450a75705c4766503b8b6212c440d903b0e814ea651e8e88a74f27fc9d2c9af18454e8e2ef905125e9077e15681df04154e866408ceca73f03bc076805101714e7603f8602a1431484850852299a310641ae80292736048409383a508f622241488cd106094e6e1ae8306a7330ebc58753978596211a6e5c1b71b9628aa9cac76b27270db443753918f3e1e3a9c7c90d089d4c869908328a71b04bc6da938b80160212513c3f705ba289c90ad21507354ae61848305025a4ae29c4c305270f0f541eb802ea70b0c2418287550eae04b42b792b984f600ba532c90314c90a0614092b8a7070de41bd801aa703006c28e537f8c6218029bec571026200ba87ac5e521e9047e33c888b029a047c083537b93ae19a425088b50b0605040208113051a24744938bf712b623f48b980f926f30b8c4ff53778bb22fc29bac8ab0c0e1d4418553738b9619043904e238f76388a9b8c8e5059211f22d2d0d10dea1bdc2d2811918214dbe46f82cb109d4db64598cfd25de0a0c5fb536b8b9623a43955369804e297c3e0536782b602d29b2c85d186238329b1c079010204229b0c06726b63534723535f85aa0cc418b535d8b5e185a9adc16f0ded4d660ad80b6a6af04b40415355971a4d4e18c809515894d4628a8db4a69f0ad4608498d891226329a6ccc911214d2e2b784d2a6931af445853478e5a42aa9a2c5610a8d4d0e13982d09c770d5471d53418246041a99fc6ad22b14cf6128827ca677300c6965339896235f299bc3df08c6049c1835335824e1202999c87910fe10f2998c12b03114cbe356895ca65b0cdc16a8caa9def0dc477b4c1d8af63072995c30706160de40eb53298bae3b5230bc6b30de9161630b85850c294c9e0da81ad18114c9604a80c4a6471da498a5321a5ce0c9a64ac06519294c7e3b588768afb239c2be531d8ed6317a8c0d18118b54c6e35e8e4ca63320a43934c95896232542c5531791b24c56326886ca627177c3548610a623022c196530f81264c3a0a5c0f507f6052a987c6bf2229081e15881b5040d4c362e590baa6171b0c45a530981660cb2983c3c700c20bf2982c29309054bf62ef92fc8b1706dc2c5885318b14c0e0a78482a603168c28e52ff854e113a6b8c08b1ae14bf635e8614a5f74a2c42a8deca5f31bdc7518ddea5ef022c1fa8326a5eb1af445a52f38bbe1aa430a52f1919e21ba977c13b027a22d2976c367015634ba975c0ab0c723442974c1f1006a02da973c29f03e14b9615081f0a5c70adc1df8f60a5c3113c44992df9992273a96dc17d0e450a2614492daa5bb065c0c782f4a5b709fc22752d985c217744ff52d78af216da96ac6fd0af616d2969c4a318114b4604a9114a59f17642f852cd954e359a963cc811acd4af615b924e87770eec17a92b584ba113a958c6330c0949369268014920b24144e752ad877e100c16a8331154e2ab494ec9a51362243417a831703f64a72950c6bd23de) (ReplayFast.packedGroup 6 0x159c2b6872aab8b0afcae1c42109051ff63fe8606ab8339542f785d9170d56fe25e851d2b7b157c24e4e95805e313c74a4df1869237c45ff55bb806a00dc40855b98ada313a6d4c5cb1b5156de3b0950eab6b364466e55b385ca243aad8c5b129e131060e28c40ab5f18cc9ce55ad8c6624bc03f86030ada3d3485b95ab839a0c32926c16f02e24932497c07f256103ce079892eab531e84971503f9dae1e7c81f55a7a5be42e24e1c3b52872270c1ce55a5815618e431255a392aa03e2ad0c3b51f51567e31794daab3b10c401d559b8c0a29ec041559999f6565e0f6832aab2b1c1c3808600aadb259c301956d0105564e15f821e9a5300ec2768d289a3301945958d1916b156461df8450ab1f05c45da558d8e561b4c2e7558b8b9e1caaac4c2951095561e2cf815f186d4ad695a82b1041945ee0b5917aab0b02c43155583858a09328f0c42323c156060d48c74aaff21344228275059955f64b8891aa71f4e3c54f557b856e3d828c7c7a1231d027e01f809eaaf3201c9c855778a6e16842b3849caaeb0f740c452d7875e27e466389ce8a03140496b8504aae7089c112827105a155c61af947caadf00bc2678600aadb00ac09385cf0e4555ae79e80850052075aab4c3570026218c68680c698eb0d5c0098c74aacf09c416755658c8a259c301556383960c22ab0c309060e28c450f8c4eaabf074c95c87589a5333ec315471f803e03ac072871f0ca91be669486f8a47b0a4c1674ecd8ff648f24e3c5d7138e216a74ac07b060d1106359955f112a110442f8a811516320451e8e951a591106359844108923b34696555f8d662a645498a9d1a0a320451e885f1a5a111c37b4d8b8c9e513c05590d51fde362c692555d908220d413e555b8bb239da4b7c07d005d06f61df8289089e0bd41dd81fb03ca25bc0de542d9aea50b46bb5559889e346c17a555791ca3caaaaac36f06da006aaa9c6310c4555463b7864706da21caaa7c35f25715536aa68ab7067a2acaaa6c35506862c42aa5cac706aa2d4a776c72b1dda1c82aa4c1eb001d551e32387691e2155164428b38948b3b5c6428a44aa8709bc1265541856e4982a9fc1c3060954f61ad90bf27d90e4e5538aa514aa25b41c98790aa772a0c5408cc919024aeca9d953d0fea1cdaa9ec41124fb49c493e553b9502320495d8a83199249c445a8cfd0d8649f6491927caa73006c28d55379b223ea2a9ac247007554ce0f587788db71b6c01d55318ff6304241fc83f0e4954be1e883cf005d0e1e1828387061554b63968e130f4e30eaa95c419064954a64598cfd1ba14ede13393b6a56b098c95a552786720b7c0f091beaa4b26fc7ae5523865e0c24815552184ce0f22a8fc6870d0600baa8ec3090386003aa8dc12921bd54661b0950580fe5412a8bc87910fa2e9a9d8c72d2761545613b81daaa270dac86a5511868e29d2a87c1d120fe1d5c2b792b8aa1b2f642018b54aa170cf477255098e4a1ca42b485ceaa0f238c7955505a1be0c24519950384ee540609883eea9ff09ec13c830ca9fb46e4a7dd2df278953e603d94f786e60c1aa7ac85b151628f45408c811506332435985d71c663edc37b8de5228622d4977828d24514c66311862b0c7a02d2413c827263153ce0e88308a9e31e8408e8ec6a9df1894a76c051016932c631b8cb0a9d7180c303864109a553a60048c6106c6014451854e7926a2502124c29b04913fd626691b30ea61d5c53d8ff4a9cb09e4017531f86fe239498f54e38b2a126c2a354e1801602daa49c1552925537e0938186a9bb1e8458254db89d6188aa6ccdfd1609535e3b693bea9ab0d0c578497582be52b24b7c97512dd3c962188f24a9a7061439454d199923372912c66f0cd2050c91254cf8eda213aa66c2c90909532e16e8bf0a1b7211c42282c90b923d2c86d40af815e003aa64ca9914263952935c84d108e168c3ce926b0de90c7e20682dd063d531e2e78720a98b05f439254c3a38a2bcaa60c8911ada3592a5fc2a3064952f60ae815f064d52ee38681831f76212aa5cc1ed1b79322e0098c8aa96f18ec8fe54b59db235b49e254b38c6e188aa58c9ff154a22eaa57c59b1a4952b6366803aa9574f14a54cd6d2489529e64089c5116a22c4334828d0b06374285dc7690b961934929872107020dfc00d90bb0a42125c6d854a58ed2193428c54a385ba527a70dc3311c3552862eb949fa2322242a4ecb37036e2b52543ca8715a5526e198834515a5526601486a4a92f2cf43d88b36a92b0194a23549380aa041aa48caf515e22ac4579948f86760fdc4fc548d8f622c046ef8b4ea9172cbc0328ab4a9132deca43cb0316a24bec56254858ad21a92a41c58d0abe1742a40c0a90c4951fe0b88a111bd951f60f68324983f307c611547b99b228aaa3cc4f528ef147c290856709ad51d600c8228a77f00641135391854200ea8b5c0b30c4941ee83d8ae4a0bf214482f50498bae4122179c2e705e500960fc8024a1ff0d2c8b550578f3e415a68cc5d91a31393e21f90fe84d322b4134402185ce008271fc33b277d203e16a8e4e901b1eac71f469f901a00e4407469b8d3600ac34f42f383f20bca012c8ad0049346616b8d1884d30b9c1344021915a00828fcc2d723f13bee1988efaa34f0d348d34e4f866a393a945c72d272141961a3928aa09712448254495892a)) (q (ReplayFast.packedGroup 6 0x19e22a2c88711060a6c14f80352cee0704004849f1e3e151428a95832c8a069ab53c2b7169d5a96210832111e221c2b51cbc117a62f64594833726c9560eac186788a8b070478f8883006a0034004849f09a600ac08386790a8a59160d486a707ea5912b50d643154d5a7e85f9280ad3b516c5535685ac065a12b12d625154d5a465489691177d5a6e5df8bd11bfa2f5ab4cca910e92224c59b83b5160159de4459676ad2f09140d356958d4e5a4eb018bcb176e22d45538a4b0e822a44b48cbd10f3e2f5ab13d54d10b94fdeb01962698632f7c6188aef27ee2d6ab3bc1c12cee1d3c2a2968f910e3c7ab45cb3f165e080c55a4025804a2c22b3bc1c12cee003424f84d707da59b401585450012041c33c888711065a2ab46d60307ea10845e588b5154e2a945258cc90e8a2cdc5dc8bbf169e2eec1d78fa8ad171a9c0d4887d2c065a243b48bc5176e1d145238c2519022a6c9598bdf1bce2f4ab44c1a92c455a1e474884aad0b5a043a256838f4252aab40c87d148e30946408a9b116a3ce45ef9001278a2d6ab3fca47184a320454488b510ba2f72b3bc00d09aa13443a785610a8b1514b36c15f02ae19e22a2c03b1a4a0a6c0d341c191161514441966d0a2a145c28484cd0992221c01b8039087a070421c5583acea180a0e0c039006e180cb3d95830dba1b340e0965cab07180cb3d8623038259dcb3f8772838300240f583650652560c0e0896f016d59fe3b6965d11d24dcab3dd6570102071c01756758242041ab36c037111600e4441843d08721514b36874f099e595cb3a86cd110e59ecb3ec7652cb959eeb3887612cb959d64438037007210f421c80092cea59c4b3cc7652cef15f4b2e56718ef254ccb3883650652007406780d90c0559d601c803708721d84b2e85c311d21c9c08f84670b32212ab39d1c5168159c63bc953306ca560e0d39583043d59b601b888b0072220c21e84390a8a0034004849f09a600ac01685610ace041c33c888710fa1a9c366859f049a59b4b0983f5093e58cc3b588e5109621c422d85fd2cdf0c1cb1fd1c515e62d0ca4e963eacdb580c3bb81eb178e069cb35c1a927662edab0ccbbf2c322f5ab24c2d71aa158667068bd0a8570ed4a154545911600e401b800d07ea127cb24874f2c3214e42ca85450b1a165c81e84d10a2a1d9c3af8883087a10e4b2b862310fa59a6b2c96678e4211a4391566595ca2ce45a890b91605598e182830b06c2537ab30c0eb01da049c043565f97562ce45a88b0324622b12b2dcb3d16aa2c1c5d78c5d159159465bf85d717215866b24874f111600e401b800d093e220c21e84392c321d7481e83692ca21a9c36e86cd110e21f43b2875d2cb60c14b2ed1c51671596e5e483f5074e575cab18059178a2f2c45a8aa7154a284c6648b7b0be63ea42eb8b8eac33222cb2480370072220c21e84390e9e0fd424f96192ca21b7436688872c961d9c265965710fa5966a3491c52ca5595e627965586ba0c12b29cb310bae2cbab25c00d09a254ccb255651806e003400488870cf21a7c083802b09a2142428985a0ac9f00340048679020e00ac268964d8a2a1424311564b834e00b412656199116220cb24874f001a1d7c3b084d10ace00dc004802b020e00b400f8039087221f421e88870cf2093436e86cd0b3e069c32a96330646592c1829619238a3ce2b25d5d708ba03b4a2e5649911600e401b800d00120fd424f84d707da13540158515020e220c21e84392c921da4af3c883110e21f48db86792c06239c35386dd2c0a2a44af35649911600dc1f68009001a135c015810707ea127c441888710fa19e4b23c6a72c6d59165e5963fac7e590eb01962594965892b20d63d2c7f2a9c45a563d94962edcb1dd6032c731d147fd8b05036e2b9ab1bccf12c5158d65e78bbd1ff62f6ab19c46508c2212ab18c37321bd58be5418d0514922f245db8ffb16a649a4582562d990258aeb0588b4ac532f745ef885b186330c47fe562795062924b12c745176d588eb018bb727662f1ab10cbdd1afa2e12b0fcd052bdd33c667895eeac3b216c5de5619ac322f22b0dc2cd11de212ab0ccbab178e2dec5819617971a53d622094f4ac27584c5e4561586f254fab09d60315222f145e59601256558461bc8304ac1f2f7c5ca86b317655836b058bcaabe357c45c5560b97561acc5c6560997b22e443598baeac0f2f2c5a88bab171a2b945e18ac51c6a42fcaa0560597ae2f7c5ca8bd1177e2ecc3cf87411a8a38d2b01ce0f176d579eaf395fb116a580655395ff94961d045db55fd9a3a2c0aafdd5fd172d57e6afd8bd4a8d357e45eb8bdf17b62e545e88bb328d2216aafcd5e32bf257ec42d8a831502322464095fd1a5a2eaaafece55170957ee5e78f0b170157e65bf8d7d17a957de5c986b3176157d65ec8bcd17761cb445a8d450e8157ce5238c2519022a2442d8bcf253e2f72af8c6b3175157be42d8bc6abdb0c141858377010957ae39693b2abd32f5c5ef8bd11bfa2efaaf3ca0f142a320461288b51ff957967068b8eabc72dcc5c88f0b171d5786288856709a1577ea6f8722abbb1564a9055db84ce3042aecc79f0e5a3b82aebc02b005a0fc2aeac0ef1fd2007aae9c1b7068a0822ae8c8e929a5573e204840b17ed57360e883710619572e1da8b42ab93059c37b8147019119c64748670ab8f) (ReplayFast.packedGroup 6 0x1644b1996370ed62394425845b2cdd5b5635396372da723948db5635954e292c682885b2c695b3eac196cf0ed21dac472925b25ce46dc33c85fd2d8d5b3eac183f5093e5b3cb68d6292d662f1ab67c421093e43ccb5085150bfa1ddc00e82cb06ca0fd45e3885b150626fcb1181a9043e00ec191862b061213b4007805716722f2458180f12c915a86312862300764ebe05884ed001d1c1e4418c312b0607041fa849f087210d414f94270d4e1c1cb5086cb275e190cb01969b0c0631849ce8079016d4ebe24f95e92c061dc49d78515097e5b3630196c980f2003ab50c03911e21bb4b5087710eea18c4b61c36d10e15a8628484bf18ce5a7e058800e8e0f30c4ac188830872509c3538295054600e421a83f5093e5a0438287070ed6238c68e964116822efc5ac8bdf161640dc5765641ac823ce2383d583110610e4a1383f50d4e5a7a382c7050e0e212ab4fc49f178e456479c56818d4e127cb5d86ed2d86212c4778c4b0ed21dac02c8d490c4e02ac5e4844dad3e5a047fd8f3708995a7e59b8b4f17822b8c5d48ac32d0b5a7c922444d9e725a0445a96851ff62a9c5568ae716a62eb4563894d121a05c42265583806e560aa13c88318620fd401c8035053e0a5478f86792bf2180c28a94272d925a843218770ad433c7c33c95f90c06145424f96cb1896192c432886b1ef2121409181070016134caeb830903522f2cb50962aad9714543b8561d86e20c1c18483a703522a44b5b8a99149634143a4961cad931454afc84350ee25b1e625864b10d65b16194962f80aa02daa13cc31006a57e43018515052a0a7c15180391106127ca13962f0c865a1c47485670e3a134c005810702461ddc65696c4a377309454491baad8b2f1c42d8a83149233245db8bc91ff62cec7618b04ac5f14541fa849f2d76212cb19886508be0c1c7218bc710b62a0c5408a4919023ff445a96230352087c00e86332c15390e8e28b3b166e2d0459f8ad515e61e9c7215427986200d4afc8603052a0a7c15180391106070424f84352d86190ca138bc72c5e216aa13c0352bf2180c322862d0c861454a13800b016e32743bb5427806a57e400794eb020600b4b479426ad875aec425886511dd5b0659d8b37167e4d9459e56bb8a26159c2e6567f87d609f20ecc1d904f930c64458c30ac7f2d1c19e8b14abcf59fc7fe88b5154e341442e9634986321f461896af2cee0fb40e095e702ae19dc52d85150076168433b888302ae57e434f8883087210f43b6803b0b4220b439096b106ba5582af3c88318620fb41fa849f0cf2057c21e84392d7658fc28a87692bce00eab1fcc3111060fb433c815f087210f40e096bb0d4e5abc1fa849f09b200ec01686cd0b3e58fcb4956bf977e2f443969604ad7b2f045c28bd316e22f7c5ec872d14c958fe1b483f511ca1dac42581d708b60c14b1f56bb91060fd424f9646ad63220cb5856b991be212ab5acbdd1b3a5a8e5e08bd31c1a2f62b46cbdd2d462c32b3ac4652d1957e602996749f63580c7bdcdfb10b62a0c760ca491f6137ee5c08bdb1726175cafc4c31806a0fd4441887d18623dec7608dfaad1b118c3954ec1893e5a547604fb19992306c54888909d835abcb3b83ed093e19e452d85150c465a4c5e58fb12c1537ee4418435053e580c43e96af07da0fd424f8f391bf614543b796b50d4e5a0445a8aa51992306c9d796b72d1a0e9c7604c1b977e2f4460d8bd6ad6f2a4444956b58cf25a94390872310ce047c02a8328ad4b23c468e965c9bf7127c43e88832c0600d41f683f514b619e43539681176e1d045488bd117062f5c6fd8b6ead1300d401c96a50c3a1bb279cc87d11063ce4904cbdf16b640047fe8bf327893dee618887d053e0a8c4418295006a00e4b5783ed03820fd43b4876b1096136452d88e511c6219c016968f0cf210d419481d70d4e1bb418280ab179622d48e28aa7165e2cac5a08af3156a284c97d4c31acee0a7c14a96af07ea127c61887710ee6145428b968908422f1cb1181a9043e0cbc1b8846508c621743958a8124123204b158f7b11695a2614f87732c0621f4441829507ea10d4b4496b50d4e5a6eb4093af2d363ff2b5acbc711da188c39096292d67300cb15568986be59aeb44821e98630a8c14a80352d5e0fd45e38c312cd61084b4396b30d4e4564904c87d11063ce45ef8b0d24122ca2b59c88307da19e452d96b18eda5972b35c49f110621f45e383ed2cd61db452d86790d4e5a048ac8ffd9ffa2f7ab35cbc7206221745418a4913462edcb1d8b4116162d645158aec94b7135426c800b14b530c64418c312cd610d2b57c5130ace1362b35d3fb0546127c5e3966b06e20c140d493f7a7ee216ab35d603093e59aab56c49f178e4fecb0182a32cd71ddc28996332cd60c129fdc2950546313c22f8567109530c614f82a310fa0a5401a83ed03820fd424f84212d5a00ac016968f284e19e4618835f27f6588aa13c1072926014c64e9426ad5b21f444183ed093e135c26c800b0a2a144c3b6884b11de30c4b55c11f0e4530c6441887d178e30c4b54c6a722b15a3e015802d07dd59de284849709a9070644581c0a75f2a449d788b5154e2a945258cc90e82224cb22cb4f077e2c029d7cbc1161a2f645ad93af1ff915160e3827c83830704ac1803b053634942a2874f034d560e0af81572d1e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f7c586966705ae270a382ca831502332464088b516861c145ef4fcb910625d4081870707ea47ac35393af27f63f2a6ebcdd717bd4fee3538761205f2f2c5e3902f11694ebe0e087070206220c4ba91eb23be10f401c874f275e572c28a851309964fec62786ed2cea0c12ae5c295053e1d3c3bc83711dee0c1400e8c4f098a003c038920ca7f71d3c28a85090982003c313805124194ebe44191df12ea10f408187070e9e0fd49fd96c70609375e5e98bdd1bae2f628f5d1df087a00e478f874f07ea19e407895f9241a5bac78f867901e21d846a8cbc7205a2a0c4df8b031e462ce46a88bc892eb040c210888323be1c1c3a781c123d61d943b181f10ac24ebcae589752cf9572e1b48c61060a512c184845f01a6418a9d7c76503e21d7434f83690ec61d3c33c95f906124ebcb3e88e7236e1944b6253af8cf200ec9d786372642524c30f802b0baa16828f5c1031106477c383874f07ea127cb3486a723d65b74b738fcb978e216cae58a8117a22f7c7e58bd6ab97216cb678a8119022c0c45a95ca804b2cfc5ee802515d55b9e24f87070e9e040c441966923be47acb6e876123be1084a56965cadbb1a9c1fa91e106ba0c142cf859106120e9c22d845f00b2212c6fd96cf17062e542eb8d94ad9f5b7442d56698206108444191df0e0e1d3c1fa96d92dce5b3cb3496ed8cf203c4b75566987ea127c78f858d0ac214543b39668ad9f1d7c3b0965d11d25b3c7ee56e78e0e1d3c8ef81032db20fd4b73964d2dd603c433c85618ac2126426856eb97925bac42d96eca75f18949d78622addb2cfc5e78bd516120b5c3d089c2add72a0c4df8b032c922ce2b74c0ab0162003c32f84970c455b9e383874f23be040c0e096d90842220c3b0803b2cba170c474872708ce060c231968726421664b70d4930cf15b66b2b835d0ac20c24b44d5f90cf159965418a81199232044598b430e0b2f4c5ec95a1161919de7918b02820721f408191df110610e401c81c1052a0a6c14f82a3086a1c1c3a79665098e1334267800f2d12180c33b80570642187405186ed003a1c1410f86430ef15a2603c807707d609f4017566582061a9c8ef888308720a7c21a87070e9e0fd424f96d90eba1d94b4496e12cc95b965a08bdf04d22c2ab32cbcb116a2ab45e2890d2cc95b8e598826915f55b86630836301160c241828059074e2f24b41d6e116fa2cbc5a38b852d062dfab70cbcb116a2a9c5528a131ac233242f99115112659443d08b8eadbb2a0c5408cc91902224c45a9666ad130a7c21a86cb2d123184ac156d982061a9c44183f519e22f2ab63c32f0d4e2f1c42e8a811902424a6e0d3bb0651040e8ef8883087200e478f81c1052a0a6c14f84350e0e1d3c33c887d2bf2370430184c7099e5b1c007805502060ca4017832f2daf09f4b4ccbc72d1b2f24b35c86315063324739566797a61e845ec55f5aca62cc47308ab4a8d30ebc5a851df806e3c7cb364dc1910610d4383874f03820fd421c8039053e3c7c33c80f12bf23704005805502060ca4afa91df207a3184b3e886b10ce159c39051df865e1d3c24f961d06160d841d3968f030e134428a85130ebe1c8c6fd946910c62154b2991df150558765e3885d150634144df8b51160629c49348b4094e30b5c53855f58c5614242774dc1887200e478f86792bf21d3c007811f020e13042628123061637043ae967d0b9e45426e0cbc71b822f22af9c0e7064203baaf4c6372b07509ca6ccb0304d22ce2a13d1c51685370642d8d05160649a45a84c31807210ca383c88b0e0d1dee477884b0ee11c1e43e8c312b0607041fa88830e0e3704b33843d053e0a54a13966b0ef6190c473887106fe59d428987748ef71a9cb48849f2bea1dec28a84bf001e3154a6c968c8ef7127c35396912bd257d43bd96dd2be65364b6b85fd2c395366af488b5154a33245538a4b2bce5a64b5b82f129b22c02b6bd39d0c06007403c8081043e003c0e684c3005d57ceaf996a2acd7560cb33843d00721bb4b358c4b2dae10f401c86ed0c62312c3538295053e5a441fa849f0eea35241bf862710e253b4067845f21ca087c58181a9179622d45538aa5149633243a48b3728722efab35c6a72b06599c21e8295053e0fd424f87710a2e1dccb6e966aaccf599c3539613893e584ab65d49d15e5599eb6c857d2d96560cb378f1f0b1a599ab6dc62d2d415b66210958307ea127cb0196d917922a445e596012c555b66b5085150c621dc2b37d6db0cf1370638388831862560c24f966f11d25b6421e82a3052a509c42587050e1a5b843b5860300b2467c438832f17922edcb1d8a5113562c0c7918dc105ee0ed4a4e56e1ab06220cb6c843d0546509cb3782950e0e23a4425870d0d4e0a541fa849f178e579c197848527f64564b6fcb29066e2c32b6ec32f2bcd5b6eafc8602adb359bc3839583084252b461887072cde15f421088e91106560c1fa849f26e61ddc1658bc710b62a0c5408a4919023ff445987ed10965b3e2e1803aacdf1c1c4418c312b06070424f966f087a00e4151829f052a509cb5d86ed2c66212c47296cf0a2a18cc00e966b0eed5b3eac1843d00721bb430196cf2daf142425f8c672dab014400756cf852a0a7c01c849f1a921ddc31394ed019e59aab37c707110630c4ac181c107ea127cb6786a72daa17f48f586ed0b3e) (ReplayFast.packedGroup 6 0x38ec340802f001a4b9c0058dc12dda1c543888713267a1c1c1fa92eb0c56056c190843905921efc24287ed074e080a8c3cb81167e2bac5658b0900ca0d2c16b918684075bbc44a8b4117062f6c5858acd05ae080ab77ca9915263414640885b11662f72b76c00d0c464cf65e38d911cf65bac44a83a72cd20b24210933c9b835bb4975862b06423702b76cbc72d5a02141b083051b2239ccb75cb8327ba2e52b56c30906160cbcb464e3b8d4a59743bdc12f2d5902260ec874f020615b4044867b0bfe17e434288831c765bac3bd8435241a59f23bdc74f2cfa28cc3bd56eb8d0a19ec2fc85ff099a1d3c1fa87792dda2f1cb3c84ef0c465baab3cc0372cf15bb6a8c96c4add75acc5e556c5ad8a2f1aa8cc35f061138ee4418103011217fc0ec867b0e9e1d843ae965d1c76483421a4e3b8cf659742b68a330d0a17fc2b683f5178e3f2c342867b07ea546418583a71c755b9e5818bc51d863b1c59d56df9662025455a56dd989e5732044c1d90e9e040c2b68db526a240f428b85090a261d9c3af888310fa0222b68d1c51cf72cbcb298d7c811315b404484351cf604bc35296592b965b3e6278304acb3118c23287289cf710d490695ca811315b4b2c812f0d4a00bcb679657010e022402881851cf55b3e476872902a2537c21c829f05360a5413e83eb00e259fe0d3800eacb3188c2b683f5093e5964340802f2cfe4834b628024ad8f2cbc5c2826915f15b165e4885b2d872a0c66496b196063b0c59c567f91da1ca40a8818708725a9414d82952cfd596635296592d5b04c41854ca5994a3952a69c8d529a55a961b0830883b3221c0ec415782b6055c02b5669876a0ebc57a405780ae003ab1acb3719ba2d3a0ecc1d90ce6040aaf9cc4f060d5626627830c8e0f0a8cac441d99106040c383951f0d0a17e42ff867b0ada127caf981d9097e1da43b789750ef60dd46278a3f23bf0c340e3800e8ef710d44788d1c83b357cc3bd81030ada1c1c2fc88830d0a547c33d849f09a600340ec91deac4721c422cc36d0ee90766128876b25ce588c16488e510e2345422c81d8ac4710e421a815b18c225d68e28b3b166e2d043d38974abe7220c081856d25861c1c2fc8623093e1a1433d96aca80f1fb4b1a88b28ef7040c2b692c30e0e1a1c2fc88830c461a14a8f85ff0cf6127c01c803505460a6c14a96bb2d4a002c00684bf0ef6501c8ef88e50f7d501e21a818b280e1dd447896c2a80f1dac425801f10ce57cca03477b8ee21decb1187bf035259a2b52c1030e0e19ec2b692c30bf2220c311951f0d0a127c26996ad0ed21dbcb5284352d625ad668a965cad6310d414a829b08be119413e965d038e28fc00756a588425a92b56c3f52da159e601c843caceb0de43ba5647ad2222447608a99139e292c3a08b37163a2d3c5dd944315c536766ce8ff69c77216c5418cc9112a2ecc5ac8e3b15991c1e43e8706ac0b236c8db55e791b63e72ad0c2c92d714fee9ee8bbca05f293c6128c99151234ae42d8b811caa2e4a383c1030ada136428b85152d5e0fd424f88830e0e057c695803b2c8e1b3436e8769200340bcb5f4d2ba7f62f2414a82a30072057c35383f51a561bb4380884b2d2222448f796b49a570a5415186a707ea1b2c352812f025625d45e395e715220cbc3b6884b01de23bc21090148e0f127c081856d07da59dcb578db109b2145428b88830c461c1c69587690ede580c34f902f0b422efc5e88bdf2c0a2f5c576803b20ae05445ac88e70e5134ae311888319e240bc1fa876d2b421fb45e389751a564002ad0c00d0b4200ec0a8815b2c062f1c4ba95a1084658cc5db901301da1e9c80a8b3b16fa2e3c16e8e40ab4310d4990832f10ba2a0c66488951e6e1e9c5db4707820615b426c849f0e0e4fee3b491df979240beb488975ac0625d2383c1030ada136428a96770c46127c3838cf197062e549ee8bda8e0f580c24f87072d2225d644895ff15311c1e081856d05460a5414d84d9093e5abc441876d10961c1c47496ad2d611c1e5e3962311de06a4340802f04fa39cc54c8a4b1a0a21745a88353176e3fec5734103910e040a382d387061507060af803a8207222c08141bda5ba06f2081c87d0206477c383874f0382220c4ba84c7099a133c382875d19e210f401c800f1e3e173c2778e99205e4fec376864311ce59d443853fb989618c40288626a05f59bc321967c99e328ccb3c47058e0e25d426784c71106040c3a781c107ea33c4817800f1d324fec35387052d8a22d45528cc910b62cfc5e78bdb17aa568458456c597ba5b7c42e53fb8e0e1d3c0818975099e0704263888323be33c4817843d001e3a6401c8f1f07ea5bb2817c74f099e28cc1fa8fca99e31c1c4ba84cf098e220c081874f03820fd43b08cf1001e4fec353902f1d33313c74c53fba3be10f401c8f1f07ea59bc33c85fd01e248346a84cf191061c1c3b08975099e040c8ef874f07ea10849fd86a7146633c45a1803b0d9a4712519c35d14660c12b34c45f04f94fee44187070206477c3a783f52db23f2e5e3885b150634146648bcb16062f0c5e489c396720b5c1da87b3287125d644181030e0e1d3c4ba8fcb0eba1d944e193fb2b9753645e553fb8d4e0fd41ba8305074e4ebe5e588b5154a33248f5c8951791270e8ef843d00723c7c1fa867901e257e490694d91686)) (q (ReplayFast.packedGroup 6 0x216c5408c812edd1c7e6fd871f2eb232ccb688bc6ac434584b10575991d2592a38fc035005a00ac01b88151bf65a3cb0d86d12c9619e40788105029a4d9c39180871796196c38f832f2c3b5e6cb0e40ad910e00dc78f8dfb1106022405696fda76a5ace5e595fb978e5496b828b1f10b62a04640950b98022ce26fdc15d2bf502b644380892e8e220cb7e80ac97c7100c5954103abee2f72056c0371e3e00d43a7849f015a542c3b384ef09a200b42b3824d17c65494bac8bcb2e0a37ecb59885b163e2a042068c810205549601b84ef0da205f4bc9867901e204140aa800f034e18ac10a8213042e196c5e580e508f601641d38bc710b62c7cbc88a832a4a594abc8c85b163e36545419525165d2f8e476968f2c962f8cbacc6df0c5657ee0aa8678aa1757ec3bc5161a2c22e125f1cdd71bf6216c5f18a812a163204b04974b0fde5d42b25c6d12f4619e2afdc0ad006e3c7c01a874f093e145428984cb03ea592cbc988eb2f2a5d5435386df1bf6216c5418a8119123204bb795faaeab19e46db8105029a00bc007848104d6069ab25c49f11da2f1cbaa97592f2102b601a874f2f521d9cb25800f015a4ed2bd4d7a90ef21d3c28a851309965e4cb2b96e5004a47145798b3b15aa2cf41a687a11d515ea6bd48778af57393459e57a991da127c28a85092eaa5e9c36f8622af4f5e446fd57a5acae5972ba8d7511db2040e0818b34af47053439357a1857a09f2bcfc3fd2f3b2cd43598b30af372d44bccc3fd16715e5e1af8304ae370adc513550b90c62a04640950b17662d64b8d8bdeaa173fe45a18b5b2a162ca2bcac3a70ece132c62791c5004a5b9456a8af3069a333abc9c6d125b55e4642d8a83191257ec42d8a8319125e445408c812f2658ac1a983fd15a95e4e4318a8315023224640962b2f220ff45a08b3508822cc2bc8cb471caa2d22bc7c95916055e365c68e6115895e2e5c78e61158d5e2655d8adb219a2d1a9decb51277a2b9211dc3a1073a0a1411d578795ba2e449de8b48af0b59a45818925877e2caa091c12312495e0e109847aaf0339545bd568b85ba3c6a732c85b1cca445299ac12d266955f6b458af2837755f40dd577f96aa0fdc591577baef62c52b53d6a715c55df616e89feabeb57d4587577b87ee2d1abbcc38b146148beb82922e9bfb2c745908dfd16455dde1b88308aeeb0cdc1a78ab2aee72cdc6008b1caee32f2cbb7cb390dd22c7abb6cd1317955dae0f481a6a2972f04b90914aaed32cf47618b06aecf1ec4a1c573fae7e2ceabb2c1cd06095d8e3658622aec308f40d35549a76a36f40289548aebf3514b96575d8bae3b82badd3b506be0c9410881eb001e0144a8c54ad8da252b2bacc6df2c995d1e4439746aeaf2cac2018b0eaeab1b44b984545810201e4627802f0a8a003aba9d6d50c4d5d465ad8b491c662d32ba7ced917955d36afc830a80ef01dc007574b971e2eb4b898d2cae93003c0f7803aae8f21f4b955745881a2c52917d22f11615d0e36e86df2e8329e401d921f001d5cfe2068b20ae7b0d04573573bae423fec5e45739978e216cb9bca83150229246408bc92e5a22d2b9acb41081a2c9ab96d013081a5cb27c2c0ef147e3e14075573397822f4c5ef8ffd17e6379ab98c5150a261c82b96d72d166d404e8098b1cae5f0b742068f5d180248e412d8cfd07720a2c608572d9ff62cea809cb2120263fdab95c49f2e532f1c42d8a8314922f24b93d71517855c9626b83ed005a19e408f85a1029a002401d81f3049e0a92b65cb3716765b2c3968744ae4719e4391814d2cdd5c8659b83fd169d5c7e5728b3905e62c0ab8ed60b1ff15c6e7278b94ae3319e4a4993b4ae2f2d041fe8b58ae2b3fec5db571396760ff45a95711a0062ce2b87c2c310955c3633d8db0ae1700240eb514b966e2ef45a78b0114e2452c42d5709ac6a22546f38f36ae0f2d045d98b59161648c4566408991160222b82cbc50fde2f0ab81c375060d5c063ae876909a50a6e14d829504f94fee5bc93fb17155bfe3a08c2514922a6c534881d17ae379c5e65133a2662e2ab7ec4cd0ef15bee3d69530adf32c843d08b22adef377c5a84089910e0222b7ad3dd2de75b8c5cb53518bf24d42081ce3316610226081867301115bb65ae8b771d122dfaaf4cbb5170a2c345ad947f159d5166a2c88b4a41b1a0401751eb9786370644887a11789076642d802481b31b2c3bd86a4811307643a781030ada0fd424f80890016003424c84970982131c441887d1b8203643b291eb241a5b94b6395e92dc639545098a9916065bc44e18b3aabd32f4c5cb8bd90bae3c2a906d5e90c4547ae3bd920d086a0d8c9b38309074e01648f58a9914260c862fb8b7a81b321f4441874f0ada127cb7687792de6188c315832102b610d4b3c80b5087a349406c837d052a087ab79cbc71b2239ecb7596f19d865bbe5838ec716090c86441869f0c4618ac0ad96e906420c8c0558711003a168410f82950075461e59f8b09076a461ab32d66510b55bb63bd86a52dda483421a56eda6ce34ac975862b06423cf2695ccf11ce62a645098d051a554d9e185830506c202126e0c0890206002c43e888303b2131c24b874f0ada127c3b0875d1c761a046e08435241a5bb4311862b0c724d9ab76cbc71b2239ec99ecbc91d862c0a906d20d189e02141b983049b83) (ReplayFast.packedGroup 6 0x5ab62fe886b0611578e301939d0102061c391935391e221c41978bcb2e0a5d4455389b1171a2ce458f900305ba4d4a6eeccdf06c60c242fe807f00f2221c68e88f11bba37ecba480b69bbb221c33a91fd1e3e188c6ee503d815a1d3c4418089207a221caf196acada35e6c5e5567f90ce0dbc77655e38ace00b401587630ac236d43b2875d0e9e5bac1ba830506120e9caf196d110ca59fc04280530cf21a9cb7a8bcaacff01c406f8483059e0a44149967eada30e9c5e596d12e5e5b86b708624ada32f2c1d3801f2da2021402986792e5f1a9cb7ad755275d578e1ba97af2896578c5bd85d717195bae015968f01b20c2c182807100a60cbc433836310d63bb433c8bcb0d4e2f247fc8aad121a2eac59c8ac523722d42b68c3751aee11d49cf8dfb01d95ac6328919eabc7127c66f8fef01165b643538bcb17922f145bd95e327ea4acab56c75d2ce31d94ae5564f976e2b945a88a2b160554c65a883f7163d0366185830506f60212056c87d110602b42b697470e9e03643af87611b6a17fca988bc6a95352a466e55318cf654c4b5691c510b62d04541962199923f2aa98cc512cb933ce5a08bdf172a2bb45ac8bb30d6633ca06cc0d9178d40b666e8d6d1db1036644180ad0ada5d1c3a780d91b6a1de42ff885b2a622a0cb6e902caa63216c5418cc9179239cc1858fca81b34d442b6874f093e142426687672a62036431186cb2cb9036606c964caa635baca988e7b2b6a4f7462880590643216c5418c8906414f765a393dd169154c6b7a96c6a05b3324b588bc89f975e1444a44d1912a224479b87a1167a33745aa410596a22ce4b059244815b21f44419747110e02b4082875f0ec23f2c2688bc7093e40b4ba48bcb2cba56bc80a8b3917922f0c58f8b6715ca2eac562885b081a0b745418a89150233244df89ef1902301c93c825b220a300491c8cfd0b5654c2816cbcb2c422f1c5e5964f2f4e40b45418d0519922ce45e48bc3163e2c0c20689c2ac9f2f2c80a961b90b62a046038b39171a2c7c5629523812a42b2268cfcb2e8e04143b0875f015a220c3a797a3178e593c2b084d10056153ca918567005a26543538679292618ac277859d0072586c59c96d12389265658f8ae52ede0d044ca564f893e1584268854f2a462f765ee9671284d548e365867901e257e45e58bc72a4621845418a81199226fc6408c0716722f24b978b1e9f97220cba381050ec21d7c05688870e9e02247e5964f2e9259745e38883110e5d1c082875f0ec23f2c044874f015a593cba48bcb2b5e216c267874f2cae1d84546890d17562ce45e48ae516a24a0456257b396762f445d68b5315ce4a04563564f89a2593c36586dd09de597401597af06c20d7432f968f0c4e02c49b357afa1aa512ab38cbdf170a216c5418c89199217dcb388894ac9f134401585612c9e19e4a49862b065a13bc01c81f09f97220cba38105110e5e8c3b0874f099e5ebc5e5971f1f955ec619280d106595ebeb2b8bc710b62a0c66497aaaf5b2cb41fe8b44af572ce45a897a999ba2f22bd3c64527395e8e24f9781abde2a0c644978117195e565c78e5516f95e4e5e3885b2f232a0464096b3af3622d2082c88711060414b5957578b3613ba476d70511d95d5658f840d16715d26365862d2cde3c7c2ca8622ae33300c7ff5711a8722c0ab68c5610cf257e4a49862506120dcc32f56c58f422072b5dcf5b2eae22ca7ffcfff2f562ceab38c3a71467016418548ed9502320459c81d998022c7a082c88711065d1c3a7808903b204143bc88ed14660d9453c800f243e59c2519c779276a02c40079533064a5d6c197971114654726a6f872494672d0c5ee8bdf2cce472458648ed8ac2134401596bb0ef104163a7876709965934ba186a70d960cbc0829657004a509cb828d12820b1a9c08297051a262f1a0ecc883110e5d1c3a7808903b223b4b6884cf2e3228ccb62571997965c465e3970510b62a04b6bcc812f3622cab68c56109a200acb5dcbcb2e0a2f1c74786a72e31598e59e8269160d537659d8269160923be353867891db07643bc405580aa003a38fd4dd160d076644180ad110e5d1c3a78089093e145428984cd0ece132c0ec96572d8e5bd4012424da38a2cd20ecc8ed2f4e1c8439586a70d9a0414b8288b1154e34140ec966302523bb4b5280cd06c201c4ba4832a820b2d0c5ee8bdf16b62bbcb3383af06a63f0a056c88711065d1c3a78089006e00d478f8dfb015a1d7c3b084ef195e0934267871f03ea04144779699979658865e3954390b62a046409273ac165dba477c6d111d205f4bac97550e4a210c62786450712120a082c0352e8e02b43b08883110e00dc78f8dfb0ebe13bc65780890e9e093438f8815020a19e436896bb2c3623bc4258273070e5972082c03503ea03c4082800f034e550c1c38d5122bf5c446dbd15f16851c7e01b8f1f099e1d843af8dfb0e9e022424f8327065e1c7c5198fef2cba5d642d18bc710c22a244f78b6715ca4414562471f806a1d8401b8f1f1bf6022419681f1064e0cbc0d288150ebe04d43a7871f2d76586c1298bcb178e218c5408d0519025d2cba88ecd17922d9c5d5960b24e51c7e3688db7201a1c7c42196d68e3f592cb4c955c849b00dc78f8dfb09de32bc01a849f09a200b42b3824d0e3e07d40d3800f020a19e43539621178e))) (q (q (ReplayFast.packedGroup 6 0x159c818483f907e1c8a818c7770cf203fc01782c710fa220c6fd93b52c522f1c07888e92e56120c1d38c4f065e5ddc6808bc9237627047e1972d2c922edc3d38b3a9aa319e443e888b023e4d04b958783978e2f2442d8a8319925c221cfc089015a002c0068499132a221c445874f098a1d84441887d0cf203c408f9031006a03fc6fd825103e200bc1968bcb17922f1c6a8922f074e216c5418a81199226fc64088931672400c1cf8f5b1eba1e0c590522f84fa55749174d5197965cac627971f1aa140c607893412bf22f2cb95830b178e40c4b0e572b91d21204917c8430e4d265643e89950d4e220c443922f17952f76b0196292e724d440d49656932b02b44458883132a2f72747c34116292f76443972a932b1a9c044849f0e9e131c26287611d1e5e045ee97932d662a946648995167e2f6c66e8b56932b5acc5538d0512be265442e832f2f5d5e4e5e397a513293a3e3538e8f2f255eee640971dad662f2a747d71d0da200ec35382c32f761c345e58e8f178d5eee36886a72f76313c5e38bcb10b62a04640971f116948269048b42af7723a436685ed09015e4ebc98bcaaf731cb43f7903aaf6f2be40db8ada9dd73bac42d57b599025eceb4a88b4ae8722d4ba18e4d2a195e8611f97a0af472d3c6b28b1caeef2c045858e2f16092fa65f4833d06822b5abafc5910b3e212aba1cb531aca2c8260dd6032e865c144588aa7154a292c66496b718355d6e5908b8f101e2b1aba8c2cd10955d1e5db87a717853a3eb4387ed1d1d5d0e5e08bd31c5e2f7a775d7051dd55cbeb8288b0ae1f2024469970eae4b2f3c5ed8e2f17795c7636e9780ae2b5c14b4d570d9642100c5a94ce59c9a1fbc67256e18482069ab6cd7051d5530ee3d08c3b1f515afe1df8b50aa1b543459156ab91d23f72b4dd69511655a5e1df8fa8ad2b2d442018b1eacfb2d44b23c171158902b644580acac870f34b18560190d6194479e40e38616038c1824e2f9c5e3fea9a8d3fb205e1d12966d39f1e79404e7d48bc49c275a5c01d40ad90fa02b233ad171171915166fd80b6815b19d405690131bba220c04485450ed6384cb2e4f7997924714b1e8b3516562c3c9668b309c271da4b80876b093e3de4472837510e217f41838309074e06a44438bc92c862a645db8e1317853de62b6802d0056496c24f968f1ef217f443583069ef3439430180791ef25b8436f86dd09de189c05a83632e853de644390e51ef234744778bca9ef3221c8728867150e0c149fc8d3d11df3ce4b8e45458cea02b48098ddd1106022424f854524b6134c015856d1ef2575c47793510c6255264439000a6a31dd41bf8603110e552480096ab2dc21b7c36e803b09de0afc31391df819a11ea477c8f111de18c4543960b207923be3ba860310e20e0c90d88ef20793de692d84d3005615b43ba849f06f2477c9a885fd10ca192cbbb821b0906403c7bc8678a6a31dd4301939d110e5d6cb978bcb2c065a44b0596011ffd477eb4788f1060e17f443845458cea220c056876f2cba4d4480984c9015a1dbc6ee8375189e28fc2a285ff23be547a2a2d3512026132462780ad06ea14543018081005e0c1413682710a894d46056876f110619d4b2e88830cea23c4056876f0a2a377424f93509e732f245538aad14962434b8a97b2950f221c79c4675815a404c321913d1bba5c34441849f0cea1dacb8088e30056159c390872b0d4e221c438832f01ba3bb41ba857d08ee2f2cb4387ed179258f455388bb2e5a29444d58b39081a2a1a33ac0ad2026190c89e8ddd2e1a220c24f867524b6134c3ba85672e461a9cb23903d11ce0dfc438503d910e2f2cb01903cac8f190c03c919f001e5a3cb0a4e939d262a9233ac883015a1dbcae59013015a190c8cf80ad2026190c89e8ddd2e1a4e742898883093e2f2c44396912c065c1433a97230d4e58044585013a02602b46ee84d50ede1da4ba3503daf365a6a809c0ad1bba13543b787690a2a135c6d88883011240f424f8bcb005a591c7fe88872d222f24b82889115322a4c5258c812a16404a7fec37507da127c66f8d3d1bf64fe4b6c97af060a1a9c1d388872d7e2f14b5b8a991526292c64092b31ff9591e47893519a3a221cb019647179140f60568ddd09aa1dbc3b485152cee5abc4418089207a14548cf503d893e135c81e8bcb005a0b4c443869f17924d4435396952b135d7c7ff53519b625c94391503d805a0d8c69e919f27f25a3c1824ddd90fa02b43ae874f110640f42678ddd26a217fcac4967cab071d94ac1567d8cf659f2ac4d75106ea5622ba8c67b11e23474438832f110e5d44339862501165d565e58b392e0a3d6c55389b1215a2c7aba8cbc917965c14ba88aa519921342b55d21b2d5619e2ba4c6790e42163478f57479106572aaefc0372bf1377605688830eba1d946ee95ca8ceb3c7c33a80370b1a577ab56c6432cb9578e1348b029bbb40f426780ad0e9e37749a9c3752d9d377681e80ad0ec61d743a7888301123774af188872d5a1d8c301939d01024d4cb97d6e12d571b7c36e94ed09de189a9a9c75d0ec6133cb7a939d2d564d4ab7ac5cf006e1644b3756ab8c0601e43ae87652d561a9c5e48b3917963d64b828aa91dbe2f145e187a12dd72b9472e8b50abc7022405688830e9e1d743b1903d1bba47f44438f1f006e165c2c695532bc6) (ReplayFast.packedGroup 6 0x19cc07f867b0d0a17fc2fc81070ada127c3ae876b2e024b0c0069553110e222c52d8a8712ea28c41bd836311dd296e781965c8f072f2cb4a93548ce703fc342849f015a221cb9440ad898e02b2289c75d0ed21362226c48110ce11ea1cfd67d0ded048e5418a8114923204b9796a2820f19cc07fc089015a002c24c8497073e221c43e844d0cf2222c44180ff020e048c3c18a5b2c9a144c5e54a5b9106127c52d96bd1bf632bc3ba93b52c164d4a3c1c4970932002c3a7958317961e0c6fd8caf0a27582c9b841239106222c33c811f22a2144c2b385cf2d5e00dc3a787650f06572a083c0ff0932220c445800b023e125c24f84c7097e554c26190010c865bd439140ff8932220c006888b0cf2002c08f8497093e1d743b4876b020e296c26c96af006a03fc6fd802d03e232bc0eb832d1796048c5ee968f01b23de25eec75d0ed62f2c4728c1b06ea0c2406c8059074e580c5e48bb716f638bc5c78bad0d662f7260dd5d708fe21acb5a412391c6592a083c76b0eba1264441800d111619e4005811f092e127caa984c31836048c5438107006a37ec0f8832d11de3de44cac64b2739041e3b5875d110619e408395f9268200a4995965c82471dac3ae88e5211e265490d860310d6048c23f848304e600ba60dc643107d1136441888b089a1a9c0568887073e125c006800b0112127caa18039006a306c7d886ed259a4ebc28a876f0c4e2f2ca0680ab2cba347447883691ffa00a40428a30a81b5a4cac48bc8a75f127c3ba941126a75af49a995892d254d4eb48940d17ad4b363a78765098a560c9a991df06c65eba8efcbcb17922ce48019469275d3ec63538fb12c2540f6b0195fe9f63306caa1800b093e1d3c26084c50072173c3b2801f0d961a9c5e580352e5e2ab44868bc91f622d44a6c903d06c6337c1848305011601641d38b3907fa5a0a81ed6011672400c1d7903d10ce1c3c966503d8e5635dc0b18a9708a13ec69a996709837550c01a80390d4e125c005849f098e12fc7d886ed0c62312c313877523be23c460d903ca3bf21c48bf836d016940f601a837f29720afc8ef80b49f63550c01c84bf0986173c26380350d4e127c7d8886711ce2a1cb978bc9207a2a9c5528a4b19925adc79b93fd1d8e2eea7d8c6431f621caaaa1c6a7295a4dc2a08c36d28f950365e88b6f17062efcbdc8bb2a6e32f2cb978aa51556332451e8bc926e25a44448537197562f1474490b4a06340c47fb8b04a41320748ddc7a11785306e1d38c1aa0633fdc8588ae69e732da45738b8f160a2df456385d719293546a9797a1005d113643e844c9a8b0b0c2404995989e0dd49b881d7060911360568499110e222c4ca839f0ed21dac3ae86a7001a002c044849f1aa2113426c802b005a5a3c0eb888317960364b5991c5154e292cb65444d811202b4005800d09320e7c4438995111635443b5875d0d4e127c226864b0c623f9c441920911de337c818444d873e0224056800b001a12644438995111635443b5875d0d4e127c44186032412016479c90311a3a4e7469e8cdf105a21040f88dfb00725a04b8b9209089a5accb898d452e7540c69048bc92c7a2a9cb594f39a412580c5db8ff917922a9c79c8a4b273a58e26a8c76b0ed21d7424f88e520625abc26c88832d6a21ac6a88327064a37ec30e81f100721bb26a8c86b179600b40eb802b2c061a9c5e48d512ac2036479e8059074e18fc5db8b7b1c5e2f745c74d518056575c6a8847f0c7e403a818d0312297220c5e55031915a40c443585fd14625972818c8ad2d693546b01963d15322edcb1c8a4f1932379cbca499590fa02b44438089073e222c44186cb11c61b443b587690eba1a9c006800b093e354438687091f6213640158871132a2a1cbdd81872cfe291c1bd8bc92e5a59024cad19f236e26527d8c00b0c0621c4093941101ba061a6a8c6cb11c61dac3b4875d0d4e127c6a896af09b21cac016886b0ca2075c7f38f3d064e26565e4867713293546471875d093e190c301872b1086354454396b3154a33243ae97091791354699a9410932b580c4ca4bdd8bae17cc5078c811abe243c45a911506262c7a4cacbb72c722dec5c6940d148d0e7e0568089093e2654443887d073e2f7426084bf2c9a3ec2679d6e92bf52f763b88499110e222c005874f10fa220c33c811f0ef22f746fd96fc97bb4d043c18bcb2e0a2f745e38bc92f3659925eec7792bf60d94bc18dbc873f02b44ca887d1106221c4458089093e0e7c6a8875f097a12fcb26876d2c52580cb2e935119e62f740d481032cae550a6a8c499110e222c00584971aa240c2679ccf3167e2f6c5e78bbd2bee2d5c3d394aa99e7216c6798a8315022924640974b2e7658dc7fd95f0a063127c43e88832c5219e408f8777206237ec65793b5178e216cb059736a063127cb1480f1268257e452d8603206218ac31980b5237648bc5e3914b10b548be1af8306a2972a344868a831492452c9178ffb2e765c1a917cbd116a62eb45638b051e6e5c4c7f251bb85960d9423d5031ac522f1c32e8bc910b62a0c5408a4919022edc7fd974b05963bca6a8c499110600344458679092e002c3a787612cba1e0c01a8dfb03e232bc19696988f074d04ba6439f815a002c24c8995023e20fc28a8995015a002c24c811f073e221c44580891aa221f424f87832eb2)) (q (ReplayFast.packedGroup 6 0x87a177c2ef1b2959961b2964da84229e4007564b96620b5c57d56419c46214494b563d85de17caa2bcda328ad58ee165837111d2313c23e453f8b9214fa70bc5f70bde019c70b563987aa5d92b1bcdeb16cd58a64898a07002a1402b0fc1c32bd958764748cacac2705f401d56019bde2b12affc17d0e323ef4b4355fb86fa061424255f7967256d666e8b50ab132cb466e8b44ab0704bc18640c181822f1aac0c073001d55f68e28b36aaf706b410653b7989e11fa3e4d3b70e85030644380c08a7f1f24044853eaac30d7427584e923c25d02aa7c6b70d722fdc9f18c0e8a7f1f2429f867d0ae54f0e5418cc927c50ac615893c2aa93156c4484cf18c8233c2a14c26d285103060608bc2aa87477444a53fd89661eec3a040c181822edc42d8a83215e4d066648de6a40f160490352eb949233249fe518f91d236a60c28da89fbb21fc59c49c38b9618d439047b3836e4ec2060cbcb01822f1a1c9caa50726375a128ced9056e463c55442038b622d9a060c0c1110e21f409ec85b020f2f149a08bc881831d84083887d1116221c81782030f660d747d88bc901824064a8f802f201a180430393fb039601fc99094932daa14ec33c861d0a890306443888b205e041c3b0875f040621f440b87b306ba3ec442d825116722a2c51e8951150232045448cdb1506332421f8ae516ce2f0c3fd87f901822eac4748d4525d604f445a89c3112904f65d58b670d4e04f47ee52eb91d20d742e488430b86313c8f0847c827b2eac330860b25d624b456283570279030644892791f6622543ce8033076e1d644cf80c103520aec8085499a3c20c9a09ec01302793ec6016955e85e717240174251910e222c43e87b306ba2a0464088b111661a9c1fa8cb304a20bcc5e44251a0321f8ca49875903a6072ca8f802f27f6094433c42f395023204459888b07ea0c940ee8b39150633245728b671f624354bd795811589080e43e888b110e0bcc5e44107820e080aa34d54f2d1e5e5aa08c35306aa2aba101cb511116221c42d97051502320410141078ec250445a8887d1116221c42d8b392f362a0c5408a8d199232044868cfd17922b945e183af278a4f8c1a987af020e1142a08d40d16a2300c76c540d91162ce23d9c7b31791501e6018ffca7f701e43034d9f9a0a2c0c6cf8b50a7bb076442e53af967a30045915371875e55ea9a9c64917d5371e0e88dc70eb14d46051800ea68346ec5fa4db38e9a36ca0ecd705150232040ec4ddd85ae2c0a0a3c0811bb904f60a3813ca59b0d341ab8ab0a41b02ec04e413d827a03220b5c16b1821461e33d97a693870ebc5a883b9076e0fd420888af215243445d588e913853ec65c68ed9116622c45a883f5081e1044b0586c511d222544e1c3a7076e0ee4182847f1822074c0c1854f005d1ece42d8a831a0a332459c8bc3163e0b7420689c30f66224a4e1ca8119022c7c16e8ae50682301c54189bf1992103412d83b913863ec2817c74b0111270e5e18b1f0f5a0b7491c8c011d9a245a179c85b150634146648ae517862c0c59c82f31385404e42e8c831ff940065e58ffdae0a22ca7d8ca8319923e864488bc89ef73e846ef4f7990120b0c1524ec1900e212a73dc8071189390e20e841b007538ee6b788b29bbb547c3034dd799923ea26e2d013178536461b98e949a8b19f49064d2b8c725742679c41b1a8933c633d8600995f0f149314c1b878a22525eec6010c0e01fc32e49db83a61c12389c92313320aea352c02d2931145624e800e8a2726dc60842518a76003a083d2ef2df503fe13b83f281b3170cb2c40ad90ba2a0c6448b7b1c8e2e32044c87d1106041c05680ff0ada022426c80d92c9a1dbc2898515093e222c44382512c065ccc7608aa52e5e582c8cf94d884a35a44b018bcb2e0a3b0455288b32e2e5c845a897132dfe110c71740d9815a022407f856d09b2041c24f88872c9a580c7bd80ad01fe15b404484d90eda221cb018883020e5934445849f01b21a94721935103521dea06cc49f011202b444380ff11065ccc2b684d7020e1364b268cf10eda1c4c445800d00161454b57868104a2574401787bf010a40bc06c940714620d74b96471391162f72128c8e917b90366678902f2c764fea044c87d1106022407f856d015a144c4458ddd00161d3c443871304a259c462780d88e271a043bd958284a32f2c5e484d12e0a5b5c54942039db22ce2044c87d111637742608497001a002c3a780ad020e03fc2b68089093e220c44382510ef2080c5e58bc719e25c1473d902d27ba549442d965715063324b7842038c56188c60d8dd72e0a33cc2b686810e2a1c4c31c802f271a0b14b6e848109060e9c1b282030cee5cd4abe88951b8a2a646c68b2484a3220c44380ad111637743a7810701fe02243b0849f13b62f74006856d195e1a040178d2b059223a4240827d0e32094414e87be93b715b400584970c46306c24f8caf0d021c4c388863913b600bc3df83a7189e1fb41018d9116162f7c5a082f315d9364644a8d91230d32be2b68e3a93b71a0438a871313b600ba60dccaf18362f22657d61f1531306e7e58e730ef60c2c071808497bb33c45e38e7b2b6a4f72543cb770b622d7252dccc912eb3b1c5e148ef8e321202339cb051bbe2d4a056c8830ce603fc33d8685020e15b424f88ef015a4b0caa9954891df) (ReplayFast.packedGroup 6 0x2c453c84ef18c20a7c01b8438b0030b5c83257ff9a624bea897cb45225e2adabe9c0c32fa621bc19797fb10da18fcbfecb3917922f2c5d58b512f362b14afb92df13f15fee59c8bc91796582cbfcd4a916a15f4ebe997f786ea5f8e1bf965cae4715c4b9157d3818621bab91c569109d030e43e80c2adeb12c4955565b9a36593ab17cb010f3e2c12aafd65b16fd53f65868b7115de43fc567542b87fa31729a9c65320c54aae3c685ee9e532c345b88aef22c23ca27edc279060933c646c97d28a631e7c7ed40c3910603040618b39179633c481787652fba14c40108b028a6333c406080c3205e5f745d59059216a14c45e48bcb16722f144438bc32e0a1e847598f4f171a2c7c9bf83630d06557ca8f4cf18a622f245e580c3178a2ce40608bb70f6233c45d592ab160609a4a1c876f15362d9c76f85b12b26206a678c67b0c865f74678925b011215bcb7a9722a5572f242988bc5176e1ec45e580c126a61dbc1bc888716ce2f0cb8285b125d64aaa9a9cbc9176e14c45e287b1179603040618b390eea2b94443864717865c143f0937101122d449a986010c0a0dd400d868300f24bac08e8aa50b4638d4600851b171a2c7c274967b001d030e4418bc916f62ce429880c11796030c5818887178650ac5e283b51f522a6452592b704d21dbc5b3542b976e35163b28268818714c45e48bcb16f62ce45e280c1110e2f0cb8287a128565fdc3b290b515ca4dc45a891a12d622e3456285d7033a030c58f82dd081a53f460040c3a16a1d9457296b1158a004c5bd91a1171a175c1ba902f0f423ec4a2e8d4526425f8cbf0808b2c5e014433c8307074e313c7d48f610a9e157c54c82b3055a45444a68d6102c64f3c061806318215fde0608531178a2f244438b7b176e580cbfb876f14ca2d9abfbc0c1167214c45e28bcb1792221c5e1970528561e843ba8ae526e25f445a8542b97921e845d58891023a2a6454990590b62292c6408bb716ce4ec46008e350ede06a458f942b17195fd65d58bcb171a58ac8b893d787ea4f5abf9c34516a15fc6199834b156533c66788089110e1f82bf7c2d728f55fb63268492afd7598c5ec577399025dcabf4c8e708f95f9e5a08b8317be5c5e5d98acd16b22c2cb8b8c5cae835d0456657e586ea3c12bb9d77317815f8e1b19321016e5f8601a84232fbf07c469e57dd8cf6190c30057dba8ba4c82becc37b0ca201ec0c095d4a8570d8ca1557d7adaa28c2beac4b116e15f4e3268d1cafa319348cf411d823a2242ba4c1a900b20c22298c8870a6153f6553833f250326c49aa4ffb96062ce45a8926f2c9d3e161a590a29c4701fc1bd864b1f09388632890629a8306dc4878a4718b12fce2588307060a01640d48d4094df0684007453181821dac3ae87692c06220c298886511ca20d4471808916722b945db8bab17962f0c5b38bc916a21e9c1d78dcb278a38bc5818a9f096224345bd928117d62b12298c88301821d74b01876b0ed219847fd8bf316722b945db8bab17962f0c5b38bc90f4e29bcb058b8d238a14c458f976f05ba2a9c552896d149633242f085e32762388c93c93268a631e9ca558b5106ea29bc5c69091158a4bac00989eb143a28dc5528e2121ba434469683f523b6515c19389f51536022c2988a590c2a1e542f1823711f129be3188871065e53f458183b514dd53f619783751aee2d44a7e8ac497e703043ae8769176e2f0c5bd8b6717921e9c2588de717e63fdaa15d19128953fee0608ffb0cf6190c3908601106e02227fdcffb01821d743b48b39176e2f0c5bd8b6717922d4425883af1c5d3a0616b83a91d013fee060876b0eba1da4ba48ffb16722b945db8bc316f62e345b38bc90f4e18dc8d084b1236e2c0ca158b1eaf9f13bc0ad97cd801602d27fdc0c10eba5d243b48bb717862dec5b38bc909623fec5278c991ca95d2633d864313d2180c8cf860124365d22ba2d745165d5d76b018b3917862f245db8b7b171a2d9c58f87a709620b74bae57cb8b92313abe4c33316115f1e61c8a66af8b074c3ac57c3968e2bd47458ab6af832e3c6118ac6af7f2eb40b88ac6af7b0744a8c57bb96aa504c5a74c31806e30c2793c2771e4d5ee658a8af11bda2acabd2c1cd2f2d14562ce85990a29371e1b88dc6af430ea44ac5795ad223752bc9c03b014e4ed2bc1c15102b603b2a4bd63511222254a4b87b1075e2d52af9c3712be55e065e297779dea2edabacd6512efa2c8aba6c2c508f55d065c18b951bde2c2ab9dc809084e2312aaec3d52ab95ce6b278b38886700dc01c880708662312b9bc1830e4d5cd61be8482ae672efc62c8b828183220c06041478052051a7bcc4271ef15626ac48b6eae5b3324afb572b814a003ab94c071001d5c7e14c81a503ed429683690a4ae0f21542f856ff84ee09cc10f4d9f9b3e2a9ab7ecb5106922c0ab7dd0f1289e435436e86df1a4953fea7f951eadd35d9401755b9925e5a64adc9630ab27221cb8241e983d2564ab6ec3371c095b5e5e28bb71dce2f226f8cdf116a15b2e0938129060d5ade55a8ab719ba2b32b5ac8df115612140bf8d0ead3319249ce55b3948656cc47a555d8482071caae56938e8a321474e510d82be4432b41c2d7121d52ee1618805297554e638481852a715a063ed967f87c222aa805ca491346402c4ff567d80120212b38c371039a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d345a9903b1689557e5aa83fd2abd53f65678b0d18ba2d6aa6ed4fd178140ee3cf903aa96b213c7e985cc85f721f417d549585ae4aaa8c8d6831341445e2588b2ca0cf2c545788b1b222e2aca7c4cf8916e50bee061906705f618dc4418cc510da21cc31288e3065e022c8c88363110e5d528c8d06701860bec31b8873065e21b44718883296a46441b688872dca53645868b4305ae5252a5ad06705f618dc312808b018621b44718873198a220c4438677065e599c1c18bcb2dca5faca6e94b50f422cac5798efb161d599e5e48677292a52d45958af3167a2c3c59d87a11df552d6b828b511eb62c0ca5a8aa72fc65be2a4acb85161a2d0c567966729290bee17d980706ea0dfc441965cb02b3a0c85651b999ba4b7c8dc580785f6419c4419806ae2f3e043a38b412e2e2e0a7c0d81517090bee17d8bc88d4b1d4c7c0849c85f7419c35280c310de0bec472888711063fb45e597fdae0a5b9e5d58bc5178656c6ad88b66a8b70744bcb84730451114e9c281d10452089415f81f685f72f245d58b3901861a9483388730c7e3fb400e82fb11062d445e5979b158a5ff4afb83af02e20d4454f8ae5121a114a7d1c3510026516a229c45303a23e8a17dcbc920ce1a94061886f3032239444388730c7e2dec59c8b032dce0ed416b8a9914262694562806505f645a42fb5819a0ce030c439863f16f6220cc0a87472e2e2d02c0acb5b161a2f7c5a19801159d419e0619067302a6064c0dc8e7197560665e48b8d01861a94c0c981b16f6221cb828bab0bae4f2c719581f9ce66012c0ec1d12f2d387e2f18e1ea70b072c9c2581b8186419cc0a837525e22f2ac0cc0c320ce31b4c0acbc9171a2c0c83380c30d4a605463c88e7119e2974c0c946b17962ce45d58bc52c1649645b3581996062ce45bd8e71958a39c47615815a0ce60545e48b8d1672030c8598883179619dc5bd8b03163e2b141da840d183f019419a8c1eb02f4f2cbb758158cee1a9439c888316722dec5d58b8d17962c7c359905b1afd419e8338bc8a10b1944c07506796722d4435297fb20ce220c94288830186238cc088b390f072d44b29981317962a5c84289b1163e0b743c1581383a20de49c2508587fa0ebc4e88a99154e113c9e288b3054e1e7484258118ca20dec43b506796722d444419067250b221c94253e18ca24f82942cbcb17862f14b8287a12969419ebfd80c311c64a148338746a50b030c471867716722dec5a88b032cd24a14562865110d9603e1c18876b01b6004559580b98d60cec55857fb91065feac04c38310dd5d7691990bf1a59564e1bd910aa2d306a48b455558706442a7c2cd071c391a965e486a5018655546628b39176e55543528f8501862f145a887b1294223345e595932969555606186a52aaa239c63c86a51f0a5554c0488872eb942ce47386512165602647380c30c9a220c43b97f597960dd41bf94d8aaab2edc59c8b7b1f0a55545e28b8d285e2d9ab29c36310dd55567c286a501861934aaa8bc516a24f843d893c5153e24343268b1f2886540457255558d4a19347c280c3178a2d445c68ac50f620ebc4498a99152626944d88c811c3a2c7caaa88cd1796564c76c555590ee34741b6964e9c3b0b7419d8e1ca1772334436504989b6168c28c4f858d4a030c4719049065e2dec7c2836921760dd41bf8381198a19dc9398b37163a2e2c5808ac316ca02541da84faa4e72e345818ae5158a49cc5b34f858d4a238c0618f85294318dc436530d8e521c840958ffb829e061a7c2c6a520922dec47180c31ff60d8c1b6836f1f0a2cdcb298af315aa2ad48b7931516593e168248ffb2aaa0dbc1b683630d4a2decb348bb7171a2c0c5728ac50bae0b5c8b78f8516ce127c326930c9ff72ce48248b7b065e2edc5a88b1f171a0fdc16e85d72942308c562837b07063feaa50c9af13fe221c70752738bae45be1a58c949f4f0b2c1138229034254540ed848504f23e9a824c6a50186238c4374c6b86620cd455b46a591061a923a3cb3916f62d44581980115891a9635297f7300e5fea352cbab0d4a2f245bd8bb7178a1ec4bc08a99142635845498c81153a28f40618c6b16062ce416b9049076a26945e58fb325761d1c562806522860bec5fb81b122dd41265e58b8d2c16175ca50861122864122635cbc518d621cc31d8b671e1b29944288f0c98d72f2cbfa92728e8f030c6b546a598d61a943a39807865e2f245e5979b2bee5ff466491910c7e0dec33b9165163d5f8e4d88e1aa50b0d1c94246a58d4a2eaabe9c2dd13fe26bc71f46a598d61a943a38b3917922dec5e58b512f3657dc58182d720ca332456291910c7e2c7c8cdc33122c91d1e63597fa8d4b31ac35280c305ce2ce45e48b7b17962edc5a8979b2bee2a6454d8a931496284c52c8c811a5a2e3443988870c7618fc793960317862d9cbfe8ac50cf21e9c25883510a4a1e543a385ef046208dc8cd4f27a90e0c1c184968f1e4d31aebe997e3018631aabe9c0c318d9521e029812101091a96be988e501862f24afb8a9914265fec5bd86a52cba521cc01c63f2a030e0c43946a58d4a21cc197837b2ff91a965a886a52a0221a431d863f2ffa2b14c01833b163d400e0b8900313a228e4553835b08aa450c37e8fb31eb60eac1d682830b563042c02c855185730ac1835803860e04bc042800b2b0a) (ReplayFast.packedGroup 6 0x2aac25885b113da3b7c51e86fb0a0a4344c27924c849b222c1c9887d11e221d4126863b1a3a59cc3a3863b01560dbcc5086270a1e21da126c87510fa222c17d86a70726628c31f861d110e40ec12683632fb5628e43a801f10fa23c444582fb0d4e0e4c68e98a1110e093243ac87d11e20e4cb5e8875110e40ea7a2c63b01560dbc6b58f4531416276c4e8c60aabf1dd4439424d9796626c126955f2e0a5cbc5548edf238a2cb495e8ad4b1435bec055836f28c65982c4fcc9d313b349466f589ba38a2caac4cc36d1ed553765a18b85161a0b5ca6e5897af362b145818c5d16715af61b68f7090eb0db443a503b96f6580cb5e8bb72e0a40eac4acaa91dbe2d44c498bc2a8fb10aca3e5893978a2b94c48c79f1cb9623e198833915a1599e5aa9667169d58beb178b069c0b0cc4702588d963a2c843cf8b22b117073c3ad5889955628f45d58bc5310f3a245b358859d5e5eca1f9c27b07e55ed6bda8a929b2f02ac6cb44d98ade1362c41c63b31031dbc436587f9a4a0ca2c3ec48308fa61ee09481889d0b3a1445958799a662252c3bc78d1bd960d64729834b0eb2dec5db8bc517921ec472398739a622242c38caa71ac25e32c37ca131bdd61b61c0910ab0d70744b08586991963cd2c33d2df141961963a18bb6b0c7283c6af978cb0c31f546a3585f805600a43f3585d8052074c6214a5b94b62a92c09c76530254e1e9c39389060e074c03d802eb0b70b648375859a8d62d9ac2bc6b31bbe44dc54c8a93153a284c6b08c81147a33bc8b88d652fc63c62c2ac3bf21990abe1ff82af08a9614e2d8934f104161467348ab082db05b437b584f856a1ed4712584d855e2072c25c6532a031dbca80439390b2222c1c95843b08628e27c1c7691f051b3e326876310ed14fe17d86d10d9a201443e837511ce1b3c353853f00762dec5c68bcb176e2f2458f8bc50bae1ec4bb78aa7154a35846648e6111262b141d381853023121414a847e8a7f0bec36886cd100a1b3c1ba88e70d4e2dec5c6803b1796175c29f9305ac064252402c37511ce124c8f083250e124c1401d453f858620143878485189e14fc7d257fb989e1212942cfbb2d0d1e0e59c82fb0d9e2c0cbfd887d16a22f24942887d05f61b3c5e488e30eba60443c1507f8eca41fac24c64d14415fee5a890af176e0bec3678bcb0d4e52ac3d3924887270e4c5e3505385ba414a9ebcc891992361c72a533583a24e148f5c229044a0a4c0fb4393a66a0bec35397fb07262144429887d16062eac5bd8b8d1792220c5e593d7191233248d88e5511222edc24f879d0ea61d7444391eaa7af287455291712ede4f5c45a58478f42416408e439385f61a9c5bd8b8d16722c0c2eb887d1792220c5e59095308e2f144438bc32e5e5c141c9584790fa2f245bd8375171a175c4728a5d18f22edc3b48b6717e612c41d38e2f2491425659c8b1f212a5dbac22c5110ea55fee43e97fab08735848b84f9186f23e42c20cac3163a60ee7308a731c39607e6448cc9303e27fac1cc1712255609e0f8959783a24eea99ac4f9178d203e1b5959689f3609c27c983916721b3c36686d10d4e60ec43e8b7b171a00ec5e58bc9076a203c5e28269266a3ea4924533595322a4c6b08c81222a5dbc04591c6901f00ec5c68b7b11ce1a9c173933505862b144078b1f06d2297421096030e1e120ac1fc269307b0dfc3b78876b07721f436786a717962d44a548bc8b07342bc5bd8b8d0bae446459c580f8ed6603a81ed03d154d4cd647390b3030a0e0432892530ed6007c9cf80ef01da028c01d80870586108499a4fa786fe3e9c98f4f8b96b614a45674e71969e14a456144f9b04e60e443e8b8d16f62eac59c88510d4e0b9c5e488832cba39c492a8ec31f162a645b38a131ac2395427c8610b073609c3538bab16f62e3459c85d705ae220c5e5906d12da264451b8aa515323264c11887d23062f22c1bcbc31c6a2f12929c3810ca6494ac1ac76918f160ce5678e61165160c69ca91c49f17194c00c876f20461bb40ae81531f1546468c8982cb05f0e0c7b8508786623a7417b81b1210d4e4e3b79392b05b0ea416b852914562abac04c8d70ed66022c15c7690ca63c42c14c56b0ba1609e17d8bc6b04b193c0bd87249a77171c69d582380ce17c2801c43f20054dee2ec937a92331fec48c43938f420e4ac10c8ad2cb909463f78250af2755c4bc94c1f85aa307aa31c00928c560663788020a9f30f74a7c55ad86ee56b2ba1c5d90cdd33461eb8cd0a1331fe484c4fa791d23e9aaeac8ad2e853d0e3298f42a8b70d74a2d53a18d8a4e82a9cc70d2a7152ee88595d48e1f1c3ca5d4d8b86c2362a86dc8e921b5511e16b94469c370b5470d4e4f871a393ab7dc3612df559c61629670ab431f6cad057638c5a5d8aae2c3652b8952962e594a4b01710fcc05568191be5a02b9dc8d32e75601e3428600a9731084a5c52078aa6481a9c6c35d1b4d4d162ff938c893312649a2537d84f64df288cc2d722323b0aa3ac37d28e95faea1081eb085e55cabf1c6b52ca305a437b5609af5a2d8c5a28af718ba2ae2aafd55f167940ee5d58bc5178640ec5b342a987fa3b641548a70a96f580c4ff53018c4a52dc3154fc589b64c02453c8a71f8a42da841d65117222b24b049082af1b5e3458f575596e62d1c55d8e1d162915962b287e4accf)) (q (ReplayFast.packedGroup 6 0x641e62181cf005d47ee35a91fa87574d3c60783ab089d3c6e3968f1a817b2a0c5408a8b1a0a32246af8a3d1eaa391c92391150dea1bdc2bc80bcb20b491c5c6590388fa120ca978c4f04f604a41f85759aeb22cf205ec139017a48a2c80c87f179163fe557983b15a563f63968d9aad172e4cb458b24b1f72a1c5bf58f98592211a06ec48101ba11f2c7bd331090163d61b58019058163ce1a39446b1e31ec458356a797762ea45618ae32d4e28345a754d5aeea53545584fe386fa3f8ac77c1cb0eb142f685e8b388a17142c11158edad22292466488912c3163aeb0181a91c8a2edac74c5570de911be2378475273d5d9e5e28b0316725d9c5db58e783a6441a74cce99001d3f361628fcc858f0b1c0e682289cb3168c72c58e586aa2b12c71cbc31bce2edac70c1c90ea9637e1bb950ea17b2c0c1da8bc8901f10bc40745ab8b5642f2779c1791de534ce58d8d3315fd63760b784509f0b0fdc7c295409a670b541df8d32b1b70d1455758d996ce16c4c6a453f976e14fc5fe58d796a22c7c5819733877e5ccac6acbc531a73c3c57258d18c965c5a0c5c18b024e04ac3014d339a662ff2a7fcb1f28862b92039c0730c092fae325939d00fe0deca7f864b06f62fac0448872b19f523c4e889b11c3a2e32c66c64719fd632e325917eac730de4b1c58c9934a5ce29b8cb5126e22b92c40c6473101631ead48bc298e71d8c639508b884a422ac62c8d910d955aeab58a30afd35fa45a358b1b1622c02c61d6cb03155e265bb978916fd63064728c78b17f3abc45858bd8fde30f2c5dc6512e2d62e65cb8b0d16523f4456758b797762b24574916f16d562c65bc98b11ce144ee9d8913ab15f2f7c5938b59080662ba283c5070e4562d65ad90e115dd62ce6f68afaa27744ec5b458b196020b5458e5667970a2dc45868aef159e45bc5e04f298e5a3ca29dfcb47120f2d3c5a9872d2ccd0bee44182fa91335a44b018899120e2eda62bc37b18ad42162c78728900b1dbc1c193be89f3238c3b5908485f75c2427c86cb11160bea3c1d445158914fe83d8a9889f35c2442c8805111613e43c18b0311ce0dd4367853eb12b2edcb8298951ff962be5ef8bbf17ae2d64576853117a1626e29d8572b0bf23645e4505185aa4142bf4cb4916224b4455b43f3b0be0fcab4dd34304512016b848859100a222c27c87831606512429f4f399e722ee27d3c8e30ed63e9c842801ca95b2a9cb4d52099f0e22d27b0cb51077e2c0a6e2c273109d2016b848859111613e417d87830d9a1b4458188050a7e5c2442c84f90f062c0c1ba82fb0da21a9c43e98af003a5174b048b7b110e2f2cb8294ad179237147b082a72fd20fd4c4d88ba9ec32f2cb828bc525662aa476f92089b8b2f2cb82869f03e60e9c1ed824f1ec20a9c15283f511762a946648dc49ec32f2cb828bc523763d82c57d0b307020614328939f0eca007ac56c307005e62ae0938484b15319448bf877510d962869398bb6b13f268474e589b954e35845c685d72f19304ebb48c130ea561f61c081850ca203a2bfbcc811ea5511616a9444afcf1e8433957698eae09e43a94d7996a25c146bc573385aa0cc4c3c571787063fa2b84c883072529de53b9768aaaf23941b491df2e650e4e1c9888b05f61a9c12688872e12555cbf3887d2e2d5f9e12683932e12222cbf35709910e222c17d86a710fa5fdcb848bc917962edc5e1976f1ada379ab84c24d2e120e4c4728f9d11160bec36f86dd06d25ccabfbc24d2e123dcc44594492cb95c26445888705f61a9cb8457e7afee3fb2b99c03b2e3b0b0c210987cae2f5a445e48bcb2db35b64448570997966224b9756fb8ae21f9ab39c3351d153dce1bf88e51ee556260fb8226a3bf02ac1b7987f21a90b061608f8183da089a3a3ce831ff10936126887d11160bec35391de849b09343a3887d0726222c17d86df0dba1a9c1b18f81110e59ccb0196fb289606a4c4e861d10e61da4b8e8aa7154a292c66497092e665622b7dc63f2df559ce1b1875d270a21cc30e93209f031dac643861d313d1d1e1c9888b05f61a9c126874710fa3e04b109673284e4714a61989b15aa2c3c9568ff8ac431dacc014f819f025f9c7a2cff92c422a923a3c88b049a0e4c3a3888710fa5c5cb3998a12e123d14a4457178ed65c5a3a3c393111609343ae887d2e2e59ccc50946b0e8d628644596730726007c3a3863f31415c5ec019716a9132a645099488b14f213c42282970599591eb2386f6b14702cc01d57ff95e24934559512fa25e2d3a926d7ff1bbd21d601389df096d09365e58875249a093444582fb0d4e5dbc556890d31462f12c52c5210a3e159c2e858a397562d44bcd8ae52a822b12a7ec37b1ad549361c9863f249a35dc43e88f0a49b222cb2e8875911609341c988750c7633fcc2794fd05f61a9c9264be3863242b45f154fd968636dc5c294fd1769493633b976f154e26949269897966a2ddc5a68ac115fe0ea4294524da49a5dbac27c76f30055f6e6649781af022f22b04c76506f24cd2926caad121a49345a38abb162a2be459781711bfd349eb048b2c90eb2eac445887505f609343538bcb16a25dbc5e28b67158a05c42d88d26a49b625c5a8487591160bec12686a7072618fc1c18fe910e940ee5a38e0515f121d60fc8bcb17562d445bd8bb72ede2f145b38aa71552) (ReplayFast.packedGroup 6 0x3996444843c8bb7109c01d84eb1cc9157e051995109ea1dbc0508767015202943b6837d00321f842af85db093e2f1c42d98ed1505399637086228abf65446c680a1015656e427a876f01821d9c00c800d09d2157c28d84bd189e00bc0e69671053607da6c6c37d00f6286e0bf8fce8abf5abc24e855f0b1a152a051c0a101520294ca8837d0032028c2ed84e90a3656f4ca8837d14363f3c0bf994694370df403d80cd32c5176e00781c303d200ec275851b0b765b3a051c0a1015202ac052837d0032028c066817f0bb600ecca384bd001e070c0f445db8072547400684bd03ee0fb6b38802e81470284adc84f50ece59dc24f876f015203043b6995106fa00647e7805900f6658c25e96d5031a070c0f4803b01462dec5e383ed11d611fc42d83cd1b2a647c6c68a8110a217642ed8a99174a2e84ad9927e87db1b4c7c040a391020c141d396d72e49028627a876f018265441be80190142029c0518a1b1cca016403d80cd1d7e0fb47f08f77093e2dec5e3941d1b293f862df85c500761084cb14f778032654427a8a1b0ede022cca4851a9d7f0f7c6cc93672daa073410d802f08f612f48f084e71fc10fb673280cd00f601640508a1b014613d43b780c10eda1d9cca8808b06fa00641f68ebf084a168ca10800f2f26658c25e84e70a3539960508a1b09ea1dbc060876d0ece6544045837d00323f3c9c68163030a271a50dd95114350286ca880a1143701fc30296990ada57ca050c4f50ede03043b6876732a2022c1be801901424e7c0b18185019a369c4e3cfc5138e2dcc5c0941f16e9271e7e289c717462e4c3548a1b25e5271e42d8a83150233246af995d32be271c77a8b94938f216c5458a3d150632244e384db1caa3ddc37e43ed96f62f1c5c690291cc9028627a876f32a2022c1be8019014205e47e7807b07da652626d994396f62f1c4e38b8cac3f51e45bd43ed82b6658c02c83ed2daa12f4ade851a87db056ccb1815d0ede1d9c3b6808b001a36647c083ed0a36168ca4185691bf63afe7e28ebf10b62a0c5408c891abe51e45b992f316e951e6a0e85f09d7f2e8c5c992f31d7e39421f6cd99001a022c1f68db11bf6587c1d39956a83b17642eb8b869f8b2ec45d78bb31dce2ea27c0c5c50a3636c43914d998386354e1ef95ec89eb65441be801909ea00dc05480a702f2114ca0e8d53001a51e26a9c4f532a20df40bc8fcf2daa006403d994d0a3e126c01b80a92142029c8f581cd005e15a46fd815b060617146a9941d08a6022c67f994f10f222047e29795178d13d6ca8808b06fa00646cc8fcf329206140bf8cff09ea00ec275902309ce16742c799430a46002405191eb03ee0734113802f08f2119c26488c5329d13d6ca8994906fa006415f9475044e070c0f684f5014a186a6ccd95106fa006403f807100f603346cc96d5329a147c27384e9007602e415f8f809b3300340e193851b3200ecca184eb28ed6536b6a84bd189e00bc162994cb2c7313cba6802eb2c316ec28e5957b2ae658442d8bdab2c3225454c8d6132ba657c7738ba317264bcc5d8595f97422ebc9798b90b2bb2e6c5d492f31715656e54c8a132b8165461be80d332a20c1acacd6d7178d3f165ed8b83172a2ecc5d2885b0d523f12ca8d951110618f4327865301160e9c1ef95ef32af2a0c5408cc91abe22545ca8bb325e62e92caac37d0611654ebde876708a5654631e86490c9e194c045994f971a2dec5d58bc710b62a046af917117956536ca5822708f60c8c0fb594b807200d415f82271a4a11eaca4c37d00323f3c290851f02fe159cca3cc4f2b5600ba27ac1f7007200d427a5945ae322edc5e39759a8265d62ca1c00f017265060e181eb044913d627a800b017164fe15583f924c123de5e09161170a5f5447b4fc595062a045458c891abe28f472a93130dea127c7e255e98b26167c394551b86ea4062902d8d1003e47b6040837b0c96546c0774511a21e1d4c01c82970a222112887c7531fa6213c288c51121cd381e2ec8ba692ef1894054803a8df72c3416a8b5b159e2e14378817120ca149c5ef95e91276286464488d70d5e26ac4868a3717b2443c1578e072409031606291ed0df51386378860b205239aa0f2c1e512ee25ec47c80330bc21ac42708610b27b17ac17d4905877e0adc482844ea53b0efc2018ddf24d24a7454f4a17868e0efc50b593b936249a2946c5df251964e659986ad166904ee09d813906315c665e99719179d5f565c297d5178142265888b4f156e0b74844593786762b2ac9ac1d30ea964ce16e8b38a34704dc08891a2b2632ad4a228af2b25f1eb43d7891ab25b0cf458f592b95ae0d5c55b47878f0e0e6ab34d66915e55cd60bc9734a1132d245a99089184564a67749540a1131cb48445927937e29c2c92cb5116ce4af4572503ba0762c52c91c90d3241475605491d4b2432ce4a98965eb23f2cf459b8ee716813f7e7ef9474b23b216c5418cc931c5645e48d891711fa645c04b8c0cb23701c4bde5759ac065d646c7591984da092a15ac2b50f4a207290ac3a905ae0fe411a921521715f1e3cf87f3046a3974be38c3c85671e94159881cb22f248c47a80970b0964560b88ab8b22712c46ca4bfb96ee2fec5d4590d80166432c88c34115c9643e1d38958b21b13a498c590b85ba46c2bedd7db150564265e289751791))) (q (q (ReplayFast.packedGroup 6 0x206a041c08326fe3d34318876f1542354c45481cd2f2e58e4c0388d911b6231c5de8bcb219662247fc40839aa6219c3b787650cfe348c04180c51e9a22a4bb240c58c62354c46388db0ede219c33f80b10166031431188d91896020445b90b72dd122de2b784c3011221fc00786eb284200e47a040c5892e35240078039284221fc21c40838ede19fc3b28d2301620314aa992c300561a5c0418c4a818b18c43b7867f1aa6236446d88c7177a1a9c062889d0c050316045805910fe21ec062970516a22b14bcd8bab16062ce445b8d83a17e48c2062cbd916b62ed45b88acf161a16c41a38171018919fe318867e9aa718c4c40819f10e2632c3b2837906da351e5508d230cff19fc6244d238c622f94685c03702ba32766a4955297cb53b405a860300161a5c2694bbd8ed6235c0cf4aa18c0a566c028800b14df3124bab862680e7192c0394a11877e0ea45ef887f1685279e750846921a9271e32198c49193074c01748bfb0762ca20d6c87b17a621fc5a185e50bce215442889bf14921d143a087a90f561e7c5ec88d710da1dac57781b7035a4c9c58680f31a2a34745ad8db7075a0e72402c7d31db91bb65ad83a9246262d4c258ace8dcf06dc3d88efe8c3723946854207a3f6025c47e892707fe078c155820723e6246a2afc8bf2b3113d65808b9b17521764a3f44798a1e007a23ac2d526ed11be8c987330f81114e6b182d90f820afe39a89fe843b0dbc872909100fe192ca1f8873042208741928f47057e03ba1c9d0e500fe22a485b84c90c110afebc198c283d339745508f5a81c7057405240a39206279c2eb91150c223c6400184e2814300bc66a8d4680e30e4c051863d0c92193c32980a10032114c23781e90ece0df46d380c107be0df406f8071057e471c23d829f0836109c10f902909e901c603880df07be0df423a80e3060a03042af90290352086c23d841d10f66512071c0df07be0df4071821b266611ea23ad367042232720f4c45308de0f7c1c980a30c7a1924327865301420df400c81e9058a0afc017847900e2037c6cc800f097a11d45f280e30352083c2af861b08460caa30dc87d10f621fc81499448abf2324214847e88f30df46d341e988a60df46d3839328ea073401781c306fa0064113845307be028c03880df14de652c0f4847488df0f7c1c980a30c92193c1be82cb0eda21f468796b526de15a434e44538146194c31e864f01420df400c845300b2654c7c6816308f2157c165846f29ad157e00c837d08a60164ca980a30ca6656223cc76d01823f1423c885b151628f42af860f972a360c5d2455f8dee41e45ce86a91dce2e4223ccfc517aa2e8c5ed8bbd17261ec4354912b112111d625e803b09ce6582237c30708a60164caa820f01420df47c68393328e0064ca980a30ca6117423a8cb3023e0a847d2995888a7028c31e86490ca62dec5e38b8d10b6175c6f141e9841e07a40fb439381420df403d817f1f190b1e3b3950e83d3108c779411f86fa00647ef8226814702841be801901d636ac6c68fe300b201fc038816302f2028c2af846f03d211e408f845311060e4c06082c688a7183c163d0a10a3e62942b382c7005d047e050801906fa03ac038855f1fc605e423781e908f2028c0b1807f00b236346d5800f0936047c229860f8ede183a229c0a11fc600641be80eb00e2363403f80a30abe11bc0bc81e908f200ec8e38059214247ac22981cd005e171c2edd8751719047e44183930182047ca4290a088f3186c314446f8abe02846c4855f00320df405080eb00e201fc7f18d8d1b5611bc4418393018211e4162802f0b7614e4291856d023d11e605080191b560df4075807f11060e4c06080711b1a089ca3a81a1001e073427395bf005d11be01c80a11fc605e41be80190bb61dbcc4c8f9308de11e4b0a95888bb7028c0508fe302c600641be80eb00e201fc02c8dab0c1e1b9cc6f85da8dcf0df400c82cb0b82089ca3a85210342139c007460f8ece1db42edc9c71f8a176c42d8a831502348c6448d5f28f22dcc5ba860f2625176e5c08ba3172651e43548a108abf028400c837d01d601fc02c855f2046166c2c8876f0182146c24f8bc716f636542ec8b9c8abf02847f1817900320df407580711b5602940f4861b003202847f181791b56157a0f4c1c303d200ea2afc627014b1b9c44186ec814700641be80a101d601c403f8d8d1b32003c1ef8fe302f2028c273803b057e21f405294d7053e3682052c0a100320df4075807100fe36346cc800f1fc605e4273803b238e0afc2748dab014a109c692841b20523bdc402821f09eb21ec0d49944814b02847f1801906fa03ac038807f1b1a3664007817909ce00ec8e382bf09d2136c1ef8dab10fe037446488db205202940d481d110f6580cb8c8bb716f65d64a0e968b167d029600c837d014203ac038807f1b1a354a051c01906fa0284075807100fe36346cc800f07be36ac051802f039a57b2051c4bd0a3e146c3b6948309390286ca880a12b72029405580a91b1a028c6cc800f09d24c64ca884f50ede030405095b91b1a028c0528d99001e13a443c83df015202ac00c855f00761bac15f88e12bf5157e01c859103ee146cb3884bd005d028e051855f014202a405299511b1a02ac1be80190bb6399415f829f043e59c40e1802f001e12f429e84e90939) (ReplayFast.packedGroup 6 0x566e2778d490016566a957d2af1dd9647e04a8c2314e64bf2c76d6cb030d4cae9958720b1bf1894394814f0075630e3e98d5cb16b01fcc52c6452395622e97a8c6f25f96226a8f9698aa0b4e74497856d2a0962065ad8883169561fe4288cc913ae22443c2c7850cd161d674196bab08322c414688b4b0730dcc1ef847e99cf0df467349898eca4bc211dc98911f203dc11d582d8ece34fac03c5b102390bfe17f8cea94e32ca49a48b16932f0dd447388768e2f1d8c51284cd18e64e0c2918717247d0806573836d164105d64cb8a7101ea0e6c78b9111121a08044c7896902ea1142be1c63731895efe294944516215ede97a8b8c9ce30b9c1d482f51ce260b4bdb4cd985ce2d3c5a381b70bae3364be15793a7462beabacc85713565ce2738ce7116f15d2666c82f6ae4b2e2c5a79841166d5c661ba8c96adaf15bc30056cf807210eab57c4b115715a2e1b18306a7d72f2c5628b8d16f62c7c9f58baa9a9f2b145e28bab1a9e2d9ab3bd023314959c67448d4d1e59451ea299147220959b65b2879f16d1589e3d6889087970be417a811b04ce0f2ab07ccb323890b4613a82d0abe7177c35e86690c22124429955ed923222cc45884130d6e248aae4c5d9127556fe2e5876d0a413d8e7a588aa94eb0b2c3b68f62925303d40b283fb0d7e024cc93892892430b5c2ef80f7011e016c53a8921135156f64a88993019218540b186a72a11430e97e86bd218556ce51c8a130a4d5626c2487632b1221b29f5c09527d645c26b3c6b31acd39ae3548e6a9cff176473f93ecab33191c30d558990ce1c2c290556b8b96146aa9ec5e10e6627faa8ec87110e61dac478550d8c0a15b46254fdf9fbe2e5262ac15d18aa02daa7dc1310d4552b62b3856d0e4d3e3e7c789cb043d5286687808128e552166829626a83f2d1457b8ab9282a220c4638b6116de149ca0ecd311bbd50565b88af7168a17ac55c82fb16c21764356947ea7e71e9493a537ba6f622c28ccc63106f647b403f91cf01d603bc46d9198a7b70dec75090d502a2630a9ccd4fb20414d9e5948b97159e2d6cc1d8b42a6af1c84394932b8256061a993c5f11709297e347947326ae22aa3e0c36d1fd111be473864d3079114e6648c890bb2225444885ef04ce046c2ad89171202009c49c89df14be1f04993806905da114c23789fea64f000c02193da8f8332242ec85ef0ab6275c25884a30f82114c0348043008227fc3c2974288a732242f7855b19de114c47a53198d661aa45948883163148c66258605099e1a82862d0c5155540be81797dca39f192c8f68beb125e4e748e6c56d0d4145de321913ca2c300a4350512b846a0e6a880d7bf16a543965a78ac3307258d283cc1a11f293f7e7ef8acca0075d2406544e18bbe13827efcb591fbe2c9a7f0c5452cda337a7caca3100a255aa6b3cf951acd3f7e5ef960f1f2a35927e2cc8127d93e5655389b11ac23e5471f4949974e2c6455f8b4b1dee0cec4a44f9388064822675c8d711561f6c68787d90102181c995800d09a5252678e8ba7170e2afc5a58adf14fe004c675817112913e364f691049f032d1c58a8abb170a2cbca9e8b748b57457c2d58ba716322e6c5998adf16c20b7480184b1142626c44f685ef204e549c910910522da078c8e645ab8bb205c48af85ab0d5a1bdc51c8a35142632042f793ed2f4612c458945ab95de2d0c5b897d5002617bc50a8a191912336c4f78953121a28dc882917b327e4ad4ae485aa9eef2a945558aad199228f448693e311221bdc37e84550ab2098435686b70d72245c9f98ade97f72ddc5fd85ee9ecb2d3458d983b16691e36396878c9eb745844418ef29e8f2c449cc8b269de73bcca0e8b729e8b1724c534eff810a04bc4554ef79632100c5a54ef3a83a3d9275fcabd171239a45a44e6591c652826f1c6d70c6e18926dbc76b190d36ae36a87209b4f19fc6a4803729d936661b790f321aa02ac74b859b086e61fa6c6c1ed28292496a23892514c1362644888950aaa354e08a9520977b3d143538c4901162ef47e54d4796361ab458c4bbd95322ef454f4be5a39e3042452c6ad1d1122764e68c8113a226c47fc90f717c51bb6313862302ba2f92041c631010621cc1b698031aa61bb445284cd0cfe22746258d239a1653b25dec9b1121a22da452c0831aa64dfc7a688a531151bb604198030c62321c439836d1aa6231c46c88db0dda3124353887f1796299ebb79923155922de33b88b68ddb022c04198030c62321c439836d042e0cbc6a988d911b6231c5de887b10fe19dc37697052d762a9c55689b1121a22de6d38be315e22acc5889233161d1bb65ec8b5b176a2c345948b431b6e386c68386ec842f18c46a340839aa6236446d88c7177a18c43b2876f10ce020cad688b7015643cc74b867f0b3629ecc0391010dd63a8421b8217065522de46c88db118e22dc7a6937f093e19fc045887b1796348c5338d989a475c144d894ac94cf5c146c68da71a4616c45358a6713da3204aea86a722ee554a45bc8c711b2236c31888b70c4e188c04586a710f62f2cb8295d5154e2aa44d88edf1b1a36646d38d239a462d3c5808d891639369e57f8b4d1b122c6a6ccd50d16aa2c1c7028b229a47348c7134d8d95ee2d145898d8988063812691d62f0f3e6234b868e0516a522de01692c3113a4dfa062c5b10f3e)) (q (ReplayFast.packedGroup 6 0x1c361938ce9029e62b2384c425064a1c2436d88c5100e4e440f8817d0342120cb2b944b10661a343934709884a34d4161973b2b86487c23e86d50e1a1c2409487032e1e31543f199732775677e16184270905677666489d7112a19ac1d380f1074911ce42484731089676e91e832487c30f847a554cd801207c21f0c3e129995abe455845b2ebd570e16195c2a6b3061446f837307be1214a7c82c91a1e3d2ccec52e9830a193c3954f41ad5e2aea70cd2e9264125f669e935918c1244e35e924488733d0421c8723006e173a485c68f1c310eae1fe8e3d217e4982102c90b1de1005e19c83f7056e28d44be89cd1ca25f8c2d485af0756244c5fb801703c6081280fc6f7203e1bd2cecc3df33af238445559d591ee1dd2862d0c52489674e0f088f8a0872bec82186b311062c32ce8c095067e398453990acb39f02548614c71930227b476f8c70b39b18dc85d59cb90e621bc31b88f0acef59dc31159c98da613ba77fc3031dfd6456c8a8b44b38f1d4c262802eb38b2a9cb1559c395aa2b5c56f86a931fd39263b28e48b383253406558ab87be343c41c98ab060d14462888271059966fec6187d32892235c3ae886d30ba66fc887851105993d8e0e98f62b37f23747a598a71156172485b59bd80ea003a3efc7df32691b6e36c86da9c6b521c18345e98bd238d2cddc839090966e63ae9652b36f236c7f8498386a20adc1d783fd13062722cdac127336711fc2428295059d02863b180a09f1b3e3451c59b19d46394acd7c8e311ce2f644e48b5ab35b191c7fa59ab90e621c43b488f089c313845d3406d8192032c01f806cb353236471059a782a2053c19659a58c9a23c2cd1cac916462e4404a988aad9f00dcb6759a195fa2bd45868af115f61af4a60599f94fe2d2c77d8b18895323e42548c0ea0a341446b242fd877e0bf2ccec3651a5d666e03e81310c056666325837b00fe03aaccad51f26fd45561c08c96a28f00dc01c843898e30adc787879d228d23de3b2837911ee21ec5db96030c860bec328887f18e221e45bd8b1f2c06182c7798bf307be580c3058ef317962d4459c97d3158931c63058ef316c2665458948f78c8619441bc887911ee4eec1088c7091ef182c3b2864310f20bec779876b06f2337c19483f504220c2402c887b2c0623dcb82999711762a9c5098bb716f645545b348f797b22f045e9879f11ed31c630582fb1de61dac69e8c6107ea022c43d8c711796665e35e8b9c98e32f2c30a970518e1665655c887f165a366c35e887916e1518651c8a371426332496794611129354e6a9866ab0a33a2457b984b30a1664e7b6801ca83f283c6448c81146e3a24a0f863b31325eca37dcb5b174e2f6456785d9068e149c37d8c89165228dc1b68ef11eda507ab38cbc516ce59c45db599196d63cb45dd5887947a621acc7d47f158966365a48af51622308455b53aba7564fb227acac309ea2d3acc5cafd16962e64a3f8abeb3132c1c5588aff15ea3bc457b5987976a2d6c7788bd8b30b1ab475659838c8655bc30191ab00ed65fe17d8b7b1cbe2e72b39c2d52ce508ee35c927c82874aec67e929f073a0e6c0a1825704762fda8abd15722295f867fc8bcaac3f284cb0f4799970a2ddc5ba98fb28a91a963a9879d06c64e140e897df2642074c0d48d4b2ca602dc00786370c7618c430f82fb093a226c29287990d4a51244658bab330665fc5778adb15da5f8456f598396e22d845b797e116b965fe17d836332fd66069e38890b2ff65fc5ad996f159e3e8e0b88fa3153165fe5ce8bc916f65f8635685d91ae55f7e1b19321006a056cbef45438c7e21ac318945d05f62194a31944b2fc24c8400781d30e9e187c24e98ad32fe10942a1597f9a7a65f691e8482b15b5b2c0c445438832478421085430a6e559c44690b731594b4e2ec92cf0bde4a5c031805d25a535ce6b98890b2f72c6c3748b34ae6f23a4b9b5979910e538c3cd52db8dae4b6aab7c9672add65de36b8625029e1c8a671c7550ea6074c671597581021a44301597384f2075acb8cacf157e430c55e53afa75e2f62cb7c89117bd65b63568b76b2d72d8c3568b70b2d32f045d486ad17355e0ebc18d24b2cf2b3c1a18b28b2cb0d0c564596391b632eacb0c7ef17a9657e4b18176add30dc480c8c4f2dd165765418a81149232047ff96a2b2b32e545cb8b31172254ec5c357bfaa5e10742404c85830a193c7f1458b80ca06dc19982d51d1632142c5465b8e4e1c942e5865aaeb7454c31553298d7a2e92860c62d0c453c8e4708ca108fd05d667c8f23265231ac77988ad22be3c8c4b6885713fe2a9c4d589b5143a22ecafa828b07525efc55f817521822b1a0bacf2313560ea4bdf86f10efa05d2994cac5265221ec8994cf99de63c8c58e8b1516222acc5879065068e01941d48b2705ee21ec4d08cf92eb5655e45690291ff22a9c6b093eb2fd1655659c8b51163e38745625953957a2b745af8b7322de2e2aca8c8cf18f161566ef92df30a94be65d08b91160e2b245d78bd70d5205c497c426b84d60b3aca7cb3105ba2c5aca6c36121a9652e300860309926526040802eb28f19048d9521985ba206c40e85a71f2e573c90c8bf68f032a046408a8313ae1e02ca2c6ad1f6a1696c2085a4b24f234436a88c4b247320460386e90c1a42b265accb5215956fe32780192b7d) (q (ReplayFast.packedGroup 6 0x2b3c59485df31f9144646b886d02ea192c32186470c62075443d887f10fa21e42889517161a2f045cb8bd3168643bc5ad8aef0bbe1cb4a3d4511a052162c288957c8b17471459885df166514468e298a715e62caca4e8b31166a2ad459681712d662a9c5558a4b1ac228f43a2913f0c2105d646b886d10de21ec43f887d10f207540ba865106f60e0431f865306de6024abe8ef309ea47145798b0f191e2caa27ac87b10f2381a0bac8d710da21bc197887b10fe21f443c81d5184205d431b84f506c63cd41ba8b7b173a162c59b85111639162e5ce8bcb0b1616ac559458b8a22445c2c545ab962216ac58d458b8a222cac73f8b348a23176416e89a889eb235c43681750c6e3084437887b10fe21f443c81d50a22537427a88550f1a43ec5cd8b6115be2afc87f8b7489eb0cbc27a83690cee38445bd858b14222ac45618aaf158e3d040db872d1e29284664a840d14222c045dc99690a4e61dc5078c81138a411c45d4a11942257248be96f515ed28465738ad90e5a5bd22c5cb9b16c22b7c57e8abf0b162dd227ac4f5314e28ac5088b6115be2bf455f910f21fd28ae57c8b4716ee2b6c5978abb1456346c9194a1194222b845b18ac122de2bfa508cf291a4e1ab425885ef1e2a32240db8a3730c22ac2288c86f065e334c9ca8677142213d42888abb157e2b1c7a085d90e5a4aaa288d15f1f1614443c68cd90bb22e645a58c5d166533665a38b77165e0ea47c0478d95fa176457c451189ea144457e8aff15e645f435690528a2319dc2888b53168e2d2c3c685268a2319dc64783a919b2419c39689a11902144266cc96d121e27444d09233312d323e59a8b3316761ab4396905094232c345a18bfb16b60ea464741759842235c437832f10fe21f443c81d51de633640ba8b0d172e43bc5678b852faa599c8518cd314222d6a0baccd910fa3bcc61088d710da195c437832f10f621fc43c81d51a82334c9ca867722be678c844817519f22dcc598913300ca0ea4ba44cf99de63ce435e8ed519f13ce65cf8b1926ce2cca0bac87f10fa2aec55e8abf0d7a05d26a0ccd910fa3bcc61088d710de0cbc43d887f03aa3ce48888ab115762b0c5578ab9221e1cb46a0511183aa308443e8ef319b249cc46b886f065e21ec79c887f192a444421f83690cee45749b3921716394d9e8c88095135e26cc4ff89930e5a4bf45cd5273b2a62bea90bcaf115a645bc58a5191881a308a8aecb6516be2d8483a872d0d7a366a888c1d510fe235c437832f184221f47798cd9192a21ec79c911116ca2bdc5ae8b450e5a4642888c1d510fe235c437832f184221f47798cd9192a44445808b7917162d3c16b806507524572888c1d510fe235c437832f184221f47798cd9192a444456b8ad12fc20ea490b511191ae21bc1978cd903aa21ec6108f390e5a21fc43e8ef3192a5d6488897ef15f144466108cd924e532565798b2f166e2b5464a8b2c99b321f477988d710de0cbc43d887f10f207541b18b1f06ea457cb018bcb21122b1459c97d31719308646b886d10de0cbc43d887f10fa21e40ea863b26463bcc610836306ea457c9f590889843235c991886d0c7621bc197887b10fe21f443c81d519b23084a8b8b0d178243bc5678aef2b922e1266cd32310da18ec669939526cd30868148ef3065e33641b486773262264464c89932bea30848888afb16e62e1c2938abca22319dc4c8890f134227fc5528993193244dc30a8a7f32ae2ac455d8ab3155e2b04838911123f6103482289171d9a22eacabcd9b15e2149c58a4c2196022de46108b8ab2633bcc899917d226e1cb45bc8c21963a3084561513796422cec57399d1158d3366abe98a719b222b48e288ad20522bcc5978b31166a44dc55a4cd995ea2b5c5a48b2b05ae3362c58c037006a2052ae4c1b72b9153760ea887929b9349e6938b5cb14f45f4396802116755f8656a82d715a1485e5578adb15ba485c5685759956e2bd48b78b46a0cf45f4c58872d16a62b1c2948b7c9f1719dc5889067161d323e5868b852faa3e2c64785eeabc32c3cc988b2ea1134224595517da2fa2c029b3cef32052655c9b3542bac065d62898c2d5163d13d6cb484f516f1443e16b8b2f22de2ad2877cb4305ae2c32794cad715a22b54557942b15b538465788b1d15a644c458990ff1629381e5e08b851e522f4a5fdce07170926a6b01899119322fec5e590ef2c0625b455397e092774fb45ce451196422d4c5d693ed173d0cb6ccb8b8c849b16e45cd4219910609320eac75d11ae21b44d4832d0eba1f4c3aa827103521d4c46b887d10fe66fc437832f04320754288800d06d20e042358677115617e46da863b1de62b145bd893b160526a6196875d0fa61d54138875311ae190c7a588ab337e21bc10c846b03aa629c00695e0865b1f4c3ae88d7109e211c708803510120a8c150887d0ea61d546df849f035221fccdf886f10da0cbc8878e650c8619443888ef32bc222ac00583a7194202dc196867733c60bd44d48c990bde2deacf1cb0d15622bd457e8af315f62bc4cf0c6bd307538463e988d70eba3f4c423887b1c21144688785110ea9618657f8e6915e95c7681f8b0293f72bdc95b8af88473160411c898f13f600cc3619206a98f5424015812b298d5c3e0c288e9090933a601a971c98ab1d7cc3048338ae209e47dd87e30fd1) (ReplayFast.packedGroup 6 0x21e45e5408589ea02141ce81ad03aa21fc1ba887b07be580c18380590be2283c45f890e810b0e742f5887d02ce1dac0ea88d7236e0da441c89a909aa13d41ef938d060a5b2c06f970b010913d643d887f035a059c3b481d51b0513c67968bb689ab20e40b381d510f6580c43f839d11ae46dc1b488790bd606b443e87690ed6570c69384f119420f7c45186e52bce334c81484f50b7a323c0f8800d09aa15cc2928b67176e2e7479690390cd1323e192832908b63b3c66c46e5873a059c3b581d509e20f7c0d687690d3b2edc6478b6689e3235c0b3839d06d2349cae18839236e17ac43e87690ed622ac23f84850846210c418803b1b3604bc34e856309e2195ca31808489e320e41ce836911ae46dc43c887d02ce1da43b595e701a61b9499085a1001a13c26cdc39d02ce21ec43f81ad0ed207549c68d83ac062d9c5818b39176e12c4a4a4d27914266ea41cc39d06d2059c46b8d271a1e228441c8fd89a4f235c1ce91b706d233ac31b99a910f221f40b3876b115632842e48d272b8645446a084232d5e1bba6a0c327064a53347f34d2788e211740be9687064e0c9467cc0b705425332675c71507c1336604580d709060fd4a5888bb27ea592a669cf3b00750e7643c839c992b2c0c5db8b5115ca2ce41a28e80938306b40b3876b03aa19dc440942a917f64cc58f458b82ce1da45b3439d82ce1da45b3887d173a17ac1ce88bf096206b40b3876b03aa162c4e08363289606a443d96031e29270645f887f035a07540ba8b1f09622ce416e92aa8b170e7445f887f16a227045e5858b1755270646b878d8ca235da2c5cf2d141e320471e8b38873b17ac0d681670ed21dac0ea88d7073a1e348ad8cd316022b8c5a78ac3068a21fc64a82d70b162702669c8d7073a1e348ad81ad02ce1dac647cb0315ca45bc562478d90fa2e745e5887f02ce0e743b4876b03aa235c5c686bd31423884abe8b0316a21e3457249c185ae0d1c738439d90fa22dc5ce839d179616ae35e8b8c873b07540b3876b10fa2e7445b88d716062edc58f8b5115ca2f2cb4a82d5096221fc0db86c30d5a2ce4c649739075227044d09693073a301c39780f70b5506b643e81ad18b931becb68b7498bb43ec5ce4a5f96c217645ae4a2b95be176456d4a119576176455f49a9805a00a434e9680875b4e34c558eff1e7906b643e81ad075a235c8db8631135106b646b83ad2122059c3b48a110c623474550867f016202cc0d684b98d1e51cc52f94df097106b61d68a110c62235c0ea81670ed61da48488d1d154221fc4388a2b0c461a9c1978879035a215442891c52d662bcc59b949d1d2506b646b81d502ce1da41d68a110c6234748488aa110e219fc045849f065e21e443e876b035928aeacd92c3007216742c7802d0fb25d420d6cb7117822e9c5ad8aef159e06b45da81710026252c06443ad90fa28ac1d689a917cb192c0b381d511ae3a4443888b70d4e312431180d10c06181434b92c2875b235c0b3876903aa1dac43f8a2b10fa427c5c6821710f621e43188871065e0bfc58f915f10aa2edc5ce8b6716a22b945e58b3917562b145e186ad27da05c45538aa915560eac44e8451136224ac51e82ab075a488453fd0d117c90bfe0b3876903aa1a3c17f94728ddb188c31386ed02ba53b43024a2b90fa059c3b481d511ae28ac84f8a7f15f630861ba8d1507be0c1c2fd8cea94ff235c84781670ed207543188f03042d28ae46b908f02ce1da40ea82e7042e284643e89a9a13e2e324b0cb970bbe2e9a4a4c87905aa22dc0ea88d7129221ec43f94b7135e423c59c8bcb05aa2b1419a9191171925260b382d5117e1da43b581d510f6580c4b08c2516ce2b946fc8b7a928b5d145c248ff83c62b9245fc1d5176d22de0ea8bb702ce1dac43c8b0316a22b945e5887f0f1b40dc59c45ab8806182ca938e05175618dc43888ff070a2514906458b9342243c0bac87b2c05059e0ea88d710f221f443f887b10de21b419781750c62190c325902902ce334c9ca8f350a2219dc8af858b040e1e3459085ab16311e36814820722be14447fc8677154e2ab44d8890d116e5f0453f85ab8e5a4e8a103d15f16622e2455e8afb16922c5c6c18d6482cf21f443c88d710da05d431886432052192c323886f065e21fc0ea885902ce0d8c1ba85110b562e342ef82071eca2b02103c5df0f1a081cce1478d96862b3c45f8b5a840f457c58f820716562ad49f68c6f2519081e2ef82dd33a22ae455b93ed154e2aac55689811362358451e890d0632549c94a920321a2081a2d5d02912922e62288cb8b2e4a177c5cd416790fa21e446b886d02ea18c432190290c9621bc43f81d50a220da42c5878d02ce2b8c59b8b8b163a2b0c2d58b9a8f1b2b4457e8afb15e22bcc55885ab8bbe67420b3c1d510fe21ec46b886d02ea18c4325887d10f2190c814886f0a220da42c5816710a244cc396913682cf075446b886d02ea18c4325887d10f2190c814886f0a220da42c5887f0c8e0cbc43d8859163e19dc0b3949d16622cd45998ab50b562874946416782ce2e322d5ca4913461d143a182f9093e1e7402c86071e9a1a5c16494b482cf19dc8148ac5081a366c8c880950bbe26bc4d989b1173e2e6478e8adf1492268c4a88aa7002606dc4068e01019222ec0b390988b1721ec43f88792a2e2f045cb8bd31686))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ca7f0c3811e093f7ec9d935e9d6f0ce475b4fd98cd619a4089848b18113e2e04592fc9f03177c3968e369ecb1acc5078c89142632044db8a371eaa3d4cc2091e49e770b540db890f313d38de16a81b71c6d3ce620f847e9e53192c4384eb7877e0b5475b4f1d96fe2e845eb8c8908a651e278dc37b0c7e4e748cc871b1d61350e6a182f49d6b3ad46ef4f1587ba11ea77fc0831d253b564418bcb05f621cc8178bab17861d74b82887d0eba2f24c238bc49d6701e43ba4e9d80fe4502740c6473355298617d8643263a01e22a2c6311b6d01e617d887d0fc201e43b78089110621f4bee8bab2d2242bc4488a9b1dbe2f2cb48970516ce389c5e24147ad222f2cb828b671d662f1203cc87d05f65a4403c832f06f20dfc1b68b03163e0b540a3917700b22f244458924828f21f4441807906da2c7c1bc8b0307062b141bf82fb2d223a4c7ef8b8d012a051c5a8407990fa0bec4418e8117563a4c5c68079215e2f2cc1b8aa51992222cbb341479df6452a03cc88310fa0bec7408e9314c2585403c88772ca6192c323814680f32984b0a888310fa0bec7408e930fc223c464398cd17d6051c71481cd060e5ba4a8f85fd00f2003c29d989b0a8a3f848028d2f2d11051e00e87e123d60734a8f8e9d27f6181c0a3800f005e14ecc4d90050ba6222caef86789d3b2eac24f8b8d2d22452c81e98369d030bec32188729cff5a54b5f920894c321f45e4887d0fc20bec73f97dd011245dc02c8643074e5a44643887316060cbc1b6913114c139fe1d3888310fa1f84b4882fb175642bc73f889315263204740863122965c14749876f01122a849bf98cb2a3e23c41e78f7f01853a4e318819f10e60dfc4784e81ad223a0273fd0af10fa220c5d583a70fc25a4417d8e7f1d032e344498a93190260dc5e54e7f86f2220c3188c872a3a02241ed99949ce347643a4435b86b62acc5788347162138f658d9319162d386698f8fa70cad3846242847d02a24cc2703d29f2e950fa6096827706060fa2702c085178937e65558a3d1a9d366e81f8bb69b07612cc544d4d853e07d2693cc8f179534663ae8f1099b30b54669c34525392ffe1a28bff077e1b9c54c4c9591ce2eaa647c6ad2ce131063b28c4098d72e145d38acf2b66661a610c40d23e130666f685ef1e822b0a5f2c67729864714a45987894ff00dc0be86d72a1111b6aeb846d29f6562a51fc8d7140357a42c9932a93f7235c0a895089383273c9254991a2f630644a5497d92fa2adcc6d8ab092fb25f41a5834715ad25f657a835115a125265588acf125709a455a492196162bb48b78bbe91af5424a638186917f2b145ce8b7b160647e459c48b796f632545b3485790da4a244384839b3122c2cb348ea48df72d1c6f68ab68df32f5c5ac8acd17663bc45b746e5968e2adc57a8d1916951a2e1df8ddf1532284c4d28e9d2f7116f658389fb160106b60d68b7c89ab5634392421796a22b145e28b7b175631745b384b902cd0836041808505f666dc3b29803042e13541558b51158a2e745e28b7b18ba2c0c0b38c89041a28dcc418ef116cd162e02c97bc89ab21ec1b68f6d2d7a231c10b8083010a0beccdb876530062d445b38ac5173a2f145e18bcb0b6205c435687ef0df112e66a68ef0875b284c0b3435bb01631ac57a42ab8eca600cb0483793325085e3b297c31755083604285d9041a1ab4a3f941f16a908360418085118e1bea104d883118e2f2a0f3ca1303ab059c5bd41ad958e2e7c2938b0482cf2b146f68b0281a714b450040b19036440c39f985309be13fa042c81711ae07540b3876b0ed221f40d68217016210fc8db80d310fe021443d8879211e18c4321960320522edc5b38ae5158a2e3459c8b0317962f0c0db801306960b5c27a906d2d063c6c4c9897f148e137c9e7820d0412203413f8712810b02145bd40d3842e02c41b488d7236e21f40b3876b03aa4e3426a83df315622ac7148ceb13524fe463094e901a60eb2058c217010a21f40b387690ed6235c0f3860b10f2456c058887f06c63474a3186310c6e1a2c79e8b5d15b62d1c5978abb16ee31bc0d483fd00260d440b8969d116902c646b821703ce456c43c808502ce1da43b581d510fe2dec5628b511672593c5818bcb0c62268c55089cf0cfe48cc05880b309722eaa0f3c87f167202145bd887d173a162c1ad88d7042e424418781ad02ce1dac0ea8b8d176e2b945628b512c9e2c0c00981b70696269c4d583a905ae336c42b89212ba6514c39891730556079a27ac2d713210d6e46b82172122059c3b581d506c6347451f864310f225f470c81a11c520c241d3805915ca2b145a88bab1796004c1a8835b02e267044e842ff95be1af45774217842e021446b8b7b211e02140b38b7b10fe1da40ea82170ed6007c27a8e2305fe27045e544f597ca085a17fc08502ce2dec10b887d0ed21dac00f81d51c460cb445b4217810a06b443e821710fe2c7c5bd8ac51672135416e887916a22f2c17f8b8d065a3b5217fc16711ae085c0428b7b10f62f0c43c8bcb09aa2d4458f887f16720b7443e8b9d0ed62b94562833f0ed22d9c0ea8bb7035a18c443882ff17561ab49f68171154e2a945548aab113a26c44eb892b147a64fc910921314fd135646b81670ed207546104217810a06b443e81670ed207545818b1f16f6085c4a4832d073b) (ReplayFast.packedGroup 6 0x177c57d4961889a24ac3b288870f9a1f143ce89611cd665445e48bc520522eac4488f87b10e2a72735c44d12c25af43e687c5110223c24b0c44d12561a9444387cd0f8a1e744b091f117563e1c7358b9c9f0f2e5457d8b5f157a2d242d891229cd7177c354978d1ac228e4729917a92c32eac3e68887089a0dfc4c48bc920521e744488a99152635846408e6b172e2584c194e6b889a24ac3e2879d2c564ea45e24d998bbe39aa5f0cbe115f62c5c5a4840326552f865f086bd333e2bf25f0d8712f6524ae3b299ac889b3e2c8cc87cd17921f148748887110211347c5892b111243fc5f086a50fa21e747c39177222236627c3d6f31f0e1af457e82691665366600486430d2243e487e8d992aa655b4093858f226d444644490ff17c21a943ce86a71f0f5e147c396b292572204352892aa1ff22042268f8b0d4a15f449550fd8c6229ec3a588729f171f345e486a516061134443879d1f1651ac5bd9047973a2b1403299809f172dec3e2801f17c211343e68887110243a43ce904721fa2e744488a991ac22b141b7865103023a840768f8b171943f63ce888700ca66045ce504791222a64509904700ca4b3c5ce504791222a7451e90af208e2e72857cab91582260c87e50479532284c087836f208e418c478817f01de414602c92cea08f2a7451e8a93190218fcb159029175622c41468b8d08da450cc2b919524512f864408bca889b22045f0919917961e7435287cd11024d9c2268be1179244b4857863b30da411a5f2c8e726292f869b388810f9a221c35287d121d21f3c3e2879d17c22f2c5e493f50306239c5818269173a2dec59c88912a5e2a64cd98a130702149c5624be18f9a2f24440844d0d4a1e748e28bcb17c235bc45a4be1910e2224c9c444d91021a94226892b91125972236ca9d147a1bdc5d5444d889a2f849e7936711021a9444387cd0f8a1e746628889128a2f244959050889b2f8487f93cf26ce220435288870fa243a43e787cd0f8a1e74444844c83cf079c54c444d87ea507c236965d030666cc226886b059e00e4a6386a717924444828446da83e0e9ca7d812927f6120c197886b08da2f945e4446d88da1cac2c88724a7f70b3c01c80350b9e597439591510c6e1bba5f0c7c521fe007c1fa936711021a943e890e90f9e05fc1c093fb17c2507c23f812d13e25972a0fc8e72cb92f861c0952f08f666cc167829110ca0e945f094baa7f74d9c1c093cf0f9a221c44086a50f8a42cc6b590291de622244a29427302e5b9287fd36730da1a943b18889279e220444387cd0f3a4fec326863b21fd4fee9e7936711021a94823492babc624acb718af3161e397c59950ffa1fe509a823c7630f9a1f143ce886d11ce222482350ffa1fe2f229e7d1990f8a1f3c874936727ea22043e6879d279d4fd647386910c864b160c192c4a79f2f245e58bc517564ea65b385b11122047454e88af27514d9e3e688810d4a1f1494e533197922d445e58b1f16064cae77d83bf01164824993c6a718920cb294ecbc5264e2f2494e8b0d15de2ca45ad833312094a765e48b51253a2bc4569949b12094a765a8988f16060b5494e8ae4a64f5a545e5531f953e243498ccb1f15ca2d448a68b38a5f32d2c2ec8b46a5732c0c5a8905917fa3d7cc6a4d3395fe2b045a680651a6534c64488d310df54a26cad8bfca4e733ec31152179ebe3892906c8cf236d47c697c8b54a3b32bf4a238b32a3331d8ccd65191953e24349de517b96c62d8455c8b131cd62d12352c8810d4945de3489982a2df0fdc96b4a97952e2adc56b833f162145a65eb8baf167a2b245aa977f25ad457659a8b1b169a2b04c1d8b88a297072c0d3513f8d7a2c5c2018b48a26f1c8c4348726a22f2f2458f8b51065a5302887d09917b11a9644490e90d4a546c88751119ade5dba887c6a5110e43a43e687c51796443c4788e4918e648141d5cbc516722e745728ac516a22eac15b83aaa21f190ccba498395821ab455f46a58f9a221c3e890e90f9e1f143ce9813221e36cc95c886f0ea2260c6278d9111ce0c1c02c80750d4a2f244488a99142644445fd9326a22322445498c811532284cbb78c6f220731742f849839792604c887886f11e261244398651339606a49c291030d4a4c8403a808b060e0e9c4498a99130235844c18ae522222b3ccd78b70a2234bf45c6498397422b7c5d38abf16662d2c4c18b60a21f0dd41b18bc92207224454f8b51121a2f14a7f8b38a1ff40a477990af2ede4f2c4a24eb1890a3ac423f50af9ade58aa851d4ab16a14266cd18ba0a11326c4833d955171941761fa847ea08f5b948289047238a2c3a828cb43170a2b3c5778b0d06960194a235047a38a5b1c4958af31122019454c903f942626942fb91692ce540f66f48ac4a0734e14cde8306925724ac55850378bae26da78dc1850c9e1c8a28ac6ad2e5d014678d8c4f07b60c9469a8471052648f436d9421041e2314a5688812b764e4428a805106113c6e192847d05260c14107956692c70be42f9898d235d15e69238e550dee1bd44c681730af241744b14eb1852a559a05eca81017a3204c204e2381560dbc00f946327b659826bdc8e71f3902e68f6802e80e701fc1bd801f23da01cc05c8e23099e437c6bd830881733c6c7484073b3320dec3258eb1029e01cc49780b8a00b01fcb524fe78342)) (q (ReplayFast.packedGroup 6 0x35520aacde102aa152a6f0c05502aa0422488c8d51bc117de5408d5f1506275caf94559896221449d98deb036e06e40d88a431222245c2ac85f70a0a019400a4ccb90b6332c7db51c98c722fb28cac33705aa48e28bdc6c32801339e0c288e919cd458e05995609987190c661515586c60c94630815b29c144de0ad80b6929f127c00999750c063bb402c85a3129e031a2f4c7a10bd133b63628cec9c4718fc711458b8b1617c262fc75d18bd44b60b18ea09a7f60a469f512b8c9650ca751cea31de1448e4659394a22f19fc30251118b863522886c36d2a392ef631896211b6e3dcc3b5835b1cca2ef284bc6a9212e3bd287fc65322a943f6979808b064d42be46698a8a0b3192c439504797d60bea821c5cf006e16448e4500b8d5a5aca6c0c1b11b02358a7d1c18506ce120a7d0c5b11c4e208c2bd828312453e2ea2795a503da454a6dcc2cb11a6109469a8c371ab2053caba4c37884a0d9423e47c78596172c3b68a75109e1f1c3e987db1a1e36e4b9b81830b3e443461b84809ea3580c5f84f3d80c639da76dc85f15063324aa48ca49d6b3b344594eb3880e3d42735c40511651ae635c92ef0ded389635c93b888a7322422992ce9bf70b6c02f82f89b03214442a900a9a6743a46714d318c5a3444365867b1bf659ba680c75519c6074c04086030d32547c44647958c5e3fd23c9c7930f2a1fcc3f892ca98e31cd43c84c6b82fa1c9a620c2dd11fa23e449395cf225530fe8e5868f00fa46ac66a956f31c25602043c08700ad2fbe3d087ef300d2e062e7858f0da6188a59fcbb716ce2f245328b7a94f341645d54899911e226244ec30f1139081e45682069323018c4c84543a342150a501c60b2f1913866b384e0920b0d1448242fd9d660302086c00d188104061a382fc81fb220c5ce400f8202003a043c0fd001d01be037800e80a7014c007403d807a003a005c00b010d0426005810880130024086454b8012042205ac009016902de00480b6827b2b945628b67178a27245a8407597c251740ee80750daa1b8c3708cfb315a34945c082932f5e0c9c53c801b03521874310800f10f222f44428d1d0906280c260851f0a3612743af948280eb07745f080751702512c0d48bef064e02cc9c88885118a21e42a5813d11a623444658a0394062cfcb5b8ab7153250446804b3f95ca31d45b34a0396ae2bac59f8acb16da2f6c5d88fa319b904f64408879027a2f845628879179222045e18ae516ce2f1c5e28ec71406233c54c8a9b0b6231c45a84a0394062eaa616ccc93211152e03a8bef14f2220443c8be128ba003c4418fed09d2130424e854b18aa04f45e34bef886234925c0c1d103da4eecace832680eb2f84a2e803900ea13acac28b811e7901d601c8be128ba609c03a4b8183a207c203acbe1003a00e401b945d064e34a469a86250c5610b48fe858f187e4c840e897bd060a537c03a8f7130d22194b4d407583a20c141d3945d001e5ef403a80591106197c43c968f29f60fbca34872704de1e6c4688b8110b62a0c6648bc517923ea45e14b8197462e045ed93c711292f86ca680ab289e1094218842f085a34a46928cfb0c4a25ac31f8be103e2646c0074be18396558c9c2953310f20c1403d87e32d1e458a4b5c4eb0c7a18a24b0cac9156e2abc85c8ab49257071410f82210ece00723e6c5d9095a35f226ac69121f2049c26a46b180fa1a446c046a580322fba345c6bf0132445204dc88721d2043c3e687c50f3a1df4352844d124a24ac04d888117921d9434590b327c2668435881a90eae127c88b8b8525122d6a358d1170d61251e35e8eac8d632ca45ad82d506623ad2345cb7b208e2c0a04dcb7b12c22f14779809b027e224454c8a9b14263b7c345955516a225ac5d586b50d521ac44a38b6092d72e1c5c48b5f0d5e1aac4a3d297269e3892345cef30be230b48218ded157a410c6f686a9157d04fe5d28bb30d522e5204dcfa1179225845e2868b17563bcc1878a9d147a1bd474485a930b22a6450985ef153a28f4c7486f70be22a4c4e28d6133163afc6b9866b25e6475c4c68f130a6604fc04d894713f91a2e5d58bc5153a28f454c8d611d122d9caaa97e90d1661424b0c739087e0dfc4c48bc911222e345bd902917562a7451e8a991ac2284c7798e550c2218544b0846d131a63a47998139096e05cc4b589de92c33bcc5e4889116f640a454c846d14263c4cc59492b924a11343b286a5110e1f343e2879d300624ac5e489610f8218ec4488a99153a284c51e888117c128468578ace92c31f3444389251256113435287c50f3a22044b0468b8eca1a2c97c8d308d17224454c8a1325f6284434581a91db61d5a4b0c7653006224454c8a9d142628f44b0837f1fda2f863cc8be1161a2e9c2938ace97c342bc5ce92cf00ca2c0a4b0c891153a28f4478835b178a620ccc487991a6650546358b511de242ba495c7cd17921a9422686370f821d94c0188890cee2494ce687cd0f8a3314ce58bcb065e1e74581915f2f0a2d4490488930d4e2a646648625134a26c48b2808b2bc2603481d4925889a1d9435290e90f8a24ac49298030c622a843e0867f11023bfc34890f91b4e53b436b9552924b1134c68844d12561d94352888721d21f3c3e687c50f3a25849fa86910c86180c3e090bb00b222241ad8bc90cee2f2c49291d917c2) (ReplayFast.packedGroup 6 0x1892658d7cd09dd326664c88cd02ee1e1c64dcd1d163d32663c3817718ae467c4428c3196720b744418b9d171a2d4456285df1c3a26bc616c881296d2dbe466888502ee1e1c8cf8d1d217621c41bc932318ae2dbc5db832f12ca309a60fc5df274d2dbe46681770daa2314a5986250a1a056c9ab4965967254c45a88b8d12ca2f14548c7b1278925961d78a99153e26c44868bc5089e0adc5698e2d155d1e1e4b288cd110a2ce45db817721762484581878716a22a445c686d51962231443c815b18622f24440947b2e8e580c3b58dcb15c92a463c38b511242259458f8883173a05dc85d88cd110a2ce42ef8a910ed6360c4fd8ac50d4e60ea548c883173a177c4b28b1f110a2ce4581878716a20ea45db8ae5151e3cea3c3c8831242259458f8b0302ee42ec4668871176e0dfc3ba8ae5010a1e1c5e48881324e5d1cb018b8d213e38da4fdc8c5186227ea490c879110251e40bb90bb0ed22334438832f12422edcb01969115ca2c0c44281b70e8629444d590bd05e925964668885176e05dc440887912ca21c2522cb03178a2f0c5e48a4515c925961b68b03236e580c59c8bc916a22b94ba38dca92432214435cddd16711e1e213842900761b6c0bb85c32cb23c122c2d5a72d2d05de31b8177171913d664d84f482ef21e43c38177085e10c401d86db119a2204212888507ea22b431b86431eb6193432888830b0a25942e188072afe1d74435960312422dec527cb672e8e580c5db84b10e82293c64c95c092432e0c5b78acd177e24845f998ed2d1e53ec393496596722f2461689cf16a20ebc5e28ac515ca0d44870458596725af4b0191232d222f245a88bb716f64f1454c8a4b2c6d05de442878707ea18dc32888cd152205dc4d78b1f0b0a3fc4caa458595ca2ce416e9355067e2b120bbcb1f137e2a4431b888516721e1c1fa88ad0c863d6c3268651119a0b745b38b7b158a27fc4408bc32a7a1cd40bb8ae51c923fc45818b510752307a0bbc09511062e7416e86f100260cfc61189b312a2264c06480c7261e161408b805d188223e443c896517920ebc0bb4a91976e18dc44286430c9a2ce44568f5b16ce2dec58f84b105ba4aac547c8812c051e1e44292c1110218dc321864d0ca223344418b390f0e309c4478a8f15223dc45818b6716f62b1485e834b1c325af45724a919672220c5488f71973a2c0c5bd91f915892a4633b8817167222b47ad832f20f22b947b896031522243c5499710a0f35fc4558833f15e138265688adf15b647e45574c4d96c22bdc5ae91f915712a3e61387871672220445686370c863d6c326865111062a3c50e8c8919922f0c3d08b67189a1cd49bc4a8f91022f0c46686430ca222b431b8f5b2582498c58f8787184e1e845478cc9191222b431b86431eb62ce4326865111060b744ff873516ce31365ce8b7b158a499c9694a8f8ca22b144408bc3135e41e44a588cd0c86194445686371eb64b049318c2711062ce45bd8b1f14060b7404a8e09151e29345db8e4915ca004c19f80c718460c6c606805d33a63132931cd3d2ca60d8c66f808b2776185410881a10d4e4b9446250798c9a2d9a613c87917911e1e3c38bc4949b12c43d395c1149a3fda50bc3b724c51e1e4408bc316724b0432686510c8618dc4668883173a285c58198690f0e0b7458f965306c634f466f907928951e1e46686370c86194432692c11672220c5ce8a17160602145bd8b67179222044568f5b184e2d441d78e190eba594ccaa9531135e33244df89ff0f0e225a70ccbb72e8e12c4a648896984f190c5bd8883173a19345b3808517925124b018bb72e8e309a50bcac516f602145e482e705ae47e450b834b16a22b947f88e18942f2f245bd8a17158941e63ae9078a90751740f8547b919a21c485d87753152531ca84837f030d51e6326876f2175518e31b8492a8a709a457a530395322a9c7da8918930b3dcc5db8ae50a7e2c7c2be98c11ee65b4c318908b130a2f0a845c8e506d233a4212908b064a35040f888c5016e20c49814985963e6304b69863111ca0da429f857d19d23dccacc8bcb06d22b145d58b67171a582c009898525d6287455288b507ea34f466f8d4103e206840458feb25e634de0618b9c930b0da4581965d036e1ecc1a5841914a20c944c28d36a2831a9caa9453f963e192c1b796d310e63e0c3b5801f22822c0c5a897470a7d1afe2ef86bf01261852a23c6d32b3d45ae36b916aa867167440a542b86c2437a9d6d3ad1129509e01585c90ada3bb2a0ac63106de0d8c550540181125f72895c8e5212244ac3b580729dfb18c478140ebab0203aa73ec63d003263d473e817921e2408c01d40498d522a0c5408a8b1992357c51e889504ce275c2ef86151dfa1bdc4ff866b0272012448b83952b454fee47482cb0b96533a9fac7bf12cd3f161b882cb084a52e448891d7064a05f4abc4f7b9f8a2a4a308c5df1ef61842760c8d31d814f96b7494b906ca32cca1080b32d3e00ec27684c319e94f3e4238fd310294f1ea918e839d0635fa9dcc68d18954ea64ad9224857f0b7c15f45cd8ad21732995c64f26d54be636393e4a5974784ca6514180fe192c84891ed11c64502944d747179147c64748c4f08fe11f40c191d9859200ba8ebc6db118937ae16e8341240137861e68cd106ba1064697832502aa0e9414c81a53232))) (q (q (ReplayFast.packedGroup 6 0x2224b3145cf97fe2b92168cbdf16b62f045ec8bff15dd0a5e02c801d10ce1dd4a3e81ed043e2c0c5628b391f1e0a9c14b879b2d220b445ef98f316b50b4616b8b5107520ff41a382f71a36113a14ac0d50c6e0b44a5986270dae173c14a94ed2771173e31b9623033d1166a07944d2ea50b4631b8871033e173c22c82d08b9f18dc96442d181aa369c16843f397ae62f45e842d18c6e050c06a8aa0828718dc0a1819f2cea21c214ac6372966189c36b81f7a9da5f342698604828718dccba80d5003a050ca5986270da61b5c3809595007643e4a7683631a961dd40f69571052a087c0e681c3005e130cb4f414391b218dc8cf80450286352c439832f03ee222402286371a96236458f8c87233e5a44c57826f979635bc6bc41f7963e2ce48af8bcb17920b745a894d122c9050e31b80d5003a219c0a195950c0a18044b381f722d61dd4bb296ff03da07acb6d41f7afba1a34a7186371892022c4b388d9008a219c8cf801d29de00dc01a8775158a13bcb1c81cd001a2ce40fb821f054e09bc40982d113961e6a137cb1f2d2209bc5ef8b5b06764e62137d70516a20cecc3a90ac8287035496184970d1a159cce4863732ea467c6248ffb22a1035631b83f31aee0deca7e80d5273a24bc03f871b0e021a34a5d92c32aa503561f986371aee23641bd8d7b178a01140a197172fb2007c2e78b390db22f2c5e485ad0136035413781cb03a65cac017853d10161fb45a8879b15ca2c7c1d7822b2e35202e5e496bb0ac32a9466495b484df2f146bd83f30c6e35dc46c81432e2e5f6400f85cf008a1b648af8bcb179216b404d826f06f60c12137c3a707de074c883826f0ac21e6c3f6940a8db30dec0558cdf289e451cbc145cf8c6e35dc46c837b178a01142e780ab01a9173e4448bc90b5b2f2c2c2d6952e0a46ec71d414382860fcca7e86371aee35ec02287751f162c7c5e58b5130be2edc2018bc50f6238ec2b5c8892e09050e0228bcb167218dc1f98d7729fa1dd47c58b1f05ba2dec17d8d7b178a2d445b383fd30be0ebc2b58bb7173a56d425887b10e621cbc54998851ce232044de81428ad729945db450da5be510a1f9c00b07e62364c5443f39792002c0228d7b160618dc1f98b1f22d6569436991de87e72f145e58b510662039c07f418196a203fe16a840324ba2ff2073c7b1176d002e31b971700164f84be18cc501cd002e31b9717003e002c46c88e710ce035405580e7808a4a7206acd850c49002e31b9717003e01147ce8e2101aa34443128de30c4e1a9c3698d4909de00ec006850d0016060438180e70eb2305413b88ab2539039e66a929c801738845e2804501ce1cac097810900161a3c4b395cb047e03fc3ce936707e64cc41fa83a481ff1d6407f8889074a2f245e595d507ea2a949988cc92fcd14362e7856b005a305206ac63710e2035428686a72a121ca42c794b28a1b2c0c0228f9d0c6e38840458871065e2c7c16a8bcb02f75ecc55389b12d2a0c620bbd5cb008b05dc0bd88cd21761d94438804507021e3462f8bc51c4210cc442850d16722c0c57295310b0a309a286c8cd008a05dc438838116a110ce4408bc2808b220c0bb817b18be233443890bb0ec61d94219919f10f2483444088850b5a20240228bc9178a1b6419790bd0a190116466817702f6317c85d87630b5a2024219920d233e221444088712a1257a446283f5184e2f0c5818b39076a19dc1978bc5163e1e849aa8045112d202636a8623210a54222d6c885086622040bb817b241a21e48cf90bb0eca1d8c466887118be058c231817d0b5a231440486230c4a1674658480997922e345e2832f16ce2f0c5628ae5163e42f43d08013012a032454a894a8b5b23340bb88710866058c906919f110a2ce443c832f11061a9c36a870317923dc43018059171a427c5628b1f264a262c730450d971a2d9c5e18ac515ca2c7c84f87a100260254ade8a9d112d10ce440817b02ee42ec3b188cd18be10cc36a88850a1a27ecadd8a3e8a1b1b540bd817721761d8c4668c5f22d652cc46b858f26ad10ce466817702f621c419790bb0eca317c5c68bc3178a2d4457282b7086621e45e48885163e2d4459c99551a0e4082219c17b02ee42ec3b288cd15ca2d4462f8bc5056e2b143b18b6711062e74438832f06c622145818b39125214344bf89cf14d204f40d9887917921e842198f0f242a3c243f885ac8a1b23340bb817b10e20d8c5818c5f178a3324b4b8c2688674dc45e243eb805e259c39085670c0105ee0bd88cd02ee347462b919f0a1a22146188b1e82f7202c2198177119a22144408879118242ecb0189211012201c3b58825105e20c401d87210e5205ec0be885707d6669c0f881a5034209f44b388b6924323340bb8871217610cc4608881101642bc3ba95bb06fe2804a3d480b82ee202c8cf8920901714345db8177119a2204442887910e24c8ca3c8b39065e291462b8d1d12ca2f22286c1770daa360ca6d86d502ee18946c19479339a23340bb843316de21c419786d5176e326401d880b10f22214b4894b31672143439480d526ae46845818bc9076a2f1444b8a990dce2b926c1c8cd02ee10ccce68b6f0daa52cc2ce947b19332204add4b6f8daa2024403882f31bd1e1e394814f0c4910ce0bb88cd110a1e1c8cf8c571a3a2dbc64c86d5118a52cc4fd84332f9e) (ReplayFast.packedGroup 6 0x4bc2244cb51178a5c145e580451756220c5e18b9d0f421fc4562848902e22e3435486f7146e332445c47f196a220946ef87f1153a0e0c51e8a1130962d9a508d705178a2f2c1028883173a01145d58e531ad62e32412cbc517861e84b828bcb11062e740228bab040a2c0c1bd94fd10e62e3444886530d523e1a3f8cae5178a2f0c3d08b512e0a2f2c0228bab077e377c5ff8a9b153e2edc76f890d0fe251acc6c47f1910a4c62244cb512e0a2f145e587a1008a2eac56287f115ca6154581848906c6209445cd3c52a89209658f8bc52e0a2f2c54f890d288655123f8cbc5158a1e843f88bc52e0a0de47b688b916cd1fc61029803158a2d44b828bc5179601145d58b03110a20941a38b390c766264a9892d689132f1457297051796220c5ce87f10fe601145d5820510e618ec2448b669403440437b49fb923a034c4ad80f90cdd1ffe0198a630ffd27761ba92f09397283c6af92fc9333101c0b2959090331acc30b86f710323c4c54c8890931728bc97e4205ae0a0e74102496596d62d845b48ad916ca2d7cb368b131f022bda386d28d14e6308a0a5c093029513960db82b70752556225ac70d116e108cc564489802616c47638a99153a27b451e8503220a394c7448489096a13924a4c643233d248690b8ec6896b1abc634425d86f6192c8f68e9c840b12d4b828bc9178a2d9c12e8765003e2f2c441804512922eac2d88bc315ca2d443d087f10fe60adc10292b912422b14325837b240a3a724a4c25d0eca12d45e28b6717925c145e58bc315ca2e7402287f10fe62eac53c892128622b140098ec715322a744f68a3d0a06394c37a84db22822e32490cb9d0f4231745bd889115322a6c54e8f0b14263b7c51e84ad259e4fcc74486fd0d5e045c608425d896a2f145e497052d221dd417e81f912420dfc21f960316ce2f2c5db804517562cfc77a8f071e0a09747904921ae0a2f245b396911172580c5e58bb7173a2d44562804507062eac59f88911e522a746ed8a3d093e394c5c692b1125e01645819733163e02ac2af90f291732f2c5a8804517563a8c44844b5896a2f12071c045241a0da421288cf0c7623146a083270072038a25acbc30ec65a445e496032e0a1dbc3f887f317962edc5728883008a2e745d58ef51bb62a6454d8a9f14963b7c48687b327622c0c0d481b5096a2c7c45c97e50c8e18ec3298b7b171a425c56248b995ca2d4419c82b71e1e380c80e816f07864ef225ac763176e3bd454f890d153a28f4022876f15ca0d8c7148309074e12d45c6863b2fca2d4415b8a0d1e862b1225ac3630612016471483a711062e7427b86a90bbe38c46b98b7b096a191c4ec97e512465f8c5a845a59bc222322bbca811902542c5e5454396a23adc58f40079672225426883a72e065bc2001cb9d124218c431b863f0c76000c0038acf13062b2455d8e89147228dc5f78a1319922b1c967889500b20e9cb4588891291001e5e286310c7618fc31b89210006169424f860b0b6215dc5c297d517f612b425880070d4e150c51c8a990dfa661c44a889102c60da41d3879d0eb21d4c4328eb08a872bbc0098631170a16c431f8a13130227b429392cf0a062c3402c84db06c65174b458309035218ac4e4969f16b612742a183dd1825001e7448a39146e284c4f68cc913ae22544488ec704ce001a2bbc5b10d5a515451c8a37146a284c4f68cc913ae320444a88911d8e3bd413387b7000e179451585d9116212ec3fa89d913c238e2003c3a70cd619a408a848b13ba16c429392cf00b25a2c5688027002627f4281857f0a65000e447869b16d665ac5b88a5f16ba2ae40018007147228dc5098cc90a4e4b3c44a8af70a4b016446b4007861e1bdc003817120e9000e5ae8a5f16d63c2c00140078dee05c45a286f50b5216bc2d1849f0aee284c29392cf15ee016402e968b06120e9c62781a9112a2a4c64089c50cd214942b9879d1c9a122c2bb8a4b12ca14cc3a189fd0e62001a2bbca2915323b1c77a8964800716945b5996b16e2297c5ae8ab90bde283c6448a131902271451b8a991eaa128433486f51c4a2254448927b0aee20641338917117225544f990a90a66000c07c45a58b4a2aecc7d8adb1f1a1e622d2c5d90bde283c50a8c89142632044f78a371532284444a889104ce1694577923517b1169671286ad0b492596356866928aa3a24c74848b0aee12dc494cc450a65248631b8baa91af0e9cb4548cd8fde4a2a460d1e100765d340f696fe84e710941b381851f4611fc13999da916f0f7c75883048e6f45ec4918ecd0e6d20965d58ac516062f0c5b385b102e21e8488e48138612074c52983068d6b1aa4359988084bb16c454d8a9d1dbe28f440d882304ba0a0c15c8e8913321ad47d0480b899a1d8c32385230a3e163c69f47eb8fea1b0468942d19e9a0f94168471baad235c463a42d19e9a074c168830a8db3131c3ac42d19e9a074c34c8cd50bfe1d6214bc02d0fba51b214ad485154d050e06a863702860a5414b87010d1a1a446249553094e4afc3024297828603549bf90f9052e125c269802b289a5b5433f429781aa050c87c937f24b6127c14a88d911ce18dc02294b30c4e116436986d7005600a401d94ed0fd6134c00681db052e21cc1b68b0305a22d4436c8bbf17ae2bb4b72905711122f4236ccb51176e0efc71785cf179a)) (q (ReplayFast.packedGroup 6 0x5d1a634c37f1fd130ce3218c5e98470b9c83c8ad3066a2aba010c2cb0041305e9248b9c891b12348a74abf858623a40c2970f09064df43834a95805a00a43514a73891e19a49238553092a41822facc0f0aaa156c91285f494cb49ec9ff8e6c94a7513c97390d4948b216c5418c8919de35f4c11911a90272ca41a08aee8bf317fc2fc881285db0bb4b8345a98b521aac37a4a3f83c20c6a505c62f125e47a43028a7b00365b2401784e918d127ee3a997690fcd27d61689424933322ac9ba808119a9265e357965093071cc4171890e91af240448d895b11fa122c91245db8232046c06544999db230cc4e4446d802e2f2c24c88f105f611b431d8e911a3a2f245a88bab21962c7c5628a972f66100c0b88f7688db126417d801711e2001c814898326a62b145a88bab0bb605c402c846d11ae2f224c1c2fb093240a400b800717962d445d58b8d17922c7c2ed8d67310a016456283a706f60c1a4a3d4971ada3fe23efcb4914e65fa22a8c8b11a3622ca259c24d15862c749688b8a8933001c5e582fb09322f1425988b1154a3324bbb8bc889672dec3f78bc918ba2e745db87b1128d12665e2800716f62f2c00b8b5105f61bc427b8bc915ca2e745db86c30d821ec477a8a9915362a4c5098edf138a397478787f712462fdc50285b309661544ba18c5d0fbd005ebe8800717960bec24c8b7b2196005c3be8bc9178a2edc17d87b118ba2e744a3c8911ae62a4c4e2881f8cd61ec44488a9319022a6450988b1116a61043fa814117ee27d43ef8553095614ca3efcddb0bea01048b940179796001c17d84992196005a24cc37511b643fc0c4824987be22dc18298ad006a559a00bd6912db22f22003cbcb0ec6005c0808249148a12641ba8fed270a0bec77987df20525cbc5538aa51ac2332440f97df1bc24c84a70808b2daa18540038b94903f40a47798bc92e5e2a9c5528d611992420c763978b16411f7e326899689330bec00b8bc9002e040424c88e7049229145e59705103e3fb41978369128e1f7c57e8a3f15fd251e5bf8b7d16ea294c5bb47dfae0a1f7c45888b31306351c0a4841305aa251c5d5806530f20f1c1e286ad173e4074a78494797421ab45d7481fa0525cbc3efcaa7154a284c6648dc10359126600b8249148a2f2cb8281010ec631e41698abf09322bf438f894715f5126658f844d958a65fc5c6424982021f7c3b18375270a11343aa875303a6132c2608c4f184600ba080c0170ec62f2c64c801b049225f424c863b05a623c46888101089a207c3aa8889141632e459c96632f0a65e43f68269152a2bd240fc8892dc9040600b824919322f2cb8282fb16062f244be8bc517862e745bd8b511d8e2a7c4868a93138a320454d8edf153226943d085d9077e2b9456282b7120a492c080951113323c2440f84050366345c4fd44999932092400b8bcb09325c1417d8abf14ca2c1c57d8afd0e3e2c146b7931a957f2e945eb8b9517a24c6c5538a132e8129965c68abf174229945aa4abf957e2d2c5a38ab716a637bc60b931a957f2dec6ef8a9915263204c379349157d126617d8249002e2f2c4448b392dca514cb71826915fa1af4a544249979609243b1801709322f2469fc5851789346e89f8ef69a231714683c4cb0a4516367e48b728933594ccd28d4a8493222464c8017089a1d8c3aa875303a6072c24c84cb05f6006c5e58b3904922f245a88d070f3665e42c685210c9a18ec81494a89a0f1fb4816449985f62f2c24c8889167209243cd87ed179240b45a84249967208ac8b382491a7a2f245a88bc5075e2b9415b8a27163d32e631d95890c453266ac98017148a1f7e44495ca802f21fc00b44359caa127c37a9049248d0eae5558a3d154e35845098e5526ba2634677985b20b50b4e3b18cb8802f005c59c91c50ec64c5a00bc87d002d02861d58bca802f1d8c43f887b17962ce4ac987df01420f9c00b8e290eae1d5424f830b060a01641ba915f11364c54436863b1de6443c7038aa7142626c42f99754802f1d8c00b84c10ea62f2c3b1887f2b26226ccb193150755005e43f87630fbe21ec0e5824f01420f9cac999bd2e065a2c1699317086a457c0d4810f17962ce427b8c9921323bcc8148e0722ba2a9c5558c811ac228f400b97e89933006c3b1863b2cee13ac7f3869f054a00ec043c0af010d005e81486f71d7e05c4c7f8ab3002e2afa634c5690a35315e96e88fc988b016c47e4c3180fe204a068c0d10cfd308ecde97029827225429292ce97ff0164b454b6f82e20d440644b618c623bf455041f78c62554c313815d03ed2cfe2e48b3e91af235c44a4b3f8d1a3bb254ac3fd1db209a45568ad1121a4382539c6bd169529961df86bd317d298e471932283ff100c0ff969694a71e84cc24a4597962f24a358bc530da161251fcb0b0e3e6612517c8e71fe128466398a1130da23c2515c3791fd128466398a2511e20dfc00d880a9243024c0478bf88313236c1ba83df08fa12140a89337031122e63d0892090ef0dbc82c48258702416237ccc89142628dc54c88910df11226b828bcb184e5c145e580451756220c102888f173a122444288cf13ba654459c8b03217a2c7c99e8a99134a35844128ac5288a4a345bd819f1719209644797051796081424489dd110a2ce499e8a9d147a233c1c08a1110ee194c5b347f18702) (ReplayFast.packedGroup 6 0xb3e5bb84531731082ec208f552455046e324807f2c62046c62740f1815a2c7c80d84f701e20f6cb188373017610fc2c6847304e23552078c0ad20522c7c80d8071017610fc27b820b1de621742c6847315062a041e682cf13ae320420d8291074a21fc0788bcb1e3a22243358e4d173d11ce8148373017610fc42e8a8315023324640847310fe163642e8a8b147a2a046af8a8313ae322477990290b1a2ed45d38b85172e2d0c2bcd21323f615e22c6ca8b147a2a04640895d116a22c4c20997b167a2ccc59884150fea1fbc481935d13fa17da239c85911d62f2c4ae88b507ea11f418ac3a7079a3e1a105c64900fe364408dc4c90c0902b658f901b09ee0614327820b1c4a16cc2a785c5015a23a42398f1b0d4e36a41b982e7087e217418a838d023621745408c81174a2e545ef8bd71ea661043f5931b22ea17da08dc85d1502320454189d71992322408d4473815a23a471285b30a9e082c3278185163e406c1b982e709ee1a3442e858d0629046e08d84728b1b0e3442e8a8119022a0c4eb8cc9191210fc2398bc902373bcc6678891023616346a98b748237333c85d8b87172254849e9811502361282239cbdf170a2e5ccb79099199d02b671285b30b8a00b4105864f030a2c7c80d807106e613dc974868d015a66cc42e83cd062902b671285b30b8a4ba42b185710d1a193c0c287290416406c0388373015a415c1d3888d18aa11cc43a879b28520c2402c8ccf141111ce35384730fda5db2504cb951cc62e0a43acfbd1062057c24140ad86e638942d985c525d21a3480d83cd015a0c1a2d9c64f189e58c410581850de22c7c80d807109ee16cc9b58a951b2116ce1b9885d1506332418a938710ea16cc5c88b951dea2e2a43acbdf17b23aec5e045b390ba2a046408a891dbe2a0c6648c891ea62dec81b887515be2e945d08b9b1db6550c9e987b11246281448b85b324e921d66af92fd011641440744315950232045418cc91912656443a8315011603a402c8a09128a4bd45ba4a09980e320481b8a09259e2cca504cf5305ba1ba48e086bd1e76248c93f8ba090eb33245ef8b8517b22d0c44a927b194a49c475d82dd0772123443a43159abe301c85692fd1665082e3278185041641e443e918f230e1bc458f901b00e213dc42e8a811902301c445831517963d4cca79238815b0164056431590ba2a046408a891dbe2a0c6648c89062a2d045a18b3115aa2cbc59e93d3206e3b6c4818bf7141216ccaa19084862b301c64089bf0cc20dcc16e8bcb215a470420694651802022c67e928f01d22474019992300f6256c4c7890f005e0664129919707360e8c08a91a884170dcc36686d1007642f43278185273e00443539187163e406c0388bcb10ba2a0464086e9116a082c1e688871ffd082e1fa885d1512336c445847b16622b5459782a7017e0c5410550bd8c9e06142e58abf26d542ee42f8a8319123b6c84c50afa5f2105a84cd1dd2a41421693b8c0e9c4b193c71250798b8a19f439150758c9e06141b98305060e074c0e597291b2212f427485c5093a158c391481f8bb21ec46b98891152632044e28e4d103d028e97c80a29b5301fcb1883db2ac935b646a81851ada36a2830c4531b1d406e80d8341163d416e24282753365415e327818511d24dacae88abf08fe40b436d967902be1bba824ca9533653e3e0c283730e4a3e3c97486d30b8a00ec6279810a05b172cae88abf22a538960c2807106e6238471288b6a03701c45724ffb830a4caa7eac1d30bf21d627e4d73b007509ce46a829904e53ee67488363197a512a7d1c367084a435273dc6e11cf53e8636995a49b2f0dac6cb4f8f8dae60927c6c3711d421d840e883dd188517d61d38ea08793224444a86690cd6099c2aa811526d1046e36086c310ba2a0c6648891112a099c5408c8113ae2fdc1e483c31f6e046a1e4c9570bb2275c64485f48237099c2ec8d7d1cee156c08d8c0f07923e2c36186c117ed3e2e335839111690c4e6af9115012e320481b88b530820c4c86c4f87912a2d027c0c9d709413dde0428bc69eb71db49cb49cb99de025c4e54f439dea12ca79dd32917293c2e7858b269e435234448455185f61542785d46f16393c1e58198cd16cd3bde3e98ca11215047e150811e9d9f1a34338480991aa202261fc645187d3a8e1688607099e42dc1854e9d85963a72750c1d106091f1e9fd87c70fb2328274ec37d29ad1b261be86c89ce3166c8f042c786be0b1a72ec5711d9e502a71cc7dd33b134e63b08d389c6323542128d8d23ad38b603f943f039a5592712c3e126d538761ef96548e1343c44c391c885330d743848d170db60614ae1418b803e192c12e807311b634720a9c64b21e63a840a9818a821338a4b458d3d19be06840f897df2daa0a641d2888b0242042270cc4bf0c01381e46380068573406c42d428185020ae2701d2d50ded37761b9970e9bb70b140174d09805e259c6844dcb91b221ba6e0c7530eaa133c0e281cf22ee00ba6d5ca4715261d0c44981a9074e58426d3c38300fe437c9ce8beb0c0a666c8e64d858eca543a6c1d45b266935ee320936a9ae3007416048278b863f4c4268fd526fa209a2c9c1310b261c9a6b6d9df0db535ae46886d50c5a4dcc6d586232222180268dc761272d345e212973b118a201c8d24cb98b623ee264cd4391102)))) (q (q (q (ReplayFast.packedGroup 6 0x21c431d877481b72d3c9d88b52819f1db428c40ad86260dcc05680cf04b2389480d80db079a04fc135870120ea22240f9426dae8e3aa2135c0cf1c4a02b41b9825901b60f3409f88d5030a56e431e901b00e209b42e292db0e46217435386d315062a0401d8c8108360af423d8ba717be2fec13599dc84db033c71280ad06e6096406d901b270e09b215ec6a705232224b974259830a18f4816936a81b702b4067860b163e406c05d80db189e04fc46a8258827f38940c2863d2b7201c41b990491f1d036e80d8b1f015a033c0c285c518ca0c52067d01b01b65a34067410791a6677a067c373060a04fc01680db015a406c0388373019e075c265829109d2127462a853d020e2172067c0ad2b72036c189860b163e406c1b980bb001a072c0d181a1057a53dc06784eb08d20964375841d02b20e92067c6a70c7a11a442e8a811902189c06680cf091e51da234ccfb1ef209b215ec1a3039602b406d863d20360af431191d509d6220401d973b03e50af609f802b062602b431e860b163e406c05d86252902188c0aa84eb04b200ec20d83a484db5f6c42e41f397925a44754413f84da02b431e8627057a02b4189813f03e618f405486eb2046033ca7b42bd84da02b431e862284db02b4189813f03e6036c31e8b1f20360dcc42c84e909d609b415e817f005e1894066972b038e0c3215ec8590c160dcc05d82590c4a02a401d841b08fe11ec16188ea84db0dcc375862102f2057c074847f08f601ec8ec88ea83e70dcc0f98cfb084e11a40bf802f057a09b2234ccfb084e1b8431e95b900e20dcc23f847b11a60af42e8802f00f603a418686210a320b3c9c284c108e50b3ea0c81d683e718f4adc83730c464754c86862509d65cac01d93852e76135c2e88523019e0c1a09fc0ad0c7a01c41b988590aee05fc0bc802f03e60b3c311813f09d63f22167c17f005e0dcc67d82bd084e09b645e847c83e705e418980db015a18f480d807106e6216442e8a81190207cc5e588eb027e1a9c37588b509d60fd4167827108f904fe09f85091f621dca0f9c179015a182c58f901b06e602ec16481f308fa09b401d841b04b109b631e84eb027e0b3c13c975e83e70b243af901b015a56e442e8a8119022a0c189817902fe18f458f807106e602ec41a8469105a07cc09f86a70dd6165c167826d0f36580c2c485791671162616e86e917f627fa167c2cf061915e61d281550c4d07ce416860b09d6096401d955d047e07cc152457781b602b431e837310b215dc27484eb0a1e11cc07680ef015201ec01d802f057a071c23d84850536109c41a88ea8aef036c056863d203621745408c810c460dcc353848f19f6109c45e847e891f123c2bb83f5212515de23f884108f5123e42c8bcb11d6417445a4473ae525cac07443139116220c056860b163e406c18943158c160c4e05d825990ba2a0c5408c81180e2f2c59c82dd18021ba4206804724721624025c0012291011e4df82dd18021ba420690ad238248e42c491490066012c023898f13fe3d741d18259232d0b3e0668626827f18f431480f1819a0c1a06dc87d07be02b431e95b906e621e407888df13520c1c6c887d90b8e22ac2b680db30721c1c999811982be520206dc63d02f2036c066851b0c4a13ac37540f190f22c7c80d887f10f621742bb9705179502b6056887920362c7c056811b110601c41b980bb05ce10fc27b80f110be04fc4428315059e0fd4213842900762ce42ba881710be2a2c51e8a811abe301c77984f705ba409c18c8bab171a47ec04b88ff1246281418980230232380a189c9231266217c5458a3d245201a437b8e770b190b3e21f80bb11060c541d388d3102e2a2c51e8a8308fe11f40b18179058600ec40388c50d4e2ce418986f7059d0a46b948306827f217c5418883087e3c7409f954484d70a44135413f95063324779838d05ba0c54239813f112249c41dc87b70af2123c2c6cb750d522dda239c38d062a0b745458a3d1502357c5418cc91de60c4c448927107721edc239857996e6123e01389df091d11ce30a87b7004e41344ef848f16ed0c565418cc91f0e225409f8313951628f45408d5f1506275c6448ef3174a2e545c18579176503c6441811b1de601c41b984f7030a193c46a8d6d01e221741898a8315020e9c6278cc913ae357c2e28f8729a60b7435389ff112a2e945ca8b830cd6329407b8a728627220ccd98eb120b611fc54a829b0db61c92078c3cd1e7102b607880ad31120f6cb1840ad815a2c7c80d807106e602ec27b8bcb08e6217c5458a3d15022a0c6648d05087e163418982dd062a217c5418c89300a0c4e42f8a81180e32045418cc9191248e48e0831317122ecc81b8edb112a2244aa195da8627217c5408c81180e470491c8a8b147a2a0c8a18923124e2fdc4ec894306262b745ca8ea9091e17748b6809d147d123e64485ef236212342ad84b68627217c5408c81180e470491c8a8b147a450c49189d91506322472086170bae3954359848f23ce0c4c25b458d99022dcc5bb8b832fee1acc105447390fa03c60568b1f203603c408d8bcb102e40a405d843f08e6237c42f895d15022a2c6408a3d116a0fd443f983922122cd2239cef32052217c5418a81151634144eb8c81147a22d4c20841508e62e945ca8b83176612844db955b0c1e044c91444738416) (ReplayFast.packedGroup 6 0x1934b0298c50ec6366c5a84c2991b21934438832f318a1dbc3b1887d010a43dcb8c887b1851198e61c890f0cc62332614cb1f176e2b945e28b0317860b540db8ed7204a294462e89ab1852472a87bc0450c9a63143b787631796021443f887b22be6252871caa917862d4476f9893176d438650e8d6119122a9c72a85f109564dea35acaa70d6a2aaa86ccaa513ae2a9c50985f1022619aa85ed17b30822fda85dc7f703c63a125b0c63111ca2d840fb886ca1674554beb5099a3261d12741ce8321593dae3238f6aa127166c194908582be349283cd02f1985162e509858a9917322c2f950758c6265d41b1956f1aaa131c7d848418ec62f9430d8c69108133e63298ff481c7038c4408425119e011467c5073834207c25b7c01316dd41768ad836319be32f490f8f94a0af2204b485055805e313c0978306a09323947f8cff1238940b628b8608a0570ebcaa25023a9c25b5280dc6b30d523ffe07e8bca9f9f3f3cb06409f802664fc82a809e9f9f2eac4418b9d0d522e3267cd35306d265449c9908b064a0c9cadd8cf89ecf10a4b9a4a1b869e2b12352cc8d175516ee2768f66844f01f4113427197822f4c9b28bd8844f0df450d40eb80320dac075803b03da089c01784c90a4615a430040a7814e1a92075c01906d616ec0179471097e089c0f5935101d5089e1128271044d16ee26485bb0a453c261b58fce84c30f041308fc2983b0d447348fc91e1249841e08c0f051a30727e4d86711253e3e1b188e31aae1e34a254f878f620adc9704f5d8fea2fda292c52511291ad65098d610d693cee44084889a47348c9bf4d838706416240cc63126fe29ec35047e7946e206228fc3751fda1d94c01801d1b050436bb487530a4604346df87e6821b1d4c291851f0f9e490a070c10d03a228ac149801d01c250f279cd46b0c7e1f0400f81531c450a4e0e8876506f208941148293268638a48f5428f82e23a9a080c20d010a0404168923e833700e401a80a4832f065c0cd828e9e3b438ca774dc79b8e133cb744297a2ce4b943cd41178056133c14b944d0c0d032606380c91246045ccaf4f1ba42649040b64ef99942675a73bd4a11215027e0b8835116de027c0654e63846a08c4069498986fe2622730c8cb337138fe5e28bab173a2f0c35487a11211389694089d09c07537c0a8814f064d374e5e48bab158a2b94b428b5092531a9c33c90288977122c2a98929097512d604283631c3a236c0c4821b09692d2e46d908e936702544d88d611c7e4bf45a542ff812a22b464b832f06fe548c4d989511326031c730801305fd348e6918c4a82f7022c0bd86a72619348e691867e9b531ba487b90ac848b166ca774077807610ac90d8d9900ee04b412283a49b3313bc22c4d8986c6074c9c44d6d82be52ba6abc64311c634726aad69f2641354eb6497df29c1342e685867e83ef15b496181f6944f0ebc5134c15982a3276325837b186102e61bd90590992145c05c4a6d94da389a1c9d8cd0c8e02141c9942c97f71bac64e48a980fe3d344548bfa99b300b48b04c45838654625fdc3772b552f7e0cf8083197e236c1c24ba797162d2456e8531171d24262d889091c4d17de2fb8af4974b0c0c30345f795e217dc57d496196720ff491989609747343c4558f4d059238425d0c07f06ee53ca4e5c4cf13952e7ec68837f144a00747f8945b2c112e665628b9d1b322c7a5c3d60916eb1d84599c35f2a1d2326464965696334df4303475b8ef21d6a57ec0812f8a00ba1f4c3e90eb12b7e3af91bc94e708d411b8920947f09e400681d69413192430444bb8aa612ea462c489118927c601c836523c2355a4e5c7d50eb5263e0d983c52659250ebd98bca9207191c0a3cbab028e2e32462d961179d203e055880f19f522f64698425118921d63d787ad122d040e5d88b9302061aa44418ba28ee740ac57597c916491ad651e843489c3025435a8b9909c22d2a20ac5df012a13843b992f2862317ac323864b15722b041888a1d1ac2332451c8aa7112a306cca2431185aa10542ef9203252a4bcc8fd8311154a2aac6648a3d1f6e306c86891288623025c16a8d2d3082082c1888927134a24dc47e81931df20be41e3806a841728e410544158bbe4e8c4ff896d082a287451b8aa5251a082a248c9d719923b1c44888950cd619a43dc87b7022a12442bf90729083284400343bd877a637241acafb0bbe2bf23b9cd610ee51b3ea178bb688f30ccc0fc8b9d17962dec5c68e5f158a06141c08651065a3bcc4e58479141e28646af89c513564bf47d78669011661f40768059003e0be427b81ab209511e60fc90b307022f245bd8bcb065a2e744738ef3259e17bc02c849f13e211e400f94a50d9e20b65e2881f176d1dce5148a99154e19ac33486e91b111c06201809527aa622c57e45438a862eda35ad695311518a6244860e8c435a545a88ae5173a4ab497a4617988a246a307cb8d173a673c56245f79ace2ac22eec33f15c91746640960b2f6516ce5a686b51691165e7448bc48b1b1d742c4c7e319c515e657d8add16922e5466c8b168a872c0c5728543179115de327938089af0ca489b8324891f177ccf0446992ce6524a7543138626180220dc9670c82652a18ac96721f10c4ea1384d2857b318469e8e21226d09ae6308d3d086202da0f9cb19163a374c589413f90de)) (q (ReplayFast.packedGroup 6 0x2f2c3568b39200e1ba45918b1d212e2c5a1d0c5eb154e2a946b08cc91e86420a1c7cb9d30962eac5e5838f0d5a2ac457893ab15e90e3e5d58bcb173a1ab4c25876f190e18ec1c78ab7162210545a4438f8bd64faa17fcbab179617acaaa82ff102e3dcc10c838f05f62e7435683a115662bc40b883790bea3a9a1d0d5550d5a4fb45528aab199228f444a8e69074e61ac558438f9ee62f2c2f58ab716222bd417d82ab09c22d2210cc73917562f2c2f58219173a1764356838f156e1bec5888065141e284c16a99811902271454c987711621dfc1e4438f85ce377c7bd97fe866b0b9c5e58bab1f9e0cd217fd555111e2f2c5d582ff11e20b4c7c88fcf0bee0cd6cc68ddf249a5ffc54992c715790bfeaaa876f09ee2eac5e5888f0bd610fc420863b1f9e0bec77982ff27960cd47be976e85ff2f2c17f8bc4866b2ac457d8af127ae287496842ff8e720bfc5598b1707564f5c3f38e3285ff1ce417f806500ce2af41d593d71c663ed4c208a370fea479217fc2ff157a175c7b28e4685ff0b5419a903f30f228e45538f55078a610480f42e391ca447a15ad70917390ace17d8b9c85534f245ce4235877242a2118c5d90d5a2b145b38ae50b623a240098a39146e27b4248850283d30dd4437945d2e060c140f4874f1d62074ccde96d5315a403c01780372602174c3a6857283d34e2c01499b4833b2bfc5838ab115ee2be458084b91e5905965e4808511b233c46cd8231087e64040ce82ff02ca1a3c32186010c06077e9578567208505965b38b03008a2f2c59c83fd1b362364042887b091221f45ce81651a3a0d8c31b81df1c925174990944b011606a4c45997109322b720efc8d910f6347431b9653008a02142448bcb07fa5d3c55381df16f22df45b9853111ee2b6a0efc8d91a3a18dc43d8a4b03be2e2c95b8b8e83bf2364b298d1d010a67520b2c04511b221ec0428489179610fc6cd816510e218dc2a88aa7136210fc8334165808a21ec43e8b9d010a12245e58b3907fa10fc6cd832f06f208d45908b1515662b4c2ec82b70a62004c4c88ed903d22aa455687a50f463b7c486891f181e208422a89730932336c2d38165037e077c5fb423586f2011443d887d010a12245e58b3907fa10fc6cd82dd18022a9c5258235055226cc1d08ba685532b1c55d92b7158508d60228bcb065e2ce4042887b091230045538aa91dbe2a944eb89bf07fa0b74742837910fa2e7421f8d9b046a25b40cc82b5158e2abc87681e905660aa215ac87b178601145e5832f1672021443d848918022a9c4d88e2b011a21f45ce8aa505ba43b411a896d0e6a23e45548edf13ae26fc21f9219056a0aa691682e2846b21f462e419db20208c45e48cf1010a0e3c5e28045179621f459c83a905ae0ff421f8d9b11b21bc404283b309ea3bcc812887b1b9612241978ed9055209a45538aa5155a5af44d289b1137e2434baa85290736114455c8ac7157a08d40ce91a289eb01145e58b39010a083413443b3808a2f2c0428d45138d0e3e118990116720ea416b804517960ff45e48cf11b36236404282ff071e21f40a1868f0c862e7443d860110e2180c24f832f00b20ecc17b89a71342309464092f52bc90ece5e58b39087e0934288929106da2b8a1c7cbb7167201145e5808510f6122443e8b9d2c060b5c76c82a9154e2a944b68a550bb2199c4668b7c85ff38145e44231979221fc5e48cf116a20e3c46c863710e20dfc1978b3904620bfca3186771b3621f45ce887b010a0ecc62e8b7b163e12240228bcb081a2c0c27a84db0c6e01145e58ac500ca2d9c57280131916128c25684fb0116023431286a711762a9c86c89a5235e59ca27dc319135a031a27ac637008a2f2ca5986270d4e022c76588ba8767366c3478d22871f2f2443e8b9d071e0e462ef8b8c871f2f2459c838f008a21f45ce808510f612245e58b8d0d7a2c7c20688bb154e01145e5887d173a1af46cd8d6114050e3e5e48cf116722d4411882ff008a21f443d8d9b11b202141b48c790afa2edc5178b8d173a12245e58b7b160642d45728ac505ae0d2c35e838f11762aac27a808f25510e3e03286bd07ea103c208832701164bf48ab84fb143a004c1d883b3071e0e4457380d30f2d13d60328aa721b2284c4d28d6119c22b94256896285ff2edc1ba919f11b2021451788b70e2a060c66a99d8846308c44a4887d23423bccc0d919f07be0dd439c887b010a675439c8b5f22662fcc5b942318e72011443e8b9d10f62f2c59c8d9b11b2021411881430d1e190c2be860110e219dc301849f065e0dfc02c896509ea2ac441a8afb05fe2bc227ac085091221f427a85df0d7a16f43968b2105fe2b1a2dec7391dc252c4206988c89eb2e3c5c88add036e410476b423196722dec43e8b9d10f6366c04285d904622ac45638ac91e820b5caec423196ce21f45ce85d90e72021443d84890962580c118806509e90e863ba97c28463176439c8b0522fa58bc2de8ff313aa291c172806304610b8e3ce8b3901e60b8c3c4866e85c7011459c88d907420e8c1d3915f1ec638a2118cc39121e1e3c3c882e30a5e14ac1188c08a04b35145e54d9b91b21944022808522fe1e345e5887f29b133c65e4864d318a1dbc5728bc9010a2f1443d8c2917861934b028cf1318a1d8c0228bcb1b361fbc580971d15e9366e0228bcb0fde) (ReplayFast.packedGroup 6 0x2ac48c08cef304646ba08ac11522f23a9a08ac2d70bb2377c1df947f27922a645498d43155e2ae402f8a13138a06cc0d592971fb217ba001c003022a0c3c5d58bcb0bd6059c21f8a5d1ee60bec5ce85d90d5a06b48e28b3901462a4c1c741ad97562f2c2f58003022a059cc6082fb173a1ab42ec87691ee6239452e836928c21bdc0b195c3035a41cc69e83f5116a2a9c55290d9142633244eb981f0bde224444a866930fe154c39d826705fd06b62f58003022a0bec7b988e506d238a41848fb9074e016444a961f1531059e0018817022a2f2c5d581ad327a2e7435694a91672059c14b82e70d5a075445a984122f60e8451b86f7228611144938895126e08c21d0ccc9071d0a5e2ec875d27960b9c35694a9167222d4c20917b07ea0a5c1d38895153a08c451e89332286248a14bd86b021108c62ec8a9915262a7450989c5147a17c43358e6926b6010403441d5954a2aac51e83a082cf2c0c5d58bcb035a64f45ce86ad2952059a0d6c5eb0566000c40b8bab1796176435681ad071a075464089c5116a22c47d986690cd60e64487878b294d075608a8a0f152622547e583a703a906b65d58bcb0d5a176408a830f0146283c5498895074e06b457a81d586c630aa0d6cbab17962a4c44885eb112a099c51a8a0f0d5a17640018817022a149c37d8fb706de3e0c5a2929708a61bdc55292ef209d028e64089c5116a028c45841678d5a17646ef83bf152662fc64089c5308245ec334866b0b062fdc4ab81132791028ec2086690cd605042c18416800704545d58bcb0bd6000c7e781d505f6028c39c8167154e2a941188a1319922f14763829728d622240d64167975604540018fcf03aa028c2f582fb1de62f2cb978b03075a2a6454e8a13147a2f147448b6728d6059a051c5eb05f63bcc5ce8bcb061e2c0c5c69671066a13dc1d59841075a2a645498a131ac226dc29380a2875b3b0c4448b3887572f2c5528cc9178a3bd41d54297955628f47448b5f07562bda118c5eb00060bec77981d5167247143b293ca83ab04540018fcf17562f2c44785eb03aa11b414b823117890a5e2f582fb022a2a9c552961f19921492118d62b07ea337c5b38b8d0116610c74441d5822a0d8c6c285eb05f62e740018fcf17562e34b38984b158a49b45d58b8d0bd60bec7798b9d1f9e04545e5962b07ea337c045917121c22eda001c11517562f2c2f581d506c60bec5ce86ad00063db4b3896bd0a3e0382001c2fb06c6223c2368003003e352c68e877511e2279ca2e944b03a61d343a785a503cf0d8c6aa97df111216ec8f086eb1a7a188c8fe829683ab079c54c8a1303aa04542f582fb173a17640b3888f0461079e0ea8115111e079c118d15b11e24bb4b2e41e7979617ac0f3800731c62224c1041e78bd60bec5ce8bab179608c41d68b6a83ab04545d5836d1eda07540f38b67075b2eac5e585eb05f62e7435685d9178a3a241d68a3883cf2f1431f8ef52e2e2eda0eacbcb0bd62a7451e8bc505f62d9c8658e88822b17ac1598bab179607545528cc911221ab42ec89d70cd2155444a82670cd604545558a3d03ce1ce420a84770916009c4ef8597096d11de0ea8aa71426487220ac1d5154e284c55285d903ce17bc3ae8cc91b0d07565d58bcb0d5a17640f385eb082a11dcbd9944905c60e040ea447797965cbc444976e8227010408980f8882b2f2c35685d9141e284c4e28a99112222541e2c2670cd604543348555116a22c4c2081410b0630420f3c1e7327a2e7458f8bab17961ab42ec83c5154e2a945558a131992275c51e889131c62254334866b0aaa1df408a826704320bfa1e2cbab17961ab43748b39078a284c54c838e878b13c45b3433589123aacc7142ff96ca3a249b442199e5a2d9a0f3cbab179617ac17d8b9d0d5a079cbfc81e717562f2c2f582fb173a1ab459c97b504320e3a0f3c2190bd60bec5d582ff066a1da45ce8c6d24a6471459c838f0bd617640f3438f9112638a10cc21917560bfc19a8769102e2f2c2f582fb173a1ab42ec888f0d360e3c21f884118da239482482e3078a2a9c55290d914263324ae085f1112222542ad95210793019422943c58d5a176445887ed24d60b2423b846b18aa00bc1e2879d112266045498059138a3a6c09943c5b08a21121c7c21917560bfc19a8817179617ac17d8b9d0d5a0e3cbd985eb154e2a945558d61147a5fa41d0c6f702e2114a1c7c3350ed22f2c2f582fb173a1ab444786532b2615e435a97b284332eac17f83350ed22f2c2f582fb173a1ab4447863b071e210410c94fd2f662a946648f6111290866447863b071e210417f8bab066a205c10c8bcb0bd60bec5ce86ad07420ece6e98b3887431ab41c697b3154a33244488895158a2aac51e8aa71426176486c85ef1cd2156ca90438f97560bfc1c7863b066a2f2c2f582fb173a1ab44478b1f0c36374c5a88b3927e22224ba3438f866a1da4447925329fa150a19acbcb0bd60bec5ce86ad000e20b217fc3a117562f2c2f582fb173a1ab42ec838f05fe1dbc19a843f163e2e3416a8e5f1eca2b145db865321c246c451b8434866b0e841c7984b06690e862f582fb173a0e3c1d08aa71426149cc258ac487432eac5e585eb05f62e74356876f2f660dfc746438f8bd60becc2582ff0ede2eac5e58b9d0d5a0e3c7b9837f1d1a0e8445897051112))) (q (q (ReplayFast.packedGroup 6 0x17c26e8d43146e43448d740e38bb218446ef83bf09222a640888a1d146e284c0cb409f96062b140268fcf0006220c5ce85d930c6149a026c003175617ac04f8fcf009a03c432b80e302ce04fc02681370006232c04f80f10bd6195c0718885292d04fe026813710d203c404f85eb027e51740ce8895074e0c1cc3593212fbe408a0cec04d0006027c07885eb0cae038c7e78bab02cf2a6454e8a3d0dee3afc7898ac4827f0134001809f01e217ac32b80e302cd04de09f813682cf059c4428fca82cf17aca44413f86c60cbc00180f10bd6220c44288be826f000c04f80f10bd6013432b80e3272621bc3b18769033a04fa078c04d0ca62d9c04f8fcf00062eac0b380f1022a04dc5db41159d4a3a22078c09f1f9e000c4418bab0bd60e9c07888cb119e2f147448a392c3e0164b45811481e3059c04f8fcf0006220c5ce85d9175603c45e28e89147228dc6b08491320903c61d3836f102e221459c83b5075e04dc5a78b01084a34d4078847e82cf027c7e7800311062e742ec87391e5a283c50989c5153219ac4428b39112a0e54547890e81c7233c9c980e2826f0dbc5e288cb223d04462ec88951d4e2a645498a9d1426271451e85f10bde19a433585a931d23a24020848b026e12dc83789d912aa27cc49181130a661fcc1198c3a809b0134001920d022104564429784822340ac5a840db91021342026c0db0006027c9068fcf11062e742ec8bab0bd6225454c8a93153a284c6b089c5147a19ac5e28e8902220454487804d035a059c1b18a212c3e2d1475380591cd2058ca5d8ab8835b1ce47e7800311062e745d5852705b206b472a898d31d241ba08ac1110e72036c001809f11062e7444a8a9d147a2eac7e78bc51d122a646b08a13022a059c2938197035b2af4a358b5e832f491c82f8e5082cf2bec57b8763086904565d5809f1f9e036c44a8a9d147a2f1474490b51a95044606d8003178a2a3c0018883173a027c7e785d91756483444a8a93121e04542ec889515262714335804d0cd22a7451e8a9914262a6c75385f10bde16a4c748111026e122c5a88231269e24cc4aa89f3124623d408985330fe60fe40cb41158006220c5ce809f1f9e17645d580db241a225454989c50cd619a454e8a3d1532358450982e7178a3a240d59119167210b408a816683572e349238e51235a125482f4167864e022c44a8a991ac24bcc5c6411586de0db409f40dbada6000c442809f0006232c68e978516723f3c4418b9d175617ac44791231e22418c4be8769022a1b9204fc30f0006220c5ce8bab0c1606b404f920d01b6448c4658f11110a1da468e81671671036e001809f241a06b40d585eb01b6626409f8363033b512c0d4829716a104fe5a8897d0006220c5ce85d9175604fc54c8a9b153a2a7c5098edf147a24345e2819d077e4becb5386e7155d06765588ad1160205c415b87b1208a1bf460e881c827f224444a8ddf31e2591206dc003013e48340d681ab11062e742ec85eb03aa036c09f819d283a306209fc36d10e6000c4418b9d0bb240ac44a8a99142617c402c9519188a08446308d3d2d3e3c9421784ed24e5036e001809f241a06b40d587751a9604fa04fc1ad0356000c2f5863b013e232c467886901b604fca2581a903aa0a5e8158881113107565aa8b4f1e1a2d1209fc00311062e742f5813f033a2bd209fc00311062e742ec85eb18320754c5b8a190f622434b2296a681b7000c04f88691196233c0d6863b003a2194bf581ab11062e742ec85eb111e036c216842f0862525cab98a99153a0c8c5098a3d1a5230642f8998900b23c9c02b40db813e21a400188cf119618ec0d681ab11062e745d585eb111e0c9c440974731c612240ea86f915322a744838b033322292c51e93bb03522b14778913b16c9027e31d81ad0356000c04f80db32a210943ba93b51b7a02cc1098c3730f63b1206dc1ab035a18ec00188812e8e027c0ea84892c0622144418b9d0bb22eac44786f9107266442f898e306c6016454c813f2a32292cc0381a9052d027e0018885167218ec0d6860b061e220c5ce8bab2246027c37086e30c3a230caab8cdf02cd027e0019123110a2ce431d81ad0356182c1878883173a2eac04f973b085e41740b3409f835618ec001912311025d1cb018885167206b4305830f11062e745d582ff0aea201c45e816706c63ee40d498e328c22a6454f8a4b129a243406d8743132e2b0c5b2809f15c5059e4be816685ff3c9401d9309016607c4315800d09dd0a5e3a18b6483ab000c4418b9d0bb217acc398c18835b000c31f8fe101560dbc2f5915b035a388c2af90f0835b000c8ad88cb178a18fc7f081ab3096220400188cb0912638cba38a9b1dbe5baa0d5c0030356324c79c41ab8356000c4418b9d035a07543b18fed32a20d8c5aa8ab715ea22042938b5314262a6476341d5800622040d584892dcd06b60d580030bd610fc0d6832f1fda0a5cc09944b2056075214bc5eb035a0cbc7f6843f0356000c4418216835b06b421f81ab000617acc098363289640ac7f681d58352225454c8981027906b600188850006220c2f588be8357182c187800311062e745d59123119639843ae8a5d1e5621bc8ad832f110a2ce40b3c5eb1c12313444786e52f0a17647e58a99153a2a7c509894d147a243408a85ef252e265c35584a3013e) (ReplayFast.packedGroup 6 0x2f140348fcb1d8e2224339406980060114326800518be17ac003984b111e2104c4c804d16062a644d28b51163e2b141df944480bf198402f8af515f62ac43808af080bf017c55e8ab71566100c950405f80ca017c6ef9733153261bc58b405f9692397c58840058006193402285eb111e0bec0028a63009a017c237806916065fb4071c003008a2e745e58bc501c62a6444887b117162c7472f8ac281c726946b084b3103e1af455e8add162e06dcb3940698006017c473864d20d5017e44785eb00060114326800514c6013402f8bc51e422a645098b032a0258045c6405f8006011444785eb14c61934026805f1605013667f846c800b000ca83888f0bd6000c002864d009a11bc5818b511bbe0efc54c89a500d1036e16a8403233501a6c4c984f0f062c7a026c88f0bd6000c0028b03009a518c02fcb51178a173c5db404d911e17ac001800516062c7c5e28ae5176e150c77a81b711ce2a647ce89a52ce62b12002c64d008a33fca83846c8007038c5e2800311022f0c0718489000a56c45d5400581e2017c001863b2fca2d4402f800301e218ecbf28cff175601340028895153e24340349593152e2b140b893bc80d32eac001800500be03c431d97e500d233fc0268bb7112a2a6c76f80db0de603d4086cb1f06722b9207ad1911129036e3d898d2800b017c0348bab0006220c5ce86af0d5617641d383c30782001477a8a9915362a7c5098edf121a1ec42f8904500b2245c9a783071246208c40e832f0de60a3422a400580be03c431d83a70006038c4418b9d0bb2223c00280db0be217bc02c849f060e0dec9c18ac30ec6043206dc00507820f0c02f800301e218ecbf28cff09ee2eac4418b9d00d21abc355804d142a28645098cdb121a2a6493d89171246036c2248bb72b262acc55788ff14c9036e06d837b0271036e5598a97055d00161d78b3907820f0c02f800301e218ecbf2806919fe2eac4418b9d0d5e038c02680bb02e22a5c0028a191912284c4868a3715321bf4448901d055e2224b7c400581e218ec02f8cff00065f9402680bb152e006c5d5817107820f0c1d784f711062e7403486af0d5617642f885ef00ba127c0028a2d13ae243451b86fd0b46407489382af0ec62c72002c5d9000a2a6c54e8a59147a1bf42d78901026e4ea2002c5d924f63b1c480891711ae256c4f980050a664892034c11116722eac07880e300be0b9c0018883173a176408a80bb1926036c74486f50b5216bc09f88911ae62a6454d8a931496284c52c89c50be217bc3359213091603dc07a8069026e24cc49c919311ea24040d78742827f2eac37a85af1d12017c1bd800301e2324c1738883173a1ec43dc8139168a3374118935b211904e68858bb6822b2eac07880e300be000c441888f0bd61a6c09c88cf11025f94244863b16ce045448483a70f3a5d1c83f81e882732ce45d580e300be0b9c0018883173a176406d8e890dea16a42d795f715322a6c5498a1314b227142f786690cd6484c24580f701ea04dc3d8813f09121df4299813913f904fe2ec8a93138a19ac07b86691532284c2f7848b242604fc88d89170e6227cc8348532827f176454989c50cd22a6450985ef09160edc09c89fd0a66373ca964139927a08c45a84137891612dc83789d913be27cc49180270a661fcc11687b918e1036e51b8cc901b503c609b8139009a04440784137827e04e45d5800311062e7402f80e31f9e04442ec837b0ca6442ca4b8b8d15322a745098d61147a04da09fc1391756038c7e78111178a2ce45b38b51075e045209ccb8d00be000cbf281390ca6220c0718881091238fc5b3413980be000cbf289dd1756220c5ce80e3178a17ac32b8763171a2b1484b8bb6826f4bcc2f886f7011601640b180e88223221400140e38006221402f80031196038c795876913ba60ac02680f19672422454c95b481c7000c465805f0bd6038c0788d190eba5142078c00301c6220c5db8b67149a10ca071c0031102000c4428b39009a220c5ce85d901c6580cba394a303e5038e00188851672232c02f8e9130d201345d59449152e2b14a9892d716a1027e557916f15ad017e581809f00be01340018883173a22b45d58b1f01c60b545a88ddf077e0cc4b99906515362a7454f8d4300ce2b1476f8a3d121a06a431f8d192e2e2f1457293bd120a0adc0d9816907fe4074078876311021d542448d6881e32d4457282b716ce649445c85a91001038e04f805f009a000c4418b9d192626245628c2323f2551204fcb03009a000c54791310006220c5ce85d912da2a644428c991671017e0018883173a2eac7e7805f013e2e3458185d92eee2a645498a9d142635844e28a3d0be2395467792f30cd219ac74486f7131a038c09c896d223224fc08940e3a48e33bc24a8196813f038c04f8bc500be01340018883173a2c0c07885d9163e2edc16a84b12556220470740f196ce494c5a840e3971a2c0c5d58fcf0006220c5ce85d91bbe0efc154861115322a4c54e8ea7142635844e28a3d02d23954334866b1ca23cccc74857f035616d488c8a0512aa044a02fcb8d0e72027c7e7800311062e742ec8bab1606017c0718b5130da2d9c7448a39146e3584248924680bf013458f82d5175602ec0018883173a2f14465982b0eba60bc5b387f110de2b945a8832f279218441df936108a6)) (q (ReplayFast.packedGroup 6 0x1403480e1289606a44bf813c816f01346448cc91825026e5a88069178a000c02285eb009a001403480e1179616144448b3919ba0ebc98f4069809a17ac00180451796238c17d8b9d0bb201a462f94490eba18dcb2993cb01b501a62f5804d00060bec5ce85d911c61e3479a8005008a2f2c05b80f119760dd478191a1022201a43ce9747013628a454c8aa7112a0e9c08e8307026a075c7f58b390b563e2a08ec02d059247c408e83f51dc65a1a09ac3a711c601145e588892cfa2ce40c1812f1f161214353884322a10446471878d1e6a04d47c740f1816e000c02688e30f1a3cd42f580f10c6e04447c78363026b41cc63082bd1f2904460018045009a18dc2f582fb173a238c3c68005022104560168f4481e302dc002804d0006238c68e81150b8600ec09a8137149604e407888892c0658dc5db40f1800601145e5804d11c6347408a80b70b8600ec09a85a301e204e44488cc910e20cbc59c915f163e0b748b241398bd60bec5ce85d9111e5d1c4448b3902722a9466488952c6a642c7a34139800601148af8bcb19fa5aec59c804d0006238c79a813905060a1c5728b51144e2c7a09cd7470efa205c6e84137911e2a64c7188892f5503c60268003008a17ac17d8b9d11c61e340028bcb00d2026c0788aa7065a610208ac0b7009a000c02288e31a3a17ac17d8b9d0f1a00145e58115149e01a404d8a99111257da08ac1150dae1e1a08ac03b0da64d5a05bc04d0006238c2f582fb173a1e340228bcb006a02dc3f68fbd31c62a4c64088b126921a9c5c686371cca46844179356816f00d401c85eb009a000c17d8b9d11c61e3479a8005008a2f2c08a83751e064684161811d10961e740348f8f293202dccb9411d8e3a1724bfd4115806a00e4026800311c61e3400281150c6e347408e86a7296632c4312411d800601145e597b3154a3324c7188890ac22ce208ac0350072000c02688e30f1a3cd42f5811506c6627405b8f94822b0014001804d11c61e342f582fb008a2e74088cbcb022201a2078c003008a013400288e30bd60bec5ce878d1796026c54c8aa7112a154413380f10f762d9c25895c1141e28546af89ef0fbe13fc9f1917b0b0e3042088c003008a013447185eb05f62e743c68bcb01362a9c07140f1849a5e8a071cb8d2d2a4bd204dcb9d0bb200142f58003008a2f2c5098d610be217bc2598f410e7612c43de805d00c625b458982df223501a62ec88911532284c6b085ef1e5e12ca02fc03b0b861b4c695404d80be01342f582fb173a2b14581806533024b3cba38a1315320eb202fc05f009a00140018e2111c62f1406a8b670d9e2e3202fc00300be239c034800300be239c0228bcb0bd6026c1bf8871163e2c0c31b844c8137026c001805f009a00142f58b0305f6038c3ba8cc48137000cc9e8b9d009a176402f80051f4e1a7202fc5eb000601145e5805f11c6026c001805f11c601344478651301e150a02fcb03009a00142f58003008a2f2c5e2805f01aa0bec7908a931902036e19697b280bf17ac5e282fb000a223c001804517962e7479085d900be2a646648637142644bc06d8f0a8137215c31b805f0565019e4718856809b000c0228bcb009a019c31b8c5f01e228bc5e2809b02222a4c6409714813701340028067000618dc62f80d501e228bc1ad8765008a2f2c04d88890eaa2ce47e5867722be06a48c08cc922ca2bc2088cec70ce503c6001800500ce18dc0228bcb111e17acc9e804d18be0354a6c88892e0a03c43538625178a16b447380f514fe0474be680b50b461c8454a8db52df651b207ad1bb178903c6b978a5b1789028e2ec8003008a2f2c5148a99154e0f144484067809a64f45ce80a300ce2e32051c003008a2f2c51798bb00bd019e026993d00cd01a6328906a80cf2c0c0018045179617ac4478b1f15ca0b5423c8620809b2c0c0018045009a03c43b2875d327a2e745e59025167201a4562865106de124c5a883bf1bbe2a645498a9f14263204486917b0bb217c4677805900ce52ec051816315ba0d14bc34069861e2e742ec8005000601145e580bb00ca2b941a5806906d234bc04585f1141e28646af895325fa031c0098b5e81e301343b2875d327a2e7400280030bd6223ca3180d512fa2c0c07886e5156e019444480f481e31d742ec8ddf1532284c0788ded159103c66ef8a9f121a2a6c76f8a9914260efc3b2875d000a000c0228bcb01e2222410293df0222241415b92e3080a101cb62882108ae1edc5b48ac70b4e05aa088c111155d03c62ec8003008a2f2c59c8ded24962aba026d93d173a000c0228bcb111e013407886371cca672c3e0832f022a2b4457a8b07056e04dc4448b391f965e141fe938e826f2c1c001804517965c1458296ef1ebe5b1208ac0031cca013402286370f824f845e5826916722224b828111155e2adc5e295a9158d044603293c901eb2d545a987a1330103c6001804d27c20c3cc9e8b9d000a01145e58b0301e22d42051c6bd190227144db90bd0cd6255c07c4069973a17640028003008a2f2c03480f1156e2d2435e8def0146283a078c5d91bbe2a645498a131ac232048bd8ded0bb22af455c92a1252a4bf467784051e3101a65ce8003008a2f2c2f5888f071a46143728aa507fa600497a8abc809b239c63c4005911e000c3268045000a210462f85eb009a) (q (ReplayFast.packedGroup 6 0x24145b38a9b153a22e42d88edf147a1bd495e85a90d5e0a3440042058ec633e2100cbc9008a2eac0b88bc500062dec10086f70dfa3bc47e78a7916ce18c47fa4201978a28dc0ffccc9110225d20f9cbb700062dec79498cb0a7e0dec5728eb7160506ce0d98b3883d32344161882b23ad075e7e2829883ab01145e38883083e109c214842503aa2ce401d8b1f030a060c23385c305ba2b1476083430fc63eecb0181d703d231745f841e9808a2f1c4418b9d1ad606ba0ebc1d50306109c214803b0b86119c7608d0f179201142128b1f178e0614562834308c6117420f8b3910660c140d941d5883e2ce42128b1f05ba109c214803b0b86201c4418b9d0db60fd44688045178e1c9c39481d703aa259c34886450c5a1efc3f18fbb158a2e34b018343183d075e21384290076116c9be8ec083ab109c214803b100e170c46886db0e4e04fc5e4841f167210940228bc7110607545728cad059657ec58197751ee107564418427085200ec2e188d10db61c9c403813f152a2f242128b1f083e2ce40228bc7068207548c4857116061a8c3bd812f11020c1c3f484610e9a21320eac045178e109458f834116f6109c214803b0b86234436d87290e4e201c20f8b3911062e74425963308b633ac4308bc9150646246448b0328be4b3a0e7c3a7195506ce8c48b02835f46d45c641ad85aa30320d5cb39033b1e840cbc8891785064e3af84cd0c82172c0b38523039e006a0b5d40d173905a666a807d0c09059e3208967236504e65e4943b112104d6295866881e30df47eb40e1951628f45408c810d7103061ae85c90b8647848f84021ae0a1fb404288df178e030444f80e10042061408881351e960f840b38253065e0dcc1b38b6716062c7c42f82d5027100860608021113e5c140428bc711be1fb45d580f105960df442584850b46058c764885a81e35c1404280c100421fb444f80e102d203c41b990552c6226a20b4d705010a2f1c06080210fda227c070869716f6216c5418c8901e20dcc1838059220503c645691c51fb9008644f97050fda0f7c65083d3160615a43498b3900425ae2060d7052d0202145e388df01822b940788ca1005e22ac3ce87d3176e580c8d394f9160503c6b8288df0fb222ac1ef83d316062ce4c0c8bab030a04d433840c1ae0a02145e388df0fda0b2c1be96b507be32841e98b030fb23e9459c884b01821d8416b85c90ace2e74b018bab01e22dec85586010bbe18cc5c641678b964dac09fd5a11e9504e65418b7b173a4ddc09bcc8910a22dec2f785f1091a12b46058735178504d6b8287ed026a3d2c38895a0826b18e4b828111010a2f1c46f87ed026a153c3ec85c91156436ccec96b9074e0f4c0608b0305962ce47798ae505ae0d344308a83134641b478b82f721a6064c5bd8bc30e66302a09ad705010a2f1c46f8ca11df21e743e98bb72c064d64581811d234e2b9208ec2cb2bf504460c2868f0c8a3b3cb40896f0c0503fe5408c0719022a0ca3281e1008d03e623d883b08fd03c6b8288df10b217ac37887ed115a22ac1ef83d316062ce48e282d7272e1d84060885b2c0631748fb40e191be0304c7c868881b7222c5ce4001887e01345d5924501b600045ce40db887e0134bd9972f1aca036c17d853f0c960dbc76a40db97560efc1478ac4816f2d4403382e70146471459c897d173a22245d58001979622c41df800301b600040b78ea6800342f449a8ddf153a28f454c89a5077e02dc00082d905ee39a403540db8ff22f0a05bcddf1526271445a840730820efc85e892712ae43d4335811330f20b6c07c40a39796019c4478b51077e0b9c001910d01b602dc07086a71f9e188c3128aa11a46125c045856d1e02134c6a3876501463a4a070cb511d72250a06dc2fb15762c546379440816f223c033910d17962d441df80db1f9e02dc59c919911125d1c7c98b1e81b7223c033876f10da23c4886951d065e2f2c5a88bbd11121e54ba380ff163d02de5e5888f05ce0e348e29185221a2a947fc40a39796222c5de406796a201360028643008a2f2c173888f009a2edc0338543163e4c74b998bc500b21ec489e8efb1cfe022c9934067809a2edc002864300ce62642e78a631789019e0268067008a2f2c00282e7110e2e740518b392f36461455292f5171a050c471939524de5ce2051c88900cd026e530804517963ff4b97840301360cb2033c04d2e8e2ff454c8bb720f60134002864305ce028c47184f9272a019a051ca61173a2f0c0228bcb2e8e2ff45498c812e0a2f149a481ff171a026e58f9551028501361df8045179600143218c33009a07e4c6887c11fd2028cb82809b178a07fc58f40a38eca24946e0409b84025c345638c471ff901360028c33008a2f2c5e28ae500d22ce4444804c80d346144e0404dae0a631a002cb7b000701340018045179617ac00283752d62468417d8b9d1de601a454c8a931ac232045c686bd25fa4bd497b8a0280d301340028003234222545c683a70bd60134001800523420bec7798b9d008a5ac45e586bd0146284c6b092cf17fe280a002c5eb0566026c0348a9914262edc002821880d301a404d98e31112525a01fc03f0631026e04d85eb00d2000c0228bcb05f62e745a880db0d7a52a459c80b7154a0a4206dc003000a036c03480d51719036e2f582fb173a02dc02685eb06c6) (ReplayFast.packedGroup 6 0x2f244428bfb0072092c1d283f50876546c63480d3033e119465f40d380022f2c4448b1f0eba12244598aa713622eaccc2871f05aa308c18c403d80aa5b540d2802f13b60154b6a81a511162e743188605097202bcb95808b007a014c000812102aa1d743a7874b10fe22145e49231170204245e48889005e094c31888e72a5e354465e9153007659642ba83a5045603d465e832f17962f245818001163e0b5421f888909123ab471d88910d86104c54c8a9b152600cc4d289b11dbe2964640899f06362f1440e828103c207ec5e18ac50f264c1c06941558c6232fc5ef8385198648c2090c631010631a45e48109246101563188c490c4e166c8cc84ee80a718c4090805300aa12e488b41218242222c0aa854b02b23122188c88917923f3c24488b1154a33245ce8311171e3b1c5c8431180020c4458f45118dea1bdc2d899148a071e7c53644ff8cc6291a04ec4a917ed01ae5a38af9066240ec1de803f1fca01aca73809c880304ec20093ac86230c4486144318ae25b5a188c643012a0c4455843d78bbe429c30a439fb30a2eaa171d20917950696318950c8213019c58140019116221400040b79a9e2d42000c0013201026e5e4808517961224871972e80032e7427d809b00020da420c952b1a5e10c405b82e3144a222408481a507ae0e7c31880b31542133ca9783a50a960486090812518950e7e1cf8bca87af10645e592ed073f3f3cb978b8d154a177ccee410980020da427d80b7144a0b8c04d8d2f011654ac4448489073e10c444781f1007200d4084864b25da4d4427984c7235612742b18a7c82132f2c5ce81090c622fec5504109811604221cfcb9d17963fa43188109a1862e3205bc00109f60c3c05b8889130902de04d8bcb21962f2c4448334800313ec04d8001111e2f2c08490cb175623c48488889016d0426000809b17962e7427d830f111214fc5d586ad016f5d1c9a68a37176e28046f38a9d147a0e7a000c889111e026c5e584fb00022844bfe4001813613ec05b8001175502de3ae99ac80032f2c5ce86ad0eba026c27d80b716ea0db465f8b0316a2377c1df8a931d4e3204b168447000102de27d875d10ee042431882ff1a9619fc04580b7154e2a944a68cc92dee2bd45688ab116de2bda05bc75d1a962f2c5ce86ad09f621dc05b8b02821313ec3ae887702120d8c9c293211aa60c1c1eb858c82132f2c5ce86ad09f61d7443b897d16062d4475c8000813713ec2be806701362c0c27d864306c604244b399832ac60204ab74109805a362204dcbb709f615f4321873911125d1c033960302124c745a88b0309fe026a084c4fb173a15f403381091aae2c0a084c4fb0afa222403387390c862f2c58185031a962e343ba916b0836511c1ea803b08560422281c7390d7a0cd227fcc811b5513f64f287b289f721fc27844f9975619d45bd44f5ace22eaa278c005179113868058bca89ab1fccc2644d18652506c99042558dee553c021d405112100fe021803e80970ff49b6844b12ae303c12a8a84808f33f416e804b008d12e63178aa2896f214439e8d9489670b6c47e44ad95062a046648c81123222c2251d841074112663d782631f8512563d68ea889271ebc1db8fc288f70d74ca68cb308f602ccc56449199d233ea23cc35d064911de49382e511f911b6316956e88c719141b08c3088c33864b6641bd877e3f7c16a81bc88b720a441588e90fb2343c650869503061204ac3872688af23a47df8ef8889b0b2c69c444985aa4702222c5cb0ebe211209fc8e9027e22acb9b8d0e888323846508f2308fa060c6ed443585960dc423e425f84be4042219c02f1e9638e2218c8891bc110be42f8a8b12a2176c667432b86ba478423d98ad029e00d4839832a884f5ba434680c111d219c4390842708ba5084216ccd72d9910a61818602884f5ba4165847d23c25b5cbaf441f830a19147678c4f2c61105600f9298880f4aec93e422780b21d6424f8d9481d7192411380eb014f05e405342f18e860bc444943ff85965c3a1f6c7671fe90f165408d5f15123b7c27e857b1e9231f21e1cb9b11062f021e0c85f150226dc76d8c10876b108424043ad96320c1a1d5c02b0c5a13521d0ca8b147a03848a1841684173414070820a872b3a8c2fe8758869b357c27e87fe86471cb48da40499506275c66488910f0a0122180cb611a450bfe65f863115421814180875685bf1cbc60542bd8ed6360a159ca3915322a9c7aa86f5112222548c195dc855f133c4fa42a989da55da14cd41132550a5e2ad9368849b170c2e488e92c76313c6568151030634941f64233850e2f1c5d5824d0466217c5408c81196e2e745418cc910fa5ea2143cbab2b26327417d8b6716f62e7400186ad179221fc0428b39178a16c4862424d887e5e6c43f8bc9049a2f1c64e8004849b2eac21f96952f360fd4ca6887f179211045c64233887e08cc143824c846708cc5bd8bc900062f1c19e8353163e2b94147c1d11bea5e5a143c87f2f3509365d5823316f621f45ce8c5d0d5a09345e380852b262f14a2c8b66849b0cf41a98cb7163e2b942c58aa684672e8464e8ae506a62f1a118c085179108b643d8bc8809b01340b24201840208665bd82058006309a100cb51040a2b1443c8200840b2d445e280451756220c5ce88ad193a63445818ae5056e21e45e482051bbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc03c800111122c7c1c6833317862decacc908f16ce2b1400980950256220c5e58131129a358406390172406016c26f89b106660b54a0b9221035a07845fc4131954e4c0c719412b812a2e7484f928d143a288c4eb8953136a19ac33480c71fa206b40a081130a5a40d205ac0af175500f60578bc5175602bc43f8bc91112002c4428bcb1f9e5cbc5528cc9007a2aac51e83351d123e6c5088b6880a713ec057807905ce014c00580b50c9621fc5a88f73110a2f2c4458310816b014c05a8bc916a204861bf8c96816b02bc029800b1112223c5a8837f18d23dcc7828f6b028d02be03c816500ce000c47380af16f60dfc95240af9116059403c80010016222458f8b9d171a2b942ef80af2c065d1c71b8bb6815f01145e5800b02ca01e40338035198602bc4448001163e1d7431440af80f20594001806713d22dea03cc05316a201e45818165000625245bd407980f2027458188e51ee602145e4800b111222147f583cd06ea3c0ca248bcb03525c0cb01974728522edc3a18a472c5a0fd423f83a5029a015204ec05316a101e60298b5110fe22144448b031fd602740e880b500f22e7204ecbc91112002c7e7888517965cbc5528cc9007a0dd404e80af10e500f60018889007a2df2057c00100162f247e78889110a2f142448bcb2e5e2a9c5c6809d06ea2aa476f8d61163e590c00d80af144a5d1c05a87e1158a206c5ce80891eea405a057c8890912002c0008b1f0eea3b54307409d9792000c442800b111202744818b7a813b221404e888b1112002c5e48fcf17965cbc5558a3d000612240008b1f0f3201cc307409d8c8e001a02ac0df3159014e0298b7b00aa22245e1809d09122f143cf80af312629a49a69900815f002c5c681211ffe177c5e580af00aa22245e1809d178a1e7c09581211796220c0578bab00162e3400086472a022e62095c8831756002c7e78bc5111212245c6800116ce38fc7138bc914d6231c6b098cb140504860578bab00163f3c02a8889178602745e2879f09122e340008b1f08065cbc6b3853115522b145728edf3096389c5b340af80aa22245e1809d178a1e7c707843f00022c7c022816500ce2f2c6bc8b03080632042988dab15c902760058b8d087e000458f808517920274022864300ce238c98e8bcb10e22c0c9918ae508060cbc6bb8b67158a0254c458b9d0cf6253cbee409d91122f0c02a808517921e9c0058b8d00022c7c7e78bab013a2f2c20193f12412359c5ce83bf158a2fac581409d810a2f240058b8d00aa1ce444480011106232c0f98b9880ab10fc005800100aa2f2c4418045013a2edc5c68bab040234643258b98813b01545e5843f16f62edc001823104010156c808001163e100c21f8055154e2ab44d2890d013a2c0c19881bc813b02bc00288892e8e0484244809c8243222c00080af000a2224ba38c331756327400580d397322e32057c43f00022c7c2018d6f00a902764458001163e002c64e860e80ab000c000800b11123ff45bd97b3176e30cc7e7400b80162edc02a8889015e22145e5812b15ca000458f80d316a20ce45e187f90ff65a54042800b1792048431897472c064d344d789cf154a4594a9382b12f660b843538c4901160c746ec87430e8207ec22a91f325de0272095c0af010a2f24069888900165d1c000888517965a5471d40d3824202bc47280d2824302bc07ac08509e1034e0578f2b001600047ce8300815f6404442888900165d1c057800104de2c7a057c87f1792000c5bd800b11121f845e480552c06000458f80af008a330c4a4940117962c0c5ce82d5178a2b945e18bb71dae13fc27e40af8016221405a80da80ab002c27d8083015e01544448079173a221405ac88909122f24ba380b480ab002c27d888901062f24ba3863100023dcc15e8db7110a0d6c02a40b5873e2f2a057c083179218c498e814309ee11bc0338f0680a7000cc80403d9d8e2dfa01ac00502c9002e43f84f10c6200f400684c7235629ec3028059006a3274c6890eb0ec61d7400580af10fe014a057c02d08623052029cc9d11122f243508ed50702034a01ac631007a46ac263860514f62224000940f10fe22142c68bc911162f2c244803526c653bc35390090dd600ec4b3823f07aa074c1d2829b0f3a3ab201ac03d098e18c453d8605281e466417f888b10fe46ac0068889006a10dc0298c491bc605640574053806a00dc445919914f6163443f86051112000463b814f02ba014c057c6a119b210c4125875906060e92029c9672a12219c7d8403d800200f48cc8053055601cc05780b5006e05742779552815f18c45374053807a4664318800100a62a8433f8d0b0169014e01e80af03925b84120888b233222140298631000263440fa8d4d007200d41d284ef04f6188c3aa86eb0eba002a057c0af007a222c5ce887f179200044428bcb0c62222458f802f2ade133c0d284310eb201643a981a9038a1d742448bc516060b541cf87a115ce2eb419986ad05f23304b9740d38002635a057c03d111621fc5e48001110a2f2c8cc80530c6222240148a7b0cfe342c05a98d1333601f400f8603062a04ac5fd80ef065e0e04b6783a5034601543ce87550eba34fa02ac001179618c458f8181160500f602986311112000402a808b2e565b5405784b90c0a180c01e80290d0e1a640988691173a) (ReplayFast.packedGroup 6 0x45e480532a8e04ac54c9496825700048444053807a014a05cc09f319a01cc8cc813d017202140958887000200f45e58b39016a2e743568dd2827b027c01e8363110221ec74040b9910221ec443813d1791027e43d809e80a73f3c029409f9102027a034cfcf016a2d445728b67178a01a4562409f807a027c7e780b9000201cc5e581471e6a2d446fc96b2813f02e40398631197a34741bc804d013e2d4205cc073007a220447880b9029e031c026414f96a2000459c8bc9075e22045e5803d1f9e3abc0a74155910e2e720a7c0012d65051e01e8fcf1796000459c80731ba5014e5e5800122be2a5c02940b99796000401e832f06f20d8c026915f1f9e014e3a3805280e7220403940af80fe192c1bd9059007a0974000851721be0c24a81860880e702d40008b39179601cc64e82fb173a1ab405c8001016a2f2c0399593193a0bec0428bc5173a1ab4b599887155501ce5e580b500e6411cc258b9d0d5a051c04280af029b632c454899481d303a45ce414786f600f45e4951d0006192c5bd4109816a2f2c8238b9d0d5a612c01e8001167208740748085017302e45e440e9816a2f2c35680aface22dea039cbcb007a04240398887205221ec0008b39179202bc05cc00329522d1a039c10900022ce45e5803d06f602e45e480031f9e3fe45528cc901d23e0c0398cdd168d03a601e88f1285902e6000915f02122f2c01e837b016a021405c8bc52c560bec5538aab173a40a45098a3d16f62e34744988b1c8e1bdc5b3808b00b2058c32980e8821300f41bd8e91021221ec478414390fa59b44528b9c82831e44731878e827b2f2c00080b5173a1ab44a3409f979202d454b8b1f007a000459c9169013e143466e41319792000c05a803d00022ce45e588f1033e2d1c8dc8aba8257551c0264109807a0214026863b335503565188d5326410346630826b2165031e01e80830c62547205cc18b193a0e4a05ac03d175502be43b864b007a000412e807f200a007cb4595032059027601e8bab00f300f40008b391f9e2b945b38b03158a05c40348bc5010a49445e44069902e50241008bb680cf0adc0008b392a8228341fe83af184e2f2a02dc04d003e00f45a88bab178a2d9c2d8805b00d201e458193db00ce2b1451c8eee80f300f45728bab16a2000459c83a9068a43349de912d158901a601e804d178a2eac0008b3913a2273c4e98edf324a12240338b03230a08b2033c981129a016c5b38ae5007a2eac5a8804d003e4f6c1b18ac5027a0d440b880132005016e01e804d178a2b945d58b5100022ce4a98805b179608043ba8bb700ce273c6648a91184d019e15b8001167242e49308b0329fa2b1202dcae516a22c7c19c8001167254c40268bc5056e00f45d5805b249649845818ac5050e1dd4a7e405b80022ce416e89cd113a320417d893a809b007c01e8001167202145e48003009a1d745a88bab16f62b943188cbf1a320cbc5e5979b00b62c7c16e889d19a6523c58191cf1589016e0018b7b0c6200f40008b391e72352c581965f230a273a026c0851792000c5bd80851792007c01e8001167218c402691cf16a22eac5728ac506a2016c5e588cb22de326a02dc351000246e459c404d960600f40008b39009a32f446591c4809b000459c80851792461455289af16a20cbc0268b1f070a36a45e588cb110207ca026c001167202145e4918512962d4401e836f282a19fc0458bab15ca2b145b78b66807b00d40008b39008a2f2c321804d11c621b4438832f00f2355c1bd8b1f22be00f402989b1154e3d6435380c30659014e0008b39163e0b749aa404d809a014c03c8643319a28ac0a18b8c80a7013432180791456014c4438a6080a7000459c8165008a2f2c321804d00f228ac5a88b9d07fa4bd45528cc9178a2a445db404d808a2f2c0008b3904d22c0c0268b51013a2b945e28c9d008a2f2c0008b3902ca0ebc1fe8643056e014c6a5902f173a4bd4556890d089e0d445624053993a182c0008b3902ca0ebc0228bcb07fa2c7c54b82dd1c4a4532026c09d00b6190c0268067173a40bc0578d4b15ba02d45c8404d96a200040228bcb2cc6014c0268ad080a7000459c816516a201145e5805b00d22bec06a897d008a2f2c0b28001167209440298b0480cf198404e805b0172019c5c640b9978a02743218001167201145e58b1f05ba327454b816516a20ebc1fe805b016a2b7402991651bae2b9a05ac001167201145e58b1f05ba027464e8a9702ca2d441d7914d113a2e32057c0012ec647f4698406781aa190c0b2888f008a0004cba956f005a2e04033888c813b2d445e280af00022ce40b28045013a2f2a057c05b0c860cbcaaf405b8c860594447800100f2016c5a88ae506720d4458f8ac5200a50ac03f950304ee02e4304405b82ca01145e5805b16a2000459c8bc5013b0ebc1fe8ae51f0e2eda03cc10902c9016e32181650e2e0422029c053008a2f2c31b80011672050c06a805b32ea55bc0168b8100ce34ccc738b1f0cfe0b74691817b10ce17e2033c63732ea55bc0e9916b06c6352c6d998ed20ea3f5412181a70e4607bc8a9405b800205da029c1650c6e238c033803d2bfa2c7a01ec001167205940228bcb0c6e0b74206972d22c9002e318860326fe0344691400180162e340298ae5016a027401e88e5001602bc43f8bc91f9e)) (q (ReplayFast.packedGroup 6 0x1a4bbd8af9168e0cc417b840100d501a605a800100ce22b4104800517925e1444a8a9f121a2a644d889a50ede18ec0328677163e2ce47b58d83065e524462d8b5105ee06a41fb935f1c36408402c81dd01160a9c302850b18cd019e002803d00022ce48e28067009a00f43b78efe80cf000401e800516724714c278001007a00140328bcb016a0bec5ce86ad14cd0196002803d00022ce403280690c7662648e2820500cd01a6032805b00ca019c05a85eb05f62e740018bc9009a0834034863f21e21a9cb38406980ce000c5e48065041a0db402688790171019e5bd80b7015e013400280b500022ce45818b5104020ea40348ac502e20d1c033955101462d9a033c067277901a6032804d10ee01a40508774816f0194026803d00022f2cbcd80b110ee3ce41b78069018e1dd2058c0051606013401e80011672597c4e889cf134a46145e480830036016c4059738815f01345e240a380ca013405a863101061f045e490571e76601a050c36d015618fc878855f10e101a6032803d10ee054c2878e9680cb01a405a804d00ca2f14002803d00022ce45a88fcf04322f2c8e290c53096080a032cb5100d20bec779809d00022ce40508abd16e60d1c03240a180d202d480d8b7b00d2027417d8ef3331e02d2032c2d7157a2d2403283a9195102760028b0280d301340028bc51606000459c82d700d2554402680b5007a026c5a88fcf171a2d9c5628d4f013a0ea42d8834702e228e451d8a4117963ffc0a589a513da3b7c10085df1e362edc79d80b105e902760008b39016a2d445c68ac52f365d7204dc0b5007a000459c98cb16a23f3c5b385b1013643145e5409b80022ce44639255179101a6026800500022ce40349091178a2d4403c88c717922c0c5728201068a47d2049c0f30cd901a60348b5080f3001401e805280d3001458180b5171a406c03c806915c901e602680b500022ce45e59139217e2582034c005009a02748cc8ac5178a02d40008b39075200148668067b1922742026c001010a2f2400280b501ea01345e58067057a01a458f867706b601e4318889d0146524203cc005016a00f40008b391f9e17dc8ce8f5880d300f45e58005179244343188fcf160600048a28b3880cf00f4026800500a70004b2e404d81ea02145e480b500022ce4aa388cb009a18c43258053272a01a458f4053800a02d403c8b50809b02145e4800500025e1468c8f110ed62204ba3889731922a62002c04d06f6014c0428f831792019c0024053809a0dec049910b00a60e4c0574053809a024cc25837b221650b402980b505f62e745bd80031792231c5e586ad0135024e03382fb009a00f40008b39012635d45bd80031792231c5e580e904662d42049c0930eea019c5a8804d007a08641438bca81271d940268bc5016a02842d8805300ce0bec5ce8093091200f40008b39277e02dc5e581090d5a372458f8aab1e9e28f40a140b780ce0862050c0b500a62f14033809310f2019c17d8a5f00a6580c5ce804d007a000459c8bcb021265ac8298b1e812712245e496910006601c5ae4067809a00f412e864b003e05346d3404d80a602d4033804d06f2024c05b8489014202e406880831792415c5b398071789034601e805300ce02dc05080b516a212240688b5d31f62df455d8b7916fe140c77740d1809a02dc050806706f2024c10280b9818e02e205bc093009a00f40008b39010a61a42a28bc917960bec0018b4718de52a2049c04d00ce007402980011672024c5e5809f016e02145e48b872e8e428a05bc09300022f2c04f96b3155628f4033803d016d0286026837900ce00743b293850525027e01e8fce812701341bc8053016a00f4c348b5110f22f247e78d852d224d3451b964680e7177c1eb896d0126295c0a0406996a2633c562404d80ce02d4034804d0142220c03980d316a101ce029809f179201a40508e612e8e019c05a8883173a00f4026807306c6035406881a11c520e9c44b8a93138a331c51b8001061202041f78253031a3f3c59c8ebf0dee439437a85df220238bc2ab86690cd6122c07940a180ce027c034804d179600f40008fcf076501a60348bcb00ce014c01e800100b62f14bcd960680d3019c01e805b00d1027e43e8085007a000443c80a080cf019c3b1812b02020d8cb298a25013e0214703412b80ce1d8c1bc98cd1f223a840e888a7013d040654b8b1f00ce1d8c05a800116722d445628ae502562f147c28201171a0404098412b810a2f24001919916f5019e02980b500022ce4b018b51176e2b140338b1f2a620cec0958ae5027a02148b78bc8827b2f0c2448bc532526242095c00116720b741bc98cd1eda0bec62e93a71719019e0298bc3158a2edc5a89603016a00f40008b3906c6019cc668f6d05f631747e78b9d013e39a40428a3509122f143cf906880cf0d8c5db8b5100a602d401e800116722b940338bc900065d1c1d78fc916f60adc74095471789019e572805317862d4405a808509122f14c498ee900cd014e029887b09e102e605a82fb173a2f2c356803d00022ce405c96b3154e2aac5098a3d0a22664205ccb4716fe2a1c862409f807a000459c8bc900062d1c1d78cdd153e24340398f6d1d1a1da4bc44073807a000c0008b39168e337454e8a3d016a2aec0b88fcf0ded014e09e809f00e6633405c919910f6) (ReplayFast.packedGroup 6 0x14042887b192e122419798151175005e318800709ee00144679431110248340cf8aa11a4607dc43c8a791a322f0c5e48bc5091253c2005c017175600445bd8045179618dc00288e7000e13dc0008b39197a423c0cf857d00160dfc550868d03ee131cb8095e2802f005c64a8004802f2eac5818045179605940088b9d000a000459c9185143a2e342ef86bd16f6423c2be8a028023000c0b28bab00062f2443c8b9d000a000c5e488db02ca000459c80111fe22eda008cbcb0d5a001c0018bc9010a3cb46448a370b2d001e5b3800700220862003c011000a000459c8bcb002e1d8c5f2803f163e01340039449238901360008b39081a00143b18be530da0dfccdb8fed1792000c5b98f8931160ad201fc0050ec6016a00bc011007e019400b8001167213c4447804c802f00140329835002d0196002876f00b731ec278403f802200fc2788c2902ea0bec8148ef31796000484a403f800a00fc31d8001167213c409097191852471201fc63b000a5814278401180222d9c01f8b8d00b6019403380052b72006c32397192b3225245088bab17962f145db8ae500d20fd469e8cdf01665584aa9806b2c06221c37580390b2241cc7cf965680d7000459c8411000a191cb8c8bc90f624d340358a69184a2a6c913927124f2515c3fa912480d30014acc8bc50c8e016cb8c8bc9129228445db87b100ca01a40358c2515363bd2035c00500ce56e400d86471a2a1d0c3a081a9093e595c71491e90ad2117c28d916319bd01a65db8bc517922f2cb018887219647bc77a4065800a016cacc86472e32252450895b9158a2f240338bcb00022ce458f82dd081a2f145db8ae50f620cfc9a6916480b7019c00295990c8e2c0c5e5806500b5019e002837f1ed501960028001283d016e0028001307e2ce2026c165238900fe3238005119e3c141978c73307a5f94000920d0cee50c44418b9d2b322204244800116722f145db8ac516062b945e181b71dae291c5288c3913564a2c61e907105f23804297852b046e185a01ec631000a0dd44438ed480631adc11d4011800a000459c801100622d8c02281650afa239c4f489490c862f2c58f8871157219dc57b840d065e46149d24031806201145d54031800a5664323803100025fd2018c005192a21c2008c60b000a1bc4008836916ce56643238a212c0a48345e5803d173a00c45e2403d800a191c1b48a2100022ce47b5920d236e47144398beb018603540cd8d4109ae068422f8e2880632f2480d80011672177c01887f5176e1ec477a934d15262a944e28d2d0cd6476c07b839922e6527a018c0e73309004680d800500022ce458f801128622f2c20688b5154a33245b38005104a2d2c5e494310de200043b7965d1ce658c2008cb1f000a000459c801116ce191c018887d192e0cbc01e840d073900f65ce8b1f00022ce416e870d158900c632380052b322c7c0008b39179246640188883173a5f9453b8a991ac24a34562403180022ce45e58ac5012a1774741401180022ce416e901b000a3dcc1bf8f6b15722dac04a8011173a220c43e8bcb1792103445a8619154e2a944d88d61199226fc18f86150bc6178493f927912aa278470f819509c60e8c01880fa8023000459c92f3143a35846648aa7002235fc5e54011800a3dcc1bf8f6b16d626245b28ef5184d00165a8805b171a019458f809d00022ce400289b107ee3f44562809d00222f2c026805b178a019c1c182191ed6026a002c001000a019401e89d1324200445e58001013a2ce41d48a99112a2f24463806731960862008c065163e000459c83f700b600f4ce2805b007a3f3c02d804d00d62e440328b1f013a0cc400280010cee26c48df8b39215a022c03483a9134a3c5c0d881b907ee0bdc01f805913da02d4033803d0dd2081c5568c470706243488983bd1bfe0a248f1901d02c6612c4a080e516be12a4008850480d702740348065163e0cc40008b390752269478b81b11362001433b91bf016a019c0fc806a80d301a40328b1f016a0274198800116720ea41fb806703f2016c0028677007a2e2caf88d7f1d063a1c5538aa5155a026404b8d61137e24341cd8289032a0792034c065163e000459c80790dd201a4553407980b6027a034c065163e02741988005000219dc4d891bf03ba269403c8b3907520fdc033805b007a1ba41038aad00d2243497f407980ca2c7c05a809d0662000459c83a907ee019c0fc80050cee406c6bf8aa51d0e26fc1cd819500d735fc556890d06620ea41448aa71ac23a0c04b809903c901a63b2800116720e0c11081a91e2d019e03c804d000a000459c8065178a2c0c5a8953115ca42e4100965a80b701a4033804d000a02d401e82fb16f6016c10b8b9d0c7e5c5c10c8d2680d32d440328b1f00022ce41fb863100ce01a402d9717016101a60028b0300ce016c05a8065163e0cc40008b3907520fdc31885eb00ce001433b8083179246144e7916513f20ef45e58883173a2254b998a99152601644d289bd034a1814b2484d301ee121c8438bb680cf001400080650cee2c7c0268b3900d22d441fb988f00ce0b4c5e28b03176e13945724067800a01a40328b1f00ce2d440008b3907ee01344638bc916062f144828ae480d3000459c8067115a182c00280650cee2c7c05a82091792000cbc2889515322a7c4d289b1121a))) (q (q (ReplayFast.packedGroup 6 0x151a085c661021509069078b9c847f15045ce423b8d062e7211bc685173908d629d8b9c84671b7c5ce42318da22e72116c6cd173908ae3658b9c843b1a045ce42198cfa2e7210bc67b1739083636e8b9c841314e45ce42078ad23972102c5df21c1080e447979484030cdc22441fb882642ea0efd34503bd07de2ec899083eb0edc11a41f386e2109a0f3c02b167d07961b288c083af00ac96241c9970217520e2c8df2d5d06f63199504835b09ec7ed41a78c8234220d2c761320d04d62ec813483470d5c6d641a186c2294a0cfc5770a31066e3b68e7c832b40f401a418b82ee36e20c4c8e107c1027e42d809e8303454cb6d417b91a6345a0bbc8d103ad05d61ae949882cb0d7cca0415d8c921ac20a9c8e10f8d053e34b89f6829b1f44c9a414badfa00d20a3d54b016904f6a8990850279050e33c8b9c82832c2c04f834916b104f6055836b065104c613287c2802f5cac00b412b86862b12000c0010ee5040e0008102824300043ad410980025de2080c0010cb503ee000994281eb00045ee40f380025aaa074c0012d81039e0008386804b000401240df800257ba06ac0012a65034e000865481a300041c540c780022baa062c0011761030e0008b568173000447940b78002196205ac001179d02c60008388815f000459240a380022f52050c00111d5027e0008bda813b00045b6409b80021972044c00117250216000865e81070004584407980022b2a037c0010ef101ae000877080d300043bb406783865daa032d1c70842583a02dc6072d32134a029c80f21e500fe000954d164a64dc5ab400b80162eca01ec5c50a3900d60008bc6802f01bc02b400ba5e62e52003c5ef0be2018c88d4005993e5aca001c6491fe9000600080651739000600380050016000c4a48bab002e2f142d88001167200fc5db803d179221ec5a58879006a12245e18bcb163e1e7c7a7403d807e2edc01e8b8d002e2f14002800b000625245d5800733623bd201fc03d171a177c002800b000625245d58007002e2f142d8805b0bd61ce464e803f00a62b145728bc90026394c51c8a3713da275c9a6910521ba19a43d084ba80cb00f45c68017178a0014005800312922eac003888310fa2f2c5e485e9249100f600b80050016000c1ba800709ee32fc032803d110e0bf2032c017178a0014005800312922eac318971917925f945e5805b000e13dc0008bef1786019c032881908623a2451b8a351992320477a976f176e00fc3ac81cb03cd019e002800b000618c4b8c8375197e005c4a4800709ee00b401483db19b24e7469188c92f4a1dd2032c00500160dd4032856d20a90196002800b000618c4b8c8bc912922eac00b8bc500b6001c62580811d1200bc51b84cf19925dda02dc003000a002c1ba80010d4e016c0328631197e5f945e586ad1a6d0196002800b000625247e7405b800a002c00189491755014e001800b000a236c026c3df008b0b444cc403f8eca2e7a01ac0050016000c4a484b532c5005e01a80171106000c00384f717960014005912b11ca3cd477e894900022ce45628ae517562e3419f93c6806b005c0428bc9000a002ca248003110e261200bc0050016000c77e8b9d07220014001800b1dfa0dd400b8bcb173a25240428bc91f9e001c27b912b11ca3cd4a24881705ce10fc0008b39158a2b945d58b8d33a22c7c4c282b301aa1df46b084d70d7e0684a538e29152639ca00bcb9d006a177c00b4035800a000c0058efd1719005e0008b39000a000c00384f7001644ac77e894918da239479a908b163e0b747e794492f1a30b450e400381ea000c01a8005000e13dc00b84f110fa579c5ce821916f640a427a4017800613c4002800b06ea236cb8c83df336e22dc06f8306800700d4002800b06ea2dec0018bc9010a236c0c48017336e092200bcb7b00062f2443c8b7b00062f245e5887d173a001c27b8085191e00d45d540119c2222aa005c00500022ce4005888305f600447b980171866471200bc011000a239400b803f10d9005e002800b1106004417d8f7300022ce401f80170cf6471201fc00500160bec0088f7311060004b56401780160bec002801111ca423c43e800709ee180c30080892696221c863940e8023002c443800b00222eac17d800709ee001483c82fd19850046005887d1792220c5e5800116720044b97919d16050046005888317961bc417d80010d4e3f3c0618eff29b1002e0088b7b008a2f2c43c800b1792005c3788005008a2f2ca18804d007e0014ca891232115013600b8b8d002e2e7400586f11f9e00140228bcb2862000459c85df14062874664933c808b002c5ce80011672013458f8045009a2c7c00b8005010a21ec5a58628809b001402680070016021400b887b160612245ce86ad00022ce4b978aa91dbe014ccdb8bb72c0642942ef8b91018a2e3a029c00b115a1bc4029404d800a005c456800b0de2000459c8bc9007e2394c18403f973a002c003800116722c0c5c68bc5230a28dc729401780161bc45ce8007000a000459c8631002e2f2c356803f2c0a5b4c5e48b0324b22f1201fc00b0de2005c5e58b9d000a000459c8b1f007e2d2c022cbc918422c0a01fc00100161bc400b8bcb163e2e743568631000e13dc0028b391542348c33f8d0b0ada022cbe684d318d200fc5e48c21298500fe0008b39081a) (ReplayFast.packedGroup 6 0x4d1c4c183c5094a135423b43bd877a2d4c5a4931b16a90ef61de8b8f17224f0459843bd8d7a4bd4922971326362cf2114d3491719039e07382292f4e0ece43f8035018a217c5408c0720cd0e6e35e95d485a72e3c58b8b9108064a7a10accb725ea2e22073cb51006a0314ad7822928e618b473b8601093e039c138887f0dda125c269856732ee53bc3538dfd32ba2f9a073c62d0c0251cc0408e77235655bc66a8ce3099e074c073830503920854cbb83251e390abe87a8926845300d4062887f22be48444318bcb15023204112ccb71755086e03f822482af42dc1ec87dd099e0fa4303411583865e5a085c42d005d040e46e890b008a1f6c68787d9010211a4185922f147d031643c8035022a0a6410d869702060314197887f0452484408582a107ea055a150c3272ae202cc01d942104d310b4b6485fd0c3e33d20abc15706aa2d3499f8b5a82af2b0499f8ace821700ac622860709865a7cb26805702ae042a114c32f018a00d408a810304d20fd4193808b04524842134c26906aa16cc8ac8b5a84d32b04567933b157908a61148355156a2af456783fd311508a62d98b49180a40ca112c4c91411045610d82af018a401403f80350d2e06a4303849f10f64fda081d8b5022a00d414c81030352074456283552f7621ec0a34103843600ac016832f018a00d414c81a70452045408187dd072a55ba081c01d00d6040c11281ed268508a608a8035018a0cbca15830510f606a40a3829903a25eec1aa8ac928262b0a10dc035018a0cbc85b942b060e0c14040802f039a0a6208ac68f065e237408a90b7060e22ac0408d0e822b1a3cbd3887910f6484446e80c5065e00ac01685c90fb2079c0d388ab0c5a0b4c10d811504d1086e46e8879022a086c40a82a1297d086e422884b043601a2081c01d00d608a206fc2352d91031601a80c5325a21e45ad40c5807e0434ad698b5065e0e6c081832f007e0e6c08698b52b5a030c06280891672393c64180de820722b48af9159020616cc19e8e3c87370f6486f410d821a2fa40614145830a1914767413182920512030c68f111e00d43ce88e110fe3be44558b3b0a9e0e9c1cd8ac700c2318c78b8e0102610186347879d1df200d41cd8ac710fe2cec16b88e111560e9c2a7921110b625643fe87eb1502016403084cf1902357ca398bb925762e3c3da86bf1821091601b8244875f1d649a2830a874b43cc86a8e711d2d0e6e34b88e1030a0e6a065ca3301950e8e0c184672509088610c8369189e0b243e595ff0909087e10f82210eda00721cfd53f2d9107060e08ce68713237c22e9679087a22ac2e6870682f305e41c4439b8c8a571c30043938c720e4a1ccc7f71eb90e4e8a98976823f047c7ad438b8d1e191430084cf1df1098e4588e590de906ee3a087490e62098c0dd40f18596343c46f80f084f300643b693ef04f208a2178ca4919920bc207cc7e302fe0f4407c4389815218f47f140f187c603c21c3cb1f006a0cdc581438591a60b2c9cb8fd3194d0c56ab7807d06290e0e1e783d12add0e06b54872686ff2a0464086ad041507064748ca107c60f4c68792a70b9259e438381c108ad047e74e876d0596047a1bdc5d91b250de610b994686b72f143d08bc8867f582cb9740038ece000a192d6c932ea452c11e956e86033404c0e806e859b1af429684df0b4e4a546b08930842356940ae862d21f245ac8d5862329be13bc2e1872280ef08ac36991530dae1b540ae862d21f218048d58d4906025d4c0f7825d1c26072c03b420f8da60dd208ac5c300722374455887910fe42dc1f29147041e045416680692ebe0d6c425420f8b8600e41af8325064e083c9e7975f04220de2107c35f0b86084c107833f06f35464393872101ae380a1bac8dd115618b4a398601025a0c746a481a70b9614246e2431da8e604b431688dd0c4e472418e84a684d30c247018727297a09a21b7c02d0052092a1b6d0730eb10dae0ae86910d1a232431686252182129c92b43698432087401743638a421674850435bae6216642b9435191d2172c3af8c55109e157477c4345b16209a219fc5c30b3e211219dc8e908990ce616182a110950a76161829d10950cd62e1822d0e4d0cce2e58ed086630fd4673432d989e1724695431f8936152218ec1e7216d0c6e62a985d1d290c4649784c70c6624bc9ce856d04ca1dec09281cb002d0c0674b975721e50bfe1b0938503410af615e8d5485fb131c3a942d18c5e13348f498ef14f60b44505802d04c90bee3d287a3122d0bd635682b285c3171c68342d3899e2e9480642bd98aa13149c58235235603d424e861f26410ade0428622846708cc106803a856b0d2c03c416795922d541d781668557220443c9288853f3e8c45e835d11a605dc248429385262e4214dc8d123ad0a4e5c787a117290a2635480938e5a177c42d8a83150242ac4eb8d5f13060b9490992031b9a024a0c9cac125e62af20b3c355199d05760b3815d0fc63b720b3c19302ce1f5c56f428786ca0b2ca5c9613090501262ef8a8300921eb49a64281869e2ce48c28acc84f702ac5f6909321e109de31a915329b600ea137d44f053e6532135d1532b49081635e820480a30d7402840bd8d6602f2134c6610ddd099633086a084bb198444642518cc21baa125c6610d4500263308008849319842a642438cc2)) (q (ReplayFast.packedGroup 6 0x5ec421590f1027a002401280051795049e0579473009618b48b594df00121a3c300805910fe055c0b186a7024e05620b1c5070c45001631286a70009055e004804b015e51cc316916b29be21fc347860100b2024c39186a702ae05660618bcb010601e459c834705ae0ea41fe8cf705ed055e00481279796367cb5940af815e00d208ac74b02d104265408c81017302e4b5988af2f6d02e69a488b316920ff459840af90f621fc908885b150232041de8bca809721e401a80af00961a3c05c91d100fa343c485887f00120e9c02c8677070e5e3a05cc0af10fe457c004867700960e1c05c8b0d16b62d0c1d4885f1506268c17b8059314902e6004887f0cee0e1c05c87d312160e9cc5280592f1d02e6004887f0cee484443d86450d1e02e4301887f001219dc1c3805900fa343cc87890a817345f4bc940af806a21ec025868f015e474402c8009070e21fc33b80b910fe457c0048387202502be43d8009070e21745408c8117960724908404b8d1e012c32080af11ba03162e58eed0e56049c301404b815e21ec43f8109018a030c025921082132374347800928e618b408487d3115604b477684590b86566a084c62d0d1e180446e8313092e1bb2062d15f001219dc1c3885f15062a044d18c81180e62e445a8cfd24224bd408a86c315f62d2458b8b8f16620804b6e943521da0ea4493808d18ad02be01a887b10fe457c0048677242202bca398059070e0a547fe80b9961a2d6cbd08b42815f00241c3885f150232040ee404b815e2f2c03c8b39091e0222004c87916a221ec0628035001242dc34b81570096086cad780b90212217c5408c81200a06a42a783d9242205642708bb507fa2cd20acca8315022a345248c81121a08545e08b4316e22e5c5e98bb505121cb43e4410990f600241ec915f216e1a5c02580352b5e02e40ab80c524220424082cbc116522d0c5cb8bd305ba177c9a340b9b16a012e43c81050172002485b804b07b200d4062885f150232040a782d2820b02e400490b70096053c1ec83a7006a03145a8885f150204146408fff07fa5e74b59410595022a34640890d08a204140b1404b8012012c06280b9006a217c5408c8107b2068a025cb5100120f6485b8159018a00d405c885f0c16153c1d3804b2f363ffa025ca8315022a344df8c81121a113c228804b02c7563c567404b916a22cc67e92ef050624b40b8816f00962ad20acc0b9001242dc34b83d9074e00d4062809b085a484442f8a81190205640ef8b5a82b32a046af8c81031a05641ca81df16862dc45cb8bb507f21aa498992f32406137c490415995022a34640890d072a0854ac78450817300241f383e5034e002485b869702ae0f641d38035018a02e443d88dd24221f642e481e70c5a217c5418a81151a29546408d5f121a05640b18b4f168a2d6c55b8b2b1692103c2ef89b70735058e640881702c62f045a18b9717a60fec1fc85df0e5a0d344c190ab05ca0e5c61a852f0a5a2fe20b1c3fd16621af4b59415982b2113c22882a702c6212c393859f068902e611b80b887374bf47d7898309ba24821cacabd156a244c567430197b20ff459e423780120f64b684187af322f2a05cc035018a218c5408c81017105665ad92f51691045655e92f5159d02e643d9000808b2eec59e8bcd15922c8c5c882dd0e5a307a004c87b10f2002405c807f285619249519423008a06a408a82370c0a127c0ac8bab1796580cb128cb682b321fc8af411581725a640044109993e085205cc00901724a8c0228187046e3d3408a862f0c0a12fc1858109038e5a7c633862500ae13ac0ac8250830f002405c92a3008a00d4062921110fe181c185849f0352039c5e995eb178102e605c8035018a21fc908818710b902e60408009022a053c017862f0d1e11840e3887f017245aca23803b03de5d8205cce77018a00d400492870d1e47a424f827122be0a547fe4045808a201405c4115822a21fc01a80c52422217c5408c8105a72f2c0efd6b3042a5e7c2d941dd979607261cd82d31691045600484f7006a0314378868f0c82118443f9211250e0ecc081811510c62a0c5448a8114923b7c6408d5f077a2d6c5e98bc12d462b3c5cb8bd915de2d0c3cf86bf0bbe0f14be38f0f1246155c941400990f200220d1c4e11755002606280090d1e00d4431823710fe061e0658bca82130c2c0e3830b039a0422004c87b10f22f2c9088035018a21fc00480e790c6032e5408c8121925aca004c00910fe039ca158035018a040ca39862d010245ac3008187093e077c44d80930e461a9c180827101d2327c92291348127159c0e44009a42221fc073942b006a0314065809b01ea180c24f805900122ed45678b7116b62f4c5cb8b4302e2024c5e0981d15de218468681a281271aa46ce87ab0f52024a004d42b0136180c040805901ea127c0ee91ab099e5b24124800910c624a4bc841dd993e5d2c10a97212f5a217caf58a83151606a452489512f2e3fdc3d587a903ba2d242d98093165507761fe8b3515aa2ad40b881a28197039ca15921110fe00d4062810310c62a245408a8b19b632046af8951077a2b3c5b88b5b172e2f645a186bf077e60740228aef1136004c4e48e6d0352077475186d902420e54065832500b2133c0b1956908724c421dfc5df17b22f4c4318a891dbe2a045e082710f3e) (ReplayFast.packedGroup 6 0x513a0bcc0ab03ce05e48e38f3e83cf18f45f641df869e2b1a0eecabb069e2be2023c0471801075e71e976e808b01145d5412b82562c7a0e4cb8d0bbe5e32082c00511c21a3c943860103ae133c0824135800a52e48a940f7a59a2b92022cbcb008a21ec34f887f039203dca6c800510f65c14908836529722f1442d8a8119024acc7fe86a707ea0c9c220813503b7593405982a9007504d65408c811abe2e3435e92fd25ee22ea07bc0f70269072643d887f2a4903de00283df286d013e16e85d901ee023402e804e832323d46e682fb0f2504d600288e107be38741ae81d31d62060c21940e9866e1af420682d515062a0464489bf13ae0afca9e8c81180e357c0c3813511761a2c07499170ff20ec4620404590f62f2c5db8045178a216c5418a8119022dec0c885d92421064652a8a4917861fbca098e0d119a4a7c7268c3d268e06441428257072e08e20d7cc89000a0f7cc0289fe82c71d0c091c79d0e7e395c45540978bb23f02025c85f1502320495d8c07247210344ae8c01215a4a3c1cc80970c1a012a074c09725f9011600288e10d1e011494380e90c5a0eacab78cd52cfd03a6908887b1796024eb82885b150232041144045808a001443d88e10d1e03a4a39862d0c02127c0b18093029e511c6508ef90fca47847ab827521ae11f4253832f0c4a21843538122812718b430083ab01261c8439586d3030a352422c41638c5a51cc347800533b23874040843129c903a6908887b10fe03a4b018b0316720b5c1c890aa81d30114002887b0d1e676470e879d31d50116347800511c20114316860101d24a1c26783ab020b335477c40e98d1e01143168601093e21fc43d8105070e03a45e241058d1e01143168601093e001443f887b2b5e67643ce84312dd2405408280e981d2218c5e581dd15025c146e18b20820b2eec5e6872d18fe1d02022d211000a238443f887b008a013408a83870cee077c0b1838710be2f2c5409705190230045384045a42221ec43f9603008a0e1c33b81ae808b001443d960324222384347887f07be6764b18879d008a072419790152eca0c1418396e9073e106c2b281a90ade1274279967908fa0a9c7228bb9020a504c2dc8ce4839301140b181c903b5011659199650089077e5ec8b23167a2e44564840d323d0456002838b0c8a045461f404d809a00120eec86304e24d9454087ef2ee5076e5e98b21027a2e3a0e4c10510c61fbc5408c810c2629c20b1cb4316762c3c59896df0fde430a022cbd916462cf4206804482771abc09d86f682b30a2c4004113981612dc17c400590f20012086c72d15062a0464489d713fe357c4c185ef0cd20b947d684b12095032e35685d915020384a53400590f60012062cc81180e0562002c0351796216c00280c501964842062cbcb071a4844062810d1786300c35688b130822d443fc917b02c62fdc42f955b12ae2a0c0898f8083472ddc5a393ed16290636b94830882af1cb43d5815682c7176445888b522f649143fc8447217a1bdc4ab8a39146e284c4eb85f1022612820abc1b50e8504365d58005806a21ec0028bca81730b6c88d963d0e8900260db85d90e5a21849008a8305b20b6c5248c89101a1d140c3911a800b2d4400488dd02c61f4c908887f000a031405c85d910b62a0c5408a8d134632044868b3907fa3b6458181572dfa0b5c83683bb026d02e60628009021a058c43f87d311ba630c908885b15122a045468cdb19022434b59917b01721a9c36095a505322ce41fe8ed902ae2b943e68bc3158a1fec0098bf703ee4ad4607416396a221fc908810d000a2dec0b1818c833365341b0827a82c7216c5408c812d661a9cad28bc3158a0d545db979b02c62ce20c6cc030171061e2ec982282df08b440a406380c64a4a0b4c5b72241058e2ec8861150232048bd88611502260c6408cfd11661cb43fd90ab124e0b9447e84ab1af9043601a887b021905668e09528821b2f2c58f810d16a1055e3f6844516cd04360048163021a055c908887f0c16001442e915f15062a040ac8c81180e214c8bd96bb19fa2f8c18b91c11672011c0cc8927178602349054163963e058c19e8b5082c7580c43f8005242221740acca8316f61764bbe8b3882af21ec0048157021a05645e5410d870e630c086415990fe457c42f8a8119025edc9084157a42221fc5a88105163e2e3459c833d027b1af44ae41278a5e2fe2084c22b0c45039e5248c8913fe58f462c40c5800a2dea05fc231007502be2ec9044801321ec00440998d8e026405f407d83a201ba004c87f001202d45e99713280d012e8b990aa80132f2c01a887f00122d4442d8a811902061c94f400996aa0c045ec94070145001601a887910fe48445e58009000a5bf4073402585b212ca002c87900961a3c00288dd015e51cc316916b004a042406294df0fa6083c3924025a8e61a3c012944706ea01f468740c5815e012c08480c500690426316868f0e121802062c0090d1e02bc3168601093e0014025916b28e621fc46e887b0626537c00e800d092e503c395872503020c7401486a71216076c3ce8837107a03144af8a831502292464090312d662f02062c1ed044502be43f8009242200d4b7e8bcb0212217a012c8dd0d1e19040624005809602bc09380ab0d1e18b43008bed092e45ac7d0803b28e656040f78329065e)))) (q (q (q (ReplayFast.packedGroup 6 0x245718ae715a22b6c396847480132edc43f8021061e0e1c33b800916fa2c1459d81b70bb221845418c891346360483680af21a60b7c17c4009861e0e1c581800916f500860088ae5176e21fc020800500420614008802516fa2c145908b3b246e0d9c16b81891ff6007c5b4929909624ddc6529132804b00840088025009b48dc581402580821cb4002818511c221845418a49134600940db80090e8a1d0c58a8b2f06ce0b5c0c48122804b21845418c89000a06145788af906ce17640c48ffb1cb62bda010c01115ca004407b887f00422ee45be8b0516762b1c0db82d710c230bc7454021802203dc0108abb15620024561402190fe004407b802116022de459b85d905ae3d42010c01101ee205c02086f1004213dc4308a83150229246448157004a2be457985d92402260c1728006804b21845418a4902ae268c39681b700121d143a18b2f0f520b5c70090ed1f31008600880f710c22a0c5448a49191227bc0ab802115f22bdc2ec8e150962004c28080630be500864308a831492055c5448cdb13461cb4002843f036e0024012874516ba38042578020804b21845418a4902ae2a2466d89a30e5a001421f888f001206dc3a28b5d0e8631d480884af094a09fc15d83cb004a2672020c87b00aa010400280f1009a237c10a40f1a42203c401a4091881a2a0c5448a811492336c6408c0702ae347c04840f18082001402a83df026a0044022887910fe03c4b18832f02062f2a048c5e50bce0b740a883170632078c0f08091055d054620584092b9e1c4cabd88f882072eac08186ad12ba2ce2081c6ad15a62c8458e8b0f156621743968a831516049c99f8a49147a055c0b690a90f5263a43a04041806a21e40088ae51796001409a887f10f6484421f8b1f06822eac356895d0206010459741278d6e1fe468940418d5a217c5408c8111621fe4c208cb71506275c2ec955b0742128433480e1057e01040934135806a0854002805524220d74078938d00b2046208fc00506ba38741ef88df002211e423e82c927f104661bd8b7a81e300141ef88df2c6240645d1405590fe004443c94c3175621e443f80111796606459c4021923e004c4cf929a80230854008802110f20462010c055000a085400887d30ec24dbc43d82cb026a008443c81de80ab001410a80110fa61d849b788df05963f4c1b291e108fa36fc6504021800a237c078811e80230e7443f8021042a00440028153115a054400e818700aa05fc5c64187800a237c1ef8cad086a4cdc126817d1a1e1c1c999417fa4221af42ef887b042a0044456802102a219dc0bf40cd96420334563417fac06429c5014151800a237c0cc401190fe48440108215115a00441c3803500aa05445c48b17265e2cc20a8c021242221ec2ef86bd2609040e590895d1675004600288df07be0dc46568435266e21fc0a88d0f0712001416588df0eda34ec08f8ca10021008601a8005042a01541b2810302fe21ecb0181c10de2054c908809716f62edc5c68b3916ce1af41028b0303b60b5c0108186840b00141ef8bf283b72dec04b86f12c062c0c16b8187066252c20e0c21510f6040c0028365006a22b416588df00aa484404b8bb717562dec5c6960b267208145b384f90eda34ec0458ca1238e36849e783f501e232dc05b86b482ff00141b283d308323682081c005006a085402a887b10fe4844b01817f0222040c5818b8d16722b1416b834f2369040e00283df020505fe002821510f6580c908836510fe01540bf8b03171a2ce4b0585df2d0642945408021032906660c281c1023905fe00282cb11be0f7cb1896e90fb20042066c40d1da50156002821511be0b2c43c8055019a1f4c3b0887b26de046409a823903bd04d600288df0fa63f4c8734119800a237c3b0887b0fa608a468d405590f2001446f83df06e210d4656887f266e0544687830711560c140e68f4b315a015403881990711033610a8879026a05fc06681db1795033600282cb11be03c4319837d0472033413d80050c66033408c921110fe21e446f967904a20e2431184851a92228c83b40cd800a237c23e84831942228c83b91d10ace033442585351b49076e01a8005042a484409a8237297200141b282cb11be2eac3568c8d22b21fb41fa847d09060c9c65083e3201e076a11bc035242221fc09a8879070e21845408c8117561ab4bb8417f90f22f2c09a817f006a08dc00280210d4a484211cc179023d08de43c8bcb042a04d49088f770efa205c5bd8bab0197032c42d41df800a0b2c3b688df1a7632847ad93cf115662c415198f682ff484410a8f7716f617640bf8b02826b001410a88df02a608dc0ef868f0c5a51ccb408601047204d46dd83ea84731bb41228d48846f00140c280f106fa18e40c486711df1077e908821510f62dec002803502a61bc40c3887f10d5061e2ec960313fe243c4f58a83148e283c43081df030e2b0c6f48b00830f205c0fc8b03015e20340c3834f181e2ae47a0962883bf077c5824229800a0b2c46f845b279e4dbc15185c9194223bc77c422382fa108c241421b9c861202082c62d020908560228034841f2c540038ab2808b21e4022417f96f6379456240ef86e605fc03d80ee84034e2c6aa41f7898e0902022cbcb24220114356887b1dd507be1ae96e9073e4f9426191e120120aa20f3c26f20e6) (ReplayFast.packedGroup 6 0xcbc5819237069e1db416580b51102234c2128c3728420e9ca8a9475159a0ae456340b580422f2c04e96fd070e2c0c91b834f016a05e456240b5813a004458196fd246e0d3c5d580af05961db45628b8d2c1601cc2eb91b1146e2a9413140af85d60ba46909706813b2dec031cbb71606010642f8a83191233244d180211b5e018c04e80408147413c37e406390be2a0c429885500c5027642887310e5e4114089409191d20614ae1826a811f0b2c53a88e906ca088c10f81ed2722454ca6d4011802200d2041c2d72a8901ce165837d04f1018e5248c89199236044ff8daf1f6e02e2030c0ab238e09aa008c01116f5008e1e38cce80232edc581801100422d9c258885b00462a0c42887310e5e29246448cc9322659046d78c0a8047216c7258a83151206c40dc8a491912039c4f785590046385a027cb8d16ce175c99c40119606013c030802100c6217468280110c9e172c572876d003256fc29184e91b6249a47fd8b5080c32c0c027806300c20082031d6fd246e463cadf8e9d1ada339a020c86115063604020406190ba3414008864f0b962b943b6801906c649a453a8b50809f013c58140558c6a172c4e1872b0e1e454a027c0211436011642d8a831b02010442888532361010642d8a83199236bc5248ccb27fa245c52190ab05b6446c17793b2804300145e44011836e426c5418a491992268c6c08daf1f6e489c6fd891722364262004c3d10435001610a800500220f7c02080090fa60d44cec8f4b0592074c6ee83ae802300140208009242221fc43d88790de2004421f8021250e1a3c08a804f1dee3be402280a3020a1e7466a80c7010602d45e58b39013a01e4044810f118a004c2ef82cd0d7a0d2c16b80730e661cd402a88bb154e2a944d28d6114aa41c497e86bf011e29cc0c840558822103c490892332be262a027c0410012008408a868f0022045a010c215006a21fc59c8021009e0e1c0308b030012001402087d311c221fc43c8185254e3d2c16484812cf20fd402a863907261c1c37f8625011621845408c072dba2c7a030c041000a00840c28009009e0e1c3e98ef90ce218e45818055a42221ec58f88791786025c5bd8b8d179603a442f404f8022002402080050fa60d4400f921111c200840c2836725323fbcae181890076115c0e286a7064e022c581923710c22a046af903317190086908887f00422bcc5978ab5004b17646f2402180222b940048041000a1f4c1a880211e96094c90890fb002203dc4308a81150621ec58182d72d0604dc5b340218012010400287d3002203dc47088ab074e218454189a316062dec56282d7045d002601a804100124844002887b0022011443f887926b200940108bb916f22f0459b8ac3009e2c7402a8060809f2b8c1ab85d905ba10344308a8315020afc02790ed1902301c47e8d1f28ca48840f1892680c30014cec845b2d024d640088e1d06ba0184cb993f909ad009600283df00221a3c48596811a1e1f640408469147e0c2a010c0050082002443d804510fe4d649088011004a018c80a802115ce2b6c56a8ad30e5a1764a654063800a0154030845b33b100860208009008a001443d887f26b248440108b3b165e2ad439685d910c22a0c5248c89035e055c1ae8b0f057e4b64003402180820024022800510f64d6490880211e96015412990fb10c22a0c5408c891306018c5be8ac71642013c003406390c22a0c64492011bd60b941074021808200240228025000a4d6443c8817242221ec21f99d90f3a116c030886100422a0c54088510bb22924603874316fa2e1455d8b15012207f4a32402180120114687810f0f3a21ec4308a83150229240104061800a0f7c08f80c10842454c09f402580120104022800526b201840128357158901860088ae4804b01040048005008a4d6443c887f242221ec4308a811abe009402a8061161e2d0c55a8b31012a4bf2030c861012e01849008bd3171e1af40664061812e0b74ca78b1516522c8435e810c80ab1a54002935900224e341ae967d27165f5c990402580820024002804526b221845408d5f1506484404b88e110f621fccec8d0f03060404353802516762cbcafa872d06ba06ba012c0450082002400299d91a1e043c3ce8861150629245409211012e21ec010c9831ea2001442982dd05ca1d0c3a081a9036a446c70e8b14801300d45db8011001200140208045022203dc43c868f10fe2c0c01090f90c5a009402c86010cee127c572800510f606dc17c89a7184a42c43a2872d00c241f2010cb03002200240028041008a044407b921110f621fc0108add15ce5f841914021802200140208045022203dc34788e1036e015442888550042328a02ac011000a0104022811101ee21e443f805520fa43bc9004025800a1a3c470862d004a343c45081831b761cac8a9883d076901560db800500822384347887f10f6015459d872d10c22a0c52489a30e8a1d0c24f879d0c0e22ac02c83a71cdd01560db9211000a0104088881710f61a3c21f82d700aa343c0c18d7b10c248045418a8915022b1c5b489a319b6357c8088c7521a609fc5c786bf252a1c4a02ac1b7000a1a3c47081cf1155009634780050c5a180487c9681022223844558ef907c6053c1f5898708b1002610a887b006a002490840219492268c0b1874480130044010830f070e)) (q (ReplayFast.packedGroup 6 0xcbc04880f7002202bc0784017806a0024b7e80e7002e03dc3b082cb01ba0584586812d013a2bfa0b0c009002e286a06ec0dd160504be0f5892a81bb005c06d80f10011019627484eb23c2599200bc0e700125bf41c3832f01564bb403280dd161a04b457f94c30ec20b2c00b809d813a216a06ec009070e5bf497680ab00ca037405d80e7065e205c91b8017025e04548308b76825f008400496fd087e0e1c187918d168604960e2885a802f365c1658761015608cc31590d523c21674276858f10921f8c120801681e3061c6c740e79606004406e8a1b0011037600496fd070e0cbc1d24065adfa0e1c8e38065246e2bca06cc75f0c5e12e426691ff025e148c2e381908163217c03bca83199205e202bc0fd0b96085462a8c6503060622024c17b06ce061408386da808b13a47e34009806a008400480f1160500963548048801300d45818009004237dc5a8400997962c0c10781e3001200840ed881710be2a0c5408cc91f6e22245c68b67178601140f6400983b6083c02b8009083a01dc05880d90246009408f40d9902e217c5418b7b19120f2496740b18dae05f44748639015234ac39281610b9204940c440778dae05f4474862d1d9e1c944bc97be801300840f181db041e015c004807710be2a0c6448ac50a4e2dea03bc8e9030a017cb358cf28013015c47480770c5a0e0c07380090d22259c3f182c910ba2a0464080d901ba1c0c38c96870fda22cc1fa847d01620dac2ce90c081bb121424084190161036647481852e1e33cc240803b22a60362004c62d070623a447d91ab0c0600ec72184ef05860374004845881cf18b4474876101ce0b2c10888fb2356180c0048d9883c7008402b807702ba076c10788170452086c0f1422982ba205c11481e396f6078c5c642298ebe23a410a8229046e006c12c822f2a5e11acb914237842a18d40ae875f0b9623a42908d1109d6062401d82c3001108be474918f030a33cc8a94229842a18d40ae88e906760b2c53a8189030657a4004421b82fa23a42e5821a83c7078c42f421b8dae18d4394421192ce0b2434887e305fa213c7e986ff09de4302002c62d0c02133c8d590f904221b4c0028d4904861f147de879b2a6a5d4a10ac6350b9623a49b587210306454c3f182c30665076e0ed8034841f00d4010820590be036cb6141fd8f8a03320f1c1e3150507b643a889083cb2df405e8b8e81c32a2c51e8a811902341435688b1308203848a18dd1095a0aca0f1cc891bde114a0efc0bd17190436597810d017a2cc20edcb03167246240104057806a015c0dacb51004237dc581405796062f2c02b91c500422eac42e8b3903b622245418a81199232047db8bc3163e32bcb1381b5122d076e21f830f10be073e06d81c59502320435684a3196d015e581802110be2a0c66480572ded03e63ce889080af2c0c0108bcb00ee07143b082cb01b6217c04e8baa801f10641b2876101f23cc417e93512b02015c3a9800f099e06920e2c85d03832a0c8c28b38837b23442128287100e38c20dcc79d241102be0578419036213b4b3241b79d9a4f4449141b59f6a57b20d8d99d2972628a03bc0e9006900160028076835f00141b7419b800a0d6a0ccc0050621065e002825c832300141324189800a092a0c3c005050105fe0028292828300140a04179800a5eaa005c005001504e6002813882db00144fd4163800a4a220abc0052a05054e00281bc82a30014c81414f800a64220a4c0052f0105160029468813f001404f413f800a5a3a09bc0052bad028600280a0826b00145934131800a2d62096c0051615048e0028acc823f00145c14117800a2f5a08ac0051765044e0028b94822300141f8410f800a2bb2086c005168103a60748bb6813b1ab404e4105910209b2081c7bb1d5103ee6af8c8125f2144a078c85d15064614aa240e980422c0c42e8a83268246140cb8b3881cf23a407340af8c5a52e405740e7823a0514a9740cd91d23ef442288470b8617b202ac5cb27ea015205cc005177e205c5e8961907e62334726929f050a1604903814922e902d63db8ea8815f454c31140a7980e32042068cb5116902765458a3d150232045418cc911221e7413140739abe32042ef86bd269226dc97c98411ba1018e54085df0d7a1e04a5340459abe32042ef804502624bd2027d17b1d9a39ac39b400983060022022cc8100323b349a440199abe32042ef92f526924be494a828d1ba1004601a8b7b176e004400c804f00420114b7e838700c603f42ec8d8f1992358c6d78a4480c70d3c91b834917562f2c562809d10b602f40bc8b8c808b0114027c00516163b9c583401996f62edc0088019160600846f88bc48083164c4084019976e0064581804f00820e1c91b834f00c22b1200ccb03003201045db401996060e1c91b834f158a193c0c28179014e321400c8f09171a022c02c85d701f6365426d849f0a3616fc2e2803b03ca00bc09689f0802300d45bd80050022205c03196fd070e01cc5df8b01069e2b0c42d906115060f0c8c280b925da2cda039c0632dfa0e1c0398b03004202761a7804f10b6332c5418a89149232248c289ef015e46c42ac8b2d25da2ae2039cb7b013a0e1c00896fd016a2c0491b834f0eda0b2c561819b00e602e45e088d31ece0e1205cc00517162ea4a7a8bbe816b001404e96fd070e) (ReplayFast.packedGroup 6 0x2f1202ec00110ba2a0c6448a8106ba02445628007014a3aa2003c5d9259e260c02e8006819b000406088e906ba088c065c79d2e8e3ef442540c7800218d48b595610211029e0468020814b0554ba3408d979621745418cc902922edc40b804d10ba2a0c6648bab16f63aa46f3974701960552026c04d0041015647480010c5a65d48b5805523c2108436988fb2d420fac34681c72cad015600080c106ba18b4cba847923e200b421883eb0672454a026cbcb00aa029c42e8a831502301c640804d0c16029459c953b00122b9458f977101fe0b746009465215a1b048e08dd103c202345fb90ed11f101565e5805501872ce47728b5080ab0004026808f0c5a45ac053885d150665d41ae8b392a762edc5e292eb11d22f0c7dd8fbd019a0154034408f8c5a085c301808f0c01029e05380208173045c0aa80b8816b00040e681c312ce042a057c0010596107c1b8862d2c7610d46ac85c90d1a10c4214817d11f65a1c9c8821e814f2f2c42e8a81015e013459c862d014e2c7a057c04d0c5a2ce4057885d17962a0c664953b19ba00045a881f3178902be026885d014b2a0c524862d042e180424f81552e4d023e115916b021257e40a181551e3e082418f404d809a0084029cb39179621745418a81180e32045db8cc91b462eac58f9771020649e47d982dd00a5020e11d89f680a71adc8e08c10809b0084029885d15060c3c5a8806501060132044c02317820bd45d44083979654ec0708baa80f300040f3900480cb00041ae804080a73b9459c404d80a62d0a024c00106be01060aa8bb700024bac5e1402385ce000601a81b5000200d2004c4112615000601080010012008c1978387160648dc1a78ac5030a01245e588d51102109448888850d92571416286db23ae010408840498002008c1c38b03246e0d3c5628061171a0c3c041843f10b62a0c54091851902357c9d08b3901b61af42ef92f5308242ba013c22b2b49008e58181b3004622145e54023840a008c5c686bd1a2608140118b8d0bbe020c3fb885d15062a0466480b524463edc07d40238366020c0138205110a2c7c5e5885d016a1fac0118a83150233246408c0724464f4c8ca8c10804f06cc1c68083000210fc004830f110a4bb45e58ac501b6009c5bd80af11122174572970517862a245408d1303363b7c64087eb0d8620747fe82ad082d009e2ec8e78802b19041f640038d8e104445a400180422c0c001800101062b945628139231606aa001cbab0106005407e8b03115a000400194d501d2217c58f8ac502722a0c5448a8115160b543ce87b90f421edc6448cc91dbe301c51e85271f6e16a409d8b7b02b23044c168f97249e2d9a00acb0317562f2c000800329aa217c5418a81199232047db80832446474c58f93d31f6a49ec608400380062c0c442806480072c0c5d58003000247140048bcb061e10fca6c81cf0329000e0008a1b1796000c004885f150232048c4960b05222ce2001cbcb175603a41878001087e06548c481c5167210640d89665041a08fc276804521020ada000c021000600540008b0315ca462caa2400197962eac581800101062c7c57282d510ba07ec0118a81131e32047da91d3016a304200ac003002a2c0c4428027166a462c5704027800600545819237084a03f41b38fa310be2a0c54091851abe43f45984015800601345e5801500124bb403c885e802b5974001c0211756023c1c68089160603f4024838701d21ce40fc80bb087e020c42f8a8315122a045458cc913de357c51e8fb71122306c44a8ec70b521edc01389011236277c4fe895b122a00540618b7b014a000c65c8b5f0d52413497940c390be2a0c4eb8c890bb2556c17685ef244a123429940a58e7217ac31983ed19722d9a047c08f160502260108b03175601240048bcb087e02ec1c38bc510be2a0c6648fb7151628f45408c812446474c58f93d31f6a48a40218c10810700245e2404980922c0c442808e8093012458140798ad60042029c1c5166901265e5830f087e2eac42d8a83004246140e2816a80232a04640960b1161003e5bd81df17550026004814b0022003c5818009070e06f40248ae5246e0ad2008c00902960044004800f1606014c91b803480a700241c3832f11a6109444282cb186e120c09b8129034900460078b03110203f400483870022580c05296fd02825fcc06198e30106031c1a38a9900f2014c84e8088814b00d40078009070e10944698881110a2c0c197834f246e0b2c61b83a7026e054400c8123158e0ae456140198596234c7d1817b1ece5d7c052400f806a2c0c0078009069e48dcb7e8ac511d20b2c004838719ce04740c291e1104e170c3b080110c8a57a4395937d2d0d003e01a800f1605005e05e885a801f00241a78ac50032002491b80172dfa0e1c0078bcb16f62eacb0b8020813b043459a400f801e023e01080658382216a00cc009246e0d3c00b96fd070e004400c8065158900665e5885b1506008400c8bb72e8e580c17840198efa216c5408a83102e461459c8b8d16ce006406d40658eda03aa00bc0351606002419780172dfa23a41c3809101ee0b2c1118817069e048c04e8761067604bc06e81dd00ca00741608fcd22a600ec01790610b860874b9b40658b9618d49fd8065011e1d4406740dd8ec205746b88180813b002400b96fd070e))) (q (q (ReplayFast.packedGroup 6 0x2a0c5448a8119923b7c0aa80eb99022f145bd972f1ffa49c493c90a9206e03860bf857a81bb00041bc810b119221742678a83199203e403ec00119c601f43ac4063887e217c68280eb0062217c5408c810012003e0aa833e801300c459c800f10ba2a046408009102e3aa40318b8c80570004060835d1f1a1d7c06e801b01c200ac1ee903923e213048f084e70a3903860008f8d01ba006c3af80c111d21f8c46484450666132c161851d247650ca026c00111d20d7406090190fc62324267868d31de181c2b996c90a6e1d648f0830308fe199423e403d811e2c6a007c00700622ce442e8a8315023324640800f007a1bc402680ff16f649e481b81550bae3b6c0018bc301c2124c3fd83c081ff0004474821702aa042c3f180ff31de072c267900d18a6313c164827d047a04bc2e1803b04625312097c8e90f7e05bc39040ff821603fc3f1812f0002133c263874f1d3104be00082170eb2181c57e96c90b9208d450f410b8002085c0c183dd010204cc30393cd03ed03fe2c4800081c322cc60090a909262c8201ec03101c2003e000885d150232040188007001e23a406080df01ea1f8c464803d043203cc353822d046222c48f0803b0fda0b0c19c829d054903d600088e906ba00ac0c1821d23e20cd48f0403d80023e3406e801b02aa1d7c06088e90fc6232419984450432132c161803d0ae6165440a40df800203041ae9019042e1f8c46484cf31de15cc06f8606801f00c4003804710ba10fc00740b78ebe037405b801b05c2000406e801b0ebe0d7462788c92cae40e4260852328e203fc3a940dd80020d743af831a808f00041ae90190fc62324267823b1dba03d2022c3b7122e4da40fa8eb480632ce442e8a83150233246408c0701ba002402380312ede1b0402282dd081a30048e08ffd12461df493f8dd0808b54ec5914031800e2ce442e8a81190200c406e80470216065c000835d00c2517442e8a8319921ce43be80452a762dac5bf87cd24f2225444883b726d10116000806106ba18d4163916b00363554ab084c1008a188c28d85bb0a7a54e438591e1276d01860008d8b00c21052085c0a1044a0fd4078840d2ede1ab458d40f180020d7408b88c9005a11e486b8cb301664eecc5681d132f9011e00080dd0062217454489ef150633243058b39000e1ce440b8f8d01e21bc4048804700362dec93c8895112217641db810b0f3a04bc6be90610ab64da4607878113c6281c5b38ae50d8205a2097c8e90ebe18d42e58333088a148416194328217205c39c877d052e35f2023c81710ba2a0464080090c1602ec0239061162902460008f8d06ba0304048945d09a2512c6aa80b3032e1f140fe8fbd0e9e5a1c2dd85ec81bb00c442e8a811902182c003810b0de204bc06e8129800208ac1ae8027018e5174094802b07ba08749cd981d290e66f4037814302aa05b411f8f1e82530004013835d28ba08ac464821902aa3ff41fa832702525a7a097c85d1502182c08586f10062001c06e812d80023e34115835d004e0304268944b28ba35540e983692e6e2324094d493046a050a085c85d021605545418cc9029d04760aa81d8822f00041ae802907ba5b2cc0e99b2821700c442e8a81180e32045418cc91672001c40b810b17565dc458f92791f663aa435b82dd1802470449188751ba1011e5408c0719022a0c206804682230c14000410b80023e341ae810316ce2b9466783a727360c1402c81a903ce1c6c5624109800200ac13792cb03ce06847f7823304121d6400693e71b6a050a081c00106ba3e343af82ff270a006ca258d55098213a40228c550ea6147411f8c4f01ff20f4195403190ba2ce4003803101e203dc07dd53b1789012e00084cd009612e207bc0010c5a65d4ab7802d11920f6c0e988e90fc60b2436c827d2e3e31441928afd22a6310c2ff88fb2c2620fa074c00106ba406446480e901ee01bc699819681ef00048ff857105a103a6074819681e3341421f80eb9756023e01182f48063001c041885d151628f45408c811506332459c8053011e2d9c5d580eb178a4aec0188e8881d721745408c811672001c0418053011e2eac7d98a83199249e460389bf102e02f4bb88b1f0d6e0b742068c012382096c6e884951821023e316822b011e085c8d586030c46091427740e99b8e0002062c023037e4a6a05ec0011f1a020c1ae90190fc62324267823b0c0e63bc15e409980020236828939a810700041b986331861014e00084cd0972020c025cebd15f9001e01080c300422edc5e5808d000e03a4029808d087e001c59c8b1f171a2dec04c82dd081a217c05e8e4100962a0439680c480a70234003805301d32ce458f813d1719014e000808d000e014c10b97a72c3501360268b1681cf0004320846080a7023402940e190be029e5408c812c165dc2046cbb7000e2ce45e5808d00022e341ae885d15062a04a9d92eb00e50236000835d10ba2a0c9758c1680bb00041b8822b13864fec0d68368800f00840038bb6809b103416e8c81180e029c374400797960234378805d009a182c59c8b7b10be2a0c5408c89199203746d180072a76114a06ecb39163e103416e8c81180e5dc4053d1c119fa029a067c00111d25d1c1b882cb049a088463580ca814f48e4496405d8042030c5db804d014e2ce45bd885d150633246d1805d1d76) (ReplayFast.packedGroup 6 0x2f2c8ac90610d7a2dca02fc00100f23e34165804111d2001c197805f32ce022404885cb0eda017442d4091800201047c6805f0112001c03c82cb11d20cbc00e885b049a2a0c5248cc911260e9cb0e843502fa59e421e8d250546087c1d181a92c066192044c001059623a43ce93fb003a093406782310195017e00080791f1a0b2c02a804111d2001c19780ad083e339c1ff83f5074e313c10c85c901e61a9c11880cb05c501765418a811992320444983a701110156000804111d2001c197805d00aa405440980ad0c72061400f80ed0152017c161848509060e9c62783f5040e19c202ac00100ba01044748007065e030402a80a7012202d4034885b17ea1e740b180cd108a0b0c401813a816b0004030801b00aa18d410d95612ad602d40d7856d189e06241679582816b000431a821b2ac2018400d956b11d2270c47d915323c2487c8f884bd1aa902be5778357159d029e02a812d020d022642693d908f901760208817000e0cbc03c805d0112029c08180c2814f000404482cb11d218b4cba80b5015e087cb3c8d2502fa3b3cb744089800218e40c28ce707fe02240af843d189e172455f867080bb00047c68041000e0cbc115808900ba00740678dd480bb23a402e408980020cb41ff4079800201041658f8d008b03346ea4041808a01045e580a710b5011e0478bca808b2f2c5d58045087e216c682808e808b2f2c03c8041087e205c00381370e72011c42d8a8319920224084810d02aa0794b1380a500890226000804100f204dc02380b710b6034c00f8739087e205c05d80ef1192153c59c8bab008b2a0c5408c81199249e47d980890d6e011209ecac5014b0d5c572407980023e340834043804607e4187843f000e02ec1ac89b91376216c4b48a8315022a2c6648c81147a01e40868fb324f205cc0218c0f1b462eda03cc00128560e9c0528892808310fc00380790082405405d885b102605041bf813c82832b841a08b1a827b010403c8007202a216c5418cc9167249e408387391502320405d843f102e3ecc04486b702aa224402287ad2e7a2c82022c891008a2252083c85b1506332409c404180f2205c003812b0176010483081411796251409e410386862c7a044ca811902082a020c0011f1a001c197885b00822a0a03cc43f102e001c04481030002216c5418107017601e4ca6845307ea2e1409ed33f16ed041e42d8d0502122b14047835715dd040e0008089000e0cbc083813700625174a2581031aaa021442d8a83199204f409d82c31ce60caa09ec20d1ed104de42d80651505042657083571581041e000808900f24b2c0f3810710b62a0c664815531c6595c3ea81088113000421f8f8d026e216c5418d051912332409e80891756023c0a58b711e5a2e120a5c001297204ec7c6889531c60e9c40181ef2735050600086332dd24e742b6892e827b00047c6885b00922a0a09cc15531c504de00094b902763e34165876d323a04dc09c413b8002628c0ba41398b82200c42441378f3a3752085ce35028502665418cc91912042c44a83a7013104ce00086070c061d3c62940e58f6e1eb45e6407b800223a41b98ddd030a0b0c164833508fe00ec0ad823101ca03cc03d82f282172e140858b2e825f34145e5808f166a54ec5d7410baa762dfa083c20d24bd0416474817d04620402003c007004100960b38b3c800f00940038861150607fc5e240ff830a18e440440fb800206141b988d5084a0144488408d800203f41ae94671a6a01d4045808c81bf0aac44840dd800201fc3248aa281af1bf4357904e819341845bf40c780020dcc03f830903a640646c88ce3099e0eb2046c001112a4bcc1d3808d16e500960128020818b1d845998000817b487459740b388c602c68308b7a812b00041b09005285601fc0e581572642181c2639350810f56dc000405780020d8407e819917c100960588001017a3e3421f8007110203f459c8bc315ca031c56280250de205dc58f82dd00ae2d9c733801315062a045458c071abe25440438b7b01ee2e349aa81c9012a1afc20486bb0191021e6648c890bb20afc50b92d280af00040bb8b1f018e2b147c680fd0ebe05742e58b7b00ae025c5c68861012a3294540849f1abe382c0cf40258002001c05e80c7158a3e34572888117862ce421f8739102e03f47548bab0f5a1ebc42e8ccf15122a0401283b919b6301c5c6992f181e02cc043897113362c7c5b38013018a4a6c0c7902708124992063c00111a60dcc063818503aa041c24191f10db60a6c0f494ad10621d4a063c0bb11022f0c40b80fd175621740128a83171a114c0418b7a8187418455d4087817a001c4308a83199203e4000875f30ba31540178f8d110203f43a987550982072c7f38249337a093c0438f79007633ec40384eb0b82168205ec105000d02ce00088d3084a519c69a829f016639ec9c84063800234d4212817711a6062c6ac80192dd2035c21840078042030c01080071795009e000835d004e08ac06381d12f7a52e4b2b93bb290e5d6c10c91fd028500c606f8009817a011a003c00700122ce407d885c800f2ce400480070061000e0019037080e2f12018c15527b9001e00080630012001c018818307ba607442e8a8119020554000802906ba3ff41fa8f15247a11e2018c001000e2ce4018800900c60374464854f10ba)) (q (ReplayFast.packedGroup 6 0xee4ae68059259e2ddcc7d80d72dd900f6010803b00062204101403b8002000c4408f8d323a008201bc001001e001c0158ba10255003e0008003000e0cbc69a800f006e565c01540378002000c007818b000e0cbc212942128ce34d480c96e900565ef41638b3300f25b242fd82130542026ca7088d5044500ae00e802080173014005401d8006006642d8a831992037a007c0010046000c003832f084a508469a808b061e07e421f80fd017602ac9a883591372003c07d801910b62a0c5408cc91abe2ce400580c9112249c444a87b70772303a00cc0011a6a02ac07d808b01fa2e8442d8a83150233246af80df0015003e0008d8d1fde00ec03881bd00c63e3400c817b09b24022001c0070006003c02d401580aa2d1a008cb5506a62ba2007c0070006017c0008003001e01ec0e897bd028a01643ac849f0641003e00180410041000e00a800f000e000c008802b003a01a4057885b15062a245408cc91dbe3204938927924f654ec0aa8ffd2e5e42a467680e08023001c55a835715a9003e42d807b000e000c00a90150022003c03480af00562a0464080990251003e42d8001000e0cbc0158003002201ec00a901528ba028401b8069015e10fc540812f1902003a01bc001022e23240788d551ab64782013cad906822c4a00fce8f15b5005e591834115d1005600080030056005c056801f000e01dc409807b065e00dc0378027002a00040c2814d270a18e4077847321d2671a013c0030056005c003807710262ce421f814110b600f408e4017804201ec0148017002201840134029800223240148d90802f000403d8011000610fc0158007065e2f2c05081171192010c00b885b1502320404e833f2a76055200bcb7f175e005c5c8404380024354a2780ab259606840f382ff07ea035418284cb12d60e9c3ac86a703710076564835715d100460018007027a0084000802b0006001c1978011003e010c00e808310b62a046408a83199202845e5806f2c562ce420681d72856045c7b78ce2808700040c293e8803b008400e802b087e216c0978a8119022a0c5e58bab16722e340328d7f163d00760008007065e054a008c11b0001000e0038003004204ac001801117960056015885b15062a046408cc916722f145c68b1f24fe4aec7a98ced12450046003801100060054197801d179600de015970510b62a0c5448a8119923b7c640976f1ffa4ebc93d973f0f423ea459c857b03e90076000863903a2061400e87cf0eb2159c2b684c50e4606348a9824700cd00760008c4f286d00560008015000607e40158007167204ac5bd807116ce008442d8a83199249e4011885b150633245248bc5176e49ec25887b10376470a00ac0030022001c0958e2d0001000e0108001003a0054001981d189e009e2a7802b10b62a0c5448a810132332476f8155179603ac59c401d802a000c008802b004e216c04c8020802b0004001981d189e0f741d3801100560054267807d0f3a470c0104003802200ac59c801d16f600dc0018b8c806f52e409d803704ee00845bd8bcb10b62d9c02181550405010e2ec953b26722eea00ec0211796000401596e900221a34003832f203200b40d3806b1672010c00e8165085a216c3168b8d04062a043be81552a7601ca021c00100c238b45c68b7b0007216c5418a8119922f2c0108c81000500f6682837f068600f2008c007008604ac0158bcb087e012442d801100425c14097815480f3133c218807c80930004024981d189e5ef40e88043011200ac0508bcb000e0cbca5c813b006e57e403c808510b603c49dd8a8107ea340c3124079827600ac074823b041208cc0a14049805610fc5e58bab10b6341454180791502320452a8a491796012405c408980020b1c03dc02b10b62a0c664814880f3023c01040438056010c42d843f17960084097815511d9010e0008043303a0e9c42d8ccd0041010e03c80bb179610fc5d5885b00420dfc0214079800200ac5e5843f000e0cbc96590d50156365c1fa885b22b22a0c3538cc90c5613b40109729025e5ef409c4077821e0d0409a4069821e0d5c091405fb25a2d4202ec131067a04d202dcae506a62d4202ac35315b501160988353021d003604a8001000e0a64a15900502ae04fc03f832f1462003402d40418002216c5418cc9008239cca15402b805601dc42d4041800e00bec728b50805700840008817000e010402f802b005e405405d841f016100be015805f102e001c01780a5016100be000802f00be015400380af10b62a04541802b0082205c197804d014e4bac0398b8c805f0004020802b0176107c40b80b08057000402f8055008223a4003832f0056405440980ad030a007c017970f09060e9c62783f5040e17241c0402f8002107c16182c900f20da403d97cb01e500ae000805f00aa0104003832f018203d404480af0056216c5418a8119923204022802f00ba1f8c464968704321fb47bf80f280bb000406088e900d2033402e4045809a04e2015c007065e010402a802b012200bc02240a795c60d5c561402f8002022407a88e905860b2403c8369005e040408284710076082408540918002085c32080e70c02180c264967a8113000406088e9030a570c03c872704320da462782c91bb901e611680be80bf001c03c812b0002017c02a8041102e02ec20f8ce707ea) (q (ReplayFast.packedGroup 6 0xc3c0268109024a0022002c85d15023204001800500c22f2cb97800f00462e32007c061001e001442e8a8119022a0c6648003071a3ff4b4a843f000e01a40088b7b112a224403380e5006d004600a8003000a003c030885d150232047fe9695004e001c28a8bab0c5a010c020802d009601bc01e400f979600140078061171a21745408c8100065c149a480da801f00140088bcb002a17ac0098061001e2172009c00b0006005c013801f0056011401c820080232f2c002801500c221745408c811ffa00441fa8000802321740028061001f2a046408ffd2e0a2d445448edf150633245e18bc51f52110cb6240018016000c00b8027003e00ac022802500aa04445bd8011009211b491e800f00a200040508e10800b00145e588170006036c42e8a8119022a0c6648c89002a1ce444a889104ce00c49f1921d0ab6013c9b4400596f6001400d8013171a2f2c42e8a811902000cbd980238d7a036a009cbcb061e000c00a801d000a018400d885d15023204005803b02ba2d445628ae517862e345b380651d66004c01187f90d8a344a011c85d151625445448cdb00662474491897b1272433c9e1802310ea112c7e1403b90ba2a344868a81190234145a8806917862eacb05812700ca1254a0181711eaa0984608400580c2006c00a800b000600145bd801d01a20044021803b1795010e316804108d900460168011005100ee0018015003a002c42e8a8b151a243451e8a8119022a0c6648b5117562b14b4a8ae5178605c4158806504a90076006876100be272c3f1801d007500165bd801b002a002c00180db0086057431680048087006c5e5800b16a22b1473a8baa800b45ac02080050fc611b4346801100764d1402e401b8006205c21f801b01b600c642e8a8319923224001838d0bb222548308ea9243a3cf42ad80368037000c42e801b01b600c45e58a811abe002c2d581c88063000c00a843f16f6036c02680428037217421f801500c22dec07b801b0062010e5d5885d1a0a011a018c01500a62eac5b380691796217400a8003004e2a046408a8919b62b945e18b1f002612540938fb5085e06dc43a89171f86126412f401b81ee10fc001802700d2002c00d80171a0a00c4021801f008a018c06c81a900b21c6c5b3406980162b12033c5d91e7901962028c90809f013c48b406395de023c57040619112000a005c0211baa000c0ce800b178900f6754879d00790006134800080bf3574000405d95fa000202dd81d0001015e268800080ab11e4000405186560002024c8c9000101169cd8000808759540004041b2ea0002011c02300d900f6671800080771c140004039a8ba000201bc0232a4100ae668800080534e2400040279efa0002012ccb30001007e1ae8000803b02040004019860e000200bc3cd000100460e98000801f072c000400d83a20002005c00b110a000a005c0211796001c0018015002e002c40b800f00222fa442e8a811902003407180010c7201fc4978315099e276a008c001001e001c00a8817017602ca007c001000e005400b800b102e003c5f4885d1502320400881990ba1004600580bb0021005e0008377010d0056010885b150633241c78002802341840d1400f902e02ec05880011bea50aa006c0bb0161002e000837300060f3418380592c860464003c0db0007000400380030016003414c803f001e00acc0e83a71102051c06295370049003e006800b000e04c41aa8122801b001c007800b001a004400180451be637543d088811e6d00360018817000e002c007800d01fa011400a80bb20c10036003800b001e00345f4400f800200ac005800301fa001c0e88ba1001e017408f97bd028a1764113400f800200ac5d081d1002e003c000800301fa001c1978df310b60e9c541830d1912414200bc001051e00aa007c00b2c7e001a005c0010006001c197800f001601a480a8425002e23540bb80511bea11f200bc001002e000c007800700164054a33842500d20cbc00c801f20322324016885b247a2a0c5408cc91abe225400e83a708f5007e0008007065e000c007800b202a005ca338075180a00760008007001e002c0848003202a34d404580fd25e6064c1ab8adc80330004a3388d319d2520c0009467203223243f184cf06d9005e003800f0016000c00c806880170004007800301fa001c005801700ee34d413980570116045408992f313262a2c04f40178002002c007800301fa001c197801d005202b400f85d9002e23540c280271afa37cc24f83a720b63ac40904027800e003c00e8029003e000c05d8036802f0004003800f003a00a400f80ad004e000c07e8b39017610fc0a08037002e216c74f85b11baa37cc3e68a8b0d5e1ee41dc8a3d014500de07e881720c100a6000800f000609cc005801d10b62a0c5408c891992357c0468baa803b0004005800f0006001c197807f2ac60074c888b1e803b000404180dd00fe34d4a338029018e4d4426781330ac612740f8803909e5002e000800f000603f4003801d00ee34d4139808b0156002a007c007006e003c09540378042000401d8071000600dc01e81d1008203fc07e885b15063324021849f01f21d62021c0971afa2dea020c001000603f401b8071007600f40e880bb087e3754064885b0f3a1edc3dc8a8315161d646448cc9147a127c05e8895074e) (ReplayFast.packedGroup 2 0x1a8003110a00840008005002a002c017832f001600e40018017004e006480a802b27165b5402b4001800a0cbc00a800b000600340028007001217ac00a800b0006009c0579015083200040308092801b0a6401f800d00b600a41d384cf1f56470a004c005002a002c001838d003a02bc80a82992822))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h46 h51 h52 h58 h59 h61 h64 h115 h122 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2832 u51 51),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z963,Z3683,Z963,Z963⟩,Z1540,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z466,(R u125 (R u121 Z3142 121) 125),Z466,Z466⟩,⟨(R u7 Z1118 7),Z3858,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1637,Z2359⟩,⟨⟨Z612,Z3327,Z612,Z612⟩,⟨Z1309,Z4056,Z1309,Z1309⟩,(R (R Z1823 u44 44) u52 52),Z2464⟩,⟨⟨Z778,Z3510,Z778,Z778⟩,⟨Z1420,Z4120,Z1420,Z1420⟩,(R u7 Z1973 7),Z2703⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z2884 u52 52) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z3722,Z999,Z999⟩,Z1565,Z2214⟩,⟨⟨Z501,(R u125 Z3193 125),Z501,Z501⟩,⟨(R u71 Z1155 71),Z3880,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1694,Z2379⟩,⟨⟨(R u70 Z664 70),Z3380,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1354,Z4072,Z1354,Z1354⟩,Z1850,Z2482⟩,⟨⟨(R u65 Z821 65),Z3563,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1453 u61 61),Z4136,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2005,Z2755⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2903,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z3764,Z1035,Z1035⟩,Z1588,Z2260⟩,⟨⟨Z538,(R u125 Z3251 125),Z538,Z538⟩,⟨Z1196,Z4024,Z1196,Z1196⟩,Z1722,Z2396⟩,⟨⟨(R u7 Z700 7),Z3424,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1384,Z4088,Z1384,Z1384⟩,Z1889,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z872,Z3593,Z872,Z872⟩,⟨Z1496,Z4152,Z1496,Z1496⟩,Z2043,Z2776⟩⟩,⟨⟨⟨Z433,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z433,Z433⟩,⟨(R u6 Z1073 6),Z3823,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1618,Z2276⟩,⟨⟨Z568,Z3306,Z568,Z568⟩,⟨(R u57 Z1232 57),Z4040,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1757,Z2425⟩,⟨⟨Z735,Z3467,Z735,Z735⟩,⟨Z1404,Z4104,Z1404,Z1404⟩,(R u70 Z1938 70),Z2686⟩,⟨⟨Z900,Z3642,Z900,Z900⟩,Z1522,(R u57 Z2078 57),Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2841,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z975 u52 52),Z3696,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1545,(R Z2169 u122 122)⟩,⟨⟨(R Z473 u66 66),(R u125 (R u121 Z3149 121) 125),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1127 7),Z3862,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u1 Z1644 1),Z2363⟩,⟨⟨(R Z628 u69 69),Z3335,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4060,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1828,Z2468⟩,⟨⟨(R Z787 u72 72),Z3519,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1425,Z4124,Z1425,Z1425⟩,(R u7 Z1978 7),Z2710⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2888,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z3737,Z1003,Z1003⟩,Z1570,(R Z2221 u123 123)⟩,⟨⟨Z507,Z3200,Z507,Z507⟩,⟨Z1164,Z3884,Z1164,Z1164⟩,Z1699,Z2383⟩,⟨⟨(R u70 Z673 70),Z3386,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4076,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1858,Z2486⟩,⟨⟨Z845,Z3569,Z845,Z845⟩,⟨Z1482,Z4140,Z1482,Z1482⟩,Z2019,Z2759⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2908,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1051 u69 69),Z3776,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1599,Z2264⟩,⟨⟨(R Z552 u44 44),Z3294,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1204,Z4028,Z1204,Z1204⟩,Z1730,Z2404⟩,⟨⟨(R u7 Z706 7),Z3432,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1388,Z4092,Z1388,Z1388⟩,(R Z1901 u69 69),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z878,Z3610,Z878,Z878⟩,⟨Z1502,(R (R Z4156 u51 51) u115 115),Z1502,Z1502⟩,Z2051,Z2782⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3097,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1079,Z3827,Z1079,Z1079⟩,Z1623,(R (R Z2297 u46 46) u61 61)⟩,⟨⟨Z576,Z3310,Z576,Z576⟩,⟨Z1270,Z4044,Z1270,Z1270⟩,Z1774,Z2431⟩,⟨⟨Z749,Z3473,Z749,Z749⟩,⟨Z1408,Z4108,Z1408,Z1408⟩,(R u70 Z1946 70),Z2690⟩,⟨⟨Z925,Z3652,Z925,Z925⟩,Z1528,Z2086,Z2804⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z2855 u115 115),Z141,Z141⟩,⟨Z981,Z3708,Z981,Z981⟩,Z1550,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z480,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z480,Z480⟩,⟨(R u71 Z1139 71),Z3868,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u1 Z1653 1),Z2368⟩,⟨⟨(R u6 Z635 6),Z3351,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1328,Z4064,Z1328,Z1328⟩,Z1836,Z2472⟩,⟨⟨(R u1 Z798 1),Z3531,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1431,Z4128,Z1431,Z1431⟩,(R u71 Z1993 71),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2892,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,Z3756,Z1013,Z1013⟩,Z1579,Z2252⟩,⟨⟨Z516,(R (R (R Z3232 u59 59) u61 61) u64 64),Z516,Z516⟩,⟨Z1174,Z4016,Z1174,Z1174⟩,Z1707,Z2387⟩,⟨⟨(R u70 Z679 70),Z3408,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1376,Z4080,Z1376,Z1376⟩,(R Z1874 u5 5),(R u57 Z2497 57)⟩,⟨⟨Z854,Z3575,Z854,Z854⟩,⟨Z1486,Z4144,Z1486,Z1486⟩,Z2028,Z2764⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u57 Z2926 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1056 u69 69),Z3783,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1610 u64 64),Z2268⟩,⟨⟨Z556,Z3298,Z556,Z556⟩,⟨(R Z1213 u72 72),Z4032,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R Z1741 u66 66),Z2412⟩,⟨⟨(R u71 Z720 71),Z3437,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1392,(R (R Z4096 u51 51) u115 115),Z1392,Z1392⟩,(R u6 Z1909 6),Z2586⟩,⟨⟨Z886,Z3616,Z886,Z886⟩,⟨Z1510,Z4160,Z1510,Z1510⟩,(R Z2061 u72 72),Z2786⟩⟩,⟨⟨⟨Z450,(R (R Z3101 u122 122) u123 123),Z450,Z450⟩,⟨(R u70 Z1095 70),Z3831,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1627,(R Z2302 u61 61)⟩,⟨⟨Z580,Z3314,Z580,Z580⟩,⟨Z1280,Z4048,Z1280,Z1280⟩,(R (R Z1796 u67 67) u115 115),Z2435⟩,⟨⟨Z758,Z3491,Z758,Z758⟩,⟨Z1412,Z4112,Z1412,Z1412⟩,(R u70 Z1951 70),(R Z2694 u115 115)⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z3658,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1532,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2809⟩⟩⟩,⟨⟨⟨⟨Z187,Z2862,Z187,Z187⟩,⟨Z988,Z3715,Z988,Z988⟩,Z1561,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z493,(R (R (R Z3184 u46 46) u58 58) u64 64),Z493,Z493⟩,⟨(R u71 Z1148 71),Z3876,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1673 65),Z2374⟩,⟨⟨(R u6 Z647 6),Z3373,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1345 u59 59),Z4068,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1846,Z2476⟩,⟨⟨(R u1 Z808 1),Z3545,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1440,Z4132,Z1440,Z1440⟩,(R u71 Z2000 71),(R u125 Z2734 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2898,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z3760,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1584,Z2256⟩,⟨⟨(R Z526 u67 67),(R (R Z3236 u59 59) u64 64),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R Z1184 u8 8),Z4020,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R Z1717 u2 2),Z2392⟩,⟨⟨(R u7 Z691 7),Z3417,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1380,(R (R Z4084 u51 51) u115 115),Z1380,Z1380⟩,Z1880,Z2541⟩,⟨⟨Z863,Z3582,Z863,Z863⟩,⟨Z1491,Z4148,Z1491,Z1491⟩,(R Z2036 u8 8),Z2768⟩⟩,⟨⟨⟨Z421,Z3052,Z421,Z421⟩,⟨(R u6 Z1065 6),Z3806,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1614,Z2272⟩,⟨⟨Z562,Z3302,Z562,Z562⟩,⟨(R u57 Z1225 57),Z4036,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1745 u66 66),Z2416⟩,⟨⟨(R u71 Z727 71),Z3445,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1396,Z4100,Z1396,Z1396⟩,(R u6 Z1921 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z895 u66 66),Z3632,(R Z895 u66 66),(R Z895 u66 66)⟩,⟨Z1514,Z4164,Z1514,Z1514⟩,(R u57 Z2070 57),Z2793⟩⟩,⟨⟨⟨Z457,(R u125 (R u121 Z3132 121) 125),Z457,Z457⟩,⟨(R u70 Z1102 70),Z3839,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1633,(R Z2324 u105 105)⟩,⟨⟨(R Z601 u5 5),Z3319,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1293 u58 58),Z4052,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1800,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z771,Z3501,Z771,Z771⟩,⟨Z1416,Z4116,Z1416,Z1416⟩,(R u7 Z1965 7),(R Z2698 u115 115)⟩,⟨⟨Z951,Z3666,Z951,Z951⟩,Z1536,Z2154,Z2820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z965,Z3684,Z965,Z965⟩,Z1541,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R Z468 u66 66),(R u125 (R u121 Z3143 121) 125),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1120 7),Z3859,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1638,Z2360⟩,⟨⟨Z613,Z3328,Z613,Z613⟩,⟨Z1312,(R (R Z4057 u51 51) u115 115),Z1312,Z1312⟩,(R (R Z1824 u44 44) u52 52),Z2465⟩,⟨⟨Z781,Z3512,Z781,Z781⟩,⟨Z1421,Z4121,Z1421,Z1421⟩,(R u7 Z1974 7),Z2704⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z2885 u52 52) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,Z3724,Z1000,Z1000⟩,Z1566,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z503,(R u125 Z3194 125),Z503,Z503⟩,⟨(R u71 Z1156 71),Z3881,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1695,Z2380⟩,⟨⟨(R u70 Z667 70),Z3382,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1365,Z4073,Z1365,Z1365⟩,Z1851,Z2483⟩,⟨⟨(R u65 Z824 65),Z3564,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1454 u61 61),Z4137,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2011,Z2756⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2904,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z3767,Z1037,Z1037⟩,Z1589,Z2261⟩,⟨⟨(R Z549 u44 44),(R u125 Z3253 125),(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1198,Z4025,Z1198,Z1198⟩,Z1724,Z2398⟩,⟨⟨(R u7 Z701 7),Z3425,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1385,Z4089,Z1385,Z1385⟩,Z1890,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z873,Z3595,Z873,Z873⟩,⟨Z1497,(R (R Z4153 u51 51) u115 115),Z1497,Z1497⟩,Z2045,Z2777⟩⟩,⟨⟨⟨Z434,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z434,Z434⟩,⟨(R u6 Z1074 6),Z3824,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1619,Z2287⟩,⟨⟨Z569,Z3307,Z569,Z569⟩,⟨(R u57 Z1234 57),Z4041,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R (R Z1769 u3 3) u51 51),Z2427⟩,⟨⟨Z739,Z3469,Z739,Z739⟩,⟨Z1405,Z4105,Z1405,Z1405⟩,(R u70 Z1940 70),Z2687⟩,⟨⟨Z903,Z3644,Z903,Z903⟩,Z1523,(R u57 Z2080 57),Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z976 u52 52),Z3697,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1546,Z2170⟩,⟨⟨Z474,(R u125 (R u121 Z3150 121) 125),Z474,Z474⟩,⟨(R u7 Z1129 7),Z3863,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1647 1),Z2365⟩,⟨⟨(R Z630 u69 69),Z3337,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4061,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1829,Z2469⟩,⟨⟨(R Z789 u72 72),Z3521,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1426,Z4125,Z1426,Z1426⟩,Z1979,Z2712⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2889,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z3739,Z1004,Z1004⟩,Z1571,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z510,(R Z3210 u122 122),Z510,Z510⟩,⟨Z1168,Z3885,Z1168,Z1168⟩,Z1701,Z2384⟩,⟨⟨(R u70 Z674 70),Z3388,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1373 u123 123),Z4077,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1860,Z2487⟩,⟨⟨Z847,Z3570,Z847,Z847⟩,⟨Z1483,(R (R Z4141 u51 51) u115 115),Z1483,Z1483⟩,Z2022,Z2760⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2909,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),Z3778,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1601,Z2265⟩,⟨⟨(R Z553 u44 44),Z3295,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1207,Z4029,Z1207,Z1207⟩,Z1731,Z2409⟩,⟨⟨Z709,Z3433,Z709,Z709⟩,⟨Z1389,Z4093,Z1389,Z1389⟩,(R Z1902 u69 69),Z2579⟩,⟨⟨Z880,Z3613,Z880,Z880⟩,⟨Z1505,(R (R Z4157 u51 51) u115 115),Z1505,Z1505⟩,Z2054,Z2783⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3098,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1086 70),Z3828,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1624,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨Z577,Z3311,Z577,Z577⟩,⟨Z1272,Z4045,Z1272,Z1272⟩,Z1777,Z2432⟩,⟨⟨Z751,Z3475,Z751,Z751⟩,⟨Z1409,Z4109,Z1409,Z1409⟩,(R u70 Z1947 70),Z2691⟩,⟨⟨Z926,Z3653,Z926,Z926⟩,Z1529,Z2117,Z2805⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z2857 u115 115),Z161,Z161⟩,⟨Z984,Z3710,Z984,Z984⟩,Z1552,(R Z2192 u44 44)⟩,⟨⟨Z481,(R (R (R Z3180 u58 58) u61 61) u64 64),Z481,Z481⟩,⟨(R u71 Z1142 71),Z3873,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u1 Z1656 1),Z2369⟩,⟨⟨(R u6 Z638 6),Z3352,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1334,Z4065,Z1334,Z1334⟩,Z1837,Z2473⟩,⟨⟨(R u1 Z802 1),Z3534,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1433,Z4129,Z1433,Z1433⟩,(R u71 Z1994 71),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2895,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1015,Z3757,Z1015,Z1015⟩,Z1581,Z2253⟩,⟨⟨Z519,(R (R (R Z3233 u59 59) u61 61) u64 64),Z519,Z519⟩,⟨Z1176,Z4017,Z1176,Z1176⟩,Z1710,Z2388⟩,⟨⟨Z682,Z3412,Z682,Z682⟩,⟨Z1377,Z4081,Z1377,Z1377⟩,(R Z1875 u5 5),(R u57 Z2505 57)⟩,⟨⟨Z856,Z3578,Z856,Z856⟩,⟨Z1487,Z4145,Z1487,Z1487⟩,(R Z2033 u8 8),Z2765⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u57 Z2927 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z3801,Z1057,Z1057⟩,(R Z1611 u64 64),Z2269⟩,⟨⟨Z557,Z3299,Z557,Z557⟩,⟨(R Z1215 u72 72),Z4033,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R Z1742 u66 66),Z2413⟩,⟨⟨(R u71 Z721 71),Z3439,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1393,Z4097,Z1393,Z1393⟩,(R u6 Z1912 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z889,Z3617,Z889,Z889⟩,⟨Z1511,Z4161,Z1511,Z1511⟩,(R Z2062 u72 72),Z2790⟩⟩,⟨⟨⟨Z451,(R (R Z3102 u122 122) u123 123),Z451,Z451⟩,⟨(R u70 Z1097 70),Z3833,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1628,(R u125 Z2305 125)⟩,⟨⟨Z590,Z3315,Z590,Z590⟩,⟨Z1286,Z4049,Z1286,Z1286⟩,(R (R Z1797 u67 67) u115 115),Z2444⟩,⟨⟨(R Z760 u8 8),Z3495,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1413,Z4113,Z1413,Z1413⟩,Z1952,(R Z2695 u115 115)⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z3661,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1533,(R (R Z2141 u44 44) u58 58),Z2810⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z2880 u52 52) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z990,Z3716,Z990,Z990⟩,Z1562,(R Z2196 u59 59)⟩,⟨⟨(R Z495 u3 3),(R u125 Z3186 125),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1150 71),Z3877,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1679 65),Z2376⟩,⟨⟨(R u6 Z650 6),Z3375,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1346 u59 59),Z4069,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1847,Z2477⟩,⟨⟨(R u1 Z809 1),Z3546,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R Z1450 u61 61),Z4133,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u71 Z2002 71),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2900,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1027 u5 5),Z3761,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1585,Z2257⟩,⟨⟨Z527,(R (R Z3237 u59 59) u61 61),Z527,Z527⟩,⟨(R Z1187 u8 8),Z4021,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R Z1718 u2 2),Z2393⟩,⟨⟨(R u7 Z694 7),Z3418,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1381,Z4085,Z1381,Z1381⟩,Z1883,Z2547⟩,⟨⟨(R Z866 u2 2),Z3586,(R Z866 u2 2),(R Z866 u2 2)⟩,⟨Z1492,Z4149,Z1492,Z1492⟩,Z2038,Z2770⟩⟩,⟨⟨⟨Z424,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z424,Z424⟩,⟨(R u6 Z1067 6),Z3811,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1615,Z2273⟩,⟨⟨Z564,Z3303,Z564,Z564⟩,⟨(R u57 Z1226 57),Z4037,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1746,Z2418⟩,⟨⟨(R u71 Z729 71),Z3446,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1400,Z4101,Z1400,Z1400⟩,(R u6 Z1924 6),(R Z2593 u122 122)⟩,⟨⟨(R Z896 u66 66),Z3633,(R Z896 u66 66),(R Z896 u66 66)⟩,⟨Z1518,Z4165,Z1518,Z1518⟩,(R u57 Z2072 57),Z2794⟩⟩,⟨⟨⟨Z459,(R u125 (R u121 Z3136 121) 125),Z459,Z459⟩,⟨(R u70 Z1103 70),Z3840,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1634,Z2356⟩,⟨⟨(R Z602 u5 5),Z3320,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1294 u58 58),Z4053,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1803,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z772,Z3505,Z772,Z772⟩,⟨Z1417,(R (R Z4117 u51 51) u115 115),Z1417,Z1417⟩,(R u7 Z1967 7),Z2699⟩,⟨⟨Z952,Z3668,Z952,Z952⟩,Z1537,Z2156,Z2821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2836,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z972,Z3689,Z972,Z972⟩,Z1543,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R Z469 u66 66),(R u125 (R u121 Z3144 121) 125),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1124 7),Z3860,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1639,Z2361⟩,⟨⟨Z619,Z3331,Z619,Z619⟩,⟨(R (R Z1317 u89 89) u122 122),Z4058,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R (R Z1825 u44 44) u52 52),Z2466⟩,⟨⟨Z784,Z3515,Z784,Z784⟩,⟨Z1422,Z4122,Z1422,Z1422⟩,(R u7 Z1976 7),Z2706⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2886,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z3733,Z1001,Z1001⟩,Z1567,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z504,Z3198,Z504,Z504⟩,⟨Z1158,Z3882,Z1158,Z1158⟩,Z1696,Z2381⟩,⟨⟨(R u70 Z668 70),Z3384,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4074,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1852,Z2484⟩,⟨⟨(R u65 Z830 65),Z3566,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1475 u89 89),Z4138,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2016,Z2757⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2906,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z3769,Z1041,Z1041⟩,Z1590,Z2262⟩,⟨⟨(R Z550 u44 44),(R Z3262 u123 123),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1200,(R (R Z4026 u51 51) u115 115),Z1200,Z1200⟩,Z1725,Z2399⟩,⟨⟨(R u7 Z703 7),Z3427,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1386,Z4090,Z1386,Z1386⟩,Z1892,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z875,Z3596,Z875,Z875⟩,⟨Z1499,(R (R Z4154 u51 51) u115 115),Z1499,Z1499⟩,Z2048,Z2780⟩⟩,⟨⟨⟨Z437,Z3095,Z437,Z437⟩,⟨(R u6 Z1076 6),Z3825,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1620,Z2289⟩,⟨⟨Z574,Z3308,Z574,Z574⟩,⟨(R u57 Z1235 57),(R (R Z4042 u51 51) u115 115),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z1772 u3 3) u51 51),Z2429⟩,⟨⟨Z745,Z3470,Z745,Z745⟩,⟨Z1406,Z4106,Z1406,Z1406⟩,(R u70 Z1941 70),Z2688⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z3645,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1525,(R u57 Z2081 57),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2853 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z977 u52 52),Z3703,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1547,Z2183⟩,⟨⟨Z477,(R u125 Z3155 125),Z477,Z477⟩,⟨(R u7 Z1130 7),Z3864,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u1 Z1649 1),Z2366⟩,⟨⟨(R Z631 u69 69),Z3339,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1321 u122 122),Z4062,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1831,Z2470⟩,⟨⟨Z792,Z3522,Z792,Z792⟩,⟨Z1428,(R (R Z4126 u51 51) u115 115),Z1428,Z1428⟩,(R u71 Z1988 71),Z2713⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2890,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1008,Z3741,Z1008,Z1008⟩,Z1573,Z2250⟩,⟨⟨Z512,Z3211,Z512,Z512⟩,⟨Z1170,Z3886,Z1170,Z1170⟩,Z1704,Z2385⟩,⟨⟨(R u70 Z676 70),Z3390,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4078,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1866,(R u57 Z2493 57)⟩,⟨⟨Z849,Z3572,Z849,Z849⟩,⟨Z1484,Z4142,Z1484,Z1484⟩,Z2023,Z2761⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2910,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1054 u69 69),Z3780,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1608,Z2266⟩,⟨⟨Z554,Z3296,Z554,Z554⟩,⟨(R Z1210 u72 72),Z4030,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1733,Z2410⟩,⟨⟨(R u71 Z714 71),Z3434,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1390,Z4094,Z1390,Z1390⟩,(R Z1903 u69 69),Z2580⟩,⟨⟨Z882,Z3614,Z882,Z882⟩,⟨Z1508,Z4158,Z1508,Z1508⟩,(R Z2059 u72 72),Z2784⟩⟩,⟨⟨⟨(R Z446 u2 2),(R (R Z3099 u122 122) u123 123),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1089 70),Z3829,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1625,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨Z578,Z3312,Z578,Z578⟩,⟨Z1275,Z4046,Z1275,Z1275⟩,Z1783,Z2433⟩,⟨⟨Z752,Z3479,Z752,Z752⟩,⟨Z1410,Z4110,Z1410,Z1410⟩,(R u70 Z1949 70),Z2692⟩,⟨⟨Z929,Z3654,Z929,Z929⟩,Z1530,Z2126,Z2806⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z2858 u115 115),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z986,Z3712,Z986,Z986⟩,Z1553,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z484,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z484,Z484⟩,⟨(R u71 Z1144 71),Z3874,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u1 Z1659 1),Z2371⟩,⟨⟨(R u6 Z641 6),Z3353,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1339,Z4066,Z1339,Z1339⟩,Z1839,Z2474⟩,⟨⟨(R u1 Z804 1),Z3539,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1434,Z4130,Z1434,Z1434⟩,(R u71 Z1997 71),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2896,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z3758,Z1019,Z1019⟩,Z1582,Z2254⟩,⟨⟨(R Z521 u67 67),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1178,Z4018,Z1178,Z1178⟩,(R Z1715 u2 2),Z2389⟩,⟨⟨Z686,Z3413,Z686,Z686⟩,⟨Z1378,Z4082,Z1378,Z1378⟩,(R Z1878 u5 5),(R u57 Z2506 57)⟩,⟨⟨Z858,Z3579,Z858,Z858⟩,⟨Z1488,Z4146,Z1488,Z1488⟩,(R Z2034 u8 8),Z2766⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u57 Z2928 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z3803,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1612 u64 64),Z2270⟩,⟨⟨Z559,Z3300,Z559,Z559⟩,⟨(R u57 Z1220 57),Z4034,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1743 u66 66),Z2414⟩,⟨⟨(R u71 Z723 71),Z3441,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1394,Z4098,Z1394,Z1394⟩,(R u6 Z1915 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z892 u66 66),Z3619,(R Z892 u66 66),(R Z892 u66 66)⟩,⟨Z1512,Z4162,Z1512,Z1512⟩,(R Z2063 u72 72),Z2791⟩⟩,⟨⟨⟨Z453,(R Z3103 u123 123),Z453,Z453⟩,⟨(R u70 Z1099 70),Z3835,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1629,(R u125 Z2316 125)⟩,⟨⟨Z596,Z3317,Z596,Z596⟩,⟨(R Z1291 u58 58),Z4050,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R (R Z1798 u67 67) u115 115),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z761 u8 8),Z3498,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1414,Z4114,Z1414,Z1414⟩,Z1958,(R Z2696 u115 115)⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z3663,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1534,(R (R Z2142 u46 46) u58 58),Z2814⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z2881 u52 52) u64 64),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z993,Z3718,Z993,Z993⟩,Z1563,Z2203⟩,⟨⟨(R Z496 u3 3),(R u125 Z3187 125),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1152 71),Z3878,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1687 u105 105) u113 113),Z2377⟩,⟨⟨(R Z656 u46 46),Z3376,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R Z1347 u59 59),Z4070,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1848,Z2479⟩,⟨⟨(R u1 Z811 1),Z3547,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1451 u61 61),(R (R Z4134 u51 51) u115 115),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u71 Z2003 71),Z2753⟩⟩,⟨⟨⟨Z368,Z2901,Z368,Z368⟩,⟨Z1031,Z3762,Z1031,Z1031⟩,Z1586,Z2258⟩,⟨⟨Z528,(R u125 Z3240 125),Z528,Z528⟩,⟨Z1191,Z4022,Z1191,Z1191⟩,Z1720,Z2394⟩,⟨⟨(R u7 Z695 7),Z3420,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1382,Z4086,Z1382,Z1382⟩,Z1884,Z2551⟩,⟨⟨(R Z868 u2 2),Z3589,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨Z1493,Z4150,Z1493,Z1493⟩,Z2040,Z2771⟩⟩,⟨⟨⟨Z425,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z425,Z425⟩,⟨(R u6 Z1069 6),Z3813,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1616,Z2274⟩,⟨⟨Z565,Z3304,Z565,Z565⟩,⟨(R u57 Z1229 57),Z4038,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1748,Z2419⟩,⟨⟨(R u71 Z730 71),Z3456,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1402,Z4102,Z1402,Z1402⟩,(R Z1926 u46 46),Z2684⟩,⟨⟨Z898,Z3635,Z898,Z898⟩,⟨Z1519,Z4166,Z1519,Z1519⟩,(R u57 Z2074 57),Z2796⟩⟩,⟨⟨⟨Z460,(R u125 (R u121 Z3137 121) 125),Z460,Z460⟩,⟨Z1105,Z3841,Z1105,Z1105⟩,Z1635,Z2357⟩,⟨⟨Z607,Z3321,Z607,Z607⟩,⟨(R Z1295 u58 58),Z4054,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1812,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z775,Z3508,Z775,Z775⟩,⟨Z1418,Z4118,Z1418,Z1418⟩,(R u7 Z1968 7),Z2700⟩,⟨⟨Z954,Z3670,Z954,Z954⟩,Z1538,Z2158,(R Z2829 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2840,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z973 u52 52),Z3690,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1544,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R Z472 u66 66),(R u125 (R u121 Z3148 121) 125),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1126 7),Z3861,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1640,Z2362⟩,⟨⟨(R Z627 u69 69),Z3333,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4059,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1826,Z2467⟩,⟨⟨(R Z786 u72 72),Z3517,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1423,Z4123,Z1423,Z1423⟩,(R u7 Z1977 7),Z2707⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2887,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1002,Z3735,Z1002,Z1002⟩,Z1569,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z506,Z3199,Z506,Z506⟩,⟨Z1163,Z3883,Z1163,Z1163⟩,Z1698,Z2382⟩,⟨⟨(R u70 Z670 70),Z3385,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4075,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1857,Z2485⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3568,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1481,Z4139,Z1481,Z1481⟩,Z2017,Z2758⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2907,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z3775,Z1043,Z1043⟩,Z1593,Z2263⟩,⟨⟨(R Z551 u44 44),Z3291,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1202,Z4027,Z1202,Z1202⟩,Z1727,Z2401⟩,⟨⟨(R u7 Z704 7),Z3430,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1387,Z4091,Z1387,Z1387⟩,(R Z1900 u69 69),(R Z2566 u58 58)⟩,⟨⟨Z876,Z3602,Z876,Z876⟩,⟨Z1500,(R (R Z4155 u51 51) u115 115),Z1500,Z1500⟩,Z2049,Z2781⟩⟩,⟨⟨⟨Z440,Z3096,Z440,Z440⟩,⟨(R u6 Z1077 6),Z3826,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1621,Z2294⟩,⟨⟨Z575,Z3309,Z575,Z575⟩,⟨Z1269,Z4043,Z1269,Z1269⟩,Z1773,Z2430⟩,⟨⟨Z746,Z3472,Z746,Z746⟩,⟨Z1407,(R (R Z4107 u51 51) u115 115),Z1407,Z1407⟩,(R u70 Z1944 70),Z2689⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z3651,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1526,(R u57 Z2083 57),Z2803⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2854 u115 115),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z978,Z3707,Z978,Z978⟩,Z1549,Z2188⟩,⟨⟨Z478,Z3158,Z478,Z478⟩,⟨Z1132,Z3866,Z1132,Z1132⟩,(R u1 Z1650 1),Z2367⟩,⟨⟨Z633,Z3341,Z633,Z633⟩,⟨Z1322,Z4063,Z1322,Z1322⟩,Z1835,Z2471⟩,⟨⟨(R u1 Z795 1),Z3524,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1430,Z4127,Z1430,Z1430⟩,(R u71 Z1991 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2891,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1009,Z3754,Z1009,Z1009⟩,Z1578,Z2251⟩,⟨⟨Z513,Z3231,Z513,Z513⟩,⟨Z1172,Z4015,Z1172,Z1172⟩,Z1705,Z2386⟩,⟨⟨(R u70 Z677 70),Z3403,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1375,Z4079,Z1375,Z1375⟩,Z1869,(R u57 Z2496 57)⟩,⟨⟨Z852,Z3574,Z852,Z852⟩,⟨Z1485,Z4143,Z1485,Z1485⟩,Z2025,Z2762⟩⟩,⟨⟨⟨Z391,Z2911,Z391,Z391⟩,⟨(R Z1055 u69 69),Z3782,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1609 u64 64),Z2267⟩,⟨⟨Z555,Z3297,Z555,Z555⟩,⟨(R Z1212 u72 72),Z4031,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1736,Z2411⟩,⟨⟨(R u71 Z717 71),Z3436,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1391,Z4095,Z1391,Z1391⟩,Z1905,Z2583⟩,⟨⟨Z884,Z3615,Z884,Z884⟩,⟨Z1509,Z4159,Z1509,Z1509⟩,(R Z2060 u72 72),Z2785⟩⟩,⟨⟨⟨Z448,(R (R Z3100 u122 122) u123 123),Z448,Z448⟩,⟨(R u70 Z1091 70),Z3830,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1626,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨Z579,Z3313,Z579,Z579⟩,⟨Z1277,Z4047,Z1277,Z1277⟩,(R (R Z1795 u67 67) u115 115),Z2434⟩,⟨⟨Z755,Z3488,Z755,Z755⟩,⟨Z1411,Z4111,Z1411,Z1411⟩,(R u70 Z1950 70),Z2693⟩,⟨⟨Z935,Z3656,Z935,Z935⟩,Z1531,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2808⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2859,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z987,Z3713,Z987,Z987⟩,Z1555,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z490,(R (R (R Z3183 u46 46) u58 58) u61 61),Z490,Z490⟩,⟨(R u71 Z1146 71),Z3875,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1670 65),Z2372⟩,⟨⟨(R u6 Z644 6),Z3372,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1344 u59 59),Z4067,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1841,Z2475⟩,⟨⟨(R u1 Z806 1),Z3540,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1439,Z4131,Z1439,Z1439⟩,(R u71 Z1999 71),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2897,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z3759,Z1022,Z1022⟩,Z1583,Z2255⟩,⟨⟨(R Z522 u67 67),(R (R Z3235 u61 61) u64 64),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1181,Z4019,Z1181,Z1181⟩,(R Z1716 u2 2),Z2390⟩,⟨⟨(R u7 Z688 7),Z3415,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1379,Z4083,Z1379,Z1379⟩,Z1879,(R Z2511 u51 51)⟩,⟨⟨Z860,Z3581,Z860,Z860⟩,⟨Z1490,(R (R Z4147 u51 51) u115 115),Z1490,Z1490⟩,(R Z2035 u8 8),Z2767⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1063 6),Z3805,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1613 u64 64),Z2271⟩,⟨⟨Z560,Z3301,Z560,Z560⟩,⟨(R u57 Z1223 57),Z4035,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1744 u66 66),Z2415⟩,⟨⟨(R u71 Z726 71),Z3443,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1395,Z4099,Z1395,Z1395⟩,(R u6 Z1918 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z894 u66 66),Z3620,(R Z894 u66 66),(R Z894 u66 66)⟩,⟨Z1513,Z4163,Z1513,Z1513⟩,(R u57 Z2067 57),Z2792⟩⟩,⟨⟨⟨Z454,(R Z3104 u122 122),Z454,Z454⟩,⟨(R u70 Z1100 70),Z3837,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1630,(R u125 Z2318 125)⟩,⟨⟨Z599,Z3318,Z599,Z599⟩,⟨(R Z1292 u58 58),Z4051,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1799,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z763 u8 8),Z3500,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1415,Z4115,Z1415,Z1415⟩,(R u7 Z1962 7),(R Z2697 u115 115)⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z3665,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1535,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2815⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z2883 u64 64),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z998,Z3719,Z998,Z998⟩,Z1564,Z2205⟩,⟨⟨(R Z500 u3 3),(R u125 Z3192 125),(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u71 Z1153 71),Z3879,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1693,Z2378⟩,⟨⟨(R u70 Z661 70),Z3378,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1348 u59 59),(R (R Z4071 u51 51) u115 115),(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1849,Z2480⟩,⟨⟨Z814,Z3550,Z814,Z814⟩,⟨(R Z1452 u61 61),Z4135,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u71 Z2004 71),Z2754⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2902,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z3763,Z1032,Z1032⟩,Z1587,Z2259⟩,⟨⟨Z533,Z3247,Z533,Z533⟩,⟨Z1194,Z4023,Z1194,Z1194⟩,Z1721,Z2395⟩,⟨⟨(R u7 Z697 7),Z3422,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1383,Z4087,Z1383,Z1383⟩,Z1886,Z2560⟩,⟨⟨(R Z870 u2 2),Z3591,(R Z870 u2 2),(R Z870 u2 2)⟩,⟨Z1494,Z4151,Z1494,Z1494⟩,Z2042,Z2775⟩⟩,⟨⟨⟨Z431,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z431,Z431⟩,⟨(R u6 Z1071 6),Z3817,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1617,Z2275⟩,⟨⟨Z566,Z3305,Z566,Z566⟩,⟨(R u57 Z1231 57),Z4039,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1751,Z2421⟩,⟨⟨(R u71 Z732 71),Z3462,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1403,Z4103,Z1403,Z1403⟩,(R u70 Z1935 70),Z2685⟩,⟨⟨Z899,Z3641,Z899,Z899⟩,⟨Z1520,Z4167,Z1520,Z1520⟩,(R u57 Z2076 57),Z2797⟩⟩,⟨⟨⟨Z463,(R u125 (R u121 Z3138 121) 125),Z463,Z463⟩,⟨(R u7 Z1116 7),Z3854,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1636,Z2358⟩,⟨⟨Z610,Z3323,Z610,Z610⟩,⟨Z1307,Z4055,Z1307,Z1307⟩,(R (R Z1820 u44 44) u52 52),Z2463⟩,⟨⟨Z777,Z3509,Z777,Z777⟩,⟨Z1419,Z4119,Z1419,Z1419⟩,(R u7 Z1971 7),Z2701⟩,⟨⟨Z962,Z3675,Z962,Z962⟩,Z1539,Z2161,(R Z2831 u51 51)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
