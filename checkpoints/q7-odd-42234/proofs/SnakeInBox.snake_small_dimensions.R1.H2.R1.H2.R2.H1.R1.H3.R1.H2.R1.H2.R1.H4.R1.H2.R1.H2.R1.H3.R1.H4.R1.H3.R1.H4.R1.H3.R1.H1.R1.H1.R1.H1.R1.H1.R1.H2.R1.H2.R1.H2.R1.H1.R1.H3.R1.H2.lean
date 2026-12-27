import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2466245 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3293453) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 16107315312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15235375299) (lf 7181475939)) (node (node (lf 1695889) (lf 3440955) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 125358553464916) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560262138234951729288) (lf 59930565173291)) (node (node (lf 2080563219) (lf 3359083) (lf 2080563219) (lf 2080563219)) (lf 3557187619) (lf 16174948559) (lf 7449960495)) (node (node (lf 10805813397) (lf 14630821978) (lf 10805813397) (lf 10805813397)) (lf 846779546229620890) (lf 1558297154224275530) (lf 136904835801273))) (node (node (node (lf 303109) (lf 3424537) (lf 303109) (lf 303109)) (node (lf 2751782947) (lf 131951596797976) (lf 2751782947) (lf 2751782947)) (lf 125907840311491) (lf 55531981545509)) (node (node (lf 1712273) (lf 3211591) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 136354072559706) (lf 12684992683) (lf 12684992683)) (lf 129207314800843) (lf 1941613)) (node (node (lf 18143619751945) (lf 3457393) (lf 18143619751945) (lf 18143619751945)) (lf 1387141674136125476) (lf 186922681647172) (lf 62129856946225)) (node (node (lf 86441664369572614550798358) (lf 1187975) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570810909) (lf 16980336797) (lf 141304358953199))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 102266661453876) (lf 26940786663433) (lf 26940786663433)) (lf 5839052867) (lf 1044961022799544484)) (node (node (lf 801725406134829203) (lf 3424597) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7449468971) (lf 17047683192) (lf 7449468971) (lf 7449468971)) (lf 15906513101) (lf 68726792429613)) (node (node (lf 7969822190145161560200) (lf 3187075) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 170428463464486) (lf 1540282755446259734) (lf 9445818464107210014928)) (node (node (lf 10805829789) (lf 15301927012) (lf 10805829789) (lf 10805829789)) (lf 4228341807) (lf 17114587355) (lf 141304358969585))) (node (node (node (lf 1417361) (lf 3244337) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123400) (lf 128655343566906) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12101424440460528091144) (lf 136904835899593)) (node (node (lf 117108257235091) (lf 3277151) (lf 117108257235091) (lf 117108257235091)) (lf 3288719401) (lf 14966989007) (lf 139104396091597)) (node (node (lf 120407194820755) (lf 1187973) (lf 120407194820755) (lf 120407194820755)) (lf 94902964506261946789871642) (lf 136903762043081) (lf 17114783959)) (node (node (lf 15235063971) (lf 12080783412) (lf 15235063971) (lf 15235063971)) (lf 175926021685296) (lf 1827025) (lf 3326211)))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 16912621692) (lf 125905424130211) (lf 125905424130211)) (lf 55530236715075) (lf 811075)) (node (node (lf 1433759) (lf 3375425) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 138552693194836) (lf 3288703019) (lf 3288703019)) (lf 58829979623499) (lf 13355938164155175485482)) (node (node (lf 84023517438318590189256710) (lf 3178861) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 417811) (lf 8855378520966094717072) (lf 132507192090799)) (node (node (lf 1286293) (lf 15704563818) (lf 1286293) (lf 1286293)) (lf 4094124077) (lf 14967070923) (lf 1121531562716496056))) (node (node (node (lf 1351813) (lf 3195163) (lf 1351813) (lf 1351813)) (node (lf 335911) (lf 98967321215016) (lf 335911) (lf 335911)) (lf 125908377247941) (lf 1603336999258325028)) (node (node (lf 3422724115) (lf 3424585) (lf 3422724115) (lf 3422724115)) (node (lf 15906250925) (lf 131956697071716) (lf 15906250925) (lf 15906250925)) (lf 1053962173398221003) (lf 62129722712109)) (node (node (lf 1261025489527668744) (lf 3424627) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101716973740197) (lf 186922681532436) (lf 13577312605488510795824)) (node (node (lf 10671579287) (lf 11275395112) (lf 10671579287) (lf 10671579287)) (lf 139100906021045) (lf 2072781) (lf 140204310388959))) (node (node (node (lf 110512261243017) (lf 3424553) (lf 110512261243017) (lf 110512261243017)) (node (lf 1333091880732491784) (lf 119858847760436) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 118210990497987) (lf 7449894951)) (node (node (lf 29139004465171) (lf 3359063) (lf 29139004465171) (lf 29139004465171)) (lf 11879702699) (lf 1695823) (lf 132507057873125)) (node (node (lf 32437539397651) (lf 3416479) (lf 32437539397651) (lf 32437539397651)) (lf 1396149972701069334) (lf 999917878962077846) (lf 9445818464106941382832)) (node (node (lf 1335331) (lf 16107233392) (lf 1335331) (lf 1335331)) (lf 4228341807) (lf 14967038111) (lf 17249050873))) (node (node (node (lf 1679493) (lf 3424565) (lf 1679493) (lf 1679493)) (node (lf 58827831894059) (lf 17047175226) (lf 58827831894059) (lf 58827831894059)) (lf 128106595147973) (lf 136905372803241)) (node (node (lf 117108525703317) (lf 3375461) (lf 117108525703317) (lf 117108525703317)) (lf 7583703081) (lf 16040714443) (lf 9298240007368016167116)) (node (node (lf 981871590655615122) (lf 11275378728) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584825526706189451290) (lf 16711885013) (lf 3080313)) (node (node (lf 15235113123) (lf 13422960712) (lf 15235113123) (lf 15235113123)) (lf 1597507) (lf 14966988961) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3391763) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 98966247473176) (lf 99517413531813) (lf 99517413531813)) (lf 55530505183301) (lf 15772459235)) (node (node (lf 1187857) (lf 3522881) (lf 1187857) (lf 1187857)) (node (lf 4094042157) (lf 128657222615126) (lf 4094042157) (lf 4094042157)) (lf 12175328513094859710530) (lf 131407411962027)) (node (node (lf 711652314142883974) (lf 3162479) (lf 711652314142883974) (lf 711652314142883974)) (lf 12148170915) (lf 5704933395) (lf 140203773485231)) (node (node (lf 2214846487) (lf 16644087928) (lf 2214846487) (lf 2214846487)) (lf 68723570860085) (lf 1794261) (lf 208915598770236))) (node (node (node (lf 188423) (lf 3522847) (lf 188423) (lf 188423)) (node (lf 385063) (lf 117659019165736) (lf 385063) (lf 385063)) (lf 8412670172896167501956) (lf 128108474425509)) (node (node (lf 5570256915) (lf 3244363) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 131957099724906) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315529805) (lf 68726792478797)) (node (node (lf 101715631349909) (lf 3252619) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163571348) (lf 118761551593620) (lf 141303419363561)) (node (node (lf 14966579351) (lf 13422362631) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 1135026967093543068) (lf 1153061708850118878))) (node (node (node (lf 237585) (lf 3162411) (lf 237585) (lf 237585)) (node (lf 128105521160357) (lf 136351522422836) (lf 128105521160357) (lf 128105521160357)) (lf 963880284776317062) (lf 196819964149798)) (node (node (lf 46731190542357) (lf 3490135) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 7449747535) (lf 139104127639781)) (node (node (lf 10404224882845128286226) (lf 3539325) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614182553) (lf 1108007568553853078) (lf 679987)) (node (node (lf 6644080675) (lf 16912539772) (lf 6644080675) (lf 6644080675)) (lf 105015844126878) (lf 140202699612375) (lf 3162371))) (node (node (node (lf 918828892453732484) (lf 3359031) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082665643) (lf 125357748158536) (lf 102816082665643) (lf 102816082665643)) (lf 128107132035269) (lf 1117024664621449384)) (node (node (lf 7822122132367603810436) (lf 3506533) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030833321) (lf 8781650092566125297862) (lf 9298226494919463764140)) (node (node (lf 2214830101) (lf 12483338298) (lf 2214830101) (lf 2214830101)) (lf 103916399648923) (lf 136903762026649) (lf 141303956300009)) (node (node (lf 55528088969251) (lf 14362484822) (lf 55528088969251) (lf 55528088969251)) (lf 6644342851) (lf 1777825) (lf 3178761)))) (node (node (node (node (lf 873787397950718084) (lf 3227925) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 117657945423896) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 97926681079912863791333380) (lf 15772442787)) (node (node (lf 663569) (lf 3195205) (lf 663569) (lf 663569)) (node (lf 7315365933) (lf 17047404630) (lf 7315365933) (lf 7315365933)) (lf 129206375243971) (lf 1071986469458690218)) (node (node (lf 1253401) (lf 3342703) (lf 1253401) (lf 1253401)) (lf 837768498751226002) (lf 6107586627) (lf 1144046262788145326)) (node (node (lf 6375596059) (lf 2080901) (lf 6375596059) (lf 6375596059)) (lf 8389107765) (lf 14698586317) (lf 17249050861))) (node (node (node (lf 1237127) (lf 3293473) (lf 1237127) (lf 1237127)) (node (lf 95668720124038) (lf 131952670539816) (lf 95668720124038) (lf 95668720124038)) (lf 47834058006599) (lf 128108474179749)) (node (node (lf 12013707411) (lf 3244369) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 136355548954736) (lf 4228259887) (lf 4228259887)) (lf 1679563) (lf 62129722662957)) (node (node (lf 7969714099905612644488) (lf 3449251) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228276263) (lf 52232641372183) (lf 132507057856721)) (node (node (lf 2214846493) (lf 14362001415) (lf 2214846493) (lf 2214846493)) (lf 1135011022429847708) (lf 1576312102422429726) (lf 1148553160883421374))) (node (node (node (lf 368669) (lf 3309867) (lf 368669) (lf 368669)) (node (lf 6789194545579406164104) (lf 116560715481146) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 44535120453701) (lf 1612349146315407398)) (node (node (lf 83418980732527781374738436) (lf 3440987) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 6375989319) (lf 139104127639725)) (node (node (lf 102814874558611) (lf 1106053) (lf 102814874558611) (lf 102814874558611)) (lf 136351858360472) (lf 119311441764505) (lf 1859763)) (node (node (lf 3422904355) (lf 10201735192) (lf 3422904355) (lf 3422904355)) (lf 4228358193) (lf 140202699579599) (lf 3227907))) (node (node (node (lf 647199) (lf 3506487) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 138551887888456) (lf 129205167038635) (lf 129205167038635)) (lf 128107132035209) (lf 1925227)) (node (node (lf 1677910035) (lf 3424615) (lf 1677910035) (lf 1677910035)) (lf 1080961228892078224) (lf 62127843418185) (lf 62129856929871)) (node (node (lf 10805813403) (lf 14228168788) (lf 10805813403) (lf 10805813403)) (lf 102816351084699) (lf 136903761928345) (lf 136905775325369)) (node (node (lf 55528357437477) (lf 15302008932) (lf 55528357437477) (lf 55528357437477)) (lf 13624713411) (lf 17248690337) (lf 3178765))))) (node (node (node (node (node (lf 548899) (lf 3326221) (lf 548899) (lf 548899)) (node (lf 88255274414894044026257412) (lf 16643981329) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1017924579749298371) (lf 6778806339)) (node (node (lf 1302663) (lf 3522875) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 128657088397396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262142083443769480) (lf 13355938164705535475786)) (node (node (lf 47830836371475) (lf 3391851) (lf 47830836371475) (lf 47830836371475)) (lf 3557187603) (lf 14027432137) (lf 13503521126143666798638)) (node (node (lf 12684894365) (lf 15301640197) (lf 12684894365) (lf 12684894365)) (lf 855786745484361882) (lf 1558297154224275482) (lf 1153058410315186392))) (node (node (node (lf 565253) (lf 3490073) (lf 565253) (lf 565253)) (node (lf 2751782947) (lf 136349643374616) (lf 2751782947) (lf 2751782947)) (lf 125908377182403) (lf 59930162274341)) (node (node (lf 1204243) (lf 3227975) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 138553095848026) (lf 15906218155) (lf 15906218155)) (lf 129207314768067) (lf 62129722712165)) (node (node (lf 1261025489527685140) (lf 3482023) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1387141674136125460) (lf 186922681647124) (lf 62129722499121)) (node (node (lf 10805829787) (lf 10200743943) (lf 10805829787) (lf 10805829787)) (lf 95509714816837451367415836) (lf 1745101) (lf 141304358953151))) (node (node (node (lf 79790579942186610048679940) (lf 3326245) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1333091880732508196) (lf 109963242962996) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 5839118407) (lf 1062975421309026468)) (node (node (lf 1220629) (lf 3473749) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 17047715964) (lf 4228243495) (lf 4228243495)) (lf 1679557) (lf 110016382146554406048989228)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (lf 170428463464470) (lf 12617996332616565440534) (lf 9445818464107210014896)) (node (node (lf 10805829785) (lf 15704342535) (lf 10805829785) (lf 10805829785)) (lf 4228341791) (lf 14967070879) (lf 17249067257))) (node (node (node (lf 1679505) (lf 3260721) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034107016) (lf 131953878499386) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1477220814650114056) (lf 136904835899561)) (node (node (lf 99516339626131) (lf 3318163) (lf 99516339626131) (lf 99516339626131)) (lf 7583703087) (lf 16040730831) (lf 139104396091565)) (node (node (lf 120409073901723) (lf 10200743941) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051498) (lf 119311441666201) (lf 139654621749462)) (node (node (lf 11476983971) (lf 12482723857) (lf 11476983971) (lf 11476983971)) (lf 175926021685280) (lf 2105567) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 2080785) (lf 99517413499043) (lf 99517413499043)) (lf 46734412128323) (lf 811043)) (node (node (lf 1695903) (lf 3408193) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 17047388244) (lf 3020251173) (lf 3020251173)) (lf 58829979639883) (lf 131407546245323)) (node (node (lf 118207768879251) (lf 3244397) (lf 118207768879251) (lf 118207768879251)) (lf 3959840803) (lf 5839167571) (lf 140203907735759)) (node (node (lf 1548445) (lf 16107044869) (lf 1548445) (lf 1548445)) (lf 4094124061) (lf 14967070875) (lf 1153058409375531192))) (node (node (node (lf 1613957) (lf 3244315) (lf 1613957) (lf 1613957)) (node (lf 3154436131) (lf 102265856147496) (lf 3154436131) (lf 3154436131)) (lf 7822338331541218279556) (lf 1603340847750348836)) (node (node (lf 5570207763) (lf 3457353) (lf 5570207763) (lf 5570207763)) (node (lf 12684992677) (lf 136354743648356) (lf 12684992677) (lf 12684992677)) (lf 5167996997) (lf 68726792478821)) (node (node (lf 88520954929301) (lf 3473779) (lf 88520954929301) (lf 88520954929301)) (lf 103915996995749) (lf 14564368581) (lf 1657386792661942320)) (node (node (lf 12819095707) (lf 12080701492) (lf 12819095707) (lf 12819095707)) (lf 139100906021037) (lf 2072733) (lf 140204310388927))) (node (node (node (lf 6198790635083801870468) (lf 3457321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222821) (lf 125356405981236) (lf 101716705222821) (lf 101716705222821)) (lf 118211393167559) (lf 6644359207)) (node (node (lf 46731190509587) (lf 3408215) (lf 46731190509587) (lf 46731190509587)) (lf 11879702695) (lf 5436465227) (lf 139104396091627)) (node (node (lf 50031738724379) (lf 3441021) (lf 50031738724379) (lf 50031738724379)) (lf 101716973658265) (lf 1108007568621101206) (lf 9445818463007429755056)) (node (node (lf 2617548835) (lf 16643981319) (lf 2617548835) (lf 2617548835)) (lf 4228341791) (lf 17114587343) (lf 17249050865))) (node (node (node (lf 1417373) (lf 3473717) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 116561655005256) (lf 58827831861283) (lf 58827831861283)) (lf 110514274869385) (lf 132506789159081)) (node (node (lf 117110136316053) (lf 3391845) (lf 117110136316053) (lf 117110136316053)) (lf 91882494582086001678942224) (lf 14966972615) (lf 9298240007368016167084)) (node (node (lf 1286173) (lf 12080021509) (lf 1286173) (lf 1286173)) (lf 105016045559987) (lf 14564368537) (lf 3080313)) (node (node (lf 8338730055520019054755) (lf 14227767313) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4765294659) (lf 17248805025) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3490067) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 102264782405656) (lf 125905692598437) (lf 125905692598437)) (lf 55531042054213) (lf 15369789635)) (node (node (lf 139273) (lf 3547567) (lf 139273) (lf 139273)) (node (lf 7315267629) (lf 131955757547606) (lf 7315267629) (lf 7315267629)) (lf 113813212455107) (lf 131407411765419)) (node (node (lf 963853893275631750) (lf 3244399) (lf 963853893275631750) (lf 963853893275631750)) (lf 12148170899) (lf 6107619411) (lf 1144046262788374734)) (node (node (lf 4228128799) (lf 16912449541) (lf 4228128799) (lf 4228128799)) (lf 68723570860077) (lf 1794253) (lf 25502392380))) (node (node (node (lf 319495) (lf 3178785) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 119858042454056) (lf 96218610196643) (lf 96218610196643)) (lf 1630279) (lf 125909316706469)) (node (node (lf 82814444134824463330082835) (lf 3342667) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 136355146301546) (lf 1433647) (lf 1433647)) (lf 7315497029) (lf 68726792478765)) (node (node (lf 119309428007061) (lf 3375481) (lf 119309428007061) (lf 119309428007061)) (lf 828761849185206420) (lf 1761367) (lf 132507192074449)) (node (node (lf 14966841503) (lf 13422878792) (lf 14966841503) (lf 14966841503)) (lf 851282596235411612) (lf 1826911) (lf 1153061708850118846))) (node (node (node (lf 368657) (lf 3195179) (lf 368657) (lf 368657)) (node (lf 128104447385737) (lf 138550545711156) (lf 128104447385737) (lf 128104447385737)) (lf 963883583378350214) (lf 1612349146315407398)) (node (node (lf 46732801155093) (lf 3539287) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 5302214727) (lf 130307900350669)) (node (node (lf 10404368998033204142098) (lf 3383707) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716906541208) (lf 14564384981) (lf 203416228479026)) (node (node (lf 2886000675) (lf 2080775) (lf 2886000675) (lf 2886000675)) (lf 139650796044462) (lf 122610245099679) (lf 3187075))) (node (node (node (lf 253969) (lf 3408183) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 128656283091016) (lf 129204361732267) (lf 129204361732267)) (lf 128107668906181) (lf 1080992018976014504)) (node (node (lf 7822230220957683957892) (lf 3539301) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 797232803100295312) (lf 1712209) (lf 9298240007367613317292)) (node (node (lf 4093911069) (lf 13422362629) (lf 4093911069) (lf 4093911069)) (lf 105015911276715) (lf 16711885001) (lf 141303956299961)) (node (node (lf 29140078338083) (lf 14630469649) (lf 29140078338083) (lf 29140078338083)) (lf 5570617411) (lf 2105553) (lf 3211529)))) (node (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 119856968712216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 117111478853827) (lf 1053967672365564066)) (node (node (lf 1187977) (lf 3227973) (lf 1187977) (lf 1187977)) (node (lf 90673421238059478307651620) (lf 125358956118106) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 18143619768341) (lf 3375473) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 6107586579) (lf 1144045712696787118)) (node (node (lf 4228112407) (lf 139271) (lf 4228112407) (lf 4228112407)) (lf 8389107757) (lf 16980336853) (lf 17249050813))) (node (node (node (lf 1368199) (lf 3178789) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 136350717116456) (lf 1384489) (lf 1384489)) (lf 5302198343) (lf 130307497435301)) (node (node (lf 10403111059) (lf 3342673) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 138554572243056) (lf 7449485359) (lf 7449485359)) (lf 15906480331) (lf 68727060930637)) (node (node (lf 7969822190145161576596) (lf 3473785) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4228276247) (lf 1540282755446358086) (lf 141303419314385)) (node (node (lf 2214846489) (lf 14362402902) (lf 2214846489) (lf 2214846489)) (lf 1135011022027194524) (lf 1576312102153994270) (lf 141304359002361))) (node (node (node (lf 630829) (lf 3457325) (lf 630829) (lf 630829)) (node (lf 8560118009301034123428) (lf 117660227125306) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 40136939708425) (lf 136905372803301)) (node (node (lf 83418980840616371454885892) (lf 3490139) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040583343) (lf 7449731143) (lf 139104396091621)) (node (node (lf 120407060603027) (lf 139269) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 14564384969) (lf 16510632114)) (node (node (lf 6644129827) (lf 11274616849) (lf 6644129827) (lf 6644129827)) (lf 4228358177) (lf 140202699579551) (lf 3260675))) (node (node (node (lf 9961593105864873607174) (lf 3522871) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 17047289928) (lf 102816082649251) (lf 102816082649251)) (lf 8560262142083443769540) (lf 61030211084363)) (node (node (lf 2080579607) (lf 3457383) (lf 2080579607) (lf 2080579607)) (lf 1466419) (lf 12396576851988690042896) (lf 7584211023)) (node (node (lf 10537361557) (lf 14362001413) (lf 10537361557) (lf 10537361557)) (lf 855787295844221098) (lf 9150562459341049888920) (lf 141303956185305)) (node (node (lf 55528894308389) (lf 15704342545) (lf 55528894308389) (lf 55528894308389)) (lf 15235326147) (lf 1153043564894748832) (lf 3195149))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 16644186232) (lf 95119098552483) (lf 95119098552483)) (lf 1613893) (lf 6778806307)) (node (node (lf 1433735) (lf 3277117) (lf 1433735) (lf 1433735)) (node (lf 1053944579064422562) (lf 131955623329876) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8560262142083443753096) (lf 13355938164705535475754)) (node (node (lf 5838659603) (lf 3441003) (lf 5838659603) (lf 5838659603)) (lf 483379) (lf 16174948557) (lf 140203907735787)) (node (node (lf 1319069) (lf 15301910628) (lf 1319069) (lf 1319069)) (lf 1548349) (lf 1558295504352788506) (lf 1153058410315186360))) (node (node (node (lf 1122437) (lf 3522841) (lf 1122437) (lf 1122437)) (node (lf 3154452519) (lf 138548666662936) (lf 3154452519) (lf 3154452519)) (lf 125907840344261) (lf 1603340847750594628)) (node (node (lf 1543675923) (lf 3375433) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 17047437402) (lf 11879686309) (lf 11879686309)) (lf 981897982156300482) (lf 68727060930667)) (node (node (lf 1261021641035644936) (lf 3359091) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1387137825643986964) (lf 1531270608053633044) (lf 1657386792662171728)) (node (node (lf 10805829783) (lf 10201653272) (lf 10805829783) (lf 10805829783)) (lf 103916399665325) (lf 2072789) (lf 141304358887647))) (node (node (node (lf 79791760533807327459983364) (lf 3375401) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1333088032240467976) (lf 116560312827956) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 98530627489893313900199942) (lf 1062977070777794724)) (node (node (lf 29138736029715) (lf 3490133) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 15906480325) (lf 110016824881924623630434348)) (node (node (lf 32437673631771) (lf 3375485) (lf 32437673631771) (lf 32437673631771)) (lf 170427658059798) (lf 122609976533143) (lf 8892402629997261095088)) (node (node (lf 10805813401) (lf 15704580202) (lf 10805813401) (lf 10805813401)) (lf 516143) (lf 14967038159) (lf 17249067249))) (node (node (node (lf 1286277) (lf 3375413) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (lf 1477224663142154248) (lf 128108474212521)) (node (node (lf 117110136283283) (lf 3342687) (lf 117110136283283) (lf 117110136283283)) (lf 3288703017) (lf 13893198023) (lf 139104127590605)) (node (node (lf 120409073868947) (lf 10201636888) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051482) (lf 136903762043033) (lf 2039929)) (node (node (lf 12013854883) (lf 12483436602) (lf 12013854883) (lf 12013854883)) (lf 175926021586976) (lf 1826977) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 2080913) (lf 125905692565667) (lf 125905692565667)) (lf 55531042021443) (lf 7181459523)) (node (node (lf 1695919) (lf 3440961) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 119861129461846) (lf 4094009387) (lf 4094009387)) (lf 58829979607107) (lf 130307900137643)) (node (node (lf 118208171548823) (lf 3309933) (lf 118208171548823) (lf 118208171548823)) (lf 3959840787) (lf 6107603027) (lf 140203907735727)) (node (node (lf 1302559) (lf 16107217008) (lf 1302559) (lf 1302559)) (lf 8389107771) (lf 14698504347) (lf 2072701))) (node (node (node (lf 1105927) (lf 3277083) (lf 1105927) (lf 1105927)) (node (lf 3154436131) (lf 109962437656616) (lf 3154436131) (lf 3154436131)) (lf 8412634141899923931268) (lf 130307766132963)) (node (node (lf 1812127763) (lf 3490121) (lf 1812127763) (lf 1812127763)) (node (lf 15906218149) (lf 138553766936676) (lf 15906218149) (lf 15906218149)) (lf 7315497035) (lf 59930565189709)) (node (node (lf 101715094462613) (lf 3506547) (lf 101715094462613) (lf 101715094462613)) (lf 103916265447573) (lf 14564368533) (lf 1657386792527724592)) (node (node (lf 14966579355) (lf 12482723847) (lf 14966579355) (lf 14966579355)) (lf 139100906021021) (lf 16980287693) (lf 140204310257855))) (node (node (node (lf 7379382255801213173892) (lf 3506473) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289445) (lf 128654940913716) (lf 128104984289445) (lf 128104984289445)) (lf 118211393151171) (lf 7449665575)) (node (node (lf 46732801122323) (lf 3424599) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 5436465223) (lf 132507057873101)) (node (node (lf 50031738740763) (lf 3473789) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280873) (lf 1108004270018969750) (lf 811091)) (node (node (lf 2885984291) (lf 16644104312) (lf 2885984291) (lf 2885984291)) (lf 140200551866543) (lf 17114587295) (lf 17249018097))) (node (node (node (lf 1679517) (lf 3506485) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 117661166649416) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 128107132035271) (lf 136904835670185)) (node (node (lf 117110136348821) (lf 3424613) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849709) (lf 16040714439) (lf 8855504637150434525356)) (node (node (lf 2214830107) (lf 12080685108) (lf 2214830107) (lf 2214830107)) (lf 105016045559963) (lf 136903762026697) (lf 3080313)) (node (node (lf 1351717) (lf 14228267092) (lf 1351717) (lf 1351717)) (lf 5033730115) (lf 1777873) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3522835) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 109961363914776) (lf 125906229469349) (lf 125906229469349)) (lf 55531042086981) (lf 15369789603)) (node (node (lf 270353) (lf 3457347) (lf 270353) (lf 270353)) (node (lf 4094009381) (lf 136353804124246) (lf 4094009381) (lf 4094009381)) (lf 129206509478091) (lf 129207851638955)) (node (node (lf 963857191877664902) (lf 3285391) (lf 963857191877664902) (lf 963857191877664902)) (lf 12550824099) (lf 5839151171) (lf 1144046262788374702)) (node (node (lf 6375612447) (lf 16912523388) (lf 6375612447) (lf 6375612447)) (lf 4094074925) (lf 2072795) (lf 208915598770236))) (node (node (node (lf 581639) (lf 3211553) (lf 581639) (lf 581639)) (node (lf 92370185240710) (lf 125355600674856) (lf 92370185240710) (lf 92370185240710)) (lf 47833655337027) (lf 130307766132933)) (node (node (lf 10134659219) (lf 3178833) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 138554169589866) (lf 3288719403) (lf 3288719403)) (lf 14027432139) (lf 68727060930661)) (node (node (lf 101715631349897) (lf 3408249) (lf 101715631349897) (lf 101715631349897)) (lf 846776247694688404) (lf 52232641470535) (lf 132507192074417)) (node (node (lf 8191210140627843104918) (lf 14227767303) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1135011022429913260) (lf 52232909938767) (lf 1153061708849987774))) (node (node (node (lf 630801) (lf 3244331) (lf 630801) (lf 630801)) (node (lf 101716705222793) (lf 17047126068) (lf 101716705222793) (lf 101716705222793)) (lf 963883583311200390) (lf 196819158614054)) (node (node (lf 46732801187861) (lf 3359067) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 6375989323) (lf 130307900350637)) (node (node (lf 102815008792731) (lf 1105925) (lf 102815008792731) (lf 102815008792731)) (lf 136351858458792) (lf 119311441764553) (lf 2023651)) (node (node (lf 3422871587) (lf 2080903) (lf 3422871587) (lf 3422871587)) (lf 139650796044446) (lf 140202699612367) (lf 3195139))) (node (node (node (lf 385041) (lf 3424567) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 131954818023496) (lf 102815948431523) (lf 102815948431523)) (lf 119310502109321) (lf 1117020815994978472)) (node (node (lf 7822230220957885309060) (lf 3359079) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1080961229026328720) (lf 62127843434573) (lf 1957999)) (node (node (lf 4093878293) (lf 13422862408) (lf 4093878293) (lf 4093878293)) (lf 105015911276699) (lf 14564270233) (lf 136905775456473)) (node (node (lf 55528894275619) (lf 14630920282) (lf 55528894275619) (lf 55528894275619)) (lf 97322144410151951708749891) (lf 1712289) (lf 3227913)))) (node (node (node (node (lf 73733) (lf 3277079) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 125354526933016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125907571876035) (lf 1876069)) (node (node (lf 1319057) (lf 3293509) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 128657491050586) (lf 11879686315) (lf 11879686315)) (lf 120410416439491) (lf 1062978719843958954)) (node (node (lf 13745439023113) (lf 3408241) (lf 13745439023113) (lf 13745439023113)) (lf 33538661834773) (lf 1744981) (lf 1974385)) (node (node (lf 6375596055) (lf 1187847) (lf 6375596055) (lf 6375596055)) (lf 8389107741) (lf 14698586269) (lf 16980484285))) (node (node (node (lf 1630343) (lf 3195173) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 138549740404776) (lf 26940786663461) (lf 26940786663461)) (lf 5839069255) (lf 1062977070778040516)) (node (node (lf 12013723795) (lf 3375445) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 17047617648) (lf 3154468903) (lf 3154468903)) (lf 14027432133) (lf 68727060930605)) (node (node (lf 7969822186296669536392) (lf 3506553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3422871575) (lf 1540282755446358038) (lf 141303419314353)) (node (node (lf 2214830105) (lf 14630838362) (lf 2214830105) (lf 2214830105)) (lf 1564735) (lf 14967070935) (lf 141304359002353))) (node (node (node (lf 9887797121271134814212) (lf 3178801) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560081976655523119240) (lf 119859250413626) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535120437257) (lf 132506789388489)) (node (node (lf 86321931657363) (lf 3539291) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 7449862223) (lf 132507057823949)) (node (node (lf 120409073885339) (lf 1187845) (lf 120409073885339) (lf 120409073885339)) (lf 33539064487979) (lf 16711885015) (lf 17114800375)) (node (node (lf 11476967587) (lf 11275477032) (lf 11476967587) (lf 11476967587)) (lf 4228259873) (lf 9371950412022486253726) (lf 3293443))) (node (node (node (lf 1302673) (lf 3359035) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 117661971955796) (lf 129205167055019) (lf 129205167055019)) (lf 7969930299079227113608) (lf 61030211084331)) (node (node (lf 47830836387863) (lf 3506535) (lf 47830836387863) (lf 47830836387863)) (lf 434227) (lf 12396716465226540220432) (lf 7584210991)) (node (node (lf 12684861595) (lf 14362386518) (lf 12684861595) (lf 12684861595)) (lf 855787295844221082) (lf 1794139) (lf 141303956185273)) (node (node (lf 55528894341157) (lf 15704662122) (lf 55528894341157) (lf 55528894341157)) (lf 13624729795) (lf 1859683) (lf 3244301))))) (node (node (node (node (node (lf 1204357) (lf 3211535) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 16912449553) (lf 99517145063587) (lf 99517145063587)) (lf 46734143692867) (lf 876643)) (node (node (lf 1695879) (lf 3350935) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 136353669906516) (lf 1417261) (lf 1417261)) (lf 1663051) (lf 13355929156955920744490)) (node (node (lf 5838725143) (lf 3457387) (lf 5838725143) (lf 5838725143)) (lf 417827) (lf 16174948553) (lf 132507192090831)) (node (node (lf 12684861589) (lf 15704342533) (lf 12684861589) (lf 12684861589)) (lf 4094124085) (lf 12765570287405265141786) (lf 1153058410315055288))) (node (node (node (lf 1220741) (lf 3162395) (lf 1220741) (lf 1220741)) (node (lf 3154452519) (lf 17046896664) (lf 3154452519) (lf 3154452519)) (lf 125908377215173) (lf 1603340847750594596)) (node (node (lf 1812111379) (lf 3408201) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 128658162139236) (lf 12685025453) (lf 12685025453)) (lf 1053955576194228418) (lf 62129722712141)) (node (node (lf 1261025489527685128) (lf 3391859) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103916265447603) (lf 1531270608053633044) (lf 1657386792662171696)) (node (node (lf 12819112095) (lf 11274616839) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 1745053) (lf 141304358756543))) (node (node (node (lf 79791760605864921497911300) (lf 3408169) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1333091880732508168) (lf 117659824472116) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 113812943986883) (lf 7449894983)) (node (node (lf 46730922074131) (lf 3539285) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 1941709) (lf 110016824868412175078228012)) (node (node (lf 50029859676187) (lf 3391869) (lf 50029859676187) (lf 50029859676187)) (lf 170428463366166) (lf 1108007568621101254) (lf 9445818464107209818288)) (node (node (lf 725166411895472272) (lf 16107044871) (lf 725166411895472272) (lf 725166411895472272)) (lf 516127) (lf 17114587351) (lf 141304224751857))) (node (node (node (lf 1417349) (lf 3391797) (lf 1417349) (lf 1417349)) (node (lf 58827831877675) (lf 138550948364346) (lf 58827831877675) (lf 58827831877675)) (lf 1477224663142137864) (lf 136905372803273)) (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (lf 7583703085) (lf 14966972619) (lf 139104127590573)) (node (node (lf 837756402579759250) (lf 11274616837) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455803985946) (lf 14564368585) (lf 3080313)) (node (node (lf 12013887651) (lf 13422362641) (lf 12013887651) (lf 12013887651)) (lf 175925887369248) (lf 14967054545) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 3326223) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 92369177608216) (lf 125906229436579) (lf 125906229436579)) (lf 46734412161093) (lf 7181459491)) (node (node (lf 927837191354318982) (lf 3473729) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 125358687682646) (lf 3288703013) (lf 3288703013)) (lf 12175256455500821782594) (lf 131407411962059)) (node (node (lf 118208171532435) (lf 3342701) (lf 118208171532435) (lf 118208171532435)) (lf 12550840499) (lf 5704933443) (lf 140203773485263)) (node (node (lf 2214846491) (lf 16643981317) (lf 2214846491) (lf 2214846491)) (lf 33539064504349) (lf 122060489179290) (lf 25502392428))) (node (node (node (lf 73735) (lf 3522845) (lf 73735) (lf 73735)) (node (lf 319523) (lf 116559507521576) (lf 319523) (lf 319523)) (lf 8412670172895966150788) (lf 128108474425541)) (node (node (lf 3422773267) (lf 3162443) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 17047519332) (lf 15906349229) (lf 15906349229)) (lf 5436448837) (lf 59930565189677)) (node (node (lf 101715631349911) (lf 3539315) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163571364) (lf 14295802005) (lf 132507192107241)) (node (node (lf 12819095703) (lf 12483354682) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 16980287645) (lf 140203773386943))) (node (node (node (lf 7379454313395251101828) (lf 3522857) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168319113) (lf 131953475846196) (lf 101716168319113) (lf 101716168319113)) (lf 927851487757353094) (lf 196819964149830)) (node (node (lf 29139004497941) (lf 3473751) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 6376005711) (lf 132507057873069)) (node (node (lf 50031738707987) (lf 3506557) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280857) (lf 9076798002144061472918) (lf 811059)) (node (node (lf 3422855203) (lf 16912449543) (lf 3422855203) (lf 3422855203)) (lf 140200551866527) (lf 122610245099727) (lf 1157564759124410608))) (node (node (node (lf 1679533) (lf 3522869) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 119860189937736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128107668906183) (lf 1117024664621449416)) (node (node (lf 6641530511650192507012) (lf 3457381) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849705) (lf 16040845519) (lf 9298240007368015970476)) (node (node (lf 1946378261) (lf 12482723845) (lf 1946378261) (lf 1946378261)) (lf 103916399648939) (lf 119311307448473) (lf 3080313)) (node (node (lf 29139809902627) (lf 14362001425) (lf 29139809902627) (lf 29139809902627)) (lf 5570601027) (lf 2105561) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 3178773) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 116558433779736) (lf 125906229502117) (lf 125906229502117)) (lf 97926090784102505085681668) (lf 15772442819)) (node (node (lf 401425) (lf 3490115) (lf 401425) (lf 401425)) (node (lf 7315234853) (lf 138552827412566) (lf 7315234853) (lf 7315234853)) (lf 120410282221763) (lf 1071986469458690250)) (node (node (lf 963857191810515078) (lf 3309935) (lf 963857191810515078) (lf 963857191810515078)) (lf 12550824083) (lf 5839151123) (lf 1080995317913600174)) (node (node (lf 2080595991) (lf 2080773) (lf 2080595991) (lf 2080595991)) (lf 4094074909) (lf 1794205) (lf 208915598770236))) (node (node (node (lf 1122439) (lf 3277089) (lf 1122439) (lf 1122439)) (node (lf 95668787273862) (lf 128654135607336) (lf 95668787273862) (lf 95668787273862)) (lf 4899528771) (lf 130307766132901)) (node (node (lf 10403094675) (lf 3211601) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 17047568490) (lf 3288719399) (lf 3288719399)) (lf 13758980293) (lf 62129722662989)) (node (node (lf 6789122479188201341064) (lf 3424633) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163456660) (lf 47834326425623) (lf 141303419347177)) (node (node (lf 1318945) (lf 14228185172) (lf 1318945) (lf 1318945)) (lf 1135011022429913244) (lf 52232909938719) (lf 1153061708313116862))) (node (node (node (lf 368645) (lf 3260715) (lf 368645) (lf 368645)) (node (lf 128105521225897) (lf 109963645616186) (lf 128105521225897) (lf 128105521225897)) (lf 1646665) (lf 196819963920422)) (node (node (lf 83417800140907063963435012) (lf 3391835) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226791) (lf 7449731147) (lf 139104127639757)) (node (node (lf 120407194837147) (lf 1089543) (lf 120407194837147) (lf 120407194837147)) (lf 136351858458776) (lf 136903762043093) (lf 2023603)) (node (node (lf 6644097059) (lf 10200743953) (lf 6644097059) (lf 6644097059)) (lf 139650795946142) (lf 140202699612319) (lf 3219847))) (node (node (node (lf 647185) (lf 3473719) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 136352864600136) (lf 129204227498147) (lf 129204227498147)) (lf 128106595131529) (lf 1117024664621220008)) (node (node (lf 1237015) (lf 3408231) (lf 1237015) (lf 1237015)) (lf 1080961229026295952) (lf 62127843434569) (lf 7584211051)) (node (node (lf 10478020867438799962132) (lf 14227767301) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 105015911211163) (lf 16711884953) (lf 136905775456441)) (node (node (lf 29140078370853) (lf 15301640209) (lf 29140078370853) (lf 29140078370853)) (lf 13356277955) (lf 2105505) (lf 3293449)))) (node (node (node (node (lf 172037) (lf 3408153) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 128653061865496) (lf 1368103) (lf 1368103)) (lf 117111747289283) (lf 59930162520133)) (node (node (lf 1450129) (lf 3342661) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 131956025983066) (lf 11611234469) (lf 11611234469)) (lf 129206509461699) (lf 1071985919098699946)) (node (node (lf 18143619768329) (lf 3441009) (lf 18143619768329) (lf 18143619768329)) (lf 29140480991253) (lf 46734814781461) (lf 62129856946257)) (node (node (lf 6375858207) (lf 1105937) (lf 6375858207) (lf 6375858207)) (lf 68723570810925) (lf 16980336845) (lf 140754468831420))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 17047027752) (lf 22542605918217) (lf 22542605918217)) (lf 5302181955) (lf 1062977070778040484)) (node (node (lf 12013756563) (lf 3391829) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 138555109113976) (lf 4228243499) (lf 4228243499)) (lf 1712333) (lf 68726792429645)) (node (node (lf 7969822190145161576584) (lf 3539321) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228177943) (lf 1540278906820018198) (lf 132506789224625)) (node (node (lf 10625473221738958618640) (lf 15301640199) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 516155) (lf 14967070927) (lf 17249067261))) (node (node (node (lf 1286289) (lf 3211569) (lf 1286289) (lf 1286289)) (node (lf 8560118005452542083208) (lf 125356808634426) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1477224663142154308) (lf 132506789388457)) (node (node (lf 99516071190675) (lf 3211615) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 14027448519) (lf 132507057823917)) (node (node (lf 102815008776339) (lf 1089553) (lf 102815008776339) (lf 102815008776339)) (lf 33539064487963) (lf 14564384921) (lf 16712130775)) (node (node (lf 12013838499) (lf 12080021521) (lf 12013838499) (lf 12013838499)) (lf 1441185969645944864) (lf 1827033) (lf 3318163))) (node (node (node (lf 1433745) (lf 3391803) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 119860995244116) (lf 129205167022243) (lf 129205167022243)) (lf 8560226109437932765320) (lf 59930565173323)) (node (node (lf 5838675991) (lf 3539303) (lf 5838675991) (lf 5838675991)) (lf 3959857203) (lf 14027448521) (lf 7449960527)) (node (node (lf 1286299) (lf 14630469637) (lf 1286299) (lf 1286299)) (lf 855787295844155546) (lf 50033349713947) (lf 141303956054201)) (node (node (lf 88253503491431971867082756) (lf 16107044881) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15235342531) (lf 827491) (lf 3260685))))))
set_option maxRecDepth 524288 in
private def p2466245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73c18480fb15ad0d5e37f81ed06ae193450686ff0dea26744ae809119361edc3b085b313e22c8c2a0435780fe01f41de83d106ae27841d4830f0a5a0cd21abc99d12ba024418d82fd06ae0d0c2ac8b2313e1329e3278ca5887a154c4f84ca3933a257404880f901f62b62329c0a1013e026c2ab85710cd227c44ec874904ba098c21e86f5043e0d3432989e111f60bf407f87e910ee0d12650c0a1013e026c040807f134219ac3a4825d08fe1bd410f84330ca623d43f789330eda28142b08c9f8472005c22a4c9d85fe0e1c1904c9b8dea1bdc3d987bd140132663fc805c992f0e645de4ad395a624da64ac50b1927034c2914c9188261892647c3bd06f532365c9862495e71f4c5794c8b8ece24cc3f788c9191310f429d4c878d561e3a642c76701a631fe63f893c99071d2c5004c81929e31fe5cb852298fb0e643c94c7b81a60c8a63cc62518ef2b4c4764c758d4a31ce3c78c71973e251a637c4130c4a31b65c8852098d7099c13585830b02052c0a7848d09122bb2457c941115d0ede1fc84b7085d0ed61db806b076931a63cf85af17d530162828c0498cf02f40884c65898212f431e4c6389721292630c4c700e216ac3784c5f898610aa62ec55d151d316e2b9855d14d93166261842e98af027405089f10aba17ea62ac039007a15444dd4aff8b422bfa629c5750bf531466188866989f15642a64c4d8e96312e167874098932e842924c47924622aa622c6a10c79310e2f5813e9883261c3558982987f1dac5e88b8b126930f6155807098770d3c3c34c39869e1e1261bc7ef119214ea61ac661181130ce3828b329863252442348cd92722332617cb050a7530b64a988c898570ba41244c2996a223a2613c65b181130963aa8c23842a197c31f480f81fe203a5d6c3b1075e2eb2610c607183f10f43274c1d8c221d6a5cdc021003e0bf45cd4c198a5e0cd2407c0f71832203c4c74bad8dc201c2407c97b101e1d844cb480f92f6008c00f876b126a1f9445f8997175a14a44bb47e380f61f8c4074c1981fe306260dc1650b1d30266048982983325ec07b8b81132d305e17e8324982b0fdc2274c1382ca0e0a608c6dd00e1213e3f6884e909324e44244c0f98061e4a606cb931699302e35087909813008c0108b70980f109c31e4c058dba1d2a5f5c6e117d5300e568886898032b444604bff8bfe193a5fec5ff0ca92fee5f6884697471ecc5d187b497f30b5c0474bf797e2222a5fac7eb17e724f43b54bf19292219a5f7c5bd0a952fb64a488ea97d71b8c0384be991ce208a5f3c75f16892f96333878297c721c44a9888897c31f9c49b48279282209a5efc937127222325eec88d0fce24dc3b44bdb8cda2e225ecc1b307ad2f5e187837c9053250c4144bd58d6a2d2a5e9c3a906f92f46011801f178d2f3e3858bcd8a021d1a5e5c2150cca18fa5e4c42900e12f1e2858524978b0e343c9484b8fd2212a5e1c75310ca254c4924bc18dce01c25dfc76117592ef63b68bbb8f262ee649a8bb79292251a5dac5570a992ece5728864976323ac3288baf8fca23da5c0c55d0ebe2e025d6c55317012eae5b4824497532b8c4384ba7964a0c825d2c4a30b1d21be3f6886e9747176c386808e974322fc5cfc7e5173b24d43b54b9b8eda24d44a4886706492e662928b978fd623125cac7c90f0d2e4e2928b9191de248c4614b8f918a2e36473886c9717252445f4b89869a1e225c3c629170b2c4c4354b838f7e1e7a5c0c5c70a952dfe35a898296fb193c5bdcb5112652de6593876c96ef24dc49c891e96eb17442a84b738876193a5b8c5ff0c512dbe455892312752db62b4878290fb1fbc43e4b6b85f61d4a5b4c84b0fd22d9e49d876c915b1fac4564b658da21e7a5b1c56d0f052d86221853b09ba193a451c93111452d7e303875296bb10f42314b5b8a2616d4221853a964b1db4592886696b31f343c14b578886181c37f864e90af20b448a885696ab0bfc1c8832096a70bf411483250caa21945a8c95311e92d3e2618070969b104c3144b4b8bfe189a5a4c75d0f8615dc3c34b478a1a1d4a5a2c5570a952d0e15a826c9683190431f84c50dbe01c259fc6410c7e13142154b3589da2cd259ec27f0d3d2cee30086a30d092ce630086ab0d052cde4a2890192a6240259ac2db011d2cce3ae87c10f612cc625d82a300e12cbe12188f512a62112596c27106fd2cae1e783cd011d2ca638587bd0f612c9e4758b25929224d2591c107020a2b62590c3410ca22c7e43b8b1d924623ea58dc0c30a452c660f68642962f1d841e785db0f712c563128b138fd223ba588c0ff06852c3e1148340961b034c585c53d0a462c1658288c896131f944338322960f1f9445f8522960b1fbc45e4b038c8618f43318218960300140fe8aea95ff167c0384afd8d321a7c15784bb00e12bee16b81ea95f3201c57bc05d0fae1fea57ac6f70ca12bce3e8800495e3185c251869c95df185c30c801895db0014575c05d0fa225043fc4ae98eda0d04573c93315cb254c4384ae195c22142571c7ef12661d9a570c94111691b5e36c86d700e12b7e35a8add87321e4256dc447093a100a56cc22f04622b5e002807b0faa250c4034ad5900e01ea569c78f15a31f9c4a54acf8ea61da4492895312652b361fd83f90d2d2b2e07285309593081c1994ac781d614c2562c2150c81) (q (ReplayFast.packedGroup 6 0x2c363f489e10a1633aa3f4c50b069e0d344ec89dd01fe14f446488cf0fde1fa442288bd11f62c3467ec7830eba2832586cb0d13d2010467d8ce513f133ee32d8a0119f308a4676c2e9048d2c36050809b0cc227e42ff82290a421954202843308f92c2e07b89ed13e2142c2d98b0b19da2812585c9ed0b662c2c4f080f713e2142c67c8b0d13b133e64f080f713da27c4285809d013601f44d0811705fa02d40a0835113ba32ac43c87eb11a214f2585c09d013601f44d08b0b19f2281408a834f028133e607b89f119ef142c6764b0b81ee27c4061850b161533d6616893299e72e846694cf18186034c19889e099df142c66d4ced8a7a2fd65fa88d099d7034c66988bd01fe1fbc464853c99bb33741914ce987520f42673c2e90e4d3396209852099c7104c6368b4c99c3142c2904cdf8dea193a66ecc2d10c9336e07f853c99b31bd43d84cd796f22d3266ac34d0f09334e285852299a3142c5674ccf8c02189a666c4a70b1d332e3de879e96eb1d845ba4cc38fd223bc3134cb596f2189a658cc9108262e4a653c013002a224630d875a8fdb1fb44484c83845219423f3c94b0fce23b43134b9f98021e525b5c7ef124a3292575c55d13e12b461df8937860a2c3a455c357195d208e07f852d860a0d0a1abcad111d9036e5cf80da847f10f432a40db93fa249c4a3835713ba14b450288ab01b608fc1ac47d38dea194211fc3850eda24dc3f3888d12661fbc43881fb13c218046588327070a07b465383a90ea227941df8341047a0f8206dccb506ae277464181fb13c2251c49381ed13fa180406d89d901d60cd45b58513190e27d42cd8a0881b714b45028cb506ae27743b6893d0fd6208c49987ef10e2320c28e81fb13c207c449381ed13fa18044ce895d19860cd417d8b6b0a2a145c07f8345000a2bac11f87d1024e1f4c0b880da999310443124cc386ae277465a852d140a320c3b6893d0fd6208c06180ff15d5330628a8af295d70494020856713d122ae641852d140a32d4299835713ba07ec4f081ed198627643b68933127a1fbc3f58871104622ac197833705f6030c07f8345047e0492455cc83196a14b4502835713ba251c49389fd070a32c40f681fb13c214cc66189d90eda24f43f5882312761fa445589330fde21c430083a913ca33042b389e919920ccc061843d0082118c23284af15d5332617d8cc781fe33161df83429987027404d807d134203ac19981370626045a660c51719812bae0f881f9133a2574048856713d201042048129000a06f45754c83996a0d5c4ee81fb13c2249c45f81ed13fa18044f6850b16d6320c58d8332990727f445f892706ae27740fc81f103f6278465a88eb13da18042858b6b03da330c5048ca713b232dc6418523081a32b2661c9ed196e142c30086ab0c4a324420689e90aea2764656852299830c343a94ca78266329c19a4cb593e2157c296835713e20d6465a4cbf8452195265accb50abe276265ec76d19772b9c1a14cb586ae277447588bf13fa154c0fd89e103e207e40f689ed196e32d44d08961018632b419983e919730c441898018996f180435684150c4932d62ad89e9193f104c2944c838c0232d2296c35713ba07ec4f081f103f2249c47588bf03da27f43008c9f190614b44f885650aae27644f68cb58c4a1ab429485210a1e32b2296c9fd196a27b44fe86010c4a1aac504859b0a5a27d4199851316d532d6300850b16d614940618332990727f4300877f0f021894050809f0d421a8c6414cb3887a14fa658ca09195f1aac3c84c9f993e15cc4f44cad933a257404880c701a22bb2655c2290689329e1d489e5194b0c143a94ca38c021a8c3124af98a7e116c09248a1837a033c09147d592861f5244ecaf900f52266219853e8fbf03fc29f47d7852a0a3c1f340db902e036a20bc0ff06890d5e4fe860106ae280435186f7047623ac0f6899d12ba027c04d80910c4a22845028767126624dc49e87ef0fce1fac47a891f1046194432787250e4e087c0e583eb095e1164266828f04b222644f081ff069620ec41e884113b21f4c3eb87df19461f443f9889d000a011c20b80c70249228620288a113d2327e209856913d92286050809f0136020403f89a10ac219b412e8c9f08fd226645f899d12ba02443b38933126e1fbc3f3887111ea247c328864f0e4a1c9c1f584af08b2133445087d70faa1fec44c800500ba105c06585110a45228615b899d0122201c450807b088a32861e3810719370bf41a143578ff20d5a5e3c6890d0a12b424747f98f8a28321abc9fd0142027c1ab86a10d561abc35686230e8e1d2c50486f50cd219ac3cf8385140a27a445f823b124e219c300876d12661fbc47a86510c9e072c21e843713e22f1c2cd855913ea27643fc875305fa27841d4830513c91fe64ce895d01221d4428d80050fa21f4c3fc883b00ba07fc0678322978f27b4290850d0b2a27d2571c0d3178d0d5e47589fd0c020d5c312465395c623d21abc9fd0c0207b42028ca113d2104c4f68653140a027c04d876d12661fbc47a835704b2087c652865486af27f430081ed080a32844f4841313da194c502876d12661fbc47a88c910e2102430e80a1013e018c0308ca70dea1c0437f8747141a1bc41ab8655087a27c42ac876113b21ecc1de8c9a99530e1c1f14c9b933a25740488341068e) (ReplayFast.packedGroup 6 0x32144f04b8d918a2e341914d5f8ec2154c4f6807f01021dbc49a8949117e14842028d5f0c221c5a6b1c4050a4135862ee8a0d100f1d843d847fb80f6201c4a182e70ff601726afc79f0c860cac3ad4ba188262c2e5d08520919317bc4fa85dd0a26232450285690ae627b44f48b0b13f2104c29088bd12a623d4506875d1abb1ec437a8d5b887a2ffa667c6a3199d35666838342961728342f7806300be232450285690b6217743ae87b5077a1ec42bb89d913da01fc0408b0b13ca34cc4f083a90f3e1b6c6abc6d10e2d34ce07f80d305fa334c1a18ae511792c2e2ee875d0f6a01fc03e835b07a123262f785dd161634cc46489ec9a770e143cf48c993ea28342db85b50a261dac49a893b126625244918953117e23ec43888c919a614846ab83bd0f6e1bd469d8539067f0cfc32b4d3b933a02444ae853f087a11044f4857513b2031c56c8d3a9aaf2674048895d1aae14fc1a3834308820c2456c4d57933a02444ae853901fe27642ba89e9080e2c8c6a9c6550e9e0d026a3c34316460d02404c80900f534ce4fa85130ace15ac4ec89e90ece24cc4a988c91a3b10f43ef4b7d96fa1d9a585c9f50a261dac4998953119214ec68e85751615347649989531192336c4ec4c318a76233c49188fb0c9d2bbe36d8cca8fdf1bd43a347e598ce1d6a06dc0db0f4628243e187c5140a280456989f90ed224d43f289470f3231f44fe89e10c221fa6187875a8f331a943c74691802a059466640db8f861f1450287e90142026c040807f1342018450086910eaa1d5c3d0876106f60df44f8826518622bbc4fe82830dee181c00b81dd08aa347450487990b3627b42858767126624d43f787e511ea22fc4758c210a4227a4202864308fa27e406d86a30c4d3476352878f19f72cdc3424aef8d221fa43ab837d140a1d543d0837b186216345774c31810201fc03e806300c2017c0b48013002a0a0c2528aef8d2e1a843cc8c7314111a463f485dd00fe01f4030805f0f7230c41bd837d15de05a400986910eb52bbe0b28aef0eb530c6502830f13c21efc64b8a0896db106c337437989462bc41bc858e8fd31e6c1c287c30fd22822577c08100fe26844b08aef0e2d1fa65de8a048f531d842a546918d220a0a2eec5e30bba1ea4502875d0fd22db42d987e91a3a27c46998a090f5228142ee875d1a8e280403f89a100c2258461889e11aa60e141c689e5061e35646ab87e511d633ec4fa858b0eb60e042fe81e90506184457789f901ca1ad419a81ed0c4d33ee2898cfb0f1e1ad44fc4d578bba1ea4502875d1a3a27c43f485b31196355a6acc5dd0f5228143ae8d1d13e21fa42d989450fde23246abc5690b2230ec4fa89d91aab144c66d4d538eba30c44f08d5313ba0ba43c989470fca222c48e83e1077a0efc4f2830f0f661bd439386b50d4a27e460e89fc98630e646a989dd05d230c26a9c99d12ba0244331866d13f227a435a843d0bfe1e5c4a287ef119223d429d85410caa193c28a86fb164530c661889e9045210f46a9853b11921fbc4a287929aa71d343c98d3d0ca930c633089f904521ad40fd8797048630c44a34cfb8ad21e0c61d86610cc627644f489dd19b60104469884f19f535461c887928f5331c46998a091a8e28042ee808100fa018c02f8bc513ca1e3c63e87930d421ad435289e1070a27e44fe830f0c2235443d48697094a00540b4875b0f5a2f5a3d4c30f0f521d6a6a8c5890eb61ea434b4d478bc6351a6a7c7e5128e31f26a6cc7d13c1352658683309a8f1fa468e89f10bba34cc50480a1013e35245028d471a861d1a6a3ca090dea1c146a289fd1a9a1d9c49989350fde1f9447a89470c9e1e3c21e8d469a9b2824050809f1a861d2a6a4ca090eba353437a87051a8a27f46a489dd0cd22db26a4c22916da196c32889f911ea1aac6a44d4d9412028404f87490e8e196c33486670d4227e44ee89e9045217fc21e86551a9723d46a4c7ef128a1e3a6a3c6ab13d219744fc4d458e0a181c4fe4d438d4231ca6a0c7e5128e1e3a2eecd1d0fd2020403e85910bb92b4e3b486b515a534fe2ff8cbe9a7b2d444a24d3b868a1d3c3284d398f2607ec69bc95110de0c8248dc953123534d607581409a6716943f44d3191d62d2a697c6f70c0e193a59ec619167934b617e83209a570e14350879e99bf10cc66f4d2981863482693c3bd0dea1eca692c3590665348e1aa80eb06b1348620285309a3f07ec5a547e98fd234762e38a0c9a37159461d4d198e321a5a68bc5211a2b2d4445e4d138ac21e22688c5ff1905343e68088e89a1b08a43a98651175f2ebc4934875927221d247cc93911f1342e0fd8321170a2d3263fcc7f0ed934261c383649a0f234447388789a0b3294681c341124e25244394d0185fa24963f789250ea533fe00980150c3533f64658949124d33c6285843d082614ec58285208fd327b44f8850b0b66028404d85df0fd228143b58933126a1fbc3f288c9117e14ec2908433080a33ae23e8b0b887a27a23f4c5e313da026c585809d0fd204fc4ec878713e2142c2d9808100fa1d5c3ae85dd19b616544648a090fde22f44a28cd319e22c361c287928fd32c2c4f889ed0b66027404d85e30fd2278458689d902720d4406189dd05fa33f44f689f119d627e40fd83250fd721b43f588c519a533ae285866113d210f4617cc2f19a5))) (q (ReplayFast.packedGroup 6 0x133429d4d0380da01bc1d94ce98ed22dec32a4c6f86660cbc0c380f098ab0e345304b3f967e23be01586408f3b17fc637432b8f821d7c6ca8be50f3a23bc1958083010a25644d58b2918aa33a46658c690d421b8c5f581890db6256400789c104360cd417d8d029b030c1467ec3bf068131563e0875f1747171c3da4b298cd23352195c75f165236543e08ba30f820cac3868d9a975f249c3a9432b9b2a1d7c594832b011d2d1e3038b209657082431f432b8f821d7c2ed87b10dea06bc5a28c331b2a2ca459583bd11de2f9467e85510866305422783ff0eb60bec6c08ccb06560c9c6d187850cd231542ff8bb5146628bc3278baf168d360637a86a10db61cbc3c2834d18aa17fc5da8d9698ab2a9c51a8607176b08a46c0864e91df1d7c5948d950f8214cc2e887b50f6230cc62a870d011e06ac0d7858f0aa2167c6d0479d8ebe2ca43e08be51b2a14cc18d879d0ba21ed43d88c5516561c346d3808e8f3b1f043af8bb50f3a270432d8d9e8f3b1d7c5948d950f822e8c6c98bb50ebe2ca43e08be51b2a2cac477879d0aae159466586db15362a9c52f8a81143a143430382ff01a62316462852297f300ec5fc4d938e0a36725dac75f16521f045f28d950bfe36a42ab87831b3223bc33483851b5a0bf45da8d929b5317fc3af8b290f822f946ca8da90d42332c3ce8dad05fa364c4d989bd136e104c2868521118b23145a388e7125936a63af8b290f822f946ca8da91b5636b638683cd0f6536ae17e8d031b2536a62ae88ee965317645944da7835e33f2681c5ff1a053696177870d0e91340e4d989bd162a26da477c7c117ca1e7466586db0d961a846ca875f0f0619a439788070f6617446cc83bd05fa340c2ff88ee9b3331a4672c027005614c2477cd971b3207ec31388ef1246230c1c38a5914ae29742868ce49a07297c1c382ff1a052f963af856117c936861fe84a68f3b1e746d0875f0f8236546ce870b0e1a0bf438283851b4a019c1558da7002227143038bb51382196c6d187830a56317a6d3c75f011e176c3da81af17012ed63af8039007a26cc5da89a89b4b062c18d83b299c707ec6714da38cb619126d0c75f0f8219a46cfc55d0f0536763e08d9b8b8e201a5dacd0b176a26da681cd99154e2a0454d8a350452181c6818b469b33362c6cbc5ff145a28cc5178b1588262c545a34d958a66017a6c9c08f1656176c3da4d8b83f6362c68f4d91835e15426b7c75d0ec22a5267ecd6f0aa132966528cfd19b5363e5fd82449b1b10f43a98baf0c9d20164a08804962b2c544954d8b970a0c826c4c3f9094d30a63278c290c49361e3a98cfd0a752eb64c28bad149524464a089109a6325246984d8585fe0c825c8c521172218a26c1cd710a75360658f83409aff1eec6a641d99aea07626bcc75d0f821e0a6bbcc8713f935a6350878e99d70ba439649e5978a279247dc59100fd22fe050809b086633aa0ecc07f0b22282402f85dd014202744f6850b1ad217ec2bb857313b227a421e81d9140223ec6bb864f0c12182c45f894911961f7a45fc8bf128e1484291878f081e1af46564d778dea28346a6c75d0f6123ee285828d91f6248c46787de83b3142c21e8d4d13f2028404f865b0e961d2435086c90dea27f430381d9129223dc32741d9917e251c48189270a42148c3ca86850ea6103c20381d9051a32b26a6c0a1013e17fc2098521117a22fc46189531292248c47a88a711de193c23187e50dea010450089dd0cd21d22666c7710eb5324635a841315d71e3c6008520918324e446048ed927223b2410c9391041017e648805f15d6281265cc6950b1d32462ee805f140a028404e8d690bf521ee17e887b18f92ea60f0861a915324e44544ba5866a2782475cba9068d21ee4a588750685017e4f8805f1419219e449887a80fb184431e405f8ec201fc02f8a010bba028404e807d1342020403187c50bf6201c2af86f51a8a1c143b3893b124623ec32784330aa204441bcc0150176333202fc07f0b22017a06dc0bf02cd017e03f859513da036c504855b0abe27a44ec807f0bba01f402f876718ea24d44fe894911d61f944fc861110ce27846488757061e0c4c1bc8167174932466bb875a90cf1d9c49a894910ce0bf4069887187320c8a3f2c5ff0d6a32421bcc961134232e43ad40db9af203dc6ba8a0900fe17746bb8547141a1da4499837912a61bd443887b9100e0ef41a1830501b627921bcc43300fa268449a893b1292248c4a388fb0f32193c32b89fd0bfa17fc10f82290f1e27e44ee86a10fca027c04d89a10102042c1bc834b1a990de613082590cca0854104844f0eb60de418c4d7d91ee35ee35a8d409af317742a58d778ec228326bac59500fd35ce1de83e49ae32c744674d6f889e005400b83ff1adb0c643ad4d698f8628323fcc7f9140101fe03f85dd014202746b48a090bf628343e180db140a27946b5cc71178935a603f85dd014202746b28a0c9acf0ba43954921924624826b2c7bf0bf535863b085469abf0c4c3ad4d578cba301a62bc7cb0bf523263b7893b124623ec641407f93ea177403f807d00be018c2f788c913e2315c2a9855b0abe28144f685b113d227642868ba113f2358450687610f6a355c36d8ccb190a33a44f04d578bde154c4f6855b13d214345d089f9141a01fc0408d570abe27642a989ed1abe) (q (ReplayFast.packedGroup 6 0xefc1b24e37925a238c4948e358ed62ee46574e3381fe15020d6c1ad02d138c602082489c5f0b5416c81ea9c5b09fc6f386989c57379c34b4e29807a00e42a64e2783620452712c4eb08a9388e70e8e21956e1aac5574e1f8dee1a0a70ecab71c322aba70dc5ff0d56189270cc6010c4938267048ab10d562aa2477c02911dd34fe5578d3f147d385e04487189c2b1864709c3110eb5384639887370d2d383e30b875a9c1b06c408b4e0b86221d6c0f0832e809f026c0274e098d4a1ad45534e01800e002418c4dff81fe286a5f1c1890a612ebe14e8698936f004c18989b693ab0e4435a89bb13a3300c3c849cd8052009c19b49c98bfe08a44e2c8950caa14dc1a249c18d2e260437949bd8c8625660ee8958937707ec5aa49b781ca26ce19983310556086a4d7cc99032220124d5c2ff135307ec19049a5877e0f824d0c4a30805267e2b689958cc21e224c0c69705461a7a4acc29f0431255618283bf04520d044a9cbe307c125260fc8b4a92870bf47004019931a006249cc97d127124c64bc8930925f2654497492d932224b2495c999125524a64c48928924725d4491491592da2452473c96511cd238e4c288e291b725a446d48d792e2235a46ac98111a9023e4b0808e91a32584468489792be225a01bc025006d00b64ab802c910f006c4434941859237fa027c025009d012e012804a809b0094026404581260112021c0930085011e0498046808b00bc0224043805e010a023c02f008d023e4ac808e80230044047400f801e023a006c00d011d00664e48018927326ec00c4931936e0062497c9d1003124b64e680189257275400c4929938a0062491c9b3003124564d5801891cf269400c48e39382006246dc9a90031235e4d7801891ab26f400c48d19342006244bc99f0031021604280188107020c00c403d807a006201dc03b003100de01b8018805b00b400c488792aa0062043c087003100e601c801880bb221c02e4005910e0012421c887108501ee471807a8fbb238c3ee483991c620e23fbc8e30fed1ffe48a87fe8fc324543f047db922a1f6a431c91510c51f6649887d8907f24c441f4819926220623fac9310fe9214e4a18852907b250c41e485192822142409c939102522564a48bae8167252405948939292235a43fc94910fd220e4a988d48343224c0d04177912605da405c8931015216e4498882904b224c412480d91ce2032401c8e7100520c647388da905f239c46843f592460fd214dc92305351d4e4978752902b24b43a9481392521d4a408c92b0ea50fd644a83f4901b225c1fa429b90b60a6a0d0c831034105de417817681672044059480b902a02ca401c813016501ee406807a8fff202c03d405d900601723fec7fd00b91f863ff805c800b1f8400247dd8fba00123edc7db00091f663ec8004994f180458a4c298bfe30a2591c03116452b660198ad8817f02fc65347d180421f42674c5ff19d137b63088dec975b1b6c5d64e078dee30826e8c3511ba12f4e1878bd2821300c408442eb812e0baa0dfc095037d036600f80d88407008410141ff804207fa100c0210401111601a84448833008c20c44fb813213ea022c01d0089010e00e804289fb026427e4047803a011a06bc01f01ad0f563af83d49bff027c6ff4c15807a305262fc02b18bd31660158c5898cf00e46334455807a1152228c03d08a1114e01e8452889f00f4227404f806e013a284c0a10a1103be01380ee81e3009c07840f3804e03ca179c09f05e50bde04f82f685f3027c17c41c7813a071a025c0370095013601b804c96870a245a14b35807a2cd2088c0390221045601c8114822700e40894237807608da08bc039022d10ae015842a81eb009c07a42f5813e0bd211ac03b046908e601d8238885f00ac217442d805610b2218c02b0861086e014821a843b00a410e4219805208626e7c0271b9d362625b8d88876f00ac1db4e058cc61e22701c20704220a0a3e8c5ff0c12182c00282010fa2250441d4e018e9e0c1c0ff86269bff0a7417a4dfd8c221b4c31f4dfb80de0eea5afc4a10d39249e4a4892716bd37e63a184e30e9537de02484829beb128427849079246241a6f5cdeb0ed537ce024814090d324e443449039292240a6f8c75d0f6537be13882dc9bdb1b4c34b84b70c7937ae4a389349bd3144c53e4de78d9a1b3c0384de58dae1e7a6f1c27906f52016402807a9bc30a8c1414ddf887a36a26eec4c30c852e8e3b08ba29bb70e843c94dd9858e0b141a0480180ba238c4004dd78e9a18926eac6a50f2113063a184c10e9136866d087248fab1f54002489b9262226a6e9c2b9056e0d026e8c66d0af21e2a6e7c0b702f603ca6e6c1e503c60dea6e5c28306f5372607f8a16928f25244a387909b8f0a7c1bd4dc58dea1ee26e1c21f06893706117860b0ca136fe13f837a9b7b0c3c1bd4d138ebe344a6ddc75f0f1136e622485469b6f17443dc4db38ebe36ca6d4cda90c9d36d6331878492371ad46d348f5923623d26d9c66d1a2536c624f84029b5f181c5414dab8a2629fa6d4c74d0a7d369e3938da18f222edc48e4d9d884a18f2608c38306f605f457e46eb8dbe3042374c6e900de1baa6acc06d00d61bb25a2cd590fbd0f560d781b316890f4e1ea808907a5366616a82829b2f16bc2d680709b2b16a42d58070849f094412784849b27) (ReplayFast.packedGroup 6 0x2af454586070a1a225437b8fab91ee19427d4c22905fa0e14190886515ca33f2776ca3f1f4e08a417e879f0c7a0e14190886b10962c741228fa91a7d2ec63b98a0d13322ec43cf83ab1b292ec67d18a3f05fa28344cc86a117620e141d68d8b17822aba5d8cfa30eaa1de43bb831b0ebe2a643b98757141a26647dc8fab15162abc5f18c691dda379455e8bb1156d3e8e3af8a990eee1dcc3bc875706a23e8a7dcc6a10a160bf418d8a0d133228fc7d58aaf0bfe3ed67a18d1e9f5719045e0895902fe0e027d3c1ed03f63ed27d1c2fd063628344cc8a2701fe3e8c7dc8a691f76207c4398343077a3e9c5458fab02460f6c1914fbb944e3e8c18d8a0d13322e2c5f88323070a1e7c7768c9515153bb62988d971dda0a8c1c04fb985fa0efc1c38fb786862c2658488729f6b19045574fb38ef2289c7d1875f153203fc17e831b0eee2b0c7d688651f562b9454583430a622f8c1de8eed1f5e3ec61df8a689f5f1d5c1be838305420eea7d6c2fd10e13eae285886510da30b45f4853f024a3ea6219843d007e120453d4fa78a623bb46cb8fa586fa0a841c14fa185fa17fc3bc8f9f147e0d4451383991f4218942028fa3064621a44a58ade9f47030c069853115153e86589894d0f2d3e7e17e8f9d8732362a7cdc38d1cb13e663928b770ed12ec637b8601069e0d4452a8a3f199e08a45d842bd857a074c1364f9797ae0e041698de09f2b085431f4f938c023d0c6674f91873a06f41f34f8f86863de41e388049f1b23b443486271f171d3c1904f899e8618927c3c2150daa1b4c1978333030e01c2580c1f516010e7e1cf86c10f213e16302830111293e0e47a87269f030e447bfc323171f2e3c2914f7d835204427bdc19f15a93de61a182c306893dde28a84350a7d3dd6062830306452f26298818b17913dce332804909013dc655b8af58c0e2bd27b7c00f002200e27b6c54d09d63052763c09901263b1a7b5c92717393da628685829ecf02d40774f658a2a22527b1cf5f06c53d860698ed09ebf0734145826e9e833d044a642c185822b527aec82511a53d6e4a288830b0130de3b4850b186d3d6642d89509eaf18244094f55972e20527a9c2e307c139562868e549ea314c47a7c5a31e9b11a47a5c3f708593d261c28d84999f07ec6674f47971e14927a2c4f30bf53d0e58988109e8324843924f0b81323c2a5e0c6e517813cfe2098ca29d573aac0fd89f69e7b103c22f4f398bba3ce279dc5a512f13ce604e80a10bf53cde01a80310a7d3cd64028f338fe20112798c50d124d3cbe27f85fa9e5b103c2904f2b93562a6a794c64f0e9a14ea1c9c3930d7a1e42111c60b0446194277acef50d313c9e1fc84b708593c962b68f0e9e47142c6444f099e12117a745c2ff1d153c863088ddd0c22190c31f87310cba3c7e566842a9e3b14342904f1b886a3c3278cce0714f53c5e2bc89949e2b2edc4394f138c7e190c330842a9807300c6a84f11818614c2787c4270a613c3628a853a9e17025c3954f09985a2292783c6c119313c1628988949e0715946dd4f018a1614ea77fc3871cc93bf6364863c9df70a8434c4ef98c863bde4ac869c9deb256431f4ef3956618045554ef189f21a9c3924eef8c321d6a776c17b016e03ba775c229048d3ba61fe84e5089d3b9e3b4893315ca24da772c6d10c853b8e02184649dc3099434c4edf8cba18fa574c22915d13b7620784669db727840068011001e245276cc1f90d822d2a76bc7e1105a0d0c76ac197015a054a769c43d08c90ae616182b9048d3b4659283229d9f003c46d4ecd801e24b2765c0a50a2e14f2407c01f003a203c0924ec9884e1912763c46713cd3b1628880cd0a453b0e58e88109d8317fc6854ebf89b614ea75cc8051d722b5275ec0d102513aee3cf86e715fd3ae664c840b0fa93ade28785110fa93ad6308863e9d671fd4111804504893a7e2bc8e9e9d63142c54c4eaf971a334a756c43317fd3aae049809704913aa615d82c504853a9e28880cd18fd102e287840b0a413a9629085fd080a190a751c2ff1d430e1c6c5485782a6215c1374e9f8cc21e0a74ec61904ee1a6274dc50b0a793a662858812871f0bfc1c78e9781aa0c8a01dc011001a00ea74ac685095a1a22749c6110daa190a748c04108cd3a3e3048e8d8c162b5a745c60712493a26192851f8e9a147c3144bb3976626aa743c50f0a222bca742c51b0fb13a0e362805d121d3a062ab8e7f8ebe1e0a73ec1fb1a5139ee37b8ce69a532fb45f886291a520c9273cc60d1cef146444a4e75844e088c56b4e7383da18fa738c6410c7a0ab410c4e6f83ee0c82735ce6b1b2d39b628d8519029a2b5a735c6e70c221e7c15582a10c861a6434e842309d2318a61bcc37126539a644088d918d60d8a733c6110da218fc3cf82ab1b2d399617483e09cc7181c5534e618c02225214dc1f907120b94133829a9cbf0c144094e5d829e2bb272dc2fd112927d64fa8011001a003c46a4e5985d2255272bc419000a227a72ac5ff1249393e17f85ff1c9d1abe3ae87b485371abc14d4e5389ae2b52728c2ff1c9f1d4c43789aa9a231dac49d8b1d1a2139362488e4b8fb222c2724c767126a17fc44a4e478a2614f24d5c3871355391618283409c8709cc34d4e418bb2176c00844e189c213ac2414e3f877e0e341f04e3d84fe304271dca611c73)))) (q (q (ReplayFast.packedGroup 6 0x1d5c0058009000e16942ca897911aa142c7df8fe5130a33c449185730f0619b446d85ff1c4a3f142068fe69c4b00ac012800b0bc2389423e4fc58bfe142c7ee89990eae0bec3da8fdf077a38047e2834f12c93f763ab82fb12be255c00d85b513321ed41de8fa71a8d33c64be85a512f21f247f289851fba16cc6784fdd92fa16944bc87c91fca26143ab8fdc9fcf14844618b130c4a2e4435081fb0f3e0c9c4b64fdd8a16104c29088bd16a217fc21e8fdd0c9d3f964bc850b0eae0bec3ac802b00160024034800700523c4c32086610cc6196c368897511b600644c4843d0c0e1bdc61885b313321ed41de8bb49f7f25f4003800b00121f243ab87870aee177c47389991fbe3efa7f1c6d11e253f8611488da9fbf1d5c3dd87b51afe0b6c1de86f505f61d64033802b00160024034800700520f3c1b5808f0f3e1c2c38789890dda181c32086610cc625d446d843d17693f7637a87b113313f6e35a80189fb3002c00480070cd2199c46d8ec112e93f5e0338065061e0d3c1dc89cc9fab10542068aec9fa7002c0048007178a235c1878c7d12293f4635086b50c8626127e7c92512893f360d583d09f9725b418788d69f93155c6724fc78b8e24e27e2c00b0012001c07f834310f220bc66d8e9b0a263f0e498859b11a93efe4b883bf0eae1eec3c382fb1f7d3f0622785509f7f15742b4857312fa25e44ba850b01fe0d0c43c882f1a393ef6360839b0f2d3eee36a86d300e13ee61148609068a04143ec4f7181d60cc278fc06d00d61bc2776c3850669399e29f8d710ca90f7611480ff087a01043ef88cf11a6212c4128867048e049c1ee83469bdb199c2424bb18882110c56b4b4f875e0ec403840dd8f3e0ebc1d88b4e818b1d7c54c87770ee61d54506899905fa2ec420280c501ba289c1a88a3f0452399c545850b1dda2abc6f68a7b084a3c7c55b8607187a1b6c55e8ec31ee130f63cf863f031630f278fc6d116ca18fc1558d949bdb2a2c2028457087a3e8432a86570c0e1bd455b8ded0da23c7a7d0c8f71deb2e2c6704e67947e08a420282fd141a26642cd8aa50a263bb45578e67084e2adc53d8607087a225470ec8f70ca903760628bb10ebe2a643bb87730eae03fc20282fd01ba3874545850b01a6150c2928ea1917a231c572882506860f6c0914e1d955e17fc2028a0d1332166c55285131bfa29a4750879f0d42365c36c8f431c393a861d58d969bfb0efc7d3834281bb03fc20282fd141a266406e8a8b1cce109c55b8a7b0c0e10f44aa85130b362a924aac53f128f225446540dd81fe0bf450689990a16034c2a18525070a0e1c45e879f14d22b945e0817f06860ef41be40c597621d7c54c87770eaa2b0c0628aaf01ba1a8431f8947144e07b420282fd063628344cc83530732084c2a18321151621942138429185a29ec038843d0fbe144c2ce8aa4928f1d540628aaf0eee0374350863f03da2b0c17e831b0eae0d4451f895904520e64190886515ca0d041de83bf14d20e0c1bd877985563a8206ec0c5155e2b0c17e875f15321ddc3bc87570eaa283450589d31332265c4a38abd1dea211c439888b11ee24747d08351147e08a41cc82e9068a0d047b8895504861c9c12383e701ee041408383bd078a29a40f681ef0dea1bec01f81b7182218fc6fe8e3d15aa04e415187d500e20fa406e892a9f4303145578ac31762101417e875f1532289c1cc8fb90a8629ec2138a8a9deb2edc56e8ac2928f03145578ac31762101418d875f15321ddc3aa8fa114f610f47dc8351147e08a477a894711ed3bd632b86550dea181c55b86c91de93ee61cc843d05fa289c07f85431516251c465853f0a26164455249478732251a7d0c75f15322ec40628aaf084e2a2c2858ac3080a0bf43bb875507323ee40f68fa106413ee631f86c9156e181c7d4c8131f47252c3c84fa18a163cd64368b970a41150e28580d3171a1492062cac31762101417e875f153217fc7768351144e0e647d180c5064621ac58985430c49228628384828a872b0c7d0875f15322ec42028eed06a2289c07f82fd07323e8c062832310ca2b947bc8bf1111621b45f48c2d03fa07d411d8a0b13a6265c35f8f350a8629ec21e87df1142145c7d445438ebe2a645d884051dda08ec22b80470a853e8635a8fa0929f0fdc22a45438ebe2a645d884051dda0d4451380ff05fa0e64191886d17d20492062c1fd03ea03fc1cc85ff05fa282c4e98997019e03147dc894f10f223f43cb8f7906861afc1e387fd15ee1f6456a85150882193c26b84dd07ea233c2a14fb981fe17fc50589d3132e3ea43cb894b11da18927d9c51310253ea641785ff0d7e1ff464c87d90a2a11042a1880d09aa3e3c7d3c89510e53e8e56183990bfe10145c3c2fd170e0c8279ac3990fe61fd457b8861037a0bac1f34eed8bfe187417e8a0b13a628fc11481fb16e223a44798b5115ca213c69f8651068a091421e84431bb2041c07f8f3497630bf418d87770ee61d5c3aa8bb115863ecc1a88a3f04523e9c1cc832110d621944258b1d15ca0d041de83bf14d23bb455785ff1b161a8435a82430ca22af416f86f50e853bb63208e71041a25641bd83831d4305f41dd4bb185fa1d7c54c87770ee61de43aa8fa3147e08a47d38bb114d23bb43508fa91f723a845574fb9941a26643738b651d761b6c6cb8ab7154a) (q (ReplayFast.packedGroup 6 0x2c00480071312006417d895f12ae3f7449d8933127e248457287ed15ce0ef41a18e011fee1c9c39683e507c213440c88173100a20cc7e381be9c030094014800b0012001c7ee893315ca0bec1de8341043e0b7c4c4801905d225a412c834303663f1c4b2834b1c020f342e5808e9f8f002c004800701fe3f1a573cfff001600240038fdd126630b4572893b163a24844c480190eae0bec3d986f50e4e374c37a85b3001600240038ae712be255c00d8ff90b8e17044bc897d11aa143429e853b020e37045d84fff8f7e3fba7e5c00b0012001c1c483951f953fde1718dd90e4d3fbe003800b001224bc7fb88d7061e24547ee8935176e3fbc56e4ffd85be13cc3964ffb8b821ed27fbcff712962f847ee4ff79fde3fb61c6879095cf2b9c07c8965000e002c0048105127203dc3ab855f0a96171c4cc4ae785f63fe44bc8fed1fee2b9a7f6cfdd05f624cc5728343077a30b47fc89790a2226643ab87b5174616cc7f64ff9801600240038125125a16944978fef18e53fde0058009000e3f7449a8bf113320bec3df892f077e235c187891507323fd6066832295cf2b9c1a14ff3927225947f8c55f0a953fbe0058009000e262400c87591fa300ac0148fd09fdb14f44be4feb83fa0e541904fe9845e0d024c4c9990f8a2622782c27d0d3126267ee8fe9130a3c143ab89990f661ec40d982fb0eb2002c0048069000e24d47f5897d0b82172c46a808f094a144c169869f112a18044c44feb9e0a1d5c7ec4fc38016002400385130a163f0a7f4cf050eae26643d983bd0016002400382fb0eb200ac01486410cbe236c114834115cf2b9c7ee4f0593321bd40058009000e0494496875705f6257c4ab801b0e1a1c2c382808f1312181c0c68769126a24ec4998b1d15ca194432784331e0a1ed41de81af0aa23704118834312fa04145d84f058016002400385db0bae25f478288d49fcb144c5674fdf976e1e3c5c588950c3e14827eec00b0012001c0928b958ed624b24e6c76b126a2edc63e87ef8b4a24ba3f5c5cd011d04963f5896d0fde273418781250eae019c03283b90aba2e527e4ce871f3b20ec0ff47ef824a15743f5896d061e25c41df800b0012001c1a688db069e239c0928fc912f23e743be8fdd131a2f9432d8975130a010420985ff04523914439887717da212c6238b1d0c4a091c23386510d420b7c27987ee9fbb1fac4b6800b0012001c1a688db05d23e743be830f12e20efc1a788e7024a1d5c17d8229068221dc4258b1d048e01044918661130a17fc32889990dea3f662e387b09f3b1d5c7f287829817180c3028af28fd7001c004800b0fd624bc3e481250eae302c6cf4d1f83f6347a605c00b0012001c60589850cc6236c32d8019024a1fac4978759005201a47e48f130da2262437b86070d423d1e17482291f06194268fc413169a0c943a68f4698170494003800900161fac4978c0b131a0cac4cc4c0b981625d40928fc912f2104c003800900161fac49782fb1a3e17fc7ce88e701a63f167e286250d421e7c1c28fd3971a14a27e2c8f1172e14a27cec7570aca3d761a887869a3f1c74605861d0ce5302e003800900161fac49782fb0cc219b4333898511b600640fd8c0b11e6347c350879f070a0c844358229109633c617482429817213c477c2e90452090a3f5c2fb0016002400387eb11de248c330866d0cce261446d801913531ad47ce48ef9fca26a43ab8787073204947e48979181626143f582fb1fb2002c0048007003204947e489791816261420984570fd619cc3f2835111e2239c5cb80d311dd302e4d487eb024a1d5c3318fe50f0e0c6c3ab896113322e8c2e3854b0a8e201c1a9810d166926a62ae812491df04947e4852912f11fae3f5886912963f4a3f5c75911de26140928fc912f21d5c17d800b0012001c3f580d312ca15943c4835111b60e644d447eb85f621c2092c75705f6002c004800712fa33c44978fdf12f23f1448a8c0b11ce04944c28fdd131a1f343f587830ae625d420983990a851fae069800b0012001c33488db03f61fac19241258012001c0058fc5122a3f7c4bc8c0b11ce034c4be850b0eb200ac01486410cc2198c4ba88db008210f407f87df1eba04923f5c0d30fd53f76004800700163f1448a8fdf12f2302c47380d319e224bc17d86b51fba27464e883229fbb001c005800919e224bc7e283991229302e004800700163f1448a8fdf12f233c4497875705f6009c012857707323f943c18fe90032302c0db81391c1a045c0d78fdc9fd3196c7ec898498173fa4004800700163f1448a8cf1125e0e641a888db1fbe0bec3ac806900520ba41f3888d111621a45db832103f6302a7f4c5771fcf001c013802502823f5e09e81c3022d3f166788fc51fae25927e2cfdf12f23f147f2c7c31331269617489a49fbf15a46724fc585f625f407f830f12e23f141df834310ce002c0048007069a236c3ab850b0ea63f943c185ff130a19847ef4fe58016002400388db12fa15cc7efc3dd12e93f160038009001633c4497897d0eae0bec3ac8069005227343c383850ad215cc4bc89750a163f7c4a28fc5181726146058f129f8b142c7e24fdf81fe1d5c17d8ae5185a0d0c66d83bd0b663f763da89989f8b17fc21e8fbf902a20bc3ef4cdd8a16034c66e8cda9c4b07ec1748f8d111a0f82678c7c912fa) (ReplayFast.packedGroup 6 0x4e40db83e31a9e222a034c06913312c863f68ca88faf0b6c1eb4069939a2594003800b001207cc49c855f0b4a0bf43b085c70f7e1ec43da8f3b05b601a449687d7164204bc0868fc50bf52c862af8961004e009409c854f03862cd23ebc9cd12ca001c005800903e624e42af82fd004e009409e80f7197901a6005800900d2001c0148b4906a22c8446d41f3939a259417e800b001201a400380290a6640640f985771fce0d4446d89990eba1f0c3eb8f3b1c1a2c8659085fd0bfe181c4c28fe3125138364e6896503e6001c2998577004e009470685e502713cee09280650016002400383bd077e1ed43d988d70b9617342e08f3a9dbb09f41e6838296431f0c3ae87b10dea2c823ebc1f313321f0c3ae831b00ce01940058009000e24bc1dd87d7024a01940058009000e0ef41df88d70f6a0df40d6c5c103591f5e1cc81f30016002400389cd12ca14cc2bb8fe706a2236c80c89790a160bf401380250fae0f8c0db813910bb03dc43d47d78732002c0348029111a222c4348813176e0c842fe8add03f61a84789898483e70bf40058009000e24b43b6893315ca32840f98439878a08c41a041f3a03225e40058009000e24b44e689650fae15d43b68933185a24ec62389750a160c6c4af8957004e00940f987f315aa10e429d853f099e03dc232804304760d542f8813683e70bf480c897900160024003892d139a25943eb85750eda24d45f88e97126630b449d8c4712ea142c4af8957003621743f887f5100a10e429d853f099e041422f840f080e1ff43ea839503e60c8274bc3971d2d21763b689351716257c00d885d072a3b7457b485d8eda24d449d8bf1188e0c8c19080cd12be255c00d8fdd0faa07bc0f9804310b93f762038ce097bf1dac5ef83e29dbb103c670485d95ee401476e47d7863627344b285331fce0d540058009000e24b411d901912f2142c29989cd12ca0bf44af8957004e009400d80070ed624d4499893f17162fc45728c2d0fda1f5c42e813901ee045c80d8f79068a14fc0c6838506460c8406681cb176121760058009000e06dc654885d11ad32a61df8ca890bb27344b281c3036e40644bc850b024a019c0328009000e21741c283e3077a26643df859502d20e0c7ee87b7011f0b54047870f05053f7601580250b6617a429d843308fa3f7242ec9cd12ca070c0db901912f20bf442e83e306860d0480183e5072a04140838dd3133204944af895700ca006c003859502d20df41e6808f099208bc75c485d824a019400383bd06fa16540b447d7a03225e43b5893f0fda24cc6168ae512762c7449a8bf1176e142c4e6896505fa0c6c4af895700ce019401380250016002400d8007125e0eec1cc832306420354066901b027206dc1f183e70fae0f141e387d116c22b544028af710ba0bac35d8796a03714cc17e81250016002400380f7022e06a41a181af077e0df446b5019939a25942b58ce49d4310343ec49cd801600240038ea1125a27344bc80d3203223542868c7ea033001c004800b05fa3a8449689cd12f240542ca892ea02f2fbc3b08998a02b0e647b049cd800e002c0048ea1139a24b27e2c4e3011d3cee0d6808f05aa0e0a750c2fd1f8a25f480a8f3b171a3f144be90151e76034c07f82fd1d4213e280acfc512fa03fc17e800b0012001c4978399202a15a42b9897912ea2be6069850b0a860c8c432886d185a2fa457c5015800e0024005892f07323f144be82fd0056009c5c685311261404e3348352971b034c5c68c949f8b15746728fc512f140463c387830cc60d4a7e2c0070012002c7e2892f07320bf4069900f864621a4806c94b18f93f162ae875f02320bf418d87c91e761e1c3c180d306a6198c336898512ea104c2ff8fc49f5708a47d5500b8c821d543c15009814e0542803c0fb068533d63b58cf50a7d3fe601580290cbe1912442c7e111093fce1f6848e9fe3219c1a24fef8c022b3a7c0c50d1f013f7621e89749f03034c7c04fc7961a0cd2700c9251265364e1c28dea964308a45904ae7963e39124c4c6f70c0e343227cc00b0012001c2ca88d5064f1434291417387ca05cc1f0412585f6002c004800713120064092892d1fba24cc57284f915ce38041a0821f1fde1d5c01280291b260b7c174896904b23f1c7cc86a113321efc3da879f06d60c9c18c4fc79fde1d5c37a89991f871efc3d84d9389f238040058009000e3f7449f87ed127624847f7898900321cb41f086a1070a2e0c4cc44f99fba24cc57282fb1c020d041188ae705f6002c00480071fba24cc5728e0106863fcc7fc89791f8e03dc49e8be9126a2e2c4c480190eae257c4ab801b1b2624e42a58ff10ab6239c4ba84f909ee2b5457b81bd01a204a422e85289b272b9c17d8fdd12662b9470083431fe63fe44bc8fc7127e1fb4616893517163fbc4af895700363f0c8019005193220142678d92a00b12bc6705003a0020f8c0b88cd2a00305d46694ff18eae3fc27f9c0f70eae002c0048007020e03ec7f94fcb8ac6152a7e3ce01001600240038fdd127e1fb44c4801905ce3f2c1f04e0193323fbc5738757077a1efc3da4ae79332002c0048007131200643ac8067005600a457386a10c86261435189291f8e380434b869d0e223ffe1b782809c03002c0348e009f8f3fbc3ac800b00d21e7c3d286971c03139c2c484a495cf))) (q (q (ReplayFast.packedGroup 6 0x5fc1bf4f7b8ca6381a5bccb7919453aa600387571d513cee25b84a49dcb0a847ff4eb7854e0bd2754c5571c5138de14f82809a3f1b8c3cf4cbd82fe05a25d3c2fd174d300e2678f7a9777001c46886d91b292eb61988335069a086a5c9c415081a2c024ccc53f09b214f24c6cb4b129226324c8c2271d5219420fcc1f9131b07c4576498581fe048a4bac66712e925a6069896892fb300c5aa49798f7a1eca4b4c413172625a24bac5730f0525c609083e492db03f44b641a1829a0f0c0d0496d8b6e3a6a172c2e503f2090a4b0c04112c105de0de80d102ed25a60fd8d1f0e9e2d324b2c4090c0618a24b0c43708c5257e2b487c30f0d255e2ff86508a3f1ef43da44f98a1614fa120c4ef0d2d06b638785d50f7104963dc87310f69019e069832680571bdc014c2e90732369a013cbb71115006e37b872680170b0c15b83e0801318447724007824a2584013800b0012001c014806712da25d449681ad131a006c4c28335070a00ac4b48ff90d422eb46f5892e8057019c4b68125004e00a419a838504522eea012cd070a7d006e0058009000e25d449681ad131a00ac033896d004a00a43b58933127e2b943f684f907c20b7c12089231e7625f400d866b0a3e098c10f834b1979006e015800b0012001c4ba892d13221dac49f87ed09f20f8c12089231e7625f44998ae51d6e0f844b88293185a24d45c588db13320b844bc8e37003615d44b2401b8a1600ac4af8957003603fc0dd8cdb068e14fc26c82211d713cee2ad89909d6f00ac0058009000e2644184834301f204144b28563127138de0058009000e25d449689910ed624fc3f68935171600ac801855b127134961848511112925c6005800700120904491802b12ea24b43b5893f0fda13e41f082df035a26344b8821f0a3e3f824ccc9751322019c4b68125004e00a42b78d248a3f0094014866b04b909060058009000e25d4496876b126a2fb412089990a3e1044706c5ff0c4926660058009000e25d449684f9048200ac3b5893f0fda0f8449a8bed051e2d2a4b8c00b0012001c4ba892d0ed624cc572802b00ce25b472288d71bd6266242fc46708c6133427e42418056002c004800712ea24b43b5893f0fda13e41f0829307c624cc572893b188e019c4b68125004e00a45dd851f082212c435f8467125e09047068969066625c41a5830511ce047c1a1451f801600240038975125a13e45dd802b0ed624fc3f683e307c2147c42f89309777002c004800712ea24b43b5893315ca24d45db802b00ce25b472288d70f262666706892e90bf257c00d899915ee217c09280270052019c4b68333035a25d44c882b705d608ec2b58358933326440de856b12c91fae08c81be8a3f002c004800712ea24b4015876b127e1fb427c83e312662b9449a8b8b17da257c4ab801b082614a429081710ea21444287851f0ffa0d040e587d889f3019c4b68125004e00a477641ad801600240038975125a06b4497806712da04940138029066a2eec6c941ad9322002c004800712ea24b43b789351716019c4b68e0d12e20c14015893315ca0d0c092802700520ccc19a8385127e1fb41f082e912d20d2c47380ff1272154c4bc83e3023613e2032c40715d900ae033896d024a009c0148eed000e0024005806712da0efc46b8e0d125e26641de812500ca3adc4c68f3b0eaa00ac38287c50fd61edc0d68edc8fd71f143f587b68057002c004800712ea24b401580291c6e190c7e2c6a11bd53cee75b898d13321f1479d4eb7801600240038975125a019c4b683bf11ae38344978deb1777002c0048007177525d60058007001226444ba855d127125d600580070012019c4b68125004e00a4199834f11ce0d3446d89910ad215cc4bc8975172b142c1ee49919332001c004800b00ce25b45ca830511ae38344c8892e9c1b0494013802919cb0ea419a499180160024003899119c932f647380ff068d2646033896d024a009c0148fc700ce25b4092802700160024003802912962544460887517c21fb43b489910eba1f0c75b8335187632f41c288e7068e0f8c07b80ff023638325ddc6a50d6a3f44494861113092e560058009000e2e5475b892d077e235c033896d024a009c0148335070a0ea43b68bbb125d3ade4cc875d0f863cea3f5c5cb0fd52e56033896d024a009c0058009000e00a45ca887310ee21d44338bed17162c74446893f0ed226441998335069a0d3c1c288db11ce0f8c1f082e105d20b940dd81bd131a32f43e68fc5130a17fc75b8ce599ca24c275bc95f12ae006c32a865109b62b5457b841516e207c475b85209f8b00ac014865b20152e560058009000e3f144468be1172a32f41a04fc586823f1465e89909f8b0d0c07b806712da04940138025001600240038029066a0e141f181b702721dbc473893501fe046c5c58ce51c1a25e2737c7610eb53836003800b001224e4193901711a932f6033896d024a009c0058009000e00a4199834d1fc132ae1ca8e6e939b0e54190885d851e0f822acc2fd195507ce1458aec811f15642984069907e0802033c06700ca0c6c03483bb1332001c005800903e624e43b085c7139a259465e885d024a019c0058009000e0ef41df88d706f6023c3dc4cbd8abe009c01281c3021a04e242ec0070012002c034892f139a25940f9893910ba0e642af8027004a) (ReplayFast.packedGroup 6 0x293a838c40d1a8d41be7618d2ea0db1764835c70f0f6141a616d871696132c24588506780be003c008800d125d41961668260a0c706bc59a50618f861ec24d4ca8f152626a4518505f85b200ee02f803aa06f1aac35a8a910e0a2a4a249c6170925337617e8cdc8e2b017c0bd80708e271c4c04687149fcf1d3c7f341f9804207e25c9c02117252ec601a8bb09e431b247904e75806639d2249c493206d3e0617f8f80a06b180481a4c038132300a817c619205d257e3ae895e818b1d740624ee583ce3b9271bc1dd1c6d3df605d8f7c97f3017c5fc403b801e00ea82ec2190c85416e6078d2ca0b30c141a25057860a249a82ac3991a59414e18a875aa0a325641bd504f872227427f8c38d134921c63b5893517e221c27cfc0eb1e730d2c1994ee387221e42148c2950522090a765cff111fd32462858c909baf142c3ce4d758af219ca6a2c38d1fda009c4d24d3183ca08e2442c1dd04350e8e44283a2995f09fc34c4cad81ee2dd24fecb8b17da27f25d2c01301e52c6607b8a0d877e14b2504c34b0ade03ac6f94a058d6a3e7a500c66d090927f66eb852093f30bf41a249f1912616024f6c6050396189a4f4c6010d4632d24f0c7671a6224d24ecc2fd1621267600a80ee929f37b44a7848282531174094495d8fe6011247dc6ab0c0232bc31388bf870a07b419747fb8d72326209bc6a11631017e02f88fb13d904761ce8792813b1014293405f80be2832048c2e30ff5018635e82e70e4d017e02f809d00c2142c3e18a050ece24d45db8090813f035c0df81951d95027603087c3140a026e2858b0a812301843e18a05023a1014048805f0ece24cc61689351716027404d88bf19a614fc06180f70271024603087c3140a1f14500811d1aea2824048895d0abe15d43b389f113d224d449d8933087a103c2038b8b163a30b429d853f0a460674052809f16c22b6432a409f8ece24d45c5899d0122257430587931c622bcc8008c9880c304746ba8a09013a026c79c805f0aee15d42858a0513d2027c5858767080a104c49a893313f22e2c5db8c2d0a46030c21e853f01ee018409b41d98fe23b8a030c0611ad218f432182510ced02862c0878f090e1a8434b409f83b2047479c857513d215dc502805f1aea28244ec809f01421d1c350850b0f3a27e4364863713fa2e745c58bb7124e148c3ca82fb01860c741c28ba493b3047479c857513d2017c21e8577140a1bd46a28b7c83b3017c08e8f390aee28142ba89e90142027c3a486f51a8a10f45be411d823a07644f0411d83b235d4504811d126a2edc02f850b171627642908933185a03fc29f83eb0a46034479c85330a3a02444ae857b08ae1e4c3c784b305320174656889f060e41367ef8418a0971d3c2208fe69d7f1f8c47285b89c630e6c35e8dea9857137475f47f9841e0cd208ec7f9023a28343e189e18eda28124eec0411855047602f850b13b235d450480610122257449a893b12662e2c5db884b185a148c2908c950f261e3c06884050966278414c86a10d6a01744fc889f0c8607b410a89dd05d238c41248419023a0fac29f4c45880a3112600cc01064d279626784dd0e49234638c86988e8b181c34245dd906606fa23fc3ff089d02061ff845480ff0a4c1f040638ece2c9c314406180c235d4504406183b2281463880610c2a184c46885dd00fe018c04086110d222792030c1d9140a017c47d89ed0a1627e40318b0b082627a482380a1013614cc0408767126a2edc64389fd0c2e115423e857513b232144f08b8b0a46030c3a2875900c21e4c3c783850c460cd423f821a9aef05941c04cdf8d56189a3a2c6150c3235dc4fc447f83b228143b3893b163a24d45f685fd0142027c04d8bd5196a2d3450086a113d219ac23f8cdf0e89322e2898c8a98f31ad463c4aeb8d4a2baa824c02707c5411e1fd842ea08b0fec216504397da232a820c3051d8540fe44a8873162140f60a0813f016a045a81dc483129e121281cc45507fe0ff434b50378da6108434b84ed080536f61d48dbca06b1a8c34150338312317c818c01501e140be13f869ca04f0ccc1978187204d40b6187832f20570e941d38070a0530c4430a8333065e18fc3208187098a409e157807095f7186434582ad15f63042812c3cd04fa1c443dc87550d31408e13e837b05b61a62810c75706fa0e0c0c582a100e13ca65a88c2d1e51407e1a6834f0095407630a8642a037131c0c580709d0b14647425019861e3dc280bc5ab1b2a2fac1d5879ea01714345674f8b9f1618a2664c6bf19913ffe0d881109ff333f4533462b804600843154fe79a4a0c1c3ec4fe380ba243c36148e793b2003c008800d11cd3f8617e83409fbb1bdc5264fd1926e296a786c47318bd03761f58f0c800f001c06e4b4f800e2d3a7b7c0071edd2f060038bc09f77001c7dd4de5800e37927c3c0071f0d30f60038c3c9793001c5e44ebb800e3aea01dc007007539ae0038e6a9c5b001c7164e3d800e38f2042c007010938ae0038e2a8107001c0414039800e00e2043c007010d38a60038e28807b001c01e4d97800e365a375c0070dd536560038d949823001c6084de7800e379a637c00718dd31a60038c6898c3001c6304beb800e2faa57fc00715fd2cc60038b309683001c5a04b03800e2c0a038c00700e12bf60038afc8daf001c36b4fc78316)) (q (ReplayFast.packedGroup 6 0x2aec2a08a24a36f17041e9454181fe15028daca79156a2a5c7bd8abaa35f38248d78aaca36709ec0f551b1879a0f3c00751af956a1a8c55d51ad958246ae5578ab716f22af28d4ca3f15862adc55e8e23045223a45a88af4a34f0b6c1698698a34b28fc5748ac0a34728fc5618aaf14d22adc55e82e90dee0e3448d51a19cc62abc3148b131276467e3b68ac0a33b05ec0b3423f953208fc53d519b948e29347038a42a333023404583d0a32f04f409f818101e546563038650a3272a142858a92a3232afc55d8ab5147a463e37b88c98c0e23228c6ca5b0a1629628c5c47308d2151a8c4cac115861d9c5938e22840f0d341035187869a0cba8c2caad147a294c427c2fd109d460e51f8aaf140a29528c0c43d14e9398e2ff8e62a2ff023404583d6a2fb1d8c3ad517b865e0cd41a580f0a2f32a3c5498ca3152145de17e843d20dd45d65238a51149e29347bd8a42a2e70bf4574517185fa26228b7c15d030e0e028b6cad9068145ae18786990d9a379c85ad02b216945a60d781a90705459e16b83d6a2cb06a405d8116a2c71a8c8b0c6011f11457e21e850b08be22b440a515d82823814027515b83f60912329c65312ad456618b8382a2af0f241e58ad4a2ab15342a584eb08fd454e11391518e0219428a7c5c90b8a449e0079126a0df181c8374d1f875e347a672c30f19c9453688b8334a2971d1c3a082c9053a197c179514999c214842868a8ca28f31c456f51458112022c38b4c538a0e314a8a1c65f1c4d45061868924a27f1d6c1888313007944f63ac8332a27744dc07584c31b2e2d3c89cc211066d44de075808e9cbb052c72e513597161482899c6a5005144c61c88ee3225f3d641b249798e1a25e2858c555216103be2988be301dd44b62e58fc29c8300442268e40a2570e641f15129859a1d1a893c00d002224aa75ec1bd1d7944963a4874105520bca891c83f0ff9448625190c8a23f0ba46d3511d802200340078938a17742ec2fd8553031203c288dc26104be0a9417a4bab80822eaa88cc217204e190a720ce410aa107960f281df04b9445e189831112553cf68028f3ca22b142c67a511381ce0cc239ec73d0e6e0ac26bac875102618246a34c39987235d461d4bf787c22fdc19051118ebe155c2a34de38756378a887c7bf17451b8663486e1170944362b686671af12e163cf85ad169d26ee6678b851375442e1048640840f081c19746e18dc22d3a7e8cfd1146144261828f6aa20f0e040d58168a20b0e146965103875a0eac03851018912227270bc08b1c2d43fe3de90fd98d2406e1d58d969a470cbc6918334a02f1bdc549485d8f96405a03fc29900fd0a5614a885c80bf017c80d501f80be407a810c05f2041409e02f9026a05b017c816501780be405a814c05f2051001e02f8006969f017c5a74bc180be2f027ddc05f1f75379602f8de49f0f017c7c34c3d80be30f25e4c05f17913aee02f8eba9cd7017c7354e2d80be38b271ec05f1c7938ae02f8e2a801f017c007400d80be0032008c05f0021390602f8e409b2f017c6cb46eb80be1baa6cac05f1b29304602f8c109bcf017c6f34c6980be31a2630c05f18c12fae02f8bea95ff017c57f4b3180be2cc25a0c05f1681012e02f804a809b017c0264b3580be2cd2038c05f00e12bf602f8afc8daf017c36b50fb87020dec87cc1ab197943de287851115b143d602f859d0b3201c2879c7fd028a202266fc60119bd43c63e28ba2a1df017c5a7879f21db0ab419a4ecd80be00447664e2780be08547ca8641098a409a2a2c5451c4d43ae5a88ae5197e43a63a78344a1cf1d5485f50e58bf612fc284454f9a5e2c7c1a1446d8b8e2e8c40382db07a241fc0d3854f08da17ea871c05f0b8e2e8c40383cf166a35825f2c7cd17c940ae02f902aa1c30aac0c583b8a1bf0abc1568336a1bb009c7f650db80be1b5c34c50d98a8e15442b181109d9f017c0088ecea1af13a486ac58f16ea434e0bf9076a1a3152c867c0b5022123ce1e6837b05aa1ee2427c2290bfe07ec31488e911e62b94427886f0682090c1ec83209e133c2429f50cd80be168c2d38070a1973f9c3fe4bbb80be00340088bbaa1931a7434b82d50501431e02f800f001a004446b50c18d2e430434d50c58eaa1eac34b50c3877e351a860c61905a60a0285fc05f084e18f43208be3098e0ab40384541887a381c6b88540a17b13941fe84a49017005c24f82828293017c24d859700e1032e57b87d5019605244054e2f841238ba48ac317062a245283bc1a920ed42ee0c081c6a1731a9452650b79dd2163a85ac15d070142ce13c8698a163112c2a350af98e23fb2856c10719e942ae1cd82e707c142a649a8bb7214f0e743cb50a58fba2102851c8511931428649a909f976e2f12804c5850b020664804509d8e161ec284dc66b0e95380628583051c0142660878082a12f252c4608ce0a12b06bc06050938d4213cc3a0494f929e095602f8255009542463a1908f853a0bca057c0af02a142361328684a11715742a34c29882630a257dc05f0946126c0ae816500e22bec0425089976e3fb2843c413210b10f46145083860a2902840cfcf0f1d41fe0d783d0a0fb163c0bf8166a0f7298c35a8a5ea0f3034c82750778176059a831c05f0f6a418c3d8507598fa292a839ca4f148a1f945214f6f80be00347b74fdd9fba) (ReplayFast.packedGroup 6 0x18e45af4891879a1d7417b83730eb5186e261836b0f5a0d54202842f085a14bc2cd90f50cda46bc4488b6d0c364614243878f1cc6252c4a688ed120e18945538e1f15512246187902b1e1a0cc4105877711212db68d791ff2309186e1e6875d05ee186c10e8ba90eb50876187821c8c370dcc3ad861b04ea46c415885d506da163a3d6c65b0cce10b21b5c5950f5a2db4211841d0c720d548c48d8907f60fe426191790b2e01c48ba91a10ec61d6c1ba836b0b1e47548fec2d3059a0ac28f9ca8715662ae454a9229157d46862de858f06ee0db415882cd07ad45d62cb8015079a49242c7837706da0dd4158875b05ee1d848bd917524761dac49d8be1163a403490d517996da18e41aa87ad231236241fb83f90986165c03892270b1e0ddc1b682b10e7e49125b6c3550f5a46248d08b6d22f146261fd83f90d3a469c56683770b1e06cc90251798b2a4622651d1fd22f22a045428ca3150545e68fe9179240e026c5598ca3157146261aa87ad1b1246fc8d083fb07ee0fe420291af231247cc8ff8ac2a3e7163c1ba83cd002247cc2785189a31249261e685d5002149062c783750eb546862c887ad07f60fe41aa924115fe4684923c2790d394686920835515fe46fc3d683f707f210146c483ab247e0f5c16982cd23420ac2920c3550f5a0fe41fb91bf247e1014920858f06ee2bc48c452458e7a0ac48948735248713c4008524186aa1eb41fc83f7237e48fc1fd8405036646248d38acd0e0e004291fc3cd079e00442ea870b09e11eb62c887aca47b2adc55e8ac118ea2b0a6c4c1b31b11469652a82fd2349087618a821ca4772acc53b8ab9152a2afc3cc8d3d1c0d48e62e891f5166a201a91bca9714a627645124df58baa1c3c6fa52338e0a1a628fac5d11ac13c3618791f48f5b11dc1aa84c318b2317c317863908e2199432e8f0d0b2e01c43d6917da34e09e434c869d09421c623d6c59524661654187902b205a45f419a87cf0f5a0d6291ac1af1edd48ce8c88fd39fa648c63b48935176e482e63e9224a3ef2bfc1d58eba9e1b316462f865d0cca11c431c862f08ee0d5426183cd05ee3c342cb807104f20dcc8fb4f0d879a0bdc26185c10b2e165403883731e1946de04d89309e1b0ef4786875b0f4617ec0db91911fa61da449a893f176e1fb489592249fa72acc51d8ab914a200ae352802a86e70dcc1b582b09e1b0c3c815902d0eb60cd41ac87a30f5b04c42fd452b8b121a5c277871888ef14ac786435587a646dc3d6862f0c72130c23b920306aa2d7e2c88f1288ef16243d7869686ab46dc3d6862f080a2d7c90185910b2a317c786847708e219948d383bd246248cc0d781a706aa04fc907920b12963f4c5e29218a467469c1e8523187a2069c90887a30bf548be90883d096bf46dc3d6862f234e1d843ad9203245a14ac87a854b035e02f45af8038a40700542519202a45b317c78684691ac1489e2df85e30bc244a400851fb8b2e01c28f3d22723ce1e3a8dbd1b723f545f62de911722f948ae544850b152d48563ab8311062638a28fdd1fb242948a62858aeaa44f3544912ca4f0f3229327e9ca6514a20e447e95223950e29945598a9514a2142c670860705fe3d527e9ca8714ca288c52880d305fe3f4a910ca8901362a5a90fc18903160cd290eca5b01fe284a8cdd19b149d486e55a8a79152e381c55d52158b221eb431c862f18be199432e9214a43329648c68b0aa42b16542618f130986165c90a8070a42f2a2454b8a531a66289290acd8923220f441de82d3059a0ac41c287932416252a902c4ef00211eb63d692050b1243040d983d0a35b2aac2ff91ac96bf09dc007861916bd48162c89204a4273d641b152119abe3854041520f94ce2afc7738a3ca41b2f1452f520b90ea2f843b48a65126e28ea894c2db22511eb62c887aca4130d3433951fb802a0fe49014d89811606ac6c4858ea35b2aac55f8c7915711eb626183b718b2411c00a91fb235a163c1e98017002a1e9c3d6879f169e35b2903ca8101362aaa8fec8f116262e5c49d8767150e338454a51ad898610c462c91bf076e10148fe9205036647548d686670cda468a8d6c2cd05b6178c3a391aca40b0edc62c8015240747ec2c7520195122a5c04d8abea3ff1e3c4a588ed1c4547f600a91fb0b82163a8fdc17f0356059a8fcc3730eb547de34c87ab183947d68158334a307460c55e51f38f561d6a8f8c5c11255430616d8e43218147be8e78f8385d21bdc3528f82a3db19f41b14c31a326142c61851eb8aa2151c2b28f7c896f12dc1fc842aa3d3299452882ff06c930c63528a9092c72adc53d8abd153210f428586070dee30c2407c80f12c5479e53086a514c5479655b86a51579478e52b8a2b07ba284a2a0ca8314fa29ac50b8541150947868c68a5b19b6284a684c2ff1a11477e3038cd0a3bb2a2c5348a55144e2b0417f9014a34307b48d051db8aae38a28eccd8907f2021a712c3991c492de65308a5f14ca2de453151d786960cc28eac5bf0021474e0068018a3a30bcc3a351cf84522bd28e6cab7157a388c54c8a7b11d2472e5a88e06a33b02dc8ce51c98a1626228e3c6251f122c4c8c691c5929a3fb28e1ce090f2147061ab8fec9c47388c56151bf88e212f421843b980da01bc1dc51bd8732292a705c77d0ee2382a8ddc3991bd546e653c8ab5152e))))) (q (q (q (ReplayFast.packedGroup 6 0x491c0b183f7002e197c38e863906aa10142be92c30a6608d492186f50e6a2b0c9608793070a0ac442f828707d20994138848f0992004242fc8f7163a2edc49d876918fa2942247cac10ed224d449d8b8b176e240c62387932592181c8ca8e950c9e1a2424788b1115e228c9668445116a3b1c42f8529003a05d464c52cd845228ba964cc7d1499490e2c7816324864afc6f78010a5871644317865d096e130c1fd842b0b1e05fc03892470c72101490092c30dea4b2c96488f7163a2e2c49d876919c22a1a965ca95192e291a964d2c7184229dc04d8a6aa58f2acc04d8a82a58b465432b843d14e54b0e26183fb0b1e05fc038816307ee490c95f801104e20ac41c287932583252c8cfcbe1233d4afe2808ccca4871cfc1769242a57b252c4349054a5770a9c16e52939e1a0c3c14f9292a5730efc53352b78e161edc39d84f0a56b181c32a436fa48e09e42c684a124523e941b7837ea56709c492152b1807a00e42a452af8b1e48a47d2831723b14ab632d866708614aae150869c87f716f41fd52a3947e2adc534929fa39e47c658f8ad087f70fec1aa8ffb23e10fee2ca929f0b1210145b683fb254645d41ab529fa3e21984317929f0b1216cc2c885bf24ea258a94fd1f10986196c33385910861499e52b8ad11459498e3b3926312652cb61d58b2ca3e3165493384050b820d5c94f92670b7a16448f8841d0b8216cc4b1529fa53e499c2e0840506ad4a7e8f892a30bc61784261859700e20bb43a382d50b8216f42c885b3080a18e420e82b124024a7c4a28b0ca55316f49265267a3e20fec2c49175254547c61aa92670986162c8108591085e4a3c18b831523e148a618a8275070524e69148938a54f339c51e52a581e226ca951c5bf0b8600421b8c6071f9d08761b8821d05614a863ab837aa53f30b453d8a991d62322294ec417142d4a6e1df8a5ea53329140fd8a2ea52f0e646855295870a0ac2949d02b06f54a466418a34a51f18bc3ad4dbf8eba1f046d64cdd9522337450f48d1862a36fa1b7c31706de02144685273862a49ca946c73505614a2e5598abf11562aaa944c27503d5486e5578a3f109e29527ebca3f14f62a641ee8a269a2b486c68a8fd6a2e32af48b88a3e99f71a9467d8dd4a50f0bf4837461b8c3628f2942ce5b126930fe61f8976a5070e646ea527384fe0e0a6e3d26706aa0c3c93984c30a5e43d48158dc71e194a062148f0ca4e7499c1aa84c318b2317c81586610cba2f5c0b29272915722ac70d527f8186312293ecac3157a49ee51f8ab723ca49e637b911ea36746cc0075277a05e021c93ac69722ea1c62939c639061e1994212902b1e1a0dec5eb871504f209d449688db1252463c00c526796da04ae095859b24cd49c643a8cc4a4df29a455e8e59147d258e4b18a8aa4db1d5c3bb8332a443320c514412b8256198c32d922124d72b0c934ca69157a3e6c51f52678256198462f51c9957628f455a8a9723922a22932cf9b1469498e5728ad093ab28bc4ea8a44a4c30ba448d522182560d547fd520f866a0cbc1a780f09ff71d743e18ffa825716545b6812b0cba4882095d20f1582483c5b6812b2443164462f412b8c7210142138665244211c423484770f9e498c2de92610a92062405a80f1025617ea931c769126a2edc92e8ac2a4c311c423484770b7a462c2a4875706660d6409785faa443488490ccd6b2431497e6238b66a4bb1e4c916c38d07322902907cb6d080a16442e08c5f245a19949078591150e2a5455f8a65212f425c5e2520f8b2210149108769241e24cc04d8ae52449496e3c9878f18aa1a9492ccbc514c548ee041923aa45310f4914876c847f29a455b8a3f1d620c141148607047e2042275c4eb089d2dbe5b78e90a4a7494c56052578d4a1c9a92ac38501860cd2929ca691ad62b0a928cabd15822adc8c78a3ea49f02ec01c50b9a172293a926ca3f04522b0455b87670c0e24ec11fcb1d047d492e5348ac323ca3fb2758ceb1151509062508240a49335ac53452459cb228ea920ca2123021f7a149c72b05261c9215fc36906ca0afc137523b9d9a431c6b59066a45324ec58e8cbe9c730c1471c5227887a32fa912ca5b077e3f42907d0a114b148360838bb0a40f29f46448a6aa40b465455a51ff81a631228eaca6514763e6c55c51c59ad62962891d12303fd46a61748a34a3430c1444a5189820a2ec28bcc0b5007145d634b82d50d39420e3888e429faf2a5c5448a5315c62892711c20503d534f65318d51149d2ed658e91c482c30cc4128833482af055c0b080711d3a020a5d4ca97191229e24dbc2fd21051eb60a089b71fad0d5e5578ab71586388c1ab8c868c3707ec529437394ce0efc907436ba41a1e4c6438c5486ab130c1aa836b0c3600541fc83fb231236245d48639083a196c33187ad23f60dcc1eb4b5fa33634f49124373809e0ef416691fd06e60e141b6902b07561d6c2c787750ebe1ddc2d985e5022e04fc8dc8793129623e45af919a975316441aa861b231236241fd83f906d6130c20284310cce19b43d68ba9176a46a2666c5bf09e12ed61d583d70f3e47f410e8ccc97532bfc8d447ada4921d74920461b86d60d5426187ad0c362db431786390cc63c4c87a889122f92db62618591085d2d7e53d8abd15322adc51f8607087a1bdc17e8bb48c370dac261861b0c5e) (q (ReplayFast.packedGroup 6 0xf3c1e6800d213921ee04381650b1e306c774887b23a228ec6cc8a50a3a31db464b893b1452291c58e91d115d121ee5ba80f7247a21ec528523d8eda325c4998a2915ca08a41a351df8eaa197432f81250baa175c3ac91df02ca3e941be818b0775477e30a8613010a24e2766c2fd23bd24e60088ecd1d9e3dbc4948923007a181c5ba8938a3a30bf45219227145145ce56d8382a13b0ef41e683cf22e63b326cccc7d0452252c43a8fe0979f175484e446984821f1409586430cbe09042348abf179e085c10791d1070a40ac25f8d990f26252c47c923d079a0f3c17991c90e161d1a91ed25104812f3e8c5865f12b2090415282ab041a2f3c91e8d77079a0f3c76644698256190c32f82412486085c10791d1205612fc25c8d990ece24ec58e9251079a0f3c17987470dea2cd4385923f001a24a423488daa4a30c3c32e865f070605942c58163024a1edc3b086f50e1a1c2c2388ecf04524b128e8c30f1f8e05742c580710eb612fc92883cd0f564742928c37b0f6e1c341415243a486090291ec9591b8e162c91e52438cbe25642e0918b054a0aac6bb923d077a0f341e78bcf22e73b3c8b98edaa47b0dec3ab81248483165412051bf81be0d626bbc3171aed0d5e10b8afe848304ac1ab923d0c22490c926892b048246fa921c611062a40bc13f92430936128434c820d00e21c640ae91a724e50906120858924e946fe18b816523ba163c8be91a70936128403891bf0019493625184030d2e13b493a5243a05e09fc0f584a10d320b6438c523d86ae48f2918c767156e2af449a9229976e1e6290cc449080547ee30a86130eaa328c0438929007a020c0428923003215448fd520b8b1e12e481051fb9ef644728f9cab51a5e2aea8eec16523b33e948c54adb82ba217a239cadb010d0d5e095865f08e618447e991a5224e170c3088fd3234a449c0b18357061e190c10b820f183a163c24d84a300e240848df892a86af18447e991a5224e058c1ab92730c86371e4ac8dc7043146fe0d791bea393003476651bf831203028dbc50b196546963848f04a317164c8fd50d5877a0dfa84bcee90aa13f060088f6f1f813f4e25087070d2d11ce32e865f255211ca2ccc30f002605940728fd30b3241de10b8f0c893b12740084d999b32452a7e9c58f097240ac7e3cbd707020b4c1414f218fb22152708c5470abe044260dca3d157e45cc529485f85560eea239cac30cbe1974926812b0cba164c2cb807110be11cc815830f042e1d6c19a86130c2a45e42a88ee9183600f26fac58f02ca09d4138803d089a0d526e3c2ab06fd328e30986150071217e3aa8643042e2b0c239cac107f731c463e8a5486af0ef48d243558022058c2c7412b8b2a0d540958ffb06ad0dbe3af918a8257164409584c3085e00542188473237e0edc7a683fb06aa10142c7859706ae3a541b78167034617ec3e29201243246b21b7c35509861644095842f07f63d341ab8e950b2e01c41db858f208e10140b1924719464adc3e280110e1a1eda1abc4c30b2204ac21783fb0b2e0edc2c78015086211cc8df9047080a0dbc0b3808b034617ec1ab8e1124e90dbe26185910256165c03883b7208e1014923835685ef0e6452842ed8ebe1542095c36f06aa3fec26183fb0b2218e4176812b07f20dbc9568663002e0054317858f02fe059c038808b011249d414282f705620e1493747358eea1dc4872473182fe163a1b7c59505da04ac1fb83f90b220fec1b790d5080a480490c8a8714ca425c54a447194622a44234c22923290dbe176812b07f20fec2c7801502fe059c045862f06de49d491e436f85da04ac1fc83fb0b1e00540bf8167034616442618071083a0fdc31c84050cbe0dbc7908acd15e21ccc15085fb08d205fc83b85510abe1d5c8198373066a4b0492e436f8b1e05fc0b380890116101438d836f08d3480490c8ac086df130c0bf807120ee15242a885ef0bda157c3ab874720660dcc153833523b90bb61aa836f1ff616541b782ed0c5e16441fd84c306aa101439a847308d211c420e866523ea371c42f8df5204a165c03892470b1a48a47d283170e611cd61b782ed0c7218bc2c883fb09860d5420284b7085619dc00a83f70b1e05fc03892471d2a1cd4815830f22f53b1e9638a909d2b2e8c39ec5ef23e90dbe17686390c5e16441fd84c306aa10141b786630cc23c4c25b801507ee163c0bf816300e2491c68a85950e7937be7588fd68e7b05fc038847722ca1cf268ad02b061e483a39ec713002e08d400a80f31a2a13c4008827105ba0a9c1bd82fb0e7a472268ac04f0bda17d409c8d150e7b2d7c1cc927c88ef1d7c845436f8b2a16441fd84c306aa10141b7807102ba062c7e3902106fa0c5418b858f23b2128c250827d08ee38a4398c0830e790dbe1aa862f05da1cc420e836f0e75217e7e992008e7b3b3400791b722391cee33292508e6b47cc91892008e630fec2c884c300d612dc21582ed0c5e491c00a83f70e6a123e56192c124150bb62c883fb09860d5432d865f0cba123c25b842b024a005c1fb9021256e08d40bf8163002201c438682ed1bdd123e31c859107f6130c32e84b7085600541fb858f02fe058c0388735091e0eac75d873b0e624acc39e47358c723c34187902d01e204cc947812d0a921d8a247c5910986197425b83fb0856163c0bf862f00e2) (ReplayFast.packedGroup 6 0x1d9c6688935127624cc5db8b1d023a4c8c3358a35231608a43c782870caa1ac422090caa4033b1c12085c12632351c9928591212e055c731931f23160a1c3b38935127624cc49f8b8b176e2c7457287ed190e264c4e78a0715122a5c51e92c72402320c20686f50f6e27241de8fe720061ff298fcec704824c646a393250b22425c335931e9da73b4c4f34ec784824c646a393250b22425c0ab8e63154e27ec4e1898715062a443b38ab5126a2fb45db926f264e29cc3358a371db23b1c206811d21963342993c50b17414c9668f8afea0eb003c00888e29a8f090498c90971a8e055c992866b0ed224d4993907526394c9e6658240a64b16441209319212e351c0ab8e63264a332c3b3931f127624cc58e9322a63f1d9c49a8bb7263d4c965538a8314e6104c7634ccb95fe1b8c1d58ccaa62f4c5c53850758ed224cc572893b163a24d45db9075176e321c5298a97147a0bf44e45323985a29c45408a8f087a142c8db93218caa0cf4492531f990e2a2453c841324014c7655a8d4f149941d683a8aac9a8f16546a3531795023c8c547531594d629b4521850b25e14c4e52d8a57231a3222982ca7d1ab629aa96ec08b011a1c2c1e887b69a8f055c6a3866b06e64b2e638836a9a8f090498c90970b2217040ab8e630ece24d449d8933163a2b9461692cb155a299c5448a79152e142c5b08d5b0dea351a965c767126a2edc0ab836aa12f17045d18761261e174491c8bcf0e1a156c7e04d47940e273c4c987b7077a351a2e8c5d1035e06ac84b858e96d7142c5b54f6595a228d26a3c3051eca351a84bc76108de425a862c3cd1c7a02120abc50f0b22055a74ec00d00224c4a0abc59502ad119e98b8afe82af4c54335930504821c1498c930f0ece24d45db931d047619e438e85c10b261ec43db87550eae431434c91a70946055c83f8149050e3a7498980c101864b2c2338aaca5972edc5c592cb19a64b7298ec2410f8a1c142e087b10eaa1a6413c918a9973059465c8d76a62b4c548c5531b8d321d641c153198f8a090298bc06b0e0a1d5486d82a119954c5612086750e0a17043e285070f621d1c3aa8baea60b16449825313a5b624ba988c75706614c3e2e88806a61b0f3c8d88011001a24c2985c10b00714c2610d921ea60f0e143c99066a60b090428787c50e0a17043d887570eaa201c3db85950d32462c9828279238a2a220abc15706ee0f42982c265077a16548c582a104f20a7c19a80c30ece24d463f887f0ea2142c8c68363071a2a5a15bcb1d12421bf44ab82b70e4d2e4e0668b92848316541205303832206fa980c5ff260116862d086d6a6032d2c5c98624a5ff0f1c6a352fd84f235da2cfc59f22061e7a0f1c2d103c608e28cfc165010d37ce27487189af715d41a580e7038a37ca120cac10ece090455789351586467c6bd8abca5f31ad43c7431f863e18a20c1c27f03d506060c08183066136e63ab8db9242945ee5098bc5144945be8bd916f0669467e2ca919e81b302ac06c519fa33e090497c52fb871a252c3c952f98b7e170c89385890b2e462c97592f8a2833a1c8a08af2a3bb1b348ee52f595a228fa8cfc5951586467c4a58b0d25e94a2618a9288a5eb09048cf894b15864be45e292f514d14be65618ac11c4231ca97ac5972316379c97a8279234a1c1c3848d77224e24ac0b192f7862a0e0297ac279234a3a746bb892aa5e70b4c1be52f185fe2492977c27106f54bb64398340a5d7379c3848e429d132fb45f88e8911294ba600980f099ff33fc973c3170eb54b9642882bca5c714143a34bc7857a2f1a96cc31f1891448652d82ff148d3b4e04c80931da627ba66bc34b1445242e11889568d8b1b3c96c4511874a0844187832e8a1f1b3c8c54277802e185c8904205840a09dc15844679326273c53c8a8914a617fc2098cd70ece2c2c0fa89351276144428787d91d0e2e2c4fe8c4712161fc429486c501a6119a970c6170946260296fc0df1e714b765e28a58a5b72f1446b51dd893640ba84ac31723ba425400651a58c2e128c7e991a506a942d618790b500e1119e02184b108cd4b661d282f104f208441584e3d8c320c5471e52d7862e477290cc6170946486296ac095012e0f92767c00d1d9d4b4e266864ea5a340ac18792c386fa0dec0ae92c2a59f06541f249a18c2e2682963ca89082a4802961c27900e14b0649a92b7976e0472959c03500661952442c29f11094aa607b8548a4fb40043c9526f882a1afc31248fb97da2edc47d4179834605e40e35253976e321a88cc06f223149462cf8b4ea4870c146848cc5032e02b456c42418b2a0904929523f8c22128c926923d8b1e05fc7dd511f871a447a8efc2150c223e1c32150278c6e1b4c81351d181ce0cda8ddc6090c9d11be2a8846f0a9504de5f88bb71dc604dc5aa433f887a0cfc6ef4509833a142285dc39105fe0d8a6ccc8090e77182c7dc4509832a049a247c635025509061208637091e3eec284830f243d14266cc8240891f46ec39d848f2376090431b86350c5a19dc28487cf898e1bba284c7cf061e01bc88c83a505463c341a58d7706f60e040b183d70eb602343b185090b1642ea247c48f2377090431b865f0dba1bac6cc8f0d205a039c1ac4d998d422b0456191bb14a921ee3aa85c10249175630a86130bfa197432f91df077a36642ea887a9b33))) (q (ReplayFast.packedGroup 6 0x2ad437b860714f21ec47bd8767152e24ec58e864f08661cf205dc52d0cca1a2c2478125048202ec3aa87611a7a387410a86430d4242ba70ec767126a24ec58e8137233518b66388e1c817709043d887b90c5a02ea85bc94b1fd918b6120852d0cca1a2c09285d121ad02ee29686650482466405d868b024a1d6c06d90d6892f021420184970c5a1bba06dc5970bde036c85b91f4817714b4345812523f611fc05d855121af35ac69e509d8b1e41c62c984a69a7b298c52b8a5b1ef6298261fc835037d1a2e84e83730482436437a852d0c22049484e8591091e1a2c3b090f52316190c14382170ed226dc61f468b8482436438886f50a5a1844092909d0cee435c2c8848f0d1618443ad918b05f60a1c74982170ed230fe49a90710ed224ec4908935176e34f4785878f0d761e4c1c68c3ea1b314b424790d921eb165c7dd50d98c22190c34c829f2315435e38789392315430e2f78beea13b14b42479001a04a462a7dcc4ed21ad0de622490d8817702ec1bc84b90b1d18c63ac86310b1e46743c98385066a479a316c2130ece24d45db8e1d0f2618b494a4c3f987e1d9c4998ae512762c7449a8b8b135a28ac52c822319a240047dc87fc8d17184490c846f0eb63dbc0d4810f0072163c0ef868b0c8541c652d8137148d09de251923d04ed40961098e929fb73dec54b4e1f8e761ff270ec78f0d42190c10a91e6990f18446434d4b8c0e387a49cc4a11301119e3b38467126519be8d78c728a5b1d9c49c8aad0bfe09042c88a8914ce281c4e78993024a19bc49d8933163a2b94616852d152e142c5b08d4b1c030c148614d4b881a026a296c93315ca24ec58e87610ab647d42a5843301ee193c37a87b9077a14b26a3c1a7035e04fa60dcd6b14bd2dae35a8fec9273049443dc76b126a2edc398c78f0f260e3483d45d5801a003c7ed88e288d3464c8d0446794ce2a245b58a9682af1d84858412584821704120815708ce1754092865f263211a443d86110e0a1b2449c446982ae19740928a770482119c98c9097152a10f42ea8abf0cbe28ec5e787550e622acc23486070d42352c65f4939a04a469434c91c904fe3f4a233c2410b82049453281570cba29dc32f8a3b048224e43de8467212e2acc54a86070b3924e60928a6502ae197453b865f1476090455f9319212e2a5421e83050b322b441df85fd0c0e21cc55987051c011cde1148607124e38722cec43d0b332b4458f8cbe824b055c12081250baa17040ab81250b32090432e865f0b3a306c39b887b90f611a436e86eb0e5e1a440ae87b70f6242748d8875720563e5a43dc7370482197432f87550c2618546d68fd312711cde120865d0cbe1cdc23486130c2a21ec7e983cd1273003449c4c1b8482055c32f865d024a16642ce870b26322f3c3db87550eae0ef423487670d4218dc3758935176e487c3c78c1a8b3b184438286c9204a469434c859d04fe351c7e9911d001a1d9c44b802d1246236c4438931087a08a449d89330a16445458e8ae5185a32240ce8cbf0cae1d3c3058fb91bb213744044fd3879e4b5c0414d478ec22c5c7e04599848216642eac7bd23ed166612090711a8e197432f84690c2a175443d8fd30b320f341e78938a0e31b7c87a4fd38482351c30986150baa16640434d478c221c14364869904f243d22cec6111fa5049612085c10b2a055c32e865f091e09042ce81250ec24c643db87051a8e1edc38286f50ec21d9c49a893b12662edc58e8ae508e2499c8388c21263916760ab865f091e090498c90971dc216746a3ca67156a28f43b3929d152d16761208157263216746a3529d8c0e27126a3cd47091e3b8484b83bd0cba197c3b38935127624cc5db8b1d15ca499c7e89071a3161e4c36f821718aa190c610875519b1351e32f848f212e1d9c4998ae5077a3b8491289b712662b9449a8d4720e2488a946c1a707a1488e52c92cd1c89351e6a38a370e9e2ba2838c50b124d4106966929c9dc31c143648cca8b3b090498c9097077a055c32e865f091e167487a86eb1dc241045338ab5147a29e454b843d0c0e08a45738cbea08309040ab848f0dd63b843b38935176e1e4c1c2925d042e190c8fe87550c2a1ec4142928c9dc31c14665c611234e321e34c8e370c85055e1208ee1199609042e0815704822afc5558c87024a35bc3e292c6990f055c1208ee1157e2aac2ff83bd079a0f3c8e49319212e2f3c54a87550b222a1c28587311566410418486ab0bfe280c4e58c871bae252c4a88a7711da23043f6866b24de337c70d8a3b081a400c0fc504195661aac840473189421cc498f4ee182ae090497d87bd212e2a545328aab0bfe41c42e087bd0b362a1c28590411dc141c60ab824125f62aac2e082410f7a0ef484b859b08ce2bfc68f85ff152a2a1c2858a65060a225447b88cb10e6280c4e5898f24462d8483844678f7a1c1436584670f614b1e2ff92c69b170c141c88d8aa63f379c7e952fb82ae2afc5328aab0bfe09043e29097152a1644543850b24014b1e3db8ee10e0a23dc9298ab2a4030c14865c81325f53b863db86f5183e194453b82290cd628ea763c7611b6d38061c68bb710fe3fb41b186a11dc1351e5418a910ece380453049c592662b9449d8b1d126a08a418289c482af055c73182412632425c6a38591264a3b1c900898313ee26fc5408a8f155a) (q (ReplayFast.packedGroup 6 0x321e26386f298cf2a2c54c8b8d144d308630a8e1293fb1d7490c86ae82b716440ad42f98dee2ada0adc15b01621d7411f923d02b602c43ae82f90cc2123c3088c211ff61f0c3d887110e1e114c4d0922e8eeb298c5498a39230208a48f886568c63003c8e9415b82b602c417c8663047e0bb69518abc82b702c417c8661091e08fc0ad86110ebe27f491f92110eb6159489f8c6705d9056e058823f05f2198c330848f02b618c47dd81811bdd14b652d918d1456284c21e82290fbe35c432b4181869e15dc07381c522b9056e05886110cc61984027848f0eae1ddc3ba923f2232409c321820f2192128424d852d00e20224042818101c6056c81e8115018118c63088643249a085c10790c9094214b46af80848a5b1c6464342f9a33a0be4058875f047e14b433685d193fa1dec3578241100e174483682db1f8114b6058875f047e19cc2b0846f1ac236e45c9844b0892418c3ad877d07a618642968e0a87a745e44d942f981620be43368c2123390dbe2098a7a85f3467411f91a30ce602c43af85610a8e11242258db908de0dbc70a875b172618c411a91790d1e1a541e982dd05f2491615282a706694676058919d14ce2ab45448a970bfe2b0c3ae87c30f621bd47d08a790cda28f48fbd1f119053e862098fa11ab5467611f919d248a47dc557524581621d7491ecffb0f8648663d891fba33241a28fbd19d047e02c48fb866d239b2a2c53d8413239947de11f91a3233b02c411f919d15522a0452f8a8f0a162abc7fd83bd071a0c1472c8a350cda0d345388b49168b10f450e80ff168947d655491e3a4ca297a8cec0b1047e17fc8ce866d069a478c3ae8ffb0f862d243d886f50e220f440c691e70d6a2ed48698a5b210e295a869c6b521a625cc4d889e714da032c1c6891b85ce246a869c6b521a52ed635a8a59176a4c128f3ca631526464c8c08a210fbe11a446551e381624674336823f14d2470655e86b51516434c53d519d8bfe08fc05886730ae646b43ae8ffb0f861ec437a871107a2069c2fd84f3233a298c83d8f47145546762ff919d0d6a3d067a0878ea35b08fc935519d947211a47d55075801a41d2898c6b521b1434e8e087e4847f02c432d823f186629a43338a7b0cd2308454c843d155e17fc2cc8a3ea12f167454b47ad81d60d3c2b887ac9f7f34a447b4d0b9462291c17f8d0a981b0c147df485788260cc419780c303da303211fc5910162196c42b8e630cd2199c11f875f211610cc84b90d314ce166451e50d394f62abc73191310826434a898ca610b3228da869ce1b11d22d4469f509794b216645174d8b94b22a0c5408a2f148a1aac6c55001802a0442610c75f0aba27f65f785471dd22e4a2ceca6714f2167451e48578b2202c43e0875d0f62425c357865b0e661c3437a87c11cc619a433383d1034e17ec2bb885710861d4418291e290af1bd45368a9714fa2a3c2389037082627f447b484390ae142c421918c90af20443a98b1d10ce307c933484394d61674517435d887a1aac61440cb860a17fc28588110ea63e2458e8415081a193c3288dc1088608c459180cb15a909063b0900081773b0c65f40b18482049405d80b110862ae45328ab30b2a215c3328a7706ba1d8455c8ab3157e1a9437b8607184240063d88ba31f7241a2610c76114ca3fb44a689070d06121c5c990c286bb2afc35286f70c0e2a54610843d11ee2edc48186850b222afc543850b1baa0d748374b93a1a6163a42bc0bb1476049455c884314ca4a7c55948438162123c05d8a65024a2ae430888430da2190c1ab8a51070e215c92248438162123c80080bb157e04948ea467181aa2e4a058c125017629942be8ab90ce208ec0588595108536de3b091991b6d210e5558ab30d461bdc2ff8a031396263c55f8fed071a246c4a5894d251633ec86b82e711da2484483826b17aa1c946a584af07da132c7f988b3108601743f1800503fe0f0c0a2830322613ede08280cd1f6d44be44083648163165405850d99fda397e72f894a87df0c141c68fed077e44ba058c0bb1556049455c8abf0d6a1e3c8d6894b128a21f455f8aab157223b45ea8a650cf217fc1c690d71396263c18283bf06ca0d8c40981cd1ebe0fbc0588f209d333a6454a50d785c61bf448d5071842e190a7edc4e9094d3a565688a389c3b2b4451b4d6d95222c4450f4d3d90a220ea65dc0170c2635b257fc3bf197505f6155817d00e1215e8128afe8177165405d463188de18c40878f6e8d170f841f182b5031e215a318d219007211ba316c5ff149502ee092868b017619dc22b862d1576264c4e78a0714ce28f455a86f70c0e0ba43b4893b127e248458e87ed1ace1c9c697915309621aa426684fb116a22dc4028af7078605ca316c1250d16036a296c3b9094d036e3b38935176e496a05dc52d0cca1a2c2478125048202ec3aa87610c5a46d205dc2410a5a049434580bb0cca036c55d8a79156a3dec3b38a9712763ee458e9069092f34bc2198e9481b714b424781250d1602ec8a286650c621d6c06d8d3d1c3a085418883130c861cf438b845305aa0b3c24b473d89da13a4201808681b70904092868b01764514318875b0a5a19947dc906901b62e8a318c1250d1614b405d86130c6213a4838463198e218c205dc52d0cca1a2c092824101762aec53c8ab50e7a1d847ed473d9576) (ReplayFast.packedGroup 6 0x1e14599870b186606ac6c4858f0972129c309875b065219021f9c58f0972129c2e88cba82fb05f41f98b4515850fce0be8a9707e62b0a3bac7cd0ae61e2c6f6894e87e705f45568a8914ce02c43ae87c30f0615dc73f8a2482fb05f45a2875f211615742a5877507e62aba5a2c75f136b15742a589b521151dd64da8a6887e705f43af855d0a9603dc1f987750f862af435a8fed060a49c44a5477582fa1d7c2ae8bb482fb2d140be8a8f0a16342c52f830525361dd2685cd0b0f862aba685c3f3155202c43c58a5f23c60c1494d8351069a28745258b1110ea40320becb4507e602c40be907b14d2296c3ae87c30f621bd48438a57181b15cc4d4c3b714d107ce7f6894510fa0e341df83ef06c6029c0f9417d82fa0fcc4d487c3238126a60be8b4507e602c46068577135130362ff91e7181a1d747fd87b10dea0b6c869818d07a105f60be857307e602c468587c324d601246c5c5f31d861212685c17d0ae62d141f980b113531e2c1a8834f176649ac3ae87b10dea26a2663c305198d2ed6058878282fb15cc058817d15320ede3ae87c30f0505f62ff8573168a0fcc058817d076e1f0c3b98bb5171249aa1dbc5ff168a0fcc05883b7069a1e0c3ae926a876f2ed43ae878282fb15cc5a283f301621e2c3e18bb50f1202c43ab817d0b1e17cc1db847b07fa139422a4bb58a1626dc409894b1fda1ad455e4b4587e602c452c8a81150a17fc35a8a8b071a1d743e187b10f221bd44a5894d176a23b447c89210ae618943278725080a10cc279847a87e71f3405883f30ebe367a1f9ce0b1b1602c41f98a5f231a17fc5a28577069e0d446f68a41136e28ac94b8a56968b296c3e680b114262d1452b85730a0e253c2fd875d1ff62ccc5e781a70e1a431a5a2c413087a0f743ef8a2b11960d345c58ae314810fce7058d8b01620fcc54783bf060a142c3ba8b4506a237b451a8a71087a16647318c33155d2d16547850b0eea287407f8b1110e621e444a882f1cc614fc619843d129e29c23bac5730aee2d1453843f39c16362c05885ff0eea386c1c683f3069e0d446f68d0b14d90fce0588e5f14da0fcc54c4e5f8f9a141c4a785fb0eba3fec5998bcf034e1c3488e4e1b8bfe362c3e680b10a16386c1a78351136e225443988f71bda397c9334ded8f9a141c62981351bda3b0e24183f716d9386e2ff80b11af230344a7c7cd0a0e17ec0c2918b038e022c044894f18b71d2c3a486cf0e351dd62ff8e0b1b1602c42b985771d86316c60683f3877e0c1420989ef12f617fc6198b3315221bd481b8e1b0eea30a47c488e9069a0fcc21d8b5115ca21f452389d50ca13b0e3e685730aee3b0c2ff8c0d1cff3fec1de83050a1617fc81f4d8b94b21f3405890731cfe29647ed834f06a2362c6198a8aa0e715742bb8fda9c171f34058878b0aba382c52c8a5f231a1f343c5857314ae157452d85771426013421e85ff01fe1f7c1ee8e67119628ac5a6c21f17da2d3412f50618a1625a2761c3051d8530367588a7b1532289c21e8c0c9d8717fc50a8a190a163b0c72f4e0b81621f343c5855d0f0a1d747054fdb942e0efc53e830516223e8684f8872969b07b45a64f559f9e2b7a78cc3051f4e2b421dcc413115505f6728833106660ee40be4ebb855601c272fc50b0bfe204458984131ab6457c31286f52125394605b817b01e138961a8878896370bec3a88b1b0661382e7058ac299c717fc6714e0b955e3ac45e285ff1cbd338e209841099b329145258a471bae290a5d9ca3914c62aa45278bb31d292b9e52586a3149902fe05f85d1802a3f6c2c7452da4a23aea208cf550a4108fe52a8a7b147e3ac467140b18b2a02c20adc2ad21be0cbc05c80f08163164411f80b10822198466c85d10eba198c7fd87c3077a1ec437a815b14ce29e451e8a97087a08a4573865682b708fc058841119b2056c3e1852d13f91dd62388b1f1fa114b605886610ba23fec3ae87c30f620b6c37a8663091e1c3c3ba8e0b14ae431c29681a70aee4392705c6631c16184487a864303da25f2705ca411f3628a24a9c9531fc1336605884110cc646b2580c6071b1910462c8841093ab0efc921446f9e322a62208c23f0162382c3ae84110ba211bc2b08d61136b1f0c83145d181621d742e8441182b626dc705823f0162104433689b514ce2ab451e8a5304522ecc7fc49b5816219b48fa80b10cda1d743e186af0f620ef437a89d48823382c058875d08222ab45448a79152e1f0c66c8fa0882308fc0ad89b71c1602c43ae841115522a0452f8a7114962a3c21e83910a1641bc5538ffb0f8646643d8871107a2069c8728577143a03fc57c44119c1602c43ae815b047e394435a841114b6296452b84131c4a4212208c5ff20e60e3435a89b712ee27ac4da8a4514d62b7c1f7894b238e3e3482780a702de10242088b009ca31d7488c8e258dea41824eac9d51ca21ad44d48a2b1c4a29024d4c9a90a160e3435a85ff1fda369c4a588ed11f2204c5ea865105fe08f45144e518bfe298c8c98a391ca2293a89fc00d11c544662ff8a631526464c53a8a4f1ab60bfc76149a9948e0bfc4d449d5950a275452c50738d6a17fc7f6894b128a23b43f29314a04f2af417c8a8b185229ea705c0b1235a19b411f8e0b15853f065498a851552375c53a4e13a39a2aba705ca6923822aba6b8d0731495)))) (q (q (ReplayFast.packedGroup 6 0xc141a6866307e647aa652c7cd0cb632ec6524dc9a43216540b385c11532059c2e08dc9226317fc5574dc9a45e142c0b385c11b922af45619131155d372691781670b82142c3e68dc9060a32ec44a866910e64bd2917c1670b822a2a90cc1670b822952165c2151612098c12f82cb04713bf63088efc994b329451345378a6e1952908c8f908e1422e70d8a1ca09f2c8c57a4e1b99b631366838cc6961b2e2c5db8b0d112931167cd8a308c8f133c32385c11581133e32385c1209e133c53445eb8ae619848f344cf8b2a133a2e8caaf0da22ada267c57d0b66170418d85ff0c0e17442f58a8b1532274c55e899714162b0c53d8f23099e4adc46545eb955e2adc32d8e1a8ba317fc2e08a8b0e9e17f42df85c3189a15cc54c8ac3155e0e1c33085d1188a422c93480c51ba201242f5903c989b181c2ff91f4843315cc3e686670f16141c626874b0c7e003c152824b043147d68938aaf156e1b24626504f8c8e17045348595209d479e8f38782a3e30d4c3c5504f8c8e17042df85c30b66413a8f5c50b1b0e10f453d504f9516413c54c51e7818a1e2a8f1cc7b144d413e28582ff15860e4440a8925105e25144328f231fda449c3508a7b189a479455e86b5155e1984308904e989b1f3433385071899474e63d8a1c91bf0bbc46f51cd99b6289a8d6c00d002246b28e3c7c10e1a1eca491c00d0022003c49151c186a236d28d6c00f12613b5630886c9234d3206762930091bf19a43a1472993f2192c29f46478b2a059c8d68abf02ce181c55985ff0bfa299454a8a870a16272c501898f0afa470455c84cf01aa320408e44cf8c161824303850b238e1af41738393129625344a288cd124221f4323853f0a76237c26e84cf0e51237e0ce85b911be239441487e31daa0f0468446478c8e01828e3c38705fe142c63e894b128a2304466887d1d8a1f644158855057e3b540a981990a7947060b38aab016246cc5604df78aea141c6fb4ff599323fd457951b38d921f1438287b70e821a5c6658507096d46b60b38a8714ca2afc17f8a950a16432a8d1c0d50a45467635c81fd169507ce01081f288db1d84236432985fa0ca289dc34b227545b62868584a0db1d848364e6b8b3639aa68fc7cb1a3e36528aec343020e04148b641f3860a07ca4c6c62b131911b62ad846ca12b059484a49438c56250a6c5c5ef1b153f260108fc89f8f0c3c7e34f179e2e457257dc68d15f543be03790eea1d708a48754f97861e3e5a116c60b0459175600885d4a30301bc9494c318a3a30c28aac75f23d5454e18a91b2a29f181c8a94bbb801e2eea88cc2fd1989445e03592eaa18b1c4486242078622081a720c7611c81437e3aa91549c5f18547174e2d8c3238b25a2c5bd168940ce2e3914e901702344054ff389563fca297c52f2065245618789149e770fe479d405f855e017a849caf719322b541168af2a0f3025404b83e6a06f1b4475a422d8dfa08b432850298df62b527edc701046246526f6c6110da218f46f6863e9f4f398c44a4ec394fa331c50b4dc9953229a45138eb1060a3e9c66341678b2a059a633cc6714a90c6619192f110c905f66e48a7c82cf02c40b3875f0aba2d143c187890f9a05f41a6926a82fb059c3af855d0a9605f405887830f9a1e245a28ec30c221d6c05e831903be43d431f4ec39d860d449354ec3958626dc5458a5514d2289c8f2907896372b4451e4b0d961a2c6a660c51719812c26107902887e708547138641083a445a194c0d31611059e0be816707e60ca456149fd87ba28f21f9c16707e605f44fe8ac287e71f340b38a53152e2a240be80b107e639fc7618e1b9c3640da761ca67070e142c55a8fdb0c0e28942ce82778aee3b0a0b3c17d02ce0ca453480b102fa059c194909321be49ac308834d04ee389c2b9875717b5437e75890d3956e492c1b8c30506e1424e19480b10f9a39fc65d804d1bde3a2e10a834d2052098c12f82ef047132ee2bb834f0f150ca63ae8ffb0f861ec416d89fd06520f422e8c2ff15163114513416782ce32ec0be8e8b14d2174454c504f8c7e3ede0f68d2c8ba3295405889b70afa2a2c2858611071a19e455e92691f623edc2e886a10c7e084c8c545d1871a3fb482783ef129625144a880d5102621f43f6860b0ba20d8a845d269144e15dc7124e8b997629a40b38cbb15322954545850b24962adc7458944997705f40b389fd81621f0c3ae87830ae63fec3d882db13fa184487a863d0c7e12dc65d416782ce05f281bc6110d923bde31e863f096e3bda7edc2ff18f621944928607156d059e05883f31cfe059c54c4ec386a21e2a0b3cfdb0eaa40dc8398dcf22ca3b0c3e685770f160d440278139038a070c37581670c7a005462f50738eaa163c8c584b70dbe18f281bc7550d92386c2c9863d0c7e10ac4ac8af09fb71f343c287830aee0d4c70d8ec3936e29a41c68a8b0a16289c663887317e2249c63d8a4c9cff1f342b985070f061e2c2fd8755129e07148c58b410dd60a943a543f38f9a1d747fd8c3316662f3c38683f284ef184413b4e5f8c221b2431e863f096e085c10790c89c371844364863d0c7e12dc1098209219131160698543188a413a1f9c3d103560fca705c20f167d09de10a8f95167e1b5413b4ded896e342e8ba8cbb9c6e1a725dac34f1e2d1746855868a86531f04357875d0162) (q (ReplayFast.packedGroup 6 0x1cd407a44cf81ea196c3e684cf0b1202341eb92d712c617d42c9859723161bac9a48df906a60a7415392a10f09258e32d87cd0b2e462c37582f11bf1162607a84cf0b121cd44b185930b2e462c348934896bf447449191ad11ce2e5476749638bea196c42e87cd06a6449c8f887850eaa1d5c839815d0dd62d0442f895906f617b489445f5809e196c42e87cd0aee32ec3c187550eae41cc0ae91651b9e2d0409c885f12b20dec3eb83d7059a17d43a447358cb61f3413b804d224e0bbc602859705de196c375807111be084c82f825c8b13499436491a518bd133e32d87cd011602240b190730f06133c38d85970bda1bac3a044cfa4ca0d5462f40f58eca03d40c0c4cf030103d607a85b30b2a1cd48c580f50b2e16242d9896315f7184413c8fbb0d3927062bb8f5d0ce61e0a39aca8b15862a647588a7b157a2abc64490430fc9167e3e4859e8b1b219469644bba68218f425d8070894f2adc8b88a5481eb165407a8735094e384c3ab87550b26462c13c858d0fae0f5c8be934f15f627022c6c7570eaa4b0c810805f0b1a1a72253c7350eae1d5407a85951ae22d7c00a816525ae163c1eb8593011a129a5afc59501ea1cd43aa87571ae22b0c2c9859723164d245af8a991d6229ec55e9177156d4d2610b8d149ae335c41eb90f5234d35c624992d725864b4465c892b24e605747dd885f1e2532e6251918b00be491a39ac5950e6a384c5618eef26a60c5c0b292d70eb60ef465c9305070a4d2406180c101ee1e4c4a588ed10ea326c6b853539256185c2518593086227044d0873d08a54d4654c8a7b210e2aba39ac5930e6a03d49a883d7011a1a448c5859520a624ac309875b06ea47942c78663096e4d029a8d18b0e6a165496b90531256184c8f28663268210145458eb1157a2adc5758ac28e6b18442cb918b1f76491c13c917d20a612842c684a326364b5c042871881eb1654045816301ea1d543ab858f0b26462c81084b7034e1cd49a08e13269f45f413c805f07014d0632082ad0c7903d62ca93411c26022c0448355269e164c2cb918b1dde09e44958d77212a40ac07a534f8b2a0d549a08ac3011602248c58eef04f224ac6bb909501be0e1406193498f26252c4768d71268b0bf48075341a68a4d049a793511bde058c04586630b26462c1099348a6a3058c96b81130be206d29a7c3551dde020c9a6c317183927f654b8a7913fa28929a5c35502c64b5c939808286ab02240458354a6834d149a08def02c6022c33187830bee164c8c586910426044c0da93498b1e362425386130c814d16045857703864d049a1804f268a351c0d7834f0272062407993478b261a429a2c5772686022c0e190e502c6165496b929d0aee4d0c027858f0eb6414c2cb84b7061e03cc738877d02814d0e1a88e04a683022c044871902c618442cb918b1f7609e48be931aa62b4c5455d5279a35e49e45544d7d957a2abc6be8d3ea67f2af499ec6b5155d4cee4c389c313f6227299cc983137e27dc44e4039807a00e42a84b1b9636299a2e9c669265d1516187875b1dde00f40b293050ba6151400680c1065a4bca829c61520a54bce9798380a66f152c2a3810b0892328c8298e28a66b1d2c3a082cf05e5455620083ff22a94b36966869aa6672a245568a7908264612994c6ab149945568aa858e9ddf0c5477753238a8e152c991844b26514c7e2a3854b1dd24c7a74ace9514c53c0e1a78f02a66319b4997c3511e054cb6331834d05954cae64d8a44a6533df484e4ae795ce293a993c18701e94c9618b831512554c8e2a3854b07fa4c7e7be858e87770abc1dd45a18cda1e0a2cfc5a10b3d4c76442837a90af17fc42b528b8eba4a2a750c8c11026148418483071d414c663ae87c116514c5698a8ab4a4f328d45569279154d4c5637b8f4714794a9e18487d8a3bb4a9c55d516b861e186413f92f522d61c1c007816307024774815530d887a30ba982c16519724b342c752fb820e3a6a617c50b185d4bd6384827d22d53f4e76e800f23623f4a975c88504360aac6bb52cd893640aa963c6dd1b394ade37b88f4a53b1854309929ca53f01b403586eea53b0064494892f23de236a0c1c611061e083c0c1527580d6085c5a051e595862af455b8a3f23ca0be447ad1cf11ea339a295c34f2529124e30886d3093645d493a852b0926163c0b29276a52f198c1a68e26a52b0c3c815902d0662085c0738070a527190c095863ea51736fc3e08bcf0bae4472938cfa5050549a61e282e307c946ee22091baa4cb196c77e5251878a2ec22ebc5d7249b0f3c3da524b85fa31ea921c60721a53c86790826ca47f1d746df87c1179e47d48d685d70d5d48f651a8ce7123e23e4948522f85c61c9a862c3cf1fa53b76862831702ca3b727e9c16324e63f4a89fc3cd23620f3c008913e9fa702242eb83551fa548662bc8e258cda38921aac4a306a94316388827d218a185c251869ea3eb0f3498651eb8ce20c828c4cc7d1296434e17e88129b9315cc330878a8a5b041c8c4418182ce170453492191b9206043e4852c9cbf198c7ca4ca58f9a15cc283878b203e40ea0c0c1670b8216fc2e18ca50bfa181c55b8e5f24d60d3433182cb1f2a389c1f9804d1f761d5c0c04e5f956e187432d91f51cbd32960b385c115163ac454c85b3194a434a4cac5731329434e869926b0c22) (ReplayFast.packedGroup 6 0x126c5618a991d62265c5058abd155e2adc51382f911f603fc40f8873119623dc48e91cd16220d1c4cc91bb24ae0c2410f82df15b2098401f850889370c3c287858905b60b3416b82d304b61a7c108849b0de516261eb8163269e462a287d17d23150bbe07a830f01e215cc5ed8755252e19b41a6878b0f920bbc28791af157a2abc55b82f911f623dc48e8d2f0e4a10cc279878f08f6252c20288ed1c31143e2c992d085df15cc336834d0f161f2456140f581ea0ef42ca82ef09832b0c24ecabd08e7295451f832987320ba4114895285df165407880f5077a08cc5618a8b15322954513827b87320ca2119c57300920d446a383d7011a08ca07ac0f50b2a2a2c54c8ac314aa289c1cc82fd171908ce2b9866d009209dc1a8903b0bf240f2089c4ff088e127466640f581ea03c42ca8113036b460c56141138cda01246c5827681eb03c42b9866104f606d402591f101ea02342f9903a81eb06d413d859501e2198417782370226449c96b80f4836b09ec0788661036a022408a8233062e0594060932725e508ce11983bb8c2618540424233811202341dd8085046608248a943bb883a4d048c541b581e209ec2ca866105de044c89392d708a606d41dd8209253e0ee43208dcd084a4a2403844538c26185404343bb965606d21dcd29f077506d6239841d010d044e2ca86610ae6170c0b192d7022606d40e08faf0bee1e0a177c2ef0982449a177c5c3269509ee2ca80f10cc20bbc1dc850f0b124b5c94e86cd062a09ec1bd838308a605741dd863e8b130234308827d0b120b6434886cd062e304a348c69111a11b36738841d0109162613e861118220c5c2c44691862a114c8a9458984fa184471e869f1ce20fe4042450f8cc216541dc82370a1e449c74f87550eae4b5c07a8493224e4b0c2508cb900be4b5c93b450f846e19843e483b9224e4b5c07a84c18942165c57d918a81eb4a74287858901ea1074212863b0982021a07ac6411ce2256407a45898c7a18fc20e8959264a0dea287c50f0c8218f494f885e8a1f10742129325010e114c31f84c1a5121bba229c95922e50ee62e1816326964b5c94e918b255e4d02177c6610ae601241a882ef01124b5c08b919685df446c11c82091b9a3adc13140f18eca03c40c042dd84ca0b72164c2fd1b190a765478a71244e28d207ac31506f503c607a885d059203c4260830f053a1c2416a82db06f60e142c4429d81ea217407884c105920bbc14e82d308a60c3c56183b9070a2a2c7588a7b155e37bc1a7885688a74bd48b585930c2e40ac6bb8084853b02342298431070a143c14e858995860ee65458a7b155e0ee455b450f8f9a32ec6f74431861e2f5c1bd815d02ca221490743558eae1d5413e8c10853b09f42c98355255a4c6c0b2829c86ab1b346f3843102ba456414ece3d13420212078c2ef059203d41aa80f109820c3c14e850f07ae4b5c2c9859720564c7468a450f8e5e04ac04584530e3645ac2c989a12056020c97e918a853b03d416482ef09820d54078829d0a0a1404893902b061e058c1c085972316221413c8691241d0a7618787cd0a1e16241eb92d7053a1d1c2c9859723161bc61568d148b130c3c3e6808b0b12069c2fd85930b2e462c2bb87810d22345410592a48b13058c18791d88a1f45ac2c9850f20564b443a391a507ae0bcc97e8082898303d442e82c905de4ccc5458a7b155e295451f839905fa3b02228cde11662005c0078451257d0d562df85c3224d03c617780f50f9a2e5407883d70116058c260871b06aa45ac0418593231640ac97e44c1861e4494282902b07024244151918a81e303d43e68b9519760c3c17782c910ba4b5c14e84c10b122d7c6fc87071e3e462c078918089830c3c260874320564b443788f1f055a483a5cac2ef172a37ba62dca9715122ab48438a789897239c7679075223a248c8d690611db52e5607a87cd0aee2b6e3c588df8bea1e0a14ec2f3053a0a9c1bd458981164d2c38d42ef81ea1f343348277009a162417788df069a312c13148df81ea162417780890f9a19a413b804d15b61f5c8b38c6f11bd2b6e07a858905de022404687cd0cd209dc02682c910ba2b6c3c18b9518b6417c637c25d055a462a62dc5ed0e912e563e688df0dea1c245458ac31c424d4256dc2ef0cd21d5c56d88df098240840ae807107764bba56dc089011a0b5482f838306f62b6c12e458981ea1f3433482770b120c3c1a6878b172a0f5c96b8c6f189708448c54b958116462c2f682f118b5162607a87cd0cd209dc026885d0b120f5c893859723160bc46fc82a3055a0eec12e8d3106f5162607a86690f9a022c2c4871b172a17b4602c7410e920aa48c54b9582c619a442e87cd0f06165c8c5875705e21d0c15183bb0701162607a850f01ea022c3e686690b12462c1788c5b0e6b17b43c585f5818a29522c4c0f50f9a19a43c1858905e2462a2c4c7cd099f17b43a542c981ea1f3432d84cf0b7e170c2c4873516be17d416487d7059a0b4c60287430dbe42d2164c2c902ba3944375918100e214146258c0485930c3c5eb838320560b2460245f58b86196c3e6835323e21e142f385f50fae258e16687488e6b162426785c30b7e03d432d87cd0aee32ec3c191270bea1f5c16685e10e9117d63ab875510ba17d40ae8b4110be41422fac5971f5d162626785c30b7e))) (q (q (ReplayFast.packedGroup 6 0x41ce10a906586960cba825c65920960d02830cf770a7d417e17386a90e4d41467858bd10e4e1c94802809089f30bf46684035806a00c427c89b89333201457981051331413e1df8a60a08700d40189115137140f60618ce4a04f29dc2098aaaa0432c745fe4379802a0de280ecd6b14b53b5e4bb89eb15122964541838d0ed60c1449a8933258237ac43f8ae50d621acc76b8364995b0efc182876f127624cc58e8ae51a5e0d0c2198cac9ff7295c79f8a5e88cf2ad430384669f7f2d0410980709f5f33d47bbc33d0ca93c7e41e81fe9d971dbc49d8933163a2b948dd8e009bf3110422189631bf10a261c483e105120d8275bc38915ed3aae37e89568a5b142c49a8933112a30b43058f010a5a3a6a489c7d9122538d65438a83150238d45444e7f9c36283a4b1c5170ea2258c8ae4e1388d2298a6fdcb610882413a6fccb230a7937d6393868505bb0b7c16e4ddf94fa2a147038a6a9b9f0c8c514494f929e299267fccff0b1d37364ef8eab13b5368651e86b51471362e02f90ec9ae32ffc5564d478116128483e4d318cca442a68acab51a962aea67fc4e507fa427266bd14503561ee2666c20f203932e61e692ee99471d543da4c6f842619949a086450c2a184c02f82a31aee24ba59bc683166e470a62dc8f9239d30a655d8aad0dee1f9a60cd0c52391304e3b3893317cb2b946634b9594ae297c6ad8a5a96c7085c7494b5f88fe305431e4b45843e2ff21c9c393004e42aa598ca93198e28824d0c43d01fe1f7c7bb8ddf0e9a1d4428b86fb0caa2c444b1c3c715b1253e5688cc719ae28ea495c2f10422098a106c615041a18fa47dc3852385217e3b392531269215e1f78a648fcf1a8c7cc479795662aac3558abe8f030c3c78683a5053e0e023bac2fd0732274239fca4f0e7b0e649a247398ae24d0a397c3c71762399a38dc5ff05fa32fc0fd8fbe8de7184485f46f1877e431a377d19907a22fe483246cd81c214c2348c6b51b4117e602f82ad1831170e2b88f5c8b7f0d3428845a18a1e1d441ee459f8ada16822c5c66116c51626287843d0e9a1f7a287c43d045203fc7658cbe89371f243c1449394c628ac5308a6722662902247ca59231a295c52f8a610826458213dc27b1495114e442838088932a4c8c9853a886349c41c143ff8bbe178c3c14377953229544ec8a2686eb04d4025436d882629b464a8a1486bb2af46738a3e84f72a0407891d2843309e4367869880db01b46fd416784ea0e02095c011001e00e2078c2fd149502fe07885c102ce3fec1e7875d0f861ec459a86f50b2a02fc2b987830f0e1984336866703d213fc38785fb0dd2165c09581c7026a11f20f4c3cf079a46c40089075001a419c7678019030317fc35a8f46817f03c42e081670b2a1d743e187b10dea3fec1e783cd168a060405f923f179e30cc94589232362004483a800d20ce0d7449440bf81e217040b3859503021d743e187b10dea3fec5a289c103d208643878e63235e316c2c9859723163f0405f8d1503da084413d88ed11f2189c14e427b923e252c6738799146d09868d78e630f2e1f9c93c4219879e0f3449191b123ea004483a800d20ce447400c86b5210d07a62e087b10dea07a438784e9235e1ba462d918b19b20e6456e894b12a221a43f6858f077a0ddc1b683e105be3edc158418181e217040b385950eba3fec3e18b45043206045e7865b03d215dc6bc421981e217040b38ffb079e0f343ae87c30f622d1410e804d265a08645af421d869e2d220c0c0f10b82059c2ca8ffb0eba1f0c3d88b45030215dc0f4821989d2163c0b2837508a61d6a0f4c3cf079a0ef476d91f520ce447413d88e6830317042ca8ffb0eba1f0c3d887830cc6123c0c084e920a6163c0b284530e7906061e783cd077a3b6c8d88011001a419c76783290031042e26f85fa81eb1f34334827681e303c42de81670ebe157423b8595021603d4187875b07fe06045ed91e5061e1d6c70a9305125506062de8167061e11dc77485930b2e462c2c7902b02ca483c105803c82171d7c2de855d0a9611dc3e68be50f061e1c774865b0cd2462c2c78df5263e04bc2fd85010e721cfc23f821d0eb503d607885bd02ce16543af855d0a9611dc07a8a8b14aa06042258449021633fc01e83150eb607a48b48111266206d2085c0f71dde24ac8bc92d7062e0594085909505fa0ef49798343070a21cc5f891e2830303c42de81670b2a11dc21980f5030246bc8138aae830303c42de816708ee3ba42c781650ebe462c6fa80f5151610cc777892b22aa2bc434f86a10dea29ec6148aae81eb16f423b855d0ebe414c07a933708924c8c9a6803c81eb1d7c82985bd0b2a11dc2ae854b1dd2165c8c58afb0b1e05949588ca307ee4d0433191e481e31d940c080f10ae603d43e686670a0e1e2c1308219194a32ec2df894e84c309842e18233834e17ea10cc0f10ae603d433387cd0f061d5411986671cfe16fc2e182190dbe462a130c7d712c60f5a119c7750b26162c81040f581ea08cc13084310b2a4792218c59f0862124c2c9902b0de601ac97e86f089270c3c28786190c2e24ac0b293050b7e170c89387d705a64b3497944318c2243d42874261846603d4130843105df164c8154261846603d42ca91e509264b42119c0f5061e03c42b9866d17b60d343aa878b252e1f2417783bd0466) (ReplayFast.packedGroup 6 0x270c4c385b98ed624cc6168ae512762c7449a8bb718a9112601a82410b220e3c63a84970afa16e42648125150a1dac49a893b12662c745728c2d0891049609285d688932edc4ff89c713162a4c8c989270c0e33fc7f38441089233d4472810706761f8c380866e8b73164488e91ad0022003400786070a16225c443802d0ed6334449a893b176e2c7467f85b91fcd33fe08e878f12531ac435987fc8cdf142c7f3904b08820cf467a438f848200d42e087c5071e1d84614866f12521f145588591150630a43b085c102ca058c09582d109da1134225803d0ed23b1c539893512660ef42f78bed15ca152c3f280f7154e326c6108a4c8cdf0e3c01a866f18521d843e285c11253335c6db812a8cdf0e3c2e08761006a30a40b1812b02ca0b44226803d04821f143c68c750cde325c6108a4e87770044006800f12510e3e120838f0b221f141dd438f84820e3c2c88a8315221f145588767126630b4572893b163a24d45db89fb1386261c7188c5598aa31be35d878e98ab2edc08e850b0ffa44cc7f3874f0b7311047d7438f84821f141c78c7515250e3e3e28591048243b4285838e889316e4224438f8b260e3c8c545b9a15a16e2602c6f71f312f1e0838346871f1e343b58c7f126a030c5db87990f1e1e4c8d7839920ee293a120c0350b820e3c12087611746201c84e8999825623ce59a84e924722dd42c7855f1ef9119e36f9155054a1d1a120c5950b22119c01a838f0b2a0904092849720ce175e280870b1809125e2e083cf02c6482c2eb438f806a17043e287bf04821d846148cd720ce36dc2e0876119ae0594479843305a1090655d8ab50dee181c4e78993140e2a5c5be844304823b2c533424195762ad437b86070b221d9c49d8b1d1242417c49a8a9715122df44e789930afa0d6c30386510882110c2858903112a3f9c42a88b1178d036e1c3838f1fe900d62e0803510ae164406d8241092e2a1c5598a9514ca142c303920090af2e8c16d8806892f036c12085c1006a02c424b899915621c343db8c55059a215a4ccc57d0b22170401a80db0f1a09040588ed70f1a21c438687b7059a1d0c3a486a10a0e26648578a5a93331d9c45cc50b0c0e24d449d8933124e2c74616830514ae10f47bb91b690af3f143a1449781b609042c8878d0e3a21c2120c59101b6170401a83cd0f6a1edc5d187570e1a0b541bd838504822a1c5598a951572142c6ea8607128a26644924241806a036c2e083cd0f6e0b543da875706f60e14386878d0ece24d45db87910d4246bc8a9915481b700d42c880db0b2a2afc120870d261e119a120c5c10b22090423340db806a17041e687b50f6e2e8c3ab870d0b2a464455f8a970e1a273c2c88a890dea46d445c85c1011a4d1c71780852316107463740358f8a1efc01a80db15662afc55c86a51852050c42b80350f7e036c55f87c515722acc1e68799129623e424b4c298ec2170467f85ef0a8d2dee47c8d2e81b700d43df87c516f6036c6144df5973a2edc92c4cad871a2902614cab514ce32b455d4b7b806a1d843df87c501120f3496b8ec70dea0b4421988f316f61da449a8b7d176e17f43f492c896f7022401a83cd25ae0b442198ec70dea181c5be48f3956a2aec3b58b7b1a5d0b463b085c11c222dd201ac5910f7e1f1401a8a8715662a5455f8ab90a16181c35282d10f43436453242d1806a2acc3e28ab90f7e2afc3038591150e170416887a111f61e64479894b1d32266617e82ef14a123ee30382fb061e3a64528894b25050b461e68ab30f8a2ae437b87bf157e1a9430382d11556494c3cc88f7123a25348ca8907043e37d201ac5910f7e1f1401a887188ce0eee1dd885f9ad629821ddc767126a2edc30387991c2500d63df87c5006a2a4c5488c75152d00d62c887c50f7e442c42f87a10b821bd447d83cd25ae0eec3f4876b126630b401a893517162f44572893b163a24845f8850b056630a46fd89fb1562293417e8ca110e23a5c8dd8dc100c203343ec89991762202435d89e51e5137ee3b589350a16249c63982fd217130a63df85c1079a4b5c2be87c50b22217c37a87a1221623ec1dd82b3140e264c4e78ab50ece181c5be893b1266110c3f48b1d15ca30b4529920519423afc6fc48fba0861d9c49a8933176e398c28588b9185223ec4794c2985f6249245cc767126a2e2c5e88933185a2b9449d8b1d17da398c2858a07156a2aec5568c291ae23cfc8dd8b61196e37ec27d88b511723f9c7c7485f8f7e0b4488d8a91151e217c54b511ba2360b461e685c10f721d5c89482d106f6454c02f91558eaa4a4a8a9d18b055632e2899c50b19a21824305899900f24bfa88dd11b0f8a1efc3375129879a17043dc8757231632e413892baa23716443e287bf22160f3455a8abb232246d43b389351276240c4908b1d15ea087c88d918b01361014637511b956a2aec37b8607235e37d2885ca89150643b663a8a849a8f351c21850b5a43e483a012ca7d14b205f40128ec29b6f3ee46db436185fe0e1c1b04fcb821a3f2a12dc34b04b542760d781ab19fe2dd2095c00d0255351e00b909c92732e2c5f891eb0a410a06250875512721a7c6a380130501242e37e890aa12b0c14724509183da3272144c305068604143ed8999105a054c14449998ffa32643ec8999020a3de276bca59077e3b5a83ec29f0505)) (q (ReplayFast.packedGroup 6 0x6441a140ada14a250a01cca8b06de2aba01ac591017e170401a8039011602343878289035900e601c85c1024a0abc2c880cb0b2a02b43238a5114ca0c1455f80b10eae1d545438a950a16427c4398ad1129e28ec7138aab0bfe432a065c039024a170401a82af152a164454387b10f6a1c4438291c9079e165453280b10c8e2afc52880cb23a904962c88039150e17043e287bf15722afc0568a65071a04943aa87570ec235bc05891d50c8e142c5288305213e21cc4a78e27155617fc35a8fa8824b00e43df8abf015a299418281250416427c07b8873198904963e280390f7e02b455f91d50b8202c409291c914ca16445438035152a191c52880cb0f72427c83f81a710e6331c4a78a23152a1efc55f85ef178a04ec4a580c31182334a065c18d071a2ae437a82811556246c0654281a1ea096e3088f9481972ae450189cb131e2aac35a80ca824b00e43df80ad14ca0c1455f85910f8a2ae401a85c101121c443dc909f17f20b34439888b114e3fc451d80b1024a082c07b8cc4824b29945438a950c8e331c5288a23129e096c3778215007e01248138b5d14ed02b601c80351dba306201cc0350b8200e4056808d0e1e0a2414087b0815b00d401c80ad05de170409280b11bea1c143d8875523161b3c5d7874285df170401a80390b22165409280b1015a0abc2be8abb1512281c4e78a67152e0dcc382850b060a1ec43db876b0eaa480c49d89332366115458e8ae5185a2ab46638cc51ff217fc512810704622d846fb8ebf175104962ca85c1024a1c143d887550432462a056c03500720abc05642d1842e18fa157c5c10ec22e8c42b812b035e06ac16840ad8b2a0abc2c8857d01590b465f78b750b1e156c77442af8e3a16540924039806a00e414485c1011a022c38781ad85020f440d6428989421c3c2e08b3d2316163c970919e82930044318410f85ce0a5c39340398f7e1f1401a8125007237d455d40398afa16443e287bf024a02b410580f7051200e41828fa1198900e62c887c50f7e04942be80ad041603dc14491c50ec225bc4f18769126a24ec499893f17da2edc58e8ae50fda00e417d82fd060e31bc08e810f068e42ac114912317aa307460d410f8e9e0ef419c87d31d8d00e62e08b93094603dc3b08343068a0ef410f82291d8e28ac388868f0d26431c0a4810d021e284c01c90150bde388c90a8a408513299c120c769060a2bfa105c761218502b633c820b238a02b41828240815b1da449f87ed12662b9449a887f05120e341df839319fa3314960836306ca074c056868a85134714120c96f135a278c0898a5a84172a5c5448a071326273c533850b0ece0efc1828935127624cc49f8b8b10fe248458e8ae5185a1fb48018ff9068608c41178107020a2ec47808ebf185627948dd82890966026a092c5911dba3f4c8629067235a00447b7800d112e221c0168019007a2dd488e81139c6216e201ac5c1024a090416882ef15721c2c3db919905a21704120812505de2ae438587b7077a16445438bcf1ade142c3aa850101162acc01a918b08ce0abc11b8a3b224a19d4114811306e20bf4528838f04164bac496438f80de4a24786902d237e24b21b8c92725d90abe09282d105de2ae41208bcf0e1614048c58467155616543cb806b156616445438d6f0a161d843ab8607011600d417887490e8e19ac22882ad055e409c3378f8905fa2942177c24105a2022c2e082ef174623cc40342ef8b2204945438a950a162acc2ca8abf0d4a181c3d08125131e16445438ab30b2a2afc54a8371060e0c241ad89cb0bae16540928ab3157e0d6c54a8a031396263c1c742d185de30a40928ab30f7e2afc3e28ab90482022c2e08db702ca0b44219922911ee34ba177c1250f8a2ae455986f70f7e2afc35282ef11ea28ea177c125131e16445438ab304821f1455c87bf157e2a541b882fd14a20c14532830706120bec37b86a50992272c2be84971296253447688f9120e352c3a2826509762aac10a82ef0cdf16446bb916e8baf1a9437b894d120e1d14490894b11f246ec7ed80611e4112ee70691bb1c963fca24bc125131e280c2c88a8715661f1455c87bf157e2a541b88305060e0c244e5838f9baa31bc08e839b1932214457984410dee1a9469788f711f2240c48f87451686495a1b8c6070a160a9635290808483049401a85c123920904152909d17450a9609280352392090424b8a65060a16542c88a87152a142c55986071026252c5e28abe848300d409291c90b821f14120876119ae30a2120c12515661efc55f87c515721a942c88a87152a142c1208a6506e23fb2120c035024a47241e781630f7e2afc2c887c515722acc54385c111f6351a092c5c1071e049415282411f72201a152c38f006a1704120876117464274095424184820494152885e8893284c9258a40854b0904092838f006a40742c885c10f1a21c42be8ed708921ed428585c101621dac49a8bb724a622e4493878f0a0e0c14350874b14be4554152918a889316443c6857d1dae112437a83bd0a161dac49a893b126624fc5c58bb7163a2b9461687ed17a23cdc96a8cff0c0e19bc49344498b8202c43d887b70eaa3f341e8858f1b12165c25d92ca824b0e3c01a85c1092e04943b08ba31332201a092c449071e00d424b83bb048204945588e31156216445418a9113f6) (ReplayFast.packedGroup 6 0x1f0c3ae8897110e08a439780ff020a041c4738c3b1db6384c7f083bd078a1ecc3da86f50b66360c5d8860b03de11426c1cd830cad384e597911d020e08a4007800d0022114c00c803513ea1f0c44b8887005a21dc43c884b163a20bc1218b5b03f641d42f58923087a32fc3048d888e5f08a4007800d0022114c00c8b2f223a0ba401a89f50a261f0c3ae8897110e1cbc417853f0a7a16cc2db8d0710ee21d4490888d0d5e1ec41de86f507ca1cac0db8f449a0f0d141a38309060e4942397c229109a21e41218345068e073c3a78309078a1cba597c55d001e00340088e1288a7003c008800d007a00dc22988a11245168676784c58b421d341ee4453a24e114c26290750cb615a46bc44c5806a27d4006800f0022114c3ae91db223a10f428987c10c3a17fc26288db0b864c644738edb11ab1f7c17e8946898b0034007801108a61d748ed911d087a00d44fa8513006e08ec2d08cbf11ce23dc3d684bd912a0bf476d44538022003c0068887005a24c425e88e30826131433480bf1d9e17fc4fa850d224e114c3ce8b910a42338c35586bf039e22f418483bb16a2220c6198cbf0b6610ec21b8e4d0b01114e8938011001e003425e88e3098a17fc3348ecf1262104c497832b223a10f42cc88d7109e114c76d44c58f9a003c008800d126212f44718413098a02fc4fa850d0bfe449c98c8edb05fa1042262c011001e003426280bf11a913160078011001a3b3c262892f10ba235c5978b3f9a3e3b6a597c3050022003c00684bd11c637ec49844c5801e004400689310a1a12f44718ecf0826148446188c7162621bc2628edb03f60e647c544c59186311c45e8b510022003c00684bd11c63b3c49884131976239c11489571d221bd42799124897b003c008800d08ae00dc32d8b3f1db63a2c76784bd24ca0eec30387cd1976239c2d0911d0ebe2cba25ec00f0022003459f8edb0cb600dc745842b097a131403787cd26692cfe0078011001a24c405f89f50a1a196c59f892f0f8e1b6c68382fd0ea6104443784050c8a07b4882879e9a0f1b6c00885fd18be18f259fc00f0022003449880bf13ea143432d8399231217f43038b3f077607b49328d2d080a3cd22c4c22905fa03fc2c48d0713f122862b988a09c271d7c7144e119a8221ca4cfc4bb133d228633388a09bf70e1c7604dc9877a3f82074c0e9038a04e26dbd1cf077536ae035827921b5367e3aa8d9d8daa42ca306c5150c1a22526c4c1051646195c32a86fd1d1935de5ae8f1d1545351e7fc830514cd346e3af8d1a99ff437471f4cfda076022c2708cd78bf633160c281c6994b1d7c2b986610a0e1f346528dc9011a407c89284ed0905319e06180eb0a462a2a62ac48b0dfe1a0a33ac05f0316185c33a4c2980be062c30b86430ceb130c1fc92ab00e119be211805f0c850c764f98035141500065db8b8b0a1a1e4c3c78521053205d42598c990fc2017440d889f121e30a400080d7063a19bc33a889480030004054904c98532e2c28685210966224c20984070d8619bc06b80a9014e225433f916c8cdf2e2c29084b31d8a19bc5794c218002029c8b68f69183713542484c199abe30843f48e29084604ea605c26906c52fe61c58eb688a70c3c3e383a90f3e2fac90f817f08a52f3e758803516792ebe1c0837b03561f5a5d1c3bd06f63ec259ecb3d0a1629f25c9ce45243a0d1a5c6ce2115852e1654d8aa30d562a725bacdff15192d7653c8413155905f60be8346967b142c6d54b2f8f9a367a57fc5c90aba152a4dac669171126662758c150116433a4a7c22908761bec32b492d94aa3eb456141b18aae06c405a4167862a059a48dc7c9123506c60d884eb8aae1d7c275491b8aae1d7c2cf8e810f0e170c331834d016a06c4275cf6d17cd06c6275808b0362305488844eb822200542d6842c816b1d7c29880ef016a00545f384eb0a991b362b886cc91f73ecc55247fb8d6e1fea47aca8b0a1a02fc55248f397c22a2c3b48ac108ae00e405f8aa510e3143443848b98db23652438c8c10a411f4e47c839910d234b40f687d3144e115c505899710be2a643af839910d2289c7ba866304760bf419180c31a5a21d450589d3132e15a42c88aa507fe4334298847717ce31f41438c1501ee25143e884c9193627e449283c70a322b6242fc8f9119a21d44d047d38cc61ce49978755153218fc07a8abd1c0e433436a8ab68f4321a49258a8a8ddf10dc21d8ad68d9f2d2c39389ed051e08f489146938f921a3e3cf83ab1b2919d6605860d0d8519be7c283010d86183e30788948c8f3dc402f8b848c6301c45e08d9c8bdf2ae457a8ab28a1714342858a8c8baf1d9c55f45c1929623048a445b9802a045a271c4e309de17ea2c7c0a902ea2bb225dc6610ada439a250c0ed069e15c40c28140892f29ec5138a3f0ebe3f5c54c84678e9a1682228c229165e320a1f9c50d15490e3e3e4836f8f3e04ae2d48b4e821b152c086812a85df02fc1a68a55018a2a2c17e8351144e2a94286849b15860e6463d8c6710ca24943af8b8906a20bbc808913085df295417e8a8b144e034c3e48ac30732403a157c66d069a0fca144c6110da20a2427687191dd245d2144c6111dd21a5a140c7570b8e26d2105cb8120c611da0d6c399171904ee3088fbb0c86085c10790c9024b12e403840cb8092199416540b18326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4436487050d321a5c25284b522950aa60eb9067006a236c1c2803703de0044007800d07323b6c21889151a46085c87c8fc683af00dc76781ef23920044007800d0ede24ec4998b1d15ca2b4446b87bf1cd60eec8e790fd029106565c58ea5112900de0f791c90ed600dc0078011001a06544988b2f224d00de4998ae5006e1bc47f08c9b185a24d45db91270022003c00682fd03ae41d40ca8931006a27d444b888716b62c8c63e8e79125e0eec3df8e6a806f003c008800d032a24c43f7800f002200340eb90751db608540ca8931224e07bc8e48897110e3dbc3c68767127624cc58e8ae5185a00dc32f8665003248ec49189151f3e239c4d0803b977e447201bc93f0fda24cc57281d720ea3b6c10a800f002200340ca89310de2449c44b8037110e3dbc01d825f04ba0d2c16f88e707ca06ec5df911d01fe1684118834683af075c83381ef23921d9c49a8bb70f1e1bc40f791c903ae419c3b39127006a27d4960800d001e004464b893f0fda24cc572893b163a24d411d8897110e00b435f807f0d561ad43fe8c9905520c1c7f442a98bfe244441f889303fe3a14031889506122bcc1f583ed0caa193c2c0823109ba1c0a115c2a905e9075e0078011001a06542d28930832b0044006800f032a235c1829127006a27d40f791c9007a14343788897110e00b43b5893512662e2c5db8893112a2b942908e9d0b0616042fe83f11c8a121c25581d70bfe181c72e907507760a1c36890c8832b07bc8e4803d224e00d44fa850d04760044007800d110e00b41ad819505fa0c241838c7f0ed6030c49a893d17162edc4498be90a4208ac2c1858111c605bc1f684131fce1f6c579882b10361fc40a880d7008e06ec0cb8126832b00440ca89151db607bc8e4803d224e00d44fa850d001e003463f876b018624d44998b8b176e30b4290822b11c6104c491840b125e0ea48eb88e719b620a2205c50d1fbd08ae00889151db608546729307066906560f791c9032a325c83341958f1a449c1ad81ef239200f401a89f50a1a1bc4008800f001a225c443802d164a3a5c3b58935127e2c2c44988950fda16041f8860b139a12ac3948ff4807b003c008800d0cfe24bc893803513ea14340f791c90de2225c4438c7f0ed624d44998b8b15ca148401e88d707a228341828e45033a029444a83f115b216d4887911c807b07bc8e4876b127e1fb44998ae5126a2fc4893803513ea143463f800f0022003433f892f0de20d6c20583e307c205c40ca803d052a0b9c6968b3f029100f6893803513ea14345c5852111261bc4008800f001a225c443802d007a08ac64c87fd104e20148048dd307da3f9a01ed127006a27d42868011001e003444b88870b6a135488e9009105a00f43f0840f1245102e1ad800f0022003433f892f0816449c01a89f50a1a07bc8e48c7f02ea1dac49a8b8b0a4224cc572867f0de20044007800d112e221c0168729081e08ac49185b5105300f488e440b850e3652115c50d17161484449840b0956161480480a7033220ac41487d915aa3f9c11583408e5331fc0ba876b126a2e2c290893315ca225c443802d0746326417e8fe11d4e22540eb83f115e519fe893803513ea14340f791c90022003c0068897110e00b43b3893517162edc44983270a4204745e2878f0f260a642598c990ffa209c457900907da13547f384910cfe2252378d127006a27d40f791c90022003c0068897110e00b41de872920ce1d9c49a8b8b176e224c37889310a1a1e4c08e8c9725b61e3c290838507363b6c2598bd719320f141e38143100a3da426a916c8de3449c3788b2fa23a3dbc5df4729a24e1bc488e83bd221d1bc61de9127006a0044007800d165e24bc39486f11db6003465e8bd28e530f141e38728917322e43474729a24e0044007800d05fa07bc8e4803513ea144c44b8887005a1dac49a8933112a2b9461686090c162d6c56a87d5020a1ca2592c1ef164a4722597c6f1077a0f141e38b2e88630044007800d1db62454218816900d60e9c6e54b2f83de47248938767126630b449a8893176e00d44fa8513001e00440068897110e00b45ad880518fa3b6c46d838507360e745eb8c99028612b62c284ad0f1d236e0f78bbd239116866168ae5162203fc3a88309060e2ec429f403d801e0044006803d1ede156c81985488907141c33584828a872d6c2898c89087a32cc2db8d8888a73624304932088a32fd465941efa24e2cbc88e8011001e003401a875d0f8627d40f785690aee15cc49888e708a20c6c17e81ad125e318c2d0800f0022003449880d312462cbc88e851308a6006421e906f07761cbc47184130bfe150c6958c8c8e5f198c36886931bd916864918b2f223a144c007800d0022114c00c8c4b087a41bc1dd861116ca1b443ad8ee50d3911460f78573124615dc473800f002200342b48931165e447401a89f50a263b6c2d08b2f223a03fc007800d0022114c00c8037265a238c2ff843d08261f7c78488cb119e2fb458e8e0d0e3e307a0f7c7c30eba0044007800d03de236c2288edb069a1e1a228c75d0022003c00680371ede0c6c22888e706a2170c8cb4451965e447401a89f50a261d74008800f001a1e0c331866d11c6248c07f85ff087a14fc46788d3163a219c60f8d27193507be007800d0022114c00c8b2f223a0ba401a89f50a26) (q (ReplayFast.packedGroup 6 0xd7451f84d119d50046446894b2156047400845cf861e0e022a2c3051a090f5e18282fd14ce0e9c52943bb85fa23ea179c69909d21a720d9c1b30ebe0c3c046827d25e60dec16d8f7d05e60cd41988eef0eb60eec10d89310c2e155c0378e43017e12921ddc08d061e3bbc3ad854d043624c430b854500de129472142f3861e4bcc13e837b1efa0f3404480b702f6394417985bd17cd06ce18781b3065e0cc4442837b070206ac2e7800e83671d7c1878d11110a09fc19a875b0c2e020c8bc80b706fa0f5c00781b30776021a1ebc75f01161dfc1eb4d118ebe0dec1c08bbb03563df4007877f8bb241b43bf854a8b9f1d7c05b817b1ca205a42ab85cf21a1337e5ea8bfb19e132f6815832d098614c264fc571069e03ac09e4c8d8b4e2a2a640c66d1902318c52a4c818cda0d343e485730f15318e3e4857323cd1b3e8ce86b90d9d312e09584bc97eb2aa45388a1d154e10f41468e0697770e041bd81ab07ad24e65c58bbb1272334a5f5cd2f153924e63508d3b12712eee5f68b8b19012eb66ac879e973f0f3c1e6800e97071c4442b4b678f3a317259fce0715792cbe5218f23148d2c9651f8ad114d1019628683270a423cb406880c700c92b2e13f92f69403182473b49f583d60dec10f8dc8938b109c698499f885a2b2c04149698c7e18f410b842900e1178662c85e108f924c6156821a925f1e3c561462b8c56260a376cb9f064d056e3ab832e810f06cc6c840859ab2056c37640838106021c042800e924728645188a6d14fa25a454749159a2228e2489c30514b5239e18287250e4e13dc6e99157200e2b52471c7c50b8e1eda46dc30706121f642468580890715d4024848291af4b7460a489781ee2efa443c50d2101074e49d8b1d126a240c57a86f703a62cea065c34b019521b601a82d3234e1a7c36990bc90af176c2ec800e81df108c0774853806200cc4fc48298eae1e1a15fc8530faa053c15f47ef8cca301a394c5131b191bc600786d78b9641aa361c67f221e171c42b9199251a439233fc68f0be716ac5e045d58cc2267c21384bb0b16407c2f984848b431f0c8f345618c221b44277c63d098630f223fca751442374451c437786ee1f2425e838505fa31ec4368b9708fe219226ac55d093511fe28e82fd017e11fc0698c9e88ff395453743778f9212f41c282fd18f6219457287c90ae622e41bb866d0f0611fc3c5437782320c6c1a987870eba1d7c7d88376897b16ac6f244b59e5628ca23fc7c90eba16ac6ca8de5075e17d2200c69b15fa1d1c2008501094910c634c869b0b52185c252440b951e422c52f43eba3321ecc27787b485eb1f2417a43bb8a96158423f42f587760bd41e4c59b017d0eee1d4879f098e00dc187801306de37940388f97016e43ba1b7c06b03122eb217ac3a90f3e131c01b830f21f60a8c6cb8071216a06240ee8bac85530c3c1d4834f20320cbc19880bf01ce037c0a4829f00e20aa4263879e85530c3c1d4834f0662039c80c80bf01be052419781dd053e1eec179808905061b5c154861700e2022c3e384991a310bce187816925e60f5c5eb42a9810e021404181ee82930c3c1d4814883af01245004149a20e36f201bc30f07521e7c5b28bc10dce05fc90f820f1f8d00b652b8a6d1c36285200cc5c710ad00466378af6801f449c006cf6f006a27d40f791c90022003c006876d126a0064289911d0a1a2efc498401983de47245b38011001e003400c88e30bfe0524833889517da00dc7678887005a212c58e81d719be2dc45ea85ff0452320c184830713222ff426d83eb12261c0a0ebc011001e00340f7801911c617fc01a89f50292419c44a82fd1db60bec5f680371d9e3b645db8b8b112e221c01681ed03e2075c49883051906235c37a82f51a460e141d2902b0f220bcc35092e30ba9075e193926f0a421034311858f0f290526008800f001a006447185ff097a2fb40f791c90022003c006801911c600dc767876d127624840eb86a117762d2c1dd81ed124e0bec73d8149243e2faa0ebc1ef23921db44998ae503ae0aa219fc7bf06dd0aa60f791c9006e3b3c0068011001e2b4446b83a9061e339469180c318fe24c20ebc00f003200dc10d83af170500ee36886111df100660eb800f0022003401d892f03de472401b8ecf0ece24ec58e87bf10ba22e46db801883af0044006800f11ae07bc8e4803724c63b3a01dc1ef2392003c008800d0ece24d45db92db001e0044006803b126200d44fa81ef239200dc7678767126a2edc3c98b8b064e05d43c78299110e225c2868b0b096620044868c99115e209c3fe889b12762c74449861d005a0d6c80483ed1fce106449386c3129e124201dc1d720ce00ec15482f5807600dc0f7801111b60e1417a839903da3b6c48a8d2285eb00dc767822903de47243b3893b1096090c17487c5029100ee008800d001e235c0f791c90ece00d44fa80371d9e225c443802d1ede00ec4998ae5045239141e483cb060a30b45ad8d9913890aa60f791c90ece24cc572893b163a00d44fa80371d9e0044007800d112e221c016822905520bd400c8b2f0a260ae437a86fd08160ef457483470e9e0c1c184920d26410ae64998ae5045224ec58e86510e9e0d141a0819b0c12195c1118c2d10960cfc07f810517622bcc79982b888170aa43d983f19b3e433217ac611006a) (ReplayFast.packedGroup 6 0x262c3fe8e830fea2d2c0228d8e85cb32ac62882e485532aec22b81190552293c3e48dd108fe2af46f68aa91caa2eca154c5330f9211d455485ff0552298c1a785791ba220a474a88730c8e11a22d7d01b0b5e379272ac3c90d2622e454f86a11562144c3008e4c8b1b0bf40fd89250b19393617e8fb49a730e6417e8d389c970d3c2b285f71a69303e60783209c3f155c2e980b50ebe155c4da4dfb8b2202fa69bcadd073234da6d1cabd155e00e48b14ac9869a2b22693c3cf001d30fe90c89c08dc305ec5278a3915620bf449382290c0e21cc47b8abd161e19443dd8d26893705ec05f86e11b9e37ec4e18a37153a261c17482290f92126c3c3867306a619fc08c8da314c2413c440888d070e34241ef8545029e052c0a6860b0c121f5461f4dfb8dc2373c0bd82890dee181c4c4906f0ea620444b389db145a10dc21d886710b62c4c58e8f3f0ca24a444ea8a2b1be71f2433f4dcf9452262452646e182f61d3c17e89b71fba293491088f717da1f2433f86e09b4721d440986071c3a298216bc2d7046d34663c1803b0ce5331654f8a21149e3e0453141c7838e32b666284e29927071c617c1a721c92d3e5278cad145249845254b079d7a2c1c40f4b3395862a2c513925d129623046498a54838f439472181c6965f1e0c8098786900f17643858806909b0e6482d477b8e1e1c44007471b9e7e29ba370ca4f1c96292a144ca85145e262454141e7972e213209dc32b0276079c3e4803a83cf133c3af817b000e1eec3bd8289183a151c2a683131ffd04ee368875f02f6155c7358c1d0f76079c05a8be305ea04ea0f3c611084613ac05e8ea903ce044434e8699011237ca267c75f09a90cae3af866309a90a76245910083630bfc40a417b8dc21c6c42e8d1f065606c4267866902f60a744db85b3166630cc37a8e631b1a318238dc1b1099e199c38d47c7877e151238dc66902f6217468f8c3c8dc3347c0d884cf0cd205ec42e8c6483630f240d88b3d06560fca2d6ca9b0a1a2a0229aca330a1a28ba0d8cb4f0792133c3338669009e05ec3e381b10ae216b459787ad0a260a7454d8a33149214d438d45ad8ae2133c0bd87c70ebe346c3c3829d0b662f9c2a3812d0a6216b47a641b18f8e133c333817b0cd22d3c1e4850f165e1b840d84b2f951e29b45188a5b15a2248c3708a468a1f1d443a6851314de28cc2878a1a92732a642898aa4853b05ec14e832b12722aba200c2a1054e100249cc939099e19a414e832b0cce05ec5928b4f0072486a49cc29d065629542678667053a0cac53d832b099e19a451f892390ee2c74425887317da17fc1148cbf03f6456c22d8b70853b169426783c90cce19a40bd8b3d053a29f45408a6b145e481c114843d2042233a14ec7c7099e199c1e48b3d12460464334817b053a26c44b98a71148629b451689e705fa213c2ff8bc3082a07ec6558e97064a24e406688471a310a7626786670cd205ec5978983137e27dc52580f1146a2a3c98b843d1196233c4698c2f17162fc46238b1d10ce035479e8cab1c3e0a72597c4cf0cce0f2459e86690826452445e8c2d19122cbc4278a3098cb29545578a691c9e28fa630ca8f14b6291c7278a30987b29c45218a571c9e28b2491c4cf0cd2199c0bd85a5167a2174016840b136e248c61e8a11142e284c6fd8a0e987b26dc20585ff0a1e39fc5154b4f8f8e43f24bcca8f0816144c54d49239246291a060c0c10105147e4bc8c8d0a3d1b8e2248a58899f133c37186cb02f631823c2ca570f3a296239aca6905fe29521f9c3f3151517b61a68330899f16a4267875d0f8e1e7c0c58071169e0a9c39a874a89df26dc5878dce899f1f1c3cf818b0f0616a403882a7099d05ee3e3865b0db605ec27787550f0a1e7c0c582a700e2130c25f8da304964cd2277c6db0cb61f1c277417b8db6196c3e3874b02f61b6c32d87c70e961d542f6878282f7319461e4149861e0ea46728381016e05ec0a44e4b94863cfc5224e43830a4392717c65d258d38a651b86ab1469389e305889503aa1952711c34b23a12eb683487b087630ec45d64e13897a017c1c74e0b84d63972361c7bb0ebe13542ae86610d8534ae3e48276807700ec6954ded8eba1eec74f4dd38aba0eda6ddc55d1b7518c600b86151c1511d63308bb50eaa1d5c3738631076211d26e5c7c9071e17cc1d88bc099ab198c66a4dc986220c4c0414037825600da6dbc03f08f900de3df85f2800f00dc3688b65000e062c09d45f38be61e7a071c0e301051b9e37382d0991b172c6464d99877a37c26c8c7550eae4a5a6acc6bb1cb934ee3af87e888eb0d3c88942cb8cc60b2c702864108ea0132695c6110da22d940c58071055630a4789403b8972130c01d46318cc218c2646c5cd001d0c5e18b80828e7315a43e691e68b37166c2e8c6d52199166e2e8831b191a2b0c2cd8738991b184431f81ed12fa29a23e9c7cd13ba2af22e8c6110a3a174431e863f0852084c64680708ba315b453d8a690c3a19e435085d10d922b0c55e8ee30fa6252a2b6c56d0de51f4e3e98ac28e73184431e863f1a16256479d84e90d3103be18d85f5155e1c2418d85f5155e1ce47778c1d062e020c2b480ee8e1318447778c1d1ce20c5c21180828e0f1c1c384800e9a331ff47598fd49a23159c2ad8bce9a0b3d6c3c7477f8df64b4c392435d8e3a))) (q (ReplayFast.packedGroup 6 0x1fb449d884b140e273c4c98fbb02d62b540488af707c20a544ee8111822228f2207c50d081e2c2a088c3850ec224cc57286d10daa1b4c3088539162e0f3497381111c82020c1898209159609fc38a89f5066a294a29cc93315ca24ec58e8a671a8e283432686492641114e28684af161507163688a970b82071451290f51546144c3648abb1f761a842eb8935127624cc5c5892115ca30b45ad8cdb01fe16dc29f8a2501fe281c4e7899302d6169c6838a890c9a41420e2c6d121ea2a8c2e08abf0d921b547dd81c502d61a848668abb152e1d9c4998c2d16b62b9449d8b1d124224d45c58a890a26281c4e789930f5a414437e88090fea14ec22991150c9a341a229cc2d16b6144c29c84528a771d9c4998c2d15ca24ec4258a8902322a5c50389931d363c8c5d4853b01ee01142ba84331bf233b451e80491ee604e4202927e8f5b16dc97d45c1a1ea1b443508611059614ac2e887ad10422b0c3318a55105207b432084050b822a2a414d2bd15b9208635086c90da23eec0b590f5059614ac2e886790f5a2cf433183b70c5e18dc2b98577077a26dc90b922d0f22252c4a28951118220844348875102621f43f6880f0dc63b0c1b2836325aa0f8c1f08cc503b6063c17182e704de216441c8801037e3cb463d8a428f5b14ac3318dd30aba17441778dba862f0c4c60e40ef81de0c5a2b6c6630ad91e6e1298a208e7f030c193452b8da243d429582cb1f761b2435085a708e72af439f847315851cfe56189d3132e282c52a8a3f07e62a2c17e873d078e00a41e29081019a1bec74741e78a42079c12145c18b822b720f7c75d10ae49340f7473792a2030c3f68f17036e0f9a370cc8914dd1a7e29e8c8901fe2852295cfbb0b4e18dc31787c30eba43d47dd86d30d9218441f5852b038a15dc74f804f1c86171c64685cd0f5e0624169869f027216e4252452b859618dc4db87c30eba3eec0b586d10d921a84808855d0e6d0b2e7dd86d10d921a84308852b0eba18e417d830f0596087414085a70eba1f0c1f5816b179e1cdc1db86611c8616cc37046f18c762a4a370c02d0de21b844a54737979e1d743e185730de2252c4a688c110ea233449092251d2a499c79b9041087a322429f85b313ca06743d886f520a11bc63c789fc8dc321d446686d79912489231dca97188a296a31cc52b0eba307231bc75d0f8618bc1e783cd0de118be3e1875d0d5e1ecc3888c8c8b37357c70780828a5718442cd830f252e1b4c295804b205643d436a8fbb0da21a8469d85a7167a18bc1de8ba317ae09f438a8155001e3c3431d86371fae18d62b984ff090918be5618a3f144e2a6407f82291c220d1a2cdc59b0da21b24308926b05970d3410a82cb0aee38122d7c7d3144d166e6c886d10d9249aa071cb0901c60cc218bc59b14a90c4e18a831685531db4130c93b12660ae458e8ae5185a43ac65f81070e9a1d3c39d8c2b1bb22022129c577157a0aa41298a85017e2a7c28682610eba1eec7ae8c3b1a321b82154c2a9076e2af2154c253017e2a7c5428abb0a1a098453a811913fe271c4c58313152616bc15485c38e9e10f428688cb11ee41822d7c253150a098453a8313152610f455e80bf153e2aec28689ff138e262c6718aa90cc628e410e87c3149e0e6475780d50b5e21cc47b8a3904523f8432b83bd0dea37c22d7c3990a1a2e2c5f8889514023cb4655860b1fe9168617e8ce286272af43ae87c30b8e35848318b8085532e2c000852284a7094c1548a9e84a7094c52785710626168455e4313957a0c4c250c35116910c4e55e831304c219cc31a86390c5e1f0c189875d0b8628e42be8253149e0bf42b8826114ea43342508ab10b5e30543238a930d9b171c2a34647887a144c39b45af8b961d741f588910f69128636b8f3b2106323400781c321c9107e2898b00862715c429880c30b4a2aec39f82538ae203ac2988261022e0c4c075834f0ae2101420f8757062220a45c480830986094c19b83850f3619d455d8ab11156381455442538422094c2508070883f03ac1a78f9f1ee22b241088083083e062c03843138ae2004c00a83130d9a4b7c10a84c3133d045e075834f0ae2013c2508d35193e06942d78647022e1eb418984291ee23aec19946479c96346a2d7cc9f069e15c469a81a50d9a44dc08b457981861cf223fc2fd0bfe39f2172c22922b50aa601a8abc84c309846e887c31579098651c857915520aa423f83c5078e0ef455e8035153e0b943ae82291a72293c1a7830f04c22a1428685af0f260e1498e832e8b5f17fc1de8035153e27fc4e3898b1296251447c88131106255c5fe86f509b61ee43f188090b66246446d87028af32af42bc85ae88ff0aa455e8a39045215e423f8a4f07323f844398bf11a5a07ec55485af8cc20eda23fc21d157909861a7830f176a1e347b880eb070a40ac4d98333098e12e40f6902f04c111d60448bba88d3160c2c0816f07da2bb2172cabd0af208741db866117650aa655d82a915260b9452787c91a350b9655d87c915760aa4549933114720c6c3af857902321e1c74f8aa917660bf411485ff03f6213c1e48405153e0b94370850d150a34a404788f7025a2ff42198c4e85cb0bf411482e5109e101455d81fb0bfe115c33c85af150a1054234816b1d2e03546f2886b16a6440c4258433097e36dc8ad446993fe) (q (ReplayFast.packedGroup 6 0x29a4515858d0e62296c371910d098a295a398c7c30eba171c5df906322211b8e51582290b1a29a42ed85a514ce15a41db87c314c619cc83d86e308da18bc1de8e111725176e2c68a6914be28ac10e8a411a721694533458d94d229642c68a670bb61d7452f85ff13c626b42b987c30f0625d43368a6320f61cc45158c790dc60ba44a58951082a103431788ed10ea1fb41de8b4b02e62c3c18481f88dc7298437b8a5f0d46114c515458d94b202fc52e8a5f0a1a176c3dd875d0bfe15cc0428783097a19b41c28a2b0b1a04ac52045db817e297452f8a570bb61e1453388e50f762964209850d0f3a148435088c70f3e21bc1c2838f0dc51e1652c850d14be41ec3c248e58bb61f963ae87c31381176e52f80bf14ba29640bd8a670f82295c209875d0a1a1e7429086a10d5622f45308c2d110630cc38285b30f66160498984872182176a250c4a114d117ae3a7864b0689126e18d8a6314ce29a41cc8adf140a252c515886909361d743e18dd10b3e1b8a24dc61d14ce41ec5318adf129623b4706840514d21d7418d896f13c6295c3f28a590f8615a44e08a13016a217c52d448f83ea23947c241d38a0e23c2042c08514ca2984247849b14b617ac01a8a5d0a26115c0e98037133f26dc7b541d394c2298c37b8a5f0d4629945bc87691f3224d449d81d3095e240c49080e516761c9c27d8ae1168517ae2f58a6491e319ac6d245eb9a3e29042d28ecd14b1126e24787bf0b8e443c00c855b0936141c1e881a718ad126e3df910f00321d842e387b123321c5a247c5a5010a29945308a59091e347c01b8a630ece2c9c7fd448f9482296401a8a5d14c2181c0b2c2fd201502163df808514be00dc52085eb14ae00d452e816514b6144c0bd8a630eba29842d28a59091e284c64a91cb1179123e0bd8a63238215dc24d408582f6298c3ae803514ba298430080851afe16cc2e38a5b0a2616941ff8a59091e19b451586f71312320c4db88fd043a20bc8f0448f8c3a295c7fd8413136623c2042c9af0dea2984300861d02f61d743df84c70b4a017c52c899f1482087404283eb069a28ac38b9069091e320c00c86af122623f490e85b3105e3a6a4d9cb9719c126be1c78a41133f1efc2d2817b0eba0bf41f5848f806a297452c850d14c62984351861d0eba1c5c834898900321abc515848f0cda0ffa218c4bd006a36542d582a10862436c3aa912c880300d436587050b5636542d484010979258e2e38d6080f314342c185811842054403c84908bb717642ed90c692af084c6ca48e781a231fa000cb8b00020c9a472c74d0ea23a2246dcc8d0f6906b66e98a5b02f6299c3ae8d7912ea15a42bb8a5714b2284c0d69319098a28aa0d6ca41136e06b2455cfbb12d122467718f59217521b62aa90be909f1bdc3a24839860a1f643ea880922ae302a414c0dd08311dfe22c85208eeb1eec6f8473ba566424a234c01f08d11c560838d8881b70bfc06d46cf80b61b3a369c17b1a311b0e28a89628baf19e459b45d18bfe4c522c7c0d1160d14ee3a7873a8a7317fc3bf44ab803e163a229c5ff1e8d0f4e6e483d282cb05ec36140e58c0e3152041c0e5010505660ac808282bf057c04140e181c2020a06fc0df010503ce0b28082817302e404140bd817a020a05bc0b70105028e0518082802b00540794169802a05a2009c01302d1071660087928253034c3ba41118c221d8443687b8807b1b442e08abf038a174408890f515462a2428686c90a662aec50389cf0d421d9c49d89210252114c2078b0b19d61cb43928a79080a28f417186f515861bec33284cd0b8e12ac29c803d031a1f8c47285ba807b184401e886d1ac114e627f844b08f512ae3b3850d161612ac4f88934899b2b0c3b0853882531b443648abb0b822afc2e88a890ece24ec49081c502221a84561876102521c9c26683bd0a73171c6e244cd8da21b2455d893b12421a8439386fb0dfa24fc3f6893315ca3eec50389cf132605ac1f283e1099a294c1ca89af193513360e287610da243d455185d11512143430887e90a7104a63688abf158604a436887610ece24cc57290f5154614342e38dc5077a1334219864d0a9203dc1a344cd8da21d846e283bd0a7224cc572893b163a24d46a987610c22192444a82fd0fd2294a094c6d10d922aec50389cf13263eec0b5861d0d422afc87a8aa305ce1ff409480910ece24ec490872500ba22ec45989351126143433c853b033213ec58584cd0b0914ee36886c91576281c4e789931f7605ac30e86a1157e43d455182e70ffa04a43b3893b12421c9402e88bb116619e427d8767126a224c2868b0b0b021336203849082531d9c49d89210e4a226c49a88930a1a13dc4f284cb099a2df430586090b0e10643ec80a7189104463688ac30ab61b443648abb157e2a243b3893b124243d45518a07139e264c7dd816b0d4229e420781290b8e0442094c6f50e221c3c3928727001e13dc0c6809082231b4455f90f515461b2455d8a79081e1d843b3893f0fda24f45f4893b1242143450389cf13263eec0b586a10f720ef42af8a2502223e6439384f705ce02440dd83e30a76294c069812923fd14ee4c98a0715ee24cc572893b1242273c350831b11ce0e8a088c6d1144a1b241de893f0fda2aec29d81bb07ca0f8c17481108a771b443648abb0df61bf451283bd127e) (ReplayFast.packedGroup 6 0x335446087ed17ea400c8558fd4818b031466a84708b3f29bc5218a6b1f02285226bca731a3a287a20cca0f1a3a28b21b5c7c31b7e0daa1eac7c30bbe1aba1b5cc8d0d5d03160628b66867b351452742558ae619b41db41818e3a290452a83b70c6e19b47ee8181145106962b48d79221a1f340f78bbf0b8e4b74888844f20020f540d288e30e6617ea111c7cd0b3d07063c681c1171900fe3c6803f0f2e382431188250232199c3508e810cce141c2b9874b0f16095467e41c18f1a00fc3cb8e090f821d743118975104900fe3118e63188225a4704871d0f1a2e3401a8b8512c200fc7148769126a24ec5db889310962c74959833d0382231c2868793178a2c2c63f88950532326402e88271222227c80483ed095610640e782230d56264426b87028383188c41281c10ace1e345c68e090f8a00fc3b48933185a24ec58e884b126a2edc7148961006a2e143b28e6312d22ef463e836b070a1eec18790e311ca2d6c23d891b132207b4691447b8a2616dc07e853c8383258419e8e630f1a1da449d8b1d256624d45c68035170a3104704871d0f0a00040e088c6867b25a4039807500ee246a0e0c769126a2edc0e08c7d0f750706075878d171a38243e28623104a141c01f876912762c744258935176e38a473186a1177a0dac1c2830f066a07b464182290dea090c16f8746807f382431188250cd61e345c68035170a398c35085070f8a36942ea87410e16433400788c70a1a325c3dd803f0ab623943b68c7f19a224d406182fb176e1e4c1b58385079e0dec7018334807f1e345c68e090c46209433587c50a0e369464686a10e821c2c00785d5219a231c01a8b850a1a1bd473185fb036e07040e180710f0a130c3b6848508f624d449d893d007e10cc44a8b1d17d2049c19e865892c30e745de48c38b8a42c2311ce210c461e3406287971cc6230c47289538ece10f449d8933163a30b49908cb2918738243e2878d018a1e5c73189690ec2171c3b7893b163a1ec400c88070dea003c960864f0ca2063421d82311235188e3c688c30c462e3401a8b850a1a154c46342c58caa0b1432748c38f1a239428989c68c471e3406287970ed624d45db836b1c122e343e290e2818b38243c689b311ca1d7c6fd8b85018a188c461850d118e155c4a98b2e91871eec17e8e6310264032311c9b311ca15744d988e50ebe38244da86228d9b41243c946239c521e344d988e50ebe398c7048b8d03de04ec2cc84330d99174e0fc824483df1f046df880703dd15962088521060e0c244618af3188e2582062c9b311ca1d7c7048565018a1eec3e68c3a818b03144d988e50aca115c7318e090ba610142098623118e415470f853110d638a4061884b16a6116c17245d3873203144d988e51cc638245c381fb0ba638a24d9c78d1366271e5c28035171926ce3c6843d1cc6382428987cd136638a465f84c511ee1e145c688950eba0bf414087ba9367144c3c6843d1cc6382407a87850fbe232c5c693191cb61eea4d7c507213526b617e89a99786492a4c2c7c51b5a32343d849698d7e1ac4553495f9cc6204a062c7651c1203d471482290f1a1e5c2bb8aa71c1225a45f8895f069e46f43dd80f10646249c0618b8d018a00d43e08b850b5a144c54791e70a62130c7a686cc92d31e343cb895f11ee21cc7318e0906a20d3c94887bb0dea2abc7f087c11b31257e3c687971c122e343e085770eba1e1a4a9c7c11719183e183860e9237246c55386c12675246e35986ab2671239654886ab151d231e54186ab1501209653986ab14e11eee9948a4a8f0b287c3558a1c8dc732343db45db8bb606a400945dba49e06a40b445d585e2426a250c6df1aad126e3b38bb91bb5124e2d3896888930f1c0dd83e487b7385404142818aee30ea09dc49b0276198460641ad961e1d3c641413b82760f6c1408a5b02761284515857714ae124c05f8a5d093626dc3238a610892298c32d87cd035a29a2224ca41145608a424982e914d21d743e1862f0da60ef4533922d12a50a0609d84a1145615dc2498a59017e2974286849b0ebe15c45318449136e26245348a6105023072224c13b07b70874534413b94ae124c52c80bf14ba143424d896f13c626b4509804d07b61d7c2ae857114c611249968a2b008208a46768847108a2e2c5db8b51239e298409d8a670f260e6c032860b060e2252224c49b0bb640421edca1314ae124c52c804d017e2974286849b14b6487421e84c50a7e28ac46588d3265a2fc44128867148211244ec80d307b626122c5c661180d15c632d8b58892715c453186e31456124c114849b0ad2175452b8117142601042628ced14b621143af8b510b4e473c53085898c223062249ca690f861b8c515857114c608a424d858914c21bdc04284928b13298c1748a411cd6299c9168953077a18ba2b8c6e31456126c32d8a690f8244346bc8e810b16295c2b88a5b14821624509458b8936196c3718a2b1d0212ec52d8a57022e131450944bb8976162a371c49b0cc615a44d445db8f8629a22cfc5690f15163630980828937176c534849b0f8219a40d6449b94d21f0c2ed8a690eba163452f859f1236155c24d8787069a29022cfc58d14d21d742ed859f14ae1284509803514ba296c90e8513087a14fc46788d3163a219c5ca86f50f660ef4588895f069a26da2edc5db1426)))) (q (q (ReplayFast.packedGroup 6 0x3584219854e81e33f6407840c584aa00941db86670276019401a80c485c3292452785131b9d03168d78e63018a06960d28a52818b0b8428980c514650b8613d828f924a23a44a2862715be186a13dce4f1471091e3ae87c3136e07be3d987b1079a32320d2cfdd169d03c654b8a9313762a42062caa3153e26ec54e40658eba0314032836b130a1c2c89f4065a53604ec03280c502f62ab48de8a4b01e200d454d8983137e27dc01287c30eba0edc5978669023228d47b2887310ea2edc5f8887f1402223482a8cab217634240e68e5d029605340a787d50fb21e5441a88550d6206fc13782e107bd03160628aa900ca03c44c189f7004a1f0c3ae81a50c6e2a9c4c48927146a21cc46588f7187e095450e90e314e2268454741a5806a2a6c12380c500ca03c45258983137e27dc3e1875d02764a6c1f58387034a2a9c73485b3175a1ed20d2c13b006a2a6c123888100ca292c94d8d09029e05340a58387111a1f0c3ae80250f0e2aa44c189bf034a182430587d5106a07bc8d483530fd60f7a0f7c62f0f861d741f58025006a30fc12a8c930b66171c4bc41a580ca292c1c381a5155a031407887c30eba249478c8865146a30fc0f74247818a019407882470c6e257a123c87510d206945568065149600943e1875d02760e1c0f78f5d1ec907be03285a504f5069603291bd034a4a6c55481a5027601945258393006a2a6c0788983137e27dc72c81ef0cf2031412286090c16091c434887506460c8488c80a50fa1091e440894b1a12356456e42458726151444a8813124a08c4117888b1102252c4328ca906c62b74191817104de1aec85140c5806a031454d41ef95520e4c4c189bf13ee2a9c0e08e630dee175c44883ef091a122470541a580ca00d454d80f10c6e398c8e1894b102603162d685130e622a3a032c0250f861d743c3834d146a019455680c51552069431b8aa703824ada0d2c065155a00943ae80c515521f0c3c3834d146a3e6c09d40c5818a0ef43e1875d004a1e1c1a68a35043a287401a897514e208a42628a8f03de06942e3813b0b5a30cc1828371154d03163e1875d0f6a1f0c0128c8d00ca2ab431781c10eba1e1c1a687b3238e1bd4731923d155101963e1821d006a169417a85ad018a443c03286ae818b08742d280350b5a0bd43e1803b05b600646bf80658b66102a01dc2f50f861d741f5838f02f632343d88d950db21c5a012c0c5027615742b48bcf0ae615dc01a802514da2a3453e8a1900ca291c7c080d3152e06c462e85df007506c62ff8413173206c2032c55d004a03142bb8a190ad229f401a8a8d0ae629b41ea83bd179e1f0c3ae8913027626e44bd89ef19c6317466a8a31008208a47e8854510e621dc3058b8b10960194122828f048d036e5358a7f1b5e291417f8728804b031409d83d5077a15742b48bcf0ae615dc3e1875d006a0d24012881f10e6232c34f85b300760c1406d8cd5246e3b0c663880f0b3e275c50d85b522ba1824203841081b72f3c20c8937027500ee06283d50ae615a43e1875d02f61ec41f590690e5e001a012c349018a04ec1ea855d0ad22f3c2b985770f861d7401a80db1042184401291a7142a331c64688751866223453a803b19aa1cbc2cf8a78807728b47f88a79000f001c01d40db860a225430384d7189a287a012c43d018a04ec1828b8b069215741ea83bd0ad22f3c2b98577006a208430891a7004a32345e88c3301b604a479b853f0fbe2dd44eb8a0116b61c5447f886722b9036e1ea83490c2220848d38c8d18662e2c2ae8569087a2f3c0628577004a2f4409d830517e20ef42b987c30eba00d446788d3188e2c744338cc713ae268c50d879b14022b4479e8e27141e3354397923714220e4c06d43498aba031409d8569179e15cc2bb834914e2287421e8c4d0fbd0d262ae8569179e031409d85ff060a2254062813b006a1f0c2ae85690aee15cc5e78471060a1a7c2d985ff07aa0ef43ae8873114e23dc7698b611aba25cc5358a6f142a16dc07f881512aa0d245cb844115b2031c19344718bfe11c2311c413087a356c22f871f0c4911c646580c5027615742b48bcf23410b2609485ff060a251a062c6370c46398c06283d5079e0f3400787c30eba32343d8870b0dea0ef42ae8569179e15cc2bb803508e22fd435582f50d261a8466c874b059229aa3a5d0871a662852355ca8914f246bc5ae90848c4703143e1875d07aa0ef42ae8569179e15cc2bb8df3242e33544fe44718aba15cc2b48a6d151a29f45488a9705ea1a4c6f98a470d42317417e8ca6818b0f541e783cd001e1f0c3ae8c8d0f621c2c31b855d0ad22f3c2b98577018a23dc47e8bb7105e04a42388799152111c65db81290f32135a094d241152503161ea83cf079a003c3e1875d191a1ec438586f50c6e0ef42b985770ad215740628a93150a288453a84c51a66356c51c919b19aa2aa2062c5730aba0f541e783cd001e1f0c3ae8c8d0f621c2c31b86f50ad22f3c2bb85d508e229b450c8a910d4a0314094919a8bab377c54144718ae615741ea83cd0f861d7464687b10c6e15a42bb8bcf077a1bd42388e0709ae234c60f88670e9e35b2238c5730aba0f541e783cd001e1f0c3ae8c8d0f621c2c31b83bd0ad22f3c2bb8a7312e6279c4d88a150d4a181c69991cf0f1e2bac8408a43145a252c4a88309060e) (q (ReplayFast.packedGroup 6 0x19401a878d0b4a16ac6ca8245005a04ec1d58b2d06f605a4189402d8a82398c1ad89b7059220445898b1d23360e1c0168f3f19b900ee07880c5006a00ec64687111cc6095403d81350276033c5248a29034a291a067c13502761f0c3ae80250f0e0954062803b191a1c44731870d0b9603c437a8065006a087480f80cf048a0b842d2838f07621a846ca85a9095206048188d8b0eb20bec44a8f8910e6101474a8e1d080610cc83741358f861d740128787018a00ec64682d50f5e172c2e680f1006a04d40a3901f061e0dec1c183a702d2060622a85e0828f031401d8c8d00f60954388870d0dea01945278a2915ce114a09ac35b00f6031401d8c8d05aa1c343d78065004a169409a8a4f0302294a09ac30f06f602e61d290cc80f70094062803b191a1c4473180f10dea019401a807b03f602e43a88b3d1a523eaa05cc07b04aa031401d8c8d0e22398c3868065017204ec13d82ff112a3e4c4398e1c817301ec3e180c5007632343888e630e1a019472686a10d1e46ba03dc135120a236405c806504aa031401d8c8d0e22398c38682b30b6603c437a80351462259c4ed89a7146628dc51c8513250640d459d86a3147a122c246848903d20d6c2d282fd1022205466182fd0a260c6c0fa81fd04da4a6442c88010fba01ec06a8147020a200a0f4cc6b027504d603287c304aa031401d8c8d0e22398c38680f1006a04d40fd8a311466144c86940b98f860954062803b191a1c44731870d01e2019401a894b026a07ec5188a330a2602e209ac86911da189c35091af0d1e1e7c7a4813a8173252c062803b191a1c4473190d28077031414482db077a082c07880250f861d741db878712ea09540f4803b026a47ec25e83d106a60e140d385fb0b56169423c8bcf0272030c00a8ba501721d6c2fe89b7112a2494439886509dd04d614480c505b607a401d802504aa1f0c3ae89750f0e03c40328637079e1a4c2d290691cc60d4c59a86a1179e13fc27181350b5211f482384050eb60bec7c441e9804a09543e1875d12ea1e1c14480c50dea019419e863703d20f3c73184ff09c613b466b81350502094c23e840518f2461219ec7c30eba009412a8975018a0a2416d80f10dea019409d83d1034e17ec27982e1019e0a04129922d0d210b8651e85ff23ed0a263e186ae841703143e1875d04161ed4123c2db2469082e06280250f861d7404584ff09c6335c097878681e31f0c3ae85c7041503163e1875d1fb203c406287c30eba00943c3834d076e08740f78065006a07ca122c035167a169454b8513154507ce09d83050bfe19cc0bd83bf212e091c1c683bf0bfe0c141148b0f1e3221cc43b850f17da21fc4258a8d14da27bc4dc8a1919920d9428c851b0082052c2e940f1818a1f0c3ae80250f0e0d341db821d03de04ec032897501e2033c6a685b3048a18bc3ba8a3d15760efc0f94245818a01943ae87c303de04ec18283bd004a0edc4ba80f1006a17fc1448a9f0f36091454942898bfe1d743e181ef02760c1401283b70f0e0d344ba821d01e2033c6a683bd0b6600d414482e1161e21e44178e13152e28946aa8aa285c31f0c3ae80250f0e0d3410e8035048d0a2609d8305006a07cc123ca33141e28c4122c513207d07ce09d8305006a2c3c43b8879163a20bc8e78a9d1522287c55a851319de169414440f18eba1f0c0f7846c819f00d409d83bf0f1a1bc40678b6b153e28e428985ff1e31033e1c6894b12a221d43f68e9507c20ba44118a0e818b01942ff80c50f861d7401283b703de04ec0678a4301e219a45148599086610f44b18a4681e3031401a8a490eba1f0c0f7813b004a2704508828f0b66171c52385131c35033e03285ff018a1f0c3ae8025076e091c0f7813b006a03c43348c3f051e16cc2e38245167a16941708a8d1526286453689ef13722a5c28c83870d6a2b7c4a589d11a6e23b406781f5199207ca170c513154627cc4bf8a9f14de286c56f82d390be252a122c13b059217fc1df824514da40fc50a42458bfe091421d843d086e27bc4bd8813112a1f1c440887313a909161df83870bfe361c50c89ef12f6225483789ad048a21cc76185a5152d0a3e3db9199192503c603280c50f861d740128787076e091c0f780350ce60d4c14780f10b8e238c5c08c33077a03dc7d3887306850a3e01a875d0f8607bc09d82d3004a1e1c2868513051e171c4718b811ac24b741de812d182a14c49118535124629aa169ca6f1466248c568428f94da48944918a3081e317fc339817b212e04ec6308813102222544928c3d11022c4c4258b1d10e6219421e8d8d184e33246e692b3096a2d5416281f503fa0efc6508d090296397457b84091ca60fd2062c7c30eba00941db824703de04ec01a866704aa03143ba87b1077a16cc2e380f11cc616945e789250ea6318440988e9108a219443382e1186a373425a8e1d10a60e1c73440f18f86031425e805f0861031612a8025076e199c3e1875d0f0e091c0f7813b00ca00d406287b10b8e0d4c12980f105a628cc5188da10bfe144c14742d38eba1f0c0f7813b1d4618bc3e1875d0f62323416985c703de04ec01a86a10d6a1a645518a970bfa06962898f1881e3294c51486b50679031612a8025076e199c3e1875d048e07bc09d8065018a0d2407881a4869328e451b8a310b8e152c3db80f7077a) (ReplayFast.packedGroup 6 0x96612c85a5151509c61388dcb04b22a2c2b482710f92295414491e684e32adc55e8ac304e24a0c52a427184b22a2c2b4827123ca09ee1a68e0484e336448f242598a3a09c412c8ac307e609ec14082899be6198c17642818a3a2adc55e8aaf0502295414482fd1b450a2655e82810cda129a140cab705ea0a0453d866d25450a0679f841318d909ee5528ab704720a0453d84cf153209ec6f98dcb0e6a107a140cc631902295417a82ec84f72a6455b8aaf157a1a8c11c908714f509c655b87991579096601a83c9158509567808ef51195094e041833084a3105c54c424581a632c20d0c143018103f607e81a0847308e40128abc84731bdc0128ab684672aec37b8ab484570be455e40cf8f9222e205ec557017a033c21384ea819f155c3af854b07fe155c33080b4817b02f42988be3133a45e205ec75f084602f4947878d08461d7c01283ff019e444210ec1e9042e2f242988331084637220f4c33303d20cda105c5b50b6e20220f9c385177907a63ac866f1b91071e30a858c834b108c321418180de1b9482e414790ba26da09acc8d249a003a097c2fb1839033e219875f017a2b0c52a8abd18fa30744a58b7b156d01ee032855d00f6033c2f185a30b4e2f9c8888f671e9614c2078cac3155e2af45028a3e819f019406785a30189033e74080cf01b715747a840cf80ca26642ae807b00ca02d203dc55d0ebe01ec74092090f0d03162ae875f08ee15342e490cf200210b4298407b80f6178c23b407b8f9215743af8065004a01ec5c485a324d6031481581b2818b00942ae87c90ebe2e248f2407b8aba01947a785e30a6216442d190bd0aba43343e480250efa1d7c02690d101160224339844f0b7e084400b813b0472096416f807b0e3208ac4a0869a80f746bc67f8ac280cb15743af802b18760d3c7818065226e03ac2fb85e30b463c5c7a6911080cb00ac2ae875f18761f240128065268649ac3af855d268630ec3e4802523ca0c3c3af8c1c80cb00ac2ae875f18761f241298025005b2b0c55780390bfe31e2015c75f002a00ac3e489c080570054129802514aa0bf45618aaf14f60e6435a8add0bfe252c4e888ed11e6030c3128405011d00562ae875f268600543af84d5004a49ac6fd802b08e61a848f286111ded00ae38491e4802b1d7c2ae9343009e00543e4877d005603dc0128ac314aa009451f83990f263c542ac402b9886152a00ac75f0aba4d0c027802b17de152c57f854d21be1714774844f001e17940128139031205a400a85a5219a49ac138802d0a560ee486a84c0805b491c8f2402b804a295401282530ebe15749a180f7005637cc08c8ac313a6282c53d8a3f0ab20e6424e82e910e621dc43a83c7078a2fc458e888d125a253c1f3880502e21772015c0250ebe157493585a50da64a8a012c75d0f8600940168571076e1e1c330806500562e0409780c4805700b43e18065004a1d742b8825305020edc330866301b601ec07889b7006a1bdc30388430b4a16740158a43019e28a2015c6070dee00ac5168729146503c60168df300f6036c012875d0ae2019412987c305020edc331866101e2290c51480cf14a503c6016807b01b60194012875d0ae2094c1db86630cc200d40788a2d146610f4289928681e301ec012875d005a15c46f980db00ca094c1db8661006a00ac53c8aa305fa191a03dc0db005a1f0c032802500f61d742b8825305020edc3318661006a2a745398a37149a10f411480f103de37cc37a8ab50cae042e6a788f681e308a417e8a73087a261c4fd89c30276413c1c38ad10b3221cc43b86090c162fc443f8b1d195638ec1b192c5129e0afc0a682c081b701ec06d8a9080f700b43e1875d004a0edc33085710c6e18bc410861107d6469c03d40db805a1f0c032875d0502291c01283b70cc628c42b882530056473c54b88ff1be6219c91240c58b8e358408590e480cb00b401283b70cc21f0c3ae857100ca18dc31788210c2246648d38c8d192501960168025076e19843e1875d0ae201942e380c5051e45140e340c5804a1f0c8714065805a00941db86630cc21d742b8803500ca28e45188a2d146628dc5078e07087a144c1464065805a00941db86630eba15c40328a911526405c17480c524ae484448f40c5943200b41228a971be600dc2d2813b2242291c53e838718f6034c5c74065818a00b401283b70cc21d742b8803500ca03c45378a1514ea144c37b91ef14f237cc01b85a50276290c06d82ff070e26a2078c0c500ca00b401283b70cc619843e1875d0ae200d4078813b03de37cc28786f513fa307c06788fd105e04a2078c43d018a1662067cf831c0d01960168025076e19840328a72818b009401683b70cc619843038a73146e2a44032c4c5143d00ee37e9028805b00b43e1875d004a1e1c1a683b7043a00ec07880c500ca00d4339870d0e161ccc646800f0bf6069c1b581f280f73234007808b185d00b606280250f860edc01686af05b601ec38587330466003a03dc7c3004a00ec06287e51926022c656402d80760314646870d0fca03c42e687c30eba00943c383b70ce609443888e6305aa0b3c3d785b300ca00b48d786e9237201ec86682b1070a1e544a588ed10d223e4312919b080a0bf4788832280f7398c2a08fc119b22b7c63c894b11820db2016c0c50e220b54386803b01e2))) (q (q (ReplayFast.packedGroup 6 0x1c7400a80ad155e001c56180bb14aa0e6451f82e90c2200ac53d8a27028a2c0c32182ab053e07b43e9884710962fc409b888f064204ec1f082fb191d0516513871d002a02b45578007158629541cc802b021605142118497062d051654580bf01a60714552410b8e3a00540568aaf000e49aa05dc02b14f602b4557814502da2a6421e871d002a14ac0038ac30c2228fc505899713a608a40ad8a27022e295417e8591127202ec304860b24d612741de83c7078a042c4a7865715aa1bd43ea86970d3238f4051827907f22c0a0adca9908ce056a0b6c0ad155e05142b4871d002a001c0158065030d05160568aaf02da157438e8015028a001c0c3c75f0e3a005430890111a7649aa0b6c02b028a37ba0adca9901fe10f411487df1cce234c3a7886704a1051638e8015015a2abc003802b01e301945458ac3017e2a9453d8a99087a2f3c51f871d1416265c4e9926b01e20c3c1a7814502b621cc5c58bb718ce35220adc74f045214ec58783c7078a202410586fb1b05051665f8b0d11ed03c651f871d15162b0c05f8bcf1532282c4cb89d314aa11cc39e8c7d0d761af406a894b0ffa21d429d90d2800f1f247358006815b1c7400a8679005629ec51f804f132e274c0568ac30f92033c25e8e1302760e1452a82e903f626ac435886517e22c4c4258ae510fa222c4b289dd0486289c2bb80651f622a6488c8221044a0f7c07b8105036e04e457987dd030e20cc42c83b326060a1c0b6826f06c102b630e878d00561c74016859100f624e40da802b022e3f5a02fc279219900ae01587cd157a079455787c915861ad463b81e500561f343e480f114aa274c4cb8a0b147e115c5578ac3157a005433c805f061e1ad42ff857317aa3b6431281ed080a02b43c88385065e1dcc3be834f203e18d424081b301021d6a056ca3f157a0ba456186b51416265c4e9894d12a224843f682710e5a0d7437e84af09f622d445b880515ee06e41ce83e680bf0ba435a85ff02760e347f6911f21ae252c4a689450df623b4490887d17aa3b64312872d03e212bc27d88b5116e21444028af704de0f0c0a283668057017c3338abd03ca2abc0158a55002a384c56186b5147e15cc114926b08a6337c37a81ed015a1d543bb926d205a056c0c38afd04fe168c5618015157a28fc55785ff017e079c5138c791afa037c20284330932100a056cac3147e08a45578abd19be07b435a84530dea49ac00a8c390f0e289c05680bf03cf2a2c1748ac30d6a17fc50589d307e624bc63c90811296254420a840d061223b43f68f91131902b61878e0f015a166c13f8e3d05ae07aa056c30f0c3232f404183348057017c333801503ca0c6c07883c9019e00ac05641e58cc2017c3308a3f0f9a2af400a82e90c2214ac31e858b0c7e101405f8a8b03da0fcc11481e6817b44d442340b582f6033c00a407d8d321a7427484a4805700ac012801514aa02d433084270a5601f205ac0250b4a03c2056c3f318c9017e2b980250f16017c3c180ad071e17d2056cdfb0ae61e0c3af87570eaa017c05684ff0a061e2c0158025002a49ac2fa902b203e408c38c90390d2e3cec240405f80be15cc3c58cbb004a237a02fc05f009602b427f85030ae600ac3c191f10eaa1d5c3af80b5090211541fe80bd268214ac2f987ce817b005c02f802506de24c40388335054640c42d286e913022ebc93540b58eae017c2818025017a02d43898639097a10bc2fc8c86817b017c00b841d08360dbc4989031066902d605a85a51b96316205ac4ff0a0602d425d852b017e4a7c2d840b58eaa1ba46438b6d094a2602056c5730f16009405685fb06ea1e0c3af8cfd197617d2056c5730f1602b480f80250ae62b6a056c57309c215cc3c1875f2075019e03784c7266900ae3e685730cce1e2c0158cbb004a17d44ba402b8a0e1f3433385730096228424283f7098600ac2178e8119f900ae3e686670ae615c465291f0802b2af455b8259129623b40568a55002a00ac53d8c81147e333c557866118c500ae55b825912962af40158c5b147d00ae015801504b2252c2d288f28057005412c894b11f22adc55e832b0501005600a802b179e02b452a8ab704b2490c4a5402b802a2a640568a5515862adc55e86a504b2252c0158a7b07320bf44e880c30b223c9447d8601155d00ae00a8a9904b2252c47c8b3f156d00560568015156e09644a588ed10d2019c0158a55047201ec5618399009a157455e86a5129a241c43a80b50e8a13ac6d3927b04ca03dc16f8663017a185410481e503d60bf46e14067957a2b0c2ae86a5125a030c2988f25080a383455740158aba1d7c55b80ad14aa09644a588ed002a29ec033827b155e4d0c8f2427b8aba1d7c55e8ccf1c4a28fa033cac314aa289c1cc87a0802b02fc5528a8b14aa230422b88f3002a019c513427199ce2af2056c0ad147e09644a588f9156e473c55e40ad956e09644a588f904e202b413d8abd0ae6157423742819c0e2a62138c34d04b2252c4768ab7157a2abc1388db314f63cfc03d8a8a84e32adc12c8abd015a252c47c8a991c0e29ec2b98bda815b09644a68907129623e4476899713a62adc55e82390eaa1d7c54c86071c0e473c53d8a3f19020abc56191af155e37ec59c874517aa2a9447d848d0516073418480ac84b309645618abd04e22adc55786a30f1d) (ReplayFast.packedGroup 6 0x14441088a691f3e08745f28a2680f7001c016866d0ae629541a6878b0f9a005433c8bdb1b222abc55e8c8115861ad42ff8d1315321d5c4cb89d314162a2c05f88f5154a08745a8892518f21e3c4858309060e1054206894d0fb22484458820b0a721244682402d800e00b403d87cd002a184405a8a550596397a05ac02d00f61f3400a8611000e198c05a8ac3109a1704739407b805a01ec003866311ea2a2c53d80f104ee15745138a99019e36d46c880bf14aa10f455280d30fbe2c1419340cf805a001c3318277144e01ec078855d153203fc05a8ac3151629ec1a68a5505fa0e6457c40b5800e198c3e4817b0ac20052016c02d155e01ec05f85ff07e6033c54c855d01de2af400a80b50f0e01ec5458a7b000e0d341a88a55144e09141bb86b5158503c60b6800681df001c3e68186819f01ec05f83f3155e17fc53d802d00722a2c003843d019e1f3407a86691652289c0268a5503ce2b8c5c888bd03da2d445a2825e819f29ec03d8a8b017e0fcc0168aaf157a005405a8c911586033c70989c114d2295451380d3036100b603d8039155e2a2c53d80070ebe2a645e780bf0bfe2a9401686690ee22af400a8c911586033c709873522be363438f8b14805b2abc03d875f179e2a640788a8b000e03bc07a8d2b005a2af2077c5ff14f610f4513804d01fe1f7c7338b4d119502d603d87c9005901ee003859103ca2af405a81f70f922b0c03d87550ebe1dc454c80ef155e07ec35a81eb14a903be31e863f0852084c2d3807080f707dc3e48ac303ca005455e8569000e081c5c4878914aa01ec56f80ef155d01ee0038569040e2e2452a81f70f922b0c0f28015016a252c434905503da3ad40038569040e2e2452a894b0b220794557807b127217fc869420783ee1f24561859103ca2af40038663155e01ec2ff86b5153207ac52a82071296082447688fb144e2f5417d80eb03da3ce2103c1e5157a1ad400a80070f222dac1c28a69040e0c3c70780830bd908260f280070cc601ec54c8a7b157a265c50582d283ef16440f2856914f6001c0fb87870f060d343318a55155e01ec2ff8a99127210f40f341f78b22079455e8569000e1d7c07889390f16198c55785ff03f607dc52a41fb955e17fc0f28abd14f61d7c54c843d0b2224e405a8569000e0e3c56186b504120c1453485bf219907962b480070f9a19a43c180f10f1502d653d8591157a079430e807b153224e40fd80b514a9087647489450c4e1e440f68385230d02d60f285ff087a18743508569000e08241828a69016a16fc64342099f122054202882f0fbe2b1c51341fb83ca17fc0fbcd01128a169456f8ac283d717fc3e48ac315ba0eec4a541e7800e0d4446a8a2683cb2abc0f285c10029079600386630ad215c4078822283bf2dbc3b641c9a49e15420e2ca850d6a2a020dcc5ff151d06d64e5898f15ad06ce3089232830f19a40b6c2ef0f15056e31f81ed20a905165018141804a282a09bc6b501c1045e5db8d50821701bc03585b081e3001c1a685f481c31d9c5bb872c81b71114062c4d309b2160205ec60501770c2c49240ad96ca15840048c290cca317a03ec7e10ffa20b43ec83ed201101960708530802f005c30c807c808338dc0468f3a8057184481b86d11a1618f479d8425083a023471b807c800f28fc0158a7b000e2af40bd87cd158601042b48065022e289c0ad875f1d0215c43c38aaf0bfe168c062843301b634fc2cc832d11ee04ec0d9806d83823502032ca550082001c55e87390cb62abc2ff8a3f03f600ac53d856902f62b0c1cc847f170e211c47b82e508b634fa020c065000e2af43e6802b0082295403680ad155e196c8f340ad951617fc11f406d8082295405f83f3000e2af4032802b147e1d7c2b88aaf007207ec2ff8d0f16e101065458007157a05ec56180bf07e601943e6802b14f628fc505899713a601b43af8d1b0ae2289c5578039008217fc3ce858f0aca1afc783406d800e2af43e68a8b017e0fcc0158a7b147e2a640ad843d144e32ec32d80391a2e34fa032c02b00c9001e015800700cb15742b485771bdd001e38e8015015a2abc29580f1017602f400b871d002a02b455780070c22019405f831504fe40bc34c807d09d201b4811871880cb02ec39a871d002a02b45578007027603c45458ac314aa0e6451f80bd039200ac505899713a602fc55283f30f262ccc194900f12fa252c03283c10786033406a81f71182233454c8b5b1d7103c638e8015015a2abc00380bb017a184429580f112b249ac0ef902f0d3213a438c82db20461de493940f1817a005c38e8015015a2abc30892930c8610a4085827f00f902ee05e801701761c7400a80ad155e001c3088141041e18fc3b8831724d502f605d871d002a02b45578611026e050407880bf017903c624990cd0efa085c10e86430846020a05ec71d002a02b45578007026e02ec30883f3017a1dc43f4926a817b2a2c0a080bb0e3a00540568aaf000e18440158a7b147e18f431f840503da03c405e85ae82831c7400a80ad0a562aba09bc71d002a02b4557852b0e3a00540568aaf0c22001c05d8a3f05d2295409b814500560194561804f0af20e64174832918fa0ef44a887ed07ce06dc0a081390efa45946e3863e828b2b0c52a83990e6a051431f87710efa31f439b900e828b07b47d88bf6826f)) (q (ReplayFast.packedGroup 6 0x6a649a893314022b9416541a3889a36c2032c42700ca355a09fc1a3035204fa205c07b0ece2a82196ca9f146601ec5508a9b14fe1da449a893b127e2fb449087ed08160ab41c283a91cca0efc52e42ad92fe1e7c25e8d950d422a7415682a319ce33ac79f8cb70df2052427d8a5d116e0cb44d2440b80f62a8454f8769126a2edc54d92f91545100e1aa86e287ff184454e43f9983a2a721fac1fb06d50fce49f87ed21521c840b943df8f721d5460843d59476288c6b783dd14ed04ae0958de486af1d445a88c2d06ad0f261348267053902062138481090a137c04090be8127075c48686c680a719940298bc10125055e2ec81568777184445543b9869644e21dbd1fd25dd07a6075834b042a07a21c1c42907050ece07681c720e201c21d3c2150cca3b221d1c6111a16190a1c9c65d1d91040e08181fa871f184c30a80de87071b74322437783821e3a1bacac10ca62aba1b8c6fd245d0dbe7e1910f0e221c3c693436d816a24921b5c6b30d6205521b3cdc104b22ffa1b0c74f12662b9415c825f1bb207ba1aec933185a24ec58e8357a64214fa1a9c757184a085490f86ea86a3081c0f7434f961e04f20d6cb5115ca06b21a6c1fb02a901d60f5815480a3408c5dd4025804a01d200ac051002906d602881b4869301447f1407d804a014403e420b804a0144105403b804a014401d433d804a014441c429d80a2009414e433b804a01442344261804a01441304001804a0144000433380a21b3a196c05117f10cae02887fa802301440084329804a014437742b9804a014415c431d80a200942a14315804a014425542f5804a01447ea42ef80a2217a176c0510a590b96028912285c3014436142db80a237e2169c02520a10b460288928822701440128112859f01444d042cb80a24572164c02519810b06028873a857f009472b42af804a3a82048c02500a20242154c02522810a7e02880250ce10a3e028802526010a3602880251c010a2e0128fc8851301440129156850300940288e5c84ff00940288d7484f7014401290f284ef014487b427180a20e8a137c0251d0907e6012805103f1098e0128c0284bf009429d425b80a200947c7425980a22ec2128c0251d0d091601280511d7108fe01287dc800b00940024239804a1f6a111c0250fa9087602880251cd1082601280511cd9081e01287d883f7009457941f7804a014456a41ef804a014440441eb80a2009440241e7804a01443f141e5804a01443ff41e180a21f820ebc05110010176028805c82f701443fe415980a22bda0aac051193105160288e74827b00943e8412780a22c8a07ac05115b1033e0038762802f083c63986a1038207840ee80cf002d03c60288025087a0aa2071ca651e3228ea05ac30514c9026648a8aa8812f176c2a640959b9215bc07580b480671a84243869a806337240714025804a272c01980310ed224ec4998b1d15ca43a495940939d92084c6cb4025804a274a03dc025000d01de0758a09028201241a581c31b9216e409e40658c2a184c0324075860e4a9a039ca8f0fbe2872017c27f04f2057c0aa849900e10076028801d005e2272028c051028901560768f0c80a715542138be280a3024c02889ff141604d407840518ede24fc3f6893b124201444f78093012e025478586f51416171c6b987b880a301ec0498a0b0132049c4ed866b0a0e03d450387cb00ee01d4039805500a2014c28f8d1f1b4a04d41de83d113be32344f1840125aa069c99d888918ae181c68892f081eb2f7407a41358f8a26146d6870b026903d604b809507ca38fc1de89e314161f146d688da8133049c4ed8097013227fc0bd8a070ed224ec49f89210fda1cac39680f50dee1a8435a815913bd05ee04b809902f61da41df893b13c6282c49087bf0e561bd40f7415993f627dc332825a8127024c078c9e3077e05ea049c17b01262fa45f9409381262fca077c15900e1024e5cb88ad105e282c18e876113de024c4eb80ef0362281c0788ed283631efc34740f18a26049c4ed807700ea01cc02a805100a606c499c85ff01e22b3c4ff833b0cd622646fb41b18eaa049c4ed87ef0cca27ac0c3cd630c7903be289812713b6266c03b807500e601544ad805100a61a84077874f05fa0c1c19d830913be14fc659844113ce1f740658841030e4ce2077c6a1012e026472489f701de03844ff40ef80ee01d4039805500a2014c3648f6b2675024e049809501dd061e09380530eda24d45678bed128505ee5ee92d480f7279c21e807a82db045c5ce41419f3e04de10890cc824f025c0498eeb02822da450140f5873241e2078c097013204da077c0ff024d00ae81b83570dce1b4431e8d0b0056365c25b40cf89721a7205fc2a11b2902d620d853080f7024c04c925f08c900b630882d0802b1e4c3c7839d0d7e2002003c007005a15cc3368c81158601ec1cc80b501de23d400a8793128a02fc3aa884d1a0207b42ff8aaf0b8218fa05fc02d000e02d46408ac300f60e642b980ef0f26252c3d08a270092253449088ed157a19b41778995155e1ad47068bd5080a07b40eb8ffd04c502d603d8007005a320456181e5157a00542b68aaf0d6a2b744a588ed05fa0e644e880c30ae63484706407b800e00b46408ac30cda15cc52a834d17b6344c3c587571b222a643e68aaf0bfe2af435a807b219a) (ReplayFast.packedGroup 6 0x10f437a8ce906ba1edc17083cf079a1324006403f94fe011c54f8aa502561694551807b0a0e159c55087c5219a17ec02f870d0e161c1400681a70386328c50d84a1007e31ca02fc12b0f8a17ec0db87b7077a069c3668cd7071a0e6452e8a49061e03ac9228d8b0e8d011e03d8aa10ace1da44998ae5154a011c37a80a7151a017c52e80a5198e2b445248a1b00ee28ca02fc07b15421da44998ae50dea1bdc54e80a7151a1bf437d893f0fda159c095805f077a0b6408380ff03d620cc16e8fc31546063c1f98a9b037e04240c1912b14910b762d290cd1546367c16dc18f1535017e3dc875700be0f7a16cca8d12662b941a183470e9e1d44326835c814f04ac3b08bbf11861ee407b81af141a3dbc1e68a5c808f2a9403d8aa10ed224ec58e8567025625fc02380a7146608a415c865708660b62023c07b15421da449d8b1d1b822a9449e8be9126630b457289350ace115c095897f16fa320c3288433146608c416c85332376110c170889505fa0c245248259044601dc3f98a1b008e142466d42d99ac22a32146c66505b104ae552807b15421db403d8aa105b629244998c2d0256076664b8aa282570764546812b0b660cb4370412b85b6292417e828d0f8a32340ec8a8d0256125428388f1146608a4205893b12662c745728d8113f2297409a8355153a181c29b892485b701ec550828d191a04ac24a8d1f15460b6c164876885b70b6c53f8c8d14ba0c3c2d190cd205632e216dc07b1542323415981d9151a16cc4bf876b186e33dc08382ed060e08f2164c93f0fda24cc572893510fe0efc16442cd95461e6454e428d953e0a34551818f15362a9424a840b2142297449a8bb702560b342f190cd0f321ecc6cf8a9c859b0a3453f8aa300f62a844bf8a9f03b20b2e0898a8c851b01ec5508aa5153e076454685b312fe1efc2538a9b0bfe1da449d8933163a2b9461685a514fe2cf461b8b6108820b6c1468af514ba22e454e42c9860a0e346c08e3f06c6087c16e41d98b8e2a92095caa500f62a840ec8a9f095216cc4bf85c70f4e0f345468a5d059228cc1658a9b0ed204ac4998a6f185a3c6c166432d8b4a2cf2166c76912662b9449d8b1d1ab61bec14642cb894e11dc551412b80f62a8452e80a514920c14546818f0ed22a8c49a893315ca331c50d8d7b0aea04ac03b8a9d167a3982164c0a5149208ec1f88aa3094e169419641d989520ef403d8aa1154a1e9c1e68a5d060a0764537850711e22ba451941d980f62a8424a84a9154a1e9c2e38a8d059a2a6c1e68a5d060a0ef42d9897f08ae1db449d8933188e2c745728c2d1b02331c78d84ab0dc2356c21e82cb045e0b2426881d8895701ec5508a5d12662b945068105020e331c6c0893517e225fc11089ab03f629244198d1f15460e3496081bf17bd0b3603d8aa1079a29741668ed5153a181c2558a6f087a1664519865f0e861a8436d90af154512ae283865d0e9112a66468aa4892b1bd42d9807b1542125455285c7191a1c343888a9f153a12a463a8aa2895301ec5508607151a25fc2538a9b081624cc3298b7d15ca30b416d44a7806e19fc24eca49014a297224ac7a5154903be283865d0e8100be13e8279005e003c24a880b01dd125e55284938f8a11f211ec10504b108e61e381f6831f01ec5698aa082a727b418383408213199437940a78bfa17fc54d8665217d02961df838700f62a84205893f0fda0f8c17f893517e20c8c0b880a51dfe0f844e68c9d10fe25fc1b18d09039a063c05382b50d16054c415882d107e07840f2820109ea1be43f340a5953e0e1c17f835b09260efc2058935126624fc11c80b117e22b943f68c9d0646360450689cd07c2002c11e80a502360422249c07b15421da4590893e8473297449a811715460bfc1c38bf10646327449f87ed12662b944bf8aa50f96100454e860d1b0228346548cc7039604140b89303047220da084c10905d6218c40e448b8c16081a1fcc07b154231c403d8aa107f2325c52443f9978a29745528761061e1e3c35f86b107f2122a23bc03507e30e341c8c07b177a2a8211ac611006a01ec550897f061e044c3b58a7f127624cc58e8ae5185a060c10a814114360b3c1c887ef14dd060e1878611006a25fc23b82350572060c37a83f10b35122e54d8035155d12060838343033e33da23fc61513890e463508fbb1bd603b477640a1976e224c05040658ade019219ec98f14a20e443ca894b128a204c43e85190a360d9485d814d04d60cf2019c753102a204c42d883112960d8c2c0879504ca00ca10ec813043911f63b088071b5a003c42b924c88f33cc45434477946600d451f447391b2252c25640b1927e1fb44998ae5078e02c41f1419387c2064c1f3406980d205ea238c22911d50a4635e82910f2111be1c7913c8097197421385670a0e43342428213009511b6073838f168111a64ab903688cf01fc14a89e085b3084c76442d7814a0d0a11bc699211e1d1a11ac235046e0b5c16c8e3c813b030c04e44658046007c2934151814e05bc0a840d381a6000222dc901124a1a0c342830b091a1224133834c88ab081c42a415f82be0df2226c41519c111160f388ba886313ec02e88ba885f2c74756442d957e2acc55c86070dee33ea20fc613083b1d843f4431186221fe220cc0cd01aa0d3220bc2ef12961e62209cfdb04b1))))) (q (q (q (ReplayFast.packedGroup 6 0x30c09c42d7979e1db44998ae5185a1b5c93340418d92184431f80411df906ce36481b2859b01ec47c8be10ed217ba0afc31302bd079e38181e712310b2e3e2840302690b0e290852301a20bd20c1d1370986060c7cf913b20564382040c56f01010ab63b4800685170c146fe424f806a0032125c68507921a0a11ac5ff1f9e2daa0eec1dd20f9025e13c837b06fe1d64189924715e20ff404b421b8d2e2b3424c8be300e1084608a80c083f31dec3eb41d985fe0534409912e827704ec5324007800e2b020e4c48d09120d320e1c2f1056106de30c8cae815302a416b41a59cde2cf20cfc1c70c664a020cdc5551e1d063e3a686211891060e07591d682a7184c0d241498bd614fa095c303040d02964998ae5193603dc2a8405583ca2382017c3792615005e30c86170d2a139c27281c90b9d003602a8a4900f62a8400b8769126a04ac38e802f014a29744998ae5154a003450d855f0292353c55141498ec20dbc8878fc3228a0ef459a92a91935003602a8a4905fa01ec5508017014a2974552802f0ec200343b4893517e22fb40958c7b202a0e14551836f0f7e2a742f990e31536156c38d41238ed224d45f88e9701aa1d4463f4055954a048c02a807b154228cc00b876912762c748e78a9d061e00bc3b081491546063c60e8a9a824701ec550800d00aa28cc00b8769127e1fb449d8921126a2fb452e8aa507e2269455183850245052603d8aa1001a015451980170ed224fc3f6893b124224d45f683a902471efc01b82ad1535015602a818300aa048c350833f1549048e54d812314ba17fc11d831b00f62a8400683bf0ed60c1465a8935126624fc5f68ae50fda054c14a828b1129048e02a823b063601ec5508017001a147418783a9081624d449d8933127a24fc5f68921163a2b945f487ed021633940a4832f01860d2c4858a1b1ca2017c5e983bd08ce048c5a5853902a63c7c0fb4123802e1a8c54e812184f23652085c2111b29015600b8aa305b601ec550801715461da449d8b1d126a2edc017812114de156c33281231fda2974085802f002e04ac3aa861100aa151a091c6a10d4a0ffc7ca4121842a01ec5508017001a2a8c3b48935176e2e2c09086a10d4a2f1454e8a5d0c220c3c32184050a5249545de412180f62a8400b8aa30ed224d45db8fed02461bdc54e86110241048e03d8aa1002e2a8c3b48935176e429c49d8921013e3fb452e830f005e0fe410a893d17d225fc39380910f220e1419783350696030c02f8a1a82432974017810b883a2a9204fc4f70df61c9202fc1bb01f6048a017c10b1492017c551802f03062a6a017c02f00f62a840068a8d082a026a017c07b15420034546801703361d9c49f87ed126630b449d884b126a2e2c54d810b00be2a8c017897f2006365404d8cd3050e10340ac817b106a20640cf8a3305d20f9404f80c7024207e4124419f926a2e2c0068a8d19a6030c02f8aa3021629246ca85a912662b940cf82111e1a37fc5068a5c833f365466983af01860ee20cdc10b1492017c5518183806e2a920b0c4151c19042e552800d00f62a8400b8a8d0ed624d45c5810b12662b940178c9b020a24fc3f6900317da017c55187bf094e2a6c35b828e8217003403d8aa1002e2a343b5893517e224fc3f6802f05fa27344998ae5193604144ec8ca11716400c616893b163a017c551850b12fe056441a81bf07ca49a40488c2b154a1efc25383671535017e03d8aa1001a005c4bf82ca805f005c0178aa300be0b6a053c19b033e3a6a02fc07b005e2a8c550876b126a2edc6b4802f1546005c03d8aa1001a2a343b58935176e026c2028799153a184463e8a491276212c32181ed042a23bc519402f805e1efc552402f805e2a8c02f8d9507560ebc24e405f805e2a8c006807b15422a343b5893517160ef4285812b1b2a334c55280c3094e1e7c25e8a9b0f6a0a8c54e875706f63fbc87789b6805f2a341c88385073a0e6c1c6839907b22974524830f001a01ec55080170ed624d45db8b8b077a026c3cc8cd3153a030c4688bd706f600bc3c7840500f62a8400b876b126630b449d884b124225fc35086b50d762a6c0ac817b0c22226c31e86430d2e05840f686f51466090c39582490586098c22e8828808f0c7c624403f8a0e156c66b4017953e00fc524801714de2a9468f8aa300f62a84006876b12762c7449a8bb7126625fc5e28a5d092e04d4546850b08a210f41309321146617fc1a98a9a802f2a9468f8aa30f8a01ec550800d0ed624d45db8b8b0a3a04ac0238a8d178a297418781350eaa042c04d8cd30f261e3c20280c3070a1a849888335002e017c6298359049626ba02fc5070be2061412780711c5e086a023c497008d00fe54f80a514ba00fc42e8aa2807f01ec64b8aa0801b01ec550800d149207642d28a7e801b00fc54d8a7f001a2a7c03d8aa10b4a2b4c551403f94fe003454f840b12762c7449a8bb7154a04ac01b8aa308ee2974187803f151a1d842a98547183a01562198bea807f2a8c11a82cc801b01ec550876914fe2a9468f800d153600fc537897f00be297409a84970eaa2a3421e82611466197c10a838300aa2d0202fc935176e347c5e28aa2801b01ec5508aa30ed224d45db800d008f2f1452e400d80f62a8401f8a6f0ed224cc572893b163a2a943e2812b12fe125c54685ff1ab6) (q (ReplayFast.packedGroup 6 0xc24183893517162edc449927d00f9055e1268c7314a50446289895314850286126811114a6028485c8c728143055c520811114a602841268a4f12d6093c33c8769126a24ec5c58bb71126248458e80611b820c7452281130f2604746378a4718e60e140aa87610b8e1a84457905303461ee43bd815f07d207ec610832683471d845cf83170e1e2b340d1431d849e0c7452383f18ec2171c2a98547062e0ff41f890cc863b24cc616893b163a25ac8dd82b9063a28a452185670211055e0888a531ad60932088ca4f0222293412787bf0cfe09342d28a450a1a267a088c7bf0be60e1433f8a411cd636541558e59015a28a2050c6f51fba184405087bf0da2365477d8b64814309343b48935176e294c0508a4f0dfa1bec126896b049e044452385b703ee31cc35e86bb12c20562088c0a1149e1bf437d86f50b661d843dc83bd127e1fb45f08a5312d600443c781f70e424b3a050cfdd0c221bd412784030816291c3b085c70ab61ee47e18a53083224d40508a4502ae151c5df8b9f022241fa20cc76b0499028628680a08817100c126840b0aea159c3b38a11148a24cc6168cee8817100c7ee86f5049a1064308824d0d32102c5228767126a2e2c20e840519c1107631e86430cca2562205c611084e04244de44039fba1bd4126824f1486100c20e840b0c221a5c7748962883b3f7420c824c88073f7437a824d080610663508c730079100e521824d049e100c205cc8b148d100e30886990d2e1d842e385530f7212dc8fc8cca880324cc3048c2d16a20c721ffc50d0a2629145df8a4686c3041c1b043f98a1a3f3c3c9431985fe0c621f9c72709621caa02bc05900ad02be3a880ae86af1d3c1ab4261887a098207ec1bb01f90fc60358afa87bf15f42d840138afa004a0b4c57d02d103ce2be84a4801b03cc006415d82ba00320b1c16300190f662de800c87ab165c00643cd8b2a00321e4c59300190ebe2c8800c8667128c006407d803e01f202bc05706650eae2b193368117022c165434f8e9e0d3a04cc09905ad08f6083823c81fb16dc07e421184220b6a0d2c65f1f7d00d601a81a485eb007c20c40778aea01da033c4bf00cd0446388811085cb008c17a402180420b921c8c06f0f010afe01182be86ff1d9c16541158bb204520d1c617034500ae308802a81d315ac07443798c2a34c219ecb9b05b500b636a802c80f701ec19e437580f611e21b9c07b06e90db603d836c86df01ec216436780f60f5205ac07b016906d603d81b486bb01ec779435980f638d21aac07b0f2d0d4e03d8e9885ef01ec17b434d80f647a2196c07b06e50c7e03d91d4862701ec69142ed80f64642170c07b06b10b7603d8a3a85b701ec4c742d980f62aca16bc07b15710b2e03d8abe859301ec53b42c580f62a52139c07b150d093603d8a50846f01ec511421b80f619da10cc07b155508460118977013625ea057c5810b0a066405741d384b206ce07a83c5068d010622080412375045622585631ac1038e44a8a01161e146c0fd8f9c811b0bf4567408ba12a2ab2020c2c50e0500ce38280410f8a366c08a808b05961b8c01a800d011a299c54b8aad077e144c2ff80331e32141c4788a3c811b023403d870500821f146cd811501160b2c3718035001a2a545328aab0a260efc2ff803303a6038a046c70500821f146cd808b059619e43e286e3056600d4006871d0ed624d449d82c917da2edc58e896f14b6297c28985ff011a141c4788a2b0452320c76c8ce909b61c0c00a8916822b1f14200408b80f60ef438287c51b36010401a800d01162e7c20080330a0e06cc05a8a9514ca2aac28985ff112a038c4398cc7022a288a0d9c70500821f141de808b173e100401985071b3600d400681b312de299c52d8a5f0a2617fc3b592c1126a24ec4998bb7112a2c7418383090f1e3ef435086bf02aa1d040fd866b088228ac990847083671c143e284011b3606cc38280410f8a0ef40458b9f080200cc6cd8035001a144c18285071ad62ab42ff8f19207e28f451281158cd601242ba903a8067366c01a800d0066084408a8a5a842306cc08ac513022a02320d9cd6b152d06262ff8fe4806701ec4c780b5152a29dc5328abf1556144c21e838d0bfe22544928813006623dc4748945110216d42db82c519921e541b281eb0d82052c0aa41158e9e06e42ff89830ece24cc0d48c2d16b50236046895314ae46845ce408d92262b3a045c7050f8a172c96e87b10eaa08643ab885d0a0213240458d9b008200d400690cd179e06cc0c4818502fe062c2fd8acb011a1a5c27886a1022a314c2238210822b01ec0c581890af604548eb9308822b04e466c876d126a2fb4604893505fa06a40dc8894811b01ec28085cb0f8a4b7442e87050f621d5410c90cd036605fc3ab818b07022b2c0c48d9b179e02340458041006a003438e849f0d1a03043a38741046e03dc08a866b049a3ce408c821b14ee2a1c55585a114a1086e3b6893512662fb45c58ae518124cac0008d7683671c1401a85b1097238aa09cc07b152a29dc5438dd7155501063e286110e0a1b2434b81b3006a452c2808f3b00823b5400783cf1dc1010603d87c50e0a1b240d9914b0a02184434b80350a0a12946cd80ef0f660b2c3db86e30b6617a42f385cd04e6010410d85b90cbe2f3c02782d7152a29dc543930d07aa) (ReplayFast.packedGroup 6 0x74409e800504460ba4487803b0e4e0fcc363428d841238e2142d30b0f5109f64858b1f0871015602a85ba82c70bf4005400d801a058c383426f8ec2154c2e381d684a73c9c822869c848f0bf47f241bd87c20f8c0dd81bc84730efc531421f879e05a204dc3bf060a026a10ec4591809084e70783db0669075e3d490631ac106f60de809083970f1411c41b18eb2186430b8252801b05740d08e2d0019068619986170d2d04260848052830f1d6430b800d070105ae13e87110d31057e42b8b831e09056e1378f57040d0436819810c8193041c08281b481030b6c0f581b501920552029c5a50102014c561808100a6001c8668d43051902063328427074e2b143ac81c71b161f3a029c24f00a6002c0ad815f0102144c0a38c728103057c029800b01020bf47b58a91143e1da407f8933159e33d457285ea82bf014c005815b049e0b6416b82c50c0e144c17e82a481031994024808082b7093c1658a97156a144c17e8f6a80a7014c23f819b0cca21b4309917902b62efc0038c731585056e350828d2199040e19383cc81df308c283865d24ea4cd205dc0bb055103062278c1502a614c410b899c81470f241ea807080d3197c16e406582d202da026c06500d21a8402682cb0362001a026c00705b21acc07181c100d2013413982db0d421f1423e8135058a028c37a86ff0e0219ec07782c901820b74612815b0499030621e86070a1a08a432383070612399c1ab85c3020e22f44498245064e05bc8b640a380d2038c09a87550f8a11f4162804d03820b6435080a305fa093461286a10396181c35280c116a24652060c2dd04e6143416d86a1117a030432e8c83059223dc26280008183061c13940a38c0e04d4139850d124a2194060824d184a028a060c1350eaa41540ad81ed1dbe0b22051cd0d05b901a602682d90146030408182d70d521a9c003861d027609341c383bf04e60b6c127850d0c0e3c6497883190a8a219406a822f00d234b2060c0a3049a04ec026827305b203041aa82cb000e093c286811710e61acc30e8387077e0b6c7f08ad10c0e08bc978831910ca035418b905481830f3409d80a3049a0e1c1df80b5009a09cc16c82db0d4214340af860706ea0db40ec831910260a2c2a288f710ca030c06a888101ee08c41178d2d069a0d8c0f68297028619f406086ad05ea0554327843f03d5030610c865f042618fc3ac86130181057e02682730a1a04ec16c82dd0173181c78c40a381460d5468f8102814704ec1df80b5009a09cc16c82db0d4202e40af80a30c0e0b7432f8c231a3e309410986450eb2184c1658405071a001c12787c507d6143410e836d102616cc45e888119461ec42938365048e06820afc0e3059600dc00340b9842a0b7409d804d04e60b64051c6071e321434032c24f000d0136032828505aa1a8402682fb016a028c10b90cc8147067c05c8312809b0b6403286a105aa0a142d282cb0d621acc15382c905b6075c09d838d05a2197c0f48215041a084c026816b0146057c10f825d05e243320afc3bf0c0e3604439887710fe2c741b283630cfa09a432c843b086e057a168c3bf05ba2b441148873168e21fc8f641d7833e001c12787c508fa04d4162851306ce03ac86685a320ed05ae1df822f04d60d8c44088751b01019616c86a105aa0a142d282cb0d621acc30e82a705920b6c12682f705fa001c12787c502b604ec1da83bf022e21cc168905503da2b446c082dd045e197c0328201070601c4420816b03ad0b4609d82db10ca21f41b2836302961a0413582d104de0db20adc7c5049e0bf423e8135058a1d5428986470c0e249416e88650cbe056a18bc201107e0b42175c607087a2552153c2a705ab16941aa42a780960a1607185a5059509ee1988335042a0b82109c6151655083630984230c79067e32f82151846067c32241dd86620cbc72881a283970bf4114824d18460b72017c54b1f9600ba0e1c6a90d4e05520d2c1530105068e2e792f303b9068606181a082bf081c13d414795262a443528a9682070b6416b86a30431038e16c86a505ad0376289883b107e07ac105853d01ba040a04dc341045e0a54071400b813609343b4893315ca24d4316800b148226dc50680f7112a0ffc127400b828e1efc45c800a828f026c525800b0066293c5298ad30499002e126809b0016294c088c1c118e5002e127809b02221ef438e8a4d049a25ac3b48935127624cc49f887f163a2b943f681470ea2143452290ff18d229041c2800b077e2b446c0822f06c60f84137826710c20baa0a3c24d01361da449a8a4d049e249c0a38111949a0934525862d12d6293c7ee8ae70ed2194c65a8935127624cc0e58bed1206248415b8ae500ae40d459d80e519ce07fc246883b10a207ac0fd826d029a0f0c28d83090152040405940a18a26254a04dc24d0142026c0888a53245a2ef2005c607001645420abc6070dfe2dca032c65f05e208343a180650426070a032c2d50509012e02585a70dd60192025c04b219a1b7c1c941118f8a29040198a4d0c0e093c36d8aef1b2a169468185ab054e0aac522850d1e3228a432f89af034a1914309842a813702840198a4d0c0e217452981570d421ac4359809b148a00cc5268607049e09343e2813508fa1d545238d570221026e126835b049e14343e2847d148e334404d876b18fe))) (q (ReplayFast.packedGroup 6 0x7a06ed145162d019618782e103b9007e007812701c2007c162801f001e093c2d282730a1a0b6c3df8d1f067e00dc09383b10d42086416c835d00ca04ec05a83bf112a249440a881110e622f4418844d01ba0b74722828b0442089414d8f89020a00e206ec01f0b4a09cc007812705b2347c16b803704320d74127850d0f7e0ec403280b5124a23a409d88951026241447b88cb067e1a8416d831b04762d6c7ed86f71b8238343a2862701ba099c0ff41278f7e312a070c00f0ec21efc68f910f1b360ec403283eb20d102ee3b58933185a026e3d6805b8c0e04f200fc01f006e003a010c5ff0136383431486b90526008402d8d668137103417281fb05ce0e240c98126803f003c3df8c4b001e347c3df83b100ca0214127809b0a1a007c8848aa6803f003c127809b1a3e1efc1d88065010a0cfc35080bb0a1a2e843b58c7f126a24ec499801f1716224c0988921017a148416a8f69081a05bc0a7814d050207ec173812701c2134439340bb801e093c04d8d1f0f7e0ec40328085067e1a8418d850d17421dac63f8935127624cc00f8b8b12422b9405e852105aa103409889e50176413c1828a0d01523fdc0ce8350817702f430089e9017620ec45a84fb066904c60a88ab080cb0cfc12783a9061e36541518d8b1b7a173c1e7801300c9026e0078d1f0f7e0ec418d824f0b4a25dc5418a85150218044f4876703da24d449d8933127e248457287ed0262026c0424131801e0ea41878131191a32e46ca41318b4a003c68f8a85067e1a841d4830f062e33941978a2f05a204cc0988ceb09e635920b8c4dd03cd04962868b8b0249054630091a0827b24d444a893b163a24cc1ab8d250c1e104a092c8930a4605447b441218da22d940c586110d321a5c150812482170cf44b540bf97a225ea02bc2ff070e3d8c64e4039881a081c140820b1ed100ae28691a2801f001c00785a50056347c1e6803915162954557850d05fa392201ccd1f0d961f2c42e861116ca015c68180391b29025e34e80f3055630a202bc7cb017e12f2015c5a50056025a01cc2ab05e61a7461480f280572174007c007001e3ec401589b700722ba451f40398072015c169810a805700e402b800f021600ac332876912662b94592410b801e169404bc3cd15162adc534850d2211003e08580570072003c36886110242064470b81f905a60f34368855b027a36542d58de30eae025a09ec61122060eb42128181002649ca007c00f0b4a2a2c55b8a550ed20bf449a8f310799003e01c810b0ab6015c0078ab7147e08ac464400f861e0ea42d286650196085413d8e5117a6173c979917f17b225040f1800f04ba06bc2a4846b06f23e5c322411f829e04f2053c2e900b605c40538ce71ace0fcc18e807f09f60f04222405b8dfa1dac4998c2d16b624fc3f6893b1096248449a8b8b05d205c405381eb106622d417c805b071209dc1f38297037e0924678811f0c9a445217cc15505260d5467542d38cca11a2149d0050861042e00380570072042c149876b126a24cc5f88ae505a6199459242d394d200ac81b909114a90a4e02b810b0c221b4433c861d0072115c2d2878d079a04845458abd153229543b482fd126a24ec4998b8b17e224845728c2d1d2e120421c8b5b03d622d448481910dea0b4c1aa86c709f60a4a0c8c6111b563652091c2fd09f228043058207020a0522085c5a5132e2adc5458abd15321dac49a893b12662c7461682f90c0e34bc7ed8dc1079a1eb4692825880af001c2d2876900ae2abc54585ff14d20c1449a83331129015e55785ff079a1694545876912762c7455e812306e6320c6e08a3f1276248449a8bed00ae17fc28689971716225469282fb05fa0b0c52a8a270752042c8324123955e00e409185a5157a2a2c1e6853308ae1da449d8b1d121617fc2868997127e1fb449a88951a4a0bec17e830714aa0e4c1e383a7147e0ba4238819107c90e9e1d4893d17d2042c672832f01860d2c02f8a2687271bec286893b124224d44498b8b17da00ec02a8161044610342c1816f0a4d024604886b705a505c61c583e702e233ca0b0c1eb02c2016c09341238b4a2af4557800715322a2c3b3893312762c7449a85ff12160e4a053c0a702460f921c9cc2d000e265c6688d25060e0d5c12c87ad07990c761f9831c82c307dc0f58159065605821aac4b319c10cd60708ceb05ce07fa18bc3a9061e3394197834b05a1049e45a8316807300e40034121861e0ea409080508207049c32b40398b4a2a2c19a81030072184436884050c7a086c8128d94869b17fc31140398b4a00e4545833596160cce28683cc866308ec10d409185a6024435c831d88621caa18bc32b04ed0b5628684150a4109de27d80910e5904ae10a821a82072adc08185a5157a08ac53d800715161d9c49d89211de2417c4998ae5163a29a44cb83051b02055c6e08f6b04a209dc0aa838b0161048e2db819119ed040e0038ab7157a16940818a55132e2a2c53d81230ece24d449d8921163a0f34286840f05f2417c0bd8d2f124e10dc09541038b4a0b545458767126a2e2c08142d58b4a0b52180c02503dd0bc6203848d086a2032081cd950206085c81e42d5807246aa168d2e91ca23e5a154ca61231e28aa095c3010255092e16d804d05b21bdc125428d90fe240c44a80e505190a9e1e08f52854b) (q (ReplayFast.packedGroup 6 0x6fc0ca81931b8202ac194405782ca02cc00582fd0ed624cc5728439049e24d4500887f17e2049c04b867907e2034c0eb813100ae02a41178454840f1bdc35287451fb63704136419392762c74059800b00f606fc0ca81930c964a120fecdc1047a195a0d3cc1b00f105b6114893512660ae444a8ae50df60d841a2415f9fca10043b641098aaa0422056c761037e3714308803d02bd01ee056811f05ee02cc019804d05b2002c17e824f0c0e01ec16285131f5101ee0598761015a047c17b8033009a0b6400582fd049e04d403d40ad815a02cc005803302ca077c3b541658166325c00540ad8166002c05680330242093c30381fd02c900fe283803f02da069c87840ad81661f1423e800b049e07f438e80ac83fb076405941df849e03e4090851303bd05960b2810a83cf261c5488a7301e228da03dc11f0f2a251443e894d120e04ec16d860701ca0db403d851b0a320a24111826b06d215fc34341df8c0e4a120a7c14f06a105b62e4855b0bf502b60b6896f015a2962059c0b3000d07761b5878e815b14343b580ad18fd07663e2826e833306642c0400980120f7a0a3c009028d075e00492b88117002404541d180120dba0dfc009046506e6004863a835f002426641a980120f5a0cec00916b9065e004922a832b00248f94193801248120c8c0091a29063e0048d70831700248ee418180122c6a0b7c0090ba1058e004917a82bb00241bf4151801246ba09ec009065904ce00482ec826300246a341278012264a090c0091569047e00482ca82370024512410b80122a22082c009157504060048a7881f3002454b40e180122ab206cc0090dd103560048a3c81a7002453340978012025c059800b0ed224d45db8c7d001200dc059800b0ed224cc572893b163a034c2e38553177e358407b843317fe13341de8c9a81a700242ff824f048e2a5a059c3fb010d011e35d8c72806f00dc0238219000e0b5c00482cb04e617fc35a824d18f21e3c4a588ed11822f5414f824f064e09ca052c50d014902b60698934808f002401b8047148a2a0454491471509011e0048047012f2ab48de8bbc808f00dc04b800b0ed224d45db8c7d00121da449a8bed049e143455d919d008d025e52a8087228e2af201bc037043209cc12680ad001200cc17e804d0596093c28685ff012e02cc17e824f0a1a2312059c24f0a1a17fc0668f43051d02b601b8006812f0e8406a8f7e80c701740aa88bb03f613f4204843708bd00de0318a45151600cc01b408d84220212031c0630066398c127850d011a002a006c15d1bce0032031caaf14aa021c2ff899700c5021e0048ac280c71db449a848f0ece24d45db839f17da126c937815504a22b3c18182e525b2018a042c76700d3000449a403780122a241cc835880573dac530401f860a14340a780f9018e02ca007c50d1bd10026007801f0016002401582fd049e00cc16c803715de0e1436d87bd0b4a09cc286867f027602e40348084805700dc00f800f049e1efc33f85f31a0600ac004800f0f7e00dc33f813b077e17cc1c2824f003e002c17e82d70b4a09cc28682d90c0e204418c81d9120e0354125400980122e72042c50d0c0e10443a9840510de3edc32240098012021c042800f049e143401b8aef070a1b6c00f800b17e234b40f68194810b00dc007800915de0e1401987bd003e002c30e85a5150636bc33f8d95010a0a1c1df8b9d05fa093c4bb8bf110fe280449383231a5a0d8c6848bcf0a3609ac134814b0ec2171c14081fb051a075c40b883b096212cc68880d90402077c5354087803e058c0074009801202b2015c6d10c2204846ca870f0542025a004c00f049e143401b87bf0be60e1433f801f136e002c3b58f61126a2e2c5f8889500560c8419181d103da033430380871ac60022043c01f001e002c3b58935021600dc3df85f3070a093c33f89b7010a413c04340ad806e003c3df85f3070a093c33f801f136e002c2d28977150a29643b58e59174e3b441df8935126624fc51781ed10fe2b943f680ad06c60d9488c80a919522a0c135814b0236021e43f8365029a0d8c5f8876b127e1fb41f183e1037e0ad4419885103f639e402b401b809a006c16c40478ed624d45c5802b17da021c7c28acf06060b9402340a59402122c44a40878e9e1dac49a8bf117160b547f58f850c060bd40c78324806f003c12785a5006e09cc286821905b6007c00582fd010e19e401980a505ae04ec13e85ff124a204c1df838711d2219444083231b0a0d8c74b80cd1ebe0a3c428832a810f003c127803705b20d74026801f00160bf42d282730a1a086416d8375124a20544088873117a21944188907087200ac16a80e5010e05540ac825b03d6072c0cb8101033a0d042c3822f0391021e0fe83951a5900de00f800f00161efc12785a5006e1db449a893b126624fc5f8887f163a2b943f680a5136e03843b0910f1b360ef40fc86f5020a225428680871d5a2a02082c5ff14be2c3c4e68c9d023e3422070c76d126a2fb46048bcf126630b449a8895037217fc94d8b5b035102963df88b8806f007c007800b0f7e093c2d28e63006e1d842e3910f1b360ef437a80e1136e402c540876b127610bc05240e1801e00dc88783bd0f7e366c2e38761003e002c5cf84ed014a1db201bc01f001e002c2d28bcf1cc6023200fc00f006e) (ReplayFast.packedGroup 6 0xa64286811d18fe078402e881b1166308406b40bf801202cc0278043049e02fc6fa810f179e1dac49a8b8b176e224c040810d18fe14843c98c6f24b6058c3c780d1018e1014350829903c205ec1d1882d014a121c8b6835f015d043e00580430b8e156c6dc80430ec200240598769126a2edc60e925a821b013c8e240bf801602cc065811908ae1da449a8bb7178a002405f87691276212c49a8bb712de28ac08e8c6f19f208a414880e982b2257205fca6304723b9c51c40b195ca30b40a4404f8012010c05980bf0ed224d449d8933127a2edc58e8ae5185a2fa402780b10182203c85080e881f70c140af40e99426295c1678a5a8183154c2d3925b0143002c3b08588809f002c00480bf0ed224cc6168ae50166010c12781e90436013c9338e95018203ec0dc8513014232cc70e80f701d20eea07dc00b016607a40048769126a2edc03d925a8183002405f876912662b9474a9267016625bc1548a2b00f609840dc40bf816600242138769126a2edc00590cd16c6496a059c00910f502c65318b3101572c645df408b9796002a02bc00b01d615bc787403f931602145424009801200fc045876c807f002402180d30156046c0198121024e093c02b803f02020c141df876d126a24ec49989271cf22c74572851b02ae006202bc11b0066048430381270e3a015c07c40ab8016002402180330242181c127834b0156085432f81e908de11b419b8b41021606a480540ab8012010c01981210c0e034c12780e1060a02a40c480f90166402c08540a980160d2c283866b0aea120c024848507ee24ac8668c58811724cc5728180805714340454019860a39141a180fb01e900260218033049e002400c8d6b14c2181c0554019808600cc00480b1049e012c3b68d6b0151002600480b100861d843e285c7007e00642a985470b4e4b7437580c12199006600c8043001200fc0198d6b0eda24d44498bb71716010c1278a1314ae28ac52c811d0a1a148c207879318e600ac29080c7053201f40ea81cf175500660058043001200fc2e387c50ec202c4019824f0cbe4b743b68935017e18c400c86a12112043200cc00b0b8e1d847ca8b5f0c26328c2a8801921320f42086c76d126a224c5db8b8b14c2295c52c811d0c0e1434291840f0f263494639860f0a420a6403e40bf8aa6151c2d386eb16bd002605880430066002405f810d03ce0286021824f0c0e1db44998ae5244a0284933410d8016085432f834b08de2d047ca8e230d42364a05fc0090232010c38e824f016635ac05f4067a286002a004c00b0162010c019865d0196012c0048043049e003c3b680a9126a24cc57290571c3900263e2824f0b8e314c0338185001103360428a16815324d45c58081001e02a452d40bf92de02fa01fc5c70f8a00fa05fc08514b102ce005856b0f8a1d842e3913711ae151a058c043015b00cc08840ab94b6028452b40a9926630b4530809b14b1025e00586c90c2206846e4875a80f7002c2d383bb012601ec10d409380de4332040c0bf12ed01ee00584270336350c1d9406192a6040202bc30501fe1db449a893b1266225458e8ae5185a145c28a8b1120b23de41e5822f01ea09643278e330dfe05c2021d249010d00de09b800a80530c6c005c07b0166093c0058057023e0b6c17b82d705fa010c01b82730c3a31f41fc894b129a254439e8c0f0c12182c43a89210fda03340fd822310760204305806104020d3c049802880c342ac03080938df6072a040c6bb0d7a0bd2021c0b30016015c17e807b05ae0b6c08f824f01260b142898097043202ac4a5894d10d221d445488f91026248482a8fad087232842fe86090c1607b405682c9087a0bbc021809f03de032441f825f13f20804324806080870b240f6821905ae047c35086bb0d7a190c0548081080a21044a784f70fee010c23040ad8bfa328417e843905b6047c21386410c86199435082dd0052097c37d81ee8157015c059800b18fa047a054c1ed04020cc431f40978bfe3d52049c0b30016015c17e807b05ae047c17b82db049e024c04b835b07e2038c16c81d115ba181c37b894b1026369c47c82cd0a360b9c6e082bd02b6215204bc0b30016015c08f813b022e21cc44b9118812702cc005805705fa01ec16b811f05ee0b6c1278219177e17fc35a8adf01ee252c4a6887511f23e344098921193607d428d85190a72088c0e540578166002c127805702ca049c085876b0a1a0bf449a893315ca30b421c809301f22d6c240812303dd024e059809702ca01ec082824f00ae042c286800b0ed6064c308803d0c3a0bf47b5893514022254054838701a605ac3b08093081e0404642855b02360454086409382ca02cc005807b012e1874082805702160bf4127850d1ed61dac49a8a01112a02a41c380d3072a182c5f88e9712762484093809305ea05ec60b883f04022ba467383bd015902a6305876b1276248417e8127174e02c476880cd04460a9401d810e80af025c059800b049e01ec0b28127020a1dac17e805701f2077c289815f007a18440b681010fde035202bc07b02ca0414059800b0ed624ec58e82fd049e24d45008903024e025c02b8387072a0e5c06983f1037e04840c98dc10a3607240fd81c30321015e0b280b300160bf403d876b12662b9421c893b163a049c04b8ed10162030c0cd810100ae)))) (q (q (ReplayFast.packedGroup 6 0x6a409586430186101421084b70ece037c49a893b205e2e2c58e85d518621492010c0510092005c02d81190ed224d449d8933127e2fb44258b1d15ca1fb401080250d6a1af48d48a8f146a144c0788cf9045205b40228243060e1fcc41e80be804b2fb40108bb702a219e45548a391526026436086bf002a27242ff8229122e195426d84410e06009415d82c702e605ea028c05b049e4cfa024c01700b600240598141038a0124127821100a21ad40898a8e80a3005c08c808c8093016c99f4017802e31ca021c76102ad005e0288009002e01a42af805b0086086c0af80490326171c14240498232002402d80170d420124034803f0d761a943b4893511262e2c5de82991516143423280848087002400b845700861d842e383aa8087002402d80170d42012408c806900a22ef43b4893b1096023c28689351716119414c80430d760e740bd87f5008a33e451f408f853225dc5428a2f073a1aec030c0e919f101460048017016607cc0dc40498abe02cc12783d90792028c0878171014e0edc0918bbb025a060c13a85490c860fdc06f401798e6005c028805b038a14340a88679023200fc35a86bb0d7a260c3b58bbd126a224c042402f8ec20254024802f036e1c3c3bd8b9f027e49ca028c00900b631cc12780b30d420544051827901560184028401780b6002405980e702820ebc04790cd0b4602ac0a58123110a31cc0a881490262094c0d581f908361a6434d8755002e03ca042c11918fe05d402e817b1166206461080b080cb28bc0898a3080c318640c3405b8012016c019808500ca04843e2813500da11f43aa819701f2035c303806081df110401240d781de38bc375810f01ae05dc0bf810680cb016c00487c508fa01b45e7803301660214033824f0e3a04643b48935127624cc5c58b1d185a02040008a2f14fa36bc5418229229e3dac30786550612096411e85b71c8d002e032800a8347068c00541cf999a002a077c0ef0015067e0cf800a8393084c00541b18362002a0e3c27b001506e6839800a835311bc0054017802e002a065c0cb001506961ed800a834311b4005419b958a002a0c9c41f001506260f4800a830b2d8c0054183871e002a0c0c3b9001505de188800a82e34a5400540318062002a03bc077001505060a0800a805b00b4005416b838e002a0b2c3bb0015020e041800a81bf037c00541639b92002a0afc6310015056e2e7800a82af1fa4005414b9b16002a0a4c391001505161e9800a827b1b140054137a3be002a098d181001504be90f800a82573ce400541239e1a002a08bc313001504568a6800a805300a4138410fa056002a086d02d0015041e7cb800a81f73e1c00540f79c2a002a076cbd7001503ae076800a81cf03ac00540d781ce002a069c32f001502fe0148202817b00a40ff40bb866e002a059c30f001502c601480d681570e9400540a7842e002a052c20f0015025e10a800a812b0d2c00540858012016c019824f0f8a11f40368bcf010a042c0938121017603e2042c0ad00b501b600581350f8a0c3c07590cd1b1646049228b9f0f562f3202dc08700160024187806d00ce1c7408c805b132e28fc53d8769012a0214545806904c22a6204ac00b00120c3c036806700b61da44998ae512762c7453d8a3f132e08a41308a990abe0f640068ab7229e055c95a8433086e152407b8347068a0f1c180400d801a002a021c119008501a600580eb226e4334214907680cf002c1a5821508de019a02dc06d0e3a046402b8069001600240368057019602540678a99179e265c51f8a8b0eda0ae437a8097156e016c1e3810708e10256005865d07b20f541d587551c5e49d4038406d810e1c7408c806d00d201b40058009061e1da449a8bb7219a169c2d18377074a09e41bd8bbb08ea0e048bf911702d203ca036c00b00121dac49a806d001b00341e480a3205609e42e74069932e2a2c03482ac80871434021407f80161b1405140218042262a02cc1a50015013e438894a80872c2c0118084807b002c6f588bf196900e60c1800a805722f45c585c3124900865bf862a8013013c010811b001203e460980d2803f110412c81451d5500663b68935126602c444a4009809e008408d8009020a034c0938043049e00ac080876f126a24ec499893f12422b943f680ab0216103c02c81d7060a007c50080a5003205ec03f809e8057002c02780d30086093c01c810b0eda143449a802b027a0c143328927112a04842fe803d1f2901660a5838b02ed00e65df80f704810086004804f020a034c0938043049e02fc07c802101f60402010c00b009e02fc07c80090086034c0828127049e115c04a810b02ba24d449d8933127e2fb45c58893124230b43f68b5b0042038406580a701a900860148c2d16b6144c2ff844d017a3344186802100b20e2c58582a700710256005804f012a02ca05fc043009e034c2e3855f0ed224cc5728a0d01ee1ea2015c02b049d02ce00581410279013e0058009009e02cc05f8769126a2e2c5db810f179e0454086410f821e00243b4893d17d2203c021824f1bea011c49a8bb701661d84086850d0f2631fc92d81630f1e0344063829902f604bc05241158a42496c3c784050c221a84321812b0c79043e0048043049e013c08c803f008e1da449a8893176e2e2c086850d08ca1e6401487930f1e) (q (ReplayFast.packedGroup 6 0x2e2c00b800901660034012c793070a1cfc0e3401f8002005c0048a8b00060b84866800f80de029c0864003812e197c0cf83830dd603ac09140018002003c0858767127e1fb449d8b1d124224cc49a8003020a007c127850d01c2049c012812102a239ec04240258002003c00f8003020a005c08d810b0ece24d4127850d01c217fc567803d127e1fb44998c2d12762c74623892117162fb40938029004a03e45ad834d01221bf40b0403d8a1a239a014c00101c2003c085801f000604143b38935126630b449f87ed049e14342ff8acf004a24ec58e889300521bec062818e8053000400f8003020a003c0858767127600f42998935049e00241ad8028807b2c7448580e08053079402a882d024900962ff824f002e046c5c5850d024e06344b6877b01f21d842e387b9077a119c69283070585003e001800101c20094007815102dd009600080e1000604143b4893b163a248449a890317da00241ad823b001e04840a881bf20be2bd459d8b4b045e0af469e80bc801f00040708003010e093c2ff8105002e046c3b48933185a24ec58e8127009203e4289847b159e242c183830900c9000e000800302420024007801f004a124c07c40258002005c08d81270a2603fc3b68019127624cc183835706122c74616847b0825007e0008086801f000401f4003800200cc04340018222007c001824f0cf20004639800f038900060008c72804702cc08b40018002005c3b3893517da302449f87ed126630b449d8b1d1096007c001824f0046009450e8a3515522a3c8d48e31008e11ec5ad8f91267205ec1168227107e02fc67840258002000c0118767126a24fc3f6893315ca24ec58e801f0d6a0092011c009002e02cc73786170c322efc1708144803f02b4001c0090006398c0e08001002e02cc55782e10079000e00f80030cf2008c0078a8a8047003400440038002005c1708009016631cc5de86a1070a06c48118bbb110a045a000c1110002093c33c8003001f1434004835b0ece2ef45858935073a0e6c0118b8b176e224c193878f096601740f088b3105a40241f681a6800700a40008033150a2b4c54040018222007c01480010cf2002438e8a8b00fe005c3b3893517da302449d8b1d11262edc5c5800906b6003c1938793019a04741cd85210f1e031c259807d069201740f080031c4e3f7c459882d00f2136402040018002007e3b48935176e4cfc3c740018a6619e4014871d003e1dac49a893b17da2e2c5db8893163a3024545850d0f261e3c14c8001064e3c7408e80c709660d24161817b17423f7c30f840d03aa228c06d865480831244057402998e6005c01486bb0d7a1ad450e898300822a3c3b3893b126624fc58e8ae5185a1fb499e824f0a2611ec5ad807301fe17ac2208019060e0c24160825905c63e42020c0290e3a0704024933e8053070433c80170052093c0198a2113162aa436085ff00922a4c3b38513126a24ec4998895176e2c745728c2d16b611ec00a8917008203fc183830903a60d5a024c009002e02cc73787610c2e06948668bbf005f3df40a44029a67e00240e0813d2199007e03f8008802f00bc03b8933185a24ec4258921002e03e40248051003e016c082812702320dc401480d50316098467c86fb00ae0402014c01f031200a2017c009003e01a400b805b005e00a602d80170ed224ec58e804902161434028801f020a00240598095012e032c014812b020203ec0618121032a0874624405180a201de00b815c80a3005c02880f90d4200a406a8049003e016c0828127023224ec49982610572212c61681010dfa1bec67c805780ae011408587f10f5a07aa028c0170d4200a402d801f001200be0288761016630740994029803e002404a809702e206a46ee401f802e016c3b4893517da24cc49f87ed005e035403b810512762484675818b0dea134404680f915ca2c74070812704522d2c01489c917fa07c41e38309003d023600b80e1010e1d842e387b9077a00a64a48e0d095e00a203bc017005e035402d8769127e1fb44998ae512762c7449a80e1020a049c35b86b900520ef41e283c70bfe08a403b8c8317fa03e437d84410602272203bc5ff035e320a014c01700b60414174812700120d6c7328173005100be03b802f009208ec02d80170ed224fc3f6893b163a2484499893501c204140938009016600e4085850d010b2fb42ff8539169638344928d25081a0c1c11f82231082072c14a80bc805f00bc03bc049002e03e4289805b0ed224cc616893b163a038408281270bfe242c4a9892502020c1c184807702161eb4032c25906ad00be00b80e10bfe1a8402d8151002e1da40248051001202cc01c810b0a1a041407086b90d6e24d44498b8b1266349449283071616148c0ce833b0ac616cc0174051802e021a024c017007f093c043402181ce433403780a70245005e639801700421dac49a8b8b11260204028800f007e1a9435d86bd177a02140244061823a0182024c05b009200840288bbd002e1dac49a8b8b010200fc032893b1096046453e80f1011d014600b80210ed624d45c58081049e014454581131531014602d8abc807f016c08c803e80430124010801700b6015c10d80510d4a079c016c02d2199014600b805b1472262c54980f114e9012601086a1002e016c00480b3012a062404b80cb02e2) (ReplayFast.packedGroup 6 0x3c16c86f708a60b740158007049e0b1428985ff006e4334143801317da2edc44a8943002a2102009c0030002002c00480290156086435a800f05b21bdc06c85ff123a006c16f878f0562004c4a6402b8012002c000800304321ad400782d90dee114c16e8007005202cc3b080dd0072154c2e38bbf21a23df40a490cc801f002c0008029016608642ff800f05ba0ba4114802b03da007c08b402b8012002c35a862717f6090a007c001001600240068007049e00ac1628513043217fc35a823b001e08dc07f802f059210f417789551cce22344a58357067242ac00a88e91082250a017c0010052001c2b3800f0166433401b82790156072465c838106f632340bc8b9f0f463cba015c001000e00a405987611c1e03dc5df90cd034a4c2c017402980020024005800d000e093c10c86b5027602d45b5838d077e0fbc11a894b129a251486b88ed11f2248443e8b4b0a720d8c0e68208804b056418e826309961602011c0010006002421380e300330614866400b8006000416b40038002005c127803305b2013401182c50a2600a40018025046e0064015813b026a002c3aa83671c5e043a015c009001a000413985130c0e0e343c886ed129625344a2895101a2031c46088cd1026241c22d80fd16b60c2c3808245036a099c2468686803300040018029002e00cc16c8607009a093c32f809700320bec05a81350eaa04bc5a040258002002400182730052005c1278023058a144c3e2803305b2181c026802505ba02e409d81350eaa035c164843d197e191c1ab802b11fa0c1c4a283271e5a0bc43c8839b062900960008009000609cc0148023002e00cc16c8607009a019c32f8097012a0bec0d080bb06a60e147d14003800200a402582c9002e093c01182c50a2600cc16c8607004a08dc07f83dd05160b74001813a807b00241c683c3029a0d92014c001001a005c1278023058a144c01982d90c0e013410c802904e604e401f80a9046e03fc00c8309007a252c4608875119a0abc2908cef12da2d6c105840d036500660008019001100fe000800d049e09cc28982d90c0e013416e8229007a252c476887511f2204c70c8fdb16ae19541848307081a032412c83c7068d00f63c7800880530004004800d0432005c1278023058a144c01982d90c0e013438e8025046e03fc145813b00520b2421e82eb0fbe0c241ab8307119623a44a288a5120633243ca80e507360e740314029802e02cc3e285070ace168c866810f1972323466b85fb079e05e47d240258002002400b824f00460b14289803305b2181c026806d06da04ec4a28fec8047000400480170f8a00cc16c8607009a093c23e813b071a008c13987910a1a0db44a2402383b2005a00cc88704e5005e00080068027241c846400f81ce05042b590cd02c614c433a8180801b000416d4009823e0006006824f0002005c004835b001e049c08d80130216008c082876d007a24d449d893d127e240c4908b1d17d21fb400c8121037e181c57a802920be08c414e81910d124b940e14019801e008c08280170236004c3b68933185a2b9449d8b1d126a0034127810b0a1a049c01280f912da2d6c07f91150bd600642208d25060e03d4111803b0ca100960008611001a010c0044023801e00340198025004603e2012c00f0026042c006876d126630b4090824f0a1a049c04d40238012124c0064013801e00240068001002e02cc00980f91cde00940b581c68027003c0118013037e003400b811b024e093c00085130eda03fc15c845101aa014c0804025803e0022009c009004600fa007c01700120034009800f049e0004059876d126a24ec49e893f17162edc58e8be90fda203c0f981c70186394419380ed142e2a0c5cf8fdb12c200a426481eb03b9004e0078009001a093c000801701661844019876b126a24cc49e893f17162b945f487ed03e6071c0618e5101da0ef45cf84c9008602041938a17150a05f44b08029008e42ac1188074801f000400b80090166003c0b5801f038d003e004800d0046005c12780010166007c0e3800f01d6025c01283cf0082004c0b390cc808303ac02c808302d2041a012c0230082002400680250002005c3b58935003e003c0298049049e24ec4b0893d17d2203c04b80b3038e03ac4998c2d1242240c5f0837b06fa09940f1814300a2144c34f847b025211cc2da8e3102b207dc1598055251201c421481cf0d420dc202acde100b101465498a91028e213a024c017143e288450c8f7b14290106004803f8002000c00f800f80120004006801705c2003c12780b3038e045c07580a5007e068c10f80b6807f093c059837b06fa0a0c05b808902d1009600b8009001a00040598e6f02d607cc0e340238002005c00480b3003e071c075809302ca3eec03880a704f2003c15882570045007e049810e801b021c00f800d2461007e00080090166007c3b48935176e2e2c0008017001202cc01f8041004a2a2a020c00d0002005c004807b219a025c08480ab0daa3a4c0a9852f022900fe30880b3014602ac13c8baf1b39007e0678c1c801b007c3b4893f0fda24f45f4893b163a24d44818bb70002005c0068997144e2adc303811d1fb63494014803f0dfe2df46e084d3087e0fd4341403f83d60dac6394029802e002405981bb078e017c1f183850186071a006c935176e))) (q (q (ReplayFast.packedGroup 5 0xb1421e8f1d04aa22f42da8b51185a36a48dd810280230004004813b016a0e341df92131789003e00180010012002c006800704e6001430e84570022038c16c800f0c0e0b740658237002e093c28688870f1e0c24183894b129a254446089070fda03946a5848d0912088c15f81cb0a4e42ac18a81bc8023000c000800b0012003422b800704e60014308801505ba0c7c1148017049e010c16280110f1e252c4a6887511f224846758ce706e2134400981ef04be221c077865480270f1c5e3401180060004006800900160014308831f002e010c16280b3000e00d412782dd05d209cc35086bd0d76004400d8155002600640d688bd108a2224193897119f1004e000800b000a184400382730dea1bec37e8697090e07ac00984490fda237200dc00b0002002416e82e9023a009c7c8401180060004004800b001a0b7418f8017000a184402186bb0d7a0b140598007006a093c0088019035a251442280608033002c006822905d20f1400c887511f2320c32b81fd0bd50066004800d00160f1446c891f12961cac08e80248023000c00480010016003435080050c220c7c00b8043058a02cc003803505ba08a437a86fb0dfa1a5c2438019002221d447c827f068e1d3c183823d0ca900460008009001a002c00b824f000e09cc46c8011002600ea00cc001001a002400586fd0df61aec35e82dd078e072c0f581590fe20474022894b109233e200ac00900020014308800704e61994045819b0d42101400b824f009e1e3a003c003000200340058009000a001c16c800f05ba014c0c482c9046e005420b82c4802b000400580030012005c00382d9000a003c16e81890dee038c3b085530b8e2efc2a38f7d086634bc47b8bb712061d146ea80c104ca0e140ad400f8012000c000800b05b2038c95b400780060014003800f043600b2007c005084e0062003c001000e00143088097031208dc00782c9002e0054162801b027602cc00f81c701a603ac0b280931f7601c412b820500b1006e006800b00120bbc85b4015a19a154c03580a0801f1994213819a800f00040048003000a1a84003831f0046008400f821b05c205941068030800f0004006800b00121aec35e86a1000a184404b81890116054c32182370592058c2028017049e39bc162851301fe10f417787df1e12223446787230e3e13dc6238b1d08923e44231865704620072002c00d000200240058219000e1ad42ff824f00520d6c0078273110e31e43c78309060e103420a894b129a251411f800511f2248448382b7110621644598539036a004c24886f720be081a009c50d033245b2007c00b0002002400682190d6a) (ReplayFast.packedGroup 3 0x93c286878f1e82252c46088f90efe34ba002c0010012001404b8003000e09cc00b824f0a1a1e3c4a588c1002202cc00680950256027409b400d8012002c0068001002e093c00880030f1e252c0028611001e0b2411b82ef00860b12008c00b00020024006800f0592000c00382730f1e25344908371013e251443e850d027602d4008836d07de00f40ed8609029d000e001800b00120004007800704e6001435080e30c22004c16e801704360ba4114824f0c7e18f40f684050486211c5c58f1c8027000c0048001001a001407186110d42003c164800704e6025c3218405096e005c127869d0d2e099437a80110086)) (q (ReplayFast.packedGroup 1 0x1c139800f0592000c0068017000a093c16e878f129625344608849124233e4675845d1e39003600080090016000c00782c9000e09cc16c80170dee) (ReplayFast.packedGroup 0 0x480010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466245 : (runProg 6 (evenMask 217) (s2466245,get4 s2466245 0) p2466245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h48 h51 h52 h58 h59 h61 h63 h64 h91 h105 h110 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466245 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3378,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z4008,Z868,Z868⟩,(R u65 Z1685 65),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z303 71),Z3593,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z4116,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1849,Z2707⟩,⟨⟨(R u27 Z486 27),Z3801,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u57 Z1225 57),(R u112 Z2045 112),(R u51 Z2819 51)⟩,⟨⟨(R u70 Z670 70),Z3922,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1479 u125 125),(R (R Z2297 u46 46) u61 61),Z3098⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3434,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z900 27),Z4028,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1725,Z2551⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3644,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z4137,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1892,Z2753⟩,⟨⟨Z538,Z3829,Z538,Z538⟩,(R (R Z1291 u28 28) u58 58),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2863⟩,⟨⟨Z709,Z3942,Z709,Z709⟩,Z1500,(R u110 Z2365 110),Z3242⟩⟩,⟨⟨⟨Z161,Z3495,Z161,Z161⟩,⟨Z957,Z4049,Z957,Z957⟩,(R u51 Z1760 51),(R Z2591 u122 122)⟩,⟨⟨(R Z417 u105 105),Z3710,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1126 7),(R Z4166 u63 63),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1947 70),Z2771⟩,⟨⟨Z579,Z3866,Z579,Z579⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z2906⟩,⟨⟨(R u112 Z769 112),Z3966,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1536 32),(R u112 Z2411 112),Z3295⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3547,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1002,Z4085,Z1002,Z1002⟩,(R Z1822 u52 52),Z2687⟩,⟨⟨Z451,Z3754,Z451,Z451⟩,(R u32 Z1168 32),(R u71 Z1993 71),Z2793⟩,⟨⟨Z619,Z3902,Z619,Z619⟩,Z1449,Z2257,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z828 65),Z3984,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u112 (R u110 Z2463 110) 112),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z4012,Z875,Z875⟩,Z1696,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 Z311 71),Z3614,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4121,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1860,(R Z2726 u61 61)⟩,⟨⟨Z496,Z3810,Z496,Z496⟩,(R u57 (R u27 Z1232 27) 57),Z2060,Z2836⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3930,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u32 Z1483 32),(R u110 Z2304 110),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3443,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4032,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1736,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z376 1),Z3654,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1099 70),Z4149,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1902 u69 69),Z2757⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3837,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1297,(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z723 71),Z3946,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1514,(R u112 (R u110 Z2369 110) 112),Z3254⟩⟩,⟨⟨⟨Z187,Z3510,Z187,Z187⟩,⟨(R (R Z977 u28 28) u52 52),Z4054,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1774,(R u51 Z2607 51)⟩,⟨⟨Z427,Z3716,Z427,Z427⟩,(R u71 Z1139 71),Z1958,Z2780⟩,⟨⟨Z586,Z3875,Z586,Z586⟩,(R (R u27 Z1348 27) u59 59),(R Z2218 u105 105),Z2910⟩,⟨⟨Z792,Z3972,Z792,Z792⟩,(R u27 Z1545 27),(R u112 Z2415 112),(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3566,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1019,(R Z4089 u63 63),Z1019,Z1019⟩,Z1828,Z2691⟩,⟨⟨Z460,Z3775,Z460,Z460⟩,(R u32 Z1181 32),(R u71 Z2000 71),Z2800⟩,⟨⟨(R Z628 u69 69),Z3906,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1453 u61 61),(R u112 Z2261 112),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z837 65),Z3992,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1640,(R u112 Z2470 112),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3403,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z4016,Z882,Z882⟩,Z1705,(R u121 Z2519 121)⟩,⟨⟨Z315,Z3619,Z315,Z315⟩,⟨(R u6 Z1071 6),Z4127,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1875 u5 5),Z2739⟩,⟨⟨(R Z521 u91 91),Z3818,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u121 Z1251 121),(R u57 Z2074 57),Z2847⟩,⟨⟨(R u7 Z691 7),Z3934,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1488,(R u112 (R u110 Z2356 110) 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3467,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4038,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1745,Z2571⟩,⟨⟨(R u1 Z386 1),Z3665,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1105,Z4158,Z1105,Z1105⟩,(R u6 Z1921 6),Z2761⟩,⟨⟨Z565,Z3854,Z565,Z565⟩,(R Z1318 u122 122),(R (R Z2167 u105 105) u122 122),Z2890⟩,⟨⟨(R u71 Z730 71),Z3955,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1526,(R u110 Z2380 110),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3517,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z992,Z4060,Z992,Z992⟩,(R Z1796 u115 115),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z434,Z3722,Z434,Z434⟩,(R u71 Z1148 71),(R u7 Z1968 7),Z2784⟩,⟨⟨(R Z601 u5 5),Z3879,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1421,(R Z2222 u105 105),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z802 1),Z3976,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1581 u91 91) u96 96),Z2420,Z3317⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3572,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1032,Z4106,Z1032,Z1032⟩,Z1837,(R Z2695 u115 115)⟩,⟨⟨Z469,Z3782,Z469,Z469⟩,Z1202,Z2005,Z2804⟩,⟨⟨(R u6 Z644 6),Z3912,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1460,Z2265,Z3083⟩,⟨⟨Z849,Z3996,Z849,Z849⟩,(R u1 Z1650 1),(R u112 (R u110 Z2474 110) 112),Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3415,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z4022,Z892,Z892⟩,Z1716,(R u121 Z2532 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3633,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1077 6),(R Z4131 u63 63),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1884,(R Z2748 u125 125)⟩,⟨⟨Z527,Z3825,Z527,Z527⟩,(R Z1263 u91 91),(R u57 Z2081 57),(R Z2857 u115 115)⟩,⟨⟨(R u7 Z701 7),(R Z3938 u63 63),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1494 32),(R u110 Z2360 110),(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3473,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z950 u91 91) u115 115),Z4044,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1751,Z2583⟩,⟨⟨(R u65 Z402 65),Z3691,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1118 7),Z4162,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u110 (R u70 Z1940 70) 110),Z2766⟩,⟨⟨Z575,Z3861,Z575,Z575⟩,(R u27 Z1333 27),Z2188,Z2897⟩,⟨⟨(R u32 Z742 32),Z3959,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1531 u96 96),(R (R Z2406 u48 48) u63 63),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3524,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z998,Z4079,Z998,Z998⟩,Z1800,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z443,Z3737,Z443,Z443⟩,(R u71 Z1155 71),(R u7 Z1976 7),Z2788⟩,⟨⟨Z612,Z3898,Z612,Z612⟩,(R (R Z1426 u91 91) u96 96),Z2253,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z809 1),Z3980,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1589 32),Z2425,Z3321⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3578,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1039,Z4111,Z1039,Z1039⟩,Z1844,Z2700⟩,⟨⟨(R u27 Z477 27),Z3787,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1215 u96 96),Z2023,Z2809⟩,⟨⟨(R u70 Z661 70),Z3918,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1471,Z2269,Z3088⟩,⟨⟨Z858,Z4002,Z858,Z858⟩,(R u65 Z1673 65),(R u112 Z2481 112),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3380,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z870,Z4009,Z870,Z870⟩,(R Z1687 u105 105),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z308 71),Z3596,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),Z4118,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1850,(R Z2721 u61 61)⟩,⟨⟨Z487,Z3803,Z487,Z487⟩,(R u57 Z1226 57),(R u112 Z2048 112),(R Z2830 u63 63)⟩,⟨⟨(R u70 Z673 70),Z3925,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1480 u125 125),(R (R Z2299 u46 46) u61 61),(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3437,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u51 Z902 51),Z4029,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1727,Z2560⟩,⟨⟨Z368,Z3645,Z368,Z368⟩,⟨(R u70 Z1093 70),Z4138,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1895,Z2754⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3830,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1292 u28 28) u58 58),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2875⟩,⟨⟨(R u71 Z714 71),Z3943,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1506,(R u112 (R u110 Z2366 110) 112),Z3244⟩⟩,⟨⟨⟨Z162,Z3496,Z162,Z162⟩,⟨(R (R Z973 u28 28) u52 52),Z4051,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u51 Z1763 51),(R Z2592 u122 122)⟩,⟨⟨Z421,Z3712,Z421,Z421⟩,⟨(R u7 Z1127 7),(R Z4167 u63 63),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u110 (R u70 Z1949 70) 110),Z2776⟩,⟨⟨Z580,Z3868,Z580,Z580⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z2196 u59 59),Z2907⟩,⟨⟨(R u112 Z772 112),Z3969,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1537 32),(R u112 Z2412 112),(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3548,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1003,Z4086,Z1003,Z1003⟩,(R (R Z1823 u44 44) u52 52),Z2688⟩,⟨⟨Z453,Z3756,Z453,Z453⟩,(R u32 Z1172 32),(R u71 Z1994 71),Z2794⟩,⟨⟨Z622,Z3903,Z622,Z622⟩,(R Z1450 u61 61),Z2258,(R (R Z3050 u91 91) u115 115)⟩,⟨⟨(R u65 Z830 65),Z3987,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u112 (R u110 Z2464 110) 112),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,(R Z4013 u63 63),Z876,Z876⟩,Z1698,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z312 71),Z3615,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),(R Z4122 u63 63),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1866,Z2729⟩,⟨⟨Z504,Z3813,Z504,Z504⟩,(R u57 Z1234 57),(R u57 Z2067 57),Z2840⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3931,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R u32 Z1484 32),(R u110 Z2306 110),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3445,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z909 27),Z4034,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1741,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z377 1),Z3656,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1100 70),Z4150,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1912 6),Z2758⟩,⟨⟨Z554,Z3839,Z554,Z554⟩,Z1300,(R u110 Z2154 110),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3948,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1516,(R u112 (R u110 Z2371 110) 112),Z3255⟩⟩,⟨⟨⟨Z188,Z3512,Z188,Z188⟩,⟨Z988,Z4056,Z988,Z988⟩,Z1777,(R u51 Z2610 51)⟩,⟨⟨Z428,Z3718,Z428,Z428⟩,(R u71 Z1142 71),(R u7 Z1962 7),Z2781⟩,⟨⟨Z590,Z3876,Z590,Z590⟩,Z1415,(R Z2219 u105 105),Z2911⟩,⟨⟨(R u1 Z795 1),Z3973,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1546 27),(R u112 Z2416 112),(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3568,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z4102,Z1022,Z1022⟩,Z1829,Z2692⟩,⟨⟨Z463,Z3776,Z463,Z463⟩,Z1186,(R u71 Z2002 71),Z2801⟩,⟨⟨Z633,Z3907,Z633,Z633⟩,Z1455,(R u112 Z2262 112),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z840,Z3993,Z840,Z840⟩,(R u1 Z1644 1),(R u112 Z2471 112),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3408,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z4018,Z884,Z884⟩,Z1707,(R u121 Z2522 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3620,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1073 6),Z4128,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1879,Z2742⟩,⟨⟨(R Z524 u91 91),Z3821,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u121 Z1252 121),(R u57 Z2076 57),(R Z2853 u115 115)⟩,⟨⟨(R u7 Z694 7),Z3935,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1490,(R u112 (R u110 Z2357 110) 112),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3469,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z4039,Z925,Z925⟩,Z1746,Z2577⟩,⟨⟨Z391,Z3670,Z391,Z391⟩,⟨Z1110,Z4159,Z1110,Z1110⟩,(R u6 Z1924 6),Z2762⟩,⟨⟨Z569,Z3858,Z569,Z569⟩,(R Z1319 u122 122),Z2170,Z2891⟩,⟨⟨(R u71 Z732 71),Z3956,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1528 u96 96),Z2382,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3519,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z993,Z4061,Z993,Z993⟩,(R Z1797 u115 115),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨Z437,Z3724,Z437,Z437⟩,(R u71 Z1150 71),(R u7 Z1971 7),Z2785⟩,⟨⟨(R Z602 u5 5),Z3881,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1422 u91 91) u96 96),(R u112 Z2250 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z804 1),(R Z3977 u63 63),(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1582 u91 91) u96 96),Z2421,Z3318⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3574,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1034,Z4108,Z1034,Z1034⟩,Z1839,(R Z2696 u115 115)⟩,⟨⟨Z472,Z3783,Z472,Z472⟩,(R Z1210 u96 96),Z2011,Z2805⟩,⟨⟨(R u6 Z647 6),Z3915,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1465,(R u112 Z2266 112),Z3085⟩,⟨⟨Z850,Z3997,Z850,Z850⟩,(R u1 Z1655 1),(R u112 (R u110 Z2475 110) 112),Z3352⟩⟩⟩,⟨⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨Z894,Z4023,Z894,Z894⟩,Z1721,(R Z2537 u115 115)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3635,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1079,Z4133,Z1079,Z1079⟩,Z1886,(R Z2750 u125 125)⟩,⟨⟨Z528,Z3826,Z528,Z528⟩,Z1269,(R u57 Z2083 57),(R Z2858 u115 115)⟩,⟨⟨(R u7 Z703 7),Z3939,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1496 32),(R u110 Z2361 110),(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3488,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z4045,Z951,Z951⟩,(R u51 Z1752 51),Z2586⟩,⟨⟨(R u65 Z405 65),Z3696,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),Z4163,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1941 70),Z2767⟩,⟨⟨Z576,Z3862,Z576,Z576⟩,(R u27 Z1334 27),(R (R Z2191 u44 44) u59 59),Z2902⟩,⟨⟨(R u32 Z745 32),Z3960,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1533 u96 96),(R (R Z2407 u48 48) u63 63),Z3291⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3531,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z999,Z4080,Z999,Z999⟩,Z1803,Z2684⟩,⟨⟨Z446,Z3739,Z446,Z446⟩,(R u71 Z1156 71),(R u7 Z1977 7),Z2790⟩,⟨⟨Z613,Z3899,Z613,Z613⟩,Z1428,(R u112 Z2254 112),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3981,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1590 32),Z2427,Z3323⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3579,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,(R Z4112 u63 63),Z1041,Z1041⟩,Z1846,Z2703⟩,⟨⟨(R u27 Z480 27),Z3789,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1216,(R Z2033 u48 48),(R u51 Z2812 51)⟩,⟨⟨(R u70 Z664 70),Z3919,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1476 u125 125),Z2273,Z3095⟩,⟨⟨Z860,Z4005,Z860,Z860⟩,(R u65 Z1676 65),(R u112 Z2486 112),Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3382,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z4010,Z872,Z872⟩,Z1693,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z309 71),Z3602,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1056 u69 69),Z4119,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1851,(R Z2722 u61 61)⟩,⟨⟨(R u27 Z490 27),Z3805,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 (R u27 Z1229 27) 57),(R u112 Z2051 112),Z2834⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3926,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1481,(R (R Z2301 u46 46) u61 61),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3439,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z903 27),Z4030,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1731,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z370 1),Z3652,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),(R Z4139 u63 63),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1900 u69 69),Z2755⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3833,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3944,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1512,(R u112 (R u110 Z2367 110) 112),Z3245⟩⟩,⟨⟨⟨Z163,Z3508,Z163,Z163⟩,⟨(R (R Z975 u28 28) u52 52),Z4052,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1768,(R Z2593 u122 122)⟩,⟨⟨Z424,Z3713,Z424,Z424⟩,(R u7 Z1129 7),(R u70 Z1950 70),Z2777⟩,⟨⟨Z583,Z3873,Z583,Z583⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2214,Z2908⟩,⟨⟨(R u112 Z778 112),Z3970,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 (R u27 Z1539 27) 32),(R u112 Z2413 112),(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3563,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z4087,Z1004,Z1004⟩,(R (R Z1824 u44 44) u52 52),Z2689⟩,⟨⟨Z457,Z3757,Z457,Z457⟩,(R u32 Z1174 32),(R u71 Z1997 71),Z2796⟩,⟨⟨Z625,Z3904,Z625,Z625⟩,(R Z1451 u61 61),Z2259,Z3052⟩,⟨⟨(R u65 Z832 65),Z3988,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u112 (R u110 Z2465 110) 112),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,(R Z4014 u63 63),Z878,Z878⟩,Z1701,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z313 71),Z3616,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z4123,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1869,Z2736⟩,⟨⟨Z507,Z3816,Z507,Z507⟩,(R u57 Z1235 57),(R u57 Z2070 57),Z2841⟩,⟨⟨Z686,Z3932,Z686,Z686⟩,(R u32 Z1485 32),(R u110 Z2311 110),Z3158⟩⟩,⟨⟨⟨Z88,Z3446,Z88,Z88⟩,⟨(R u51 Z911 51),Z4036,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1742,Z2568⟩,⟨⟨(R u1 Z379 1),Z3658,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1102 70),Z4151,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1915 6),Z2759⟩,⟨⟨Z556,Z3840,Z556,Z556⟩,Z1307,(R u110 Z2156 110),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3951,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1517,(R u110 Z2372 110),Z3256⟩⟩,⟨⟨⟨Z189,Z3514,Z189,Z189⟩,⟨Z990,Z4058,Z990,Z990⟩,Z1783,(R u51 Z2613 51)⟩,⟨⟨Z431,Z3719,Z431,Z431⟩,(R u71 Z1144 71),(R u7 Z1965 7),Z2782⟩,⟨⟨Z596,Z3877,Z596,Z596⟩,Z1416,(R Z2220 u105 105),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z798 1),Z3974,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1575,(R u112 Z2418 112),(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3569,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4103,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1831,Z2693⟩,⟨⟨Z466,Z3778,Z466,Z466⟩,Z1193,(R u71 Z2003 71),Z2802⟩,⟨⟨(R u6 Z635 6),Z3908,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1457,Z2263,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z845,Z3994,Z845,Z845⟩,(R u1 Z1647 1),(R u112 (R u110 Z2472 110) 112),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3410,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,Z4020,Z886,Z886⟩,Z1710,(R u121 Z2523 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3627,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1074 6),Z4129,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1881,Z2745⟩,⟨⟨(R Z525 u91 91),Z3823,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u121 Z1260 121),(R u57 Z2078 57),(R Z2854 u115 115)⟩,⟨⟨(R u7 Z695 7),Z3936,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1492 32),(R u112 (R u110 Z2358 110) 112),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3470,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z948 u91 91) u115 115),Z4041,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1748,Z2579⟩,⟨⟨(R u65 Z396 65),Z3689,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z4160,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1935 70),Z2764⟩,⟨⟨Z570,Z3859,Z570,Z570⟩,(R Z1320 u122 122),Z2181,Z2892⟩,⟨⟨Z735,Z3957,Z735,Z735⟩,(R Z1529 u96 96),Z2393,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3521,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z994,(R Z4062 u63 63),Z994,Z994⟩,(R Z1798 u115 115),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z440,Z3733,Z440,Z440⟩,(R u71 Z1152 71),(R u7 Z1973 7),Z2786⟩,⟨⟨Z609,Z3896,Z609,Z609⟩,(R (R Z1423 u91 91) u96 96),Z2251,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z806 1),(R Z3978 u63 63),(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1583 u91 91) u96 96),Z2422,Z3319⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3575,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,Z4109,Z1035,Z1035⟩,Z1840,(R Z2697 u115 115)⟩,⟨⟨Z473,Z3784,Z473,Z473⟩,(R Z1213 u96 96),Z2014,Z2806⟩,⟨⟨(R u6 Z650 6),Z3916,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1466,(R u112 Z2267 112),Z3086⟩,⟨⟨Z854,Z3998,Z854,Z854⟩,Z1661,(R u112 (R u110 Z2476 110) 112),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3427,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z895,Z4025,Z895,Z895⟩,Z1722,Z2541⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3639,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z4135,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1889,(R Z2751 u125 125)⟩,⟨⟨Z529,Z3827,Z529,Z529⟩,Z1275,Z2117,Z2859⟩,⟨⟨(R u7 Z704 7),Z3940,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1497 32),(R u110 Z2362 110),(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3489,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z4046,Z952,Z952⟩,(R u51 Z1754 51),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z408 65),Z3707,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1122 7),(R Z4164 u63 63),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1944 70),Z2768⟩,⟨⟨Z577,Z3863,Z577,Z577⟩,(R u27 Z1336 27),(R (R Z2193 u44 44) u59 59),Z2903⟩,⟨⟨(R u32 Z751 32),Z3962,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1534,(R u112 Z2409 112),Z3292⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3545,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1000,Z4081,Z1000,Z1000⟩,Z1812,Z2685⟩,⟨⟨Z448,Z3741,Z448,Z448⟩,Z1158,(R u7 Z1978 7),Z2791⟩,⟨⟨Z616,Z3900,Z616,Z616⟩,Z1433,(R u112 Z2255 112),(R u121 Z3026 121)⟩,⟨⟨(R u65 Z824 65),Z3982,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1595 32),Z2434,Z3325⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3589,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,Z4113,Z1045,Z1045⟩,Z1847,Z2704⟩,⟨⟨Z481,Z3791,Z481,Z481⟩,(R u57 (R u27 Z1220 27) 57),(R Z2035 u48 48),(R u51 Z2813 51)⟩,⟨⟨(R u70 Z667 70),Z3920,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1477 u125 125),Z2276,Z3096⟩,⟨⟨Z863,Z4006,Z863,Z863⟩,(R u65 Z1679 65),Z2488,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z4011,Z873,Z873⟩,Z1695,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u71 Z310 71),Z3613,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4120,Z1057,Z1057⟩,Z1852,(R Z2725 u61 61)⟩,⟨⟨(R u27 Z493 27),Z3806,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 (R u27 Z1231 27) 57),(R u112 Z2054 112),Z2835⟩,⟨⟨(R u70 Z676 70),Z3929,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1482 32),(R Z2302 u61 61),(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3441,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u51 Z905 51),(R Z4031 u63 63),(R u51 Z905 51),(R u51 Z905 51)⟩,Z1733,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z373 1),Z3653,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z4148,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1901 u69 69),Z2756⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3835,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1296,(R (R Z2142 u46 46) u58 58),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3945,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,(R u112 (R u110 Z2368 110) 112),Z3247⟩⟩,⟨⟨⟨Z164,Z3509,Z164,Z164⟩,⟨(R (R Z976 u28 28) u52 52),Z4053,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1773,(R u51 Z2606 51)⟩,⟨⟨Z425,Z3715,Z425,Z425⟩,(R u7 Z1130 7),(R u110 (R u70 Z1951 70) 110),Z2778⟩,⟨⟨Z584,Z3874,Z584,Z584⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R Z2217 u105 105),Z2909⟩,⟨⟨(R Z786 u96 96),Z3971,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 (R u27 Z1540 27) 32),(R u112 Z2414 112),Z3301⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3564,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1013,Z4088,Z1013,Z1013⟩,(R (R Z1825 u44 44) u52 52),Z2690⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,(R u32 Z1178 32),(R u71 Z1999 71),Z2797⟩,⟨⟨(R Z627 u69 69),Z3905,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1452 u61 61),(R u112 Z2260 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z835 65),Z3991,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u112 Z2466 112),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3390,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z4015,Z880,Z880⟩,Z1704,(R u57 Z2506 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3617,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z4125,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1874 u5 5),Z2738⟩,⟨⟨Z513,Z3817,Z513,Z513⟩,(R u121 Z1249 121),(R u57 Z2072 57),Z2846⟩,⟨⟨(R u7 Z688 7),Z3933,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1487,(R (R Z2328 u105 105) u125 125),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3458,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4037,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1744,Z2570⟩,⟨⟨(R u1 Z385 1),Z3661,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),(R Z4152 u63 63),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1918 6),Z2760⟩,⟨⟨Z559,Z3841,Z559,Z559⟩,(R Z1317 u122 122),(R u110 Z2161 110),Z2886⟩,⟨⟨(R u71 Z729 71),Z3952,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1525,(R u110 Z2374 110),Z3257⟩⟩,⟨⟨⟨Z190,Z3515,Z190,Z190⟩,⟨Z991,Z4059,Z991,Z991⟩,(R Z1795 u115 115),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z433,Z3721,Z433,Z433⟩,(R u71 Z1146 71),(R u7 Z1967 7),Z2783⟩,⟨⟨Z599,Z3878,Z599,Z599⟩,Z1417,Z2221,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z800 1),Z3975,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1576,Z2419,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3570,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z4104,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1833,(R Z2694 u115 115)⟩,⟨⟨Z468,Z3780,Z468,Z468⟩,Z1196,(R u71 Z2004 71),Z2803⟩,⟨⟨(R u6 Z638 6),Z3911,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1459,Z2264,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z847,Z3995,Z847,Z847⟩,(R u1 Z1649 1),(R u112 (R u110 Z2473 110) 112),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z4021,Z889,Z889⟩,Z1715,(R u121 Z2531 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3629,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1076 6),Z4130,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1883,(R Z2747 u125 125)⟩,⟨⟨(R Z526 u91 91),Z3824,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u121 Z1261 121),(R u57 Z2080 57),(R Z2855 u115 115)⟩,⟨⟨(R u7 Z697 7),(R Z3937 u63 63),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1493 32),(R u112 (R u110 Z2359 110) 112),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3472,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z949 u91 91) u115 115),Z4043,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u51 Z1749 51),Z2580⟩,⟨⟨(R u65 Z399 65),Z3690,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),(R Z4161 u63 63),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1938 70),Z2765⟩,⟨⟨Z574,Z3860,Z574,Z574⟩,(R Z1321 u122 122),Z2185,Z2896⟩,⟨⟨Z739,Z3958,Z739,Z739⟩,(R Z1530 u96 96),Z2395,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3522,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z995,Z4078,Z995,Z995⟩,Z1799,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z442,Z3735,Z442,Z442⟩,(R u71 Z1153 71),(R u7 Z1974 7),Z2787⟩,⟨⟨Z610,Z3897,Z610,Z610⟩,(R (R Z1424 u91 91) u96 96),Z2252,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z808 1),Z3979,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1585 u91 91) u96 96),Z2424,Z3320⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3577,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1037,Z4110,Z1037,Z1037⟩,Z1841,(R Z2698 u115 115)⟩,⟨⟨Z474,Z3786,Z474,Z474⟩,(R Z1214 u96 96),Z2017,(R u51 Z2807 51)⟩,⟨⟨(R Z656 u46 46),Z3917,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1468,(R u112 Z2268 112),Z3087⟩,⟨⟨Z856,Z4001,Z856,Z856⟩,(R u65 Z1670 65),(R u112 (R u110 Z2477 110) 112),Z3357⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3433,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z4027,Z898,Z898⟩,Z1724,Z2547⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3641,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z4136,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1890,(R Z2752 u125 125)⟩,⟨⟨Z532,Z3828,Z532,Z532⟩,Z1277,Z2126,Z2862⟩,⟨⟨(R u7 Z706 7),Z3941,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1499,(R u110 Z2363 110),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨Z954,(R Z4047 u63 63),Z954,Z954⟩,(R u51 Z1758 51),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z411 65),Z3708,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1124 7),Z4165,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u110 (R u70 Z1946 70) 110),Z2770⟩,⟨⟨Z578,Z3864,Z578,Z578⟩,(R u27 Z1339 27),(R (R Z2194 u44 44) u59 59),Z2904⟩,⟨⟨(R Z761 u48 48),Z3965,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 (R u27 Z1535 27) 32),(R u112 Z2410 112),(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3546,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1001,Z4083,Z1001,Z1001⟩,(R (R Z1820 u44 44) u52 52),Z2686⟩,⟨⟨Z450,Z3752,Z450,Z450⟩,Z1163,(R u71 Z1991 71),Z2792⟩,⟨⟨Z618,Z3901,Z618,Z618⟩,Z1434,(R u112 Z2256 112),(R u121 Z3028 121)⟩,⟨⟨(R u65 Z826 65),Z3983,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 (R Z1608 u28 28) 32),(R u112 (R u110 Z2462 110) 112),Z3326⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3591,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1048,Z4114,Z1048,Z1048⟩,Z1848,Z2706⟩,⟨⟨(R u27 Z484 27),Z3792,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 Z1223 57),(R u112 Z2042 112),(R u51 Z2818 51)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3921,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R Z1478 u125 125),Z2294,Z3097⟩,⟨⟨Z866,Z4007,Z866,Z866⟩,(R u65 Z1682 65),(R u57 (R u51 Z2490 51) 57),Z3376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466245 ok2466245)
