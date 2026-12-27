import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2466245 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473761) (lf 286739) (lf 286739)) (lf 1333088032240467976) (lf 1477220814650114056) (lf 9298240007368015970476)) (node (node (lf 1695879) (lf 1105925) (lf 1695879) (lf 1695879)) (lf 7449600047) (lf 62127843434569) (lf 3080313)) (node (node (lf 119307280490633) (lf 17046683655) (lf 119307280490633) (lf 119307280490633)) (lf 101716906541208) (lf 1135028616763703500) (lf 3383707)) (node (node (lf 2214846489) (lf 138550545711156) (lf 2214846489) (lf 2214846489)) (lf 4228341807) (lf 136904835899561) (lf 3522869))) (node (node (node (lf 303109) (lf 3359083) (lf 303109) (lf 303109)) (lf 58827831861283) (lf 120410416439491) (lf 69826438324303)) (node (node (lf 1812111379) (lf 14227767301) (lf 1812111379) (lf 1812111379)) (lf 7583703087) (lf 1761427) (lf 208915598770236)) (node (node (lf 120409073885339) (lf 14630469649) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 140202699579599) (lf 3326223)) (node (node (lf 6644129827) (lf 15704342600) (lf 6644129827) (lf 6644129827)) (lf 175926021685280) (lf 13355929156955920744490) (lf 3408193))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 15906480331) (lf 1974385)) (node (node (lf 29139004497941) (lf 17046683653) (lf 29139004497941) (lf 29139004497941)) (lf 417811) (lf 990910679573102740) (lf 1720444884026638398)) (node (node (lf 10537361557) (lf 102264782405656) (lf 10537361557) (lf 10537361557)) (lf 68723570860077) (lf 811075) (lf 3195163)) (node (node (lf 88255274378863047984037892) (lf 16107880560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1613893) (lf 59930565189677) (lf 3408201))) (node (node (node (lf 1679505) (lf 3187075) (lf 1679505) (lf 1679505)) (lf 12685025453) (lf 6375989319) (lf 141303419347121)) (node (node (lf 7822230220957683957892) (lf 14227767303) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101167217803412) (lf 122610379350219) (lf 141304291885296)) (node (node (lf 6375596059) (lf 119858042454056) (lf 6375596059) (lf 6375596059)) (lf 139100905971869) (lf 130307497435301) (lf 3522857)) (node (node (lf 2751782947) (lf 136355146301546) (lf 2751782947) (lf 2751782947)) (lf 1026932878448541828) (lf 139104396091627) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (lf 101716705222821) (lf 43435877294147) (lf 7584211051)) (node (node (lf 927837191354318982) (lf 1089553) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040468655) (lf 7583965261) (lf 141303956054201)) (node (node (lf 7969822190145161576584) (lf 11274616849) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 1826911) (lf 3326217)) (node (node (lf 270361) (lf 14362820666) (lf 270361) (lf 270361)) (lf 69823216705567) (lf 131957033566376) (lf 3473719))) (node (node (node (lf 1351813) (lf 3178861) (lf 1351813) (lf 1351813)) (lf 102816082665643) (lf 981897982156300482) (lf 110621361578709332567638062)) (node (node (lf 10109040946669330530323) (lf 14630469637) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 7583703081) (lf 1744981) (lf 141304224522429)) (node (node (lf 837756402579759250) (lf 15704342545) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637210) (lf 1144036915261587614) (lf 3227925)) (node (node (lf 11476983971) (lf 17046683720) (lf 11476983971) (lf 11476983971)) (lf 1597507) (lf 130857723322570) (lf 3522881))) (node (node (node (lf 6198790635083801870468) (lf 3424627) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703013) (lf 14832738501) (lf 62129722499121)) (node (node (lf 83417800140907063963435012) (lf 1105937) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661834773) (lf 136903762043093) (lf 141304358756543)) (node (node (lf 12684894365) (lf 119856968712216) (lf 12684894365) (lf 12684894365)) (lf 8389107765) (lf 1876069) (lf 3522845)) (node (node (lf 125905424130211) (lf 125358956118106) (lf 125905424130211) (lf 125905424130211)) (lf 55530505150531) (lf 62129722662989) (lf 3162443))) (node (node (node (lf 1417373) (lf 3416479) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 14027448523) (lf 9445818464107210014928)) (node (node (lf 2080563219) (lf 14630469639) (lf 2080563219) (lf 2080563219)) (lf 3422871575) (lf 121510733373595) (lf 3187075)) (node (node (lf 10805829783) (lf 136350717116456) (lf 10805829783) (lf 10805829783)) (lf 1135011022429847708) (lf 129757741613220) (lf 3260715)) (node (node (lf 335911) (lf 138554572243056) (lf 335911) (lf 335911)) (lf 4899528771) (lf 130307900350669) (lf 3490133)))) (node (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (lf 8560081976655523119240) (lf 58829979607107) (lf 8523751535)) (node (node (lf 401425) (lf 11274616837) (lf 401425) (lf 401425)) (lf 12819226791) (lf 114912791199888) (lf 140754200232120)) (node (node (lf 50029859659795) (lf 12482723857) (lf 50029859659795) (lf 50029859659795)) (lf 34638576115739) (lf 8523604047) (lf 3260685)) (node (node (lf 2617548835) (lf 131953878499386) (lf 2617548835) (lf 2617548835)) (lf 140200551866527) (lf 61030211084363) (lf 3391803))) (node (node (node (lf 188423) (lf 3342701) (lf 188423) (lf 188423)) (lf 129205167038635) (lf 7315497035) (lf 140203907735759)) (node (node (lf 10403111059) (lf 15704342533) (lf 10403111059) (lf 10403111059)) (lf 797232803100295312) (lf 186922681532436) (lf 140754468700348)) (node (node (lf 2214830107) (lf 16643981329) (lf 2214830107) (lf 2214830107)) (lf 1548349) (lf 193520355377184) (lf 3227927)) (node (node (lf 55528088969251) (lf 128657088397396) (lf 55528088969251) (lf 55528088969251)) (lf 5033746499) (lf 130857655943338) (lf 3227973))) (node (node (node (lf 630801) (lf 3252619) (lf 630801) (lf 630801)) (lf 7315234853) (lf 1695823) (lf 1657386792661942320)) (node (node (lf 99516339626131) (lf 11274616839) (lf 99516339626131) (lf 99516339626131)) (lf 1387137825643986964) (lf 119311374647448) (lf 140754602934462)) (node (node (lf 8117414157133615939732) (lf 136349643374616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810909) (lf 1603340847750594628) (lf 3227941)) (node (node (lf 99517413531813) (lf 138553095848026) (lf 99517413531813) (lf 99517413531813)) (lf 55531042054213) (lf 68726792429645) (lf 3342667))) (node (node (node (lf 647199) (lf 3539325) (lf 647199) (lf 647199)) (lf 3288719399) (lf 14966972619) (lf 9445818464106941382832)) (node (node (lf 963857191810515078) (lf 15704342535) (lf 963857191810515078) (lf 963857191810515078)) (lf 170428463464470) (lf 999920078253801626) (lf 3260675)) (node (node (lf 12819095707) (lf 12080185396) (lf 12819095707) (lf 12819095707)) (lf 4228341807) (lf 7449665575) (lf 3178801)) (node (node (lf 385063) (lf 139654889193596) (lf 385063) (lf 385063)) (lf 113263053914246) (lf 139104396091621) (lf 3440987)))) (node (node (node (node (lf 873787397950718084) (lf 3424615) (lf 873787397950718084) (lf 873787397950718084)) (lf 1400875) (lf 129206509478091) (lf 69826572574767)) (node (node (lf 1450129) (lf 12482723845) (lf 1450129) (lf 1450129)) (lf 1450033) (lf 1745091) (lf 25502392428)) (node (node (lf 10404368998033204142098) (lf 14227767313) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834534455803985946) (lf 12913288357382577569822) (lf 3211535)) (node (node (lf 2886000675) (lf 14227767368) (lf 2886000675) (lf 2886000675)) (lf 4228358177) (lf 61030076801067) (lf 3277117))) (node (node (node (lf 1237127) (lf 3375473) (lf 1237127) (lf 1237127)) (lf 129205167022243) (lf 12249124497688531386436) (lf 1144046262788374734)) (node (node (lf 29138736029715) (lf 16643981317) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 14832803989) (lf 210015244632158)) (node (node (lf 4093911069) (lf 17046683665) (lf 4093911069) (lf 4093911069)) (lf 8389107771) (lf 7181475939) (lf 3424537)) (node (node (lf 55528357437477) (lf 139652204838996) (lf 55528357437477) (lf 55528357437477)) (lf 1614019) (lf 62129722712141) (lf 3227975))) (node (node (node (lf 630829) (lf 3449251) (lf 630829) (lf 630829)) (lf 11611234469) (lf 7449747535) (lf 132507192107185)) (node (node (lf 117110136348821) (lf 12482723847) (lf 117110136348821) (lf 117110136348821)) (lf 101716973625493) (lf 190221820583962) (lf 141304359002353)) (node (node (lf 4228128799) (lf 102265856147496) (lf 4228128799) (lf 4228128799)) (lf 139100906021045) (lf 1603340847750348836) (lf 3408169)) (node (node (lf 6641602578041397330052) (lf 136354743648356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125907840311491) (lf 110016824881924623630434348) (lf 3211601))) (node (node (node (lf 1433745) (lf 3441023) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 8781650092566125297862) (lf 2039929)) (node (node (lf 1261025489527685140) (lf 16643981319) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101716973658265) (lf 139103053766861) (lf 3449251)) (node (node (lf 14966841503) (lf 125356405981236) (lf 14966841503) (lf 14966841503)) (lf 516127) (lf 196819963920422) (lf 3391797)) (node (lf 1384489) (lf 44535120453641) (lf 139104396091565) (lf 3342687))))) (node (node (node (node (node (lf 548883) (lf 3490145) (lf 548883) (lf 548883)) (lf 1333091880732508168) (lf 1477224663142154248) (lf 9298226494919463764140)) (node (node (lf 1433759) (lf 1089543) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 7583965263) (lf 3080313)) (node (node (lf 6789122479188201341064) (lf 17046757502) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136351858458792) (lf 995415378645057692) (lf 3178761)) (node (node (lf 270367) (lf 139650057355316) (lf 270367) (lf 270367)) (lf 4228341791) (lf 136905372803241) (lf 3359031))) (node (node (node (lf 565253) (lf 3391851) (lf 565253) (lf 565253)) (lf 10994520702001000833058) (lf 129206509461699) (lf 69826438324271)) (node (node (lf 3422724115) (lf 14228168788) (lf 3422724115) (lf 3422724115)) (lf 3288703017) (lf 1794243) (lf 208915598770236)) (node (node (lf 102815008776339) (lf 14630920282) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 140202699579551) (lf 3391763)) (node (node (lf 87650737709102135901454371) (lf 16107044936) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441185969645944864) (lf 13355938164155175485482) (lf 3440961))) (node (node (node (lf 79790579942186610048679940) (lf 3539313) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703019) (lf 14027432133) (lf 62129856946257)) (node (node (lf 46731190542357) (lf 17046741118) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 14967054551) (lf 1720444884026638398)) (node (node (lf 12684861595) (lf 10201137176) (lf 12684861595) (lf 12684861595)) (lf 68723570860061) (lf 811043) (lf 3244315)) (node (node (lf 88255274414894044026257412) (lf 16644751480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 46734143692867) (lf 68726792478797) (lf 3424585))) (node (node (node (lf 1286277) (lf 3219847) (lf 1286277) (lf 1286277)) (lf 15906250925) (lf 7449731143) (lf 141303419314385)) (node (node (lf 1237015) (lf 14228185172) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 122610379350171) (lf 141304291852528)) (node (node (lf 6375596055) (lf 125355600674856) (lf 6375596055) (lf 6375596055)) (lf 851282596235411612) (lf 129757943210180) (lf 3162411)) (node (node (lf 2751782947) (lf 138554169589866) (lf 2751782947) (lf 2751782947)) (lf 1026937276495052932) (lf 132507057873101) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (lf 128105521160357) (lf 58829979623499) (lf 69826572574827)) (node (node (lf 1187857) (lf 1187973) (lf 1187857) (lf 1187857)) (lf 11745452199) (lf 7583965257) (lf 136904835801273)) (node (node (lf 7969822190145161560200) (lf 11275477032) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638710399027) (lf 6376087631) (lf 3178765)) (node (node (lf 88521290514576) (lf 119859250413626) (lf 88521290514576) (lf 88521290514576)) (lf 8523341871) (lf 136355080077480) (lf 3506487))) (node (node (node (lf 1613957) (lf 3195245) (lf 1613957) (lf 1613957)) (lf 129204361732267) (lf 1053955576194228418) (lf 140203907735787)) (node (node (lf 10134659219) (lf 14630821978) (lf 10134659219) (lf 10134659219)) (lf 91882494582086001678942224) (lf 22817710148) (lf 139104127525053)) (node (node (lf 981871590655615122) (lf 15704662122) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844155546) (lf 6376005665) (lf 3277077)) (node (node (lf 93469629776035) (lf 14363033684) (lf 93469629776035) (lf 93469629776035)) (lf 4765294659) (lf 130857723322538) (lf 3547567))) (node (node (node (lf 684626317392527492) (lf 3473779) (lf 684626317392527492) (lf 684626317392527492)) (lf 4094042157) (lf 15906480325) (lf 1657386792662171728)) (node (node (lf 83418980732527781374738436) (lf 1187975) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 29140480991253) (lf 119311441764505) (lf 140203773386943)) (node (node (lf 12684861589) (lf 125354526933016) (lf 12684861589) (lf 12684861589)) (lf 8389107757) (lf 59930162520133) (lf 3391779)) (node (node (lf 99517413499043) (lf 128657491050586) (lf 99517413499043) (lf 99517413499043)) (lf 55531042021443) (lf 62129722662957) (lf 3195211))) (node (node (node (lf 1679517) (lf 3441021) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 14966989007) (lf 9445818464107210014896)) (node (node (lf 10256524826167014998022) (lf 14630838362) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4228177943) (lf 14967070923) (lf 3195139)) (node (node (lf 12819112095) (lf 138549740404776) (lf 12819112095) (lf 12819112095)) (lf 1135011022027194524) (lf 1062977070777794724) (lf 3309867)) (node (node (lf 3154436131) (lf 139654083887216) (lf 3154436131) (lf 3154436131)) (lf 5302198343) (lf 130307900350637) (lf 3539285)))) (node (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (lf 8560118005452542083208) (lf 12175256455500821782594) (lf 7584211023)) (node (node (lf 663569) (lf 11275378728) (lf 663569) (lf 663569)) (lf 16040452263) (lf 131955422757008) (lf 136904768684216)) (node (node (lf 50031738740763) (lf 12483436602) (lf 50031738740763) (lf 50031738740763)) (lf 32439015923739) (lf 8523603999) (lf 3293453)) (node (node (lf 2885984291) (lf 136351925076026) (lf 2885984291) (lf 2885984291)) (lf 105015844126878) (lf 61030211084331) (lf 3440955))) (node (node (node (lf 319495) (lf 3244399) (lf 319495) (lf 319495)) (lf 102816082649251) (lf 5436448837) (lf 140203907735727)) (node (node (lf 1237139) (lf 15704563818) (lf 1237139) (lf 1237139)) (lf 1080961229026328720) (lf 186922681532436) (lf 139104060407996)) (node (node (lf 1946378261) (lf 16644186232) (lf 1946378261) (lf 1946378261)) (lf 4094124085) (lf 193520355377184) (lf 3277079)) (node (node (lf 29140078338083) (lf 131955623329876) (lf 29140078338083) (lf 29140078338083)) (lf 6644392003) (lf 1941613) (lf 3342661))) (node (node (node (lf 368645) (lf 3375481) (lf 368645) (lf 368645)) (lf 7315365933) (lf 5436465227) (lf 1657386792527724592)) (node (node (lf 117110136283283) (lf 11275395112) (lf 117110136283283) (lf 117110136283283)) (lf 11363464594523139899412) (lf 1794139) (lf 1153061708313116862)) (node (node (lf 1302559) (lf 138548666662936) (lf 1302559) (lf 1302559)) (lf 95509714816837451367415836) (lf 1603340847750594596) (lf 3309861)) (node (node (lf 125905692598437) (lf 139652607492186) (lf 125905692598437) (lf 125905692598437)) (lf 55531042086981) (lf 68726792429613) (lf 3391821))) (node (node (node (lf 647215) (lf 3359103) (lf 647215) (lf 647215)) (lf 4228259887) (lf 16040714443) (lf 9445818463007429755056)) (node (node (lf 1253401) (lf 15704580202) (lf 1253401) (lf 1253401)) (lf 170427658059798) (lf 121510733455565) (lf 3326211)) (node (node (lf 14966579355) (lf 116560312827956) (lf 14966579355) (lf 14966579355)) (lf 4228341791) (lf 196819964149830) (lf 3260721)) (node (lf 92370185240710) (lf 117661100425350) (lf 132507057823949) (lf 3490139)))) (node (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (lf 58827026571307) (lf 120410282221763) (lf 8523735147)) (node (node (lf 1712273) (lf 12483338298) (lf 1712273) (lf 1712273)) (lf 26941189365801) (lf 1745043) (lf 208915598770236)) (node (node (lf 10404369013426501148690) (lf 14228267092) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11584825526706189451290) (lf 140202699612375) (lf 3244303)) (node (node (lf 3422871587) (lf 1753160) (lf 3422871587) (lf 3422871587)) (lf 4228259873) (lf 13355938164705535475786) (lf 3309885))) (node (node (node (lf 1368199) (lf 3408241) (lf 1368199) (lf 1368199)) (lf 837765199746654370) (lf 14027432139) (lf 1144046262788374702)) (node (node (lf 46730922074131) (lf 16644087928) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 14295802005) (lf 210015244632126)) (node (node (lf 4093878293) (lf 17046839422) (lf 4093878293) (lf 4093878293)) (lf 33539064504365) (lf 6778806339) (lf 3490073)) (node (node (lf 55528894308389) (lf 14631485530) (lf 55528894308389) (lf 55528894308389)) (lf 13624729795) (lf 62129722712109) (lf 3293511))) (node (node (node (lf 9887797121271134814212) (lf 3473785) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992683) (lf 5302214727) (lf 141303419363561)) (node (node (lf 6641530511650192507012) (lf 12483354682) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996881045) (lf 1558297154224209946) (lf 141304358969585)) (node (node (lf 6375612447) (lf 11274879016) (lf 6375612447) (lf 6375612447)) (lf 139100906021037) (lf 130307766132933) (lf 3424553)) (node (node (lf 8412490009117514285188) (lf 138553766936676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125908377182403) (lf 110016824868412175078228012) (lf 3244369))) (node (node (node (lf 1695889) (lf 3473791) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 1712209) (lf 3080313)) (node (node (lf 1261021641035644936) (lf 16644104312) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614280873) (lf 139103053766813) (lf 3482023)) (node (node (lf 8191210140627843104918) (lf 128654940913716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1040447) (lf 1612349146315407398) (lf 3424565)) (node (lf 26940786663461) (lf 44535120437257) (lf 139104127590605) (lf 3375457))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732491784) (lf 1477224663142137864) (lf 9298240007367613317292)) (node (node (lf 1695903) (lf 1106053) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 5436448841) (lf 141303956185305)) (node (node (lf 7969714099905612644488) (lf 10200743953) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136351858458776) (lf 1135028616763703452) (lf 3211529)) (node (node (lf 2214830105) (lf 12482838586) (lf 2214830105) (lf 2214830105)) (lf 8523341883) (lf 136355549880548) (lf 3408183))) (node (node (node (lf 1122437) (lf 3441003) (lf 1122437) (lf 1122437)) (lf 10994736874783114616866) (lf 129207314800843) (lf 8523735119)) (node (node (lf 1812127763) (lf 1753093) (lf 1812127763) (lf 1812127763)) (lf 62125695672361) (lf 1794195) (lf 141304224653533)) (node (node (lf 120409073901723) (lf 15301640209) (lf 120409073901723) (lf 120409073901723)) (lf 105015911211163) (lf 1004422578034032798) (lf 3178773)) (node (node (lf 11208532131) (lf 16643981384) (lf 11208532131) (lf 11208532131)) (lf 175926021586976) (lf 131407546245323) (lf 3473729))) (node (node (node (lf 79791760533807327459983364) (lf 3359091) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3020251173) (lf 14832771277) (lf 62129856946225)) (node (node (lf 46732801155093) (lf 139271) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 14967038103) (lf 141304358887647)) (node (node (lf 14832345243) (lf 116558433779736) (lf 14832345243) (lf 14832345243)) (lf 4094074925) (lf 7181459523) (lf 3277083)) (node (node (lf 95119098552483) (lf 16913186940) (lf 95119098552483) (lf 95119098552483)) (lf 55530236715075) (lf 68726792478765) (lf 3457353))) (node (node (node (lf 1417349) (lf 3375485) (lf 1417349) (lf 1417349)) (lf 12684992677) (lf 7449862223) (lf 141303419314353)) (node (node (lf 1677910035) (lf 1753095) (lf 1677910035) (lf 1677910035)) (lf 846777897163456660) (lf 14832853195) (lf 141304157634800)) (node (node (lf 6375858207) (lf 128654135607336) (lf 6375858207) (lf 6375858207)) (lf 1135011022429913260) (lf 129757943210148) (lf 3195179)) (node (node (lf 3154452519) (lf 139653681234026) (lf 3154452519) (lf 3154452519)) (lf 8412670172895966150788) (lf 132507057873069) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (lf 6789194545579406164104) (lf 58829174300739) (lf 62129856929871)) (node (node (lf 139273) (lf 10200743941) (lf 139273) (lf 139273)) (lf 12819226795) (lf 101553901283135817486237712) (lf 140754200363224)) (node (node (lf 1269787) (lf 12080021521) (lf 1269787) (lf 1269787)) (lf 34638710399019) (lf 8523604059) (lf 3195149)) (node (node (lf 88521290481808) (lf 125356808634426) (lf 88521290481808) (lf 88521290481808)) (lf 8523341855) (lf 136355549880488) (lf 3522871))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (lf 102815948431523) (lf 1679437) (lf 132507192090831)) (node (node (lf 10403094675) (lf 15301640197) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 22817710100) (lf 140754468831452)) (node (node (lf 981886983952621714) (lf 16107044881) (lf 981886983952621714) (lf 981886983952621714)) (lf 103366643761306) (lf 23623090256) (lf 3162391)) (node (node (lf 1351717) (lf 119860995244116) (lf 1351717) (lf 1351717)) (lf 5033730115) (lf 1071986469458493610) (lf 3178821))) (node (node (node (lf 756683911430455428) (lf 3506547) (lf 756683911430455428) (lf 756683911430455428)) (lf 7315267629) (lf 15906611405) (lf 1657386792662171696)) (node (node (lf 83418980840616371454885892) (lf 10200743943) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1387141674136125476) (lf 136903762043033) (lf 140754603065566)) (node (node (lf 14832345237) (lf 128653061865496) (lf 14832345237) (lf 14832345237)) (lf 8389107741) (lf 55531981545509) (lf 3178789)) (node (node (lf 125905692565667) (lf 131956025983066) (lf 125905692565667) (lf 125905692565667)) (lf 46734412161093) (lf 68727060930637) (lf 3244363))) (node (node (node (lf 1679533) (lf 3473789) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 16040730831) (lf 8892402629997261095088)) (node (node (lf 118208171548823) (lf 15301640199) (lf 118208171548823) (lf 118208171548823)) (lf 1396149972701069334) (lf 14967070875) (lf 3219847)) (node (node (lf 14966595743) (lf 139649252048936) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 7449894951) (lf 3457325)) (node (node (lf 3154436131) (lf 138555109113976) (lf 3154436131) (lf 3154436131)) (lf 12027628456416746422278) (lf 139104127639757) (lf 3359067)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (lf 8560118009301034123400) (lf 12175328513094859710530) (lf 7584210991)) (node (node (lf 1187977) (lf 12080021509) (lf 1187977) (lf 1187977)) (lf 16040583343) (lf 1761493) (lf 1153058409375531192)) (node (node (lf 50031738707987) (lf 589841) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455804051498) (lf 69825364451407) (lf 3326221)) (node (node (lf 3422855203) (lf 138550948364346) (lf 3422855203) (lf 3422855203)) (lf 139650795946142) (lf 59930565173323) (lf 3522875))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (lf 129204361715875) (lf 7315529805) (lf 140203773485263)) (node (node (lf 1269907) (lf 16107044869) (lf 1269907) (lf 1269907)) (lf 434227) (lf 14564368533) (lf 2089087)) (node (node (lf 4093878299) (lf 16912449553) (lf 4093878299) (lf 4093878299)) (lf 4094124077) (lf 23622975520) (lf 3375385)) (node (node (lf 55528894275619) (lf 136353669906516) (lf 55528894275619) (lf 55528894275619)) (lf 13356277955) (lf 62129722712165) (lf 3162439))) (node (node (node (lf 368669) (lf 3408249) (lf 368669) (lf 368669)) (lf 90673421238059478307651620) (lf 5436465223) (lf 132507192107241)) (node (node (lf 99516339658901) (lf 12080021511) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136010772) (lf 52232909840411) (lf 140203706269886)) (node (node (lf 2214846491) (lf 139648178307096) (lf 2214846491) (lf 2214846491)) (lf 103916399665325) (lf 1603336999258325028) (lf 3326245)) (node (node (lf 125906229469349) (lf 128658162139236) (lf 125906229469349) (lf 125906229469349)) (lf 97926090784102505085681668) (lf 110016824881924623630630956) (lf 3490127))) (node (node (node (lf 9961593105864873607174) (lf 3383707) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 16040714439) (lf 811059)) (node (node (lf 18143619768341) (lf 16107044871) (lf 18143619768341) (lf 18143619768341)) (lf 170428463366166) (lf 139103053766869) (lf 3350935)) (node (node (lf 12819095703) (lf 14362771508) (lf 12819095703) (lf 12819095703)) (lf 8523341883) (lf 196819964149798) (lf 3309873)) (node (lf 95668787273862) (lf 44535120453701) (lf 132507057823917) (lf 3211615)))) (node (node (node (node (lf 73733) (lf 3506535) (lf 73733) (lf 73733)) (lf 58827831877675) (lf 129206375243971) (lf 7449960527)) (node (node (lf 1204243) (lf 589829) (lf 1204243) (lf 1204243)) (lf 3288719401) (lf 1794263) (lf 25502392380)) (node (node (lf 102815008792731) (lf 1753105) (lf 102815008792731) (lf 102815008792731)) (lf 11584834533905444192282) (lf 140202699612367) (lf 3260687)) (node (node (lf 6644097059) (lf 14630469704) (lf 6644097059) (lf 6644097059)) (lf 4094042145) (lf 13355938164705535475754) (lf 3350935))) (node (node (node (lf 1630343) (lf 3441009) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 13758980293) (lf 1080995317913600174)) (node (node (lf 46731190509587) (lf 16912449541) (lf 46731190509587) (lf 46731190509587)) (lf 483379) (lf 121510599237781) (lf 210015244501054)) (node (node (lf 10478020867438799962132) (lf 92369177608216) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 33539064504349) (lf 6778806307) (lf 3522841)) (node (node (lf 55528894341157) (lf 15302574180) (lf 55528894341157) (lf 55528894341157)) (lf 1630403) (lf 68726792478821) (lf 3342663))) (node (node (node (lf 1286289) (lf 3506553) (lf 1286289) (lf 1286289)) (lf 15906218155) (lf 6375989323) (lf 141303419347177)) (node (node (lf 7822122132367603810436) (lf 589831) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366442524836) (lf 190221619118106) (lf 141304224751857)) (node (node (lf 2080595991) (lf 116559507521576) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 130307766132901) (lf 3457321)) (node (node (lf 8412526040113556504708) (lf 139653278580836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125908377247941) (lf 110016824881924623227781164) (lf 3293521))) (node (node (node (lf 1302663) (lf 3506559) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 62127843434573) (lf 3080313)) (node (node (lf 1261025489527685128) (lf 16912449543) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614280857) (lf 139103053717709) (lf 3514795)) (node (node (lf 1318945) (lf 131953475846196) (lf 1318945) (lf 1318945)) (lf 8523341871) (lf 136905372803301) (lf 3473717)) (node (lf 26940786647049) (lf 1477224663142154308) (lf 139104127590573) (lf 3408225))))) (node (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (lf 128105521160359) (lf 1663051) (lf 1957999)) (node (node (lf 1695919) (lf 1187845) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 62127843418185) (lf 141303956185273)) (node (node (lf 7969822186296669536392) (lf 10201735192) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136351858360472) (lf 1135028616360984732) (lf 3227913)) (node (node (lf 270365) (lf 116560715481146) (lf 270365) (lf 270365)) (lf 69823216705583) (lf 1117024664621449384) (lf 3424567))) (node (node (node (lf 1220741) (lf 3457387) (lf 1220741) (lf 1220741)) (lf 10994736881380318609451) (lf 129207314768067) (lf 8523735087)) (node (node (lf 3422773267) (lf 1753221) (lf 3422773267) (lf 3422773267)) (lf 7583703085) (lf 981902380739608722) (lf 141304224653501)) (node (node (lf 120409073868947) (lf 15302008932) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637226) (lf 1144036915530023070) (lf 3195157)) (node (node (lf 11476967587) (lf 16912449608) (lf 11476967587) (lf 11476967587)) (lf 175925887369248) (lf 131407546245291) (lf 3506497))) (node (node (node (lf 79791760605864921497911300) (lf 3391859) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009387) (lf 15906513101) (lf 62129856716849)) (node (node (lf 46732801187861) (lf 1187847) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 999917878962077846) (lf 141304358887615)) (node (node (lf 10805813397) (lf 14362542104) (lf 10805813397) (lf 10805813397)) (lf 4094074909) (lf 7181459491) (lf 3490077)) (node (node (lf 99517145063587) (lf 17047404670) (lf 99517145063587) (lf 99517145063587)) (lf 46734412128323) (lf 68727060930661) (lf 3490121))) (node (node (node (lf 1679493) (lf 3391869) (lf 1679493) (lf 1679493)) (lf 15906218149) (lf 100949364644900102929465414) (lf 132506789224625)) (node (node (lf 2080579607) (lf 1753223) (lf 2080579607) (lf 2080579607)) (lf 4228276263) (lf 14832853147) (lf 3162371)) (node (node (lf 10805829787) (lf 131952670539816) (lf 10805829787) (lf 10805829787)) (lf 1135011022429913244) (lf 127558718357668) (lf 3244331)) (node (node (lf 3154452519) (lf 136355548954736) (lf 3154452519) (lf 3154452519)) (lf 1630279) (lf 139104127639781) (lf 3473749)))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (lf 8560118009301034123428) (lf 58829979639883) (lf 62129856929839)) (node (node (lf 270353) (lf 10201636888) (lf 270353) (lf 270353)) (lf 16040452267) (lf 132505178595533) (lf 140754200363192)) (node (node (lf 50031738724379) (lf 12080783412) (lf 50031738724379) (lf 50031738724379)) (lf 33539064487963) (lf 6376087583) (lf 3244301)) (node (node (lf 1335331) (lf 128655343566906) (lf 1335331) (lf 1335331)) (lf 140200551866543) (lf 1925227) (lf 3359035))) (node (node (node (lf 73735) (lf 3309933) (lf 73735) (lf 73735)) (lf 129204227498147) (lf 5167996997) (lf 132507192090799)) (node (node (lf 1220755) (lf 15301910628) (lf 1220755) (lf 1220755)) (lf 132503030833321) (lf 186922681532436) (lf 140754468831420)) (node (node (lf 1286173) (lf 16107315312) (lf 1286173) (lf 1286173)) (lf 104466155389082) (lf 23623090208) (lf 3211543)) (node (node (lf 29139809902627) (lf 125358553464916) (lf 29139809902627) (lf 29139809902627)) (lf 6644342851) (lf 129758144315562) (lf 3195205))) (node (node (node (lf 368657) (lf 3539315) (lf 368657) (lf 368657)) (lf 4094009381) (lf 8707854109071898132676) (lf 13577312605488510795824)) (node (node (lf 99516071190675) (lf 10201653272) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136125460) (lf 136903762026649) (lf 140754603065534)) (node (node (lf 14832607389) (lf 131951596797976) (lf 14832607389) (lf 14832607389)) (lf 68723570810925) (lf 59930162274341) (lf 3195173)) (node (node (lf 125906229436579) (lf 136354072559706) (lf 125906229436579) (lf 125906229436579)) (lf 55530505183301) (lf 68727060930605) (lf 3260747))) (node (node (node (lf 918828892453732484) (lf 3506557) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719403) (lf 13893198023) (lf 9445818464107209818288)) (node (node (lf 711652314142883974) (lf 15301927012) (lf 711652314142883974) (lf 711652314142883974)) (lf 170428463464486) (lf 14698504347) (lf 3227907)) (node (node (lf 10671579287) (lf 102266661453876) (lf 10671579287) (lf 10671579287)) (lf 516155) (lf 6644359207) (lf 3522861)) (node (node (lf 319523) (lf 139654620758136) (lf 319523) (lf 319523)) (lf 118211393151171) (lf 139104127639725) (lf 3391835)))) (node (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (lf 8560118009301034107016) (lf 120410416455883) (lf 69826572574799)) (node (node (lf 1319057) (lf 12080685108) (lf 1319057) (lf 1319057)) (lf 8781505959783715651750) (lf 1794261) (lf 2072701)) (node (node (lf 10404224882845128286226) (lf 1187912) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834534455804051482) (lf 69825364451359) (lf 3162383)) (node (node (lf 6644080675) (lf 139650460008506) (lf 6644080675) (lf 6644080675)) (lf 4228358193) (lf 61030076801099) (lf 3178813))) (node (node (node (lf 1122439) (lf 3342703) (lf 1122439) (lf 1122439)) (lf 129205167055019) (lf 7315497029) (lf 140203773485231)) (node (node (lf 1220629) (lf 16107217008) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 14832804037) (lf 69826438225983)) (node (node (lf 2214830101) (lf 16912621692) (lf 2214830101) (lf 2214830101)) (lf 4094124061) (lf 827491) (lf 3408153)) (node (node (lf 29140078370853) (lf 138552693194836) (lf 29140078370853) (lf 29140078370853)) (lf 13624713411) (lf 68727060930667) (lf 3211591))) (node (node (node (lf 630813) (lf 3424633) (lf 630813) (lf 630813)) (lf 11879686315) (lf 6376005711) (lf 132507192107217)) (node (node (lf 117110136316053) (lf 12080701492) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447573) (lf 190221820584010) (lf 141304359002361)) (node (node (lf 2214846487) (lf 98967321215016) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 13134568224772871192612) (lf 3375401)) (node (node (lf 125906229502117) (lf 131956697071716) (lf 125906229502117) (lf 125906229502117)) (lf 97926681079912863791333380) (lf 110016382146554406048989228) (lf 3178833))) (node (node (node (lf 1302673) (lf 3408255) (lf 1302673) (lf 1302673)) (lf 3154468903) (lf 16040845519) (lf 24831082546)) (node (node (lf 18143619751945) (lf 16107233392) (lf 18143619751945) (lf 18143619751945)) (lf 1396149972701069334) (lf 121510733455517) (lf 3416479)) (node (node (lf 14966579351) (lf 119858847760436) (lf 14966579351) (lf 14966579351)) (lf 516143) (lf 196819158614054) (lf 3375413)) (node (lf 95668720124038) (lf 40136939708425) (lf 139104396091597) (lf 3318163)))) (node (node (node (node (lf 172037) (lf 3539303) (lf 172037) (lf 172037)) (lf 58827831894059) (lf 129207314784459) (lf 7449960495)) (node (node (lf 1543675923) (lf 1089608) (lf 1543675923) (lf 1543675923)) (lf 62125695688745) (lf 1761475) (lf 208915598770236)) (node (node (lf 102814874558611) (lf 1753233) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559979) (lf 140202699612319) (lf 3293455)) (node (node (lf 3422904355) (lf 15301640264) (lf 3422904355) (lf 3422904355)) (lf 175926021685296) (lf 13355938164705535279146) (lf 3375425))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (lf 1053944579064430763) (lf 14832738507) (lf 1144046262788145326)) (node (node (lf 46732801122323) (lf 16912523388) (lf 46732801122323) (lf 46732801122323)) (lf 417827) (lf 121510330671253) (lf 1720444884026638398)) (node (node (lf 10805813403) (lf 98966247473176) (lf 10805813403) (lf 10805813403)) (lf 68723570860085) (lf 876643) (lf 3162395)) (node (node (lf 88253503491431971867082756) (lf 15705227370) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1663171) (lf 59930565189709) (lf 3375433))) (node (node (node (lf 1417361) (lf 3539321) (lf 1417361) (lf 1417361)) (lf 11879686309) (lf 7449731147) (lf 132507057856721)) (node (node (lf 7822230218758660702340) (lf 1105992) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 103366442524820) (lf 1558297154224209946) (lf 141304291885304)) (node (node (lf 4228112411) (lf 14362673192) (lf 4228112411) (lf 4228112411)) (lf 139100905971885) (lf 128108474179749) (lf 3506473)) (node (node (lf 1368103) (lf 131957099724906) (lf 1368103) (lf 1368103)) (lf 954875284410613892) (lf 132507057873125) (lf 3342673))) (node (node (node (lf 1433735) (lf 3539327) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 5436465225) (lf 3080313)) (node (node (lf 1261025489527668744) (lf 16912539772) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614182553) (lf 139103053717661) (lf 3547567)) (node (node (lf 2214846489) (lf 136351522422836) (lf 2214846489) (lf 2214846489)) (lf 8523341855) (lf 132506789388457) (lf 3506485)) (node (lf 1333091880732508196) (lf 12101424440460528091144) (lf 8855504637150434525356) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p2466245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f0e16383051783132c48f4bbd8ae615d41fb83eb123e132c4838bbd177f062407e4bbd918e221c04580e501ce28125ddc0b914092ee6264891e976f0adc19982cc976b16cc5374bb38c0e182436786d9125d2ec61e884aa8e171c2c02d4baf86922b6a5d6c33115b527fe4ff8856975719ec4994ba9943e245a5d3c0c50959287e1e885508dd31ba450f4ba58b7a1a625d1c9ff0fc92e7e5cf885c974321bc5cfcaaf09592e765c78932973703141674b998a7216f45cbc3d1172b15445c9c9ff10192e462db8b8f8d322e3655b886697170f445c4c551170f2aac2554b85843a088426c84d7021e0454208840b14391f2654e85528d7f0dd435f43e590c21f221b3c3b7087a0f921b2c36700d20d925c1c6b10d5e13fc5844b8190ca1c044398a0a96ff111c221856296fb29542144b7b88920f7a5bcc44907c92dde02f80610136180c3394b75808203fa5b9c9c7099226e2517c4fb145d2dc63f186f70ffa14ba5b7cab9095d1f1642087c496db16cc2b14b6b916216f44564b6984ca01ba5b3c37b0d752d9617e869096c70bf43474b618d322d7e549886496bb13343494ac18c222b025adc62b14c12d664358698959722e456588a4968321d44044acb95962254010801f056a0b443bf86fd0fd2008c00f8b4096af0d2434e4b5586f61af25a4c021003a07a41004acb914a2d0c44682fd099a1a4c3488021003a2b2c46086d70db6125445e88b511422b3c3f187e50dee1be43ac886b0d32171c456858111222bee1548204959722945a1888d05fa133434886930042007457d837b0dba22d45658891055208143ab870110e62d2435e4acb8b022d5445682eb0a6e18445658b2c96ab16044568b2d0c222c7e40786bb0df621ea57dc6b516aa22443708021003a2bec2be8201163e22b25aac6b516a7160c3704b5183aa15fc2b24b4d86c20d7c5a64ab18042007c15a8ab0969f07542bf85df0ac92c3e22b8b0e969b17dc0374b4b8046007459f4b498a1a1274454472186f62bf237ac0750dea1c825a3cb2d11592c5e58b84b2968b1f8c43487fc96872294011801f003a062407f87370dee1f8c5a0c4950966228259fc48b08090ed61da83f0963f2c7c5964b3d8be601ba3b0c6ff0ec11d6e42c875a9677189435c4b3996561a7259bcb1105a92cd65568a70966714443604b318e021d5c1004b2f8b661a6a596c02300422a1a584c5f716112cae4fe877a965327f43f24b278c222c9629b8572964714dc2bb4b218a6e18442ba4b1f96161d6258ec6b916372a4c3fd4abb8d9e2aec3684b198522022258bc7e50a6a2c5637c87fe962728cc4394b118ef21e82587c4590d711de64348778961b2acc35c4b0b90d2202a584c5f900dd2c1e402873a960b29f435d4b038c3615ea580c78310ea1e7a57fc6f910ad1cfe430873e95fb184435d4afb8b0607a44484af98f462bde37c88570cf92bd603a81190e321d06431874095e701d438c86ed0e82143408c4af18b8e29ba574cae90eed2bbe380887315db184435c4aeb8cfe2a5435e4ae98e0221cc35e4ae786b20ca2572c8730e0220e43264ae386721a723aec6fb0eb92b8633b8adf8eee21d44224add8bfa01ba56dc6810d3a2b6642a8ad790d2219a56ac6f710ce1a72569c4c90d212b463bc86f70eb20802567c023003e12ba566ca150eed2b2e405857515931bdc40b4ac78a1a1af2541ca8304012b1650987829587292c1664ac18e022afe43986ba957b1bfc3c04abb8a4618cc0444ab98fc62ade37b8ab590aa19fa559ca950cfd2ac6340885510d21de41684aaf8dfa1fa2556c4af1557203c42087e695530b44553c7e9100a1dfa552c7c1154721a43f14aa185f61a4a54fc555153b28e43be4a9b8c4a1aea54cc611152f1a0c35d8a9590a62a4e43a8872952315cc547ca7510a52a3652686809517215c42c883c95130fac2b94a878a6e15523c7c7010f1d2a16010801f05a12a0e3ae86fb1503216c34047c78dfa1f1a53fc5e70d5d29f642c88788f7321443dc4a7b8a7e19da525c68114961de253cc7450ed320d43b44a77856e0cfc1664a7590ea2052539c44900dd29c61e8855494df14dc2a94a55887e2952536c2b510e621e438086f90eee1e7c3c382cf074203d41784a6b84de088a534c5670aca112c2fa806e94cf159c2b2844b07bd299611c85b094c714e42da859c904321d44104a618db61b3252fc5390b452976119832e94b707fc52cc81514af21d43ab4a5588821ab2114c2290655294e1c8838f011129463188a4f8db21b32526c80b149721a442a4a4985de15d4523c789148b210440d4a43816e12b2520c1ad0ad128fe1c885230da928f61bb80749477154451cc6fb101d28de0f482ee946b1bdc3f184ac94671c043f04a318ad2158c2c081d8943700140de8a1a945f13e40374a2d86ba2832515c5ab0b6209a4220806e9453077c0d681aa944f1c64512c05b0dda1c32511c6090ae9288637480bf143f1b9c0024a1d800a286e02d86e710c21c2a50cc68105de285e4298a1590ea1e0a507ca0f0e2d284e3808a1190a619ea507c8610fad28362f785ed00dd282e1c286ba9413171c503c3490d3528160f781f11407001403a86eb10c61c62500c71900e927fe34c89fd8df221aa4fdc6770cfa211443a885293f30edc2d449f7893e128400c49f5838e0b824f9c1d50acd) (ReplayFast.packedGroup 6 0x2fe2673c09b0132181c33785e10c3624aa672c5370c2229f633b86b914fa21223d4c7a90f56201c2974bfb908220fc5fd4ce3921607a4020820095832b044324ce1971a2b8a66fc50d0e011c8633d885710b221e43904cdd8552194266dc87b0ca23366420883e97f32fe42ba4cd789160ff266ac3bf0851334e02e8061195a140a668c5f10136026436e857d0ce5333e2868b0c999b1a0c42d884110362ada38cc3c109551c3603a871910c60a9c386805a99970f4455ccab9095533262da8c14894f004c00b84a6998f28543f04cc58aee330e33a82ee8e371c6c03a4a91952219ea660c0b701c6040a65fc841103615ca65ec5f1182132ee2458cb9831214d265bc50d186532d6303866e99672c6c2974cb18a6a32be4028802995b125448f4cab8b6e1a62654c1d5060d329e56c86a2994b2b6c4994ca3812e025417e84cf1911328619f869c8def1bdc4338b56993f19ec2d989fe993b24ac315866e993718ac29f892a99331bdc433869894af19dc1008a571089325e33e85c713fd325629b8bea99270d246434c9194ea2192647c6750ae93236325887390e6322e43a88389913035c0854c8796be1a72642cb5f0d71320e2978c818d3a31fe56b87fc98fb202c5374c7b8c1214fc2b94c79962a317a63bc36f12251bee41f86fb100214b263ac2b5059931ce1b686ce98df0db4637864c8f071e0c40a82ef0aea31c61b68c6f8c0e1b3a636c30301ae0c1a635c1bb14dd2d065a0878298d313345b246f990321be443c86b898cf317c577caef0ff5319631f85a8962b2c5433d4c63818a0b42630c537156d317e245852c98bb07a433b8ac98aea2b244234c5b856a07a462cc37b16aa315e1778c5590f21e1e42c878698a721e4628c8591031313e0dd82cd153a29c2626c87d173f2abc2554a3d973e1a02380c67f0ddb214c380887316a91bae00286eb0dda1c6451e4c4b8a6e07bc2ba4c4986660c5a623c10309a131165f08c4385de211c434878498830ad461fc701108a19da61ec1890cfe14bc58acb1510ad30ee198869c987315f44978c3783d230d61548202986706242974c3180ee017405a812a985f017444580af01c130b603c807718570d641c94c298136026431585e10cdd309e154864c984b0cc41664c238c161ae2610c6070d99307e266891e983b2a345384c1b85f61a3a60cc67f10a61c044398c178c361ae260ac5390aa5304e1ba8ac698231b643574c0f86ea30360c483a098171b643564c09951a154a603c87f180b0e8437fc6ff0f512ffe43987011012154a5fcc1e912152ade0f485749467186c2b947c190d61be4406855283fb24ac0fe86f70e6e205c55b89330f8214e40d68bf9121606ec4878a33016e2ffc48f4c038fc23006380884517c12ffe2668917120e06245ba4a33835a0b823e0cab7126607f437b8785125628cc48782fb12161f044898bfd86de2dde15e8a368f83247c49581fd0dee2adc4998a33121e0bf448382fb12161a2c34487c10e6e06b42a4809917ba245c0c48041080a03fc24580b7125e0b8c1ac8b76946714e40dd890b05fe241c15a891f09922f7448d80c50cee12bc519884497f7192c2458916967f0f4459f4bf981320254106821703be160c511892e93fb27f44064bf78916192a5fac48b0ca52ade55b81fc97e7186c2ba4bf185de2fbe0fd839e97cf0f3c2a84bc3831203e23f1c36f05e112f606b82e083fb202c3f1892b0a72247c0fe84cb17ce246c2a784aa83fb2f0c25e891f060e07f25f6c5b30d652fae0f4857697d30cc43504be789962f9648b8a1f123507f625e890b0376243c3f181ad03fa241c265891712360f4417080b70965285e3408a1705e107f625e890b178607f44994abf8d06215c37c836f0f460e8239dc7010c360dec55f41fd8376243c0d682dd066207f405b82e08dfb14e42df83d30aa107f60c4868310ae217437c86fd0f461cec1d381fd01fd2f0e3f18bb9123e13245e14be383d20bca5f0c2bd0ced2f7e356893697bb132448b83d112352f6e29c85b50aa12f660c280c101f12f5e43186ea97ab06241d34bd3830e289e513807497a3093c12483a6897b24ac29c84bd125e16d4304880b0aa22ee4499867b10a6215c38086f9102a20f42ba864d032209245e84bb9922e0f445dc891a97a31f8c4638887011619ec42988570e021be440a883d0ae6192c1d5843307ea11545e886ed0dd61c343d7800500b60f5405e84ac97a3231c3db83ec97930ad417844bd835a2f2425e4bcd8b4616742188412979324ac5e48689126619ec429870110e62f3c49d86d9179a24da5e7c61b16cd2f364338ba49797060c1bc83a49793219c29c8099012a083410b81df0d0a24cc33d88530e0220542ba861b12761b645d28936978f0bec10b44bd925612f42d985bd126e1abc42385390cee0ad44878359057a244a5e2c0c1059d2f0e255891a897b202c4958539097a1542509ca13102912f64958539035a245c1e8891b177224cc04c80950d02214c42b87010df220543ff84bd041a077c2ba85770c0e186c1fa893b123e132c48386cd0a122ef60c48532897b24ac29c891707a2246c5dc89330d02217437e873b10a61c0440a83c50a92026c04c806100be2ef4303866f097a180a5d9c333074112f60d684bd0c362ecc49d44bd80f201dc1c98bc3121e0d6435884bd05c5)) (q (ReplayFast.packedGroup 6 0x1b3c303862b11e614fc2ba881b10821e24355865518220d6446d8a53857a28ee1b782ee8d571b6c368865f89861a322abc5831835117e56f81fd0db62aec56f86db03fa155c31982871a56160c36d81fd15be0ab424e836d14a6155c1368633050e1b342848d2b08be197c3378a3b113625bc58483610d622e0c355898694771b6c0fe8adf093a0db4529855704da18cc14386cd0a1234ac22f865f0cde0af460085b3092a28ea600c1e90a6e0db46164be18f0a2cc643488470ced29261fa852c8f070f444ce445f8afa197c45789c9115a23b4492898d12c619bc58482bd03d2178409782ef13aa1e143c4853f10d221043c887ef103613645c284d70aea044c18a845f08160cd4513455783fa2b7c529836d055a1b6c044852302ea1b345ad86070aae127c1f884c7099a2f8460187830afa27544c68963057a07a44fbc53f14911e0e36d82ad180607d456f81fd0112148c5ad868f060230042f885f9115e267c4ea898d1296258c11f89f7057a07a4020853f03561e0c0d68b309807160c34782fb112e25e44fb85f1039215925f0cadf03fa1b6c24a8a53055a14dc5f085830d1e0bec4b8896f12e60f4460184aa97c32b7c0fe80890a4614dc0ba86db093e0fc426384cd0d9a181c24a8a5306da2f844c3895d057a07a45244be183fa1b6c156849d15be022429186cd16b6338c0fa85370aae181c68b86551822053c281806700da27dc11f81ab035a34341e8898512b62b260f48ac917c1345e36d868f06021aac600cc110ce60d7c15846ab8a6e16cc35585f70a06053417181ad1a1a154c1e8880918022612671c5370db6302c3588d170b661954347830106c22c2444f889b17bb0af44054bbb903a15ca156c49d058e1b6c1568bdd001e004444288ef0afa17c4347868d0d5a3044264814f16f62eec1ad85031a3611140ec82090ce52f7656f81fd0db62aec67182ad15be07f45298bdd177613242668c110be227544c689af129614fc15b87e9818a1fa42564b1980762c62671cadf03fa1b6c2f0862b18221b3c694831f14a616b40088b7c855b125429b8adf0db607f415685b318222eec42282b51a4a237c4718b8987a2203e25587e98fd219dc402884c855b2b7c36d81fd055a203c422c633071e1b3a407c2b519c63492156cadf0db607f45ee8bbb101e13343588c110b06113424882ad10892b7e2908a50908b0ad467185370112054c29186cd0c0e2b7c15a89871332246447088a1128a0ccc422867695bf14dc15a8b8907a226144a18333018a2b7c6904ce38a6e338a156c2ad0c6619c2407cbdd09922eec60885b3056a203a671c8df1016238a5eec6db177630442f885e10b661a342c186550d9e12541b682b519c6203e29b8a3b17ba06ec2a9880f10821f9c19989871a5f2ec44c24ce3931a0ccc15b8ce2977712745dd814f1a5e01b424a85029a5f2eec0a782c706c534b60dd83d11a19346e2be856a97771b6c0fe8d29056a302c2f886550d1a133433c8697177618ac1988d1b12962754062853f0cee2b7e56f82ce8caf09841b145578cae155a694c1fd0db61b3436785210a4634a41c982871a5719ac33885f7092134a636d81fd0d9e1b3429085230afa160c32f836d06620e4c143866f0b66178424a82b519c72f744ea896319a307a4621c53f185b310c33b4bdd9a3e28ee29b895b12ba202e1e8877d947619da32fc65f0aaf124422286ac83fb1b6c02e805f19a633446148c0b0d62249c1988d29122607f4367836319a630b435841fd8b6624ac29c86db0caa1a3c34684cd17ba07f448389170aae202c407886910821d643be8d0f121e0bec6714d298db6334c3588331181616cc6688927185224ac29c8359121e34a432a868d099213345ee81fd1236241c2ab80c5056a204c55e82ce9a533344493809b01321b6c338858312160ad468f4d258112294c29186d09a371b6460586550cb216cc29b83311a360f4462785511012203c43a88410efa0b3c16680c5035a233c447893d009608440ef87829a370cc44a18d19818a1e0616787810f561fac2564bbb8c6218cc68c8d1b1a4a302c69386550d1a13244538b0906ba262415b88e70112054c4cd84cf128e2294472891d0b6614dc19886071775347e0dd8d1f18d5349e24a89c29a4b14dc19886330c62181c4d589b511c6228c48c88e11142022460581530b661954584868d06ba13344c3894513320adc5ddcbe1108b212c422884110ea203c40d87770aa215cc2ba82cf078a0fac5dd4d2389e20efc215471790c21c5a51dca3b109534864c282b70ced347e54e82cc9a3b0edc2154d1b9a3227644d78c0b0caa1a3426489bc969b22bc5a689789a331b6436d89ec9a2f302c3588d17092a229c5a689749a2f25cc4518b4c9a2b1b943664c7d90d231f2689c607156d34462e582a70ca5343e15b82cc9a1b12ac55585549a17291c1774aa587a20ff455284aa9a131b5c36648039006201443e8b549a0f1b6c3464d058b661a62681c5b31a030aa43294cff873a14d267ec5c719f70f4467cc69919ef2ca425547e590b21f92406c859101933d624e891e8e73216439c4cbf997e21ea3e1c8590f8533ce3038b6699e304e42974cef8a7e186c55b4ced958a0bd2669ccd3123d1e363d5878c99d7181c2d548578cf6215c42c887916cd33a61b686ba99a712746694bf98b06) (q (ReplayFast.packedGroup 6 0xcec374870b1b170f4c2554d89882a1bbc3e64d87856e360e33d8d8310a9361629b89bc9b0714dc5984d81938e35dc6bd4ae986ea2ba44554d7f8e8228026bec85510ba2a8c3c88b31195e12b426c84d70a7614f429680a108a6280a6bdc67f10a635e654988ee91570ccc4554d77938e14344dd4d75857a0bba115c22b0b5935ce11c8ce29ae312242418a269adf05cc0954d698bea01bc6b3c3dd0ad13256147829303552fce11c8d5b0b552cae6ad85a89103021c23885b1110208ea481c53f17e523fe4f285bd13b923ee304859a91ef14dc2de855091e714e42a848d791ae277c2de89d691df0e1435e48eb93ba32544b648e7810618fa471c4770c7e237e041852891b7196c32e85a882ef05dc078404d812a013246bc5b70b8e2752469c33f0b8e2324467cb2b0d35232e2d5856910eb069c43a48c9837629da45fc2e105be09940ed48b38e16055c38b48ab856e06ec166488586de0e7a440c5a904ba16c243ac25903b121a615e836f03d20bbc431cb01073d21860dc8a6e90b30ad46b44019916e0062427c8a7109d2136451884c909722fc425484991762122420c8c3108120d645988349057227c4154805912e20123fbc88f0fed1fce45787f28fdf224c3f747ed91361fb23eec8ab0fb9022644580888fab222c3ea47d391121f4a01bc025006d00b6441802c8f3b006c3ce41dd80520772428c2831acd0136012804c80930094024404b804a012a022c08d0089010e0468042808f02340234045805e0112021c02f0085011e017804681132214044401180220222007c00f011100360068088803323dc00c484f91ce0062426c8e30031212e47f8018909323ec00c48419206006241ac8f3003120ae46f8018900b235c00c47f7919e00623f9c8ef00311fbe46980188fdb236c00c47dd91d600623eac8cb00311f4e464801880ff01fc00c407d80fa006201ec03d003100ee01d8018806f00dc00c402d805a00623cec881003102060408018807300e400c405b8f3a016a002c79d00091d563ce87548e131e7438440758fee01d23e7c7f70fb91eee3fb87ba8e2320d438846f3906a1bca378c8350de11f2e41a87ce8ee720d43b946ef90a21bba3a8c8510ea11cc642887308e532144394470790a21c1a3d5c86310551e5643187ca8ecb218c3b2474f90c61d3a393c8630e4d1d8e43087628e5b2184396472390b21c8a21cc8690871068e43481a2815321a4054479190d21fba3b7c8690f211db643a87ec84ab1eac12a413d8f5604f23a5c7ab0f291cf63d5873c88cf20142334715900a1c523a4c8050fe51c76420871c8cef213c33b4747909a19da391c8490ced1c7e425867688cf1f5423344398fa610e212ac76f04a91c763b6825483471d2c0d1413d8e9204f238ac747027902a639180a880eb1c7c03a47118e3a01d202dc71500b51c3e387805a8de71c4402d40058de60012378c6f100091bbe37780049adb14e44054a0580662812373c0210dcd2d362f88b4c960714fc58140eb806203aa155c0910555032e00f80ca819b007c06641c38042070a0dfc021037d070601081c087db00d41f643d780460f5a1eac02307a9011600e804480870074021448d81261232023c01d008d032600f80c883bb09640ee4d678132359a223c09b088d0ed601e83b498531b646144b7b80562dea5bcc02b16f10fce01e83f287e300f41f843e380560f8a026c0370099124e04d84928923026c24840db804e036a06fc02701bd037601380dc81c3009c07042b181320ac20c6c0970319012601b8048809700dc0254a6b848629aa077c03901dd07d601d81f481e300e407843df80560f7a159c0990565062e04b818a83e700ec0f941f7807607da1f0c02b07c1076e01481da83b300a40ec4d1d887a34721b3c02b06cd35ae2c086928dcf14dc2a08543000a070437388610e9935a633a82bf037e154a6b3c257056535960a785071ac701b41b54a7b8a1a2baa423c869108e29ea6b0c47708d619c2236c66b08da19ca413c841104d329e653867e8ef721643bd482390d2208a6afc5e90b5210f42b14d5d828a0ca26adc5e30bca01ba6acca0d0d5d355e11883268e2f1c5c03a4d5584ba08f21a8c3510d39354e140827f05dd35461c68d4f8a261af2060c0c106a20b3a389c05b0fee1c4a6a6c5b70d3520fe41f88411001352e5b6864a9a93038c1794d478c2226ca6a2c537135d2f5e5eb80048f6321443d84d4384e609c41774d41846e0c9a69fc331064d1ebe43187ae9a7b16d44d841dd834e077269dc1a9064d34e611e83269a6f2d7c34d486790d2219c34d4d3584b20c9a699c6070da934c60f785430ae934ae2868c16941f123450780749a5308e41934d258b6e26c2690c5810d1d322e2e38d16902b322c40a4d1b8a7e26c268bc64d0d3633c656b883a99c70cbc1938143145532362d98652967b179c2d545f58bea2cf23dac8610f69206642c88190ae930b615e8385062d300e03580690bfd300643587ff19e21a725c5cc8d14152c16582881895bf13fc27e806e957701ac036836294cf122c30485b70c95206e17082dd02960372355c339131d117e533802b0acd111e2238490855b14dc5c541fd8db607f4156845f00fa01fc44288d70aae1aac61586b1182217e4584814d0be2221400781db05c51aae22f82ad11ae1b6c2ab88d303d2) (ReplayFast.packedGroup 6 0x35fc47685f111e9391e43c877b1c7621dc3b781b7035e0adc26986af06620b3c18b8315017e04643a2876910fe1bfc43c8c51073e0a740fd8903044939167208e1b0d71390e2a287229c8312744af4e3f818a303458882ce9c7b08bc2d5440986ea1af419dc87f0dfe21dc3b788790ef60ccc1ba88d1112224242698d0f08720cec20444398666060c1d0433b86760adc12283750629102643c877b1c7621fc37f88770ede0adc1ba83331afe0e7c18b83151a1e0b3c03980a1032604643a187450ea21bbc3b986f303820f2c15584090b92122421c4e3b856e0cf471cc0c7059d35fe43f86ff10ee1dbc43c877b056e0dd41998317062a0b3c1cf80a1023209bc6bf4e338022003401d4e2f859e04cc18b4e258b3a10c42d14e038e821d94112831b014204626fac5eb0ad137ae02084049bd31724244864a9bb319f442a885f0ef21dbc37f8131856e0dd419981309baf06ec2ac4dc589a61c726d9c597053535f624a89c495eb18444f4471d90fe1bfc43b876f10f21dec15b8375066637622cbc497062712744d5431184f62bd2098c2cf062e0e7c60683a1014204c414e80cb0e521c6a152c0a11bad0a6e6fa829b130625cc4ab889511aa24344c08977054a25fc18989790cf625dc286885510a61e4454984d909ae1af435c83110c0e2cc46f4859712f50c4e286867b10aa214c3c88a9309b21af40898387062235f2152c97312ee14341528979062625dc2868c171bd61ae2189c87910fa1f9465784ab07821c742b185f106251c762be831392e2317c4be42a58a1a243446a88951b6623bc16282c310f221dc43d887d0fca1e4465784ab09b2135c29683cb07a60f44189810f061e114c37487d70e1612340dc85cb054a1c726d9c50d11aa2254477887910ee21f43f287230f2232bc255853b0a7a14e426c84d70a5a0f4c08a84531b11363629f8c3e85370adc6fa8dc505362304480893912da27c44dc89d31b6627bc33f885510b6217455187790f222cc466c8caf095a12ac6fc80c7017e0ebc701850b0a1e36344ee8bb7078224e448088c1035a06bc2b486e90dde16cc2f385f10e161c6c4f289eb0866183c3254d8d83763632701c3af09ae14b421784530e160f943748547082936ce4dc896d056e36444ee8db11c0625526d8c4cd0d1a15f46d889ea85370adc6fa8dc51c4a0a6c6bd850d0a2614444d688a911d224844e88db3139219fc42a885315461de45498e330e362cc425584ad075e02fc3778197176d37e615b8df89b6719e46d9429b853626dc4e889ed0a1a23bc286887910fe1f9437f8ba712a6133457489db0d1a15f41ba8333073e0aa44f4429b856e0a6c477850d135a273c71789c91c6e2524701c0c5174e1fac55e8e029c6f1334346857d139a38d63088a0a9c670e1c35d86070c4637a44e54e2f8a1a248447488a90a22144c15b8a0b06ea22ac1998777142a1e3c61f82f11aa60c5c29d853d140202945eb4acd959a22aa716c7e509552aa60628aa9174d0a6e43b879110f20adc1848e2d117223e449889cf0a1a1c8c26c84d7021e0454089840715d2276412a89e11bd2179c35786ad0b5e053c12d828f0a0608ec22481a70ad109561d988770f2221fc5c285470816103c2ca8bd70dd21c2c500833b036e0a6c12a4e2d90f6336443c8dc70a1a26b471689c91c5e15f44e6899d0c2238c62458cdc9c5f1f9434684cd174e2522716c8790ef622aa715cc5f133938a662f89989c4f317c4a74e2592c214344688891056e0dd419986bd10f221dc43f87870e461dbc3c886ff062e0c5426b8c0d022a044c0d083b317ae1cbc07582f09c47186c35d4e21870a2dda70fc50d1af538762ec805b1061386e43c887f0ef61e1c37f837506660e7c68781fb1ae9386611287690e55385e245860b0c953856264868c9c2718246134e118cfe214c5498e0f8c36282a705c67d1c162152706c5451661382e15b88469c13079c0f18a029c0f0adc4f28e058a7e27ea701c333059d380623d852c9bff061c2974dfd890a14b26fdc5670ac6099c0ec4b7f96fe12426fcc33b1bef06dc1664df5892a37126f9c2a917a937c6522887b141537b62f38ded15be1ab26f7c9df091626826f6c5fd0d5e099412d85690b5616bc1ed847316f937ae4bd86071bd3179c2d486ad0d5e29546f14de798ce266a6f2c5e70d5a1abc2b184491bc7053c2814de18de21cca6efc6ff10fd37164e38dc512e937762be85649bb70aa41cf4dc5856e35dc6e2895e9bb30b3c18b8c0d074204c405081551baf04640658dd58e521d0a6e9c38505e129f629f861b14f9374630d8cce9b9f26a41548bf49b9b186c4df4dcb8a7e25926e4c67d139d371e15b8dc591de21e443f877b0f0e1bfc1ba833317e2343a6e1c53f13a9370630d89d49b7f0e241c38a269b7b21e415e87229b77045450e4db98916100a6dbc093011e14ca6dac2b51661248e4918011001a003c3ee4db3915223a44908961139e06ec33f8d8d10a936c61998daf855221a26d6c3d7000a1eca6d5c537187d36a62558da787a2266a6d2c7771155364615b85371b21368e15b8b309b43364c43c4d9f8eda20845c2859c9b3b1bbc3a14d9b8a5a35e43fd4d998e621c6a6cbcb3110ed36562d986ac9b2714dc3914d918cee2af44554d8f800a1ef26c6c2b715461de459882d11a1e14ec29e80c7017e)))) (q (q (ReplayFast.packedGroup 6 0x101c08a811304aa2ba44f089d90bce16bc2d488750aca196c3714131862201cc5598969136a134c70d407386223ae475d8969139e3b0449888f9095221fc37f88770ede21e4628877b056e37e41ba8333087204c418b8315073e343c1678073021e04540d781fb0196240c70c4ec393c214e44ec4ec190fe1bfc75fc3751d7b0ccc6064ebb95660c4275cc3111b8b12a46e24487890e16e43254eb7821e1362188c31111dd3ace3c884de9cb3186c4f143118622143472c8eb29d6b0adc1998c0d062e1dbc3d04eb3892e273a758c1e9040536e601a802f1b72237272cc3110a1a125c753896086230c444778e538a1a23a44908961135a39644e74bc58bce1aca1ddc3bb08de0fc2188c8ef056e144c2888311121223444b4895d0cfe0e145058e4510aa214c5518a15174e3662188c5110a262f141888ea7136936ce33e8853142a2dda188c3110a22144c2698db3070a282c1998e529b670adc33e8853142a0dd46d98eaf806200cc17b4db38cfa21543bc8db29bb3179c2b44bc59d5a24644708dd913690cf615b833d17893ab61ba8e61856e3982752c2190b550c46049808f12622c5429a429b85360c444c18ead1d423a92756c3111ce5374e15e8dd29d533aa44c14eab886a289a754c97f12ae3a9e15e8385143307a450c4ea5982625da751cc131d43166443b443b88761242749c33918193a06487800d0022003c4024db18372174c53748c990aa166656b8ae286230a6c2cc831112da328474089b910de32bc4358aff0ef623244ee867d13de38dc6198db09d1b26a462f89ea9c6f12546bb4d799af22192188c59905360c444b083751d350c462cc829b06ea3a6c746867d139e3a7c74d892111d238bc46489c91c6e25241888e929c6f3a6c6508865152638dc4dd4e9b8a1a3a4a462c4150fa2016c46280048b331664269829b06de3a6c74fcabd10e2328274ec15d014a046274dce2f056e0cfc1678ca110d6219443887870f1e1bfc18b8c0d0142032c392873f05e2057408c4be381c62f8a74cca4b059d3a5e00787ee9d2b003c4244e2f856e0cfc1a8886b10ca1dec3c78e2e9d271af4748ce8b10ed0c462888513056e0cfc650886b10ca1dec3c78a93059e0c5c18a86bb01720c42747c67d1d1b2154745cad719413a2630d89e09d0f11fc29940fb8efe2c1c07d4e859a1e37e4741c1af1439166614d859912da3a06650886b15fe1dec15b833f0cfe0b3c46489ef018a27746d8c9551b62271a587c3cd1351166614d8375161d0b4e15b886b10ca1dec391878f062e0c540d08599044a01540db8119017e0b4a73fc59904492c3e650886515261af428885130d760cfc15b878f062a09ec18b886f195e21ac3f284d3159e39e4587890911a21c443a281191cfb031c2564b0f8fca39e435e85130d7609ec3bd8d0f1c7637e40d7849d161d39ee15b8e3b059e02fc08c4e79817e12b273bca450e3d2c3e472891d1cce0cee2888b0e85370a6c19d8e729ceb14e44bd4e73893a25d2738c0c301fd39be308897c9cdb1ac435785fd145d39ae1e884009cd3058c178433b85360cec72f4e678e2e1c6c3778d7f0e1539960d4823a9cbf12744e24e598cfe21543bc83751b6739645db433b9b660a6c19d82b706de397c4aa8e61866638fa72fc36f12da397c4f78e61138d398e2be8daf13d5398615b8db113ba22ac3bb8a15146d397e49c890111820adc269867f10aa217c55187790ede1bfc71d8df906662edc16781af017e397c1b7843902320c5a72fc7430e8a1bbc6bf86f29cbb09d413f81fe9cab19fc42a8aa31ca9396633f885315261af428885130d7621543bc8e3b0ede2a8c0d78021056e391472c84ab1cb70ebc5984e598de21bbc3a2871b023209ec18e4e578e2e1c2c1e984b29cab1c5c38d870b1afe1bbc722c0bf147935fe1e384aa86770adc1ba83331c7e134c6bf833b1c361aec72285110a26395c6878abd10be395272bc4d31afe0cec72285130a220dd470d86bb056e0ccc71f8bf11cab19fc729c2b711f224c47298777142a1e3c1788d99014a0c5a729c2b71c760b3c05f8e5297e3214c42f8a150dfe2fc2729c8f91262366472987849b330bc46a98d9901d5394e3b7831706220c52726c3c10ad139162698e1b11dd2c3e587852c9c3721e43bd8df91c760adc542887f0dfe21dc3b78aff06ea0ccc21c839f062e0c5468782cf053a064c05f867b023223e43b4c7430e8a1bbc3b48e4304490cee15b84d3121223444b4837506660cec33f86bb0d7a215428985110ef21dbc71d82cf062e0c5405f83109aff39046bf8e1b1c8a1adc7268e530b660adc1998d1e9c9b0c2430382b70d5e1ab419884fb1a1e0d8c3bb877904c21e8472a8e4d1b56391a72ac39f0552393a722ce411c36391443c88ee9ca30f442ac4e1b9c3606ec47785131ca2394e72385e70be212744e0860b137d394618486af0d5a13ec1b186af04c20cc435b81bb0c0e39443bc87a1073e391c1548e4d1c9d39463578261066206dc0d781bb0c0e0adc2698e3b059e02fc7238e4d1c9e0aa43058619073e1e843b78317062a29e608c8a790449393e24e89c09c9b15f43354e47893a26f26bfcd7f1c8e282a725c539137d39261e884b29c8f21e4722c77b176d35fe5058e411c8a1444289837510f21dec71d81bb09a6391c43f86ff06660e841cf808f0552) (q (ReplayFast.packedGroup 6 0x7a476c8574954f0f4455382d09e5b1334795c2ff0d213ca61548f2783d207fa792c53d14393c8e66c8bf4919f233c1674f2183760aa477787a3073d3c7e17e888e9e3b042c083816903153c6e2f085a89e3307a43f74f1787a60f2c50e4f1585521fba789cb5710093c4634e8f0f987e21920b6c16d03153c362e9834b0d4530560de8c149e1717ac2f4806e9e13035c16f460380d601a43014f0786be0d840374a738d5e1ab41af836114e52da635786ad0aca053c5b44f05902e15da781c36d0651219e1a48866973f21ac34d477f973e1dfa54fc2b5153e0b32780c36f132d3bfe194825b065d347e15a83491a3d3bf619c8dae9df7192c77cca8b0cf909de13b819904453556194832d051a355277bc1d50ac93bd61a481bb1ddd3bce6138ef1961620ea777c80d0ef63bb62a98eeb8cea0b32774c42f07a93b9e0ea85eb0bd20b74170814b00dd286e0da8a1a869f0d3c771c5d30d353b7e29e82b916613b6e2e385370c223b8c35d8edb0ae6205c6288ad7107a1a6c1cb864c9db7171c7708eda9dbb00d476f4edb8c223b8c35c84611dba00d435d8edb02ca14dc2e38ae90dea1ef45ca84611dcb0eac1f64ee38b8e2d8276ecedd0b8e3b8664c883a9dbf28947694edd8c2214dc2e3864b07ea2e5276dc6110b8e09f41398b211db320543264ed7867e1e0276ac16f01dd3b4e2308ed182ca2802767c2f104fa0bca511c53f14453b362ae855f089d00e60078011007111d628a8b3a876b11d41da4ecb862a3b260c9824504493a86750886c9d8f20345374715821e1c5207dc01f003a2b2c54280fb11193b162e3864a9d7f21943b684d69d771d2c4384eaf85420e7a754c26906c533260dd8cc8954f2a9c2574ea199b2192a574c09315d12b762fd8adc9d0b0f445ed4e7b8c161aea510ca210e15398e1e985c91bad0a9633e8853152638d214dc2a513060a6c726850d1ce625da726c3751d421af266dc5cd0d311da61a1869c85370a944c18957053626043b486dd12fa0dd415489710916393466d86ba9c9b1b744be8611130537e60c483a4961f0af41788d99013e28f20f1c54303c615d23b4cea9054b01cc1528e9f0ed122162be86e08ed31da44dc8ca110d60cfc4b687e5056e0b3c05f8e3b1272240446084ab0e460ebc5878e848ed3371c4b689a91bf20cfc4b6893912022304650876910de21c4242847f195e1bfc6ff852f110a38be5128183053a2802152c07312da0a6c4f882a50dba27ac19982a91cf625b436e89eb05520ccc726896d0666343c0d686dd13d63abc3cf8e2f13ca179c73185649d5f25b474dc2a9110939ee4ee8e539c9a22aa727c7070e1d39363bc87a11109390624a89c69c5f0adc6c64e1b8a5a380e0ad85349b8b122421b864a97e306b472642d38a8a1bba152c07312da27bc15b83330cfa21543bc8bb706de2fc213dc09f01d501ce15b8073067e0b4c48488d1054a2574650886b10ca1dec3c78a9306ea3a6c18b83150d7a2a6c35d816104f628043a08e7a8627122c4ad42d380e60cfc15b82a506ea3a6c1898ca110d6219443887870f1e2a4c37f83170d7a2a6c35d81611d5e0b4c048888486273a6c18989ac85a70adc432878f062a09ec03a87110ed61d14169471d87be15a2152c073067e0adc254871d0a1a144c1ba8dc51c5e328443588650ef61e3c16782a5062d37166e28ca09b8f125424b8d769b8b21c437f8e92997f18941f58cbf16751c7625483751d361c7435e4ae9812219423b4cca118fe14b2204c0931ae10cf62e9870a80e701cc4b5833d12ba10242868e4112c11026199837511a2224448482b70d7a21e443b876f0f220c5410c840912c21c8c26b8b85080e25942d785e70a6e258a19ec073067a143424b8960867b12a4039837511a2224435e887910ee21fc3bd86ff1d7e37144b082b706660dd43b78317022a043c18a8c591a1e0b3c13b8199048a394a039c07305360cf43b48dc70a1a397c4e84769856e1b743b48ae906ea0ccc154839f0f461e843cf877b0ede2a4c1678d0f1bf20c5c35e86bb153604cc0d781610a1a186430588e91242380c5004ae9856e273447a88b5125a386c2868375066621dc574876f0f22275c18a8b8509ae08644ef84070bce16ba3b4c4d31c9e21e443b887f0ede1bfc75d87689d831edc1f647698ef60adc4d988f5116a0dd41998439073e0b3c6878317062a37e414e80a1035e1da473d4e4f89a60adc7278aed0a260dd419982a90d760e7c30c860b0f461e843bd876f1bf20b3c6878317062a028409981af14f13ad62458650867b0adc2548497067a23f445e89d10a1a0dd419986bd10f221dc43f877b0ede1bfc68782cf1bf20c5418b8ebf073e06bc0878115053a394a71bc76d0ff50cf6254807305361b7419e8e3710f221dc43f877b0dfe3ad475dc3751d730ccc6ed4eb58ede0adc47a88b506ea0ccc1d0839f059e343c18b83151bf2061c14e80a1035e394e06587250ec61ba470682249c6f0dd471b86bc9c37304c4e6433d853601cc76086dd06ea0adc35e86bb1536143428988e9124227341998ebf1d6a18643d187110ef61d1419e82cf01720462039c29b00e61a5c36f4e198bbe158a188c729019509562b4813190ea16ba039c07305360c4455989b5126223e445c89ed12d221dc3c888790ef60adc71d81311ca6273c59884d709b2) (ReplayFast.packedGroup 6 0x304447808901da125445182b500160024003801b099a212433f88550ef20b3c05f82cd1c72217c37f8853142a216c5228cd9113e054c29186d50db205ec303801902fa122c6ce83a71a6233746a98f5a80370304447808901da020c163806500c600ac0138025001600240038029020a05f40b6816b02ce131c1f3801b11861b4436a86071d562ecc3f6832f1e6608f42d3885b0ad2291459288ae9d570224060888f01da0094013810502d6018c0b6801b11861b44003800b0012059c16387a30f422bfc56b8f3311363284755884a9e670194031800b0012001c194836b1d571b5c79e4d9d8016002400383a117660cc4755401b8182223c04480ed092a228c003800b001200940138105093a1f740be8153056a220c00d837b0a1a2d5443c887710fe1dec3c387230f221bfc71c82f105de067426b84d917660ecc0528d9d022d02260058009000e022424a884c9e2b0dec0608f1481130224461837b01823c54003800900160224461837b00c6062c060888f056a009c012810501c60bc43c388791f121af278ac88f056a2224441800b0012001c26688490cfe39144298a93142a354435d8a9b1b310bb65ab884a81130304447806303160224013802509861314082408985da125403180671e2a0cc40448f9511761b5c7994f95868e0d14060849511460ad40058009000e3e5433f839d10a6285417882ef1f2e3e1a727ce4f00853e5e33f885d195e21545518e450a5e143c7c24f9581820ad433f885510a6217c5518a150dfe0bc417783a5030639147c2c8891106006c075872f144a35fc0f78bd69e2b0bb4031818b001600240038bef06da3e1436886d510921b643038f1500313d6e33e885d195e216c52288891106006c1cd82a71ae2395437385331e6f11842b94f158cfa227c2458f5a97df030444782b5004e00940058009000e2fbc17880e3020a1334424867f10be1bfc2654bef8016002400387870f1a1e8c42f839f1e7a002c0048007099a07f479b801905fe3c52265c3a103060e7c060888f056a0b1c01380250016002400380e3020a040c26684cb0606212444f88a303f219fc722885510a603ac3bc8a150e5e0b34177874f0492064466581c085db018c0c580c1111e0b1c032800b0012001c425836b01120bb42668baf1091285e512872e85db030444782b5004e00940058009000e3cdc08280e305da285c42442ed86920304447800b0012001c17f87ef16ae0ad443588710ef61e1c37f82cd17de0bb2044c06500160024003836d06de1fb419380890da93e4e37f8bb29f230a541ca4f8f846e0e3c1974f8b8ef61e1c37f82cd05de07ec7c54f8d8c4e1b0a7c5c349073d3e0e1bb81f105dd3a0e0db8e829c730d1c71c4f6d82fa04125d9c36f1765022614780890c6a08f2755c3290fd92cce1e586ee860b14fc3a340c1801600240038b3310920b1c0798305056a009401481890cfe214c42f8a150dfe030417783a503be0a647b640c1800e002400580c110962ccc424867f10ba32bc0c4836d06f6230c61e85350a121b4436c889f09160062060c00b0012001c59988490cfe217c37f885d195e21543bc8ad703120ad41a480c1059a30345e8837706f206244448883003630f4351853508ae3aaa599c2b5001600240038b3310963cc47bec3491ef93cc64268495114d2cce003800b0012213c599889f1f0a125445180c503120ad403180671c7e0cc47988f338d6212742814f318016002400386dd0d0a1a2400c8f330fde0aa45ba83a5160e1e9a599c00700160024427849511463e1415a8f311c7e0d1c1a286d711861b7400c80c503123e0c07380e5166614bc7c4c50d1f0f12743ee4b33856a2224441801b0ffe1fec40387e50ef61e1c54986ff05a20bbc59983a503220a847334f31800e002c004884f092a228c062818901e60b1c7bf86910d1a22bc18085830032227c1e88f309f0b018c0058009000e0db41b7837b0fda230c36b86cf0da2146c29085231ade0224147832e9f07001c0058009109e125445180c503120ad4031806701f21cdc39a8779142a0b3c178833106660db41bd87ed11860ca436b86b10da2138c2814f818b060c027bfc6910d1a16041804d958a6e0f446ca85509efb03147bdc2cf0ef63de64358b569eef188438b438d871a0bc40b186bc9eeb028408b4f73871a039c1784f71805600a42bf856a9edf143435e84d906da043419447998de61e62587c3851112220c33f8853152628541c486bb15362c3a7b6c20d1e313dae2e886989ed30eb42094f678a7227ea76bc0c51dad3d9661d82e29ec718247b0c53f18b9353e28486d488730dcc21c43898712353a599c61716653d7e1d28139073d354e1508d530ca13d76245882a9eb72174657885b19b219441cd85349eb3185c28886b89eaf060c2974f558542354c3264f5386721a6a7a8c48b0a693d3e512816314013d360de834505993d2e1c58d530d753d2611b85aa9e8f06243fb4f4586f60bba7a1ca9316cd3d0656b86991e7f2a8c598854b09553cf633d88488e7719f439d88529e7718cc31880889e73365c5054cb58a6e07a46ba87850f122c2c3ae87c5148a154410184050aea16cc14c847b19693cde0318027004a042c08380ed03153cd629d853d0dd13cce03280250052084c10b828505653cc62458b16954f06ec5534f2f8552))) (q (ReplayFast.packedGroup 6 0x1e0038a729e0f001c7834039800e00e256ec00715b93c2e0038f0a9ab3001c6ac4ee7800e3b9a5b4c00716d139b60038e6c9c67001c7194d69800e35a26f6c0071bd92fce0038bf29ae7001c6b9407f800e01fa595c007165501f6003807c8103001c040403b800e00ea01ec00700792b7e0038ade8beb001c2fa4ce3800e338a6adc0071ab5206e003881a9707001c5c14b09800e2c22517c007145d29a60038a689463001c518406f800e01ba515c007145528360038a0c945b001c5164f47829e05141954f3d88960f8279dca8d17b53cce21e84289e6309841594f238532084278fc14302513c6643c8aff1e793c5612c823a95fb0db457e4ed18bf21aba755c14502553a7e15a8ac29caf115c7684d9d8a1a29f22f7c5e1003217bc42485b31b3a001c2f788490bc200642f387f30faa28342d9867d10be1bfc42e8b0710aa2a8c5858361025e00b43e9879d14de184c0d682e3016e035406c87f7109a06245e8861501f2039c72b4d9d9eba3bea2f7c0070faa28341b085e70bde367436b86b11d1f053472ec2df05c60bec0ed4d9d800e1f5450683610bc200642d9807d00fe21041ca837b1b3a0b7c0a08ae70fda20ac3088df789162e2a6cec01905fa0bec3fb87ef055237e44158f230f49286e1e983cb143532c653788611961354e0f38e5d0ae932c60d88a1c97df03145534a779d3e29da556c6d90d9d2a9e1e88aad154d2d361a281bd05a906e615181b903fd1006020840095e718ac3674aa783762a9c33a8a7095ab11ec14c866c916f0db436a48af85320e7a200c3e90801229e297889798fe2d5a449c5370ae9222e1bf8a2691131b6436840658c6a147436a402982b2056c35e40278daa196c368402585520d2468b401b95ae1e82005c4eb0851002613e8271073d001e44580270016002400380290036225c0328849004a22dc45388af05c60cc444488931ee216cc5a68ca71095222600d8897004e00a4171833103d22222453c00b0012001c453882a91870b0459848bb8a6e1542453c00b0012001c4538f309113002c004800700ca212433f8853142a215456b88890036225c6ba87ed0d3a2fbc42548a780160024003806519962122451caa31761227e0c48c3d113714d422b848c911f0f0c50e40258016002400380651092222400d8897004e0094014867f10a6217c50a86ff1aa60cc41cf83a105320aa40be81891126223c17c8103041a038c0ef82f49113001c005800906de1fb400d889717de0194424884b0cfe215456b8ad4818314d432483a680cb030400d8897004e002c004800700520b8417182fb05fa1a2419887ef0fee019400c82a911120db41bd88c303121b441d385090f5122260058009000e019400c801b112e009c01482e105fa1fdc1718331113e220e0c4848b074232c43d3406580ca230c453801b112e009c01482e3000e002400588bb10960d6444d82bd06f60b8417e87f705f61fbc198888911061254451889f0312010460787a30f421e7c39c87870ede2a4c07e80ff1aea0e3418b8a9b0d7a039406181e515e522ee1bd800b000e002400d8897004e00a417082fd0fee0b8c19888ba80cb030401380290036225c170868900ca002c00480071b3a0db41b787ed0d9e21143688f3b0c5608f40b9832e9b3b002c00380090036225c013802905c20bf43fb82e30662213c0fe884b117706240b6c17b0741030600380090016006c44b80c1057a1fb45f7884b004e00a40b688c306f60b8417183310d3a21ac4388aff0dfe19f41d088bb03123c7a0b6c0070012002c00d889701820af43f68bef02da212a6a9c01b112e009c01482e297df009c0148b0f86b20b8a0b6c0070016002400d8897004e00a4587886b10de21c457f8caf0dfe19f445d82e105c60bec17e83310fde1fdc5ea818905520e8429788b706da05b2587c01b112e2b5601380291ec9132e1e584aa8183006c44b802700160024003802901820dbc3f682e306620d64425869d0036225c003800b00120304013802905c60cc4170837b11860db4435886f10e22bfc65786ff0cfa22ec17d82fd0fde1fdc5ea8189055214bc45b816d8a121b6c36840c18036225c013800b0012001c01480c10f0e1e343d1885f0cfa22ec17082e305fa0cc460687f68183002c004800702da1e8c57f8f3d01820bba0bdcad50f4105b617880e30036225c013802500160024003802905c60cc41d0817d020a3d1a060c01b112e009c0058009000e00a417082fb1e31006e00d88a681130d146fb4067871e0c9a031c345059a00ae124839e80370304447800b0012001c24a88a300361334424867f10be1bfc015889b06de0ccc5878bb31d1e230c0be8bef109500ae0058009000e0304447801b099a21240448495114619fc42a8aa3113e020c163806500c600ac033802902da05c40b98167024a140c25583d1115e05ec1bd88c30da21b54265836b0d4e15a2265c06500120c9c11e8bc507cf18ac372417b8016002400380c1111e006c2668849011212544518e45056a19fc42a87791c72217c37f8853142a2a8c0a982f102f60bba0b6c089092a228c00d816d07223c54461417b89960d147c2416d81120b1c032806306520cc41b5817b06f6230c291816d0da105ee060888f056a002c004800700361334424867f10be1bfc4298a151b3a0bc40be84ca82db) (q (ReplayFast.packedGroup 6 0x16cc497848b00ba2a3448d84bd0d06216c66c864b0c0e3ffc1b144bd951a246c66986ad0b66030448382f9203612f2546ca8d19a636525d4c91715da24ec614867b10aa2c2c495853919a61ab42d98a1f201103065d48bb9126e2fec5c980c097f72bb449d85c7193a24ba5f2c5c71a3d2ee66698ba90182204c37f86b1066206241d08bb906b231da5dccba919a61ac4198807900ee01ec74080c110262af415a82cf018a40225d4c0c11472216c576893b17521b5c5d54ba9818228e4436885b15da24ec49b867b12661b6c4978b978b8e1a62539c36f1d25227e6a7852e8f4b2b5c5d240c1995a334c48b891b018224bc576893b0f4a14dc50f85b318151e9648d80c1125e14dc576893b126e1e9436d8c9d17511e9648d80c10116221c499867b10aa21745518ad7195e2e3c2e985d11ffa28943ec8bb1113d030606089370b8e247c29b849512362e5c48b40db8b121a3a060caed1276334c06089330dae1ab43d285b30a6e03cc576893b00f201dc03d8e8118d629bc2a8890b035a002c5dc854900ba0184539891707a2246c1f0849b01b52ee61038bb90d19002e04c80950d1e002c10647a583122bb449d8cd30dae1ab435883310b6601e403b8359122630ac1b786cf0742181c5fd87a4818332b433d885f0dfe21746578cd317ca16cc3598331031203025f2c53717c91f56250849f0fa940a615a82f2a04f0f445ca5025918e022c44380e701ca280a811c53d0322154a810c5390b6a302280fc5111675407631386bb04fa224a771c3411dc5406e0d68c7d8cf631f442a43e1898212641f0501598a61b02809cc870d7540361268253074d402e21a8534a00f092c1554e878a223a1a5fcc37f0d792bb6576890b17f2339a67ac5cb0e15339e1bd900697f32fe467a887915fe19f44998611125e1b746734cf580ee01e403d901112462fe43038aed12160dec35a83950c22186c0f4892f1256339c2f086dd0b5216ac49984270cfa404c4298a151ee235d44878ae712252fe6576890b06f61ad404d809900f201dc03d8937202a40342e3892f201619b433786df0d0a1a1c48b853703d22fe43128627203621e467a501b86f6231c04b80950116221c3c38c511e8a0bd42bb82bf0582038c1f481090dde241c073871aa01b01dc03c807b201a24da80ad015126d406614e8716a02b16cc03b807900f6403680b8923122e14dc5cb84971235402e30390078d7621e429b8fc095db026c04c809500f22bb4497900d0c0e405449985830ce219b436e85b3126e401c805501796c24042803c37b200e21ac503501580ee01e403d867d10a62a4c67ad01119ea248a809c07700ba404c00982390251404e03c805f0faa049c11d50118a1a2d52806d00d10ae24ca806c37b201a1aea807c5e10d594036576892f0b060dec04c809500f221e4803900b921e0bec10b8215038e07da803d007201332b448d50078f0e1dec04c8095056a3dc40ef8211042a06b417f8c63120d2bb6576872112652bb632086b50132025c04a807900be01ec6698cad1236247c576890705fe133408580ab16ca1b8448b863f0c2214dc77885b30b6a24ac2d586b305b60d64732820c95db247c03c807700f62bb4802c50d200712744914aed831207e41bd808b110e2bb443c887d10fe20343c38caf0dfe37fc29983a1074a1224241824b0c923fe43878f730ea22162800c0b7059e035c4874b7596ea0aaa7ffc07b00c2125c24d8499085229943ea4ffd869a1a727fdc3cd095502ae04b809500ba042c08480ab01c13fe6463808b110e1c36150870c9fef173c153864c9feb158c2b4820b0b193fce7a083d68c3318641c586ba9fe30d2c2e78ca69fdf073c1714fed86fa3fae31386ba95f7010457d4b6d87822db27f4cba116ad3f9e0d682009fcb128406e82e29fc70d2c1cf4fe188ae11943254fdf8c3228027eec537143d3f6e1548c6f98de0e7a7ecc2a9074d3f5e29f859c97db0d645f64fd5857a1f8a7e9c191037d3f46126839e9f9f16cc32286b306620e7a526c67b149a15527e6c12706593f2e2de85529f93171c4974fc78fb212325cac5c7172933e62db8cf89f8b06246594fc38552122c328883d1f83314455b4fbf94ce20ec56b8caa9de3122c1e8864b1de215425fccb0517f1327604d80990b6616f464e4fbd8c5624aa7ddccaf18bd3ee60fe891e9f6f02cc07847c983761f244554fb586b20c9a7d9c5b50b353ec64cb8cef131d3ebe11c85ae9f4f0b8416e814b1f4d3eb616e8fab86aa0d5c0374fa985c20b742b285670296112c7d3c26900dd3e961c786370da93e8e11b8327052a16aa7d0c2fb05fa01227cfc4d90e9221f2507c44d029e01ba09fc13f0255057e286867b10aa214c42e8ccf15721e445498caf07a60f4426c86bd067614b40af8281141d3e761ad86ae9f371ac4356835d16113e6650683610d613e5e2e88be6827337f4296852f08fe04e45134a3b947626522acc023004215627cac8c3057e1bba7c4c05b1062175a7c2c0d301b204aa3e5c4150f961d123fbc907001e004400687f69ee30ad417740df815e037a7b2c60912f53d764ab897d1b5e25ba7adcb771311002e0ef8581124e245c2c1892f1eb6160c02f80610b0217fc302807900f634240fb80170352002c2d84f5b8b6614dc303857518a220f45fb4a7381320254108868b0419) (ReplayFast.packedGroup 6 0x1ec80288791eb21ffc463808b110e300429986b9144a00a47ef40ab907a122c02e864b126e002c49386070c1224ac2f385ab0ad2069c3ea405d8d3221ac57f8bab0016249c0558cad0d3221ac3f2886f195e21c437f805d039e1f5448f405d896a242c48d88c70116221c02e833113fe0b8417e890703122f5425684ab0a6a14bc1d0829d0546030c2198a251cad27fe521891a80bb017416e82e305fa02bc06e40ab97462d6448f807b00f201dc7408cad12362e9c3c3877b171e24cc03d807900ee3a046568097012a241c26682b501560bfc4858349059e02dc5f181049227160414f48cf8692219e1bd8a6d16a912d600589270b02026404a84b4897b0be417044b583aa2f1a16dc33f0d350a7e26782ff0d2507761bd8f70837307a415a848b00821d6c3c387c3040608041798deb08060a7c0d783ab07d64092060c8671075002e03c807700f62bb449d80c1120e06e44ff800b0dae24dc25a8ca31d0212f443582db097a21b466c886b101a06e425a8aed1276002c36b89370db624bc2a4805f00c218144ff80c1120e026404a807905fe245c2458a6f14ce192c0d6892b0c0e08347ff81dc897b01ec03c80770182241c0dc84b519463a04576893b097a002a25acaed127606e400586d7126e27fc48d8cfb122d0b6e77a890a801701ec03c807705b63a04005893713fe03044838913096a2e7415a80b70692233a25ac00b126e06e4489807b00f201dc16d8e8113fe030448380ab05fe347c48542db837203044838c1f16c9002e0dc8aed12763ee40dc8aed1276334c358833113fe0304483807900ee01ec497800b1d020b6c61784b5092e1254348852505fe1b44485836d1e410b6e03d807900ee24bc0058e8115da24ec66986b1066227fc16d890b03763bbc3d1883d1fb50b6e0dc80c1120e025c04a807705fe1a4408184cd1f6d002e0dc89ff0182241c17e8ca31236245c1e8800b05c206b45c38e50801706e4060890715da24ec48b848b1946246c1e88cd305fa1ab435889ff016e0b6c257800b0fce242c66c8d0093ff334c2d989ff17f62f7a4ffc1b915da24ec36b86db1f9224da489c0c1120e307c0dc44bd8dae1b6c49b8a09125d12d625a8c2e83bb39942d541b9837227fc2a4805f03ba2cfc1b6836f122612f448783591f6a0b745a6c1a703b512f6576893b097a27fc36c892f03ba242c15489330cf6216c3ae81bb1e4d2cfe0ee890b126606e433d8853142a21543bc80c1120e025c04a807900ee01ec59f8e81056a06ec1788cc105a12cfe576893b097a27fc499867b10be1bfc36c892f03ba242c154839f066206e442a8aa30182241c6ca82de83bb27fc49981b90cf6214c50a885516162cfc48981dd03be2d341778f7117da243c0d6835905b92d3659f8913037227fc5a6890f06b22ed416e4b4d95da24ec25e89ff06f20ddc0ee81df126606e433d8853142a216c66c88550ef21b644978cd30182241c4638097012a022c44382b505e6038c08180b7169a0b3c1988347072e35c464686b283bb2cfc48981b9126619ec42a8b0b0a92026404a807900ee01ec10681ad17da2ee41b68bb51d02077469f8e9e976b06b449989ff0cf621545858cd317692fb64ff8cd30cea0ad42a98bed121d2f061ac86b29773025404c81b9041a06b459f891313fe24cc33d8853142a21543bc8b0b19a60304483809705e2038c08180b705a2243c5dac3590bfd2cfe4ff8933037219ec4298a1510aa1de45858cd30182241c04c8097012a0dbc15e82ef05e2077c071820d020606b45db890f05b617fe5da86b2837324cc576893b097a27fc33d8853142a21543bc86d9125e334c06089070132025403c807700f606e448982bd06de0bbc0ef85ff12160be47408bb7035a084425e8aed127627fc36c85490b0917fe42f86ff10b63364463808b110e3a6c15481e506620cd419b8bcb0d6635c468141b9861224cc576893b097a27fc33d885f0dfe216c3ae8cd90db224bc66980c1120e231c04585ff121e0be41ac890b0d660aa42d986530c9a2fd422c8489179606e438b81e90e06011410141b995da24ec25e89ff0db224bc154885f0dfe216c3ae86970116221c1bb81e5073e3d7c0dc87998f320d4a2ffc5ff12360ad4576893b097a27fc499867b10aa1de471c82c7060607e442d87c50db224bc060808b110e28f45dc85c90b9628943828043167e245a2ffc2b5126619ec42a87790182241c2ff833120022f045cec097012a01dc61481048bff017c25e8aed127627fc36c80610a92334c35985ff173a1b1c7ff4b9d892e30c419449ff897a27fc32086e493ff24cc652892f126e1a0c42a8d4f097a2e742de892b13fe24cc34188551e4a2b5c32d865d0b56152402f869d15c60cc4489823903b60b8a792caa30182241c6cac0b701ae12b448d4d4f95ae2a8c58580c1120e329449b82f9122e14dc34e83311e12246c53883d1035a12cc05b82e4994b24dc03c807700f63a041a48ca4993b08e42d549ff973a2bb449d809b013216cc2de8fbd0cd912f649984bd13fe24da63bc0d705c527fe3418bfb13fd12f625e89169853126c24a80f09773231c0458887017e2ea41e983cb14363a7c60483451e492ea655184aa951b077c52944bd92662ea44978cd309161ab42d984bd12163be468044bd8a92334c49986b100be2ea403086ad0bfe))))) (q (q (q (ReplayFast.packedGroup 6 0xad416782f1026e055c6a74fff892a126c24c884f0722152424b89bb1f920cb435986b1021a04ac60186c714ca101c26e49ff9fb619fc42a8ad7092a126c24c884f13fe34fe5cb89c093ff3ffc318863313fe003c34d83911a7d3ffe5d289bf1a0a16aa7edc67f10aa2b5c24a849b0932213c11c89bf1fb63f965d289c49fb712547ed89c7093612644278239137e08b410c867f10aa208c56f8ff913823f945314ff98db23e6a7f2c495093612644278239137e14e433f8853092e26ec61f822d15be3f6c4e3821910aa208c33c818f123a23944528fe5056a0b044ba835917823fe435885b308ca1b642d089c10822183c2878a029ff312544af849b0932213c0d3835905ba0be461e89469fcb125424d8499109e08e44df81a703f23f9418f82b512ea31b616e8c6d05c53f9630386cf0db23f7e30489c09fb7125424d8499109e08e44df867f10a62a4c30d86b51b8e1ae27e9c2e312e93f461298fd08057093c0154a95857e07847a24a0f952a282a005c00b141d3e860058fa09f4f002c7d34fad80163eb27cdc00b1f353ea60058fa8800f002c0034f0780163c1a56ec00b15b93c2e0058f0a9ab3002c6ac4ee780163b9a5b4c00b16d139b60058e6c9ad3002c6b44ded801637b25f9c00b17e535ce0058d729657002c595400f8016003a006c00b00190046005801095bf002c56f45f5801617d2671c00b19c5356e0058d5a9707002c5c14b0980162c22517c00b145d29a60058a688093002c024404b8016012a037c00b00dd28ae0058a2a941b002c5064a2d801628b27e4c32d1f920c9a7e5c013034e0cb47e4c1711d553ef60de8a6f04a60b3227bc5e10b5913ce00584f709e601ba7ddc1491e113ee615b89fa9f6f14e47e54fb380163c1c3578fab84ce0b8a74ac00b00223a527ccc5090da13e5600581d51dee159c2258fa69eeb0dec4f54f6594ea28545f58f5d8cea0bca7acc00b1f553c960058a0d0b553a5e00580111d2d3c860ea82e09e2b125425080dc9deb0e3c193828f0da93ba60f48537037615544048813142a1d8455e82ef03fe0e5c1664ed798a6224a76ac611202a2c82769c00b001a00442f7423b8b5e16a4147823a9cef002c007800d00221fb2393c7270e5d399600584f909f63c1c6ac4e5780163e643564e33802e108c11e415f999e18440af4e1782420cb2187c30f09b138264be89791db626026cac1e91fa535e61a58d71854e0e7a6a7c70b0e1e1c5c3a888591ea9340e49b8b3099af137426b81611ee9334e31886cc9983077c4494cad88d210ea17bc385057a0bda5afc69916be2d52652c0a7022d328e0c18408993708642ce4c8d94162d7c7a94c85966221dc3614c39990a2e92618c983185f186c4bd4c1f9af23d4a60acad71ea52fee30d8ce697db0af45ef4be3857a25ba5efcf0f0d312f4e4b783391eb92f1e0ba83928a0f01a42834bc39322171c4c64bb9927e29cc4b74bb587a2335a01cc00b001a00e25d5cf6512f92e8e73b8c7a973b06245b88ba6970f03145e14b3f8a4218d43664b19852a18f2576c00b001e0044006884a95a339844a94a338526241a50dcf7d128d241e005890693ff16f42e389bf0c562702039c2c700e524ee24a8fe48c77170460a46398016050403745058c72021c31d45018a0201ac28249378cea3e52499c021143501ce35a8072925f00cc704492b856e3b5a493c5391f65220623b8880923f14fc519491b806a3b4a48bc3ad1dd1243e0d38f14816302c476a490b80162c62483c00f1c65231e39e87ea910f2ce463a481b8d060cc442a87791a1d1f5615e88468cbf0e146ba400b8016245a300c013039e206a25ac34918e902661dc849507bd022e359807b86623a7a030cfbb10f9002e656800b00c20ee41ef407983062f4a02fc7691b7d01762458efa8017002c493808b0ac60264497805f1266122c02e892b0b6601de3048efa80bf002c493808b0ac60264497805f00c20174300892b0b66159c48f807900f6125431e84b50cbe24ec70b87d5107a073c03b465f8dae197c68444b5923e002c49381c90fa902ae0208204812f2d8c268408b8116247a04ac7ff18bd017600589270b66179c02e408b811624bc04c800b124e025404b890e813701040f48a82812b022c04a40998016249c2d985f100b902560058927125e15f4499868110a628542bf890b03d20ad4177836d10b6291442a8f4512760264367865d012902663038c9b0ae90256497809b013219bc36c86f7126d022e005892700be122c04589330b02242c04a883d01560aa468086510b66181c3048a310ad224ac0d385aa837301045688c628157242c245800b124e34042d980978ad2073c3ea4095811624cc00589270b02125403b8c510f0e1d6c3f284951236002c49385811216025448380411871025600589270b02242c0f48097012a0bf4266810b021202dc07182f30cea15dc25783f7187101de3c3890b012e025403c807700f63a0415a81e903720bcc48380e3099a30bc082408b95ee022a02ec05d126d022e33c848b0c82334c05585b3096a24ec37186ad126e17342e7808a896b02ac2d98cd30016249c03c807700f612d43598569066206b43ea81cf1d3e3a0225ac48b015620f43ff86790c8224dc37285cd18be01e403b807b0a121b3430386512006142c2878535030e3fe2045c07900ee) (q (ReplayFast.packedGroup 6 0x28a624b85850a3a157c00b836d07be163421e8faf09e2127419283210356077c10382dd20b24144514901513c141664c0897f12fa2e444bd5057856a286282ac2b51ec5414e00b83df087a110c1f98478a0a3215433d89c2a09f04840a5832c965701bc20f8b2aa09b16ac2f18d5b1c2f3d6470b416f82ea05bc197504b821635ac0264a13837608021c1ca1311250e061c08383140106060c0852f02c603f2824c1e70c3e15d2738c00f1ce12e8e29f8ba29da30d7c76850478cde19a414182570afe0ac2822cb8d1411410e04180850c7941060e4845e9df30aa47794b6d99b21f143258b6d07f9393e0c381891c9d328e65183a49de73be45fa4dbb821e36ea664ccc90b6a3bca75dcebb062d40fe385873f022d40f63198aaca0770d241d05039850e19ba738c00d002221020c2c1851ce140de338866904c60ac281ac7510e1d40ce213823aa0630aa468b502f80220034007884ea05b0cdc204502b8dca1b4257ccaf91c15409619c817b1d25406e10a821304be0aca804c6350da93f4e0e782e0963b2c742984f778c463dda7e5c0d505bd3d6e1ac8bc105be03545844c9386f615b46494b11873e2c441664d5786b6355a763cb831ade3a6e35786ad09fa3c1a649cc930d750c6618e831905860b141a183411439387e5e584088df3186c37c89029c170aa46fc4d87838e0b726c0c6b10d5a35be2fb8f069a9f303c6ef9010951b36bc4af481b9eb6257a363c1cf0ad103de24a80f7138a1b1c2ffcce113110a9615e8e04846b08d400740f7892a1b1c4c480f7138e206c15289c081ef1254363898901ee26f42ff8d8712ea19f442a88530ede285454684951312126c24c884f092e06ac6a783311ad20b8c25c86b304ba283411f80870106325414685250da9353e24a849b0932213c0d5821906de0af418a45ff892a1b1c4c481ad0bfe25d46a6ca4b176d2bf676388788bff125424d8499109e071c4af81cb15be03dc4de881b13821b1c4c4867d035a215442f8b0b0dfe17fc1988e9a9037125424b86c71312206c2fb8b0909fe2bf44ba8f070d621b646c04afd892a03dc4de86c71b0e262240dc49501ee26f4363898909361264427881b15be12e457e8d8712e92bf60e5835f05c5206e24a849713761b1c4c48c0b1c3e271a07bc4950d8e262424d8499109e03dc0e78975035a073456f8afd10361aca57ec1cf15fa25d207bc4950d8e26244ff8975056e03dc6a685e71c0a26fa6a6c6b3096e15a207bc4950d8e26244ff897501ee2bf62f38e0b137d03de24a86c7131227fc4ba8afd029e353c4e0812f06620adc24b89bb09361264427818f123a239445284a90ad20f044cd8d4d03560864245868310aa216c42e87790ede1f1465782cf062a0c6c20283fd06e204541f486e917ae1c9448d80cb01ee14ca6a7c5f1181615944e3857f00e52bf624a89ff12ea1b1c4c4849b0932213c57e825b035635360ef868310a628541b78f70945319f44298a151ee127fe4ff835f06c22bf24ffc2e31ad212e456e86b28d8f19fc4298a930d8e27fa473c32d02e204aa363c8e7092a1b1c4de867f10aa1e4424d8499109e125c4dd8d4d14523f4c0378d4f064e0ca4119810d023a003c31886d50a1213626a7c4950d8e26f44738d4d092e126c24c884f14523f4c037867f10aa1de4429836d1a9e06b40e78fcb12ea3fe463a83491389353e50a8495093612644278d4f047226fc6b48975056a36326b4c0d905c5353e19681ab0282077c8044a29892a1b1c4de88e71a9a19fc4298a1510aa1de424d8499109e0cc47ac89751a9e0db418f8c7514523dc26a7c331092a1b1c4de88e71a9a19fc42d8a4510aa2b5c24d8499092e353c1ae869d1389353e42785f500de406c0e6825b137e06ac19781df1ade14fc69985749a9b125424d8499109e125c035806d1ad206b40d381cf1a9a01ec4ba48e7892a19fc42a8ad71a9e271468288e6a0130b8c7b889749fa701a41168d4d864e0cb41c8812a91cf125c24d84950932213c33f885515ae1b1c4de89c111ce353c4e290090ad20f7425d901b137e16dc6a68a0706623f4a80dc2390b563ebc31a8428a02b0ad44235009839e400e5ab89749a9f12544e086c7137a19fc42d8cd910aa1de424d8499109e353c0d681c9039a073c4af8adf12ea0aa480186b3200b0cc463a50038b66179c7ed864c9a9f353c2b483dd096e40063598fff86ba0d6c0374d4f892a16cc2f38d4f1fb718244df4d678d621ab41ae8adc9a9f12547ff48e7892a270433f88531526271c47389bf0c162d9a5bec40b144d2bf60378add1acd239e24a89c7092e270433f88531526126c24c8afd109e08e4193832f19c6050c095808511cd1b1e363867f10a62a4c4ffc495138e125c4dd849b0932213c6bb8ac70d720db43038d731b991b1e24a89ff138a1b1c36c8ff917060d6c56f46c7892a27fc4e28fdb0cfe216c522849b0932213c24b89c11a9e16cc2da89bf0b563ebc303863516fa224c36381df064e3ed40d5833112ea06b474f4d4f892a27047ed89ff138a19fc42d8cd9092e126c6a78327065e0d746b786d50c0e3ffe325848b1335353e24a89c11fb627fc4e2867f10be1bfc4298a1510b6336442a87910ef22c2c24d8499109e247447288a506da0e441c7800f08a23ffc198835d06b20d6c1d0839f00de25d415482a7085a) (ReplayFast.packedGroup 6 0x454662889bf120607a44af514f932e27ac6d7896ca29b2adc4ab4c5398a627c28a5cbfd12ad44e624b9138a29336bc4b25147932e27ac77e896ca27b129489b4b79a27a443c36b84970d5a1abc2248b79145e099438e5145a266259a8a1c9a12136256a89ec4972279450650a8bfca27f0ce4546513d87c644e61e0910f0afa157c38e849d0b02129489c8989227a12ac4db89b31dfa257289ec7e510d644ee89689c4a27301ac848913785c60b7417e80dca26b1bfc75c513395c644c6435912f8f0e2ff25c0cb8115c544b634e912b86720d244b751238d3a1a6435585b715c626427d8c49d1385383e891867d10be1bfc7d88e0f12b13ec6039895706ea376a707c37b1bb5314e85d8c531c1d2a3e14d8a8f0cf9384633d885b148a3ec4708912a9be3264c4f089690c3637c4677512b931e3a9c4b2509f937e186c84f512986ea2612893c9ef132e33844f850c593260e148625125816e03e2891c99100e625f2547ca8f1f61440688086b8a243411c2d5509f94162622094d0b907be427c2d485af220601ac0098129010a18fa88fc67b10aa262415e8d1d908e26fa18dc94d1ec624f213cc6d51a3a13c2126c651049a192a112c31b062e09e4112511d9942262288dcadb1389446628f8321004d443e24b910e950b2a1444a43038606040a88bc98906de206a88ace95001e2ae4426510f893a443a889c6e50d9d444684d895ca21f0f044e18ab91355443683789e2a217325484a5109932625a477e89e6a06b40d40df51078552258a882c2bd166122fe18388be825304a411a847709e143f64d790fd136d440e2d4828f0b5d440630888ef132108ae31b822a838b07140d550ff83a20b7287ecedb136534762398d1ca1f708d42d54abf83120ce455f5077a0ee0b8a5f1c2b517c5377e4778ddf181d43de35e86b90c3643da707c9951c1e278a87cc375132943de1ba898e9b6726541b78db2a1eb3c6434e8ba50d5543ce308861b13bd43c611885ae9c97392c4de4c2f8cfa214c54986bb185e388c877d05712c941f64c182b520f943b633d8853217b2a4c85e50eb8cf6215456b9003138943a631585aaa1cf41fc11885ab0b5e109431f50e5945e0d6c871c6e31cd943164f789e112d243144f350e1945e0d6c73650df97a6260286ec4e10d9616a286dc993194225fa86cc99918be26ca86bc9b913062e744aa50d5938a434e4cd89bf1f7e27022ccc683131221542cc89c48643128c19050d19362388c4dc50cf829a053c1714321892e0c82865c2950d990c865bd8320a14f0af47b1509d932a260481cc33313f136ce4ca89ed1b6625aa78ccae313192dde3c38aff0cfa264c5bb896894530a5481c49f9932a27a46d7896a89d704141804321892e42740bc832113f241fc2758a2906da42e42d484770022432c78c44eb8642427436584eb0b51427685383212172433a83dcf5905c527e624b90a7064228a41b3907b094a433c4fc85a908ee42724fcc29513f201fa867c4f1064a16ba78cc00d1e3143363e2880118bd432e2be863ea1931294863c49d109d4306252807ca13f42e484f83dea12727644f7909313d942c633d898d1192276a84fc06d0475414614a85a8864328a485890a7212a0c8435686b306b60d74037843d20a21b241ca4321892e0c8278cc8410a123c62190ca29213e425485883210afa160486050c5a136430e6298e22a183129484b801115da3a5c41a80191db3426c15486090b6e3b62190ca29213e429c84a83209e333c6435e43218abe0c848588394864342c41c783210a3a42fe28d902e86430e3c85883c1094a429484b84f100223a54190884d106a19ec42a8b6f016e0b8c80a8e80a17b388c4df45938b260c5285dc9e319de25aa85ac9e1216a27b25c8c9f113ca27bc5c889ea9f633ec44ac50b9887a0edc1ef50b7932625fc15b8316a16b26947df89e6968733844cb488d9686223267cc4a3094a212c41a884d19f20062859c4a3094a213455c8848a163021468e907a98930adc62450af8a7e42b66cb8e22a15725f44b88fbf12f542a614d8996a14f28a425184a5212a01f41c9509f892e427a361c61b0d85429668e83b70101428e17c82dea143003400c509f89460f8a84ec01107c5426e0f48a22a1331e1c5e45097894612940405077815a41da84ac4a3094a01fa849cedb13cd4246035806d06d1423e1a489789453125c514508791ae421c4ed508d8522422e11981aaa1130e3c1c8800ea10f278c2da89e8a10b258c4ea90839c4641e66298cee945328a483c50818d7618444e0507f852a0a342d5507d92da28644f75079802e0f8c1ef855f087a41e483dc17902e213c283cc00f12160a340d55077828204a211fc069047d41d614d8988a0e72a4c7114a29945241c60438085072541be29f8574a0db26444be8e61129d41ae4f689e913c625ac304853f199941a637c89b0a0a714742784a29892e28a4830851d0c621274829506783d21be26c3c2fb1b0d419617d82dc9dd30ad4774506393d61be44ef4dc38a6e370a282cfaf0a0a11e2514ca2920c3021c0428394a0bf1b8c356505d85ba0b8c17c80dca0b714e45265001937a27045ed89be9453021c00b851d200228a482d855f0b0207d424b81ab07be0c9421e84f0a0b7125c00b83e2a0b326ac4e08cf9137d400682884172001414627883210d65))) (q (ReplayFast.packedGroup 6 0x49419190970afe07cc5c8863300fe0a5c20d86671d992e4600890c68cc7139c193408b825215a4247857f00f621d45c881d901164634090832f06da463c24e9002811704a4045832d0cc6048403784ef089d2e462bf887500f609940e68fcd212e0c9c1b6838f07223a5474b90571d0121065ab81e90ccb21ac3c38f708a0f1474669448f825215a424781cf09e7128c86444e7a12a08f2247c57f10ea123c2798d6509ce0cb2247c4970a0d022e196832702420e3c844806f056218c4247866e80f704a403d808b0ad20fbc20b8421094619945178bc506ba01bc20f84a52149199613290e722ce2f12210c57f0cb621d42d54417a1c21ab2045c08b00f6439482f416f83a628bc82f408b80f604a42b481ad07de05bc4c189ef082e0734517808a882f01ec2bf81290ad20fbc43a81d904ca3f34251884082df01ec094856907de15fc0b789e112d225fc181c1e919de0ad45238f4482df15fc094807b0ad20fbc43a816f039a069451786ad0d66198c32d866506ba01bc227841706060db424e90ec86070cbc14b8125001d05be2bf807b025215a41f7887503b209943598fcd02de1424271830306da306421043ef9782075c517416f825201ec2b4857f03b209943598e6d09ea198c32d867d10aa216c429885d154629145498caf02de20d441587d30f3a1fbc402884d123e240c711837f067646520b7c16f185e0fba210d0ef12f50fbe0ec825f10ea0c0c092906682df108423c83ef223101ee0b78b91216a33a403d84a3233f129442050b59f5e08e485a841f084a16ac0e6806f0c7e048483f905899d3128c424c4a5109101ee5c8816f025201ec2b481cf0946129485280190cf6107c277861110a63d645498ce9065101ee33d8b9102de04a44298a930ad2128c25290a5084a13bc03d823920b216ac8cbd07f0c7d01ee25184a5214a13bc0d688050032184435d836d00f60ca285acfaf047206ac21285ab052618fa5c8c16f216a2e428c5cb610d7542d60b7904f2169455e4f18c7b13d141f60e98568a09f43cc42b41b9825215a20b7c1290afe455c0b791991e9239c40dc91991e9239c4092907d20b2413a83ec36d20f9413e2b4830390ea462c0ec416fa2ae3d248cc857f0252465c8cd816f037315a40e7919c82df46647a4919b0ad204940d688750b5e467c20f81d900de4164827849702de05ac18181b8a33f0994196519b801a3a528cbd1570252465c2b481cf093a466c8cec4a32181466e7a49199205d465e8cb91569e9318bc7a451978afe04a433d88531526465a8ccc4250c5a16a28cbc56910ea33cc2d551959cf20fa4497450780da141a617c36d185d464e5d789828137026c4f7519186520cb4146823c813725b44d4809b12a906e64da8969134a25fc4a882b503d206e28c7c96b13da415c4c0518d84ca0daa8c5c265065546265ab8982a30f247c4f0518593523ad44f55183869225fa8c0c67b13120dbc42a876f22ff31244ba517d948a45d28bdc25b0d5d45e61ba8f00a2ef263c5e7899686070134181517592be26fc0f4906ea2e701fc31e5171891626628b7c9f10e4227a2094c4970252112425183dea2db07a44ae516b96ae25ea8b4c36f1329459e87884e91dfd459612d85aea2c725b44f290a7132d458643c887d22bf1e1c6578c5f22a541a64ae81e920d1418e4b381e920c545764ae89b1135e33244b9515b92aa010465a51598f0e445a8a9c98517fa256a8a8c96d132e450633d914110a508a61ad82289873186c61c513b971a44b2801c9c30cf6215456b9002a21f19ec42a8ad7227504a62518128a0ef421c34c4dd79bae23cc4bd4dd791e6375c4b24f1f9e3e41da845c36f131942164b981bb12b9419e00881f3052d308e23584770cdd2bce55b896295cb1b6c422455fa1e6454c35c4505906a210483387ee89db1b6c57943f38c3625921f1c9bd0b7a26fa1b3cc230c162b92094c49702520f8a116c9dd12da3ba44c14129892e129424e812921720d9c88784970abe1c74221849d07e642e42c0857d025208b427686ad0dae43244df89750a0a04942788509138e27048a98c228a0b271c879853f22a221e471186b91eea1424282908b03be288c52282b50e3d13b6276910ea0ab27ac82a896c89db125c2be849d078213b282ecdb510a90b4e169871a9fb3277c7ec8964a0b308e41974d359eb234d483d422d892e08b267cc9c706422fee1bd9084845b2dec11683e294bb4074513432192be2fec4df427992ba2fec4d8422d82520c8411684a517820f042af8a5d0afa160438e806b226e09e4852849d09db41644e2427997820f0424e915919f209e427681aa84f30c8c119827920a64172276c1f50352325419784ed0da945662528366a1671824818508ba116003a82ec51f001d29760948321045a0f0482e8a5d2166455e24e89c71386446633d8853222b2a4c5e789bea1673ebc8594a5da23204a42528321078242cc013851d09da297488a514f8c562caa852cfaf010216a4881863ea0bb04a4190822d094a2f042c6855f07be01ac82e8331093a0d9c88d90b486cf3ebc427422d887a0d9c7ac855f064e0ca483d81270c7208c411690a4a273263477489588253125c09448df810e237a5bcd14713e104a61f184972272443c2c0857d16f22dec09486b3066212748a79155931243cc505915390f2) (q (ReplayFast.packedGroup 6 0x2c2c56b8ce9148a2a4c6578b2d203a30bc59d86bd1b6e36fc464897318020d3c44548c995261af459d8b0b0a6e30744648a1e9b7f3a544cc48c984a237da2c5c2cb095d017e03d858b00be19ec4298a9321f21af202fc58b00f6017402f8d7b1319017e2c5807b0a6e36fc65f867b10aa216c429885d16162b5c6748a45152632bc596901d185e1af46db88c9130e3b8c02f48c98d7a2c2c29b88c9143d36fe2c5807b1af62612595c0290a5d162e2c581c500f619ec4298a930d721af4303836d1656383a464c5d31bed0c360f8889284d70f44626407b80f63ec20e2c5e504d505be42a885b10a62c2c4118a451526240c48f8e2304fa118448d83e90eca1e545e6838504ee1704122855280f7125c0e2805d1b86134c0b788ad124a23b46e0899f13aa276c33d885510b6214c56b8823148a2a4c481891f1c4609f423083e912361d943ca86990d3a17142e1830d082601ea0b7c1c50cf638f442a816f15ae2a8c5d28acf125223c46df416f82de26c20e2c8c9038a017485848c9892e38f433d81c511923c4a7eec01720653c4e44c88d9122236fa71ec9a7199626da70bc0430809330657187ec838b01740e285b3092e19ec42a8b0b15ae34144ed89a71fba26da0e2c05d038a391a277c41f1f5d071633d885515ae214c54984a3038a33042d585af0c0e13bc35d836d065d330611c849d094a3c4c4e241c58b1619ec42a8ad710b629140e284a3094a12741aa8239109d2cae0358b2a86ab0bb420f85ae85db385c03741c584d6128c252823105da38f40e2860719810bb6176880484d70d54157823103a209aa7dcc7d91f7130e661c89e09fc7030c07c47a586fa1e927dcca01091a060c2984b938ba22e4c1914ecd8f0a2ff24fecdb113fa3c322c5c05d0b15081602282048123023c04883a49d630a6c4c64e97801a3a5a753c4550ae53a56297852d00521c5c3eb848d07a610d42a84e119e0e1aca707cf5906520c9c0908d0a9bef2b5c67487a49be321746578855161606248058535086622ea6dfc85510b6214c56b8ce9148a2a4c34c901d0ba635326b2c093011e14d26a6c5110a2628047fe8a2483cf079c3138892811b02440468eb09a1708c40374ceb90aa2b5c7fe4ce995ae3daa617c035006615da60ac2a31fc52d3621b8698951f09645a647a59ffa222a191c3d30ba215420f1c1870a6905be3d2885480f709dc2d1405d82de27bc0f1855b00ba179c03d8569132e06b43338d4d1305017619181e300ba2a3c56e836121c501760b789a913ca14fc19189eb0c1227bc4c1805d1f72265a02ec16f13de01ec2d9805c951f438c78384f920bd0c8e0b789ef03c617c403d83228ccf305467443238afe45420b7c1e30ab60c8c3338a8f0bce15a461789e70c2205bc4b4899313ce438c5058375182a21fc89a897e985f156c0f18a8f0bce15a4191816f0ab6078c54785e70ad20c8c3338c2e99d3075c5178bc4985f438c1988e0f182b09942f381cf1e0e107c11d4b779416261a547c32321e6199c2ad8a8f13ce264c86289e1070a14fc50589a510f221dc3c38c510ede461c2ba83e907d62ddc60a85b31bed30560ea856896ef264c49888b912fe2bd615e8c490fc605740528a04951f0c8c3338a8e9587282c4c84a8f8cf6214c54984e706ea45da424cc2712c9199e0f1807b15ba0d7419190e28843209c43d432383c6156c2f8807b064610842b481d7039e28bc11d8bc5083e3c1a210c42103c617c403d857f1be110860f185f100f615fc708432383c617c403d857f0ab60c8c2f8856908421ab47368265145d0c8e547866683c7078c191912685b70ce481841e385b6078c4f386110646264c4f6855b141621dc56b8ac315ea0754424856895eb436c4f64ac385b6078c191910913d929060ea8ee70ad1283e4f4861121f21aea424c5b31ea50d062ae85e91f4d0cfe7f08461107a314448f42db85b60c8c0f1855b0b1a07542b485b3067e0d044f490f915310d060ea85690cf616cc60a8854867f2e3c4ca42db83c60d04191884917c619ec1ba885315261aec7378af510aa2b5c57f833f05b616cc52048498646078c390899086830c8c0f183410cf643cc5074341a1e626544c28991131e16dc02e41e38646156c1a085df03c621242b481d7039e08ec213919e909327c44cb85df0ab6260c15b833f0ad227bc4c181ad1585078e1a085df0646156c0f1856903ae073c11d84271092156c0f183410bbe15a40eb8323039e15fc11d842716ee3a9c25287ee96ef12943f641e386460d042ef857f03c627b44bf8993056e0cfc1ba8b7714831e4c43c83150d76086467541e386460d042ef857f0ab6078a465c33f056e0c520f1c67d10a62a4c0f183431415078e5f1867d10aa1de45428853142a216c52288d9122225644b781e914320bcc1c581e30687181c46541e3961a15d40f18579123615045eb809f14820b421a0c3230afe0d044cb896d228227ba1a0c3230afe30ba186c34106860c347128dbe985f38446f8455b8ab604a25c8cf770e15199e5f189e112d2264c67781e9070a342a331c6bd0d7218447ba44e7a1e61aea247c53f17bd0c8e191807a88370dec4f743238b6612744e18297971e2712045c07b025215a404581cf052e0e3c1c884a5212e2e4214bc1290ad2022c0e781d7091e198c7ac807b052e139c1974297824e) (ReplayFast.packedGroup 6 0x18244f24ac39cbe2b0c24e8f1921a52b0e24e8ac31e32453c83c860700ba156c2c08c531312428477e895aa0f30174366868720f14286251848b234216cc2b481cf20ce43ba83cc55b0daa0d048d74c53a28a26425c0c00f21412b0e02e914f0b02451c629914700ba453c2c08f191586458c4f54ac3a1e62b0c5c08985134216dc15e848e970343cc5618fbf1702263a561c9df12ce41e45615147893a27148a78f1900ba16048a389c10ab646b44c485b3191b184464651ad8ad2075c0e7823b084a425431f91ac9e730af479c514f893a453a8ddc331034946e612f826105c546de3669071163146867508698a3030b6c4ae514f938a3c6488589bca26b00348d0510b9382266c67e89aaa0fb3d4c833d15910d53c6672f84971e3132d65808bfc989f257c4ba82b7189d2cd61e88cb4834b0f4416f82dd016e06b459a403b834a00ea78ccf19093a26244cd8fdd867246a44d54f1980ba15f42c18963131a44c478c4cb580820e1465a4f1f870a261a6e6cdcd138d3aee4d0861b135137066e089dc9a0b26c430d89b8991717ec83348938dfe19da02ec05d1f611e7e15081f1073e224c53a879e900b0dbc730405f818e017a3aac7d10eaa06fa353c8211071161e15e83391ea60dbc75d458585421854645405d811634142c385850ab6017482188050d4e28bc7ee8f1f039e442c31e4fdd9a0a022c2c385850ab6017440286a7145e1274251917300d610ac278810d23011a9e2fe81cd0ad10176682805d0116161c2c2855b1fba1634366907d0daa075483885690bf61a9c8a78d22a0fb28bc35281d70ad13f7602e86d506da1b340458d050b0e12742c2855b0cf6215442d885f0ef2336437f907d1fba44d42d991b91382257c70991b6a37326444c78609237144d635983311382376c4af4fdd894a128c51786a50ad206b40e69097212a01f47ee507d80ba34142c3849d0daa0db42c2855b20fa44d48b9810d00d641c469151b99322309c4ac51b793be3ae44bd51b5930e25bc5c38940885711cc215514f8d662b742ae914ea3332ff44b3517f97fa25928b9cadd0d6615a41328362a29f0504171514b8312253289acaf713121e4c8bf507d945e17f42ad907c900b1294251909722e5161e682808b100a161c2f3855b0ad206b4333867d10b61d7489a8853142a21543bc8bb7229544d64c889590552453a7eece81176e39da402cd050b0a156c2f391350ad23f740d681d5039219ec42a8779094a1fb45db880494f30e7c1d0826f02aa29e28c3c53712f13c7e2528473212e13c40e78f1ea29f3c9c4ac4d058b0a12744e2855b0116163433d885515ae34142b481d5225944d60e98df491f714fc47d511b9922224a2c2c08b0b093d262e38f529e0b215456b8bc38d321a7419c8bc28117022c7d8465d83d214fc4238f048cab2ff45238bea8117461c02e91b50cba195428e851f0a363d2404585f5024240bc1c783291f4b0cc488d4f499e9240ba32ec5f1226919568c391b500ba3e9432e808b0caa1b3232ec65d01153e9631585df1f4a128c2d5919904721274860902ea26b1b6420b51218c56177c89a914f224146d68c3855b00ba44642f88c0b182228bc1328568a367261c8b68d74a36318ac2ef91afa0fe46b62d5890f0ad146ae51785f91f393d267a48d5b02423e3a27bc28d09ee138480751278db2449a8d4c69d10d6469e3f28bb0a30f461c7d84ea586722b5c3b78f53062a16cc75251a5862a1d2c438869ca347146c4e151a1801e00443f9519f9ff228bc2fc835b18211bde33d86f710a946562bb82e9187d1bde4ed86f712f14636455895ca30f1274451c497137a19ec42a89ab1146266a369c085010e18c41c986d2a2f71b3432a8c0aa2ef2ff44b15167871e35cc03f5151894a128c427514fa24e1474248513580d601b48a751278c561b32876c011001a43b288cc49d0b3144265718988a1df1294876ccc1109543961c890890022003442650e393122b8c4e250e1987a1fda86dc3310d3a2bb2864ca4519b2185444982710c99386e30a86431c36280202fc0bf1265017602e805f0b09363e6c783ec980f301c71150b58a6e42d2863ca0d09f6431651686b0a16b29bc4998550a14b13e47ff86aea0cf13e435650579526198a819ca0d0d65400e80186b2a0630d645e09003a14603545064e659cca395a789c1d100dd3a5616585549c8f08e40d54e3d9c72289a0a3c14702920b7a707c9c11db6271221dc66f087616b26fbc5e309dd0d560ed81a706a9017e02f805d092e37da6dfcdbf137137de4dc89ef1b7f19f442a89dd114626a264dc3d1135130e661d89f098330a34194488b856e30fa272c821193509f600980dc80bf017c7d8416f8ec609da02fc05d1c8e017c0b784e5092e306413e44e5983226820b7c05d00be370c24b84d302de19ea13ecccb136105be42d8a4510a62a4c617827d199626c448c861b02dd09f648a89a11332388c48f89030a22144c13e86f50f7a0fb41e58ab880f70b2c5b7405f9f62017402f8e47093a14dc33d88550bc201ec35686b31662196c46d85ab083e096c708806f06ba262415b897480f7178451784e511b645ec2d7405f80ba01ec02f888b13b230e44f6405f892e017a445c07b0e01017e7d8807b00ba017c4458e46919334142d4488b9c7a14dc320867b10aa216c429885d15fe)))) (q (q (ReplayFast.packedGroup 6 0x1b6c8ef857d0d1e0adc4d5911d10d6286c3c382ff222d477e4d589bf137a16f48edccfb1335193e8ed86ee844b1d0c3b38e9d0449115e23284570c9d477638586e923b702fc16751d986e631228bcc5cb037a29ba727c1cd1385023e0478e4e98a719046294ded892e37b209ccdb7027132c62ac8cb090b3156442c4e4f803a393a7d9c06d1f653d960f48f6483db150c0f646d38db21b4a69ac06d1a69412629f90489da7003c76947e3856a1f8a6f2cded1bc9459e31b91669ed30c248bc4e33810e38ca0b3c42f1ed104fe0b3813e9e670edc799400b84d2002a8ebc5e70ac907b630a81ed0ae9475630a80090ae9474e3098a009f1b0df47c651c78c3e07c4837513b85560e8a2d2d13b1301156e4db8baf12e5073624e81cc88572c6c505426b831203141e88b16839b10ac0e6855b0b4a01748d6826b138146b62f38563238e15922d2c5a5138d45562f386670ac9156e24e91d300ba169421591ad138e156c0ea9154a3a707342d28f39235b262421585a5138e43cc505887717c63472893c1d520c9427660789469cbf075c2b2481b9b8627744f289eb18a616d484e426b84d626f22fbc5b51de110ae0e6805d085613c636e8e5f201d11a636e91d28857073436e805d1036397c36e86ad0d622c242fb84a302861a3c2788d2305fe10ac0438469206d397e27c84fb145e2c24357826184c2397a40dc49d1035397e339846d0921206e0e6805d10350abe15789aa90371b74268868c855f13ec5178b09055e1abc33583310c0e25d44e386bb10f21dec16780c5128d16960e686d7103646b40e6805d0dae1a3440d849d0d1e342436882951cbe0e4c0b885a509f213ec6ac8a0d06622da426882ff159a2a344c4479f8f3e25d272fc1cd0dae397c40dc1cd1ade449c0fe805d0dae1a3434786d106da474c26882ff1035474e64585f116d1206e6e18be30cee1e3440d51d18e7e0462431c34903d20aa443151c397fa25aa0e6c49d03993ea661d906c9c6b073c7d441d383a638d2661c1e919862ada8dfc1d505f63ea27cac565035a31d271ac5df0ac6159485c81308d2b0bfc34a41cd839a27122adc4a308bd07364c4855b1c6a07348d78f95128d07364c4805d0ab638d40e68ae310d6427c3c385df17fa3bdc4af4e35839a46fc4c4912d10ca2a4c4e08e35138d46fe0e6855b00ba262414d91c303a7177c2b185652172074c0e4823a839b07344c448cb8ec2210a11fcd070db6025a0e6c1cd0ab608fc4658f9585fa3e52833c1d509793e5602e89c1067236bc7ca895e9197073402e84d11542419a11fc05d0db62d8c11f41cd931226ac2ad91bf039a434c269858f067244b4435886510e21f943bd87870f1e1bfc4ba836f1cf231d471d802b1aea312446591cf83de29e20e6c33917c601745ad8a610db618cc31886d10d1e0e4c17f84a509462dfc03e845f039a0ac433985b30d4221ac8e6c7870e4614fc8bf51cb839e117a8e4c563238f42e4881d103121e16ba8e2c2ff0d1d46be8d78ae2a0cf419c57151c3a25a427e4328a93213e271a8e0c4090a6905ae0a8816b031946fe1b7912d10e21bfc3cf8bb8847f1b6c368855b00ba1a3c5308633072626ac8df86db00ba29843198b5b0aae07d425284a300fa073c534823f035546fe19c8301094a128c03e81c90aca159c2d983c119ee1a82469c9af12e626cc469895ca37b32d47054805932a260440289b6a36f13344d551af90e21bfc5394be1857a2f845fe51a9956e25628bdc7231ef1414e82989829b4723bc6d188769b7b36f447750ef815a050406e506d94860b7a7eec99b1fba26f2829cf7d12a938f65948ba695a327c487c8ad08ab712742ad4b8997c62b0e787912c8ab7156c4c44aa58a6e2e222adc9ab138a13ae4cd89bd067246a202ec4971586017487784eb0afa156c36b8c8b1cda1b4468486ad0946179c56e842b1632050c829455b80ba13ac2be90ef15861b5c736855b145e09946fa8e5e8f3f26244d58e61128d13ae8d78ac300ba43bc68486d70da20a541b6860709d6160c24e8be31cbe0e4c0a981710b4a13ec5178d5912ea27044de8331048226ac29b88a5123a23944cd83d11de2122c25585c9154a1e7c3f583eb157a38f2275c4eb0b11169636b8d090d5a16942784acd92ce26444eb897d159a4662664c9bd12ea257c66489be988f25e42da897a978f41b44d944eba35e2b0c02e90ef1a121b5c368829503fa01348bd84fb07262f1c0b584a501c2311c34584ea988f311c34851af9586017487786d71ade46b67328e5ea2c713e45178f0704ce1aba877cac300ba43bc24e90758b0241d42be85810ab646b44e0915522c546b62f391aca30339b46458f06a29f0ccc53650ef893a01748778583138226f413589c6a28f26344bc89dd135e3ab44a55145891603140c48b16a25326144b891291cc2250a135c6111356266c4c4826b141543be83a8ac300ba127479cd0ef137a271c4c486110a6e3ce2877cd6f138142764d48ef113713c6613382dc9c3f387c6804d6f8dba3b445178d809a4b35bc3584bd39a4a4602561cac31e3201748778581213a3c6402e90ef093a2b0c2c08bd3228a2622431c8631ee1451624e8ca110d61e1c5fe895ea1df125c8a74af586de2bd281cd039132942864f4861113e12b0e24b8ac2a0f326f470789c69cbf46dc3684c53a1e6) (q (ReplayFast.packedGroup 6 0x1bfc0c3834d22750d564e38679039a078c1f7895f06f60d54518915086ab07a44e090810c2221e43c38c51191e0bba094cd6f025213a40948d6f06a9390e36d85569c4b258c4ed90b313a937de16086ee9a470d6436b86af0d62300c517916304ba3f3489b4a31847228c4826862d001e04941968df71eb128c63178237209913be0c4895486ab08e400983591f6a361c1968121141a44dc873835489d30d642778b0f05ba0bf427444ef89de076c13390e71aad13be1ac82fb03a20b7c517903109d343bc57384a3212a43041ca4469839e391a195c2fd06550fbe2c091be86573d647d682df03ae035403742eda3020d64736812905da1a9427d83ef22790bb61ac8bc115ba17ec2fe812105da2b9c6aa8233072a05e40428d228253179c1f78569025215920f1c679039a078c1958e6d138a019428390d280cb3a9403283911c9e40ba032cea500ca3cc4817432b92ea078c4e3832b138a2d5c1a4886b0ef611a46e68611138215f47ca4469938a2d5c20bcf4310c90cae4e381e3135625d4472891d114a19e40e6830908d228c41bd82b5065626fc29f8e2310f221dc43f877b0f0e390c41188c30dfe38e47b8806303e207bc37787670e1e088c712432b8bce13bc20b86a9145e08c487890e709d20caa277c5e7178a128c2778ffea2170d142044a318c0e11a4736910b13d643cc2f38a30a21739b430385490c121844629864f146316a42d590b9046208e45184eff9dfe08f287ec3010d1d43de5ab89f0a1eb0d246f950e5868e1022871c37705420e9286ec48b0e1a1942866c57d1c3113c615a84f1121d42961c886d097370ad45cd509fa2da0772736c6d7191739b46458ffea12f173424480c10c953e562ef8f94a0eb094463a41e383c626f26d1c70d19431bfc1d241e39356368c65088a5123a23944e389c10a6e18444cd848b1de217248d387ff107a194442785130a22078c386484f90f220f43ff90750a6513be27784a5109d41d6360839b0ca140f61bd90809da3078c5124ca1937a3b4433c81cd0dae3ce48638da31356370c4e08ca1137d3f76680864b0c1225927d4c6091f1f0a843264f39a14a1ab2768c9c51da226f2752cea5024e3e3a798c12520b24672768cda322153a9631b823722ce109c2d84e4f884a18d453290969c6b0e3c8724da38cf207346d186dd23563e6a6d1c975138a34964de8537121d324e35e86b906da181c6b94ba180be0b32487cb57121721ac46fc2b50e45141e57286db0a0e237c28f902e91c70ad45ef48df8db62b943688391205d1e7e87e89b88ccf160477b44e18f0a0bca142c1d51c6a07da0e6c1cd1385084e2f38667037245520fbc21704260a140fb422b89c228bc352822a8ce31b647688a2f1a4a302a11fc189030e03220e9c69d016e2e820e6c989047e14fc29b8675039a14240e986710f3e25d447189bd20ea45544f290f710f2237c8e648e391c607323cfc67112ea1e7c36b8e652302370a3cfc90f039919c60e685090f3e25d46b786708f3f14fc0e6851d0a3e242c64986db0aae14fc6d189bf0f3e40ba6d1c5370cea370c4ed8963211618ac5fe8ea50f09324e8c3897b0f3e3a0211fc98903a626ac11f8da3039a14246498975138e198c43c878717fa257c79c88df85f6073446f907503aa38d40fb820f1e620b726d1c23f19261b5c4ba89c11cca46044df89bd194347844cd4c93839a08fc487c509121d31fe5518b8995ae3ea2487c99b1382438c34acc7f18bd08fe0e6823f0d2a238e28486718ce2271211fc23f0d2b35bc4ba423f8db6073428f851d0d2a155c471823f0afa26f2471c6db138a238c31586cf07260a1c146843b0b66476a471c54921ea21ac3c3917f1732454a34acb891301074e0e989c289ef13dc81e464f93ba179c4f244f199263d12157c5830d2908965cd894a83a7393c1578989044a237c29f85370a120b1c0e988e3053619c44de89bf138a16042f391d7121e16aa0e9c2250a7e14dc16381d308d2370c758858309e1074e163829b0b06193c0e9909f1942278a327cfdd13b5089628f851d0a7e14dc11286d7137a26fc81785e70c6e41fc3674225935626242a185410a7e19d426988a511ca438c199886b10ca21c43bd87870f1e1bfc63a87e317660dbc01581870c9e0892485c6db08d2370c315900f0bc24374367479f95a213ae36d86330d9d0abe4c48e4f0a120abc6d189c6855f393c15789ab09d6142428e851f0f3e27044e286d70666242c84e8a8c921726f419986d7205e36bc4af82ff1336122c1e88a9f035a47844df86370d9e242c143820d007e433420251e18c1217da8efc00d0022003c41551218ca20224204479f858e0dbc3cf509d85fe3482627c60913610abe157898895a3177c83f42af9c9e26ac2758509058e313c14d82af223a2712157c2b7058e2b4414d86dd1ed2160c15789c70d622d54198887f0dfe4272627ce4f09d6313c23489c4989f393c27589ab058e44844e2911d137a266c1998c4ea2431b6c28f851d22420adc199902f128e40f41b68e3ea38b0ccc15b8b9b115624f2890c2b712a62bb41998e3f0c6631ca234c57d08d1447636e8583238942d673c90b489d713ac28489c1223a286e4378caf18be266a275c9890a1213ac338ce4d138d13ae50d89ab0db6448427544478cd6111c3384a1b9436427c163912c9437) (ReplayFast.packedGroup 6 0xfb43dd8752983b19047ef8497135619ec42d8cd9143e291469888550ef2239448e88a5056a38e460e8e54906718f4419902e983b19ec42e8caf10a628540c183791792058c2974a1f854e16ec326483387221b522cbc36f131d147e0c489428a3b0f4460e8b6f035a02dc587451b934a0f444ec4067892e04a47d880672232127428e851b092e18dc4d589bd0cf6215458590950a6e020c04390fb0b66287c4cd451d893a447c033c139071e019c31986d480cf019c1c781392055019e24e813900ce165c28e867f10ba32bc4298a1510b6291466c88550ef23a9413688a5123a23944df8975138214fc7ef82b50ae638e44cd848b1d52121c1f5824d1dba39a427b451d8c66293a28dc083010e18dc2f390fb2129019e1ac806689ef121c86e409181221c345128335073d08a619a8a24840b0aa410241398a3e147485f84970a3604e475281cd04521662115c6ef106508a609c8229045506e62f381b923ad08ae7fc822b0a36270401a84970a12146c09c8ea5039a19ec429885d195e36dc4c48a1510b63364452836f1aea15c4901422b892e142428d826d02723a940e6867b10a621746578db71312217c37f8a1510b6291442a87791616270445288e506de0af45fe8d7505e237fc0f784f712ea399410989bd0a6e15cc887822b1f9d443e53788bb005647f481a44f7857a0dbc1998c75059e10e4031809f1caa1b9c3098572845318dc36c84f68273125c094851b1386468c11486710a3609b428488a511ca266c4e2867b10aa217456b8caf0d3a14bc1a5818302713fe624b851b135508a628d84970452073488791a3011618cc28e86d9088e0a1c55642298a36270c8d182290a3643aa114c38f04523fe28d1c4970252468c28d8509114a247447289bf13823f7c33d885b10ba33645228caf18f6480e754899aa3d332ac4e24ea99bfe122c6fe8eb507d647a42994661a2e226ca271c6b11d521ab2114ca2f09c608a2141c661050616aa900c5c712f92f565ea89d69f57002c7d54c9199222c8a119c9e311f627a2033c23300cd47fe7088f071f5547f6219852ca3f7278c29c89daa3f318244eb51f78c12288c32682491b2937d60eb8df4a3eb2adc4b351f392a6269c65d89e884e3122c1268eb50a6e0e0c6f4857304e21c2c1f58716a3e3317c4e051ef8ae20ff28f6c699138947ae0268102a3d3060c3864ea998063aa28f3c5b51df547965fa8970a3c727844ec85bd13d9441e0c383a08f9314e43e44bd5a20e2f544a5408f811e14d28edc97d21ab0d2486a51cd901a2bc2519c36f1ced0d564838a3306a941f683e8988a387012c6914b019c9e2c0453951ab8b8e27028cec68d0d1e133c1805199899e3caa40ac8151c6145ae22f8dfb03b201b41ef4225844a25e28b1c147031517de29c85f6a2ab2a3c1964eff9dfe0cba664ccc913811f063e089b2844b26bc71282249ac701ac6b14ddb9bb625b2210c59b08421aea712c2b512f11f0630589b08d470d248438dc30d461f0471250e7a1ce254a8a8cfd713bd44f64f5898310c625b2826c9f1130225ac85082b503d2078a6cbc2b51b2d34de1bd82b5094b07a482644a39a6e1af2119c4a50466128c03f513b931a265c4c88edb132943c63bb8c74a0ab279482a8982a1cf253c76d894aa1ab0ad47bd50c785fe35aa712d0871c4a275a861d0ef05c543064f585c713b9382670489828c0b01ac0348604a16722c44788929144d414e45688ed124a289a826c61103c520ae00c882b1f7e20d2818cc5516a93f968e189949f9b160c6b7427984f226ba60ccc1906593e56339866905120ac25f7c9b712a626044ed896b17de269a7a1c5bd12f53ce634c8b5722d616f44bc4b99928625345cc894a980b30144c14f31869229b2736c2b51ef9393e8cc89909c1f0bf45ae4def92de303c49f4d6f85fe2d72691c58105f60a12647cfc511dd321e5e4897298af14dc6de4c47930a38c44ac4907920e406a094c49d0251301615a905297ff452c6f7853296bf37bc29a4b33a186247a518c5b5184d1d5667389648a0f311c4be44178a662c6c60b4413902a426a1b5cc870cc50d56144821484d309a41b54321a18e3ce2176c37b03c7315c35d41c58a6e0692094c679039a134c0f182c7135604a428389c1038a26f429b8065137e348c8438fdf138a3f948d0886b10da2e542448483101a336441383cb15e2309c7fb88fb14c6104c0c98754838b19e40e6812903c60bb403290d48253271c09489bf1b9a07144e28321137a105c5d24321935607144e289c7025226fc29f88e5123a22940f1837b1c4621e443b87e50f0e314456b88c30d321a747fe85c30b8a0cc4387912712be07a454a8b030dde0eac25541c5825226fc29f89c70cf207340f18d6f06b20bb44e089bd0b6a0c841bd90651c4606b45ff4129938e26ac472891d114a078c33c81cd025227141aa89bd1c1e14dc51881c512be27f46738b930c4a189c274887910ee2b5c7fe8b330e1d13a61bd8d5116aa28046a68a2510e2061c1a68c04838b0dec4de85371356239448e88a503f20714274869916be21ac43285130a222a4c35d86270e362cce3f2872309560b0415f8b3289d33b6c29b85d10ba613a443c88770fca2b5c34e8ffd06621c3c72e80b709621c8c1e5893689d30dec35d8a9b1aa22d543138d4d140201d44388a250eea))) (q (ReplayFast.packedGroup 6 0x442218019055200f401c84c70a4e12744918495109a14243e9879d005a36247408c690fee062429787ff0ffa201c3f28ad70f221bfc256869919b63ff457184d9179602ec806903e9b130aa415a886316ae0d241b6837906ee21ac4368f7b0d9e1dec66c80c70c0e4482293c00f001a004424e803d0072149c2634443a3be110c630c495205d1f7643c901088972cc415a8e8088870044007800d0f3a00b442684430fe60f44225858302523a5c29b89230fba31841568d0d09562a942de85d1032a1f84160883514ea1db45ad8beb0a120fac1f48d8909ad31863ee8011001e003442581fd205d1f760078011001a2134094892308861fcc738850587a21dfa225c00f0022003442684430fe60f4422586db1ce214143bfcc4d2021112e225877f0aae3a023bfc011001e003422187f3109a0f4429b82b5101d141609487dc88970044007800d08861fcc74b884d07a234ec30384ab0fc229d46304443801e0044006884d0afa04a4491877f1d0246fc8028aed0886433441a844b0a7e3a5c008800f001a1f4c3ce802d1a76181c55b881715462b5c4618b3109563ff434c82bf07861bbc5e9444b8022003c00686db1ce214342824443801e0044006884d0252248c3bf8e810afa46fc1e083df0886112c255806d0fc23e5454986db202239c2802c57d0dba17c42b183df088601b47ca477f801e0044006884d0afa1dfc42586dd0be2489c15a8677101e2af41e0856b035a401435752278be2004429f8563106a2dec807477f801e0044006884d0afa0d24487853f08be20d40d690cd18ea0f043bf522586da3dc2605c5f11815488e03482311e49442e5e590e322160e9a5a9cb530d2148866be9209825248225a9cb530d25487e8fb84aa947728ec15e89949a77111c69d9036965325c44a1921d0dae39b44d34a2196522d5a0f0c2a903760dec5aa82b518b221e458881e1101a1dec3918345068e398c168853b144148764d489710952250c094899d243714345ce516598062dfa7f9c0c3095912fe22482e3219e12fc2814fcf881e18742cd4fbb8016053c2b48449076e4594037400395ae2a8c34e86990956094c09d84370e161bcc02d872b0f6620c490d800301920b247dd8fcf1661000e00180a31fe5486e55184ab086e1e441e883c30bae3eec06480a301422cc42ca84dc9f772a8c25584371cf23eec37452198006028426e84d9242f117420a52158552122c02081890a6a1ffc400875b0f86336461a84030ae23ad269dc49100da0ac2197c1a9072a34ec1978357025532ce4a58cb3139108a619b8228a42727c428689d0a423271c40191e88e6b483439a4d4f928a26e44c38d4f1359483e3fd920d95264042905c29d0749406643c887710fa21fc3f28ad7195e1bfc5678ffd0d3214bc29a8d65074a10d4806850d0a22144c38588e920322582904c95313e22744659c1890a1a32cc80851558dba3e6c1ac86af1612433c0a2915497bb26f44cd8e4b17b9481e196832702e23e42780c37b1e0148166ba898891ff23fc4f85203939227442de89caa3ef269c1e889daa3d330cc4a34f699ed235d2463c8c701fd32de35d887910fa1f9465784b3135a32dc4a24aa18b062a828d1c1e907d6184c2bc509996aa0dec84c8878a33f143462f51198b061b7470a510f9e6a33d62e48cf4a1f7328c71689b8a17f35bc4e3509587d20fac501502b94de1934811824903f640d2800c49f00760b727fccb9d12f13f3e79a85450bad3eee76f82b90bae3a6e2a38b308a53002c74d45258a4a01742944b7f889a140a5b9c0a302762872339c4a916e5042e489804d01b20bf42678fbb021519a6236808705122dfc334446d88da2dfc3394a5b83d2296c55b4fb18fce2a8c3e287fd011e10127c5c12905f60bfc4e9868d1553260c15a89551372240446081891efa2e9c4f890d715521fac55186dd0a1e2af437f87fd13d638e48718bd123813c8e16f8fad01b2099c0374ea9895204a2752c34906f62d5c7bc8f8b10e139a602e898a9ccb1e1c7bc4dd59e1615a40eb81cf047610fc037415782b2055c1784ca39372326c4ee451b8a3626d25d0cba113652e060088b8097a7170c2e2870e906b0044006800f1069017624b812900b9234e469898697432f4c4db4ad5a19e44da0e6cdd50191019e0ef8f23074901961b7806680bb127424b806500ba0732451caa30ef22e84255405d80ba01942cc430d8c2a0c32109c2bd1b0504e631a90710da9019e4b98ebd12890176032898900ce04e4451867f10aa1de402e821323ae25d40d68bb68ce314ac328406580ca019a1f3c6d507ce1b42033c9c30ce2019c2cc408b83aa15aa033c6711946270404580670d6a134c452891d11ca27144df867f0a7e2154429885d10be2b5c4618a15195e1bfc34e8ffd0d320cc41a585b30b861c3c02d870b0e621fe4732902f08a218c456a87170a320ddc0f88c3d01d60bd256ac18317962b5429a4e65824a0e441944ca38ce219ec42a8ad723d226fa60ecf5f1945222e12c823c8ce319c44e1483383aa0be416e4671937e20cc4e086710a7e25d433f8853233e222c4c44833937e20cc15289889067190424b8067027226ac7ef867b0a7e215442d8ccd16163364522895f144607c44198451183a25d473281d5161e02dc51e4e6598f619044de90010b6a408474283cb23ee) (q (ReplayFast.packedGroup 6 0x2a1c578853703d22adc16082bf1aa62c8c23183ab045618a20c5c011001e003401b815b0fe614dc00c8aed16620ad47408b0b008e3a5c6d88ad715461f4c3ce802d035a06c40c5884d187631b20c5c4ad064612ac1e5854f16e61a8200cc011001e00340ad87f30a6e112c585803723360044007800d02b61fcc0238e970d02216c66c80190b663b4c5378835035a384c5c086d91b02433c5844019806e466c3408853142a006401b919b008e3a5c0068011001e2ff43f68359161e31b405b8a3d10990066008800f001a056c3f980471d2e00dc8cd868110b6336429b805d035a2a3c0ed855300da0d7c2148c11003216d441a85ad23be181c718415b808e3a5c01b919b0022003c0068c61109a19ec42a885b15461d740ad884b031607a425680b703b20d6458781ad03fe0aa465e8b8083b3003c008800d18c2213402e8047006e466c55c83c102b6212c33d88551d020ad442388350bce078c2b4842900da07620f1c5e704a9062e008800d001e1fb401b919b008e450474b415b806e466c0078011001a19ec42a8ad71982003c008800d18c2213402e8923006e466c0238e970cf6215456b869d154612b409d869904a61e743e98ab9086e1c4c417870b07ca1cfc38787b110b629143c88549005a0c2466b83ad126e0f5c42385d723461052023c0372336003c008800d008e110a0a5c2630565011e008800d001e011c3f682bd029639c402e8923006e466c0ad818b0fa61e74016867f10aa214c5518ad70f222cc450a84ab21da136426b83af1aea101c217819d0a6e14fc6dd9135106a09042f3823a808f00dc8cd815b029639c402e892303f20044007800d0f3a00b418481e3056a0b0415f8a3d0cfe02dc42a885d15462b5c3c88b07095607ac26c84d70fe604cc1d683d1126e1bc437487430e561c0c08b80c9008e05fc0ae80fc83c700440f18e81006e466c0ad800f001a28f433f80b710aa2b5c0f587f31e82212c1ac90a321c107ae74081d5161e436c17141e3806e466c0f18baf15d9078e34b814b1ce20c2401b919b02b60174491818b0022003c00687d30f3a00b40f18e390cfe215442f8ab90f222cc437f84d7075e150c031842f0a4e47720adc00f002200340a58e7100ba248c01b919b03161f4c3ce8a3d0cfe21544298aa3142a12ac0ad87ed1faa0af46ba8163013e2cc41d7850b1409056e01b919b0cfe217c37f8853142a21543bc8a3d016e003c008800d08ba212c0c583090bde0e841cf813702b607ac0158c751d020d642ca41eb829639c402e8923154612ac3c8818b0022003c00687d30f3a00b437681eb0e161c3c39f871719ae350c1d689368ddb052c738805d0a16248a2f7c309006e466c33f885f0dfe28f405b85ef029639c402e8923006e466c51e813b0cfe21544298a1508ba062c008800f001a1f4c3ce802d0a4e142c0f545ef8662062c1a2824b1d020e942cad0a303121fda0f5caa309561e446bf842f09ba335c05081610e861d043778a01126e07ac1774527947a04ec33f8855154612ac4298a150fa61e7401687990e160ad47b88e45166206741d786e888bb052c738805d124600dc8cd8011001e00343e9879d005a19ec42a8aa315ae1e4425684ab1ffa2b8c34c869d04a610dc385870f0e7e0f9466b83ad08ba24dc20a85951661062e0a58e7100ba248c01b919b0022003c00687d30f3a00b41b6818b15da19ec42a8aa315ae1e44630884d0d3a3ff4660869909560cc41a5843706521c2c1bb8379021a1c5c26c845d09b9062e01b919b001e0044006818b088703dc42643978a1230f20c5c0372336052c7388a3306da01740c5867f10be1bfc42e8caf10aa1de4008800f001a0ad43ce802d1c72110c1cc83970a5e14d4284910b11122e02221c14b1ce2017401b919b14660db40c5867f10aa2a8c25583c1095a1de4008800f001a0ad43e9802d059a228c0d691350ad22b742fe85e706ba34e20c5ce810022003c006818b15ce17bc09581451781078e01b8a4b2335062e007800d1d023bfc095806906ae34e20a5c037233619ec008800f001a1bb42868f87205d04fe0f486bb03c600f643c86751f8100de8178037001e003400884430032477c2458495109a00f43f785810fe60f44082c2ad01c312ac2e580398b923ec201bc039099a1fdc8ef800f002200342218019006e485474b4037801e004400680e1088600dc48340e18072003c0068011088600648ef848b099a1fdc24a884d0d161a240c4803d0fde306c29a8e810ffe1f945d3403d807213343fb91df001e00440068443242a006201cc0e1001e0044006803d0072131c2938495109a142401b86910dae2bb4082852f02fa062408487f6820b1ffc3fe87e515ae12b434e8b57016e0cc416f8e8081c3003c008800d007a00e426385270886006424e8495109a142407086d70d0e1b1457691df18be33f441587fd226a357c56b8429119103860078011001a00f401c84c7092a213428480e11e560bec3fb8b9d1d0103860078011001a00f401c84c70886006424e84950a1200dc74b82a91b12212c7558e8106020384082817d0f5204fa070c0e1029a052c358413f82fa062c09f8bb3074a052478187ec9d57003c006801108860064154803d0072131c24e850918d21fdc0c4852f100e1bfc70583a706da28cc1988ae71d561ac26c4c00f001a) (ReplayFast.packedGroup 6 0x26ac0948835135a38a43fd8a93202226e459f8e350da21b3c233c63707c10a3e094850100d220d468d846706da08544d98999114224644b988e106f60de44dc86d10d9e11dc821863d0a4a0a3c7968f47128a38a428187ff100210b439c8c5119b215d42b98eb505d60fac5ec870c88cf08544d889b3135a121c207848313320fac2338bba890f25cc24389451e5a26aa243c8a1123223844cc8e290ffe2004403878719b21bfc5e48eb5090e3034073888f868e1c3241ac1290a0201a4284883511c225cc48c88a1135a142c286850f137226ac36686d11c6a3cb40fe8b3f0c0e0db44cc8945136626c465d8801100e336437f84f7068e303241ac5090252140403488350d9a1b44303829506da0e44006845114a218d44828975111e241c4a3909d1b5226f2483c7e10fce1fac5578a75142a28e466c8abd11920c1484e89bd11ca24746f482b5179245e4596830d1c723d3a447c0f3111d2416796888f911e1fac5518aaf0e7a1bfc3fe88a71192239c182c3051299239e5c38189111a00c40b183a5181a14d4871824b21c920ae29f882a9193277c182c2b50609229e4be893f197625c2447c85111aa2254486897d127e25dc4b8897b0916143c65c87ff10021ce46288cd918f613dc0c280c307ee12ca428c679056a2e9c73e80fb1292250c4a7894d120a23342878847107613da41ac1290a0201a46bb883513063cb4426c955174e212655187fd0fd62af44d4895510962e6c19888490d5d212e65d89ea909316cc4d485f1055a277241ac1290a0201a4286826b9aee25dc4ce85130a2223a449088a906f60ad413589cd223a252406281891c7e0cc41a383450d5e17842f889cb19660f4458b8cb7090a2e42135c37b133a23a449088a9091609ac17f8949018a062471f8cb9162e0d1c40383cd1b4509ae4ce86911a421334659826b129120ae15a87e88fef0ad463147f396aa1fbe4b68bfd132d1fb63f287d3895a26aa3d4c1f51c8d1e7625684ab1ff6030c05d888e8e0708e419643878c4e0e1c35d46ed9d7e1a62353c54116611a960d5832703be4892305d01b01060d522f7c5650ac6075c1ee806e8baf2554305894c8b2b099c0ed45618d3227c22afc50d135115664ee850d139102062ac88ac80ff182c4f3407d80fa020403f800c8a9f1ad46bb89bd0a4f0ad46d08b54803727144a3897512be2d5c00d90f489c3062445344b9857a262222ec41109ad112e07184e0888703541b443e18a4614840064323806200cc814428b8916468212ac5e704571ab42b1844916d1085662789b2825b41c436784770da10376096818d02a101a606e849b00d20374057822a816b0f444a1406983b20374009825506b2085405a8069178a179c00a80af05be1a1c5bd8562816b02d406e406986b20cb48c8806900da09742818bc08457076406e801306b2397403680690a0647fa10ac49b01b9076624b812881bb095436e86d704820d641918bc10b66076410a828b05ba0b7c06e90ef18060cb411c822b025206b424f89bb138e26f457e90108517095410a81d902520c8c5e085b30dba1b5c1208359058e0bec14582e3226e43bc0978c03065a0ca411c836d0456127c4e38d770cc621e443d880d0fca33644de888d123a27044d58ed51b161844815428b86b2099c54781db1f6a0cb490381eb002e05c40358c03072a16c40438428842b08541918bc10bce0d6489381d90b66095436e86d7048243bc196832904320db414589eb13ca25b46298fd70d4e384a145d0f30d7621dc43d882319b23f5c4249150842b0d6489383231782179c0ec812904aa1b7436b8b0f039e08ac24f8d770abe271a0ecc323178209541ac81d915ba17ec06c8f23161e1a242b084c083b3110c1918bc10896085412a8bc10dae0a2c24a849703b233e2145ca0d0bda03641f0421584aa1b74428824106b21a2434282dd1e46012c0d38a8f0bda08f41458214889709541918bc106b23ed4196817108960b7c24b8f8488970cb40b886890932125c7c28f3d0981110e1918bc100d2097424b81ea8647095412083590d4a110c7e4832315be096425c82e286472b540d3825904560c8c0a6826305be1a1c1dc85628647037403782df1cba1124343856284ab0d64358832304aa110e27a812886470d6435786b1089a062c00982631ab201bc6aa80ad1f65098e0348e8e84ab0d6435786b1089a062c7e4825d15be01bc56a814d034e3972120c35905fa3c2416e82df0252035406781eb04b201bc12086af089a1ac2120c35905fa0b7c06a8f090252033c0f582dd034e096436b8241010608f4506822b00de021436e841d18c909060958c19072a0ca2115c08100fe01f401b41eb86b2239c7da41d986b20bec6c390ff05be3c8c06980d90bda3554095808302e208f47da41b198be2d145d8418b86b21abc3588a7f15ba17f40a290cf039e4642055c0ab17e237aa0adc35f0d5d011e4cf85b5134100b669e89ae8033170c34c401199b62892007d1fd0955003601b919b008e3a5c00c8e710d06214c50a8a9310b629140078011001a1f4c3ce802d03d20dec54a82f51e8a19d41608b5502b61aec2bb81630c4e28045eb83e923bd056e59d862508c215e200cc03723361a0442a803723362a04008800f001a056c3f9853700322bb45988b0b0d6a011c74b879d005a1d74522818b1f6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16cc2238633001a07f41158adf12ea1b746ea8ddd135e2d044ae4ddd9bc21b441c88ddc9bc305e46ae8ddc9ac335845284ddd97ba26226eac36d06de35744c44da9888a178411582630dba1a342fc8adf145e43f42668d77138e25d413c82b506f6370c64289bd101e0f4475d428f8ab20a3c4d74d43932e0adc4c14cb382f21b3a3f9c95712b224f4756895c84c71b7422285f915be28bc11585e100162c242d980690aae2d8c3f981fd04c51fce3f990cf035a32cc15e89969967370c13c8cb30aa6343440483d1142a454a3f9cdc31e0219dc3c687ef0fe614346a147f39b861fca131c4a704c5368e2d989ab137a0ab44cd4da1a022272a3f9c7230cee21e43c687f28d870e143614d8f85f60b7a236d1eb09a1111636e86ad0d5e053c222826100dd111636e814f00da13f42228f950072155c1b1422b8be215f436e822a84bf11b412f85649b130aa48f241eb86b22c3c19680ad028207aa6bfc9711d0a25ca6bac9650b7a258a6afc5431662066c2bb40b5816a25126a9c37106e60cd481641b98bce37640dc84be97e3182452d4b7f8d622dfc357490786c2241a2f6c5ed17e12a063ad87c319b22a026a1ca3712c134f600b91ca996f32dc1b08add000e15a269cc94112b248544c24d218a1a319a67cc879210133061b08adc997f160460d429983d21d745228203156e0a6430384470a422982334c6ad1bc61aba12fc66904be0ac23eec7870fb932de35786b115ba15748674c6b86da2be225fc4bf0d65319602e850298c7062c2f38e5714fe001c0a78dd498c317f472f4c4f8b66167223bc6d70da21b3c821841788ee149212ad16d1e8901964cc8945025226b4330818902d626e436b8945136632ec4d98801100e336437f864b00ca16cc4c382550d5905ae286841681a33114068811f02d60ca2622c2fd1f9530ee2ef8ddc97e3179c53f86ad029e01bc1328fbb0e392f662d7910310ea3ffc01c8bc48bdb17b43568a550892078a066c0fd01fe027c066462f8c5a18bc0064bbb8c263a9c32540118f4621ac6bc8ffd00210f265eb83c914492d0615a8c6b168228da5c8c2bd18892e262d584730b5d11be2378087046e0c9c14a8b87893e1274220c5ab0b621104214446f88de0b7416f8a8f170e0cb2237c46f04722dc2237c327065a2bb40b880b1001a148431a8b3f0d12131c23785b0970f050478a4b819b2e2d525b8c4a116d3127c03e4b2d8d9a1b3c422817900192c767ff86dd09fa3e6a58dc4cf05fa035c0834afd93522056304881521352ba641e8e3095030aa468085b301550d9e29b83cb07a6008c6288b210c222c9c3918c2f0d72066c43b887b0f22208c66c84d909ae2ba4053845b0dde1d9c3e684150b6a0d9c5318b8514d5223e8bc85cb2055056e78c815a906b1ffc3fe87e51711200e15086151d6a31fc41d41c587a212ac3f2886b05f61a7419881c4812b268c4d38edb133d00e6094850100d220d436e86d7007225f44bb89830a1a200c56a4039911e04a428088350dae1b740348039109e02545408b9d129d2a06094850100d220d436e888f00721b5c427809515022e9c554cc6712852a0682b87e0909f2aa44e940958a1a27344a480c50a1a062447488a90a260dec15a8e3f068e0d1425687eb15461bfc3fe90e3238100e64478a170252140441a86d70dba07e417f84cd1ad602542ac80390a1a27344ce80e18c22122c1e8853701c23bc201cc9eb1352328c5d8848b0a6e343415681bd00710256094884f13d626a487d8094909f2a044e6899d1392184424583d11c5a213a540c66310f21f945408aef93462ec44eb4a8190ee1e4426b887d195e21e46288c5f11ba22744cf8537164e3b7c391845b07620aec6c7488f942e04a428088350dae1b744708919114226b44d989b90a1a223c17f84cd133219846b589af0a6e184465f8b1d0d72060c0c3887b19b237a486e488f825226b428088350dae26e428686dd13662bbc4a281890a1a228448c88e1177a1224241837b2022426443f80e70dfe303444783a4942f04a428088350dae01a450b8975135635dc5404a17825214040348a1712e92b5662f8970949726ec5258ad513352bb6196832702e20e5256acb1b23e1285e09489bb025220d428086dd0dae03cc6bb8a170ffa21dc8088e8c949740444e34a17856a04a428088350dae35dc3c888a511ca271c84c8b3109b2135c62c80a502ba03ac1d9819d1bc11f2e22987ca906b285c094850100d220d412a82eb149604a4280806912ea2a065ce8946949704a4280911d04a9285e094850100d220d412a89ab05d73cb40fe82eb135a25144dc8fc520210bae0fe8f2d243a435c1bd8b5510f221f443f87e50ef61e1c65786ff111a37fc6fe8db70a5e06240c1893f056a2f2473c8063142e03aa0d8c28f03624872147cff9129506c614781b112f90a3e1e8828f0362253a147c0c503122dc42594255851e20d412a8f2d05fe266c69089bd07a212ac55187fd23e109561478835025214040348a33173a235444a890d12fa25c44538189091606c43ff8801100e3fe439c8c5119b21bfc2c08255175625ec325906f18f616cc1f586af06620e841bc82eb1fc613da519c93f129e250c62f87ff195e1f941828bb1129616046f2492396162a8c85a490798061aba482c977173a2522243c391071e0032147c9b3051e) (q (ReplayFast.packedGroup 6 0x16ac214863f00d610fc0418295025641648b94099893e2dc42f381e31f5e02645bd8abb17890c162f383bb03c60ed42d44131892a04c463186870c022dc2098c065092a179c2b191d7235a42e4034813080cb12542c08d6f0d86012c0328d230bce475c2b183d9076e2f62032c49503fa16046b7804b1a460c1403246dd8312122c65d8b170ffe200439c8b6d07ee03fa182c5811ade12540fe81290096348c36e8305109a2e9c4a789490c122124519850b10a121364be8bab12e2122c45384ab10020f0466c8d4a860b2a8c3fe85811ade12540fe8129060a27344a4873d99762672182caa30ffa2abc2c08d6f0096348c0fe88a7060a07f42c08d6f0096348c55187fd114e1fac37f873d155e1254094884d119232ec5ce921d11ce0db47cc482b937225544f2882b1305284e5a28cba91571604820484f8b0235bc8e14065842a01944d84849892a07f40948ba71092253c2868aa8909b486c424c4950dae213a36ec1fd229625344bd8ba715461ff45af46c3892a1604250904100f919664a68ba712f5135628584d685d7261c4a08ba712dd08b62078b7c84571ce407e4225929624f4455893e83fb07f411285830456125417586dd0d8507f626a822d044a160c11586dd135e26644ae89ab03fa31a44dc89730bf2427a26ac4d50dba3b1c26a8069045a08942c1822b135e261c8b68537172226ac0fe865889ab08b4112858309aa2124175899912ba25144b9908522da14dc02082b514ad21265f184d5045a08942c18537109a26644ae8945210a45b4424484d844a12542c1895f092a266c24a897509aa14dc5f181bb109a36444a0484d83d221260208a5689ab08b411589af092a26f2222caa512e108b611681fd044a160c115844522aa1354284802714a20e446ea48138d5e2aec3344445888a08b40fe822b0dba04b46ea8ddd0c56370c4de87dd87a212e44074445888a08b22a7c36f172111160fe899a845b0764116899d135211144a1855f0312487429780690ff626145498c12888b0894116822b0b061b7422291550a9d1116222826398d2266a116c1d90dba08b43ee82630fe731a44dd426383b201a41128583095208ac36e82628fbb08b40348f010fe61f741e882250b061b74409896d22b6265a409c22d0a0a1f723f9c22d0fba01a436e8c69138e2ec43f08a93182626223eec06903b208942c1822b13ba26344e487dd22ed08b611582250b0607643f984d50ab208b42868982845b08942c183d1045608b4286896c845b0ad40f485f91e8a08b23f9c9c912c2274c4bb82b503d217e47a242558fba09523e4c50d13591b0e4de899b12be26245fe85f91d8e25d232ccf1f137113560ec82250b0608ac26a81fd0cb225e44b189c913ba07a41bd87dd1ee1196626a81fd0cb21b0c29b82250b0613540fe822b17021fbc1758ca304591b0e36e822b044a160c2a781d91306255c4bb8bfd12de0bac28289728cb313540fe81d90f0e21e432c8983202225da32cc6dd045608942c184d503fa153c3c3887903fa076411285830bf22584808896c8bf31e24522875d0f0a2c2c29b81e917d606ec50983f7150d153e4cf897112b626a415a81bb03d20dec7a28b410f0a16cc3bc8c250d5d135611589bd09aa0bac1128583131225d46c8895e89ab26ac4cd822b137a08942c183d112ea3ba44af4445933e25c44c28d9112b50bae36e8b1d170509ae7808989128e25d48a78b5484c7274c4e4899d12c225244c58b351359089636e868d0d1e089422282631b023e6c2f085b3045609ac18084cd05d6260c4ee89e5132e1f244b642eb97c608ac36e812d1baa37743038dc322fa1c7a135c2eb0dba1a34112844504c61ac41988d811f3617842d9822b0d6a135413584cd0a9e451c3f985f912e626c43e489868bf30f446eb8813157a1bfc6f78c0d238a25022a7d129133109ae36e82631b02089422285e104560bac35a8f9b0b663ac45f1826b0a9e30fc4b889851b4a256a135c26b0a7201cc4c7454f901626aa26ac6b50dba098c7cd8f0085d7089436e82631b024672112c4450dba098c3588f9b05d6178488e8d81066216cc11584d51b862f8c33b8abd044a2f8c0948747155e353c4058971174e250a26ac4450dba098c7cd82eb0bc236045f1822b092e44646bb8dc313121c8c43c89c70d8626fa175c6dd223a098c6c08f9b088a1ac419885e10b6608ac02e81fd025a37546ee86070cb2012c6e1898906de2f8c391867717221e4c4128abd03be00cc18b8315111a26fc4dd82110332166c10e81ad0822102c6dd8d0f1219098e22285f90dba2b7c26a865904c607f436786cd1bba0a1c29282b1007204b2131c22b088a17e41318adf1b4509ae73a897884c71b7434684cd04c611142fc8adf145e153c424826b05d5212636e868d099a098c87e454f8dba260c42689b889ab11142fc8adf145e08ac36e82631b52447426a854f05d609ac4c189b919462124255426b8dba143413589ac8a9f25d42a789c689ab11142f085f9145e2b7c1158da90072098c36e8be3223a16cc0fe8d611baa37743038dc3166219dc38f87230f0a1ff43a588270fe222346db850912ea1b441b689bf137626242cd84d5189136de4c489bf1faa167401889bb1b6e2e126eec6cf02f21b326eac00d0a4a18cc5304da98dba36a46b08263088a17e42f0800b1612) (ReplayFast.packedGroup 6 0x211c0f483030a7e1e1440b89eb146e15d436b8c70836320f466c87871a9206c2182c9571ec625ea12ac9a11c622592030c495093a1b5c1828061137226b44b982b504a90c164ce89a912e2256c2af8c5a81330c144bb4061893a1b5c24a864100c2127436b809912ee274c182cd3712c1026636b8b71093e128424e849501561334320854907b21424286896d21522bf482a864f01320c1411c8b890852131c59e806b01da3e44095905887b3190424a8c5f0ffa1fec3c88a9309ae4044203809920a9078614881f483631f9c40084ad0a6a02dc7b6406187b201844e68aef16264042030c1b1133e27242ac8061202106c60f081b112ee14144b841e192b614144b041b18362237444e8915133a157c0f041b183760aa40d8834707a238b4553877f1a1a20f400f80bf11d224848878bf487b327ac4c1896d137226a446089011272328c4ee90fb055206ec41e8aa71a1a2fd406380bf221d0ede0d5855d17110ed62be8d0685db1a342f68588851f1844176413f92ae260c737837b027d082e15a8ea483630ad41bd8b10815702d4058849516e2063c24e80ab12fa24fc4bb897312e2260c105848b01be32ec03287ff10022a044ab40ab816a02c424a849d076a0edc055828f0362251433089ad0f920624189d20f0a6506c606f83d1139a45144a440ab893a125405880b5076a06c403280aa836306c41aa89b8836306c41ec850d0626484a1ecc8d3173a2d5c34a894e83631f244db889721b1037e28681b0815702c424a849f0262037c055845e81bf125405880b5076a12740d680df076f26e44aa89eb14262e9a06fc0df139a253c90d89b281bf0edc4a287c101be25721dbc48b076e03144a4893d0bae143437d8e30876f12b43f087eb15261db455e82d506620ccc50989491ede250206fce3111962bea05ac0b1092a037c5b8849d093e063c0fe820b016a25144dc87c909c226da05ac18f03fa082c1aa80b512a6484c5ce435592aa38f487b40b5831e07f410580b50a1a0c4e7368948816b07f41da818f0416241418980b5174e39e42558e7d159e2d5c2be845f119a0f0c432886f035a1bbc3b68caf14ee1d0c26c852f0306045a189c1fd0a021f8455187e50eda1ff443584d709b214bc8968a070d3a101c086817d0b660cc47d78151065a3ce40d3857d14d1082e48688d5112a24fc4bb897312e2260c4c0850d18661ffc3fe87e515ae1e741a5869c816b2e9c25580b51295078e8738954830b061451a873681df309c1898fdc8163125407781fd16e202c41aa836d041642242908b3f0d9a181c0f186751b8601941ec41e381de12540fe8b7101620d541059089167e1484366860703c6130c03283b70db9130e261897d12e225e42fb897a89870ad461f88090fc21b0c32c41e383fa12544d9866112e6346c15a8c3f03c620e4032802d0c95082e24a849d01de07f45b880b106aa0db45f19071178e204c2d984c3041625144b989871d7a1a24449420b978e082c31e86898a6e461c4a5899f0666220a261c1fd16e21254058835502623dfc58c84c30d9918f65f1820b187e182c3fd8e61114d182e4a1880b1295082e4c682ad130903be5b8849501620d5410582252112182c2618b5b01dd182e3468f810d2108962908cd2841702c424a836d16e2063c105822486ab1b5c36d82250db61b5c1b6818f04171f94105890d11aa22544be893f12e625c44c08883042f0d2c3ce420b8f0e1dec3f282b517920c8c51b820b069231d41678b57013e1c8c43886e70dfe00aa105c20b12a502c624a80b10a421b4480486d70db6085c112c7ff10d6229c5ab91f2842f1f9432c853f0296254c4c0820b974e26da0a5c8df215503be5f18217225a21ac43287e51b1a1962058c495093a128424f8b7107e2082c36886d50dae1b6c0a584c701c603bc058904320b2085c896886b10de1ce43c38caf114e1f8c8da4217900a254a0a5c6070db61b5c02586890d0a0d5431e82250c1600ec0d4821702960acc2d7806d085108960fa882b0dba1a8c0d681ab08be08e411246dd92fa255c49f921512e11a8e1a4888686ab1a1434486d70c0e1b6c02580830c6e32541aa81ad10561a1485586c51652214406291db0dba1a8a362c9b312ba251490a899884172dc42618523001a13ac36286cf0d1a1a4464a820b06011b1624a85230a121b5c362884d11a642ac46489b3133226c410a85b70515234e4a98981173a26da464cb29173a21464a78fbf129921365b88235170d212631a8637001920ae4f48953130226dc5f789a7018a1b72112d12d10d621bc3f2877b195e229c17588d312560892271c4e322ca204a1dbc2b5076d1d7e4be8d7f12f11b0e5d38aef12963a144a146598cb226c21ecc1e3076e14fc4b2894d12f62e9c6638a36876f2cc461f88170fc22adc8a68ba7127902ae0fe80ab093a04c42d98b71092a0edc03283b5105643cc1dd848b0c9620e45498bcf1b410eee4e6850d20c502ae5b8849501560ede30081cf0d0e32da0f1c9b312ba3d8c4d8416b955e1d7a055c495093a04c403281fd076a078c055816a876b48744cc416b83fa27344d989eb243625f2055c18918a6122c055896112da05ac4b240ab89160aa4718883d0eb61f0c05541e3929e25246908954826301940fe85e7092a04a409885ed0dae2dc424f84a1013242e46ec88751712))) (q (ReplayFast.packedGroup 6 0x271434c886b10da1f9466c84ad003e26ec48e88e51336143c2858ffb0e1a2fd20d5d1ed1436270206ec01b0b0235bc05980aa8183006c2c080b301be17ac78585e70bbe16cc24a849b0932244c03e81c90ace12ec25b80c1138a25d402581ab06ca44ac06e869b010621ac15987870422077c4c4836f240906ae18182390c6a338c0d5836d03be199450340c1892a02cc2f385df0b662714720897513820dec06043b986fe1c321dbc03b129d06a64a181a91c4d0bb625289608037179c00d80b30bbe16cc1768f7506be02c41db8a0710da336431e43b78bce006c2d985df01660dec176d04d05da25f4420896685db44f409f80c19582281a058c37b13e1006e00d85e701be03040598f0b025e177c2d98be321be40e41db83e90161006e176855d0772006a1f4c3e900750ee624f83b887d303cc34c886b10da21bc43887e50ef61e1c3e18cd9195e1bfc6dc8a8507d23d544b8895b01120aa470f43e99aca122c5fb8bf51a0214b429a86130736255c4b0895d0a1e39e46cc43bf93d225ac4d3921512a505ae0b581fe877312845b891670f510c0e009801722ce00dc844830285db177c05983bf0d260c0401d85e7018216cc1dc801708be06b41f4804d05da26044b589a7056a07a4154848b03622fd2176c69910d621b43bd8cd9096a0bb21f4c9b70d4625ca1dcd16b077237ea1dfc0b30036133405843bd87c2429401b43b7935627144ba895f114a247447280ed13350dae6788bf4868306244a9432f90d61d6c61a4303823a4162060c495003702cc2f385df0b66006c01d89c512ea257c4cd848b0182340200dc01b13810bb66c4895684830a2c4cd4235820e27020e2c36f204a24f20bbc9e9132246bc4a74107938a44fc4c440d1839e11a46b9908d03e902ce0bb85e91eb202cc1f785df01a234a45b8899b1382251c90a895e81a308d42f485df020e05dc2498f59038a0fbc06f8f0b0bce07841c8838f0d9211a400680f10a02034403e83bd077e11e211ac10702ee179c2f48f59038a02cc1f780df1e1616cc36786cd03c20e441c78469031a00345b880f108e214042d889c5064a0544117c0b70fda2d620e2c6370c6a169c01b8391064d05de1f78107045e0d0434385e901be04b466a85e70b6605dc0e286cf0d9a16c40bc8234845f0fbc78585e70bbe16cc0e281cf1a7a35a424a833113f245645cf41c596e241f44e241778bce177c2d986070c6e169c0fa817716e227044e2869910d608bc4364177839e06aa0bac9b7130e40944a241478fc21f9450a886b0d323f92078c49b093201f2059c10707de3c2c2f485e70bbe16cc19580d500760bf46228341028e1a4c5ae810b08da0cc405989f901e205dc34c817510d621b436a878719b2181c0e241078bd2041c1958f5904822dc406f8d772421090611c81cf1a524234576422f8f0e33640e2cbf722a5041e2f385df0b661b8465f8106835314344a441079e022de40838699231621ac3c386111c9d041e7f28c55141d037e0ec85b30bbe037c0d48c9f00ba041c4f341a980ba179c2ef80df13e227b487c810993e2428454b410793de32344c940df9e1604842f385b3092e04a42798703066212744e28ca7138500ee01d84cd138100ee08389eb0076232c09489cd1366268c7ba90110efe270443c83d101be1e1c4eb897d109e090472741078076232c36b8f2b16ca0bb4181403b938200ec707897d1ade0ad4083403b9382232c4d989a313d200ec2c089d7154a0ad40e2897c807700ec46589b3134627a449688f5116a259c02681e901da25f417e81070cea0af463f89910f0a205c55b8607147e458c08480e3098a22dc17a4107916a23d449689a3119626cc4f4896701da25f417e81e9009a041c25687e10fca285461f886b1c9e28dc29f869d06da277c1988d2916e1041e4658129139a26cc079892d11ea22d405b80030896041a076c349056a2d5c7f486dd10d6031c05f87e50e463fec2a08e8281bf0ad44f589cd01be14344b3882b0d7900ee4f588cb025227344f489a309e225f417e8f75138208bc01d866306d6393443b833113221e4426c82df021a033c3818b688077268c46589e91eea08bc4f589c109e225f4284849f16e200ec1f884c701da00344268c95038e073c2c4403b96e20bf401d81a8845f27ac49688f5116a277c87984e7166642bc809918b10ee0fa41a6893717a506a60d4822f034e08e4170844305b906a61db81ab038e162201dc087010a12845b8849f025200ec0d4832f2002424419890131f4e2e2487944f193d627a45ab886b0f0e13c2465c49513812326026816996360bf42678c8902d230a244bc53703d21a744358871101a314437f8db1156e2c8c1d0839f08c6061c71748939cca3dc2443c08315d9214626c84d702660eb450e482b98aa28da1adc4ff06b628b456f86ac89ff1ac427f8d58900b0ad40dd87c1987e43c23d6c4cf0d211b7659c82cc8d87275c4d982ad1345037e06f89b3099a431c4eb8aef0fc214dc62040df9366253c16389eb1cda04a44f489cd00ca037a34ac7ad0f661d8c38b805b14d6143c75b468b81ae3c72344c4c915411966370919886bf0dec4c1415b86be1a2c342815a8c9f25344d88e6112f518f66e7896c8baf0bec4fa44e187220032261cd6715be17f47ce43d980ca285c6b3430383fa25f44b389df056a) (q (ReplayFast.packedGroup 6 0xd240a383e31b86235c54f81bb1f9a35d2415c49d07c5200e15a8ae117351ec62e885c313a91eb63a28cd68ab31f9439182bf0f39051e33c80f3124a22b447688d70c821a5c3d8855905fe0abc3d686db0b4204a447f9203028e40422accd7503d21a5c8f189d50ab2200c17e8e25108d200e2ac869723c61ec44ea88d7108e200c5508e248ab31a5c8f1882b10ee1a5c8f187b113aa235c3d6812910060abc36d88ff0ab2305a415c8170f0a370c46b82ff05fa2bcc28b86071b823dc436d8c72902b164426b48038d2e478c46b8bfb11fe1b6c34887b1899a0f8a3d6c8d70d2e1eb431c86db0b062fec47f46a5857e3a6a2f4c5e913aa174c85945e98b8a16f482945a1936216f44d7455d934216f44cf45179e8625e2262c94d0b7a252a25dc86b10ca2bfc549867f0d7a14344e740798a5a14bc21a8078896f184c3218ed11c350d0e59d86251e6d0bae33d8ad906a10a663128a88842f145c5fc4147800621da008c4b7002225bc5f18147132207f44ca912b15861ec436e414780222f8c4c285a1130e12dc320848b1312051c17584ab0bd213341e08959009a1a940f482a9003606c41a18650828f1684094898b130a34844cb8641002225bc3f38aa30fca33643fe886b1976317c5ab89410a1226542f48d090c0e311a008c9850b42261c094898b096e226448888d9102a265c0a389910916085c2f482fd009a26242668c690dae265440182990aba143c500814915461f943fe886b002214d41cc869c829312b405b81488533317c3ff87fd0fca2b5c3c884c482930bf48258f1d029241b210bc147132212dc0258d231a71051e40a8997130a16844c38129131612dc44c891111b207f42be86db1c8626545b18959128226240208147097614245ad898f0a7e0a64436871f0d3a0afc10b41478db615f40fe81470b66097a40ac9850b42261c094898b0a1a3484808899110f21f9425d47b18a7e06b461d898e8d4b25644c88815131d08ae115886a8a5313fc2948e56896f168409484b7132e261c4c5898d202221e43f28d2e896f26344c284b713221a944a089870f530f4450984aa8d4b26244c384b7131a26141e885e90b12383c89c896e896f2634094898b130e07f44ca86db130a0f4415684ab0b6616f43f0898f0eda2d6c31585090d9e135c4c4840720a212da31cc4cf0d2517a62f486390dae3cb44c445e9932a17a443586a48bd31f943d4898d130a2ec42f447a98b0235bc4c446a5a25a1a645e181d50b6616042b246398c7201944c44639932e07644c581fd0c7221e44c68989092a26148d389868ccb19d42b782f28cc73364522865107ea31ea31cc50d220117a64c385a1892a26222cfc2b513f51576288850b1cd2265a278c46504ea1c5a263c3d10b960a9c5d4883b17e9131644c84ad0d3a04ec2558699086e2444129870b07ca1cfc26c84d701420eb408b807102aa32ac29789910ffe2bfc262867f1325131689584bb89560f040fe8995130a0f444c6857d219a263c29f89891c1e25040c4852f0ffe1ff43fd8c5115ae1e44549869909ae305c2c889971c8646a2038c4d909ae486408b8071082912de29085231ced12964ff84a1839e03c224dc0c3147900667fe80190e161e947bb86ba892733a452e44798b960d140de8eec88ef144c59540039546000c256446d857602fc168445f85522f2c7af8c1d0e2e33d468042d38b3e1684307860d05a511561fa84aa88a71b5c367444b918e12b20c0c04110d621bc3f287390eb632bc25684ab030202dc05d83c305c224bc7f343f1891627a21f7c01f10a10ee602c888e84d71ad41354185818606121b2c6b50cc50a2629b8bba850707f423b41ab803e2dca0b2c5371e5d058e29c91e08257005c45541278a7e3f3a069c289050501f6069807c823f047c03e4123824601f2067c0cf00f90426093807c815f02bc03e40ad815a01f204ec09d00f9005600a812a8027004c09540df930e08545d040d18bce03044f68365136e177c4f485b30cf6216c42e8cd9195e03441598ab90c96181c8508d150a1247f2068c5e70bbe27a406089ed06ca26dc33d88531526216c66c81ab01be3c2c09785b30212058c326860701a20db488940d18bce177c4f4885b19b216cc32686130c2a217c37f8853142a3c2c49a88fd117a04bc1d2839f01a226041a288b31791034630381ab0bce0fbc5b883f101a1058e2d985df0bce3c2c09780df13da27a433d885b19b2214c5498109142a24d447e88bd0772184c386844b0a1205940b184530ae20bd2229c5e71a660db41f78853142a216c5228855198a077c2b68b31056a26042348b708773179c2ef89e9126a23f445e8f0b025e15242d989ed01be2744153870f07721c3428785e70bbe27a449a88fd117a3c2c09785490b6627b406f89d1054e1c3c1dc870d089719ec42e8caf1ead0ee633d885b19b2192c3d888550f2212047f0845308aa2a442a1854109be0f5c37780a116dd04264f489d1126a23f445e89f12142042423a83b90c99110e1e68ab887e30cc44298a150bce17ac2f483ef0942127c03e81c90e0608e431c86a505c626021f7c853142a216c522899514763f542b8856d23290fa628486cc86cb12540d5430390e62fda159c433157106ae2f389c4818316cc2ef85e71e1604bc06f80c101ba06ac4d54211986625120d5c9c10356) (ReplayFast.packedGroup 6 0xdae08586091342042c629848f175616f410a8609030225347ed8cfd099a431c1b5448f8216182407e848f129a383c7ed448f8216314c079848f0312181c29a852f0c8e190c28486990daa21c41b68ca0891f042c30488070dfe25342478a730021123e0858c5300ba182430a87ff0ffa2b5c4e586990b9e17343c887e5125222c43098309137e125410a8ffd095a12ac859870b0a1e1cfc1f284d7075a01c20c0c97b16ae21bc4388caf0dfe181c1a4818920760e9c1b686470daa1424298410b81fa277c87989eb0302181c08589e912fa0edc1a4818916ae05b4437836d195e227a0c0c0fd21e627ac30389df021627a402e89cd03020db436a8509041a1ff456b8791102a1a62106cc33076d06061db90f313d601744e6860701fa277c08589e90302062449688b511ea0834160848f0b861714843859102da0cc41a691270e16259c30e861f03d21c5c073850f05ea135c3a4878a891f062434c88710dfe0e841d2834b069a09d4247850b081e1bb2247c69910de32bc432876d0312123c287852e891f1c441168745022e1372106c0fd21e627ac1db81890c0e277c08589e9041a0e9413a83a1069a0d2c02e89cd125a22d447a84e30a16143c38b870b0b86123a271c3b701fa43cc4f5860713be042c4f48189041a0e84198852f0ffa2b5c83b912719a2259a106c9df21e627ac30380fd021627a43d187a10f0e2b5c5d289d70d3a0cc48938a3712cd060615e836f067229cc3d08ad70ede164c34f410b8dae1a3c085806905f6004425c896682172704229836d0dae00ec4158e15178d03f687980fd1fb6270207ec10b0c0e2144229836d1a121b5c41583e1002209b4106806503020a4447a88b5125a0edc4ef89670082062429f8bfd0caa1e2c58380fd01ce039484a818f16e10a462718609052231a4199897a841b214408586070dae20ac008820d00763cb46348bab06660a42271c60912ca46f44a642918c124522106c10b0c0e21442298d0907c20a1c14886d7105614240258589092a138c17d820d035a08540c0836b1b8629c44088aaf195e2bbc3048bfe830306044d144e38dae0764271436ba3f227520a5c36b1955042e439814b030215642c0848b009a182447888b11252259490a894d04aa25ec08589b1137e13340a487e715461f9466c87fd10d6340466d869d04a612da12ac96505522d5c1a4886d10e2336437f83a7030e060c12a410b899e0bf4085868a8ab3052c6e1818110e618244ea9027042a12544df41818c1226820a5c3b7134643cc4f5887300ba27344ef853f0c3a24b445a88f50c0e06244e086c303f20104455830910561a1c24a8215029606142e185c50b22112c2ac86f30fe21eb20a5c2150d3221ac0c0814a91570edc58080108d87259c2c09087092a1b0a447c50f0a6121ce4f4860913c5214662989ea9083212c4d447b187961552332c05d1935185e30b851516190f6e1ed8568897f12fc2b443978bda25fc7398977072e337c4c14397872e26044ab85ed12fe24fc3d8866490571b34367838f07c11ec6303897f12ae30f42848a4f0daa31ac4be466583d224fc486889511aa1a0442d8853148a285455b85791a6219d42a0866505de03941bb8bd7123630f21cbc9570bda25fc49f867f12ea25fc1cb897f10b629144298a150f62039c072885f0dfe2154551869703d2243444a88d5105633ac1778675057e15dc55b8463108212544b94841982a12b473380f5241520ae1b6835f0daa181c83783e712f51ec60f482f505e60db41af8675072e34cc55b45ed92e224fc4ab85ed12e61ec409489770602062490a897d03fa15f44c0868f0db6260c1af901920211ec62f6812912ee25cc4ab81e9127e25e44b883d112ea1dfc255921513061f843f5897d0a0a285437f81fd177228ea2f6c49512e904fe35a813e8bd30edc5d3897c8b7b16f432089b112ca218c1a4869d10e21bfc7ec815910d61dec43288f1125222c40c382b521aa12d40448c3f017e06bc2a085e884ab259415489a104aa2fd430986150b9a173c85945e9869247745eb85a1212d16f62db853f11c5168630a91d28abb25ac29b8ac88a2f318c2f644e1929203144d644c5857a004225cc53f17c111fe25c8f6288ab18c427086d0816b02d42ae43e3869a2b6a05ac3e30d2e23fc05a91e30cf6214c5498d510d2e0f8c47f885315263fb46e1885b148a0a6442a8ad70f623ff42f443e38d2e017490180b523c6370c5b588d70c8219ec42a885b10ba2b5c5228caf07c61a746178d65069a115400180f70b41115634b80b523c619ec42e8caf10b6291442a8aa31b861ec465c8c3d08fe143c2f4814708aa21420a3c57704fe15ca05ac8d707c6051c05a86971056480c1f188d70a2e13242d084c505f6390c63f88ff10ee404228bc3e311ae2a8424a84c48a0b1b6c5728225077913160a384c51aea01046e18b6b0f6216840c2850513aa23b449285c517a61c2c20083c30a2e340c40b45178d2e20ac90185a116d6051c26287b11aea01040c28505124a370c47689d50b8a15643f88beb156e41241f585910bd2135c0b084dc8803100440745058b7a174c1e88aa511e224a4385840189560afc16087e70dd21f1420041478d2e20ac90183e311ae051c26688410a2e2a845b288c90db6168428288fe9083051c1f1884107a2214624a85a09083)))) (q (q (ReplayFast.packedGroup 6 0x94c21881351f11195615f8df688430c144be43558c362ccc1d8842082470e441938231065204740378d2902460ea4049805d02a628342d486af0c0e18ac36b83550caa2b7c2248d2916e226ac6948b710cf621545518327046212ac25680b70cc62c3c16f8665060e07546d389bc8ccb02dc16f90a31fea076a331c67b10aa2a8c255802310ba32bc4298a1510b6291402788e5137625d44e08e79056a34c43068a050dd60bba32ac11d20650d561c883291a52047450686af0dae2dc44e14093847208c4091811d083a01ba046c9cd03fa273a028c7d108290076027801d005e289a027c91d092a0d54498808d1212246448a804f1aca24943ff87fd00ca1f9456b8935095a1a745ab80b70662363c486404f87a2013c028808d01263ec45d8411f823e01ba268c1c701e10d5658a8d64811b35943ff875b01190a168eb8c610bce158c881843d21722b7c70841a5913614ba0c0c80910ca154c34d81ad06624192082c9c7092a0a144f581a5030207e44dc8355218e27744d48ca3091604121aac95506aa06940c08f8b0d250d5614281810b0243ec3ff8840850b06940c081fd1c8226e414283551542260a142c1810b0642fa0d2c6731372060432a8983034a0bec3ff87e5050a1344331883513e1198e0c08065194612ac4dc4655850a060426886550ffe1ff487d8ad700ca43da0d2c1a5050b13344e341a593522554025818113060bec4dc884b03fa160c14289dd176214dc3f281a510d630e232ac955135226e41aa81fd1095193e4d985c7135d18f647c88b9140518e638c85628c1b120c285852c8ac30eb420a41eb8cf62a2c329418f9352063c4f789eb03d627742b085b30c1a260c31c856907822ae407b89b88c7319ec42d8cd903aa25b471889f10b9e173433d885d195e24e44608901096d18364f7867b10aa2b5c87b456193de063c33d885515ae15820f5c9ef031e27ac64b89f0831f1b8c4f789eb031e07ac4d4860d0a9239046df460d932e24e4460890113ba318c8c089e513a6314c30684a51371183629f867b15722a4463c89fb10b6143c16182c50cc60a8484a45fd8a1e3d5a277c3ed08b6118426b44798a7a0b0c61f43218906099e30691e683d7063c4f7898313d61b8c6a181eb137219f442e8caf1352371c62f41eb932e0ccc4f784a90cfe21543bc8bb7059e06b405f81eb13ba381c12ec5e714fe37643568fbb16f507ae4cb89ef0cfe21543bc8e3b176e24e448089331751063e371818f13ca0d6c4dc89ef03d627ac4ee867b10aa2a8c256826710a609740518daa84cf0d6c4dc812f018e35641ac898284bb0c841ad89dd13722ae44e985bd061224e446089010cfa215442f8b0b15461de43c886ff1b1628f405b825d06621abc5bf81450e06099c23c8edf0b25099e19883090d2e24e446089830f322c3c573824b0b2a0db41d290a309dd09764dc8a3d016e19f442f86ff10aa2c2c55c89391182240412e898306b22c3c3578b7f035a16cc0a2855315ce14f41b68d711e2d09763bc8aa3161611e445182b91e2e12aa0f5c18f13ca1b8c18489ef13d624e446089011ace322c2f38ded14fe318c4e989b906623ffc4c1867f085a29542248ab91c8a28f442a885b0b52376406387790f22336430381ad230a0b3415382b90b25063e371830913de27ac49c88c1120207ac4ee8c8b0986062c4e989b9130619fc7228a3d10aa214c0638aa30f2212ac0c782c9068a383461f85470b261bc421787ac831f130c4dc8c8b031619fc42a8aa30956217c37f885b19b21e444c18a3d018e39144e9830912722304480818f1ffe10b412e85930a8e0ae44fd425d8b1e314c50f418f9046322c26189d31ace24e446089010d5e2dfc2d985fd028a163c1948c19065a0db411e8219073e0e840c782a1054e060c11682d283d7163c4f585490c7a260c1ac89070d5e1ac4226806f04ce3eac12e8fad03d63ed4196849706da19f479d90ef10be18e417c86ff1bb518f615a8f668c730cc433289b909ea1ac22ded0c50d59164e379870f0e8a1bbc1d68cd6840b1c3c38382048ab3005c1b541e783ce189c1be8b0489cf2e5c8e6886a880306b443a81ff0b561d6c3038ae88303271c0c0833d892a26e20c0c33d135225b449c88c1120206044f8840101da260c63488851c1d10064b689dd030227c44d4833d0a6e34b45d889830fca0bf443591bb0d39060619e84a903fa27ac0c084cd009a100428b806100d2052466387ee880312a465184ab03fa27ac4d489dd098e25b449c88c112021f9c5518cd90ffa38c431e85c9096d0cf624a896d080207f44f88955137226a40208c05030a0cf42be84e39a7a2dc219ec9b9135224e4460890113ba328c67d8537067910064aa89a9242a27aa19ec4010ba20cf2239c171002510a6078823914561c0a1b5c5ab0b5e11cc21442559b2e139a0c0c25513ca27ac4f8818110da336453389a884ab09541b5448f85f635aa0c0c18106d739044dc42918b6a05920c0c9e5030209564f2853f095227ac07e89a91036271c0328fc312d906064f58cab13e1052e2db814a82171b5c34640fd821603f43038c53030221cc36b84530d1e0db4304825506d63854415801105220bec327436b9fb6042a12ac10b18a6060407e88730dae1a342668fda8303042c3048c5301fa123c5d58181129a0dac31c82ff04a9) (q (ReplayFast.packedGroup 6 0x13821dec581077a13866b789ba877b02ac27189d109c24352055c913009602ac691897681570b1c05589ba807b0ef4082803d09c713ac03289ba807b26ec29089cd0afa00f44e8889312ee38542714893a1aa26ec70a84e08a430ef408289d1007a25241bd86110d7621e43c38c511986258465f8f3112ed00f684e8961077a04141bd81e909d62744449897716c631a42be803d139913ae4b08679011a07f41c28d37002201a409f43bd89d60ef40fe89d10a4225240c4845506720dbc0b6445580222b9422a86cc8a430ef40fe89d10afa341c454909d16c6133c4b0899d12ee03b44d644eb877a15f44dd83e10a4218cc2758287088d0ef64dd83bd01fa27344e5853f133a3f0c4b080651f7e27421dec0c1114627444dd8031167e18dc315899d07c20ef44e686d100220db419c88831b5e252484e8960870b0af41c282ec914737b44514361829a0d8416f4905843e087411649018db6298469d846b206d23fe5328f591cb913b60f48a371e8a0db4276810491fb00ec07e8fc291e30bf447848e991d21052229c6070c22114c08248f98cd620bc2ed483f907e2fda354c2830dae07f42928b191bb913de0c3818309ed098627e8adf0d52098247ac1e911c923c606b8fd301e123b611483168df7122c37d8bf68a4b149400690cb0da123a63ca86e691cf035c83348d987ba2362472d01118aa3d12470cd072441212e38683a510960e9a46ec1830e190cfe29f8611067e1ae443c887718a2208c2b9845b11f501fe07e807e91b317cc2b548b19182186c45848d7816a1a6203fc07f13c1235630a8f8e91a7097c61f48d18b8a170c2f748cd830e060c8e885ee91973c347fe85ee80a31e4456b8cab0d321a7426c84d70b9e173409a83b108b6016c02848c78dd61b0a45bcd77149522ce65d89468abb28dc2ae48ab868e441a44bc6970a6e225a451cde50b02145a44fca75142a330a101c1e900821f943ad8c510402080c69882490f39226e37485ee912f275c0fe89da90330f44538855104a22052147c69f0bdd00f6308895f03d20a3c01e86ba8cab36542aa463d90f219d440c402f805e1952027c04f0c7922160278f888b2700bc0278592840b013c10244b7809e00bc25b4079805e013c03c40ed805e013c07645a1805e013c2d04695805e013c34a42d3809e00bc169422d809e00bc11644f1809e00bc278445f809e00bc22f4493809e00bc24943ef805e013c1f74851809e00bc44b4003805e013c0014019805e013c00c43b9809e0ee2114c04f0451212e0178d529083013c67a4835805e013c49143c9809e00bc1e4481f809e00bc741481d805e013c84a479d805e013c3ce41ab805e013c0d5481b805e013c78b4271809e00bc1384815809e40d2048c02f01212046027802f114513de017804f09ed201e017804f21b91fbe0178dac8f8f013c70e44e9805e013c274470d805e013c386405f809e00bc02f47bf809e2bd23d6c02f009e3ee23d2c02f009e1e923ccc04f005e353218cc04f005e0c621c0c04f005e0e023c5c02f009e36ea3b0c02f1e691cd6017804f1eed1c6e027879882bf013c017815e8e3300bc0278d9e8e2f00bc02789328e27013c0178cb08e23013c48d470f809e3b72385c02f009e395237ac02f009e399a204c02f08111bce017804f1b31001601780048de300bc37846ef805e2f5a375c02f0ddd1ba601786e88dcf00bc0278a008d8700bc027871a8d3f013c01787168d1b00bc02786f48d1700bc027871080eb00bc02780748ce7013c379466b809e1c4a02dc04f00b51996027870e8c5b013c51245ef809e1c2a2aec02f0dcd0e36017804f17090cbe0278a0486470a6c008431d8afa17d42f742f79f5e10fc2ac42b18cde28a415842f38aba276a12fc2bd1325091e2d88471088108ae05a8b8e8413013c017876f057a282c47783851ba63d2c1c684651b3201d4052876b166230b418e82471cfd00d600b823a80670c5418e81351d3900be47282f7045600cc01a802f0a7e14dc47888ed01ba0cbc2bc86070062240430888f50afa30ec335868f0412097a018c6cf0d9a41fc1f0402f805e0c8c617402f985e0cbc476881d0f8e239417b822b005e00d446a803105f623745698e6b11c100c6617881f11a2239417b878d0ec200cc017803105e50cbe40f878d0ec2239417b822b006600bc018832311aa32fc46882f385e60bd415e8011186a0dec47a8505120108ae11582f791f200cc018867d10b6214c522868a84570cbc480822b11da00cc01a862d0c3623c45918901006600c440f8a450f1a21ec33282f711b119964728b71093a324c28688e88c5b14dc01980350af6291443d86b90a1a0764474432f845623b401980350dae1b6c47e88f519222e5a115c033005e08ac468866511aa18b448086d70db623f447a832f16ad18b6332822b11a2239401980350ce623d42be868d160623c406e8e19187621d42d585af0c5a1274799468d91aa0c8e40f878d064519ce019802f006a18442bc8a5918691996332867312011a2e50a8f5d185d19ce11588d10db623d401880351eca1efc6dc466591ca199424e88e88ccb1434339857d0cca23d2339c8e5005e00c470788cd0e6a2efa332cc6711b908ae47285811ade233403288fd005e00c40c4884f11aa08ac5ab400783aa001c2b54663809e1a6434e84d709b2) (ReplayFast.packedGroup 6 0x9260ec82411aee1b6c29b8249138225d44858a0884930b1c0ec801b0a16143c1208d770db627042e385490d2e08144368cd911aa1b0c3a888710dfe21ac6288787101a139c29b81f90a12115c30386d506da138c1a582490ca614ac1d144e390b2365417744578aea3fdc6ca43bd817e031c44d42418a1209041de89bf16b610aa1dec2410a120ef422b8d77070a004425c895e88af0ef44af805d020a0dec84144558d3e23421dec3bd00ba04141208557025246641bd8e2306f625d47988946877b09042848d77077a0e1400843bd877a0dbc34782ff204a251a120c45503b214246bb8c210482270222ac5b3077a14244e085b70b8e26fc4de84550aca158c0ec8d770d9a440c31a8f3288ab14244df81d91aee1b4436683910c6a14921dec3bd085707646bb43bd8a120ef4008842b0b0615f45ad895f2262235a215c3bd002214244e0899b0916308422985c7137a160421544539d423d4a215c69704690ef628486d10d9a0e4430385250c6218d44e089bf0b6e09021c2c6d10d9a0e44318852485db309c5fb895a85b7096456f42918cd61dd2102c9c5029b34fc4de41018c1223ec7eb8de90c9a1a5448b40e186964034653403d9b92006e07089cb0202273400d89c9007a258407e829081c304044e6803d12c20aa404c80e113a21b5c00d89c9029a14a41ad84ff12ee00441988e52829b04044e6803d12c20aa404c80e113a21b5c16d86b116fe0534102897700d20b7c00882fd06de252465a8df8840b03844e880990dae0b6c5bf812f0d5e16cc4d68101139a00f44b082a90036272445481bb05da0d141c2880d0eb61dec7318e510fee08121c2c0e113a2026436b82db16fe006c4e48101139a00f44b082a90d5e16cc0dd82ed068a04bc45487a3107a2f2c6138d010c2a1022176ceef0f4620f463742db866204044e6803d12c20aa407089d105b625dc034886900210b6e00d89c901c2274429b83310202273401e896103760aa415a8a5b16220db422941e78d5e300c5bf40e18202273400d89c903ce03844d641e7807a258400d89c9020227345f28977119200f44b0801b139204044e68be512ee0aa40f385c712920b6c30382ed17ea2672176c2a91076210c56b86ff1e9237e4008836d05cb35cc07842db85520b6c6138d170022210c19886ff093237e41b68329064e34a405682311cb9079e08089cd003627242e3803d12c203f47708c26820300f44b0801b139207f44e881e712ee040401e896103ce25dc00d89c9037607f44e882b5096a1ddc50a84ec83cf079c00881fd13a2026436d803d12c206bc3f9894883cf026436d8309108a11540dbc3e1137506be65a8a7282830b7c16e8a8f065a221c8778141002600540674101a406347a04cc101011b041433c81af011a00f404c8069070a004204cc1050cf206bc046803d013106be4dd810513a2006c4e4803d12c222a41bd820b12ee14dc4fe81e719ce2e4c30d862510a2272c274833106720d3443c8877002219943f28787118611bc3948a95103603cc06484ae807b00f4080c4e1135902ae1a6862c807b04044e685830156274401e8949003627244ce81b707a233dc5ab41018156274400d89c901c3171c67d899c815707e433c808d133a02ac36b8105003603844e440ab807a252479689ba807b00f44bb80ab13a201a40088679011a267408081050c2210ac65d4101807a267408085090156274433c808d03f23424303848b003627241e885371152062465d8b171de21ffc06185c9101a31446258818820304043ff80ab13a219e4715808c820319e405589d1011a006c4e48537007a25dc034801105f622a440687e50f8626741e88a711c922ed445d81ad016e030c1f585c90b960b9431683310702220a055c99d007a25dc00d89c9115202ac4e68e43020a14dc67d8b930ba604043ff87fd0ff6314456b8a930686232c3d28d510d76189c34f410199f6174c29b8b9303120f446198e87020212aa0a5ced70d7504063f087e5152621ac3cc87a51fd502ae00d8cfd139100f6062801b139219e44ce8e4915461ff451089d11976023200dc99d035e25dc00d88f10096348c01e80ab020a1b6c4e681af12ee006c4788949242a258200dc1af12ee00f405581050db627340808961003648544a4401b807a02ac08286db139a1b5c0d789770202258415489d10296272c02689ad05da1a1400d83bd217215a40d681e902d705ac0a443bd807a02ac08286d70db606bc4bb8101139a258415489d10296272c176801b0d0a01344d685a90c0e38c441e87e502910bb60d781b792ee383c4dd41018256075424781f70096040425e41af9376125401e80ab020a1b6c4e682ed129226ec26690c712c20aa415a86d713a20d2445489ad16ae1b7486a886310d621b44378871035a06bc0db80b7018e02fc1bb83790fca336465786ff0dea10241d3852d02fa115c82585b30d0e1592176c0ab020a00f436b89d10db627341768caf0e790bb61a4886f0d3902ae17689cd0afa0ef4055896109c627444dd8e0f09d50bb6055861112c20dec0f482ed0c7a1aea1dec4e1077913ae105897689c312544dd43bd807a138c35a86e1129206244e889ad1cda25dc1de81cf16e226ea1dec0ab09c6274461d837b1396406471140ab815604ac1de897709c2012c0fbc1d50b020bec0fb44e18b02))) (q (ReplayFast.packedGroup 6 0x16043f28638808b1114076808d008a0ed42be84cd0ce1011622280ed011a017400d80fb01e6133401d90c716ae0ad4435875b0ef61e1c3918a850a82150c15a834921aa02fc37787050d0a0f944ad8045186d03ee2228679056a03ec5ab886b0fca1dec391863d174e12ac73e8e79096a15042c08943079a207c49e46719ef218f615a87e50ef61c8c5d384b50a7e06b41d1894c888b023402e801b088a19c431e8537056a1fa45ef85c7076d18f64568e250c7a43547be886b10ca21c405f87870e461db437f85410a861bbc375872f0e861a1426c868702ae0de481d468781d61f8c32c46858e5e142c28786e701d63b3a338c44501da023448786db00ba006c6e18b5b0c5614241f0882b00621b3c146912b0b6616c435084071d7d1116076808d00ba006c44a918712f209244be850517c61112124cb9719fa171c273886b10da2b5c5ef8b95032a314466c90c905820f2c1e980050dde0a2412487d10dce182428784150dd903b60768d2512e903b6338808d114a25d4342803b0db642744cd80ed12bd1a164ba817b06920f944cd467192ea39b44a34663928633f44a543e59902317a028cc5f0ffe1ff43f28c510fda2b5c567869900a2094c6af83e48c7b1a6434e8b572402423a09ac0c123920e8a04ac62505e50236254808d020a18f443b8ad70d3214343c884d708621a7412984d9026a21f4657887918a202542a4867100460eb402d87b307ae317c524891f0cc519c6626863c8cb302840998116812b12a404a808c8c871d043734095812a18f68088104812b3aa400d810510ee2b5c46b858f0d3a1a64129887d195e1e4428684d709b210c409a863d1c9a0254008463d933e22b462f8884812b1a5c254810510ee2b5c28684d30d3a0cc443e8caf10f21f945d88095069230cc4b8894313363f340a0c2fd02810236094808c87cb2a8c56b87911ff612ac34e8cab078604ec33285ef0dd60f9490c41f78c8203f41b78cbb11061ffc3fe88010ff60cc419a83370fca208c66c8a93095612b45678e3120220f0c1e680bb12ca041433286d70dd61abc1108547189d04ae1b784a90096409404c86430c7a3984095806503ee25d2321c36f204a02640fe82bd134627040328aa513ad18f631e899f113a06241b782bd0a6e44143a3854f0f0a1e843fe8aaf03e207bc17883a10bfa18340728335066e1bd231ec36f057a32ec44187ff195e0cd419b87e5095612b456783c3079a02ec33286eb0a861d1a189c7c90625182e4be893f12e225cc3d489788a430c245f1852112e225cc55289788a430c245f185210bf3250c4a28aa51295148619985208a4b25144a585370c1514861848be31a3226644d9836f110513b64bd8b1f0ebd13ae3758766898f21dc3c888790fca12b422bc13309b10bce10b8f8d0dcd03765d889b68133037422b812901320bcc4db91f70efe27c222bc45701ba4882262c05b0fbd115e22b80dd053e160c32c4457919225ac0f480dd13e20bcc4ed898103ba17e44d34447a0c211021dfc0a109b10bce4e2844712d60bcc2be80dd13e20efc7078981056a23d424e89d0877f0bcc2be83be888f0bcc2be8fcd077f037447084c924110bce4d389e9092a03744f881292426319a124c81710762c94698828903631bbc76040dd938a037436d81b10c0e18c4319800d07c21b441c880110492160c2be82f28493004406e81b10c56278c29f86db1c2a26dc5f0896b049247dc262880e8363037436d8a61044a1b3c41583e100220a1c22385830afa25ac4ed853717c103764e280dd077e12544db91f3168a487a06ec9e9134e22f46be89b7036203744ed921f055a05ae2638aa30b921ff425b40dd8362181c27589e91afa26dc4e284cd049203744b5804d0b5616a415481e9217215a40d6816b10e906c64d389e91afa26dc4e284cd07e213b4124845712d6013433a8e3103d206c2276c9a713b6487c8fb82ad098e1f9c2e48cd91c623ec222bc457134d13ae4d389e91afa26dc4f180fd0a7e058c4ed845784923f0c4b543bf877e09262c089c51ade254c6be89b7109e26045d387eb15462af43fe91f30a0a00441998b9a8387438c34f417b82f621ac41e87a30492257c12081d91aee1b6c4e082a90036143c28588a50d321a742e785cd069a17bc316869f0b4219c4871417b8492257c12081d91aee1b6c4e082a902f6181c0e1897506922d5c436887119b21bfc328852b074d070e275824103b235dc36d89c1049205ec303801b0a16143c22b854918a21d6c4af82a9058e13b41a581e91a620ddc0ff81c30e9e1b9a276c99b1c6233c434e44eb82f609243038c510f0e330c4af417b83b235dc62887870492257c28486d506da05ec2758cc282f709040ec8d770db62704124895f0a121b541b682a902f60e7a275c24103b235dc36d89c10492257c28486d506da218c4ba84570fca0aa419884eb0312251c17e88f105be290c4d544eb874a1e843d38ad7195e1a64274c6430a69115e0ec8d770492257c12086db13820aa428489bd0b8e1a64436887119b21bfc6138d010c0e1b541b6852b0749092612489bd0b02115c27480c11dee1a8c4ba44e983b209046bb86db21a5115e12081d91aee1b6c4e08249137a16040d683a3137e16dc0ec8d77049226f42c081ad074626fc12086db13821a644368cd914ce266a1d1c0c10ac9) (q (ReplayFast.packedGroup 6 0x18c0f781b7166215042b686e90c9612242f741b78cfa214c0748c3f081215b477d415993a618e44e889cb036e056407a898b024621220dbc9d30036273c07a898b0c7227444e58401139a016433e885b19b2235452288550ef22c2c45483311ffe10b40db86071092309c5fb864b0c9a054c24182a70e1a1b9c3a787af1d3e0ad469881c11c7214dc2a88e5b07a906de07a898b06ba3ffc51689d301ea262c51585a9046e10640068a3f1375016631c80591339056607a898b064e03d44c58237036e1b5202cc5b313a2006c4e789d3115219fc42d885310ba33643e28a15195e0164198834518222734245853507320e7475a84b71ee210dc8f740598036273c33f885f0dfe2174657885b0f8a1d7466c89cb13a2274c138815900b2121421b900b197214b420283fd0306118428c87f50ff21eac384868d0086002414e839f03fe0a040dd8cdd0ba909c600d89cf0cfe217c37f885d195e22ac0c3836d04e23d444e642718c562ab20acc01b139e22a41388158880318ac36c84010d9d09c633f88550ef2332c83a88f882b3006c4e7867f10aa1de44e589d101ea262c4e988a9135a0d6c36c89cd20ea122c33f885f0dfe2174657885b148a3364335862d105e05642ed82711c0631e231ec2bb0dd518e600d8baf139d183e2e18b8e8c072dc411c8b888bdb2ff44b041739a5241640b981430025120624086130c9517960bf80e701f116561e988ba8acf06b4793447d9d2a2dba1eecf5907ba12842b442319a160daa08fcdd31ee603941974093846e08c4049800d083238cc08f426f8ba218b2133c38903f714dc1a1849282ab0de43734119a0460afc17740f586de0ccc00d89cf007a217c37f83a1056e21543bc82cf026e03d475c839f00c62edc3b788a9062a31240c98155014209bc53c81190e861d143a886730d16070423e826681eb0ccc15b859506de00f442a885310be0e143bc8a150dfe2edc1678a531faa018c1cf800903f6027c07a85668b2b006c4e7867d1f26217a2b3c0eb05561dcc39945258a861baa253c01b139e2e3425344b5886e12aa253c01b139e19fc42a8aa3169a12aa23bc3cb0a9a00bc61f446b939201744ee4445936e2ebc4da443b8c1e1b9a14fc583053d04060938100882f308c369440187220e3c00686310bc2294423885ad063e1aba1f2c7410cb108961128845001a0f8485243d1976226921c2c85f0dfe214c50a837902ae0e820acc6450b420e7c0ac83a68623214c549837b15363fb41588a190d860b0439880ea856307a46764293856a21543bc82cf10be1bfc4298a1500c62f246068665013e0c42146c2b51d9d0a1e06a8a6884af102c26b420390ba32bc4298a9308ed07d65518d1b095612b472d83cd0a860ef20f9cfd1005631f20f0c1871905074e09489450f92219a0c2c2391a52358c2ac412d813e0bc204bc1f303ea07841498d7280a303f488d88d6808b025c096803b0d2e05dc04b812d0076253c028804503a6213c4b389a3008207a445a808d00ba006c1848189030a112c05d824901fa277c101906f0fe21ffc435881719721a645518847090a171425582bf0b2509264278149818205220e9c12d012e268c01d8051008a275c5778aa5055a14dc1e887e5057a02d4686886b002206b434e833120ca11ba096c051008a04b45b88d870bae0cc40e9412d80a202340968097008a017400d84a90d2e095c2c48e0f0cc646bc008846f06621a7412488710dfe2f5212bc0c102922dc400b81cf0e3a01ac848893b05fa0b720a4cb71047211a42d5829303e904b60288097008a03f409689a119fa2754427804d12ca38c490a883d129a1f942668148825b023402e801b195621ac3f28acf18a201440228fbf213604b44cf884f12b5092634e886b0fca2b3c096422f8d8e2dc20bcc4071f5d04d6239832c825b14dc12440fb92b6429c4d04051812e2704254808d02f6017400d899b00a20f92024c0491f423c82076c6db025a32cc6ea4097811a1b6c02284a901da03ec1da857d012d03ee07680fb02f204d40084179816a2f7209ac0fb01da023436d805d09520e1442281350d9e105c0b984a71dfd04d6076808d00ba12a425380ed011a1b6c1c286cb165a11ac02280fb1c8604d40368179016e41ec8dc85950cdd05e625487ed10d6235a09ac0ed011a1b6c1c286cb165a11ac0bc804501f602d472186970562180c09a81db008a02d40bd8e5d05c20cc417e86a110de32bc6198b98826b017425480b7015e1fb400a886b17d2464207dc0ed011a011436d805d09522d6c31586cf02f2375423880fb0b6617942f184a7110208bc47f40fb96b611ac23886db0c561b3c72185ad1846095c15840ed811a011436d850518d200440768b5b0c562cfc1f086cf06da2b44143828d087616cc15e84a9204a1492076c08d0a0a00440768dc3016a2fb2076c57d008a023436d8c690a0a0044721864100ba006c15e80ed035a159c1e084ab101e1f8429f80fa81db04d40e280ed035e250a09ac2bd0eb21d5c42380fb942a45fa076c1e904022d2402080031d99011604684a901da111402280fb076a15f428284cd17c604d44bd88470f422ee207dc045088a03b44be80fb099a431c4ab81e9055225c485580c1096a10042b444b589520f0485c84ab0b521f9c3038cd91d6903ee02284452156030445385ed0ffe) (ReplayFast.packedGroup 6 0x135c052815d07661bac3a186590412045a01bc00b025200dc034897503fa22dc36b86af06620202088c00b025214246bb8d090dae05c4368408183fa22dc36b88a3137a257c29b8804806f002c0a185bd0072179c0fe8069002e28b45068145025212345b8832d0b4e047401b84511a1214244e0812f0b66006c2c78173075226f4040853705821c8c38f877d0fe2432426c84d7022210bc4744173801607f403481430b7a005c5168a0d16e2179c01c814502520cb42d3811d1a12142409785b300360274040c9bd0a6e05cc4068723010222ec53782b5057e42144ab8861103505ce3f884d7010a14dc61f877d10120eb42178a6f0e26421438b895682e318d401b414d8dae22da0a1c01716e21b5c0fe800b023b04a445b4085856a25d200bc00b0252005c11c8085145a28346948703028a04742de86d70976111a042c00b025208e400d82f70d5a1b5c082850d001604a400d823905ee1ab436b81051f5e101c5c48c9d03fa324c43b879109be04348cb9058801705c41348607092e13840788d2920b2050c086800b06b628340828dc71f5e2d9c2038eb310ed002e0b880f1092e061424a809902f6125c270817101e24164694810d066205cc134860700161b4408286b910ee2b5c3c884bf02f2137a005c17101e234a424a809902f6125c2709059021a0cc400585b30d3621943b684d8801705c40788495013205ec24b84e120b204347d7840709be1e443fe800b099e47a2005c17101e24164086849709c212540bd8faf080e137c3a4886f1a52050c00980851e66002c1ee826909820b5c349865b0299061682c8d2902860612134c17105c9091e226843f0b5905c60788269064a125c24c847300d60dac0b884bb0882091c8308b5b06b6128a134c497085203c411c870304d2156464e907f171242246b181fd0c7d0e3e4b88e3112ad09a60788703145a16cc19884950472005c214849706da09a41c790890c6a091c5ad84a3818218121c7c09902f6128c082400b8472002c17b403787220e3c01b435b8dae0d6a214c497003601a404c836d01e21254381833106ae10a430384bb0722041435d887715ae1e4425f8faf080e05ec26b44bf965e026225dc8491f2106161348184894f257c4cd8e31138112366ae8b7e890b17a44d9446183060dfc1d042d5803e008416a4135826a0c9a1eac87b19b20bb21aec70d074e438c1a2828e866b00444c94311820a27ba17ac4110816226a04ac0950d710aae0d68dd884130d1c16741dd87d613dc29a41b78c5a3f1a02cc5df007b16ac2d48cad208d006e02c801b12ee00f44298a1503ba01640db8537003625dc01e88531526285442d8a4504121aec2b89195179109d629b8fbd03e606f415d86b7149a1bbc1d58b24836f016401e885315262d9c02c81b7003625dc01e8853152635447f6901f0d861cc434f87710e9a217c37f8a1510aa1de435b8611056a07745e48a3700c607bc15581c1074a0b440c4827a836f00f44298a9316aa016200dc01b139e06dc508424b85ea14ba0dbca93036e08261bd8058836f01646a881b71292082435e86bb153609d412589d084eb062400d89cf00b222a433f8adb0976217442f834b195e1bfc1d2827505eb1e6480586988497062400d89cf058e1a5c33f885d10be2c1c65786ff074a0e8413a84f104961dc43cb87d706a6015c09d85350c8e2dd424641b78412262c16380590036273c079837b036e0d6417a80f512c21a044298a931aa20c4217ac01b139e01644d6867f10a6217c5498a150dfe3544140c6bb153609fe51e812d84fe1c9405180c90276441a051c0a3025909fe396869f04f609fc17a41b78036273c02c837b1152274427089ad0cfe2e3c25d84a70406214c67581b70d3a2a4c1a58b55153600643cc86191109082600d89cf00b20dd433f885510a6217442f82031526285465786ff141623bc0dd83751152062460783a50a6a0cd419b84f10bde12144ce41bb95360af410480010de50166270828113a2006c4e7805912ee06ec4e488a9135a19fc42a8aa315ae3ff434e869906620d2c1ae80b71fde0b7c17181d5060e03cc25584370cca1ca4064809d093e26ea1aec01b147a273a140c1bb139201644bb801b139e22a4140898b06ba0cc4783842d0cfe0af41b7885510a6217c3b78a150dfe3f5418a831707420e7c12180a511990d7600d89cf0d06214c50a89d306ba252441985ec86bb32f44e688a903120d744b081d505c606e405b89cb007a216c429885d10be291450a8b070dfe294c7ea85e521c603944ce81ef103a31ea1aec01b139e0dbc57c428193a601644bb81bb1392062c36c89cd00360d644e7867f10b61d74140894910662584154856706b20b8c06a8add097d0a0600d89cf0376272402c897706b212944d6867f10be1bfc4e9818b0db227341848697115203cc0c4835d0502092c1d2836d065243bc5878ca905bd0d760c480f30036273c33f885f0dfe0e846f9836d12c20ca40ea90c2850319fc0c4885d195e2154551853509121c6c09d84ac84e315345b741bb89c206de00d89cf135a19fc42a8aa30f0612aa07ac0d72145016607a805882b30ad470240f5856a006c70289ce80b318e44e8801b139e03d44c589d31152272c02c8401139a19f442a885b10a6217c3bc8cd9142a1bfc46a815906da22ac15a8bc91ee2))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc008403783f20004008803712ea23240d78946806f07a400080111d161e14529400b834e222a000c061006e04a40058051008a02640fe8039000216cc0a686ac800301240008061137d01260008051008a02640fe80fd006e02340348061009214dc2a4830900d61aa422880851ada2e8c391877d16620eac412883d102e298c50f8a2304ee1dac3dd83ec80a300dc09f400b806e002c4cc8061000201242a48045013207f403480fd1991002e02480370a92018400089ab008a050c005403780921524030800100a207f404c80b502f600dc4af8d1f12ea326446487fd23d100de0308051053e160c0fe809902f600040248549016a14dc09a810506f600dc85e818080a30224024800101fa14dc030808d00a201a44ba82b51336045c5fb405180c2229400089bf009215240ec808d0112006c07e84a90a6e02641028c9910d621b4432828b00a22e5441d880d104e43243b690231fee0402046c0611381022603089c10092000403085b5137d012603089bd011a19e40248311011215f41da84cf026b07f404c80610db609045728001137e47a429f87ff0ffa314456b8b5712ea390c4808d1312bd0236044867900920c440308001011a434c04c408d80c21b5c26189bc811319e4024831100c2023409f89bd008a026403480610002270436b80fd07b20224030895e811b01840fe8099008a26aa024c0610d6a012404c81fd03b222da024c13510ee2b5c0248b5700c225d2024c13510f202340a08001016a23c462880610096348c02480fd22e9012609a8879011a050400080b518a2000435a80611b9a01220a0c045027f01844d5408d96c204d2024c061000223c404680491a4645d209ac06102f62d52046c0d90639018624a800100c204d40fe8099008a1414082808d04f104d60a0800101fa02340ec801b026a04141dd8755202216d41ea413580c2023409f8099026a13242c4810a82830184000808d027e026403489d513ae38947b18962827f0004030808d016a326441d881701fa02d46e182ed23e904d600080fd011a018409f8141008a0264034830101b61b5c09a4141936625744d7802d02c904fe0468001007604fc04c804513623b644ae413f8076000407e808d00c201a48ae808d000201a40948061007603f46e181350dae079c1988fff085a04fc4ab850702ca25e209fc2b518ba1c7c33b889112ca258c51c8a45104e2af45d185b522f20b3c69888fb07620ef209ac1290036023403080690002370c082813f0a1a2e02046c495011a0184094801b028200044d9802d01fa266409a89730516050e03480988283018400081fd0a0a026408280b5202d04d615a80011b8603f44d98661005a192c08bc723107904463b58276811b011404c803900d207f400080611b8601ac36b8f2d0d620cc430582b5100617e2035c045013200040fe80fd00d204146e1837b04aa13b2030c06b00c212540948001022207f42828099020a02343e490688223000407e811100d20e5c15a811713be3d844b34117872e0ad40a0831b0fd202246e5411181320114362406b80c21254000867900ca213c04c8045136225cc4cc834903a61a74188886d0a0a336453389b280c301ac26690c7022202640fe8069028600ec2fd844900c21ab2035c13500d6045c0a1c32b099a431c24a814303fa00ec00080fd01130504044838f1c620ad47b189a0811320f441d87e50ef631445678ab72136450c33a897b011207d20a1c1fd0076000407e832b218e04a400d867912ca255c29f82b5187e2cc441c887720220c4436b86690b6603ba09ac4cd218e12540948001022e07f40348add16e215a40d381ad026a0cc40a1896512ae14fc15a87c0828700ec00080fd055207a452d81ff0cea1d6421087791dd5050668d895d1f86266208bc099022313348638045092a45b44ae8999008a000468d89b1025223f428281050f921be2065cc9913821ff404fc52d0a5e122c28f403792ea233c4a340178b6a20fa005c975137a257c7258d2c8003027c19880010016005c04c8045006e044428289b3049226bc27381ad05ba419417e846e813f005c04c80450016000401b8111049226bc34e886d19b214144d9886b18a2171c144880d1176139c18688a1013e0afc16080cb06f20b9c3618b23075600ba065c69d10e21bfc0b6802b0306061c1e486e6813f002c00b8099008a1a744358001022209246c989ae8003002c00b8099008a00dc088850513662284094801b061225cc15a8b5706924354435886d10ca21bc43886dd0f0e33643b68caf0dfe3e0c08b811d06da032c284850b0daa1b0c37386070ea21d0432c80010e4613740cb83b30dd500063c382b50002027c39190290a6e07a47fb81c081970efc22b80cb177a0624244848306b9032e06587250c1a1a7a08ec973190e22ac0518c0d01961c9c075411782ae0de40b64111802e0264022800b135500de00b8099008a002c4d58017013201140058129020a1f245aa887715ae2d5c4b9869d066221f465780370222045c7e68210822f002c094814108dd04468938148806f02640228b5712e61b844d98c69128a32ec4cc4017806e005c5b840378222002c03481fd006e00e42de86d7020a0d94094801b061219e443c887d0fca32bc2428ad501030ad45aa90991702316443c8877159606743bd879109b2) (q (ReplayFast.packedGroup 6 0xdbc4b9886b10e243543c386ff08720472028c6d71e5900ee00084950252006c00b8be3008e041404f850d00762d5443c887d195e050c391404980ba018404c80170dae01ac2d9800100222f8c0238acd0092255c8c38be080930ccc6d7889112ba258c29b877d02922cc42a783cb0f2620f43c2881705121efa023c1fd0132011c0248105092a005c000801102f602344ba404d802e00041914049806e011e0fe8099008a005c00080110cf225cc0948ae3003621ac3bd8ea3062203040fe8099008a46dc36d81fd013201140008011076a0abc8c689ae802f005c02481fd0132011c02289ab1f9a01a2024c0470252005c01d80491c1e2d8c4d5804501321b5c0828d771bcd01260238049000201340288099008a037a028c04d0092005c01d8001002203ec02381290036005c01d805118d21b5c690810480a3005c01d804d009200044af847f137d01362c08017007601442458049008e04a400d804d01fa000400880cb020a143435f887d171632bc08040cb808e005c01d80490dae31a44d589bf02c626f2028c049002e00ec023804d00a21b5c1314051808e04a40248dc30036000400881050abe36f2026c0fd0132421c022828b1331011e026801781961254024811701ae03f402389990cc226c44a289af1366005c65c40478092045c06b81d9008e1424065812b008a026436b8d091f32079c82182951855011e024811701fa035c02882fb019604ac0ec81310dae306c09c8691120e056c037842d0036370c0008011027e011c0a0820d168a2bba0a0c48b18be1ffc3fe88010fca1e4466c8acf1762136426b8eb70ca22754089840f0e19011e02389a2827f04fc4a1889d134230cc38c87fa827f0ab437d89d6827326644d889af136616d437d41318132421c0228c990ffa4362095c495013d045e0658051000200440fe8e430d1202640828129008a1f2472640d7a3860142065c04901ae02640fe80390195035e028804b1a4601240008011008a05ec05a89ab006e307c08240b380ba006a028c051013202cc0348117006e035a08bc051013202cc03481388167014404c80450092000406f849500a204fc028809900020114024803701bd01460248051006e000400882bd03fa03f41b780b303d2227c4fb8839134238c44ef40b383b2006c0fe80010022257449e895b03ee259a028c04903b207f407e81170209012609580b30096012409480c10262348c28b86d71aee0142095c0b3009204a4000801100360af42fc814101820004008836f03fa0af409581490f461ffc0a6889717c2259a0a6ce0b1976256a0a4c7870e4614dc8bb4141809202cc09480c103fa000400882bd003619e44a289b3133245c40c4831306221b5c65d88a30ff6351461f409f8252006c082850d000200440a0910110f221f43f28caf013e2bba0a0c9b322e2366a06bc04500020044571886f195e25140c4817b0a5d012624a8049016607f429486d7019700040828f011336420443e8caf11662702024c0370196012409f8cbf0aae41e2065c04901662b4c17d80690195012624a80d7020a02640598048827f026409cc17b00a30414818805081af000436d80d705f6125411a40d78db6035c09f84c9027104fe34984a109a2162209cc6db0166128404c817b000200445e1833910de320c6578189013e0eda06bc2e105ba036402e800121220da424c8fa704b6156403e40b3816601360b480d702820132059c001016601742c781390dae31a445189ab137a266c6c287dc82730004008805d0036026402288a113320ce4571886b10da2194437880d19b21e3c65789ab1c1e13340308583091e00ec33089af1a8a2bc42c28ec50b8e2e547cb86070c262fd41e281350a62142428786d50dce1c341b68765021e3b2418c4135830e2372059c0010022041409a88f10252006c28681390002041409a88f10166199c09481fd0076006c2869161220104d60008011020a04d40ec801b0a1a2d5443e8caf027e07f401d8dbd0287317c29b899e8283175c078413f85fa02645a98045099a133c4d541399c9a026209ac135000200440828139013205ec726413980023c0409a810503fa232401d9081025221e443e8d7722bd04d670780690b11045e00d850d0002004435c887d195e323c0d4410183b2011c8cf801a81db1674482859a81970264000801102ee3bf40e240c181320114000801106de05d2046ce9111dd022629b8f0f1e91021636b88a280d700044094061808a0004030801080d307f404c80450002004424a8061a2662572028c001222d01264a3800100220ce40bd8dde806f0184024803700c212544af805d0002014406085810746158c8818f3308e204e2028c061092a27044cd803712be2294000801100ba006c6c289bd00d2466436b8099040a171c5ca886d0b0e01441e78cd90226043c309870d17e901a64de89c1000200441b7899b128e01a404c86d709fe0cc4441406982f6171c0654061892a00dc00080111336257c03081fd053e02648d7894680c326fc000801101fa27042458039013216dc2294039800200e2028c28b013100de0fc8001002200dc0248495138236bc08383310dae13fa024c00116b618ac24a80ec806f000401b8099092a00e614190710d5100de01b8039099200040088bfd06721e146d78c99076e0ed405a40398002) (ReplayFast.packedGroup 6 0x6a0d3c4fb00350486090801a824b049400d419789ea006a0c7c4f900350636212801a830b109c00d4181883e006a0bec4f3003505ee24b801a82f3007c2c941778a6e1952029c053077105d653a919482e720443c041718cea15720b4c6d9082d059633f80ae82c7007c1de41618046206a010c0211029056e01187ee812708e40494151956203ba0a6c5eb1cbd052606d8eb5018104165f18335013e23bc199909918b221dc43f876f0dfe041418a88ab073e029412191ce8003000474441478002349a0a1c0010889050600088d2827f000445f409b8002026a09cc00104bd013e000804e82630004761412b80020f9a094c00123c50466000918e822f000420d410b8002460a083c0012125041600090b6820700046d94101800231b207ec00120d503ee000905e81eb000418340f1800225a2077c0011171038e00086e281bf00044f040db8002279a06bc0010dbd034e00089ec8197000437240c180022692057c0011369027e000897e813300044a8408780021632030c00113b10116000804d13da00ac188804500bb1434023c49d00350116015831116aa00044da80691172163c320887710fa2b5c65786990d3a14b41a58435110a2ea42a4851a8057011403080470056013402e801b0c8222944e289ab010e26f42858ccb0cf62b6c55c885510ba0d341a583d3000632bc0db8cb8810f30f4035c0031569012626b84dd02c23292015c04700c2011401583a9009a27144de85370cf62b6c42a834d06962c2c56b8b470d321744332802f166100ae000802b008a018402489ed00d62762024c02b00c2011c875402b808a0184023802b0c56012402680871f4a03d2043c05d0036018402280470c82013416384a9010e2712046c41509b9021e45289bd1b0a251c33d8189187a2b6c42d885d1be2143c285834d069629145838caf0cca17bc29a87290d3e06dc066808587f2051a024c0010092270a034c34d03c101264e2800115b60cc402485ff193a01f445f404998ee2a3c2d54047809202140228061008e01a2042c04500c201a4320805d003642c433d885516162b5c5a3885d195e1a6434e85d30ba22b8c1a6862d0fb202144c38ccb000606240d2408581ee01a2035c00123061a74435897f0a6e237a034c00100c227b402289d90092264c571886b0fca26945d8849513690126315802b009100fe0c491248057000401585b300c2011401f89ed13b21a6429b88d310c9011e0238994807f19fc42a8ad70d3226544ed8537220900ae2d98069171e01ac112862b1ab601a409785e30b66018402289db117a14dc33e885510a6217c5858a150dfe154c45d805113023d6403286d506da04640158b310582206c01f406b80d216cc030829680d3000402289d90a6e000403089ed00ba006c02285b30d3221943b6886b0fca27642f1862b17be0ad44bf8f5900d208e407883d1136901a6196810d09ba101c2d8406587c21b246a040618bc2304436c900f00c21004315814f06c6096c79240618bc21b6431586af1cae3c1c21f85a880a314dc2cf40478426276a022c061008a03cc200862b0bbe3274023805100ba006c32080f10cfe215455189c513562b3c00140458c56177c0308c9d01e218ac2ef85a900c210040228c9d012608dc02e850100ca1b541c8831f001a06342118419015e0544118406580ba011c31585df0b52101c00d850909ae2bdc3f840618c56177c2d48051195a011c02290470db21662028c62b00a2021c041884c80a318ac2ef85a9009201741f086d500a23ccc8d840518c561b542ef804920e1011e023804d8002270a023c0010c56177c2d48cad008a086401886d913da011c1f0823701a6264c12f866d06de0ce418a857f0f2644bc4b440478c56177c0238335009332745b84047800218ac36a830920e2293c4f68339057a0db434e88650f1e0c5410c8b86808b177c874403f892a26da01dc6290d1a20da01cc4ab095a030c40d4037800222e44c989e1022a043c17a40178cfa0c42008c18f000300ec33c803f0622000407980170132011401b89aa8003011c01d800100222704024833306de251c60687a7195e32ec4cd40178076251c00b803b0002017401c8be30dae466484e806b133626ac4de8d850b66202a01fc00100220dbc01d804719f200ec028803b008e2704024801700022f8c3c38f450022374c071804d06661dec68781b5037a0dbc16780a3016e0b543e1803911de09ac43f8a6d05fe1bfc21c88ab1766002413d840902fa1cbc081899b079200fc202404d809a00ec4de404d8002004403088ef009a21e2030c03b00a31ad4215404d8092005c0008be30f0e3d140ef877b00220ccc1b78039007623bc135887f009a1bfc457404d8b02000400882ff041e06b46874049802e00ec4ba4039809a011c01d80011382041c0008011008e00ec4e080490dae00e427f833115190126026806100a20122030c0610131014602e803b010a00e201dc0170002004401d8051053500ee01d84950b0201946b780c080a300ec24a8129002e00045f180470022018404c86d7114601ac07e85b300a226cc4b385e906de227c3f04051860a03bc1999149108e20ea01dc047002e00ec03486d700a2036c2c48301099a042a028c0690076014400b800100221254023852080d300040088495002e0264022912b0d3a))) (q (ReplayFast.packedGroup 6 0x6b45f8413d8b7616e42f7412980b620c42ee407d87b601f201bc87910ee1f946288ad7095a12ac581869d075606aa009c50d1f3e1ae2004c199032200dc06f8177062217042df853901de045c00982b91c4621e443b887f0fca314441186ff095a0b24063816308c20e7c1d0866b0bde1cd43b58a6b0b4610341d8818300122c0a009c5b301be16fc2e08549025205dc01b81910332045c19a83110b6a027c5e081df00262c3c05b811b827a12b2009c335013e0d6406f853905b2046c0f38013028a043418881db00de063c2868f9f2021076e1888d3503a20e5413681da8027051400981cb03c3063c03741db85820afc0a281ad0a9212a407781db00da042400d83a9005e1bbc3ed866503c2061c43c887d101a32bc53881a483bf064419a85490252037c0bb8037022e077c18841e7865a306400541e19aa22a6c37341df86b241b409ed0730fc1046e041800b110d00761bf837d173a007428685110c86046a00ec0c503120dfc1be8b9d174e112c28887eb003a0d1c09e419982ee0c440c880df0b8214e439188791c460c4406f800114fa144428985391662205c39188251b3a0df4373876503a6088c0cc890283a71b9c3ca853914be2f341d8891e838b354439a86ba832305dc188819101be14e41ba90ac83230c2409c410f856e027c07786af1e0e1ab40c7850d1826064443b4037815e05ec2a4812901be05dc18885b30a1a00dc08781c506fa1b0443e8caf03be30cc136800d062202bc19a80df0a7202640e98bc106b231dc56f8259110d077e188850d06fa1b0443e8caf066a14e46198099015e0c4483081d317820d6463b82db1f69074e2868b81013d071608781770622071406f850d0d7221dc3c8840f09ad07160bb83110a1a037c2e080ef182e21f465780788307061c0c1828e821f05dc0008310806f05dc18881c502ee0c441ba83090a1a037c2e085bf0a7203bc3c8810f006e05dc188850d0f22135a087c7910a1a043a01bc4d9006e3212087c6210c46164426d8113021e0a3a0e2c877182505de0bb8195828e02ba0bbc0b30a92037c09481770db217042df853901de065430386330c6200340268523044a222419a813906da2cc440786770e462a9440b83cb0e961fc45928d3109de1e2c47687b6832b1b641f480b30db217042df853901de16cc026882b0d9e377419a8393032228a43fe8e00806f0cd4161803683231e4422e879116621364161878a82ef037c06d85b500c105a606f85b701b503a62dd85b9030e13dc316843a8153122c0e98ef2812707140c880a9005625f40b48979013e19f442f86ff10b6336442a879115462c2c07486970b1e461c44a80b302ee065460490c90aa2194c1e0847b0866077c1d283a717a20db4185833112de1c6c6ab8327065204bc09d806f01262834256844f09fa25ca0efc433030614ac37384d70f2a15820cac177032202a4015897d02d225e404f867d10be1bfc42d8a4519b221543c880e90d2e461c44a80b30b92172c0ca81870c5a19ac3cd8183030e1b9c2d091d50ca20d4c295830e832b02a4015897d02d225e42e585c90b66064404f867d10be1bfc42a8aa301d21a5c44a83a5074e0db4185833112de1c6c6ab813b0d6612b456f897282ef0644054802b12fa05a44bc809f0cfa216c52288551616461c44a80b3054e0a840ca85c90c8a192409a8383164a077c361875105820cbc1d5817683bf027c33e885d195e223c059419585520a84153809f0cfa21746578c09032a06fc3a685fd0d3d072633e885d195e216c5228a3d15720f2c2fe83ed035e1ef43da80bd0d1a210486441c5815200ac4be809f0cfa2174657860d016506be1f687b70f7a1bbc0f6868c832305a48c389fb013d03a60b48979015200ac4be8981192e027a054c09f02d202a411589808153027c0b4867d10aa25ec059884701521b6407481c912dd03a61848be2815325ec04f8979230e22544be8bab0a0e19f41c18c0910aa216c42981911616208c66c90c9142a014c4938a63024e309c0df84110e9a1d8c34f86e90446044c1b982c1014603a405440558cfa215456b805482d306bc0e2816883b314fc30e8a8882d3027c015897b0a7e02cc0ec86d90be232f46058abb029e19fc084865710b605a45228261092215fc3378607229907662d2809e838b06bc015897b013e2254059830903b226040e285c50cfe215456b869d069a234439f87910d4a211c16082f50091076636c81c9844a25d20e2c09f171e26020dacb710c06121c694408f8916337432882a1011e0fac0e4850f0d861c1c29a81350312371470b408f8916093466e8403011e0ff20d7c09f12fa25c4341885d195e216c3e28cd9091606bc0fc81c508060ff40da824d011f371404741b5813e25f4341885515ae216c52281c518f606d44bd41c592e2027c4be868312ea2174657885b19b2215456b83eb03b22eac0dac1b503890766245809f112a194424a89730886074e09a85348393122c2998dfd026907160d7809f12ea181c5d581c50ad207245b841af92e2027c4be868312ea216c66c848b12ae06bc1c78ef90c0e2eac2d981c58b5203dc85c41b58b661a6406841af92ae25f46808cdd0b66181c5d585ab006221d46ec80ca8353193421a865080ab00ac46b405380aa014a084c4d30a05004e2698012802b134c00a401b8212) (q (ReplayFast.packedGroup 6 0x362c387415f802218440b380111cde076c6a3807f0cfa21545858b4710be1bfc4298a9301c6275c0af819311de26440d8c5bd034e063c7ff8d588327189c31285130d6e3b7c45581f30e15059e03f80e30022076c09a81671a8e333a0b3c67b10a621745498caf0676059a0c2c5e70b5616a443a90b91bb1059e33d88550f2204d46a88c130a1a28f426c83e505e505460a88894826b395c0d3818f1e0e356203fc255003a036c008807f01c6037c09a816710f6336443b887918a214fc0778117118614fc5fb833f18f60d5469881b082cf06145058037066904d612a80df0a7e004403f801d03b602bc06d80ef00c217dc19f822910f221dc43d887d101a31444118cd911e61bf42a98c7b14463f5c47d8a310c9a287c0c98ee5026a1edc3a787650f2a18b40df827702ce031c1a38714845300441148255a09e0042128c3590d5d00de6b38037034e2b720d5c3590355093615b83331d962eda124c2bb02c2162c2aa42439a0a2acc5bb424193ca0a944cb42378822013a11ac51508b6135a118c3a5200e0e82117c6e70d3e18b44208594845343cc09b421186b22c3c16e82f9042104de08b86ba812319f442f86ff10aa2a8c6c5822901220e8409b8a3c84470754043421184fa43bc6aa40f9808e0132072cfdf22e902e605c80e501f1083e15c863c81db03bc00e80df0c1203b2106c11323b108261b88eae833314dc0cc41f7861a291c7c1419983ee122c04781990c2a009a102c52f0a5a1834244818284030ad404941fd8cfe21546e18db483ef17245f34125883a16a200dc01b024a18ba0fad20d10a507b67808a7a83bf0db47da8f0083bb0cbc17741ab83562f020e8c1231092488a0e5c391002904fe17181cb05c6074409f407787ea01da0edc0f7028d071607882a90182104c5fa41ab8d622c2407141998a6e184c544407980f2065e28786e682ab0ddc0aa419590be1bfc45582928323370c0c5c683220a21520c2cd2b062105e60f48beb209208040ff83f90546009a045c57f011505de51e80d282db02bc4d78d451811052e0c085ae803704840a58bf30035052e0c285a882530e2c31381f10295046e11b86370b55043e69885750ae607c440e40fb86061aea013c1830a69007606f802701b60074060804989161824077884717461ff441d81dc804f013424a800680130b7c17181d501e9001e06f853f00920c44059800900c216cc01380d30db2302c65e814f02120134112833515762f84078857f000d009e004801d00920c4406f80fb015e14fc030810f0afe009c07880c10a12197461f880f0ff62922087c09f01be012418880b3003a002403085c5015e14fc07785b30e8e2cc478887490f0a0d34468810f03aa15ac1e0880e821f03bc07881e918863e0c1bc869f045a1352013c0df0afe03c40f48c4306da009a07dc0df0a7e45ea024c01d009a012402340c3822e404a024cd9d01bd00de6b386af031e3ffa00ec00901be00dc04c80490622030c078801d03220dec16384a903120184077810f066a129407d80d30b6e17140b6834d0cca17bc02d8729038a1f7c43c887d0e7232bc06680410349043e0c480ef1c4621f443f8caf0dfe402c0c4900d1c163a4c1d08337025103ee2d9842d086a10c42e180d31ffe1acc0cb850d0a6238dc26b401d806e026406180490312002406f80af021e027c14d80c501f6007421a8437162d03ee1288253166e403200ec3111cda0aec00e80fa821f012418886750012018406f85b3023605a406d80e301a616ec2dc810e8237190401b80af0132030c07880490622062400480df01de046c6038e2304a621e443b887d10fe1f9456b8caf0dfe402c1d2829d02ee3fcc09441778f3230ca08dc049022d030e0048061018605a42d98b510321030e004806101a605dc0c880af0012034c024806101be075409c8311161e02dc08b811a809300dc00480610b6604e415a809f0092075406180d3094a2f041ac8b0f219e3194877827d00da4642061c2b5013e002403080490b662d440b4404980120ad404f813905820afc15e8037009a02cc03080df01ea05e406984950b8617142db8099031203bc057804918fe12b43ce87fd018613140d24179894a0d6416f82dd21de079a0bbc4a5032100de0ca8009006e034c0bb831101be062c0bc81171c4621fc37f8fd0831719d406f842d086210dc25587e1152620840008e231416168c1b6833504323ffc193417981a60c4433a80610b66045c07d809f02f21904071810f8316043c19a417981de17740948829105e20b40c381c50f9e21e443e87e5195e12ac0d283c3005d03ee069831101de16cc15b82b9057603ec3208e23025221e43f28e7c81f70cd418880db01c603ec73d86af10f221dc7ff87e50f2205e40c7403782ee0c4400480df01de17142e1803705720aec5ab886b10ca21bc3f28a93195e39f46a88e2306760df437a40378622018406f809f0002045c01b901301e20cc441940378622045c15f81e9006e388a0bbc139001205dc15a809f016603bc06f804d00c216cc18482bf0582012425583c1045d01262e287e10fca1db44358ffd11a20bd439f804882ef0134254800900c2037c2d980d302ee064615a809e82f339f42568179095505de33a813901660d645e0849f106632f407880db02ee0354067810908921b1a0bbc2a9161e) (ReplayFast.packedGroup 6 0x4c0778311015e027c2869011056a2e7484c8b8110ee23940ce879109ae13641d980a502ba1bc439980ea802702840098017006e076c08889b9130619fc42a8aa30ef212ac1e08dd91c3206b42bf8c75030a0cc403940a18026005c010803703b60b1c5a78133062202bc08b80f10a1a404443c887710fa1e1c3c88caf09ae30cc2038f1b0c5e2ff40504133806e004c00b8b4f0042163c32081db022226e44b6867f10aa216c42e8aa30eba291465784ab0bfa0f046ec81ad03d226a454181ff07ee0fec14e8579007614b2088ccdf0041025637383ab0ddd005e01080370026076c34b8017012a041418880610a1a315a082ccdf0426277200bc0170622018404f850d0a4d005e2c7864119be23044dc89dd1306005c51e82b510aa031c05f817315721c5c1a283d30f8e17bc3b08c08812b00840ed82c7012a0c440578117066a1434808835910ee21f43c88caf09b230cc0868ae718320e54050c15310f21e1c3f28877098e12b402980a30399025601080951e0229ec4cb4095804200dc00985e103b60d645e08095014226e461e8a3d12aa02dc58790a3151e0cb49038145048e0422050c701012b00dc00983590042163c32081db0d2e025446089b913ba142c287867f157228f4665885d10be0f4c05b8caf0dfe2c3c16f8105035a31f43e381f3201a077c0c48a8f05f2255204ac50d004101ce32d8a7e8043004c010803703b6028404a8111013e0c4419a813300e504460ed803700260084050809502220a6c099c57f235904465f18f01006e19040ed8997130e19fc4298a93142a0bc450c8f8316aa03e633f885f0dfe04d204ac5e118c60a1446d8181217238446fa8094814300dc00985e10142004c01b85e100363ffc381817c8043008407c403b88ca00ea071ce7d0a6e19fc4298a9310b6291442a8b0b06863b7c6c186c30e16083c0de87b0814306047d7817c812b069c03740218026163c01b864103b61a5c05088c11372277433f885510a6217c5518a150dfe14dc04a8f01132e07cc7b48bfd03de029c82e8d8b0041029e0c383370741008601087c718f9025629b80950b3e260a050c0370c82076c08881331e0202845f1867f10a62a4c42a8b67014e038c59841358a22144c34580750e661dd4118818904f628f2099c013006e19fc4298a9306f6178435d8607193a05f2088c67b10aa214c54981db006e1904009809501423c040538b67220a038e2b68ac514a5029e4c688990cfe14dc42a812915d62a8c28885130d8627ec017c4cb005d02860b2837b10aa214c42f8a93142a1bfc4c38b7711de2ff41c3838908ca06ec34f80a6812b178400d835917820cb40d3818f1a15004e009803703b6001c05780950622143406f80ef022e1af43bf887910ee21f43f2879110461a9465784ad09b2095c26b85fd000202841f7840f082214fc2ce86ef04361b9a04ac01301f101762868095042e1d0455a805395460172009c053002607b4120401380a619fc4298a93002640444f24013802619fc42e8caf10b629143ae88550f222a8c02980370be215240ed873b118226e435284ab147a14fc42383c1016e230c15a898306b22f040458b0f03ce05144b681ad021a042426e842d0822103c0bc815a814f06243b8823080a7014c02389be80a71cec027c047138d004e02981db015e038c1888061006e001c320850d01be03bc0008d2b14fa0ab4009887910ee21f426380a70fca208c6578d8b0956049c7eb85fd0a5a0f2c0db819f0436013a071c0530622000409880e3013e0c446cb813681c7076c0298311006e001c06f813100020c44030803703b604dc673887910ee03c4391882302723f5c1ac80e304320cb409090ef035604fc0f0405380a619ea082c187027606941d383a10fae09cc34f408190aa14e4882405380a6277442a8aa31616076c4dc89e50a7202044c18edf1cfa18ec59882bb02c212bc165905a8103014c0ed808081c70d6417c90a31eb60b7406a818f1e2501fe42f86ff10aa2c2c03f4081937227944ee853910aa2cc415e89970a3a26a203fc5c117a229ba02ec791095a196426c40538e021434289851103b6014c02e867f10a62a4c03f8bcf13a901fe0a8867f10be1bfc4298a9310b6291442a807f152e059c1af407f82a219fc42f86ff10aa064c618405d936226bc682824312e60e0c184867d10aa216c54b8b0b104629141be863b00ea04440e94053806e19040ed869700a6215c1638dc10d6e144c288861b0cfe189c429885f142a1bfc02e80f304fd017633f885f0dfe07cc28885130d1a1f7c03a882f10ba32bc4a6914b1be206942ec82ac80a7341442b40378022038c03f815f00a6318c04f805d061200dc286808080bb01fc07180530bce1ab453f814f18c6076c114405382be06fc0ed80af01b603bc03f858f0022018402e81050d72339443c887710f6004c053880d0fca31441b3879119b22c8459384b109ae37a4029819b046a04cc1d888c4820b01740af807f0b1e038c008813503620cd41ba8104836301fc07181b080bb095402e801084ab057c02641bf82be036c308801082bf038c03f815f037e181c0ed8c630bce1ab453f814f0022333c01b822986c6099412e41bf8bce1ab453f814f0b5616a412d8a5500dd057e008815f10ad059e29b8a910ef22a8c5858edf0d763fb438882751cfa)))) (q (q (ReplayFast.packedGroup 6 0xb2048c0af056a02340fb853701de2c2c551884702e620d48bc8e7909560ccc42081610e2e1d8c0f782270345023606383470f0100162a085430dde00142d087b31b8a201c1eb40378cfe21545518e7d161600dc76f89fb0576058423e40498016004c0ed808d00910206204885d195e216c66c862d007e168429880810ca102360158093016619fc0a8885510a6217450a8caf011a014471289d70bfa18347c18e450d861a9c2928b30811b35142cf408187360e740ca40378cea19fc01b885480af058c13882d08093004c00581fd012500de3bc8aa30a7a14ec6c58f4d02c628f2016c1bd068a31d2005c01303b6002c057802d006e0cd409c836f009200ac06d805701e228dc0f482a90f0a1e24551875d095607fc039c3c10555015e0058013009200ac06d802d006e179c19a836f0272076c05781d51bb2030485c83c1091616bc2d484ab0432181c3f087e715461e3c66c87fd062a33fc75a40498016004c0598037066a04e40ed80af005a152400e80df0a7e12e44238c3f101e1c7c07887fd0fc20f0441385fd095a01cc06d860901da012447d859d00ae02f4208822102b501ce2f8808a806f00b4009803706b201cc2f381b480e7002c009803700ba036c00e80df0a7e18240e2835903b6002c057802d03aa20cc58780b721de12b419684e50fc100b60ed800b015e01840168139154a0302016c01300e600ac00580db00c2076c05780ef005a03c4060853717620ab40b58fc2805b004c039802b0016036c03081db015e00b404c87a9018101ce005806f80c2076c057801d055a030202ec6d9044900fe2858196806f002c026402d85f2004c05981db06b200b4091900321460b742d9884906c204240e38125019d00b600582f900c2076c057835921460b7405b81ad095a2aac537402192ba346c10a8ccc8017004c00580210056179c016803f006e0a1455c83c10446376201fc02d0016008401f867b10a6285455c83c11bb2075488b403f802602cc016800b0042179c163830906b2046c0e8812303722124006867f039e28f42d484230832215404e80b7080e01bc3c88009025e03cc06487250e7e335a016c1db0026002c01085e7005602cc45089b30cfa216c429885d19b21f1450a8caf005a00dc4c3836f14a646cc0ea8dd90cc226641e083fd0ae2023a01bc359036900b60ed89aa804319ec01680210016215455184ab095a0f0405b8b711fde3304363402da23e0084005801306b232f451e867f016e216c587875d148a06b40ea80e513be3ca44b240218016076c4d8867f10aa216c42e8a45160e211c0ed82bd130e0d6401689b32136288c4ae82e903aa20cc587803f1289002e009800b005602cc0ed8021006e22b44eb89af2116263433d82bd10aa214c42e8a3d16622a8c50a8caf014612ac2fe860d00b900de010800b03b600dc00980b3005619ec42a885d195e17f42c780810c1a14dc039408184262642039caa309560f2c2568acf1b161e4459882bd005e1d0c3e686590119019623b86c2806f084c4c340218026002c01582c70166076c1ac81231092008445689d7135e19ec42a885b10a6217442f8a3d1546291450a8caf0dfe12ac2fe860d137a20ac03286d506da028c02e8037075606bc65d812d021d017633a83af03b900de0518a910aee04b419781891fe60f1c38683a480430084009800b06b200dc33d8855154612b405b8b0f035a31f42d981b4806f0084009800b005602cc33d885510ba2a8c65784ad016e2c3c0d684ab159e362c6658c7d0a96270430685cb039212dc548402183b626ac0ed8013001600ac4d9867b10ba32bc059860d10be1bfc4298a1510b6291466c8855161622841ac812310920b1c41580650daa0db418681f3040a117c287869f0e9a00842e48841004e19247af402189c605b2005c01300161b6402e802103222632010c01300161b6402e80210322263a010c2c7006e190401080810cf500866658539113219fc42a885d004228f202ecd8106b2094458490cf028a079a01bc53903b619fc42a802d220a261a016c1db00261b6411289aa8017004c0ed802d13ae26bc4ea867b10aa216c429885d15461e443528cd9142a32bc255800b0faa2632005c0b30c1a17f451e80b713aa22b41ac8b0f03ce043426e84d9081610442848ef500163ed41b680a302b6122c05480e90a6900b60ed801301660b1c01b867b10ba32bc4298a1510b6336442a8aa3005a2b3c039830908f2183402e85970bfa0af40488f3f1eaa1b9a02ecab9079618342da8f67058a1bac02e407383b6004c05982c7006e19ec42a8aa3005a2b3c6c5885d195e214c50a885b19b21e44039898f147a17f41ac80b71572183458783cb03ce043426e84150fa21f34346802f1e7e3d52039c1db002602cc16380370cf62154551802d159e2174657885b19b22c2c42990210b6a2f6c190847700bb3ea42fe86c2805b076c16380370cf62174657885b148a26c429c9021064206b4016818b130d00b60ed802d1142004c02e8bc1219e319421680a9133101760ed89b1180608448884037916a26cc4ef867f0a7228f442a885d1996008655186a511862cc46578d8b095600bc1e587db0de20694395823e802f14346bd850d00ba21e443b887d0fca1e44657800f095a12ac26b84d90bfa14b41d687cb0cb1004e01081db0142) (q (ReplayFast.packedGroup 6 0xc44022801d0002045c8c5408d823a046c08680130c8207e433f885315263fb40468a1501621af407c8bc8802719fc42e8caf10a62a4c42a8ad71546004c2a48641171e2b3c101869d0676094c7fe8019096a2212086c10d12e5046e08d81468247082c078411da326017a08dc49512ea12545d7805681231a64048845482332cfc415848708ce038a009c013009a12540054005800a05da088c005227501160028044821f00148b440dd800a0372086c005028504260028872820f00140f14103800a0fc207ec005068102c600280b081db00148ab40eb800a4432074c00523f50396002823281c7001409540d7800a1e7a069c0050231033e0028e588197001408340c7800a42ea062c005020502f600290f88173001407e40a9800a28ea052c0051179028600289e2813b001406b4099800a034a046c0051301020600280ca80f700144a94073800a26da031c00513d1017e00289f080bb00144d34057800a2712029c00513b50146002896a809300144ca40438ba609ba009c0050dee004c29b859f0125004e002867d10aa2c2c56b8b47002646244f84013800a19f44298a9310b6291442a8ad7161614dc02889810026006e6a8801a807717445c740378a1a3002014c67d10a62a4c42d8a45203a2154674853716162b5c009885f0dfe006c014837f19d6009e148823080370f8c0fd40138ba61a6c1278552801f17345c7400b8016003c03080db000a034c05785370b8e027c5ca869910d620343f28af100be12b4057400f800a002c0078973135e26dc82289b2801f001437b800b001e024c33e885515ae2d5c002867d10aa2c2c4f49179006d003e0028e090cfa2bfc7bc800522dd002e002800b01a6027c022801d0262238a005c0050ab60014009800b175e276a005c005002619fc42a8ad7001600ac46b91fb1b69002e33f88550ef22b5c55180130016001433f88531526215455188bd13e23fb46a880e280170d3c007801b0015003e33f88550cea003a00dc53d0a76362c02b4013800a024c4c0889512f2260c5c7867f0406174c42a885b10a6217456b8a45152632bc34e833b069a124a007cb0b15462b5c76f8b31069e0d44124400d8242356c00d400b8d02215476f867b10aa2b5c1a782eb13f60aec0b0807b1499001e1e684b2800b001c009800b0166076c002800d197a302c0a7810915760174026400d800a036c00980b303b602bc0058093056a0034007833506660dbc3c0803b1c7e1e143d087fd1faa10e4104860d0d861cc413d400f801a001c2f380130016024c0ed8005015e0ad406d811b004e1e0406280bf00761e143d087fd1076003c153839f06da01341f086d50c0e0522007c005002602cc0ed80af0c1a17f40058093056a023407780530c5a10b47ff800e8077004c0ed8005015e001c005809315461de4255807318e9009e0068331001f001400980070bce06d4026400d8026002c04980b303b6001405782b5011a036c07780df001a0cd4199836f0f0238fc05f800f0f0a1e843fe843904121834361873101d61f8a007c33315461dbc3c8820d062a0874110821f071a142c37a400d800a004c00580930166076c05780db000e0c2406f85490a7e0ad406f800d0f0202fc00e80ef0e3e1c8c33b800f104e1e8c3ff8abd0bfa183463a8063048a06cc1bb823705a5003615a808d01de0d1400785450a8e00ec39b87850f421ff42fe860d004e003473c87e10fd61db455e846d00861224205853509ba0e6405282f0808718b433581550dce1d4c17781e5038100ee55187911cf212b437582f50e86335a007c2b5011a03bc39187470cee1fa43f887ff155e1e342fe860d1cf212b402987410c5a102c66b4005800a001c0098cbd1816053c015800b012602cc0ed81090cfe2aec42a805d056a3472006c6ef00a500160058013012619fc42a8aa30166010c2558a3d017e217465785fd0ef239f404c8a8510b633640038549000a004c0058093013219fc42a8779000e2a8c059804309560f042a48a85009237640d682cd068a0cc45db85e70b1e28f405f885d195e17f473e8853142a216c52286b513223e0c08d800f1a621bd422881230019003e01d800f0a5e14b422c8182809319fc42a8aa3095628f405f885d195e17f473e8853142a216c66c8049000b18340028b30809301244ef404383b626cc0058013012619fc42a877901322a1442f86ff10ba32bc4298a1510b61f1466c8007108e26c42f380431d320e1408e808106de046c4c34081816626ac08e83e106da1b54303808f1331010e0ed80130166002c049867f10aa216c66c885d195e02643bc8a8510a628547c189b30f8a0d1c1a2860d040a143c20480810d8614d43838189073a0e640d481eb14320bbc21b80430ae20ffc4cc40998016080400940918a1e055c29740538e5e1b9c075828c80930ad42fe8aa3174e2b3c70686a50dde1bac397874301d61f8c767802d807e014a013c1890172438c37586ef0d8600fc2418532800f012403081db015e004c005809301660244320802b000e037c04c87850ffa0ab429b80ef056a3e0c38f8677011a203c4138abd07a6049c01681b7004d02660248013012200ac06f800b202a024a048c04900c2004c05981db0016024c06d80af01de0ad40fb808d01221ff42fe860d0d3e02642f7822f1556362a04cd179153a) (ReplayFast.packedGroup 6 0x1a742e2895f114a02ac00b400b96a2002a045c08b00150026004800a819b2d3c0054013802604b2064c8330015031e4f9800a818b239c00540c385c2002a05fc013019902f6234800a8153290400540a7897a002a051d07b0015024e080800a81230b8c005408f8c02002a03fcfad001501e6773800a80a73bdc005404f81b2002a024c013019100d61ab800a8067075c0054031839e002a017c1d5001500b617c800a8033001c059800d092a00ac03e864101e62e3c33e8adb10b621741298a45195e00d4450895d1a3626c41a6860f0c5a005e8248ab70c3a01e2006c00d00ae0034003802b01d2028402980b3014a006c184867d10aa216c42e8aa3148a32bc8e3849500e6230c55c89fb0d4a17f41e5802f0dde1d0c016400d80aa001e003800d0066005a006c01b009201f4003868310a62a4c42d8a45001a027402f80b1018e1aec3038030800f001c33e88551182190407989c70032000c19e4019809e001e66f8006801b002c2ef85f506ae048406a8fef1aa9001e003801b0cf6214c0069114800f004c024807d0cfa217c37f8853142a2a4c42a8ad71546152432080f3013a12541bd8a9b0d76181c03f8d0507e622c475d8ffd171e354460a8019110a04b4003407f8bbe00c203ec09100150126009804900fa01cc33e885f0dfe214c50a8a9300be03cc6a880b1050101f6024803280eb085c03a40498c8203cc02580491c82337c0254075869a07ea035c00b05f22eb47844049806a01244dc404b845600ee00d800d82fa002c006803a809319ec42a8b0b168e214c549885b148a2b5c4d789991a8a3c347b582991aa24074249879900d100ee11c87031eb2178c0a5403780fa002a01acab9004601aa018c5a90b5606040c68491208d009e2e685c313bd009645280031365006e013801b0166009401880a50092018c03d868310aa217442f8aa3195e1bfc07e803500e617f47f9860d0a6a0acc4254035806200ce24a80568063002c02580350cfe21545518ad70d3216cc01881d5006500c6013801b004a19fc42a8ad722461a642d98853142a216c5228081007617fc018860708ce330c1b680e2806b19f442a8ad7092a4422012c027003602cc01280a500c6020401a805d0d06216c42e8cd90f8a32bc04786070212015c0688030806b00940138063014a006c05980530cfa215442d885d161633643e28a45195e01740818d110331009600580f3004e006c05980350096021c33e885510b6214c56b87c5142a01d469e869900ce16cc8a98b4b006e053411d8563087a009203ac495222d019e45a806b1365012e0138f050cf900d600580270cfa21545518ad71786075447386990b6600ce2b483c115c600d2013c02700660312013c00b006601d407e802703aa15fc025868310a6217c50a86ff021e019c0544027806601d407e807b03f2006c01580a10c82014c33f885b10be37c403f8a450dfe0124052810f238e029c0134075801601d4048c1d50afe0a1c25e4075806600f6029867d10aa2a8c02e80f701b900ee49e8abf12b100ce019801b0056223401bc01b0166338433e885d195e216c522885515ae263c4c28699238e183c2e2869d03b202ac03c40358956261a019c00b01e600cc33e8853142a00d424a88e7222d00d600d802b0c8202cc01a868110ba32bc4298a1510b6291442a8ad7154600dc567806a806f22844d88999057a1da40484035913201ac4c3403380aa006e019805f017a0434005803300be006c0628b4f019e215a019cb4300663c0454c8ce1132100ce5a1801b013a3c0433e885510a62b5c549869916ce388c2d9860715b600f4355401780e6017c6e88016804b42e401a83de803700cc012867d10aa216c4298aff161629145498b47003604144cb8959131a11d46d88d51006e124a00dc67d10aa2c2c5a38853142a216c5228ad7003601d4235896d11d614dc15e803b0ed236c455b8a370c5a118c1c040758cfa21545858b4710a62854549885b148a01d4710896280eb2b5c77180f8803719f442a8b0b168e214c549885b148a265c4ac898d1b62006a019c0a50092017c02980bd0a6e0af4094867d10aa214c3b78a93142a2b1c35d8a9b1c460e2432f8dd300ea1a2c0dd811f0ed61d1472d80331d922932012c1f919c2044444c8997131a19040144013858e002e00980c30126028c04c80ef0216036c15a811b001602bc2a48b571e2221ac436887121aa1b742a085430f0e336437f80bf0dd21bbc3a680d30a86048c0e0817101d60092091cd791fee03ae309815481a717342e781628147034c02b80d30186024c33f80a30666012409180ea8147034c0618093056a19fc74c80eb01a6030c04982b50cfe214c50a8f8310aa1a9c3b78779014a163c0918049021e02a412680a303de13aa069c0d30185048e009811d81020462075c85b148a030c0498013021203b4075856f20b9030e0098011023a026408580db0c22030a08ec013002204745d780130162043208ec01306be2a644be4071a42e01c208ac617001e0a3a048d1c703b20242086ca9900c503e656b876904cd004e009802b01f2037c29f80990216024c15a8f1081f3004c049802b01f2056405040f98026034e5d78092813f0454463408d91a21a62009c08d0026026404f81230621004e08e811b011a043400980b101a5023608d808d0132))) (q (ReplayFast.packedGroup 6 0x400180da8017001419c837302260c5a000c003009a00140018001016600ac06f853f003a1a64435886f18a232bc5ef82bf0582002c078800d000e14fc5f591c70bfa2072006c0030181002e0018005000200ac06f801d092a002c34c886b0fca02bc006802f095612b41e080b7011617cc051400d8006001400380010056007403081db015e33ec05980df0d3221b4413812710d6314440688650c8200342878fb7238e019447b400d800a001c29f8bdf05820afc34c886d104e049c4378caf10ca1db44358c510dda095c20886ef0f6e1eb41f6861f03e215ea005c003000a1a64432853f02810026001804c8003000c0268003000a0c4408b8495008a0074000918a800f000c07740058132000e00680b30006001c00d83090012029403d80f700e6001403186810936215442d885d10be208c66c8a45160e1bfc00580a1021214fc5118027143e07c411680e50b4605bc09e400b8012015c001800901a2001407b80070036004c5b88053011e081c05e4005801203dc0398003000e006c00585f5000a00d4011400b800e002403d80f700e60034015868110be1bfc42e8b0710b6291442a8aa30142381415f8003004e12ac1e0801901160142004c00700360034007800b00061a0442a885b10ba217c5518ad7148a2c1c37f888d175a002405b90ef095a0ca44a289b1090e471c1f1802708a21a7c046400f8016006c00180070cfe21545518bad001202dc877870316e21f4a005c011001e006c001800b175a006c001800d000e03d401280b30012024c0278031002a079c0e580ac802b02cc1938329047a02b4041801480230034015800f892a270400680b30cf621746578007001e0f8c7f88b07111a00442f7885f0dfe000c01381890c1a070a008c007128d0036006868110a62a4c02f8003003602c45e786bb0142181c0688c9d16e2015a006c00d0022003400b8047001a19f44298a930a1a0d92006c00d000e19f442a8ad71546007c0014027800e05fc1bc85e507420cc4011c0b70011007e34e833114860022006c00d0cfa214c549801f00450096036803300fd008e4dc837b21a1007e33e885d160e000c003801b001603d400f895512da26a404d8189008206b407f80b70185007e003867d10ba223442f86ff195e214c549885b148a215456b8027129a33bc49e400b805e15fc00588d90bea013c051400d8006033433e8853142a2a4c003888d001a26e44a2895d1fda45b41bd8a951e8a0ac433a82c101ce05d440e8998801b000c2ef80cd0cfa214c54980070036025c05e801f175a003200fc09d19e60162006c09b035a00dc0484003807a08ac00f800d0166163c001867d10aa2b5c34c80230c9d000e00d800d000619ec42a8b0b15ae009434d83310042024c0d68a6f137900960068025137a003401291ab003f0154006c22b001a007a013c18901c23fb4125400d801a163c33e885510b6214c5858a4515262d1c0258b8f15b6094c01189b900ea26ba006c00300362e3c56d85b306623e8c5768a8f0125000e11580030166163c006802380360c2433d8adb157221541a6834b00462a8c56b8791095a1a6421b805b0ce61f443a28cd7075a01c2006c00d000600ac4d98c97135d000e1158003003f19f442a8b0b168e217465788531526216c5228ad70d322b5c003810721820d941bd8ffd0a26144435d818909d2007a001c58f001a07e4320803b0cfe215442d8b0b15462b5c3c88a45168e009c34e869904a6000c25684ab1ffa02ec21b8885007219946658f410a960f2c0cd87b909de15da013c9b9005226ba006cb8f001a171c4de800d0c8202d401287212181003605a800d00562704012c01b004300ac08e400d8cfa21545858b4702f619f442e8caf160e216c52284a9000e07d44ee89550ba6174429b8adb069a010c33287290fb2062461e80bf034a14d4042803e800f009400d8021092a00340038013000e003433e885b148a01cc024802100c600b40178027014e017403c80b7014203b403b8b6e8093003402b800d0b66009c00380210036004e05c80970025009e010800d005e03142b480a700e60f0405b8b6e804b003402b4021801a00f200fc9d70ba6124a009c0bd16e1003600380f3001a004c00f867f171e215456b8791004a229434e85cd0b6e173c4d580f3147a04ec02d86650fa21ca490c8048803f003400380b30022005e33f8853152640f2009c00d00d6001c33f885515ae1a6434e825310ba32bc42d8cd913822294253800f096d0036003808101e6006c24a8013001a005c0088119105600843038a3d0cfe2e3c00f885510a62174013800315ae32bc2db860d1fe23ff42fe8965113e0ddc859401799be003600380b30022125433e885310be2a4c50a86ff06ca005c6a885110019005e00387211365004e0098bad0191004e0038081003612540098017023208aa00bc00701e6004406b850d147a19ec575806900ce080c5c7801f06fa173c08a4013892a001c059801101ae19ec101885310ba217c5498a15195e1bfc19d800d81e60dec35d80131479001e00b8057002e003403e8051000e00ac05080b3092a01cc33f885510b6217455186a5148a32bc25585fd00330294702853f238e07a455b82c10aee187404a4017800e02cc0158019001a01f433f89bf0a7e2174657885b148a215456b86990c1e) (q (ReplayFast.packedGroup 3 0x12aa004c003000a00440064007800a000c00780b3000e00040ed80af0d3221ac3f28009005e12ac02683c116e202a406382071c8d001e0068003000a001c06080010d3221b466c88d5090221943c783350272004c0a08587001606842a0809e801f000c000800f01810006000800d0006076c05780090b6600540788087055207a42b28563035a0f040ff8ba90eb100560008005000600240b485b303b600bc2b490b90b5e08640098faf16e20132009c003000a0cd409c833906de4692008c0df1f7e0302007c003001a0c4408b861101f50026001806f0012000c00080cb0042000c002800d00c20cd409c8088801b) (ReplayFast.packedGroup 1 0x28003001a076c05780c10002002400380f10d3221ac43687e50eb6336461b8d0107f6)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  intro h27 h28 h32 h43 h44 h46 h48 h51 h52 h58 h59 h61 h64 h91 h100 h105 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466245 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z975 u28 28) u52 52),(R (R Z1823 u44 44) u52 52),Z2803⟩,⟨⟨(R u71 Z310 71),Z3896,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1130 7),Z2017,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z568,Z3977,Z568,Z568⟩,(R (R Z1422 u91 91) u96 96),(R Z2376 u112 112),Z3341⟩,⟨⟨(R u48 Z746 48),Z4061,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u27 Z1545 27),Z2688,Z3570⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3801,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1022,Z1889,Z2820⟩,⟨⟨(R u1 Z373 1),Z3917,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1172 32),(R u121 (R u105 Z2106 105) 121),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z616,Z3997,Z616,Z616⟩,Z1457,Z2425,Z3390⟩,⟨⟨(R u1 Z811 1),(R Z4108 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2725 u61 61),Z3615⟩⟩,⟨⟨⟨Z161,Z3830,Z161,Z161⟩,Z1057,(R u70 Z1941 70),Z2859⟩,⟨⟨Z433,Z3937,Z433,Z433⟩,(R u57 (R u27 Z1232 27) 57),(R Z2169 u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4018,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1490,(R u57 (R u51 Z2502 51) 57),Z3443⟩,⟨⟨Z868,(R Z4128 u43 43),Z868,Z868⟩,Z1693,Z2760,Z3653⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3866,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1097 70),(R u7 Z1976 7),Z2900⟩,⟨⟨Z472,Z3957,Z472,Z472⟩,(R (R Z1319 u89 89) u122 122),Z2304,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u7 Z701 7),Z4039,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1526,Z2586,Z3515⟩,⟨⟨(R u27 Z900 27),Z4159,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1742 u100 100),Z2781,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,Z988,Z1853,(R u51 Z2807 51)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3901,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1146 71),(R u48 Z2025 48),Z3097⟩,⟨⟨Z578,Z3981,Z578,Z578⟩,Z1428,Z2382,Z3359⟩,⟨⟨(R u48 (R u32 Z758 32) 48),(R Z4080 u43 43),(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1550,(R (R Z2696 u100 100) u115 115),Z3577⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3810,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1032,(R Z1900 u69 69),Z2830⟩,⟨⟨(R Z391 u41 41),Z3921,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u32 Z1181 32),Z2117,Z3200⟩,⟨⟨(R Z627 u69 69),Z4005,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1477 u89 89) u125 125),(R Z2433 u112 112),Z3415⟩,⟨⟨(R u65 Z830 65),(R Z4112 u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1640,(R (R Z2747 u113 113) u125 125),Z3619⟩⟩,⟨⟨⟨Z188,Z3837,Z188,Z188⟩,(R u6 Z1069 6),(R u70 Z1949 70),Z2875⟩,⟨⟨Z442,Z3941,Z442,Z442⟩,Z1275,Z2252,Z3247⟩,⟨⟨(R u70 Z673 70),Z4023,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1494 32),Z2541,Z3458⟩,⟨⟨Z875,Z4133,Z875,Z875⟩,Z1699,Z2765,Z3661⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3875,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),(R u71 Z1988 71),Z2906⟩,⟨⟨(R u27 Z486 27),Z3961,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u27 Z1336 27),Z2311,Z3318⟩,⟨⟨(R u71 Z717 71),Z4045,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1531 u96 96),(R (R Z2592 u113 113) u122 122),Z3522⟩,⟨⟨(R u51 (R u27 Z907 27) 51),Z4163,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u51 Z1749 51),Z2785,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1000,Z1869,(R u51 Z2811 51)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3905,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1153 71),(R (R Z2059 u100 100) u112 112),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z593,Z3987,Z593,Z593⟩,Z1440,(R u48 Z2390 48),Z3376⟩,⟨⟨(R u1 Z795 1),Z4086,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1576,Z2703,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3817,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1039,(R u6 Z1915 6),Z2840⟩,⟨⟨(R u65 Z405 65),Z3929,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1210 u96 96),(R (R (R Z2142 u41 41) u46 46) u58 58),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u6 Z635 6),Z4009,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1481,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3425⟩,⟨⟨Z849,Z4118,Z849,Z849⟩,(R u1 Z1653 1),(R (R Z2752 u113 113) u125 125),Z3635⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3854,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1076 6),Z1958,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z453,Z3945,Z453,Z453⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2271 u100 100) u112 112),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z682,Z4029,Z682,Z682⟩,Z1500,(R (R Z2562 u52 52) u58 58),Z3491⟩,⟨⟨Z882,Z4138,Z882,Z882⟩,Z1707,Z2770,Z3670⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3879,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1116 7),(R u71 Z1999 71),Z2910⟩,⟨⟨(R Z526 u91 91),Z3969,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z2326 u125 125),Z3323⟩,⟨⟨(R u71 Z726 71),(R Z4051 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1536 32),(R u51 Z2613 51),Z3545⟩,⟨⟨(R u51 (R u27 Z916 27) 51),Z4167,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R (R Z1795 u100 100) u115 115),Z2790,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1004,Z1881,Z2815⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3911,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1163,(R u121 (R u105 Z2098 105) 121),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3993,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1452 u61 61),(R Z2408 u43 43),Z3384⟩,⟨⟨(R u1 Z804 1),(R Z4102 u100 100),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1590 32),Z2713,Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1048,(R Z1926 u46 46),(R Z2853 u115 115)⟩,⟨⟨Z424,Z3933,Z424,Z424⟩,(R u57 Z1225 57),(R u105 Z2150 105),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4013,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1485 32),(R u57 Z2493 57),Z3434⟩,⟨⟨Z858,Z4122,Z858,Z858⟩,(R u105 (R u65 Z1675 65) 105),Z2756,Z3645⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3861,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),(R u7 Z1968 7),Z2889⟩,⟨⟨Z466,Z3951,Z466,Z466⟩,Z1309,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3292⟩,⟨⟨(R u7 Z694 7),Z4034,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1514,(R (R Z2567 u52 52) u58 58),Z3509⟩,⟨⟨Z892,Z4150,Z892,Z892⟩,Z1725,Z2777,Z3690⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3883,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1124 7),Z2005,Z3052⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3973,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1415,Z2363,Z3333⟩,⟨⟨(R u71 Z732 71),Z4056,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 (R u27 Z1540 27) 32),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3564⟩,⟨Z951,Z1806,Z2794,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z976 u28 28) u52 52),(R (R Z1824 u44 44) u52 52),Z2804⟩,⟨⟨(R u71 Z311 71),Z3897,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1139 71),(R u48 Z2019 48),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z574,Z3978,Z574,Z574⟩,(R (R Z1423 u91 91) u96 96),(R Z2377 u112 112),Z3351⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4062,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u27 Z1546 27),Z2691,Z3572⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3803,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1025 u5 5),Z1890,Z2821⟩,⟨⟨(R u1 Z376 1),Z3918,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1174 32),(R u121 (R u105 Z2107 105) 121),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z618,Z3998,Z618,Z618⟩,Z1462,Z2427,Z3403⟩,⟨⟨Z814,(R Z4109 u100 100),Z814,Z814⟩,(R (R u32 Z1611 32) u64 64),(R Z2726 u61 61),Z3616⟩⟩,⟨⟨⟨Z162,Z3832,Z162,Z162⟩,(R u6 Z1060 6),(R u70 Z1944 70),Z2862⟩,⟨⟨Z434,Z3938,Z434,Z434⟩,(R u57 Z1234 57),(R u105 Z2197 105),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u70 Z667 70),(R Z4020 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1491,(R u57 (R u51 Z2503 51) 57),Z3445⟩,⟨⟨Z870,(R Z4129 u43 43),Z870,Z870⟩,Z1695,Z2761,Z3654⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3868,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1099 70),(R u7 Z1977 7),Z2902⟩,⟨⟨Z474,Z3958,Z474,Z474⟩,(R (R Z1320 u89 89) u122 122),Z2306,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u7 Z704 7),Z4041,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1528 u96 96),(R (R Z2588 u113 113) u122 122),Z3517⟩,⟨⟨(R u51 Z902 51),Z4160,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1743 u100 100),Z2782,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,Z992,Z1860,Z2808⟩,⟨⟨Z315,Z3902,Z315,Z315⟩,(R u71 Z1148 71),(R u48 Z2028 48),Z3098⟩,⟨⟨Z579,Z3982,Z579,Z579⟩,Z1429,(R u48 Z2384 48),Z3372⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4081,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u27 Z1552 27),(R (R Z2697 u100 100) u115 115),Z3578⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3811,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1034,(R Z1901 u69 69),Z2834⟩,⟨⟨(R u65 Z396 65),Z3922,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1186,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3204⟩,⟨⟨(R Z628 u69 69),Z4006,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1478 u125 125),(R u48 Z2444 48),Z3417⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4113 u43 43),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1644 1),(R (R Z2748 u113 113) u125 125),Z3620⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3839,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u6 Z1071 6),(R u70 Z1950 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z443,Z3942,Z443,Z443⟩,Z1277,Z2253,Z3257⟩,⟨⟨(R u70 Z676 70),Z4025,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1496 32),Z2547,Z3479⟩,⟨⟨Z876,Z4135,Z876,Z876⟩,Z1701,Z2766,Z3663⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3876,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,(R u71 Z1993 71),Z2907⟩,⟨⟨(R Z496 u43 43),Z3962,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u27 Z1339 27),(R u105 Z2313 105),Z3319⟩,⟨⟨(R u71 Z720 71),Z4046,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1533 u96 96),(R Z2593 u122 122),Z3524⟩,⟨⟨(R u27 Z909 27),Z4164,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u51 Z1752 51),Z2786,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1001,(R Z1874 u5 5),(R u51 Z2812 51)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3906,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1155 71),(R (R Z2063 u100 100) u112 112),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z596,Z3988,Z596,Z596⟩,Z1445,(R u48 Z2392 48),Z3378⟩,⟨⟨(R u1 Z798 1),Z4087,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1581 u91 91) u96 96),Z2704,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3821,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1041,(R u6 Z1918 6),Z2841⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3930,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R Z1213 u96 96),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u6 Z638 6),Z4010,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1482 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3427⟩,⟨⟨Z850,Z4119,Z850,Z850⟩,(R u1 Z1659 1),Z2753,Z3641⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3858,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1077 6),(R u7 Z1962 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z457,Z3946,Z457,Z457⟩,(R Z1294 u58 58),Z2276,(R Z3261 u125 125)⟩,⟨⟨Z686,Z4030,Z686,Z686⟩,Z1506,(R (R Z2563 u52 52) u58 58),Z3495⟩,⟨⟨Z884,Z4139,Z884,Z884⟩,Z1710,Z2771,Z3672⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3880,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1118 7),(R u71 Z2000 71),Z2911⟩,⟨⟨Z527,Z3970,Z527,Z527⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2360,Z3327⟩,⟨⟨(R u71 Z727 71),Z4052,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1537 32),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3548⟩,⟨(R (R Z948 u91 91) u115 115),(R (R Z1796 u100 100) u115 115),Z2791,Z3739⟩⟩⟩,⟨⟨⟨⟨Z35,Z3789,Z35,Z35⟩,Z1008,Z1883,(R u51 Z2817 51)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3912,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1164,(R u121 (R u105 Z2100 105) 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z606 u5 5),Z3994,(R Z606 u5 5),(R Z606 u5 5)⟩,(R Z1453 u61 61),Z2420,Z3385⟩,⟨⟨(R u1 Z806 1),(R (R Z4103 u43 43) u100 100),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1595 32),(R Z2721 u61 61),Z3603⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1051 u69 69),(R u70 Z1935 70),(R Z2854 u115 115)⟩,⟨⟨Z425,Z3934,Z425,Z425⟩,(R u57 Z1226 57),(R u105 Z2152 105),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4014,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1486,(R u57 Z2496 57),Z3437⟩,⟨⟨Z860,(R Z4123 u43 43),Z860,Z860⟩,(R u65 Z1679 65),Z2757,Z3649⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3862,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1091 70),(R u7 Z1971 7),Z2890⟩,⟨⟨Z468,Z3952,Z468,Z468⟩,Z1312,(R (R Z2300 u46 46) u61 61),Z3295⟩,⟨⟨(R u7 Z695 7),(R Z4036 u100 100),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1516,Z2579,Z3510⟩,⟨⟨Z894,Z4151,Z894,Z894⟩,Z1727,Z2778,Z3691⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3884,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1126 7),Z2011,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3974,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1416,Z2365,Z3335⟩,⟨⟨Z735,Z4058,Z735,Z735⟩,(R u32 (R u27 Z1541 27) 32),(R (R u51 Z2620 51) u59 59),Z3566⟩,⟨Z952,Z1812,Z2796,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z977 u28 28) u52 52),(R (R Z1825 u44 44) u52 52),Z2805⟩,⟨⟨(R u71 Z312 71),Z3898,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1142 71),(R u48 Z2022 48),Z3095⟩,⟨⟨Z575,Z3979,Z575,Z575⟩,(R (R Z1424 u91 91) u96 96),(R Z2378 u112 112),Z3352⟩,⟨⟨(R u32 Z751 32),(R Z4078 u100 100),(R u32 Z751 32),(R u32 Z751 32)⟩,(R u27 Z1547 27),(R (R Z2694 u100 100) u115 115),Z3574⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3805,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1027 u5 5),Z1892,(R u51 Z2823 51)⟩,⟨⟨(R u1 Z379 1),(R Z3919 u43 43),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1176,(R u121 (R u105 Z2109 105) 121),Z3198⟩,⟨⟨Z622,Z4001,Z622,Z622⟩,Z1468,(R Z2430 u112 112),Z3412⟩,⟨⟨(R u65 Z821 65),(R Z4110 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2729,Z3617⟩⟩,⟨⟨⟨Z163,Z3833,Z163,Z163⟩,(R u6 Z1063 6),(R u70 Z1946 70),Z2863⟩,⟨⟨Z437,Z3939,Z437,Z437⟩,(R u57 Z1235 57),(R u105 Z2209 105),Z3245⟩,⟨⟨(R u70 Z668 70),Z4021,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1492 32),(R u57 Z2505 57),Z3446⟩,⟨⟨Z872,(R Z4130 u43 43),Z872,Z872⟩,Z1696,Z2762,Z3656⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3873,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1100 70),(R u7 Z1978 7),Z2903⟩,⟨⟨(R u27 Z477 27),(R Z3959 u43 43),(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1321 u122 122),(R u105 Z2307 105),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u7 Z706 7),Z4043,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1529 u96 96),(R (R Z2589 u113 113) u122 122),Z3519⟩,⟨⟨(R u27 Z903 27),Z4161,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1744,Z2783,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,Z998,Z1864,Z2809⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3903,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1150 71),Z2034,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z580,Z3983,Z580,Z580⟩,Z1430,(R u48 Z2385 48),Z3373⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4083,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u27 Z1553 27),(R (R Z2698 u100 100) u115 115),Z3579⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,Z1035,Z1905,Z2835⟩,⟨⟨(R u65 Z399 65),Z3925,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1196,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z632 u69 69),Z4007,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1479 u89 89) u125 125),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3422⟩,⟨⟨Z845,Z4114,Z845,Z845⟩,(R u1 Z1647 1),(R Z2750 u125 125),Z3632⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3840,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u6 Z1073 6),(R u70 Z1951 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z446,Z3943,Z446,Z446⟩,(R (R Z1291 u28 28) u58 58),Z2259,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4027,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1497 32),Z2551,Z3488⟩,⟨⟨Z878,Z4136,Z878,Z878⟩,Z1704,Z2767,Z3665⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3877,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,(R u71 Z1994 71),Z2908⟩,⟨⟨Z507,Z3965,Z507,Z507⟩,(R (R u27 Z1343 27) u28 28),(R u105 Z2315 105),Z3320⟩,⟨⟨(R u71 Z721 71),Z4047,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1534,(R u51 Z2607 51),Z3531⟩,⟨⟨(R u51 Z911 51),Z4165,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1768 u43 43),Z2787,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1002,(R Z1875 u5 5),(R u51 Z2813 51)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3907,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1156 71),(R u121 (R u105 Z2093 105) 121),(R Z3104 u122 122)⟩,⟨⟨Z599,(R Z3991 u100 100),Z599,Z599⟩,(R Z1450 u61 61),Z2396,Z3380⟩,⟨⟨(R u1 Z800 1),Z4088,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1585 u91 91) u96 96),Z2706,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1043,(R u6 Z1921 6),Z2846⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3931,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u57 (R u27 Z1220 27) 57),(R u105 Z2147 105),Z3211⟩,⟨⟨(R u6 Z641 6),Z4011,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1483 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3432⟩,⟨⟨Z854,Z4120,Z854,Z854⟩,(R u65 Z1670 65),Z2754,Z3642⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3859,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1079,(R u7 Z1965 7),Z2886⟩,⟨⟨Z459,Z3947,Z459,Z459⟩,(R (R Z1295 u28 28) u58 58),Z2291,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4031,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1512,(R (R Z2565 u52 52) u58 58),Z3496⟩,⟨⟨Z886,Z4148,Z886,Z886⟩,Z1715,Z2775,Z3686⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3881,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1120 7),(R u71 Z2003 71),(R u57 Z2927 57)⟩,⟨⟨Z528,Z3971,Z528,Z528⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2361,Z3328⟩,⟨⟨(R u71 Z729 71),(R Z4053 u43 43),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1538 32),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3550⟩,⟨(R (R Z949 u91 91) u115 115),Z1800,Z2792,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3791,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1013,Z1884,(R u51 Z2818 51)⟩,⟨⟨Z368,(R Z3915 u100 100),Z368,Z368⟩,(R u32 Z1168 32),(R u121 (R u105 Z2102 105) 121),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z609,(R Z3995 u43 43),Z609,Z609⟩,(R Z1454 u61 61),Z2422,Z3386⟩,⟨⟨(R u1 Z808 1),(R Z4104 u100 100),(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1601 32),(R Z2722 u61 61),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1053 u69 69),(R u70 Z1938 70),(R Z2855 u115 115)⟩,⟨⟨Z428,Z3935,Z428,Z428⟩,(R u57 (R u27 Z1229 27) 57),Z2156,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z656 u46 46),Z4015,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1487,(R u57 Z2497 57),Z3439⟩,⟨⟨Z863,(R Z4125 u43 43),Z863,Z863⟩,(R u105 (R u65 Z1681 65) 105),Z2758,Z3651⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3863,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1093 70),(R u7 Z1973 7),Z2896⟩,⟨⟨Z469,(R Z3955 u100 100),Z469,Z469⟩,(R (R Z1317 u89 89) u122 122),(R (R (R Z2301 u41 41) u46 46) u61 61),Z3301⟩,⟨⟨(R u7 Z697 7),Z4037,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1517,Z2580,Z3512⟩,⟨⟨Z896,Z4152,Z896,Z896⟩,Z1736,Z2779,Z3694⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3885,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1127 7),Z2014,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3975,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1417,Z2372,Z3337⟩,⟨⟨Z739,Z4059,Z739,Z739⟩,(R u32 Z1543 32),Z2684,Z3568⟩,⟨Z963,(R (R Z1820 u44 44) u52 52),Z2797,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,Z986,Z1852,Z2806⟩,⟨⟨(R u71 Z313 71),Z3900,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1144 71),Z2023,Z3096⟩,⟨⟨Z577,Z3980,Z577,Z577⟩,(R (R Z1426 u91 91) u96 96),(R Z2381 u112 112),Z3353⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4079,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1549,(R Z2695 u115 115),Z3575⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3806,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1028 u5 5),Z1895,(R u51 Z2824 51)⟩,⟨⟨(R u1 Z385 1),(R Z3920 u43 43),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u32 Z1178 32),(R u105 Z2112 105),Z3199⟩,⟨⟨Z625,Z4002,Z625,Z625⟩,(R (R Z1476 u89 89) u125 125),(R Z2432 u112 112),Z3413⟩,⟨⟨(R u65 Z824 65),(R Z4111 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2730,Z3618⟩⟩,⟨⟨⟨Z164,Z3835,Z164,Z164⟩,(R u6 Z1065 6),(R u70 Z1947 70),Z2869⟩,⟨⟨Z440,Z3940,Z440,Z440⟩,Z1269,(R Z2221 u123 123),Z3246⟩,⟨⟨(R u70 Z670 70),(R Z4022 u43 43),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1493 32),(R u57 Z2506 57),Z3456⟩,⟨⟨Z873,(R Z4131 u43 43),Z873,Z873⟩,Z1698,Z2764,Z3658⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3874,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1102 70),Z1979,Z2904⟩,⟨⟨(R u27 Z480 27),(R Z3960 u43 43),(R u27 Z480 27),(R u27 Z480 27)⟩,(R u27 Z1333 27),(R u105 Z2309 105),Z3317⟩,⟨⟨(R u71 Z714 71),Z4044,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1530 u96 96),(R (R Z2591 u113 113) u122 122),Z3521⟩,⟨⟨(R u51 Z905 51),Z4162,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1746,Z2784,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,Z999,Z1866,Z2810⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3904,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1152 71),Z2040,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z590,Z3984,Z590,Z590⟩,Z1434,(R u48 Z2386 48),Z3375⟩,⟨⟨Z792,Z4085,Z792,Z792⟩,Z1575,Z2700,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3816,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1037,(R u6 Z1912 6),Z2836⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3926,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1202,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z633,Z4008,Z633,Z633⟩,(R (R Z1480 u89 89) u125 125),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3424⟩,⟨⟨Z847,Z4116,Z847,Z847⟩,(R u1 Z1650 1),(R (R Z2751 u113 113) u125 125),Z3633⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3841,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1074 6),Z1952,(R Z2883 u64 64)⟩,⟨⟨Z450,Z3944,Z450,Z450⟩,(R (R Z1292 u28 28) u58 58),Z2265,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4028,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1499,Z2560,Z3489⟩,⟨⟨Z880,Z4137,Z880,Z880⟩,Z1705,Z2768,Z3666⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3878,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1113 7),(R u71 Z1997 71),Z2909⟩,⟨⟨(R Z521 u91 91),Z3966,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u105 Z2320 105),Z3321⟩,⟨⟨(R u71 Z723 71),Z4049,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 (R u27 Z1535 27) 32),(R u51 Z2610 51),Z3534⟩,⟨⟨(R u51 (R u27 Z913 27) 51),Z4166,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1783,Z2788,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1003,Z1880,Z2814⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3908,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1158,(R u121 (R u105 Z2096 105) 121),Z3158⟩,⟨⟨(R Z601 u5 5),(R Z3992 u100 100),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1451 u61 61),Z2398,Z3382⟩,⟨⟨(R u1 Z802 1),Z4089,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1589 32),Z2712,Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1045,(R u6 Z1924 6),Z2847⟩,⟨⟨Z421,Z3932,Z421,Z421⟩,(R u57 Z1223 57),(R u105 Z2148 105),Z3231⟩,⟨⟨(R u6 Z644 6),Z4012,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1484 32),(R u57 (R u51 Z2490 51) 57),Z3433⟩,⟨⟨Z856,Z4121,Z856,Z856⟩,(R u65 Z1673 65),Z2755,Z3644⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3860,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1086 70),(R u7 Z1967 7),Z2888⟩,⟨⟨Z463,Z3948,Z463,Z463⟩,Z1307,(R (R (R Z2297 u41 41) u46 46) u61 61),Z3291⟩,⟨⟨(R u7 Z691 7),Z4032,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1513,(R Z2566 u58 58),Z3508⟩,⟨⟨Z889,Z4149,Z889,Z889⟩,Z1716,Z2776,Z3689⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3882,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1122 7),(R u71 Z2004 71),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z538,Z3972,Z538,Z538⟩,(R (R u27 Z1348 27) u59 59),Z2362,Z3331⟩,⟨⟨(R u71 Z730 71),Z4054,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 (R u27 Z1539 27) 32),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3563⟩,⟨(R (R Z950 u91 91) u115 115),Z1803,Z2793,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3792,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1019,Z1886,(R u51 Z2819 51)⟩,⟨⟨(R u1 Z370 1),(R Z3916 u100 100),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1170,(R u121 (R u105 Z2104 105) 121),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z612,(R Z3996 u43 43),Z612,Z612⟩,Z1456,Z2424,Z3388⟩,⟨⟨(R u1 Z809 1),(R Z4106 u100 100),(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2724 u61 61),Z3614⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,(R Z1054 u69 69),(R u70 Z1940 70),(R Z2857 u115 115)⟩,⟨⟨Z431,Z3936,Z431,Z431⟩,(R u57 (R u27 Z1231 27) 57),Z2161,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4016,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1488,(R u57 (R u51 Z2499 51) 57),Z3441⟩,⟨⟨Z866,(R Z4127 u43 43),Z866,Z866⟩,(R u105 (R u65 Z1684 65) 105),Z2759,Z3652⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3864,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1095 70),(R u7 Z1974 7),Z2897⟩,⟨⟨Z471,(R Z3956 u100 100),Z471,Z471⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2302 u41 41) u61 61),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u7 Z700 7),(R Z4038 u43 43),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1525,Z2583,Z3514⟩,⟨⟨Z898,Z4158,Z898,Z898⟩,(R Z1741 u100 100),Z2780,Z3696⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3886,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1129 7),(R u48 Z2016 48),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3976,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1421,Z2374,Z3339⟩,⟨⟨(R u32 Z745 32),Z4060,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1544 32),Z2686,Z3569⟩,⟨(R (R Z973 u28 28) u52 52),(R Z1821 u44 44),Z2802,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466245 ok2466245)
