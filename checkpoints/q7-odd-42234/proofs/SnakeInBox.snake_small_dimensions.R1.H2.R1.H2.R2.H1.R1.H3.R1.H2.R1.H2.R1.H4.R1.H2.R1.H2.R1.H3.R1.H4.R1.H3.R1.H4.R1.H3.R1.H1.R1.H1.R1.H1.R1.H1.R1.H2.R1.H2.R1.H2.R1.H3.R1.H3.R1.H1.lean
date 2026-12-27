import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2442250 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (lf 3020251173) (lf 5167996997) (lf 140203773485263)) (node (node (lf 810733705035423890) (lf 131955623329876) (lf 810733705035423890) (lf 810733705035423890)) (lf 12550840499) (lf 46734814781461) (lf 9445854497302006923448)) (node (lf 2214830101) (lf 33539064504365) (lf 990912328639266970) (lf 3195149)) (node (lf 1315079681447600162) (lf 14161600707) (lf 196819963920422) (lf 3211591))) (node (node (node (lf 1679517) (lf 3506559) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 1695823) (lf 132507192074417)) (node (node (lf 86871620378770) (lf 139652607492186) (lf 86871620378770) (lf 86871620378770)) (lf 846777897163571364) (lf 1761367) (lf 2089087)) (node (lf 2214846487) (lf 139100906021021) (lf 6376087631) (lf 3326229)) (node (lf 385063) (lf 13893165251) (lf 130307900137643) (lf 3408215))) (node (node (node (lf 3422740499) (lf 116559507521576) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 16040714439) (lf 811059)) (node (lf 101715094446217) (lf 101716906541208) (lf 9076798001593970114710) (lf 140203773386943)) (node (lf 12819095703) (lf 8523341883) (lf 140202699612375) (lf 3457321)) (node (lf 101716168319113) (lf 14027366537) (lf 13429734148749316948012) (lf 3539297))) (node (node (node (lf 46732801122323) (lf 136351522422836) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 6107619411) (lf 3080313)) (node (lf 102814874558611) (lf 103916399648923) (lf 1558297154224275482) (lf 3195139)) (node (lf 6644097059) (lf 175926021586976) (lf 1859683) (lf 3424567)) (node (lf 96218878664867) (lf 12175256455500821782594) (lf 8523751535) (lf 3408241)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 7315497029) (lf 1080995317913600174)) (node (node (lf 954862087519273109) (lf 119861129461846) (lf 954862087519273109) (lf 954862087519273109)) (lf 12550824083) (lf 1531270608053633044) (lf 208915598770236)) (node (lf 10537361557) (lf 68723570860061) (lf 121510733455517) (lf 3326221)) (node (lf 99517413531813) (lf 8338874188302428700867) (lf 16175145129) (lf 3260747))) (node (node (node (lf 647215) (lf 102264782405656) (lf 647215) (lf 647215)) (lf 3288719403) (lf 6375989323) (lf 141303419347121)) (node (node (lf 1253401) (lf 2064508) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 52232641372183) (lf 210015244501054)) (node (lf 4228112411) (lf 1135011022429913260) (lf 8523604055) (lf 3277079)) (node (lf 11678310562) (lf 117661570228418) (lf 129207851638955) (lf 3359067))) (node (node (node (lf 10403094675) (lf 128654135607336) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 7583965263) (lf 2023635)) (node (lf 7969822190145161576596) (lf 1531963) (lf 16711885015) (lf 1153061708313116862)) (node (lf 1318945) (lf 8523341855) (lf 140202699579599) (lf 3244331)) (node (lf 128105521160329) (lf 14564335753) (lf 139104127639757) (lf 3457383))) (node (node (node (lf 46732801187861) (lf 117660227125306) (lf 46732801187861) (lf 46732801187861)) (lf 131953275027624) (lf 6107586579) (lf 141303956300009)) (node (lf 120407194820755) (lf 105015911211163) (lf 122610379350227) (lf 3326211)) (node (lf 12013838499) (lf 5033730115) (lf 7181459523) (lf 3359035)) (node (lf 129204227498147) (lf 120410282221763) (lf 69826572574767) (lf 3359091)))) (node (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (lf 11879686315) (lf 15906480331) (lf 62129856946257)) (node (node (lf 5838675991) (lf 136353804124246) (lf 5838675991) (lf 5838675991)) (lf 1387141674136125476) (lf 119311307415701) (lf 141304224653533)) (node (lf 12684894365) (lf 8389107757) (lf 139103053717661) (lf 3260687)) (node (lf 98967590600869) (lf 14295802051) (lf 61030076801067) (lf 3342673))) (node (node (node (lf 1695919) (lf 1245208) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 14027448523) (lf 141303419117745)) (node (node (lf 1261025489527685128) (lf 138554169589866) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 170428463464470) (lf 1540282755446259734) (lf 141304358953183)) (node (lf 6375858207) (lf 1564735) (lf 52232909938767) (lf 3162395)) (node (lf 1333091880732508168) (lf 13356277897) (lf 1062978719843958954) (lf 3539291))) (node (node (node (lf 12013723795) (lf 139649252048936) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 16174948559) (lf 1728691)) (node (lf 1269787) (lf 11584834534455804051482) (lf 14564368537) (lf 141304358969585)) (node (lf 270361) (lf 139650796044462) (lf 1144036915530088606) (lf 3309873)) (node (lf 8560118005452542083208) (lf 972891882010476680) (lf 1135039063399416012) (lf 3391851))) (node (node (node (lf 117108257235091) (lf 131953878499386) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 14295916691) (lf 136905775325369)) (node (lf 981871590655615122) (lf 855787295844155546) (lf 121510733439131) (lf 3482023)) (node (lf 15235080355) (lf 5570617411) (lf 128658095751330) (lf 3350935)) (node (lf 129205167055019) (lf 129206509461699) (lf 8523735119) (lf 3506547)))) (node (node (node (node (lf 368669) (lf 3383707) (lf 368669) (lf 368669)) (lf 11879686309) (lf 14832738501) (lf 132507192107241)) (node (node (lf 87421443301523) (lf 128657491050586) (lf 87421443301523) (lf 87421443301523)) (lf 101716973740181) (lf 990910679573217428) (lf 140754468831420)) (node (lf 14832607389) (lf 103916399665325) (lf 1135028616763637916) (lf 3178773)) (node (lf 3154452519) (lf 1630279) (lf 131407546245323) (lf 3473749))) (node (node (node (lf 1812111379) (lf 138548666662936) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 13893198023) (lf 9445818464107209818288)) (node (node (lf 101715094462601) (lf 139654083887216) (lf 101715094462601) (lf 101715094462601)) (lf 101716973658265) (lf 8191327264458147414166) (lf 141304358756543)) (node (lf 14966595743) (lf 516143) (lf 69825364418639) (lf 3178789)) (node (lf 101716168335497) (lf 14564253833) (lf 68726792478797) (lf 3408225))) (node (node (node (lf 7748434236364146507923) (lf 119858847760436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7583703081) (lf 5839167571) (lf 17114783959)) (node (lf 10404224882845128286226) (lf 105016045559987) (lf 1794139) (lf 141304291852528)) (node (lf 1335331) (lf 4228358177) (lf 23623090208) (lf 3506485)) (node (lf 58827026571307) (lf 1044953874766004360) (lf 1957999) (lf 3342701))) (node (node (node (lf 99516339658901) (lf 117661971955796) (lf 99516339658901) (lf 99516339658901)) (lf 417827) (lf 14698569923) (lf 1153058410315186392)) (node (lf 1286173) (lf 4094124085) (lf 120410684874907) (lf 3178761)) (node (lf 1351717) (lf 13624713411) (lf 7449665575) (lf 3522881)) (node (lf 1053944579064430763) (lf 1053955576194228418) (lf 132507192090831) (lf 3408249))))) (node (node (node (node (node (lf 548883) (lf 3539321) (lf 548883) (lf 548883)) (lf 4094009387) (lf 7315497035) (lf 140203773485231)) (node (node (lf 954848893111279762) (lf 136353669906516) (lf 954848893111279762) (lf 954848893111279762)) (lf 12148170915) (lf 186922681647172) (lf 1153058409375531192)) (node (lf 4093911069) (lf 33539064504349) (lf 999919527894007962) (lf 3244301)) (node (lf 95119098552483) (lf 15235342531) (lf 1612349146315407398) (lf 3227975))) (node (node (node (lf 1679533) (lf 3539327) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 5436465227) (lf 141303419363537)) (node (node (lf 117657945956498) (lf 1917034) (lf 117657945956498) (lf 117657945956498)) (lf 846777897163571348) (lf 52232641470535) (lf 69826438225983)) (node (lf 4228128799) (lf 139100905971885) (lf 8523604059) (lf 3162391)) (node (lf 96218610196643) (lf 14430036163) (lf 131407411962059) (lf 3424599))) (node (node (node (lf 5570224147) (lf 117659019165736) (lf 5570224147) (lf 5570224147)) (lf 11745452199) (lf 16040845519) (lf 679987)) (node (lf 119309428007061) (lf 136351858458792) (lf 14564384981) (lf 1153061708850118878)) (node (lf 14966579351) (lf 69823216705583) (lf 122610245099679) (lf 3522857)) (node (lf 128105521160357) (lf 15638143173) (lf 139104396091627) (lf 3359079))) (node (node (node (lf 29139004497941) (lf 138550545711156) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 5839151171) (lf 3080313)) (node (lf 120407060603027) (lf 103916399583387) (lf 1558297154224209946) (lf 3219847)) (node (lf 6644129827) (lf 175925887369248) (lf 876643) (lf 3473719)) (node (lf 102816082665643) (lf 12175328513094859710530) (lf 7584211023) (lf 3441009)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 14027432139) (lf 1144046262788145326)) (node (node (lf 1237015) (lf 1753174) (lf 1237015) (lf 1237015)) (lf 837768498751226002) (lf 121510330785941) (lf 25502392380)) (node (lf 12684861595) (lf 4094074925) (lf 139103053766861) (lf 3162383)) (node (lf 94569275629730) (lf 1613893) (lf 16712016041) (lf 3342667))) (node (node (node (lf 148439304618014) (lf 116558433779736) (lf 148439304618014) (lf 148439304618014)) (lf 3288719399) (lf 6375989319) (lf 132507057660081)) (node (node (lf 18143619768341) (lf 2080894) (lf 18143619768341) (lf 18143619768341)) (lf 4228276263) (lf 1540282755446358086) (lf 1720444884026638398)) (node (lf 6375596059) (lf 1135011022429913244) (lf 6376054815) (lf 3375385)) (node (lf 26940786663461) (lf 14027382981) (lf 1071986469458690250) (lf 3391835))) (node (node (node (lf 12013707411) (lf 131952670539816) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 7583965261) (lf 2023603)) (node (lf 7969822186296669536392) (lf 33539064487963) (lf 14564384921) (lf 1148553160883421374)) (node (lf 270367) (lf 140200551866543) (lf 140202699579551) (lf 3260715)) (node (lf 6789194545579406164104) (lf 15638077577) (lf 139104127639725) (lf 3506535))) (node (node (node (lf 10182836931263069331474) (lf 119859250413626) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 131953275011240) (lf 14430150867) (lf 141303956299993)) (node (lf 120409073901723) (lf 102816351084699) (lf 122610379350219) (lf 3350935)) (node (lf 15235063971) (lf 5570601027) (lf 7181459491) (lf 3391803)) (node (lf 129205167038635) (lf 129206375243971) (lf 8523735147) (lf 3391859)))) (node (node (node (node (lf 17716936713) (lf 3506557) (lf 17716936713) (lf 17716936713)) (lf 11611234469) (lf 14027432133) (lf 1657386792662171728)) (node (node (lf 5838659603) (lf 138552827412566) (lf 5838659603) (lf 5838659603)) (lf 1387141674136125460) (lf 121510330671253) (lf 141304224653501)) (node (lf 14832378013) (lf 8389107741) (lf 1135028616763703500) (lf 3293455)) (node (lf 1368103) (lf 117111747289283) (lf 13355938164705535475786) (lf 3375445))) (node (node (node (lf 13825851550) (lf 128653061865496) (lf 13825851550) (lf 13825851550)) (lf 7449468971) (lf 14027448519) (lf 9445818464107210014928)) (node (node (lf 1261025489527668744) (lf 139653681234026) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 170427658059798) (lf 12617996332616565440534) (lf 141304358953151)) (node (lf 10805829787) (lf 516155) (lf 69825364451415) (lf 3195163)) (node (lf 128104447402149) (lf 14564335815) (lf 1071985919098699946) (lf 3318163))) (node (node (node (lf 14161207443) (lf 102266661453876) (lf 14161207443) (lf 14161207443)) (lf 3288719401) (lf 16174948557) (lf 135255098540210)) (node (lf 50031738724379) (lf 11584834534455803985946) (lf 136903762026649) (lf 141304224751857)) (node (lf 10805821596) (lf 139650796044446) (lf 1144036915530023070) (lf 3375413)) (node (lf 8560118009301034123400) (lf 1044949476048404616) (lf 1135039063399415980) (lf 3441003))) (node (node (node (lf 99516339626131) (lf 136351925076026) (lf 99516339626131) (lf 99516339626131)) (lf 3557187619) (lf 14698602707) (lf 141303956185273)) (node (lf 981886983952629915) (lf 846779546229620890) (lf 121510733373595) (lf 3514795)) (node (lf 12013887651) (lf 6644359235) (lf 7449894983) (lf 3375425)) (node (lf 129205167022243) (lf 129207314800843) (lf 8523735087) (lf 3539315)))) (node (node (node (node (lf 630829) (lf 3408255) (lf 630829) (lf 630829)) (lf 12685025453) (lf 15906480325) (lf 141303419363565)) (node (node (lf 118207768879251) (lf 131956025983066) (lf 118207768879251) (lf 118207768879251)) (lf 103916265447573) (lf 972894631594852500) (lf 140754468700348)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 1135028616360984732) (lf 3195157)) (node (lf 335911) (lf 5839052867) (lf 131407546245291) (lf 3490133))) (node (node (node (lf 3422724115) (lf 139648178307096) (lf 3422724115) (lf 3422724115)) (lf 11879702699) (lf 14966972619) (lf 9445818464106941382832)) (node (node (lf 119307280507017) (lf 138555109113976) (lf 119307280507017) (lf 119307280507017)) (lf 136901614280873) (lf 9076798002144061571222) (lf 140204310388959)) (node (lf 10671579287) (lf 516127) (lf 69825364418591) (lf 3227941)) (node (lf 128105521160359) (lf 15637995657) (lf 68726792478765) (lf 3440993))) (node (node (node (lf 1220629) (lf 1474612) (lf 1220629) (lf 1220629)) (lf 11216124826914795126824) (lf 6107603027) (lf 139654621749462)) (node (lf 10404368998033204142098) (lf 105016045559979) (lf 52232909905947) (lf 141304157634800)) (node (lf 2617548835) (lf 4094042145) (lf 193520355377184) (lf 3522869)) (node (lf 58827831877675) (lf 1663051) (lf 7584211051) (lf 3285391))) (node (node (node (lf 117108525703317) (lf 119860995244116) (lf 117108525703317) (lf 117108525703317)) (lf 417811) (lf 14698569875) (lf 1153058410315186360)) (node (lf 2214830107) (lf 4094124077) (lf 999920078253867210) (lf 3211529)) (node (lf 29139809902627) (lf 14161584323) (lf 196819964149830) (lf 3547567)) (node (lf 1053944578930204834) (lf 1053962173398221003) (lf 132507192090799) (lf 3424633))))) (node (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (lf 7315234859) (lf 5436448837) (lf 1144046262788374734)) (node (node (lf 954862087250813074) (lf 138552693194836) (lf 954862087250813074) (lf 954862087250813074)) (lf 12148170899) (lf 186922681647124) (lf 2072701)) (node (lf 4093878293) (lf 68723570860085) (lf 121510733455565) (lf 3260685)) (node (lf 99517145063587) (lf 14161633475) (lf 16712081641) (lf 3342663))) (node (node (node (lf 13691617436) (lf 92369177608216) (lf 13691617436) (lf 13691617436)) (lf 8707709976289488486564) (lf 6376005711) (lf 141303419347177)) (node (node (lf 117658348617879) (lf 1966192) (lf 117658348617879) (lf 117658348617879)) (lf 828761849185206420) (lf 52232641470487) (lf 210015244632158)) (node (lf 6375612447) (lf 139100905971869) (lf 6376087583) (lf 3211543)) (node (lf 11275657378) (lf 14430101703) (lf 131407411962027) (lf 3473751))) (node (node (node (lf 82814444134824463330082835) (lf 119858042454056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226795) (lf 8781650092566125297862) (lf 203416228479026)) (node (lf 6789122479188201341064) (lf 136351858458776) (lf 136903762043093) (lf 1153061708850118846)) (node (lf 14966841503) (lf 69823216705567) (lf 140202699612367) (lf 3162411)) (node (lf 101716705222793) (lf 14564237449) (lf 132507057873101) (lf 3408231))) (node (node (node (lf 46731190542357) (lf 139650057355316) (lf 46731190542357) (lf 46731190542357)) (lf 97318457409704) (lf 5839151123) (lf 3080313)) (node (lf 120409073885339) (lf 105015911276715) (lf 1558295504352788506) (lf 3227907)) (node (lf 11208532131) (lf 1597507) (lf 811075) (lf 3506487)) (node (lf 129204361732267) (lf 120410416455883) (lf 7584210991) (lf 3457393)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (lf 4094009381) (lf 13758980293) (lf 1144045712696787118)) (node (node (lf 2080579607) (lf 128657222615126) (lf 2080579607) (lf 2080579607)) (lf 1482805) (lf 121510599237829) (lf 208915598770236)) (node (lf 14832345243) (lf 4094074909) (lf 139103053766813) (lf 3211535)) (node (lf 98967322140834) (lf 46734412128323) (lf 136355549880488) (lf 3178833))) (node (node (node (lf 1433759) (lf 117657945423896) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 7449731143) (lf 141303419314385)) (node (node (lf 1261025489527685140) (lf 131957099724906) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3422871575) (lf 1540282755446358038) (lf 1720444884026638398)) (node (lf 4228112407) (lf 1135011022429847708) (lf 8523604047) (lf 3490073)) (node (lf 1333091880732508196) (lf 14564253893) (lf 1071986469458690218) (lf 3440987))) (node (node (node (lf 14161191059) (lf 136350717116456) (lf 14161191059) (lf 14161191059)) (lf 16040583343) (lf 1513271052884099148) (lf 1859795)) (node (lf 7969822190145161576584) (lf 94902964506261946789871642) (lf 136903762043033) (lf 141304359002361)) (node (lf 2214830105) (lf 140200551866527) (lf 1144036915530088654) (lf 3309867)) (node (lf 8560118009301034123428) (lf 15638143113) (lf 139104396091597) (lf 3539303))) (node (node (node (lf 10182981046451145187346) (lf 1523770) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1466419) (lf 14698586323) (lf 141303956299961)) (node (lf 120409073868947) (lf 855787295844221098) (lf 122610379350171) (lf 3416479)) (node (lf 11476983971) (lf 6644342851) (lf 15772442819) (lf 3440955)) (node (lf 102816082649251) (lf 129207314784459) (lf 7449960527) (lf 3424627)))) (node (node (node (node (lf 11342651529) (lf 3539325) (lf 11342651529) (lf 11342651529)) (lf 12684992683) (lf 14832771277) (lf 1657386792662171696)) (node (node (lf 5838725143) (lf 139652339056726) (lf 5838725143) (lf 5838725143)) (lf 1387137825643986964) (lf 990910679573217476) (lf 141304224522429)) (node (lf 12684861589) (lf 68723570810925) (lf 995415378645057692) (lf 3326223)) (node (lf 2751782947) (lf 14295867589) (lf 13355938164705535475754) (lf 3391829))) (node (node (node (lf 1204243) (lf 131951596797976) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 14966989007) (lf 9445818464107210014896)) (node (node (lf 84122774184073) (lf 136355548954736) (lf 84122774184073) (lf 84122774184073)) (lf 170428463366166) (lf 122609976533143) (lf 141304358887647)) (node (lf 10805829783) (lf 4228341791) (lf 52232909938719) (lf 3244315)) (node (lf 101716705222823) (lf 14027382921) (lf 1941613) (lf 3342687))) (node (node (node (lf 12013756563) (lf 116560312827956) (lf 12013756563) (lf 12013756563)) (lf 7583703087) (lf 131955422773452) (lf 17114800375)) (node (lf 50031738740763) (lf 11584825526706189451290) (lf 16711884953) (lf 141304291885304)) (node (lf 10805821592) (lf 139650795946142) (lf 1144036915261587614) (lf 3391797)) (node (lf 8560118009301034107016) (lf 1044953874094915720) (lf 1080994218401956012) (lf 3457387))) (node (node (node (lf 117108525670547) (lf 138550948364346) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 14430134467) (lf 141303956054201)) (node (lf 981886983818403986) (lf 855786745484361882) (lf 122610245066907) (lf 3547567)) (node (lf 15235113123) (lf 6644392003) (lf 7449894951) (lf 3408193)) (node (lf 837765199746654370) (lf 129207314768067) (lf 110621361578709332567638062) (lf 3252619)))) (node (node (node (node (lf 147339658756124) (lf 3441023) (lf 147339658756124) (lf 147339658756124)) (lf 15906250925) (lf 15906611405) (lf 132507192107185)) (node (node (lf 118208171548823) (lf 136354072559706) (lf 118208171548823) (lf 118208171548823)) (lf 101716973625493) (lf 990909030104334484) (lf 139104060407996)) (node (lf 1302559) (lf 139100906021045) (lf 1826911) (lf 3227925)) (node (lf 3154436131) (lf 5839118407) (lf 130307900334283) (lf 3539285))) (node (node (node (lf 5570207763) (lf 98967321215016) (lf 5570207763) (lf 5570207763)) (lf 11879702695) (lf 16040714443) (lf 9445818463007429755056)) (node (node (lf 119309428007063) (lf 139654620758136) (lf 119309428007063) (lf 119309428007063)) (lf 136901614280857) (lf 9076770979996205891734) (lf 140204310388927)) (node (lf 12819095707) (lf 1040447) (lf 105785658223678075989245982) (lf 3375401)) (node (lf 101716705222821) (lf 14564335813) (lf 68727060930637) (lf 3490145))) (node (node (node (lf 29138736029715) (lf 128654940913716) (lf 29138736029715) (lf 29138736029715)) (lf 97318524526761) (lf 5704933443) (lf 2039929)) (node (lf 102815008792731) (lf 105016045559963) (lf 52232909840411) (lf 3162371)) (node (lf 2885984291) (lf 175926021685296) (lf 193520355377184) (lf 3359031)) (node (lf 58827831861283) (lf 58829979623499) (lf 69826572574827) (lf 3342703))) (node (node (node (lf 117110136316053) (lf 1736788) (lf 117110136316053) (lf 117110136316053)) (lf 3959840803) (lf 8043744303020015894674) (lf 1153058410315055288)) (node (lf 1946378261) (lf 4094124061) (lf 999920078253867162) (lf 3326217)) (node (lf 29140078370853) (lf 15235326147) (lf 196819964149798) (lf 3178821)) (node (lf 1417261) (lf 1679437) (lf 140203907735759) (lf 3449251))))) (node (node (node (node (node (lf 141841429446674) (lf 3219847) (lf 141841429446674) (lf 141841429446674)) (lf 3288703013) (lf 7315529805) (lf 1144046262788374702)) (node (node (lf 954862087519248530) (lf 139652204838996) (lf 954862087519248530) (lf 954862087519248530)) (lf 12550824099) (lf 1531270608053633044) (lf 25502392428)) (node (lf 10805813403) (lf 68723570860077) (lf 139103053766869) (lf 3293453)) (node (lf 99517413499043) (lf 15235375299) (lf 136905372803241) (lf 3162443))) (node (node (node (lf 647199) (lf 98966247473176) (lf 647199) (lf 647199)) (lf 1433647) (lf 7449747535) (lf 141303419347153)) (node (node (lf 117658348609682) (lf 2031736) (lf 117658348609682) (lf 117658348609682)) (lf 846776247694688404) (lf 47834326425623) (lf 210015244632126)) (node (lf 2080595991) (lf 851282596235411612) (lf 6376054863) (lf 3227927)) (node (lf 11678318759) (lf 118211393151171) (lf 131407411765419) (lf 3490135))) (node (node (node (lf 10134659219) (lf 1376296) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 1712209) (lf 2023651)) (node (lf 7969714099905612644488) (lf 136351858360472) (lf 119311441764505) (lf 1153061708849987774)) (node (lf 8191210140627843104918) (lf 8523341871) (lf 140202699612319) (lf 3195179)) (node (lf 128105521225897) (lf 15637979273) (lf 132507057873069) (lf 3424615))) (node (node (node (lf 46732801155093) (lf 116560715481146) (lf 46732801155093) (lf 46732801155093)) (lf 131953275027628) (lf 6107586627) (lf 3080313)) (node (lf 102815008776339) (lf 105015911276699) (lf 12765570287405265141786) (lf 3260675)) (node (lf 11476967587) (lf 4765294659) (lf 811043) (lf 3522871)) (node (lf 102815948431523) (lf 129206509478091) (lf 69826572574799) (lf 3482023)))) (node (node (node (node (lf 13020446866) (lf 3441021) (lf 13020446866) (lf 13020446866)) (lf 7315365933) (lf 14832738507) (lf 1974385)) (node (node (lf 47830836387863) (lf 131955757547606) (lf 47830836387863) (lf 47830836387863)) (lf 33538661834773) (lf 121510599237781) (lf 208915598770236)) (node (lf 10805813397) (lf 8389107765) (lf 139103053717709) (lf 3244303)) (node (lf 98967590576290) (lf 178125984538690) (lf 1925227) (lf 3211601))) (node (node (node (lf 1695903) (lf 119856968712216) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 7449862223) (lf 141303419314353)) (node (node (lf 1261021641035644936) (lf 136355146301546) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 170428463464486) (lf 1540278906820018198) (lf 141304358953199)) (node (lf 6375596055) (lf 1135011022027194524) (lf 8523603999) (lf 3522841)) (node (lf 1333088032240467976) (lf 15637995717) (lf 1071986469458493610) (lf 3490139))) (node (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 132505178595533) (lf 1859763)) (node (lf 7969822190145161560200) (lf 11584834534455804051498) (lf 16711885013) (lf 141304359002353)) (node (lf 270365) (lf 105015844126878) (lf 1004422578034032798) (lf 3178801)) (node (lf 8560081976655523119240) (lf 1044953874766020804) (lf 139104396091565) (lf 3359083))) (node (node (node (lf 99516071190675) (lf 128655343566906) (lf 99516071190675) (lf 99516071190675)) (lf 434227) (lf 14295916739) (lf 136905775456441)) (node (lf 837756402579759250) (lf 855787295844221082) (lf 121510733439179) (lf 3449251)) (node (lf 12013854883) (lf 5033746499) (lf 15772442787) (lf 3522875)) (node (lf 129204361715875) (lf 120410416439491) (lf 7449960495) (lf 3473779)))) (node (node (node (node (lf 11275534473) (lf 3359103) (lf 11275534473) (lf 11275534473)) (lf 15906218155) (lf 15906513101) (lf 1657386792661942320)) (node (node (lf 10256777031044749778962) (lf 1785946) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11363464594523139899412) (lf 8117540287063797563540) (lf 140754468831452)) (node (lf 14832345237) (lf 68723570810909) (lf 1135028616763703452) (lf 3522835)) (node (lf 2751782947) (lf 116561924366530) (lf 131407546245347) (lf 3424597))) (node (node (node (lf 1543675923) (lf 136349643374616) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 16040730831) (lf 8892402629997261095088)) (node (node (lf 101715094462613) (lf 138554572243056) (lf 101715094462613) (lf 101715094462613)) (lf 1396149972701069334) (lf 9076798002144061571270) (lf 141304358887615)) (node (lf 12819112095) (lf 8523341883) (lf 69825364451407) (lf 3277083)) (node (lf 128104984289447) (lf 15638143175) (lf 68727060930667) (lf 3375457))) (node (node (node (lf 14161240211) (lf 117659824472116) (lf 14161240211) (lf 14161240211)) (lf 7583703085) (lf 1728595) (lf 16712130775)) (node (lf 50031738707987) (lf 11584834533905444192282) (lf 1117012018962530456) (lf 141304291885296)) (node (lf 10805805208) (lf 1144019321196232862) (lf 23623090256) (lf 3424565)) (node (lf 1400875) (lf 1044953874766020744) (lf 1135039063399170220) (lf 3309933))) (node (node (node (lf 117110136283283) (lf 139650460008506) (lf 117110136283283) (lf 117110136283283)) (lf 483379) (lf 14430134419) (lf 136904835801273)) (node (lf 981886983952621714) (lf 1548349) (lf 122610245001371) (lf 3383707)) (node (lf 8338730055520019054755) (lf 13356277955) (lf 6644359207) (lf 3440961)) (node (lf 1053937981860438178) (lf 981897982156300482) (lf 140203907735787) (lf 3375481)))) (node (node (node (node (lf 1417373) (lf 3473791) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 8707854109071898132676) (lf 141303419363561)) (node (node (lf 118208171532435) (lf 138553095848026) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 990910679573102740) (lf 1153060608667254972)) (node (lf 2214846491) (lf 139100906021037) (lf 6376087639) (lf 3277077)) (node (lf 319523) (lf 1468220762757849154) (lf 130307900334251) (lf 3359063))) (node (node (node (lf 1812127763) (lf 102265856147496) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 14966972615) (lf 811091)) (node (node (lf 119307817394325) (lf 139654889193596) (lf 119307817394325) (lf 119307817394325)) (lf 136901614182553) (lf 9076798002144061472918) (lf 140204310257855)) (node (lf 14966579355) (lf 8523341871) (lf 122610245099727) (lf 3424553)) (node (lf 97318121808009) (lf 15638077637) (lf 68727060930605) (lf 3514795))) (node (node (node (lf 46730922074131) (lf 131953475846196) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849709) (lf 5704933395) (lf 3080313)) (node (lf 120407194837147) (lf 103916399648939) (lf 1558297154224275530) (lf 3187075)) (node (lf 2886000675) (lf 175926021685280) (lf 23622975520) (lf 3408183)) (node (lf 10994736874783114616866) (lf 58829979607107) (lf 62129856929839) (lf 3375473))) (node (node (node (lf 117110136348821) (lf 128657088397396) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 1744981) (lf 1121531562716496056)) (node (lf 4093878299) (lf 8389107771) (lf 999920078253801626) (lf 3178765)) (node (lf 1315075283132653602) (lf 13624729795) (lf 196819158614054) (lf 3342661)) (node (lf 3288703019) (lf 5436448843) (lf 140203907735727) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p2442250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a764b387b89537176c2b1857a924b15bc4924a9984de0a4254bc3310d892a5603b82a695270b0c03e82c6952329dc3294a8f867a1aaa546c5a505e92a2e26689dc95131b4c4b0c5850f8f195c4b046ef8f8e1bbc543c81d0d4925ee4bd87b6950b182c2d54a83899219fa4afc19b0c8a15f44af87ea95030cf44e78a7f855e29f640e87618ffa1d82501c81d12131ff43e346f794061992371c6630fee1bdc40b89ce8dc3001c37086e30e1a242253dc2f905a129e63d387bf0ec91fa637b87e90c8929de004800b0ae129d63d0880d0fd5267e0a886630ab2267c3fd4a7385ee1a2a47bc8f714ad29c60488151095a1e7c37b87b70ab11e560338a570f2a1bb43dc8a6f82a21562536c45914b929ae137829294c7298c1494a6984b21852533c4590905299628f855694c727243a94a618bba1a9252fc39907a5297604884ac94b717643614a59857619ea52bc4590909231e22c88c694ab17ac3524a5387f2140a528c33712b9293e3678698927f196449f4a4d866e292e0a8835e94931b3c34b47798ae2194a37ac6f50ef1291e0cd857c948b17ac2bd4a438bba290629486a48d1b116424289a90d1928fe37b87e9144d28f61998a3b84ee23fa51cc277056128de2f5857c946b0abc0d5835c946702445174a3188c61b7a517c151015928b60488a2b86660ac246fc8df0561256637b85eb067a25623aec75d10321caa514c6550ca5289e13b8644944b0bdc1504a238d9a1a5a510c8070dc123b6476802a943f02442574a1d841a081c1b14a1b81220aca50cc33b012a285e13782b0942b052c19d836080c7018c149455d82a21572509c2f906bd284624782a6941f05440584a0d84e20be41484a0b88b6120a37fc6ff00392826187896a940f0bdc4b54a0588b2239e03384848dbf1b7c4734a0390021bcc2424a0180ce0a4a4ffc68712ab2554405496f88e625ba0edc1db03ba138426f80d301ae27f61ef83dd11c51e1e402878686570de4206839686530cac00f832893f711b427e49f98d361a644fbc511132d27d602880a093e724741fb49f188320e5a4f7c4bb0766130247ac50d11e927b621e84310c7527ae3ca86ed0f7215624f4c1a303a1279e4ab848693cb147c2ac49e38682269a4f0c94d0ff1277e19e86a693bb0af433e49db857a19ea4ecc68713af250c40449d58bee24824e9c529139d2746187868a939f0cf435449cd927212aa4e5c7fd0f4523de47b84aa939320643cf49c78caa271626a867c9387135433f49c18dee205c4d349bf843e0a924cdc5870dad1096212899a937b124c1534715867a2622375c02b0dd61c524ddc30505a126e623089b78a3e13824dac64f0b5926ce076850293631e5440687b8935f190c24349ad8a3a1aa2059c15101651d0e37a87428e7f1ff439f45f18be21a924d5c5b50d11265e2e68996919323243ab49a991921e5a4d3c5290d51269635289a392861eda4d0c2490065267e37787ba933b1d543ba499b884e1a923aac80d0ea926664a886a4932f173c012472d8f7e1cb24cac6570801264e2f5858293230e5424a498f8eba263640c877293171bbc3fd4731900a1cc24c4c5e10d4d261e3bb89858dde1fec33049838b16252a4c0c14506a925fe14082ee92fb00ac06d870d0e67201c399497b8dee205c4bcc5e10d4925de33189450d5125d6255842d0d4925ce37b88170d5125c618e82ee8e830bfc34546f18de21d024b7c53f12db0fcc281496b8cca1a2c4b4c7f912cf203440549658dda202c3454963898a19f24b0c4c90cf1257e37687c492bb148c354493d8a3a12ea0d7c93d035d256e2a184c091b7236c3ae4959902e1a9a3adc6f50eb5255e3ca89558dda254e3fc866292a3251433146f38de61e6a4a7c2950f361d663df8758929b20343ca494b857619fa4a4c5f10d4d251e2f086670d4e25163fb89439032205a4a0c6670af624ac3fb493f8a8213023b4c6f70ed124f63a086f10ffe199249dc39d095610bc2bd49398f4624de3fe881c8f071fd43c149358ac61912298c4610a620e74255493388d6130c25e49318cca245648a8754925f1cdc3a5c7db0e9524b61388305052124ae40c87c292531064012491d881e2472200c46b098a12ea055c26f102e207437b86ef0ea61dcc3b0829306be02ac15843e186d210041f0838f0f0e20143be49278882248a492c1f30b651f3e40488190f9d248e12680329243195436886c2923f1044280473d835a1f0c40c873c923b104434b491b8ca20b8427e491983c60bc248bc5fd0d9e1b0a48ac80d0ff1244e04a8093119d24463b1890f8fce1f22486c05b0909242e32c834d0a961b2a484c3390055241e08c82ee920b0bbc0a284fc920703b427e490181220ac247fc19b055d23de47b879e91fb0bbc32586c491f71bb43aa829291f3191c2d548f78dee1e4a47ac50b004923ce19088d891e316b42d9822308220092477c6550d9a1b1a476c70d11d70074371870091d3176c2be48e78dba001a472c56d07ea16c2471c007003a1b7440286fe91c3199415788df8fee237640c875c91b71bdc3fb865e91b3172c2e4802491af0fcc2a284fa91ab0d0435348d3861e1a22468c3a107de0e22467c19f03422336003802b0dc2201c38648cb8e1a00aa464c6ef101d231e32286610fd220643fb48c586fa0de42d548c380fa126a460c1090049) (ReplayFast.packedGroup 6 0x206a5eac91d0712106c20c869697a7147c4344bd190b2147c42b4bcf90f6147c43c4bcd8e66232a5e5c46109592f1e5e38bc98a4614a44444bc7912a147c4504bc584ee0aba5e1c1e50b5d2f062a4854b006510fe21a843f07ad2efe19982ff06b92ef60f98a909777112c22488ec97730ef41e18636896302442584bb7848e092c0bb4bb583e62dc42d64bb396e216aa5d8c03108762ebe2d987ed03e92eb621f843b07112eae0a180a4975310fc1d44a378ac628da5d3c5db0b252e9609f80ee971b2e344524ba386821aa25d0c4430aa62e7e016860a973b110c3058b9b805a15522a8c56f0506194a2a6c551005e15325ccc61f0c4a16aa5cbc46f0ada194a5cac39107a12e4e0a180a697230a0c329816b05412e3e15182a90506062a5c6c5b711452e2e048882e97132d7428c849496bb126c08b849496330a1423886528ffb14143fe48c980fa0322402c379072620123fac009050a1fd240ccaaf10b520364648688900f1eac2bf84a7894e0aca402c5ab0fda175a3fec4eb0a121fb401247f580ee1fce15282a3043e062a3f8c33306b91fbe1fa83888fdb16ac10b85b28fb705441b147bf84ee0ccc0cd82af0f67263c1ae47af833606c452e80128ee308ec5c4401d8ee20072003c771000d1bf63b886fc8e431dc4390402b8f6600aa382c7db0e091ba63ed86e88dcf1f6c37347898fb61e22372c7f50dc91cee3fa873a8e4f1fd4393471d8fea1c723a3c8070e8d1c6e403871a8e8b20143a24723900a1c8a388c7fd0e211eae4068b188f5320343d5476b901a1daa3bdc8190f5101163bd80448edf1dec3b7472f8ef61cba3d3c7bf0f5d1c5e3df87a68c8b1fcc32247138fe21912388c7ed0c891c263f78644808b1c5c022402b8e2600aa382c71100550076384801c8e071c0c00e46e98e0a0072003c6e9000d1b9e37380068dcb1b94003405780aa015a56fc47b15bd2ae623d8ab89327158c4c94b59857e2d72340c2bf0d012d5e15f8b5692e30a044b84b0d84262d621a9c65706a51ce62068b0c8dbb15942b3800702fe1b744028738971308441334b878232146c5c2c023065d2e0e2918976926b0fcc27d47eb901a1fac49a4b8187e616aa5bfc443086a18ea5bec635086e18f23f3c3f308891f563f387d492d325a43314b7b802a033a5bcc5a10a011d5e3fe87568fa320343e84b778caa1b125bac10d05dd2dce09f82ee96e317142e3802496df236434c4b6d83d60bb2385c70b00552dae10b81f6862f0c5c3454239847208dc1574b6986922d9e29786a88e0f00743d9870696cb14cc23084aa96c716dc3444a219442001a4dac9b505d908ae116822b055d2d860f882ec96bf190c52e4b5d8b1613543414b5b8b1619ea340c58b09aa1a025acc167031d2d5e00a84d501992d56048882a96a724e452e4b5193ae1a22405c80d10161a225a7c21305d92d360cf85670af92d2e0f582f0969307cc17644b98c9212e25a3c3a309792d1614082ec9687195c5414b418cae19fa56ac28915a92cfe1d184b6967b15043654b3b88e6194a3efc65716751f0e3ef87c29677162c5414b398b1619fa59bc3f107112cd62b1887e9667118443d4b318c2a1a244b387e095230bd4176810b11e1174e015870b0df117462e880230ba5015e02b8a90965f09dc1a082d0965b008400f85d4965711b4283869b13f6263627d82230803042c48e802486a705040a2840086a30d4c01683508f3f054452e835f131a1e7a594c80f0f762ba43454b278a22143c01241c1838607041ec4b258042008c1934b23854a0a8408a808296430bfc4374b1f8da2258258ec27716370ccc1574a598b0e296258cc7eb0c892c5e2ff834b0d892c5613085ff0c752c4e23584c509312c460a084c0961f195432c889094eb13f427f838507f1289e5138a7514b91c2e402870a961b0de41fc4b0b822a265a584c64514ea12aa583c6db0d852c1613882908f4b1e942554af78d9a2bda581c5291603054457fc5590f7b1ef43df8821139d2bf632a86d10cf12bee2da8686902f202440c881713a52be60cd858095ef19543614af58d0e26a64d484828f2f1ff43cb4ac19582207a579c33315d92bc619e8aec95df16a42814aed84de2b8c4e84aeb82d615c2574c1030ab12b9e2b185eb148d2b9646d82b495c7203c570c76105611d9e3bd876695bf002c0278a5295bb16a417a4adb80aa03ba56cc30f05252b5e2ec85ac8ff7197c3fd87fd103a277a56ac04f05dd1e9648787a4928b25143524ad38516194a49bc6450d4a24dc3f64ad192aa1d023d1c7fd0f4612aa567c5230dc51c5632f87fb0ffa207438a47e58fce1f924f0c65f13c2120a566c659096d2b2e1fb85b09593148c4cc47c988d612da3cdc7ff0fce1f2452347598f361d64149470d8cb21b0a380c02b0e1a201c12b870100392b1e0488a5d067a29e4158447d8012003423e4ac58c820aba561c2b112260aba387c70f00552b063f387c90af5268e4d18558957f29f41584abd8f7e1ef255dc5b70d0d2ae600580ed14a51f3e3e7859492d325a43474ab781160ac255ac65107ea239417585029567196425d4ab185be16c2557c3050d151aee35d85aa8ddb1bb440589d0955b1bb4405868692c7195c4b14aab939e2aa61878aa4954f184c40b87df90321f7a552c9d70d152a8e3438aa193ae1a9254fc5590d16)) (q (ReplayFast.packedGroup 6 0xd04470c19b11c1321e63f881a9907320c4138c8585fe292a641c65708e6133413b893c99031fe463fc9670e81058e0b188aa82ff29bc41d416382c605fc19b8c71112d31f6235849a98f7044c0674c718a4631c2639c9d70d51058e0b184d902fe0ccc6398c798eb620545574c778dd21cdc1588c75824e00fc06d4c73862e09c41828293155e203c40488150ec21da437a82d1149600e403687190e620ac409380da826304c429388ca926324c41494c338ed60b4218bc271060a0c5a60dc271060a306c18bc317101e20243ab87691865306e60d8c718d5231be635881a983713641388529155e31bc43c8967183620aa637c52d0a5e09c41828aaf101e20243ab876912860a4c16882cf0d4e31b602e897c98d7259c5574c65957a15622c8c03708ca12b214bc4c509a620b20bec465007e12b20b1c8ab02fe0cdc632401984e2203c40487570e221da416882cf02c616440ef801902fa036c030829698d31cc437f4c678b22077a632caaf1012250c354852d0a5e1a9c18282710ed20b3c11982d1101e1d5c3cb84d912ea1c14465873701b601a414b848502ba315a631c069052d31861388c350526018406d497588be018424245398a7225d262fc42d0955273629c89cd0be11096296842482ff05fc42d4c5d8bc2217a62dcc5713c131662948c3c82ff05fc4544c5788ba117c5104c4b899212ea351c70b0e1e1b9435186fe8ea71d4c3aa8943134e224c60dc4730cae133449ec75f10360ac4354808b12792cae33187f90eaa0cdc6258a0c82ff2cac60d817f1155315617c8c4698a71d4c46e88fe98a3116444a4c4f8eb2295a622c6630ff225346224c4b8cc61fdc4a186a90a5a14bc35387f90eaa30d43b5894d02f609c43a58c4b08ba120c1b687aa98971b9c37287370e1e036c11982d6988b1c2c38786ff0d461b943a5c45f00c21bda351c45d071a120a180c98b0ed905fe26c817f06021d2c297852d0a520cdc35186a704e20be46238c1d84e230743a988dd0ed20ac45ec803f05a130761388c35052601845ec8c1d0ebd2f66158823917b2025a60ec76b05a225f4167474b89b21a8c5d14425884a155a351c81d0eae302c61a827110461bd440d876b066e0be461d835d05a20b3c582829304a6057403080db0e6a1cdc372874b187e077a180c27109b2213419b82f90602198c35386a90ff214bc29687550ed630d414982d1059e01844be448780c2121a0bfcc4b02fe30745d1851d0a521a8c4458473131a14344cb8c4e8d470b2434c8697164a143419386990d2e143417b86a30a5214742ec82c918a21d543ba8a4b1889314634c86970a1a0bdc2ec827105920a4c0338c44925f036c49781de988b222c6228830989f2364626c8a50bba228a625c8d5189614b4297881d0eae30d426c8bfa989705fc60e86a4989313241ec4c3f88ba15a4388417f987e1474294884308e6263447a850d0a1609c4164817f0bb21a8c17c8c45104a311e0338a4b133b26741494c458cae11cc26684bb096e027404d80ef0a0610e41bf83f9001e310e46c8c418ade07a42d6417f987e1474294884308e6263447a81fd0a5e136419b817f0d4d30fe19b86a90603208c37a881b0ed620743ab82f9066e13645828c3b060205fa61ec459095930ee17c814b06bd0c06180827104020cdc1674c39812220920bfc81d0eae30d440d876b04e20cdc17c82d1059e2c14149803902ba036c39a873b02fd30de22c8710986b09c41818c2f80d20a4a5fdc8230dea206c3b5881d0eae09c419b82f905a20b3c149835d0072036c1148bcc9657306c6178b2b17f622fa619c29301fa0b425fdc8bb17f6213a3a3c7330e8e077c16a803901b52cae4558b2b110621045fdcbfb0a5e14b4618c6610ff2200c3aa876b0dea1c76138833705f21c72595c5070d2e30c45d1851d165530c626c8bf8985f306c61788a897f3208c37a881b0ed620743ab8271066e0be45fc4c2f985e21f24bec23312f91c7614982d106ba292c1af803901f6094c036871d0e1d263634d8697131a13f25fdc27109b20cdc17c8bfb0d512fde01c8bf6985f0b246154c2d88761ce2612cc2505a130ae283869b0d2e088c2368b2b18520454012891d0a0201245d24c2988da141c613c4cf093130963b78822981709c4605494f80ce253c4734c2388ba117c36f4c218a3a022c4ca4c1f8bd61a9a60dc8ab183620f442c852317ff0cdc5ff86a8983b207441187570ec21bd419b82f906ba2c140d58bc49837211c4558c171469306626286570cf1305e2918896982b17ac46a4c138ad2119e23387aa98230be41494c0f888e155a606c14f0ab1302e180817d052130262bd890f103e2352390c38f00d61c843bf4c0782321452602c6e70e51300e49c86a498031bd44114bff903a1d8451d4bfd84b20d725fdc81d1036208c3ab876b0dea2fe614982d114960d7c07d8039023e2fde06d806d0e3a1cd25fac341056124de2b185eb126d28d61388ba3103a208c3ab87610dea0cdc17c8a3516092fce2b188a297e317ac45149c193821fda5f7c81d17db09dc3884beb8e3a1c0a5f4c26f0f552f9e445851f112d2f9617c8bdb84b21efa003c38f000e1dfa1b9c373090a120c030840517b52f8e13887aa97c319543634bdf8dca1cd25eec121007e03ec06c4bdb871e1df42b386de97b31c9c3874bd78f56) (ReplayFast.packedGroup 6 0xcd461d4345868a2d9a081c36102060d7267bc40514cd33d667a835f0202295a67ac10514ad33ce26584ba99e3179c29686a499df052c2ac434785fe1a2211cc34704721a9a676c1f10b5933ae19e82ae92b319844ac87f699d3051409f82f099cf05444c3c98706bd33863788ce099cb0afc33e4ce384b206b2670c19b03592036406829294c711640338a6314b904d606780cb026a054a66fc7e91011337621d850099b704f41a74cd98272054a66bc2bd19ab01f41514cd38b0a0f621c0c38108660ea2466c39b073a2332668c323064a0092494c6990d2e0c8c1928928999f330c1584ccd9856141c34d8697063e0c84665c41b0049332622d88e6998f0394280480b861e202a662c377075112c629384b099871eac3af48fb91f61d7a660c33310ed32fe32582ef05ea08541974cbd85de085417a4cbb85fe2f6a65cc97f05e609145b54ae3867a09bc57188d2829b0c4c0a68362996f0ac4645833b0e1532ce320829099571f0c30a4c9782760282645c2b1046a0aca474c56311d12ebe3278bae990f0e545284c8388b61382638c047010131b602d893098c7019c4984915922a0a4a4c4c81b1311318603086e4988720243bd84de986b1dbc40a4c1b8de61c4a605c6f900252c1600e879082c715cc3d54019803221940b18b05066e2be4291852910b2215c3a0881512ce1bd46414af9866e321c35443098af618fc2554307860e0c2437f86178b7a1a1a184c3090d150c1e18382fd8b7e1a220b1c01910ca20f40b18863160a1b4c42f833705fa1474291852910b2215c2398657099212dc1cc85e10d4e20744848af885fb0cdc35488230dea20f412c836102960d7417d82fd17f6207c3f2881d0e7e178430b844b177623ac37d8013033206c25fdc15106c12fe62b381970af92fde27e8b2b09392d0662e86a4960b322c00cc01911551fc612c87f0956f112c204861294a311ac261849492fb00dc04b4317898e1262119c46d0a0e1262031c4c3093100661388063060a006418b8841155e203c40487570ed2250c19b8c7105a20b3c35489490d4e04ac11988cb0e663182181c9670ebd00660318305060609c418b833718e225f455788090ed2250c16886a912921a9c095801892fb31c460d887a803309c44048769059e08cc168880f0eae00ac38288cb0e9a1cdc00c845f18ae036c0bd8c62862f018c182827108fe25f4291852f066e294418b8aaf101e20243ab876905262fdc1684a5194a22aba54ec46b08da2f1a528c815146b1bd4642497d88fe0cdc6388bf90d51227e23184aa8ea7259c49e45e9955e2a742ab4063908e0c0c138816300c617a4442833705f2315441c8a350a4614bc2968529113e224c3a984730cae133461a8bfb11aa24f43b5897c8e8f13345a0474588b212aa2f4c2710da6229419b82f904b20d743bb87750ee61d5c3b5894305262c1460582d10d521a9c4a480fd02f604ac29185e90bba1d1c465471d8d2213ea031c27108fe1c74031889f0a460cdc17c86a9103a206c41187570ed61bd4582829318160b3c1688ca906ba05ec06980d704a61d12031c47f0606058c369806314a2207440d88230eae1bd455b833705f22ff255bc76b04e2226c19b82f906be0d741498b0505a20b3c605814f04a600e40bd874580da1c643a286df1826077a528c16306061b4c1388a51066e0be412c86a906ba14745e38777132a1d8455b4a5194a2226a031c163060632ac369833704e21aa435389490a4614bc44d82f91952325c2f487770e0a1d5c39b80630526017406d471d860611fc26c833718862fe4236847f04e21aa44d389490a3a14bc4498657098a26540458c6d10720ac449e875311ba1dac3b9871c98db1aa429789490d4e136413882f91952325c3bb87750eae1dac031829318da0b3a621c33709b211fc6218bf90d4d310e18184d908fe0b242ec8cb317f211b428386a9134e147414b84fb13f6126424a840d06f22cac03d8071118203bc017800f18861ce265acba50a0132ce28384d908fe2fe464b86a901a214744fd4cb196262cac4fd4c5398a613ea181c16306061a1436a4caf842a16b2181c303195b25444534cab90461bd4654c337194f0be45254ca58ade194a651c1d7059d328606984e086070c0c5d14c9f8f52139a64ec13f00b1326e595850098a704fc2804b2b821201240404303860609c4164851d0a462cac42688bb113a141c4fd80d1066e325c6294c998212127264bc27105f2292c1688c898ed61dd2629c523113a14a4448851d106e131c629846d0a0e125424c89fb09f6016c084804901de0de42068293005e0bdc1fc8c1d91b21a72595c3030a462cac644884496572cac644884e9657147428389fb01a2198c3fc876b05f22cba4bec27105260b441678061025625f2181c3031746148c422887b16562272181cba304e214bc2968529060621344208663068223543a587f90fee25343aa88dd17b22f1411c806711ce232c14a815b18ad0c0e296852f060630746448882986319843fb88dd14753076294852d0a5e13641a088d505f23072181cc951862220a031c2710606018a64ac33718ab09c462a4c9383ae16b2102c3070d120814167416382c6216a648c741102a1bd46474bf584ee2fd2647c3371909322e6458864991b01d408d42d3859e0b4c13f80da9917218441e8c8984ee))) (q (q (ReplayFast.packedGroup 6 0x3a3610f8e8b82320cb2744c22304420aa2743c8d90b593a1625b84c109960282741c479004a23d41f484fa9d0310f473fc4730a0624fc27d8e7d821a38b273dce79097611ac23b80829cf3011c0504e7786960bb412386ca96e705145b94e758a0a1402739c5b10b56091c0fa4e6b8b5639ac2d74e718c8e1af42d54e6f86662b0a38dc71b0e4939b62fb8bb30b5e1b14735c56f1cd309140fa4e678a1614346688b6e9afb35f434b4e65822e0a8a64ec64f0c9a050c64e4e6388720dfc1fb4e618512397e143800e9cbb022c04f885718b224e446a4e2d827638b2685c1451a15396e08288ea9cb303941794e57874a12da706c5891c19342e09e84fc8257139426f812b1a1539562fe86c29ca7075c1124c3b88b209dc61d4e51828201620e2c1c5002d393e04888269c9b02640074e4b8032214a724c68713af275c4e74e4784220992722c45908b6215c2a088589c87087c1764e4190ca17ac42e4e3f92ce0d1a71ec37713e138ee13b88529c73103c1fc4e3799be1a1a71ac85305fe35c2719c141069d38c628184fb021a03ba717c01f0a3538b602780ee9c1f1b1c70786c29c57209c6f188529c53274442d4e2783da0bb2712c43108161152711c32b0a0613ec08684190a3538860a48b5693d705444f588e6945f019c5174e1f82a6055408780150195387608a832e961311645848645073a0e6c3b38ac29c37075c2d94e198a9218043614e17849a182270ac26f0122019c0a889010eba02b2340c84f0d0220e247dc8fb1201384e1ea83d708260e5a708cc551071383e0a089269c1b00540e94dbf849600ca531cd1110590dce31f83728c0f11ac6df460584de298a28bc6050062181a289c5130042145a6bdc6411af520161be88049763110c5d84a458ac629126ccc56f1b31382e32a88aa9abb059c6ae4c97809e325a219c3d508660f62704c07100b1381e44288bf18b2224a702c2770fd5380e14386529c0319642358652835f066c0d745738ae629026ffc47d0ca51fc617f87f081570cf405589ce9bfb01f415c82a49bf70c143444df99626011c4ca4df7867a35da6fac20d041206b26f9c2bf167137c626a89dc9bdf059c0c54ded863a1a726f5c4d1093137a60f985ac9bcf01f4153493f88e624fa6f2c30f12d128e61998a3896f70ae4268807d16f5378e1998c849bc31c2c1ce84b0845b0d7c1b1822d04b5377e2c28afc96b70aec5ad4ddd84de0aca2f8c52d0be1376e13789009bb3002c0404dd7954a1a9a105c20b041e0d8a6eac20904b5374e129870a9ba3148c4e74dcf8b861a5a694c9cb1a51373607689fa825b1aa409684ac9b970c4c3454d199a32273a380c2550e01095e2df82570c29372622c89e09b8f11e43294dc58c820e6c6bd4dc3862216fc4b44c5f885e317a29cc9c9128614e2481c47b1205370619f85f30d4d36fe328847701060a9a6dec33d120136ee1fa84fa935f318c03389ae9b730e0c1d44db781da0bca4abc9571a5536d618282929b6706a40e54b05960a113257ac5b715e936c62a984ba9b5f05444d14dad86fa0e5a6d5c0ed0a0136a60d481ce9b4f24245234da58c861212029c05300a2194a6d1c0cf019a011c0534da180fa12626cfc3d7198a0f626cec3a907060dfc2d54b45863a2d12253c643094d366e43b8ae710dd36660f985b09b270a9415081151b25365e14082a11b2b0c6418d80249b27088c01247dd8dd61f726c8c1f105da09342d64d8f8c960bbc17a8119042a0092184c92b13920c226c6c2bb057a005a6c5c01707a536263d388209b0f11ac26284949b0b107408c80249b070a0466a4d81863e1a626bfc69b0d2e0c844cb4d7d91b20c9434d422f8d4e2524092822f11952c6e58d88749af734cc13c86e49af300743ec85c099bb01dc03f80f0936311b466e89fa80d301a460689b114ad1e261f187890e6d35de13782ae9aeb112c6a9438187b20e041ea4d73822a02026b8c83d10be2f6c4294d6f947621a26b6c2a5009a2c8a44fc367113d35ae08c810d05e135a629986a49acf13440404d6589a2031a6b1c40d07ed358610d82669abf042c0774d5d842607d26adc5cf0d31356608680f09aaf0a8c15382bb0315355622a83d09aa714a42ab4d51812202b263ccc791259353e36786c49a9b118428f84aa9a971f945344d4788c2351a6a4c44704a218da6a3c5330959351629986a89a870c3c6734d418d9e1b1a69fc4610a3e12b269ec4fb1a77110c2d54d398c0215143654125824604943544d378d96187c3634d3592ce1dd2699c27b08be1eaa698c1511a5f25941af4d2d863a0a9a4b2c9650ee934ae22d84849a5320744e94d2786960bb2692c30b0522081e103835c808b01840224987861a053c4c348e38402238a691c5f70db531f62638c7c9a4307c42d94d1f849a0d5268ec1f106960bd268cc30f067a09bc40e882303571d5c3b086f505220abc0d58d189a3717cc3564d19861e0d7268bc33903420aba617c30d185d284e1998a129a2b158c3894d138a3e2972688c30f1a211d660338759140934460338d0f85261d5c686c80f13a10d261a482b1025e1aa2685c03901b134261a4808d0561341e2838d0588da1272681c5230d52138419880d105dd34063b2871714b933fe32486c299fb02542564cfb91ba0aca67cc54709f530ee3f487f696cf176c2b1895e866b) (ReplayFast.packedGroup 6 0x23a27cccf9106560644198834b1f1613ec7b88f4e9f2f19a43294f9580663e4e2a28f8b09f53e460c88f909ec301247b04f9186563e2c28084fb06a214747c583310a821afc5f980571f1e0df40074f8f8ca609b44458b0910f93cbe7978f8d8cbe3dec3fc4f2f910622ec44884591e5d3e2e23c8f8788f6003a7bdc96711522e343434f79971a1a227a6c4bd0aa906de0108023065906460db81911f0a00cc7bd8f79036e06447c2803306963c4c16e869d08da1ce427d851d01ca08fc12283311e9a3e1c7b7858711522e3445586a91036259c3448f89861e216a7c3c395004a061c1124f4d9ef2064423681b70e7213ec28e8f8500660d2c1988f4c9ef306dc0c88f851ef200ca7c2c145027a27ea7c1c6d70cf93e065c688a89eff1a247bec86d060a216a7bccf791ef715bc4054f79805a064423680091e263d847ad4f7783da05da7bac34b195b0d340194191832206dc198832b1b3232b40a2803306963dc40a2803306963dce1988f4e995b366419884ff01d600cc1a58cad1ee3162c7b7c8ab1edb211c4518c1f196b280c5734191801a00240c8864d072e0cac0108cb509f53dae00c866110e53da635486a70bc23cda4d0c8e11049202e12682450b591e6642888e1117906460db83bf078e0f0c006838b072e0cac7b380211342008c019824d0b560d4400480ef09fe00cc11f824d06621ae42a08501172618e40a984570d2e1e640438191018e162c4054799830a22a45c688a5114621f42ed8798934326847b3c145027a13fa4d0c0090066268407782450a0219440bb4f65803221b27b1c18700493d8608480ee9ebf006443a4f5d830a05da7adc3c3093126ee13889ba9eb305bc32941b7836e3d5e018802f069d032e06580cd021e021a7aac5630af93d4e438885f18aa20d27a8c88108b2223a7a5c47315993d16434845910cd3c961e183af096d06de0db85851e8a06dc1988f251e963d3e28e8f4d915625dc4534f4b836e3d14792846d09f60fcc1988cad995a22aa7a4cbf10d4d32b65f88cac9e4b26c4072846d005e00342a28f2507ca10e41e183c70b122b34012815309322a4c6d18b2b030e365a7a3c8bd13c2221a7a2c00d036e0cac7928f2a995b32b43534f4393163b8a792c5450bfa3c927a0c2650daa18e276bc2bb1dad3cfe15d82a09e7b22fc29488929e7722ac79cc52911153cde45c8529111d3cd645c86ef11593cce0d381769e6322fc37788b09e5f22d44578af5110506de0db8f2a9e5b14a44484f2b806200bc1aa4eeb8db21a5a761c65b0ca5352e15082a70572020a0dbc5451d8606dc32a82870012352c4d8846d05d20b7407284fb0ca60f9421e816b0d86162c7754d4b801a151476181b707160cac6cc84fb1e4a162c22b88a9171a1764452887d0f33120c57a87991a962122761cf2b07ca3b0a795c4ff05ba1a72793c26f11c106de2a281b705ba13fc4d8832a836f151401783310db616341e381b707863c9c79541b78a8a0a1c4d8846d072a0ba407284fb004a10f40c186c3044a191c0db81769e57003400483970656388c0108d9908e6054c04380a7018e202e42d8f2911522e344054f298ebe1fe432f88371bb62242793c185050e0cac71184ff0c9a0ba415081bb02ed3c9627d846d072e104c1d784449e47233c1574f2181ca11cc27e8f1f8a8600ca78ec41d0b553c6e01283ed17653c6614085ad0b8a2dc472ccd951cb13c5e09d804f014d36ee23c8dba9e2b06642f7857c9ab70c8c6ad4d2d850234b2789c46d13621ce42804c6d98da1272788ca670906116c4444f0f805a00bc3044f0d8c9e0a92263cec5098e3682785c4c71e1201f424c8419164e33440c482a89e1301f463e4f0786560f4a76ec6cf1db937ee1828dfb1e0b30d41684f038dfe3c0639880d89a9f17fc6a74e578986395a77fc49b16ba020277ec17516d53bee1fa85aa9df30c3c1af4ef7847e18e2491c443028a248a77ac63b0c6608741324ef387ea39ca598c25916613bc636d86c692cb0bfc4b28c84934b2f0423a84c0820f041c0a9455b934a156a777c16f02d2073a776c5af0b5605d40fa44bf80f20a8a25cc4b9097d3bae018802f004a03c41f98ee904d217441124ee98c5e18941124ccb9626361c08a8cca9dcb3b9427e4ee788da27ec772c4fb01ca0fb40124ee38cc6229a770c7610e2215945614edf8cae13143e44b6d863e2db276ec9f91da63b6a6efc4cf1bbd3b6e34c86970a1e33420fcc21503f11bbe2f586ef146d3b6612c8bfa9daf06141504ed58d361a5c769c5cd19a135be6b788429da307bc0194ecf8ca2061c19182a69d9b0bcc09e80f09d9700c41aa4ec98ca201fc1534ec78c121b2a762c46b11153b0e34e8ec186423afe18f80248bbb17744ef4b9f805e2e7a75ec6cf1d7627e418f8b269d771b3c6bf4eb985423ade54982a69d6b176c4474207841a081a759c279032a33aa758c0f1004a04f418f8eaf83ce0bb2734c2e91cd13ab62fc85fb00653aae0388dea9ab30bcc176813d1ab13aa622e845f119d3a9e2e185ae9d4b142428280249d4719442378471054a06140074ea180fa04440898cd50ca21262747c07d1d1d3a7e10f818e9d3b334434c8e9b84420a9a74cc5451d2f151c0194b0f8a3a147c58786c69d2b193420d841d09393a4e19e88b8896b12d45d54e91867a0ac2747ccd5054a)) (q (ReplayFast.packedGroup 6 0xca7fbc50305ce194a7facff5072218827fac62106fa0de41ab81911fee23d47fa900b83d616c27fac3570b120efc310837706f23fd4804c3311edd3fde31084791fee388a801c44500653fde1ab862106f20ddc1df8f731feb0d2c1a680330a8a17f4222462183223fd47fb86210b120f0c1ab83af0a0e3a9419890091fe6191c80183311dc61fdc4a18f691155400e7529003049a2f0c27587c8a0133e047a488a8a00314a44464fd5828a3f52310c58d032210641df83af1fee3fd47528507092611b41e183570daa3bdc80090030cb60d540a080eb028a3f5480286530c42401e143818ca00b193c2b78fdc8c4307ac32985ad0c423fb2801c3550282051425c50019d4a3ffe1408d951762084c0c38ffa8ddb218445d86ed1e513fde0c88ff506ae14241a6815306963a9428384930786106419883af078e0efc7a59001043e084c7ff85891fee0a0415182f3058e3c5c6b250019e960d341a5833117623fdc7ffcfd91ffb00cc3f3c5450c021f9a7fdc2f31ff303b40074ff78b1222a416180cf1fee2244430883701222bb27fbc8471e4e216a7a5c5411e952ec61408bb09feb27c40c84ff3901607ac2d685b107e6182a7f8c2e90a053fbe0a080329fdb0b9416c82249fd713ac2d584430c153fa632d8fcc9c6b38d44314fe789d61b042d54fe590e62abc4304f4f88f23d3a7e6c6530aa23f327a7c00b07ea3d3a7f0c88710ca27ac41d4fdb85063f36142800e9f971e5c4c58fcc9ed7045c08c82a69ce321a404888289a87093436149c190ce3d144f047f182ee003a1abc7f103220d5c2758fb9028a0d3a1abc35706a11e6600c87991ed62704434435783221fc47e5839109260f1c1e183571fb611b46a186550b1639c412686b7069e38cc33e8137027a031c16085030aa2168c58c800e9ce3195475285070a1211b41988c410d8619cc7388141027a003c02c87f50c9e09b42d681d71fc221d44318fe385f23f7a7f0ce3510da0c145578c35059d39c60a9834f019e202c7dc800f014a193c27980589a873a94283846d06621b6c738824d0d7a0d3c7198137027a031c28185a31a862c647ebc551001d350e6a188751176218c41c82f919cd350e7eb882910e6350c4294fd785fe1a2c7eb89671e522182738cc410d86191c3258e71101613cc7198fdd80b2003a7edc1910fe210642fb88c5072e141c2fb89211fb9268651d880f1fb619844d087f711ba24046b74fdd8b120cc451d880f1ece30c643a88bb1862213a7edc74110e53d9e3a0886c94771d844c5866110e628ec4264357875e11cc1ab86590a820f0c25b43578fe206447b3814509d63ee41ab4f6788e61fc41d783c3096e12e4323814110160d5a77bc24d1ded1fc63f883509bf712e471685028fe306447b385071d4a1234249850908da37ec0a286b90d82150435f8545077e3f6c019867d048a08fc31c815307220f1c2c58fdd0ae205ac11282f70fe23f7e43a88b717b6213a3f8cf7b0eea21b445287f1108d3f763298fdf163201447ee4fdf801e029c1418fdd818e0b027edc5450d821ae40a28033047e18e47ec4dfb9ece11b47ea8dfb069d3f667c688a69faf197c3fc89670d16339c41c4f4f9e9e140a7eac02f027a1ce42814dfb83223d9c1df8ea50a0e14242368031005a0934122823f0e72140c06880ef00ae0cc435986550c7216346fd8189044a3f4e17b8fd1914e3e044b488a89ecf064420c832b13e236b400584791e9e3d9c281835108f2003400586b90d7e1a64569ccd115a53f3e6e488a69f9b197c4418a6711213d9e0c884191b5a27c41958f671f9a3dcc2c28f8f9f1e22a27e6c1911f970cac4f8800b1e9e11e42814fc184ee231a7c7cf8106623d26343880912863d244554f6780163d3c23c83310a0614742a086bf17e63e3a7a7c10d027a03ba5d8cd95054d06467b38f8517623f2c7a78fb503223e927a7cfcb1ece3e142368bb11e9e0644018834b10163f0432383c3075e3aac24c8e79126615527e5cbb11e9e06446dd8fc99206003a7dfc6bd0ca53d9e5d88f4f03220cac7b38dab1f7e3f047e18fc7888600ca7e2c5850c153f0e2d585af0c9a0ba42804fc1849a23140074fbf89f613fc32682e90b6124d623d893500653eb609e800f08f613f25d8c1911e9e2ec47c28fad069d3ef623684fd1ec23d6a7d6c1911e9e2ec47c2846d049a3ee446283ed001e0f0c24c8f6113f63eb41a849158cc209c448a4fad80ee08fc12286b90d2e3eb40c6858b1f77229c640c65f10da32044544bb186563d9c7dc80331f1613ec5d884431b5a008c7354fb9849a2f0c7354cab9f3609642ed85b719553ede4818fa109f53ed6019843b1b5711ec6d54a95850a2a527d9c8b115ce213a7d8c4c1096e133464b4d9b9b3620fa3ccc87704ee1e624a3c8bf1176251c45b4faf90e6218413882d09f5b01dc03a8329044a00927d5c8b30b6e22e27d4cf4510d229744144c3398661fe253dc27114f53e9e2b188c69f23006443b4f4f9e9e3e440c88f1301da3e961c8800e9f4717ac3564fa186f2003a7cfc077001d3e6602b800e9bf7216c137886d11522e346fd4f9585720a8a7c8cf4f1e2604f47b0846d1eb53dc63178589031a0ca41124f4f9f323e440c883311f2a3dc47a74f9d84ca18e27a7cf9506623d3c195890309f611e40074f9586563d9c7ca4f9b8336) (ReplayFast.packedGroup 6 0x1b6419389b10a821ad410d82150c5e07ec817887310c2003c755833305261d54794502f801e3aac019824f0cce064c3fc87f70eaa237414982b31c9f393c42b41f59fea0e5c195802109f614044d08e2d0a3a07d406885450a8200cc30185af0d3a075c17b8153018e40bc4398891110620dc22c83330f3d40be32f87f713921fe43b58fa904ee0ccc166502d858e1fca80ecfbb1fea404402a83c3203a0e5c19580210a023bac81680ee8c0b181441b502d86ae1a5a815c0ef1da2110c27f50298b56091c2d8502791aa21b2812c5e1174621c20fac9f1072e0cac01080230a02314c7168ba5001239cc32384bd173a15542d7803103e9408e3018bc2a0430a4c42d501f830605da809c1531ac9403e45488a7200f197c3fc8ff792ce20627f6c60303ca16b27c7c0e9001d206640c886c9e9b2b444364f419f023bb632f87f912ce3dfc4544e3b8d961e6427d4a3b83120a820e1c2a303860a9a4f3cf8f1e26406c24c4799887a1ce22d3c215054d015602a85a71fea279c2c487988c43197c13b862093cf19342368dcf06562e623ccc055075e0f0c2d38ff51492373c34e861f13ce0e541198cd1022a0c9c62082151d0e191c4d988ab067a1e624f3cff5072e0cac010802309f6140462985ab1dda2e94027864700623d322d3c0550716169c32684570ca211b41cb832b004616242d585b11ce617dc0b385d91eca3d1c0db82a700b628ec43989e710cd28ee46a8337147620724d9c4bd0fcf011c007462f8ade3b442d645a78fce0154317841913e2124c7528589077e26cc0168e3b0bb23d0427985a30b4e3d947e68fe90c96003c02c87f301320b1a7f4c283030e3cca7a0ce47001e03a4281851d02863fdc14280589c8f15bc0f485b09c7726cc36a88af0c72084410c821b0b5a193c80282a701160064723887293671b5475686390422097c2d783f3006518be2c4862e915f037c07489b28c5f1f9c02a83af078e0f0c31788af0bb2314c19585a309322a4c71d851d0a863fa47fb4e3b89fa04240248e2d026612e4066865b1f9a0202457c62f00aa0efc1e187e7115e0e5471d8498915f00b41cb80231e8118be02a8ead00aa1f9c1d783c3032222bc1ca849913420fcc7f6856f0b5218bc01981a5004a097c12748af98620e5c195802109f614042d5851d01a22b6c71685610c8e15bc25e88af115607ec4e7881d10361c448078f449fef0064439899910ed38ee71d8f649fdb16b47688f6f1ee307940194f6f80ea009271dc07f00ee26ce71d8024934313ec80d85008fcf01544d983af077e1f9c2fb89f11d4a162461889a10a8e13ac5e18032934301541d783bf0fce06441e18f4b0bee27c47528c410b12124c69b86c90c8e192c5cc85ad09e607941098215054e07ec019800f00b2022c04c8e4713420ccc4394e4783f619843fb88dd145621b24d9c589077e0f0c02a85f71366191c2d585ad07da0cac24c8ec30d6218e411d8e469d8713f446080491c77310400749b38786064402a85f70d8a26cc3278b990b5a0cac0b984991867012c00749b38322015469b85470bee1b142c483c31862194c2b7862f186626cc1ca8499004a3d847b885a90a0126ce19585af0a02075c06889b2986722bc51bcf9f093122be1cb832b004606dc280818b0ddf3d84153462f80420e5c24c807580ea003a0fdc26f1c7501561c58fed00aa115c236847308f627c41cb83bf065616240fd869d05ee1bbc27f851d1e8e18bc4e7881d1316197c45746ef81a21bbc61948af83362132377d0091edd18be31788af112214a4377462f8cbe1ffc3fb890f128628dc4468ff7134d07ee0118021202613fc077802f005a18347a04055a00e3fd480883c3203a0e5c011832b0a0200845d2800903f629dc02a8fed0b1206440d28ec3027e14fc01986970c3e18ba80ecf130466406e09f8f60a0330e6c2554c3390ee22f43328277066630ca809c51d202622aa80bc4591115405635486a50bd63fda809c8a70cbe1fdc4a190090d51305643a8c151161404627d8f8f0655403e3b582ff165d402619b886ca00f3fb42c48c311ece203c4048909128622ac6cd8bf111a93ff619b88749fef0cdc4374fed9fda29247fac50713e13fb62c48f439e8630c643a833318613d0e7b38f43101d3e3e27d8fbd1ee700bc39c4aeb8ae205d401981710bfe1b14317c62f049d26ce43688a710b609c417f865f0c430c0416a43578d62015a0c8c35703223dcc23c8fd506fa0de4310858b201211e480786551fed06465758191083218842c2835706620ebc1cb846d0a0e3a941df81eb1f1e3fcc327856f136613ac2798edf05e60bdc45488ab154a3da24d9c5af049a3f1422189b3001d3e3e1a5834d1ff92bae0c884190c4216141ab839708da141c752858b1f023e3c57588a907b61a1c7dfcbf310221f544518ba711492bae1a5865504d23efc7e38aeb0ca53f1e14090069f7f3fb4329857103ce3dd4112854505ba140a4c4c245047e0892310c3570c423dcc1c889889ee70df41bc84790b62202c46282e90a0605147e3498983220f0c7fa862106ee0d5c1c589891e9223d418f86d90d313d267a58fce93130d5c31084791faa0efc7fa837d06ee0de41988f811ee63efc7a48f7b116e262445f4fbf88f2140c173834b00663efc2224fcf90fa3f3c4454f739ee6403e1a5900d8a8a)))) (q (q (q (ReplayFast.packedGroup 6 0x3946298087169e064483587f10a8a00cc51481711c4e3de45c283969ef32fcc17b858b072a009410d824f115217647bc8fc9901e3c864848eaf948e211a713c6550da22c5a3f8cbb712360bdc28e87f111563134352881b12ce3de44544bb79236021c3e7805503221a745db8fb720d20a1c7574bb7985a36ac6298bb70a8a003c1438e2700652ede28e85851f0222a45db868692371f3c02a8f211f92240c27d84fd1dca246c075821f07e6003c2b7903c9f933c8402a819120da3f24190831f004a10347994fc99e42064402a906d1e66064402a906d0f9e2d3c27b8add06560f0c24c9061022a32fc3294f2180aa06445a48f211f913f4617585b09e43064402a8b491fa51fc62c28087810e1f3c02a81910fe241b483190671fa2103483690471e4141b66cc84f71eed419e7998add8c9e13dc56e5063810e01540c8906316930a1c5a450638fe201540c88fd2a08f3cbc0074fd39e6613dc83082ee9e433c847e8c50105c616c2790c4f71e423dde14390469e4334f4831864b05ea07ac0f880251e420454007855502860162797c547051203b468e8fb48fe3021c3e780550322240c27d84fd1dca0fcc0f587f11cbe0bb23f8c1eb01d6240c48d821f0fe215bc0074e438346093a302c5eb1091021e302808720cd251662689448c0b01543e7819120da021c3028c2d0a0203946298eeb0a3a0a1c1c588a9176e3de417b82ed03ce07b40128033072a14fc7974bb79012250c45589af989a1a92302c28720d2079c17682f7063e3f42043c0870b12021c02a87cf20da2d3c0c883bf0c0a292416a80e5050e3a642ff81ed05da0cbc12f824f0c7205c47bb460580aa0a1c3e781911c7641a432381e71c862eda043c0550f9e0b5407280eb20da0a1c0048b4f03220e2c1e183c7075e3d2c837851d0a8a00cc0f682ed05ee3f4c18f802502a60e540438f1710b6031c4d788830c0a22424d7c6610ff2253443e89af10613f4e14382d501d641bc2a2803303da3f4c176506f850e13ec83483db03ce0bb417b831f1f7f3e044548fbf1ef141b602a87cf1f6e41ae6168f339b56003a67cc0e5065d2ede02a87cf050e194c67c8f330a8a1ac41df8bb69e670a1c27d90690e72079c0188f32a0d313ec27e840d01ca0092831c65320c30a240074a23863e1a723e7c05508da11ec195906320c2162c83290610b16161451187e08b6f16dc3e78b62a0cf1624832cf6d115506ce0d9824ea0c73664007506188da11cc739505f861e2d8a823c1f305e92d3e02a81910502411c82f841909263a946ca8b4f17613db619e8f6ca0bf0f0c823846d093201dc03f805503220e541408d95004a0bb40f3800ea08f27c41e1904681870a9c06182a0a08f01541958dab1bda411c2c2858b001e36643f0cf81114a211c45185db04b23dec3f0504780aa0cac6d5800f1b32411c739847309f6417628e90539156412e4538bf1133139ce1c58fce976f00cc7398bb7047a18e2823c38b075e3d227bbc6b10ca52cc62ed8b309ce73ddc0194d9b8bee3c6a530c5ab2052182a02ac05520aa29842c58f6494c3414c7fa80550d3a0c94668840d208e0c8c17b86970da619cc82a858b14c23e5c4d0904b1e1929862c5905d0c9a115c2398e7317e63ce4530881d12121c4413b8d9aa05740247b64b9b80622e6a7e2c46d13421262739c5852052415c2d58e730b6211ec7e2802f2055417643b88b917b62142501ca03117d416e23689a11e261ce482cc02f1ec1415e8148d3d1509415682980550d9a30ac4f88696a0a722a402a858b0b0a41464369045a09a4114425504f86061d02826ccbb108d412e0b587f28fc31f8430a5049854e0a8415e8082a08f19442808c5315b541163a0880f205f1d8451e4c25850a40ba60acc2511a9280e7d98a031829410e27f80ef08f613ea530cba314c221ba820ce2d09f940fe027800e92b711cc4ad4f4798a23d1a796cf2d117931466288886a04b40943524a6194c221c269ec3f31a7940f676887f09a770fcc69d4dbf8a5221a23f8c5ad1b7e1fc216ac4fd0a02151439c412985aa0b3c09480daa0772f6c4265039911a297441948b590e621345ed88b483bf0b54168823103bd40de06f802499f3151c01781911a6e192467c84fd081a1ce42fb88aea06b00cc07190339fda0092817c2c30506003a4e0c869066635ba35dc6db0d8907d604a88cc82db1aec27d405580aa07d4326846d065640bc017802d206616ac305902f005a3eec0fa864d08da0cac81985b11aba11ec007816d03ae3fd41cb83c70d3a0bdc23980550716151c27f858d164a358406881cb057227044398891106e09dc19982cd12021d843b649c18c422702819cfbb1fea07d4817864900aa3bac016802f0322151c763503184b2211a817c1f508da0e5c0118021065611ec3268fbb1fea40bc2d585b1205639ca817cfbb03ea11b41958ff508f60e5c01080ef09fe14741e383c30d3a11cc22b8153164a229c81780830536368a817c65f0ff21fdc4e4888b095a022c0638fa917e63b0e13b87aa83eb3eec7fa80550d2e1b647dd8ff503ea314c19583c30466016c34b802f0e720fb434e82f719a2151c76185a30d5e216c329826d1262229a80ec09311993ca622c8277158d07d680e8fbb1fea01540c883c3078e0ebc0fa869d072a08cc34b8fbd05ee334402d8f61022a) (ReplayFast.packedGroup 6 0x65e0cb86e2a1373b042e1869ca13313cc17950978b860fb4229850b083d42561f68453083d424e668869ca12318b41e8508f9b2a0a04846c2ef05da0394843508b889a157a3f7c56d0fdd4226296852f1196372c475508783d6009272dc1eb1882316e472800e8f371fe44b38dca832f147421588470cbe1fdc46e81971e7211cc3cd87d7947a21b23cdc5c30f0607ac18f88e51b6e003c2b78287169237ec67682f3027a00ca3c1c8f51dc9065e32f87f7128622a443e87f9129a259c0cb863f1b8214b429786870d16120c24288cb041e102472d41978ffe243c3fc896710fa163c30785290a5a14bc343868b041e1e6c2f9802b0e1e232c3eb87830b82065c2048c5a92b30fb420f44a3842637ba215c9591145065e0028197073e15fa1b8c42b09460dc41cf50859a0a134459550838bd621ba840c0771a0941fe46a8866a0fb2354438507b89a2230a83cc5650af5230e23688c2a0ef13041db84baa00711b403f900295af038c27e476d8eda207416786a703ae2b5a182c30504e20b3a573c85d15ce20f283ac5a105e53a4e35486a50bc23a4a839c079058d41c619e88bca0df3a944fd506d9bca21927dacfb5120523be4778f929cab151472a506b85de13b469b5001928625cc60f9000a0cf0a1c17a824f20c703ac0194db7851236da82ec5ad20ab202c305505387ea0e242d5844114c1412e6cc81f302ee0fcc2d6824b0c1540ae4ec86a6a0073a9424e43bf850203b41df89029fb30e8c1c44fcb8fce126a7a4c47909fa13ec07283e900493c9e0768903197a0bbc2818ea50232103c28d4e7388da3a9424e8d6709292346468800e9c5f194417a4ced8bf633b26fdc3f30bf216aa18ac3150d1536b665e8ea491df0fbc007451787de00ca274c0231c5d0efe281840f1b2a0ebe4bf82f3048a07da0d9c84f11763c9c431419188f2021e01980eb0a05015627481911fb206cc4778fd9036613a402a808708320e5c23c858b0b0a0cac281850d001636b41d780ef005e298481588aa875f0154043841903663f642c5832b11ea36b47e541b380aa0f0c1d7838b1e920154195808708320e5c23c84e91fb214340d983af078637ec73941b380aa0cac0438419072e11e42748fd90a0623d41df8dad075e064418f900b01d6400c2c68517088a00cc12e81b2a0070154195808708320e5c23c84e91fb2140c07588f5063e0efc1d781910b121a6430f90030fe1411e32b8f249fb301540438419072e11e42748e229fa70c3c4304fc98cae13027e3c10d0a053dee1998e149e8f0cdc66040c399a2030a778c843111a066c7aa4ddd9b2a0a048244b4f8336210202ac0551fa62d3c274808700aa064432a86cb0bb22f8469b85071d4a11b41c8858b1bba03b42798ef11f02397c7cb857103ce0bb417b8bf311523f243474ef181da3afe723800e80ab3afc1c880549d7f2d3c2748087075e3b7c778850703223afc4558f7b10363cec4d74ebf9d4a3afc0f588e49de316145a7491b97620a04109891a969f021c28384e9083206447e38b4f072201547ec8ea51e8e3bc25a7c391169d2ede2fb88c4969f3f1c0c884e91a6e192c3238087091a10641d78f4b1d4a124c2848055169e363c1e380ed01d63c5c0a980c7001e079c176821f114e05dc0c98bb69de3141c752900b09e6363c7784fc7810e141c0c88fc70722015475f8fd8a07b068c80f4fc787223f1a801c1e320053f1e7e3846d09d2021c2468419075e12dc3238ea5032201542c48d8f09e63f2e80590649f8f0e44043819100aa3afc4558f3920953e9628187cf197a0a247d04ebf9d4a07ac75f8f478c9e15bc7fc8cbc9d7f3a942d884f31bb913a67a3808709da13ac28e841903223f2c27485410a7e150c7e3858b1b5a00cc5308fa51d7e40ac79a4fa58fc2246447a4f3590a222cc43b8f9b122228f275fc84b03363cd2274cf47010e13a420c8ebf0caa3e9447a86cd0d320c7c82a800b001a0df45694fa59d7e151c2a28f471f96021c27584191f4a36b42c5803320521f827d2cebf010e3a940c884ed1f4a3f4e1c890549f4b32f43e782891f493afe7e58f47010e3afc47a8fd317360df42c58feb20c93afe7e58f47010e147420c8b9b1f8e36b42c58feb1d7d3f4e04384ed0322377402a4fcb8b0a3d1a48cc31f12313d1e7a3851d1f9615048294fcb9f8e39ca7d9c65f0ff2259c7b3899f10713d1e7d9837d010e13ac1c588c51a7640a42ec8f1f00663f1c2a3851d1e8e1a947e5881c9f8f0e447d9c0870322015420c839709da3a946eec7cf20c232f23e7c28703ce0bd2043c087001611e41bc837d0f9e3ecc6ee4fbf89a636827d9c69d0d2e14046298f9705c2357a78fc53f1e3d377604383791bba0df40b887cf0b161f827bcc2810ca53afe45589af103a206c48489671f663e043434ddd8b0a1f3e043837908f21f3c27d46ef9abe1bba50dca1b105534f6199886c928b251432f4a298d3a0e4c75f47cf810e1f3c2a08a28976f197c3fb88dd111620c442d80911bb91fc63f88ee894530e2c1c88fce9237365417647f19f8e0bb20d9c1e3036608923e7c08706f20df40b8905c85c710d4221863882e311e46298d3d205200ca043c0870f9e015448d8bb705ee05c427d906907b60c7c2c28fbe82e3246c04381710d2e1b342c5906482e301545db87cf123630b428082e305c2)) (q (ReplayFast.packedGroup 6 0x256633087f912ce1a7e40c8c308c730aa40b68055032e18e4367909711ea1a7a31cc2a90cc205b44008abd032e17dc52a895901ca18e456e8ee90a8a2e640cb8add1dd2151c2a285f70d72426c2d6864f05e92b76856834d1eed18e62fb86470c9233b427e82650a3a1ac4607863894ab065c2fb8b8715ba295472a8b999eea1b1252ac19715ba17dc5cc802107da3c9c6cd85af0c9a193c52a906a9733065c56e802501ca2e6469b8ee9069a42b25ccc6b909d642343278b989dd3065c69b8f7507e63e2c2814add8bee191c3258dfb0b563dd4207908c82db065c2fb88ef02da1b3c5228e550d861b142a38add09d6292256ecfb90065291600f85f70c8e3a1c10a8a4e82db065c47785f71882063419484e915ba05b472a86c30d8a151c4c4803282db17dc01186470c9205b46fd85ad1fda0fd45228ef300652b760cb84e911de0ca42fb8c41031a008c77481e515ba3a646dd8d37001e3eb449a4add8bee191c32486b11bf636ec27e88af006523be0cb85f703d616b42d783f31eea191c56e8d3685530aa44778b710b8e3d6a477c58911dd3bae00f900291df0aa472d88ef195f3d6c01248ef832e0aa402a8e5b0bee31044778caf1dd641cc3618e5521293bae236849d21023bac4d04caf8c8e32bc7ce5073832e17dc620805520e634e469b90958a8e13ac8118032a0e741ec0cb86b91e9e003c16387f49f3b191c32585ad04263ae2477cc410502423c6ca90f121320d2c1a688ef006533c632582a2855316240cb8cf1055216d47ce9072a113150438650738cc21fe44b38fc38d0e30c27cec5c50b8e2dc4140831b1cb237bc6c99073054d3bce2a386c88fdf11e43f742a98b120aa2736c8930e8221a2154c2a91cd9291632486bf148a13f2736c19719e2197c3fc89671ece30c2154c2a9032e17dc1408e6d0042007c072908f1cb234741a68fc303e63ed4775c3f5001d256602a85f71b36009432383ed12b23f0c31686c49cdb0aa402a9095004a065c2fb8c4103d60c648788c5a8553065c1548cf18d9e399a60fc09b001d0aa627481970bee162460f8cf11cda045c08c8f9d0b5a37bc16382a89cdb13a40cb8d9b0a363bac32383ed1cd933c62c484e9032e434c6788eeb00420b1c8524eeb8c5a162400b84e900aa065c2fb8d9b0a36191c326856f0ada0fb42d78a551a6e2cf45d48c2589ae0f4260fc589032e307c2748ef30bee3bac08b8119171e3e742d68def184a0a9a7cec64f0ade062c7b54eeb89d23bcc6cd832d0c9e15bc0c582a71cd301bc0074c1f832e162427490d3183e33c61408f6b09d217dc6cd851b0c8e114c58b8f9c983f162427490d30502065c2fb8f6b1b36146c323864d0ade0fb42d781f114aa34e474b8d3694ab1ae47348502948b22bc174834e855701ec6f54197832e22aa11ac50708da1a6c34b831d19a2106c20889a11a09065e0cb88a5114e3bac5f988a30cbe1fe43ff87f7121e250c52288e914aa307c678852f046a1bac3c2837105561eaa775c197211222942f088a70db2198c3fb894311aa21b487d90ef1dd543ee46c850d21f323cc34d50f79656126287ac47309fa41dc0278d5ea1e7389422a84370b5543c60f58db6a1df142c7608698a1db11b4875c4d1092937ae2368deaa1d30fb476050e792863a4a872c5cb0ee2097474385b1087a182a5bcc0e516f239620ddcdbb0042424c19282a1054e06ec0398109001e13fc2b785a102ed438e1f283e90751438602d8e9c9ccf399c6be50df8fda3b9a844d08911553a267448ea4a1bb07cc0bb5089832e229c45288a90bc2197c3fc87ff0fee259c3f289430d0e095c35386a50b7a0cfc8444111821e04441514b3f8c962cfc7ed50db90521d0441c50d9807a01b286bc4d11b4143562e28f26a1a7062c0b58167214d422e869869a8f1f1bfc475870b0f1e052c84550d38c4a1a720cbc197115543465b890aca19f07c46db50cd850e0bca865c24505dd432613887e8a18f085432388f0a18b016c52b50c383c60bb24fcc50713f2373c34b89971616042c7898d04a1832dc42fd8bc2832f16240cb50bf94ee0a24329502797e2409a85ec8f509d613b485d469f9d821a7a85dc31f03d6402c32782f2a1730be41ae50b781a229ea77dcbbd08da3bec00785c716e20fd47528cc6a16b2e8c42950b3857220da092c1250ab1428e2e390a2a16311b424a50af8632062414082a0a15b15bc6fd90ad00653bce006856d1de542b62fd862ea157060c0f48224a15315b41fa87ec9e4f0fb46cc4e5185123c9c7288032a14f39641f685b0a14b00946ca81170551399673280249cb30a0472c8024a1470c6413181eb0312089277dcbbd001e15b477d50a188e603b41448f2712de0bd484fc543213707c40194bbd8ade0a1c5de4de585123c9a0cbc197114d37363af8a3c832f10ac0cb8dcd0b6a170c2e38b7111523d6c6f2885a9b9b10ac0cb8e5b1b9a141c849909b1ec93b9e7528ee69b9b373484ec85b0cc21fe44b389d111513f662b683f51fb13736215819700aa41ec32f88030dea1fdc4a187f912ce20c44548e5b191e21b484783311b9a1aa27adcea508da400c03f8f5a9cb717141f68453072a141420f4dcd8856065c28e86a70bb2396c6e68ea503d616b4327909905ee1a2c0d94e5b8a3a365414090991b9b373472d8ee6a1333a940f590990b5d) (ReplayFast.packedGroup 6 0x21b40078185037623646a5909305ee0fb427f85b101a2075c3104201832e320427c86010c06386c75f845710da00cc100869d21322362100c1fb0cbe200c37a87f90ed61d542c784d905ee1eac69e82cf10b632cc1688201125d3d7601c82289d7f11ec23c88f509de172c75f4e1b832e13e46408e1b131a13f427d86af01a2168c2cc86530d3a09b417b86610ff21dac4368f259a7a0b42729d0852161386e0cb84f90c06180464088f50b96386c73386af10da197c3fc876b04ee34f472983f511ca140c0eb90949ca700cc7e685a32135309683b8c25013e00ca70dcc8111ea07f4286858f09b2386c5b7865f05ee1fe440187550ed61bd40fd886d1a7a0b44167885b125f0a44498815d007203f4114c35d06be08a408f892e9c37320447a85cb1b3b1a54651c6610ff2200c3aa876b0dea21b469e8d9c984b3f6400744f9832e3204612864d0c92194423c847b19fe1b2c72984f91946236400781850375328e84983ed0b5513e6729865f0ff21dac198864d03f621b465188d90d2613e2651c69d0b5a0bdc65144f98cbe200c37a87f909f209c442d44f98ed6216c32682f906be24c40a4805b0236034427c8e1b0599394e32688f509de1fb2612c197190242940b68c25032e320432f88030dea1fe43b5875510da34f472984fd01a229ec42d4e5391ea14342e58e53218e3672729c6c30d961a541988d9d90b609c450682f9217205e416782511ca530967928c2509fa36ec46b84fb07da424c46c859d0b42037c071800f0066068c7ae4c259cce065c47a850b0d221a540c480551882422c01784551b3a1fbc0078285054e0a8403781c91849422e0c490df0d96191c7f6908b0065437e4c4834e9e4b399c32c8f251fb241dc59e85511c66003c142804f167613f4281859d11ea1a540c48988a14b11b428384fd14aa36ec27d80df07da2364457509b8a06391c7c74b818c022e0284cc59901be13fa740c4411d01425e0278adf0a06103c27e41318aca159c51088cd026212aa84ac0d105ad2e9e2b18ba6a1170fcc3f64fef8cb23fbc3635075873a0e6c737507385f224c2835c39d0736244a7f7c24d08e60aa44938e81006539be13b8e6e865b23c410a832c9ebb0a0c7ae4f519ea23b0a78ec3ed1e39294e83b8f4b1c5a0e8c5294fc79f0227fa590c9670fa21a2459085930bb60d1c4384a3f90ea221451f88929f7b196472b4f9d9eae1b2a78ac6cf13f13bee32c834f16793abe1a6800f1bcb11ec6f24df5826600ca6d6c40f0a0536064338b4f1789286e5a78a1a9a6f23d42e78d80995f3a642ff834b1df63cbc649c2890c3d317e1f988071f8e235a61dc3f321bd05b60b688a6948b170c5224b99848a3a9c2758dce95d71b3c2fb85c3148a1b0a403cb711bf51fc632c8b3c8c4b0bfc4b3876b068e0b3c2da8c92894f21fc446865f187621ba1dfc7f711ba1ffc48787f9033609dc40341f586621b220b6c197077e18940b68bf30fe22bac28e85890cbe1fe43ff87f7121e23744e488471116066c78a857f094e1fac256827904f607d2575c7f1032e0efc312816d17e6162432f87f90ffe1fdc423888b121e237478a819b148e15fc2ec84a70d921fac198827904f607d415a47f182da228a3c7cebb11ea173c18f8a4e8c4b150469b43bf973205b45f9860f032e1b3c1df851d0a823e74312865f0ff21ffc3fb880112ce243c4e48abd0b12228c454884710fa3f3c4458f1508b2372c2ab868b0d0e24ec202820f0f1d189614081970d621ae42a385450c4a0154316846d0ca62bac1c380330c3e107c2c48caf1b2a078c3f8461f89da36b21dfc1970d9e187c5cc816d17e6183c2c48f9d1f7a197c3fc87ff0fee20044b386f1121e272455e83bf1146211c454887d11163abc78a819b08b21a2c3438c5f1bea372c2dc878e877f11cc4858659167a0d2c01983a51d0a002448184e9077d3ef614085890c3e189402a846d0cbe41ec40082c70e5a1fd47de8fef2007016c6cd4fef9a0a1fcc15281871d493ef64858659014241da7cec1970d9e42727adc3a5217e3a12779c57f055a1fa26cdc88b146620c2636c893146620e2607cc6d11192e660cb8c0f173205b42c48d9b0a82197c3fb88dd13f22fcc7ce8ef31eb53e7632f87f711ba27e45f988f51ab63d6a6cdc589032e303c5cc89f90cbe1fdc46e816d17e6366c47a8d5b1a6e3d6e0fd89c1118e21f269bc4730cb2422483b8e551a6e17fc7f74f2788b24322779ca491da6422a774c02f006217f41a786c89b37366c324898c9b371b0c30c8a488faf1f5c42342a98a8205041544a3f88b228fa676ca3d108d31b65198832981f065c3678b998cbe1fe44b38f670b1230c2577c87510c6256617c827118d90aa632c907682db065c0b6862512b22dc40728c0f0bee171c2e182a915de3a645cc4c0f9a3a192c58b4b9999fe1b0c77285030c962e1c83a4aef82da2dc44ac80e5032e17dc2e3846d0a123b9c46b85010a8e3cbc1fa803315bb0d2c5de800e94ab3ef4477495982da170c154895891df11b427e8f61093905b60b68a5513f223ba52ac1970d9e23be15488ef12b316244ac48ef82da11b40cb88ef1d4a3b9479781710a8e42b4007416d8b1205b2522ca4514a905c62b683f502e118e632680ed15de36da0b6c2a9032e05b431c8a5591ea292231cc2a90cc21fe44b386390d3d))) (q (q (ReplayFast.packedGroup 6 0x9dc3228767120228f43404c37819a1b445f08655124200f457e84c90cf60cc42ec89d5186e0aec5f98f67101e20243b089091382360422c87e904ee291c41f4c37819a00f457e84c913aa2fcc7b381fb17e3203c51ac711202e21f2066c0cd115221b481382bb057a2fc2066c0cd1151280e61b881c819b033436b803d0cf6195c4368adf1155033651a8a03019a409c2398657057a13f461ac4c9192e12ea5f8cbf10e82203c40a87610dea323c51e8824946b28d45014bef8e22343251acbef1eca0afc51a4bef857a28d25f1d02f10c92d0e22c8ba317c6206a501ca03007a2d0a501ca0311512fb65f78ba29407033401e8a03208a19fa501c64909fa0344455886d05fe1d0461a8b2e8c4f01240848082819b033432b803d1ffa19fc81380cd0cae00f47fe867f08e612dc2748bed1d160aec6c68b3f074627c466986270c46105428d81171ed6355c6f7816b0b5a280c7b38809128639f27fec4c9019924361368643121a0a8a066c0cd146b21b47fe8a3511550336822886d019a0af415f8018819b2fb4274803d0cfe192471180cd0032005466983d508a218c41d481d5001a063a066c64b0c92191c2748e8b007a33c415081170a3610742078415125e140c7b0802f005a04cc6ae80cd0b62183431b81bf04c94116822886ca08309c4688502f9a2220ea813c86d00320afc64a4ffda05e219a708c8bf1ffa3842531c819101e1c4422c8a6297db00f4813896110da410400c82bd17d9411681788ab09aa28d2813c6830cf6195c813886d208322ac8178b59146b28d44498f3d1e533ca441c4a35866e2be43a08529102a28d4416502f910a221c8088878a04f13544368bed915222ac5f690118a522be2659c41d19653f3e5b8851b1967105431e41a590d221e462a882c807b00f42c581a494a7315441841a5996600f40d28a530d9a32d45f08af7049a0d3c09e8fcf1fc71b3457b86970b3213fa7e7c03d196606943668a53196a14345b782f710da22945edcbdb108d19de33b83d080af015c7e04f539ea622027e0c00b08f60aa42814f8f9cce32d2792c50b11ea33441108698834b00f42c581a51ec93256436885b115621f464a8830834b00f42c5803d19660694792865708e641dc264892f096e0dfc21c83f90042142c820484b917231344254f2790fe316444641a5807a32cc76981a51e4b21b4782c84711563ce45ff4ed38da6356c47a8ed49adf3b4c34d49119de224446b747b38f6635da761c91111fd12962528ee09d7f3f8c43a4e7da04e22aa70dc3a507460fe44974e17849206a26d9c8a50bc222aa3b8cb0d03ca1dc46d94dcd90ea221445f883910c63ff462a4d61883a175a3acc887112a1d6441d4cb58caa35845f04c25989a176c459484b915a212c65a907c84d7029402c41a588e600f432b84c9096e0e8c1d28b3f20ee411c2a88653125e30940d287e70b4616a41a8824f04d6367610c821b054d35863618f571c2d352e826886c996722a401e858b10da294c8224ca390963d446e64bf197e2303e407874097e340bc4284bed908620b46478b3d931e28f256fcf3915f129565f888aa94a7161401e4a2f88da141c4c6492f89f639f428144ef91ea13bc2e58e468c4336ec7c784fc89f30ccc62a403d807a229a253c6591eae2cf2240cbed101d0fbe13b82ff068e0ccc78243cd9092158c42088431e4e20f21b5c86710a628bc41442a9887a0fe20faca3d109506ee51e8848823f2234480883282030544419403d837600f422b865f0ff22fcc761886c807b05b40dd803d1e1e065c08f84fd09f610f40808a5506d5040632c8100823f05b40dd803d1e1e32040cb85070a1614340fa8e8107dd040683b8e2d009e008474283a307f100f60b6858d037632040cb803d023e040432f87f90ffe1fdc40087d1121e237439682a906d721b45f9888b1f8221f2154c4fb20222fcc52a90b11a0a435c017802d079a016c607822b05521a7417b829f053635840e5819311d20ccc673883485530f6c2da84110b260fe41b28eb50bda39ba115c869146620a208fc03d02da163464088f50646062428381bb032e047c0facfcf0cbe1fe45f9886d094e3d4413b865f0fee23743ff890f0ff234f43d5836b202e21e427c81f4823f23d432c870d167a0aa434890de807b05b40dd8bf31902065c01e901109fa034472981fb020208ac43682f9023d08ae43686610ff21dac0fd8f24820313f432c9077055238b487a8b2d0d3900f60dd816d1902065c28381010d224224364833103f600f443641f5958621e201ec65f10061bd43fb88dd1f9e2fcc08f90b904560be401e41019902143428588f50a0e05b40dd8197020200c4016822707de3f3c5f981fb10da047c65182f90d2a07d401e411f90aa231c42b403d8cc2200c37a835f0ffe243c3fc876b0fee2fcc49888a321923d4416782d1090200f40ee811f10f2233454d43ef8cb241dc52984cb15be0282080cc810376065c1f780330552141c436850b0066047447a84d919460bdc34a86c9027a140c1fc836510b6198440186f506620d7c0fd87f90ed61fdc5f989310202129c86482cf05a200f40ee8bdf01b5129e5f984a689f30e7454d42a98cb20aa459e43ef990223d40cb802f069e36743644201805e002c1f780ef0a0506ee0b6858d1902386c326865108f211b423d8ebf0402) (ReplayFast.packedGroup 6 0x141c8584b5386f2358a59dc2231b092b1e47586ff1196067436f4ab784e2337c5574a43956e0e3a51ac4490aad17962958cee833b17940ce857c8ee30cfc68d44ef8bde06847aa432b80ae229a066c819101e02c60fd871080af00f42778057016211cc32b84c9097619fc4978d8d1c4a0cac1ec40b1807a033427780b100ae11cc32b84c9097612dc33f8679125e0e8c712832b189202e41608c97038a070427e88f50d2a1a448558225001e16a40288b3a80af02c427780cd007a015c7338771057a13544e1867f11ea1a54348864b19e20a840378213030e316a3b8c77109de229406188691e8a20a42f0852916a62a3a061c88b0bc228d202bc057019a02c4277803d1486030c7b24a4380ae32523b8c0571155030e15f84d50cfe191c00a8b591386142c28688f50d2a1a4487290ab21e61dc41ec832b0b6102c602b803d148602c43a382bf057a3d92058c03d09de290c06182bd0162270e26a867f0c9213ec71289c28eb33d4440d40c389de015c26c81fb158e030c02b84d909de1d645634b258ec207ec42a8d811456284c0458e20958f07ec44a888710ee22cc62888b9198221942b182f91612432432285270a561e4c3b9876f19ea2f341684a438162290c23984fd08e6195c61a4a4380ae2fcc2778ae1189a2b1c4348f4510e220a4437852916a6290a526ca4d10592b8644a88771076314413b8cc31459030e4348f451ff902c606680c300ae00f447a869501622b8415e874710da0af426a867f0c960a840c48f0495c302c42778057007a2b844368b25189a3d1c61f88d510461bd441886571db22bac4234c3f989a23544108abd103a1d8440d8bf3110220d4456815104ee30fc6998559055e342429688ce964b195c45c8f3515d713244a54ae1915621b46268ac7911628d646a8821157a14a4501c5591223054441848fb84e20cdc46a8a0303491f1e19b8f528edb225441d8f7b10c902c62778057007a02c47b282bf0e8e22ac4368759989a2fcc0fd88d5146a2072058c0cd0a16015c2778bf30162195c23987590976386c25b475980ae13bc5f984c90161030e06180cd007a2634324867b0d2e1a6c111847908e613bc59685d5123a106c20b9043005e0ea459282bd0576362a061c0cd0a16015c01e87590eda0af44ed8f250d06192c061476d96b23d923acc0cd11ea142c2778057007a1d647928cd10eda1f1c436887d17e63d1c6518c251222116479a88d5103a1e5c388848504da43823b6c2bb1e7e192c33d475997e6015c277803d0f8e02c60fd80b118023d1c0d284590f561fa440d87931ed2121441d806710c913be02b80cd007a23ec1e4c5c30da61a646e788f5042a23944b0821b16fa0ea431a85fb043e3fd41e48b5909aa069c33c868307aa191c324864b017203042d8817709e63f721e4c6d31b9e170c34c88f5042a23947fa8ed303f6258410d8b7d075218d42fd863d043e0bdc286808901623d1c27786470b6213cc00c864b0c92191c31a85d90c7a23941e4867107aa06e40bb800f1d5a01640458ccf0eb2397443247598eb22b843b643c98d060f240ea44ef8cf619e416083c9039e06a4277856f1eb123ee0668ed30da6015c47d896117e607ec4f6886710d221dc294833d161127b65ac801891f703343698961019a3b4c0fd8057007a02c47a38ed30da623ec00c879f8f3e300247dc6d30d2e263434d89970b9a192423c810b0cf60e5c27f8a7513da10e421881c507a51e7e5f9850d11ea265c13186990c6a0bdc2ec88fb10ae209c43284590a521e7a47dc7590d4e20743ab871105261164033882c816321a47a28877105214a45634057819a1b3402b8f8f019a00f432a86cd0cf2015c2648af717c209341988aeb0c020d3c09e8fe30a16143422a8b6f05ee13540fd80b1034a219c47d8852816307ec0d28ccf11f602c441348fb91f620c20d2c1a510ad333e43c885510563216653898f1bb52bae06686cd196a015e0668ed315d62c7c01e86550d9a19e457b8be1049a0cc41a7813d00ae115c26a81fb17e62d54433886910a638544144b55999e2b4c5298e4e95a72d5443c40579caa2bac4c685030a16143402b83f9132e00341c38ad3149d2cf641d8cc110a22cf464244f9910a13e44315011910e219445f8877208220ea539ca73121928c62328a30856f15dc15b48fb80ce23ea7fec86f0a5224da562c19b158a291a52fc2bf0d0502c622c8151012228b43af8765129a1cb438b8a67016212bc1c5801114bd2f36627835d00c2036c12a8bcc9cfb40a46ae85b0894b09c440c85e915da203c29384a49bdf0afc33d4ca9905a404441d4c0190f2221c42a882b066e32a460089a6991f2eec2af49a99352206261bc11b026e0552471c98f14590fbe1a388090ed20bfc19983ef059e00e44714a2d84ee28b24e1c32b079e0dfc21c83a88d030e6422383ce89f321d417c84f910720afc7ef40cd91521a044e180cd05764142066c0cd0caa00f433f84d51ece205437a886d1bc620c2541cde31059298e40a86f51bc5270e43e8a830d02270c15f90509387270c066803d14c52a0e436885b208220c2531c6551505270e0668655007a21f4531864110b634444e1883094c700f4066865510fa07ec40c880f0e22116442b89c314c51a0606686d117c2195401e8afd09920cc44ea8bf3186e21d4442889308b2)) (q (ReplayFast.packedGroup 6 0x2af42f28a5e95bf3dd456e8033152f2a5c14480ed1a392b760758f77155d297e4e58bf307c21c44014852704e6297a557c02d0a8e2a847574aa989aa37ca550c3f503212a5e30181f115ba15b4541c3f50b6529ce2a28d3907e618044928f8b1f26140c2748d6105d216ba52fc4ab0b22233252ec8ab1e7236cc55089d087c322944518b8d07c22e9a524c4e91ac11a0632e80b10d02248e3698d371afd1db61f985f913522494007468190b622a4445876d124622ac22c8f3913d62744418880f10261e5c4e58abd14ce12ac2ab838b0b0a135434049ed8d521a9419885d917791db6491876c935315b46e349238cba02c43aec6551c4e1b4472a8e970eb923ee63988d28f8f00b407584fd0a06103c5c384e90a360bcc08b8e510f8e0fe400681f68f8f0fd40f9800e8edb21e444288871552274a3aec6d11c4e32b45f04759812a4072312c64913b907460ea81d1047a06a20efc151145a1d746a840b18162229a066c6cf1ab623d46b78a488187135441840b190da02c402b81df019a189445280c31e09189642d86250d9a399c5f9462580ae151c2a2851d0c4a222a31fc5670aca0bfc345880f10261e5c4e58abd14ce295c61e8557006e33dc003462590fa22a43128227006518962b3863f05fe1a2c40788130f2e272c55e8a57187a12ac2f280371199033602b851d019a216c76988a915f222aa066c0570eda216c368865514b219042b08bf31152211c69e85f7147a18943af40b190da02c40ef887d019a3c12058c1df00ae21f405880cd0a3a1d64061c139018622aa3acc8b90eb23a4a2e9cadf1151033605880570a3a19542a28547019a1b3444587c716b637c42e9485f8f5e20c22e9c45919461ebc4128033044e174a3e3c45910be00cc11385d3107a1ebc5ac88268f5f297453c8a2c819b195405880cc8f3f25344b38a730f551d2622c8741101e204c3cb89cb0e222af45338a57113e09fc13e8c0d0ab21b7c0a8871900d5033606688a88ba7096451e87630eca1d84378890f0e2e1ddc49d843f8f5e28542e940cd887e328c06684819976210a21fc0cd10ae39b44c1881509aa1bd454140cd88b209dc3f488090e8102c602b851d019a10fc769886510ae42d422c80b0887f147421f8139090222fc5ff884e890330d413b8c7508b21c4440e86a9115510fe21f88931e5222fa21fcca918ea116451340cd80ae147432a85450a8e03347698857006610fc19881fb1611033602b80cd00ae1b4432a8a590a3a2bf42c284811126213c41c84591a0228f2240c5450a8e1b4432a8a59090210fc019448192460d3c11f84810b6a18d2240c347101e12043b084591381033672280cd10c5077e0ef88a68bd323744e48a191aee12ac0cf88cc894b2e646a743c981c6046a195c58714bd02c6058881c83bf0cac0ef83c8840f178441a41df90da077c14680190272081a1f7caaf1161081e1468c9483bf21f41f781df111621b454b8f7b1061077e43e851d10da159c2b285630c8213642528e6d05f2203c40488150eae1d843b486f5153238245098333040e053c3a481de894b22a431f828d103217a4407879713960dcc25543ef90fa151c2a2851d0eda21b432a8033087e22a4445828d05fe0cc42b385650c8218fc2b08bf3101612942da80691352203463c840507dd1db636886550ac22fcc2fb8dcf0b863f9c36244f994ba20ea21fc6d10bfe1b121e4c86d06560f243cf828d09f200643b6813989aa00542c5843f0aaa050c09c8b568edb0a343b687c70bc223ea27cc3c917e227b417c8655051a13e454bc6cd114a2d64526c2f917b513e627c8fdf09aa2ce24f6c32b07921e7c28e828d13da09c41998b0893db0ccc0d2479f8a3a0a34440879f110e0cdc5d18c01103a208c37a8b248f3f2fc44428ccf0d9a2d645f28840879321b419589ed17e214741468a9700320f243cf86d316b11e7e4498b43117d0f26138828d1c2200643698c350b0e0f243cf8ae10d36273c17b881d10461c4437a845914992a5e1958bf113da2bf436885470a8a195454b865504e20be45aa8033105a353c1988c4696ab1164138828d06662d5254bc271107200cc17c8c470bfe2a5a4f6cbf1110a3d4c66786d3051a27b27a9cafd199d37be36985871bdd2bf62c284d515f9333e1468333199d3d4620b845497e32fc44364c7595f222525f8c27117e23d9a3a4cf510dc9077e39a874918ea077a7a8c061052538f61eb8e3d07b104c631f813093cf11b44f34f4f802a404a7a3c6a11ed13b5e0748ed69d6300247584f2f8b9642ea727c56d1c9d388615c8e209e17116c272404584ea0112612c60f1849332e59d8cca9c33196470c43ef84ee0fba4f3c9e709292de65bc80249ca303b47284ee98c8e3fa276bcb8120693ac675880f49d57435c42d49cd873a2732729c5071ca50ebe14083ae9d3b008c74e4cb9850232e20cec5670339317e2a28c5e9cff1b3c77448d19f16234248dc023123539d6249905a9cbb05147d64e578cae3ec2727c64d200938862358f0a9c37150473f4e0984de28aa022c45f00892cfe3288b3e855714241554d85803e430256ec60315b9360679789029ac711e47ec4d1b9e9e36ea684c2831dad269632c89a49997088c6654cdf88e23aaa661c46b1cad131e25084c698b711c47044c3f88da39d25dac56f176930d61648f46979b) (q (ReplayFast.packedGroup 6 0x64643e8bf3032210b645581d18a523a4a0c8c2bb08b21b5c40e881b13961e7c5ac8a86827302bc32e80b10d020a0418e819114ee15c41c1813903a203ac07290490946062c5a2802304420cc434c887d06aa00c422a84350fe6016c52b8793128624ac21688b911663e6c428442d8a5210b221acd8d0cea19cc1eb4139815e06442b8865d01621a0418e828105763cfc151818911ea0ebc7a481390c4d064632e80b10d020c740578281032211ec0768db70ca60ebc65c82130d3219b415041918cba02c4340831d015e0a040c8887d03a2039482484a303162d1411083311bda1a6427882810ca619b43f9805b086a295c2948f370f2622cc428892b1f3510d652b8793128622ac216cc4d0d55074614083af05e6008c00f84a31bb9064632e80b1063a0a0415d8f3f0546062447a8bff075e37b420d841101d6189c20b819109f62eb4007419189ea270a057c65d01621a0427f81910eba02ba0c8c2810ade07cc6398f190bf200cc07582f321aa3652057c6810cba02c414081910c8e2b8405d8b9b09fe1974058868105023b4c0c88647015e2b8430781d11d5a02ec076835500663ed465e82ef086a2cec13285850c6d074605d851d01da1934140811d100e2dcc64e82f71b2a016c1fe842d1a0102ee076864d0c7232ec28140af83221934323868109fe1974058828121462b8407680af173607c428183ed1cb102be32e80b10d020a0427f8ed30322191c57080ed0576161c33f856d0c9a183c0578ead06aa00cc7da908f1bca0bbc4f88b3b07fa113c28e8ba905ee18dc68084f903a23c3405d805b14ae10b43c989c9012a30f227cc1bf07a502be32e80b10d020a0427f8ed30322191c57080ed0576161c851864d0c1e00bc08e880719522c8c79f81d11b2e016c17b801107fa0fb4281851d085a221c569882b067a25cc39580ae885b116454788f714ae10b43c9894d13921ee427c85f30e161e342268d5283231a0427f8ed30cba02c41408c731a760644005847b01da333c5488653005e201c59180731a6e19b45bc866f21e225fc1328fcf1cb934de1408c73199e00bc23d80ed100e2c8c039805b1b2e0a840118d3691ef116447b4d3b8cba02c434084ff18e60a0476982bb2146064423d80ed199e00bc4038ca916463cfc02d81151a6f0bdc78d85d9151e34064438885154a274a547ca570f261e5c4a1880f151d333e076835500663ed41778b3b1bf532a6076847b050200bc4038b23053e36dc5b98ca8964703b423d805917563942403c06f013201620c8c65d01621a0427f8c7305023b4c570800f0c920fd44038b23005e11646288191110a2dcc4e98ca385ee2a92639c5fb03e23c62591c3f50d0213fc769865d01620a04403802f18a6064428e8b7305ee365478e84190bb21fbc1cc84ab0f42272c4b3881d151f1a2c547480780660d544038021211d2b864d4800e89ff1974058868109fe19545918ae0973b297c0194b238d9a399a27fc65d01621a0414084ff0c8e19342b6856f0c4a1b5c007887d01da2d6c6f88a9116462de431c897f17362dcc1aa4b7981da0a046ca829b07da01645d58502964711643268f0d1b2e016c1f68a570a061e4c28e894313923a4c27c4a918946062c10f8db68c4b0c7431290f1001d189647a8ded0b922de227fc65d01621a041408c73001207cc65186d709fe412c0bb8625034e09241258a908c4b197405882811e7e0aec18c831b16762c8c4788b9d09aa189477244ff8cba02c43408c73194607cc0c2818721a639642da8d61082224942ec8b9d09fe03ac68f8b4905ee22a43448809128629044554ca383e60024140831d168a342417980e511b241247f990d298e719740588681050231cc6678d0105420a9c15e862705e625fc0f581f106aa328c017800f1cba182c0398f1d004934066ca831907da328c007847b01da247c2818d3b14c1333e32e80b10502333c0c584a30442087c7f982ec999f1974058828105760624651800f08f603b448f90a7195234ec2aa8a6116e632ee1f68d94923f175c6b0891e995303b423d82811dca379428182db07da399205dc06f01760162651c3f508f231d42eb8d61083636ec6298bad975a155263ac47907ea415c82990291fd6388a639c281063a399c63982a10cda194c4d48f8698e70a04639818b04423fcc5b64c73831223d46f685c91f162de2630c5471d5d1f0e2ed87c2980311645384bff9b2a009407283ae97e31e7c40d4a69917e22e445988511f5630943e1cf9b0f8629a23eec273000d17d622c826f14321fa4149870f0aca159c63044278aae109c3ee85f497cb32f40fb4bdb861a2eea5ccc33904aa0d82547c8bf1e7a2a3a5aac39b20f12d0e5378826950f381c04888389403151c3f1c34d0d8d1a361378a0082cb05940d4468190b61a04346887d11563ce46d98a87111611643f149c38b16005415f84d51c7a270a592c33d1e8d1f8e3b089cb09560e741cd879584de0cf4561468d8d1a1a0432e80b10d9a29742da90fb17e6228c43e888b10b622942ed8795108e29a479087e28f2b1b345ac88311c2a1e54198851d17c1297687786968d1b216c340868d14ba22a2346c68d1151297e1a68adc8d1b1954340865d0162136443e888b114a11641878ae1171a228c4698af5101e297c3464ae194e62b7a52fc8a51146417c40888130faa) (ReplayFast.packedGroup 6 0x1ec038867d0182277433c8ce508da2fc432985d100aa125428284ed08aa0f445d4800d05160bc417b83ae97e336e42e880551ce60f44011845497cb19e4236823317ca126a14cc65508da2fc45fe8c010ca6133c33c867d0ba2015477f82990935306e1878290980309345f88bfd0caa1b1c2a085f91b7211b400b85d1099e104c02a83d117c612525fec46d0a0e08d434d8ccd1ae612725f8c65514ee2c645f885f9899e17e216ac46d05aa34125f8c2c1099e19f25f2c5d100a925b62a2896c94eb11e41fa8e3091ef2f1443842018a0613ec086820089d303ac1a68547005a00bc6308ba708f20a0427e8a7509d223da088c11102a52f8e20a845497af1d8450b4bad805a003c1448ba6954b2a943524ba797ca0bd25c3c85b170b222c6ed883096f322544328ddb1075171e0f585c70b592ae60768ab9120529d65c38a7516a300845c24b4783ce0bca55ccdad15712cf65fe88509673028c0ab8146966309bc42d4af588720f3a575c28720ce0bb417a821b19f12b865918db71cbd2b761378bd681770cf4137819b01752a865a886a895230f8471784fc949319246c784fc9247085c3ae82f287c3240c0f681e307c120fe1378d0e8c7302bc0758de51eee003a057c02d005e2a8202bc0af08e6195c05c854100ae13247a584bb074a0e8c70786cd0da213e4019834b152e379400782871cee0bdc05084f5075f3e041d788a489f300bc485834d15ba3c3a25ac021003e175a1bec84f03363cc205dc5e1089d02e605c80570a3a13e405780bb1da60df425a453f94fa273a25ac585152214fc25a8b3d10ed14fe45f84b5939e208455e881b12ce29bc86d437d89f202ec05786570b0e2baa05dc0af0172015c28e84f9151202ec09c8f5f1f2200647258d19107d04e62c38a68817740446e68a49139d02e627c8585015e132432b8473124619fc05c82811b1a0af4329837d074a0e8c05d88b3217e22a42b8851d0a8600cc0b5813905ee2bd44554139850241240728b22817711cc14086530f22003c07680bb0a8612d4019805905362c8a05cc4f9015e132432b85850cfe248c31c82c10a7e22a445580b90a3a2b844e740b98992195c2c2867f124611cc71184bb096e02e41d283a31892114c1fc81389647432c179453f815e132432b84f90b0a19fc31c82c1124611cc3c88b310a3a14fc2a18b39001e22ac59188a8967315b41fa8f1f0bf63482598c4731c4612ec6b18c1e951f18f4319824104c91e7e28689968c7313e40578639110e195c2c384c9129629a44b086d30f3e22fa31cc639015e195c27c85870992252c53489610da62a3a31cc0af0cae13e42c384c9129611cc534879112c21b4c45486390a3a14fc2a186ab1647428414480ed00660cc412282f319461aa2355c00f01422d1a31cc6ab001e240c5c3847309761aac007809f21420a2431c8ccf048a36da57ac9d70d152b8640d89671c511e461438ca4889b1e44226479f8f3e2192547c8b30a3a273c4108abd151e206a55fc19302f2073a459c473096e12ec35583a511652a3e4b3855902a2209c4e8883888270f5c1ea841308a913e64558a8f09f2015c28e8abe83eb07d44384abfa04a2ad640e87d78ec21f5a548c2bd0e8d2a3e27c80af0cae13244c18a8789ea325253fc08b1d2129a615f874694933fdc40d49c393462e8a48fca1710a923de0fb82f09167325c3e3c5031c7213f23cfc26f17c513e627c80af0cae11cc85f84c909f202bc32b84730f3e1f1c28e8543014212f41cc87e1915626bc40e8909189a2fcc2bd47c788e612ec3558c970142140c27e802f1c710df61ea837d1c251e7e27c906509ea02ba395c33d157d1aae23984b709760dfc64b850289f302bc32b847309f20a042a886531352189400790a101da02ec4b785430066347c0f88db71b2a0c641f6891f0b5d13e605784f90d0a1aac2b6856f001e22ac3958639170e240a395c0ed12de14742a1878d00660bdc86746ab89f21a1405786570e561aac00784731c051cae144872a8d5713e43428c750b6a29246dd88ab0a3a1aaa340c6570d011cae23990a101da25bc3cf85430e5600ca3cfc0ed12de11cc48187c7170e29246c880328f1b2a94749475d84460cba395c1f1101636dc111891e8d571a1c873880889f302bc454865708e6146c27c851b0c9e1aac07684ff12de0bcc84f86388d5715bc347c56d001d1a0626485f98b1619e228dd0fb14b913fe34a8ec107da36aa27cc4f10ca513d615f84cd0cae2ce2278c473050e0a2400783f509e223643488cc689e305c485e8ab4889f29fc35341919836239a09cc4fb0a06039428d40af911621f409c865d01621d7434081391da602bc0c882bd11563ce4600883083a319543688a58832311645f988ab115229545f88a4082730744057865d01621a0409c81910fc10ebe42388a91662228a0e8c68110fa0ebc0e88d08875f1a0415d80af0cba02c414081d11e7e0a8c0c48bff075e00840758f170c4e054c5ab41d189b219740588681015e04e432a819105ee074221ac90307c33d2400741d188b23e0445288a911461a3c57a8983102213543ea8831174e0f842148a7083230a0418e86cd0d321a6c59688f51e4a085c6db9048827302bc340819102721a0432e80b1063a34240579064827302bc340813903233e040c888a90d0e20244a181d114d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134400487c28463017411888a694bb0d340758cbc846308c428388a90462141c7e3423188da08d427e80e509f6240c02e8ca91f6e41a43cc81e7050e297458386470462300480f4231846222a252ec46d09f6240c27e80e519523edc39c82871f7a108483481e714ba3b04176866106621ffc3fb890f11ba222c45188a516622b0c2ed8b54846b017411a88a6999b424c59685d515b632ea662c3b1039d32766ca8c1a95df0a0430f42d589da3a943e78926846b0b5435a8f8d0a0e08d434b869b193a088c2ea42d585aa141c7c643bf8cbe1fe44b3868711510b5616a8aef077e0a148408077072a3c4c0718025190232ee8498cd11d350efe16a854115de151c65d83911cea3c4c0078d5f05060a9c5f981850cc621b444583bf108d32fe0ba8652997711b457785411a0a435c6524cb586fe2ea25ffc4050aad2e9643a90c910c52bbe16a8aef19be15045c2c66310b61fdc46e8b219a7a2e12557c967155d2bbe16a854715de3c4c5d28d5f165a1a747a04aef85aa11b46828ca91342045459683db0d3a3e045f9865f0ff22c845774baf8b1a362a52ec021072a32a216ac5470a8a00cc2a3854506960b541408a5d1b2a306c17681e317fd29762a0846d21ae0e546528d04892f01c4268849685ab017452e834b0db61b143258baf196a0b5465f4cb581ca00940f182ed0436093c600c193180132a623684951ace34125d7c02100460e5465f80ed1ce529765d7846d14ba37b434e86b11d820c7c1908395217e39ca5d7c34b0a8211b42e88b2d175e435c1408b45046a078c35880250ca63a54652c05b1947199c400872d1b352ebe1a585470a8a2ebc64e83f91d8236ac60d800e993b11b41ca84111ca614025d7c00b072239cc72989188b4f171c7734201988211b401883f30402003c2d78baf00ee35742d34c959b7613ec27e83ed01be2dc44574c938122322c6f04c8981d2140a182c60107e624941824bf788da2fda511c5070b96288a642c5af042218da63aca971d3131ce4478a2d1069319619d88ce98c33ebc6448a4a989328f451690b3109930ee1a78e3a940303b455c8fc10a0610c431b8211043636da180c86310ea0ccc50083010cc50b5616a80e5022a2c8c74c4c2b84c60754110863698370a1c01981ed1eea0bb2600c65f0ffe243c45288e911452f963fc880312ce1bd486d881910ea329c4314b63945a224a59cc9671ece22a2557c34710d9280653d8874937701dc3ed496d8d1622a2493c34b1926003a471c8a91f124082461c92f07f21f1c0108e2c907f053c1af47db85022ec418c821305e51f0e236800b051203b475780a512061a3e24780588b6f0d340758b3889f31da46d144b182a220a214dccc5082507d681887db10610306236849509361ff4038868e80bb030436688a903ea030436886cd0caa01742a084c509f212c414d88b2896319542368a970f220c14019428b861e20fa02ec1f501821b44366865508da01743c8828a860b11b4182405d899e017414dc8c31be608c67c483ae80bb11b485f84cf0f863bfc1c88f81114a2fcc451883111163e2442d8b31001e176c0a8809116c620340ac85b70536203c02e823106761d844e58711119a0acc23184b1119d1f0e7c08ad9114a228c3e18846860b151430083f31876140c2b68ff885170c1454b846d051600cc2b685450c0230ea3b4c153021e044c24c4305805e2aba145ca9718c2003c01980ed12d907d60fa8be5007a1954269867f057e030436886cd1186249a0facbe501821b44366865509b2238c2628995192e22cc83781fd1152163c32a81f515b23d9c4048815051628043b486f510da38ac199830f1df20c144dd814f02ba3d720facd4b03e9238e06086cd11c622a25fec46d20de3a9487b4be581821b44366865517ca2ff446184d310c637cc75f4bfd89a637cc8284bf180e2126a461c4d308da368403e82bd1d12134c15e88c300aa19fa5f2c0c10d9a14742a088e310ea20e44498151145a31943b248e390da20c4471888a86070c0c5164ad9899e260a471c8e31bc507d641a887103ea263c6f140c18caa17e40604a0183f6203c40a87570dea306c71549e790ea20e44318c85112527167bf828b83f6203c40a87570dea2b6471540c18caa03041458a971402271469c8032938b2a5c50089bd201a1b0a4dec6011ee90a2e1458ddf1856249e71a90511d7d1b0626982c08517249c06086550d820a2c6c689c5002d249e60c85411fde1c32360c6c70d8a34e42a3829d8c0600ca145c46d018219542a88c2b1bbe3d5c2678679007a151c360834f048a0a2c24a8499100a3e7a145cea50a0a13ac3fe84550b5e193c6dc83d1167608844de418d8fde420400740c18caa11b4060802f0062151472a8be10d86249c21b843d09f6140c752829d05ce0b741748653031a277414584d319c90a2e595828a93bb0aec857418d945e1744134822502d606342b88df1002e133c5ca429d8182151432a8e551969030632a80c11bbe182436186c50a8e3dd41a7429b8562263c77c40c19bbe030214cc83110da077c44540c18caa0304362834b18560a642698ce513ba2f940fd8e3500b63afc1878d0e85330d2c61586550ba2133c33c867d17ca162c4f382c105360a744c48ea48517133c5f240c18caa093412386c70a820a6426980c1199a2f32060c4d317ca) (ReplayFast.packedGroup 6 0xa0c2eb822304421bbc153849309f9234602e846d0a0e424c66890d711b2003c03f8283054e22d61518435830a0b1a154c16f01820e540da846d0a8215142a382a9050a01dc0198603086a337c5d5805909ee038c0128bc3086f088c1108a94886b3a9427587ed17850f2603b85072126334466f815507922362154c5470a8a00cc0da80c107220e540b782a90a8e151402e8603001e18bc14185d7044608846c984371d6d0aa62368e67001e1ac42a8416f80ba05bc0da86bb201d08763238b0683eb3b5c7f6906e82df07d40b781b500ba11b428384fd1b02337c02482a9046507d60da85450a8e00cc54b805d0a82087402e81f5036a15140b785470066180c54b8cdf09da1ff4323864f18b6229c04581fb086912463308cfb0fed10d636d86c50cc20cc446f41f5836a15140b7854700662a5c2a0805d0a0e337c10e41b983ea22920b7c1b5037205bc0f7c46d060a10d20b7c1b503de05bc52f805d201d0c1e81b906e83df06e423681ef060e196426180a109750c1e0f7816f00ba06d456f821c83df03041ca82ab004a01740b78391036a2b7c007856f0066229c7f685b51dd905be02e80c103720e541c881b508da141c51784fd03de03ac06f800f027600f401288d90ade1a7445781fb05ee086c10f86af0ca605bc1838b2b058a12640e684c3114a21b45c2903a860f00f4236850709a237ac75584bb00b60a6c4988015116907be23681b90a0e13f40608395036a01740f7801f01ca0aac5fe82a9898608765c288a683df009451180ee837301740da80c1072206e40f785470a8a3a64301800f0c5e16d477688a683df151456f41b980ba15040da80c10a8e151463a821d05520a74283846d053212641c881ef11b206e20f7c39109220f1416288a70066197c3fb88dd0ff21d540fd8155001e07bc2b785b309ee046c17b830702f227a45908d70860f0a4442d42a98a82030410e81b518ea0f0c119829980b60a6210ec507036a0e442a385450556236434b86b5037318bc00740c1836a017423680c1060e3a942828507043a41ec0dc800b050a01dc24d84c305521fb43f788d10c020802468c45507522eba3f7c189152a0bdc3f7865f10e622ec41b8a630d151fbe3fc87f712ce237434590db16c621d23f6cb3b1d350aa62368a97060a39420dcc21d036a11b40dc86591ac63f5a0dcc21d20f606d406083070a0e1414752805d08da1fb401e843508aa2344019811d12b2176415483cf091e06e2154c399114e197c3fc87ff0fee259c48788dd13920aa20dcc7ef07a62ebc00781890ade0a0c0f482a5037205da154c8a90af6190443682a91149256675285092152003c1d4856f0506061c0f483cf11e22842468c02d14ea0ea421b8bae8fdb141c0da86bb952e10ca347c4d117e10876183821d00ba141c807421d836a0304183821d0a0e10ca21ac02f07e638c2219c305173908760da85070a0a3a9402e846d006200b454b860308aa00f4219821d00162c1c323864b0cb21fb405283a909e61a3c1e7421d836a00c40168a97086600f4301805d08da29d477f800f098618bc1d48221043a2ebc0d182c5039910ce01e846d09a2126c1e783d900e202d453a8ab307510c1e06081b508da235c27e830721ae3bac8408a511a0a016c2199063053110ce0168a9701dd0c1e06081c4855320c44458c93060d03062a28547086a141422a80c1006641ec0da84eb1d4a15142a0860320461ff459d82210ada36e454a88d0818310d4060805d055210d427584ed1d4a10cc2a081b508da3a6430190230ffa16d4323864f0ada15bc0078bab00b2016c35d8331138a279a060c1b509a23a6430187fd0ade030221ac4330a8206d4236843521ae3bac8408d0513420fd41f68e25196a0094468c5470a8a06d402e8baf006610de00781e50ade0a0c81e44358a8210cc2368d0500b61254268805d03bd08ae3aa872d038f07ec0e3822b1b6a31b2219cc7503690aa62a081b500ba11b42838bcd1a0e134463a89a107da08d477588d9212508d602d81df846a21cc44881df106d08d632f88010e5a08ac4ac81c7904e28cc42b41b580ba229c1548235036a071c1ca8f8d1cea11b428384fd09f63dcc66642a99f1a30040e3c05d114e06d47a081c7036a39d428382331bd6130c5c241c780ba071c453423188720dfc3e341c7838e141c0da8f40838f08d40e2c46d21d62fda0dac05d114e08c411a81c507220e540e385d1036a3a942498ffe836b0e546ca83910502017423684fb1f6e41a41f083f9087a079c0c38b07044a365c32381b504d1071e11881c5072a0e44140823508da141c27d90d720d20fe465d8fbd19490716118828120f6333c2e882a91d4a141452e81c5086a03b44dd41c585020c641f281e7030e00cc1128d97176209a40e2848f038e10ca21ac23105020aa4752831907ca2974282805d199e08d483d846d00663ef4468800f0c8e0e0c32f8b07100210dc3968baf0312400c5d843e58696430a154cccf0ba2017411a823120f60a0423684fb09fa420471280eb07ca008c18c83e10a2e003c15483f903ce061c58384391b2e08943238baf036b06d480f43e187c2349a1f2c46d09fa03ac27d8e251a0a294483d828100ba23041f290e3175e10d47ba8033034606141f081770db6191c3634ccf8462300683d850714a2329468347c38986)) (q (ReplayFast.packedGroup 6 0x174060816d08da1f1c0f1802d1faa03a4099800f0d962dec14181871dd207e415341e388da0e4446187c709263a94284815315b600cc6b287ed04be0f0431b41b580ba030478a81b5010e41ec1ab41b5810e41ec07785051d4a05bc02e80c102da3c541408d9514ba0f941d980330bfa0a046ca83e5006611440da8bb10fda086431b41b580b6123c1ec801704c618dc2da8ee30ff220044b3872d0d0e31b2077c08702de0174060816d08da13ec27e90d7036a1ce4017803103c639d424c83c5187639d439c802f072a030402e864b01de0b1c67887f51abd03be39c8031005e03bc0718fa1030a1bba077c02501de062413180091b51078e02e846d010e435c0b784fb036a1ce47de839505023edc8348d95030e080415341b5810e341402d846d14a2435c02e81ec810f0c1c0da816f018211b40f187990bfe17f404341e3836a0e5402e80c11e2a05bc0b6821d0a123a9424982c30512078c1d983f900ba0b141ca82c31d4a0e44060816d1e2a11b46f28fa50d9613cc32582d500661144007844503ce0ec4615830285ab0b1400782d503c20c0a144c0c11e2a11b4180834b00663ef478b80a70512248c50043019bca1fc4053421d82de06d402e80c11e2a11b427d84fd0e7203ac0728fbd1e2e0c04595821d07f30cc437686630fee23745c3421d88da41a47db81e7050e0304176822304360872180c30103c50f0e4308873117620dc7f28d35194d0d5e0b781ee836b06d4183c05d06ae0302118c2310a05093e7e98c61106d06d6183816f00ba03040b681b5049e14241d983c307f217f42db803287f30174060816d02de093c1e181b50a0a0c1c78a82c307f10f0e0608f1508da1f0c1e143f9858a3a94284816d08da00cc228843707f23bfa21bc01707a60e84007828703ce0c0e453830305ee3e24176833103650fe62288263185618dc1dc875d042e11142798517219a003a0dac30702de0174060816d08da13441fc8505078606d4075834d0586140c6c786c70462188c1e743c3957203b41e18502836b05bc060805d02da0c1c26883f90a123c5423681b4858703ac1a68d8f0d9506d62688153006611441ec8015036a3ef4161805b014e03221fcc46d09f613f407580330787114457a41ef83de0ece32c84c31165078e0a984d103c50c1e02e80c1060e0d5e78a8fba860f03041278ea502de17fc02e8f1506961b2c32583e505ee229c181c6630ff2259c4b6430180b606d60da88a6849f07140b7c05d018205bc2a2854700660ecc2ff8c2d049e0d5c18385410a3a3c54180830286af0e547898dab1f8a038c012825f086e2ee2180c16f049e01dc142805d018215142a380330bfe05b423690d71d4a097c3f686350d6229dc58c424f80ba03040b785450a8e00cc18080090016249c2a0851d1e2a0c0c180850919b2030478a816f001215142a380330016249c752825f0766124c2ff805d02da11b42b883570116014432986b10d7e18d410b824f03260f0c430887315e622ea1e1c1fb09210d5e1ca802504be35941e383c10c6e16d41fc88a6860303042a2854702de00cc1d983951e26038c012825f060230b42ff8fc5077a0f0c1ab863a87f3198c4548aaf0ff10ece0b7854108da0ecc142908100ee41ec27683c9975601621d9c0c10a8a151c0b780330766002400589270a82147478a805d08da1a3c18143b38a8a05bc2a3803306021504236816f092e0a6468243018016030478a80ed1b560a241a582ef16a20fe20b7c5470a8a00cc1808395072205bc2a385450a8214740608f1500ba17fc0078283193a39d41d985091d4a097c3f680550c6e33645c983c11aca0c0a1d9c5450a8e0e541c8800f193a39d4141805d08da3c4c86b8d5f116a1bba180ce9902de41ec2a0805d0a3a030478a8301060e0c0e7d988731176224441b83031ecd0c1e1a58aee860305bc682907b0a820174100c05b03db328c453416f8a8e1514019816f072201740608f150a82003c0f685091d4a13b424982a919b208040f7cb390ebe1fe4331887303de224216ac25f0b12068c0c181cc85530d2c3e741ed82de3c4c0688391001e030402e8f1503da0aa44538f4d06010aa67898b2b018217fc2a385451e2a11b460d80e50eba0cbc12f821d977212620f6c16f1e260e440078c2d09a207b47e2420189a22e4c0fac0c91aca005416141ed89a203042ff85470a8a150478a805d0696306c07281ed0eba0cbc66c8aeb00aa097c0d1863705860f046d1416f9d32030402e8f1502de3eea0f1cf4f058603220b7c0c102de3a9412f84eb09da17fc78a805d08da0d2c0f1861f05aa0bc4327826d07120bdc59d816d0c6e0ecc24d805b10b6343c45441ef945a20da0efc1cd161a093a0dac6610ff21d5459888e282df150402e846d092a32a468284d100b635cc08481df1a0a016c060805d1e2a2c8c13688a70cc61fe43aa88e2818306d402e846d01820e540b782a903de0a1403b83c90d7600f431081f5040200bc074830709fa201c02c848d013e0a6c3f78016840300cc49a860104023a920fac0c1072a05bc0f781b505520f24310805d0c0608740fa4621886e175a1e4c00908da141c31083c883df017406082a902de0e541c881b503de23444ac8a5f1f752566060816f055225640da81ef006525660da8391072a23440f7846d005a2a5c301800f0c5e) (ReplayFast.packedGroup 6 0x1bd410282cf05a22f140af817d0451077611381dd0cbe1fe43fb8801031a25344b388dd157a39b41ce839b1cde21c443a8c0d14ce17942ab8bff1776077c17e40c180ba078c52280c083db41d40f641e383c607e42a0888b00b214742a0822700ba2a5c058865f0fee27240f688dd20e907e602c851d0a82017454b80b10cbe1fdc4e48745111507d613b833305f22a6414983351a4a00dc62286dd0bc615ea0f6cf4510d212ac2568093012a23342b38279118d078e02e8a970a82016405882270a3a077643c888110ce073619982770cce1fdc46e89c9178a0ac40cf8093012a233418484ab0bc6118c73740c18c061b3c252405d80b2015c060854100b205b402e80b1039a071c02c887910d2033442b81fb05f2198c1998c630ff21fdc470882d0eaa23741e68015141a35dc1308abe839b150402c805d0162147426c81f5039a077432f828d0ff21fdc400818d157a078c43788b10c7e1d220f1c39d129a259c113856303da28fa0efcc0d0bca078a0eec87f166a219c442866305fe1fe43fb898b12ce1dac4e48b29068e16ec2dc86ff02521eac255827f04fa077a094c7310c86119451881dd0251073602c81f50a82017405880c10c1e14740e684590cc61fe43fb896703f221bc1f7885c83f3158c40c8ba483eb150402c805d01620304113851d019a21f422c86630fee07d44e4886f10ba30f419980930bd107d602c851d01820174066887d0fee27243a2839b073a116446e81f51cde214a0fac563219221b202ec8a70a82222c02c80c100ba147432f887d044e1fe43fb880113922af43a288a9073a07be4b3894d03db372c533868b0bca2ffc0f1c31111d9073643f8b3510aa2214187866312d21fe43fb8803131616ec2dc875513921bd459486e90e0e1bfc38f8751039a1fa4255827504e6077e1cd86de839b190c2328a3105220a4c0bd806d02a208b20e3c9551cd906d62b1874880bb0d2c02e8eba831b1fe43fb896713921d1473640c180b2015c060416f9576224a099c45d18ae1e0451a839e81df11943218c651585030606088a681c70e6c1ce8459196e067c50c877d119a290c24340c180b214742a080868133244c2564087914a228c32f87f713921ffc487887d11161d1461e906b11d1017647a84ed123101660b78ea50182021c2fb850916e2310485480e301de396c78a846d00ba02640c6800f115e0a1403b805902821b2c323832d0b5a357454a40998182021c0718f15086501760b78ea50182021c2fb850916e2310485480e301de01740b68e5b1e2a11b4099818d001e22bc04c81b50cb2130c04f84ba813302643658331026e38cc0e383c2813321cc325809906660f0a0dac1b50d960cc409b8e33038e401c4f341c789a201c40fa41b58c8e192c2d681a91aba084433087f912ce026416281cd0d3d026604c8c5a831b021c02e80c102da038c0b785f71d4a14245b8803308a20fcc6424133818217dc182813282df11b404388d701c603bc06085f7192a00ca099c5a70c8e3dd436540e381de0174060816d010e396c2fb8f1508da00b454b80e30a123a945b88153038e42a46c281e504be42b4323864f09e618dc00786cb066205bc099807700b202945bd8e8f18623d344398891209e3122099c329044a05e4099416f89862b3425d83ab1f9504ce0998c5b011605bc330886110e631e445d416f83f6237a099c3c3014a198c02c87f91002016c11540e381de030404385f7152e00b472d805d08da36ec27e8f610266435c4778499031a038c085800f0aa20a0c6788435054d04ce0438a97005a11b407784fd1ec205bc031813282df11b407784fd01a2021c6dd80c1152e00b478a805d10e622ec19981df049d04ce06080ef010e36ec54b802d03be2e12077ce99010e03040998087152e03bc02e80c102da396c2fb8f1508da435c0b781e3003e01fc7758499077a18cc31d8b150b6a09441638b8f18620bdc4b488730f7e21320b7c46d01de435c2a080870182396c2fb86b10aa205bc1c8800f050a01dc24c818d01c60f220c6cb71004a097c5dc416f88da154454b8541093a063465a89a081df021c0608e9901de04ce75284eb1b0903be060805d02da021c72d85f7036a078c15580c1010e17dc72d805d02da06d40f18f1501de0ca409983910a8e15142a0815502de003c2b78ed10b6613dc14c811a83c72dc4012825f0c69071e5b89032836b017445385470182021c099839103be055478a80ef0652071c35c854100ba05b42fb81e302de003c2b781b483c7150406080870a8e04cc1c881df01de17dc2368b7117720a6424c41df99be0aac868800e838f396c314825f215a009400782ab02aa05ba099c5470a8a030404381331d4a13ac6c28032836b0b14194865f0ff220044b387550e5a071c02d811b09ee16cc81482430b6a077c7e1416f81c63232099d0ed01de150402e846d046a1272077c0c1195e021a074c2931079021e0b7808701de3a9428281b50722124c7ff805d01823c540f7816f010e03bc7528505036a0e442498fff00ba030478a848d08da03a43cc85ff0bfa140c4978df5119235945bd83b11862386c7b3880f0ec2262c4e08661189221ca074c16f010e03bc7528505036a0e442498fff00ba03040b680e908a23d5c365864b0fda367431b40e982de021c0778ea50a0a06d41c884931ffe))) (q (q (ReplayFast.packedGroup 6 0x1b1c01980af01d63ddc007847b0f0613fc87840c180ba00a406081298c92192c28d87830d662db2060c05d00521b2c3618f75010f0fcc4928f8b1f261e0c34881eb0b5d00a64538029190201640148087018205b402286a109b204a443c8893111a198c2b187f90fee20044018a0912ce34cc46e8abd0dea215c3458dcb0d0e0a0417b83110b6a16e4381801d0dfe1c9c3da8133006610842fe815b0e1614f419c81a1133e025c15a415b829628546a4855e826703ac1a682ee825300a40778bf31152198c3fc87f713921ffc48784591276038c4518967129a1fac277868b1a66372c13c83110d450306440888f115a22dc2b1865f0182231c3fc87ff0fee149c295827b04f225344b3890f11ba1a2c6e5868706221a8c2dc870303420ce42f78128810f00a432f87f912ce021c0b7888c810f016443e8087114503366a086088137084c0fb4029914e228c4458029019a026a094c5831b8a0aba066c6630ffe243c27784590cc61fdc4e480e30ffe243c2b18fa704f609e446681dd095d026e02c84d9166a220406688550cc609bc3fc87f710061d543b588dd0dea1e3c4338333178a28f486482f9130e349485c81a104b604a43a740298052228a04cc39d013500a63078059013200a443c813310d100a601480878cbe1ffc3f285db08b2158c3fb89c9121e24ec5aa88e90342244c0438c3c8053219c2ed81e30052149c0e640999116016443e815b0842197c3fb89c911ba1ffc48787e50131056e307804500ba056a04cc5db15362d5447481a1013105a630a861319ee1c020adc609006603ac1a686cb0c92292428584fc81b705e40d6409b8a4e1d12022c05900ae229c32f87f912ce07bc06d815b02d201140e3809b02bf1d04454409b90022af43fc896700ba180c3f8803d0cb221d457d823f08e600b4856863702be111c4f7855f013612c20b4c05d02b6180c06d81ef008a2c1c32c81c682b7056c0f785ff008a036c0e387f10662197c02c805d031a2fcc26c81690cb211cc3fc87ff0fee259c48788dd1ece22c413b87ab16360ac4045893f09760e64265857b107217b40468ea8831b3d3443a4169910a219c43f82ff0cc609dc3fc87f70f3625a43b588dd0b7216ec63b82d081b7017406d88a5040201740f780db02b6180c0f687f10662092411f80ef0e1a1964239816902be06340fc8fb907da017401e865f0fee237432c847304ee28f4158808b127e12ec0e9884682d3017430187f1048a08fc12483310cb211cc01e81590ade3a1c07c86530aa209b40b486610ff21d5440186f50fee23743ff890f0cb211cc1138a3d0562022c49f84bb073207d41dc81cf107908060f7886c83a7132c1dc81d3039e0b140c488f5212507e62ce871c831b180c36586c3048a0634405415f805a29d4007415b80ba00c40f781f90cb211cc113802d00b208044408871115a0ccc2b182770cbe23843fc87f710061dac3d588dd0dea23dc158819f0116308c49f84bb0e9e057c3e380d10996056c41a825b17f508060f781f900ba00f432c8473005a00c402c820110fe21bc13b865f066623843fb88031092237437a82af0562064c045893f0976057c3e384cb077220cc0808c5506c2217412881cf030a3e62100c65f040207e20afc00b02bd080602e87ff121e1964239802d00622a6c1cc893f212e3a120fcc1ef008a21a4446888f00b221e4099c65f0ffe243c54d8801157a1fe42b18eb504ee2d343d58c570f020dc409941ef8cc61ffc48781ed06961fc42ec803100ba2a5c2398ab90cb200b45f9857b07323a120f6c88b008b229c0f68045190107b602280ef152e228c22c865f0fee272454b8bf30ff2259c3ff890f1276200455e8227115207bc6e5852b0d161a1c18885b911d90266043809883bb0ab42bf40e38a5633f2022c05d008a036e2ff816d01b5011626c822700b2128407780450162197c3fb88dd01c621b400dc527066639bc001801a81c7089c02c84a101de02c422c865f0fee272446e81ed0955011602288a6810f14ac375877f14863722022c0ef06962a5c02c8227008a17641238b45010e2fcc32f87ff121e11643fb89c90afa15ec49d88a50a561c3c32f87ff0fca12a44878b550fee1fe44a688dd1af6038c42d404588b2197c3fb89c90ff2200c3ff890f0eaa2a5c5f9834b044e00c402e80590d921b2c324864b1572077417b8695063a0c8418f8a911d0603440078159010e24ec29581f9008a22920fcc8dd0bea2172022c227153612a4466804510b5021e250808681b71b3c06d8cff047e18d43cf898c83c7199c3ff87f7121e23745aa8e6e83bf389478341dd87c20f9447a40ef80b221f204cc39b073a03bc04c40db8bfe1b3c364401b8a4e14ac22c86630ff21fdc401894d0ed6237437a8cf50e0a1c2c39b80db10da09dc5e2815b145a006c37f415b85f60d740ff82cc80371c1438f86630ff21d544a6801b0dee1a8c035815b14190636743869115ad057e23c837f1c6101762a3854500ba00ca060c459133e282433186f70ff21fdc400898b129a259c4e48abd1652299c34585910aae01ac202831117d5017602c851d0a82017454b80b10182077426c858f02be071c30782270cc61fe4400818d129a2af41ce8a670bca155c3758bff0899057e43c888510ce0bfc199866304ee1e6c3fc87f71006259c3b588dd1392) (ReplayFast.packedGroup 6 0x106458942d18b16059626980151be62d6415f864909f200bc0168d9f0c6238340b281d484cf099c44942cd80ca1212162c65715150b0e3278d95176223041798b230b3e3bf2147c419054e3dac2498514840b225441d87af10ed080676284988007259c4a6845b0d161a1c241820f020a102437f86e9003a1c7c3bf87d9000601ac1478201040a1eaa001c003071d08064a68483081225d410086de855b000c01c8f0b19060aae21483e28533053c07f83628523106428c4289915609fe00d889684fb007c28c427581de20c2133c839117e3cf44e7881d0ec2272c5af8dbc84c7250c6e8425f903620844118967157a1bd46e586870ab2157c1b084070416148c296852f0dfe374c422424f82a2148c4d18dd0848f314400d81c684870bcc176813d1a3d08a619882ed0459071e11481c710f108b619e8cc084572e2c4444229838e2cca113ca6f1059086661a8bc4819b32f470e82ee813f273c19e8bd7103901463b989430eee1d844e78c211d21012e26286570b16252c53482290d9a089c23580511b0e126c5e68eff0a1e2c9c02d8b2b0012002c023804b136626543298e630a3a15c479781fb014220ec432887702a20be44ce8a1280a3162c5348657098a252c11486cd044e01444998995073214743f0865712660e943668995013e154c016860b027e0d4c1ca8e630722131423580cd00b608647608e6105dd08664ca851d014222aa066c4991c9e1a442d5409f8a3a0e5436684c508d6195c119822b0a86016c5958c2d013e07ec05088b910ca21dc66082f9133a0862050c86d10b6409440e875703f6304204fc4f11d824234040cb2306a9014626286570b16252c53480510466141c65881431cf101462c58a690cae13144a583910452089c23580a11dbe0ec4028801f0a222c4c6fc8d730fce39e401682671dde144434e86530ade2cb2028c39501423b7c73183990cae330c64b83910d9a00940408df9013e014401980cd0d2a2c8c1a84081992e022c36684c508d6195c007808109321a543488e4704762fcc1168242819b3b7c1cc86571986022c366846b001237e404f805100661a4465e8653048615842b88bc30bb20332050c08b0d9a131423586570a3a050c73c80a10aa61264018869506aa2b540fd82430e564092121c8b910ca21dc6608e09131e086211dc287168d08d61c18f96845b3134066c22d18120332116cac1139d08ae1198507193508a632b85f8844f161c3698c18843b1b5c60c421985f2329c59e8aa9107508162b485c0840309cc2e081f98ad61eaa0facb3b1db507be66b807d0d2a33441ca849e83db050c0ee41e38c9e19441c441dd8a9e006c2aa41d3883a14520e6c5491599065e00d8196838f116c22c88888357118453840cf80fe0af42698ea1019d0636132823b047e0bb20b7c19b0e7a291a0b6c86504de20ec44381511a22332445f8fe1129e1e744a686d30a4a1d6c37a87b9117230bc5cc8a1d191d056e14082a31b2e01fc110802482670c3c19e89d11a1a06ac40a41238ec23432077c4611a2503b635a86b7028d0336283852310d5030609181210561021e453851d128a017600d88aa80b320a43468852808b16e42dd87028037016402b801a807b3dac824401b8036229a014c0eb0f8d006e02e801b0052021c02280290036196402c803d0c020fcc4b78d3914e6249407280ed05d2003c5b888e4810f3a0425340458052006c32c805d008a03044b78d39010e336a060c029003601740178045007a3a0477d403d805200bc00d865908e601747ad402980520114019803d14be320201ec05d003611cc32c8045006600a406080cd1a3602c402c81330036196402e8473008a00cc06681410052030468d893f0162198c3ff890f073203bc01e8fcd0ac215ec02e8045003611cc32c8033019a00a468588f50b96310407780c11a36050449f80b1027a1a8408e8399007a3f34727805b0dee11742b0800f006a198c4008abd0ffe243c2c7857f046e056c213842f119d056e00d865900ba11cc0228033019a050401480c11a3624fc0588663023a03bc09e8399007a3f34727805b0dee15843ff890f0afe178c75440cd8052017402c801b0fe2196402280c10066056c70d895b07ea022c04e80cd0cc607ec3fb880111ba1cb4515836a82b700a402e805900361fc402280c108e6196401983a3016204ce066803d10f903362398fcd0aa2168c644800e81630274679403d90da216c69e8a528053006c02e80450cb200cc06687f10d8e182431180b1007a00a40998e1b12b61e64045809d0cc60f4c3fc88010022259c3968a0f21b504ce02e801b008a00cc06687f10bb20e645f98940819b11cc0a0813d046224fa060c4730f06172c0f5831f1b6e23946568b49001d02c600d8473008a017402c8cad005200cc07584e9001a1f1a014c01b0cb2011402e80cd0fe1006e02c80290162222c01480ef09b221b432f87f71392026446e8d3d178a078c0d0857900361d12014c02900ba04cc06086470c921af40ad83f31fe216ca060c0c1005201740ad860107e62c1c4928f8b18be140c32780ed0ed9056e7ba8133805204cc32386490c96056c3008b8111ae2cec78e908c82b7030402e80290c72011401941338182017401481298d96348c36340878252180404386c2818300a40608601008a32b402e8129008a)) (q (ReplayFast.packedGroup 6 0x2b43698069011a041c366812f00ce05b422d88e70942273c137809f103a206c54087110f52058426f84e106ea049c01f8c05012d05b68738792825f228422d816c80cf148c44d882f00ce0544297852d0bc20cf41378c47061a0c2c097848505fb1e744a682078dea1ee45cc8c8e825f3aa4227410789ea01a2046c06909ea015c43d8513015a1b3444385230da622044bd882b02a2148c2ae844b08920cf46e8809f1046023437a8a4b025e0d82034c0570a2602b436686d3007a2f1c0e381071fc20bf4034887914e220aa034cbc707920f341648207103a20843cb89cb157a28144ba8a67106a227c5ff80690fba24da103cd6913d6081a17ec855104e0bf442b410780ae144c05686950d9a1b4c554864b020d0f6617982ed027a0d52083c2bf0b16005426a83d9005e00c41aa8da3020e0bba1eccbe31b3d01a6034881d103620843cb89cb0f522af45338975113e320c26f8d7507af17942ab80d908461e221e6c9eb10590f0e6d78dd0815b2d6434083c3015a015c289803d038e0f3441843d18ebe1e8480c8ac2879b29c44f58856879321644f5882e8787015c05682088767180c5e0420996b21a044158879038e29c2097c30d0e0102b602b80ad10f6147c3408878815b147402b8513007a0ecc32a86c30d8e0934198834d0066245c3008681038e2f440568b59105e147c41640ad80ce239c3ce894d0de6054439786f50f720f0c056812f06c2292c2af8b9904122f6a1e1c8ad04de34521d9c0570d022f1a1d8c52315450eae4e7838190a228f443b437b83e643321a1c5f306861a9a1b8cc430d0d0dae2b2846686af0e441e7433582821b2a196c6511ad90c2660b88aa85870514588429b81be1402135c1c70d422f1c04142699a8a24e46a342359d4a435a112c4190232146210bc77b1011020e445885f10d9013e66b803d009e19543668ad90d321a6c00b841d164e3a7424584930ca601bc22a8db907a101be7ab86c508861b1a027ccd7009e1924237847115b2003c0379065010603de593848b1d9d020e3248ad9002e11b4238803d0d361a7433988d9070201fc14d802f01ee055408d406f854601fc2458c1d20c9013e041804f00fe085c011807719ae1154112800f00de0a8451d8221002e1a646cf8235172901be027807700fe085c0118455044a003c6c6806f1b3e0e0c3378652844b335c0068d09030e0ea400b82a107a20f5c24986730d35020e027807f042e01dc0188083001e34240c382a104d209ac34c82250cda32fa135c5cb20c9085e59380250d3a03ce20d84948107013c03f8cd707220e8424a8b2700de0a8451d8221002e1a641ea8669172e4192037c391007a0aec6c683d5172a19cc223869916de16d44258c251e6a2a9c4ef404f99ae00f415182a70466126424d8d8d164e14441c88e9d030e19cc007829b008f00bc079826a807b0c7414082170d9a1b4c01e80090106011c2388077009e0a8c6ab8d8d0ce619d4011849b1376039c765829a808f020c198821703ce00f436986cd00de0a0418e83090c4e01340238b23065a0b0c1aa8b7318950cb632b82c3865a0b0a184c1e7007a0024140831d1aae008c00f85151975013e041803d08ee195c0f382170d9a0a0418e8a95098a012c1a984a306aa0bcc018804f1b610b0e44a8bc7044e25cc3db41e7807a002c004805708da0d8c4818dab210218946164083807a0024140831d12e2012448d8d56807b085c36986cd00de0a0418e803d1bda079c16182a30106189c59682f3164625fc2cf81f3001e015c1aa8b7302820c24335865308ea0cd2184c309066b222c196cbc7038e0cb4538883a865b0cb443d888115a61784180432d85fa20c2184c65708ea12ea161c21703ce015c01e8ded0da61b340378281063a0aec6c686730cea19b418482a72092189c010801f165a0bcc16181f30ca6003c23a837b07010c26140831d0442128c0c58b4505e6090c194800d02d604f40108b2d06aa16cc01883f683cf079c01e8ded042e1b4c140831d066a133c18480250baa01fc0f98d568613085c037841b082e2f341848017065a19cc1ec4335842e079c01e8ded0da61b34140831d168a0bcc09e83350546056c66e8411083611b427d8d8717360d5219ac28105e604f46c686730cea0d540188f51051e11ac6cf428f892a126420d88c083cf00f46f682170d9a172c4ee9064807b085c36986cd00de0a0418e83631ab200f4593851113ba143c10981e7002e0a84153828f001e19d4336848b066a194c01783831aa900f601e816704260d1c0418d56842f0c7434d8357042e0d8e283805686af0c7434c869b083a0a04004834716de009465c80491d390d1e00f81171aad085e18e86990d3610741408d59042e2c9c012803d022e059c6ab406f85020c7415e8d8305420a8c02b807900de0ca41098025068e1a6420e869a868f0a0418e82bd054601e46c1805700de0ca4150816704261b3419a802d03ee2364007856d004a00bc36983eb15090cd614080f116460d544bf432985020c74194432d85020c7415082a30fea128c03f83299d9a2d12184c281063a0aec6848a3b0546056c03b807f0b9232e4078802d027a07dc5a2430797fe120a182c19b0d4e113c40e86411b4d0c0e3d285808603351c2998c028357147c0d542fd812234a462c42fb8cfa266c33f42d58936) (q (ReplayFast.packedGroup 6 0x15c7c0821d04ce222c048820483b7015c05a801b099e076a102cae300b9079e19e88fa83b71b5c34140b580ae02d42678bcc82a7045410f829f064d02d605a8e75185102d6267850703ce11b400d849504663c4c07280eb1656054c05a8b5720c902d611981e70a0e11b424a8f13165602d405b808b00ba03ac072815310b6368c3a390470a3a027a0dfc249034d064641e886518ba0cf4182418d84de04ca0b6c5490bfa1c320b5c30b1da20f8208fc6010539044e23a800d0016195c26483a3096e12f40a186aa818b1a0436688aa808f161402340c38a4621ea05fc89708b621f2053c84508b6210202cc02f005a1832023c0590da6029c76a816b00b2011c36980a70d362c2c76a8d7f0b86192461381fb17e61954116865700ae071c3888645103a1d9c0df838080b3011c2e186d3014e35fc02c86551daa07ec34d8b0b01722fcc32b8057038e1c4440e822d018902e63248c2680b31b4c2fc86d3014e35fc6f7805901721a0410240598da637bc0538ed51afe011c34d82f70b8616d46ef86a1163e091c00d86d300de07ec12082830bb22fcc322875b00b20ccc05f405980b2219a05fc1fb0c8a1c4c38b87670e221f4c3d6888b02da0ac425481da814f011c2e786d3164e029c30e80bf0caa2c7c36286c3050608fc0ee826500ce01ba05fc047132e045c2e78b2711ea170c59d8a890186019c05f8def040902fe033822d038e192c05f8bf303f61c4440e80c5837e22aa061c0470b86173c47a8a89164e029c3158997022e2cec36980c3171e3634062867104ca00c46cf40c3978e071c08f80c30cf2063408940c397e6071c0c880c310c906465f981c70f561f1457380c390fa0644061418d8c96063208fc26d031a07ea053c0470b9e2c9c47a86d3014e19e41048def00ce047c2648205838e2f1c1358204823f011c2e185cf11ea2c9c1048067014e031436981fb1bde16d43508b1f047a091c12082830bb22fcc3d586450e121c443af87a10ede1f543d681db0a3a108c5f083310562047c1158e710b26137453d41db9f5240e451c859503b608aa141c6c5028a1b0a120c03303ba17fc490423d96fe245a104c0a7018a1b4c0b5c6790cf6135416040e9828a1b12062c6d30cf2011c2e78b2711ea170c59d89970b9a00f452c89db01d21a8458f806f048e03141fd8283050a003c5f9826d0c8a1c4c3b386f30e2e270450d8f1102da0e2c1cc81e281d32fcc2648bc7038e031413680e8818b3dac1a3816b1bfd029e0238997022e173c5938b3b0b9a192c05380c5068e0fe415180bf001a005c338839719a5031602385cf164e23d432b85c30caa192c4cb8117021a2cec2da8209038e2f1c5f986d30189029e02385cf164e23d42e189970b9a1b4c05380470b9e2c9c47a8657038e170c32a8bc717e6192c4cb8117021a2cec2da86d308a20314104834707f20a8c00680170ce20ea41ea42098cae071c32a8bc70c96044c17782f30662075c4558bf30caa06fc40e881b0e221f44137885d1c8216520dfc6550cae2f1c35685eb1ba22262089cbf303f603a63888645103a1d9c1d540c580ce2d6445580bf03f61c44389881d0e2e3ea41a08fa3207102fe15d82a2814f195c0e38655178e192c08b8113021a2cec4f883bd0782002c0068683068e382c0538067065609aa053cbf30582031c04580a70282363c0fd822d0fae1c4c40e87170d5a17ac79340478da61a5c34c8119084e104c32a8657008e24a420c80251d82085410f821b03f608b431e863516fa176405f89f9091a124c5e38b53047a1a0c2d88e0b0782183435681cf005a207416081530ec229fc6b240bf8832015c28a40478826195432584270da61a5c34c811901d2008c48e8cb30a1e10543198241085200f454782bb0d0622ac023811102ae00bc05f860d1cfa0a92023c6550cae192c324803d0da61a5c2858bc7045a1764356881d1116272c3cb82bb007a1a5c287850b038e2f1c48e8699023212b4255808b07322f54023805b14ae0822023c241054a39f40c281bf0c1a003c062804688531b4c08c8a8f00ce0c9a074c4130da61a5c34c811905ee00946688ec1043603a211ec23d035218340068aca81d31b4c31a85d903f6195411686570c9210a428a8bc7099e126c705805b0d5a20743ab876101d20b4414988271b7a215a074c1fb11fe03a2214c6550da627e405c44138da61a5c2098698884f1b4c34b86990c8e104e33c8427099e015c20944278da60464011850f082a2a3c0338a59064d092e4338879166a289a11ec24b047a18d20e9c69b03a61a62211c85717a214a400d8864882f01e463d44138d2e301c34c441184ca18da039c073001d101e3668be10d8a3c3c202c44303b90fe615e84be82e72b84591817320c10fce33f867d0b0a1b5a1e2c28105e50ee60e783b9078a078a1f7c64d0b5a10f42d843e18c9a11d423983cd8b5a16cc20883f687932b744e7430b88ee11d4007416d895612bc28f8b8a825f106424d40cb80f6046424c40ad89aa00542c580cb16ae002c70f802f0752104a046c6cd0d0101a602b80690a46023442c406980d2023615d87de80d3195c04687b712862d02033c0570a2600f405686cd00d2195c033885910ca041e29187bd011b2aa45a14067811a015c28980ad0d9a1b4c01e8107025e019c0b68b01105d05b602b8513007a) (ReplayFast.packedGroup 6 0x10563248505132106360228687102e06321b1c65706c6011432a88ab0d0e20244a183cf9e72273a1b1c0b5115108d6445864b046a0c8a05cc0570c96192432385a70b8e1ff478d80e506ae045405c4323960620c2027c04f099e0c8c6688b271321013e267804e85230c84325864906c60a421cbca230049063642b8843031a224a099c85b1662211c09988a886933664207847a827f2ddc17a813f08090d062c483ce847316cc21d83cc817f02fc4ff4203827612f2021ce69183e0322015c76b04ee23545d1834117ea08e41a4842f17b200ac021803f0e9a1eac59782d70406319a0e0cfdb0ca2134403e84aa835f222c50f883081330d3417681eb05de037401283fd1692039c2b6836509d2006c08e88d90b561a642ec85f70d9a1abc27784f1164e105420c8b490ca60c2c32f87f90f52115c17780d1013221ec4db887881332d24329830b0cbe1fe43d4894d08ae0bbc0688483090a016c04c8d2d054606bc26b81c1058d06be02d81790ca60c2c0548f95071e1dfc37e8013035e210c27988448133197c3fc894d10022af43fb89c911ba1ffc48787a9013213cc42b888f12ea09bc5a68491119e1b84157409990b222245a6897504de02643728397158513ce28f8c8289e3037460e44ef869a0bbc06e88d90d321b3445344e983e607ac07380dd07d6009226ec6cd0bf112fe2b68f7889630e4424a44ab8722126a148c0e506ad08262c582088197126c065829089530fd473044a7a07e1302244c6f90df61cc44758403081204ac24444a59d4a187c65e8c971329125e1c88dd909350ef67c583bd185a1402248c4490a42155a246c52519dd122e87c8696890f1ba438187370dca0da4095429b9f16046408a829b07ea3f7223dc00d0ade11c2219cf8b1ff21404874835684bf22ac36b805708660b14454830910623a4c19e815104bd10ce02b8bc71156222c45288a908f62c0c243843300b620c414082f7057a0a8a243c9d71ecd12065e4883114da222a23dcbc712f2071c40e8797090a21f223cce610ca508d615e8057046a01f44df8cd488ef11bc24c849500f62364514447580e21262239c13d0011045e140811703e623c41bd44718b5a16c421e83f688cf3e7c151446590b2209c0778a791201033e15e80ce88bb22942ed88a288b310ec2d9444f80e63f721abc357164613f4280843b00650d5e075890486572cac06643258bce14dc4cc42d18cb21c34362834b17810646350819084c709bc19e875311a5093e08a82f0824704e41684045817e229c09180451061048e05f88a7171a048c43e8ddf115602a40a8824f04c6148c44b851d099e195c4594263817e229c5c68ddf15fe22aa127c0bf114e2e34091887d1bbe22ac581888a824702fc4538123115611fc02b824f112d048e05f88a7171a1b4423f8057112e116c4b0888b047a29c205fc325017d023e2308535011e12b205fc6610ff2098c455801b112e2e343078831000621f434286610ff2259c13188ab0036225c5f980bf024627444b58f6711163b1442d82f7050202c42638f09164610640868518816319645e080e1016200ca192c2631156006c44b8325017e2e343078151133e198c290880110062af437a855f04162c1209ac2b90269098e32f87f7128637043fc8967017e17c45b48262864b0c4c4b542cb87460d5a131cdcb089d094e3688e2702da0c9211ec5290a3e0a22091c51f0ff21fdc400896713922af4345820f0f5211842568ae90ab21eac270812100821bfc1658f008207098c40440bf8b72228a04ac7370255011632e80a9171a183c26a8095057e0cac02286d110fa015c4558897047a374204ac847114e2fcc5c6809503360af442d8b31020622ac00d8ddf017e2fba081c33d024502564538b8d1eda22ac36889c6808b116432b888b171a195452a88ab14822074411876112121bd4168888b1146211c0cd8993067a0e741cd8ceb1d660ad413d8a21012a1b94465804504a6040a22ccb8d043a0754368858720c907e613c81f8889f228c2dd88ec825b14ec096413b889e04ec004444fa07e04ec07842b38aa23e7a135c4d31bb108f6001881a83eb08f40fa8d7c843f0ad461089ce83ab134c33f415389a609ac15f80b5043e2f3411988d902a60c9c02a821b002a0752156c6410aee0aca013c45b09c2137c15680d9004e0f8a092c52f0249000e4a680031a5511362b58594886f1b345bb4435810a194a219c6a10f1910a63508e92880f011c203442781ce2eb2209c30b13650ef67c58fb684d711b4135423588da08d2070c46b1f7902162378084801f038400740e781ce003a038c071001d0136026800e810b11c400740498092003a01ac035001d002e005808481eb002c07a40f1801603c2051c00b0145002600480f087570e9426584b88753196425c84bd0a9615240b5439786721c3a1a3c33d117d0ca609b811a864b1954182cbc10fc600ca029c05301450a76267849a850b224c24088688427221443389651055045e58c8b97001d01de08b8b270a0e01dc1098328850717645bb426b80f6142424c4123824635da132c02d07b1092611e831f11e62c9c34b423d8d3614445b7422b864a2e3a10fc4d3016a141c119807b18390876269867c8413012c10e40cf819e134c09ac07d0269081626783f283b7162c05a801b03b60aec42d82bf1062))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4a20bc10f02ad0fa679583cc837f0fdc2d741778f961f3438b87430dea10fa021c01b12160a040888043001a15bc0f98bbd124a0f342d681bf07ce12d47b1817680870c2c25f8042877b006c1a581f11ad616bc2078518874f18442af4153809e054a1bec37d1e750e1e0278a5a86fb006c5f341538d8e1b0c1a685fd02a50d5e3fc87f706d62374561414b88da141c60e80e5198e12a40a54323874e2cda11dc50f164e141c7608eb104750c5e2878b270a0e07a423d42b98c9a126209ac0150572105c09a42fb83d6355a15fc04f057e075215bc04f15510a6e76c83230ee50a260f18e6084fb11f42a840cb8c8624ac4e480ca84eb3b0c7cd41ef809e133c6f881c103dd099e674855281ef03dc04240e18a920382057c19b015d08d62358316846700c42fe84108463008c13e419784ea225a0c6c989218505d6274885682a7013c0ee80331a862f820a1c07d05723a8c86b40bd960606ac14440af9ba229f467540a180f6046a043c14313e90166268849e805311b400d802d01d600a400680af00b20a045d38145028227ec83785030462141c28283870fb6194c247807d009e12e41338045017e22f40a98e4880b302bc014800d01d611b402c8507016a314c4fd83bd07d2021c11a8ec10b9e1a7202cc0af00b214740c6881b12ce02e44544059805a03ac057805902ea006c45580a1005200bc23689fb0a06142439c80bd115202e4404819709a6055c0a383312001065e00d80b91012250c455846d0936016c119418d8036273c45540bd9156028c26980bd05f6063479e837c82eb11b478f82311dbd016600d80af00520034075802d08da1b540ba8f1f13f641bc11885050536192c524833100b2065c1ab82f316d6084415b4357815e05d400d80eb08da00b478f823113f60a6c0cb80590a0a2924198906f0daa086c11182b78c6a3e0445389ff128d0a6e00d895b01160a6c33187f90fee259c46e80b910c60d1c50b429b917621848388aec815f00a423680af07ea15b46298ea503d6402c1118ce882eb006c4538175017e3cf20bac8a7053601140ba429b868e25dc45f4175914e25444e7906c817b02f405b849a81730114343402981d605d44fd850720de006c7308cbd005207ac1328b3b05ee0cc405c86470b5a176445582979bae22a205cc0eb02ea27ec730906f197a006c014814108da1e447ee848f00e212ec05c88aa8467274c11941758052398423681450286187c14b8c5280533984075802f08da00a40a282f5084e05d414d80a10ca50a6e2368e61005e00a40a280eb05ea109c0ba86530036150c32d429781d60bbc65e83ed1eee0a6c0124235801a00b42368ea503ee314c24e8ce907d23b0470e415391223cb428f801b1139052e236835681973bcc257404f809e22a411a86551156274c40d8967029638a40a984d3009e028432586490195052e32a88ab046a274c40d8967103a1e5c0a980a10cae2f1c57c8e490d16274417b83110626052c42c887b057a4314678414b8caa028440d89670d160bdc4368657038e1ea45e3864b09c2137c068840305de2c8c1aa811d1e06028432b81c7103608d413d809302961eaa0a9c83102a608d632a80a10cae2f1c45589cf10422af41138657009e224c32a80a1178e22ac4e7881b12ce274442b864b0c9202a411a82970197335c03e80cb1f7d08d632b804f112619540508bc71156273c40d896713a2215c15e87a91112192c0e387410d16138443682f701a20bbc59182f305420d540a0813716ae128a0a5c4610caa195c0508bc71156052c3d0881b0ae612ca0a5c4610caa028432b8bc71156192c4b387a90d16138417b80d11a060bbc40e83310ec2272c15b404f809e09dc436803d1661013e02386550cae02845e388ab0852207402781c702961c42056c8ab178e10a440e87611396071c3cb80bb095a022c45288ab015a08d205dc8ab111221e4447885719920cf450b80bb105a022c42180ad857e02b20a5c6571116011c32a88ab0142229432b8bc70852208455e881d13961e5c2b3856510fa31646ba8a670126001a027c14b008e195c3258649009d052e023865711161954455833d0caa195c0508bc7115610a440e814b10461bd442d87110ec21d5c32a865701422f1c22489cb0ec2159c2b286df01260ade15b84b28893376c23f82b101261c64692841500da0a540cfc8ff0db9052e21488230dea208455e881d0ec21d5c40d836302961184231889b0f2a11246a9414b9112223c1b58469067a37dc50b85e1033e349436f86e70e52105437f844b0ab615740a58096882b0c3441f436390ae118442c42918d0a0a42191c92b11ba2b12148c8a5008e22a211ac8470176216a119c8930516215a0b2cd9107b1028632b80a10caa08d445541538caa2c0c45540b98646222a050c057099e10541b186551156192405c8165008e141c119829100b6054c59584fd0a3a02820b2c0b90cae195445581650dae222c5ac832282cb195c32a80570172216c2c5816504ce0c3c32a88ab067a195c1918d31105913a658188268173015c32a88ab0172141c09940b98cae015c267841506c6195445586490932016c05c84ab052208b455a8f4689af20741cbc76119d90a4602b8291072d12ae42d828b115102e63248057099e12641b186550c96011c00c886d01723ab40758f850199) (ReplayFast.packedGroup 6 0x64a48277005600045ec417d80fa3e520b8c5650aea1b7c309844b0dfd05b61248691136a07ac59341698d8a247447c41018bee1b3c2e18a4f02021b1476083210c8e24745d940e3855a12ba065c9c911ba240415a86410c8609e413d80cb0342038c46641538ade15b42d4843b0872129c1e2414b8a2208ea090c08509620482089c0850962044a0a1d08708e104d62688135028505162b386e4827f0a1c86e413b901e20243b089430d522de2092c51d178e3a940e24121810a125424c83951edd044e0428a368223092428381111cc210ca088c50702961a4c0b8410385c639fa080c34d069600cc2fe85c30206245c21d81010b5d040e2e186470b5a040616d869881d319640b68b170609036e343868b1b96083c06bc4091af103560cd8ae4818709bc64540ab90022af43fb8943024902560a78a9e80bf0cac24c805f0935010e455830f000a010c0418a9d1555010e455804f008614741be84bb01162bc2041c0571056030c055406f8066154c25d8e79192e126424d8225164501960898e61009e162c33c86d70f22019470b8f2b06a600cc756826103e201bc2c5804f1d3e332c0e78637076a0f04209849a80df3fec5918267207e12ea032c46b0656126424d84a500bf106428c810d120d010e55588aa806f206c4e7401783e62d245a8847a802700dc1584005802e2294081801b112e116c002868b101e1e5c40a86f50e7e048403784c90026147459f804f1306005c242805b037240c442382bd0336036c15240058242004c28e806f09922cfc17b81030036225c22d80050086121402d82a3057a20c2021c00505fe21b418883130242040c03784c9009e260c00d88970026149429080170d0a1e4c3ce87971256237437a880f0c2e1bfc3858b9906b220c40218ac5108d001618883130206004c00d88970a4a054417e810302a20c4418982ff0036225c00985250a42116c242848300be00143d887a9040d001622d80051022204c3ea8abd0abe112c37480e90129001622d861715761ba437f84870e6e1e1c00283e30255004e00981210206005c00d889708b629bc3dd87b90f822af43cb89670f521bd424280650905004e009883080870af4266804f0bb2010c22e4013824201bc15e82c5099a020c1408103002e006c44b804f1be6004c17b83f90542128c17683c50d723dd409d83aa8027211c0cd90310592116c342868b075e203c4088809102a010c3cb873f0fca1dec37a85d90362138430a825700260a64244408390da040c00d889708b6020c2ab849108963d9c407881110121e5c3ea877b0906137c2708ca101ae0354074c369071e001c3be877f0f0e1c2c00e83e30bbe07642df844c81071ee44b38f6680df03a4081801b112e0df4037845b010503a634281030036225c090801706fa01bc452845b009e0af426a8df31ece0a1440788130f2e272c55e810080df01bc00b845d06fa0484081801b112e116c02780b9101e204c3cb89cb12122af407484d5057a37cc77881019a7e12142ac808b00b6052406440e98172203c4e5819680df01bc00b812102060a041be801b112e116c23f804f0b1e09f4074811102021214241805b07160a8c6ab82a71b1a008c0f582210b5e3894731867703bd0406081801b0f2627240cb406f820601bc301860100660d34027847f0036048413e858f05020df444b80e902222dcc176810105f50446164845b05ee365434583fd101e2024409879713961dec55e84850906137c2708227181a16441b483d68203105c313814701461f9a074c04f08fe040c00d812104fa163c140801709aa229415e8df30fe6016c734836502060b241be801b112e116c2428793129a1e5c4e4877b0f72203c59484df09c2222c30b817d07ad01be00b86850242040c140837d0036225c22d847f0a26013c787806f09aa0af42e880b917e6011433f8111101e38dc1b88da30f2e0f6c1e383cb083e3654486406f8bb201bc00b837d0206006c44b80b9008a204440987e5157a22942468491181a05a4113406f802e0df44a687970f72203c45285591576040200bc1210206013c36881d115fa16144b0801700de0a040a98b1704be2dcc0a28d9506321b1409f8453151e17dc0fb841b001a2ea41e9406f8242040c368896106fa0744146886d036a27542fb86d1009e01bc0748240836b303c3b081bb036a270212fc04f0da22c5c0a98585048210142288ef48243040c00d88970242128442d845b166238a41458d11101e202440a80610ec21c443bd86f50aca159c51086e50e4a1cd412f84e104e6030419d8ef884e7025c704803884bf1c9429085251196025c64541218206006c44b837d1116216c22d89d1101e2024409879713961dec55e848514ce25d469f84e10ab2227c07e81210e222adc01c827317bd065e0cb888a81fb1d141b98a64807300e407e80d88207040c12f860f115611fc02b88970a46273c40d8821157a15640a8800284bf22ac23f8057112e1a1412f885b04de02be0578846820711fc02b88970786040c45543c388fe015c44b804f155222ac21385230786209a213c8ab112e013c554858b129613246e8881d13961202081c10313a1082e29189c280cb019402f81ab02a2116c34387410416102443684870dfe056400282790e621e1c213837d111e2aec01344278502013c18586530ac2)) (q (ReplayFast.packedGroup 6 0x3ee262846b009e0ddc25b84ed04610336262846b009e12545898377165612f425b80b707663e0a037c01f1ad60a3a029c065177a021403781eb019a193c7308053098a03ec0798025021f0e445ae40f3883a03ca07dc5ab118a0fac5ae802480a701bc0668e610c9e01945de81eb010a014c2d588c507d600942678b5c80a701bc06682eb05be3984327804f00ca2ef401481f1010a0484019811106ee03ec21b816d11b2153424e812f021e014c0a340fb819a3984088837700de193c0278065177a00a404284cf01f504be2698476822301bc2d080cd02223982090c06f0b42033473083a102230e440f140fb892a2e2420e840f0b5503360328bbd00de07ac06684cf0241033603280fb05de0bdc0278bbd010a2e5c0378029112e07c40f58119164e00944548111006603347ee8117011639340f6837d0d9622ac0e2868a819b01bc0278065177a07ac59380fb010a2e5c0664111809e01945de806f03d62c9c07d82ef023200940428b97005e0444066c2b301990446042812f1fb903ee037804f00ca2ef40428b9703d6003c024802501f6106414e40fb809e01945de8435172e0124050402983e207ac0148ee71d4a00cc21d89b11e660bac4d4406f80ca2ef4027806f00ea193c5418e6080eb2e5c7fc82f480df01945de804f00de01d4052cb9700920bd203ac07500de01945de80850c9e0a0473085b306f212542698dd91656093a03ac06f00ca35ac052807511b2146203acbbd136a16b46ca8ec10c9e15b402480cc80df01d403780a5883a103c2d7406f80ca01d46b5806e80eb01945de8085184d01be0328bbd010a013c012806f08f23a1c2e388050a321272037c065004a193c5b6851901410196027806505ce0ba409e8b9700de3fe40248435001e05cc0508075010223642878f2b037d01d603282e900de013c1738b97009210d409e81730142003c7fc80750a320f9c74a85ae8143133c15c407580ca0ba402782e7172e01bc0428ff90092003c09e8173115210d416e8f75115601d42d785b51d2a009411082a710b60c240f3407587ee2d4c207849c80df0194174804f0f2211b41738b970ade11cc0108471027a05cc1e682391e56275404084b480cb013c032811100de1e442b781f306f601d423d806b10160fbc7ba8b51008e182a03ac06f06f623cc2da82f7009e1e4423581f30ade0034088806506621d7403a8f750c0208e44ea84b480eb22a41be8aa1115501c60f98b3b069101be032804f00de2e5c2b682e500e20d4c0b985b306fe0fc476f8f750aa501c6027806f172e0b9416c856d010a04440328897066201c4023824901022f1c795807501421a4482e40a1809e020445586a910422af440d87a9103a1d5c5cb826d0ada0b2460e811b0142016c0ba8293052a083405285b30bb203ec11340a587b6073c26f4075826e1da4269815480e3013c0378b9705ca15b40328897115201c42d985b10bb205cc2da834d076222aa038c04f00de2e5c172856d010a0444032889706620fac1bc83f11eea2e2445588a90592134c1be86a9027620843438abd0b6a16b40ba85d9044e0c5407d406f810a04440328331009e398423c80750b520bcc03780a516a20fdc21d8070814b0bdc0428047049202047608695115610340e88f47093a207402d81750eae29aa037ce61009e021423c80750b520bcc03782491d821a542068d8680df1314730804f010a11e403a85a905e60444032806f16a20d2c5e08e63159901d6730811100ca0cc403a8081014a1ae4038c8a903a6016c3f380710516265442b842306c629c441341d3915202140ee40a580ea0204454834d03b20214730811106620b4405281d303bb3f740458aed10b5074e0278071091e19f42fc82c0814b22a404281d1014a3f7402d8b311f12343c42d40818d9a092203ac1d9009e021423c8e611e5601bc7978b27010200cc0a08e4f00ea236460e82db0b5d02061228b2311e616ba037cf2b009e0214730811100ca0cc4454808103a613141a9806e83a722ac1be813b13a205d2040ce61010a01c40e88fdd046205040e9808083b3013c04284791cc20cc42ec85a502e60bcc1a68b9f05ee22ac0238296825f021408b80a509a604bc0e84117898a0b52088c065112e00f402783310222193422b808508d60dec17b831b022e17640b9834d11561a9c40d89670f5207646cc83db06fa137a0ecc9ab115104460278281172e1e447bc82b31fba0504088817303b207ac16d8d5683b30f142d78e951b2905ce08f8d1e822316a41e28d95081e103424e4065803600a41aa8065048a0f146ca83ed187d0196027846d0f2200a400d83311e560d5468f817313f614041fa81d1009e11b43c881110052006c0ee84c500c905ce00d88ab009e11b43c8811111523a94854817305ee2cec3458bc3101213ac4a186a906fa13144ca8c1f00cb0194160820483a7046419740178eba005a0e8c08509a611d207dc52308c235a441087a709be138455e83010ab2155c07d8bdd07fe31a20e7c461044d056e6ca815a838b203c40989cb157a351c11341bb96ea074a0dcc56d0b3e003c17941b5892a09ac24e41a1964e0482082c30d052501ae2b78de88077068438c801300d6041441f40138076004a0d0c7230e1625f411b82b4832f1bdc6d2845f17b100ae19b822f06b61ccc47581ff05a5) (ReplayFast.packedGroup 6 0xe402584c508d6013c0708aa907223dd4730805e807321f400288a9011a22ac2c5803880a722ac262846b0016013c1318e410761013641280ef108500e602b80051152011c01e800b08ba0cf43538821157a225c22d82c90a4629bc01c803714d2209a017c855123e10540098a4b00da1c6c04b401781820cec697400b8016005c014c8a9000a21f2005c017005e014c455800b008e0134014869d00ce10a440e8057008e00f43b088ab0592064444b80371bee116c5a74029809a005c0178053115600a4185800b007a011c17b832100ba018427a842910361ea402b889700ca0344641808310a90196730830b01123f74045809f00d10186760804f0ada0fac558865280bb0bdc0268017005e014c455803d008e10a402b82c910461bd44528897067a0d7412c883d014e00da029c6cd05a226f41d98be0809b013c28e8053009a22aa029c01700ae305a017c053002e00f4017806709161b34455803980ae071c44b82c9009e041c01bc26f139e027c1e48a81103a206c0b087570f52138426f803f024e0dd437287350072041406c402f80a6005c02b800b007a216c023826f006e1b3434c82f7005d014e00b8057009e14745e3804d95ee1b344de86c6805f011c13780370d9a00bc43e4037912e22ac01b836b103610a2017c047114a09bc0e3802f115600dc42385e10aca257a017c8a504de222c42390310336313c3d9806106620cec19c828306060e74466817717f1002e00b8047007a002c245802911e62364026804f005e194c1858067021a015c0dd845705e6166c0298af70a3a3dd42108331112e21f4598888b10b6211c47f8ee116120f443b287bb129a1c5c07e405380ae0cc444b88ab178e1aa440d819104de0dac01b402f91b2002c245810d11e6011c328805d0b360bc412689bd00ca182c01784430882014a032c01700ba2364005848b021a23cc2cd82f1137a39841b2826d00ae00f4023803680bb39841b2826d11b2002c245810d002e00a4479804d007a011c02b805d006e23f457b82e508b23dd202ec00b05a2011c00b805704da236407c85b5007a0192005c00b04da005c02b86cd11b203e42da803d008e0192005c6cd11e6002c2cd8242801700a447988d9009a013c329830b0d9a00f4023801700ae002c795805d001e0bba026c64f0371002e34888d901f223cc2da8029002e013c00581f1006603740378e6108f20bbc026832880df1b3401e804700ae013c02e830b0ca609b4032c8ab061210a440e881b103e208c3d487e50dea21f44528757112e116c388885b112e159c19e809f15021384692803f02e101761b28b31006f2f1c0e388ab085220743cb8761139602ec67584ad139a244a005c01700ae225c36688ab0d222364479803d008e013c1e682670b660f6c1c2837f0ca6002c17880d11cae071c5e384e70f5200da005c057009e0b9c02e81370586046c056800a80bb014c05681550016046a029c04f096e3f2426689f48053005c02b800d0ade07cc01488f311b22d241bd810d01ba122c366817307d100a600b805703e6225c1a486970d9a22ac291801700ae225c0f983490d2e1b344558d9907b6013c3c883ef00d6115c2b7804713da206c3d484e701a241547bb401780ca014c2ec802908ae11b444b808516923ddc08580d1002e020446c88ab153a36644ef83db193e206a00bc06500520214236801700ca00a40428b4900de22a41be846d112e3ddc06882f708ae01742da868910121dec270405d899e019401480851eee11b46cc8b49021600240178b530c9a01c4016804f093e0a7c09f8983034d005e7bb8b490216005a014c06f00a61764032804f0f2201d40148e6108f2003c7fc80e70b4a047c176805d05ee22ac5e380a10a1e2a9445440a19d82146202ec04f0f2200a403a8049014211e2014c07500ca013c5cb856d05d601742d88379005235ac64c402980ea013c5cb82eb0ada01742d8837907d60f6c3c88029050203440da889700de014c2ec8519010222ac5e384e31b121a9202ec075009e2e5c175806f00a6176403285b5014a35ac20e88d911520df428c8aa300b902960278b97050201d41c8849d092a04241354075809e1e44029806502422e5c14080750b3616641788223167623cc0528393004a175c0c781150bf6186c30e8619093206a433d83b90d81029624e8495022a09aa03ac04f00ca014c0908b9700ea029414e839301e60092052c04f00ca014c0908075172e0a0402d8dd909a60294255402980522392052c24908ee1a545a58b2680eb133c027806500a6043c090406f80a60194027846b0f2201bc03a800f024101d623584c5021d01be037804f08d61e44029806500ea009408b80a501f604867308a8d08f103ee027846b0f2201bc03a8025022e02940298b970ada0e4c1f582811b0e0c8c8148c3f1bb22c9c019809d132a0ecc4558ba1027204ca052c049172e15b41f58fd080eb01bc027846b0f22131403281eb00ea125458980a501e7193c7308379201501d6027806508d6131403780cd063e07ac0118075197a3984472851880eb013c032846b098a01bc066831f03d6008c3c882e100ea1462066c1eb05da0bc43278e61201623941bf820280df013c2358791098a014c032859701e6166c2cc8ccb086a3de423c82f100de009446c8b71019a03ec088c3a30511))) (q (q (ReplayFast.packedGroup 6 0x10c327856d0fce307c816885b15da06ca021c0530bee16ac2e38042804319642fb8bc10d96014c026834f1c663d5c16189a507c2193425180210b55010e2188232801b17dc5e0870d00a601343168043001a15bc03585ad0b563574010c65917821b2c198801b069e38cc7ab82c307520fdc2658021036e181c00540438cb22f04365833100360c2c83b8acd0586022c26584c302aa00cc289844507e240fc3f3834f00a2010c06a884e80870fc41f38a0912d6216c17b81530085014e02885b5009a0efa028c005114d013e5e086b916c101362e18a4f0d9e373c02685c3020217dc00d8119064e086c10a81031d0e15b44f98ea6809b170c36781010bee356c34c8d7d19a205a42078e6a802f005c263404784de0d5c44540438236050a01ec4df007326143d6402f8e822f4a014c0db1e21006600d88971906221200bcf09083205f46fe8e211b2a3a32005c86d17ca198c002883712ca22ea002c039000a02a401e4005807200a4002800b10da00bc455801905f20ccc00b804f105a0694525877518d613744544039801621b419980390ec22f1401788ab0036225c230802903f6010c2bb8710808708f43d140398016006443683330eee329c01c8830807b00144168039856e005a017c017000a013c4458b03155220c200cc029000a215c005886d0666005c0fd804f003222ac00d8aa908c900660148005002e013c5548174800b001400bc029001621b401c88a5149a216a002c00b10da006435084a1005207ec06288a9000a3df4345880f102a1d5c3b086f5007a0ccc42a8293002e00ba01ec00b00321a84062802911523df434588150dea203c3b087570b1613240fd886d009e11ac15f8e2b125a0a4c0bc83331aee38245df805b0326022c128849b198a24ca00cc029001621b400c803d0072082201ec00b005221b454380188073002c02388a90052014c01c88ab009a048c0fd803d098a01440218e2a807b00a4005886d06fa00f40ba404d807200a40058f648073377c0294029807200a40f780608053013c01c8df100522fcc005886d00ae225c43e800508b622a436688ab0a462fb201cc029009a225c01c80051152011c22e845b17e6002c436804f04ee1c4440e805516b61b3446a88aa80ab013444b803908b600a45f9800b10da09dc322876719d90136014800b10da013c00d8057016a11b44558ad9099e22a4022822d009a09dc71f893c80731364014800b009e00e415d8ad90fbe20ac0e38bcf049500e6423800b10da0ccc005886d04ee00a447f875f0ec6259c487815f17e6011c22e8a46805300e443e803900ae225c014805f009e01545ad805700be225c02a865d00ca019c28e8b0f070e0cc441882910536211a033c00b10da0e5c3dd8a0280cb002c4368897115608b429184d70d51015622d800b10da09dc36688ab045a148c5f6820b0d520a4440e88210f2e1d8455e848509060864060849100260db446740398052013c56c8055009a00a40278ad900aa002c02381f50d9a22ac11680391e8d013600588a900ca006c44b804d101e3d9a026c00b10da1d844e58a3d009901961be806480ab133c027800b10da11ac02a8277008e377c45488ab045a31fc49e4055809e00a4267805500bb3f6c59f83a3010e24ca02ac4cf009e11ac2a8811300522e5c159849b00ce01a411887ed0036015402e406980163a2c6ab4067801621b413b804f15b207d428386cd112e02bc45540659156002c1168064807329f401c40658a7e00e2025c0ed023d00a602782bd009600a410e86cd00c301f426982bd009e0754067800b03820f1c66a82a51d1a127a014c04b009e37c436680288097013c554804b001621b445585d3001608b402588ab057a011c0f78f4700ae20744108897178e1e5c55e887d111609a452b85590116016c0a484d50191012e005886d11560af416284cd00961b5c11681ef04ee015c44b8523139e206c3b587a900c2236443e845b09be2fb41ed856114c216ac2d88443167e075c2518a25059d018600f80790455017e4548005001621b4199821280bb22a4002800b10da22ac36b8c19192220aa025c04f008e13241f9403d98de2e8a01cc00b10da09dc47f8bf51872270201bc1670135002e02580371156377c0258037115600f445480390016013c451888b008a229455680bd0f8a20c47cd84cf1be6211a01ec0390016013c01e84070d9a0cc445288a3166209d42fc8846809700dc455801b0072002c027887d000a22a401e840706622fcc4458be716622c2201bc03911160b24005804b115202d444b80390d422f1c2308037007a216a025c04b00160112025c9d9079e00e601c800b0096094c455805f0c0a017402388a9008a066c19e8aad0ebe206c10f405f8096011c454800b008a094c455833d205501760258053808e00a2025c00b08ba00e402988a9007a02d444b804b17e6228c42d88a51662211c832903103363e6c366816f0f8a1f344b18b6702f6304c3a182c108d21b7c0d880a91815014e0058039114622946558846809700e400588a5009622a4002887f19562102025c87d0072002c01e8057112e116c22e8bf310b609bc4af88468073012c42d8039098a013c4c1404b8072012c45484c500a6048c129804280a7002c0ed88970072012c454826f051a0114262846b061e014c406805b0936) (ReplayFast.packedGroup 6 0x186328808501da3b2202cc09b185a025a02bc059018201e4064805100ae22ac4a880f880af27dc249807900fe017c01284c308d60a0402b8077031a00f47cf85890746018422880a500660e245b986470f91032602888ab189a2b22060c07f014f0304064405980a2198c3fb880112862af402c8079014e08b405ec1010211029e02c87f7128601e405e848f092603dc140805700ee3e7c01e801b0ca60e0c1a08447014d02f607a88aa80b31fdc4a1807f00b208b405e80c1932e1a7205ec0e71155029e4008abd0202155a02cc0591bd9028603680c1017a1252031c28116da07ac03282651e56029c0508062821325740bf409f80f2027c593851103ea00bc084815701d6028c1a880ad028d04262b68ead17663a1c1f88f70820f1fdc4a188dd12ba0e02002c2a7030e0012082c50f164e015c0814005800a0a9a081c281176200160c480048203147c291889481fb1a740fa85c3005d03e6291901481eb03e407a40fb98e621c207cc533135d03d644685dd111d03ce33387f712862574455403980fa00e2078c2a701db0a8c0c28030809b11ac026400f863a0a046f68099183a17240ad815500fe00c408d8bb1030a02140078391093903ae2e1831703ea1a545938281214600f403b8004816f2acc7078acc813b03841f28f7517823b1a006c69b08d619642618113001a00c45c8400d9dba0032033cb831075018e7568ea680b31a6c4cb802e80730e5402c400d88d61964261805f00ba00546688189054e00260068008802b1754075400d81c2017c22a84c30cb211ac00a800d0072018403180ed00ce088c34a80f280cf216c02d854b01c2306c02880f510d9018e7cf8cd11721005602f84c30cb200540788cd10312017403083a3172a07241504009803e017c07086cf08aa130c32c846b0976002400a81351cf63c3c19a400980a2130c32c846b097612dc1d187e700be002459f8cd1030e00f2004c4c30cb211ac25d84b707461f9c00f805b04fe216c63880f5013a018c00482a910d9005600f865908d6019c07884bb18e21f9c00a8063016e060c0d1825d0395019e1d18067002a2e5207ac27120e503c65e0865908d6097407881e101d903ce235805f09321a74849805b05ee3b0442d8051122a21b2078c65908d62f0435c86b51c8603b6619877881d700945938499022a1a72073c95d00f201b4350802f135a1a5c34d822300aa100404b40e58c9e15bc2b6846681bf01c42d840dd8106036c5da809481b701cc2b685aa81b3193c2b6809505e503562d585c700e20092067c07100a90326017869a818f025404b40c5878a2c8c01b40c180aa406c04d40bd985a1ce482c8096817713444c840b98986080205ac39f0f021e14510819d0dd502be33087f912ce02ba058c5910e4102be00580b880bb130c02e4023804632ea056c4d901e9002626c8008814f136407840a589b20fea050c4d907ed027e26c854c8137140444b409789fa225a04acff9112d023628288968117142444b40898a1a225a043c0df112d020e0728896810303ac44b40798a0e225a03ac50b112d01ce1fa889680e30fb444b406f9f16225a036c46d112d01a6320819e80bb070402e406788de125a010c6630041019601187da80c711ac058406189860b2a02fc50f190d015e143814a80ab13ec44b40538a06225a026c07f00c50016002902c80870014094403d800a3ae201cc005152500c600282c6805f001436c4029800a1b6a010c0051105006e002865a801b00142c6400b8c1e0134005800d0035000e001895280370014453801b1152197c3fc8967129a163c014887c801b002c02985f7001a15b42d583db00a2006c44b8be71116118401e400d800a0134006909d114d0036026800b00a617dc00681350036225c2fb804d00a6002c00680211116147c016c99f106100860028891026a06ac41b400d800a0034453401986260252006c8a9000a3f6c00d889712d60bdc006801900d63e7c81640198cbe1fe44b3802f1f6500367ed8de7094616b4326856f031608c486b400b806200b42fb8053004201ac18580e900a20134006800b0ada2edc191400d8502242c32c8f7500661b2c68e851d01a2003401c8018801711442fb8053004201ac185800b074a0732005c54900360134289800b004200b485185f700a601ac021802500e636541408bb10546070c0de863680870f9c20f83ad088900c6010802d0bee014c026890b00d6130c0708113077a00ca016c051009a4272010c04d19020142006c01b112e2f0402781f11a3a0bdc2d780d10d160f6c10b84e28017001432c8053009a17dc00d8897001a002c365851d004207c44da85ad0b5e0bdc32783db1a3a034427187ad0f4e262c40986610d1622ea010c04d000a3d0a005c005001a00c402985f7005a18bc0b58659009a006c198834b101608fc7dc864f0ada0fdc0db840b1dee18dc35c9077183e1f9c16382a3001500360028659009a17dc5e086cb066200341d28f750066050409b8c3100420edc1dd907708ae11ac1f084a30086031c02d805115a21bdc4334043800a0b1c196800a804319642fb8bc10d9600341d280330282014c00d80211cc6008c2058410804319642fb86cb1eea014c2d585af1cd6193410889ef0c6d003600286590bee2f04365833100a60134006802100d63dd418584c10116)) (q (ReplayFast.packedGroup 6 0x116c45188a512ae33242468c1303f212443a586e514421c3c392897d0185004e002887c801b1b3c074400780a20004003800b04fe001400688a510fa34f4436865f08b609dc3fc87f71002255c3d5894d11ba2af40098483091a1244010400d8002001c005828d04fe001418e82810132047c452887d0cbe116c3fc87ff0fee20044018957129a243c46e89c9157a1bd4241848d09220034250865905a2013c36583310026008400f8014804319041b68f22802b004c4a0857f0076233c0a882cd071a1c041b0400d88b6120c4ab888b0a3e03bc006889f060e02c2003c00104fe001443e88a30cbe116c3fc87f7129a1ea40fc88dd0906001c702886c800f09fc22d86f700b6228c18e82811a5a031406884e51372320c1ee83df1116147432c8e77006e2d141988013000d0006000805100132b3c455400180a222ac011860f000a0004004822d002a07ec33187f711ba250c3fc89df16d2252443680210f563aa41574009805e008c33187f712860cf42e186a70d52176428e80db00d600240448075004a035476081eb01b1000632f87f90fee250c4e780230c1e00bc019822d10da277c01085c30a3a09dc3d584570056424c044802503fa14bc2968dc10e161d3c294866311c21fdc401825b11ba1bd41b08151000100862ba88db16390056010833d0ff21fdc401894311ba1bd4433907f174628f44f18343068a10bc000870b002900ce2e1800f063a37b41e2808900ea421a00ac1510e9e0052017c051085622aa016c03b032d008e0118050805701d40674023915636cc3fd401f86ce02d200ac3611baa0d7a004c06f018d00160288015000a002442d827f08fe21b413882f90cc224c43fc87f71006237437a886d0eaa28341388d3d003e34940098068803f0be413887550ed60dac3d58a0d052629ec167846909b6034c0ae899f0dce1c7c86c401580a200540428159001209fc0028ec50cc61fdc46e89c9166234fc6a68d170eb1005600480230cb2017c26180e1002a3b047ba87910342007c2e580cc802b017c76080e10986196475e827f002a029404e8e6107220442011c05111160014004885b04fe198c3fb89c91a7e1fdc4e4853108c223743fc8b311a2e2864049804702621eaa00dc6630ff22fcc5f4400d829e2792004c8ab004601444a88dd1003600ac03c8a510722130c24c800d0012017c002809701a23d8402488c1010e15bc0f480a703f608b474382f70bb23054436402b801a198c3fb8943005640244ae402b800a198c3fc800d0fee250c3b58079139e14742118dbf012e0cdc85b400d91560034011ca9d00a201b4042815908ae3b1433187f90fee1ea44a189c90a721dc4352812d16ca2f2c4658023144201040b1400d915601444a88dd10019008e1b784de801b001403c802b005a008c2618a51001a1262011c0230dc500b626880bb09323b0403d80a6805701e4124802f0b861a740088ec0804701e4002851d012e020c053831f1d820e54092401b8a3a1b8a008c0710136003e06e80811d5900365958058800b0014668850f00720014668831d05ee0144006827f00be004400786628023198c40186f512220d7a007c7f713920ccc00d400d800a0c7411682f700a20034007822d17050036006800519a20c74116850f05ee0144036807100aa14744bb800e801b001418e822d05ee01440068ce700cd00360288005063a33441fe82f70cc6200c37a87f712861fe43b5822d001a003e673883a801b273c353852f21060d741af814f0055002603680a109310016002807d038205f40048edd054e05e402886670ffe2294423903119c1002600281c102fa002403e82a7094607d40288061001a01e459385110a1e00bc03181070ccd0016004800f03ea1a4418b851102ae143c593807900a2004408180050c9e09b43258fdb00ba0d94056809f01463b740258e870b56075c0f283f10066047433387f90fee20043b588dd13922af407d849100362c741998a39119e00fc16b401b905203bc43440118012003c0fa8691062e014402d8f9f0ada0044651865900ba3802008c009001e07d434883171f3e123c249805b00f20144017809f01d60e8c00d801121220f5200dc22d0cc21fdc40089430e5a2574059883a801f00340048c1d00a2003c02686671062222c69e87f70122032a006c0fd0013014400d827f1dba002403e84d1038204d46f38179001a2c9c07b81fd030e126c1c88035004615c470040238cce1fe43ff88031146222c452884720621ea437886f508c226e428f81ad0532137c0ca89fc801b070403e80390d3a008c2ea40098012006c76e827f00a20034593850f020a00143258fdb0722015c0f1839900ba199c3ff87f7121e23744e4802d01f5015e05c827e805b353454d888c801b00b434e800d093900b632880f1010900361ca839100ee1752004c01b1dba01440068b2701ee123c02b8659001202dc28e802c801b006c00680568173029421d843d1f39015e65280508037014400d81c102fa379c251805700f203cc030c331168a08b202bc01b0382379c0be84a300a2435c03688ab04522e0a00dc05700362c9c07b80610986126c1c880779fb60012030c01b00ae01e402881050cc608b43fb880112862af405e401b80ae006c25080b88037015c0538061093a0e447ed82a7054600c40c2801b0ef1) (q (ReplayFast.packedGroup 5 0x2fc004827f0b1e000c007c45b00660b2432f896b13c21fe41898311129a259c3d48d2b0d0e102400e86e90f161cdc0958369004d000e001887c801302fc004800b8cc21fe44008abd0fee250c4b38687000220c4455833d0d4e05441d388a48013163c001860f0012198c3fc894d12ce21f43458687041e282c6e580d6801300cc01c80371155000e4ff8001000616f42df88310012222c32f87ff0fee200c487894311ba272437a800b04fe11840478531035e0244156839b006a09e413d8ac7119a09540a6400b8c1e10b2004c003008a001438a88aa80070114001800b11490016019800b0055000e0048045114a01b40198001002a01240078005008600941778041011630da000c0130002000c32f87f90fee20044b387a913922af400840018006000413f88ab0cc61fdc4a18b24802300cc164888b0d0e26e4008868b0a3e118407f8737041e137c20186e88007000400f8033002e00840018023017d000e00080a91156148c32f89770032000c05589ff067e16fc0144021802e128413f88ab10fa197c05587f90fee2004401894d1286237455e86f5084a02a419e86a7005e065a00bc001003e00cc00a802d002e08d463e89ff083216d401086610086011c01187f7094622ac4a181651ba215bc06c400781ca001a017c02f007501268518006808f2ec4003403d807a001a021cd95000d010603f8006805b01f4003401b805e060200ac281000d000600980af005e010c020801b0cc2200c37a87f711ba250c3fc894d002a02a45b48001005901060198041008619843fb8943002a00044ae404391562b3c01f4041800e01f403684d121ae126c045808d072200945d88187012a0192016c9a70d4e2524016403f817e00cc01b8039800e001401c4037800e197c3fb894300660014140806f140e0f14591897f066226041aa86a700a605042ec85a900e6168401b80d4807307cc1bd856f1b2a171406f4037889e001a00bc017000d00d633287f90fee1eac46e89c901c5000e001888080673d34009402f851a001a015c01f0045009e155802680530c9400688ec8047196470c82d11eea0ecc011400180020d1a011c001008500860008f80803f0004014401b8002221200ac001117d004e00088a8802334fc4f28bdd1371003e04685c5002100362de89fe800f0144000909c800b020c5b8800e800301440038001000a0034005885b04fe198c3fc87f71002237455e887d08b62cc4452848d0922345c3a5870f06d605143d5400d800209fc00286a1000e216c00d801308b6128433187f917e61eac00a800d03f5006e123801a802b09bc3318801157a1fdc46e87f9129a) (ReplayFast.packedGroup 2 0x288013017e000c000865f10061bd43fb89c90ffe243c3788009000e09fc0028831108e229444590311b8600340478531029a23b4381819d03321cec00d8ce2801302bc003c0bf0016001c2c78009001e21f2004c03f1155001e0018001006200cc00a89ff12d616d417b80071b220f64251803c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2442250 : (runProg 6 (evenMask 217) (s2442250,get4 s2442250 0) p2442250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h50 h51 h52 h58 h59 h61 h64 h91 h100 h114 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have good : Claims4 f s2442250 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1063 6),(R u6 Z1912 6),Z2846⟩,⟨⟨(R Z468 u66 66),Z4119,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1249 121),Z2126,Z3103⟩,⟨(R u6 Z644 6),Z1486,(R Z2327 u125 125),Z3373⟩,⟨(R (R Z870 u2 2) u50 50),(R u65 Z1681 65),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3644⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3885,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),Z1958,Z2892⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z4139,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R Z1317 u122 122),Z2170,Z3211⟩,⟨(R u7 Z691 7),Z1517,(R u48 Z2384 48),Z3420⟩,⟨(R u51 (R u27 Z916 27) 51),(R u100 Z1773 100),Z2736,Z3718⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4037,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1146 71),(R u71 Z2003 71),(R u57 Z2927 57)⟩,⟨Z567,(R (R Z1422 u91 91) u96 96),Z2222,Z3257⟩,⟨(R u71 Z729 71),(R u27 Z1547 27),Z2420,Z3512⟩,⟨Z991,(R u100 Z1838 100),(R Z2776 u50 50),Z3764⟩⟩,⟨⟨⟨Z431,Z4060,Z431,Z431⟩,Z1196,(R u57 Z2076 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z612,Z1460,(R (R Z2299 u46 46) u61 61),Z3319⟩,⟨(R u1 Z808 1),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2488,Z3575⟩,⟨Z1031,(R Z1874 u5 5),(R u51 Z2811 51),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1071 6),(R u6 Z1924 6),(R Z2855 u115 115)⟩,⟨⟨(R Z473 u66 66),Z4123,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1261 121),(R (R Z2142 u46 46) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z664 70),Z1491,Z2362,Z3380⟩,⟨Z882,Z1687,(R u100 Z2692 100),Z3666⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4018,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1113 7),(R u7 Z1973 7),Z2900⟩,⟨⟨Z527,(R (R Z4151 u50 50) u114 114),Z527,Z527⟩,(R Z1321 u122 122),Z2188,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z700 7),(R Z1529 u96 96),(R u48 Z2388 48),Z3427⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),(R (R Z1798 u67 67) u115 115),Z2745,Z3733⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4043,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),(R u48 Z2019 48),(R u121 Z2937 121)⟩,⟨Z576,Z1428,(R u100 Z2257 100),(R Z3261 u125 125)⟩,⟨Z739,(R u27 Z1553 27),Z2425,Z3521⟩,⟨Z997,(R u100 Z1843 100),Z2787,Z3789⟩⟩,⟨⟨⟨Z440,Z4080,Z440,Z440⟩,(R (R Z1214 u72 72) u96 96),(R u57 Z2083 57),Z3083⟩,⟨Z619,Z1468,Z2303,Z3327⟩,⟨(R u65 Z826 65),(R u1 Z1647 1),(R u57 Z2505 57),Z3589⟩,⟨Z1037,Z1883,Z2815,Z3833⟩⟩⟩,⟨⟨⟨⟨Z141,Z3877,Z141,Z141⟩,(R u70 Z1086 70),(R u70 Z1941 70),Z2862⟩,⟨⟨(R u27 Z484 27),Z4129,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1291 u28 28) u58 58),Z2158,Z3198⟩,⟨(R u70 Z673 70),(R u32 Z1496 32),Z2374,Z3386⟩,⟨(R (R Z897 u66 66) u114 114),(R u100 Z1721 100),Z2713,Z3696⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4025 u50 50) u114 114),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),(R u71 Z1988 71),Z2905⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4160,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3243⟩,⟨(R u7 Z706 7),Z1534,Z2393,Z3441⟩,⟨(R (R Z976 u28 28) u52 52),(R u100 Z1829 100),(R Z2751 u125 125),Z3741⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4047,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1163,(R u100 Z2043 100),(R u121 Z2944 121)⟩,⟨Z580,(R Z1451 u61 61),(R u100 Z2264 100),Z3295⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R Z1582 u91 91) u96 96),(R Z2431 u112 112),Z3550⟩,⟨Z1001,(R u100 Z1847 100),(R Z2800 u114 114),Z3803⟩⟩,⟨⟨⟨Z451,Z4086,Z451,Z451⟩,(R u57 Z1223 57),(R u121 Z2100 121),Z3088⟩,⟨(R Z628 u69 69),(R Z1478 u125 125),Z2309,Z3335⟩,⟨(R u65 Z834 65),(R u1 Z1655 1),(R (R Z2537 u114 114) u115 115),Z3613⟩,⟨Z1045,Z1890,(R u51 Z2823 51),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3881,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1095 70),(R u70 Z1949 70),Z2886⟩,⟨⟨Z501,Z4135,Z501,Z501⟩,Z1298,(R Z2166 u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u70 Z679 70),Z1512,(R Z2379 u112 112),Z3412⟩,⟨(R u51 Z905 51),Z1746,Z2729,Z3712⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4030,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1130 7),(R u71 Z1997 71),Z2909⟩,⟨⟨Z561,Z4164,Z561,Z561⟩,Z1415,Z2218,Z3247⟩,⟨(R u71 Z721 71),(R u32 (R u27 Z1539 27) 32),Z2399,Z3488⟩,⟨Z985,(R u100 Z1834 100),Z2761,Z3759⟩⟩,⟨⟨⟨Z417,Z4054,Z417,Z417⟩,(R u32 Z1181 32),(R u57 Z2067 57),(R u121 Z3037 121)⟩,⟨(R Z601 u5 5),Z1455,Z2276,(R (R Z3315 u96 96) u112 112)⟩,⟨Z792,(R u32 Z1590 32),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3569⟩,⟨Z1008,(R u100 Z1851 100),Z2806,Z3817⟩⟩,⟨⟨⟨Z459,Z4113,Z459,Z459⟩,(R u57 (R u27 Z1231 27) 57),(R u121 Z2107 121),(R Z3099 u122 122)⟩,⟨Z633,(R u32 Z1482 32),Z2320,Z3351⟩,⟨Z845,(R u65 Z1673 65),(R u51 Z2613 51),Z3619⟩,⟨(R Z1054 u69 69),(R Z1901 u69 69),Z2835,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1065 6),(R u6 Z1915 6),Z2847⟩,⟨⟨(R Z469 u66 66),Z4120,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1251 121),(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z3104 u122 122)⟩,⟨(R u6 Z647 6),Z1487,(R Z2328 u125 125),Z3375⟩,⟨Z872,(R u65 Z1682 65),(R (R u51 Z2620 51) u59 59),Z3645⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3886,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),(R u7 Z1962 7),Z2893⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R (R Z4148 u50 50) u114 114),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R Z1318 u122 122),Z2181,Z3231⟩,⟨(R u7 Z694 7),Z1525,(R u48 Z2385 48),Z3422⟩,⟨Z925,(R u100 Z1774 100),Z2738,Z3719⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4038,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1148 71),(R u71 Z2004 71),(R u57 Z2928 57)⟩,⟨Z569,(R (R Z1423 u91 91) u96 96),(R u100 Z2251 100),(R Z3258 u125 125)⟩,⟨(R u71 Z730 71),Z1549,Z2421,Z3515⟩,⟨Z992,(R u100 Z1839 100),Z2781,Z3784⟩⟩,⟨⟨⟨Z433,Z4061,Z433,Z433⟩,Z1202,(R u57 Z2078 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨Z613,Z1462,(R (R Z2300 u46 46) u61 61),Z3320⟩,⟨(R u1 Z811 1),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 (R u51 Z2499 51) 57),Z3577⟩,⟨Z1032,(R Z1875 u5 5),(R u51 Z2812 51),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1073 6),(R u70 Z1935 70),(R Z2857 u115 115)⟩,⟨⟨Z474,(R (R Z4125 u50 50) u114 114),Z474,Z474⟩,(R Z1263 u91 91),Z2150,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R u70 Z667 70),(R u32 Z1492 32),Z2363,Z3382⟩,⟨(R (R Z894 u66 66) u114 114),Z1693,(R u100 Z2693 100),Z3670⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4021,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1116 7),(R u7 Z1976 7),Z2901⟩,⟨⟨Z528,(R (R Z4152 u50 50) u114 114),Z528,Z528⟩,(R u27 Z1333 27),(R (R Z2191 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u7 Z701 7),(R Z1530 u96 96),(R u48 Z2389 48),Z3432⟩,⟨Z952,(R u100 Z1826 100),(R Z2747 u125 125),Z3735⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4044,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1155 71),(R u48 Z2025 48),(R u121 Z2938 121)⟩,⟨Z577,Z1434,(R u100 Z2258 100),(R Z3263 u125 125)⟩,⟨(R u48 (R u32 Z749 32) 48),Z1575,Z2427,Z3522⟩,⟨Z998,(R u100 Z1844 100),Z2788,Z3791⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4081,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1215 u72 72) u96 96),(R u121 Z2093 121),Z3084⟩,⟨Z622,Z1471,Z2304,Z3328⟩,⟨(R u65 Z828 65),(R u1 Z1649 1),(R u57 Z2506 57),Z3591⟩,⟨Z1039,Z1884,(R u51 Z2817 51),Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3878,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u70 Z1089 70),(R u70 Z1944 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u27 Z490 27),Z4130,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1292 u28 28) u58 58),Z2161,Z3199⟩,⟨(R u70 Z674 70),(R u32 Z1497 32),(R Z2376 u112 112),Z3388⟩,⟨Z898,Z1724,(R Z2721 u61 61),Z3707⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4027,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1126 7),(R u71 Z1991 71),Z2906⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4161,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z2196 u59 59),Z3244⟩,⟨(R u71 Z714 71),(R u32 (R u27 Z1535 27) 32),Z2394,Z3443⟩,⟨Z981,(R u100 Z1830 100),(R Z2752 u125 125),Z3756⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4049,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u32 Z1168 32),(R u100 Z2049 100),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z590,(R Z1452 u61 61),Z2265,Z3301⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R Z1583 u91 91) u96 96),(R Z2432 u112 112),Z3563⟩,⟨Z1002,(R u100 Z1848 100),(R Z2801 u114 114),Z3805⟩⟩,⟨⟨⟨Z453,Z4087,Z453,Z453⟩,(R u57 Z1225 57),(R u121 Z2102 121),Z3096⟩,⟨(R Z630 u69 69),(R Z1479 u125 125),Z2311,Z3337⟩,⟨(R u65 Z835 65),(R u1 Z1656 1),(R u51 Z2606 51),Z3614⟩,⟨Z1048,Z1892,(R u51 Z2824 51),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3882,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1097 70),(R u70 Z1950 70),Z2887⟩,⟨⟨Z504,Z4136,Z504,Z504⟩,Z1307,(R Z2167 u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨Z682,Z1513,(R Z2381 u112 112),Z3413⟩,⟨(R u51 (R u27 Z907 27) 51),(R u51 Z1760 51),Z2730,Z3713⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4031,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1139 71),(R u71 Z1999 71),Z2910⟩,⟨⟨Z562,Z4165,Z562,Z562⟩,Z1416,Z2219,Z3254⟩,⟨(R u71 Z723 71),(R u32 (R u27 Z1540 27) 32),Z2401,Z3491⟩,⟨Z986,(R u100 Z1835 100),Z2762,Z3760⟩⟩,⟨⟨⟨Z421,(R (R Z4056 u50 50) u114 114),Z421,Z421⟩,(R Z1186 u8 8),(R u57 Z2070 57),(R (R Z3050 u91 91) u115 115)⟩,⟨(R Z602 u5 5),Z1456,Z2289,(R (R Z3316 u96 96) u112 112)⟩,⟨(R u1 Z795 1),(R u32 Z1601 32),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3570⟩,⟨Z1013,Z1852,(R u51 Z2807 51),Z3823⟩⟩,⟨⟨⟨Z460,Z4114,Z460,Z460⟩,(R u57 (R u27 Z1232 27) 57),(R u121 Z2109 121),(R Z3100 u122 122)⟩,⟨(R u6 Z635 6),(R u32 Z1483 32),(R Z2323 u125 125),Z3352⟩,⟨Z847,(R u65 Z1675 65),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3620⟩,⟨(R Z1055 u69 69),(R Z1902 u69 69),Z2836,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1067 6),(R u6 Z1918 6),(R Z2853 u115 115)⟩,⟨⟨(R Z471 u66 66),Z4121,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u121 Z1252 121),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3158⟩,⟨(R u6 Z650 6),Z1488,Z2360,Z3376⟩,⟨Z873,(R u65 Z1684 65),(R u100 Z2690 100),Z3651⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4015,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1105,(R u7 Z1967 7),Z2896⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R (R Z4149 u50 50) u114 114),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R Z1319 u122 122),Z2183,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z695 7),Z1526,(R u48 Z2386 48),Z3424⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),(R u100 Z1777 100),Z2739,Z3721⟩⟩,⟨⟨⟨Z391,Z4039,Z391,Z391⟩,(R u71 Z1150 71),Z2005,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z574,(R (R Z1424 u91 91) u96 96),Z2252,(R Z3259 u125 125)⟩,⟨(R u71 Z732 71),Z1550,Z2422,Z3517⟩,⟨Z994,(R u100 Z1840 100),Z2782,Z3786⟩⟩,⟨⟨⟨Z434,Z4062,Z434,Z434⟩,(R (R Z1210 u72 72) u96 96),(R u57 Z2080 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨Z616,Z1465,(R (R Z2301 u46 46) u61 61),Z3321⟩,⟨(R u65 Z821 65),Z1640,(R u57 (R u51 Z2502 51) 57),Z3578⟩,⟨Z1034,Z1880,(R u51 Z2813 51),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1074 6),(R u70 Z1938 70),(R Z2858 u115 115)⟩,⟨⟨(R u27 Z480 27),Z4127,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1269,Z2154,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨(R u70 Z668 70),(R u32 Z1493 32),Z2365,Z3384⟩,⟨(R (R Z895 u66 66) u114 114),Z1698,(R (R Z2695 u114 114) u115 115),Z3689⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4022,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),(R u7 Z1977 7),Z2902⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4158,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u27 Z1336 27),(R (R Z2193 u44 44) u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u7 Z703 7),(R Z1531 u96 96),(R u48 Z2390 48),Z3437⟩,⟨(R (R Z973 u28 28) u52 52),(R u100 Z1827 100),(R Z2748 u125 125),Z3737⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4045,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1156 71),(R (R Z2034 u8 8) u36 36),(R u121 Z2942 121)⟩,⟨Z578,Z1449,Z2259,Z3291⟩,⟨(R u32 Z751 32),Z1576,(R Z2429 u112 112),Z3524⟩,⟨Z999,(R u100 Z1845 100),Z2793,Z3792⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z4083 u50 50) u114 114),(R Z443 u2 2),(R Z443 u2 2)⟩,Z1216,(R u121 Z2096 121),Z3085⟩,⟨Z625,(R Z1476 u125 125),Z2306,Z3331⟩,⟨(R u65 Z830 65),(R u1 Z1650 1),(R u121 Z2531 121),Z3593⟩,⟨Z1041,Z1886,(R u51 Z2818 51),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3879,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1091 70),(R u70 Z1946 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u27 Z493 27),Z4131,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1293 u28 28) u58 58),(R Z2164 u122 122),Z3200⟩,⟨(R u70 Z676 70),Z1499,(R Z2377 u112 112),Z3390⟩,⟨(R u27 Z900 27),(R u100 Z1730 100),(R Z2722 u61 61),Z3708⟩⟩,⟨⟨⟨Z368,Z4028,Z368,Z368⟩,(R u7 Z1127 7),(R u71 Z1993 71),Z2907⟩,⟨⟨Z555,Z4162,Z555,Z555⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2214,Z3245⟩,⟨(R u71 Z717 71),(R u32 Z1537 32),Z2395,Z3445⟩,⟨Z982,(R u100 Z1832 100),Z2753,Z3757⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4052,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u32 Z1172 32),(R (R Z2061 u72 72) u112 112),(R u121 Z3026 121)⟩,⟨Z596,(R Z1453 u61 61),(R u100 Z2269 100),(R (R Z3313 u96 96) u112 112)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R (R Z1585 u91 91) u96 96),(R Z2433 u112 112),Z3564⟩,⟨Z1003,(R u100 Z1849 100),(R Z2802 u114 114),Z3806⟩⟩,⟨⟨⟨Z454,Z4088,Z454,Z454⟩,(R u57 Z1226 57),(R u121 Z2104 121),Z3097⟩,⟨(R Z631 u69 69),(R Z1480 u125 125),Z2315,Z3339⟩,⟨(R u65 Z837 65),(R u1 Z1659 1),(R u51 Z2607 51),Z3615⟩,⟨(R Z1051 u69 69),Z1895,Z2830,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3883,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1099 70),(R u70 Z1951 70),Z2889⟩,⟨⟨Z507,Z4137,Z507,Z507⟩,Z1309,(R Z2168 u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨Z686,Z1514,Z2382,Z3415⟩,⟨(R u51 Z911 51),(R u51 Z1763 51),Z2732,Z3715⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4032,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1142 71),(R u71 Z2000 71),Z2911⟩,⟨⟨Z563,Z4166,Z563,Z563⟩,Z1417,Z2220,Z3255⟩,⟨(R u71 Z726 71),(R u32 (R u27 Z1541 27) 32),Z2408,Z3508⟩,⟨Z988,(R u100 Z1836 100),Z2767,Z3762⟩⟩,⟨⟨⟨Z424,Z4058,Z424,Z424⟩,Z1190,(R u57 Z2072 57),Z3052⟩,⟨Z609,Z1457,Z2291,Z3317⟩,⟨(R u1 Z798 1),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3572⟩,⟨Z1022,Z1860,Z2808,Z3825⟩⟩,⟨⟨⟨Z463,(R (R Z4116 u50 50) u114 114),Z463,Z463⟩,(R u57 Z1234 57),Z2112,(R Z3101 u122 122)⟩,⟨(R u6 Z638 6),(R u32 Z1484 32),(R Z2325 u125 125),Z3359⟩,⟨Z856,(R u65 Z1676 65),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3632⟩,⟨Z1057,Z1905,Z2840,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3868,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1069 6),(R u6 Z1921 6),(R Z2854 u115 115)⟩,⟨⟨(R Z472 u66 66),Z4122,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1260 121),(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R u70 Z661 70),Z1490,Z2361,Z3378⟩,⟨Z876,(R u65 Z1685 65),Z2691,Z3661⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4016,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1110,(R u7 Z1968 7),Z2899⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R (R Z4150 u50 50) u114 114),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R Z1320 u122 122),Z2185,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z697 7),(R Z1528 u96 96),(R u48 Z2387 48),Z3425⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1783,Z2742,Z3722⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4041 u50 50) u114 114),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),Z2011,(R u121 Z2936 121)⟩,⟨Z575,(R (R Z1426 u91 91) u96 96),Z2253,(R Z3260 u125 125)⟩,⟨Z735,(R u27 Z1552 27),Z2424,Z3519⟩,⟨Z995,(R u100 Z1841 100),Z2783,Z3787⟩⟩,⟨⟨⟨Z437,Z4079,Z437,Z437⟩,(R (R Z1213 u72 72) u96 96),(R u57 Z2081 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨Z618,Z1466,(R Z2302 u61 61),Z3323⟩,⟨(R u65 Z824 65),(R u1 Z1644 1),(R u57 (R u51 Z2503 51) 57),Z3579⟩,⟨Z1035,Z1881,Z2814,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3876,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1077 6),(R u70 Z1940 70),Z2859⟩,⟨⟨Z481,Z4128,Z481,Z481⟩,Z1275,Z2156,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R u70 Z670 70),(R u32 Z1494 32),Z2372,Z3385⟩,⟨(R (R Z896 u66 66) u114 114),(R (R (R Z1716 u2 2) u36 36) u50 50),Z2700,Z3690⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4023,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1120 7),(R u7 Z1978 7),Z2903⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4159,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z3242⟩,⟨(R u7 Z704 7),(R Z1533 u96 96),(R u48 Z2392 48),Z3439⟩,⟨(R (R Z975 u28 28) u52 52),(R u100 Z1828 100),(R Z2750 u125 125),Z3739⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4046,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1158,Z2040,(R u121 Z2943 121)⟩,⟨Z579,(R Z1450 u61 61),(R u100 Z2263 100),Z3292⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R Z1581 u91 91) u96 96),(R Z2430 u112 112),Z3545⟩,⟨Z1000,(R u100 Z1846 100),Z2794,Z3801⟩⟩,⟨⟨⟨Z450,Z4085,Z450,Z450⟩,(R u57 (R u27 Z1220 27) 57),(R u121 Z2098 121),Z3087⟩,⟨(R Z627 u69 69),(R Z1477 u125 125),Z2307,Z3333⟩,⟨(R u65 Z832 65),(R u1 Z1653 1),(R u121 Z2532 121),Z3596⟩,⟨Z1043,Z1889,(R u51 Z2819 51),Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3880,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1093 70),(R u70 Z1947 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z496 u3 3),(R (R Z4133 u50 50) u114 114),(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1294 u58 58),Z2165,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u70 Z677 70),Z1500,(R Z2378 u112 112),Z3410⟩,⟨(R u51 Z902 51),(R (R Z1744 u66 66) u114 114),Z2727,Z3710⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4029,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1129 7),(R u71 Z1994 71),Z2908⟩,⟨⟨Z556,Z4163,Z556,Z556⟩,(R (R u27 Z1348 27) u59 59),Z2217,Z3246⟩,⟨(R u71 Z720 71),(R u32 Z1538 32),Z2396,Z3446⟩,⟨Z984,(R u100 Z1833 100),Z2755,Z3758⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4053,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u32 Z1178 32),Z2064,(R u121 Z3028 121)⟩,⟨Z599,(R Z1454 u61 61),(R Z2272 u112 112),(R (R Z3314 u96 96) u112 112)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R Z1586 u91 91),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3566⟩,⟨Z1004,(R u100 Z1850 100),(R Z2805 u114 114),Z3816⟩⟩,⟨⟨⟨Z457,Z4089,Z457,Z457⟩,(R u57 (R u27 Z1229 27) 57),(R u121 Z2106 121),Z3098⟩,⟨(R Z632 u69 69),Z1481,Z2317,Z3341⟩,⟨Z840,(R u65 Z1670 65),(R u51 Z2610 51),Z3616⟩,⟨(R Z1053 u69 69),(R Z1900 u69 69),Z2834,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3884,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),Z1952,Z2890⟩,⟨⟨Z513,Z4138,Z513,Z513⟩,Z1312,(R Z2169 u122 122),(R Z3210 u122 122)⟩,⟨(R u7 Z688 7),Z1516,(R u48 Z2383 48),Z3417⟩,⟨(R u51 (R u27 Z913 27) 51),(R (R Z1768 u3 3) u36 36),Z2733,Z3716⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4034,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),(R u71 Z2002 71),(R u57 Z2926 57)⟩,⟨⟨Z566,Z4167,Z566,Z566⟩,Z1421,Z2221,Z3256⟩,⟨(R u71 Z727 71),(R u32 Z1543 32),Z2419,Z3510⟩,⟨Z989,(R u100 Z1837 100),Z2768,Z3763⟩⟩,⟨⟨⟨Z425,Z4059,Z425,Z425⟩,Z1193,(R u57 Z2074 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z610,Z1459,(R (R Z2297 u46 46) u61 61),Z3318⟩,⟨(R u1 Z804 1),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3574⟩,⟨(R Z1027 u5 5),Z1869,Z2810,Z3826⟩⟩,⟨⟨⟨Z466,Z4118,Z466,Z466⟩,(R u57 Z1235 57),Z2117,(R Z3102 u122 122)⟩,⟨(R u6 Z641 6),(R u32 Z1485 32),(R Z2326 u125 125),Z3372⟩,⟨(R (R Z868 u2 2) u50 50),(R u65 Z1679 65),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3641⟩,⟨(R u6 Z1060 6),(R u6 Z1909 6),Z2841,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2442250 ok2442250)
