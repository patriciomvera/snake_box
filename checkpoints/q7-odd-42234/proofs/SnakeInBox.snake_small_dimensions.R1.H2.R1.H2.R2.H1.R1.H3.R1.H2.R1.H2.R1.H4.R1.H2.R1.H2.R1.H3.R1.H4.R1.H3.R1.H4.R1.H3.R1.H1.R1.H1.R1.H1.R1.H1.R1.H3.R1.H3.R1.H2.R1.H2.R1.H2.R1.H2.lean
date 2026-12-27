import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132507057856721) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 3424633) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504349) (lf 52233044189267)) (node (node (lf 385055) (lf 141304224751857) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 12080701492) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644392003) (lf 14967070879)) (node (node (lf 1237015) (lf 3309861) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 125355600674856) (lf 16040452263) (lf 16040452263)) (lf 1044949476249731208) (lf 1612349146315407398)) (node (node (lf 10805813403) (lf 3211601) (lf 10805813403) (lf 10805813403)) (lf 1396146674166186006) (lf 13893198023) (lf 132507057873101))) (node (node (node (lf 1597603) (lf 1859763) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 3408255) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021021) (lf 122610379350219)) (node (node (lf 270353) (lf 3449251) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 16644104312) (lf 102816082649251) (lf 102816082649251)) (lf 97926090784102505085681668) (lf 1585318752055590944)) (node (node (lf 3825410071) (lf 3260721) (lf 3825410071) (lf 3825410071)) (node (lf 797232803100295312) (lf 109963645616186) (lf 797232803100295312) (lf 797232803100295312)) (lf 120410416439491) (lf 1925227)) (node (node (lf 2080595991) (lf 3490139) (lf 2080595991) (lf 2080595991)) (lf 8120639541) (lf 7583965257) (lf 8855504637150434525356))) (node (node (node (lf 1237127) (lf 1711436585126035516) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 11275378728) (lf 783718705347707014) (lf 783718705347707014)) (lf 8523341855) (lf 68725718605909)) (node (node (lf 82814444134824463330082835) (lf 3211535) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009381) (lf 14228267092) (lf 4094009381) (lf 4094009381)) (lf 8412670172896167501956) (lf 1053967672365564066)) (node (node (lf 50029859676187) (lf 3522875) (lf 50029859676187) (lf 50029859676187)) (node (lf 12148170899) (lf 139651399532616) (lf 12148170899) (lf 12148170899)) (lf 7315529805) (lf 131407411962059)) (node (node (lf 1318945) (lf 3408231) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 5704933445) (lf 69826438324303))) (node (node (node (lf 630813) (lf 210015244501054) (lf 630813) (lf 630813)) (node (lf 101716168335497) (lf 16107217008) (lf 101716168335497) (lf 101716168335497)) (lf 4228325425) (lf 139103053717661)) (node (node (lf 83418980732527781374738436) (lf 3490073) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 98966247473176) (lf 4228259887) (lf 4228259887)) (lf 5436416071) (lf 130307766132933)) (node (node (lf 837756402579759250) (lf 3162439) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447589) (lf 136354743648356) (lf 103916265447589) (lf 103916265447589)) (lf 1695823) (lf 59930565189677)) (node (node (lf 3422904355) (lf 3375473) (lf 3422904355) (lf 3422904355)) (lf 103916399583387) (lf 14899789974) (lf 1144045712696787118)))) (node (node (node (node (lf 286739) (lf 141303419314353) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 3539321) (lf 55528894341157) (lf 55528894341157)) (lf 4094074925) (lf 51133398278171)) (node (node (lf 1302673) (lf 141304157634800) (lf 1302673) (lf 1302673)) (node (lf 58827026554915) (lf 13422878792) (lf 58827026554915) (lf 58827026554915)) (lf 15235326147) (lf 17114587295)) (node (node (lf 10256524826167014998022) (lf 3424553) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62125695688749) (lf 138549740404776) (lf 62125695688749) (lf 62125695688749)) (lf 50032947060803) (lf 136904835899593)) (node (node (lf 10805813397) (lf 3227987) (lf 10805813397) (lf 10805813397)) (lf 466997) (lf 16040714439) (lf 130307900350637))) (node (node (node (lf 172037) (lf 141303956185273) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 3539327) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1135011022429913260) (lf 122060556427466)) (node (node (lf 1319057) (lf 3383707) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 17046757502) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907571876035) (lf 6778806339)) (node (node (lf 101715094462613) (lf 3424565) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466419) (lf 128655343566906) (lf 1466419) (lf 1466419)) (lf 981897982156300482) (lf 59930564976683)) (node (node (lf 6375858207) (lf 3440993) (lf 6375858207) (lf 6375858207)) (lf 3825541145) (lf 132505178579145) (lf 1957999))) (node (node (node (lf 40134926082057) (lf 141304224653501) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 12483338298) (lf 1384489) (lf 1384489)) (lf 69823216705583) (lf 8389369941)) (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 15302008932) (lf 11611234469) (lf 11611234469)) (lf 5302198343) (lf 59930162274341)) (node (node (lf 50031738707987) (lf 3375425) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 131955623329876) (lf 1482805) (lf 1482805)) (lf 100344827939109294114947140) (lf 1071986469458690250)) (node (node (lf 270365) (lf 3539303) (lf 270365) (lf 270365)) (lf 32439015923739) (lf 6241820741) (lf 110621361578709332567638062))) (node (node (node (lf 1417361) (lf 141304358887647) (lf 1417361) (lf 1417361)) (node (lf 97318121808009) (lf 16912523388) (lf 97318121808009) (lf 97318121808009)) (lf 1441185969646010416) (lf 1135028616763637916)) (node (node (lf 99516339626131) (lf 3277083) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 119856968712216) (lf 7449468971) (lf 7449468971)) (lf 128106595147973) (lf 1062977070778040516)) (node (node (lf 1286173) (lf 3490121) (lf 1286173) (lf 1286173)) (node (lf 846777897163571364) (lf 136355146301546) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449747535) (lf 62129722662989)) (node (node (lf 11476967587) (lf 3482023) (lf 11476967587) (lf 11476967587)) (lf 102816351084699) (lf 696393) (lf 62129856716849)))) (node (node (node (node (lf 1204357) (lf 8892402629997261095088) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 3391869) (lf 95119098552483) (lf 95119098552483)) (lf 8389107741) (lf 52232909840411)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 14630838362) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1017924579749298371) (lf 6376103969)) (node (node (lf 10671546515) (lf 3195179) (lf 10671546515) (lf 10671546515)) (node (lf 62125695672361) (lf 116560312827956) (lf 62125695672361) (lf 62125695672361)) (lf 12175256455500821782594) (lf 136905372803241)) (node (node (lf 14832345237) (lf 3391829) (lf 14832345237) (lf 14832345237)) (lf 466985) (lf 5436465229) (lf 132507057823949))) (node (node (node (lf 1220741) (lf 16712007864) (lf 1220741) (lf 1220741)) (node (lf 2751782947) (lf 1106053) (lf 2751782947) (lf 2751782947)) (lf 1564735) (lf 120960977551514)) (node (node (lf 1543675923) (lf 3326217) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 11275477032) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 811043)) (node (node (lf 720660063086346376) (lf 3408183) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557187603) (lf 139650460008506) (lf 3557187603) (lf 3557187603)) (lf 1053962173398212802) (lf 13355929156955920744490)) (node (node (lf 12819112095) (lf 3539297) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 1080978823225868432) (lf 62129856929839))) (node (node (node (lf 6198790635083801870468) (lf 140754468831420) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061861) (lf 14228168788) (lf 31339370061861) (lf 31339370061861)) (lf 140200551866543) (lf 68725718556749)) (node (node (lf 1220629) (lf 3195157) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 16107315312) (lf 12685025453) (lf 12685025453)) (lf 13490512067) (lf 13134568224772871192612)) (node (node (lf 120407194837147) (lf 3522881) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363446580124630417428) (lf 125358956118106) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906480331) (lf 1071985919098699946)) (node (node (lf 1335331) (lf 3457387) (lf 1335331) (lf 1335331)) (lf 11584834534455803985946) (lf 14765695172) (lf 140203907735759))) (node (node (node (lf 1679493) (lf 140754603065566) (lf 1679493) (lf 1679493)) (node (lf 101716705222793) (lf 1187847) (lf 101716705222793) (lf 101716705222793)) (lf 1441184869865881632) (lf 8523604059)) (node (node (lf 117108525703317) (lf 3522847) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 136349643374616) (lf 11879702699) (lf 11879702699)) (lf 128107132035269) (lf 1062977070777794724)) (node (node (lf 6241361947) (lf 3293515) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163456660) (lf 138554572243056) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 68726792429645)) (node (node (lf 12013854883) (lf 3391859) (lf 12013854883) (lf 12013854883)) (lf 846779546229620890) (lf 5704851481) (lf 1657386792661942320)))) (node (node (node (node (lf 1335431) (lf 811091) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 3506557) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665325) (lf 12765570287955625000986)) (node (node (lf 1695919) (lf 3293443) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 15704580202) (lf 129204361732267) (lf 129204361732267)) (lf 55531042021443) (lf 761937)) (node (node (lf 13745439023113) (lf 3326251) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318524526761) (lf 131953475846196) (lf 97318524526761) (lf 97318524526761)) (lf 129206509478091) (lf 1117024664621449384)) (node (node (lf 2214846491) (lf 3227993) (lf 2214846491) (lf 2214846491)) (lf 8120639529) (lf 7583965263) (lf 139104127590605))) (node (node (node (lf 188423) (lf 68726792364093) (lf 188423) (lf 188423)) (node (lf 3154436131) (lf 1187973) (lf 3154436131) (lf 3154436131)) (lf 516143) (lf 6241869901)) (node (node (lf 1812127763) (lf 3260685) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 12483436602) (lf 7315234859) (lf 7315234859)) (lf 7822338331541218279556) (lf 15369789635)) (node (node (lf 828750302635262088) (lf 3522871) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959840803) (lf 128656283091016) (lf 3959840803) (lf 3959840803)) (lf 6241755211) (lf 131407546245291)) (node (node (lf 14966579355) (lf 3457381) (lf 14966579355) (lf 14966579355)) (lf 101716906541208) (lf 6107586627) (lf 69826572574767))) (node (node (node (lf 368657) (lf 2089087) (lf 368657) (lf 368657)) (node (lf 10920724719606218145800) (lf 15301910628) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 139650796044446) (lf 121510733455517)) (node (node (lf 29139004497941) (lf 3211543) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 16912621692) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1646665) (lf 128108474425509)) (node (node (lf 102815008776339) (lf 3195205) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716973740197) (lf 138553095848026) (lf 101716973740197) (lf 101716973740197)) (lf 14832738501) (lf 62129722712141)) (node (node (lf 6644080675) (lf 3342701) (lf 6644080675) (lf 6644080675)) (lf 105016045559979) (lf 120960574849172) (lf 1144046262788374734))) (node (node (node (lf 918828892453732484) (lf 140203706269886) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 10201653272) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570601027) (lf 69825364451407)) (node (node (lf 7822122132367603810436) (lf 3522851) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 102265856147496) (lf 11745452199) (lf 11745452199)) (lf 936859236700815496) (lf 196819964149830)) (node (node (lf 4093878293) (lf 3457357) (lf 4093878293) (lf 4093878293)) (node (lf 4228177943) (lf 139654889193596) (lf 4228177943) (lf 4228177943)) (lf 14027448523) (lf 110016824868412175078228012)) (node (node (lf 8338730055520019054755) (lf 3539315) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4094124077) (lf 991257) (lf 141303419363561))))) (node (node (node (node (node (lf 548869) (lf 141303419347153) (lf 548869) (lf 548869)) (node (lf 29140078370853) (lf 3449251) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 52233044189259)) (node (node (lf 647199) (lf 141304291885304) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 12482723847) (lf 1400875) (lf 1400875)) (lf 97322144410151951708749891) (lf 140202699612367)) (node (node (lf 1677910035) (lf 3326245) (lf 1677910035) (lf 1677910035)) (node (lf 16040583343) (lf 128654135607336) (lf 16040583343) (lf 16040583343)) (lf 1663051) (lf 136905372803301)) (node (node (lf 10537361557) (lf 3244369) (lf 10537361557) (lf 10537361557)) (lf 1396149973103722518) (lf 14966972619) (lf 132507057873069))) (node (node (node (lf 873787397950718084) (lf 1851570) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 3441023) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 122610379350171)) (node (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 16912449543) (lf 129204361715875) (lf 129204361715875)) (lf 97926681079912863791333380) (lf 1859683)) (node (node (lf 3825410069) (lf 3309873) (lf 3825410069) (lf 3825410069)) (node (lf 1080961229026328720) (lf 116560715481146) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 129206509461699) (lf 61030211084363)) (node (node (lf 4228112411) (lf 3318163) (lf 4228112411) (lf 4228112411)) (lf 31339638497305) (lf 101553901283135817486237712) (lf 9298240007368015970476))) (node (node (node (lf 1368199) (lf 1711436585126035516) (lf 1368199) (lf 1368199)) (node (lf 92370185240710) (lf 12080021509) (lf 92370185240710) (lf 92370185240710)) (lf 4228341807) (lf 68725718605901)) (node (node (lf 10134659219) (lf 3244303) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 14630469649) (lf 7315234853) (lf 7315234853)) (lf 1630279) (lf 1876069)) (node (node (lf 50029725442067) (lf 3277117) (lf 50029725442067) (lf 50029725442067)) (node (lf 12550824099) (lf 119860995244116) (lf 12550824099) (lf 12550824099)) (lf 6241755205) (lf 131407411962027)) (node (node (lf 2214846489) (lf 3424615) (lf 2214846489) (lf 2214846489)) (lf 34638710399027) (lf 5704933397) (lf 69826438324271))) (node (node (node (lf 630829) (lf 1720444884026638398) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 16643981317) (lf 128105521160359) (lf 128105521160359)) (lf 4228259873) (lf 1135028616763703500)) (node (node (lf 86321931657363) (lf 3162395) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 102264782405656) (lf 7449485359) (lf 7449485359)) (lf 4899528713) (lf 130307766132901)) (node (node (lf 981871590655615122) (lf 3211591) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447573) (lf 138553766936676) (lf 103916265447573) (lf 103916265447573)) (lf 5436465227) (lf 68726792478797)) (node (node (lf 6644129827) (lf 3408241) (lf 6644129827) (lf 6644129827)) (lf 105015911276715) (lf 1818774) (lf 1974385)))) (node (node (node (node (lf 548883) (lf 132506789224625) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 3187075) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4094074909) (lf 51133398212635)) (node (node (lf 1433745) (lf 3162371) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 14227767303) (lf 58827831894059) (lf 58827831894059)) (lf 13624729795) (lf 1144036915530023070)) (node (node (lf 87421443301523) (lf 3457321) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719401) (lf 139649252048936) (lf 3288719401) (lf 3288719401)) (lf 58829979623499) (lf 136904835899561)) (node (node (lf 12684894365) (lf 3277139) (lf 12684894365) (lf 12684894365)) (lf 3825639465) (lf 16040845519) (lf 139104127639757))) (node (node (node (lf 303109) (lf 17181909224) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 57349) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1135011022429913244) (lf 999920078253801626)) (node (node (lf 1450129) (lf 3178761) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 10200743953) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 6778806307)) (node (node (lf 101715094462601) (lf 3473717) (lf 101715094462601) (lf 101715094462601)) (node (lf 434227) (lf 131953878499386) (lf 434227) (lf 434227)) (lf 1053955576194228418) (lf 61030076801067)) (node (node (lf 86441664369572614550798358) (lf 3473761) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8120639529) (lf 941365585509941392) (lf 7584211051))) (node (node (node (lf 79790579942186610048679940) (lf 141304224522429) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 13422362629) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705567) (lf 6241820701)) (node (node (lf 12013723795) (lf 3391763) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 15704342545) (lf 12684992683) (lf 12684992683)) (lf 5302181955) (lf 1603340847750594628)) (node (node (lf 10404224882845128286226) (lf 3408193) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834789) (lf 136353669906516) (lf 33538661834789) (lf 33538661834789)) (lf 14027432139) (lf 1071986469458690218)) (node (node (lf 270361) (lf 3359083) (lf 270361) (lf 270361)) (lf 94902964506261946789871642) (lf 5704818709) (lf 140203907735787))) (node (node (node (lf 1679505) (lf 141304358887615) (lf 1679505) (lf 1679505)) (node (lf 101716168319113) (lf 17046683653) (lf 101716168319113) (lf 101716168319113)) (lf 1441185969646010400) (lf 1135028616360984732)) (node (node (lf 117108525670547) (lf 3391773) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 125354526933016) (lf 4228243495) (lf 4228243495)) (lf 110514274869385) (lf 1062977070778040484)) (node (node (lf 2214830107) (lf 3162443) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571348) (lf 138554169589866) (lf 846777897163571348) (lf 846777897163571348)) (lf 5302214727) (lf 62129722662957)) (node (node (lf 12013838499) (lf 3506545) (lf 12013838499) (lf 12013838499)) (lf 855787295844221098) (lf 991317) (lf 62129722499121)))) (node (node (node (node (lf 1335429) (lf 9445818464107209818288) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 3416479) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 50033349713947)) (node (node (lf 1695879) (lf 3227907) (lf 1695879) (lf 1695879)) (node (lf 10994736881380318609451) (lf 15301640199) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1613893) (lf 778321)) (node (node (lf 711652314142883974) (lf 3244331) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7583703085) (lf 119858847760436) (lf 7583703085) (lf 7583703085)) (lf 12175328513094859710530) (lf 132506789159081)) (node (node (lf 14832607389) (lf 3424597) (lf 14832607389) (lf 14832607389)) (lf 466969) (lf 62127843434573) (lf 132507057823917))) (node (node (node (lf 1351813) (lf 140754200363192) (lf 1351813) (lf 1351813)) (node (lf 3154452519) (lf 139269) (lf 3154452519) (lf 3154452519)) (lf 516155) (lf 122060489179290)) (node (node (lf 1812111379) (lf 3178765) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 12080021521) (lf 3288703019) (lf 3288703019)) (lf 125907840344261) (lf 7181459523)) (node (node (lf 828750302635278484) (lf 3424567) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 483379) (lf 116561655005256) (lf 483379) (lf 483379)) (lf 1679437) (lf 13355938164155175485482)) (node (node (lf 14966595743) (lf 3375461) (lf 14966595743) (lf 14966595743)) (lf 136901614280873) (lf 6107603027) (lf 8523751535))) (node (node (node (lf 7379382255801213173892) (lf 140754468700348) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724719606218145828) (lf 14630469637) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200551866527) (lf 68725718556701)) (node (node (lf 29138736029715) (lf 3227925) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 16643981329) (lf 12684992677) (lf 12684992677)) (lf 13893181639) (lf 1603340847750348836)) (node (node (lf 102814874558611) (lf 3547567) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464594523139899412) (lf 128657491050586) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432133) (lf 1941613)) (node (node (lf 2617548835) (lf 3178861) (lf 2617548835) (lf 2617548835)) (lf 11584825526706189451290) (lf 120960574849172) (lf 140203907735727))) (node (node (node (lf 1417373) (lf 140754603065534) (lf 1417373) (lf 1417373)) (node (lf 128104984289417) (lf 1105937) (lf 128104984289417) (lf 128104984289417)) (lf 1597507) (lf 6376087583)) (node (node (lf 117110136316053) (lf 3359011) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 138548666662936) (lf 11879702695) (lf 11879702695)) (lf 114912455598217) (lf 7449894951)) (node (node (lf 2214830101) (lf 3342667) (lf 2214830101) (lf 2214830101)) (node (lf 4228325415) (lf 139654083887216) (lf 4228325415) (lf 4228325415)) (lf 7449731143) (lf 68726792429613)) (node (node (lf 15235080355) (lf 3424627) (lf 15235080355) (lf 15235080355)) (lf 855786745484361882) (lf 8120868889) (lf 1657386792527724592)))) (node (node (node (node (lf 1597575) (lf 811059) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 3539325) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665309) (lf 12765570287955624935450)) (node (node (lf 927837191354318982) (lf 3326211) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 16107044871) (lf 102815948431523) (lf 102815948431523)) (lf 55530505183301) (lf 761889)) (node (node (lf 1677910037) (lf 3178801) (lf 1677910037) (lf 1677910037)) (node (lf 132503030849709) (lf 136351522422836) (lf 132503030849709) (lf 132503030849709)) (lf 120410282221763) (lf 1080992018976014504)) (node (node (lf 2214846487) (lf 3359067) (lf 2214846487) (lf 2214846487)) (lf 8120639513) (lf 5436448841) (lf 139104127590573))) (node (node (node (lf 319495) (lf 208915598770268) (lf 319495) (lf 319495)) (node (lf 319523) (lf 10200743941) (lf 319523) (lf 319523)) (lf 516127) (lf 8389369947)) (node (node (lf 5570224147) (lf 3293453) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 13422362641) (lf 3288703013) (lf 3288703013)) (lf 8412634141899923931268) (lf 15369789603)) (node (node (lf 1269787) (lf 3359035) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 131954818023496) (lf 3959840787) (lf 3959840787)) (lf 7315497035) (lf 130307900334283)) (node (node (lf 12819095703) (lf 3506533) (lf 12819095703) (lf 12819095703)) (lf 136351858458792) (lf 6107586579) (lf 8523735147))) (node (node (node (lf 630801) (lf 69826438225983) (lf 630801) (lf 630801)) (node (lf 10920724719606218129416) (lf 15704342533) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 139650795946142) (lf 139103053766861)) (node (node (lf 46732801155093) (lf 3227927) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 17046683665) (lf 1433647) (lf 1433647)) (lf 44535120453701) (lf 130307497681093)) (node (node (lf 120407194820755) (lf 3227973) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973740181) (lf 139652607492186) (lf 101716973740181) (lf 101716973740181)) (lf 15906480325) (lf 62129722712109)) (node (node (lf 2886000675) (lf 3285391) (lf 2886000675) (lf 2886000675)) (lf 105016045559963) (lf 120960574849172) (lf 1144046262788374702))) (node (node (node (lf 253969) (lf 141304359002361) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 11274616839) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644342851) (lf 69825364451359)) (node (node (lf 7822230218758660702340) (lf 3178789) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226795) (lf 109962437656616) (lf 12819226795) (lf 12819226795)) (lf 8560226109437932765320) (lf 196819964149798)) (node (node (lf 6241361941) (lf 3490125) (lf 6241361941) (lf 6241361941)) (lf 11437260579666500304918) (lf 14027448519) (lf 110016824881924623227781164)) (node (node (lf 1351717) (lf 3252619) (lf 1351717) (lf 1351717)) (lf 4094124061) (lf 8120770585) (lf 132507192074417))))) (node (node (node (node (node (lf 286727) (lf 141303419347121) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 3473785) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860077) (lf 52233044189211)) (node (node (lf 647215) (lf 141304291885296) (lf 647215) (lf 647215)) (node (lf 58827026571307) (lf 12483354682) (lf 58827026571307) (lf 58827026571307)) (lf 13356277955) (lf 140202699612319)) (node (node (lf 2080579607) (lf 3375401) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715651750) (lf 131952670539816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 43435877294147) (lf 132506789388489)) (node (node (lf 12684861595) (lf 3342673) (lf 12684861595) (lf 12684861595)) (lf 1396149972701069334) (lf 16040714443) (lf 139104127639781))) (node (node (node (lf 1089541) (lf 2039929) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 3473791) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971869) (lf 121510733373595)) (node (node (lf 663569) (lf 3514795) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 16912539772) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342723) (lf 827491)) (node (node (lf 84626873552489231146975240) (lf 3375413) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1080961229026295952) (lf 119859250413626) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 129207314800843) (lf 61030211084331)) (node (node (lf 6375596059) (lf 3375457) (lf 6375596059) (lf 6375596059)) (lf 66524279119913) (lf 132505178595533) (lf 9298226494919463764140))) (node (node (node (lf 1630343) (lf 1711436585126035516) (lf 1630343) (lf 1630343)) (node (lf 95668787273862) (lf 12080685108) (lf 95668787273862) (lf 95668787273862)) (lf 4228341791) (lf 68725718605853)) (node (node (lf 10403094675) (lf 3260687) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 14630920282) (lf 7315365933) (lf 7315365933)) (lf 43435608825923) (lf 59930162520101)) (node (node (lf 50031738724379) (lf 3309885) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824083) (lf 125358553464916) (lf 12550824083) (lf 12550824083)) (lf 7315497029) (lf 131407411765419)) (node (node (lf 270367) (lf 3457383) (lf 270367) (lf 270367)) (lf 33539064487963) (lf 51132995624981) (lf 8523735119))) (node (node (node (lf 9887797121271134814212) (lf 1720444884026638398) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402121) (lf 16644087928) (lf 128104447402121) (lf 128104447402121)) (lf 4094107697) (lf 995415378645057692)) (node (node (lf 99516071190675) (lf 3195163) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 109961363914776) (lf 3154468903) (lf 3154468903)) (lf 12101424440460528091144) (lf 128108474179749)) (node (node (lf 981886983952629915) (lf 3227975) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101716973625493) (lf 139653278580836) (lf 101716973625493) (lf 101716973625493)) (lf 5436465223) (lf 68726792478765)) (node (node (lf 87650737709102135901454371) (lf 3441009) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015911276699) (lf 1622166) (lf 62129856946257)))) (node (node (node (node (lf 548899) (lf 9445818464107210014928) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 3219847) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8389107765) (lf 52232909905995)) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 14228185172) (lf 58827831861283) (lf 58827831861283)) (lf 15235342531) (lf 778333)) (node (node (lf 10268893331) (lf 3522857) (lf 10268893331) (lf 10268893331)) (node (lf 7583703087) (lf 102266661453876) (lf 7583703087) (lf 7583703087)) (lf 58829979639883) (lf 128108474212521)) (node (node (lf 14832378013) (lf 3342675) (lf 14832378013) (lf 14832378013)) (lf 3825639449) (lf 8781650092566125297862) (lf 139104127639725))) (node (node (node (lf 565253) (lf 140754200363192) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 1105925) (lf 1368103) (lf 1368103)) (lf 1135011022429847708) (lf 122060556427418)) (node (node (lf 1712273) (lf 3211529) (lf 1712273) (lf 1712273)) (node (lf 1053944578930204834) (lf 10201735192) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125907840311491) (lf 876643)) (node (node (lf 101715094446217) (lf 3522869) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (lf 1053962173398221003) (lf 13355938164705535475786)) (node (node (lf 10805829787) (lf 3490145) (lf 10805829787) (lf 10805829787)) (lf 8120639513) (lf 1080978823360118928) (lf 69826572574827))) (node (node (node (lf 79791760533807327459983364) (lf 139104127525053) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 13422862408) (lf 31338833174565) (lf 31338833174565)) (lf 8523341871) (lf 8389369933)) (node (node (lf 12013756563) (lf 3522835) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 15704662122) (lf 15906218155) (lf 15906218155)) (lf 12027628456416746422278) (lf 1603340847750594596)) (node (node (lf 10404368998033204142098) (lf 3440961) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 138552693194836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 88521290514576) (lf 3391851) (lf 88521290514576) (lf 88521290514576)) (lf 11584834534455804051498) (lf 12544200348022960848916) (lf 132507192090831))) (node (node (node (lf 1286277) (lf 141304358756543) (lf 1286277) (lf 1286277)) (node (lf 128105521160357) (lf 17046741118) (lf 128105521160357) (lf 128105521160357)) (lf 1441185969645944864) (lf 1826911)) (node (node (lf 117110136283283) (lf 3490077) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 128653061865496) (lf 7449468967) (lf 7449468967)) (lf 114912455614601) (lf 1044961022799544484)) (node (node (lf 1946378261) (lf 3195211) (lf 1946378261) (lf 1946378261)) (node (lf 828761849185206420) (lf 139653681234026) (lf 828761849185206420) (lf 828761849185206420)) (lf 6375989323) (lf 68727060930637)) (node (node (lf 15235063971) (lf 3539313) (lf 15235063971) (lf 15235063971)) (lf 855787295844221082) (lf 696345) (lf 1657386792662171728)))) (node (node (node (node (lf 1597573) (lf 9445818464106941382832) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 3441021) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810909) (lf 12765570287955625001034)) (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (node (lf 96218878664867) (lf 15301927012) (lf 96218878664867) (lf 96218878664867)) (lf 55530236715075) (lf 778273)) (node (node (lf 1253401) (lf 3260715) (lf 1253401) (lf 1253401)) (node (lf 7583703081) (lf 125356405981236) (lf 7583703081) (lf 7583703081)) (lf 113813212455107) (lf 136904835670185)) (node (node (lf 8117414157133615939732) (lf 3490133) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 991289) (lf 5436465225) (lf 139104396091597))) (node (node (node (lf 1613957) (lf 140754200363192) (lf 1613957) (lf 1613957)) (node (lf 3154452519) (lf 1187845) (lf 3154452519) (lf 3154452519)) (lf 4228341791) (lf 1810525)) (node (node (lf 3422724115) (lf 3195149) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 12080783412) (lf 3020251173) (lf 3020251173)) (lf 125908377215173) (lf 7181459491)) (node (node (lf 828746454143238280) (lf 3473719) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417827) (lf 119860189937736) (lf 417827) (lf 417827)) (lf 5436448843) (lf 131407546245347)) (node (node (lf 10671579287) (lf 3391845) (lf 10671579287) (lf 10671579287)) (lf 136901614280857) (lf 5704933443) (lf 7584211023))) (node (node (node (lf 7379454313395251101828) (lf 139104060407996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920688686960707141640) (lf 14630821978) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 105015844126878) (lf 121510733455565)) (node (node (lf 29139004465171) (lf 3277077) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218149) (lf 16644186232) (lf 15906218149) (lf 15906218149)) (lf 13893165251) (lf 130307766132963)) (node (node (lf 120407060603027) (lf 3424579) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608667668) (lf 131956025983066) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832771277) (lf 62129722712165)) (node (node (lf 2885984291) (lf 3195245) (lf 2885984291) (lf 2885984291)) (lf 11584834533905444192282) (lf 14765695124) (lf 140203773485263))) (node (node (node (lf 1679517) (lf 140754602934462) (lf 1679517) (lf 1679517)) (node (lf 128105521160329) (lf 1187975) (lf 128105521160329) (lf 128105521160329)) (lf 4765294659) (lf 8523604047)) (node (node (lf 117110136348821) (lf 3391779) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 139648178307096) (lf 12819243183) (lf 12819243183)) (lf 128106595131529) (lf 6644359207)) (node (node (lf 4093911069) (lf 3391821) (lf 4093911069) (lf 4093911069)) (node (lf 4228276263) (lf 138555109113976) (lf 4228276263) (lf 4228276263)) (lf 7449862223) (lf 110016382146554406048989228)) (node (node (lf 12013887651) (lf 3473779) (lf 12013887651) (lf 12013887651)) (lf 1548349) (lf 991305) (lf 132507192107241)))) (node (node (node (node (lf 1335443) (lf 679987) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 3359103) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021045) (lf 12765561280206010400794)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 129204227498147) (lf 16107233392) (lf 129204227498147) (lf 129204227498147)) (lf 55531042054213) (lf 6241787937)) (node (node (lf 2214797335) (lf 3211569) (lf 2214797335) (lf 2214797335)) (node (lf 132503030849705) (lf 138550545711156) (lf 132503030849705) (lf 132503030849705)) (lf 129206375243971) (lf 1117020815994978472)) (node (node (lf 4228128799) (lf 3391835) (lf 4228128799) (lf 4228128799)) (lf 3825639465) (lf 62127843418185) (lf 9298240007368016167116))) (node (node (node (lf 581639) (lf 208915598770236) (lf 581639) (lf 581639)) (node (lf 385063) (lf 10201636888) (lf 385063) (lf 385063)) (lf 1040447) (lf 6241869853)) (node (node (lf 3422773267) (lf 3326221) (lf 3422773267) (lf 3422773267)) (node (lf 4094042157) (lf 13422960712) (lf 4094042157) (lf 4094042157)) (lf 8412670170696942895236) (lf 15772442819)) (node (node (lf 17044376608787) (lf 3391803) (lf 17044376608787) (lf 17044376608787)) (node (lf 12550840499) (lf 136352864600136) (lf 12550840499) (lf 12550840499)) (lf 5436448837) (lf 130307900334251)) (node (node (lf 14966579351) (lf 3539301) (lf 14966579351) (lf 14966579351)) (lf 136351858458776) (lf 12470404363979179180050) (lf 7449960527))) (node (node (node (lf 368645) (lf 210015244632158) (lf 368645) (lf 368645)) (node (lf 101716168335525) (lf 15704563818) (lf 101716168335525) (lf 101716168335525)) (lf 1144019321196232862) (lf 139103053766813)) (node (node (lf 46732801187861) (lf 3277079) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 17046839422) (lf 3288719403) (lf 3288719403)) (lf 4899528773) (lf 130307497681061)) (node (node (lf 120409073901723) (lf 3293509) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996995733) (lf 128658162139236) (lf 103915996995733) (lf 103915996995733)) (lf 15906611405) (lf 68726792478821)) (node (node (lf 3422871587) (lf 3309935) (lf 3422871587) (lf 3422871587)) (lf 103916399648939) (lf 14966907031) (lf 1080995317913600174))) (node (node (node (lf 385041) (lf 141304359002353) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 11275395112) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033746499) (lf 14967070927)) (node (node (lf 7822230220957683957892) (lf 3195173) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 116559507521576) (lf 16040452267) (lf 16040452267)) (lf 1044945627757707400) (lf 196819158614054)) (node (node (lf 6241624093) (lf 3490127) (lf 6241624093) (lf 6241624093)) (lf 1396149973103820838) (lf 14966989007) (lf 132507057873125)) (node (node (lf 29139809902627) (lf 3375481) (lf 29139809902627) (lf 29139809902627)) (lf 8389107771) (lf 1549304248150851608) (lf 141303419363537))))) (node (node (node (node (node (lf 548871) (lf 141303419314385) (lf 548871) (lf 548871)) (node (lf 55528894308389) (lf 3506553) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860061) (lf 51133398278219)) (node (node (lf 9961593105864873607174) (lf 141304291852528) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 13422362631) (lf 58827831877675) (lf 58827831877675)) (lf 13624713411) (lf 17114587343)) (node (node (lf 2080563219) (lf 3408169) (lf 2080563219) (lf 2080563219)) (node (lf 1450033) (lf 136350717116456) (lf 1450033) (lf 1450033)) (lf 50033081294923) (lf 132506789388457)) (node (node (lf 14832345243) (lf 3162451) (lf 14832345243) (lf 14832345243)) (lf 1515577) (lf 14966972615) (lf 130307900350669))) (node (node (node (lf 73733) (lf 25233924152) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 3506559) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 851282596235411612) (lf 122610245001371)) (node (node (lf 1187977) (lf 3547567) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 17046683655) (lf 129205167022243) (lf 129205167022243)) (lf 117111478853827) (lf 7181475939)) (node (node (lf 84122774184073) (lf 3391797) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080961228892078224) (lf 125356808634426) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 129207314768067) (lf 59930565173291)) (node (node (lf 6375596055) (lf 3408225) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 132505178595529) (lf 9298240007367613317292))) (node (node (node (lf 1122313) (lf 141304224653533) (lf 1122313) (lf 1122313)) (node (lf 95668720124038) (lf 12482723845) (lf 95668720124038) (lf 95668720124038)) (lf 8523341883) (lf 6241820749)) (node (node (lf 12013707411) (lf 3293455) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 15301640209) (lf 11879686315) (lf 11879686315)) (lf 4899528771) (lf 55531981545509)) (node (node (lf 50031738740763) (lf 3350935) (lf 50031738740763) (lf 50031738740763)) (node (lf 837768498751226002) (lf 128657088397396) (lf 837768498751226002) (lf 837768498751226002)) (lf 7315628109) (lf 129207851638955)) (node (node (lf 2214830105) (lf 3506535) (lf 2214830105) (lf 2214830105)) (lf 33539064422427) (lf 46734814781461) (lf 8523735087))) (node (node (node (lf 1286289) (lf 1720444884026638398) (lf 1286289) (lf 1286289)) (node (lf 101716705222821) (lf 16912449541) (lf 101716705222821) (lf 101716705222821)) (lf 4094042145) (lf 1135028616763703452)) (node (node (lf 117108257235091) (lf 3244315) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 116558433779736) (lf 4228243499) (lf 4228243499)) (lf 114912455614661) (lf 130307497435301)) (node (node (lf 981886983818403986) (lf 3342663) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996881045) (lf 131957099724906) (lf 103915996881045) (lf 103915996881045)) (lf 6376005711) (lf 68727060930661)) (node (node (lf 11208532131) (lf 3457393) (lf 11208532131) (lf 11208532131)) (lf 105015911211163) (lf 14899789974) (lf 62129856946225)))) (node (node (node (node (lf 9518817198302440767492) (lf 9445818464107210014896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044026257412) (lf 3375485) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 8389107757) (lf 52232909905947)) (node (node (lf 1302663) (lf 3195139) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 14630469639) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235375299) (lf 6376104017)) (node (node (lf 10671562903) (lf 3162411) (lf 10671562903) (lf 10671562903)) (node (lf 3288703017) (lf 109963242962996) (lf 3288703017) (lf 3288703017)) (lf 58829979607107) (lf 136905372803273)) (node (node (lf 12684861589) (lf 3375445) (lf 12684861589) (lf 12684861589)) (lf 8120639541) (lf 1712209) (lf 139104396091621))) (node (node (node (lf 1122437) (lf 17181909176) (lf 1122437) (lf 1122437)) (node (lf 2751782947) (lf 1089543) (lf 2751782947) (lf 2751782947)) (lf 1135011022027194524) (lf 999920078253801626)) (node (node (lf 1204243) (lf 3227913) (lf 1204243) (lf 1204243)) (node (lf 1053944579064422562) (lf 11274616849) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377182403) (lf 811075)) (node (node (lf 6789122479188201341064) (lf 3359031) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187619) (lf 138550948364346) (lf 3557187619) (lf 3557187619)) (lf 1053962173263995074) (lf 13355938164705535475754)) (node (node (lf 10805829783) (lf 3514795) (lf 10805829783) (lf 10805829783)) (lf 66524279021593) (lf 1080978823360086160) (lf 62129856929871))) (node (node (node (lf 110512261243017) (lf 140754468831452) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061863) (lf 14227767301) (lf 31339370061863) (lf 31339370061863)) (lf 8523341855) (lf 8389369885)) (node (node (lf 801725406134829203) (lf 3178773) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686309) (lf 16107044881) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 1603336999258325028)) (node (node (lf 102815008792731) (lf 3473729) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782356) (lf 139652204838996) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738507) (lf 1062978719843958954)) (node (node (lf 88521290481808) (lf 3441003) (lf 88521290481808) (lf 88521290481808)) (lf 11584834534455804051482) (lf 121510330671253) (lf 132507192090799))) (node (node (node (lf 1417349) (lf 140203773386943) (lf 1417349) (lf 1417349)) (node (lf 128104447385737) (lf 139271) (lf 128104447385737) (lf 128104447385737)) (lf 1441185969377509408) (lf 6376087631)) (node (node (lf 99516339658901) (lf 3359007) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 131951596797976) (lf 7449600047) (lf 7449600047)) (lf 128106595147913) (lf 1062975421309026468)) (node (node (lf 4093878299) (lf 3244363) (lf 4093878299) (lf 4093878299)) (node (lf 846776247694688404) (lf 136355548954736) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449731147) (lf 68727060930605)) (node (node (lf 11476983971) (lf 3359091) (lf 11476983971) (lf 11476983971)) (lf 855787295844155546) (lf 8120868937) (lf 1657386792662171696)))) (node (node (node (node (lf 1204359) (lf 9445818463007429755056) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 3473789) (lf 99517413499043) (lf 99517413499043)) (lf 95509714816837451367415836) (lf 104575551798932480008470554)) (node (node (lf 1695903) (lf 3260675) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 15704342535) (lf 102816082665643) (lf 102816082665643)) (lf 55530505150531) (lf 6376005665)) (node (node (lf 18143619768341) (lf 3309867) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494582086001678942224) (lf 128654940913716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410416455883) (lf 1117024664621449416)) (node (node (lf 1302559) (lf 3211609) (lf 1302559) (lf 1302559)) (lf 3825541145) (lf 62127843434569) (lf 139104396091565))) (node (node (node (lf 73735) (lf 2072701) (lf 73735) (lf 73735)) (node (lf 335911) (lf 1089553) (lf 335911) (lf 335911)) (lf 8523341883) (lf 6241869909)) (node (node (lf 5570207763) (lf 3244301) (lf 5570207763) (lf 5570207763)) (node (lf 4094009387) (lf 12482723857) (lf 4094009387) (lf 4094009387)) (lf 125908377247941) (lf 15772459235)) (node (node (lf 828750302635278472) (lf 3506487) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 417811) (lf 125357748158536) (lf 417811) (lf 417811)) (lf 5167996997) (lf 131407546245323)) (node (node (lf 12819095707) (lf 3424613) (lf 12819095707) (lf 12819095707)) (lf 136901614182553) (lf 5704933395) (lf 7584210991))) (node (node (node (lf 237585) (lf 1153060608667254972) (lf 237585) (lf 237585)) (node (lf 10920724715757726105608) (lf 15301640197) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 139650796044462) (lf 139103053766869)) (node (node (lf 46732801122323) (lf 3293461) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 16912449553) (lf 15906349229) (lf 15906349229)) (lf 927851487757353094) (lf 128108474425541)) (node (node (lf 120409073885339) (lf 3178821) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447603) (lf 136354072559706) (lf 103916265447603) (lf 103916265447603)) (lf 15906513101) (lf 68727060930667)) (node (node (lf 3422855203) (lf 3309933) (lf 3422855203) (lf 3422855203)) (lf 105016045559987) (lf 14295793812) (lf 140203773485231))) (node (node (node (lf 1679533) (lf 1153061708313116862) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 10200743943) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 8523603999)) (node (node (lf 6641530511650192507012) (lf 3457315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 98967321215016) (lf 16040468655) (lf 16040468655)) (lf 1044949476249747652) (lf 7449665575)) (node (node (lf 6241394717) (lf 3440973) (lf 6241394717) (lf 6241394717)) (node (lf 3422871575) (lf 139654620758136) (lf 3422871575) (lf 3422871575)) (lf 100949364644900102929465414) (lf 110016824881924623630434348)) (node (node (lf 15235113123) (lf 3506547) (lf 15235113123) (lf 15235113123)) (lf 4094124085) (lf 598041) (lf 141303419363565)))) (node (node (node (node (lf 1597587) (lf 203416228479026) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 3383707) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021037) (lf 12765570287405265141786)) (node (node (lf 139273) (lf 3416479) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 16643981319) (lf 129205167038635) (lf 129205167038635)) (lf 55531042086981) (lf 663585)) (node (node (lf 1677910025) (lf 3244337) (lf 1677910025) (lf 1677910025)) (node (lf 132503030833321) (lf 139650057355316) (lf 132503030833321) (lf 132503030833321)) (lf 129207314784459) (lf 1117024664621220008)) (node (node (lf 6375612447) (lf 3440987) (lf 6375612447) (lf 6375612447)) (lf 3825639449) (lf 7583965261) (lf 9298240007368016167084))) (node (node (node (lf 1122439) (lf 208915598639164) (lf 1122439) (lf 1122439)) (node (lf 96218610196643) (lf 11274616837) (lf 96218610196643) (lf 96218610196643)) (lf 8523341871) (lf 51133398294605)) (node (node (lf 5570256915) (lf 3162383) (lf 5570256915) (lf 5570256915)) (node (lf 7315267629) (lf 14227767313) (lf 7315267629) (lf 7315267629)) (lf 8412670172895966150788) (lf 15772442787)) (node (node (lf 32437673631771) (lf 3440955) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170915) (lf 138551887888456) (lf 12148170915) (lf 12148170915)) (lf 6241787981) (lf 130307900137643)) (node (node (lf 14966841503) (lf 3359079) (lf 14966841503) (lf 14966841503)) (lf 136351858360472) (lf 1744981) (lf 7449960495))) (node (node (node (lf 368669) (lf 210015244632126) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 16107044869) (lf 128104447402149) (lf 128104447402149)) (lf 4228358193) (lf 139103053717709)) (node (node (lf 83417800140907063963435012) (lf 3424537) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 92369177608216) (lf 3288719399) (lf 3288719399)) (lf 40136939708425) (lf 125909316706469)) (node (node (lf 120409073868947) (lf 3342661) (lf 120409073868947) (lf 120409073868947)) (node (lf 99517816152213) (lf 131956697071716) (lf 99517816152213) (lf 99517816152213)) (lf 8707854109071898132676) (lf 59930565189709)) (node (node (lf 6644097059) (lf 3342703) (lf 6644097059) (lf 6644097059)) (lf 103916399648923) (lf 1818822) (lf 1144046262788145326))) (node (node (node (lf 647185) (lf 141304358969585) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 12080021511) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570617411) (lf 17114587355)) (node (node (lf 7822230220957885309060) (lf 3227941) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 119858042454056) (lf 12819226791) (lf 12819226791)) (lf 1044949476249747592) (lf 196819963920422)) (node (node (lf 85837127663781805736280084) (lf 3178833) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1396149973103820822) (lf 16040730831) (lf 139104396091627)) (node (node (lf 55528088969251) (lf 3408249) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504365) (lf 1794139) (lf 141303419347177))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xac0138ca71102297c67e8a3f062a096c48289091152228450e894d10c233fe34a846e99fb1c2c52b8cf10f6633ee4dc885f11462892653c85919f628fc442802b004e329c3818bb984ae2ee452b4cfb90b233e6388888499ef088438386ea9193109421188c8999b1adc4114cc984421c1c35b877d0dd523263ca8078913b021c44e88c89987100c1e74cbf90421d2a65cc15f0c6532866788a56993f19b44304c8b890a135a5dccce319e128ae0af83f292cb1e4403c411d823a327a486c8a7121922563e2885c84ab280c484412198aa26ca08ec101146a28b444a811d08620de421e8a6b10ea21cc344868701362ee42fb87d314b6292c52f86ad0bca130c41582550e2a28fa08ec121023a32e46644895820a048408e8101145a28cc0158029004a000c5158c8b06f210cc21e8439148e29ac6668ca110fe021c5338a5f118617dc44a8a4b12ca17942f184cd09a219fc5df8a53104618ec3518255147e328c521840d06aa325e676883e84ab00ac013831504aa2fdc37e4c8b805600a464b8a6b194221fc5338a5f0bee292c6458a3f1946290c206846b19b20d52645c02b004e08dc6454c97997e290c195802b0052178c3368c96997f33dc51f8859046e32fc44285f714961c3c2f18cc3106133de016802b18ba1c443858a5f14ae1ecc352885f19eb287445489b30d9d33ce49788a9120a095a678c02d00563122677c4b50dd133463ca8cd099db2e444944ceb8f6633a635286f899cf1a9437e4ce58d4a1ecc37d4ce399a6241a670c85d18aa2692631c87318c621d266fc2ff013533764a5846a99b71c0c4154cd999ae252a62fcc5f104d335e509892699ab32c442e4cd3942626d2668c79700f123864d788e098b3209c3d98c58999f30ec42f4ccd8bf2298c5168025194221fc5338a5f0bee166452585e50bc6130c268866d0cfe2efc52987b5104618ec35186a10e0230944d24ccb8f66217a664c5f914c600ac013882b0bee292c387871514be28fc645c257062a242c645846e998f32c44304cc58e1e20aa661c66d10c200ac0138a1d144622a445089051266095c1be8a3f06560ecc5214cc18f761c0265fcca1110229ac52f85e50bc6130c33688610f66288c450893313860df440d8700997b12c42e84cbb925e287c4a44cb9905632a42fb8a4a996f22845004cb59236238e50588e29967217c658ca1d195f22a4656c9fd104d32ae5008a031299329e3888ca699531c54653c237147d32964508a01104d328e38a8c5c994321ec64fc5f914c532760df845a993721842ba885e9183021c0a688c111cb28344724c998ece307a64bc351192b2494649c8a9143a2182648c41d07d9323e1b386ee991b287445489e10fdd322e451894e9913088438686ea990f12dc03c4c8587fa20fa641c8a31215320640f8925143e27ba63fc67d18fb14943194c7b8f3601e263cc9ff18ef284c5084c758c76227c508883e98e7249c44f890704ad31c65d3892498df26d437d8c6d913e2702635c67110c131a633685e298cf22a450e885e98cb149c319492d914e24b2631c6890fa6026a630c78f102d317e4ff89959426249c1a848a5914a26524c8ca13132131761d9883098b72f244954c5990be315e4fe8c55943e2872629cc2513f931465008a0313c9313e33f85e6989b18ec41f4c4b89921be2624c6a50d9d311e1e6893b915224ea622c32d188700ac01483509883130c2f24c3f896a14024b4c8a512d130f63c288509877280c5114c39918630de4fd8964986b1ab440f4c3389861be2618c6350c292f8e5f18926985f16cc5274c2d91d224564ed891498570cb4201834c98530cac1c5823706a2309e37e8925184b287c4df4c238ab201e2610c49d0d9d307e35286cc983b064c334854f0aba1d3a60dc0ed0ba930662d9881e97e7153c5f94c178656287451188a9114224944a48933069e11ac08b837e982b0b741474c1392d6282c4ab4c118dda1bac2ad879300f1303e37686eb0ab612e2600c58918013036153875098171a9c3aa872e98131a9c3ae872c980f1a9c3ae8b9b0e5a30165078c03943e272a600c30301352ffe43f887097fb1a9c3994bef8d722fba5fdc5510c612fe61298bf7937e2fd650f890497e715444274bf187be18b25f7c6bb00452fb614b83ee97d7114c228809a97d31aec4114be78fa221f44384be5936a2f8e50989fe97c30df437d8bdf926a2f764f489c497b70d345ecc1fb0ddd2f5e229868910f12f56068835097a7064c1f64bd187da2f3e0df862c979b057c3164bcb8d962f2645189b8978f08dc1be4bc58dde1ba43858224975b003c1048bac9787196c03c4bc188422e925dfc343068a008a5dec74b0ea20b5c2a880789777147c03c4bb98fae1f5404d48b591822246032889111692ede3d586fa976b222c0074bb38d7a149c3a74bb18d7a1afc0114baf801e2eb6032888b141622ca5d5c37d175327f45d3ca1f125d2e963c6878b00f12e8e2928ba18d0618a25cfc44710bd2e763b38b9b881a20f2267c4cf0a4212425ccc23b047a2e5e0078087111e28344604b959182021a5c9c83b1723228450a4b8f872a2e3640f882713de287c4fe4b8b8912121c3a44b8989861bf25c3c0ed0bad2e1610d834106be008c5c1c4af0bad2e06109836c96ff03cc2eb4b7d84421bb25bdc031018a060c0b0808900f1) (ReplayFast.packedGroup 6 0x4dc09c85dd0b9e13e470f4e27870e019c035867f0cd21e3c56488a315aa21f46e08acd0d4e318405680a71c4e388c3d4882713fa22a44df86f9098613fc70f4e27870e2b543a9882713fe227c4da86cb0926175c7138e31877603cc1df48a380ce01ac33f866910fa370441587f5114536567188ab5040e365471ac8a9137e381a6cac92513661b3c6ca8e338926175a718c06b14720d5c1b188230bae122425d48a3959a20ac356870315921c44558870f105e0e1c05680ab0116022453a881310e61d4c2188455046e228c2f28101070624bc45489b31c5a2ad44dc833d022638be6ee88229c5b081c60f48a3811a29d426184d70dfa12344e2882311460ca449a837c9c57208c24684d69a1b34344974e278e26387e2fa8abc9c1f17dc5564c6180d6019c630867f0cc931866f48ac10cda383c5688c611c4e387a714c74307e5389e2f58ad50e1e38962f48abc9c3f1dfc05680ab102e220470f4c61959a2b746308da89c4702b40558815108e2042630c0ad0156287445489b30bd62b544408e2315921c0c6304e238e4202b4055808d01161a9c415870f157a1f8424e8e13102538863f088109c3f17ac56a4e1d9386228470dca2310b938664548a1d1c2f1ecc42e4e0f95ba2b043368e0e9c2b1f7c3a44e138ea61b2a61cc4cd1872021a707c7b310ba288c45089c30bd22af470785eb15aa382c4184e0f8f66217450e88a90bd22af44fe83871c1e2ad4709882715a9384e1da8e118bda2ab2707c3870f66217451188a11386287445489fd124a02ac053832b104e2b547058e03045a08dc55883b704f62ab40fd8e0d81b60d42705c7090e2a2b245588e098d4a381e11b86fa98db08dc40f86fb18da27c2702c2371c0710f46828e0186fa37fe5118933940624ca6feca231bf7280c4e14df9840e0d3462d8c209bef1e143a44df5871e209a6f9c77f0fc137c63d98ad09bdf19b4656ccad1bdb22a450e8d049bd703442e64de980d6019c3354de787ee0f3a6f2c069147207ac1124d6d9ada378e1be89f1142624c26f0c32b1bbf22a44f7881e9bbb007400f86c09bb708dc5584dd987ea20fa6ebc20706a937563818ad11ba708dc6e8c31504b1373e26184f89b9b0ed409c4dcb83f61d4c3c286cd1591371e045806910e621c4428884f1b8e0f641548dc983ea07dc4114dc7811a01ac3a6874b0c42123c2944dc5811602246e1c41d08a9370605680ab0f961dfc4094dbf87662ac46dec3150fdd36ee1fa834c9b731ea437c4db798e20dfa6dac7ad10b936ce32b86289b63287c4924daf87ea21526d6c3b3105936ae5f286cc9b531eec42e4da78d4e1b326d2c52b0c65368e21b8c6a9b4321f44284d9f90fa213a6cec6c11045366e514895188d6229e45389509b3326cc3664d978f761be26cac3f501a20e1c1b183551569364e50a8d91914226dc3664d8f972235ba6c6c33306fd362e12587ee97232e444db4d898b421fb26c3c5a10fe536163dd86fa9b0718d42ec4d81849611a26bfc49b0d9535f6219837e9af7192441d4d79892617626bbc75310a935d611b86fc9ae70cfc1a080229ae31a9c3af849f0d9535be3ae883c9adb0ccc40f4d6b87ea0da26b4c87b109d359e42483ea9acb1a9c6b1c7550d95223e506888e9ac3072c2384d5f839222d645a80869abb0b0415d84709ab70cac1bf4d598e661cbc29d85109aaf1eec68b4d55838a10ec2374d5387660a026a8c0d9069d353e1fb846a9a9b0e846a5c32d07ee0d32459c8b300c92ed63368671176935264088ad097272e4c5004d47893a1b2a5dac629158922364468bb49a8b1d7441d4d43881a20fa6a0c0db069d34fe24e8d3d8d9634ee5c989b69a730a1c14686190c2a05140a4850f0a162eba431c43710c525ae505896a8857121c2a684be885310ac03984289a6f214c428866119a134d641f8d33941e34c64548a1d173d34be06581129a5b155c2a986e89a572fcc2944d298ab212e2693c559097d349602080450bcd348e3388b56978719745e149cb9086283c45489cb13de1cb4306881e9a1f343c493490b9216228c690ca05104d347e219846a9a3b19b46824d139a26249a68dca5b0eba295a68cc2d300f1345e21e885e9a27227c684c9ff104d26e61da882e823b298c4dc811d19fb0e1c417446190921baa08ec9b914c60474653839d147e1c2c38a871114ae292c52f8cf1136a26dc44f88a113c628545ce8a6710f629ac3d985a10fe2118467e4d0398de20ea653c387106131be62a8a0e823b298c4dc8387148604744184bb98e12328208ec11d1476040451a8391147e328c3888a4b14be31bc65349b994c634245dc8a43023a28ec01580291a260cac1a889271256227c4518907137220d46788a570e16340c51f4d158f962ffa689c02b00520edc51f832b06a2249c44f89071a05344650a883a9a1f284c4834d098202298c2f18bb9148600ac014832b06a2249449488a91142287450a8d089a1b287c4d94d0b887a11a2684c66d1a0a29ac43d867f14ce294c683c40d1899341621e88609a0700ac013823704ad3406169836c98df1c2c67e8a5706f21a943d98c6f19e132a661289b2994f29ac68085e9149d2ee608e8a3b076a20c44178101146a00ac0138ca714d6340452785e91496328c6548709177228fa680c3b501e6178c09985d50d1206340e64ca7887a)) (q (ReplayFast.packedGroup 6 0x3a963aa8da69d471e143ee48c39186021a750c0d1020204ba74fc9e9138a1be274ec78f1b4126d63c78812935b37fc1bf48a9935e26b244fc3950862228c41389fd13fe22a444f892f136a178c080837f0652206c1958823156a3a6c2eb836f092607ec36f86cf15913a6e0448a7501e603b40894cdd80d6019c66e86689d271adc743c33d104537263ab883a99bb2b6449388a30c6a29d40358067147219ac66e882306522efc19e83e5156a18cc2068389090e3a6c41f4cdd924e21ac21888a319ba2ffc56a8395104e2b64410863514ea28e44ff889f14223a1c566883b107e1d741fa8ac91b921aec35c83f102be008a743c9ff113e28444108ad9114618d453a8a391762057c31987471bb20fc266ec82100ce01ac3358ad9114618d453a806914722b4444488a117621adc0af8ac90c661d9c3a383f107ea10bc4228e5314222ab444f839303963372450c8a30c6a023403588a117df007c0af8da491431a8c53a8a3911422fbc56448a1959a1eac3ab80ad014e20ec5078a11142a22a444f88a1137e278c4db86f90fda1b2c26185a1092613e455e492791460234045806b00ce3a1c493887b10fe21e4334866b0fba2b64451863514ea01ac0348a391d260fac1948bbf067a3a3455a83890ea61e9c20684af108a3a6e50a8e99914224a474a834e9d2729d451c87430e72208c7468bbe924f3a1c4518ad5124e21f456c8e931d2f1f2c43c4e938c6a37241f5833d156a3a3e1ca8bf49d0722840688929069d372604580691b920aaa602cc050e5d249e74388a301160224034806710f2249c1f583ed1d12058c00e8e8310453a260af8e8910452fd67248d42924f2b5419e8ab5071e0d141a18a7514722efc4108329114621e43d48e8701160224035806900ce2fd44238e8f0cca058c1f782ab0e8a091c41389fd13fe22a444f89bf124e3a4c25786ef03f60d4474ac0d10bad3a4e05580a700d228e4564822b0d4a1bec37c823709862ac4248827b1d23129c38b4e8f94ea28e45df88a3011a022c3ee8e8d8a4e2ecc1f4863297eb0cf455a838f14ea28e45df88a30c6a01ac0338ad90cd23a342938633104e0fa44ff8bb3113e1d4c5fa4e8d811a022c3ee4e8780d2019c4258e87067a10ba745c7670d953a1e42588a3011a01ac03386691d0e21fc43c88231d12007c0af863307e61d142954e89811a022c53a8a3917621f72743c84b15b20fd456a83951d0b18d47354e838e860aaa729c0a9014e0ed47294e818c6a20fa73fc3dd0e9d39f6201883e9cf7227c5088d429cf3350c55a4c3f815a029c61f4e778e2220aa73ac9bf1152283c41d4e73959a1f2c4094e718f961ab45664e6f913e2fd6508883a93df207c12b8bf513dd39b64138767172539ae724883e9cd32174733cdfd0dfd39963528d749cc71c3c56887670f6620ec7058e61984a283a72cc08914ea04a40618112921320fc1038a1b125a0d32451c8a3121219b431a808d01121a2c3118e589cbf1fb472eca1d1cb7287c4f04e5995b22b74045808908b6341450e88a9141e20fc1fa840d07fa2ad455c8e57867a0fb272ac0a9014e0e1c1c7839b156a2ab4729c0f302713946637883e9c9f20ec726cc6f10b9392e5c988269c93329450a4e39904e38644fe4dc18bee2af2630cc77134d2426630808d0112195c34548a39146019c035867f0cd231844848ad50bea2af46e08dd518c202b405480a7026e04e42ee85cf09f1370663088a300ce01ac33f866912122b542fa8abd1b8238e2723c7ab0d5a1be271cc8a318c2019c035867f0cd2242456a80ad0152029c28084ff0b9e17740988dd49b83228c630806700d619fc334890915aa37046eac5f9155937064518ad118c2019c035867f0cd2242456a8387104e17d455e89ff113e26d44fe88a9125e02b40538a75147237042f284f90202043424984b5094e008c5648d65159a1afc4118329177e0dfc6e5c4331571370656a8387104e27fc44f892713fa22a44df867f0152029c0468a7500d628e426185dd09a204c429480d101e6039c55a802306560d3c6e0870d1c6137065688ac90d4a1be43d487ab07ee2b3455c8c0d8d7e3032484c08d14ea019c51c887b105e20ac4848ab1076e1c5438583b31b82179464584d70bae007c07b4dc1811229d40358a390226007c0618dbf8976175a484c87b105620bc5688dbf159237044848ab49b8f040462049098e122af42d0838710f60c546e389e113ca22a4450892f137e242411b832b1baa0df427184311c721bfa6dfc87b105e0e1c56886a51b7e2ad41038dca9c8b0cac1a64dcb862a08dc195825317ea38f26dfc6a50d8621ec417838715a226e455681cb046e0c546e588730f521bec4df88a9129227842388dbf07ea1d4c4284dcb90f620bc1c3808b011229d40358069147210c46e2845508de214419e894b0f42208c44f8bb1136a372c6ca4e43898636e2719c0d11c6539062188e390fdd38fe08085e49b8f21ec3f987f10ea61ea43d58dc7159938f649789bf06fa1bec71dc4311c731ea44394dc18e122af44dc8e0e9b2b03b41b748a380ce01ac33f866918c202b4055887d1b82228c6d0881710261ea456686ad1c722b54381870f0e2220bc5648d95156138e635685f5157a1c4c5588e378756209c71a89fc9c4f03cc55648a398c2228c56a80ad0152029c71385f9155a) (q (ReplayFast.packedGroup 6 0x3bf2450c635113e38ac56a8ad91146178c6f48f030bbe02b4055808b011201a40338a3914ea02340358f07021a208c7728bb1091a058426b8acd1bee2b243d2875d107628545018cdd15ba1f8473188a11a9133767158ad51146337441588710f52388a772cee510453c1e2f180ab014e022c0448069147229d4046806b0226030c2eb85e3003e00742ef88231df21adc25d822b048e13a413d8f05877220c2781c89f1bd238ac56a88a30bc6022c0448a75011a01ac7298aad022634bc0648f0315ba208c77c86330e8221e44388cdd08a93c0e2f180c9011a01ac7818431088e3c0455c4f038bc603240808ad910b2022c044808d00d6116c0e583931e022ae41fe833308d632ec1bf4f0197de0fcc4118eff8e8e18ca77ec32b1a860e2477d4ee783da1b02772cbb1091a369275fc7671d7d38ae7728e2a9ce31ea468b4e2b9ce22b7421e8e2a9cdf1ab43dd8e069c5738ac0808ee69c5739c456c8e6f15a2228c04580890c6a116c1ca85e30bbe39241ca8efd157220fc6a183f5156a3b7419e8e2b195f0e0c497ccaf125d38ae05580a714ea0234116823715620ec413f87131c553bf664283331df72854499837e9ddb254c49c4ee39446217a758c6a30df139c644f8ee31cde2b44451806700d619ac7588a0513d2271477687a91ce237ca77cc01f01923692776c8a315b2019c035866b1d6227fc5098a110c6a21c46428eec9def1d1c1f949279146249c43a4ef58112019c779c0cd02c13bc635287671a8d3bbe3d4874a9cf328e453a8d73104539be77381011dca2b6444f88a30c6a177c7378add072a209c4fe8e79143e1ea4497887910e210c41bf83331ddb337455c4e798986022453a89ff140a284c4f48a11138a372437c86ff159a1a8c352822d046e20ec5648ab10ea639e469788229cf302ac0538a75011a043477683b11cf13bb613f82770e1a088410a84d710463a341a34e6f8f6639bc500ca0114063bae5118d169cdf1ecc26180ab014e28e453a8827070e39541cc839b071e2b045588aad156a17bc0868abd09a2008c1098277050208b438686ff159227043b38e6e9dd3209c72a8ee09dcf228c2f14ee5913e3b8e32b8ee18bd62b0275dc6a31d753b7e218885e9dbb022453a81131a5e3b6e06483ec913f019c035889f0cc93b6656a8ec3887a1ecc42f8e0b944628765018a01136b0e54413489f91462b144da8ac91d86287456a8e0b15a23b6456e85df098639543528827140a27a44e286f90f5221e4438884b113d3b6633887b310ba288c5018a011d61382e7058a1d15aa3b0c562887d15ba3b5e3388ed5887a3b361ca8cc69c1726d456486a51d862b144518e0b15ba21c43d48ecc9da70d1c4114ecd943a2b544da8ac90d4a228c7588ec7940a27a44e28df29d6339544134e0b8ce23b3c42e8a231406270c6f9c6f91b7f130c2ef4cad8ce232b26d8ca011406288c6824a1d9d8626d456488a31d8e287456e8875105e20ac43883871b7e39c438887f5156221441fa8dc5156a081c1958237069a36c471e4dbf811602344388875105e20ac3ee8ad10f520e1c2188a3900d637cc3a988511d620fd46e286bd156a3b344a68a03065624a44e1834f1c1603446df4df395a220ac4178df30e2a2ac4768ce23140627946de4e239386382a6f9cabd0e360edc7074a1d9d862b1433888591d8e26d45648a1d15a23b3c352885d1446280c4e18ea7015a02ac045808d1c4637cc40b4ea78e223a9a767c0ad01561ea4409877f0f762b32765c6a50f6630ee40f885d187627ca50ecac50ce23b2c1fa843d1a0a287450f8949105e3b361c3846b08d2072c18a8aad076e2ac2765cac50ce22b244288753087a02b405387b31d8a21842618a2513d2279c3f687ef0b420c5455e8ec995621c5427f4ec79d8626d45648ac5114621ec4408add15a219c421e85df09863b164308ebd14453b0e033806b0cd13b062618cea9d7f20ec50a8ebd9406270c6754ebb8f661be24dac06700d626d43344eb3872a3aa67248c849bef1c2461f49b59bee2af44da8847114602b40538067147229d40358665096a13e425a84d10bc6175c06180230d762fa40f586ee9bef3a8c5c2c5f515a926d67518ad5170a2b14451806700d618d433289b51bee2b424dac0ad015626d26fbc87115ba1ecc05680a70ce221745118a211406284c4e1899d0bea2af425a84f909861be435188190d5a185456685031bed3a8e5c28ac511463ab45688ea3159a3acc384870b157a2ac435687ab0b423aec4388add0ce221745118a0313863aa275dc87b15ba19c442e8eb9862a3ade51287f11d6b27a44f34eb39146019c035882b108e199475984b514ea023464585de9d6702b40538a75011a1ba428086b909ae177a754c70b1d4f376c37d4ea3811601a451c808d00d61e1435b874b0e9214a4010848705523a1c5e24b859146022c0468ea91d4e2e1456a8ea30fbe3ac6034806710f6214443a8dc5084e0f5c4114ea3811602347514b859d523a9c045808d1d462e12753c08b011a3a9a5c2c06700d62e143324de58682208a5c2ca3914ea17d455e84b510461ba43778b850e1a3792754c06700d61e3c75486b71d5a2b5433285f5157a3abe3828cee9d5b1e3c05680ab11023aae38188169d531e3c05680ab011602343f0887d102e1c0c3828e1f9c3e2b52753c6b70fb9) (ReplayFast.packedGroup 6 0x17d45994f7f8c762d0a4f3c9e713d226aa799cf330fd93df66378dc89ef704041c04f798e1620c27bbc7b316913dd63528b44911f223c007495d934625727b9c63b1b9132fe65f83ea92b727ec4ad4f7185c20b7c1be4f6f854a0faa7b6c3f507d53dae068834e92b328344ac4f698eaa2d1a7b3c0c5030603f27b2c1e904553d8e31a88549ec307c40f783ea9ebf18ec41d4f5d98de20f2508ca13142220f27adc2c907d53d6611d86b10df53d5e3388da89eab0a9c1f54f5389a217927a8c66d10b93d3e19e83ea9e9b12a43744f4b8eae2d1a76dc3451db53d2633685de9e8f13442ef4f438d9a1fbc37d81fb1e853d1633f88789e870c1c11682768d331fb434c883a9e83124c261858f09f13cfe385882c9e7b1d9c79a4e5b8fda26fe72d89be9e771c544194f398e2a20c279bc52309213cd63f78f33907a3cc663b89e29e5f12cc3744f2d87e60fac0c28bbc92cb1d4c3f9479f8f2625923cec79d00ee1e7a4b0ca0b12c1270e50189c30df53cae1998447079d3ca603a80730f413c9e32b88531e2718b431482d7030a2fcc03c4f11837611660df85e288af116404a84569cbf397c5cf4f0f8dfe333e66789c29e1b2f8c1a64f0b8cc2197c03c4e3d84da09ac2804de380ea01dc2134dc58b421eac3ab87ec9a6f209c62986fc9a4b0ff45944c0f981e271601a86ec9193155c2d5480190fe37146628de31a4a2004047809114622a0446489c51b86214c6d08d370ea61e5c66881910f1e28c400c8a95044e0dbc1948f0c938b20046f18a8110fe232453e823710e61ea43e58a990d5a1bec4e289e9126a37a43fa8da1083a2a14631c39118330ccc5f5c43306f923263888dac90033c446e2887f18c63c4443f8cc51b8a3c2c3e982f51e261c4443f8dc5198a3c446f18beb1e161f4c17a8f131002204c4648a4916422c3466884251a6e17a459148c990fe37146628f111bc634942188beb1e160b6c3e982f510e219b478988c91002204c1998c191c7939d64f8881e9c7b1d4c5208f0f19a234dc0c98e88983321fc67e82371e160bd43e9887f1b8a3c446628f131002204c3528753012a10c46928de306fa38f44988935143e284c4f489b313e2271437e8c191cea21347918a510ea633440c984c3198a214c69b819116222ccc26e86d303f60dc41b783b51a5e179260ccc190d96127459a48c98e06200452c8b5114ae2a4c5638b271602204c6688333072208dc3bf88c902d20df45ae88531a6e24c449a86ad0c6a2d1450989e90b6624f44ce89c50c3234e430a86fb028e0f342b7850b07f222d2785cdc51e223c2c04d4f1b846e2f863568be09e2f08543754f0b8d123c62692cf111b8a21fc33f887510e2345469287d3013606dc0dd862d0c66179c32d8f1a99bf010c66f4de39e2221fc6e28de31e4a3c5c7854f258fa611444394f118d0e2f9a786c6a515122a445e58a8c9bc721fc6628f111b421e3c3bf87531b8a20ac38887f510e221cc33f8f2308620cac7868de29e4734dc790c031006a175a786cf0d07ee3c7e5918f1d8bd22c826f1cb2707ee0cb46f14f1b891614aa788c87f1b8a3c443e887d31e2e026c34488751e3306ec2f14f17808201142f24f158e061bc273bc87f1ced3c4643f8f1110553c4e40788150f2a16aa788c87f1b8a21cc43886870d1219fc381870f0e22200421883f508aa0bd44098753109a1dfc76e85d50656378e7868b5d168a2d4458082370d5a30641c48de29e1b3c34787c6a515f62bfc57e8bcb893a2f2c60c4801900216ac2aa884e9b8b21fc05580ad11423ab46cf885315921d4c1fa8f0f15723c4443988150e222ac46e28ab5065a3c326e2c8a11b8a214a788c87f1e213c3e43f88a110a60fd46cf8753083a2ad47878f118fea20aa787cead159202b4055887f102a1c44558832b1e1b0e247814f0b81362fac34488749e07081c7818e2c9e13007c0108ed29e0f338c12b48bf941622fa5e5cbcb13e93c0e62d834c9e03121c2954ee58df232a43654edd8062063c66848c994b2232458a4e759b3e214c73a8e8919a23a7e01880350bb13a260c785d49ceb2c4452888c89cc722244384e2b865a0d32711c87b10e137a643f882a9ae71d4c41d4d498ea6337618a87f2999739d437c4bbf8d4a3a2a4dbca3914ea35ca4c9ca03132524e650189b6914338ac56a88a1113e228c0458089147229d42ef893910f621d422a8ccb10460f946a48bbe9997022c4508e2b15aa24e443d889f114621d4044808d14ea21c422a85df1056208424684d70e1e3a243ee87410c65237e50188de92732b74451889f1c562b5445085df0986178c32b80a9014e022c044806900ce28e453a806b08b610f466e884b11022b4449c8de910461a8c66587b31be33a7c5124de9819634bc09c80fd067a0cfc5bd80231a93122c319493995a22b7408083871a920dfc49c89531452332a6a4c32b06662ad455c83b51db93376451889f1c562b5445085e30bbe10f4417882b070e130c080808914ea337408983b5076e2ad4558832b046e0dfc49a89e9138a1bfc7678df099bb130c0808a75011a01ac00f80cb01923c0426b8ab90e121c3c1998ac915a20dfc5ef8cea924f081c61448a195b2228c31a85e302023c0c55a88a1124e2ae42198efc924f18d444f88a30bc604042ef8a3914ea2efc245863307ca249c56e8bb1887a)))) (q (q (ReplayFast.packedGroup 6 0x1792802caef1b8a2b92801c57d0b5d40060e586a09fff2bbc66e8ade9b0b1ab46c24ffd8c762d4a7f9cff31ff72db43ae8b649ff32db45b98ff78f561cb27fac1b902c13fce5b68fef16c93fc6352875d0d953fbe35386ca9f9b3f345b3875d16bd271601989c49fdb111c4304feb95ea3fa62fb8b409fcf111c1e64e6596ca39945854fe58b161a2c04a87de9fc700cc018836c9fc31afc7efc33f10453f763fc87ff0e913f6e35e88229faf3f5c7ecc5f50bf22b927ebcaf10bee2cf27eac4a709f13f4e19f882303da0da27e8c36b06e20cfc1134055814e01527e7c39107262b7a7e6c7570ece2d727e5c5d50ba203d47808fc982c218c27e3c01100260d1a7e2c5f915d53f0e31d8b509f8300840fa85290ea13efe35e86bf00453ed654286690ba12a162eb81910ba1228e451865515093d96163874a9ceb121c2558a9c950300741a08a809a3f39f441d876716292aa6676883c954b01d40b04aa1806600c41b84a9d8e9228b43d34a998e962a563778a1383d2284a548c387076a2bbc0e58d1e951b1adc3a586eb03ea284a544c20718552a163108659145a01e2540c0ed14fb0db41b582d3044d29e6293851f0c4229d625d85d094e70cb41ce8a69840e0d3251bc433072211a2518c527092128b63a482cd0ea1287e0e583a908e1284e1648224941b0ccc2198391046e0df4505ccbb08d1280e5c586b7096e14a43a449fb840a307a4f3c6a113ce1fca011ca61004527d652889f493e729a44f949e994ca27a24edca6d13b5275652e89d4935f29344d749a3948a268a4d0ca3d1341267652c899c933729044cd4999949226624c6ca551319026e51c809a931728e44c54989946e262201fc02f007d251e012894693f300cc7b249f785e23ed202ac02f00a90146017805080a700bc029404d813e0132025c09f0095013601b804c809700dc025409b9462026a00dc01b0135006600c809a802f005c04d4023953a008a4faca8d004527ce552802293d32a8401149db9552008a4eaca99004526be544802293472a0401149a194f2008a4ceca950045266e53e802293332a14011498d9522008a4c5ca7500452626539802281230244011408f811e008a022c0450045010e0218022807f00fc0114947945a008a049c09300450106020802280cb251c032400f928e003a48cc9471231240e4a389029163251c45840879346021a44cc9a3113125c64d1897091af268c46b48b993b622e244dc9db1135225e4ed88969243276c49048f393f623ca449c9fb1125261e4fd899891ff27ec47f48db93f6236a469c9fb11a522be4fd88ae92fb28344ea496d941a25b2488ca0d122123f650688fc91a3283446848f7941623da487ca0b121d255650189548907280c241497b942639d2478ca1311e123ae50988ea82ff284c0bf40c1942603024bcca13133924f6509893c9197287c46548c7943e231a4a9ca1f133523364a988cc8357254c0d548bd92a622f24a0c953128115de4d7857691df26bc47748c5935e23124bbc9af134115264f4854883cb27a40f2481f93f2207a4bac9f7103d25564f9881e91f327d440f45bd931616f247bc9870b7923d64c685bc91e726242de457792fa15da2a4c9790a9123c64ba854891df25ec2a448ed92ee1522241c9550905079647b81e491d723d40f248cd91f20792465c8f303c906ae47881aa918f23bc0d5417f91d605fa462c8ed02fd030646580c0917b23340604087918e021a45cc8c5010d019645e8064916f22dc032489b91720192007c89b001d226644c800e912f225c00748939126003a5e5c6a71795305e1c68c169dcb1a947724b9980762e627dec0cd1c5d3ede0158fb69a6f1a9469b4f9d8d6e3e72660c6ad19813eee1db8f3a99230cf464841098072042218bc0a3062d038601480e0841f00ac107420b8056082a106c02b0419133601e84cc894700b425144a1805a1282026c0270099012e013804a8b4702942d140df8052037a7dcc70910613d961648f649f6b02ac7da48c9815a2322645c045191534a601a8d289a4f00d46934d2f808234ba2d7c0ad0b5d135e02284d6897b00d425e4055807e01522d8c0ad0b6116ae05685aa8b5b02b42d640f7806203da07dc03101f503e601880f881fb00c407e432181560c82192c0ab06490c9e0558326839f02a40e74051807e0142029c03f00a530561598c149803011460041138082044a122c043048912e601a84b881ff00c407f432381560c8a0e6c0a90399090e0218242848f010c12342418086090225fc035097d12ee01a84ba898300d4260422b806608aa113c033044d08a60198228844b00cc1124f6780623d9a780c54d1e0110ae01a842a9f6f1a9435786b11117003c106888b141623ea7dac2c706453ece0e5839f08d53ec60c9866b1f5f01dc2174fad8a4a18a27d5c5250e9d3ea633e8628986b397442f49f1942627c461a4fa78a4a1d222bfc80f0afe205a26dc4db0fd93e96292858c93a327a44e84fa3809e04e27d0c73f0c613e7e1a68929940624a24e6ca1313993e763c387490a9a1ba2508ca1113fd3e6e0dc83ec9f331e043c180789f2f2e944284f95853e0faa45fc8bf010d3e4e16682aa9f23193c7c7c415107d3e3617782ed06f93e2e2278f898cee21827c3c0d9082a0d3a7c2c17b069d22ee03289a311753e0e3ab883c9f03) (ReplayFast.packedGroup 6 0x191c44850ab865a42aa87bc35121eb20642e386cea1a3438c842c3a521a136de8428fed0ce22d5c6db90f116a143ce2f68ae8a1e320ac3818b5521df1ecc5cf4db78cda0cb46db50ed98e229ca875c5a1213543a62da85b71119439e2f48b34a1c72bf487190e58bd62c1a871caff15fa18dc2d9867114f628fc196843707ee21845118a21145224cc4aa893d12f2229c1e783cd0c2a3ecc0a4814703c6120444788d9105e04241c3837ea1c319b4562c1010bc5079656281e515ee2c4c338843710c2288c49990e121ba2c6a870c82f070e295286fc5bb1125437621b90cf8756331a85cc44714ab08dc81941e5958a079485c90cf074a29545a890db8ce2434286cc6cf172a151444850d78eee01944ec50cfa19e2d445b086711fda20bc5118a29070e43564948933114e10dc1fb84691c56434e1259032a19f3254196866d0ce22d5c6dbc82f0bc60e1c08084371b6e29ca85cd0b9065a2b140f285bf16022bfc338843707ee21845118a21145224a44998cb7127a229c1e783cd1f6605140a490cf206e2c1a867c3f7065a20bc1c384691c560d3c15d8f7104020384148891511a942e656281e5219e2c0457f867121722c1c41783870d4e0cb43dd885d144624cc6fd86f9098617940809074a1a3209c62b8feca17319c485c50cf958a079486750a5a14a2d62867c32d219e421c336867116a22d5c35382070bbe20bc26183871d4627046cb50cf865a16fc1d290cf0ce22d445298ac30d4e081c41389ff19a6335c4bd86cd0d9e0d341a880b70ebe1d8423c840111ee22ca867c3a5217d42ee1038ea2958b07945b28b0b16b62c7c562866d14e624ac5ee85df09863992562cb1f065a2de45858add154e29ac5b283c1158a2ddc85d8a7307ee24ac4928cd717922f744a58a37062a2dcc6628b41105e0e1c41582070d4a3c0c38d8ddf0d9e1d4c2a287e31e4616ec2dc884f0326109c15884dd0eee1bf44e98231111942ee417838710560cb410386a71d46270485d8b410e1e2dcc3d58e06a17720bc1c38adb154e29ac85d89bd125a29ca85dc207065a1a9c75189c10d9a1b3c24985d70ba2034431a8351124a254c6ef84dd0df21bf43df87230462186c3de90a09d47334c66b86cf1c660d42562cb65161629561d2882713fe335c53941e5a1763a8c0f2867114aa2bfc5628b1316b22d5c1d28eb916a61eec866c827219734c44fe41e5a1763a8c5368b7714d62a9c56d8add16162de45ad8b1f1d720e94337867316da209c4ff81e51409432635990c78b7225ea0f2cbdd065a1ab44bd85bb0b72431437d87bf1186224c14681fd03c9431611a8231172d42ee75190bb16ee2c2c58f83a5065a209c4ff8cd70bea2d0425a85d701a2430e1fb834ea18317d45a050bf8f76335285dcea321762c745848b75074a209c4fe8c5510ba1ecc3dd8b7116d61adc3be8eaf217b17d459f50bba16a291455a8b1b1d722c5c85cc7bb216f40e442e50b59fda288c65b9037210e2c1a859c1fb0de142c637686e905aa0892857cd2d0b5542b618a8468a1570ffc854c2030699429e4b089569d473a8c5ac8b1d16122de4852c671210d428e18a8a1e9d4720ac38487031e423a8c33685df0986428c56e8b0b16e62d0475c85a116da1ab43d586f9184a278484d50a38ce22b145aa87b31d722d4c356909d8df2425e5ee8a25173d3ae63c290971e16213a751c82b0e121c0c7518b1f15ee2c645878fed0f66168475c4ea390561c0c7518b0b2127415c5b94ea3865a20bc1c38f211fda288c5108a29125237ec49e88a72126310c7518f0b212e42743dd8c3b0d5a361437c803b0986177c2f281bd0d16158421b83f7069e38ac1e683cf08d2074c16e846b014602dc23f8199172d42862dd85b9028e2e5a84fc5f715bd42768438b02a1370c543f8509996ce168459c50978f361adc42882d305961bbc3a5874f095e1614695509592d622ca849c82f070e20ac2ea85d101a21b841a783f510ad424649f899f1a720f32847c6b70f0a213c42886e90ab242360c98664a117225c46e5089914e28a2843cfed210b111c1c582371bfe40ca841c30b1169420638186eaa0ff111c5e3507d862a0e74234507b944628845148929127a229c83cc34f079e3ecc235816b0166066483bc14d01c2234c4735075888e0dfa61dc6ad0f7630ea839c4b5168141c65a083151b0d41be2578490a0db15ec2d5506b8d5a2d72834c7bb16b9419e2258449116941961d28826a0c7038444b88d4a0c329cc492905f8d4a377a82ec149175d416e46988b6a0b32b1400d80170032263282bc3f720ab0c5450650538946003c4af50519dda0df2827c32d12f541364a98c031a721cba825d03b0295412646d88c2a08f3fb4822c97b1441410e0078966a0831a94636503f912625ba81ec6a512f5325621b8c9514e540ee4728b94a073288c65b9037904e40d61cc838f15ed29ce1fb8a72a0670ccc1be503185321d32817c5d7090a1792816c63b16ad40ae3438689003540a62be858709fd409e803848d0bc9409621983fd08d13cb61538f2ca047167c2cc88b4a04310cc1e7501f87360e6456f501d8bea2bea80dc1b902c540667f68b20a02f18ec5ad5015811a022434550138f3e01e425b86eea0230bf418081f8a01f0a9c7cc874aa01b3e643a4500b8132160c804c751145a0aa2803c0450082)) (q (ReplayFast.packedGroup 6 0x2ad458e8e051e4e2c42702cb1d15ee111c1c88e050cda457455a8a451e262f0c32e865b078243342f187a906662e7c08089aca2bb17b4570515b8f662c628a8c85310a21e6c5e14db78d561aa444745059b6e14148a88b78a2b317b457951578b6a16dc44751558d6e1baa8a9c1ef05514546584838b16120cb42f58b75086e0fdc8a78a7316c620ac381905516e1453e66b914d926228841bf90e110c1452648382528a0b36dc0f2850516160e748a4514b87ee44aa8a4c433161617ac5bb832d21a22d94539912d924a2e9c5e34d999bbe3662282c50521ca0e2c8965147898633a28a2c09f0146096a176c2e305da094a89ec2e9116911ee23d897aa2670fd409d83cea25b17fc28290e5226619dc33a8437225a217c19683f7225617ac89bc32d153e2b4c89b8925174e24ec1bf904901720f3a89bc32d210a0d3c06b8a9f15a6412489b8930a0930dfc7c69049021144de49e83cf11820f32899c5ff225a3fb2898c3f510a544b65118929215642141968c431452229c510893d086e0fdc3238469079e0f34715834f0616075406b85eb029a2a7c86ac8e711d2224c48a86b305211416282838b0a0a44b486a83c1226e44c4336885b226644f28a1c69508d544ce899875322830cb41fb8f02a27b0f0489b87a9065a214442783f51bc619747158427124a335c168893b12960f3c09d91410f523ecc23483152279450640788130e1e16ac2bc8632a263141486a91312277288c7f65139893a1b4a86ad0d5040e0f047f6866d226e19dc8999138a26f019c03488a1084e214a899d13722661e6c5e18f12a26744dc789865d19a244ca89cc3c110a2213c6f1865d084e2144168884f0cba22841fa885b0cda081c3d483c12282335c4a58fb308d244e418a913b2279450642882d1109e197445083f5040607f410387a9065a17fc1e09085069e035c06d9139227644f418a87ad0f7211a44a5893d079e0f3489fc14d185a0a4289ec06f219a2bba89dc703101d44e603790cd15d544de52c87850f1e29743d68a60a2672e945af87ad16b944b68969133173d44d6384882aa267288c898c9291a9544b65cf8505225a19d433b8437144624a484282070bfe44c451488a707ee11ac23480a1062a40ec549878f153544c65118929210a288449e8933065a17fc42883f5069e0f3c06b80db029a239c46d810906fd44be0d0837ea25b141442e90d59446435451446b38b6a1acc4aa450599fa2ac452083ff0cda3c4c5e1865d0cb60cb41e085050f52216c1fb90cd15be44ae06d8fb3224f33641a750cd8bc6177c087810d02c218cc2c0848b0a56401c7f3cba511e31afc14e874a8a0b290455885ff155e28fc53d83ff0cee19b47898bc3056210dc282885e87ff10dc43083891452229c510893d144624a41fb843714f628fc55785ff1c56191c1ff85048c8f0fdc0e2846a87ff0ffc19682b51fcd14165118929210a28a44538a21127a0cb421b83f7207611a41e783cd1c560d3c04280b303aa053447388e911fe224c490889b041a126418b86470a0a1da42cf88f0a10b0cb4200906d81ba0d3a81dca29114e288449e8a2312520cb421b83f7079e0f341a784690166053416e903a9b6f07948368db7210a2de2021c01b002e010a842d08516122dd41d2882713fa2e9c19690cd10b6449a894c34f02da0f3a893cb0916ea0e945e350cd96122dd41d290cca24b17e457951238e5e14ec399508596ea4214584510d91ca244414883d30166053283dc6b70f121bba6dbc3c11b6e29b456e8b0b169e2ddc32b83a510a6213c78983f505ae446c5b28785221a109a6dbcdb720f62d2a890c7690b3e1fb286cc2070d4a38b43e390d8a0f72bf41d28a8b157e41ec33b8675223f209c4ff8a0919ae24f4453816b865a10dc1fb816aa23b2344070511b840e344c7155119840e1b4a88bca23222724a4888c34f220703442ea506d83ca41b45a68b0916f20e2c881866d1056178c080911122262d8c3819115a1de2dc2889c38b065a081c223837f12621a947515111865a288c4999074a21f1ecc5b850799452229c510893d144624a4196843707ee41e2881d087161141b61e0906d15ba3c9c5a7506d865a17fc6db8ac114a22bf455f8a8b20f619b433b86751e26196c5e18cfd22062d143cd843707ee443c836885f129a252c494893d069e0f3c1e680b302da230617488c0a21f0fdc1968a23144228a4494893d114e05ae1a783cf08d23ecc23580b302d60c2c07088d31185440e5608a5120f619b47898bc30cba196c887894d144641b45d28cd1168e440c5a4506d90a20fd4168843708d2217c18a87a916923314409906d0bbd3c4e4298f13109d443e1038a51158224e44948e2b07ea214442987530cba2e946d38b46a0f70cb42ff843707ee0e7483d8860a0ef02cc83b4db78782195c4298db7109d44360c2818f0c621764885c5831e01442687f83ce9e4f195c429884f05ae3a7c7939107031e01e45f98631018a3fd2883c6570ba936de16b85d5031e109a0f2c1e51b6e2c7c5888af7220e17ac58d5107962619c467e8e0586663812882c3a51961440e3d68b9ea1ff25045144db783ca36dc5a78b5b21fe44062f58b76a1ff2d3c2d98b0b20c243f68688b64a1c717b457a50d190561c0c8495061865a41826dbc1e521c636dc868867121f717ac5a150f98c96) (q (ReplayFast.packedGroup 6 0x1a9c5b051c5886e470e1fb8fb2a38341945845105a20a447a8dfc39d20f116762ce87590fd946f635f8822a37746b42ea51b9828a186288fd11f1fd946de8d68630a36b06e431851ad8306031407b511fa23e0cb41e091ad225b2c1c5ba8447225946ce19683f71f660f3c8d7c93d129544b63388b570cda0e2c89691aaa35b447c8d791ad161146c611b8827175240ca8d7c6710cda0cb41e091ad15fe40d468991aaa35b0e94413832d13fa2e9c83f51ab8cae3a7c2e885d50c5a18a40688183018a0584243854d069e025c04483f50a562e9442a4f85865a3e12460c32d069e0f3c1e680d7034a230288fd11f1fda19c45a191a98bd62d5a8d2c78510a93e162008f84a33b151c44851378916160426b511f9fda46748d286750cee44dc55f8a8b16960e9488f51378cea19dc2ff85eb088e0e2c5cf83f7226d469e3c286eea34b17b42fc8b4a9aa30cb42008d50a2970cb48a5519d960e2a362f58afc90670a0c3a541e590662c7c57b919d03ca288c4998a8ca337101441e82b907992a3641783872171079641981e5163e46748cd8a8ca3471dcc4fd5075866641d28d0c43723252a362238fed173e2a3463b8cfd21a1467e2fc8ae0a33b20cc8ccd199163d466e3468feca3332c6c57b90350666465e2238bab846e2eac4134a8d907e20ec2028407151946562a585aaa3270ff48b0c1cb08d54346199914c988f2ad400b801b0032268a546c6750cee1d4c5598a7f14861ea43e38b9511221dc43b68763162a2c6458b87030d6e2a34411483383ca20cc6238b0b073a2c2c80b8e7d142a32dc4948a8916ca209c8688b76988f20cc0f291610716311a7bfc6491efd311e41981e5188e458657f90f1888e462a623c83303ca111c479918b14a62a3c561917d104e2d5c8788925125a315450d8c4710c143c68c5916115122d448c59117141e31548785191896a175a8c7c18d027145861968403088e462c5298a8f15862d0c3248e7d141e24ec62a83cd10be218464d82e90cee45828c5c63b0ce239f463788609a47192473e8a0f18aa17ac6918860922b144c4b9806514de003a419c91516160e74419891516162b6c53585ff065a0794201843311e6462c492892d174e24ec50d83cf079a39f441e82b90c9a226c474837f034202e40a6518b969e23cc1968403069e2a245b2918f142a283c499893b079e462c05980e1119e238c1bf81a10299463e201832d069e03448c68e7ca0e7446c5b2832d20e5463631a85d4a31703445a785d7096a3fa28c4c2370dfd461e5a7832d0806446c5b29187142a24a4839c34f01a217d483985d6a30f100c88d8b65169e39f431a85f522d62d028b7c17b22cb344c1a74915906617fc0f28447122a45bc8b251818032266a8b7c387206a20bc5835165947e2abc196840311e645944308a23144224a463b893d1c560d3c73e83cf079a0ad40ea80b30c9a22dc45d889b11fe245c474820d029a35bc0408290a2cb23cc53d8aaf065a100c33b8675230e28545078929127631541a783cf079a217c05988c0a27b0cb44ff89fd19ae24f462a8e2b079a217c161913c922b0e2c48a512f803227a248ad1850bfe0cb420188f3222e285450789291276315471590ab069e0f3c1e6885f10c207f405982e90cee053447489150f760a4288bc32d080639f431a9187222e2182894c931127a0f3a479c32d080644a2395c5ff065a100c39585ff065a100c73e86350c9a45bc8c38861144628844948933127a310c1e7912f22c91cae50a8a0f125224ec62a8c431c5642ac1a783cf079a217c43081fd01660ba433b814d11ce23a4469891501c20a44395895511e6001c8c085f915a5461e3468e7ca30b0e2c1968403230a44a67c88a15141e24a449d9128a30b2afc52785ff065a100c8c2886114462884494893318ee24f41bf8e7d079e06843269164a30b2a2c55f8a4f0bfe0cb4623918398ee45328c0c6750cee0cb42018c47142a283c494893b18aa0d3c1e783cd10be034c4604c478cea19dc19684031cfa20f43268c47112222ec5ca89d72302217c5118a21125224f48b283cea3030cb420187c305d21ee41e68775127e24a45444c47865a311a82dd05b01c145fe55f8a4f0bfe2d2c1d2882722fb0cb420189ff13fa31dc66b893d18aa39f47c883cf10c2193433b9164a2f72e4441e51798d6e1bba8bbc7bb16d145d63938290a2e712d437851718baa2d2a8b7c40315a62afc88d8ac70bea45ac55d516d9fb245ae25a85d0a2d307f45d75167895e17428b2c32d21560d3c44d80b311d2053287ec009001a16f2419c1e510662c2c1ce86491cfa285449485eb151243f45bb483383ca111c4195163865a2854507892912aa24ec1e783cd03c61cac148805f0406053406b8352a2c30cb420188b9117e23a48b08e7d107a194432988b3188f42ac15c8c47124945861968a15141e24a449d8e05079d20ce2ff832d0806192473e8a15141e24a449d8c55079e0f3442f886105d219dc33a90cd0bd245845578a7b15f622e44748e05070e20cc3d9870f1609458650a85ff08060e2c1748929065a38ac855834f1c0a07f42e188e912aa24548afc72b0521439606e8352a19b19d433b90e50c9239f450a89290bfe100c2f58a9f15a62e54472838b1c0b0cb4842834f01ae05326fccbdd11f114163528df883cb0f040f28505163e) (ReplayFast.packedGroup 6 0x2bdc18a846f038a11a41fc83fb23a2289475a8a2304aa2acc53f8a430f661fc42cf9023112222b4026823504b147461d481cb08dd473e2f58b1084631ac411886faa37f17448ccc487231b153425d50d395124662849c5f5161d41ce21b9160951305ac8398b0b07162a22630cc610d412a26585909316ca081c544892b125a2f2450d8e7d0c6a19245a785d109263122849cb0b21262ddc2018add14da0cb48698925125a2e9c50d8e7d107a18d480b86490ea62d3c8b58b410baa17dc2e88af5095e12dc07380f113b601e435d82190dd61c0c5b9875716da0a743a7852509ae08dc7bd85e4a1a72c2c2018c2b231a2d3c32490d2a31b2c2c6158403065a0d3c068918d21a739f450a8a1b1266229c8df843321a50c2e44881c506162e528c3c8a90d41424e1d285eb230d41ce0b581e516f2424c83951cd915e22da8e5c6570ba147062f48b40a1272c2c4409092a37f28dc58551b5839603824d8c8a7136141ce0b58b7720e646ce2f58b4ea357167c2a287eca0e705ac5858b77074a209c4ff8cd716162ddc1d283f720e5462e06885d8a30b02c40844bd583f62f528bec65722d545d62228b94a2c703c42ea4e0582023bf2479c1e322e91cae494834e82d70cb40b5840311e62abc53d872b15fa192473e8a15141e24a449d8c55088e462c1e783cd10c2326c42f81a505d22e5447283891c091cae0b58403065a111c8c5872b10c219b42f1810107120dfc77e8ba70d222524235472b8b7e1caa8a7cc77126142ae2d08afa91e705ac201832d11e6111c8c5914f0c9239f450a8a0f143624cc49d8c55114e0f3c4308c9b10be06948b190ab014628da8b1c03900760e12855c32d141e24ec1e682e9079e285449490ab010e22e45ca891711d2458c2db9157029a07f4872514fa31646145a1514b8dd61bbc38484b899db33b473e51178e1e20c2886cced069d41de2f68abe91e705ac201832d0b7e44343388677088e452c1c588f3222e2854507892912760d3c83b83cea2970e8c88b83a31436229c8c9510d8b7e111c8c591bf10c143563e284c91be22252188c3110ede1fba855c02900560d4a852c0a30fe140ee068918c918318ec73e43ff814a408a0b5c32d02d62c245578a7b086e0fdc81d8afd07fe19b433886750bc604041c4914d06fe335c49e8eed210a2304514885ea10f0e7c8a543ff87ee10dc53d8a3f155e0cb44308a23144224f44bc83cd05060ffc57f85b30c6e255430a8d390d46140c581874f0f0a1a945805079826a04dc0c481cca07705ac58483c1207619b43388aff0cae178c31685d5036a03248d680f102c140ee2df816b086e29ec51f8861144628845148929114e471481d8aff065a0fdc21b893d079e05240a283cd0712380c715834f05ca076c15a91aaa07716fc2ff872b871241e20b5c72b065a07940b590a515462b5c5a6843707ee0e7484386710cee19d48a7908520762e7c8a6893d118142961968881214a435421b83f7073a0c54234894d12962524494893d18aa0d3c71590ab079e218442f8c9b02da07f40d286710f721eb45478ac3221a2e5286ac32d16922d5454d8a5f159e45f433885b30c6e10dc1fb8a21192a25ec49e897916be1a8c1e68d390c2a0a0c5b385030f0a1d3a852c5ff214a288c5108a29127a229c8da90d4a2ff258c26650d592520cb45a48a9b14be10dc1fb839d0c8e11a41a78e2b079e0f34855830b016607f486a8e04a14b17fc19690a51fda19dc21b83f7073a0c5442f84690f721eb44a6894b125224f4855834f1c560f3c1e680b302da07f489f50a58bfe0cb45a48a9b159e10dc1fb839d10c2217c64d914d19ae24f484288c09aa316843f8416b82d642942df872b03ca22046a8917f144628845148929114e46cc8dac43720fb0fdc83e51b3927a0cb45aa8a9b14be10dc1fb839d08d611a41a78e2b079e0f3485581c9061602cc0fe91ab81c2233c487888d21920a428bfc1e50e562204196917d086e0fdc1ce831510c211a4336894d0bc624cc080837ea2fb368c5aa4d5183ca1cac6a8913d9452229c8e2511f8d4630ca7f3c57b0b5935461d18881086e0cb4430885f193619c433b8a8f15862d541fb91c523661ee44a688b9125223a46a8834f01a605320b5c32d088e3f9c0b58a2312660e2c5e3416b95ae2a8c2df832d10c2326c33686770bc604041c5837f229a453c5d3893d129205aa7f3c4470bfe16fc7f391bf10bd3f9e2ff85bf07821ea48df86571d3e218433686290c5a17542e8854d090e46b407880e716f605840348097011e3f9c78050f19fea18c2866c5f7167d41fe2ea91ad0c5941968da86288e57419483f8b0707161caa85ac77d0dd1348e46980e08e57100c196872b088e2d2c69186491cfa283c49d8c55079e0f3442f90b510c11cae583872b21e22d5a85ac2e9219941fe81a8cb120ca41fc53d8a3f155e111c4308c9b0cee209c479840313fe31dc73e883d0c9a44f283fd0650bd641fc223918b22fe2d0a83fd0651fda19c43958447104e294c561917c8e57111c47985bf088e1caa832d11f216a4194583838b20fd44b6377910594261d3a83fd11f144642d48328b0712660cb483f5065944632dc8328a8ca16b0cb41e090b5225a447c5118cb72382447c51190b50ce219b4494832d0782441481a91ab15fd47264878290a37318f48dc51c796d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2438a870f105e29644cd8023070e081c94a89bd1c5a1d4c42883f5069a24ac11b8c8325330c541295295870e243418a9251846e094a4e2c329002a004c00889c507124a4c4d787090e2a1c3c52c899b00461d9c92852939e4217a4528527b9a5e309e04b84d6938b329c41089c514b23c845288329006a00bc00a801300224a4c27e883109861a9493d80db147a0edc4cd8207081a08dc613834ca4f73c845288329081a0d3c4948a150c9249ea949ca4d252624ac5e49295148220c47908a51002a004c00883b7252f17c44d052959042271452c8f2114a2293424e820718914a4e41089c514b23c845288329002a004c008929301b628f441883b713361034534529386524a46206834e95532aa41a752818e064a0452c4a37862a28da947c207062a48dc4a68468835f04e409a81af03994a363bf8748a51700d401780711fcf13f47f38500a51308dc4cd5287836e18ca942c76700454a0e26d8022a503005400980110e221c3c4cd8505149949fe06e927d893e12645d7527b802a004c0088c8513320cf46a189a2a4f3377c5075273839a06b40d9862c9f8f160c31843579f8e0d5c9395277836e115293acf210bda2942939c87b105d49c626b85e6836706cc0e64da78412369a937c7890f0e01e2936c3b524d703cc1b5526987ea0dba933c70f0a014996211842500f1308e428884f084610946114d1990a2213c37581931a31498e20f84211e1601e42ad884e9e4f3c9c32b8853109e107c210855b00f149661699258a4c3055c318525f942a20f292eca1512721b2a92dc97b126149660c2842ea4af061c1f8525587da0b2c1f95253865649462068f02a49f0ff482a524d8fda3144413524b85ca076c14752499cae0fc417d8f92a48f088437552458d46490e90586caa48310f41958efb173548fe6de923d99a6278a91dc411038e11c291cc37f243a10ec45f5237927224a491ac6cd2467206c1a6523190c639746de522f8a6e12828f2d1e50d9548b611087890f0e0da41b6818f00f14896355832f12a92eb61008bac9d7f104c6c5c77310791a3e355832f12f5136e3b386a50f66362c42e84db0df23afc6fd89e50b931a3c3f644db8f66362c42e86a50ece136c2b8922513ca278c49c8c770d9620ec23a917f0a8625642e484a0a45700f491552258f66362c42e857109b600f442f922503521a943b390a50fda22744b3922d0d962f2450b868f107548b62b8922988ea13326c5c7b30d4a1d9c5118a21144a24e46fd8c771d6a307c3658cf119ca362c41d883d214a0b040e9854302fa22ec4808b9b0415136e3d986a50ece48a442e8a23144a24e475a84db0d9548a63d992290f661d9c91684e10fd948b601e87b30d4a1d9c4f289e313c224e463b8c55183e1b2c678883b107a217c160849b02fa4894915c891243d48a63528767214a27944f1893918ee1b2c778883b09262afc913c6350ba148963d9876705d60b846729223937e1fba910c1b50225487e2b881a9172948761bf82eb0701486e0698331069d4866206839f125224e41aa834d01b2034c40d832f0d9a1b3c3b88773092a2eba643c5d50bae064c64352178e1a485602784fc976f1ab45db500990424022909c01900360102908c6791129446e1d2911aa41f17942c38c8aa41b1624645520b89261742904c5b30c31481e06180f6a40b1ea466a5203a4020f325f1cbe3069d48060ea82b50521478e8f18a16a3ff07641064c6798ce283a462c145118947f63578954a3f71d9c3f651f985220b6c3ef51f7941e254c30a51f59282286a8f9c149028a03826a0c39f1a8147c62748485097547be4958bc91d4947b6822885e9d4b081c75251eb8b6630ea8f4cd6523cf04846da51e5979223e28f1ceb50fd9476659b85ef1689429605290a4a3ab2ce42f78b46a2331ee442f4c7b8f3231ea872c49d1ac9434e8a28207158d43462fd8aec97771eb442f4b7b91560132544c32d08024392315c49f0ed24462128d08910c107961e08a89163e2bdc0f290d323aa10dc5dd866d0ce219dc33a8b1304a218ac8688c848c5718d43248b110baa178c2e885df018641fc08780f102c218ac2c08c8a84a310dc5598a7f04a2217c3dd87c7162e2e545bd90d198ee0e448684b7b9566290c1e08c8523b618d432686490c5218b44488b110a3e0ac45bd85d4977710dc1fe8af710c2288c5108a29127237ec63b88a7190a20f431a86490c761d4c5888b1323be17442498bbb23c620c438191d916292eee57086350baa03c407385d1156a29143d487bb162e2e2c4d186bf0e961d2414e8bbaa3c70e1c8f0c69b08d5477e1d491a084a3288463b8c850c922c44326863507fa20f48ed8a29114e288c6fd8939086e2acc521916b162a17443b98493112209448ecc6a518921bec125824d08d1094621b8ab314fe1f143e38c49172a0714235825108d947565448b1f15ee2c648ec866d23a94776326876d1075476e3278407107d47562ef84c30f66111c8ea51d995122c7c57b91d910c2288c4998dfb22b608dc37f86fb0986206c2f28101070947665448447163d475e20291d38ede20f26c5cce50ece362c60f41e595122c7c57b81e5163a434c4408b19086e474c33685df09861ecc8eac85f144637ec8c451d395ee0e4421b8861144a3ad457b831523a616843d987f0a3a710dc4308a29114e) (ReplayFast.packedGroup 6 0x2f160088bc480f3004403c4bbd80222ef25d2c01117492f060088bc0a617064c0c383eea4a70e2c92953098ab612ea983c5510a554c162a68528a5570b2c9555303830a0582980c2c905514bfe3cb8850a5fb061c0b152fb871e0cac786cf0d104d4be61ca8a5c996710f465952f78bd627d297ac36b06de0ecc11352f38b42397a803c011200d4bc62068844975b127c24c8baca5df1a9497692eb05da4bba975cc1f13f64baa977d0c5172a094c15f889085db08d417686faa5db0814975c1ff175d4ba6100832f06a133b66768c2aa5cf21f443952e5881208241aa52d18d02178a95cc147086a06aa95ac30f040a094a954c67b10c14a5e3dd885e8d53125435486cea513110445a527590fa21d2934c6af0d62224a8e6c629234f162c3a451618faa1a0c43c419f833a067c43050a985ea0c8a7f1c8790ff221d2790c75317353a7e4df87f094cb0c542068f34948b31dc4a54a3d866225ea038ca11104d00c61758030806707740e9834c80630b7c234402f8d6e469a012c3370b6e25ea00ac0b1175d004e0ae862c802300440098015005e291451e8333133200944f98e9f00e1009601280310066294620e836e80e30054009801100e2004400a80131fc600bc5228025006200cc5288a15196e209c53290a906d929460178a45004a00c401992b4947b00bc5228025006200540098011006628f4219899906de0fd420e89f31d3e20fc0178a45002200540098025006200cc7908a5106da3f8c50a8cb7104e2994854c3b50bda268251eca3d1fc700bc5228025070e3f8a51ec02f148a00940188015002600440198a3d12663bb44a68a09104e29941b6836f076a0fd48b089a0947b0054009801106fa42a44f4802f148a0094018801500260044019836d257228f41d89288a15342a41be50f58c8220fa854c02f148a0094018801500260044019836d07664a226d5d26908d529b620490a894b311441f54a3988120d344c6c2bb08d122f606b88bc80db192473e40358f962222017d275147a00d4087806d006200bc1abc1310366178a01ac0150026004401a807080df19246a140358022004c00a803514da10f403681cd24ea28f41958389006200bc098810106fe24c44998a2310c2217c336835719a649d451e929714da0cac0128015002600441db88230bbe266c35184c312f61eec4ea8ccd14b2081c87a8c28806b009493a8a3d00da07344118035006200bc09885d7020229440088015002601bc33f898d0c6e4aa43518011002a004c1958389147228546a1881f12f627cc77689ff06fe4b446d54a398d462552037c06f14724734532887b1c4621d460085dea39b3c842f58a509b034734025492f91fe083204dc5710df101be03681cd069201bc00a8013002227cc217809b24ea28f41958389006200bc00a801300224a5c09881011b0224bc4f44d81881a49d451e80150026004479083b714a2266c3248d4306f70cac1c48a15143624a449988a7069a36041bd409b804a01bc00a8013002210c4219899907d6026c43c4e7b9cf6252a828c81f046e4142971c2a50ea14b864538d4e9dc724cc77152df8606116a497c92f06fd4b76152845107e54b6e206843d06560e245118a2925b324a449988a7069a0df412592d7881a11a28b4c20322d141b6205906ca5ab07040984d4f871210cc6a7409b85fa026c3ea82aaa5733c8495c52d3881a036c32492caa5a300940368015002600442188433087a2664536887b10e621d433f86870d12406c04d82fd07e54b3e38883b8a59b20bc415870b07714b2e1a78929259328546a152c7889e0dfc962c1a710c14b0e2a1883aa58302cc0a551d38826474a95fc6570bb1250e44d8942a57b11dc28852bb9bb20fb295cc5f314a14ade3428628a56b37641b752b397ba3482954c015002600442d992a8a5630e1c13b52af8f561ab46364647886a191a7c4c44b1f1105d6237817508d14ab61009156a5570f7415452a98cfe2632953c3fd10794a96104840906994a8e2268f8d10bd4a86152874a9d3f005400980110c6a192474f89f4a53f34742f1528b887a0df26d5c82713d12a8662a8d16804b00540098011004a01c252ec827149b27f4524cc551aad29061038a2f9b56209a4e2c1bf03720fba012c0150026004401283578bd627a2038cf2113e900960388a45067a2714550802506ae01bc036888108590d5e4e2882e804b01c452289c515420cf4036806f085a0d5c5368a49002a004c00880231e4229441948a2f004a4a2c5208a5d0e161c5452c8a4d0d4a1ecc24e85a1173e397c511876b127237ec4aa86cf1eb24a6e874929391f6082a945c071148a2714550833d14920fd482a49c580e2291400a801300220ed493a89a080e300540098011138a27cc038888124ea28f494b882925164a4c526529780da00c401781ae94c31aa4355888c94bb01bc017803304fa0a04179832280e320ac0088013002a27144f98f21104201c40198a6114b2452c38587030f0a1d4c4cd802314ba4a5635692818f5638d618a823724461bea530d295149a3c84528849d0022004c00a89c513e60ca467e929714c22004940871114da0fd44cd88510d4a081c3bf8c4914ba26cc3dd8e34a52f4a545268f2114a20044009801525364a5c94ec3b7105d4a6e3f192950d861c6a94ac011002600544e289f30652)) (q (ReplayFast.packedGroup 6 0x21ec56c8ff11792334c50b89e3173a36f455a8ca315613aee7588ad10f564db4564875500d622846858ac10ba2122425d80ad014e2ed46da8a23144a37ec75a8ebb1b7a3b262618ec8a6db22846858ac10ba212242ea808d0d7645ac26b898b2257030c2f24eb19142342c56085d1023e02b4055808b011a21fc7588ac90d6e1b5c36d8e209d6301ac4508d0b1582174424486c309761c3c4188387023e21fc56e888115b2175405680ab011601a40468eb12256262c35f87a51c4144ae56c808b0112023407380ed155a311c0e5840d173610f47a4ca4508d53ac605680ab011202343a9875d10222b343a086bf1316031406186311baf1a2c2f14d0b815a029c03585bf1a16447c6eb8ad124ce38926ebcd0b1592047c7a48dd71d622af2760c6491b913ac63518d3f26d62b643d9887b15b9375e7a4806b0b7e342c88f8ac9023e228441080ad014e01a428084f910521c54261848d15623b0456e887b15b21924895894b1382278c7588cdd0f56167c56686bf1316089c9b68bc9142e21149788dd6a6db02bc5588ac910421a8c538809d146a1b2c7168499156a4bac53e841101ca428c556512b90421a8c6698c770d9a38b442281fb1bad3b065da8ec117ba289470b511f891212fa760c0ad014e3b0427c4bb581160224046806b0cda177c2f18671176a123482c852b0c5a1afc064898a9e93342c564811f1142022c044808d0ea61d9c3aa8ad9159a21ec42a86bf0d7a2b741fa898b0f663d246758bdd144a2e7c55c885d0cda19c45e690589e93130c2ef85e50cda0434556843d0726072c6cd88649a171adc56686b9023e02b405580a7011602346858ad1110221fc3818ad915ba1f8440887bb0ea61b6c32492671076135c5078c551e9221726d7c15f0c61342e35b8acd1a162b649b687ab015a029c3248ca91b922af450a84ff1bf6447a685c11f26da20c41c386b7159a228435180ad014e21ec56e8daf15620c549b78abd0a0213fc36d84c310aa365c1fa89c9114e342a6d7c3870d76228405580a70116022404683b3076e091c6238aad087a0cac13d912b0dba36ba9b7c5a10d6e2b343d586bb0d72262c05786a314e2027451a83150fe227944f08dfb18aa365c37d8db5098e132433b90c4a6db1adc56687ab0d461c243858abd15624d9e18a85a10fe227949b2cdfb1c0d375e6b58ab4823f2284415811f0d6e1c0c36a87090dae2b34568884f157a174456c8ac11953371432489e318ee372208fc11f15ba20bc1c3882b1142022c0448069011a01ac564936515a21ecc9b38ad910a6213c1fa87530f421af47688c4719522b042e885d5248a12ec06889bd0e2a24b46eb8ab099532b24046808b011220ac417936515a222849b38ad9109e1d4c08f8add0f6601a403587a11da2311c35e86a3015a029c2df84bf26d62af438a84f91562130c7168ca919d54dae2d0849d0fda4da691e86caa6cf047c56e936515a2136c56453659056228403593649d4f333c753411f90562284035811f15a21c0c9b2c70f157a4d849ae4d3f8c9234fa739c0ad01561d4c3ae8e72a6c71f2c566411f9056228408f87090dae2af49aec5d1251f17a4560411fa51e2b64417838710562b243b3935d156a0ecc1da8ab1155a0c5476882370f5221cc21891d1129a25245d382550706047c12c535d95924a3c56c882f070e20ac450806b26ba2ac41db8715155a0cac9698ac10ba24d8624484baa6bb1d9c35182070d9a2f2450b8b9a9da31f8c1d98ab11da21c6a947c7e310562284045808900d201ac429884f0daa1e8439a88731b862284429882f109e01a43f1806b10561b543d0873510e610c4564875307ea0e1c0458089011a311c947832b15620edc38a8aad26be44ac9ae535f89124c229aec5d115814d6e3149058a6b303cc2ea53578d9e206c1a853558f0e12b43a4858909214d4e20e8f4ea6a31d54396518d971646329a7cb311cde2ca29a6d1af07994d2e153874ea6870db41b4818f26854d2619e8369268f106420d8078a68b0cfc35d836d06d21bac376818f0ab64d0e16b8078a68311443eb8878a67f0a941f583030e9544661709118a67b20ec41f876d080e22ca99dc3b3076a014299cc15703294cde4bb8a26a66b1aec37753338d02056c31653318aba064c03c50df8b72437a997c33d24d54cb620f8850a097187c30a81a302e2412a995c853109e10846685329974a10944295327927224a491986cea64b0a2c3994d7f8ee235fa991c1bd0225450e8a1868d107d450e50d88a722854c8619f8341200d4c7e42f8c9b033e0b8c5ca4beb97d62cba98ec02d00561b4a98dc025066a224a98cc06513b21dd298bc82717ca359298ac0ed01ea058a7e3cfc70c59268655680190036005c4d0531386560e241be5311831e03da987c7ab162d4c3657b8b1920aa2c32611c313116900460088c229e4f004479352638022498a932c01124c9484e008921298f7004463d526f802249ba7cbc0111f2d48b6008922c9a33004468c4c878022321a789c0111e25454600891508087004402150138022404a75cc0111d71403e008900e9e5b0044796409180220242806c0112019228e00888a2811f0044047404180220102049c011012501160088044a04f00448134f0b80223c2a3cfc0110f3d3e660088f9899a300446684bc380222f0a608c0111821) (q (ReplayFast.packedGroup 6 0x20444098883114220a43878abd0d4a08dc75387c50f8e420c51193991a0a41643368629272e177a841c43d14e202a4053809d146a24cc6fd928b07061bf419a83370202131c09b8893155a04144614f4f95b22f54558843d01162164044845b24a62ad48418acd0d4e1eec42f8a2118ee273441e872f07ea0ff41418f4f157130d63d68c351b79420e044808b011a2b649ca905917aa2ac49298ab50fee10f408f939d0e923b662938e788fef2b645ea8ab1072210f43618a71013a01a451a806b0ea61e9c3d287f715aa209c4ff89fd141231dc62a88a7107620f47c58d05193605f43268691081e420c23747f797aa2ac43a99253156a10f49ce8089011602349ca90590d8602b4055806b11421fdc40a870f157a1a9469f8ac11db229d23fbc089011602343a993950fee41629cec7a922a7217c5118d1d8d4a4d923fbc7f71a3a3b66450811f00ce007c29386290ea218c47fa8e9b87d2208a68ec11f1cf12f5605680ab014e022c74d8ad122a61ea468e8ad50e22205440888810ea62b645ea8ed8a72b18ec681939897ab10f45ea8a151735347674d8ad122a61ea41ca882713fa31544ff8cd3104a10f442c8a71013a28d445086a50f8a1f1c3dd8acd272a1c4c55e8d1d15b235fc7c58d05117e450c207841111653476044808b011a4e6482c811f0efe1d243a5852727363474316539b8112019c9cd801d054e05829cdc08b00d2262c0af82a8a73319c468253978916135a9cac0ad01562054408877f1105454e8a9924515a9454e21e915310bd4dfe3bf884ea2a73a6c5688711087a02ac053808b14462f5476ccab507660a0413f8213048d2f564998929114202ac053838906564c4c76c822d158209ec5ea85d49db324cc49480ab014e0e241959313045a09ec13f81fb076e38345564e9b9db21f8c42c86c3023e02ac05480a7011601a404688a11d362b049ca8aad076e04e49bf89b91946221455e87df0f661a949b587530eaa2b343a5885506ce10748a98276a72b1b0c74d93918bda2b0274dd391114202ac053808b00d201ac2e885d50976008424285e51cb23a6c1159393848e09da9c8c8a1023e019c651871510620edc2ea80f7018e208a9c7c17708d54e36068834f01e62ad29c5c40d27130cac1a74e75895e39d29c3c411270b194c41f5383892617329c0d2db1a094dfe05480a700ce04e409b80c301f9308e1868c22a6fb1dbc18987eea6f71ba4377826d0e3d4de63dc844d10bd4dde10d836ea6eb10fc3e3885ea6e7033477a83431315159e2b385750fd94dc629386289c833904234536d862a11c2958c7df0e9549161ca8cb29aef1d4c6de43af883a35da08fc11f15aa0ebc7704e21891a135a69dc2bf08d10ebe4509015091217541d786bf1316030c2f28e211592023404580891142175480a8489075e1afc4c580ed188e1a8c08f8ad50926039c55683a7104e27fc66986cf040e2ac4034822b00d64d8405580a7098613a469b822d04f50ebe566806b1c4240549b08493159202b405383af09fe130c69d8ad10f563f2e3aa8ee49a77388408f8ad500d640549b080ad014e13fc2618d3b1c4f2f7450289b49a7734ec56c86a3015a02ac6cb86f915ba1ea443e8814875f2b3471088a10baa01ac80a93610912124c08f8ad509d217942ef80c3131607b40f992450e262ac47e58bc9140a209c1d283af1c4e2ad27e5d015092638845648d3b15b222843518089011a1b2c3678753040e21546cf8ab50d1610747e552459c422b2408f8ad50156029c568871925624c5a80ac8a10ba13aee2188fb29cab195c44f4e219c42047c61fcad50bea30fc55e4e218dae047c56a88a11d7534ee4508d3a9bb7057c1f84d3b823e2b5405580a71a7640542f585f91c422b04556916b0bbe178c2e880e71592130c24684e90252262c72a81ed1a6e0a046ed5015823e2b54774c5d51dc13b263ae86cc9c3f1dc441d4d3b9a76387a710cabd023e2b5403585ef0bf62b0455685d10baa039c24493610d76262a69dcd3b15ba19b47648acd1c422b443d98db50eae1a665108a2518ee3ad434c4e219d9234ec05680ab011602347748ac90e0a4dc47104ee99d922b3408f8ad50eba491408f8ad5179228147744ec99a762b7435b8ac909b62b4435e86bf131602b405590151d9217442ea80c5018618c42f2873b0e8213a44084ec9823e3b8456a4d3b823e2b5441b8d3b0ea64db47648abd26e22b24758883b142a24e4922d2451dc14dc605680a70e0a1b6c280536d80d201ac3d186b70f4d3b2608f8b849a7734ec76453579302168a764c11f15aa3aee2e88ee09d63022c044808d0cfe18ec82c4d3b81160224046867f20b234ec5688eb11c3f047c70f4eb18c76124c08f8ad50d4634f456486d7187f30fc7704d3d8ece34f269dc0890116023433f90590c761224249806b1d621b5c564911f097613a42ea85e50186262c35f8acd0eba34ec7f84eb1815a02ac4088869102d342e45390a2976b0fd41aa411f80d622846858ac10ba212249b684bb15923ac456885d501a2124c08f86a3015a029c0458089011a3aec35f898b01ce03b45568c4726e22b745da8e17144624e44948dfb073e4d5c67582071d914dc643d8ad90ece1b2c9b7cbc9142e2e7275dd36d15923ac4568806b1142342c56085d1091212ec249811f159a1d543d58ebb15ba) (ReplayFast.packedGroup 6 0x2763fb8add14ea39e421d84391eda08b456a83951a9226d44fe8ba7140a3ad44ff8cd710fa2b444508263155a29c405480a7013a28d41958381020204bc06892e5069e0fd4205845f2046259442a4f6da75a2ae46a48ad5136a27fc66986c30156029c045808900d2023413b81fb27824ef42189373188e08ac4fc92fb06863db29b9c1fb15aa39e44da89ff19a622849b953c19cf2228440d832b0d9a0ebc55a53bf883a21529dec0a70156352413b81fb275a2ae473c8ad5072a26d44fe8ba713fe335c66988a104c62ab4054837f020204bc0688351156a4dce20e9372a75b39e456a83951a9226d44fe8ba713fe335c66988a104c62ab405580a9014e10cc199837d06fe08b40808277025e07ec6a68ab506ce4dce42a8753183d352656a87f715ba29d473c89b513fa2e9c4ff8cd710fa2b444508263155a02a4053808b011202341c3937315720ccc219837d06fe04046a48ab10762311c1fb834f01a204c26a4c3871412229c5028eb514e2027451a8a37062a08cc1fa83f907f6355442a90231a914dce1e0838715aa1fdc56e8a751cf226d450488a7140a320c75a887d15a222841318aad14e202749b98ab5076210745588855062a1d4c3f987ef1b0e15a42cf8d55275a22fc11b88ab009a09629d6c7f715ba29d473c887d15a20c5450488a7140a320c41b809d146a10e4119846902ea4ad44a1c943082d4dce56a93731dc14e4661984f8a6e70cac1c38ad5136a27fc66b88a104c62ab49b983f5271a17529b9cad5136a27fc6698e79114221543a988a1275939e653a8e790fc622229b1cad504c63e8e7d18aac9cf32b541318aad1f462b640458089011a311c5688e79081a2b4456a85f5157a1c4c558917b840e4bea898c2a70e9539e673c8ad504c62ab40458089011a26d44ff8c771f46440e5cd8c469cf31fdc56e80ad01561d4c3ae9363102129d656a8263155a29d473c8fa38bd622849ac8ac09dd303cc1b74e7995b239cc0458089011a311c508c40d142226d2690cbc91a4129d656a8b85157a0234045808914ea311c1c788a10656209c4ff8cd71dd202340458089188e0e3c45080d122620d3a6e5c0a9014e04e253aca7515a222841318aad10a60fd420e8ab91b9639e45584d8d8866363273cc3b1015217ac7d180f31581372e1d588271412229c51b4a759142047c0458089011a17ac2fa8ac1157a29d442993bb104617544de83f5065226dc068892d188e227e1c7834e84c739e46e58ad91ce6022c044808d04c6227c2068c4684c739e46e58ad91ce645ec1314e738fee2b743b38e7315a13b463b392529b971fdc56e88a11cf2098c4de88a70bf22b5442983f5277a072c2358ed1083a372a768ce790fee2b742fc8ad51142214c9de83f5011602240468c4704c626f4496832b069e034406d85d5158139e63fb8add1cf221ec7684e7984c62f2450b87f715ba022c044808d15b217e456a887f15a21d9c44f8b9d188d227e08f93c71045098e35287f715ba098c5688e79113e4f0c56c87f715ba39cc366489f8fee2b741318ad1272239e456c93c10396047c04e808b011228d404693c510464f1c6238207041208041cf840d113e440c31a864d0c9e224448e82e1129a252c4948c77277e11cc9b98eb10c59440e20687cb25e2286c453846b08623d1244fc40d023e208c194889f22062aa29e3c1cb067a2ae41fe839308663d2441e4ed9823e3b629e2c26315a21fdc56e8e7915b239cc9e1c87f1da10b86235847105c20c5a9e0c8a11cf22b64566875d275a4e4273cd39104c62b4453ac8a10fee2b7443e884f0ea64eb2131ca7515b21d9c64c86a50d96098c3f188891142124c352811f015a029c2e88ac11a7e2af427c850109a21c5455882071cf22ad2131c2631da317e456a42638d4a29d456c87670d9632640fd81150116022404688a11da2311c716826315614efe538809d146a0e7c206921b1f222eba768c7f715ba1a9453a8ad90ece1b2c24986c3015a029c6e18ab1062a20bc11b85f7157a140427c8ed109861ea437e8873139210c445391d09b870ecc4174a758fee2b7445085f915aa21ec4278dc30ea61a9408a808b011202346238e2d183e1b2c55881fb04c720bc13186c30156029c033806b04f61c5455e849d1582175453a80f684c7098c4154dc383961fdc56e88a110f6213c42993bd07ea1d4c0458089083a2ae46e1843310e611ac3d4894f1d6a36f43f68ab10b420ecc79d8abca77b21ec67e53bb894e17429dcc32b07014ede24e93b58c9234f29d9c40f10794ec635581d30d994ebe3e3885f05d6454a6c5c4051b154eb62e893ab8d4a124c36553a999a61b2a679ccf3070129d600f8a74a74f007c07b53a59bfa21929d1ce5110bd4e863888830a73f335c1aa539781160224046866d0ce241649cb862ca73b0afc1628470857b0af418b539b888221829cbc5272735454e35286faa10718ec6a24bd58756209a3fbcbd515621fdc7534f4f8ed622ca753c43d22a51fde3fb8bd515620e447538a23196e209c56a8ecf8f662b444408ece9d4f0224045808d273241643fb87a917aa2ac41c8843d10b2116c08f87b30f7608dc5688acd1d9e1dfc44087490e962b542938827273627f45d3931320662ad46488ab88fef2f545588391087a216405680ab011602240468ad90fee3d3c3b38ad1273a)))) (q (q (ReplayFast.packedGroup 6 0x391a72cc1cd039e062402781349cab063c2174e538d0e1f544384e4580ce006400d801713e5389627e84ff0aa612fa6fbcca916b9369e0dd8c009b2f2ac456f427f809e09fa021c30100ce010a6b4cf7f107530fe1248c3e82d70d240b545158d7a14523edc7611b4d1f66033818300f1199e3ec80990fb5198e33180750ccd337e40d931a987f21640f24bad80564bb256ec02b175905ae42c816a95b300ec86245158a2a4d5256ac389248129061d28a40959b122473a4ac990423f02560c6a726a12af61ce914095630e7c9694a6d873a29b2556c58b201523ce3568d96914300f490f46db8d7e4d2a08fc477245d02b615c88f281531ae483740a78db64d7a04ec1f5255502360f4930081170324910406b80ce337a021c0190085019e04e8ac900ce2af4035870911422b52044c2250ddd01ae035809d187e2b22035c09d159201ac56c8067157a37dc56080ad014e17b427f8aad09863ee489a83b710f62ac456e8237087a3b3c787406b811a022c044806b188e0274564811f015210343a98acd0dd62b040fd8649170b325c4c54acd80ce2af404e8ac9023e33ba450cee11142019c55e809d22d62b224b2c447206501ae0338abd013a2b240358ad51bee2b042f68aad01570ed47dc406b8bf23e8a033c5f515aa019c712811f013a2b2438186eb03f601ac56c808b011202340558a23125225946238ab9881a262a4b2d28f0bea2b5472989651559262e1c48e44815717d456a80671c4a3aac43f8add015602b404e8ac90e0639c440842638c763212035c067013a2b247568b8480d310f411b931280cf01ac1318acd251e3954427888710aa02745648ab9095e047c03480670bee175455680e71ca6262c2138ad18686208a566d28f00d62b741318ad1011602240468ad9202a2b342fa85f715aa2ab44508e531cf210f477a8c4715624b6c430406ba51e02745648ab9095e17d456a8d69159a023426c8c8b023e208c450808d00d617542f285df018e396433f898b105e21a47e04d6984c62b4480a8ad91ad22e126afc1c51abd35a64508d6884c72e14034806b04c61e8c811887b11422b343a98eb115a1408e04e8ac915721b8441550158eae02a2758c5a11d613aae04e8ac9015a02ac7554f6da3b6419a781c33101c13bd608f808b011a2b743ef874b272e1d2276cc87b10553ac63568ad10f56022c044808d15ba1fb44f189e1139a31543968db50a0619b4338935a84c7027456487530f0a098a750c01d01ed389604e8ac90ea61e3c1314e0f8f561fb2639c04918e6383255cc8a126b9098e56c80a98152098a3fbc7031bd102a60548ad50fee3b821bdc403155102a619487f7158219240458089011a0dec063834501960d0455c8c470806210c50a89290152350455640a98152029c098437b8fee2b0404e8ac906f61c24712437b9c1e0dea708c3fd146d383e9e38aad136f0ed4418437b8fee2b0470887f700ce03f44db808d011602246238ab11582192405480a7081a4bc4098809d159202b4053810106f610cc55c8343131617a455e84a909a213e26a4c38d1c1926de046808b01123524623809d15921c2c19487f7158210345cd8a15125226dc1c383b725a62ab24dbc3290156029c14081fb07120d323fbc09d159226dc56a8df7157a1fdc7078e79813a2b24739c70b14e9375621e8c171a09352604e8ac90e1602ac0538d489aa719d444a49b7872a02340458089136e311c195840d1aa6285445091129aa702340458089220626de6a987f7013a2b2411089b71baa372e0798dc187620db26a9c09d159212bc80a4d498442354a69fc40310792ad62ea80c30bc529d61db883094e310f498947f78fee2b545588399104e27f45d38a0517ba27fc63b8237023e022c044808d107a20ec41186350c760ca482c837d086229c456686ad1b0a1bec56e87a91d6221e2538c11f104629c404e8ac9068a0d0c8b3898a94e32ae477a84030c623b6455a47f7813a2b246fb8abd15621fdc7074965813a2b246fb8dc08fef22840458089011a394c6238b9b081a0e7450a89290baa0cac9c6435f98ee2e6a1aec6a51a7d027604e8263823e208a097c40d1551027604e88a10fee2b740978a7106ba098c3a9885515b21d9c739887f15a1098e097833f14e20d7c4b28ab1067a2ae43fb8add013a098c55689b910f621fc56c8ad107fa4a9c5228a3694e3098c556809d025e0ed46e5412f825e027445087f715ba21ec42983f5109e1d4c046808b0112311c19486c300d2019c1c48a71084d04be04e87f715ba2b6453a887f15a21d9c0974a7595b239cc097c08d0116022462383290d8601a41c4840d025e2ae4538c343045625947818ab092cb02741318aad0156029c04583b7272504be2068389065202741318aad0156029c04592a7142a24a4539834d156207ec1db827703e2091a04ecd491cf21b0c034809d025e10c42198ab912ca2ad420e9353067a0da451ac1e9044d25963fb8add14ea39e443e8ad1013a2ac418a8ad5072a26d45028c83040e4942097c09d15622b541ca8d49136a27f45d389ff19ae098c55680a9014e022c044808d26c6311c195820706fe3a841a8409d9cf22b541ca8d49136a27f45d389ff19a64eb455c8f6d045a02741be931306524f0455a81fb083a0da204ed3ad1572352473c809d156a107419e937306d1) (ReplayFast.packedGroup 6 0x52d62eb8a8501ed3e4e0fb8f92a937006c26a949aa967149c3a454b1881a11aaa57c2f5102552b600b801b13b552ae2c581bf06060062a54c8ff116d529e29393e8a94b0c5479a4c7587fa464c63a894aa9471f5443c54a1896e1742a4fcb37167e35bc59c549d98ee3d7a9a1c22326861bbaa4dd02b0bcd526626985e0a92f1f3c18e881099c33384350549583e207ac13d548f86820cfc4ed484d909a523aa49c0ef06d5524620e93bf291f0dac0778cd0a91b190430e548b8132025c03c81630a4a5224192879d05b1522640487ff05b1521e2ea85d1031e156c03c54858c5a18a40ab851f00f1005621e86f30d5e00528cec40d129a285451192d708d62e6c6a182bf263e05dc8ce4cd988d233641a64f95883e3e52a39cf2328e65202a41c70f1bd15206428884f0cbe499200ac40d07120cac42f8a23144228a4494893318ee229c1be837f1a862e6c51c834f006605ec2a3801486770f541e883390676101c2028baea8ff35541ff547d842a1bb270ec7bb1c3a3612419c833079951ee18a91d0a8f30fd4a3bc21306d151d6429884f28e71e549325471a0e642249cc51c988664722a37ce49189951b615180189a270e846898d4ca8d71ab45c654698d5a50c2a33c3f1036e058aa32c7dd10f1518e1f583f108a6058aa30c85528bf1084a2ec41f00f1516e429884f084231eaa2cc50b1169515e43e94531e46515620f8f0aa8a721f4995545186d238c41b7544f8d4e35bc3ae8c049a770b1469d498d85822632a26c391066a08bc945544b9442512649e8f2aa88f058c03c81b7083e511614d83eaa8870f9c9ef54418f9a1f3c00b543fa87e1af435f899aa87f1d243a782fd0f9a4602998c0e70ba9019e0339330a677019c99d534380ce4d0a9a4c06726914cae033932aa68b019c9a2401180ce0042793c0671e4d498e0339262a4cb019c9324c7b80ce31ea937c06724dd3e5e0338f96a45b019c9164d1980ce3462643c067190d3c4e0338f12a2a3019c8a8501380ce404a75cc0671d71403e033900e9e5b019c796500d80ce403200cc0670031005e03380168037019c00d502b80ce40aa785c0671e151e7e033879e9f33019c7cc4edd80ce3b72791c0671e4533460338cd09787019c5e14c1180ce3042028c06700a1014e03380529803019c600407980ce01e25dec06717792e960338ba49783019c5e052fd87e20fac0db92fca87b16d42db8b98a877082460f82c5069950e63bf874ca86f019c32c865500f150d60799433831a1752a18c32d07422e32a17c0f3282950b645b813f11853b263538ec884570b4c115542b8d721aec4f4542980ce4994428942785aa0dba897c067003644baa12c55b0aba1762a11c0670442491c376855b2685508621e8b72a83f30945d38d75283b206c1c0541b8d76090aa0cc43d06fd47261ca91c9104d505e7238bdf06fd4d1e0339346a82b49ac1b6941385a650460c9842ca81f0b5c16a8370a81b4684a05ca45254d50263248d44a80f20845f486b9133550160338ba50e95500e03380791786146c314518180ce006c8c0540180ce49943c78f2ea7ff16149fec633189e18a49fdc1871f814fe62f193f78186044a9fac45107d60bf443c4f9b837e3e6a9f9cf0718914fc61c582370d4a081c36789b3137a2e9c486892d06fa094c22f834c99bf0c548e88af3076a11a41fa817515ae2a8c53386a5046e4fc4597833d265e0da45a681fb04a6241c4828cd3184a2e9c60f86cf0dfa0df43b4876b08ea337c45b53f18d4a3554234817520660fe449a8eb517ba1bf437d85730f6e0ffc5ca87f30ed222429f7c8651bfa454a9d2c7b3274a33929f6c6550c614fae21e8864a7d31d3c3a482fd05514f9e0338019002e006c4cc53e18e924f843a653e591a223629f1c0670f9640343a6887327c31afc9efc2fb05514f76033865b0cba49947cb532980ce4ca442753db80ce12d48b586e90dda2a142ae82d500f14f6637486f10a021aec0278224a7af16042458528a7ab008429182aaa7a70d141a189a29f8306d47e053d18eae2c5a9e7c15707e10f161e28618a79b134c2ef427f8e2609fa72cce59026d4f2e1fe90f4a79316643f653c7846e08ec10553c5881e0c4c23451c99412229c4fe8ba713fe24f463b83fd0666321495391d720660f3c1e6854702e21d5c459803103b64722960c61d0c2a069496053c38fa221c29e0c31b10254ef61169152a75b044404753978376033a138c06704e201429c9c2b3062d4e362bc9194a6e728845cf4db98d4a36e29b1c44706660e12085c10b011d4d7e2498d3ca6bb0794586535b90764d566378d04a6a3136c58c534b838a0ffa98dc2830e5d4c3e5cf8c6f254d4c0626188f2a5db25ec51088669c9b39346a252e585a60faa969c1e105214aae58f928f8f762c5a920d2a7245f31bc7f652218f763a9a90fc3331619484e2a7852aa2830e246be5113a4f220ea881cb2b164e3b4457c50c5964e081c57c506f961a0ff4986506783761152811c6330c52061c0b0501580e619aa805cb2b0ece2c9a7e0c0c902c1369e03388751b4e21c27d1cae1161a3c3e1c9843323253bd66a18b149dc3019c00b92129d9f1a943654eb1a61e2c62756c4eb09da157a755ce790c6618a40c385550cd539e62bc854b0b5939d621586330c52061c2ac866a9ce3043c2f14df99bf2)) (q (ReplayFast.packedGroup 6 0x288c65b88272a655596ab2842b2abe570c7d48aa4ab8710ac3184aa58036005c55284beab832d945a78b6d16822de45b986a7276d56769818854aacb10acab286292b3a115aadecb6516da35945b9559d90da213aab2c095085618c4ace86290cda10c424995650cfe56f4adfc7152b0d56f63368431092656e6adc948aab272ddcac98b1eab770314aaa55b98bd6559aab2c0952b3a0bd4181958d10261c4c387886d2ac954e683595ad10c2288c510893918ee358c7e695389ac72d8c5b58d6316e156de7e6883cab6b2de47fd95a52b672e4495355b1964656be2f68ae2ab5b2d945a78b4116f23fec1ae55ab89b62dbaad4c5eb169956967f98b78ab472cbc58e8a731611567625e84c1003e2a92ac6c4f10aa61302aaec5eb168952ae2a988129f9301d403b842c992713a424284bc97d32fa4acc801929563f24aae8c929f931aec372958c992752ac5f48fc92b32006422894dd07b6215478086290cda055c1a182f505f60c0c218849319265674a86d06b2b461c44ad28b6316f22dac5b888610eaa5432ad2cfcd2b4a21845118a21127231dc365883d2b4f103458a55a596ca2c7c5b9936f1fe5568ea8d95a110c2560451189392a6d56865b28b1f16163fec929559d8042566cace94770e3612c403c959f842e0b62acec70f1026154c25d559b90523f4a649d4ab29ba0f6c42a8be91e0218a433695990032114421884932ace324c7668b7899270e544da956313fa324c7f954ab97d25664a558018ab3306fcacbc1b70c595656442882eab272d945b694f716e556462fc8af4a11342248ef558f8bee2bcaac2cfcd2b0a2d8aa55d4ab2abb1afcab954ab812a3f2400e955d29b93f265f480211f9252ac35d86e52b06563400c815d037e18bc780851f054e12e43a587050fbd56361a182ff2b170a840fc558388a2114c00c54ab9f922fa40108431092612fc21584bd0aa61b6c31481bf00321144a5587150e1e560cac4c66d2b0f41acabd958110c2288c49c86cb1f9a56165b5875516e152ae0df801905ea1144a55958390aa0f6c31854ab8db619b4218956729561c4c2f5948aa95752acab2552d96f254b4ab0558196022d74abfd2972afb37f4737557b96162de45b68b731fe608dc4d98c25176d55c65a38b4516922bf43d68ea6aac32f545854fc9804200747e486d7097e10ac03a90f10c513f265f4956109d23f24372870d0e1255c47809573003206fcab980192af306ec2f0557783ca40dc5965575965a2c8c2f98ae2aae70c0c17d874aaae310c4314866d037e006403582fb03f20ca419f867f2ade21845118cb7206e2c1c61f8b2caadf2c2c5bb8b1f074a2c2c5d58b76aadb24f46614fc9804212fc215955f00ea3f22ab5cb0b16f22d945988b6d16e60c543d583fd1e7955a633686cf1366315443091b2aacf54bc5bb5565aa4a1c62ab1c9b3179231545028861104e2ddaab0c021097201d42a68fc92abf06fc0db862e9f9300747e4555daaaa1752aadd55303ca55665988b2709b62caaaabc21700f155560c18160aaa70794597554f96c6553c5b85551865a330aaa7cd6516d52fa65f485810b06177aaa6cb0716d22dd418a87ab0eae3cd2aa5c135026e062407e5549a10e2c6aaa3c6ad0df555165958b19210e2bbaaa1c6ad168d55065ba8b7116d62c24a9fc7ab0d5a38daa9ece1d168d2fa65f4809701322e8422e553b89d2177aa9cc6cb107654c63248b4497d302641a18be91f8e0f9ca9886bb0dca1c1ca895537a0d654d63678ff1162e081c58155318cfa54c2a99cb6916c23fc45ba55318c52145c01093cd097554be5b48b6116ea4a5c0908ff0aa5b2f947f9552ba0d2217aa94d1b316ed548ea918b78aa4f0c84a92c8831025548e5bb8b0b16ca3fec5208b1eaa4308dc70e5477876651daa8fc3b306d154765a08b6d1fe648f46e2551b96c62c2458e93f186564fc2a8ccb0b16ca3b4458f551796e638745b35515a00a2bb2835c6a520d5544e12281f8aa2307e4386824497d32fa4a87c099012e116aa86c1210d95541e443884ea9f72dc45bc8b6b23d22d8aa45cb45169e2d1c8f48b4897d30d0c5f486832a0e53ec1a1801d1f8e0f9c1ed81570c52208c28b858503da4d8443887152915542e2158628aa1351ec45389bcaa0f541428b9460aa0b18bc1ed8854aa07424c58d5501874253fe1958baaa9fb0cac95754fb91121a0c314858510e153d6a7a8b1aa9f32dc45b58b6329ef0e8498b54f596322c5c58a8395262d53ce0ab818f07e153c62fc89a0a5074a0c4ce54ef8aba1d22a76c0790a3e4032a75c33d0e961e047cc93cfa68e4f3aa74c6590ba9539e09c8f7900a95396103839d04ad538e9599152a2eb0d141f94443888645d2a70c5e50bc6161c71054df8f7e1beaa56c019295937e63568df8a5ff108c97f4a51867a2942a6ecfc71e0218c2a6dd48f06dd536632b9151109e1e1463d8185031e535e7e386311e021762a6ac7cd0f9e3b82a69c813101a0bc41638707064153461d094cf9c922e72a66c095012e1f72a11c7072845532e411833f06820112a64c82106d9531e5bf80f30baa15647859265298b08741b854c3821e3b826c0c1c9039636029a5d34b08dd41760a2905ca9830eac85654bf90fa51caa5ec10d019d48fe7528755247d52ee2018d3f297347d41e752e78fa64b9aa5bc4031f05) (q (ReplayFast.packedGroup 6 0x58fc32b8883295e5a0ab44c3430451591641086bf2c895a1e3a7874b0a4a1ea442f94acad07116c0dd81bf0bc15a06552963f0cae117422996812d061c1c44496858cfe59046008870ad071174552963f08a65a0425a80550cb207342e785590dca557c1dd81391fad5a0655296778ab247c4b204fa58d061f547d2555f867a557ab1fcaa508ba349c69486d70dca13a438687052c7e59dab3ed573053e1d2c3a785250fbd58deb1b8b74acef59dcb3e95732cea5a04292874f07ce18cab40d5730bc259fe0dd8ee0acfb10c4b3e961196ee2da4583961116dd59f681b89fd2cf731542f5965cacf3350cb2c56778ab20cf4b2b866b2ccf221c00856539786107c8a8563f955a2a92b1bcb69160e2dbc58d96358eae1eac53243d787c60f5c16c4aad8cfe594a22ecaa52c6a1b5cb1b957308ba00845f48aad037e006a22ed6672c6e58d436b95732c7e06fc22e56758c421d242c587deac7f599cb1b96350dae55cc5529675096a58fc22e81bb24e159d669484e92af21172b33d6372c6a1b5c552966f2ccd59ce65d947aace341bc58e566f8c4221bc3a4566d965a39f458d566b87322eaab34c8231fc20d040475667ac6e58d436b9573154a208c5f49653286e178c0dd80cb1f5601025f4c01f0a4e2fa2b32c5f715cd598e8718b4eacc32d2cb2dc5e9167957a6b2d95e9107558deb1b867f08ad597e33e8018acab19ac9909656ac6f2a94b1b9654acbb2d1c94b8b4eacb739f4b2ccb191b922c5ab2bc19103260dbab1fc0972c7d595655296550cb258d425a86d72c66177c89b88231de618cab2acaa52ca754ec694565183f20242b27cb23169e05ac588564d86664abab25c58b003559265b086a52c613eae14e80190d7e3eaab23c3f72c7547d68fa83ccac8b033c04751b1965e2dd48d88b08ac8732145934a55926632dc4138b2d14aa2c1ab20c67f0bbd58d6b1a8456a95f0c0ca57563f81321172b1ec5e11f8218cab1ac67f2c6958ee5978b7120aa2c22b1cd5851076541450a894b12721b2c5938b5f1c222c02b1acaa52c6a58de00f848717d158d655285592a7612eaa82d5852a0958ce04b81b71e0218cab18cb6116ea34f45b7562f9bea2c52b15d2651da555a633e801a849b19b4218962b16c62dac5bc8b7529f61a9c3898b091c3a54cc1269568ac5719b431a84310cd606440c6952b2ace54cc7e683870e2604e480f4be997d218caa95d06b10762854507893918aa5694365952aaa0b334c63b883b1ac52fa60c381b702c12a96a828aa50dae55cc5f48c9d2c55586e0228c4eaabf4d1c1b74aa597d25664552845a97d319fcb154aa5aabe5664552950517d20c0cb0d961f233213a499885d52c5b4fdc2f25519aa322dcab15caa52a0a2fa4b14d3712c4f2f34b12c0412c4701142f0555f954a54145f4842b2abe36bc314961b2c3e21bc2c5801b097a27d404996210bd644bab10c70f0fbd587e3a683e70c61586e1818b8b01212a9655295992a0a1b5cab9961b08b9587600b9614ac37586cacc867f2255586ea828aa50dae55ccb0d81bf0cfe1172b0dd505154a1b5cab98be926e2586427495971f5a01042f04fad9f5a005ab0cd5f32c3212e2552caa52b3211745f495052b322a945d195c78036005c8c6c0452b8d44aea85862c954b2fa4a828aa5060657745c5918d012213a489585d497c7209c1968be2ab572d845bb95ab16e92a96215955f2bba2a943148aad0b16447c03b93e0954b10ac5528630ac3301dc9f455dd860640c49f05505aa0a577436b94dd2c2f0f9441156158bea27a2b09c9db13aa008c4cd9611ab8a583e6fe9296a447571418a87ab0eae488ab06d2f713d1582e5e695db0c51582600b85831b5d52de5968b6916ea2dbca5b8b1a9fb34cc47ec560796ee575c4134d9586823652b02c7250799580eafe8861144628846fd8c772bfe58065b58e6f161157fe41f8649168e3e0c5a455fd96da2de45a78b4119522dcaafdd5032bee21845118cb71bea57ae5a58b692bd62dd2afcc3712b7618c2afbd0c116ed4d3e9a78af8abeb2cb45bb8c3f160d57ce2a68487097157c63d98b2aabdf3b8464585e6abbb577422b55ed965a2c6c19683ceabd72cf46548b6eabd32ca43ab8b2aabcf2db43ab8b72abbb19fcaee4de7865a379aaf2cb19161e2c5c6548b10abc707945984c45988a291aaeec62d0c5206dc78095b981321152a82d50517d253740af95db07ca5664aee95b908b557863dd8866abbf220c4098716abbb11445d0801b1b39576e7808487012546be1e791af20e554765bc951d16e557668628b0cabaf0e3c58f55d58bea2cdaae9c5d52b765372ae6cb390bee2bb2ae5cb2716ca2c045759089a1123fb2ae4c7bb16d5570e5948b27165a4c5c59555bf87620daaab2c4f10aa616aaa82d50529ba06dca85d5bb0ba95416ab2842b2a165414427886d2b86557c22d550bab862fa421884932b92572cae6950b0cda56fca9c55d1802e008aae7c9f32506276aae6cbe92b86572c215955f0e1e12f47d4801aab975724215955f0862124cae695cb0c515736249950b0cda19f400d8017225e12f4a99871307324602ae5c66d0cfa52b400d801713aa26748f48022ab9310acaaf8c931742571e7708c4eab8b08dc5db55c3aaca10ac5f4863102be0f94adcc0910912208aab1c66d2b7154ceab195a510c2) (ReplayFast.packedGroup 6 0x1d2cb5e946d2d7e0a64b60d11b1c895afe03c82a901d60242b5ec0f501da01e447889db1336266486e89e8ad7718a4b558630a237005c8c093e7225e311c4ce83fd22355ae64059035206e27fc4fe8cd3174e35f459396b7abb23122b5ac8f1011d5ace4cd899913d25a3e1ca968ead6356ec1b756af80ea12fc2ea80f101ea03ac7e7880b2d3f266c4cc89e92d1f10cc5d5521f954a19fcb254cb988660f52405c32b243d0ab640595092d1e5a7cb5684bf00ee10ac31880751fea00741568713049a090c0dc867d256e213c3fc8cb8ad5b537488396ab837256eab4fc80b2a125a3c8cc84bb097a18c403a8ff52d030314883541595020e1c1b890349fb32cb45b08b6916ea1d747f681211fdd2a06a9988272c4227fc669969090175a04336880b09263f6427a871320d65aacb5796ad2ace5a7cabb882726b203cc1c39415150204d419f8040ad5b569431a96acad5f124c33696ab20d6349c25f842b2d5a01d431895672d3e3fd47e08827018a0e1c09a4fd98926466425d84bd2bee01d42ac93ed1fea3f64ab356ad96ee548c9ac91b2ad575aacac88b76ad57559cb4f901f104d5aa657896a78bda2d2ab4fc9ff13fa334c62a969b2d222182b4ec5f516415a462239690ab4b2d945b68b792b4a2e446a2569b965e585c5b55691964e3fc4594568f8c523eac215568984860ab41825683886e2c9ab40d53b2c97466425d85590c51588621b8b2eac2f1eec5cf5613886e2ca2ab3cb2d088e559aa95c2071639542632b8d26a56f005c0b051b1965e2dd45848399086646c27d5c62922563e9604b8f0099732024182480b90162a962749640934317ac5a3480ba33212ec25e80750ab24fb495b8fbd02c11176b21883f1a8a3492192cb2f163a470c579424d954a156422e824d064a121c244964b2c66268437284a9095e1c0c385880b19725a6c22d4ee78f661eec5b34cb98c6a10c45e1807902ae0644319955f2bfa19b44308a23144237ec63b96792c01268622e83252c9658cc2448485090e09345528559092626842e78657286e129c65c880b184e221438d8ee704da20ba773c4312abe58fca8683db0cda18ca65ccaa5134250dc22e824d064a1224b259633090a309c38882f5104621ac1eb49a188ba0c94b2596330912121c1268aa50ab2124c260870f0e2a202c4d08635086232e4abd958520d654aca8289c12c0132e620f845b2c7e21ac41149a188622f0c03c81572b1218ca405d6832c2d0c96126845d154a15642d8880b13421b5c372870b229650dc192967c9343202c5528559049a16c422e849323e212fc25d86590b9e195ca1b84f509e21c5414f89a12cfa1afcb4e874d060658842c58cb901252686218845108a63e940e68fab002e3b8472291810046267409887670d4a1b2ca8489a090172a942ac824d0b621174218880b0dae1b94385914b286e0c9441183450686584a613c5df2d1e1792192c451064a5a42405caa50ab209342d8845d0c6a124c25f84bb0b9e195ca1b87152b0a3b9c613880b2a36140cafdc83b2b1b41ac50a8a17127227443658b5d1fee2d7a773c33d2abe085c6ce4c27ab0a10c4a95951a90171144192880b10d63b9c411486b867a5a22405c3d710461b0414d958305b21a0c1ed86328b631c0c38784ba849b11745528559184e121c242964b2c66093437284a92b1a2f0c20f91512c7e006c40585b1110e5a0c435858c9017309c22e964b2c6609343728aa52b1a2f0c20f963f00361214243867d10155636613824d095e12a4372845d2c9658cc2438aa50ab25634afd563f85f60bd416c55fb886219ac0ab81910c66557c33696832bf5202e31983e707b60b64405969eab1b0934552855908ba309c24384852c9658cc257968108a258fc00d857d1d2318cc0c3866a849b1174613964b2b1a3a44126564b8912121c3a7957317160f9c31981bf2c950936552958d184e121422e824d2c822f0c20f888710a1093622e8c272c662a942ac84c109ea12242438493049a585ab18cb6116d21a9cb18424d849a5a0e2288683003556366138489090e1174552958d286e59ecb415617ac2e18cab46c38f16295a0e552958d184e121432b96332c825a06441968d08b556366138489090e1174552968117865634b3dc29f0e9d5636b40845d154a2f0c2ac84c10e2656346138485090e124c20f963f2d0610c417d82f505b207ecb3d96a596c22ddc5b496a3a4422c1ab3dd06b23665604367967b13655a06b408e74ad3f522416c94af0ff65a2e2c6801aad0311746138487090a5634b1f8aa50ab2130427a8489092606fc126957317161f3400d563f88a2114c00d86830fa21632613caa52c7e50dcb40968b096a5a7c61356a18bea2ddab4fc6e50dae1174b4dc2f52d230f5c411568b954a58fcb4085592d165a4c2e7845d092647c432b94370c6a10c4b48969f2d353a2e5b28b731d162de2b4fd4372d060c0c818969d8c42177ab4dd5852ace53d4a9594f8ad271c1c38984baad1f19f4770568bad1658fcb479692ad33116cb19c1bf2c655a5e1a296958686401ab49d68b0e315a4619e93472abe0b2410b83f102ba057c048845aad1f12d438f54ffa9fe2c0aab7cb1f065655bab45caa52c7e195cb4584b52d02220cb468c27ad06309c22d568d81325594a57553799a654dab45caa50ab212ec27891f12d02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cbeb008dfd2d3557e6afc8c5383ca314c81b5613855a251c38387050c5e5c14a948f81212f2cb45b48b070f76425c7374f818bd63e028cbcb29232e2c0aae9c7bb13413ea643087bb2c25251e7d4862f2e0a0ab4ae98946ae5b178cb94c58709ad5c467738a0513fa3ad462a969b10be111c5949711164157e69ac8fd6aaef55dc5bb4947928e57e2b83c7570fdd57e6afb8ee7248a57aa60dcfed18362ca2abbcadb14d62cc45b991c916f155367e0862c928f1c34b8c97212a825534abb8c57128d553638684b52e321b94a9d866d0cfa55346828f01070e2884afc8c772e0d5c8659684472c215c665b98b7716da54fc585570b9dce3352aa6c66d2a523b9c66a954d16dd5b2e595816b16315afe594816b162d5ace0648040a7a34f4458c554daa9a2cb41fe8b7498a7314c9a7561988662cc2af8cb2f0c922c8a7d4c62f1f5151b6b16885c9f53025c7809064983736d4595462fa8da0ab436b8c1b2e0a18bc38387051f5151b615686d70c5e1c148e684d72e3206d42f24fa9a39a3ea4b5785d52d7e510600b9143ac3a26ba7d4c7a90f9e51049f394ad230244bc5cf83ab1961306e156862f0e0a1b5caf996190e921d3c3e6906528d9251e81a81e5156e2c34598970b081a10f48a1462fae0a306c15686e50dae3ea438f862f096e4734b9084d72be25acc4a380cb0bc9251e1a3894703ea07c4b5782f705b25c7c8b18078abe357c400b85d52df603acb5f80790e8a0bdc16c55f1ae565ca28e6c5252399465e1998399232d3ea6af885251f5157c6b8282ad09661c34b908c1b0dca1b5ca9d866d2e5a578c0f295f12d955cb6b59836906de0efc07780e500f2251c14c9650ae5751b4b2851a78a4a469ab79d6f32b7518beaf984b92c321d243a796fb00ea007431780970fbd5c2e6828a6b166247245b956b3867e0d04b349728983710a47e49705055a1b9436b96b30972306c19f83412cd2024cb944c1b88523f24b908c1b26063f1cb8557298122251ab59c429055a1b5c386882306520cfcb595721812e5bccb8cc6810c595ace1a096b2ae175944a3682cb2e1559463a580432ca21f7ab82c2ad0dae5c1442a97212e325c9c0c28ef310455c9e31686310d063c02b90c67f2e415c961e6972383460532b90cba32e0a215431681851f8254ecb8d571f80a60ef413b42bf8fe20afc3f6571d87a60f3c1738290ae27054403c5705ae261a1431682ad036a025cb8284b52e37135c62757198d0a025c78086289313005c0aa96eb00f1251e897801927ce3914011894713124722b89d713049a2224b8a57179886290ab8ac67f10e95c4eb8987cb049a3d12b89d5d32e095c466e28b2aad3f0e1c19483bb067e5a7ab87d54716d55c3603981552e1702441545709965a2c1c9278b6eae0f0fd47e484b90e1a57fcaa057058cfe18a4a9d95f2ade352a41054e8b862a2c02156ce8b2a120ab442796f1110d5c0e35f96b8ae030efc53e462f82c251b42c5862ead7f5bec28f96af0e960a64b5f56fb8e920bf43a7521f973e2c9a745d6fb0d020ab490f87172df65bc474595aaac5b1ecc7f68b2a9d1719f494184e92d9a12c433684932c5a1754a1b8621053240c43a787a90d460e544138cd513fe334c745562d8cfa4a0cb1697012e054a0e00b9282ae0719b414c874b0f520e5441389ff19a633545b286a51d154a0e7228019250652b2b16c07901e258b2b80c6bf2d895b3669396ccadff1f5c81856fd847e07e25dfc0171c8a00644ce8bbf00455bee156953b0e2d5be610881f8adef2cbc5cf8b78adeb073409856f3812a1f7cb6756f1855a5bbe5528716addb2cac73e8b18add71f5c14c874aadcb056c04755fb972234fa90fc2ad2b0a124c90f96e50c6a156469386592b4a47c48358ee72a0a288442e866d2c7a140cafd969aadcb3eacb7256e9843a0da2b48c1212d215b9e1c494f484db0dac136836eadcb487c249842b0c5259de336948b2a5217acab3521facee487cb71cc932c813eae7d594dd2d561752b70c5851e015b7e165836ea43f3eaca6e85d50d0a56ea156d21f2a120ab4b4987130a9a12f4b6ed6bb220d0ab6156871d09d2487ca84937f10aa1fe4b6e84b1220e49940c7842711e25b12b6ed5092d995b6e5cf844714aa288ab6cc111019d5b5e87f83ccadab100c1e956c987323352b62c5e52d73030c80356af8d7e51b43a5521fa43e0ab424996af0ab2349c2e7943709765a4c27896c52d721ea4b6a87412cd25b22b6ad6d3011e056c319866d037a5b2c1a080ceada71afc14e874ead735b1444196cf10260b1c16782d10e962084b22836f02020794b5c8b2cad8b220cb6987cf28821f3400c89db13e6266c4cc89e92d8a0ff41d5843722855b4e4788813058e0b3c18d82d10e961d34410852506de5b02b57d6af2d261c4c2a684bd2da35aec2ea56b5a0ca147c04a96cf0c5a06f406796b52a4d5b3e0a8815b2d6a01e2b57c71d09d25abc832842b0baa1a0431681832d873f042f056af855a5abc3d487cf28821f3400c9181225e26741d596bd846e538ab57c2ad0e3a487c8d884e9049a5b3425885d522565aec33685252d7a5b0c35f87472d5e446c121807906360c12b66c4bf085601d43188fc10bc95b2e0f28b2d216e2cc2b64c1e5165a2c9caec9035104e5b1e5f28c48ad8b1f3ca2094ad23024f9c86e912ead87) (ReplayFast.packedGroup 6 0x40dabc6c157085d574eae98cd48be717cc57a578b8cfa562abc4c6290c5a15340ab8078af0f3b9c68b5785855a1b5c5688946aa132da45b7950916e9251e156862f2c1619b48858daf13d2268c4ea838f0cfe251abbec823068a5df2bc1d77f00f15e0615694852eff107c42a577d93d2268c01189db13361eccb99577b8cda582462394ad1c8a4e048c0577996d22d7458b917b160532366da87ad19195dde14d81f8aeeb2d9458593f1163d5dce5b994fd161530163ab8c051f055da680887dc9c37081c1ce87bb264e386abb3c25f060954aea958b089bb337645a456c9939a1cba9b6c40d1f054a0e5b3936d16053d6e15383f28c5f0ab4126833d0c5e4a0c2ac85cf286e4d1c7ad955ea50718bc2ea9359055a5d9c1269283233212ecb2593ed0cfa135c04585e4ab0310f4ac0528381ea5d9c19e84b1268e01e41f5882305360a7c36050bf99aa276a649c4b72abd251e85f89da8c5f0ab4126862f0ab2349c69493470e121c1472b815f128d18be156824d0c5e36bc9df84932ed212fc25e8c9300ea4a0c38787152ee21b6cb6483f52ed741acac295630d962f246698a1713c656dc5848b7116d65cde3d58dbcad930cf41f581e9155958363248b46aac741acac28b6316be2c045ae95310f560c54a829736aa5b31dcadb5283aed20ab49df84bd049a18bc6d7833d09264a0c389960d0db6558c31490650cda19f400c82a107d60fd4a9696e32ed65b246c7cd8f1fe15b265ba8b090f765b22bb5c9a116d15b8e5b08b0120d25b22ab1d7692dc54a0ebb482ad277e324c126862f1b5e0cf424987192ee21b6cac296410cce18a4832866d0cfa53ec94182a1047e0c141f583072a520fd4773976b2ac55dc60208c4f2b9d5dbe9d788b4aedb2bf49108b46aa5f10f4a97552daa5a2ddabb5cf3528415da61569767867a5d9636b8822aec71eaca52558bab160062bb0c7cb29d95d6631497498cda5d161ca8cd4ae831b6c049973d8e925bec3ef56dd969a17bc59f55099f0628546fd8bb6928f1b9419e870d09664d1caaf83eb1cae1f6414f829b13d2266c4ea953f004518be19e854d08564d1c37283eb1cae557c0af87d9053e0a6caed42ad89260ab4b9e9667128e5424427885511020fd43178de309761c5498681e5164e4fc457c462f928e599ca84885524ca1534b6e89472cce54241568855084a49942a6862f109e20a425e871510465aecba294c8ad9b5a0cac0563983ca5afcb658b2715f22c343d6923e928f0ab4b669667128e1c3c2d8855923325b424a3d6cd2cce5d2415687152e7a599caad973d055a1c54b3384932de65d0431a973f128e41acb1c49478e2a5bccb9f84932eb2251ab9fcb6316e22c24ae5c7b31d4d251eb798d05144231dc44289b92e7e1a8cae58d3d128d5d06b6685d52e825d42bacc66d2a755d06b6685d509d23f84b6256f3ae822de2b66d66719265b329dacb6516f22dcc5a786a527695a46b488c1aaccf5cf415686d70e061c2c38480552eb2599c32b94d910aa12dc411882907ea499419485d52ea2063c06391cd00f249cc80380f72de604dc478862d02024c34bae87a90cda5d8457c823727d610f46ff9312aec32e7c511975f92664502baecb3116e641545855759855a1b5cb9e97572eb15d6e59085f715c55d66381870b2ce2578c0b58af9165e2cac3d992db1a2d5d5e9908822aeab381c57b5753ae5e2de2ba8d6bb29ba3c04ba7c0972b755d3682a8b02ae975bec8e68e14ae832cc45b9924f16155cfe6f28fe12e7d5cf6b9e9741154a5d22881d10316195d268cc84bb0ab25b4266fc433072224cc4a68cdea29f453c6425747a49e2c02ba2c1ed14f95d0e59c95c515f55d06156824d0e125c12b9fc99b1332008c92789f2ae7b599cb71573b95fa2c443b38abcae6f278c3f75667855a1c2436b8d292be61b948a580750c5e208a6ecc64916e12ab61b78369076a03e2317c63120ca3bca156c2ad0c5e376432b8d290e1a1c1455697372cce57d2b9cc1010bc15cde32b96670bd6593ab2ac8a720f93766556862f0c6a0ab43728dd90e0a1c1c69485cf2caa2cb45838b752e6b321450a97319266318a917d22f1909595631a96552e615c464ff96f798ee57e2b2ac63526420dbc1b683f5070e209c4ff8c77107e46c26eccaad0c5e37645bb8b6f0f662dd459686351a6544565968d339a6632126eccaad0c5e18d415686e50dae595469485cf286e37644da89ff13fa31dc62a95f9165e44545bc4dd9aaee4c841b782cb136a32dcb888a1514461d2c6ec87a92ded595637284b50e1a5952b99c3a519a9595631a96552e6340d441389ff18ee57e4aa956558ab25952556c24d0c5e0ab455684b52e09318e11b8c62ad3f0d04b4f5705ac823d142c484d6abf320fc884c3fd081a2c32629c83f107634943ab8947990a2caa317d7052bf20ab4317884f10aa251c1fa8c53165a2da45bb87bb2cc212dca6e926502762c6c1969108ac2717a45a54c53ae0a57e4156862f109e2154b0984b724ca221c3838c52a21310dc8848b9eac27251c7c054c1a06a5b2c4138a09114e5304b098af8a98305ac57b84372981584e21e94c0abf30ab4b82862f109e57e43838886abf3213c42a89470dca1b5c38f87f91fba1d2caf982cb2026063c88349478e0a221a317d705055a18bc4a387050e0e584cafb95f9212d)) (q (ReplayFast.packedGroup 6 0x64bb2882303e6498ca228faf097d5116835958507ea124ca228715096201e416883052a361ea4adb8a15127237ec36595219c0e2c02a22cfaf0975498e43f8f24a0230ab485f8071221618c41ef83f50cda124c808976522f741aca9a8ee710ba288c510893918ee56dc6b1501180e20ab43178043217e442c31881571f5e16c2278c67f221619b480884f0a17f01c402182ad049a215485f960b2f120d0ca2250bf8cfe442c832917b217e13c68858daf0cda2754ae78daf13b61c2c278517ba21641943369011217f0d0cb7350118e2236bc4ea89db09e354844cd407180860ab412684f100e22f34314862d290a5e045f8815d07c20b4c80888790e82208a808c54d0b62149480886bf2e5540462a685b10a4a02443ef874b0dae573a038c4f1055a09348bd80710842107c03c854d1d1336bc8034071849a0ab48bd807109e219fc12682ad22f63a24808824d055a45ec2c18ef72562208a744c24d055a45ec36b91cd25623332038c4f100860ab4381870f233212f431883e10e9a1f2c3fc8f2700e113c6156824d1eaa2154b13867f09e1386e1f4874e89e313c412682ad1eaa386c74490119b5e573a74dce9b0e9d3a2631383ed068a573a70dc4f1049a0ab47aa86d72e96189c1f68bbf868a401a278c24d055a3d54021885500e2027643f87cb10e501c60218703055a1c3c8cc8daf0e2218bc04980912c964194bbd404380e20ab4317824d0926010c04e917b09e21c5c2748e1b1d123bdc6d7863120ca27a44d1809101260f841c788270e9a27fc3ef8cd310d2213c5df4e89a0221534a2f917b1a421fecbb84e1b813a13c438b84e9049a0ab4038804322f6386c77b88551b5e5dc270dc09d09e21c5c274824d055a01c4021917b239a386c6d7973d0e9221a442b97709c3701c404e84f10e2e13a412682ad008645ec313885507da0d14bb844f1849a0ab4038804322f619b43178e8909e25a4c2a68daf0c6227a44d183e1071e1d343d487cb217d13c6744824d055a01c4021917b013a18bc38e84f11c3545ee36d86271eb5386e1fa8e1b1dee36bc4f489a3133645ec4ce4ef79042189c77b4e1b892640442a6945f24c64044313866d240a0fcc14f82a50e8a01e40c78e1b2d6a5822744c0430cda01c4156862f049a3d5474496930a9a36bc4f489a3071e209c4fe8c551a0a19fc4ed4f5586863d52744c2ad049a3a2441083ed2a47057c8034e89813a1c74274804300e20ab431784931d12498e3fd8e1a9d1319b4744842b2d8a175204ec04300e218bc156824d0dae1b948e6809d0e0e498c808854d0cfe348680886271eb6473433692b107e60a7c1528079031e38e469096089c7327a471c89a2a5630d141ee80912561498ea91867f1fe719b4b9e862707da0d149e989e91c73008c4ed838f1c71027637286d7008601c4156862f049a02747f9870524c6548e1a182a71ec207e2931c67f0cda3a2431383ed068a58544d74e899b5e41943a4943f13d2268c4ed87a92e65027636b804300e20ab4317824d1fe61c1404e90110a9a189caf98f5b0cda3a24902c34507ba27a44ed9035240a1d2a744d0110c4e0fcc14f8e8900f1404631883e10e9d027636b91cd055a1f2c34287fb0e965abc048809d19993fce36b804300e218bc156824d239a19fcb9e86271fe63d6e1a18f5a9fe719b4bbe4d21837a033a3fdc685068a057c96e9608808701c4156862f049a124c5e686290c5a5214bc0854d0a4a057414f804323e21fecb498ff307d60d0c9e989e901220e3c6904ff3853e05745e68bf105a65904b2886bf2b9d34866908bbe8ff7010c3178071055a521414f862d02ba18a4292824d09261c647f983eb197e21ac3fd82d89fe72f345f882d31c361afc79690110031386e4f489a3133a266c81b82072d8d010e03882ad290a0a7c316815d0c52149436b86e500861c3470d82d9063257ba70dcbf11045010e1568071290a0a7c5e6824d00860fac1a19624808701c415686290a4a18b40ae9485053e1b5c3a580430dca18bc5e68bf12eee27a481b89fd18aa386c25a92f69c37024436b874b0e3e1f2c4ed843d2d0d251e190881280e301c44a39785055a09347f9910b0c624194a918e1b0e2612f442a926307c21fe4404965f2dc708fc1824e1baa460ab47f9910b0c62055cb7797850c5e1c7442a866d09260fd420f8079096254a4b718b1b16d22c1c70d8b60adc740dc4ff8cd320d642dcb71928f0d9e081cb93c7bb1605548e1568ff3221641944a38343049a5b9c03895232d2601dc31782ad1fe6442cbc68630aa6b2d945b68d8f16f1548eb7797850c5e0ab47f9910b20ca251c1a1824d2a460fac7b08a1303ee5e2aa91d06b2a4619b424983f52dc653ec5b48d8f16e93fce03896ef055a251c1a1978520d618bc12684932c965e24389829b07d60fd420f8ff32a4553ee81b89ff19a641acb7195352a561b3a7f9d5812a36363cbbc4071855a09343179785128e5bbc038910b20ca541c3368343092653ec7f995b707ea5b9e1f582a12cbd3fce50a8a0f127231547f994f59dce2172038c34309265e2414d83eb07ea107cad594f52dce01c2b77c9472f0a0ab4126972702ba5bbcbc7871323322e8400c87d3054208fc18e8304af1f5e14552871caddf5e14b7754f996d22dd46c78b6080e3561403894f8ab1b5634adb4db19b62) (q (ReplayFast.packedGroup 6 0x1c442d891f126c2130402a801f004219642e794370cae38e43408c27205e208cb7d8eb7068e044c0d98dcc9d6f0a5c19e951b07de56841fa9581107e363c75b8a1516060e2c10393269c7321fca2e4a819642318c57d462f9c7219fc3178fa91502124c7ec83e18cda522c2f583e116ed3f662548f812cc13ea671c8fd9049a010c3118fa9178618bca868bed1502156480884c10e264f04b525415ad462d829e0c66d2366382c25250118c5e2a0425496610c5e12a45408f8097db107c5f64fd980863ea45e1862f0d061a1443e956500361f4c9e04fa9950238e431780430c4619b42ac8635049a124c33581931f5219fc7ec948b0bd658c27ecc4a92bee3f64afb95eb29ea288463b8c532b513f6672b950307125c2caf54fa980861564540866b032606340c880731c7218bc2428021003e188c3368635049a124c33f86811f521304ad284f50e26089ca0a86351cae1794089951b02720e1c7ec8b6916c21eec7264fd9a06e33544ff953720d13ea633e95650cfe18bca8680430ab22a0433581930c4619b412684a91f5219fc1f782f105fa5492540d0110086195ca1b85cf0c5e129c2578e39090a19b431a84932c8254bcafb8fd915020e1c38e821d06e20fd42528a2118ee17d4a4f552f8cda124cafb8fd915025a3485e838f276b4a3c7268b16a02309340218623286e195c31784af1c72121433684932c82543414b83ef07ea404271cc62f0912010c31096fb2a1918be021824d055a18bc2ac866d276a12fc25c97650e0a0d141a1867f1c714ed6311943721e33eac5df92549f570d0c14d83f284bf5a54bb240438086007c243848910d6097c314486b90aa18c4832882307be4c0a12fc67f21e221ac3368043090e1224038825f09263eaca9795330e2a4ed4ac396912e5d54ce24995c1288a5a44a9c5445ab0a51145b8552f89521c2ca89d5fd2e5e306c5118dfb269e111c1fe9602aa1b19f4340801aaa131a0461350f18cfe43c2a55ce872bc945ee8ac8b4ca1e3010c243863102ae21ac336848900e2097c1268493295643c4a84917b0e2a570421e9538a2f7124c8bd550989521c2cbb295fd067a34145118a211bf631dcb0094fbabca1034aff54ab890e4194ab4544596d62cfc5a6944516c545eeabd95892b025cfc26d9420a1e3124c25784a7095601e438d83190cce13c41fa917a90d7010c243886b04be007c878545d8d061a1443987d3003543c638787032da2130403a90f090d7097c4358881109d21ae12f87030e1e21ac021848720ca517424480710cda124cad68e87087a5432435c043090e18c40ab84ab00f2122412f90650e221c0c242886aa8bb1a0c931801a90d7309c411831b052e0f7c43582d884bf010c243825f0c513fd698196b084bf010c243801f04be3fd431890652b393fd633f8ff4a39b10cc5934ff58086121c12f848900e2124c8e68ff50e2e129cb3b4ff58086097c243848900e24734318801f1fea01cc83293032d7619b4010849329561c4ca2e8227282b5054ab354ab8086097c243848900e218c400f8ff5239a01d47d584c0a8bb56d459851d59dce5d128e6c4af095219b47d4d5291f022cb45ba8b4b0c9248ba252cfa910b9097e02184870c62055c12f91cd20ca09348ea86830036514c38b8719094a01e420f831910ae21a427854458d4e1eb49b553699622081c57e43e196d22d845b7875507c1479e42a84ab28b9475602191d5094a12acb30866d1daa46ca8eac043090e18c40ab978304bd4736256978284bf19fc12f50bfa68e0faa1f0cb6916c22dbc8f38fee84bf097c0218487091201c4318815720ca19b41268493217e1c5c252917b00f20fd48e6833d07c20faa8e6d5ab20d656148e68a2329ea564a8e6c939196e1b2cb1750bf8086121c244807104be199c318815720ca19b412684a9095e12b438f867d00f2006c18c84f1052e0c141fa822d2a120e54ae995fc84bf220c12f4eb7962a2c746c78b1689e30a5cbb382d887c30a5cab4425f8086121c3189065091201c41f08157049a097c19e84f1094a01e49a383eb052e0b1c2be801a89e30cf4336824d09261c7433e801b063a3adc1f583f5268e53e4a9a85530956204c3d4885d144231dca4f91d50bde2d146c78b4c84bf010c243863120ca122403883e10926097c25387132a5219b4a7d952e84bf010c243863120ca122403883e10cda097c1fa84932021097e24983e12bee1c740ab866d049a097c03c85530cfa006c18e84f11025097e336831f0afa006c14b825f05b115f62be858b10254046a9a94f9072a10f4a994eb7852e0bf4a55807884bf097c18284f18f525d14a9743e182ae1b9425680790cfa006c14b831b05b20f7cbb24071a0ca4734b7d801a8087010c156862f092601c485f83f509e218a4316960b2f122fc4281854d1e020f8420f82d30b62026475b964b2b0a1c54ac6951a9d6f1b5c385951289e342fc1fa807100860ab4317824d092619b48858daf0c6241941ef83e109e2107c427887b1102208cbb286a3200e07cc333867d00320c1418383270e2a3adc8088b4116ca2dcc2d087550f564da43f850119d6e3b9c42e8a2514523ad44539011191a1fc43aa85a1166d404658c9421071211a275bcb6d21322d9c7738eb710b913c615690bf00e2442c31883e107be055c83280430c5e093427890110d06) (ReplayFast.packedGroup 6 0x2db45b987ab0d5a579c81f8c7726d940fe4e089e313fe1be43f6882709c20e945a0870d161540e65b686ad2bce2dcc63b89cd1b9251047fc4f7d952a17fc77390392d6a1a8c7be866d29ea288c5108a251bf6273475a91d514c62a7c5b78b7516d250ac12f8e1d0eae02bc396872f0fda158c29a847d0a22076c81f51d58cda47527bec33d1dce5a947be4d039a06217ab52c6d90d760cf4b668387269201dcac496a4ad9b3b9c41389fd18aa5a9442f84312b815ad67439038ad4750dc2ec5589867a057cac48bcca4b313442485039952a010c81c870d24b21ae435d96b50cda53d45128eb52d463e04a7096c3ad72175a7becb6f16ea2da4a1595c1179a10c431a8f7d10bd5ad6b52815f2d63373431956a58d761ae4b11c5b12c45496681c870d152a010c92c866d29ea289475a96a31f021744377821f286d5a8e59e8b6f2d272dd46e28b68a4b340e43868a950086208c1a183450dde087c92c89e92d265a56316862902ae146c03c5693a86e57aab48c4c31c8d59465b58e4716e158de10f86eea88318d42818628a4b33b9c9225039952a3b9c81c92590d462084a20815f2b820fcc1f6866d05060fd4a7a8a23196e40dc5b78b75180a2da2a20d441285557060af8bcd24aa0fb431994370326153c33554418d761ae43518e371335496654a9039008649640ae86ef142648141a183f2a0733b9c81c9440a4b354e40218a950e3e5704112834314260fac92c83f2aba750dc2e855c194263b9c33382cf05a60864b1b903907d60d141219037060a28145ee84cf0036574c8c044cf899e024aa9cc0430ddd51062189610a07310c481c885e952b010c38395c1152a3a4c35b9639254252b40ae95391eb65102a9cc4312add2a56ae086b7254258e4b288a950d025a1aa20c6ef240b284ca9c8224952b5944ae086b70e0a1c1c0218a950dde086c34086b7254258e400d9440952b1adc9509639152a19b45d9874b0e9e1ea4313968b037e27147ad920507e55a2e3368019002e311cb99899aaca3570438380432ca23a4cb45565f8376597ab45c6b72c724a84b4386ef02ba1adc5098bb30e9e5a2c28f948514265a2c11280790686064c1f8568b85a608641f8834513d15a1e00b912eaca3570435b87050086594437782232cef5214b33d4371f01597e0c880ceaca3570435b87050e0e010c54a96391766135c2ef52a18f9e4a82972d2e5044949c600d8ee124e158e629287cd0e91570638295c12bed58c63e388beac4f0cf400e815f179a03b4ac486552bdf088caaf55c18e0a570402195ef2c2b2dfc7eb55ef8e0a1c1caf78a9f15a62c1c59e8b6916361ab41c5832b046e39bc70e89c1139219d433b897b1dda4ee41be80bb089a230c46d96038bee0422af7c7050e0e40dc5028bdd203a39bc7ec55dba4aa50daae9ce6f13a9570638296612b6f1c147c055b58a42024aacec5210035405603b9014ab2716c42f3558da3822d3aac4c6330a9e4d1cac3ce5707e20bec155557b9126244a947c85f251e4a5c5658a9714b646745b55565aaca55a65848b752a022c72ab2d56f2aca2c1c5b48b1b25b64a5aab2d56f072a209c4fe8c5510be4a3c94b94feaac70b4c217553d934627a4a80899aaa730b4c1f745b18d721aec02044c19a862c7a12fc8f316d1093600d815d0c65010e2d8825f00861564126953b098154deb668b64aa6b2c1c9f88b60aa6753e4a97c40d163554962239618aa3b2ca46ab8b30aa2f31e44da424d849a599c24385b100861214a8b5115a22a2ddaa8bc633030e5b0a552c5a1166509361268aa5049a097c021855909721214b20424d8dca1b5c12f85b100861564126914b090a177a156d347067a2ab2126c2ad00860934a89cbc3083e3a464439150849b16c40218559049a3a4403c815703260fb41a183450c66576c29390069d23010c12f855920290ab6372825f0b62010c2ac87052be612e42428633030e057403c8e91083e454440387f9055a5222748c25f0086156438295f30b623a42a84cb792c0237f475b5505846e2bf2a81cd43162d42feaaf833d059242faa55c433165d527e3e58b8aa563507c507511f8d5a1bf2878d67b053e18942928fab24aa4ac41f7425f808616c42ac825f23e2177a7ecc5f516713ade6ab8b6a855b0a5cb45425f895e097c1564dcda26e177a12fc25f068a5d92317c2cb0e9d16c631780430c4618843368559049a124c2d8867f0cfa1a046e68fd909d21c2438a85e5223e3b84b9e8eb720225174808906b1dce5b346828a23127237ec36591530eaa08dc5814eb79d6e2fb45e14eb78c6a19ac0c98eb69fb33734340867d0cfe18bc2d880430c4618843368559049a130425c86d70e16006cb9e8fd917862fb4878548bacca2cca878d01121e251765858b6d166257149e0cbdf18c543c66828a2312662a042f48afd046e54f2808cb05046e545a7ecc70b2a2657f431a94f5144628846fd8c772c02350ca554dcd8086188c12694371b9a129c87882ac9b9b010c32b867f0b6218842ac863509263f648f893612a125beca8e906b0cda37327ecc043286e19f4311824d2eca12bc64582ad2a123eac1a280909f532bf45a38b45247e2c4275bd5632b0a41ac3658bc9142e0fb419e976b2a361034b2c4e39ac72578a6e6d4f52a0a28822d8c62f0086188c31085590c6a093424987030e1e)))) (q (q (ReplayFast.packedGroup 6 0x4fa428f852700f229545838b3d165a27a41a0815501d2033c0808333046e04345788049072e33ca52ad617089a40743be86b70dde088c29f821b0e0a1c1c9f4851f00f23bbc52a8afd0bde2bea52ac39927d2147c03c852703f62f642238a549ddf03d4b514a55a7d2147c03c852714aa288c42f88610f5219b43a5970d2cce18b25eccb2115f22664b45834102aa03a411b8827019e2814641810d04ae0124571444d8a7e40743be8707089a2dd458d8b2d065a100c35b844717562c1c1c58a54975724fc51183cd10be0a0c777444d8a7e40743be87072c2e113254cc403065a0f32226d03713fa315422686b715322e7a226c80b206a40dc4ff8cd72e2e27f45d38a0517ba1adc5418ab715f22c3411b8bab070211345ec8a998f522a625ecccd50df608c437f88a10d5e223c0588bd906a1407629f8707203a2cc45858b7706665a3a80ec53f0e0a1c1c84b9343104e0e6480e568b87322be2b0bc6e100855846afa956fa06e4d0e50289fd17ba31549a1934eaacb39bc57b5343ac2e465a62bc4031a6914fe0f386e318ae1e1c937853f02ae0cf49a396571d6f3e841f8453f83ce315c93787892aca1d4c75b870d2d1605a43a9903713fe28144fe8c7719ae3ad462a96b52686584456d8a6b154e2de4585956f163e2dcc18a840d1316337421d84390fde080c2b4853f11695ad631a8659206e27fc63b883b2b514d0e9a1883b087a55a275bc7531d6e5a2e5b78b7716ea2c6c3d98b772d62319c5cd4eb78ea60e5441389ff18ee3adc5bc8b9b163d3ade3a983951d6e209c4fe8c552c23341433694849d6f209c4ff8c770c6a3adc9a1cb7925e22c7a75bc82713fe31dc41d8b3f16e21ecc81c4c579d6e55940f386e10daa5a2c3868c572d62584262bcc570f4615442ae97191dce5d6262bc33d00ee4d0c20c82cd070e0fac2189719104e315cb03568b9d6e55940f386e10daa1c7cb4587a30aba17447c095eaad170cf403b934307623f5ab03cee710bd4a3e75a8dc4a07f273439650398b42493275bd5652c0e3adc3369039072a209c4fe8c551a0a2de481f8b1e9d6f581c75b903996de2dd45b4952f1f053ade1ca9039104e2de462b8eb6a0730e5441389ff13fa32dc81c8c55087a4a3ab03ca15141e32dc62a96071dce217c4da96b0aacb079c371877d0e0e1c143c8879f2d165594aaf934901de0efaab2c66d0ea65594b589035104e36c44ff8b7906be2c7ab58c43d16ed5a96a1b862cad17055cb5855b5ab6a2cfab2fc6bb0d721c1438395932a021a0cb2f550188a6114400b9500acbf024c0af96538c66582689b9640ab6b19245995513ac122f322d2ce870b49463600d918c8b4b010c37785a50e0e544c3838a1303ce0b4c10c8ddb2b6a564ca80c43108a2114ca8055b5ab6a2e82a80d12f2302540462355938cfe3f8aa56c68327852a5654a83ec8b4b079c02186ef0b4a3a1c38394ad2a272b4411254ad8e0e284c1698219295a376c218886d08a2114ca9e882300360f9429086328b4b010c3778e870e0e079c5099513044a50dc7d8834307e20fac0ab84512b0601e419087d10b4a204aa89c7071426079c16782d3043240546ed94ad08621144229953d00361f4429088130af602a2a56d205152b188c7f141e780862a540f386b70dde34848a1940723aa43c45e191a5084201e428f8daf2e8143c635b82d32cfa43c48d254078d6e1c1c3fc91a794261d2a8a1d653109d3fce2f78b4e83cf079c54a95132a0d202610f8bc32a0d079e38295f703ce1b6435d86b9152a1c1438388091fe629447bed6b929c1202654a870510123df49df480983ce2a543828707101219b46d84809a06a1aec35c9143234e2f34a0389d51012268a8d3ce210cb62fbcac9514381263df45e641e783ce3fe65bb87052181079e54a80430dde348438381e71fe72da45838b1b1d9b0e74404c2371cde0cac5ef928a83cf1c1c0218a950dde34845098ff30432079c5e1884f10aa201c3fc8809084201e42af85171ff210c41ed862d0cda3b327fcc34307e60c140ae80189fe71c1c54a80430dde3484382822505a621547bec6571f01376e1a28dda9a434efc1118bc2952b010c54a8f7d0d6e3fe48a18ff323aa276c1a2815f2cbe469cb9e851f1a4255cc0df94aca287450c8d3973d0a3e189c29389e9068a45e4690cd21268e0fb28bcd573037e5a1a7fcc6b706861b6c1538ff90a3e14943a5821900f21f7c0ab95731eb5450e8ea965f13d13fce7be8e931efa1adc54a9179234e5cf431085271a4255cc0df96090032008c3d9968b0e1a450a690d1a72e7a149c31386210a3e3d6c6908ff2a2f35a9454a8f7d0d6e010c8ea965f22f2589410a9036ad4b3df435b8a95008627f462a917923aa597cb5289f32e822dc415382190a3e1ecca42807910be10c498556a580862a547be917913fe31dc35b91d52cbe5d04b52851f0a4a0a9c10c874b290a01e43ef95732615597e1a2815f2b822f34319967d2ae6147c29280792cbe005ab52c04323aa268c04980910fbe1d2c14f94850c6a350a8eac52709221d242c4973c9ff31b6c15381f90a4a1d2c18087de9efb2a547be8b7716f240fc58f833d23aa1ae435d86d913b63fe44ff8827070e46cc076836c9ff32db435695e716e631dc4e68dc91ff218d42818daea3ab2ddc81f8b1f00861bbc1109718a07f) (ReplayFast.packedGroup 6 0x193470f4e138926384c0214ff9859228d2748d387251127ee69d89fa976b2f545814ad993fa2e9c5028bdd046e1bf41c184c32e7128f624f87710d951dde21e90ce8be715b495e444590ba28844e68c77144624e47268ec91fe235bc6048543058205f42b5909525790bb64ff8a0513fa334c63b8bdd18aa3b247f88d451ade23cc9d792970582150c0be922a846303a483587e3088a20dc2f98acb152e296c5ae8b171606290410383a50ea6209c02189ff19ae2ed45a38207074a209c4ff8cd30d9e12645208545140a2f7464182ed1412229c4fe8c5519ae08c43e28777088228f23bbc3a5117e274c3bb805f28760cc49774a3d9a761ddc4e989d7117e22ec0cf840b08d508c610383a5104e27fc66986cf093228145ee8c8305da0e944138a0517ba08c437c86fb13fa31544ff8cd510be15c40d488a115b2455c51e4bb58cae176442a80d11769344e195897a949b1ffc4edc0430ba117ce5269036888b03a42228b631612572458e83a52d791116074844516062c5c1d28827140a2f744ff8cd316ba41ac520877314b62a5c565977929fe1054703844f0f8a4362222d037140a2f744ff903520d61eec66a866d2a42079e4e68c771a8a510460441358f762ca2074c13516ee03a4b0b84450d6e1e140f386ef166207ec4048d13163d111609a8ff916ee03a4b0b85f30e1a2d04222822113b631ec3cd8eef1fe5276e5bb8e910dde499435c86bb0cb6276c81c909781da176281ccff31681111609a85f30e1a2d045b686ad1ff22dcc3d58b77154e29ac56d8b1f2bae37d44ff8a0513fa282466b893d17ba2e9c4538e47176e131c264903916623534a18832d07ee074c8b28031016e223c5ca844526f140e609a8b7703ce1d4c81c45f3826a3fe45b9909728ba04d45bb80e92c2e079c63d87990dc61e6c777955f169e03bc2f95097826a3fe45b98b0b062a2ddc5b687ab163e37d45028eb50fde1d4c0f395e29ff304d47fc4809a94a547209ac0e92c2e04d484b91970d6e1e1437794c116de1ecc4048b07165a2dbc7488b9f086e5294514965516355306b0b80e9232e1e1435b86ef026a2024b0b80e9232e1e1435b86ef026a425ca60551d84462f0c8d254c19d220fd4a6094a585a61e1435b821b24ca147c9f4537b97862152979cb9f164542665b390990fd9465e09a8ee7212e03a4b0b919716de2cb4b908b690666111c38686ad173e2cf45118a21144a24cc6fd893d139a3ad412f86fb1eb2167426384c9047a4deca52875325e552961108b6f15a62a7c53185ff0dde50ac057889312de1444396875b285a0f3c1fa8e90a6f72cb45698a6316364de61998de72282068405c8b98a6872a943f6522d973e2caa8cbc135212e3b9c8cb51f98e1a3e028cbc3951962462e5cf951ca21f36f4581509781d2079c63d8421026a3a4229fc9d1144904d607496170f1e079c09a853f0d6e1bbc111821b17864fa48d2851f24c914fe29f80e90f1e079c3839096a1975cc4511453f81d21e3c0f387070a7e465c3dd83952db514fe9a78dfd2a3904d6074878f03ce1c1cb0b96110f1e1adc3779407109e45441698bc281d303a409a853f2aed40763298651116533ce319818724dd17ee1fe94a4826b04d40748b6f0f6614fc5968b752c2e111c5cf8a23144237ec63b893d1eb217ec3868cf30442407435b86ef0ea64a9a80ecb3d165a1ecc5cf8a251d6a5a4a679cb2d16ea2dbc5698a63296e2c6cb3691d70e421adc69f95511532151c3a9817105061d2c3a788bb0a4a245c8fc45fb826a03a429f970916e9113611086b7245a1bba09ac53f01d204d426c870d089a17ec4da485b81de0dc22fdc9fd18aa432cb16885b06661eccb358b04889b2cac57c968b0f6638dc413881b140a27f45ee8c55174e11322b3c5670ae227946fd88f2826b04d429f80e92c2e1c7c11085fb0d6e41ec377926f1dde33ccb6e82210d6e1bbc4da875313fe3c3663b92a699e72c842f78b228bf717ec7868cf29efb003c47a4f0d8ea61bbc35d86b91dce2e7c5118cb7104e0e1c7be94c899e717ec7738cf316d62cfc5b8969b1cbe288c6fd84e111e533ce2fd8ee7173e288463b883b0c6a2eae2e88f808bf72c842f785fb16462dfc57141358a7e03a409a84d90e1a5b2c4059035206e28144fe8bdd18aa2e9c226816b22b62e7a226ca83156e2be43d98e37046e4de4963885d0d5e1bfc2b88c38826b03a4226853f026a202c35b8bd9088e27f462a885f22b6443c4ff8c77196e100c69f8753175504d629f880b01d214fc586838f104e27fc66b8b2b0f663354336871f089a1adcb0b8135164633cc377907b0f0e50dcb528e0d8fb21762679c1fb043e0d44a1b918a826b14fc586838f104e2cbc4ff8c77089a04d43a98d7a826b03a41c7882713fe335c38f86b70a7e585c8ea937b0dde07ec10a826f06a238344cc80d115c6043409a444d8a7e03a4ab7870d089a2f6477390ca97b3209c2fa8a55871e2c3a226cee7165e2c845958b29161a1d5c1c7903881d314fcb0b87070e0a407435b877d089a2cc45858b4114aa1bbc0fd822304364fa428f852700f2523c4ed815501d2033c0808b77066608dc1cc810d19e6012457a4a5596f22cc4383877d0d6e585c58f832d08061bbc5bb8b0b163e0e940fd8f0c889b40743be86b70e0a1c1c29f9617089a1bbc0fd82230436)) (q (ReplayFast.packedGroup 6 0x22549ce4eb7867a4d1c75b50cb82ae05a43a986a515a62a7c531866d2d4a2d2c33a86771af625f43bb8a15112237ec11a8b949e07260492c498581d208c44c28c95a82a2da24c2c985008608c458380e916c21c74b1694b31e06195c42a956f0bb22c6c0c78c9500f2107c5964f03846203a438e898529662c1c78190caaa6b17b45784f0384622614074871d008658b47818b1b160e0e745b0820716965ac4a9a823706564c4c4988cd70b960d42781d2652ade21445e187f9053e23c45d98f02a967010c8e58b61169619b40218be50cee19d45838ad3153e1364a598b2d0d4a08dc6318ea7066624c449a87c712f62f7446185b519ce30dc26654b3a12a107c14f8ddb13d23d541a188f107e2057496f4985808608c458380e916c22dd44c2865325d72da42e886351a8a28546fd8e6e947b17fc222866d16d21eec0f389c11cdd11165b487bb15a6298c222885d1bfa097a329cb4b01d22d845ba8b0714c62a7c5698b690eba1a9473789c119a631dc0128ff1147a351424c865325d54aee79689e90d7a52ca4c2c9852575567e0af83452b8231fc1f9951d8d020a9400b4f2d8d7e0d0c796539d972a168c0cf86a0a57703a41188b0725762d82969c3452b814aee58d820716ea54bc1ce92ba9d2328548ce843f1d214aee5698a9f14c65ac44c58929233926161188b7501d2010c5b08b070e3a26145bf8af125762cb4844866d17ca174499085d7286e03b4b1286bf053a085c47881f90f9e091295dd6b52caa1ea47534985846203a45b089850e3927ee9b28a228eef468c3b98776930b2d2c58389fb130a432e59690cb1fd926165838b750d221a9426c87e3067a19244be898529fe01dc28f85a925a61ea43e687cf10ba5a1c510815d18ee4aea969c8832a3926163248ad3153e298c2188861144628845138dfb18ee22a411a938700ca22444c292590f8a3a9a92ccb950b4607143504f039bb627a24fdcb75008619b44fd851f0b52157c31a8be50c6604ec76f8b2d086e0ff46428d33141e1ea449d874d05060f4276fc6db02be27a24fdc66d16ea1a445a580430d4a2b4c54f8a630c9219d433b8be512fa3c0c18794ff13f63b7a781c691144628846fd8c77046a50c24fdcad3153e298c3d487c7172a22440b480790cd623c45e689e892fb1dc451e8777972235ea0d2c3fd086e1c845698a9f14c6326c42f87c7034a24c46314691a3462e449d941a599a624f48d188bb1122245c5ca81a507a24b4c1e7430fae6a2cb2118c0e904621ddc4fd8b01061e1d4c3bf87831f322d8cb738b15074a0d7e413835f13fd0c3e4fd80e90e3a08c43bb96b5061e195cab7968f15190c3e07489fb16022a4c56387770b7e08c439087e316c6496458a83a5104e27fc4fe8a0918ee335c62a88a71f221a4466a889510c21f1c2208b95173610346a188d112fa19343ba8203061e29b41aa8a1f1e052b66a1b94848d2303a44fd8b0124b22c541d288271412229c4fe8c5513fe31dc65b82310eee07945938b6315262b1c52b871d2d6a2b645cd8d43087e1a44326939d286149664fd80e90eee010c5bf8fc49b630a74acf4be58d7a149c92c49fb84621ddc4fd86570efe276a4fdc0e90e3a08c43bb96b513f65b343c18f992dce1a946d8903717ca384ab73d4372db703d42ea56cd81d21c7411887772d6a27ec0218db0ad7b3bbc03c50b7809a096a6d8cdb1147e29ec5578b090bf22b7c5bf9037206a42dc57b89ff196e1f143e3919d18ee465c22093b321bb3e4445a4db19b622dfc5ea89fd18aa218421894ff21ba434a4fdc0e90e3a08c43bb89fb2d6b1e0428f85a9096219542af49fb84621ddc33689fb0f0650dcb5287d90ba927ee021877713f62c245578a7b147e5a8c2fc903716fe2b7ab51c9ff140a27f463b919717ba31549d993af286127ee021877713f6288c65b88272d4640da4fdc9fb17a95a8e5bf901eaad317e455550d38bf22b8a4fdc0430eee434c21e83ab0d4a28145ee90d913fe334c6788a09114e32dc4fd96932ad20794aa9919d161955a65bf9568ad270284051846eaaab18b49b890970bb25b3caaa5569940a2f7411a86a521b227fc6698cf1224a31dc8cb9430a1a70eac50488a7140a320c11880e92ad2028405190d308de4d1c19e8431298155a61d58a0517ba1a9486c89ff19a633c463b8cb7087a2b6602182310eee19b442f87a92caa2b649b88bcd290a23c44d1919d13e52b6631a9437053e1d2c4108ad907ea20fcab45655a68e0cf42e88ad9a86e0a7cb2a874c8eef2b643bb568fa8be1dfc42a4a8d83ca2c9a3bbc77715195a2e00b9180accf159437c56558c4a0fc2b16c77f0a3e16a432d855eac23147cabbc5a90abd55be9328854aa4f03141b7551daa4e204c178874ca9ff4d1c19e94c187da0fac0ab92c2a19f2ecc4fa4ad9a19e2a341cc8827087a2b629d9c773276528c635e8a30a94b17ac55f54318cea19dc5ca8891271f193c208883e846b08d43e3915295b31a9456c49fb9412229c4ff8cd313f54e162a386caa5f3028c04f92ef846e0962961c29f00f148ae50488a713fe31dc208938f107d465e63b8cd30ee24b0c76750d9807a00ec37e50d395660e9486950cf81d2557284acbc3290940e628f855e95b319b456c4bb5882a4e12118c0e920d608c497c8b5d13422ed44ff8cd31c262dfc2fc8aec9c3f) (q (ReplayFast.packedGroup 6 0x1afc19f89848b7b425c3d287cd0f9e5664897429191d20cb4aa88a9912aa02fc0a685bd0102003414847a58bb2425c07a96bb1f324f3c28f85252aaa27a435f91788bdf334c63b8d7f0f4901ae5968635245d004e4508a5501d22d843529019144637ec49c8e1321ba004cacf89e922764762009c1a501d2228452a8b752032288463b8b610d4a288c6fd89391c2643742f7806b0f9a1f3cb4381bf002501ae0d280e9114229545ba9019144231dc5b086a5144637ec49c8e1321ba17bc3898b3d00d627a40af93331b5e31fcb0e851f0b560c7475b95df1e422c6a2f7c635286e20fc3c1831f07ea17ba80cca5511420bac0d2871301d2217443087a9086247640af834524aa40628eccf2d257627a43c18f990a4e50dc9304a5581d206943898a552ba944ee7ad87f502ba5b32035c6bf054e30341a1900f0e961494039875315b2307c34081fb00d6562a86ec527279e055c32c863094ab17d452a5019a86e1744021919924c23e6275bc2311d6d295645082eb034a1c4c52a90dd2032288c65b8bd8a1bb1c4c59086a5227634d649c8e132c2929560d28713167e228417590dd161e29544ff89fd18ee465c62a8ebf1f22292c55d88b3150e225442e88610f8e34d286ec231286e3adc3c089da9d6f50dca7f8a3d00f20f9c7778eb7008522860d293bd114143467f68b2c914322845a54f6d84025c7252aca55104d34d622788be8f4b362c7b642eb81d20bac5b087a51a6a2da274cc7db17223afa69ac7bb16ea476451096b110bd1e961758b750cda06943d290d116363a64596832d1a6a50dcb5293710c5204ec28f852500f205440aa968713d21f3c18e82a32dc65b342188753297534d65968b1b01d22d8435281a50e260ac403987830086437450a8dfb279e1a34507893b08063f5c2238d351e562a643d4813b050623c43a589e91042510607394bca1bb19d458d8b2d065a2b4c54f8a630cda59b431a864d0c5a3db4329813b2ada288274ccb1b16ea2b4c54f8a630cda2b643c1831f0086432c2f783f506565ac41c48e99233943463d2866d034a1c4c07490d1286e4dc4314964b0a3e5af2868c1a50f4a1c4c3c180432c293b7e7e091370bc12286389965a8f4b069438982eb2cc108c63c182308ca719d433b91db1eda22ccb18885e8bdf0a7c6ed967713d10bb676f863285d703a40d287132baa194c074906b034a1c4c2ff82ed15ae2dac59f95c9136a27fc50289fd19a627345ee8c551b0a23cc94b82eb0ae22284263891112da3564223924b0ec20ad436642ed85da194c07481a50bde4344a1b85d10086156c3d250d181d241ac33681a50e2601dc03990d100864c248f88e1323321d4c0108bc9142e20ec31a960b2c794346389961517b1351e20c821d067a0da22f7d06b0cda1c4c4ff8c771a8e1d4c41d86350bde1e942a886288bdf27fc3a98cd30d9a07ec2f791d921b917be03b89ff2882557c07991d90bdd351e4ff8cd31c261c4c6a389ff23b227fc63b8b291b164342a20c2b113fe4764868c9fd18aa28145ee89ff18ee2b2c54b8a5b1652465c9d786750cee476c45a4d4793fa31545028bdd13fe31dc8ec8acb152e296c8cb93af1a8e50dca208b171d7e4342a20c5d901e617ba6a3c9ff23b20c7c6a390dca3b319b43dd81e6a1bb0ac44fe8c55140a2f744ff8c7715962a5c52d8b17232e4ebc868c6750cee43726a3c07713fe273463b866d08320874aaf82d901e60a0c2f7875d1a8a510439845efa1a22ce2176c0e9034a1c4c8ec80e90ca6069438989b52dba41acb7c89ff19a617bc3ae931d1a8e2aec17645ef8bde2ce2b7ccb47157e293c17646538ca63e643c1866d01d206943898f81286e5a94314818323321762329c653008619b49de8e0da86e5a94314851f1c195bbe75f88b2ad9b1afcb1c96cd0031529e01086bd294d5b363e796ae8ca703a40d287132baa0694389865321794f3e35e85270922390c8064653a77a010c2e88653277a0ac40d287130c6a5b345ec89ff140a27f463b8bdd18aa20fc41d87710cea19dc9e78e7d080e2acc5218a7f2edd4f3e5238b0d15062adc9e756cd80865a3e3899614acef084414e82d8ab831af42938a2caacf03946e05527990a2c82a59c3412a4d266664289988ca719b40d287130ca61e0cb3b465381d2069438986532ba9505628f86da935f147c0c880788ca7069438993bd0cda2b6414f86530cda2b64118831f053e01dc86589af02be0d14ae08ddb0c660b4c29288830b5652bc92c80e7048e5c7a4d7c5f5135d4f3e7c8976ea77b06949cec7131f014e5e32489f4a5d710c41f95259868a57049cb8016a48328f428f874ea1971af429396392542093264ac079268e06441b84a3d867a4f3c03c498591e25be43d493bc8ca71afc108834311e207e43d4830f845a0e54a71423188320c7c14f821d05b106960d289850efe08c40748c94834b08c458380e916c22dd451e81a50ca64bac2499566834b08c451e8b2d16ea03a44c2875316c21e0c7cc924102d22cb458381a52dce07920d2cb7516962cb4953830f141e194462a81a4947b08c45ba80e9160e2d8451e823116ea26143a98b0701d22d843f187831f32432cb7392531635432e074871d16c22c1c5ba90cb02d21d4c3528ad3153e298c26c8b4b1af619244be8777142a283c50c88911bf631544548981046a) (ReplayFast.packedGroup 6 0x195cba4c5eb0bf22b9a698c013140234c4a8357398c5a178c0649302aaeb0a7c6ed4d318026280432b88872e665af43d9830f136a27f46989574ae67196ca2f8850adf30be40f78246ad5b057c049430f80265ab45b7830f16d21d5477380e90e2e1c6402793912d624a5ab56c0132e7203a438c871704be0c3cb7c804f14025ccc3a982d71e5201e42ad96ad2e915cce00988872e7203a438c871704be0c3c500804f1dce5be402197491bea27f462a8b9f109e196cb99945f0eaa2ca2ba4cb170eaa473cb9985d0ae73004c07487190e2e280412f830f110e21443a996f9009e214cb99c657239e5ab6b568df4adf32c645b38a5d87422972187c25f1402004c390830f16de5be41fa88872e622f04b9557318f661a9458d8a9f14c62cb421b832d173e288c51089291bf6255449e8ce519d611fcaf683cd017e076c1728899122e48044c5572ba8be5c8632d884eadf3004c50088872c7a2e9432e8852ac7b214450053919446289449c8dfb1d6a4e42187d63d2df2004c443830f109e2802b8fc2d305a209dab1ed63d061e097c500801316321a941d0882713fe334c7098887109e2e940c785d92d795c6628f945eae1719b47f6563d861e2804009963cadf31d4c07480130e2e1c6402789b52d5b1ecc4ff8a0519a63ad45ee93918fda163c35287b31c264e42b51c3f717c50f865d28854861f280407480130e2e1c6432b8bc307c25ab420f82d1061e0e1c41389fd18aa5b74b51430f809e09dc18796dd8f665af62f58b48ad5b004c50088870cba3e5ab51cb9f2cdb17ac59156618f1a27dc18c94050e9e58c62c287de87c3004c5008887178619741698f9684bf13a41f08af100262dbc1a480e90e3209242ff8f4316d21d543d986a52d620e4c94b8a231442289451489391bf6273475a88a70d961b3412f8f590e5a1fb429e898d0aca082c95e897112013d0e009963114010f8607480130e2e1c6402783b109d22dbc3d986a5140258c45b4875507c258f420e8b2d173e288c51289391bf63ad47a1563d910e214a1f0ca010cae0f82b18c88727b93e860ab8fa11479462e42a95bf01de2e92274ca010026221c9ee8ee709d25d2478944e9a7ba3b9c32d8bc324ca214416689b513fa3154b03918b08624d4a1f0ca010026221c9ee80e90e2e1c641d8804f2cc2196c5e1865d2c62087424984e908564d241f0963cacc34f74789884f10a61a04794841d24ca07345f996bb027158c602783b10cb62f0c932821d06d220841a0833f2642133c268961d8b5a13e29eed3dd265152f610e8078a88328b456c4a1182be0d14a204a019402004c5b980e916ca2de43b395ab297a284458f54bd9402004c07495ab2b22280407480132b561c641d885eb297a2d3aa07d40f286d577e47f820aa97b4d640798b7f297a50daaccc63526b1562e2fc8aeea5130e3c6ad51dd854e07e2500c01301d256acac58a0116be1eccba287b316c62a4c5638a57136a27fc50289fd18ee3ad462a937d10be10fc8ee943094034a245b887b32b322c745008df4ab3326d494486a513fe334c70993b396fe4492944c4db159e297c54d959916320e8441389ff140a27f465b96a318ee465c5ee8c55233a22549d98f91275e4a22accc9b509b61a944ff8cd30bf2384c5bf8aeeab17004c07495ab2aba17ac69a50ef96e243bc597556d8312062c1b555559e8e4c8295dcae321de2bba69acb4909b62d32009c0131a6a1c4cafb4d35802603a45bb8d3516162d9435283ab104e27fc6698e1323964aea69ac01316ee34d438990c0a9af02dc0705195902646543a64d3581d2004c5858b7916ca1a945bb8d352ac20eac50a89ff19a6335c70991b30bf22bd45bf8b1f081a081c1aa80d11b07360c6a154bda81e010a9dec4c319cd4e7e3c09414a667089c0f681e924814aee00995289fe70d0cbbb4d3581d2004c5b286a516ee32dcab088270e26575c5a08d351fe54ab61528ddaa3b30d0c1f851798d9e316c4c5513b85f60fb287bc9c91dda0e0a868c29707d541461999050a03324c41be48a18cae3c8c9bf884f19a23b740c294d68bdf4e7c4ff41a59f321f3c818406b99a6335c87b897a8027004c03588a10cae06942f796ad0ba13c866ee8eb7868a208a0d2c0131142195c0d2871301d218a48cc91ca8bdf195c526932a85d7492c6ac406b80260694389877f008617bc0358b3d05d63adc5968f212032288c49490d116360cb42f48b4b10aa17641fa912f81a243761c4834ea1a31dfc021956f2652201c81c50199d6e4342790c6572c253ade3bf804314aa3adc81c8807109d3ade3bf8a5528c10bae0d2871300d6004c175966094ab2f0c31086230f492616a2f88568f4b107c14f967b10420fc22f7c06b002606943898b3d0cda0bacb09444599a625ec95686ce80d7004c0d2877f00861c4c03542eb8efe010c32b862d0c5221549b8884f0bb2147c3fc87d92d9e107cadd406ba3963e02009c0e90bfe0bac009806b16c211145ba429182ee0b82035c01305d6069438980e91f025754074906b00d6288c65b8d3517b101ae42e87bb1fb1004e52a8013165a06943898b3d05d62dd40748b610d4a43545698a9f14c622842df87210bfe01ac7f68a23144224e46fd8c77127a17bc7098d7f1b16476c45d889b122e0a4458d85d9212e03d4b5d93cf0a3e01e47cc89e9053a))))) (q (q (q (ReplayFast.packedGroup 6 0x174c4518c7d16c62cbc58e86a507ee0e841968d4d279e07ec4cc9489015e0a0c7f181971412229c4fe8ba713fe24f4218846908d60f2c7b881c9029a32d418b4c7d85521fec11486352e222f62451cbd913fe31dc45185250c6656ec2eb48a3802e006c4cc45d3930a50dc31a87fb04520aa40098bd913fe335c43e8429230207ec1ca96f7165e352c58e4229802621f415487fb0852261402187cb0e2631f434186852d9a08a445180712d825ad4048918100f203ac2e9518185325222451c6850d0650dc31088a32dfe1af4b604c7d930a5ad43fd804300261f2c63e93710c5a446eb678e97ab76176263ec01310fa0aa43fd871318f929a606285d68ff7004c43e89850ff61c4c33f87cb15b24d0414f874d1d2e149422992708ff726141548013206e40d490f89ff286e521466b87fb00e21a14b6689a3133a266c4f9840d14d101c635e852700e13d0e6158fa2930b4e744c24eff90462a560af8eff1bb526161548013206e27fc63b8cd7223626145e18d9e930b004c154871d130a2a5481b89ff18ee335c88d80432c2201e4a53893d0f963d0c9f196cd0d7e1a143a58fe3050610c48d8880b2bf257c41fe83cc9e8705549c84c7d8c6a31f254ac635055240dc4ff8c77130a2a5263ed03713fe31dc54ad5f923612616154903713fe31dc66b911b0e3a010c0098a9510fa58b45e18984952b0aa481b89ff18ee335c88d80130f962a54999815718fa1a0c7a18013282a31f43fd86850d0640d43e5939710da0fd4a1f82a50036311c8c0899d14d30cac534543f8e9620841f95415ad9a114c7ad539780261f2c63e86830d0a1fec4368cbf054a006c7228c47272e350a54ac0130f963ec454a94ad1e8754044394a9580261f2ca1f80750a3e5054bb0874d10423d0c54a543f802601e40ab8c7d10da1884a6088211fb931f60098fe318fa540288dc0130f9623c490f911b10fa52b443888730d0a50fc3108d9ea87f5774623801b002e4f9ca1f8a731339446e009921f0f9623c41148429223652b443888730d0a58fc00d801727c5446e0099015243e10a43e588f10452522414c94b30d061a14722801b223552ce9b88fe327c6565c7d6521f80261f2c478829f17661d2c3a68525243e10c42288453002e54f290fcef71fc50aa6154921f1f321964b6d521f8552010cb47921e9ddf01cc777435b86b63f6a90fc2a90e3a5ad490f96e700f1487e009921f05521c7402189b513fe31dcb5a87cb11e259542e88635296621cc43894ad2cde1a14a9354b38c6a004c3e588f10086487ca5991611fc61a1445195278c421af4b7f8017133152ce31a801310da2fa45c38999933227ca154c0130f960aa4a21c7ff219d4bde59f95b52a4d433e33f887085534bdc03980130f96510c3a590cf294e01d415494b32d9a1a14b67862ca9675c349c85443a19e4bdc03994a70d7e5d2452e8012a5ef4bdcba453918cfe18b297bd39d00261f2c02182a90e3a584403c88f1219e487c4da89ff18ee4bdcb1c874b0e925bac16582c90a4e4e449f1c9f3272e26629c8d4b3002e1a1431652f780261af452e50cf8552004c3e5833d219e01d4039815729fe28f496e84532c3e0a9ca89852725ed433e1548013266608c4867533380861f2c03c851f2072587c4038872a19f0aa402180130f961c74b088079268e23c414f95750bd6433a154c0130552487e43e93dc85530aa47c04f51aa4e2cfa64ac26f0271251e08680408553405400987cb0e260aa44a38c950322064c90f874b146a0efc1b84c95a02a004c3358f510a3e4f8a4a3c713202a004c99989471ea201d41df8c949ea3405400987cb2ec219ac35f851f0e9a3d0c7a242a98e26004c7a89015294e1f2c154819103263f4490f874b146a5a7c1b7521f90421afc113965685534054a5387cb2ec219ac21688210d7e147c113874d06de0aa407280909ea3004c38989b513fe40549998f51128f0cf4b2b90150f9619ac2d48f25128d3d4663b8713202a4ccc19e863500261f2cb2b97610cd61afc28f874d054a3d0c8b08fe3152a1a141fa883f1c893d0e43694430c65297633f8a01ac4a04342f149db8cae276a074cbdd1d6a1edc8a982df0fdd004e12f80e916ca004c5b98b771402221c7a18b6d1ea2575c98b849314b93d465bb84e923653d0e5b286a527ba2c7c6fa89ff19a6384c52e4d3181ae2b7252ec5eb23962d3a274c65710a6213c20e92650ab61544187d6bb0bb1097e074825f16c20c3c5ae84e914ba2c52274c0e904be13a45b0430f84be03a40098a0116c22d7c3d98f43061e34c45118cb72c5d34c63c6885d0cda425490f430f81d2280412f8b61061e010c2f585d116890c3e32b955c84bf280407480130e2e097c1878d3116de2bc49c88b690eaa58f47a85043a08613326cdcd9b252d58f632b96a6a72334c40098b6f061e2bc412f8a0101d21c5cb1e8753174a19747a8c5ed16961ecc2e885d509ea46b49c88f510c595cae352972aaeb32e9432e97319782214ab95cc1f15ba1b2ab1ec721002634c45b7825f1402221cb1e83f52e565cc2698ca0104be0c3cbac8d312e92562e2ea85d1235a5372698c0e900261c5c26c8a0104be0c3c6988753174a05a48cf958b1bea1ecc4ff8a0519a63ad45ee8cf1183e3b3c85287ed235633ac104859900ca11d44b384ccab17004c187958aaeb3) (ReplayFast.packedGroup 6 0x4e162f193852c5b0444770513f88d211ac16e8199227d30b6616814c9afb174c32b880b072a59b441389fd174e178c0808d7ca70b2f94b1245438a864e12b0fc6a51629583600985d304521c5cb088013136a27f45d3839510165832b0ad63f08a958469ee953b17ca178c7a28fe120ce01041a080c9104618b4319873b1786212c10e963eac1b178c7a2810108620dfaaedc3f7163144ae32b862d22564dc431481510a3e2e94b6755d39f9214aaae3cd252e9956e604b95b8ab6b18ccb6996e49f4f1f547d34ef981923be4319854f0c59564e00996170552195432c870d2b26208c7799652ab271ae4710852b27f94ffe2c493fe99e74dc480a8cf2aabb494457c553d85922ecaa93cbe50bc6208c2eb8a8526423b8408780cb01ed38367068f8099e7149c9b88cf3294d383670694ef843e41eaa56c2292959530e41086d906d152ce26996408b7b1adc2de4989ad5e262404854ad9cc6004a7fbc6ad1fed28b62928a2ca913433ca21d44310e931f61fb91648ba7174c63e5443860626142f18c0127fe3b82216cbbd059610b2a20c83b107e0ff480554158c5a4a160da85e2a31b530c2f14ef5802e0064942899c9b9f147ca774da58cb219543fac5e32c823f042688da48ba708a444445a5809e373a176c55d0c5108a6009867f0452169400985d31332004c3fa918d0ffe004c3fa82ed1de9174e009867f0b4a08a42e98b4b0e0a596a2e9c0130ba6501e43e88a08ba7004c4cc85a5165a2dd400983fd0ff208a4b0b85d316d21ab43838b071e8a10c49c886350666318c498893518ee24f45ee8841079a1c94703534198c62f7c6ba514388aa3d122e9c6b70f961df49cb86ef10ee5054a0345a58452004c2e987f50cfe16927f1ca850f3d1fd63c791428b4b08a42e980131fc646349a085a50fea21c29a0d18d00261ae435d8f25250e571a8c6c0130ffe169435c86bb2b264a1c22895c69fc7004c11487050ba646349a04ef59fc63bd400953419fc6004c4cc8ef58ffe169435c86bb2cbe3bd4049518d8f961df49a08a4d23194a1e22992d3011d46365eb92709fc7004ca1f8fe3228721f48a14fe3802650fc7f185a50d76597cac992872c4e1144229918ca87f1e4c3cf81572d494a1e0098fe30d721aecb2f962701253f8e35b87cb0efa1d2c14f8ad8949b1adcb1c45d3802619fc11487052c2e004c2e9878f10fa29346cf8da11da62f0c32d865d05a20b4c2d586ef10261ae43e98fe31a9614ac94345d38026174c7f152b7835a060495b54158446574a9f1c43327654f3e2a78632a7672c8ca829032a73b08dc57b53978f961df48c045d384521c147c082290e0a42f41149617272218d438296152e22174a9c8c62d0bb206dcadd51818d6e55cc2dec74b011a1bba114c0130b7a4604114479797861e5c99653338ab61742114c0130cfe004c7f180130452266288dc525288108a600982290b7a114422996870fa22dd45b087ff26662d2c1768b690eba0d7488d8b3ca6671ffc0218013045216f422884532d0e10c45ba8b6105da2da42b093cd167a373431a86551a8a285450d8939125224cc4538ec91fe207ec24a939116360cac9995391aabe2dfc9fc533395a6298c58d952f07123bf4989846b069e02c40cd8b9885db149486582ec8b7b16f4009887d1331293643e87cb10e116f611485bd16ea2d2c59683fd0c9220fc50a89330bd22cf43898c63160d16f6009899900261fe47a285bd04522dd45b08b2d07fa35bc50d88a718ee363c249801310da10c45ba8b2d26662c6c5bf8af10726464a2dec0131332004c33f822916d229343ff8b751382252c02180130f9608a45968b610d4a3d1421889852d9a4ccc58d8eef0b7a2dfc9e7943715e227a48c98de5068203b41c394c9043a29f2999c931065a178c0809140949b2cb45ba8c77190a18d45264229802608a44cc521f8032006c4ce5181a8a62f0c3cb841f1b41266633f89988453004c33f82288ff7188caed422980261fe43fd822922372f5c7a285e3207311449e68ee09deb2f345d5d0152b1108a63ff804304522eaa1bbc6fd06ee377a6e6cdcd0c51357eb068b6a84533e043ff80430ff2004c43e87fb04521954a1b86350e3a004c5eb8f45086211446af8b7f043a4fe4aaf4d5fa4e215841588395104e27fc4fe8a0919a631dc5d388a71abe40e46a28ef4a0732c741958f51958a0dfa6afd06b16ba2dac58b8acb152e296c59c94b11afe4c4c11e8d5e9da7025c04c87d108aa21da74bc01f0042123c7694d4ba56e006c6d24cb5ab3a14aa3fdc7fb18fb004cb20867f17b3369c2f149999fc65a144c2c67f1e311fee114801310fa1fec4da89ff18ee56a422e95f12a6258343ae92a68ff71fec52648a398c62c023fdc229002621f431a87fb136a27fc63b845d2b511fee114801310fa18d43fd89b513fe31dc22e87ff00864eca3fdc01310fa1ffc02182290ba627fc63b87fb0ba256a422e95f12a624a9c3ae8b1700da2d1a3fdccd718ee18d422e8b63165e2c745398b090e2617d47a845d3a06e1c4c5ec43cb88a23cb4048422980261f2ca21822885533a5c316422980261f2c86780130cfe1fec40389850086004c3e5822926e218b481c911a84531fec11482a900262f645028bdd13fe335c63b871d049221f4214898500861f2c3f185ff0c6a1964a1b82b111e2)) (q (ReplayFast.packedGroup 6 0x1d4c1c4837aae8f08047be537988664de2b9dc201227d512609d9448ae7354dca0a80cd28121c542f181012ce2591c676cced2e4359bc5af5647ac8e2cba676d6711016440c6768767254e5d7c50a571f802e2672676cb2b160a376458c8207073a33b2acbcb492e762c8aa22d59716c94a3e94795fd1bb2511426d9530ae235b2c5b9562f89a613442958984a51f5614afe9445107658bc50b8b5f166e4a3c5ae56c1ab365b02b86c2ff048d5bde5b887b316f15b9e5978b4d16f22bcc58e9621210d5b962ae87a6ad835054aad9537819a574ca9b56bb8d763f7ab5ac393282d5a0e04780930122352a0f9c33f1fa6208c0f9971eaa6f0334b089536ab3758440665537ab3654dab37d747164d55ae02280932c3954dea0a83272ad654dc773973f09b648b2b29cee70f562db2193d415064d493e9278b22aba30064ae855c7ab8e2ca2b24caa51cbd48b65b38b052afa48b2ae9c709281116f635b86ef23aa088c10d93e90a4a16f46f280908b7b1f7c2de559b819a584406694150e36178c2ef9555130a134c2688da7104620a4b2486bf2ba6566ab24d6b914f958beafe84db1a6a0d7459d56118e2a50229c2c49d16810c9e38d85df09a2134caaa85e32a763f844118985270a090cb5c87410e8e115c18283272c1b0b3c168836ea7834f0470355b38ece136c5a795b3168158268f1883a8bf717ec57e521f802e487aad9d5b31de1493e5a4924f15f957ae65d8c62ab6b37fc1c15415819a1c3ca04d4150bc52e46a048b911fdd565e5ae9683252d564e5a6957b8bd22cfaa7cc01f022552b62238b22a82b177c89b8984a7f716044c2512b96721eec5a05057a0d22d9239dcb470f762d3a2e9c7992e4104fe5f39686819b004c11480cd027e1cec2e990570e1a57aca5694cd27fe564a82bc229019a2dbc39d8b690ba62dd43ab8b070bc626142818ff71e7b273c6fd95c4930b18a49fd86328ba7033439d813f2c2e08a42e9870d167a2614a66965f2c25297610f82d88ba7033409f801304521cecb0b8b2d16de1c7c583898528864ffc2f18ef92856415c58d91430ba52616114813f2c121cee09f9617019a2cb41148b6f0d6e1cec3c286ef10122c6c1fb898520aa2c1a4c2c6b70f0a1bbca77821517864fa428f93028e77004c06694ad0faa1f5cb4382290026261438bc88910e904fe1148a5d0e761c5cb3785ff019a08a45b78b2d0e32092452e813f0cba196c009873b2ca61c5a52ed57b019a1cec00987d70faa5a1c114871714ba4f747f08d311786211cada804317c934c69b896e50c592976abd80cd0e76004c3eb87d52d0e2c6c0668b2d282a178c087865715e22d2c3fac433210d1cee0098229019a2cb42ff8b6f0e32092439d813f2c5e033400985ff04522dbc596871904921cec09f87170cb619743fa8013145b56e47a249039806278209fcb6116d21d543d586a515a62a7c5318b75254e0ff479e8a15142e53e46029655062624e475a89d1051a32643f68ff70a7a11dc2b192bd12e6240c032889d001e082c21a813f066252ea39dc013145a18a428f957b0c5a2e8c9b882290e320334789873b1a622e94424815513d229740c1833f04260dba52ec0cd002628b45d1957b0c5a2cb4219833326e244ac5a58b6115a62a7c58d838907ee421c52e8af09a635b3c4c4968694bb1a94b0685e314ba5abc0808fc10ea60dfc0b4893119a6335c3658c1f1a620d3a39dc0132af61cec43c95972e722152516d57b17861e3406680132c2228b4b75960d2d0d5846abd8bc30f1a23c4066801322562d2c1148b2d0d7a21e421896111636421c52e8af0ac23004c38b96110e3155ee0668b6104522dbc5ba8767165a55ec316813b29730ccc1fe92a7086652e2abdc0cd16c208a45b78b750ece18d441d9649142a283c49d8b7516c22dbc49c8c99165a1c8435283fd2caa2a7c531833308660f3c1e6895503aa480423c80bf2af5595618687b71e7958564899200a3f31e6c10c86eea2872f0c42382230ddd174e8fc8628819b08a406696150ba6450cb37871eac7b2cac6de8af8a3f358f431645d38452450c38f80130ba60334b2a9614a287174c11480cd2286585cb0a94cd2cbe47e2b53c5850a555a7e6318b04ad13318c581559d80425a24ace568f83962bb2b0ac2290ba603348a1960980263d14b0a862d0c5256e4b1e9608ac2b004c7a2865b0cba585438f95b90fe95856438884b1786087cb0a565f8cae0aa28a1c229019a450c38b965f2cdf18b431485852c79597e11480cd22861c5c2e980132cab196c32e9653a7fe1fd2b1ec5e31f8201d42ef84d10a5538367068b44ac2b2f0c4388f452c1a211cb0a5143845203342e98013228658be31685e32c1a3f04b9c8f2910a9450e2e9865d0cb608a406687170026450c04c87f4a287174c32e865b019a004c8a18d4b2c1b26147a251438026025c8a1555d812e007c29081610c6538363d58ac0819b174c11480cd0e321e1435b96170dde2024509874f0a3e3834981d1a50c5a0b4c7d3c18500f138362e98229019a1c6400986b70f0a3e9cb0b86ef1012284c3a587d70e3e2f0c10c93849afb2cac57c83152ab9033606696170e1a3832066d60d0ba635f431686290e821cdc4118855019a50549814d7d802658343eb87d504521c5c2e98bc30f1a010c6be8fe1270956d6b3487412b69) (q (ReplayFast.packedGroup 6 0x2932679c0b32e390c9e93c95f884e303341938eab19e609c471c94090bc620c44c2933b1cf210ac2804271819a0c9c7558cf32812178c2ef8831105626142688e790a3e565c215850102560ee404582711c7a18b45e1884b108e59dc16c96250e8e032c41155978d6e1e148a58823019607ac1a350858d6e1e1437495970dd538e635b878510121baa679ceab19e60334b1788310bc6177ca0483b7076a134426990851c7143fe21b8b9f21fe379ab17d62f2ebd5d9e5888389276558be193865b0bc6177cb179408a10f2bd48438b1ea45b48b45b9569b8bda2bbaa21c75526d543de44090f726fd3aae1938881019a3aac87bccc51b493aae4408f129b4b196c32e8bc319a221441688d33902e15fc2d54cf3a8860c9a2e3c8e302990c9e87b8327019a171c99d85e30bbe33cc7559409130a1404aaa84d3199a3c02679d0f71b4a171c99d8327019a21fc6798d33165e2de4b4d8dff2ecd34ce066832721ee3694679887f0bc604042e383b3076a0e1c6994cf399e65de2699d4451a662cc45948af9087a08dcada92969a67464c3248d332ee3321452291a0a10b42144c2519395ea586458595eb2325171e2e39408a153072c6cd45c7a1ee0e1c19380cd1056178c2ef810109a613442e38885130a421435b88230652032cb1281eb03e21bb437584eb0ea61e2439b8879086242a413d96712c8e59c477d8b2b15f2103411b831514153bee77d92a6a10b3be4780852b0b625dc22e3c5df09a20c9c066882b21ee21fcbbc85c7165e2d3458e8b792aa6588484257798bc61adc3be88230dd6032c0f596248b8f43dc2f181010b8e0edcaf1935d03ca57c45d845c7ac9e171c32485ed1a662b8a2e3cb23149e2afc5458b11295a171ab27d64f169d5d9ebb3977798c62c22699caed0f7634cab27cb1f16f22cc4b278af4aee31544374534584364d12bb3c22107664d14140827d063a091aba3c38907262b82b90c7a90fe158ee48689ecab2f57cc927d6fb011a1d3a862c6b90dd134d60ca81b1039d194e1db8fb88b8f0ccc1c490c4864f194c1938b2f169a2dc487b85c7163a0ecc1da8b0915e610cc676d5eb28f5171e59783f70fea2bcc1db963a864f194c19390f70766171cb904a919436229c78745c78d4a194c19390f70766493c99d80cd1cea3aac28085c71642402c1ae45c78c920ed4a208a1b114e171c9db8f0f15c9171e1fe8a90864f194c87b832719da171c5758b272c9e2c522e3c5c7064d33b632990f7076e178c0808cec8b8f19241c385c716322c347d18a451a3d171e40586490b8e2ac457145c790161a941fe8e7d1a6a28543b389551552171c69e432796462d145888b492b2e2e741db8a1b08660c9c573555b927217b45778ef115c9496e23c97468ca7194c0668de899870ccc92d8c628ca7194c87b8cc3165e2d345bc96212ece556c8428b1caecf0eccb9f4cc3aab252ecaad83b710165514aa584db198552ee1c383b3076a52ecbb34d3590162c6457796ed08060e3406d910c946b34d45a24653a1ee194c5978b4d16c62de4b108a35163a554c842d087076e2bca51ac6a5165e0ecc5848c63046e24d45ee8dbf0df9194e87b8a352ee2194c84295e30bda0edc57a50858c9257e450a8933070e178c080908520ea2c32329c653169d5dc61da975f8c5a5d4e04585e2a9771924a5d9735161552ee3248c85142a286c49988a72342318c56f5445aece2c8a933c95523394316baf919c8e571cac8ce4cc3969e25068628b1e8ca72c8c5278abf15162d14588832d086e18b409d8cc3297624f44a087710ee6288450d86531fd9413e8278a20a1ef03344184f438b46021418b4c2d818a060c07c4a358c6a03342f185df106204042618a3516622c9c6169085161930b61c383b315f210f411b90f719cd28d60668831070e178c08086350bfe28d40f28f43210a0edc58f961f185928d606688310bbe40546d294110c6a0ecc99d94092aaa1344693926710061ff42aa866b0322595c97a81fb146a07b43a5975308ba2854507893912663154b448ec928895dae83a8b0aac9f0cb455850c595622bd2842c3870bfe3d0c8428b2f2bf2103450a89290bda2b8c1db880b218a0d32842cf43070e07941db954b0d4a30b45bc96191df93d0e591964f076e5daa616c447185a2bcc8438b1c985b111c40595f907fa28545078a1b1252255462a893b114e16dc94b8f8910be0f341e78fa31e861f1c900908518595dae5a68b4f15ce2c44afc8a4523895d9e5a68b4f08662bf457393b31976477abb0c55d0aaa205a6d2c0cd10550c9e45391c2819b03346d28327288721eca218e22ae73081c66c56eb960a2cac5af8b1921da5a7ab60cb150eaa2c5a7decfbd2ba558466de8af6aba7007cb538632864f0334ae98326a9871e142de5143ab36450c42594c2ab3745442e99264864f0334b088326aa8b2d24a109544864f033419394090e1e2a34af1954d83ca2be4ae59710aa972c9c58a8b65168a2bac21b9086864f566c6d283270bc626142ef848b0b0214ac03a865b2a9948b6773922c986b1d5461a5537964e572c57c4f4b91024bfc5e194748bf73d2c2fd4a0b94164c4aa93cee1002e552a958c2372561369606695d32a6e505406697390bc6177cb60940910161c54a9d93cd09a217442eb8da52d7259c4a1b80d10d7e591ca9391032dd6) (ReplayFast.packedGroup 6 0x5f1caad8a14aa3b39446824a559336566c41b8a552a3a2b4475b95ceaa3b20dc29396750ea65eac9b886310cda54340ab82a50ea20c0ca8e83eb065226744a0551d85ae10ba79dc2a52ae6376c16b8bfa94ab266c41b8885253926769aa8d7a9337566c79d97e313365ccc410899d02be59f463f83f12a3a2a524cec6bf0d7a401a4cdd7f52e66208cb4d90e314aa0d141a1899b2b962672bfad7331d1a208c7ed86bf200e04340af967d0bc631fca8e8dda9e773cecabd9158aeb31c54415557baaf65ccebac9732aaf755ec41086bd0d7e401c0af967d1bb62a541f682a50d02116ab3ec84b28be147c6d7557b9d1a208a79dc3b72cfa221479d957aacfb0edc94e88310e2a3a344118fdb0d7e401c086815f0bca31fc26b4e8d86860d148038a558a4e29545d2884724c129560388a551d19566eacd88852fea4b34666834506861adc89a80551056401cb0b852709224754b3e926f031a055c0c886330bba04c2bfad59b110a3cfc966567d8d6e5d2cbfa8630ab37566c35b878528be59f442a57cbaf9659eabfcc4ad0dd13806700885eafef3fe41f557f582ae49babf9c6290c66055c33557f18442547a4a8c43d1f1634145ca94311122286c0e4841112a158e65bc95c92c714a065b592811611287e5228a1ead1f5a3c941576396022d8cbb18b5c9bef37dc5af49d5979a5a544ea57ef866e224a6fbcb631bee2cdabf6d5871c695f9eac08b64a9d73b9c43242ad867a36041f8807700e63fe4156539f867a1afc15397e729d61f3400c815d07e24e7c9a357e182be2a54bf08632afd70ecc9d0563996c62de47538b08aa27057c22d80172a260fb40339638afd30fd472857e78f9e0a94a7557e587960064ac197b2aaeb3fe411382d31bb53e8619e841d1f4255d47ca8091011e116a7d0cbc3277e1e2c7d057e3ae7e2de26e7cdcf00f15f8628f934697f71e9cb728bfaaceb149cba591d52df659d473a57df8f223cba911c6bb0d72008c4ea89f32446266abeec07500e61e8abedc6b7067a086c8ee57d9ac76094abebc07304463042bead34700f2055c6c057d38f2212cc78a55e796f22dcc5b68b0b2bce561cba0d5c5137e36f2b4cc3b51a41566e35b87870a3e5becb9e974b2cea1454319815f2e81348619e934726920dac11180ef00f128f63c38a3c979f0cf4acd841d0ba65f445e788470cb619745e18d21155a4d240af8ddb1052324414b96990de12f3e20e93bf18f61e643cd8157147a324492482a1179e116abe8c6b70f0a3484be7c6ef00861baabe6c28f224559f65e1829f2cf659f4be5c62507dd4dee20483fea1e31ea4bc685d326f62dcc77386b70f0a43c29bdc5d32f1a1ea436187ab0f66561cbcc86b721e343c43a4874b2be60a7c1538bc4a1e31e1435b85d30e125dec37484a9096643c4a2f937aaf93495415557c780de2de29ecd3d90dd21bc428082d3059247e435c8ddb007d5f1621c830d08dd5f0e2d08c230fe1499e38190b4802b0cac1c4801524cd5f0634297bf88a621d2bdecafd073a5414195928a8ba721ec8a885d328bd5eee3b6859f0c9a1fb479892f0af7333743f687ab16055ede18687eeae675ccc42757b588a65eca1e5c3cb068a057c96e57b382ba3d6c943571f88a2560c229801b2e3d4a1e04a8685049a4a1abd8c71514e90936293824c87971f5c15283cb0d7a5ebe2938750af5b1a0c8b085250faa2e8431990152dca0f9c3a657aba02a5b923cbc8810f2e4caabd4c92920c55e9e430885d08621ea47965267865610f41c49266af4b0cac88957a3812a057431686330a9e3ec480a866b07e2064492c97a30a56008415557a38a4e0a9c0474a35946a2d3abd0c3912515491e3859246a08f0ccc82342f384424d1417955398f0a2024a9c8e3885e70a0413e82f3048d42d635b90b4af3f0ecc7bc579d8eaa38d2bcdc30110e55e665b2878516d923260aa8194802b00549454815902a23244075793802e006cbc9504fa09e3fb2bcbc5c5069d5e563d594429e7f0edc79f5793803227d2831c38913160d3c1009062af231eac5a3578f8d6e1df4ab9578d9102336abc5c01f00420d1a2abc5570b595e264e888f8af0b22cc45b888d11fe035c1a78353073a0832b7ac4351bcd594e3b58209183d4cf68eb933cac8b013cb7a4167803a059a013c0a1004d500638294008f4b1e343d2562b8d7a5912a63c3b1298d52362d9948c917b0cc445e55878fc6594aa43c067290d3ae6a6c8eb8a0430ccc810556ba8be58aa7d0cfa100f149660af9258802b00ec00a531f81464c7a505c3891415511e01f956a82cf511c0b34c73874631ca94dc02b2535360619e9586804f009c6c05491867a5242a73cfb929cd50a603b9428a83f08dca0f5249867a492261fc349187d5de635897789deb006c77a4ed390fa3b4a85fc077217d5d462e79750a7fb19fc9fe437b865a0dea8a0c32b228122f62db88bca11f3ae484757838cb2458a0d2c07303490f2e3eb83caadab0cb4b6a4be997d24dc2a3bc33f28ed521e16b9486a01f1afc8075525878254928fcc6bb23f117ce29b85f2a7ab02649ea52bd8a6e4af29e9c33d27a54c16243930480cf0b5c0335781912222cc5ca977911195df605080a308e15dee3c29154aef31edc11c86faaebf1edc01886faac5f1ed45ca5597887e1f1c4324eab8f7e08f4aa34a4d8efa)))) (q (q (ReplayFast.packedGroup 6 0x2214415882f0e121c2c1c395fd1c4a19b4a7a8a23144228945148dfb18ee3ad44539601087a53ec19e96bb1372208ca8a86b90db253840e596b91b55389641596170e12177c2f18dcd226e4054319815702be022c03c85b1137215744118343178903f65b58b1d16e248fc58440fb933603ec79080fc979f2f3c5a740fd933603ec07e8e250cda1a0408985e50986409a939cee729ea288c8a8cdfb19d1409eb3194f5144637ec7738ee3a0d61be2712c5e317f6022c08986330c5a025c9094d5b89fa122471246d58bda2baa1c2d60f11e50ab62f48b3881fb03ec4cd80fd168a2d245a78b470e761d54ab8843d076e59744188a250e2a3ad49a140fd933603ec83580fd2fce0e1436a82ad16e62c2c5b695872f390ab633690271dc60cf420e8d5b06d20ab4113862305aa4efa771cc951dc5409e1c383b51dc540463aa8dbc9dc75f9c773906b29ea288448c80251452229c21e9693144a3ad45118929127240443aa96111b7a1b347f7832b20da29ec56e49199d4e2c0a36ac5df09a2401c48c8d5b03c21b526adc41d1fa507860f08c9587120e4457b4919870e0ed40f086d5963e2dcc5858b6d07af561c91f4385a0d61c6c5e788311dce0e1c1da843d03c219b4a7a8a23126637ecbaa86f91b8e13c20f0c43d0bc604040f084f1273a0e0a0f0cee71dc503f64cd80fb20d60f042ff83b710621c545e78ee701fa0cf420e8fd32b7e208ca8f9007204e03bc0fd821d08e604045e197d528064efc299866d0ea653d436a8a231442289449c8933139a3ad484c872f087a078460f8b5e83c31fbc3f683130ac614444b98919249630540f0838481fb266c07d906b076e20c438a8bcf1dce4a7433380fd10420f5c010848f0912123481385df020219b4a86900329ea288c51289331d6a32545f68753213231ce21e8c72992b2f0c311884b052e0fc25f6c8550abe517a1ebc821179e3b9c33386c103da07dc1eb866d0cfa1a04a7a80191c42288c51285e512663ad40808bed192a2f0c311884b108e58fc92a4c95a0d618c47b38157039a04e413996e308620f6c42a8753213231ce2788b19161e5e5458a4bed8cda53d4511893320d6140c31386d507e6146c21884f08a375b0458c44f18712356a1ebc5df0bc6373426b810f1096026422d83ea81fb3b9c1db88310e2a4a7483588230686401c278866d0d025434a7a8a21144a273475a83d70ea63ca442386d5213203f493985030e5e04e4318828304e609941f2830487af0edc28d865d1786188c07e81cd17da0c6464a83d6979f41ac5b28b7316825e545b646d59dce53d45108a25139a3ad4396909889e30d0c80385df0bc6373424584d5021e3b8432d8bc32ad6211c319831907ca13c207dc99b179e03ec35c86bb200e4ab436a815f16222d3c39d8c730cda21745118a291266229cbde815f18e619f4340979316222b9c385882b22a210f46d78fb30a560fd43cc8854a153087c37846d581f61aec35c8bcf1336401c0af8c730cda19f4340801721524ab41dc92cd1f7220c48a894e10daa040442a83f5238253d45118a291266229c21e8fcf08d60dfc0e5832b15c14ab635c86bb200e057c639867d0d02005c410810d29c2033c7dc8709226a04b48a88daf1e0239e428050a9933603ec35c86bb200e057c639867d0d02005c3368821179e1c2c7bc882b070e0edc8a88daf260e42a28a8cbc310960a5c6ed50a982be21541fa842101fe033c08090e329ea288c878832b162e2b8421e90a8a1e324cca0c4c738bbe178c77c85810c6503ee5e7899b10460ca46398b11169e1cec21e83891c0203eca824c73a55a208c1a2834306522f3c4cd900722a219b4a8690f10cba2f0c3118c7b17da4ce421882f507ae0ee40fd8fb927b22c7c5858b4115ea08dc63953d9a9d6288c6fd951d0bd25d0a99cc99b255a2f3c4118343068a4544336867d21e2197463d865b0b5a401c99c870909524f62878c823068a0d0c8038329179e1b0c28d875318f6055c318848b0bca04049f58b7316165e648789740aab726fcae253eb9dce4faca8ecb19160a3b345b353eba7d610f45118a2512663ad41bf8dbd07122bda99cd2ad00aa208c1a28343200e2f3c8a8950d0cda0ca44cd865b0cba2f0cab5862301fa06cc14b83ef29ce04c4218838702022f3c4d694eb16e62c2c5a090f106fe21ae8758eb51269146e43588550a36517a8a8d0070bbe178c5fd84850916043c85886290c66196c32e956b1ece07348a8882929cd4ab65e780fa9e7719745e18c7b043e1baa07dc70b10460d141a18f791056401c1db80fb17f61a040e781130bca12143748c7b1092211c99c4bfb8bbe178c2458a55811618ca4cdc99b067a3f8466688231fb63e84ae7959f02be5f8463f8681002e4b7c1528ddb268e106428f8bfb0e99266eacd899b2af628d24cdd59b133620dc3248a551e761af435f95cf2a324ab454a8fb117994ab60af8c7f0cda1a04a8e801707ea4ab279dd59b133620dc79d955b15a2573a79dc3451e75556e52a959b133620dcb3a87532f564dc4a8c866d133929564cd8837110a5d6452a4f3bab3e057c63f955b0d023cec00b555b82be31fc2f18bcd2f463ec4bd5933f1dc129564cd8837110a566c52a86bd0d7e573c0af8c7f1c42057c63f8649106e4a742ef85e50cda1a0477082a51bb60fd4a8e8b1f16ca) (ReplayFast.packedGroup 6 0x19248014bfba00e044c7a94a9597f658945e68fb10bc62fecb1281112b3e0d1454a951305f6376a8a1d355107e20f46af875d2a613bfe5798b6b03960e4c77f50878656103421e8389229a31dc66b897b2f2e20fa77fc43d1b35268e82793d31dfe268a827c343237916f657585bd1629409e41d8d432a061d7458a406f81f61c44bc68a7500de2d3c5bc8c5d1283250458f406f81f61c4453a978d18e6328c6ee8e9b0cda34145108c77087a400c2f68ae100de2bca801cae7169a2c44771c40d182d3a6e2ef85e317f6134c9094ddda4ce36ae66684a92d2d31ce07d8711179f29d45d5cbab166617b45724bab8bd2599252ac5df0bc644dc52a4a8d8d6e499c3be95f325423a6c31986312a1a34a22dec32b156111163cf86e881f703ec2228bab0b7a2cc4b0c8b73161633b457a45bd888a16f45d5805101f609c4340867d0cda51b45468a2312663df43d98f3b194e111c45184db1d8a5f8c26185e9150217942a9811327ee34bc00e882314fa377441493dc8b7b111407d85bd2de6578c5b98c7328b916f62228bab00a203ec138867d0cda51b45118a2512663ad45e78f7d0b7a1c2441588851c7256c422396890aa6130c1c2455389fe13f42a985ac8b7b03ec138866d28da288c499844515022eac5128eb5179e37ec3d99003070e36acb0b8ee3288a36243a985bd2e5e4d3c65496889b571ecc540882b110a38e49a796891aa223cc18a84c31b55400e5d580fb088a09c4336946d144624cc5128eb5179e37ec41895951dc7585c3d98a8129864d3cb448d5111e60c542618fcf1b5738fcbb54bcfae220ee47dc87b31b552eae22280fb179e2eac59895e316e62c2cbae945d076a02ac6318391062a08dc1fa8fe110622d9449889350d4a334c6418bdd1c261bf41298be5098607ecb6294da9757111407d82710cda51b4511893317562a341da88311dc63df6b4f8b2a9dc70d24a368a21139a288c6fd893312721ecc6538f3b088e228c67593a50d4a00f477196890eaa302c61a8c1f27620a1c94d90469dc73f847714f3ba95a2d14a8293a49dc71ecc65388a319d61a949474ca795f23a9c5934a8daa9a2a325d5c0fb04e219b4a368a231bf62f3c2228709015644d4b88888517560794b5f95c515f12eae33e86b70f0a5dec411973d03d608943108baa979f111407d8bcf2de6578c5b9945d076a20c438d8c738d6e54e25e7c44501f609c43368c730e3626dca368a2312662a0449c8bcf151a12740f296b698e703ec22282710cda51b451189331502289475a80552006115c3408c7313720ed444288312c2e5aeca619143245a199c77385a10fda1fc43a9830710aa55bc21284230abe0734ace81392d7204da639c0fb088a09c4336946d144624cc54085e9179f52b4bb3444581f609c433684450e2a328cbd89545179e51b451189331bf631ccaa58ca71dc531ce07d844519465ec45e7871504e219b47dc92cd070e31cc4424ee3901633ac26185e502025062639d46d1452229c5118c731dc63c76a568ae71622470c5914ee39252202c2f68ae315c22bb41fb8c3b0b860d3a639c6b72ef63cec0fd91a507ea202c5118a291252229c1a68b0d20e62b82222c0fb088a3b8c639844501f609c43368ee3146a34145108c770bd24bda771c8851c5f1c2c4154c7396622dcc5bc95b316c9306e1c98ae693eb1c2c1d982f2888b111407d82710d0219b44fa8c1b204e130c2f281131a5e38ba60dc6c31ef20e1c1d99545179e306c51488a718e62b9c5888b230396353a639cc1b1452229c5128eb514463b9c2f6892910162b8c5708a3b155629dc5768ae50866380c1fb8a3920da167411d86b32f0927d607d89f50e42111413882490cda17fc7be966329164ce41a485ed0f662b8c95d8a7715d62b942199306979f2cc4b0c9087169d27d63859084888b03ec13882490cda17fc1db88311ef227d45e794f51dce288c6fd8ee3098617940808445069231cc5a28b49168e2c8c3aa964898e73b9ca7a8a231bf63d6483590d9127228846398b2b16be2cec5b38333093a30844bd8fef0ec24a6a639cee729ea288c6fd8f5920d6436449c8a211e3a0ccc156904f139a1d546058c1f050e4a6c4bd4445a9ea288c499906b088a31cca56934389e22c424fac5ff0e423df47f089f52b194c1e24e85a127de397c3528a2304761dac823893925361b3a4fad307295a2d145a48aa516461ecc72f87531d8a010c26185e5146204344fa5307a60e4ce62f48b3aa60f3c747f68437144624e482786a51d8a4a3e26185e5021a01047098a30a09f17a459b4f7dab1a11162228a4f151652b45a28b4916222c8c35293a50f66413c11d90ff1d8a11fc05f8f7c888b202c9478b2b16be10ccaed8acf1536297c59d8b191fda1a941c4849d21aa288c5108a29088a24cc45393130c8e00c45ca528f90163c747f68a23144228a449489331bf624f4453928f255b17a4587528f886e1ecc1fb90ff079a353c8a0898b1eb20e240e480b9131a44fa6d5c1e5164243ac57c4bab85a646924cecbab1b99266e5a38afd1d9a2c4236ccb6b163a3b3458441e185560fba07dc0fb110a266c36c9585146a4a3c6d5963903c219b44ce95e683c3177c2f184d309a20784909c08b1c4b18cc909862c83c326e40f095a09b57266c07d86d9251e2214bac49418656250236cc99b01f6)) (q (ReplayFast.packedGroup 6 0x13da73ace7515e54a3e5b392818d5a1cba916cb73163e2c2c505c40d062a08dc505522396f22c7458496f7192a0cac90cc2371c01484e5468ddb068602428ded6111631464e1959044a2a3454450a51598d721aec0494a2b868a28aa8a1c2370f66380289dc28306093d767ae8860a2572f3415082972d2a024287bcb2716622cac26d8b2ea1971adc14f926f0e9d421e38d882a9ecf37dc374855100f13d2e5b69773163d3c761958d409ceb2bbc26d8aea9bef1bb416a86e89b4f0cac6afc38925952666126815d25a63d6c047424d812a025c126427184460dba07dc06f0cfe09c407d96410bc6130c26984d11b4e21ec43f87ff1dc211441e58f4525a61ea4b12834318e64fd4ac2906b07ea044cbd8850519d2270463b85d3108a079c6af45d3a5022dc2282d5852ec62d7a07dc06f01f621fc1b0c999105503ee1b0806f0cfe09c428280fb2f5a174c83595851b9a18d4b208a551e9637dc89b84d5076a3f4c31983db2e0937de33f96410bc6130c26a81012e0a10c46fb8b4d1dfa2c426fbcdf72bca0d741958b3b16720e24a0b4df796e22cfcbca8b6a81f701bc33f82710a0a1ffc1b0927108a20f2c7a2958520d6174c3d485df09861be44e08dfb13ca42640f380fb16991ffe04b8bd708a65ecca6645d39bee2d12282c67f10f6388c43a97c11802177a1b0c06f0cfe09c42e98c731b9a405473a8f1d06c23d9c943927086c301bc33f82710ba6373480a8f1d06c20aac28292230ffe3ec46ed4f67999a45841f28c7e9e9719fcb208a550bc613544a34f1d8ba619fc22883cb25a60d8491185049ceb01bc33f870b14ea29526fecb730ece2d926d2cb1f163a4d4458a4c2180ea01cc3d348b594b62a5c56588b48f47295c5498ac7116914166398823067a0894375961717890d862ae87a281f72d8c5b88b3f0d4a4daa037c06f04e219b407d83611e9614146104d9796f2249c6ff8d0498433084387958d1a0a288c4998a811a0a288c49985e9295a2bf41c893b2984326dc61088309ab7464c5984c21870e51148ac94bb2b5d249ebbb8b2e8a0b03ecbf5836180de09c433e866d01f61414bc6888106c23314493865b0cba2f0c6d285ab19a21c4442882d110261ea4af181e5194d249e429884f1bc633440c286311d2e14aa282c5050f2e554caf181e526ba4e0457c47978e2229d2282d64f2dce34145108a2918ee229cafc86491e390d8603782710d0219f407d888121ee4dfc3888bc30c4206940f293e6825717b4576406f81f61414387806f0f2e20c4095833d26760ed441183611ab6134c26885dd1d363c84b1c86c10cda1a0400c81ed124e0fd49a385a90a02124c8a18b6d1b1e2d92493c33d155a055c54645dd867a208c827804502be5f8434085dd002e033c1b18a8c86c30ed419e86b72d761ae474d90070cfa1a040af8017151a4d1c1b097d28257141407d870f10621e5c03783b9124e3084b1c95a1025619b46828a2118ee365c6eed76d1689365e324902682571c3c41887971cea178c2ef812b09a6134428085a90a565fca610c7970e1e267433e8681184231cc80386b9095242c2639c6bb15a130861a2815f021a005c06780e30f3e2a347d895631b5e3c0478a4a8da2760fc2034cb1d00d22c224cec5e30bbe043426885b115a2401a493c50501f61c3c418806f07721e5c1c387e31bba413c4d1866d0cfa1a0454a9007068a057c08688230bca033c35184c301a226745858b1f124e2d924ced59f08621c844ce8a8d0c92218457e92db16212a5635e85272a1a1f3c9714a8dab3e005c21882a510c25fa46ed49a39cea178c5f28946933b2d345338b1d16122b5ca8d8b63065608dc24f928b1262334c66b8e2d20da29b486b499b902e203417b8320928312342ef47ff8d761ae44ce96228a0b2eac037850501f61e5c1da88310e061ffcad695812eda56042f4912b1d4e2bea3ffc33d209e3f6c53e86d981ca401a282d58d00de141436c899b00de10f43ff8af725562c5c11b885f1bfa36123ffc5ed15be3b3457646d98a0a01bc4cd806f01f61e5c28286d90c921ffc3368d05144628846fd8c772a06350cab247ff80de03ec3cb85050db2192402a8dcd0bbe178c80a84c3226e0404086810f0c66055c7b381cd00f204e42ae8559070e1ffc8359027210e283ca0f8af68fff1c0c2d886e88b7b1974668450580de03ec54689410ffe45ec2828a4f157e2a2c5a28ae716662c449b48c1b087a48648ce4505951a25048bd8fcf184219b46e68fb11f9e16f42828b0f13460d743a990ca8a0b0cac2f6840d1b2e141457247ff81f62504546904f00de015454a8c730cda19f434087ff070e308457e938116211ffe8278831105e549c3ff82a525422ecc7109003a00e04342f24c218c9210f4682935b1446288451489391bf631dc4538d43270e5a4c53f8af7162a587c5878771004a35d461084c7175931ce6e685df0bc6405489b810d021e535402086330d7a055ca764a95969a2d8c59f849d2a352506440973280df03ec639806f169e1c4462e8a75198a22044a08b7880df2a5403780fb0e2231cc62e8a75198a220474d866d22f646f4682843d200546f683586490b7a421c9da4f538eba2c5a54ac0fb0e2231cc62e8a75209e3314440917b152a19b433e868117f6567c1a2815f002e10c417d83f110c20fd45108c77107e) (q (ReplayFast.packedGroup 6 0x149434280930e9a4024076808d2dbd42be86794eb06c208a43ff87cb0cfe42bc7a28be9250e135c93881bb189d4a1e3e58ba30a4a1964a1b93fd1f3215ec81352718ffe19fc3e58f45250e49c29c8d3710c5218b428f81511f325b3a857c6b70efa293485786eb0e962044046831d14250aa69b8964b05514a1e5f482f52c964e4432c86551f324a1aa75c36104521ffc33f87cb15b21a0c03b878326d616ac408882105a20b3c18f887928a2540283dc22320f553567038b04a87f056c31946838faa14946068682a19f19fca0487ff0cfe2b6498190cf287e1f54bda8ee100365c6aa1fc3610ffe19fc56c8e632607195c3c6977ea19f19fc3ff83cb019a1f5c04a8361219e222432b965f26e2592c25b93032ef5496eb9183d2a17b20741e750278e9a0b1c4084dcd87ea52ea3ffc67f28120d8481394d516d219fc2df85ff0ffe08a46e68635286e1954a1f8b61243e496c19e90bd1045496e5ba86ad153e298c58d952f1a8628541c4893912520cac6d3834d22263fc405b925aa9ab19fc32b8dcca04f19fc81394089c1f16847075027a04e0cf441194d50caa195ca1b867f06c21ffc114943f217b4d845bf8a54a04f19fca04836129aa195c32a94370c6a19fc3ff8229217a0e54a1f8e49204d50fea1f8c7329d6589435c84af1bed42f6a6a865721791ffe1b088890ffe5a1443a54eb82be2fbcae986330af2204416382d11bb5536e35d82190dd5535633f8dcca98731ec03c885505a61baa8f7c3a123dd52ee1a180190542560c1f5548baa5a27faa44c9030fd951165b18b1d14822c2281ad03522c9507e5b88b6b15822d8a958ccd718ee1174ad18b62946f28dc57d52919b0e2c3a943c5ab1021487e5b48b610eba2dd28f7c40d22c945462198ae2a21b47bc5394fc1930a14ac71280751f81357e0e4846a98030cf4aaf841905920fc2508c32b081a4a422d8cae10bee2c3a1b0c36110fe21ec60085b1142219fc2ef84c31abe3a6cbd8899d1d2d357e5b88b6b0f562cfc52a85a11c8e37ec4f287ed21d656147398b0894230f2c82792870d0639122d8cc0106c221fc43d867f0bc6177c3ff84c3243e16c474d93cd133a13449ae97b114223b84ac29625283e114415083431e8a0fac3d483f51f5e14ac314863522a221122d8cc010cfe178c1b0887b10fe1ffc90f85df0986040452a8dcd26ba284431a910d18e639cc2d89007104612bc19485d701a24ac42068d5ea5632bdcb2c8c95256150cea218b18a21b177ca1985d701a2443290fc3cb209e1a0c770510dab0a443490f5443881a369a886d443081a4bc419583892219510e58a8eb1161e2c5c0f389e31b8950ce242964aa43f487c58c541fab4e141288dc93919311a0e34187d50a4a446c31986bd2d5906260e6818928654a1e04b9286a5234434978521f881a2d7c5b383890656363c7198aa89df71eac7994c0186c221fc43d85bf0cfe0334600811526ba20c41db96712c8e178ca0481290bae12d477d4c018cfe03341b0887f10f617fc2f194091062040404589851d360e1c31696a50c6a0ac477a8c01165e2dc457983330866072c1bf8933129a51ec6a78b0918ba2c7277ac6b727b530063908831070e30046519291142a283c50d8ef5243e24e449d88a701a2175c249941f20163b3c593541f9f4610cc20694b1153255440e481d5016644fa600ce79106201441dc85012aaa124c41186a3180234f4b37540fad4a50dc8dd5403803e00841a38fdaa7bb0a6418c83049df70e2440596eb22060ff4219966f20aa1a943b38b9d147e29eca5c8efb142a02e449c895527ba11e436553eb81ce175a9eec38907fa34fc55494b9142a05b4bd4535da6b203cc1da940f076a2dfc02188309d2f561483585d298032bbc5958f7d19763c3a1b0ce9718020f2cbe083612eb219fc43887d524e14a46b2196ed0ece309a90fc80b142a286c49488a726ba3e8a77ac80b142a286c49488a714174a447d14361ae2a3bd46008e972e660d8490f88710faa282a90fc68314153bd66008e97209e0f2cb9997c106c20cf44118fdb199a1a8c90f887322c21ea472280172d163bd471a8022a43f433c3d487d5243d3a5e33f9488814f4664053874c984f4a9c9788b0c814f4664053875098033a5c04b80990d0621d44388c01184d351e1d98d469d2f4f741b087dd219d21be22a886f036e18cc74b8e24a7bb433c18197149e4f3c9c8e55381895e52d29aec40d069948f691e87ec8973303c858822500ee12e2342c6330c52061caae41e182ba114c342809527020cf4316935d202a07829ecd56d03994f4e3539442a79f24cc2784fb197863ec29dac45b27013946728885ca74b3fe41f8539d94e22c729c0d7c907e503f607e8b62a60f4c1c5a4536b853e1e0c3a54bef82be2fbc5e6535d9f6218b27d7c0751f5d4d6e14d83f097df4f3c5f750ada15a2c2a92cca8d24b14d563d687550d4e14fe396853f10bd4d4600d80192c494d3e1958b14a47f48fc5b253078f5a2d1a97bc43d1c0113ee5e686292c16011401f8e7909f54b6e32d945f178619745d2829f2f952fc6411909517e21e3442a521f88a61144ac1801b243e005c722968b00461a943b38e349b27561483588451b261412623c63302be0f948ac88229417114c2288431188e560c00d80171c8a5a2c5058022a5a71ea49d152bb8b02) (ReplayFast.packedGroup 6 0x196404a80990cfe0d840118229204614ac2478f6706c20aa401182290ba2025433f88c9204619640b084cf0c6a501c13e92150226313a13ec27d0d09232601187d308a23d12342d21f0d091e9e027827a8d0b2c6c5968b61157a2c1a1dec4511f550eeea998b7484fb40dc95889fe839f59141dd813282b7228c593402380460aa45c984b5096209f433f83bd068203b40e78dcd0f4e2324342815b2db11a1600b8fad0faa1a14a1b48c985522e4c258827d077a008c33f81cf1f791e9e46487a6839f007432b8d31039d0ef61548b9304fa129c01183bd1fc2023a1decb9304fa19fc6b082a90046129c1de8fa59dc20064b0d4d6180460aa425384b11ac20ef425a809507961f5c04896af067e1e9c16b82d51fea0dbc2e7862c9ac30d8432b956f24ca4d645d2900701ea0cfc1b7836b04260efa464c2d705aa36520e7c0ed0cae55bc9329331039e23245d2427d8cfe09f401182a906c235849e685e302223e9400b4dcd879637326b0c67f04fa195cb40862c9a3f1d9c58c46839ac22b8a13ec0230cfe09f41dec683219d09f61b082a9172612d433f84b1094e124c011928526065ed404780cd0d7e4cd403983bd250e03dc2ef8e631046175426184eb0f5207c431a827d1a3e40da943d3030cfe39c21decb6f16c22dd43b3928684fb08441de827ca66b5c4cb525303a50a19fc1548b93094e008c1b096251f4a0062942c67f0cae18b4942867f0cae18b45c982a90962008c98180732f06503a981c07926060582943cb1b165a2d845ba95fb1d9d2e4e5c98b87250d4ace0339426a50f2e4c33f802305522f947f0962499971d9c3528ccaa4bb33a45b1512b83f6557a804ce6119cd2e4e33f85d120120aa45c993cd2c5a178a6e6c6832f6a005a5c9cb932969347e4ff8a0518ee2f7437c86a516be2c9c68f8b62972719fc2e890090046195c32a8b93219e16b46e650cf812e14948114b9380460aa434197e52f6a2e4a804c0230cae3ef61b08fa58fae398a79ec3bd04f1373606682a90bae140409385e294d30e241ca8b1a8c4b1c34a3e4419818e401a011c625004619fc20c82a9096a12c46e68a692dc253347de90229b9b5d4432b862d0c523e948674cb5899e177a534c3611cc527565b58ff716e1189601182a906c2106424984b513aa2da45b78b610d4e1d54312925d296d27561548419096a124c011862513aa18d4835900913fe209cac292b32d1a4974af449d58552106433f8d108c4b10640118517aea2441a20cc5d1004619fc15480cd083239e431284f7099f16042458e24883319fc3198a69004619fc1b085d10cae408ca668e62843353340db8878804719fc1548361099e373425a96271dde44ac10c86290046140c5b48b6f28562dd43ab8f3d1ecd086615484b5067a50dc32a8419108a296410c94bb1725008e33f8dcd099e0aa425a9627067a18a431685d902ba008c03b841914b2086465a402382ba1f6428b8551004613ee10d933480475a544ea8091004613ec35687ab0e1a38dcb45512b8cae31ec9df4dcd8cfe0d848358dcd16de2d848958493250e2dd4a2286351a794a1e15486571a2144ae1b08dcd16d22d845b787550cfe0aa426c85bf0bfe472c5ba87ab03ce278c3f68599244e4a1a6e6c4cf0cfe0aa46e684a7096244aca2294370b9e3004aaf815f042e5892a22c2a90962129c1b086290a561614731512b8552373425884a70cfe195c31493cd0a553736267833d0ba250dc20c8a59108a19fc1548b7f279a53c252cc45121a116968958a58899f19fc15483610b4a12d42e88635286e195c2678b6916de2dd43ab8dc90d5a1eac50a8a171bf62744ae2872d160e140c38686331bee057ca1544cf8cfe169415484b50ba250dc2eb84cf0432057c07386331cf2160427b84f90e1a0142267c2a90b4a12d42eb80d10cfe17446e6865517de133c3a993d1071e0cac8ac86bb0d72511a8acc6ef03f6317a5c9c01b288d133e33f8bef0b4a0aa425a85d11b9a1954a1b863518e6511c35c8df70e1a2e4c81b421981320aa425a9159099e37dc10c829b068654426e6c657286e0aa425a8b6b16e21ab43d58dcd1c6e2c226e6c21f0e1a37dc37886bb0d72019c1668ddb13e5169633f82a909b20d842df85ff0b4a2da45b78b610d4e1d546e68b750f56079c4f187ed0b324a1c31a86290a0630244e792439272490a943c6a71b9234f450b89d1182630226e6c2a90cae472c688d2870c512116229815d24a91696a7586572b0a18d433f82a90b4a124c25392b31a22026404a8a1d17de28540488dcd10894ace5b58b7116c653dc58e45a58b4a3c84a5a45a58b4a0aa433f8d11a79a0d84a7586570cfe1f7473145a5855253ac31a86550cae02642d695850b4a287468845a5963a16941c792b28b4b41acac294450b4a5942a75c67f0c520aa42e89287a79a3c0279ec70d1fee3cf458352718eae285c4e88ff6a19f55bc79487a11de62622857c4eb04f5304e08f8c1325794026ac28cd318ee20ecaa74989aade4994a1347ff9bc62152167d7b52d0d0aa633f87ff06c2433c3e5822929d642bc16782a90d6e1df452690b52fae3e74375874b293e5a944c4808c859f025c9c88659286e19547cc88f10b56204416382d1059e2ecc6ca808e855342bc86794eb06c208a43ff87cb0cfe0aa432c94371f3249c4342c8f10132))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c59683330cfe008c5a5809316ea192464283fd0866283c49d83cf0276133a049c8c9011e008c5a58093027e14949fe84d32cb504fe049808f1192024433f9687165a008c5a5813f189e4ff408781bb0a4e2bc47a287410fea2c6a09fcb2d08665a1c0118b4b027e17a459e8e7109a22bc43a09548827f5a1c78c8f448127023c33f8a2d1192024433f968711e22112047c8c9012219fc04781e101261484167409383c2023c154813f0fa2024c7a242a9811e19fc73189850cfe398c04887dc83c3023c46480910046078416787d50a4a31fc8b097ad181a055c0af83e714ba27a20f0c8c900462d2c047867f027e177c5b084d3055104fe46480910cfe008c0f09686811f2324048867f027e2b74515867f0122232409f808f0b7904fe43e813e95bb2d842ef8b6f011e2da43538023169616f4bca84d316792af60ae8e24954b1e4c40845218faa293473140938cfe311c6398521012529767cc8bb28127024433f802301262f3480a82ab2b123ec46ed4a2da7fe28b2515c5df0b1216046238f44930b16242ef48c9919252cc4c248c98cfe024446480231ce25d224d1c43310ed1d06b348fe10e8250fcb12498580463e02478c1bb036e133c62748c9802e4d420f0c15d03c200847124845908a3d1245ed1d7203a4cf201ac879006a21d21e5c7b7079509060f7824090ef2c448e18ae68e8757646be408f8e865a1c1268453011e2af23a1c7d510ee21c2047c15d1eb622f40478743145522f696d8bf090ef14945d09095108e0a7c3a6486f829a0f4a422d2750fb91ff60ba934a8e2f0b24155413faf8204fa342c22107620da22dec7dd157a5a1a2d2c3130eb61fba1e5c23d22a508a62198b288123008c07d85bd004602445a58b750c9219fc1148451165a321450d88a7141e24ec50a893307fa0c0c73188710862025419983cf1e1e04ec578862d05ee2fa4bc78d27019a318c58385e9167a013c4d1850110065b3217bccb50c6508a643a88790fa62222048c2f70fae3d1404886b70f0a55ca048c67f0bbe0f2c33f82290b7a024459680cd16c2008c5a584c30bc6261473c842b0a021694583804f2a6916966318237126a2f7467343cb8cfe0244a0442f78b7a024433f822916de02641e582f7019a2da404c8b3d0b4216947e0971a8b4b1eac04a8099003e1ae481185031e021ba43a994891fed0f2e5b48b6f00462d2c04c8b610d4e5e5459e82f79e8e3f042f14091804616f45a5867f0b4a2c6c1e5809917de08a41c4832b05ee24ac836809118e627a47a3965a8123008c5a58b6f07962da43d586ad01322fbc5698a9f012a2d843aa9795167a3d1c2ef8e250122130c09d94bb1c8e3b942f183f5139204044c588bd15b90bde33f85bd08a221e417b82fd07962da404c8bef04522dbc5ee87fd2b8a2c1c63989e90d0a107c3cd8a5c8b7b19fc2de87170fae3d1421885eb00462c8c1998395136a27f45d38f508e2f16f404c867f00463e04b2085e309a23f022dec4510b7a1f4c7a245bd88a219fc38b85eb0b791ff62288f450f5219fc1e5906b1be51a165e196948b7b008c33f85a504520f2c5a3954316222d246fa87ab1d8d139e608821f00f108a63e9822909cd169619e841d0b4916762ce97c289cf21f427382f5101e16f478945a58b4a29645e144e78fa621f443b448f87f222421b0c315216d0c6e20787a285532cf45ba921f093a2e445b441cd87ea262a0b0caa5169100fe0dd887880470734a1b8023007e1f2c32c8f9911e2570433f816104fb023c08885e282c300fc1b082a9004608a433f8161039a1f2ca1b86591f3209f447895c1002e589213ec5a70a4a409a0e6c03f1746058433f80230f964e447d693711f49058633f83610552008c114803f0f9602540b08659286e3e64ae0831b2d9a20442ef85e309ce5b0a0b0c67f0c5a00fc1e580952a1500fe33f848f0cfe0584a758659286e1954154827d094e173c01f8023039a5b843e987d10c66261495b813109d64ff20e6c67f02c253ac32c94370caa0aa413e84a70b9e00fc0e695b910f1073633f816129d61964a1b8655055209f425385cf007e0d840118229039a58cc43c41cd894e3f0471285cf0caa50dc32c81cd1de6352c09892b3063613cc408403f86c20cf49a3955f180221141b5821d042e057c0e683bf007e0104098427d82c22dfc3fe41cfabbe244a0b0c7fd10de058432c86350d0a5d4415484a7096a19fc1b080230452501c13e804f1192025c2d381cf27f613fa464ce251f82073c0d681308d0b058433f80230d0a5b843e987d10c662fbc0ae93508d0b0aa40b083610cfe21bc32c85cf157a1a1415490391e8921be33f82a91a2205860b087fd8cfe123a0b0c5d10caa50dc32c8b930cfe0d84011822902c21e7ca6d8df727d61ae4b4141618552174431a8b9302c219fc1b080230452501c46487d104fa013c28087fd10de21d2464c2a90ba2195432c86351726058433f8361004608a4a0388c904fa48547a281b7099f133c31948c98552008c6a588c927d6408a5c9c67f06c20aa401182291a622e4c0ae8453157a18cc43a84cf0ffa13da698cbef02be23243194b938cfe0aa40b093cd26a12af622988789193169c95d416186c219fc1548099012a174432c88c902c2007c77c8e252b761a160e7848f9d360aa20e7c1cd039d058646485d10caa) (ReplayFast.packedGroup 6 0x19b481385e509862ad408c4df18baa58ac42387488233202c2f181b916e62c7c598961902320fdc7b3962b1d062532550c66d204e12c443d9107212a1a0406891ad22162a844058ab516e62c7c598961907ee449c7b34ab5a8da288c6fd8df12a4a2ad458a8ec5163137c65958ceb164d2ad68eb946d144624a440590c295433a34a2f94c109bb2a3422d42af83e6317453a82af220e195c83f8323837a4fda157c1f314ea31744189027094e0e1c81c8ff509ba177c27582af00e619842ea8ab526225ae49fb809506465254330885510461afc79442afa04e12c426e85df27ae4f3404584a710f601e41578ab50222032c00b8aa110962a3422b42af81160404813887b200e03dc2ea884b108e5b4c84e82af1dce1ffc4998a2322c253d2550d3cd020221ec00e8ab50222032c00b884724aa208c15786c120621ea43ff89331446483a3ffc80b28311376080887b0cda06f49fb81130d16175404c884b08b63b6c40582af28da43c451142af96e62c7c5989619228232ec7b341f3a0723fd4385871503e6531c43d82af1e1617442ea8493204603c4073810100f2156c25590070ffe13745b98b6516822db42d095870eaa48f476747ffa09e1ffa26ecaa109ba406a550cee712663baa26ecee71cb6406455089e0855f21ec15785e50bbe0404086810f0cda37c426e8ee729ea288c51289331d6a396c80c901ba84213c458c5019a032362272dce5b161d406628d8e5b887a13c226ecb7316ca13745a04df180e62e944ed8073174a406c34585830f4a406226ec6a50b422db4ac387550fda279449c8dfb1fde137437c42af80ee21ec08a84c3226e47c49f585d70ba2034442382af24e241ac6f88b7316ca2d045b685a12b0e1be43aa8e5aa4e35b4cb3d848d200d37c68358ee71be2345a84ec34326b50abe03b91f10ba2211c89b84c310f60abc80c8ee720d64272907c85d22c32e7c5165019a8065b4c80342af90162a9c56d8b7316ca2c7c59896190d4a0fdc1c4834f1256249466b8bdd174e377c4a586f9228202ec32387b5209107ce81c88290e2a1c2c43d8ff500a640642e88fbd239618d4785884b108e351c0f9821d2dd220848b085e30bca19b42c38fe5098644dc3458749012a41ac15782d9060e475c8db8b7316ca2d045b681cb0b421d544f351b79dce46da8ebcaf515d62bbc57195251d89458680c85d11e161c547de90391052212cb7483291042087402981f31a8e2a14385887b1fea04046978095037a091c2ef827709865984835916115ea2b8c5769525070945868b08ee7213b46dc84e8a2ca36f37c4682516196e62db4b0c96b4a0331c543859018a19f24e476750c3873e430a85bc5f7164142568838657236d40e6bac882b105e4a7438583b3204f3ef480cd0192047483c2f15019a032407604b81bd1916177a80cd3f70226175400f865f09753fd63888fc1910220aa7dec5d7296a030c00f8e438bc65ca42f24a319462390cae04f4f8ed23d3a7d8cb4f0b6603ec5ad4fad8ea63b3a7d5c22300f13e961fd83ce8233129c411948f163e0ca459884b516ca124c26c85bf1f4a1c545858207071608dc3528c4927e6046475189bd009a24c449688ad27720d341a888d1016210040704fa5894e208ca478b1f06522cc425a8b65092620ac4188881070e58645b983f71ece25344a58939125224f41a68a73069e07ec58580d10baa3c2c4258661108e0f3414182d92cc23b3c3aa8b6c9ecf0fdc8e190ad2f622bd27b2c9291e3a2d3a7a8c4c709922e5a7a2c4fd0a0215ec2d6855522d5046619589b3137a2e9c486892d2772095c08c83509e5f307c3f793b10576092cb7849e98bf227a2789cb450c6e2d4277ccf7f16b218dc5a644ef89de0152779c6b512f51cae206872a9d8f019ca404e7ba4da03cc42592651cc712c42ed4e279cba2e7a712c07918f63cba6fbc821092137ce2ae86649bd71a1c2ef4dcd96de2edc5b440138046004a6b0cf7f107d2ebe05a8179175d352e07a9191168234442fb8af49a63064c2ea4d27895e2a12688ce7300aa32d607a83b5286a04e25fcc391046e2fe47034c6f8b662d6a627c3b72cc5311e5a785d12c2e20c25f8c33d06d64d2407a82d500f12fbe35b878517de16243ef91372df52fbe35b8be9a26e1d225e1cd0518de57e25d1c5bf01f52e8620683151cf611a25c9c40d087a350c8ce92d914352e46499919c86f72cb41bd8b1a8083177c2f286870d12032c0208ee10fae2b2256ec7d509ad297635b926f0dde088c10d93e90a9e01e2516c6570ce22c92515d53d294d097e011825f2c2e174407d42f3809e1c34179419b833a066c1bf49e9a6b22bd2478cb4f270a2d92049c093169123261c98af08f071e0c7b2880e908b088c37547dd803657423a0c31305861fba33fc9f1203117ee6f5836c8b7b087c60845218ec61d9445b42eb922625bc17542ed9c4e1be2047c7050b55008e01180fb011d0b3e5a68b2316922bf409fc3fd1c22291442040938bf62d32048d6571559023e33f8093027e023c048802322c21f542928c7f1746433c0aa90150cd60bb49f0409181222324b4380231696024c5ba8649011e2cb433f8c85143639c445382a99e1e2bc209fc08f0cfe28b409f41e1a4e23b0209fc09111925a1c0118b4b01262dd4324808f165a04fc627810f15e22a44642413f9192)) (q (ReplayFast.packedGroup 6 0x4efc3a99249110221ec70a833d083a01dc039878d059a1e6c6a38bf126a60fc489680511052057404591cb08b6208c9b080990d46154cbf385e3098619b49398b732fda2c2a048d24910f6385419e841d108e4d6c97e80911e16198414d9007267a208c7cd8940812302440f482c9200e03e49a886b9104503e680380f900f20dac97a855910524312924c41d10a649249a5935b8cae03ea924c41d10a2214c2ae885b067a00749a88f9700f249240629428a6a301cc0c892f4a697107442888530aba216c19e92fd059a3c2c03c8091032207a497a4e15867a10741da932f06d20dac07d80ef01ca44b416480791c2a21442ae88529c2b0cf420e83b506d603bc99780fb01ca44b41b481e9059221ec99e809505562e9480386bd00f2025c440851d1c294cf619e8163151a116c72b512d867a1074a339352a05340a42a9485b867a10744288853187a31ec3cd81872cae086c6c046e38dc6216a861c7671ebd42e659b875516713da67b48b449e430e6485c4eff8f0a1adc8964ee187424672722c6411cd5376e11b885f1c02288c40d9364808b377c5078d42803710f41c4832b0e550066499894d08dd005e00c801b002e011477085e49b2f1e3c6cf4a5580e60a7ca024a0b9aaa5f149bd847093e729544174069a2f601a44f983b32fd656524f9c9f315e6072c1c98b79087a2b5c5338b1d14164b3419583c1110a1f8c3818831077209246cb8933273a13c411d823d0202178c3368ddb16d6572477f8d050d5a4534204840b14522734453846f062e246c48e890f2f9a22426edc70324ce3bd48114d97963a2bcc21e894d14463ecc9cc929707ea2d645b58e451bb527ce4f98cf9876e4a7452accf9106127ce5b186a5163a0cac1c48b79087a2bcc0e58a0b0782365c116823b047a4cf48618b6b1dfe3c8494b914d07ea52d45148cd31a4e121470988a714aa27cc26b846f068613ac183882303da09ea99ec32b07122de421e8ad71546299c5ac9095273245344bd87ff182e25e405d90df020a102420588e7118622dc0a586390a0e186a861d04f16c61a9458e832b071210f47228ddb07ea3ebc115846b129a24e44948933069e13c406881010bae53a42f290231c2613ac03c82d104f5391678886811331376e6938a55209e39141528ddb296a2fec089902294ab161c2698a549b2f2c741c48a0b15e62d8c5bc843d273a24d44998bdd129a288c6728fb327324a5c5b883f516b22dac388904f01ee349c26889f31bb6567c1528f1108b5349e2ef85e50d0219f40458ee11a5e2a32034caf316f210f458482371a4e2c741dc8069244620c449a870f0e06320c59f8b6300925392693cd972a121adc66693211a4e48f26cbcb632c72365c19e904f1fb6430c4f980ed266b175c2ac85d49b2f2c2411b8d97124e19b449a85df17ba4ef2861d347209e430c4f94a0b963a0cac5055331969e19245bc4beb97d60ccc597531187ea43d2981c3b5196a4b6e07981aea5b3502c8124f9390424d1caaf87d907e22a3439e8f92a57715641b796570b9e199295bc50d0f7a1cb2317c06703261af431752b180ce064c35e86ef0c5f1564243862f00f14a1e25785d900ce1bba942cac300462b6a938c00b01665234904856d0a25497e2ea85d7096e19a291ecde52d763a1c80384af14ba459a907c1c902de11c28ebc5d10baa408c72a93f7238b1a042ef51b7996a4d745bf935922c315643345127a46e497a861c33d003a03b486185d70baa4bd42ac90f180e619a2861d5751b2942a614583cc891f0fec247509596f219c45ac507fa02e2de281ccc55273140be5738b4f164651c45a1501b8bda2d3280cc33d11024cac20e885119a2595c7fdc18727493fd61f883eb036e4b7a7e5c43d2c313d9e7fd8b789dd72d445ac875d16a53b6ea9290329d8b02641904e8d87fa210272ad0231916025c9fb42af86560aba6f6cb792dee2172638d2551caa0fb2550d34709622dfa3ffcd05087a07ce9e78a228233202c0f9866d0bc6040455095f90c6a175406881110ffe31c408c4aa1954228520f9c1f301a2175431a8bc294172de45798b1d165e04448e240f781ee16c62ea85d70ab212ec00f8485205e044c0de85de81ef16c433685df0bc6030ca5a80f7090a01d425d45b18b62249462a8d051fd516c60638831070e034450583250b62014c9c4840d15e6072c195843d06a211bc0fd830704f608b47014a0b81a2253449483251bda2522192cb1f27162de20f9c80b0222341451189290232588419241199016282a088c94918aa25344998d0521c25062063c1f310620e1c62e8a75207221ec7fa80c7023212d425790230222175480e93f68223022c0808f0b1096211c10f94db0dd65dec803882102223a3454693b49d1b2ad457a8b1f1662072c6f8cd4f1976450255acee71a2e288c550c9330ffd04660f990390ba23c2c42390a8818f07cc418838718ba29d481c887b1fea04642e885d7239652d432f8f0b01a246b400e801f0186031cb6285e31046130c9eb866d0d821e944058ab515ea2c7c59881cb055f0fdc8938d4e823307cc53a8c5d106240e443d83871fea0abc2f285e3098619b408c906b236e124c5b98b6516da561c7e54119a04e1794269887b0bc6130c550868b012a1f7c0dc8f1109624f5c2538df101a20464741d45f1cb75a5c1f641198bc6) (q (ReplayFast.packedGroup 6 0x33c803553590e606fc438553396620cb458f4c6f98de2d3a25fc4bf09ed54c622395e082b7202c0ad5291862a4a424b8c33d083a29441f880c5030644b22f9cb0f21ca2c422b6c56d051e245c4b880870cf617ca6c8cd9113c954b638297deaa4f2c0c3ae8b00a7f71eac5fc4df390a637cc4285213884a4fea8a5d2132295547643d91348dc71b8c937518f81de463aa89d0290bbd4cde99b8618aa232f1c57f550dae9a2ca26d6c70b1b594236427908d10a1542e35d8224aa132f7caa35503864220429fec93327f9540602384f8a9f70c545fc54f7a5762152a78c85b0f0a4ca461e801103262972a75c79b108953a657e95052f41536e2188872a9270ed4a4950818d6e1df4840514b8d6e1e1461e884f032601e416992b12295469ea6086b701f6517c29491a50b0a410c8d354c18d6e1d3c9278a1328be410c8d254b7a8be4692713ce2721d5484e3c5884f17e6156477f4bbfa4262a340fa8bbea96b291423854b38dbe1762a53c6b70dd21bac9278a1327034c142c2874a868b0d245b2949506922d94739904f199a0d149c09006a92b1adc8278ccd21620d142579006a91f20c4417870f110952363e687cf002d52263da96670fd951f6447849711211e9e38987a69a1b0cac7168d0d178d51c619e83f09adb0ccc6b654678e9616143a745dda8ce0cf41528a8d07d60c0c045947106de17741b545518e961d442a885288bbb026419e904f10461794113928f0d7a177403b8529206151c619e8a8d018a3f6c8279006a8cf0cf4a338ff9054e0dbc41186bd200e5ae406283ed28e2116400b5471812e511c22d546787d60fc49ff81b70116005ca23c6870bc551168c98d0499c732646719298a87f33145d55435a68e0d8c99a532b8ab2175a698c0f11a61405ea2f88810cbe4caa623c635188e405aa15c63716b550a6ba5854d29864662a13d427018e2d3aa13c5bf281f313c79c4c8d8d4a126424f802d1bf616cc67287b319d6255486c885d03ba28845128979139a3ad49048615214a02f42b58893122625bc2898755191a302c69c8c149e5f594c3b58f2ea81721ec3388b4ea77b2164a038091110a4ef2a04cb3b167e136c59b504381f6198c04890431622501e2f48b0f2f6245729e7cf3900a5410e9e780fb208643cc07d86350cc64ef49e7904310f6438ca038bab211716cc2f68a7714763ce41c38d0506561ffc5118a211c0625544bc81df0c2a186424081a10172422c08454078ce243ca821d3cf01f6198c9de887b110218d41db97b11ef2410c8e0867121cd410e07d91c121ce341499c85b3144225e430a8a231bf617a45438a4b166e1a94675868f12aa15ac23e833120854f3e07d8663277a21ec440863515162afc5278b4316922d3c33893cf076e5ec459981611ef22d1435287b321aa338442e81c50392289475a91212f854f3e07d8b430cc64ef443d8b4f0ce222045a48635279e38644d253cf95ce0e7c0e58671149e2afc54590010b3e166421e93990ffe28a408288a71f664f3c23753ff87e20fac0db845aa7fb288c9cc53fb9e5221429f9c45308a2005a9efc7d717e14f3e2058c22a77b5d649dad29d17554e9679c8b34a73b19c472753918cb203ea075c0eb200d35261958d48a70b2c2c6318b30a6f712bc37651d9854e47629b8c7c70892217a9b2c63b26b747dc7af50c78d5e431a9a8c4b50c494d2e25384f6a22b44545ba4b8789762e1c803533d8dd61ba411184b700f14bf6ba496a8a51f0b5411352498ce22d02887cb650ce22d42862d31d14ad425e3d68b6ea0b7054431849f993f209ea79ecb4b0c822d5a3d3c7a71e79412e19a83371126143c8254fa18b66444a7c9d43726b1375e2ac81930cd105e6100800925d20d340bc905a9b5f254c50742f387620bca6cac1bf1ce134660118d190e961d249ef807727ad346601187870f124f5c9ef875097e31a243438016861f50dc1874bcd807200ec9dc4aad8e1a33ba4a0c5a10c765822481c6b70f0a213c37485591a311b763f3847082b724cc4aa86a502b503e6bc88b48819351745b940c39e1601e499988548123032448180c901f24924048887b1c2a0cf420e8941185a030c546845b1f36178a064ce15083a0cf4bf880510dba156c048801d2492208c6668aad02a603240628c7b06d629449df88290dbe19942aa850129c12ab619e841d07e236040398077059a19949df49418ab6024400e833d083a4bd403b80730cca2622481c0f90122156c924887b067a10746ca80c71e223fe422d83f1013203246eb46dd812210740768d9504463c2c2ea455b8122007c00e924910f603ec9ad8bcd1b5e425c7d0910a81f3024400e833d083a324406290bf25e90246924887b1c2a0cf420e80f901220dac6168a8d1cae116c7cd8f18812349242ad80f901f602449df888110f60cf420e83b30dba2ab403a80731f26208a36ec33d083a0b547fc822726a60fc47fa912d004207b40db80751e52116c3a880990a51156e2ad8091277e1e1420e833d2fe203e43a99249110221ec70a8c2d07e2395c14184310dba2dcc5b68b0b2b0e4a0448197368dbb3b9c42f8a21144a273475a9281221e4a3a2adc33d01224efc52886dd104503e604893bf01f231ec07a8a510dce176a07cc0f9012249249df88810ab64ccc3d0455badb62e9214dc5d10baa156c3ec40f98122) (ReplayFast.packedGroup 6 0x3fcc5b895c916d6385c8f48a23144228946fd89cd1d6a52246094ff382422dc40118b792b922dac2df85ff0cda159c2ef84c319d63b944e08dfb139a2794609c9d50fda16846094dbf8cda36fa793c43d163d2e0608792d0932b2dcc3ff8b188243048407d455ba0e22c2a28bc3b317010f5e0c782d306ce109a090c1210a2e472a090c6570ab6008c0908b1716da0f5c2e8910701a203c47938b5d018e2c0c1ce8207087a0cac4ca914c824304841d18ff316be156c58c8657018e2c142e8849327e13fce32b83d70ba2441c0788f2687af156c32b958a82430f5c32b83a30046174424994dd02ae3c9c06397e70eaa10f476781212c0d0f5e2ad865700462c7c2e894dd02ae3c9c5b280c707ae2c2a793c4b718f6518277fcf2701f53ade22980169ceb0fc454682aa8f37516c785879b265938ee1d18b19160a2d9c64a832b13e208dc76686ad126227045b98bc70df621ec71d4ddb95ee4abc58b4d67967243ac58142ff85fe0912607c5e915f52fee5f7816b046e2be25f7c7b325ed2e4e57b8b1f22b62e4a5e7caf7163e456c64a8b93887a376a5c2c43110e92ad61958a5d873a2e4a4fbce7515e920b66de90ab2f711fd641592cf105d199e34393c28be72bcc58e8b4d0fea2cba297c40d170911863ab894088af1f543eb801684d72c642f98b1484bb50ac5a7421582560e8c35b8785042a03ec12e914b10f6098613087850d6e44dc77f920d0e9109862ef85e5037a3f9434585830e9109761d194f110f62fbc66685df0bca0d0499142158f0a0e8c75c8ccd10f608542e88fbd150a024452e42158d6e12bc81180cb200e07d4089874f0e960254b1841ef8f0a04acbbd81ef042a20c4666835903d61064b4b9107294d085635b87850dd25dec84295f3012244120f7c6b70f0a1ba4bbd84af095a121c8428091298104ae3858a75025607bc0f8c021003e13442ef85e5037a2fea0f7c0c70e162f3a095c52f0e16085442c86672eb23ce412e812b08ae0bfcb8683430d7607bc23093fe825714bc79c825d2eb21c2c13086bb03de07c40958d670dd509862978f3904c21c2c53a83a32a26134c06380fb048e401c135809505f245d434597528ccf21647bc852f018e03ec385825d181e1aec1238099012a135c34585de842b14bc063870b14ea1634b31887b105a097460786bb048e5c34bcd412baf3e199c063870b14ea1aec10a977b0256303a297c70b14ea14bc0638bab04d75e7c33380c7074603ec3858a751e7204ac35b87852ef61ba4135924f09664f5ca89412b87465d6443d8fcb0b1a3ce41c38ab50256581c080930093df27d41d993ce8ccf1c2c53a80c7183603ec588902f10b216345d5452f818e0e8c07d870b14ea410c048852f0d6e516c43d86671692306c5888a4f157e2a2c5738b4716862d3c195843d2732305ca058e0314420fd4204840b0ffe08f44e68855020a22043a98ff68ccf031c07d8091280e43cc31b85ed0cce19c42f4908b15c9199e43d90e28b1b5d6443d94268a5f031c1d180fb0e1629d475b9007068608540fc8ff32ef61bb460786eb050627dc15097591e7238942598753109209ec43d8c4f0a5e13ac27986671dce27bc00b858d0cda53d451089cd1f824a040954fc1a5022d1a4f7c14f1f3655e41f648a18cde1852440c50d28b120060f28af8874755341d188a11f821c3c388978d11022d145998afd100226e45a78b111b765ef21d1c3a3110251cca9e43a391424ff47e0870f0e224184813901716662bf45738b1126d2541435283a300920cac4f750279016418445093fd1f821c3c38886a5204e2ccc57e8ae716224da4a8283a32a91409e7e0870f2f1a409aaa4c04913dd41864508fc10e1e5e348138b44a03321446f1908c9a1b10cc6b648a1900216fc440943f1f821c3c450978d0e224ff4440906120323432830c9b920c1228645085bf2a7b2204a1f48a1914222044dc54e98be22ba2450d78d1f821c4445094e92a92443ca9e8671163d54f67e08711093a5e34a9e8671161554f61958c95046e36ec9459774a9d32d4457f8b5b16260cac11b94e8a7fb22847e0870f0e225e34440881d2a9a2004637955d2ac6559411b93fd137254e4a74c3911b764a2a9fed3fd0b663f0438788a12a9a54f29fecfc1114255344008711168631bc40e93fd29d155ae3388b42aacb2cd42d98b32aac72d442d98b44aabb2bfc2d98afcaaa72b9c2d98ae8aa9b55347e0978d110226e441795490cda178c2ef81290baa175c32f91f0aa9b22047e0870f2f1a51cc81354ada95a2d3aaa4c8a11f821c44bc688012a922c545808b5116ca08dc21e93fd2625552640095492a9a1a947e0871107122004387978d2aa64e1480b88f12ee9554e1958801087a2f1caa95301944637ec98085e4aaa722847e0871115fe0794a228af90b66405c57e554d91025e347e087110e1e343457b8c63161a405c2f48b10aa93200445089331446552458f939916255526440978d1f821c4438788011a1a24cc511880111423f043888dbb15fe4e645854dbb926a2f74641893119a61a9411b8d75040e539426f8c489a1b2cdc5878afb16820cac103838b046e10f49458d0d12621d4c66b8dbb10a1418659b8b0f1642418457d48a19102228407d50179102405c791553d966a2ba42f88b42a05f2c8c1fb902eaa732c4c2d98b10819f)))) (q (q (ReplayFast.packedGroup 6 0x9c62e78271286d141e33894f4898f0644785865701da0b2489640e5898e2d240729338898f03945678a9b14be145c58c85070712131c5aa80232f062dcca1086d70086585c5af90270d4a384c5d28939233a2dc236bc5171632131c5aa802328422dcc1c48acf1536297c36b8b71110a2e4441a8237076e2c1236bc4c716aa5e0c011850701ca441c0908657174a039c7df9428898f131c28b8b190712141c19580e5204620c453a882b02522c1495a85d5046e2dc431a8b872591131e28384930a2e2c644ca8b73098e1c2c94e8b5f10f62dc42068d8f0fba2d9a263c99516e617fc28385171632039438d84b7095e1b8436b84c716ce38ec8038823008207d456e874a898f2c1465a8b7110f6131a65ac2370712103431d883f142a2e1e811893302024ee2263c6ad160a08dc1c4832b16762b3c54d8a5f25a21e6c4288931126a24cc59583f5127a2f744a684330c8e4d046f383cd2a8e3aac263857302920a345cb49958a0e145c07288592046040433889948a0f141c5b891cb16aa145c58c8b87160a0e2c1958cb5105e4ad643d8b730ce24ad265ac50716e22e1c28b8b1901ca4b444988cd719694b4658282371efa4c4ca10887b0f36421a65ac50716e2145c58c8b87160a0e2c1958a850bae03441a783512bb607ec1038b2b16be1e6c63d88290de1141e28b8b19196a141c74ace95288532d65c38b050a2e2c645678a9b14be2dcc65a8635156932d628b8b19159e2a6c52f85db01a2006a5c3c5d10bae034431a8b87018e2dc25c3d4330a2f03cc2eb80e520962e1c07983b50926145c19f882f26b231748038559196a0dc41fa884b0c5e2dc45b38d8f1ef22d7a65ac21d04de32d403c451781e60ed46e5926b0a2e087480384ab1a6201e25c3c01d003e0d049f5956726b208842ac8b86a097015498147dd96e21f745bf85d10bae2c6431a80d128851f760728e3b1f7e2d7c811810f1bb21ea482587d50fae1f72825cb73110a3a9c94e8b049bb346646ec4e3b821a408c9f54e158c764e726eccacd26121d226d3c32b0d4a0e2c85d4d93846e53924efc91f05c10396bd880e48a0f008c31d8b5481cb3854968802316aa18ec582850716be38540728439087610c4968802316aa38ec11b83c112122c641da833d1b262d242d989df21ea0fd4bfb836893bf1a94218802316aa21645678a9b14be28545078dfb12aa254c8a98ce70f5215cc43c889d118619b44ef904b0f9124261c889088a0f039421c843b1c2a4b440118b55160a0e4471d83c1159e2a6c52f86c301562c64206832b0c76369c6a18c9701a22854507820303fa46444948953169216cc83680d712aa1abcbc2889311ce230c28392c081cb38545828237072220dc0728b19081a0cac989893118ee335c4c5834f040e03445af91911bb2350a072ce1525a2008c5aa8e3b160a2b3c54d8a5f076a02ac19e8b5f0c764bdc9a3934906d6524c07252f7867a008c03a853306160fd41b5836901cb03947fc946286171a9411b8391107e285450d89391bf6229c8d18e0719ce11ac234857303920c2a6c9c3b5067a02ac41b926b01e64d641fa934714fa0db42ae854f03f61b6c6c952d1960a08dc1c88e15159e2a6c52f8b7328424b443848b91136e2c625c8cb9126254b46a108e15106e2dcc5828acf1536297c5af915b16320ed4a47527f812a4ffa550c33d154249aa8adc3910656456a77fd27f06a938ee7be893118ee38ec5b9802316aa38541318b2a9c773854595816b16320ed442c8837291d38565b897b1160a38ec58c89b9136e385443d8b2b16e60ccc1c892b50cda19c40668b549c772dc4bd883491c7621ecb88832b16e238ec43d8b731dfe2d5433897b1160a0e7495acb7328423414783cdff178d3bfe07d91cb22ea12c4a2f4e3b96e25ec4582839d06920454417913516be5bac19582370d4a081c9f88eff09262d547838e3b0b662d2475185d7138204a46208ce69e0f0cac11b8d0f27e2124c5b882070d4a0e7426c8721259e2d2424f8f0702d241b406e8f97174a24ac614945f109e320c26185552a025392783cacf14be22dc86b88af183e01347834d0f873a29b468792b4a59f483420f8bc11e16213a906c8530cc23e5a8f4c4251fa145d60908657220e03c41f0515b840e3e7a6ccc32b040e3662882c40d0656325a484c40d0656242264bcc9706993e7e8ce840d1f3d42ae6a1903b00353fce0638ff2a1172cec5678a9b14be09241a4802316aa18ec7af8a15142e286c49489d1114e422c5b390ab070e0edc57794330bda072c2068f0f1316034406c80d3169252c42388d5d087610e418b91911102246c5af890f14c2080460a8730a1573ce459d508b96761c54418802316aa3d7c50a8a1b114e24a431d87151536297c1248387076e2bbc2f681cb081a0cac5a494b108e20d3490d8ef508720aec18b8b5f123e3edc10090df222541c64ab895f121e22fc4468065182a19cc2dd91b8a0c320c40908023105e1c0c44250278f3a1c6a707d4370ba21754a6e84b10fb1304e3cb97eb1f791e7607d81210f3a409c38a804300460484ac28c130ba218d441d8a15142e283c6fd8eb518aa41845b68b731c1e2d02830d5851dce4264817cda91b7e23ca813c12100463fca609c1212b0a41ac6095017887a10347ae4ff3910a20aa609cb630242008c5bc85bf0bfe) (ReplayFast.packedGroup 6 0x17b457197b113720ed47dc80fb164e2c9435285b30c6e384c43d8b2f1a7a127c24c8b25164e2be44dc8b2b148e2adc5418e1310f62cbc80590c326ca285450b8a0f12723ad44a98c99234658f4b9b861903fe1ed43db851312e60194007813d1139384ea9b8b309bdb19c4a418b309bcb1a1c34493e69b6f465cbb74dab8ed6102410492349af7442473547fd9b6e1b34365820128f905d618a8d5502ea1ff445f8f4f19b93466937933c8d6b1ad43974cb98666224c44788c3088642a265ac5d522ce039a634c87b10e5309e2d08b70975f4364bc0406380c63cba5c8c3891721174e35285d2861f20dc1874041804601025d0c6a529112e4e0148bae95df0d2481a4ad58d4a38d2562c02323a928462df943e93d327a45bb4a0b873a2e82157c389055d08660dc82189347409c00948358d5a4ada0b1c33f106903b6076900682a7054c803415982b2401a071c0e3200d039e07390068197032c80340c5818a401a057c0af200d007e00f8162803b00740b14113803a044a049cb2301f2024a4cac3a925311e1e57f864115f9156e1a3878516ea156cad4473f958a13c2371cb790b875bdc0ca885e8ab701bc93787870f0a1df43a986b7150a12d425785c3104601040af84d715ba156a2e1cb3f16e25bdc22a85659cba36222adc55b0d0e528a2adc06f0f0e1adc9eb8d1903ea1d42297cb5b169e190429744b9982e217a1a3c2bb000a1c2c3c28a75068e45ea22ad0951bd90d1e3c2806f05763be4002870b14ea062c3be8753068e2eac26c8455280e5d1c124908b196a285c50d8eb5114e17b453b95530a5e0cac508911301ae3edc6ae83130d3e1fca22ac0050e1629d43a9806f03160aec5d581f116863d7c50d88a71346057c59143478e1629d4442975917550aee002870b031601bc3c3877d0d6e0a8c53a8fbd095e408c7f9882324f60102151c70b1de906c60728aee800f450c57f40058f0a00140c5877d0ea6001c0d894211e4e06541518b9b142e3ad42ad42a38f0a00143a9877d031610f40d8d223245a32545c98ad5081a04046348f5c832b10f45bc410d81624ee2003c77d0f0a062c0028753000e36ac086415fad2e3332086c18b0d6e1c2485886ed03d6208a003d7112de61cfc0af4005897215943be818b10620ee407287852ce2591c884875300de1b8c77c8c27070e0b3c35b880b192e07ec3768a0f12a624ec50b8eb5025e035c06884290cc649bc0ca85c3000a1ea4884875300de309c50d88a70bd226542548a191152202c09780d10f0e1adc04c85290ea2208c15182fb00820d1c43c84eb021a19b409881c10d421fa423840059016442464b8753025e034401480e502d21c84799963d214a1fbc2cf85990d260aec448889b117623a448b819505b6480454c8cb9034605345ca8615000a001c48a419597e2282c43c845524ee06c40ca4a0b8faa46322b2c4b90f0a01bc371818b0efa1d4c3848ef92ce20b3cb239109184e286c4538bab01ca17a44ca44b98f0a01bc371818b24de05a43be87530d6e12e441183290e123be45d580e52b26159465a8a15142e286c49489331d6a229c64a971725222f3418a8cdd0d3e282a65ad2f11ebe2c4a25cc6b71046062c37186b706865a5c8588485095212e4564d02b0bbd12e603787870d6e02643eb8ac9097242c4bc5848725c5315e5f897bf002d303e0e58af2970f285412a8dd08dc71b8c5c1c7091de91b8e037926f0f0e1adc4118a85204612bc0659007008207d49eb8add0ea10d06078813083175e7c666833f0682401c937818b01ea2e0a0c5cb87015601541da926f01de20c409c818b0dc52e1e3c2806f1df2333419e877d0ea63f3c51b82cf1f9e2e1c6078b2f15e6249c2199672981f0c5496c95ae970f2e1c57c4be5886631d25c3cb0915fe28f62198c7515bd28de5b88b2b15de10cc63a8b54932b28dc5904835843607e23eecb4d16862c8c63a8ae68daf37947ed90068acb303c57e45178ce22bfa0afc9271bfe43ba037d26f004615940af806f27225b6a187d2a72be1057e2b2877d02be1e2493787530dae1f7435b8823061e4c8428b8f808fbb008c5b78b77165a1ecc5cf8a21144a31dc75a8d7b16963bbc25a8d891679145e2548be4861f1adc1878de50a2d1b5e3c28b752b521e140af8b2f00462de43be8b710aca49bc3a98eef096a2cfc2d096f71cbd159601187850efa057c3c4926f0aca1b5cb5e91b32b521d4c39fc7b3221220f47998a0f18aa1a4c42e46d7a86e5e0c8b6456580461df40af856516e62dbc5958b1900de05ac3858ff28acb008c3c2815f24de1b5cbc185648daf1e2436b943722d6475a36bc0230f0a057c2b2c0fb16962dd45bb8b2d16361ecc3248c568a2f5aec803415582aa401a28ac5650dfd0c3e29384af061d057e0af851701f5057e3be815f0cda1d4c36b85170a2a2dbc5a58d7b141e31540118e1716ed14563be851502be19b436b85170bd6008c3a98b4916222d3c206883d1c32283a28bd26f02ae1e2428b46d78f0a49bc0ab878916ea17ac5a68517a86e18c4293873f2d2e0fc4a798c8682bf49bc0ab815f23b2064c316415fa4de055c63296970f121e14b14815f200e019c0c892588a2b49bc0ab87890a2a1cfc319926f02ae1e1c9a3833d151a3e6c63f80168a2b1adc51e924082bf58a42928633030e057c03c8515200d)) (q (ReplayFast.packedGroup 6 0x253454b8acb0f8e34ec4a85007944635d607d802309b23f3407b883700463d9c21e8dfb126641aca938e5d046e35d46e3838281ef1c44bf5879701ed3eee26884a724293e3e1ba897a9f0f19147c74f1d8656320478e4f79a072283a7a9c31708dd3cbe3b8876316b91f86340867d002d15fe407857f0fc13bbe41b8e5d1cd514864128521076e3bba290d527046e1482779d4831ecd148641b921f158e295c5498b5d1e5e335c7798387076e0ed4ad395271c2e4d3c55c834f2b0227c40fe80d11ece008c775956321be14842eb85d502d24582797c837243e3bcc4e0893120d63f341db83b52a42385c3d49057262621fca6d4f1f8e461852779c837243e3bbe7e68837105e20c443f87112b023d9a770c3351de53b1e7638b5d0ee622d2763c7650eba1e8a74acb470eba2d1273bcb390eba2cda72ece5d07222c2272ec3912a4d385e7a98b149c272bb43ae8aea9bdb37b40da801c9bdb5acc0da801e912b02dc8da409b912a1f1404d4de5871e0cac9634ce3887a3b82629c67b273530e63528cd318ee25ec64c834b10792fee20690f494f307ec64b432781a24642102cfe101d904f61028b2301f62c9431b8205164604f4ad741a5978e206c703413d827a30e43f18c5315f20c5453c81a507221c2410280fb164a19c434a89b716622c3474a8b2f2bf24424a5a413d94f2069461c87e318a62be41c88709040a2c8c07d8b250b6626dc09e880b17f62cbc8848327192e4abc35181fb165200143754c39834a29e4384820501f62c945918b2b074637b459786411872520c59889b7178530e610295b094f3081478f46838e1233ba25cc4b50aae16b467786f100ee542a102c4b9034a29e434182051f7212d4384933b1e891a0e25c8af914f22cac586868316622b8e3d98eee8d0712e457c8b0d071629e45958237034a008c5928ae310f62cbc88483150c763134a218a151436034449988a723224ee4341847100aa040496a4ae395c6069489a8b2114f212e461c80051ca6500c26b85df0bca379434489470fae5aba61ccaf916562ca435687ab26cd2b8e96681a494f306943818de909722be453c8b0d07223f2c59881a50e0608dc5718fb9096a4cec93384fd1652130c7c38cc095c712e453c8205161929e61d18b2f09722be411b8b31148e2adc5418fcb172112e60d2870b018e2cbc25c8b2b1bd2046459844b994f20ecc58680c7165e44240d283b715c612e40118b250c76510c0689191216d12e65988fcb0f6612e253ccf790349073635c80ec834b07340d28e77039a06940118b2718a62b8c53c887b1cba2c3465190b694f307340d2802318722c9c0638e5d105e0ecc58641cd95f206940118b25164e07341d1887f165e18ec53c89b912122c3253cc1a514f207323a1d0230bad07360d28c39039a1c6c415887b165e440c102d04b2eb507365958b27034a008c61c820515c6338c41789b9070e3eec58695d90e863974483920d19ae0732671c20515c62c9c0d28023187221ec5978e5d22060ed470b420596562c9c57c81a500462c9408a83a919c621ec59790c3201608dc1024ce398720694595882f1f762be41d48115164e008c59283b9046e329c59790c3201608166718a17040a03a47094ca7a41a3b1c9944a79a9065d6a0d2cca707462cbc5988c390232069457c411987461e5c08c41a5834a2c945988671046e2cc45938a79020217942618ce717ba28946824a79846e2cc47e58d05072256d20d2cc39164e329c5988f2f15f208dc803870f282a19b433e868127ce38745948a792da20694a1b500790620e1c7e58f8719ce130c2ef85e50cda04047dfd5b51a093e1e4e48bdd1dda2894799c38321c23412797c3a3165e2cc47978119afd65d1c08c4ca798722cc4aac8b2f16561ecc0638ca6987356c407d8c3916622c8c59285b3164e1a943388f33288a2be458695cb136e17a4595870f164130e607d8b2516463e1c59786411e3e136459386a5156e2a0c7df9007105e21fc595900b288234f450a8a17143612646fd8eb5114e328c57c963d062a1edc3da8391046e355461c8ce69f7f3e1c78f8b23164e3efc803c0fb161a520c72e4fbf876a56ba7ddcb290f562c9c3aa8ad515f13e1e78f8f87161a0e8c5fd95b09f0f2c8c43d89b92b5d3cce1db93a118a73ccc7978b25165e18ec7c38a1518a53e1e7978b2f127239cc593900b1cba2c34bd88ecf1642124c2f48b7f1645314eafc883b18a6510411087530d6e1c2c3754f33af62031c78f4f2f876e008c07d8ef113e65e0c1db812122ea195c8e591072da22e941eb842700860b44bbd8281009e4662778d35d01f53bbe1ce832b087a48625fdcb2b069203ec74a8b312f622be41ce880b17f53a565918b250b660d2443d90190ea654745938fbb15f21a946cc4e5d96561b0c597900b081a2e747689655142a285c50d8af9127224a46fd8eb5114e3974bd89653081a0d245238ab715062b8c1cf8fb32436202c21d8f8717421ff45ca4e5d8d862cbc8058b2b173a285449c8ecf09262c847788b23165e2c9431d8e949c77195ca834e358aea0b8c45f4e19a6420dba70bc82f10622c345958b2719462be411b83912b962cc443d8b2f2016338c56a82050f6e384c8db84f516fd384e0118b2507220c545238a8315c6430c50b8a1b1d6a229c66e923b28fd04f65958b0d0b7e) (q (ReplayFast.packedGroup 6 0xfdc58b40c3a152268c3d4887b1f9a04f406180e5253a26e475883f72285030e688906b2152268c3d48c691c4621ec7e6813d0d0e10c4a9a8121225a1c54028882f0772484c8a594810aae521c42980c305aa33b45828f7d046e24d45ee8ce7098613e42f28fd52576044c0654ced8f562c0c6768aeca2973f3c07c8df307ea450c5828b550b6614828a1c7ab2e9944b64d1871b018e2eaa894d103167543be0c480e7026143862f480f89a232d743d58b5e9347438485b90ef2206268c3859587004601543d58ffd0bee2bb46b38b171a2244a26b3cb03062a350c206839d142e286c75a88a708e207240e28d669a230ed468892daa25317a45a349a3a1c243bc4d1906b220642dc2fb87ab16ba2bb47fe93b71a7a03e424985d716fe0344a218eb0a2071eac59c50efa1c206c42fb8b3aa1c31c2438a8ee720d642dcac290e116be03945b38b73160a01443df87bd00462d5411b863b03622b3c54d84d91076072c50a8a19127237ec45486cb19ce124c2618475099a13e44b3858f113a19cc35050e18e12561485b8ee70f562db438a8b030e122d740118b532186285450b8eb51bf609547fe906b1a7a124c11b86fd09860e4466e831504b2163ca8050b796e21eac5b550a9ab0e2dca845d035273e10c464f962897a32f44546862d0c62160c00b4bd182ba2f4282bd1ad18e1321e8158223190e175c1b584af264140ae1b6902b06e133ce070800919e512e625a87090a0213f42bd84b8a06b53fc9cf851f0f02195431880712a453a161fa8e84a05720849439320a04f409c803cf0b0846401a813d02718f603d421285d90dce12bc70c5027a04e17420e6c6bb0399409e25b956ea00f19847858c7b0446401c1b788212642402e25786eea00f3c2c111866118f6173c80347998f360cf43cc8f0b0cae211c11194f706de401e37791f903991e6619e93bf18f61e6407a955f2966208a044c0770f3202227e6c87110e611445f84fbfab6a4e62797cbdf178d2f3e42c8bce9de717b40d847879de658d43c38f2e9de71f8c5a38ef31606282c1ce840d16a643d450d88a72506067450a89291da2283c2d98a971596296c0e4832b28862ae45368ddf01ae07f43578fbe9acf2c0c18a8b391ace361c3da87b70eda1dbc45a4fbf881a5e144478dbf2f753cbe3ab86ad2c6a5574bd24ef38f0e19045aa963516a53bbe9fb94f90976175a763d7871d2b12745104e779fb61b62478cb7916ca23c45ad86a50c8234f2522ca451c213956195843d23062e6a70bc19524452fbe57b8c95046e2fba709c933178d36fe3db962e9a372c2435293c0937f0c0cb3f49198ece4a9a3aec9bf2e6d1a36a78914a81b72ba406d8b428a4308dc686449d99a631dc365883b0926489a128c83708ba487c3468f6704a2384c290875d15962a5c68d8fcd087a127470b915b2015127641b845d243e0944709849d1cee3f3438789b68d1b20dc22e921f093a39dca418fcc84a3127473b8fcd106e117490f8ef3106e117490f849d1cee10f41c981cb1b7e385c6519527046e094434682c50822246494b8a23126637ec1c18dc71981246668d8f2f1caa22444c0849d1f9a1f8c54b8b5d12321f1c3e28951116a168c5138677230d1a3668d8f2f1b362a5c565830b16b9094641c868d04a211aa6dfc393087a10341958c171b7e3a3e3468d0488bb17e422e8e129cab3cbc03d807d00fe3b1a22ec45d0bd63a526b6c471060e204a22ec8371d1e35b44ff8c771caa3d9c0118eeb093a39dc31d8d431dde117470b83f5067a3c749ac8b7f151a15640c386689d1f20dc72a8f6700463bac24e8e771f9a1c4c31d85f90bd6384c74a8fbb1e3a39641d88e8f1c2d396618e8095009e09fc11f89471cb13c765f893cd231939761d892da9cab26d44fe8c5526ea27fc63b8f2f1aa63e2c9c78ec69aeb10443278e6a9adb39744134bd989a24d2a24ec837093a17d490f4bad97b2177a3fac55926c1127626c8fcd106e35d4775849d1c260e4c5d68e17081a0cac6b685b31d2a39543fa8dbf10fe3d9a6b6ce1706561034709906b1e3a255474a8a15182739546a14bad906e127470983931aea3bac26c8fcd2fd6549c6098e551ada20745d684111b7e3d9c614813d18c610cc0a291289b7f10f48c1883e9adb136441b849d18263954a9382371c260e4c8358fcd1f7e36fc20881c71ada30a47b3843d1e933d2441f4e558c6a0c8e2ea85d11caa408c19185de975b12747099527009220dc1c98d751dd63f3440e85b90b762eb47b38c2917ca04f25d6d527046e3cbcac0928b0eba24d454b8acb19062eb412b4fbf906e549c11b849d1c260e4c6ba8eeb20d63cbc7e68dbf16ba1dcc6b68c291ece3a9c21e87c70f8a22d433d81051f7d35b609e82291ad936fea9388371aea3bac8358d1b1f9a1d745498ac72b023d9c614813d239a318c1fe8333268224cc6df9090985321fc931866718ad304e24e90071c25127626c8fcd093a385cbf5904b0bd23a5224ec52109b241ac7e69027092612743648e951572304c2eb892b2a4e03446418c2909be364a813c40d0a4241ac7e69179040e402e3cb9526a00f17c474a4d7581f6402c2e894370562401c41b80231ece346c797843d1aea341494b885f142a2a5c56587c72861402e3a9883700463d9c8038d531a363cbc0218831070e10f46ba929710be) (ReplayFast.packedGroup 6 0x321e2aa84f8988f446c50a49db8c6a1954b0487a915390c462ea85d101e22e948f3426181e6321a0f7c0551fd647045a79303163e2c2c1888b7907462dcc00683150e42137c5b2979903de276c13044df846e0e2c1038da722910c4602a8feb23822d3c9818b1f16162d041888b65040e1a9426f431180aa3fac8e08b4f26062c2c11b8b1f07160c4431a8c470ba217547a5c12920450c4619594431a86034450a85d712660c4278fc1fb2209098635b878507460982777ce7d163d3a962ef85e5037a3bba709cda71381137e2068da722f2241c4e08d9309be3992708c0e70ba935161da85dc9a4b0e44238452f96f2003435b80050d061bac07d81fb2de614bc7438b1e8b0b1d2c3a785850a51319e3848de918ce26dc58f4c678e1237a41d18389081a319c9339081096a07ec9988c9698cf10341d18b6d182a4cc441f8a150d5a255260acc150c6a45aa60ac3272885300e708813c934710f4633936c926f0cac61d40c9873a10f41958006801b003409080c8801b2db45b98b79001a285c75a89371b8a2d0249bc93716161c547f98937281e2c2a2b4c569161624de0068a151bf62db4ae28b728ad35e7c1d9800d142a24e45b68b7301862d943ce875516b63ce45a090e5169e031c4a08b788193032449b43119ef6408a006c569126e268c0068d671fd500365b68b730ad224dc5bc8757169e2b6c53580c316ca430c6a28b5b0c6a193c326879d161617442498fef1366334c60189e31812302c18897070fda140c45d80650b32245c4b98511001a30541e096d093472db45b98569126e2de43ab8b4f0186268c5858d25168236244f289391c262d946a28ea50c6a4d6458f4e1381862dcc2b4893716f22db43ab89a31616384c1da8a65163d384e2b48b6d16e624dc5bc90611ee62d6a692c569126e34946b3c885226934964d18569169e2db449b8b7916ca351431a93592a31268e2b4893716f22d3c5b983b713463ee45b2879d21862d6a4d1cb6d0d5a2dcc3ab8b411b8a278c24e8e7316c924de5a789371346031c58549a396da030c3568b731a4a268c0968b651a4f1d5456a412d8e1212d4418812d0bad268e1248b732606268a692d367168124de57a8fe9169e030c5b98b6d018e2c2c028893713472c7c25c923e926f2dcc048945c8ad32db42b48937019347042df8c6f284e03240488f4a926f2dcc7608b788ad32db45b98ec10ad11fd61fa90a28ad3008c0908b788aaf1b64067448981da0daa1c6c4c31a4d08a62ea87f50bad030e1c69587045242dc0618ed8845312241c687ab018608a441883b72b8d12261c687ab2b0e008c49b80c309123ac42ab8aed0ad220c41db8b031ace3b447094569871a561c011893709123ac43d5855715da1e1c87097b1167112261c687ab018612244db8aec89130cf43d4838d2b0e1eac06181150bee2ce42b48ca3106201445eb88232a261224a1a84d327ea005a114c38d0f562bb42fb8b391a4a08a47588ca32a1908a61c687ab15da04f4ac3802316a60e7c1148c748ad317b407c448981861224418838d00461ea47e6887b216e24dc2b489a316060e3406189b71d621e1c4848e13a8860c9c68849a381860e343d48fcd10f642dc0118937091220c42b4868717ae014457690290aae12342f680f9286a268ca5d86c08ad329d41d9855715d9122634387a91f9a21b41c6802310f642dc49b8bd7018615a471088310bca1224a1a8eb10f56359c53a95cc926f1eac7fe48419a864db47fe44899042008c1f694bb1bda5acc2448a848ad343848944557962e350c1cf8a19143622a445387a9081a072ca58847108621fa443c866d0d410e360618ee716e6155c3d48ed916e22c640118b550c7606c40728acf15360cac1c69433081a072c6a18c971e92285450c8a1b086220c449988a9114e21e41dc8d5d0cda092480082e1023615a491c891a8aaf030c7738b730f522d9c76c8b7100462d5431d81b10aae2cac5eb8841086221e43368687126e269c63b89791a8a2d7c4d18b49107616cc78f49a3867a20c44119435134524de19e81b1200217b42fb858f10622d2459d8bd9104650d4a5d89a30d8121060d88ee716e6008c5aa80c316ce3b645b8863b0aae2cac19e839303962b3c52f8a9b1082207419b8e130ec61d94ac287231e920fd420897f111662c143de87bf046e22fc0828673070618544bb89369c27072c31d883b1436229c235846f081e10441718e130cde14349ad4e138c7620ec50c88a9141e254c709867326b6142c2fb88911e05384e45c888111d2052c30e484183623b9c5b9802316aa030c5b38ed916e218ec2ab8b2b067a0e4c0e5884108d60fd485485b310462d2441889a307665614582883b1c262852854c0c31dce2dcc0d881cb16ce3b645b88393108211bc171846b0822103c0118b550c762b3c52f8a9b215219bc33988bf11661d8c3569112a15306c47738b7300462d540618b671db22dc431d855716560cf441186a312aa444c4cf8f1e99db16cc4f849a3839a175c36f836e908306c45b38ee716e6030c76c8b7100462d5431d855716560cf41c9894d129624cc63b8d4516be31341fa97f1178e2c122abc33308660ff4787894b18ee24f4b028840822744f46d140c39dce268c3d490a918d210c443d8fcd027a030c09587092252044c2fb81b0822733b43d591431372))))) (q (q (q (ReplayFast.packedGroup 6 0x364a719c023001a03dc07d86570caa00144428ff32eb23a944f991f107663ef207bc0fb004619641d18b79000a18d407b85bd070e0edc1d98af5163e072c206866b1c663f2c7a44e33881a18d4b4b8d7308623d226b9d4370ff65d4c92a466b894e4e9c2eb45bd80464e8400240f78046003407b80048983548c1f8400d804609c40068e3b16f109c601180131f560012006c0230b7a1aec35b8271000a4e4407d800d0f3e50dc32a8e73043e0c7c78a84b500a609ec1238099060216ac552427180463bfc5bb882713fe008c13894371c6509c663b8635106e008c2de883f07ea35cc410807700e619ac260822304e21bc22dec5bd00463e4c7f480fb001a50dc037821f2f9d3fa601180329f27008c00280328b7b008c2de8b771fd22c7cbeb8f928b7b008c00285bd01f53fa60118eff0c6a10347f480fb1cd62dda7f4c0230cb216f4608800503f64bec5bb45bda86e19642de4fb1ad2e0fc277fc0231dfe3eb61c48b1e9f571c2c0094f93a86e46ca7b2c00516160e945bb4eff80460e545bb979f000938ee01186571c672d3c07d91009a53207430c4c8796fe17442eb8a8500a203b403c84d1190d323e4a380ce98a311dc2894bf598a21fca019cb7300665a845a08b7916ee17e42f58af5169e2fd45b28d29094e323c99093590c6a39b41c38aa1285d34a65bf8c8f963e575ca674bf5896a45ac5bf8635163e575c5fa485788ee128a019cb77218200cc4438b771a522d948d984b5200e17640e680f518f6323c42b4d298066221c5bb9101169e329c6948bc9140a55842fc94c715e934a65a786c316ee56f424985f916fe2bd2317d0a709410b36266856b0ae21852019c2cd1662221c5bb8b1f2bc6575ca9983f722022d3c41389ff19a6335c6a6834f006603449068eb91bc62d94afb862f257e38ec2498fac8c5f2ddc41389ff19ae0fdc1a780d116ee17e42ea85d715ea18bc785866100ce013c1658d4b128e0d5a445c5d50bae18bc25d403396da0b344438b1f2bc62ddcaeb953322022d3c59883f716e600cc5b293171c664592019c2490d8653645ad8b6d07ee29ac55395871bea51a44ff8a050b7616e466b8eb517ba1694aa3803311152f6e480820c92071e1461e8903005e213c958870d1a510b3644382cd16da4b3ca9442cd910e2ddc1668b650f3646ca274c82106522f6a166c72116e61b0c77f8b1f067a1074909885110a6157403c82d525660b349a4897126a60fc41c384e90862209c6168a091eca0ec445390ac9dff0cac77f4f6587ea17ac7b28b4e9dff0e8441389ff19ae27f435383c115b629ac5538ddf1dfe02dc2dd85b7069e2d6c5a783f51ecb195c4294eff87424c5c353882713fa377c23c8a051d6a27fc4e68cd70eaa28bc10082091132003c48b895f1dfe3d948368f7b8bea128277fd1ab0a6e3bfa7b2c6a7117622dc48b889308ee2b0477fc7310f620a3a777d731109d0d8645b88af06c138e683f883f16f136660c9818f20b6149c0674d9381ce175a6adceef1661352e01086bf0b09340632b885499df0b4c0c7807894571adcbe78a2b0046208c0f58419220e175c667c885008620aa637d5230c625c645e847cf8f9e1d2c14c94ec98cf07bc44289b9146a311e2f689f6986708d43e3843f199d3056887893709b642522b4c5b30ad124de3388b548ad32c245b88b1d29fa2daa297c70904bb0d1c35b825c8a2f13ac09841ef83de359a12ec6eb0dd2284c25984a90b0907be384800503de03ec12e852f179e15a428b955d126e2c0a2b4cae301c914be1dc8fb884bb1adcbbd878514261ba49c0874e83df1c2404881ef1c7204820f7c09101561c2403581ef0d46001477380511a2e288c6fd8c332a2507bebab870901560144268951280d71adcbbd8785249e1ba498284b3095202640468584800b07bc035825d001a0d8c5a780050156438a002c25d03de01ac384800d0a5e1adc00286eb0dd212a42598363234e03eca53452f80d607bc384825d0a5d0016035825d000a00321b1c6b70e12359c3c28cee84bb07bc035870904ba2c7c1b184b51f72352c99d879f0a023c542d48faa86c701ac12e8b1f03de1c244db966284bb0e8c5bc806b03de103412e93311a8628547b28af506563ec4633425d874630545bc406b83de0d8c58f806b07461c3c5bc840d16ca1a945858207157245e4495849319062f746c98e65008e130c27e406b80d62d945858363163e2dcc18a84de80d72c2c1b18b1f07162c2c5b28363163e2d3c07d8c6f04ba2de41d18b730d4a081c6f0832b046e01ac6cc890504a627043f38e0684bb03ec12e8b4f15b629ac55385689163311c8614569840e0e742068d4324a6325c50a877306620cbc4948eff264d0e36b4b882286c72d940f78b0b0d4a0d8c19e9385046e24d46418bdd0dfa381c2b984c307224c8423984d92aaa179426681bd12ce34bc4588115076a013488b8dd116e50d8e5b286a503de2c2c11b83911a022bd41b193851ab63f2c4998b79129a0e8ca3d8b7286c73dec0f78b650d4a2c2c11b83911a0201440488b79291e2e241288569093a18d483f89c10baa1bf41b1838c971350d42ee456996f22d94352856904a25694387849d092627045c484fc9ef707bc5b286a5161608dc1c896631a030ed44dc8d01291e39ec0488c6f1a1a04f2680c3b501f63e4c0798d0124d5) (ReplayFast.packedGroup 6 0x2b4015889f127a31dc201832d189a34fc41f82c30a8e226c5ce88e912f6068c0bd800903aa496a009c605002601b45bb8cd718ee100c1a4883f2bae3e120d1cc77080620fc056893d153255440ea860902f5004e63b8d3f080620fc2a380ad058600ac009889f127a0cb421b8a992aa207540b888bb13ae068c4bd8609187e05ea0d1c2c30d8a1c9c3ba417b815a31dc69f82c3080620fc2a3889f005622ec48b88b711fe226c474893d065a08346b7971d017e053404081a31885048e14c8016815b0cb4091889f002631dc201883f1a7e151c66b8353005202b4361817b14e6335c2018e2b071e31dc036832d127a466c302844716ed048e66b832d08060d4c63b883f02f618d469f80d11c5601b444f893d0b8a02dc13882b923360f4c0d18609029a239c469812284e302dc2e2817b0c6a151c068802911362354091c0e1074e45c2056ccd7065a100c1a98c77107e05ec0148e2b015a171405b827102460382138cc77080620fc69f85470c0a227c49e832d119e2354471889b1d7e0ae48cd8b6507a6112c304814c815b335c196840306a631dc41f817b1a7e151c0148e2b00da227c4bd80ad074e034c54f8b6114c25bba056c32d12f631dc69f82510e42335c2018353107e05ec2a380290026181444f893d04e22a4c5b293190572466c1e980b30d621abc44b889911d2235448b80ad21ea0382138cc77080620fc0bd8d3f0a8e00a444f893d065a3afc347889b117623a446a891719e65c7432087b88027227c49e8cd718ee100c1968d3f107e3e0c8e9854704e216fc0098645089238ac1a98029113622ec46a8917024633ca224c013127a31dc20186051f06474c41f8d3f0a8e227c322802b1176245c5ed8609120209c431a8cd7065a25ec23d8249187e3d9488840138c0a0d24009824903c9004e009844918ee34fc3b38403107e474c7c1893d1ab5004e1e08c7700da34fc3a98767080620fc31a82710b7e335c1968b5716c2004c4ed917084e331dc44f806d172e298c3028b4b117a243c4718bb516ee09c4201883f1a7e24f466b832d187e21bc1a985c501ae1ee44bd80ad079d2e5e1388c770c0a34fc3b391d308063e0c41f893d08922e5c5a78c3f1ab721bc0b896d517b60754497891290df00ac63b8d3f0ece100c41f854723a63e0c44f893d065a226c45d8b9d11d2240448b897b041a2f6c05f886e972f11240158c771a7e1d9c201883f0a8e474c7c1889f127a335c1968bb5117a22ec471890f12022f6c3dc834f074a0834004886f83aa5c923dccc77176a100c41f8d3f127a0cb42e280d712f605340d187b8889331dc2018605107e34fc2a391d31f06227c49e8cd7065a38ac1a983a7005205ec44d88bb116e23a446a891719e6171406b897b0f7202b45539268815b112422580ad10dd1ee654c95510f7202b2138cc77080601b4302883f1a7e151c8e98f83113e24f466b832d0bfe43d43228f3d169e293c545889b117622dc46a8917187e09c47158353074e33ca138cc77080620fc3228d3f0a8e227c49e832d04e22e5a621d20115312f6e201832d079e5b541739200972f2e744bd4a7393e24c62519cb450c822d42460ca9f14c62e5a400c6b70f961d2a302c02300da335c63b8403106e0cb441f86351df240b41c7911084e3182486f81d52da901b6036827118ee34fc1288a33127a1814201883f0c6a29cc400876711822d425cec2c3295211ea539c87f29061f2c439843115320a0c05385d080db28cc0368c77080620dc71c4605946631dc41b8604946701b40068cd708060cb407d912f0ba920064608b5484e3335c63b8403106e0cb41388831070e20fc1a7863501a2175407d8ef884e301b466b8c7708060cb413890dd107e20dc81d8ef88f7302040a646059df239f2036c93d18ee0cb421b8d432aa21ee4036860501f61a945198b428c0b1ee466b8a7310b20d241e086051001218e41885d5070e3daa302c60507820462036cc7700d91ee663b8b9b065a24f421b919b1a86151c44f955102e2335c1c48c43117630ac54c890103aa30fc106460598ee350c49e84372aa205c45cd854715320cb48cd889f19ae100c5ed8029016622ec45b88b31202245c46988e31ab61ee45ce86051c560e7c07093cb0b8a053404080ad12f518160ea860504191ee65a48d41036118166a18171086e0d241e082492d964db483e9201129202043dc8c55029a18144314d5b98ee2e6c6a18547127a10dcaa88171065a466c44f840319ae2a6481d8bdb869e0d4c1ce839f005607540d888bb173a2f6a44fc89f157e028463b8d430c6a175406882ae94df244cb8e4a338c1225ea518d49f0975276e068835303f65f3c37886b72ea1227e63b8e7d0b7e1904561889f01f62b4a44fccd708060cb44ed85c5113d276e19684030c82335c4ed80d7113d276e196897b18ee34fc03e807b00ae24f44ed88e71226053405696d493b70cb44bd8a6f146649a223dc6c523fd11e623c847a9157191473540f7915622b447188910a76151496085cc819b18d4725400d801a008c00280f70f3a03ec719865716e62d945bc87671ab624e476784931bf61a94a1b8a311b261afc7f997b1209e2d0406685a10c42276a6adc023001a2d9407b8b73000a03ec719935d0cae2de43b394370f3a18d44f28a151ab60a7cbd8904f168236243d495c1014e)) (q (ReplayFast.packedGroup 6 0x5bc98c414fa7b6029635d86b91b25028e19a97ee814343cc5a1409f8f760e1423e853e80ff114c1f68f551fb6056203ec2a7053e05640a7851d00f101ee5aa83a316ad016e9eb8a9c80b325cc289405781422b4c04f8aaf00ae0edc555805915ae031c83b4059813e2abc0508ad300ae0ecc559832b076e2aac1c3840d0b7a25344a5892918ee0d3c6a080d1157e3a042ea405781422b4c04f8aaf014601fc03e807b00b6015c02c80a51062031c79c870b0e222b5c4f98abb0f462b3c42c8767250a361c7988f5e814b2afc05285e9157502960508ad3013e3ce455740a189be08b41ca805900b601ec03e807f00ae209c5028bdd014222d46c28395104e27f45d380a5159e141c50488a715b6112c21884df072a5df41fa8f612df2091c1f5833d25ce10a2283c4df045a0e5460c8ab68143016402d807b00fa01fc02b80a10f460e5426f822d29c61ea4b7c80a5159e209c50488a713fa2e9c60c977d08962adc1fa843107d632fc19e877f08532acc2de8ad6814b0e5402c805b00f601f403f805701421e8c4138a051d6a028c05287f30ece141c56b40a189be0e540508acf08521b1456586b7104e281475a90a50f525be43a546c581422b3c26f822d014602943d58e9f176d10a63a980a1159e0e5405180a508511a3e3d5924c8143529404f8aaf0e0e02842198ab718e6027c55785f50bf22aec55584b51f76364a050c4df045a0e5404f8aaf01460284237894d12664c4c1be8ab3065208846e595688d0712d45424605a00e176425b84af24ca386226fc4df0bea2aea2c8c7552499137e4da859115b6027c55784df0e260e5405180a11412229c237977d086210cc1fa8ab70bd62afc30285f91556013c7dd8f1d1cb20c743e98305076227e2302cc73096a4f6c2eb88210d7203141f64591887a112a26fc4df15ae2b3c283c395014602942258827086210cc5028a09156e3ad445387f10fe65df43d487ab0ea60fd45658cbf053e5294785885489bf2b3c1ca88250146029441b88890896209c218843d140a2b6c75a972110e511ee0e686ec88970e544da8cab2d2511260a980788733082c367438f8eae3bea1b1c6bd1d0d027e1b18ad307320d8c56980a3013e209c5028c8325dd0d8e1b18abb071e17a455f438f86c62aec124838f209611221c7cab3071e2b5c1d18acf01462b8c26f847b15b62b1c482887b174e1e6c6318ab6889317dc5554363871e2b5c1b18adb10f6008c94283a3159e028c05080a508921ea40618c691c4619b42258abf0c6e279c3a98851211a01dc5f9874d07b24f82225c38f15ae0d8c56d84490f5231a421883a3018621ec051807f00fa01ec02d805700b244d49678ca7241a20bc3d18ab715660fd41c3832d2e7111261c78ad706c62b6c43d807b00fa016403f805700b60e8c56790a513ca37ec89a8e090f450d8e1c78ad707462b3c12488590f6642944f08c5508922b1c0f7917d06c6141c5614449871e2b5c1d18acf0f66429468e89e4871f1a3c12a85910c0a2acc2248acf106e09242258adb09b62b1c7dc838e88971814559883704920e3c42c92850c761a3c12a859108922b3c03d807d00b201fc02b805b014a3ee43d18767089658222c8c0a3013e0e1c977444b90b24a143028ab308922b3c41b82490f52030c34189a7135631dc75a90c3158e0e3c347825508923ee4384838708961642341c859250a18ec41b80a301420294350866d10f210c41c786830fe6278c4f68c77114e430c2378ac7070e3ee2341c7530ece2b1c35b80ab0d0641dc555438f957601541c7468f88922b3c05180a1014a25344d489e50fe21ea43d98adb250a18ec350866d10f210c41c8846e8c0b112456780a3014a18144f28a150fe21ecc68392848c0b095423d45bd881a5df22c8cacf014602943f987f10ea64554061447b8146027c1c592ee88930e44224977d2d260ff455b843d18522b6a225c1fb228911264a6825525f110a65fa8826874f5dec1d394eb0f0a1ba4927806b0a9a57cc785956e874f5f44404438f8bd217dc55f91b715550d1625385d6864b1adc422427181da17520d1c1a30c8a190c45d41a3907e20ec2088771117505ee1a386ea801b37845074005801a00140d18ff30e2a2d0406385f702f5068e0028b4f0346509c8e041a3801a2dcc00296631ce60edc07d8b4f1e7223c2006c00d000a1c446278830801b00143888a75001902b61db80f324d64d649ae85d71a624582006c1a3015a2c7c138800d2b1509c60028af506560e8c5bc840d073e072c0568b6d0fc609245358aa715b62d6c83f832504e238e47a48c9701b2286450d84390876229c2388d5d0bae0c5c44084931236247445f88910b221d8c47740ad800a0e8c5bc87110fc609245358aa7015a2d6c83f838f15ea068c13881cb163e034c1cf840d1a863d245078a1b1f9610e419588a7192e11c46ae8317068a246c48f820114c2437c6f0438f8f2e0012192c0d104e30e8c83f8b790346510c58f41a3afd60012056c005001a175406880ad16625b4428f852703462bd40e582af163e0ecc2de41a387464d74bc180e708523e6403c831f2ced02b600283a3015a05ee67c8af4815b00342ea800507260454068800d07462de4bf5904f163e46b4b14840d0c620c942938cd7071a252c75d8ef680db149cb4b4013869218140f280130492) (q (ReplayFast.packedGroup 6 0x341a52dc6b90d761b623c8c7910de1080e101841325f5133e53587bb14b50bde3f082f6812f025c0ae80950fc2133c8e24097812e093429386bd20ca50dc14f967b05ae271255ec25110751fee5bb94e316c9025e0ae80972d4a5a5c7889254812f025cb4b81bf037a1fec6799064812f5a5c04b8abd037e1fec0ae94dd0ba1341e84b8b6899e705741f692550a3e3d6c6cc807899c71edcbdb4cb98fae1f5475b4cab89be377a627d3ad019d310e3b28763113d308eb6489e297ef187c30d89ab0c7a22ca2e3c1c9038a171c44f4bf59b4e24c25edc97918ee3be46e4883b107e186430a876f0eda05bc23e856b00ca01625e6c89311752ed65e3886e975f102c6af468da11e1c2c3464b9d984a2e9c0d24015871229cc49980149733223444f4b979172227a519ca330ee9270e9e386ce8347288c40d89c28147136c5804037806e028a02bc0570345230602b88c0972b015c5ce4b9380ae4c6207bc05701ed0d8602b8360972300dc02b8ce2970f00dc02b8dbe95b700dc02b907095af00dc02b8cb89103015c01b88808ffb015c01b87fc95a7015c01b8e3482eb015c01b8174959f015c01b8db69597015c01b915a958f00dc02b8b909587015c01b8f9e956b00dc02b8ab48617015c01b830a957f00dc02b90aa8adb00dc02b856c80c7015c031448f80ae123a55dc0571e9d2ade02b803728f905e602b81789567015c01b9168955f00dc02b8f50955700dc02b8b92954f00dc02b927c803700dc02b801a8e5700dc02b872a94bb00dc02b8a5c9547015cb78459d806e015c2ce4a9f806e418a54ec057175d2a6e01b9052952f015c86b4951806e015c4a84015806e015c00a4a93806e015c6114a8f80ae00dcb954a8b80ae4de2543c03700ae3a42541c037253529fe01b80571e0529ee02b803728610cee02b80370675110e02b8037088529de01b805720b929ce02b80372339298601b8a6093f3015c8e449ed80ae00dca1649e780ae50f24a1c0571285276e01b8057209926ae01b90de935300dc98f490b806e455a478c03721d123be02b90f887ff00dc1ff48df806e015c8244899806e2262007c037001d225e01b8896911f00dc44748c380ae00dc84848bf806e015c8504893806e224a446c037111922f601b8057172922ee01b8057118522e602b8037117d227601b8057113922de01b80571171021e01b8057010d226e02b889a916b015c45d406580ae0192459c057116d224602b8890913f015c459486f806e3eda431c03700ae34e2422c057173120260f2813c8f733c2c65e47a380ae00dc5878b3f14962ad457d477580ae00dc58a934f14ae2c0452e8b62861f0c3c41d45bd96c22d2c35285b30b791c9e5b086a50b791b1668d8b628b7b2cb46618b068a0f107492b8df289bf0ccc596445d8e2613da216cb77165a2d841cbc6a5208d0d163a885830aa1097e22e8e4a83cf37b42f241338db2251c099403d80ae00dc49e8333173e3fb4223907525464b1c2ba9049010e02ec05c891712f63cac1ea82b722bd00ee99080f3068900de12f81e7007600f401b86a30d5a1a9454b8a93068e137c37f87a900722a9c3d98cdb153500e643988712ae62fc201bc037085a436201bc25f03ce29fc6e18a7f21b2272453d81e704be26e453b8eed121a00ec01b8039072e141a26fc9c91dda243412f81e7007600dc01c842d14fe36b453d84df0a0f0e041c18333027a374421e8a9b18522a9a26fc1e719fa097a216c9c91dda097c0f3882f070e2f3212fca9f072a097a0f3c1e7153e0e54216444b92163742216c1e7153e097e01d8039104e28144fe8bdd09bd079e0f3842d04be2a4c553803b007a339c4e48eed14e1079e2168aa704be2a4c01d803d14fe112c54d81e70f762a5c6738aa7007600e44e48bdd1dda289428393631505141e19e904f10461af42839399151d141e07d908b2a4603b432a8c01286d079e1d18aa30d4a00ec01e870113822f745128b9f10be217409e84310cda19c454780fb03ce40d454b444b885a2a9c12f8a930076136c3d98ce515462f740488a25173e2a0a216c25f152600ec01e802310f621fc5478aa3153640248614429977a0a9c216425f807600dc2148a7b04be29fc2258aa7004621ec43f8a8f15462a6c31d839d170e350a225c25f085229fc42c8a7b007600f41ce844b15361c0c0f2813d0a0e330454b8347216a420450986b70e9e121c0af450794f629fc1ce89c91dda2f32225c03b006e00f43d986ff17ee374212fc03b007a097c55183a310f6024454d8aa715061ecc7338b9e84bf10a453d803b006e00e412f8aa710fe2a6c2258a77075237444828c2509bf2e9ca0e90d8889710a40558a8700aa4c0c2f48a8a84bf112c54780fb26ba29dc26f825f1052585ca1b907b20c1137e01d8039007a20c41c3843d070624d44998bdd129a33048d08a971d2604f2225c03b007219c42258831070e10f47df444b807600f43818a9b0f6639a2214c4292f3e29fa214c12b154610a4553844b151603ec547864102562a8c01c8bb0889704ac551870b007220c41c38bcd06562ec4498840d0c6a335c43144298e1629d453b812b154600dc01c8023151e18ec0e5979f14fe350c1cf8a1511be17b409285f7151603448c88a868023088400886f0870b45cc10f8f0a848f015c31d8f5f107e185430c82c50a76) (ReplayFast.packedGroup 6 0xed45c4435981922d0c0d18ec520962ba2185c1a315fe02849108b50800f00140d18aff0722001a064c005104a0c2c03d81a315fe0324048813d07223aea064c005104a0c2c03d81a315fe0324589430b800a2d642df8ef901422d440d18aff14a610f455a839116261a943bb8c331d4e25f43dd87c506162d4c4a883f507fa10445118a21027a22cc4c98933004a17744698bc7289a2a9c08a80df103a17320d2c40b07fd068e0d281a316862cd4bd890f2834b3adc0d1c1a515d229d43888b5501422d440d1800509b60d620d1c1a515d229d43888b5501422d4435283b7274a4a740d1863510f62d643b386ed1b12490c4f246ed834a2ba453a871101424a7443d81a32f6218d43d480c30b0b17442ea90231bb22b34b814341915e22ea0d2c1a506822c4c1d985f727490d060d1863514a6031c2e885d516b2124c068834116aa21fc00d8004868302845a8876726de3b3a0d1c1a3253a2ba40d2d7591d89068e0d28b1303460e8c388887f16b200142068d431436229c53a8ae9087a3eca0d1c1a316860d041acc0c716b10d065aa80a116a21d9c0d28b1303462d0c529840d25e2285450b8a1b127224a46fd8eb5114e594c64c8ecf19c608042498341166a4e94bd8838715d24e2c90d8fb301b22adc21d8ba111790d065aa80a116a21d9c41b8dc51b1217dc5a987a915d217447da8db32dca153c3a486bf0d7a364a0d2c1a316860ecc6518b35018e20c42fb8ae926062dfc079935904de1564334819306e1068e2f68ae92f62439a050c1a501b6001443f81a316260d0459a870901560d6402880a1096a3d12050c341166a068c58980ab01410d660d18b130682328c59a434183462c4c75b82611df5068e0d280db000a21fc5aa835915d239cc57f831506560e2443d8b59081a0d240d18d43192e510c5058a1b03f6034421988a7027a11c40e094e710520d042c286ed0d6e1e1a2c2c0db000a069443d887f06920d645748b5916aa0e247398aff062a068ca2180d1141610cc09e840d1a86286c453847103820d045a185e9166a12a406d8005034a21ec43f834906b22ba45ac8b55071239cc57f83150346510c0688a0b086604f42068d431436229c23881c10682057c3c343419ce604b42eb925f18e6015425789470681068e2068ef90d3652d40d1435981b600140d2887b16b20cac5588b43071221fc5aa81a3142a24a49c580d123223b120d1c40d107e21045cd86350d6e1d4c2e885d522ce208c25b858503ea106206dc1a316aa1c0c1ac80db15fe2b8c5ac89b713e9068e5718859034a1f8c44240078f662bfc21e8237000e068c42f435981422b8c57480db15fe2d641ac89f593ea2c4a55fca1325c927d65298383887a08dc5634359834a2b8c42c88850e0610f4418838310424c841ac937a8707036c57f8237075227d44998dfb0706040466685e516a6130c66049f594464a5c6d640db9ce627d45a180db29d22cd24fac0db1ce6014c5718b59157e27d45894abf95d20e4c21e8a530656460c55f40db95c62d6452997b12f3e2c4c00d80d12322036a717d00722d5336e09583a31c1207ba0d2ce2f000a0694571c12b15c506960d28cdb16a936b66668b52834b38bc0028b591dee2ba41c9843d0f66217c51189331bf6069457f8dad1dc62c4a77bcf3f15fe38bc002843d14a608dc5718b59158e26e45894ae395fe0e44412807b07463aec571813d01222f3a5cec39328f62e744a44e2f8fee3bdc5a986ad16aa030c7178aff26ce44d459a4efb8bee2ba277bc3470d1a2d6435b8039226a394c3eb87cb166a315c5aa813d07fa17dc82a8ae91e7e2bfa762c5f716693aee1998447000d3ade2f48b428d1b3ae43464df79bee5a5a212c191084a0daa74fc145028e3a46145828711013a06146888c9cfb36dc5744e7b93ca27846fd8c55205d39a680e90229ccf15648f88ea4813b08dc5e3928b086202740024e59962e3ac4aad97069c7b039406193669c77098407386b9178909861da82609c73445c8254e3592d6227a634c7a90f6631a400249d7916a275c3bc4e339e5e571270cc9b9007639ea4e2c9c50d15382606383a3097204b40284dff83920714440459d839207142ce43858e1a0e126e4c70d22d60e163418c7b070912362468bd904ea3f526e1c0f31e16212c6cc4103912222cc4b18893099a040ca0b4dbf8d0e4f326dbc2371a3536d604c87d12a0536ce03b90f09a331adc68c4d99876253126afc48f079d356e42391631749350642a82d91e15042e08580ce9a7f58fc8684d39895e5a5a096c12d09711e5632f8795096255da697c66d0ce236cc5ab4d1d81e60ec4110902a9337266c6998ec50b551e4625b87908a6b400429a85630bee224453f4d1ba73237fc9454d07896a15742aa8e3d22e5308e6f480688d33088438691728b931adc92786ee8acf0f5c37745398e0a45ca0dec1bd1a5d11960e28a9286e70084113400380060b9e35687b30ace21745118a211bf6273437c856b1fed000e3d986991b6a000c4e889cd142e278c2e4883a80070b7c17381a9113a25cc45e87b31fee4a040018a151bf632dc6c28373104d000e41e883b02fa0adc29c86031122000c28842e78f66217c62c8a21144a31dc75a883d08ca1fba16fc6ad0f660b7c5128bbb22320b9c611970685bf1ecc75a8bdd0fde0b7c6c24cf38186)))) (q (q (ReplayFast.packedGroup 6 0xbe41d98b1d20360cac2df85d30b7216ec2df832b16c62dc4ac28b6b0d4a299c3648cd3139a3a8c6b18ff7181607540d146c99382278c6748f59174217ee447917e8ba71a944bd88f91bf225d48f289c113c62744074847512ee3d645d085a501410be600c8de91d2d03f600c881529065ec441880c3076a03f2120c2f90481006640a87090e1e0064ac28b630e2a174a00cc927102a1c54584870f16e20c543848b630d4a008c04e80190fea265419e8aa103f23be45a687a90b66381c56a8bf913821b240fd89910bf526561c88237027a337c5f541f980462f5c19e93d906c6008435f82a71e5a30342a8874b05fe1464610955703f10d8e1b181328feb2c241c88b71062a08dc5b186a514ce2c74a95832b17f24a6468787b5120e2414641951b19a6335c6128ba7129e38b44c583510dfa4ee46aa8769081611d40588a9c80332054493871516120e443878b71062a08dc3848b630d4a2bcc60786c50f5200643fa8b1d2a5626542f689071b4e2d3200cc13d17d610cc00c47f58bba0cf45eb83f5083611c4214894d14fa37ec9fb8c410df91b165798b09062a2d8c3528e070d8a2fe44e48b2f2a56229c3fa85dc924f205438a8b0907221c3c5b88315046e1c245b18829124e26e45798c0f13d61ea43eb8b9d17e22e124f5c8731f9a10c400c8bea924f2c245b883150d4a2c74a95964717f21ea47e6481593d621fc40a87a90fa21f4c00b8bf110ea114c09e89270e221c0c36249279bd227aa40ac9eb10fe2cfc5ff866710e63f345f882f5102a1c443818b09124e2d8c6dd8b1d1372563a4f5cb3f13d6563a2c2c0230ea656142c287d50fae005c5f88e690bbe17447de91371c4236cc7f08e8727d11616ac287530046161460e85590a9e3ef42eb87491fc21af40764c1d9f6a4d846ec4c0380461144152930b0e9a153c33449eb967e27ac2f48b4c93d730745b586ad01862cfc5b88c2713d6300c9b38b0893d72dac35680c316e2008c04e8a6716c656143f689e513c627ac49c8dfb139a22a4a0f8c0b1ac6307c24982b50ba218d466c866d17e21a8416d8dfe99b35a442ef4c1d983a330666082290d7a1afc0734cc19982376473484569983008c7da85d100ee153cb7287492df61f54634cbf1231930760118c0304c21adc1a38b1d1046591cb4b8343095e459c6d98bc498071c2c53a90cd15e52f465ba8b6916de1ab43d58c0497131ae47434ae38d72121c374433f867e4dda0bdc6b702f5060e19e8d8106d60fac0c180c508a6007a55ac0d701ba2e62553d2a7297228543078954945701bc5154a1fa3c63a324facdbd1b122bea49bc7b3126d25f62fb8af080db195c1f0815724c201b45e84589a7ae135c2c4874892a3135479b484185923c2a2f7c5ef104d1e1e3308cd082cf197c785865728be059c84e4777896a029475743a58cbe3c2c32b829d1a950d861d283608ddb1c4c2d48500830304c40c080ce8c57013c1d89359231e39721cec8b512450d861038c5e836b06b40da813686ab10341aa923301a21b3c2498d8283db08040d1c11f001e257a050c7ab1fee4a0489087ef15b6047a04ec1ed16a602745aa80a116a2068c57f80c31a4d07b604e8b5503462bfc18a800703da2d6443d80a116a20d8465392cf241a2c4c09e83f5040e0e74196843319b10d8604e8b5503462bfc18a800703da2d6443d80a10dda21444298df30f1a06441b08b1301223f4409e83b508662ba4af591d086c307b45ac800710f61bb46f9816910a21d4c5a1809d16aa068c57f831501422d445298207073a1ddc204878712720954494862b227235241b0478783da2d64003887b0dda37cc0508b51013a2d540d18aff062a21443a98207073a1ddc204816914a625344f28d551b7a33743db83fe8eef48dc4a689e51c811bb61fa809d16aa068c57f831503da2d643768b130122283409e46ed81422d440f68b590d4a0fd404e8b5503462bfc103839d062a0cac5fc8cd9086231a226dc8511e5237ca0f6c1ed168617b4574809d16aa02845a8876703da35a450d88a7142a24e40d18aff1da22c4c1da8c9903f6136c1b4833d1805136e0d18aff01422d4404e8b551da22c4c1fa84db067a415409e44db813a2d540508b510ece07b46b48a151272068c57f8ed116260ed441b8c9903f6285c75a8dbd0f52136c1b680ef1cee10a635f842883db068c57f80a116a202745aa8ed11626136c41b86ed260603cc1da8055106200ec27a926d06da29f42ed8ff903da3072376c1a315fe02845a8809d16aa3b44589831509b61d9c57486ed07ea0ff42ee813c8ddb287c41e44db813a2d540508b510ece068c57f8b5301861a9c6de89e318ee12746b4409d83462bfc0508b5107462d643768b1309b6068c57f86ed16260e740508b51040e0e8c5ac832b157224945d3809c8ddb1bb409e83a316b2001c43f81a315fe0c2c4dc8ae88ddb30a4003430babd63c3a03dc33d06d60da47fc947124fe30b40c1801d003e1b62003c1a3061604f40f2800716aa03245a181a300f62ba41da8e3880f700140508b51104a001c03d8b59061604f40d18aff14a642243488c3307525dc433a867706b319343278b9686170014412800700f62d6418583591625136e775925286b302845a881a315fe294c21e8aca861700140648b43104a001c03d80a106162d4c0d18359291e) (ReplayFast.packedGroup 6 0x2842051c00d0d8a1fdc05186c5001a2c6406d8e7304d64ab206dd15d01471b1400687f70d8a0034011809d01b6028c08a80e51ce60e243248d43065616cc50a825512522554b8b86af0d621924a2180d7111e22b42f48afb009a374a051c0a301b71b140068023013a16cc32487091f720e1c06d92c906560034011809d0b6624a44aa85ed15721ab40fd817b15d9036e38480e50ca6036c061832b1a86103450a8a17192e255475a81fb0d461ab43758d7716051b160068023013a1b1436a86e30b66192452b934f01920e24a218ab1142a283c50d80d7126625544a988a70d5e1ac4447889311b2239c38786190f46066c21d94b08f4704248a0852e8e1f23643378673117a042490e46e3801a008c04e85b30c923bcc35287672f491b56362800d004602742d986490dc60cac36a46e390fe008c04e86a320d634543e5866d17e23f3401c887305f644243a987511086140c8fb46d5801a008c04e80458b66192402246c5801a008c04e8a432c3e2c542b48b1910fe331495645698b66192486185e90ece22c450a8a1718ee444c69e81d71bf63ad407483370932127c007888f17421b244b988bd0f5619cc289936484d72bdc06d83151cb103267af883f1a86347cad340a38b7e2eaa006c5bf01921924002826b144231dc41d86710b6625e430a853b107e0b1430c816f01461b0c2b486c504d6288c6fd89931442001433885b30bfe028c00688370b7e19242e685e9175600a47398b3b15f61ecc5ed91888d8b028c00680050c9216fc41b87030bd22eac73989b70f4515a6016847700ca257c2f484a28a5f02cc0b6814a814700342df80c9014609ae9cc800481472e8c04e8649000a19c4917813d106e16fc3248005144231dc2ff883f07ea17a4a04840d0bda2c3c572879700f70ed403d400d8a5e028c38787e3000a16fc07d809d0ce200343618fb9070e15a44db8d050ce216cc3248a23144224cc63b8979107643d430a8619058a14ec0b78671081a10f45218af7178e091c13588b28ad300347dc852f01461f8c1c380050b7e03ec04e86c30ce216cc3248d05144231dc4bc883b21ea185430c85ed058a14ec0b78a3b15be2e4c4598e7d04d7143c01b400d8a5e003436a852f001a00142df80fb013a19c42d986a504d6411c09e9399272a28841288c7726221772135c0050b7e03ec04e826b22b90036051870f000a16fc07d809d0ce216cc41b8649136e28cc5e186a50ad21f1c3e2800d0052510c521400d8d4a19243388bc30b661b144308f27081a003487a46c58ce216cc3248a231442255463b8979065220ec87a8e1f0c320b141fa813b02de0fb4546889108b6065c45e45698ce2394442e83f5144628844aa89790652186409d83ed151a365422d40a3800a16fc07d809d106e07bc6338da5065615a407280a3071636da2b4c837188d14be2978568819303ec0644569af62328c8ae452f800a16fc07d809d04d719247bc8d4281b7008c2974069936e2eaa021cb1719f609aa00cc8931225001e03480fb003242545a680070b66010c5b186a516f2036c4aa8a23032a218206dc32b01b615a43878b1d136e308a2b4c0db0ad2328c58e8069169a006407d80070b66010c5b1832b0d4a4114371456980d22d3400c80db01f6001c2d9804316c62c246338b1d06565bdc820445582b20fb2157cc532b2e22f206dd59300d3036c00c806884bb1a947098e0681b7036c00c8cf881b7036c021801916f20974825870f2e7d0976584823700322de40218b63163a385c538870f1b762cfa0a7c0b30c3101be195806e81b720c41da8b1d0656010c1c38019032a2c245b1806f97ea2f1a021c06f1612010c381801916f2036c4db8831163a0e1c1958ecd1b6e2dac5ac86b70efa293407d978317021f3c00b40db95e6036c866406f8086036c59f87972b1d010e5b880db167e00645bc888510561c2cb7b8b091c4e43ac59789e11cf631545b584550d6e057c03780431589036e00c913501b6221207ed6b90bc5036e3848c2301b612d40a740db81562c7419597b1161200645bc870910620e1c07d8db701b5006607e8019102a008c418825d096a4f6c8b58fb50bae029468381cd0771097640a825d2f6245ea12ec0fd102a44d443f8019004645ec055825d004602742b48b4c824b0cf435d821b2b0605ecbb4887881fb2054a4180fc823714a43a640fd824a2bcc5b8811b0f6a1ea407e8019102a008c04e8a6710620e1c60782af18ba2c7480d832b0d8a04f46a7894d129624cc49e90c715162faa362c02303e236fc5eb9697209e005c22882a511c24b72157c019106204945798b6316e203f440a8b0900a20ee411b9513132a130c2ee8ce707ea342c4e441258032049440a411b8032205408d8af3024b5ec441883b50fe9046e5b880fd00322054011809d022a20c43628387076620ac60781f1163a406c09281010236178c1578bf110d221b459782a51e5a5a5c1f988e187d603140a98faf034719a42ea4125865604545b18b7105f22cbcb4b8927098649744e38dfb13ca238489081250345249e2ef85e517e2022c96e42f99a9e32ec6c641a386562d8c3528a6724ba27045ee8cd31d46594c10088b3135623e2092c40b01b204941a780471256544c5ee914681fb03f45798b6b16c6006440a84d9004602745338de910622dc40619585070e)) (q (ReplayFast.packedGroup 6 0x28223e7c91b062d1e8e084831712422372371c1cb15d11b6e04e839516ad1b1e24c86c7006e377a36ac09d136a2d5a362cb5100462d9235ac34323b917ceba387dd0be6003497e469fa35a33bc1f846538d764d4231fc5d10baa12c4075807880db4b3c32b806d2d2e31ba065c82310f21d2c1f1874b0e9246040fa9137095e032c2f345c99a7213a223dc635040a17521b2c8311f7a175c1b2847a89fb01443848fb9096a13f41dc84d1299612e60e6919080e30e8c71784b880db195c036884900e116ae8b385d50ba2039c07884b70d76530a2c4cff7106a143c050456994c62c6c2018843142a283c4aa893b0b7216ec1e78a99028e0a3456b445992aa230a037d4730ad22cb46f187871e160b4422c806f0afb15f4769406f886651cc5348b1b00de1f4c5f892748adf43b4631406f901e01bc40944599e160b44a3985691bc61e1c53495b90ade005c83384588adf10c458d87d3295e203c037c5ab0e261c14583806f16c115a6a2a94528ac7114c22880170fa21dfc5f385830e9a0f6442845138cce3c9462b4507a8ea008c42d841d067a36846f9884d0a0e595c1d88ff88a0b33b45a544f3985e26aa276c23d08720df2260ca09114e27f45d3843b033611aa0cec7e7170e11a40ce847088ef4df437d88b303a624ba184c9fd18aa10f464d9375060259ac45d833711b60422180c3ab046e32ba17fca5b29910b8e1ca832b13fe335c1a78a09114e27f45d38a3925123ecc45980b11a450aee1ca843d1d1e28a445391e0844b08948b942ad81de296c60842a3a73e58a2142c50b0c7e1852117c9fd174e31544ff8965045e00f20fcd0570baa07e42eb42438662052a08cc005081a00340f88119048619b42f18323020218d45d84243801a103400281f10486288463b8c128487341400241f181f62b9cab58dd4823320dc38a882b110a00142068349023208ac00288370e2a20ac442811903e25a5c12184312a1e3c441228e0f1d3619b47ae875304a209f610f9172848b005c34585e327ee022c2ea85d71bae2a32115c1f12d2e1c5441588850546413c121970d2a1e3c4400b948d063a0a9412287150456521c13d881109da13ccb6285d6848b130454689c52d66178a121d0570baa175c6b981f98ab219a40c38bd283c312dc25784b500460aec35b88230b12010209fc1c30882366a092c43d158d03de449896e81b700dc4c140a381620dfa034c243048a0bfc1808f2c801b036c77980a3001a008c04e812500d25e7c2f48b370bd2292c1354069827e049407b866d01b6028c2df81e10e3601a20f0c3470d6e3a4c41193210bbe44dc24285c8835f03449c1413f824a0ab4324800d004602742d98ec1142a264c0d78dfb024a028c65495c504d62cdcbcf8afa824b028c00680f70cda55546518023013a19cc33780db0b661924092883f142a286c4c98dfb114e06bc09f80ab0e1201447e7951309863334061968f0eae16cc32481e10a1e1ab48898701066e211209fc649001a008c04e85b3024a20fc50a8993035e028c07b8ca3027d06be01680290b9904fe324883f1436229c34a826b1d1634945804125814603dc336955519460034011809d01b620dc1fa83fd027a4fd4092813f21861d9c50b8eb50bda1a4c8fd81af1ffd04fe00680a301b603dc33683fd027a55541fa93f5024a328c41b8b01072219b4aaa93f5024a328c58082371d1617b43498aeb035e0ed41b487f103f65f62092cca301562e2438480512a26134c00b812504f903de2f680f7027e17a4572413f81ee028c0068023013a28ec1358aeb2f3e2b7c09f8fcf067a13640fc8757199a2bb20fcc237062a16cc32485bf1ad24d9450a8a17143611dc12a8eb5114e09646718d550682013207bc0a3001a008c04e89b70bd203dc8618a1512720c2413541af876a1ea40fc80c281ef06bc05183b5137204fc19e800d01b6008c04e8b372f6203dc1fa949306d23fe41f5947110da5c7c6f6949881ef2c0411b83911d16295c1e085b30c9220dc41f8505142a285c5078a1b03f2264c12a8eb512a6229c3d482590c321fbc9be804d241e03da0d7c0a3076a04fc19e800d004602742d986492f3e02acb4c8b8900aa01d40d786d904360da41fa85e9107e28545078dfb12a65d0c30a83470a061b6a135c6a50ad104fe0518349001a008c04e86490b7e04f42f485ed027e1d9c3b7876d04d626dc9e585b3142a283c49c899312a60c2430a86192372052444d88b311aa256c06f88570b9909ae5d58ca307fa415456f413f814617b409e86490b7e09ac5d58ca3027e2b7a135c00d0046027409e85b30c9216fc6b48a0f12a618640a381492372285c75a8a15132624e49b285ed0bd2028c1a489b7061211dc171826b050a2a4c3f942e38c9211dc29b859f0b9a58243f980df05c6234c45d44778ac615bcb0443099772292a135c0a3001a008c04e85bf1ad2285c4e88a1513260d242d9864904d6173406f88cf11aa234445c889b061210145c38f34850b1a7c0068023013a16cc9b285630b3e04f432485bf1ad2283c4a98619028e05248dc8a1512724c74142889f07fe25ac5308d3d08ee144c3d889da850b003401185bf1ad2285449c931d1436229c2028a93086611b2135c47709462a6c4ab895f12d622e403285130f620a143b786b482f72becb268b3881b70034051887f1372) (q (ReplayFast.packedGroup 6 0x42fc0fd8f0b075e28ba0d3c09d034e2d5a1aacb13013a2d5c23c8a2f03f60d5223cc41d013a2d5ca5f8b55104e28244538a0517ba3ad452987530ed61d549df8b531e1601fc1e5829f14b225c482c821d0ac205d457f445f813a2d5c5ad80f7162652fc5aa882713fa2e9c529845f0ea61d545a9892708f22c9419e93bf1e160a7c7ca897108620874a884479904e27fc4bd8a09114e27f45d3893d19a616fc2198c191b1a02ec23f86cf08f2144423583fb11ee2aea288c7690ed607242e38abb07aa076c446447f904e27f45d38d8d0176040460c843313fe24f42df81fb03a611fc23987d488ff4c84076836f2266033a22fc09d16ae03dc589882713fe25ec4fe8ba719a616fc5298a2f0d9607ec23c845f164a10cc6c6824b01761f5222fc09d16ae0d5652881a781e61eba07bc35516b202745ab83a116b6294c0d380f70a222d5441387ab0eb61d543ac8a0513fa3ad45ee8ba71c8e0caca35847f1d5657147ac8563017602dc27891650876102c22f83ff0fe11cfe35c900a8ac7223447d889f041a102c97d4511822e0d2c59240f7813a2d5c08b8b250742294c288833101ee0d2c5aa4511813a2d5c08b8b250742294c1a58b55104e51ac3d5868f01ee27fc502859f0b32002c05b89cd1d6a45947fb85a50816215a1a5c87d0a2503de35688270f561a3c4ff8a050b3e16644e68bdd1fee1cbc7238bb708fa14440ed80f6834f0d545ac809d16ae045c59283a116b6294c5a981a705862d5441389ff140a27f45048cd71d6a2e9c4538ce3069610c42288453175e0cac27893131472040411d85630b92526cb4b892112f6334c36584791091172635786f3111a1fb42cf889e8ac7209c4fe80bb020e377c1ff86f324990d2e5ad809d16ae045c592835516b22d4c0d383a1104e27fc6698a530ac63d542e487d1081626443c2878b0f1a2d4435286cb0d9a124c1a5897b08f221242db80af16861af44a88bd70e7e41642ec82a50fb20fba424c6a50d9a080454787d5801e23d23e8c32b0b9202745ab83a1104e27fc66b8cd322ca1f443ea8b4301ae2a3c5a8878510b51f5608b8b250e7e46942e893ab16a11cfe96788470e7d1f4604e8b57022e2c941d0816920da2e945a187b990aa1cfe65f829f1e15172604e8b57022e2c941618b550742209c5028eb519c62f7452987a90faa115c3f687ef132a065c03f859f0b322a4c23988bd0652102c8b280d51eb2223a2b1cb5b013a2d5c08b8b2506aa2d645a982c316aa069c1d08827140a3ad46718bdd13fe335c6698a5307ea517c29985630f52115c6de8d890fda1fbc0cb859906262a4c45e88fd12b24bec1958f59041a41b435286cb08f212822b1c09d16ae045c592842128be2f045ad83a1104e27fc66988731096158c35186b716a21b2c24985eb1091158e08b8b25177a1d24152851917ae005a0d3cb5306aa2d6408b8b2516b61f4459a81a716aa0b0e3e5887d0ac621ca0d3c09d16ae045c59283a1104e27f45048ba7114e069c161843108a2114c7d98baf08d211ac82c830d038a158419584f1117a17ac8b280b122390b0e0d3809d16ae0e844138b5316b21cfc195809d16ae045c5928b5928be14cc20f89ff19ae0e84529834d05861ee45a142c3858627fc66b89fd20da227c4eb86a50402172239fc09d16ae1d4c08b8b2510aa1cfc65f829f1e1643ea39fc753022e2c9442888690faa3d1c4ca41a7813a2d5c1d0882713fa2e9c5028eb50ea62d4c5ac8117164a294c1fa84090816069c42889910f5221a422b819700fe0ca427683ff0fe2117c39f499187ea216e08b8b25197e0a945f88878834f102c20483f5013a2d5c1d088271412229c50388a913fa2e9c3a98b5316b2045c5928431065659ac27884ed15fe3d8c0d345c991e2377a0d3c45108a641642b08a530b92224445e81a7038a35543f586a08b9302745ab876916a246941c290fa86ab216c4b28b53081a02745ab8117164a0e8436a89ff18ee335c5cd87530b9202745ab89650daa27fc63b8f9114a6350c3268b511d7e22d449183a1299e28244538cd719a610341aa869b8d360b821aacb51013a2d5c1d083548b931724666485b8daa27fc63b8d4312ca103442d8b510c6a264242dc85b1add26567aa969707da0fac0ac82a520b125964b28b42932302745ab85f522d62cd24b9cf47128d25be42293b892cb02748d445938b262ba24adc85f126e21820b3c66102cd249e35f89270d7e045c5688b24924f3f7c5894921999a2d422cbc5970f6a1fb2470d52d268d230e04e8ec316ad22de21e8c588c7f4eec31f427d8e1a09f21aac20706a909c69dd827090b731e436a43118622039a224c09d198e2d5a03ec2a5053e01f400b851927aa112242bce350a2121363b88890909317445a1481586ce17523e8c09d0bea2d5a3d7c5f915d11e8e352809b159d164e04e85f916ad164621d88bc84974ec419a837c83331c3477a41738e1a4f6a08bc43307ee02745ab83a110262824453846b065a27fc66b834f02e6045c83e84691472353449e8a53079a379c0ea819901660b7489f814d11ce23a447f889b116e08342c987af0b21045e1fb832d013a2d5c1d087d10866204c4ff89fd1412130466b8ba7114e35341a78c191b1a28e42348031049602c408b87a2902702746fa8b568feb004c68447d1813a2d5c1d0882725c2) (ReplayFast.packedGroup 6 0x19a202dc05b00da413c04b811b0346054c12241a3950a01d435e84a7095e121c2428ea52df617942ef97831592043c2c5868a8237025c827805b00da046c03c93350346079c122d6971c520e320f3d04f012e046c03c93350346016c3d48fdb0d7a12ac28e833d0ba237dc4a88bc52df64fb49d386351e16130c00b810f0bc619b49ef80051fca21743cb8a231bf633a43ba41a3818a3f6c35e851d1c35046e04b904f00da0a7c08d85d10baa068c4109697090e59ea08dc06d012e06dc20f829f00ee046c92a9697176619a208dc06d012e06dc20f829f00ee413c1ef811b0cd106de14f83eb07de2084b4b967b1766122c0f3409780b601b439a83d90e721cdca4388231d0e0e341f7809700f22e947cc926f000e06dc31a82451bee175c26880d1235a3304a218da4848b12142ef86231b6506de2e885d5090a46b42f285df02524f7caca409780e64c2c14d405b80da3cb402d829f054a025c04e81b710420cf4b4b82450ea60f6403c8a85094e12bc2428ac91d4a001407885d50c6a3c2c24980071bb21e5c7af8a15219e1dd21ecc55d266509163a48b8b0a3a2a1403c42298ba23ed42ae854f0e9106de0368f2d00b60a7c7ed81b71c2218fc19141b780da06dc1f6805b053e064c03c85590bae016c036829f1e1606dc7ed820518e106de02d806d1e5a3f6c14f8153018a01e4995806d1e5a3f6c06285d4812f0a9414f809715b250dc00b85831f8e3a241f48fda80b701b4796805b02362084bd7969682373f6ca9183f280b701b4796811b00b6068e7ed80c507e5016e02d88212d2e1d4424385d080b7046c036930b034601e40db82d7174a3e6493783eb07de20846f6805b0bc906de7968cbf0e964d1ca2f88210d7a0314638411b8baa046c0d1c55d0a9e1d3208dc06d0baa4c2c03c811b071a50149b58acd0bad046e036807910423e540d1406d80da0f941f381b71fb6413ca9180c502a618842ea822909ba2e9432f950f023508a603683e7209e0f947ed80c5036e18842ea81532a4608a43348519284a1d32114c06d07ce0f947ed904f2a4603140a981b70c4208a40038ccd07b64fcc002822b0e9a1d4ca12807905aa0dbc6d28c15202d08a67cc874d045208ae29493050a9e1762114d50f0b062ffa0afcb0f21d62bda036d04f00da057c7ed86bd07c63c4431087510916148c2ef93f30d15057eb4b838d02be1d1c1f88229259e517c425854d0ba108a6b4b838d02be1d1c1f8822b00da09147d7845117e24f5c2ef415f871a057c1ec845308a2005c3d2886d01fa36fc11447a587b21f447e644dd90f64b3a1ecc7d1071a5a5ca8782450f4a3c2c26e8017037658ac0758ba507c20f643a644dd85f62a345e0874c848b543cb4b822b00da1374788824489bb5a5c0738e11019e36cc0dd842f09b91f46788862084570cf47ed904f1d0e3a4c10280cf037608ac31087d1053e0f6497a47d1a8e21d34a1293468c43115c96f422b8e8e51c49a3854f0a9a1762036c023012e116c03682fb28e24d1c28f93ec80db413c04b802308b64b7c31086310a4e3844827806d004608ac19146218046413c03694372b822efc03390310c42178c2ef8947226e08ae11583b9291d10be0c9842e8f8b238c44f46b58d7e1ad23d8c7b30f5f3bcc5a4478b8d7a1cf40a983f08dcf0714220846a8dc716349da46db95260e2423897c508122e5a36ac13d16591a6e0e683088c0b00145bb45938a1e142c5cc42af93fa417c50488a713fa31544ff8cd70b6626ac2dc85bb123e223c44b88d5055e2cc41fb82e1069e072c0e480e0855f19c442e87c5055d158e20f829f05b11446785863e86230c442ea4507a67e4ffa23fc3a125490b6618f82d888931ec4bdb43af88160d3a184c5d90c0a12dc373956e845f22449ab41a78efa33da08bc7b5279103de3be86b70e963abc3a4938d29a502ee35f9130816b02ec46f409d813a2d5c2fc80f7016a2c4c40989fd18aa3e2c08b830915fd045e04e8b5701ee27f462a8f8b26ea354c45c891b1412229c4ff8cd7016a2c4c1d08249087a230c1958d0514720c5c67f40b5813a2d5c08b87ae814702d40514117813a2d5c87d809d16ae03dc21e8395022a045c592833d26b22dfc2ac934708f22bfc36a84490cee0c2208bc09d16ae0e5404e8b57022e2c4c07b85eb0bea17e45a18b3515d218ac57f822f17a900f664d8333007a002446f40f792ca069c5a880f7162602745ab85f915d203cc1d7445f839a1b7c64943af813a2d5c2fa91911669069e04e8b57034e43ea1aac87d0a0d069e04e8b570d8603dc589835516b21b6c0d383af104e27fc669859301e6117c1fa83fd164a0cf41b781fb044e31246d98d7888bf03dc5898593013a2d5c1aa8b590db6566473543af86aa2d6404e8b5701ee2c4c36a89ff18ee0ebc592833d08be20fc1fa87af08f303ccadf445f81ee2c4c1aa8b590c6a482c36a89ff19a63b3c3b3877314a6193c3268891123a0ebc592833d0daa282445389ff19a61a9412486db1d9e1b3c41c81fb05c2372c37143af8daa282445389ff18ee092436d8a531232476c64292a707fa19343b98891123a1a6a0d3c6c306aa249c7758b5301ee2c4c5ac86db013a2d5c36a8e4b13fe18d46698fef0926069c2ec43558d4a02745ab8395013a2d5c5ad80f71626117c1948333164a0d5421881a714a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7cc13d83a301ca016c06180fb02be027213dc3a30369057e0af85b30449057e13d815f21d60cac9578b3884f708dc18a839113ca09546fd82590dfe138cba141f38746039402d80c32d3239cc07d809d104a2c0caae8af70d5a0cac6ef897b13c228849cc860510f6547484687531059022604481f2844b550c57e9367166507ce739805301f6016c0038ef9001a2d1c57e81f1015607bc588879f2c6a03920f8ce73001a014ca828afd1666003402d9543168e03ec71e8c29000a55ac70e41ef801a1c240558fb90de22c441c38f1e811339cc02983a318e6022435c894729c206d6a8e81ee811331ec04880fb178a022420f866510a9014e02d805300421ae42579167150a175c068822504c239cc85887090e06015413d81f102421e6c63d882310f620a43778329000a07cc0da8f11240907ce02d80e517de008400f9079240a040421881f32c0d09ee2eb807707b238ea0f8ce7304c218d40038669004607c4002422580a612bc2eb8a850d723a1c9d3405398e6014a0f8d443179d053e002805b1caa4aac70a4053829e5a5c02d81f12d7217540298073032639d2029c1f12d724cd403c95ef03e25ae499a807900a6175c4a39697044a5d947824225818e497a029c1f1128e5ae48c880530baa175c99a814f2d2e016cb0b90611ae60bdc4118c012e1a0bd436f827b077107c60a7969700b6178c2f280cf0b0e03b407580e709ae3ee43848e0903e2008c7078d6709fa1e4c13e41f1a2d636cc3348d0707b208920a7cc73018a5acc8c88742812f0cac54f407b81f600340038091013a16cc1e088250c6e19c42f681a314ea2b8202dc1f107ea053c19e805b012e001c006807b18522d2407d809d1d262d1445881fb06d2547c6a241f1829e0cf402d8097000e003403d8c29169203ec04e8ef9107e285c75a8e93168a1d9c45881fb03e20e1c1c88c1b06d22bf4bd8841b166636243d48bd708524f641b141f1812e001c006805b029e01ec7498b4501f6027477c883f142e3ad46148b49142a37ec3b38ba112723b3c45883cb149e07c419a833707be10ec1ba88bb19ce11d401b43df907e286c4538f49131a07140e48ab7117907c602d80fb013a025c003800d1df220fc50b8eb5142a37ec499814f00f630a45a48a4f09da3a4c07f8b450d4a1d9c4aa8ba10b7216ec45d884511b630dc67383812c0613320a7c05b012e001c006807b18522d2452780fb013a3be41e0882516220cac6a1840d0712510c50a8a17141e286450d8c97126637ec75a89531152229c27680ff03ce10c40a7866d0cde21e445d88bd0f5223fc472852f03e20f7c7ac84f287bf255430e81d90902224a0f8c93307120cac00485bb016225549dc86a5046e4df4106414f83e216ec0a741f187120f7c0f890010396167c2cc86da83e307c407043df839205b435084710c3216643f488190b72211437d41f1919e234445c8997170e16642fe86a108c635420f3cb1107124d0c5d780a31f66038408dd3e5021103fe0cd843b1e9101ee04b8007001a016c07d8ef9013a0014ab58d05144231dc6a18b11107e0fd407f8e932fd6016c07d807b0bb903fe003800d1a862c444428b491372430c5738b450bee44d4599409780b60f7c00281e7012e046c07f88552086341451180fb074602444998005078220945e7809d034616ccbde40ff8236016c1ef800503ce413c04b809107460fd421083e507ce0e340f880ff1a0907c64a383e881ff28844bc8a2301f6027407f813b241207c458843e9af62538207fc9332d2e03fc0678101087a1ffc9de934287cf517c35e851d1cfe208a1f2c3f50236016c1ef800503ce02441d18d0501f60f044128a29114e1ebc04e843d192a11a418a8af72aba068a1efc87b075f3f3465c93df10e9046e412866d075e046c30243af80b603ec338809c83cf025c04883a300b603ec04e863510aa3bbc1fa945f10f614cc002843d12b628a44538a23126624a421e863d0c6e293c588934306560e2451c8c17069e1b9c44888d92309068e19583891a0a1ffca228e031446288408e81df125225e430c861501720684240889311ce14bc1d7814a8237388c43d8cb910e9025e8278bc1174a0a6c4118ba5012e3bbc0c38bc10746046c39c83ef060632e41f287de8237025c7e6969700b6025c77790430f0a0e8c08d84d1210d046e1d1809700b61e14417838701f600141948ba502d21d4c04885df0cda17940d18d050202113c4d64097a09e2f045d2829b02d21e143a980910746016c07d809d10f600141ef83292d2e0f9c04b81e709aa19ec2278d05144628845128a290bca24cc4bc8eb5114e040408d934287cf0f7c194805b01f6027443d8005174a05a43c28bc10ea602441d187a90e720f944e281a30bbe19ec261885d144628845128a291bf625e475a88a70f5e046c6758b4487cb162c4c243dfa09e2f045d283db90460a6e410878a812f2e940b487850ea6016c04b82a5002e065c0f3c87b01220e8c07d88230652068e04e8005034624dcab5910f0b6610f435291ec834734145118a21144a28a449c893312f23ad445387af0236293c5888b45071213b4b2987b107fe1fb208dc7af125224e404e85b312aa587c04e86b119421a94789843d0ffe0e247018619147202e42e4409780b603ec43d8bc10aa227143a8848b0bbd01b62ea85d70956) (ReplayFast.packedGroup 6 0xd9205fc0c71ce6330202dc05b008604f4011809d066602fc061813915f62ce45258b3b018e001c31d875708660ff47468a17141e274449d8ff725023a7c1e7414f905e20ac94e83b3029e1c2c7338fbc827302fc0618043027a0ccc09c887b018e3b644178b03147e2c1438d83870866053c3308f0b200e31ec57b885105a61cfc7218101282e0dfc17c84c9126a3ad42ce414f8baa17447a58322827302fc011809d000e18ec00380c3008604f409c814f008604f421980072b0a5e7c7398fbd27a23814811414f808604f47468a1714363ad44538d891e1e06c209ccb03160a168409c40bf808604f4011809d066616fc1d1887f0fee37a4003882f20d609443888387160628fc57d8b0108660ff45f28a3d0c7632147a48aa71b1e52e48258459142a072424a80bf15ee24a454f41398eae287a02dc24900b6024602180910d6e0d1c0f08823150a175c37781eb247a500c20c409181121c6c76c8831198216c41dc835b0409022668a887f0f96394c07b887317e20bec17a80a7232a2a147cc405b80b6001c12483a3018608dc021813d01125a7ca848b6681130e8c12480c3008604f4044968910d62ce2044c3a3049221ec415871b19fa08dc021813d0666551c4e48eed204e0e040808e4329c23c2202dc05b008604f4011809d18c60ff44989055293a06c43fb825080b7010c185813c80a707a438b404380b6014c021808918520014ac0804300b60224614800502725c9c04880530746001c128906b046e10f424e839112622884799413981120e8c003809100b6014c1288c29000a41ac21e8e9510bd024602d805301120e8c003800d185200140218ddc8113053c02d80430272001c0488121013a02240028671179e49cc6e387fe8113053c029805b0186010c09c80070122048404e808920d621ec76c882f0e360ee426c80e5192a16fc0af8a3f16062bdc3aa832b0ba616e42dd86c919a6273475186cb03da2b020afcad504ba146a0a7c05300b6030c0218139000e0244090809d20d6295c5ae8b1516be4d3c58097e71d16325411b95c526ce21ec5fc89c1139220bc95781fd219224341dc85bb111a096408a8b7a8273016c02180530272008c04e814f16ba2d7c0af8b00829f016c029906b0112010c128849d13c6270409c8023013a20dc061863b1ebe285449c86cb092617442eb8db301a2510c0a78dbf27e646f4011833d1046321c0fb818c829f094483589f529a904e602d805304a20224021906b000a3b1cbf3408980b6030c02180530272053c006800701220ee4417887b0111053e5a48afd168a3da456a413981f60274021805b01ca04e4003800d168e057c57e413981ca016c061804300a602447d4804300b6024407d809d0b66014c07280c320d6022443d84db105e0fd4a2f83870a6604e457b851b15aa2c5209cc32b18da23e440f8a3f16062c045e48bdd13a224b46fc87552ca60d3c7ac8ff708fa2ad2044c0fb013a16cc02180530122016c8358005179e19c4a22404380a6010c063814f00b61e7404e80070186022412881392f6203944a08b0f067a02b209cc043018e001c0a7805300b61e7404e80c3011209442df8f5f142a285c50789391bf63ad44e889530272290c58b8b1516320f2c7678dc526fa3d642c441399436229c50b89d11d6a014c02180c7029e016c3ce809d000e04e4061825120d60cf46518d470b624264397900505060e4c0e5818307ea11ac218818d87e6086498a41838766016ca3b81828273016c061800704a204e20a7c08900a6010c02d80c7000e094483587972fd630a4ba38b1725560014793814f1a0614fc04e86350a0646ec31840898086031c00380890f2e30a408c41399c2a0012044c05300b61e7404e80c30086031c003832b069209448358f5f0712103450b814f15523ad44e880d1266a175c2ea8669031a02242d884bb14ea4a741db8485027242642ef8ac904ca09cc397886910da44ea044c043018e36fcbd884a727e65a5c0fc40438086014c5a2805b168e293c07d809d03de030c5a48f69011213646518b110656174c2dc85bb0d92334c4e68ecf183e07b4706408980b62d247b480c301f60274599808916222504048800683df014c02d83a31852001c0028251272902261958b4500b62d1c52780fb013a41ac1e080c3169205847b487ed13ca278c49c8dfb12aa2734864965322a63d642dd8fc11132245c925407b8bd242e2021c00d000e014c021885910f61b8a021c00d000e016c1d180c3012203ec04e85b3000a010c38a807a808741ac21e80432326581a029c1ef0112014c5d541ef8112014c07d809d00b63ee41c381ef02565e7c003800d149e2d1caa18b1115ce0cac08c840d1df230a4aff8c972886072c0618b49143203647a48c050eae22a421d8439056a272c1ff900083df3ee41c3808900a603ec04e805b077202440038ef9001a293c5a38afd02be2d2461480050e763854ab58f571b6e1d947288a21103a0cd419b841112f2164c30a415f9ee63984ae2408983de02240f8800702be12b4b4b8c7304f7208c0f9c94729c107be0298e7301f6016c41280ab04f6001c77c800d149e2d1c57e8b1106562974b1a860518522d22044ce7300a603ec02d8825011201d4b4c815f000e3be400681f1149e2bf458881ef06562974bee8c290c09057eb4c8e7300a6)) (q (ReplayFast.packedGroup 6 0x313450d88a7142a24cc4948715101604f479c8a75070e3e8c615834f03f610cc9899141204a03441168101060e175c85785e480e30144021813d03ca01c403587151fe501c60218fcb00a204f40f297b101f601c42f98cdb2a9501c6035804300a25514002813d1f96202c07d809d0ce251b451488a710ee1ecc35285b325d901b653b81f880d7010c1d1800700a201ac002806d0f2e202cba3811102323e8a036c06b00a2010c404406ba90637a4388809080b319c4917405180a20ed402c91170f2e024202cc05100d6016470c818a80b3014403583b51f7226e402c906b008604f407d809d00da00342d9800710f60014338904680db03ec04e8051076a01acbd88fb91372016406180e5008604f40498f6915fa21ec0028671246101ae02889b700da01ac07d805900a20394021813d00e255940bd407180da01ac02c80c300a203942f4822480db1c2c02880e500e2168402c806b01f6027403680c3008604f4056800500f6397a056c19100a101c602c805101ca01ac07d809d00da064403580fb2aca0164835809d008604f40029249208d01b606180072b0a00344a08b3280d701441da9303106203cc9ae805504de09640568371264234c4036405180b2010c09e805100e20ecc09c80c3024241ac3ce809d02c201ac2df80c7000e161431d8e8d142a285c50789391d6a27444a990c52a2a42643978287051a0a2c2fb8b3b166e162476741b1a1722cea0b0c1b1175504e6bf58070824327bc038408980460272038c051012201c40038059008604f40618089000a221441783871f960ccc7008111046e3c3c56f408980e2001c021800d00b2014402d809280e30144038805b175501c6021813d06663f3c02c80510746030c0028fcb1c0208dc09c406b97560146651806b00a20e8c27e80fb03190146028806b011201c40da40899ace008c0b0406b9946022404e806b0b6601648358043027a0ccc40f8eed1bbe26cc4aa89e5001a001c1d180c300a25a247be88a31bf21d543f68f410d95022602c8043027a008c0908005000e523c12883871f960ccc786914c80d7328c021813d066617fc02c906b09b23f3c0358a3f16022c0c219808901862c143aa8be10476174c2dc85bb001e1b244af8cd3139a1b2c08f8ac081130e8ca4181e080d7010c09e84331f9e010c09e833300b22f1c498893518ee2f740358263000d01ae83583a30186381a02cc043027a016404480fb031a0e8c0f581f100d62b9c5a4843319462bf4b3993b280d707c404480fb03d601640c6806b008604f404e85b30bda328c575843315be1a9482841f183d601641c38f391f9d07ae0448059175507a649989550d4a228a0c6c00703d6003460d406b80861c2403540898112328c02c8043027a2e0c7e781bd031a0ccc1d181e9000e00147e5914d18ee3f6c23d8c8483c3010c7e58005000e04f41998fcf013a19c46828f071479063602c8089031a06f6990955509a206f42f2418d81123f841388ca31fb608142eb8a7d031a07846d992b30046333a0f0c04328224bd20c6c043027a0ccc02c808919463f3c0288ca70cae21ec414809d000a544c33884c328da36dc5118b051d7a2c02044c05901120e8c06382151fc21c6c2d8883106b603b2044c08900860164417882b0766024438d8a2b02c307b404e4089811222140b081b1012105861d9809080b3010c1da805902c24c0c41880f304c220bc43d818b00aa09bc1b88fc91115062e07983b510624c0c021803b09ea49ac1b694130bb5058602c8023076a010c0b091171f725ec407289b910f6001c77c800d168a1d9c167416180b21c840c88043027a008c04e80071df200345278b3307fa321450a8a17141e286449c8eb5127622a44db80bf0e225e7c0728161168a3dd464c965523f61d9c69e8d7f0f521ed46c3849501561a84336867310f222f4549843112220514900833a815707242324059808604f4002805904c203ec04e867103c2016435b818b248e001413080ab008604f41d180e5031a1ecc0f8418d8086001402c80ab04c21adc0c5924701f60e8c04e867128da288c49985e915010166021813d000a1c840c68ef12f6202743388d05144628845128dfb12f23ad410c83a301ca096412e90470b7216ec2d995652ac6293c0b087b307963d6486a82bf224222fc007805903f109767ba85e90d4a2cda12cd29d1b864d6210cc3b513e507860038ef9245d0636021813d000a0ed44db89b903c222147e580e50e36063419980fb013a19c46828a21127a25e410c8ba51e7618dc2d98615208e140c351973d0e921d3c2c5955505063fe46b583cc843301cc07791e883e307c45a441f997ee18e430d41f19666389c57e407b80f63da20f7c72f1d221cb20f6c0070c763f3c021813d146e28f45228c8483d7001c0068043027a10cc3ee41e9a90602420f0c3a3291e02420d8c0c713e5064643d89b8831b386482541838d4a49e448c415f8086406209cd09f15f502fe0068043017e04f2048c3a3000e0034021813d012202fe57e80fb1efe5cd2048c05b008604f404880bf1f9d0246021813d000a024405fd04b03c90246021813d0666111c8a68c77064618d41d180070086321409e405b80b6022601180430112024406380bf064636cc09c85b12dca06442e786691f7a153c7f082050d7a4fa209cc70b03c2) (q (ReplayFast.packedGroup 6 0x142df811514ce2cbc5b191b10bea1a941998b3f136a18ac4ff8b1d19ae431c4bd83f701fd062609887530256053e0028023013a053c8a894ab293a17e44a58f0f1659053e065814f224a05ee7248f5e829f00145ba8b2d18ea2bc2095cf990f96053c5eb8513100a200c0bd93f3002e04ac79682a510421af40a983f282f7001434393cd0bbe178c7eb913709aa30344a341619f02134c7a384be82571f2c5eb813100464fcc00b8879054a0c141a2875100d2122c243845d0255057e4bd90c7178e16ec446929282b70e5441389ff19a63b3c35286cd1412229c4fe8ba712f20cac5208201041225ec86384ed0b7626ac44788e7123e22cc18b86390bf214dc6aa870f0296186a0a7c0051f321e043a98131011a008c04e87e316ea2d847af902d142a286c49488a702b61a940a7415b82d2008c04e815b02b20cf47f083da82b300142dc85bb0b662074531952f02b1056e00285b90b7616cc40e8a6307ea4d1c0accb1b14d2242455c8a9f040208240e589ab13bd053e002813116ea008c04e87531ebe283c4a9902d0f023e643e5911306520cac58d9347029e0a9c39e86d6829f0fc409d861d0a06303414d8750827b2fc44368f6e82631dfc6d0887d26fe04c43bf82c30f96008c0c9842705a20b2c2be94050d7a34aca1c41318efe21f416187cb25fe2144994926510e6153c9f0412d8a06186a090c05b26b1032e00283951191023609686b70f961df43a48121004600e443e808d0262032c04c9305025708a47c040cb8f961df409086b70e92032c0118bf110f204ac982939682571f2c43c877d02421adc3a495b901972f5c05d82a5002e2fc4095408d8f961adc090813d10f202341f18822811b1f2c09e88792f1e1df435b87490242023437586ef0e0a032caf9413d8efa1f2c35b874900461a1c98281390e0a42d209cc0051fad04b600286b70f961df43a48023025a2bc401c887d03962dd48168139027a20443828fd6827b00143be87cb0d6e00e443e8b7502420bc41638bf1064221e40d38431163654bc1cf8f488273008c2a58579100e04e2096c6b70f961df43a48121025a04c638280230262152c2bc813995c614a2098c81105e20b1c190804f09fe14042699304825b001435b87cb0efa1d240118b3d271a04b42f48b4b0452280c2c08dea825b04843be87cb10fa534a095c5230b02251c2f341218efa200208ec3171126247a08cc005004631dc816883e8223129c24840fb800a37ec65b88271b99039600283ba81c7001497e40c7804602745a68ef92411030e1988592817f124c9d440adad2e1152049c0e3019d024635e95c11b9d01c60df81bb0c6626bc067406b800a298c5968b69029205142c9405b96fe156423c8dcb298e4d1ca09404396f2010c5b98af50c0a29ac1ca805b16ca01ac58f832b00f627fc66b89cd08fe01c406880f106c20d44974834f19a22c2c0fd83f50816340442a809d1e16158c16c8b6d05061a9c4bd85bb1356164c459875f0e6101ee413860480e3175c302807100f65a5a038c5d70c0a01c403dc4a7218101c65bc8af50baa059c2eb84930cc2197c0218b7300d6016c4a384bb019e0564b22977480d7016c5b28605067a4d645bf841d08f2195c24992bb2ac207ecb63405b8c0a1e3c3bb90c080a303440788c7b10aa173c0529158806700140194043800a1f8c019400da00e214a003cd911b1100160288043027a001400381e4800b001402d80fb0e1604ac53a818c800f001402d80fb013a01c40288043101601ac09e80bf000e21ec346815f01861d4c3d782250b66376c41683f72e9a27c44f1400580e201ac002800d00f61c6c76c407b801a001403d805b00e22eaa006c043027a016c07d8051000e3be400691091ac210cc5888a1514360e24a218933114e191c0f3407b90f64a72002c043027a016c07d809d00e20144405806b000a2eac33880e51a0a1ecc5118a21127224cc6fd893d218e097437d89550df25594ab19539099233c4545405b80e201ac02d807b018e22140a7407b808604f4038805b00a20792038c06b00a201ec0488093105e0ee40728115226a01c464a8043027a10cc2df8023013a202c056800702224c3457b83f51c66483458b4111812201c4028807b012620bc1dc8f1d012a062416d806b01ca045489a882b192a010c09e84330b7e008c04e880b07ee415451f8b010d4a044408085e5098613bc268813121de03440e8834f125624945ee893b1bbe33a41e787b5117d044635283f7086613c417c89310392335c4bd90c701ff16ec54f40ad80a23254021813d0866202c0358825221218ec626906f1dfa3d2482a9443142a047405881c9160224a40ad85b9153d024e028807b00e2024464a8043027a10cc011809d101601ac43d800703da59c4884863b259603940968a0b01a22c042eb86a526bd024603d807100460274048800710f644d4011809d0122001c028887b02be1d4c64a8043027a202c03596eb01262bdcb0f95390a41024e1fb9055147e2bf4580955d0d4a47940f4897b1a1a126449f89e5126227045d08a8a8123010c09e843300d60144006863b16922c445058afc80f7010c09e80710046027442c805110161634003800d221218ec6268a15143624a449988a700f610cc5888389069e03fc0f3407b808601c442c858d00a2001c8848023013a) (ReplayFast.packedGroup 6 0x1446042bf800a10b2154c005238d0a8e0029114853700143d3427f800a27a2139c0051b9909be002837a806b001401a426d800a487a133c0052d610996002952e84c30014ad5425d800a57b212cc0052361093600295c2848f0014b84422b800a5142114c0052be908960029540843300147184215800a0efa0f8c005160d07b60028a6283d7001444341e9800a2da20c8c00516dd0636002888282b300145ba414b800a2222098c005167904660028b4a81ff001458d40c7800a2bc2053c0050e3d02660028b608123001438c408d800a1c72038c2132df9019e00280230fc62dd45a586050c92019c5969115245e10dc1fe8c850aea1f1c34a8677142a283c50d88b9126624ec453891b09be318c23693930799019e0028b4b00464bf45ba87e300ce02743029399000a181433885b30782192453187211446288463b89791a8620fc9c382470c322c6c1fa840f1c3e1a9409d833d1cae227c4aa8a8d11c602f40a5819708b5019e0028b7516961924011860500e254bc41f8a0f18aa023403396b125a5023633687e1152a5e9c43082a52a465a5c9754071867a4e7c0388a952a461b646474071a73e0cf403382a3291a405404640678132019cb14809100e240542178c651cb5019e35f80bb201e0a9c1a1936b02ae0fc4033948480e358a40489015085e3194b4b807081330cf4151939f202a0244319851f29fe4d1c038409182ae0244a91407198fe2a346328071002d02364cc815d049a01c202bcf8b2b2e22e201bc63b1639008e00280ff02621f2c08c80370046056402b8fd6804700dc3e580ff0232144c05381310046023435e949f12a1008e0118ef9067a2f5c9f9801710f24b74336813b031a031c50e899e811b1a1c046857b0bbd02363e580ff023200dc04c80230262198c34380bb011a37ac2f184d30b025ae425e855f268e0cf4aaf836b04da099c408405797ae02ec6df82711806005a01bc0050f96046428983c1014e02641248131011a008c04e87210fc629a40c88d09000a29a4011809d18ee3d7c6268c7719a6008c04e88590e420fd420695a70822103c521961f0ee2015c45989dd03d20ca419a8037027a2a8c43c86a927e636fc58741e9904e27f45d38a0517ba25ec27689ab037f08ec7ac8d370ae61f220c8c00514d2299c5b18b1d0d4a0cac41389ff13fa28246698cd712f225ec8638ba7114e50ec2dd84ed029e102c0ad8a970bf214ec2a286cf040226ac44788e7123e1c3c18b81f91aaa052a0a7c5bb0b660cac97d82011356247c17081c903962a7a08cc005014e04c40468023013a1c8408c880b14d2053c5338b2f16c652ac58e83f70d4a209c97d89ff13fa080449e897b174e26ac1e684ed2c29053e011809d0c7600145348d7a8233064404681310132029c3f18023013a04644da89ff19a632843528a09114e27f45d38249165e52ac199839506fa25ec276823b0b6626ac5a6891f02b2053c6078d3b1ea506460538023013a26d44ff8c770c763214b3680a7004602744da89ff18ee18ec64290d302b3026407f808d26b218ac5bf8559146104665b18b271f863aca053c00501320924098808d004602743f18b7516c240b4053952f0232252c002952f107e28544948b1b0d4a298c534832b13162554100820902b226ac0e489de814f0014011813116ea40b40468b6101321f2c04e8191165a32141fe8a0f143624ec45381bf167a17a45a584df08663c3c1e68af10506029c5bf41bf800a2dd48168b2d190a286c45381bf0c560aa20dfc005165a321450786a5169616cc6554191800a1f2c0df866d10f24fcc0f480052c2600140988b750046026481687cb01fe02ec0df866d10f210c4b86819107ea0cf423c897c8323001419e883f032207ac06541bf800a1f2c07f833d0a26008c0988b75205a02640c6887927e606fc06593cd167a07ae2f48121169506fe00287cb026203fc5ba8023205a144c19e818d017621e4b8693f3086202640f6883f07ea06fc00281ea83db001419e8023205a06441fa81bf03d72d2c2f481e9a79a2cf20dfc0051b7e11e47eb4191800a286c453833d1e9211a40e5830715e20ec413f8b3d0bd22d2c6e5805b102a4cba0c6c023013a2fc409e82a525ba0fd43a6813b107e140c6d7861a8133001407f8131011a1f2c011809d031a026404a96af032221e433681bf054a32fc3a5874d07ea208435e85030a524b7403b8faf02760314113822b29923be41c3861b133e25dc65b8a19104e20fc5ba41bf8f96064443c866d031a04c40468023013a1f8c00282db236218ec0df81e1800a2cb4b9a8b06837f3acc1ca88271c965a745238b2715f239ac50387730ee2136411b84111152224469b94e30ae629fa0dac0050b790646002818d013203fc3e580952d5e008c22895732bba1af498285290a9e152ca57886d0bc617444a392fc831b1f2c5f88879031a064478c8016834f00143934191800a03fc04687cb09a616042bd871d0e9a20441638db4831b2fc42ef41898f8a052a095cc77004602748848c4c81ff00140958f9902d21d4c098808d0f96008c04e87e3031203fc5ba8b61165a40b47af83fd0d4a28545078a1b125224cc49d88a709be318c6558433160e16cc0ac83cd16962dfc3158283014d03fe07f89b513fe31dc18795a881ff05a4011809d01fe062ea8b8f5e81ff)))) (q (q (ReplayFast.packedGroup 6 0x2c3201bc15f103a0ca40608023163200d458a80ff0616209c50488a7140a3ad44ff897919a600dc41b87212c3e290c044806306f228bc07486cb0fe6124c2c7853d078a11bc2388d5d08620f0c1fa8b0d12863e541f583ed02d201e403e8ba50bd6157c32f8b10878b14f40e2869d0d2e22f430a896d18a10de6031815f0182008c58c8035162a03fc18588271412229c5028bdd1d6a27fc4bc8037106e587c52180890ed21dac1bc81c9112222d44a281c50392207445e8b872ebe1fc420b869d0d2e0f121bcc0c10ea6057c19480ff0616209c50488a7006e11bc238843107860fd45868f9510aa17ac7858b1080c7139c0af80c100462c6401a8b1501fe0c2c4138a0517ba27fc669961f14860224189830d06f21f9ca718ce909ea22ec47f8337108a11d403144f589ce2c3c0af80c101fe00dc0cb84570bd62c44225880a86f30c541868313103a03fc41389ff12f2334c51786cb03ae124c10588fb120222e44ae86730bd62c4408f8c310ba1074e26180c100462c6407f830b104e281475a80370ac2045c9f98753239e0d0ca2f85df27be1ee20afc0c100462c6401a8b1501fe0c2c4138a0517ba3ad44ff80372c3e290c044897b218e16cc2dd8b1103a60de426184f509ce2c3c6df85df17e21a249ef84f9022e1ed42cc875329c6426cb57822d15ee14449ee843102bd13e6266896312ce223cbbc889c89eb022401b85b31622030407f830b104e28240cb81c50ce6115c2fa92b9161e2c34225cdbf068613d21bcc089006e16cc58885bb0182008c58c8035162a03fc1858827140a2f745048a4319d21ea42fa8b0f1b7e0d0c1bc844b0ce64ae458684f5a09e4fcca2f85110f1a1ee2225c0c100462c6407f8035162a0c2c4138a0517ba33a43da8ce7148621121bccce90f6a339c0e2884483a7022401a961f01fe03040118b19162a0c2c4138a0517ba290c08085e50986339c1bc815f904e27fc4bd85bb0b66431c50488a713fa2e9c669837d047622344ab815f183e1b3c3b48f7a82bf0df411d898d02bd00de185803501fe2c54060802316322c7404480371cd9030607f8035162a022458b830b01822c7412888271c9627fc31a864119a62c449058ff08183022401a830b018221f43f18b1701fe290c41389ff140a27f4504893d17ba2e9c45381d3103a16cc58894571e462c341fa80310866318c60c823b079a11a44d58287123e0c5a0e9c0ff006a0c2c41389ff162e02244f880c110fa074c2898b0c83a70f0440540c1962e03fc58a961f14862c64758851b104e538c51789ff140a27f40e98cd3139a3ad40748ba700ba2b0460588351b7a082c28788fb121e22e4446828f028e10d42dd83370146041c06040318d5a00c4a6f43b38d5a1ef46254047843e0b6201ac0350766011c3a9836287671e3c1b14047861603fc58e8089006e392a01cc6e90dde1c34509403581fe424c01a80ff163200e457b8047061608dc2254039809e0eca01ac0ff09ea0c2c27e8827163202244ff8a0518ee3ad46418bdd09fe163c27c84c309a6391c58b80350ea63d7c2ad40358d6e2c6457b831501fe0c2c0448505163a00dc0a58e6b221200e49f993df0069141657b802f03f6494227fcaf71632337484d87530f523ac435b874b0072284c017814a89fb03fc3868fe70a0215548b591ce89eb03fc25a91ce89df391c77289c11bf6334c4bc89cd13ca1b343968c0b106a44843f7850f023e075402f436381fe0ecc2f585f506c5139e2fa80fe89c716cc93c90f487230e541c881f082f31fbc2a087f080bf0b740bc405d80be0172000c32f0001137e03b898880071d5c00144dd80e6432a26dc5ff0cd113562ff8664803b17fc00e401f8bfe007a25fc5ff0cc512f62ff852c895b17fc29444ab8bfe14c20b2c5ff02c90276318809c893b18a404e44918c5a0272245d523013905560aa809c890f195404e447b8cb2027223bc65d01391196313809c82a3054404e44618c4602720abc157013905760ae809c88bb195c04e44558cb60272229c68101390e3e292809c86eb19f404e43598a4e027216fc51f01390ade3ab87e30f5616843f689e3139a1184044803305be278462a885d0cee354c1ba9281071e0adc1ac9608805700ac23b4175872205d20bcc2b315b5018e35289c280bb01740314015887a0052000c00102f10dde612837688a3206c5da444fa63a1ff2216c64124e1016631d8058837b00ec0de4429872236da20fc3a11b55106e4da811887d31c1c2734309a00e0c22142c5b3050900a60148ab487cf10743cc43e580562aca1f1c02b15450f7e03b8c00805b00b454d43dbaac218121ecc6bd12a10e9e35b83a6877f0e249c543bb80562e521dcc6bb0c490ede892815880fb0a9c03e43438cbe32f20b3c34302cd0c963c4832482c71aec0b143b5acda1b521d9d19f01fd0e8e7ec81e887275a7436a437b9f8a02621bac5f503d90dc6254921686cb18cc04e436396221ddc58743618eee12d47f1435b963a0e840ac434783223544098434590160c2c36a80ff1fda0fdc3ff8e03144228a449e88a704ba0f345d7846901720acc19dc1db227d024e4a3809286630fdcb6b4005800a45da191c0050ad101be002806e861f0014282430b800a29a2182c0050ff50bee0028d2e85f3001465542f7800a5c02167c00517a10b1e00284de8587) (ReplayFast.packedGroup 6 0xcac94b80ff14460bcc6fd83c686e313441b883c79c0e07c21e2c9730bc50f0e18582f307210de6a0d8e8686eb022420e93bf17121a1474e81f103220dd407786d909aa156427d4375862a29440fd93fa86a7001442e43398eb61d6444f433180ca27643bd41db865603fa0dcc0e322d604e20afc81d0ce24cdc42e400983b60cac0f4815f0012099c2df860501fe06e407183b12afe07c2136c45500f106e60dc86d50d8609b43a993bf083a07a40af800903b6099c2df832906d20dac212809500a630b4198807908aa007c00e86d880a751c4546805286630cdc19a832906d60da430281ed043a0b2410b81f127fe1b6416d8473111e55f4175cf8b193622f204ac09500a649fa0edc15f04ce00240ed815f0c0a00140dc81e90ec20bac33a8867144628846fd89cd27de18142da85b7000a07a40f6823b1126244c9258bfd0ad623ca175c5b50b6e1a9c121876103da0cc433b88671442273419c823b11260baa19cc67727dd0cc60f689e72c1e36120edc15f0c0a06e400481e90ec21a9c4aa8a23252e18140f48005187619d433b86a712f627044aa89cf048610fc45e891106620a3c0ed8d84866322f44b686a717fa356423e88f2848719c48f541b9801207a40af87610ebe06e4121432f83da22f4161889104022a220dcc6050cea19dc33881b903d21a9c0f68437000a4a5c5118a2112aa1acc49e89cd0b6e0cbc145828d05850cbe1e68d5907f638d217dc45306ea005a144c44706623412121c1e90eaa1d7c3b0815f001206e430286a703da0014a9884471446288451492ed1bf624f4453828906923a9c17d8243121623c448e889f07f6072419c83cc84870a3412142fb9eb22a0a144c6a72a62288c3598929088e4bb451487610ebe07b407f828911e200a444f840101050a26353828d0402090e11d88cc845f17a409841d38bda031a0dcc3c1058d06aea98844714424bb417a893d219216ec44f8e81079902160dc816480131b0c136811903d2057c3b0875f0ea6002422e8085034f1754061c189018617420c4c49d2d560272061d10b1e025d3c24840c188ba027417d813b28962182042c45d10aa0fd40f493bf0102517a041c0ff06164e22040c45d0c0a1a9c36181ed068617440989199093a0bec1ba8453002e0b6c6d48a2921aa099c18588a7059a11aa036c45d03d236a433682fb092215348d685da80131b0c136811903d2057c30287610ebe1d540f687530ce201b40608009010a10fc4328a231442289c514893312f222a445380810186020c16d80170c0a19c421f8865023228a44538a2312521b540f486a7018e05bc9df841d067a3ba478582c924fd030e3028671087e219451089791452229c51388a9144624cc49486d50d4e030c06381190c0a543c0b793bf083a0cf4774884126a505be33881ed01fe0c2ca228001175e26ac45940c3810a07b4041c115039640042fb822f019611ac237816f1a523dc2040c6050ce210fc4328a21139a25e451186d503d207b431a863d277e226c45980ff11d218f435380810c0e48940618954810302043998289135607e4121895480130304361826d023201b436a815f0c0a19c40f487610ebe1a9c0f68753034e143442e8a23144224a44e68733010618d431e8855277e226c45a83f501fe235448b828f00120cbc0ea834d06a60e7c070408383d219c442e8a2112f2143404186d503da185430d81ab0b7607240c441ab83d214342b0867110ba3384510859512f22734098861b0e6604ec141834328be12f41f8811190425a5c2688110834f030408c806d0daa057c30286710d8609b40f487610ebe1d540f687531b52288c5148dfb114e069c1668ce103a608bc2d1897f130622e44c381410bfa110408281aa859b07240e28b9683a7138467441a783da18d431e8855277e22d444883f501fe248c45e8441038a1b9c236838b062d03060af80050c0901b60af860500da074a03ec3cd07aa123c1bc406d82be181421b83c10ce21b0c13681e90ec21d7c35381ed0ea624f44bc83c300da1ca420b80c10c6a182c42a83f507a101b60af8605086e19c40f681e90ebe1d841e18865144627344bc893d07821b0c136807d0d4e1d4c39983c505160a3431a863d00da07e442a889108e6051c1e483c7117a069c166856124ca04c42558794878725e449e86710f821f0c3928723078618f444888bd028e187c40e83d48183186406092ec882f207430983d4878b1ccc30a828d0b7201b21e1c7c10f861c8c30d8147028a2e5a1bcc14711790ce6236828b062d0bd64bc893d2372051485e42cd8ebe1d8445988910d4e0f341e7872905160a340a38a77135622f424a84c50905069e30286d5086e1d843af86a703da03fc19681a7059a24f41e68de70e4a182497642cd8c0a074c36a41a7886e069c0e9ca211b45069e196893d12f20f346f38863051a16e453b415f8d8601f4136875310fa057c08c8f2300de367a0afc0890d8609b403e887d0ea616fc2d980e30bd2144c098815f10e221cc5f882f5101e1c4c0d3415f90fa199c3e98c68822f0b3453b8d5f12c5030636a833900d501f60f481910eaa0262031cf69169100de0f48757032100d607f8a43011200d458a80c100462c64185882713fe28144bc8eb517ba057c2738b0f006e045c3da866f0ed21daca718ce903ba074c2b584cb00da)) (q (ReplayFast.packedGroup 6 0x9e0f885a109b207b472389c7139225a445488a709ca04e42fb80270096347445688af01fe0c2c448863d175e1a8421d866f1175050642a83d70bb1019608c822f008e181400481b3011207a435681db03221d6c3ac81190c6e16cc3d5803702b202640f68753061e377c4ba89551382278c4c78977139e038c03285cd01a2050433686730cde0f140a1833901ba03fc27d833f096649920a1c4d90b661eac35688e312c222e40a1861d0a1e09ea0a1c611264a14ba0a0c0d1011218dc2d981ed0c2a482409d80b302da164c0e883c506e205344a380cf2d2e1b52032c1e9032213642d986ad12ea25dc6ef89250c6e1eac04c81ed0926172c12786152412143c28684a312ae257c4b08065099a05040a18701117208e4016424f83d206443d5866d0d260f1435d84fb07721bbc07f81f104e61fc40fd824f06a109ee2668e4683b7011c3028009002206cc3a981da83c32dfc257932116fe4d642ac84db2cae061c10d809283b7022404c804502b218ec0ed877704f6078438381710372251cb96900284f731cc14b969704f50a5e5c4873f01fe09941858a7883b7022402281590c76076c063424386d60dbc1108214808b21f46cb806f1d3900460f486ad008e1814044800901321d4c08c85b3008a056443e8d971d3a064c26a85130daa378c66181f10e0e0042022c1b3008e181402280ff03d2011c30280890366002404c8765023216cc35681ed12ea25ec271897712620fd41fe84110daa310c19e82430d0a038a121c1190c6e16cc0f681f1072208dc33f84ed087622e444088a0808b022408c81e90d5a01120a6c0890c6e16cc3368bf1241218548dc82db028e2202023c047023221640d98009013207a43a980050802090c0a6829702b2063401b864905560c7419882fc8557046442c800503d20264121829702b20fac3838649031a15fc18f82ab06060cc61fa833087d7026438381b886072164181833184ce4e8a181c265067a4ffa17ec707102e15fc407830305fa0fbc1f58157104234b41f442978d5a21641f381eb0e0e06e415c866d05f636a418e8a21139a0b14198847708aa212c03c821f052e0b62198c855013a517c2818ae30a961cccb4b881105060c0c1f942c588c2122c42a86b92ff2517a15cc70703720ae40ab848b0d722b8c37483e90ab2127215cc70709220d9423b845515c614acb5380790af20c7c552414d801206cc02384010486001408c81e90daa111c12486ad10b202640f68753082e2e7c41b8a23144228a43598955127a273401288a7084a05341fa83f7058a0fec42a885101fe11dc22a81eb044201e43f182d906620a0c891414d888e3cac1e6814d05160ae414687591126171c4f686750b3233820a6c5b7079a0f3c14582b9051a23c4449891b13a6239c18b877b08da01840e2814c884b20dc3a986350a8e192c427885503d60fd43f183cd05720cc220bc1590c920a8a121c1e904860462200c00503660f560f8885904ce08dc1ea43e7a8b6214422a945e87ab0e44700439f80264dca0dcc6bb1e2d06ae06385f7026105c635c84af0dd101b62fb80c6808f00240f481b3082e01b40028d571452229c5138a21139a25e449e8a231266031c0ac809910b207b43a98267008e1b5463181f11a3a03fc18590ff262613c45d783f709da34ec32380b9047611a41e6872902e2213c0f587e30eee0cc418b81310a82246c55788b90cea15da0b8c6ad03da18d422e83850ce2185409881ab117e2abc2a08576808f216413386ad02b202640f6875307ce1e6c07f830b03d62ebc69d8bc70fc60cc40f885332246517c1418855008e3c2a036c41702b2002404c811500da03fc80381b880db2164036817104ce3eca0b8c41702b207a4004809902e210fc0e581ed0ea60f54200854108ba19c40028ce080db0e7c36a841702b20d2408a8753129231540f48f5708ba01b4a30439f83d20e7c0e58424887f0e7c0e588590fc607ac3cd86d5084b10dc1fb8d9a82e3105c0ac88590ea618d40b881eb109d05c600481b3082e05c407f854703da1f8c1ea80ff073e072c0f4885904ce366a0b8c54702b2216404c875307ce1b5421b948103d60f1c212817102fa46ba212c7e303da10941628330884b10dc0f687e3078e0cc483982b92699105e0048099036607a40f687650ec6105c31a864f1166234c2128115037110962df81e9013207b4063842501fe1ab46ab8a2312aa535c00d441783d2002404c81b3082e031c21280ff1a862924507442590b207a468e81f1000a099c1c88f1a882f00dc004809903661d4c0ed43d18e0e0f421e3c1150195076e08a813923223abc06881cd01fe09941cf92ca8367002404c875303660f1c0ed81390372464480381cd02b23abc01b440187ea103442a815887ab1024205833087a3088467b845f0de10f2625a85d109f62a148038c8700ee136a1e3c0e3036706cc08c832900120264163832b054203fa1bac4b72abe1b94111899a854303cc411845f0bad06ce40d8329001202640f487530b7e17a409883c701120b1c19580ff05e60dd45c48159097e00dc38283790a2604cc0b18129128e0cfc35d88e082c7178c5c4808910da2fc434384ab03660a840b141b3a0061b6485f80cf02a601e4756835682674d146908133078a01d40d943c78c0a002404c85e90262001440d81e904ce) (q (ReplayFast.packedGroup 6 0xdba07ec05f02723f84138406b80be329ca5f860500d603cc9ac863508ba3c2c4258dc3273219c40f88a23144224cc4bc80fd18c61b5207ec33d053e0f7c7fa813b025a50e2035d4bf04ce181402f877f0fc6409c0f682d7018e072c035845d1e164e6433882b1144628845148933114e11bc07e82c7057e346c8638f71085216ec11d811c81fb1dfc1d28ca710963c2c19e82310456131c17b406ba77e55bc42a82c70daa0fd4839894b129224f462a83cf273204ec16f809c80bf017c30294bf032200240f4902701320b5c1258f0b084601ac08a80f305a207c418a80fd09b200ec77485d703f6124c36989bd19a6243445389e304b6355466e8449009a16641a040fd832207c418a81312ab6361a035c24b1e16108c158863500be1814a5f8191011207a4813809905ae031c0d584d9037a105c16386d5086638cc0f880fd175a1eac33686d508660b1c0c881cb03da084411e823b00d624c44a589a71b1a11ac350810507f60ffa035c6d5086607a400481ed127a273456088352192142c0358fa50205105e6df8a5927e62fc4a32424ba6b2092c1b3c41724c9092e02f8605204e06ac060c85304e2030410a8fd2818352fc07e405f86ce33cc8138099032207a421e8bbb144227346058a29114e25e45118933127230d40f893550a06002442c82a903da0b5c2df81eb0182214c22e8f0b00be031c0798d9880bf143c286850b039617dc2378fef0496017c25040c1887a07b41fa841d08d61b9c36a81c903de03021b3c41908ba4e645118939204e00240f48099084a0d9c5bf4425883211749cc8a29114e28844e68f0b0f0e10f4813809905ae031c0e5846f060e108c0f48009000a4a04753828303e208746a04419a04e0b5c21e81e9252e28a44538a23127200240f4809926b2031c0e5846b07ea215466880f50bb20d9e2498fee861308dc0f840778f1e401cab783090d36215403a807706ce404a20bc34302710ef6a4694388743214c18cccd103d5025604a801e85af032ca63839085a3108c6cc42cb9ece2e6c5bc41c7838e2a4a14ac67119a90a0637781fb0bdd09de05180e084eb19cc45e424d8872164211fc3a11412229c5d782e284332cdc0d88ece84230ccc0c881e908661eac5f040fd868606f40939265043a0dbc01fc0fd007d049e3d083b881fb36fc1a185ad00e60844048821917b208fc20b812705ae212c07e4127861600d404880d10d1236fc26c80890b7e3a84a5d96eb024e130c12690372d4627fc5938da715f1093683581ed013207a400487ab09dd049e2f281270aa508fe07692651fa508461a182110502499410e81bd17b213447ea827506d100fe1a18dbf10fa16b42f1823f042218ac9fc94cd007d08fe43e823f013206440f4800903e21eac56a423f90fa178c2ef84d12d720d0c6df85ad047e55549328217045508fe04885e30bbe1344b5c807301a2022401a830b240e5a8c08781271e3a007428083bd09260932108c073052a0a042f192072d72013c78e8129042208fc18c8276852b1344335804f1fa90a065f8831908320a5420b40fd86860ee46df808922d617446cf85d510aa55bc24984a701a20fd4a2f8035095a03f4140830b17c60932140c343077217542e884a7011236fc25680fd10aa0b4416982cb28be55bc6cf884f22d601cc0c882810da903f6b69823901f90a0604c8035094e07a488681f10832178c2ef953b240e13ac094828088332fc443688692dc6105e20c8d9c877301e478585d5031e215211cc68917e236fcb7f93df2d5e14420ccd16b096a46443868dc90472066434183b90c6a00249ed81590f3e1ae48b9827d2d7201e42f185a90dda19b4134976110221ea44348e4f0c0910067ab860487d731ac22e885903d6327c1ebc84f10a60b5c24e849117e63e9a1b8c38f09390d6e41086bf0d7a12221a3c2df0e9d0cc63208fa0861b055c181900f09150c0e1ac86bd0e910bf641086bd09160fc216dd44901390aae15287d70e950a5e4d591fd112509ee7c8864f18c1093e3a4936b05be01e211cc199025d08be36586d30d560b041f140d583da22e416180d5113d076e2b2885e8367055c248414d85be12720a1c7a9280904be32991910e1a4f6c35c96b90bc619b46e481cd096a174431a812f1dce21745108c772cf205641ad8cd4825f372432991910e1a4f6c35c96c50986031425a80a5039a20842e880d10d06050c3868033011200d426d80770aba3ebc0658e750de2202c0fd8351025e24ac5b58b7117ba391a0a1cdc90ca6464438693db0d720734062882101a212d42e88753001209f4378842f03f600cc18580351cea202c62f406d89161242032c7071cde07c2023c0990e0e06e437588210d72033a013c6ad198500260f487530012026435681db006e06440ac87ab00ca009c09884b500961ae40528046809712d40c88aad0dde07c40fd94fa808f031c8b5865f070a07c45ce9191086210cc36a9007235a3a0a013c1db03221d4c0048099008e181401b815903d21d6c3ac8065004e27946fd8e47098607b475583b3059a1eac3568e0703e2136402584af0285009e26c81e903221eac875834703e2009c025c04b0ba20294b1b8f0a8097136409c4027861a1eac87581f1011207b424984af004e130c264859d009601b20a1c1390097179468e9003020203fc6398df10da9) (ReplayFast.packedGroup 6 0x2b68358b8c80f70fdc6a69165040226ac4468913119e5c742fc91f280ab024427b4007808601ec0218007259e413c09c8d5b00aa02b464584850d0e2802056d0030bbe4f7c5c5408187962f7c2764055a59e356c82785d11b262a14785884b07b24fcc0db400780aa04c40219457032202640f683c1001a00d4044800903d20aa43d58d89000e0c2c4f289e31d6a0824100832b11f224cc4e689ab09da1cbc489828e80ab010c02a807b868636fca2f93f300f64b3c225904f10d2115c2ef84d1015901ee1a1945f1b7e515c0448127097a044420b4055801a0c2c0219457006a02242df882713fe28146698979139a3ad465095d50272015483583a30fb617d459d81b104321b3422480778402162202ad2cf209e356c1888f0b0cc2197c425829f036e033c9f983d91b25010e021805516ca0034a998fad163e2cc41fb807b13fe335c1a780d10c0a3534100847f00661f8caf1824914d61754157845c80ab010c00685bf00aa01dc18580b080ef0204006805501fe010c36a83f7086e11742ea80d100ee19b44308a231252020a03bc45d0ba2129c2ea81a70686124409d95bb018a1f640a890ff0d7e0a740a14055801a0c2c658939900aa00341858dee80ab11742ea8043001a1244add8e712359010e02a8605106e010a02ac081001a01dc04c834328be015496780c103d619c43bf83b9053e046c51086a501fe0c2c195816e8237218442e84310f521ee202ac08100ee00340f482a900aa19c46d48a23145224a449988a70ce207a400480ff03da0c2c1338baf065629c4a228a390b76001411d85930a7d0156006845d00a9044e352944480ef382c9cc8081001a1174060805580ee174402a85d480ef32f42ea945f01e201da060c45d259e07ac3bf885501fa517a040c08121821812040c081001a0304091830b001a16fc058c6710daa10dc07f83f71a0a04740898a23144228a43ff893305ea229c05882770c8e046a091c00d0102030418585f521b62c82060c08108ba17542e891990311020641b80c1001a02040968123013204e408a80ff259e07ac3bf830b04ce4e641958a2102ca14cca2f83b9053e1a940b7d0bb1d4607c40fd82d882cb0c2c07f93991452229c1958a23125228e42df86a502dd04b6040800d0b7e048c0988099001207a41548139022a03fc185826727320cac5118a25145224a44538a3902de126c285859b0c721522091c00d061632c46828671010320dc04080c18c0a010e2fc804281031174060845305f604b43368123013200240f482a906a6288c49c8139001a03fc22e85d50ba203c424980770da20fd4a2f82090a660202096c45d259e0a940f583bd0efe0b7ca304123801a0c2c22e8def0181047e8d693a71d0504760419039124903f616f809d01db0c340ae948c819f46649b0874e818346fc24e40858ba216ac25b86e128c101568d6810e8077063c0c2810f0bb1003600692650cbe4d6401d403f88d211ac0e181c680770d9c006c055001a329c06080f30076022401f8f0b0cbe211c2eb84a71b7e3c7425696fe8077030402a803b001a03cc1b78ca7007e117478586610cbe07ac10b85d70496129c4a380cf010a05942f081ad0a2d030601f90071e1601540ba800d007e329c42383a500aa03b435e81bd1045017e19e807f08ae295201fc0fd001b015400694bf204e00fc079803b1dd2017c78582170bae129c6ce405f807603cc08e885509be1e8201fc03f001a409ca5f805504b621542ec84b1094e04b43d0403f801a409ca5f808900aa136402f82d7069216fc06086351e16197c158906b1b7e00fc2d681bd10462eb4a40866d0ea60b541158369104e092424689ff01da334c4bc81d1218a0dec36686cb041624044ae811f0c2a16ec2dc88988183003481380c100a9030e5af8b011a2236f2006c05505ae20dc061811501e600ec23c8ee9001a3fe40fd812308ba175c2498271057e010c9c28ba900f50afe8358c6b19ea5602138c43126a63f2a091d35901870154061800d0246096e78581758bae129c096d3210409048e06185d4821f0274885849081870154061845d021e017c16b81232b2232c40ba41238f0e03d41a18079067a059c2638d3f045603b438984d117b2169c00b8f9b0bbd043e02f82d700663b9c14a40c381ea017c16b80950186209c4fe8c5502ea09fa03bc85306322152006c00d00ee07aa081c3eb006502561d093be80ab04b4785865f200e02543c68055020604e202ac12d1e16025465390070cbe19840f5813901e60b4402a8b7f0976048c087835684970cf47ca829f07be49fca87801f095a0ef2091c6bd291a4034a02852302450256096900700be0b5c04a94bf02722dfc249882713fe334c2fa8218812b04b4803865f0cc23c2c22e805f05ae04e407982d116fe12ec04a88271f9627f462a8ba718d64e1204ac33d2abe02541ef420586de085c1b7821d05ed05d633884a4825b4d6409c411d81e6398a07ed6db07c101ae2b385d880bf01ac0c8805f194e409c04c81ed05ae07ac04480fd01e64d64785865f1096211c6e182b103e20c54081803b1dd2175c0fd82c9094e1a945fc82370f521edc3da82530e9a320c12a84ad129e27942c194a3086205d2081cb7f233212ec24296ff159103f602f8ca701fa3c2c42581ab037a208c081835b043a0852081cfdb040a))))) (q (q (q (ReplayFast.packedGroup 6 0x1044a3972c80df00ec0068051000e0114021806b0272500c35b88230f0a46942ea8de301ce0ee402091372da501ae35b8785071a12bc0b883d9014e16bc0818bed234a1474a2f4043807604c40038051008a0644044800d01fe00240f4806b0daa0fdc35687ab1b12278c49e89cd008620d47fb928100de143c285828b050e0a340e4863d028a03540bf406b80a2022401d81e9001204c400380450322003407f81ed07821eac0d58d8913ca278c4e6808525023c2c158830b01f60cac11d924b015a27c2028c00700d601443c28eb90d6e3abc0f5406b8076181400680ff000e01443c28eb90d6e07ac05986d5065a0fdc21b806b1b46288449e83cd05061d3c3a594670ff205c437484b7095901ae006803b01fe02cc36a83f7065a001c0288eb903d61adc3c2860508ba46946f1806b095e03040f8843718c60f54062c9310f5224f441940c18d6e1e1438383e92ef606e40aa924f09224e34a4b82fa8167001c0288eb903d61adc3c2803b0c0a003407f80c1065610a40f887072ef61ba410f84b71e1652da028c03b0c0a003407f800903d2014436a832d086e00145cf86ad21fe14fc51189550276140c309845d0139014601d860503d20034059830b00a102ce01d800d01fe3b340f8405180761814003879b03d6001400481e90d5a1e3c0288f5714422734396800d01fe1c1c0b881b9015e18147ab8a29114e288c499892903da099c9898baf065608ec51c859280a30314003403b801a00ec01a830b000e014405984b501c204443c286b7005e2ab40fd882713fe281466b8c831a9a35f2088c007007602cc0708051001a00d4185812f02224644068880b18fa2ca4a9f8af8822304bc595832d07ee0c9c57740e19b2e3a743c78f0b05a614e2059c051001a00ec01a830b000e02cc3c286b7104e27fc66b88232d3a0fdc27484af096e010456e8be881670144006803b006a022418585bf104e27fc66b8c452d3a17d459c86ad015310cc0674051801a00ec18580070152014425a802f03f600d441389ff19ae3334194832706a10146003803b01521e6c006830b01663c2c330865f1096515c01a91911b7e105c9f9832900a2047a059d16b000d02a6003800d00760c2c088800d000e0c2c01d80e128ae00d404485f516762ce46fa8a0517ba02cc723865f02ce130c09c8deb200612f405440e1a8ae0f0401a85f50ea6292c59d8b391bea440c356868f13fe28142cf89cd1d6a2f742d280e1176d0446a2b80350222040c053949482231adc3c2885507ea517c25b85d901a20a02081c6b70f0a0224785865f053e1374a779467095e12b2070c75318f61cbc0b4924b00f7243c44f403b800e003403d878f01c200ec25a87770a7205041c281e521a500ee01d90c1001a0c2c65640a183f65dea01dc0e10142001c03d878f001a0c2c361845d10aa0fd46f1882713fe2814504810319ae24f45ee88a716822cc4af195331a9a191c12487070ba207ecbbd803b021e2db403c813b00620ecc15883d3117607544974103801a038422e800700f61e3c42a8de313fa3154081866d08a60bec252948d0d6e1d2c14c83b88207124424e81851dbd0386003807b0f1e00340708eaf0eee14e4410919106863724509869e81c343040068007061601ec070882713fa31543c7867110c2217408884310f521adc08d97a70e964daca2f842107ba040a088c0e11eae0e8a081d0131f3a1c1c55f40e1800e01ec3c780c588ba02ce42a94a128bd0286003807b0f1e00341b1407b801a0c2c003803303d601ec75c879b025e3b9c5e7816b19aa0a543368a2d07ad01ee006830b000e1b0c2df803303d63ae43cd807b086e028419683f7187e040c5118a21145224a449e88a71a9a0d3c51c85f91bce0f345d781d5041a02cc48088d701c10286006909280f72ca459587ad052a335422e866d07ad01be0f6800903d21eac0f74043828e5bd2003c07b001a010c01a80070daa026404485bf061601bc0c880a12806044449889c11b1a031408085e5288e135a088c6d508661a941fb832d03da334c66b893d12f6594c1a6825d04020442037c87d1e4601bc6cf8edd0ba902860f480090866026435283f7065a07b40c8821101021eac11d80a1129627044f1864708d22ebc5d091211525028649e89cd12f620d40504111828a052421983f70b72183c3048a77012e167c8e189b1200101ee003800d008600d404485bf061601ec593832d07ee209c8b289ff13fa28245d388a70221003e0ec886f001e223c18a89d9170e1fbc0bc877882232c9c66b8d4d065a295c8e680cf1472028c22840cf87ee0cb466b893d218e25ec6a6834f1bce0f342dd814503aa17e444b88d529ad028645f902080f7001c006880b0616010c01a80890b7e02843909403104e27fc5028cd319ae24f45ee8ca108fe1a944bd85bb0b7201ec1c980c581120d0c6df80c5095a14443c682392dfe178c9d68016818b36fc0448343095a1afc41181f500821d442618db8815b26ac48940a1800e0034405830b008600d4056882713fe335c6228cd7011216e42dd85bf1412229c05083f71a9a0d3c100889711aa353c058c1c91129028650488a713fa2e9c5028bdd1d6a335c23f89cd12f2334c04485b90b7e2ca427680b11aca1d543d588350bea3d6405040b1811216e4595887d1e460fd497d8207029d) (ReplayFast.packedGroup 6 0x38ac0aa892500ca3154b85405d8d6e1dfca7883a70e0a3f7416f95f32ade41ec02e403b808e026400381190c0a00443908267007603fc185832b0156011436a83f710c20a245118a21145224a449e88a70d4a262c8368a391e560094b9d4045807200443bf8095002200e43bf80ed28be476402280ad193a0a9417e9572815b517c1f7829f00ba2152055c047007603fc195830b04ce026400381190c0a07b400880390fc619b433a867701661a9402286d50ade0fdc055893f129a288c1e68469173e0ba41598ad30f9d01163bf80ed28be01941b2829f06b23ec201dc04704ce181401c80110efe011436a80ad070e0e44065803b08aa0b7c42a83f50166218416d8a20816719b406e403b80761dfc932956f08ee01e418f82d1043a36c41b482d90db22084b7c83591fba09e2056c0470c0a00e400880450daa026435282c704ce001c08c81ed0fc6038c2f48131015a21848238a23145224cc4538edb20ea318c276823b020207c448583b1009e247409b81c1008502b60238007023217a409880e30c0a00e400880450daa026435282c704ce07b43bf866d0d2a19d433b80dd01564994ab7894d08ee11bc03c83071b620f12055c93312aa279c76d409588aa03f2032c0dd0922017623b8078808f00e43f18007236601742f5804680bb001c8d9843d0022001c01c91b31c161dfc42f88610f5219b418180bb00da11dc22a8079049e517c14f82fc80a319d433b805c808f106c21e839513fe27f45048c55174e229c59192f31fda318c9b88f890aea00f445c80c0808b1dfc076841d277e51c423b84552585004601c8007008a046400881e90bd21ab40558045007202543c786c304ce039c5118a21125224cc49e80ad0daa0b1c02880ff061607941fb8de722820d341a7813b020207ec068804680a301140f48605000e04640738a23015a0b1c36a8095007237ec0328a29114e24cc51082670f1e01443f18249044233dc00286a3104225ec05982ad1b8102b604a8039008a18140738a23126624a406a80ff14e202b418440d5812a00e402281e90c0a039c5118dfb00ca001c08c80d503a5039e02280e18c0a001401740d58f1e4efc23b845500f2088c1568a508183072c48d8042815b02b43c782b90e0e06e417d82c501822154546847708aa20841f440c187ea212c4c5810f216502f64108f4d2d2d025601c8007008a046400881e9055202542f480ab800e046431b85b30c0a19c40f680390fc6099c4309047288a288451386d501fe25e44e680251dc222a420e82852412185409d850f0a1a51c4447828314fe1f0c3974095808a18140f48099055200e40038011023207b400285ed04ce00bc04a8ea71446288451485b50b6e170449c8933139a229c368928103aa0ad4485889315062364489838909e24c4c08486472495025604a80ab01fd02ce40e81ed018e032c0e58e0109da010c11d890b123902ae3029193005d025630280990072001c0178ea7144628840f88955139a0ca41639281083a02ac14183f102ae30b404a820504d901160038045236502ae19e841d076256fca48836901de1154a5e409f93ce3e3a022c0070bd6011202ec087059a248c02140458e76491201cc007006607ac01c809f023201143c294f1109e03fc31a805d078202b42d986710345017601c81eb008a1e144278c3d032653c404f8007045202cc2134045813e03040038119032207b401c87210066026406a80ab0c6e16cc42e8ecb14462884512815f017a24e44c98dfb191a25e475a8ce519d6173430a912100ba0774022816d08fa2452055c0d5013e00e439081eb006600ec05586d5086e0d12055c03903d602aa06ac09f013203040038119032200e40f580330cda19c433a8677007603fc06a86d501ba038423b81b281c3517c01c81eb1f2d037622a814c81ab1a9421b8b9f065a0fdc5118a21144a255449c89291bf624f475a85b50b6e594c67283cd22420b9419740c1813e06443d9803281670b4c481409f8066027c059830b196502ce00396dd006502ae777847708aa517c7cb409f807207ac0198007007619c42f58f772e8900ee994847708aa49947cb4039807200240c8803319e607ac0f4803b0156289475a8a21144637ec00381190d5a07b413380250d5a36241738e47013e3d642fd40ab88022e7c05686d4807700e40f486ad006633cc0048007023206440f6809927a60b9c01d8a231442289451389391bf6273475a8fef1ae21b347238bb725023fdc80887ef0b4a075491480ab12c623f4488896d112223bc105924b257a037420588c4807700cc01d8039800e00cc2f58038815b516c1f3847718f5025620e809481430cb41fb92031a99021662a8ba71a2e326c629937528320df445d823b0dee1bcc279837680df1c34050406b8daa0bcc028cc6303e1012e35288b909f223ec24c8398808b19e42b58614808711bc15e846a808322f445c88911576127c767403b9dce00ba01cd307248900be133885e801b37ec2708e46800f014401d8007001a03fc022804100861e1435b84b500721d2c22b8aad005e07ec3d481f10716065c0c88aad03e20c540f6832b009608dc1298907120a095466b8ba713ca48cc53684ed034a1fc2021c191001207a4097929503e1010600380430d6e0144411800d007601140358785280604e4037865f074a)) (q (ReplayFast.packedGroup 6 0x7c3c286b720aa07c4386977b0dd2493c78484b31b7e12b200fc43307ee022408c8637065616cc0f681e9003e1ab4013403b800e04642f481310022038c005830b000200d404483c1008a0cac08c85b303da00240f4801f0d5a1eac4988ddf11f200ec276892513a241b47fb804708120ad44c540478a16220444f843b121e492c1be4041801600040088035000e011c4058f81076a10cc1fb80410bd6025403792fa808f0004008800701c63e0402080458f0a1adc1558bf1133901067c080e30bd603e4aa1806305da1c3402784c31bd6154a01dd7890e5d007644888b5049a22f4480837d04660832000c011001600d40448007000207b408c85b30c6e0074011834b03d20aa436a880b08660fdc00f802788b2252c34a8d4e803b04642f485ed0132064401386a5011216cc01a830b06560074640906c803b0074195808113c627044d38931011218dc0f6804107fe00ec33787b50d4233a43f88463098638fc1bf4041865627044d3894b126218dc2d98673038a10ec6aa86a106fe1fa43f581a1020e33a43648a8f08fa26cc4a98616807718dc2d9804107fe22f445c88bb137624e44488abb11b6229424f88ed0b9a142406b918512dd009e01a86a5023202242d98d12803f0cac187401daca6316c00f400180160044003803b0bd600d419585f900460c2c0448a4f168a2d244da89ff13fa281c6698cd712f22e9c454841f1eea13b400e85bb0b720134023802700c2072400084f3111e22ec02f804a804f26d44ff8cd7149e17e47c080e3008a009c04b404d8c0218243038543000207e200ec9b5006a0cac00e89fe809716643504047936a28244538a07115227f45d380890ce6071421d8d550d4213c43f4810118820bb2022c9b513fa2e9c19584ed13fe335c5a48cd3083e28145ee8eb5149e136402285330ed244845178ba11d9e2e1c0fd93691176124c24b844f009e30dc26686fd045a1ad405784d107b25872022c3ff140e22a45028eb51122017c5c386a10fe2118c233823e8077002c1858011006a0224003906b13423e0426c803b0b66293c022841b069627fc05483b4807700440058035065641ac5c7402787ee0ed200fc2090812262a00ecf7512f5002e0088089000e0d2402381190b66002c36180e3022a17a409882f303e20f0c11b801d00461adc0c88e87062a1b540358a0d126a0fe46618c830d623744129804d041e23f4456401d808e0044003800b01c604642f4813105e607c411b80890b6600240f480270daa00ec0c8875d04e5002e02380990022022400381190b6607b41a4801f0e42008c0c886370bd21a9400e86d5058e10cc6618ddf12ea23e44aa89b3134a25244bb8bdd127e0f2c02987690ed601547ac8ce9022e002c265847d009619cc30a40558f6a1f9c3f282cd0d4211b4247805e80a71a942d98955127e23e45ee8ddf13c226cc8f286cd1742127c03e9201056a07540e7401d808e001c08c8011003e17a409880e30046022420e833d00fe115c7e6813d27ea0f1400b91d9181a134c00e81871cf210ac8c58054803f011c04c80110112001c08c85b3001207a4154801f0daa0b1c0da82f912ea23e45e589e112ee274409880e3009e0ec431b805310fa51d48c7805d09a9014e04c81ed03221eac60587ed0d26218a00fc04703d2002404c800702320044044841d067a038c01d80850bd2064409887ab15aa07c402783b12b7e0da483c80ef0426014c00f96b8810b53345eb405f8cde09d2023c007008e038c7c0805f05e61adc74380ac80bf001c00883951f02038c4da89fd14122e9c453805f076a10cc1998d8d020202ac1d8804f20f204dc34481c1078a5554a3c846a80bf004400380471f02038c011841d067a01fc22b8fcd027a4fd41e280170d7e4764606851900be1f6473c95bf01220582023c007008e038c7c082f3010a02b61da8433066602ae2f58095acd62bf2042c0071f02038c179803b00cb17ac031cafd2a8603e471b4047800e011c1da8433066617ac0038f8109b22684071801101120114b35887d15fa51d497f83b1009e463c03c805d8ab21bb2023c0071f0213644d080e30022022401d85eb008b26d44ff8cd3194228145ee8eb5139a25e45a2806316923b3c07480f91eb216942c4403b8022001c1aa40398d8e22ea008c03b000e0044185804503da181408c80ff0ce218dc9cc85b3065617b43ff94451442346c0ef89790c2a482424080b90342225c46e81088023004402e86b7007600e43bf8007199253c40328605023219c431b93990b6628844bc86190c2a17b409d8503018e1d3c9468fdd048252343e683a72fb6107419e8c911f3626fc2f480470261019603280390022017400383c12b6e0e9a032c01100ba1adc01c877f000e038c7c083b50e0a500405e93bf0a0e0c943748e25054e12a40c3809280bb00ec003806500ba02143028119013219c42d98396810b54948d98395066626d404289fc80cb01943028119013203fc33885b30225019676b91b280bb00ec0088007008a181408c86d50ce218dc2d99399083a0cf451089790bd218642f681310276031c64891d9151a327422d81bb008f17842688556808b001c8d98ed5000e46cc338803b802200ec35b80390efe001c022805d008e03fc18586050daa0fdc0b5870703724214bbd86e92a5a07ec10f84a907d2) (q (ReplayFast.packedGroup 6 0x7b435296551742015c1d786d480af0cb488989ab117e29ba028c007017a0114044863b0132011c01182a9157a285450d88a71272008c00480ff1c5a022405e863b0656444c2dc85bb0fc607b42df806d183e08044d5888d123e233c1328aa901620b82022c00701ce0304022404b9f1602f40f6832d00262e7c21b8fed1262252c2ba91c30e56028c46f4045800e02f4132860501fe026402385bf00960f04022800903d200140728b9b224e3a64603944f142a283c1008dfb18aa4ebc2b68da8808b02f413280ff03da16fc0228a23144228a4494893318ee229c75f8e1f1f22226c46a826701063ecc13b40458fc6181405e8d531f1601149298b9b224e285450d82091bf6229c9d788b912360c5c13392d6808b1f8c30280bd03da1dcc3b880570cda19c4054804d09220d9431a847b06b2350c03c9697142a286c92a8dfb114e10c49d7804500a1015e3b887730ea63e2c6a9959710ba015c16688bd0f52227c091827b1436163c4538d6c82473afc70f8f911121012e07f80bd0daa012c3dd839e800300040f0411f8002136a08ec001097d046e00090f680cf00040334117800252aa08ac001076d039600080e4822700041674111800242da084c00113ed041e00081948207000415140fd8002594207cc0012e1d03b600089d481d3000451a40e780020982070c0012b090376000825881b30004b1040d580020892069c00117d5033e0008a66819300045b540c18002063205ec00102b102ee000814a817300045a640b580022dc204fc00116f102760008b3e813700045b1408780022c22040c001165d01de6d48e1d1442492cb64404b80021a9407f815903da1b54196801308062704510809b275e3e2445d8087117a234c48b804b00ee20f41379127142a283c900895512765b540b694d680ef100c196877300ee3e443278a0f2596325c49d816d1ed9012e000815901fe1b5420181ed009601dc41e826f224e285406982091272113a03bc7731099012e201832d0c9e036496540078002001c5b180770096022441389ff18ee18ec06440778002001c58a8b63013e012e000800716c62c545b28a57009500c64138cd51c9627fc301903e800f000404e80350112011c2df86a50062209c4ff8cd31942001c03b814b000202242df8bad27be3f3459794ab019d01de000882713fe334c5b896531942281475a89cd12f21a94ac2954f16d603a451785f500ed001e018882713fe334c650809d011202d439080350112209c4ff8c771f0e1a946698095002627f45d38a0517ba02ac45988b5122e001c40e89ab040208ec7ac837d11d60bbc14940318002027401187e30d4a00d4044882713fe28145048cd319ae2f744538ca1016a2dac02987db103a02e420581c900620d3423882070402020418b40b98002022441386a50046014c40e89ff19a62dac3ed8a09114e28145ee89cd12f2335c4fe87e30172056c3af88b31356080411d8f590e4a232a05cc3f71a9a00c4100803b135620d43af88b2816b31dc1288f5e813b000404e882713fe334c65089fd18aa28145ee8da500661a9404d8f8b0b8631dc75f8f91159d02be15d8e6a813b000402385bf104e27fc6698c77194202bc5bc8b1f00263e440558d4305962cc431a863b009a027424883592d2e0bec00089ff16f2004c598840d054a0fcc21882e2815f000441389fd18aa28145ee89ff18ee334c35280af163a0254059cf8b1aea1e8a057c82713fa31547c585f9104e27f462a8a0517ba1a9404d8ba713fe344c40e843d10be02d494440ad9f1a08f418240ab8ee2193472540a9890e1e0407e4007800e1d9c61c409f804609441af4097904e27f462a8a0517ba4ebc4ff91970d4a334c63b80951412229c04b819f088248ac1ce8042812f1a9404d93af0f46021c2088923052239aa04ac773107a0b043664091904e27f462a8a0517ba27fc04884071155024663b8d8b0d4a026c5678447255102163d48c08810326ac48f407f8eda190c725407d901a4e343a4406b8e961e0c40782f10641018623d800a808f00040238061013209840c8800102b2046404486a50ece03fc000806b02b101be1548de080db104c104923680c30004023806116222d145a694d116910186000806114ae2d8c58a95a7061639ac4138641196e2e443624061808e018401a830b104e27f404485b30d4a3782030c0011b4a0c2c41389ff140a27f465b8cd317ba3154650806129a231dc75f8b73232e1a9404d8a8680c30c2c000882713fe334c65089fd18aa28145ee96f716f2538c42f925d10ba1a940d48571013d011e000804702b2046407f806700120aa4030808900d70cac19840618002011c0ac80ff023219246a18a0f18aa019c0704047861600042f58b11168a2d340238b4f0112008c02ec63b04bd011e0008b4d149e209c4ff8a0513fa31dc5ee8c55174e3afc7c8804680ab10548b78e6a80a7344c4ff404d82ae3e64076404b904e32dc5c840479bca1e8a022c0010c0a05640f682671595010624e835900d900ee2dc85bb111e22fc2c9805f03f1009e12a8256803f168425040179a3a3e02005c2fb001500461ac836480170dc4248815d002d001e58c832b207900060008011003e3a746cb81930016022400384d50696378a00fc0010022002c01a8089000e010408c81910bd204c401d86d507ee) (ReplayFast.packedGroup 6 0x476c8d18e07178e22442b984428053209c4ff8cd3194227f45d38c55140a2f740148f21160100a663b801f9b16011200dc82713fe334c65089fd18aa28145ee8b3115f22c9c8d180b28033020404f80d9104e27fc4fe8c55174e217c7c485f9007900561248011000e0ff47e588271d5227fc4fe8a09245618d46698c7718aa229c65092a708d211ac69d8547112226a413f4013904e27f462a80131b462d92009c82713fe334c65089fd174e28145ee8c7728de1014203809100661a9419987e30156420c056897b116622d44d589dd037d004608d8a4716622c9c3f18096801f0d24003c011002a022401a830b000e02f40f6826503220cac007804702321b0c5fd864109c6285450b8a1b2886325c35786b112663ad445380d7111a223c47d80130d62006c10684510032299200dd3c526fa00663da824c80271db43b78028801f005401a8007065600440c880bd04ca07b41858089001e004c1e08055006e07a40898b9b0d5a1eac50a89551e6a37ec07d85bb06263d6492582971225004e2df8015006a001c1958011017a09941858089048e1b540cc8013086604c4498894b08d645040cd863b0bee2ebca21827727ca4612007c30b003d001e00a830b000e006c00880b50112006405c85b3006a37d402786c3065651ac4ff90c712f6003c1fb80550101003e3588df5140a3ad419580cf25f613048b280d7111e003c5c387408037005401a840d00320c2c00386c30112006c6fa807f1cd627fc50289fd141219043228c7719ae3ad45ee8ba7114e293c8e98b9b15720efc19580830056431c1f282370219006e00c8015006a1034185801a8033004402b80b5002a00d46fa8a0517ba0cac04489ff218e2734067801907ee1024205808100aa0444064804f1eb216ec2c9888d067203b200cc30b00ae005401a832b002237d44fe8ba709da28145ee80cf000e459426080d12322027400c811101fa013c7ac80b7155d00661858057002a00d41958df513fa2e9c276808913fe431c49e8cd7019e1c8402a8081022e034c05080a304760062015c3bb0055015e00a8035065610341858e6b207647ba02ac01100a702ec1d7404f940a2f7400a80350022044407e80f90dea014a00dc089002239145a440158022013c05e81ed01fe09940c8860501ce1ecc18582670656005400d812513460e7c42f93a31586171411681e90daa305c31a81fb0232031c35a8cb4809f004418580070d86013c04f8b1f16e629ac6fa840d065627fc50289fd1412130473592fb00aa31dc75a8bdd174e229c8e98b9b09da1db404188b311223d6447f88bd041a08dc28a909a809f013c18588b6809f0c2c027807d0022297c652805681071b740ce81771121013e0088107009d01f60088f2718b22c6202bc011284229ca027cc59016900461858010808b31dc8ed8f890f4500460088023008a07a43568009006a0cac044801f009e02f413284e31552046406891910271013e0088023008a07a435680bd04ca002401a832b0112007c2718aa90c76046406885d50bae12dc257811f00e634c40c3809301050116022804f0229011600880350046011402780c9010e0cac11b8bd5140a27f45ee8ba700fa447a027c011006a0224206946e808b007c022801d06c201b2022c011006a008c02289a10d5a015c7c08011006a0cac044840d0c76350c9658c97142a03440fd8933009e004401a832b003e26746398bf1063a0a6c1168381020217941ab84d12d2e060202bc32b0112442409583b509c624c44a584330c8e18ec0f392ca808b007c383801100460d8402284b7095e015c03980f11a62175431a81871af6024eb4b8c731ce9020e05e8843141e24ec50b89d10daa07b4356883505f20c8c2dd85b90886223c14683d30c261cc203ecdc7070101be0a48bcc809731dc62a88a7254e34ec94b8b928023004402580bd00a3181408c864900ce002400282671a05012e00891b3002217ac58880b9081a02ba00ec5eb0171004600f8011017a07b407f8605003a0e0c0f8401d8c0a007436a80c10c0a02f40cc804b001200145cd8a0f18aa00ba025c7070efa42d40b884b700f9007605e80131442012a008c01f0fc60144008809f163e2c2c2068bd51cd6193c326809f13fe31dc5cd89fd174e28145ee8cd716161034735863514d61b0c8b58b4106562ae410184c103fa2e4c1d9801c802301440f2806f003e209c06089fd18aa004404189fd18aa355c1d14083896a1c148c88045150a481c94f401181ee1ea442e885f0cda19c4218804d00220912037c081221202ba02fc47b00f10146060801f00de424c00f80c100de01b400f80c100de430400f80c100de1fd41c9805100de12dc257807d01061d4c3cf939500bd020e03784b7095e5a5c38381b91a660c7c03c8153012604e203ed6970e0e1adc3be807d07d206e4a46815301d6313a037c707096a45ac341879f04fa45cc03c86ed04d25d82036c5f50139017e0ab847b021d015e383879f07d206e40f940518e0e04e4022c0a5150a111200fc0070132011404480bd00a206448618a191152285c75a8a151272283c3b3863b01fe07b402385bf00da099491b820100ae07a4195806f1fde112455485bb0b72223444788cf12ae017c05886a10b3e007a02bc0bb03221c8404480bd2186283c49d8a171d6a28546fd87670c76)))) (q (q (ReplayFast.packedGroup 6 0x544da80cb13fe27f47258cd318aa328402386c51aae2d72023cc77107a05f466986cd012a150c055889b21fa075c4bd401b803e092400a8011003626d406589ff13fa392c6698c7718aa190c322883d008e2d949088c5326ea0c6a023ce4b0c8a190c31a800fa416003a00fc01f0fc6094400a803500aa22dc6fe401f84a2007c01ac0110067008c029401f803e0054065401f803e209c03f80152b21007e1288249002a007c5af8dfd00aa297c04b401f8022005403e80a301520134048807907da023423d8d34803701f405180a9009a024403c8a8d00c100560088033002a006c00f807d199a0352019c01500b9007e00a801e805710b40394015803602ec008802b002a00d401983af00c900d60158395104e27f462a801b087a5b7442f4015805600540698f808057005400d8011019a021c01580010baa175c1ca80a708f618d406c8e4b0ea602ba00ac01b017600440238057002a0ebc01a40158036005202bc0470036022400a4047803602ec008807d010e01142ea85d7008e0e542ac875301c2209c048809d075e27f47fc803318aa141c9cc86bf05f90076068809c8037006c008807d00ae03a400e400f801e08ba003c3d1000d03a6150800681cb0d6c00340df8486001a000c001000d01c6038800680b7016c00340dd9992001a06cc45f000d035e315800681a70bcc00340d1855a001a067cb7d000d033668e8006819341ec00340b9990e001a05bc1cd000d02d674380068167346400340b1a642001a057d33d000d02b6a3880068157003c1f140a5afb6001a051c231000d02862268006813f3704003409daabe001a04dc22b000d024e5bf800681234d1c003408fa692001a046c0f5000d021e079800681070dac003408186da001a03ec33d000d01ce00780de80db086c003406b8442001a012c3b1000d006e00d80890c760e547258e6b0ea60fd40038011067a015c012801b00460de404482a1023a2e242898f810e0a04cc0b18129067e251a02bc05700bb0e5404d882713fe334c00e8007002203cc2ea85d7092615648958c4880af006c025c023006a0222023c00701e617541ca80cc806b09440c54029800e030419e86b7009a4a84023850705f61d141b24021800e0cf435b80692fb61b5a00dc0350042006c0148006806b006c01080c11f02001c008833d004a03cc5bf935906ea11ec3cf4025800e0ec411082ff0049008600d802b2366006c0088ed7000e0304179833d00421df435b805d009a00d402386d902165232010c007067a008435c86bb14b6122c6474021800e1c14a9697d7268e01e40ab80ef067e360200dc021003a0084036801100ae008400d804b104e27f462a809f020e31aa010c06b1f02006c0358021000e03cc00885d516fe156408f955f097601cc1b9402180d63e04003801b00d60304079800700220cf42ea85d708f6121c25d955f00f20084947960d011a34ca035c01b002201ac1ed89ff18ee46cc03e805680d73b5c035407fa07227f203ec00701e617545bf863509622af49a3811f2abe01cc0c391d9044d01ae00d801100ae0e5441389fd18aa34142f5882713fe334c6508a0517ba31dc57e8b450d2202ac11a8a7a80af001c07993590bae11ec24384a700f2557c10b848b07bd006e02b806d000e006c02bc0571f02001c008833d00890176003804d00b9015e003862b23661f8c2f5805680bb0a9c8ec86bf268e1e041a34057800e18ac1248a4f168a0e5404b405587360422008c3950021013e1d68aea80970eac04340478e921d2c03582df071e023ca6940458242001a01ec365093a061c80640358e0a3d3200cd359000d005ea4588268023005c08a80170022038a009cc89000d004600b81390026209c4ff80070022022463b8f5f0ea61a641e44017802e01b400e80070c56037200bc0110026005c7c080070002022200bc013002e00ac41389fd174e0062015c00701e64642009c0130022022441389ff18ee00d200bc00700260044044802b104e27fc63b8017006b18eca20402b800e0044044862b076a209c4ff8c7704c5004e015801301b900ae00981150026007e0368007003718ac00e40138036004c09c8705003e038a00dc0070036004c0088089005300047c04025a846001a00dc00700260bcc00380110112209c4fe8ba7000200662f593e30769004e00880230022017404440118032006c0088a6b166227e45b9401180363f2c00886c318b22cac52f8012803700947c08025104e27f45d380290bd6006a014c00700220bcc0714025804a001c5988ea90c6a09fa012cfcb01820044361882713fa315442f87a901ee04d42678012803f001c25c93da803752b49d9401398b2209c75489ff13fa28240098c7718aa229c95392971a76151c5c94013886e48aa008c01300323f2c0088b65164e295c00d401180323f2c0098011169e2cc435283fd0666138c41389ff13fa28249158cd318ee24f40128ba7114e02546b783cd079e0cec81940118032004441389ff140a27f46698c7717ba3154650801e80233f2c5238011104e1a4418089ff140a27f49158bdd18aa4b143d1401b968a31644138ea913fe27f4504922b0ca2012a00ac5eb01d1004e00c8015104e27f462a801b00264e64598401b904e27fc6698ca113fa2e9c5028bdd18ee006c01486c51616399435283330156) (q (ReplayFast.packedGroup 6 0x3c000800900260084123401380121d4c35b8013019a04e2004c003002a07a40008003001e001c3d580e7011202643528767056e002200ac0030002039c01980010006003c003801101ce022404c87670daa0b1c48c83fd086652e40c18a15142e283cb2a89391bf63ad449d8c1f17420f340ea88be8017032405c40098022003c003863b04d658246658d3d0b32167c91484750c5d001e00080030321001600783fd086a051c1e740018006000408c85e901c6000c0028089004607a400480010016046400a87e30262005c382866d078a1aec036952d00390006001800f000a0054044863b0046002400080c7078e006436a807d000e02d40f88215016e08dc0408083232207ec1fa8131108601240138a148033003c5488e8c802b000c0078011000a008c0048099002a04641ae80890b6607a431d883b142e274441a8a151bf624e450787e3002e19cc7648eab00723fc200bc00f00221ab41988337066a16cc31d883b142e274441a8a191152283c4a98a151bf64d94142850f111e258c53f84cd0f7e08f43804015801e000c0028089004607a4004800b00fa18ec41d8a1713a220d450a8dfb127202643f1801703e20e4476482371d563fc40fd81ff223e124c04d847501260fd40638015039616ec7a4843b0585005e00180050112008c0f48009001601f402281390006003c0028089004607a4004800b00fa0114065863b1076285449987e3002a207427685b90b76031c50b89d1013236fc38993f3002e19b4306808510f1005e0078011000636fc9f981cb00fa208c004808903d218ec41d8a1713a220d450c88a9141e40042c78bd90d8207440fb888f05860fcc12681050276231a00ac00f0112002c31d883b142e274441a8a150d5a255409c800f0006031c03e80890c7620ec50b89d109b236fc9f980150cda178c43c808b0f524c6c1f94015801e004431d883b143222a49b290010a16143c06d85a28017000c00780110c7620ec50b89d1106a283c4a9893b0d5a1b5416382f907fa10cca5c83cd028a0a1c146828b00750016001800f00a2003c00186050016005400480051c2900560018019002a001c0f8800b0c0a006c33884290f52206c00b401b818203da005c00f00060054302801900160024002801b023200a6133801f8c92340a00dc0030c0a005400c800b000a07a400381f12afa00ba00cc0030daa00a400780030c0a1b5421b83fd002a1adc3be80dd03e20e441638c63046e031470040158006003c0088019018e026430287e3039600c40f8869118660ea400a863b0ce2099c21493991e9220745108a27082225e445485350c29005600780030032031c01881f1075202643028c330d22007c1e0801b0006003c00880990d4a18140f48009000a0054220813f0cee340c0be80770c9a01ea00ac003001e1814002800903d202643528035157a005450a8a170cea24e44e888bd1fe21cb44b692bc806b003c008864f0c9a22d44488917117a19d403b40318006003c0088019018e072c04c86050fc60924018863b0ce2032c1339399272a3d245138a290ee61dc420888a9114e2244800846f123a26042fb8f428063000c1248019018e072c00f80990d4a1f8c06582670062006e00d80668063000c00780110c0a07a400480051b364a5c681817d081e2884514864d116a273445389230e5e11bc16e80428033003c001801f00fa026430280310c7619c400a8067010e006404980450ab2024408f8ffb013900c6001801f0132181401881f1007a019c01a403d800607c400d8035800a3a9a018c003001e007c03e860504ce011408c80670c9200240028d02803f000c008800f0daa00a4302843707fa02643528067003e07c43488c330062031c8ef908903960ea44a6894b1e9224e463b854314f500c600186d50006003c0f8801918c618d48a740298006003c3028009000a4c3a00fc0030c0a026400f8003001e004406386d5086e0b1c0658f0f281a5dc44a689490a8e1dcc327893318aa224427682ea803f000c00786d50c0a0164001800f01ae1b543028019012618d402d9199020648bc41087a90cda00f200bc9fb10b90056001800f0c0a07a40028e4c8023000c0f6400f817a000e007801501c600540658011000601f441180d9016e176474280de80171df435b92a101ba0134014800b05f60d942a78090800f01ac38380070f221e7c046809c8007000c007c0150229000e007808900060054008807d003e00c4128906b203e005c4138e4b07ea27fc502864119a63ad4031809b03f61b340614031806a003a00fc04b001f003c00f906b04a2000c00a901f002a015c1bd401f803e00542fc8108803f00540718011003618ec0018015042a407c008807d1c9639ac3a983f501ca4cfc9ff8ff90135006e03e80a9009a024454680ad00160a7c02f40038006003e00a80e28007007c0018015019605ec0444003803e005400d800f20d6015402b8b5f16ca000c5ae400f8036005402a800f16be22dc5b2400f803e005400d80551c9618d441389ff18ee20f40be8cd3194216fc12480310c86003a018cc77107a0fd431a8011049201f40058047151a0a943518ff50ea201c423280408037007c00a801b20d6014c01880cb00ad00c6835801516ca2d74834804f0061015e72588270c6a27fc05f85d080a741ac00f85bf0492) (ReplayFast.packedGroup 4 0x5c04486410e9e0a0c05a801d8006003c36a82c707fa10cc8fa8c84802f000400180070022003c0048753006e1adc03586ef09261db43b78757002604c400581190c0a099c3d9885f144628844c98dfb18ee25e47ac9387113e22cc4b588f111a6005c32085f10056173200bc0010006003c005801300121d4c01b86b700d61bbcaf987492e7a162c5d58013001657cc004806b004a127400380030c0a1ecc31a8559011e040a009c0010006003c00380110016046400486c309b2005c01b81e900261ab40f880d3018e032c00d80890b661904198883b066e0cd450a8a171436264c4e888a7106a3fdc287850b111e00b412685cd278a2aac01f401b8002001c007800303d21eac01b800b023200a430240178002000c00780090d6e005c00cc0b5048d005e00486b70e1a033c25480b110450056003800f0006002c08c860504ce1ecc00f400b800e003c0018001001607a4004801303e204bc15b81308027003c0008003000e07a401b92948017003c0008003000e0024009801503e2091c1c88315046e002c09880a7016601d4046809d03f6094cb1d8d86801700040078003002a091c0048069014a12d400540158006004c00486b7019a031c0b9800f000604c400a80890c76006401986d4802b000c003860504ce1ecc0ed40138006))) (q (ReplayFast.packedGroup 2 0x20ec50a8993000a01f40088025013e06bc05040118016038a002c0070006003c00880130262005c00581190c8220ec50b8eb519c6165c507893b0b661b54163801d05f252e400281e30d5e01ba00ac015002f00040078003001200dc35b80190002003c0018009006e1adc3a980130016046403586ef2be6) (q (ReplayFast.packedGroup 1 0x1400c40078006003c0038017002604c4005811903d2006c3d580890c8220ecb04800d14290016001800f001201ac00b800b0232005404485b30c82) (ReplayFast.packedGroup 0 0x1001e000c00480070d6e))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h27 h32 h44 h48 h51 h52 h58 h59 h61 h64 h91 h96 h105 h107 h112 h115 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2897,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z854,Z3860,Z854,Z854⟩,Z1487,Z2277⟩,⟨⟨(R u7 Z295 7),Z3301,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z3948,Z1003,Z1003⟩,(R u1 Z1659 1),(R u107 Z2421 107)⟩,⟨⟨Z474,Z3495,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4041,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1851 u108 108),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3690,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u27 Z1346 27) u59 59),(R u71 Z1997 71),Z2782⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2943 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3882,Z886,Z886⟩,Z1517,Z2304⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3333,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z3974,Z1041,Z1041⟩,Z1715,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u44 Z537 44),Z3548,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R Z1210 u96 96),Z4078,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1889,Z2700⟩,⟨⟨(R u7 Z697 7),Z3739,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1388 32),(R u48 Z2028 48),Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3182 u61 61) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z947 u115 115),Z3906,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u32 Z1544 32),Z2335⟩,⟨⟨Z391,Z3384,Z391,Z391⟩,⟨(R u6 Z1074 6),Z3994,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1745,(R Z2537 u115 115)⟩,⟨⟨Z584,Z3596,Z584,Z584⟩,⟨(R u121 Z1252 121),Z4112,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1921 6),Z2738⟩,⟨⟨Z739,Z3786,Z739,Z739⟩,Z1428,(R u44 Z2119 44),Z2820⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z985,Z3932,Z985,Z985⟩,(R u32 Z1592 32),Z2374⟩,⟨⟨Z443,Z3437,Z443,Z443⟩,⟨(R u7 Z1118 7),Z4016,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u44 Z1804 44),Z2579⟩,⟨⟨(R Z627 u69 69),Z3642,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1306,Z4150,Z1306,Z1306⟩,Z1958,Z2760⟩,⟨⟨(R u1 Z809 1),Z3826,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1462,(R (R u107 (R Z2218 u105 105) 107) u108 108),(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2903,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3864,Z863,Z863⟩,(R u32 Z1492 32),Z2283⟩,⟨⟨(R u71 Z301 71),(R (R Z3316 u96 96) u112 112),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1017,Z3956,Z1017,Z1017⟩,(R u65 Z1676 65),(R u107 Z2427 107)⟩,⟨⟨(R Z496 u43 43),Z3510,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1167,Z4046,Z1167,Z1167⟩,Z1857,Z2687⟩,⟨⟨(R u70 Z670 70),Z3701,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 (R u27 Z1376 27) 32),(R u71 Z2003 71),Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3096,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z3886,Z895,Z895⟩,(R Z1529 u96 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3341,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3978,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1722,(R u57 Z2496 57)⟩,⟨⟨Z556,Z3566,Z556,Z556⟩,⟨Z1216,Z4085,Z1216,Z1216⟩,(R Z1900 u69 69),Z2710⟩,⟨⟨(R u7 Z706 7),Z3760,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1392 32),Z2049,Z2806⟩⟩,⟨⟨⟨Z161,Z3199,Z161,Z161⟩,⟨Z951,Z3912,Z951,Z951⟩,Z1549,(R u48 Z2341 48)⟩,⟨⟨(R u65 Z405 65),Z3390,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4002,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u51 Z1752 51),Z2560⟩,⟨⟨Z599,Z3614,Z599,Z599⟩,⟨Z1269,Z4119,Z1269,Z1269⟩,Z1926,(R Z2747 u125 125)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3792,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1445,(R u44 Z2128 44),Z2830⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3245,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z989,Z3936,Z989,Z989⟩,(R (R u32 Z1609 32) u64 64),(R Z2379 u112 112)⟩,⟨⟨Z453,Z3446,Z453,Z453⟩,⟨(R u7 Z1126 7),Z4023,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1828,(R Z2588 u122 122)⟩,⟨⟨Z633,Z3658,Z633,Z633⟩,⟨(R Z1317 u122 122),Z4159,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1968 7),Z2765⟩,⟨⟨(R u65 Z824 65),Z3830,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1471,(R u48 (R u44 Z2234 44) 48),Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2908,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3874,Z872,Z872⟩,(R u32 Z1497 32),Z2291⟩,⟨⟨(R u71 Z309 71),Z3320,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3962,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1687 u105 105),(R u48 Z2439 48)⟩,⟨⟨(R u107 Z513 107),Z3519,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1176,Z4052,Z1176,Z1176⟩,(R Z1874 u5 5),Z2691⟩,⟨⟨(R u70 Z677 70),Z3708,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 (R u27 Z1380 27) 32),(R u48 Z2013 48),Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u51 Z902 51),Z3898,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1534,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3359,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z3982,Z1057,Z1057⟩,Z1730,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z575 u108 108),Z3574,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1226 57),Z4089,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1904 u69 69),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3764,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1415,(R Z2063 u112 112),Z2810⟩⟩,⟨⟨⟨Z188,(R (R Z3206 u122 122) u125 125),Z188,Z188⟩,⟨Z962,Z3918,Z962,Z962⟩,Z1575,Z2346⟩,⟨⟨Z421,Z3413,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4008,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u107 Z1774 107),(R Z2566 u58 58)⟩,⟨⟨Z610,Z3619,Z610,Z610⟩,⟨(R Z1293 u58 58),Z4133,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1941 70),(R Z2752 u125 125)⟩,⟨⟨Z792,Z3806,Z792,Z792⟩,(R Z1452 u61 61),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2840⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3258 u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z994,Z3940,Z994,Z994⟩,(R (R u32 Z1613 32) u64 64),(R u48 Z2385 48)⟩,⟨⟨Z460,Z3467,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4029,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1837,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3668,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1321 u122 122),Z4163,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1976 7),Z2770⟩,⟨⟨(R u65 Z832 65),Z3835,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1479 u125 125),(R u44 Z2238 44),(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2926 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3878,Z878,Z878⟩,Z1512,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3325,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1034,Z3970,Z1034,Z1034⟩,Z1701,(R u48 (R u44 Z2446 44) 48)⟩,⟨⟨Z529,Z3525,Z529,Z529⟩,⟨Z1190,Z4059,Z1190,Z1190⟩,Z1881,(R Z2695 u115 115)⟩,⟨⟨(R u7 Z688 7),Z3727,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1384 27),(R u48 Z2019 48),Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3178,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 Z911 51),Z3902,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u32 (R u27 Z1539 27) 32),(R u48 Z2331 48)⟩,⟨⟨(R u1 Z379 1),Z3376,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z3988,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1741,(R u121 Z2522 121)⟩,⟨⟨(R Z579 u108 108),Z3579,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1234 57),Z4108,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1914 6),Z2730⟩,⟨⟨(R u71 Z727 71),Z3780,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1422 u91 91) u96 96),(R u57 Z2081 57),Z2815⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3211,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z976 u52 52),Z3926,(R Z976 u52 52),(R Z976 u52 52)⟩,(R (R Z1583 u91 91) u96 96),Z2362⟩,⟨⟨Z433,Z3424,Z433,Z433⟩,⟨Z1105,Z4012,Z1105,Z1105⟩,Z1799,Z2571⟩,⟨⟨Z618,Z3633,Z618,Z618⟩,⟨Z1297,Z4138,Z1297,Z1297⟩,(R u70 Z1949 70),Z2756⟩,⟨⟨(R u1 Z802 1),Z3817,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1456,(R (R Z2168 u105 105) u122 122),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3944,Z999,Z999⟩,(R u1 Z1649 1),Z2396⟩,⟨⟨Z469,Z3486,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4034,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1847 u108 108),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3675,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1339 27),Z4167,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z1988 71),Z2778⟩,⟨⟨Z840,Z3841,Z840,Z840⟩,(R u32 Z1483 32),(R u48 (R u44 Z2242 44) 48),Z2890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2899,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z856,Z3861,Z856,Z856⟩,Z1488,Z2278⟩,⟨⟨(R u7 Z296 7),(R (R Z3313 u96 96) u112 112),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3951,Z1004,Z1004⟩,Z1661,Z2422⟩,⟨⟨(R u27 Z477 27),Z3496,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1156 71),Z4043,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1852,Z2684⟩,⟨⟨(R u70 Z664 70),Z3691,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u27 Z1347 27) u59 59),(R u71 Z1999 71),Z2783⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3883,Z889,Z889⟩,Z1525,Z2306⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3335,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,Z3975,Z1043,Z1043⟩,Z1716,Z2488⟩,⟨⟨(R u44 Z543 44),Z3550,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R Z1213 u96 96),Z4079,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1890,Z2703⟩,⟨⟨(R u7 Z700 7),Z3756,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1389,Z2034,Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z948 u91 91) u115 115),Z3907,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u27 Z1545 27),Z2337⟩,⟨⟨(R u65 Z396 65),Z3385,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z3997,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1746,Z2541⟩,⟨⟨Z587,Z3602,Z587,Z587⟩,⟨(R u121 Z1260 121),Z4114,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1923 6),Z2739⟩,⟨⟨(R u32 Z745 32),Z3787,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1429,(R u44 Z2121 44),Z2821⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3235 u61 61) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,Z3933,Z986,Z986⟩,(R u32 Z1595 32),(R Z2376 u112 112)⟩,⟨⟨Z448,Z3441,Z448,Z448⟩,⟨(R u7 Z1120 7),Z4018,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u44 Z1808 44),Z2580⟩,⟨⟨(R Z628 u69 69),Z3644,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1307,Z4151,Z1307,Z1307⟩,(R u7 Z1962 7),Z2761⟩,⟨⟨(R u1 Z811 1),Z3827,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1465,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2904,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z3866,Z866,Z866⟩,(R u32 Z1493 32),Z2285⟩,⟨⟨(R u71 Z302 71),Z3317,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3957,Z1019,Z1019⟩,(R u65 Z1679 65),(R Z2432 u112 112)⟩,⟨⟨Z501,Z3512,Z501,Z501⟩,⟨(R u32 Z1168 32),Z4047,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1860,Z2688⟩,⟨⟨(R u70 Z673 70),Z3703,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1377 27),(R u71 Z2004 71),Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3895,Z896,Z896⟩,(R Z1530 u96 96),(R Z2324 u105 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3351,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z3979,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,(R u57 Z2497 57)⟩,⟨⟨Z561,Z3568,Z561,Z561⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4086,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R Z1901 u69 69),Z2713⟩,⟨⟨Z709,Z3761,Z709,Z709⟩,(R u32 Z1393 32),(R Z2059 u112 112),(R u51 Z2807 51)⟩⟩,⟨⟨⟨Z162,Z3200,Z162,Z162⟩,⟨Z952,Z3915,Z952,Z952⟩,Z1550,(R u48 Z2342 48)⟩,⟨⟨(R u65 Z408 65),Z3403,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z4005,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u51 Z1758 51),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3615,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1274,Z4120,Z1274,Z1274⟩,(R u70 Z1935 70),(R Z2748 u125 125)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3801,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1449,(R u44 Z2132 44),Z2834⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3246,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z991,Z3937,Z991,Z991⟩,(R (R u32 Z1610 32) u64 64),(R Z2381 u112 112)⟩,⟨⟨Z454,Z3452,Z454,Z454⟩,⟨(R u7 Z1127 7),Z4025,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1829,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3661,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1318 u122 122),Z4160,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1971 7),Z2766⟩,⟨⟨(R u65 Z826 65),Z3831,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1476 u125 125),(R u48 (R u44 Z2235 44) 48),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2909,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3875,Z873,Z873⟩,Z1499,Z2294⟩,⟨⟨(R u71 Z310 71),Z3321,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1028 u5 5),Z3965,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1693,(R u48 (R u44 Z2440 44) 48)⟩,⟨⟨(R Z521 u91 91),Z3521,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u32 Z1178 32),Z4054,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R Z1875 u5 5),Z2692⟩,⟨⟨(R u70 Z679 70),Z3710,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 (R u27 Z1381 27) 32),Z2014,Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3103 u108 108) u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z903 27),Z3899,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u32 (R u27 Z1535 27) 32),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3372,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z3983,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1731,(R u57 Z2505 57)⟩,⟨⟨(R Z576 u108 108),Z3575,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4102,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1905,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3775,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1416,(R u57 Z2070 57),(R u51 Z2811 51)⟩⟩,⟨⟨⟨Z189,(R (R Z3207 u122 122) u125 125),Z189,Z189⟩,⟨(R Z973 u52 52),Z3921,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1576,Z2348⟩,⟨⟨Z424,Z3415,Z424,Z424⟩,⟨(R u70 Z1100 70),Z4009,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u107 Z1777 107),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z612,Z3620,Z612,Z612⟩,⟨(R Z1294 u58 58),Z4135,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1944 70),Z2753⟩,⟨⟨(R u1 Z795 1),Z3810,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1453 u61 61),(R (R Z2165 u105 105) u108 108),Z2841⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3259 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z996,Z3941,Z996,Z996⟩,Z1640,(R u48 Z2386 48)⟩,⟨⟨Z463,Z3477,Z463,Z463⟩,⟨(R u71 Z1142 71),Z4030,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1838,(R u51 Z2607 51)⟩,⟨⟨(R u6 Z644 6),Z3670,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1327 27),Z4164,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u7 Z1977 7),Z2771⟩,⟨⟨(R u65 Z834 65),Z3837,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1480 u125 125),(R u44 Z2239 44),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2927 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3879,Z880,Z880⟩,Z1513,(R Z2300 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3327,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z3971,Z1035,Z1035⟩,Z1705,(R u48 (R u44 Z2448 44) 48)⟩,⟨⟨(R u44 Z531 44),Z3545,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1193,Z4060,Z1193,Z1193⟩,Z1883,(R Z2696 u115 115)⟩,⟨⟨(R u7 Z691 7),Z3733,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1385 27),(R u48 Z2022 48),Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 (R u27 Z913 27) 51),Z3903,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u32 (R u27 Z1540 27) 32),(R u48 Z2332 48)⟩,⟨⟨(R u1 Z383 1),Z3378,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z3991,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1742,(R u121 Z2523 121)⟩,⟨⟨Z580,Z3589,Z580,Z580⟩,⟨(R u57 Z1235 57),Z4109,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1915 6),Z2732⟩,⟨⟨(R u71 Z729 71),Z3782,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1423 u91 91) u96 96),(R u57 Z2083 57),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3231,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z977 u52 52),Z3929,(R Z977 u52 52),(R Z977 u52 52)⟩,(R (R Z1585 u91 91) u96 96),Z2363⟩,⟨⟨Z437,Z3425,Z437,Z437⟩,⟨Z1110,Z4013,Z1110,Z1110⟩,Z1800,Z2573⟩,⟨⟨Z619,Z3635,Z619,Z619⟩,⟨Z1298,Z4139,Z1298,Z1298⟩,(R u70 Z1950 70),Z2757⟩,⟨⟨(R u1 Z804 1),Z3823,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1457,(R (R Z2169 u108 108) u122 122),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3291,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z3945,Z1000,Z1000⟩,(R u1 Z1650 1),Z2398⟩,⟨⟨Z471,Z3488,Z471,Z471⟩,⟨(R u71 Z1150 71),Z4036,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1848,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3677,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1343 27),(R u71 Z1991 71),Z2779⟩,⟨⟨Z845,Z3854,Z845,Z845⟩,(R u32 Z1484 32),(R u44 Z2243 44),Z2892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2900,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,Z3862,Z858,Z858⟩,Z1490,Z2280⟩,⟨⟨(R u7 Z297 7),(R (R Z3314 u96 96) u112 112),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1008,Z3952,Z1008,Z1008⟩,(R u65 Z1670 65),Z2424⟩,⟨⟨(R u27 Z480 27),Z3508,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1158,Z4044,Z1158,Z1158⟩,Z1853,Z2685⟩,⟨⟨(R u70 Z667 70),Z3696,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u27 Z1348 27) u59 59),(R u71 Z2000 71),Z2784⟩⟩,⟨⟨⟨Z35,Z3052,Z35,Z35⟩,⟨Z892,Z3884,Z892,Z892⟩,Z1526,Z2311⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3337,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z3976,Z1045,Z1045⟩,Z1720,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z548,Z3563,Z548,Z548⟩,⟨(R Z1214 u96 96),Z4081,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1892,Z2704⟩,⟨⟨(R u7 Z701 7),Z3758,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1390,Z2040,Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3184 u58 58) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z949 u91 91) u115 115),Z3908,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u27 Z1546 27),Z2339⟩,⟨⟨(R u65 Z399 65),Z3386,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z3998,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1747,Z2548⟩,⟨⟨Z590,Z3603,Z590,Z590⟩,⟨(R u121 Z1261 121),Z4116,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1924 6),Z2742⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3789,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1434,Z2124,(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z987,Z3934,Z987,Z987⟩,(R u32 Z1598 32),(R Z2377 u112 112)⟩,⟨⟨Z450,Z3443,Z450,Z450⟩,⟨(R u7 Z1122 7),Z4020,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1822 u52 52),Z2583⟩,⟨⟨(R Z630 u69 69),Z3645,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1309,Z4152,Z1309,Z1309⟩,(R u7 Z1965 7),Z2762⟩,⟨⟨Z814,Z3828,Z814,Z814⟩,Z1466,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2906,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z3868,Z868,Z868⟩,(R u32 Z1494 32),Z2287⟩,⟨⟨(R u71 Z303 71),Z3318,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3958,Z1022,Z1022⟩,(R u65 Z1682 65),(R u48 (R u44 Z2436 44) 48)⟩,⟨⟨(R u107 Z504 107),Z3515,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u32 Z1172 32),Z4049,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1866,Z2689⟩,⟨⟨(R u70 Z674 70),Z3706,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u27 Z1378 27),Z2005,Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3100 u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3896,Z898,Z898⟩,(R Z1531 u96 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3352,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1055 u69 69),Z3980,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1725,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z567,Z3570,Z567,Z567⟩,⟨(R u57 Z1223 57),Z4087,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1902 u69 69),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3762,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1394 32),(R Z2061 u112 112),Z2808⟩⟩,⟨⟨⟨Z163,Z3204,Z163,Z163⟩,⟨Z953,Z3916,Z953,Z953⟩,(R u27 Z1552 27),(R u48 Z2343 48)⟩,⟨⟨(R u65 Z411 65),Z3410,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z4006,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1768 u43 43),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z602 u5 5),Z3616,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),Z4121,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1938 70),(R Z2750 u125 125)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3803,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1450 u61 61),(R Z2142 u58 58),Z2835⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3247,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z992,Z3938,Z992,Z992⟩,(R (R u32 Z1611 32) u64 64),Z2382⟩,⟨⟨Z457,Z3456,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4027,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1832,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3663,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1319 u122 122),Z4161,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1973 7),Z2767⟩,⟨⟨(R u65 Z828 65),Z3832,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1477 u125 125),(R u48 (R u44 Z2236 44) 48),(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2910,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3876,Z875,Z875⟩,Z1500,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3322,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1031,Z3966,Z1031,Z1031⟩,Z1696,(R u48 (R u44 Z2442 44) 48)⟩,⟨⟨Z527,Z3522,Z527,Z527⟩,⟨(R u32 Z1181 32),Z4056,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1879,Z2693⟩,⟨⟨Z682,Z3713,Z682,Z682⟩,(R u32 (R u27 Z1382 27) 32),(R u48 Z2016 48),Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3104 u108 108) u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u51 Z905 51),Z3900,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u32 Z1537 32),Z2329⟩,⟨⟨(R u1 Z376 1),Z3373,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),Z3984,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1733,(R u57 Z2506 57)⟩,⟨⟨(R Z577 u108 108),Z3577,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4104,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u6 Z1909 6),Z2727⟩,⟨⟨(R u71 Z723 71),Z3776,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1417,(R u57 Z2072 57),(R u51 Z2812 51)⟩⟩,⟨⟨⟨Z190,(R (R Z3209 u122 122) u125 125),Z190,Z190⟩,⟨(R Z974 u52 52),Z3922,(R Z974 u52 52),(R Z974 u52 52)⟩,(R (R Z1581 u91 91) u96 96),Z2360⟩,⟨⟨Z427,Z3417,Z427,Z427⟩,⟨(R u70 Z1102 70),Z4010,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u107 Z1783 107),Z2568⟩,⟨⟨Z613,Z3625,Z613,Z613⟩,⟨(R Z1295 u58 58),Z4136,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1946 70),Z2754⟩,⟨⟨(R u1 Z798 1),Z3811,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1454 u61 61),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2846⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3260 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z997,Z3942,Z997,Z997⟩,(R u1 Z1644 1),(R u48 Z2390 48)⟩,⟨⟨Z466,Z3479,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4031,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1841,(R u51 Z2610 51)⟩,⟨⟨(R u6 Z647 6),Z3672,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1333 27),Z4165,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u7 Z1978 7),Z2776⟩,⟨⟨(R u65 Z835 65),Z3839,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1481,(R u48 (R u44 Z2240 44) 48),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2928 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3880,Z882,Z882⟩,Z1514,(R Z2301 u61 61)⟩,⟨⟨Z315,Z3328,Z315,Z315⟩,⟨Z1037,Z3972,Z1037,Z1037⟩,Z1707,(R u48 Z2450 48)⟩,⟨⟨(R u44 Z534 44),Z3546,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1196,Z4061,Z1196,Z1196⟩,Z1884,(R Z2697 u115 115)⟩,⟨⟨(R u7 Z694 7),Z3735,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1386 32),Z2023,Z2800⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 (R u27 Z916 27) 51),Z3904,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u32 (R u27 Z1541 27) 32),(R u48 Z2333 48)⟩,⟨⟨(R u1 Z385 1),Z3380,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1071 6),Z3992,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1743,(R u121 Z2531 121)⟩,⟨⟨Z581,Z3591,Z581,Z581⟩,⟨(R u121 Z1249 121),Z4110,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1918 6),Z2733⟩,⟨⟨(R u71 Z730 71),Z3783,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1424 u91 91) u96 96),(R Z2086 u43 43),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z979,Z3930,Z979,Z979⟩,(R Z1586 u91 91),Z2365⟩,⟨⟨Z440,Z3427,Z440,Z440⟩,⟨(R u7 Z1113 7),Z4014,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u44 Z1801 44),Z2574⟩,⟨⟨Z622,Z3639,Z622,Z622⟩,⟨Z1301,Z4148,Z1301,Z1301⟩,(R u70 Z1951 70),Z2758⟩,⟨⟨(R u1 Z806 1),Z3824,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1459,(R u107 Z2214 107),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3292,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3946,Z1001,Z1001⟩,(R u1 Z1653 1),(R u107 Z2419 107)⟩,⟨⟨Z472,Z3489,Z472,Z472⟩,⟨(R u71 Z1152 71),Z4037,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1849 u108 108),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3686,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u27 Z1344 27) u59 59),(R u71 Z1993 71),Z2780⟩,⟨⟨Z847,Z3858,Z847,Z847⟩,(R u32 Z1485 32),(R u44 (R Z2247 u43 43) 44),Z2893⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2902,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z860,Z3863,Z860,Z860⟩,Z1491,Z2281⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3315 u96 96) u112 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z3955,Z1013,Z1013⟩,(R u65 Z1673 65),(R u107 Z2425 107)⟩,⟨⟨(R u27 Z486 27),Z3509,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1163,Z4045,Z1163,Z1163⟩,Z1854,Z2686⟩,⟨⟨(R u70 Z668 70),Z3697,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1375,(R u71 Z2002 71),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3885,Z894,Z894⟩,(R Z1528 u96 96),Z2317⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3339,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z3977,Z1048,Z1048⟩,Z1721,(R u57 Z2493 57)⟩,⟨⟨Z555,Z3564,Z555,Z555⟩,⟨(R Z1215 u96 96),Z4083,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z1895,Z2707⟩,⟨⟨(R u7 Z704 7),Z3759,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,Z2043,Z2805⟩⟩,⟨⟨⟨Z141,Z3198,Z141,Z141⟩,⟨(R (R Z950 u91 91) u115 115),Z3911,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u27 Z1547 27),(R u48 Z2340 48)⟩,⟨⟨(R u65 Z402 65),Z3388,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z4001,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u51 Z1749 51),Z2551⟩,⟨⟨Z596,Z3613,Z596,Z596⟩,⟨(R Z1263 u91 91),Z4118,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u6 Z1925 6),Z2745⟩,⟨⟨(R u32 Z751 32),Z3791,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1436,Z2126,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3237 u59 59) u61 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z988,Z3935,Z988,Z988⟩,(R u32 Z1601 32),(R Z2378 u112 112)⟩,⟨⟨Z451,Z3445,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4021,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1826,Z2586⟩,⟨⟨(R Z631 u69 69),Z3651,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1312,Z4158,Z1312,Z1312⟩,(R u7 Z1967 7),Z2764⟩,⟨⟨(R u65 Z821 65),Z3829,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1468,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2863⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2907,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z870,Z3873,Z870,Z870⟩,(R u32 Z1496 32),Z2289⟩,⟨⟨(R u71 Z308 71),Z3319,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3961,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1685 65),(R u48 Z2437 48)⟩,⟨⟨(R u107 Z507 107),Z3517,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u32 Z1174 32),Z4051,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1869,Z2690⟩,⟨⟨(R u70 Z676 70),Z3707,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1379 27),Z2011,Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z900 27),Z3897,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1533 u96 96),(R Z2326 u125 125)⟩,⟨⟨Z368,Z3353,Z368,Z368⟩,⟨(R Z1056 u69 69),Z3981,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1727,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z574,Z3572,Z574,Z574⟩,⟨(R u57 Z1225 57),Z4088,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1903 u69 69),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3763,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1395,(R Z2062 u112 112),Z2809⟩⟩,⟨⟨⟨Z187,(R (R Z3205 u122 122) u125 125),Z187,Z187⟩,⟨Z956,Z3917,Z956,Z956⟩,(R u27 Z1553 27),(R u48 Z2345 48)⟩,⟨⟨(R Z417 u105 105),Z3412,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1095 70),Z4007,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z609,Z3617,Z609,Z609⟩,⟨(R Z1292 u58 58),Z4122,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1940 70),(R Z2751 u125 125)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3805,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1451 u61 61),Z2161,Z2836⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3257,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z993,Z3939,Z993,Z993⟩,(R (R u32 Z1612 32) u64 64),(R u48 Z2384 48)⟩,⟨⟨Z459,Z3460,Z459,Z459⟩,⟨(R u7 Z1130 7),Z4028,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1835,(R Z2592 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3665,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1320 u122 122),Z4162,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1974 7),Z2768⟩,⟨⟨(R u65 Z830 65),Z3833,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1478 u125 125),(R u44 Z2237 44),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2911,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3877,Z876,Z876⟩,Z1506,Z2298⟩,⟨⟨(R u71 Z312 71),Z3323,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z3969,Z1032,Z1032⟩,Z1699,(R u48 Z2444 48)⟩,⟨⟨Z528,Z3524,Z528,Z528⟩,⟨Z1186,Z4058,Z1186,Z1186⟩,Z1880,(R Z2694 u115 115)⟩,⟨⟨Z686,Z3726,Z686,Z686⟩,(R u27 Z1383 27),Z2017,Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3158,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u51 (R u27 Z907 27) 51),Z3901,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u32 Z1538 32),(R u48 Z2330 48)⟩,⟨⟨(R u1 Z377 1),Z3375,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1065 6),Z3987,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1736,(R u121 Z2519 121)⟩,⟨⟨(R Z578 u108 108),Z3578,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4106,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u6 Z1912 6),Z2729⟩,⟨⟨(R u71 Z726 71),Z3778,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1421,(R u57 Z2074 57),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3210 u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z975 u52 52),Z3925,(R Z975 u52 52),(R Z975 u52 52)⟩,(R (R Z1582 u91 91) u96 96),Z2361⟩,⟨⟨Z431,Z3418,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4011,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1795 u115 115),Z2570⟩,⟨⟨Z616,Z3632,Z616,Z616⟩,⟨Z1296,Z4137,Z1296,Z1296⟩,(R u70 Z1947 70),Z2755⟩,⟨⟨(R u1 Z800 1),Z3816,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1455,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2847⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3261 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3943,Z998,Z998⟩,(R u1 Z1647 1),(R u48 Z2392 48)⟩,⟨⟨Z468,Z3483,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4032,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1846 u108 108),(R u51 Z2613 51)⟩,⟨⟨(R u6 Z648 6),Z3674,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1336 27),Z4166,(R u27 Z1336 27),(R u27 Z1336 27)⟩,Z1979,Z2777⟩,⟨⟨(R u65 Z837 65),Z3840,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1482 32),(R u48 (R u44 Z2241 44) 48),Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3881,Z884,Z884⟩,Z1516,(R Z2302 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3331,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,Z3973,Z1039,Z1039⟩,Z1710,(R u48 (R u44 Z2453 44) 48)⟩,⟨⟨(R u44 Z536 44),Z3547,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨Z1202,Z4062,Z1202,Z1202⟩,Z1886,(R Z2698 u115 115)⟩,⟨⟨(R u7 Z695 7),Z3737,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1387 32),(R u48 Z2025 48),Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z925,Z3905,Z925,Z925⟩,(R u32 Z1543 32),Z2334⟩,⟨⟨(R u1 Z386 1),Z3382,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1073 6),Z3993,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1744,(R u121 Z2532 121)⟩,⟨⟨Z583,Z3593,Z583,Z583⟩,⟨(R u121 Z1251 121),Z4111,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1920 6),Z2736⟩,⟨⟨(R u71 Z732 71),Z3784,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1426 u91 91) u96 96),Z2117,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z3931,Z981,Z981⟩,(R u32 Z1589 32),Z2372⟩,⟨⟨Z442,Z3434,Z442,Z442⟩,⟨(R u7 Z1116 7),Z4015,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1803,Z2577⟩,⟨⟨Z625,Z3641,Z625,Z625⟩,⟨Z1303,Z4149,Z1303,Z1303⟩,Z1952,Z2759⟩,⟨⟨(R u1 Z808 1),Z3825,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1460,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3295,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3947,Z1002,Z1002⟩,(R u1 Z1655 1),(R u107 Z2420 107)⟩,⟨⟨Z473,Z3491,Z473,Z473⟩,⟨(R u71 Z1153 71),Z4039,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1850 u108 108),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z656,Z3689,Z656,Z656⟩,(R (R u27 Z1345 27) u59 59),(R u71 Z1994 71),Z2781⟩,⟨⟨Z849,Z3859,Z849,Z849⟩,Z1486,Z2276,Z2896⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
