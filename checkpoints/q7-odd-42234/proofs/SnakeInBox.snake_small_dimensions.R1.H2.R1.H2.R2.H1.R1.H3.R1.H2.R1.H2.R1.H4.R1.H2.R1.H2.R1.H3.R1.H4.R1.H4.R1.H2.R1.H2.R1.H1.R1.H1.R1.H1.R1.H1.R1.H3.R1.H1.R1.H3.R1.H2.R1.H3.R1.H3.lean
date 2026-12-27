import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3440993) (lf 286725) (lf 286725)) (lf 101716168335525) (lf 1679437) (lf 139104127639781)) (node (node (lf 1695903) (lf 12483338298) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 188022327394326) (lf 141303419347121)) (node (node (lf 101715094462613) (lf 15435874321) (lf 101715094462613) (lf 101715094462613)) (lf 103916399583387) (lf 6376087631) (lf 141304291885304)) (node (node (lf 14966841503) (lf 15705260122) (lf 14966841503) (lf 14966841503)) (lf 55531042086981) (lf 1612349146650951718) (lf 3522857))) (node (node (node (lf 73733) (lf 3539303) (lf 73733) (lf 73733)) (lf 96218878664867) (lf 14832738501) (lf 9298226494919463764140)) (node (node (lf 10134659219) (lf 16644087928) (lf 10134659219) (lf 10134659219)) (lf 1080961228892078224) (lf 136903762043033) (lf 25233924152)) (node (node (lf 10404368998033204142098) (lf 119856968712216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 499741) (lf 140202699612367) (lf 3383707)) (node (node (lf 11476967587) (lf 16108044400) (lf 11476967587) (lf 11476967587)) (lf 56630687948871) (lf 15638257893) (lf 3309887))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (lf 3020251173) (lf 14966972619) (lf 132507192058031)) (node (node (lf 83418980732527781374738436) (lf 14362001415) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819308711) (lf 122060489179290) (lf 1702429936700833850)) (node (node (lf 4093911069) (lf 136350717116456) (lf 4093911069) (lf 4093911069)) (lf 8523341855) (lf 15504023779) (lf 3326223)) (node (lf 6778363941) (lf 15637995717) (lf 16175145129) (lf 3162439))) (node (node (node (lf 1679493) (lf 3383707) (lf 1679493) (lf 1679493)) (lf 8707709976289488486564) (lf 186923151433748) (lf 1974385)) (node (node (lf 118208171548823) (lf 17046683655) (lf 118208171548823) (lf 118208171548823)) (lf 8120639513) (lf 68725718556701) (lf 8523735103)) (node (node (lf 2214846491) (lf 126458065109076) (lf 2214846491) (lf 2214846491)) (lf 1441185969377509408) (lf 1603340847750348836) (lf 3195163)) (node (lf 11745435815) (lf 1663051) (lf 1071985919098699946) (lf 3359063)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539297) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716705222821) (lf 6241787981) (lf 139104127639725)) (node (node (lf 139273) (lf 14362386518) (lf 139273) (lf 139273)) (lf 62125695688745) (lf 119311441649815) (lf 9445818464107210014896)) (node (node (lf 119309428007063) (lf 16107044881) (lf 119309428007063) (lf 119309428007063)) (lf 855787295844221098) (lf 8523604055) (lf 3162371)) (node (node (lf 270367) (lf 139652607492186) (lf 270367) (lf 270367)) (lf 15369543875) (lf 128108608643271) (lf 3309867))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (lf 129204227498147) (lf 1695823) (lf 62129856897103)) (node (node (lf 12013723795) (lf 17046741118) (lf 12013723795) (lf 12013723795)) (lf 12550824099) (lf 16711884953) (lf 136904835801273)) (node (node (lf 120407060603027) (lf 131951596797976) (lf 120407060603027) (lf 120407060603027)) (lf 8389107741) (lf 1004422578034032798) (lf 3326217)) (node (node (lf 12013854883) (lf 136355548954736) (lf 12013854883) (lf 12013854883)) (lf 14430036163) (lf 132506789404841) (lf 3408193))) (node (node (node (lf 11342651529) (lf 3187075) (lf 11342651529) (lf 11342651529)) (lf 7315234853) (lf 16040845519) (lf 131407411994831)) (node (node (lf 702645114753925252) (lf 15301640199) (lf 702645114753925252) (lf 702645114753925252)) (lf 12819161239) (lf 8389369947) (lf 1711436585126035516)) (node (node (lf 6241624093) (lf 117660227125306) (lf 6241624093) (lf 6241624093)) (lf 17114325179) (lf 15772475619) (lf 3162391)) (node (lf 125905692598437) (lf 14564253833) (lf 131407546245323) (lf 3162443))) (node (node (node (lf 918828892453732484) (lf 3539327) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228259887) (lf 121510599237781) (lf 62129722499121)) (node (node (lf 14429642899) (lf 11274616849) (lf 14429642899) (lf 14429642899)) (lf 66524279021593) (lf 121510733455517) (lf 141304358887647)) (node (node (lf 4228112407) (lf 138552693194836) (lf 4228112407) (lf 4228112407)) (lf 1450199766641705027) (lf 130307497681093) (lf 3391779)) (node (lf 127005338427555) (lf 120410416455883) (lf 62129722662957) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 7315628109) (lf 139104396091597)) (node (node (lf 1187977) (lf 15301910628) (lf 1187977) (lf 1187977)) (lf 91882494582086001678942224) (lf 118761685827734) (lf 9445818463007429755056)) (node (node (lf 119309428072601) (lf 16912449553) (lf 119309428072601) (lf 119309428072601)) (lf 855786745484361882) (lf 52232909938767) (lf 3227907)) (node (node (lf 270361) (lf 136354743648356) (lf 270361) (lf 270361)) (lf 15369609413) (lf 131407143297191) (lf 3391797))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 6375989319) (lf 69826438291535)) (node (node (lf 1677893651) (lf 10200743943) (lf 1677893651) (lf 1677893651)) (lf 169328817668132) (lf 122610379350219) (lf 136904768684216)) (node (node (lf 120409073901723) (lf 102265856147496) (lf 120409073901723) (lf 120409073901723)) (lf 138551150198956) (lf 6376103969) (lf 3260685)) (node (node (lf 8338730055520019054755) (lf 139654620758136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15503909063) (lf 136905372803301) (lf 3522881))) (node (node (node (lf 630801) (lf 3309947) (lf 630801) (lf 630801)) (lf 12684992683) (lf 7583965261) (lf 140203773452495)) (node (node (lf 47830433718291) (lf 1916935) (lf 47830433718291) (lf 47830433718291)) (lf 104465954029718) (lf 51133398294557) (lf 139104127525053)) (node (node (lf 14832345243) (lf 15704997946) (lf 14832345243) (lf 14832345243)) (lf 17114325151) (lf 15772442787) (lf 3326231)) (node (lf 1026915284316102788) (lf 15638143173) (lf 131407411962059) (lf 3211601))) (node (node (node (lf 9961593105864873607174) (lf 1187845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 120960776315028) (lf 1657386792527724592)) (node (node (lf 18143619768341) (lf 14227767313) (lf 18143619768341) (lf 18143619768341)) (lf 136901614182553) (lf 139103053717661) (lf 140754603065566)) (node (node (lf 10805829783) (lf 126458199326806) (lf 10805829783) (lf 10805829783)) (lf 13624729795) (lf 1062977070778040484) (lf 3211559)) (node (lf 1384489) (lf 129207314784459) (lf 68726792429613) (lf 3440987)))) (node (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 15906480331) (lf 9298240007368016167116)) (node (node (lf 1204243) (lf 1917061) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 136903762043093) (lf 3080313)) (node (node (lf 7969822190145161576584) (lf 92369177608216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094124077) (lf 105785658223678075989245982) (lf 3449251)) (node (node (lf 2617548835) (lf 131956831289446) (lf 2617548835) (lf 2617548835)) (lf 1630279) (lf 1071984270166769830) (lf 3522869))) (node (node (node (lf 581639) (lf 3375481) (lf 581639) (lf 581639)) (lf 1053944579064430763) (lf 14027448519) (lf 132507192090831)) (node (node (lf 1946361877) (lf 12482723847) (lf 1946361877) (lf 1946361877)) (lf 1387141674337337364) (lf 122060556427466) (lf 1024059)) (node (node (lf 981886983818403986) (lf 125355600674856) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228341807) (lf 193520355475488) (lf 3211535)) (node (lf 6778298403) (lf 127008023109831) (lf 136904835899561) (lf 3178821))) (node (node (node (lf 1417361) (lf 3473789) (lf 1417361) (lf 1417361)) (lf 15906250925) (lf 1080978823360118928) (lf 8855513644349823500462)) (node (node (lf 10256777031044682629126) (lf 16643981319) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 466969) (lf 6241820701) (lf 139104060407996)) (node (node (lf 14832345237) (lf 139650460008506) (lf 14832345237) (lf 14832345237)) (lf 4228259873) (lf 195720318328900) (lf 3473689)) (node (lf 56628003282983) (lf 1044949476048404616) (lf 1071986469458690250) (lf 3424597))) (node (node (node (lf 1302663) (lf 10201636888) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 1761367) (lf 132507192074417)) (node (node (lf 10330428900450345598996) (lf 14630469649) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 105016045559979) (lf 1135028616763637916) (lf 141304359002361)) (node (node (lf 12819095707) (lf 138552827412566) (lf 12819095707) (lf 12819095707)) (lf 1613893) (lf 1892455) (lf 3408169)) (node (lf 10920688686960707141640) (lf 129207314768067) (lf 132507057873125) (lf 3277151))))) (node (node (node (node (node (lf 286739) (lf 3473761) (lf 286739) (lf 286739)) (lf 128104447402149) (lf 5436448843) (lf 130307900350669)) (node (node (lf 1695919) (lf 14227767301) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 1540282755446259734) (lf 141303419314385)) (node (node (lf 119307280507029) (lf 15436226662) (lf 119307280507029) (lf 119307280507029)) (lf 105015911276699) (lf 8523604059) (lf 141304291885296)) (node (node (lf 8191210140627843104918) (lf 131956025983066) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11953868503918561476612) (lf 196819494158374) (lf 3162411))) (node (node (node (lf 172037) (lf 3178861) (lf 172037) (lf 172037)) (lf 102816082665643) (lf 15906480325) (lf 9298240007367613317292)) (node (node (lf 10403094675) (lf 16912449541) (lf 10403094675) (lf 10403094675)) (lf 1532083) (lf 16711885013) (lf 141303956185305)) (node (node (lf 102815008792731) (lf 125354526933016) (lf 102815008792731) (lf 102815008792731)) (lf 1024061) (lf 140202699612319) (lf 3178761)) (node (node (lf 12013838499) (lf 16644915320) (lf 12013838499) (lf 12013838499)) (lf 12027664488512300269574) (lf 128108608659625) (lf 3326271))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 16040714443) (lf 140203907735759)) (node (node (lf 117108257235091) (lf 14362402902) (lf 117108257235091) (lf 117108257235091)) (lf 12819308695) (lf 1810525) (lf 2072701)) (node (node (lf 6241394717) (lf 138549740404776) (lf 6241394717) (lf 6241394717)) (lf 11732696719070832476190) (lf 15772459235) (lf 3178773)) (node (lf 88255274378863047984037892) (lf 14564335815) (lf 16712016041) (lf 3211591))) (node (node (node (lf 1417373) (lf 3441023) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 186922681532436) (lf 62129856946257)) (node (node (lf 14429659287) (lf 17046757502) (lf 14429659287) (lf 14429659287)) (lf 3825541145) (lf 105181121517887267174711324) (lf 8523604031)) (node (node (lf 2214846487) (lf 15705210964) (lf 2214846487) (lf 2214846487)) (lf 1441184869865881632) (lf 130307766132963) (lf 3244315)) (node (lf 127005338443943) (lf 1486230763086635074) (lf 1941613) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (lf 128105521160357) (lf 7315529805) (lf 139104396091621)) (node (node (lf 270353) (lf 14630469637) (lf 270353) (lf 270353)) (lf 7583703087) (lf 122609976533143) (lf 8892402629997261095088)) (node (node (lf 101715094446217) (lf 16107315312) (lf 101715094446217) (lf 101715094446217)) (lf 855787295844221082) (lf 6376054815) (lf 3187075)) (node (node (lf 2214830105) (lf 126459138850916) (lf 2214830105) (lf 2214830105)) (lf 125907840311491) (lf 128108608643239) (lf 3211569))) (node (node (node (lf 1220741) (lf 3408241) (lf 1220741) (lf 1220741)) (lf 129205167038635) (lf 5436465223) (lf 62129856897071)) (node (node (lf 12013756563) (lf 1187847) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 1117012018962530456) (lf 140754200363224)) (node (node (lf 120409073885339) (lf 136349643374616) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021037) (lf 1144036915530023070) (lf 3178765)) (node (node (lf 15235080355) (lf 138554572243056) (lf 15235080355) (lf 15235080355)) (lf 15503777987) (lf 16712016103) (lf 3440961))) (node (node (node (lf 6198790635083801870468) (lf 3195259) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315365933) (lf 8781650092566125297862) (lf 131407411994799)) (node (node (lf 954848892909928580) (lf 15301927012) (lf 954848892909928580) (lf 954848892909928580)) (lf 104465954128038) (lf 6241869853) (lf 141304224653533)) (node (node (lf 10805813403) (lf 119859250413626) (lf 10805813403) (lf 10805813403)) (lf 140200551866543) (lf 15504007363) (lf 3211543)) (node (lf 774711505958748292) (lf 15637995657) (lf 131407546245291) (lf 3195211))) (node (node (node (lf 253969) (lf 1105925) (lf 253969) (lf 253969)) (lf 7449485359) (lf 121510330671253) (lf 1657386792662171728)) (node (node (lf 14429708439) (lf 11275477032) (lf 14429708439) (lf 14429708439)) (lf 12416524441) (lf 139103053766861) (lf 141304358887615)) (node (node (lf 6375596055) (lf 139652204838996) (lf 6375596055) (lf 6375596055)) (lf 13356277955) (lf 130307766132933) (lf 3522851)) (node (lf 15503515811) (lf 129206509478091) (lf 68727060930637) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3506533) (lf 1335431) (lf 1335431)) (lf 8560118005452542083208) (lf 14027432139) (lf 139104396091565)) (node (node (lf 1319057) (lf 15435874309) (lf 1319057) (lf 1319057)) (lf 97318524526761) (lf 999917878962077846) (lf 1859763)) (node (node (lf 6789122479188201341064) (lf 16912621692) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1548349) (lf 69825364451415) (lf 3326211)) (node (node (lf 88521290514576) (lf 138553766936676) (lf 88521290514576) (lf 88521290514576)) (lf 15369674949) (lf 1071984270166999238) (lf 3424565))) (node (node (node (lf 73735) (lf 3506545) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 7449731143) (lf 69826438291503)) (node (node (lf 46730922074131) (lf 10201653272) (lf 46730922074131) (lf 46730922074131)) (lf 169328817668116) (lf 122610379350171) (lf 1153058409375531192)) (node (node (lf 120409073868947) (lf 116559507521576) (lf 120409073868947) (lf 120409073868947)) (lf 138551150198940) (lf 6376005665) (lf 3293453)) (node (node (lf 1351717) (lf 139654889193596) (lf 1351717) (lf 1351717)) (lf 118211393151171) (lf 16175145189) (lf 3547567))) (node (node (node (lf 630813) (lf 3391869) (lf 630813) (lf 630813)) (lf 15906218155) (lf 12396716465226540220432) (lf 140203773452463)) (node (node (lf 47830836387863) (lf 1917063) (lf 47830836387863) (lf 47830836387863)) (lf 104465551376534) (lf 68725718605853) (lf 140754468831452)) (node (node (lf 10805813397) (lf 131953878499386) (lf 10805813397) (lf 10805813397)) (lf 1144019321196232862) (lf 8634112179769926238370) (lf 3375385)) (node (lf 1368103) (lf 15637979273) (lf 131407411962027) (lf 3342673))) (node (node (node (lf 1302673) (lf 1089553) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 118761551593620) (lf 132507192107241)) (node (node (lf 13745439023113) (lf 14228267092) (lf 13745439023113) (lf 13745439023113)) (lf 136351858360472) (lf 1135028616763703500) (lf 140754603065534)) (node (node (lf 12819112095) (lf 15705227350) (lf 12819112095) (lf 12819112095)) (lf 15235342531) (lf 1044961022799544484) (lf 3227943)) (node (lf 26940786663433) (lf 120410416439491) (lf 13429734148748914294828) (lf 3277149)))) (node (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (lf 25841543503907) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 1543675923) (lf 16107044869) (lf 1543675923) (lf 1543675923)) (lf 797232803100295312) (lf 119311441764505) (lf 25233924152)) (node (node (lf 7969822190145161560200) (lf 102264782405656) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094124061) (lf 122610245099727) (lf 3482023)) (node (node (lf 2885984291) (lf 136354877866086) (lf 2885984291) (lf 2885984291)) (lf 47834057990211) (lf 1071983720075411622) (lf 3391803))) (node (node (node (lf 1122439) (lf 3408249) (lf 1122439) (lf 1122439)) (lf 1053944578930204834) (lf 14966989007) (lf 132507192090799)) (node (node (lf 46731190542357) (lf 12483354682) (lf 46731190542357) (lf 46731190542357)) (lf 12819308723) (lf 122060556427418) (lf 1040475)) (node (node (lf 1286173) (lf 126455112319016) (lf 1286173) (lf 1286173)) (lf 4228341791) (lf 1585318752055590944) (lf 3244303)) (node (lf 3020234789) (lf 8486466157489704943750) (lf 15638241449) (lf 3195205))) (node (node (node (lf 1679505) (lf 3506557) (lf 1679505) (lf 1679505)) (lf 12684992677) (lf 1744981) (lf 9372026984762365821102)) (node (node (lf 10268893331) (lf 16644104312) (lf 10268893331) (lf 10268893331)) (lf 991289) (lf 8389369933) (lf 1153060608667254972)) (node (node (lf 14832607389) (lf 117661971955796) (lf 14832607389) (lf 14832607389)) (lf 1441185969646010416) (lf 195720318328868) (lf 3490073)) (node (lf 56628003266595) (lf 1044953874094915720) (lf 1071986469458690218) (lf 3473749))) (node (node (node (lf 1433735) (lf 11274616837) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 52232641372183) (lf 141303419363537)) (node (node (lf 10330428896601853558792) (lf 14630920282) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 105016045559963) (lf 1135028616360984732) (lf 141304359002353)) (node (node (lf 14966579355) (lf 139652339056726) (lf 14966579355) (lf 14966579355)) (lf 46734412128323) (lf 61029808136231) (lf 3424553)) (node (lf 10920724715757726105608) (lf 981897982156300482) (lf 139104396091627) (lf 3318163))))) (node (node (node (node (node (lf 548883) (lf 3490145) (lf 548883) (lf 548883)) (lf 101716705222823) (lf 7315497035) (lf 130307900350637)) (node (node (lf 927837191354318982) (lf 14228168788) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 122610110881991) (lf 141303419314353)) (node (node (lf 119307817394327) (lf 1916945) (lf 119307817394327) (lf 119307817394327)) (lf 105015911211163) (lf 6376087583) (lf 141304291852528)) (node (node (lf 1318945) (lf 136354072559706) (lf 1318945) (lf 1318945)) (lf 11953940561512599404548) (lf 1612349146650951718) (lf 3195179))) (node (node (node (lf 303109) (lf 3309933) (lf 303109) (lf 303109)) (lf 129204361732267) (lf 15906611405) (lf 1957999)) (node (node (lf 12013707411) (lf 16912523388) (lf 12013707411) (lf 12013707411)) (lf 1466531) (lf 14564368537) (lf 141303956185273)) (node (node (lf 120407194837147) (lf 126454038577176) (lf 120407194837147) (lf 120407194837147)) (lf 8389107757) (lf 140202699579599) (lf 3211529)) (node (node (lf 15235063971) (lf 16913350780) (lf 15235063971) (lf 15235063971)) (lf 12027736546106338197510) (lf 136905372803303) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315267629) (lf 14966972615) (lf 140203907735727)) (node (node (lf 117108525670547) (lf 14630469639) (lf 117108525670547) (lf 117108525670547)) (lf 12416508055) (lf 6241869909) (lf 8389501021)) (node (node (lf 4093878293) (lf 139649252048936) (lf 4093878293) (lf 4093878293)) (lf 12819325103) (lf 15369789635) (lf 3227925)) (node (lf 125905424130211) (lf 14027382921) (lf 9150666052579048063144) (lf 3227975))) (node (node (node (lf 1679517) (lf 3473791) (lf 1679517) (lf 1679517)) (lf 3288719403) (lf 1531274456545656852) (lf 62129856946225)) (node (node (lf 10671546515) (lf 10200743953) (lf 10671546515) (lf 10671546515)) (lf 8120639529) (lf 121510733455565) (lf 69826438225983)) (node (node (lf 4228128799) (lf 131955623329876) (lf 4228128799) (lf 4228128799)) (lf 1597507) (lf 128108474425541) (lf 3277083)) (node (lf 15503532199) (lf 1486237360290627659) (lf 68727060930661) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (lf 128105521225897) (lf 6241755205) (lf 132507057823949)) (node (node (lf 401425) (lf 14630821978) (lf 401425) (lf 401425)) (lf 7583703085) (lf 122060287959238) (lf 9445818464107209818288)) (node (node (lf 119307280490633) (lf 16643981329) (lf 119307280490633) (lf 119307280490633)) (lf 855787295844155546) (lf 8523604047) (lf 3195139)) (node (node (lf 2214830105) (lf 15705342052) (lf 2214830105) (lf 2214830105)) (lf 125908377182403) (lf 131407277777095) (lf 3309873))) (node (node (node (lf 1351813) (lf 3441009) (lf 1351813) (lf 1351813)) (lf 102816082649251) (lf 6376005711) (lf 69826572574799)) (node (node (lf 801725406134829203) (lf 1105937) (lf 801725406134829203) (lf 801725406134829203)) (lf 3825508373) (lf 1794139) (lf 140754200363192)) (node (node (lf 102815008776339) (lf 138548666662936) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021021) (lf 1144036915261587614) (lf 3195149)) (node (node (lf 12013887651) (lf 139654083887216) (lf 12013887651) (lf 12013887651)) (lf 14430101703) (lf 136904835915945) (lf 3473729))) (node (node (node (lf 237585) (lf 3219847) (lf 237585) (lf 237585)) (lf 11879686315) (lf 1712209) (lf 140203773485263)) (node (node (lf 954848893111279748) (lf 15435874311) (lf 954848893111279748) (lf 954848893111279748)) (lf 104465954128022) (lf 51133398294605) (lf 141304224653501)) (node (node (lf 10537361557) (lf 125356808634426) (lf 10537361557) (lf 10537361557)) (lf 140200551866527) (lf 15504007331) (lf 3227927)) (node (lf 1026913085091496068) (lf 14564335813) (lf 130307900334283) (lf 3342667))) (node (node (node (lf 385041) (lf 1089543) (lf 385041) (lf 385041)) (lf 4228243495) (lf 120960776315076) (lf 1657386792662171696)) (node (node (lf 7895918115861830975622) (lf 12482723857) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16711622825) (lf 139103053766813) (lf 141304358756543)) (node (node (lf 6375858207) (lf 119861129461846) (lf 6375858207) (lf 6375858207)) (lf 13624713411) (lf 128108474179749) (lf 3178789)) (node (lf 15503581351) (lf 120410282221763) (lf 68727060930605) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (lf 8560118009301034123400) (lf 13758980293) (lf 139104127590605)) (node (node (lf 1450129) (lf 15436128358) (lf 1450129) (lf 1450129)) (lf 132503030849709) (lf 122060220711062) (lf 1851570)) (node (node (lf 7969714099905612644488) (lf 17046683665) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 499771) (lf 52232909938719) (lf 3350935)) (node (node (lf 88521290481808) (lf 139653278580836) (lf 88521290481808) (lf 88521290481808)) (lf 125908377247941) (lf 1071984270166999206) (lf 3473717))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (lf 837765199746654370) (lf 7449862223) (lf 132507192090855)) (node (node (lf 46731190509587) (lf 11274616839) (lf 46731190509587) (lf 46731190509587)) (lf 169328549068820) (lf 121510733373595) (lf 1040509)) (node (node (lf 837756402579759250) (lf 117659019165736) (lf 837756402579759250) (lf 837756402579759250)) (lf 138551150084252) (lf 6241787937) (lf 3326221)) (node (lf 2751766563) (lf 127007486173379) (lf 132506789388457) (lf 3424579))) (node (node (node (lf 9887797121271134814212) (lf 3416479) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686309) (lf 16174948559) (lf 9372026984762366017742)) (node (node (lf 47830836371475) (lf 16107044871) (lf 47830836371475) (lf 47830836371475)) (lf 1515577) (lf 6241820749) (lf 140754468831420)) (node (node (lf 14832378013) (lf 136351925076026) (lf 14832378013) (lf 14832378013)) (lf 4228358193) (lf 1876069) (lf 3408153)) (node (lf 25841275035683) (lf 1044953874766020804) (lf 131407411765419) (lf 3375445))) (node (node (node (lf 1433745) (lf 1187973) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 120960574849172) (lf 141303419363561)) (node (node (lf 31337759301653) (lf 14362001425) (lf 31337759301653) (lf 31337759301653)) (lf 1531963) (lf 995415378645057692) (lf 140754602934462)) (node (node (lf 14966595743) (lf 131955757547606) (lf 14966595743) (lf 14966595743)) (lf 15235375299) (lf 1062975421309026468) (lf 3309863)) (node (lf 26940786647049) (lf 129206509461699) (lf 13429788193594314162220) (lf 3342685)))) (node (node (node (node (lf 873787397950718084) (lf 3457383) (lf 873787397950718084) (lf 873787397950718084)) (lf 1342097980676988962) (lf 14832771277) (lf 8855504637150434525356)) (node (node (lf 1812111379) (lf 16107217008) (lf 1812111379) (lf 1812111379)) (lf 1080961229026328720) (lf 16711885015) (lf 25233924152)) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (lf 8389107771) (lf 140202699612375) (lf 3514795)) (node (node (lf 1306066984232058915) (lf 138553901154406) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 56630151012419) (lf 132506789404901) (lf 3440955))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (lf 1053944579064422562) (lf 16040730831) (lf 140203907735783)) (node (node (lf 5704458261) (lf 14227767303) (lf 5704458261) (lf 5704458261)) (lf 12416606375) (lf 999920078253801626) (lf 1040443)) (node (node (lf 1946378261) (lf 15704850472) (lf 1946378261) (lf 1946378261)) (lf 8523341883) (lf 193520355377184) (lf 3260687)) (node (lf 55528357437477) (lf 14027382981) (lf 16712081641) (lf 3227973))) (node (node (node (lf 1286277) (lf 3539325) (lf 1286277) (lf 1286277)) (lf 15906218149) (lf 51132995510293) (lf 9372026984762097385646)) (node (node (lf 118207768879251) (lf 16912449543) (lf 118207768879251) (lf 118207768879251)) (lf 3825541145) (lf 8389369885) (lf 2089087)) (node (node (lf 8117414157133615939732) (lf 119860995244116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1441185969646010400) (lf 195719848296484) (lf 3522841)) (node (lf 10846892702916925472774) (lf 1044953874766020744) (lf 1071986469458493610) (lf 3490133))) (node (node (node (lf 1695879) (lf 11275378728) (lf 1695879) (lf 1695879)) (lf 16040452267) (lf 188022797295686) (lf 141303419347177)) (node (node (lf 10330428900450345598984) (lf 15301640209) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103916399648939) (lf 1826911) (lf 141304358969585)) (node (node (lf 12819095703) (lf 125358956118106) (lf 12819095703) (lf 12819095703)) (lf 55530505150531) (lf 196819964190790) (lf 3457321)) (node (lf 10920724719606218145800) (lf 1053955576194228418) (lf 132507057873101) (lf 3375457))))) (node (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (lf 128105521160359) (lf 5436448837) (lf 139104127639757)) (node (node (lf 1187857) (lf 14362001413) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 122610110881943) (lf 9445818464107210014928)) (node (node (lf 101715094462601) (lf 1917073) (lf 101715094462601) (lf 101715094462601)) (lf 102816351084699) (lf 6376054863) (lf 141304157634800)) (node (node (lf 2214846489) (lf 138553095848026) (lf 2214846489) (lf 2214846489)) (lf 14295802051) (lf 1612349146650951718) (lf 3244331))) (node (node (node (lf 565253) (lf 3342701) (lf 565253) (lf 565253)) (lf 102815948431523) (lf 8707854109071898132676) (lf 69826572574823)) (node (node (lf 10403111059) (lf 17046683653) (lf 10403111059) (lf 10403111059)) (lf 1466515) (lf 136903762026649) (lf 141303956054201)) (node (node (lf 102814874558611) (lf 15704719384) (lf 102814874558611) (lf 102814874558611)) (lf 8389107757) (lf 140202699579551) (lf 3227913)) (node (node (lf 11476983971) (lf 17047568510) (lf 11476983971) (lf 11476983971)) (lf 13893165251) (lf 16175145191) (lf 3375425))) (node (node (node (lf 9740061023700435124228) (lf 3162491) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4094009381) (lf 16040714439) (lf 140203773485287)) (node (node (lf 117108525703317) (lf 14630838362) (lf 117108525703317) (lf 117108525703317)) (lf 12819259543) (lf 6241869901) (lf 8389369917)) (node (node (lf 6241361941) (lf 116560715481146) (lf 6241361941) (lf 6241361941)) (lf 12819325087) (lf 15369789603) (lf 3277077)) (node (lf 125905692565667) (lf 15638143175) (lf 131407546245347) (lf 3342663))) (node (node (node (lf 1679533) (lf 3506559) (lf 1679533) (lf 1679533)) (lf 3288719399) (lf 121510599237829) (lf 62129856716849)) (node (node (lf 118208171532435) (lf 10201735192) (lf 118208171532435) (lf 118208171532435)) (lf 8120639513) (lf 139103053766869) (lf 1720444884026638398)) (node (node (lf 6375612447) (lf 136353669906516) (lf 6375612447) (lf 6375612447)) (lf 4765294659) (lf 128108474425509) (lf 3359011)) (node (lf 11745419427) (lf 113813212455107) (lf 62129722662989) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 7315497029) (lf 132507057823917)) (node (node (lf 663569) (lf 15301640197) (lf 663569) (lf 663569)) (lf 7583703081) (lf 122060287959190) (lf 9445818464106941382832)) (node (node (lf 119309428007061) (lf 16644186232) (lf 119309428007061) (lf 119309428007061)) (lf 846779546229620890) (lf 8523603999) (lf 3219847)) (node (node (lf 270365) (lf 131956697071716) (lf 270365) (lf 270365)) (lf 14295867589) (lf 131407143526599) (lf 3375413))) (node (node (node (lf 1613957) (lf 3457393) (lf 1613957) (lf 1613957)) (lf 129204361715875) (lf 7449747535) (lf 69826572574767)) (node (node (lf 1220629) (lf 1187975) (lf 1220629) (lf 1220629)) (lf 4093943829) (lf 12765570287955624935450) (lf 140754200232120)) (node (node (lf 120407194820755) (lf 139648178307096) (lf 120407194820755) (lf 120407194820755)) (lf 103916332482716) (lf 6376104017) (lf 3244301)) (node (node (lf 15235113123) (lf 138555109113976) (lf 15235113123) (lf 15235113123)) (lf 15503843527) (lf 15638257833) (lf 3506497))) (node (node (node (lf 368657) (lf 3277179) (lf 368657) (lf 368657)) (lf 11611234469) (lf 7583965263) (lf 140203773485231)) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (lf 101167016493206) (lf 68725718605909) (lf 141304224522429)) (node (node (lf 12684861595) (lf 126456320278586) (lf 12684861595) (lf 12684861595)) (lf 17114325167) (lf 15772442819) (lf 3277079)) (node (lf 1026915284114751620) (lf 15638077637) (lf 130307900137643) (lf 3178833))) (node (node (node (lf 647185) (lf 1106053) (lf 647185) (lf 647185)) (lf 7449468967) (lf 990910679573102740) (lf 1657386792661942320)) (node (node (lf 1253401) (lf 12483436602) (lf 1253401) (lf 1253401)) (lf 16711622809) (lf 139103053717709) (lf 140203773386943)) (node (node (lf 10805829787) (lf 125358687682646) (lf 10805829787) (lf 10805829787)) (lf 15235326147) (lf 1062977070778040516) (lf 3162407)) (node (lf 8486285992611741450374) (lf 129206375243971) (lf 68726792429645) (lf 3391835)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (lf 8560118009301034107016) (lf 14832738507) (lf 139104127590573)) (node (node (lf 1712273) (lf 1916933) (lf 1712273) (lf 1712273)) (lf 132503030849705) (lf 14564384981) (lf 2039929)) (node (node (lf 7969822186296669536392) (lf 17046839422) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8389107771) (lf 69825364418591) (lf 3416479)) (node (node (lf 1335331) (lf 15705358438) (lf 1335331) (lf 1335331)) (lf 8412670172895966150788) (lf 1044962122311188646) (lf 3506485))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 14027448523) (lf 140203907735787)) (node (node (lf 5704425491) (lf 11275395112) (lf 5704425491) (lf 5704425491)) (lf 169328817504276) (lf 122610245001371) (lf 1024091)) (node (node (lf 981871590655615122) (lf 119858042454056) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564735) (lf 193520355475536) (lf 3162383)) (node (lf 55528088969251) (lf 127008023044291) (lf 16712016101) (lf 3490115))) (node (node (node (lf 1286289) (lf 3441021) (lf 1286289) (lf 1286289)) (lf 12685025453) (lf 16174948557) (lf 9372026984762366017710)) (node (node (lf 10256524826167014998022) (lf 16107233392) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 466985) (lf 8389369941) (lf 140754468700348)) (node (node (lf 12684861589) (lf 138550948364346) (lf 12684861589) (lf 12684861589)) (lf 4228358177) (lf 59930162274341) (lf 3424537)) (node (lf 56627600613411) (lf 972891882010476680) (lf 129207851638955) (lf 3391829))) (node (node (node (lf 1695889) (lf 10200743941) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 990910679573102740) (lf 132507192074449)) (node (node (lf 10330320810210796666888) (lf 14362484822) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11584834534455803985946) (lf 1135028616763703452) (lf 140203706269886)) (node (node (lf 10671579287) (lf 136353804124246) (lf 10671579287) (lf 10671579287)) (lf 1017924579749298371) (lf 1062977070777794724) (lf 3375401)) (node (lf 10920724719606218145828) (lf 129207314800843) (lf 13429788191944442740780) (lf 3211615)))) (node (node (node (node (lf 1089541) (lf 3506535) (lf 1089541) (lf 1089541)) (lf 1342104577880981547) (lf 15906513101) (lf 9298240007368015970476)) (node (node (lf 1812127763) (lf 16643981317) (lf 1812127763) (lf 1812127763)) (lf 1080961229026295952) (lf 14564384921) (lf 25233924152)) (node (node (lf 10404224882845128286226) (lf 117657945423896) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 499757) (lf 122610245099679) (lf 3547567)) (node (node (lf 11208532131) (lf 139653412798566) (lf 11208532131) (lf 11208532131)) (lf 56630687883331) (lf 136904835916005) (lf 3277119))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 13893198023) (lf 132507192058063)) (node (node (lf 5704491029) (lf 14228185172) (lf 5704491029) (lf 5704491029)) (lf 12416606359) (lf 120960977551514) (lf 745531)) (node (node (lf 2214830101) (lf 131952670539816) (lf 2214830101) (lf 2214830101)) (lf 8523341871) (lf 193520221159456) (lf 3293455)) (node (lf 6778331173) (lf 14564253893) (lf 136905372803241) (lf 3342661))) (node (node (node (lf 1417349) (lf 3359103) (lf 1417349) (lf 1417349)) (lf 15906349229) (lf 186923151433796) (lf 9372022478413690945710)) (node (node (lf 10671562903) (lf 16912539772) (lf 10671562903) (lf 10671562903)) (lf 8120639529) (lf 68725718556749) (lf 8523735135)) (node (node (lf 1302559) (lf 125358553464916) (lf 1302559) (lf 1302559)) (lf 1441185969645944864) (lf 1603340847750348836) (lf 3162395)) (node (lf 11342766243) (lf 1044953874766004360) (lf 1062978719843958954) (lf 3539285))) (node (node (node (lf 1433759) (lf 12482723845) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 188022797295638) (lf 141303419347153)) (node (node (lf 10330428900450345582600) (lf 15302008932) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103916399648923) (lf 6376087639) (lf 141304224751857)) (node (node (lf 14966579351) (lf 126458467762266) (lf 14966579351) (lf 14966579351)) (lf 55531042021443) (lf 196819964190758) (lf 3506473)) (node (lf 10920724719606218129416) (lf 1053962173398221003) (lf 132507057873069) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c38b87ff16b7064429c49f391e613f4261807700e6016c02b80cf0a5a13ec4f9890f0df21abc5c682d511ce02f423087d703221c5c3aa80f893e723dc0678093012227cc23f80af0fc21c8441c80bd11ce2d6c08d4b8d8126024402b887501b60bbc065811a97172bcc41c4b89862a23ba53bca7708c12e1e23f8aab95561fa25c2c721019e2dfa5c1c1150586046a5c0c349065d2dfe3f0847e96fb01d402c86f30de21b543698b7d05f208d40d681af0d292df603b805b0bba176c258837586ea0fea5bdc097012a18dc2fd868c96f30a3c3364b778c4a15f25bac09501220bb45964b7385da0b3a5b8c3130db12dbe0c3853c96db2c5c2ad4b6b9422156a5b4c1eb0b352d9e1fe84c096cb1bec36a4b63867a2d860c8835c96bf1bec36947b18aa61a5238fc71f0f612d760c880f896b70b5434e4b59898611d25abc5e30db12d562d286ff0d592d4e0c580b901f12d4619b82d28e1b21343864b4f83220d8a4edc9db00e12d36123824306c52d2e04a80910b860bb410b4b4981720aca5a3c0bd08c52d1610886251687074c2bf4b4185b62cfe18a82b0967b16bc2c94b3b8e560152536c4fd0a0629b259cc21111d52cde25488e7166b02f42304a6d897223ea4ecca6d0ab11c2e38589d896671a6405e884314de1182598c0bd05651f2642487c886670db420a839686630ccc0318330965f1b5c36a84f10c212cb60f28214965707a42ca4b29943e0fea593c421072d2c96320868e9647016402d80970c421a42590c5410ae52c7e26084b9092a029c276813493d313b44f44b1d8936124258dc5a70b292c6616d869c962f284434c4b158e2e1ffc29c4b138fae2c4638b8b0f90761a62586ca990d312c2e27f853896131a745418b0794ca20ea580c25b00d12bd60e9859495df1c744094ad1913e2c045684aeb85de1aba568c89f004e00940118ad1056a1e443ca87170e361de44088aeb0aba226c44785b915de21ea568caf515a2227a582c5490b252bd657a889e9607074c1674b0196020b5c2e1887a96030b54568cad115e221da57fc4a10d612bf61778afb89521aba57cc63714492bde53082b895eb2b4417788768fcb20fc3f24af390c21f82578c4a90d612bbe0128021051e07fa576ca3510152bae2d88adc95d31cf4414879e95cf150c34a4a8d8a8617e42b84741804e008c546471580e21c543a04ae586c2199c29e4ae38d26176a568c2d915a12b861fb8adf82661302568c025004600840c88ad095bb2b344474adb8fae21543ff4ad986460d7256bc19101fd2b56099831095a7183403447818e3e1e023bdc83f0ef52a5654a877a95a303fc5388754959f14343734acd804e00942ae4aa5872615ba308c61115492b2e313857c9593170c3564ac78c4e15fa562c1e50b29280e1518a029587217c560c72110721a6255fc525157b19443784abb8762164a55ccaa90ea92ade13f8084956b1c644004ab38b4a1aaa558c3990af92abe55487a8955b1d6c555c71d10861a72554c8550f212a9e42a880c954b184c0344aa3900e1d6a550ca970d352a7e2de86aa953b0e3c2364a9b8d362a6638c883c8ebf21243af4a97907a2a5641f87aa8ec321343b04a938bca156a3bec71b0ef92a4628d83f709812a3e30b8068951b135c2324a8b8c7a1bca544c85510a52a1e24c86b0950b12643574a83804e008c2314a81893a1aaa529ca530ef929fe28f849494fb18942ca4a7b94760ac253cc3f909811e6638f879894ef1f5c38b8a7590761a72539c69f107629c642a8791056929be38e87dc94db118c535c81110621f6a534c2b50fba299e403879694cb21543eb4a638aba29864ff879494bf218442f4a5d8afa296e51a883894b3284434f4a57907a20fc4164a558a3a1252529c8311081294615382a500391dce41b8772949f1c8441c869e949b169c31e85989497009401182b494930ec451e4a4787260f7a522c6010da9290e25186aa94830e8423e84350af928fe1d885968f8b20dc3e245118a220e8423e4a3d892e124251dc69f141f283c3c84a39863a0ac251bc78f146b218440b4a3382b613e420b84250bbd287e20b8a1e946312642474a2f8ae615c4211860f00d1289e2238a26945b194c2238084945708cc2f04a298c6a1782513c2830109289637e86f09447153400e4a21902e21843bb4a1f88321b4a50ec2ff0975286e111830c9433117c1cc837906ed285e2a38694942b190c509c6fb0de128464068a0f90aa20ea506c8311039282e1a685270ded28260ad830a940f0c2c0c084ba940b04cc25d4a0386920c2a500c8410ab227fe38d881093e711fc23089f30fc127f621285d893f70d2437b49f985460c2a4fbc5490d2927d605b846093e71c843ea49f18aea15bc2dc81ca93df1e3c39089ed8fc211f24f5c57f03a60b4a4e8c009038227424f4c4eb00d1279e19689cc93cb0aa4155801c93c7176c2f0825f083201a24f0c3490611277e151830893bb1be437a49db8e721c3e02a870f0e592766384800893af153c1fc85de93ab153c2a8801c93a700244e8c0550e12212439549cf8e6e21243e749cd8c12181c03449cb87ee272629084b8938f1a4c4db49c5876212321d3c3a713870fcc1bb49c1801201c4386884d0e7126fe39c8070937b0dbc1b685d893770bac08c49b981c612424dbc1e50b2d26d609a800b00d1) (q (ReplayFast.packedGroup 6 0x3092523c0970122291a614c2e50d4130963788c1893e3306c4f88906983b20c441749f180b221d403b805b0c02150c2ec83fb00360db44f84c1b983630946008097012201d402b807700b63074300865909ea0e4c2d083de984f0b5408d88e6984b01d403b85430a821962611c37918431a6460fcb0708bd307660e8903183e16842b74c1f80b6015c1c984f4983b015c02d84f500ee306c03a85790cb2016443a83930ade15d42dd81cb00ee016c00d81a107f6177a60dc8fb120e18dc60cc6bb122d305e2d98aa4982b182c04b80950dfe16c43484a678fba299c1594c138ace1a52608c5a30add1cee39d807094bb297434c4c0191f6015c02d84f5094a30023a7c0710e7a20a43a780d698033004251890e978327945e04c0f8c162d92600c8e70986125c60088f6981b125c47b4c0b832214fa604c83d107e2004603c4ff16b5301643a88af17a1300e34c890e900b201c4024c0189fe2e6a5ffc34917e52ff63498717098622bc43a890713aa150c09988ff098217942eb86c906260c3a5fcc01902662d9a5f9c71717e6241c5fac6370ded2fce5fc871700ea01cc02c80570dee0a8c184830b17ea04dc00b8bf30d292fd60998bf50d292fee1fc89d7060e13025fcc6cf00b2015c19a4bf78bca15625fac07700ea22bc43a8a2313aa19625f9c5d3046d2fc635c891297df179447f4bb197620452588cb1110a5206e02d805709f11c6e19186c88e2f206c38d871700e601dc29484b31226016402b833514062fb635c88ee97d70d243794be98b8223aa5f3c5e30d1a2f9631b890690371c5c40d807700e6139c2944be380ee01cc2964be18cba17625efc7010d192f7635886af0b7a1c0a5e8c0e917391c5e38b871b922e1c6c5e2c6b512252cfe049809101c60bbc08c471b903601dc03984e70a551c5e5e8805700b6147427c881b09fa130c38d890f092e1c5c59f4bb188d60f5a59fc09301222e6c5d84721854a1a5238bc81b098613f45e8805700b6147427c871b121e125c04b809105aa1c5c3908b3f147a0f5c07482bf07261a5451185c4967f01dc02d83a907620fec5e285c48e430bac38ccb9b11cd1c5e5e8890b0986206c02b805b0a3a13e438d890f09fa025c048849707be0f741bc839307320ec447f89030d3620e441d883d0e421c5c38c8817101a20042be85590cc614da515c55114551c6e37c84990d5e2edc37c84990d562ef438d85b711fd1c6e48186f90d5e0b5438d81bf17ba1bcc1a48b3f11dd2f7603b80750dde196437c82d505620c4c18a86d511de172c4ef4bdb86262f662f186d497af2f5c1b04b7d866e1bca38dc7950e3620443c78721102e1be404b8091037e217c2ae85e306f2241c1eb8b7d16ef0e645bb4bc9815e2f225eac33717aa19b25ebc33717ab18943794bd38126024416a82e711ce038c24d811897a3015c02d851d09f22f3637d8ba09797038c58e4bc986f211ca4f9cbab0d29217e0df855a9037016c02b89f31036147427a481b943227cc47984fd00b6015c48b84f5096212cc40d890b120e2f2c04a80970bf61a343128bc9179a1c8442f86e7066e0cf447782a30d2a2f3e2e98310979b20e434c85bd121d2f2e5e485fb098622bc43a86750dfe1764487869313aa1a645cd883b11ce1c5c06e87d7015a02bc2304bc98bf6025c04a8bc30c4a1a4436786ff121e2b0c37386bd066e27e44774bc3812e025434786cb0d15206e02d805709ea12c450c8bc513e6286402d805709ea12c440d890f0d3220e4390881710be241c48b8bc30a922f1e34a82a30d7a23ba5e1c661122e13f404b809100ee01d402d887512061974313857f178e1b9c2be81d3072e1af419b839911de0f5c151848705a5206e48b866109fa025c048807700ea22bc02d8875093a2ef4481865d0c4e241c5e18bc7072e0f5c1cc848b0afa206c38c88630dce1af419b88ef05461a5416682d30aa20bb40f74bc780ea016400d854f0bc21a541518234978b241c5e1c07500b218042a185df0d2a0a8c5e0c2a504692efe2f18558956b2ad434c4bbd812e02441d885ab093a0f725ddc49d0d612ee605e82b4976f0bb44754bb5907e206a32fc5fb0cbd2ece2a485d89763239c5d7c0e302312e7e173869c9433016c02b84fa93e701dc039852d00b6015c27d807300ee14a425888f311ee27cc5cf8baf054a243c34984fd098622bc43a82a7003a2c6441c883b0e421c5c3f087d7143211f25d7c4c30e3a0a9437c86ad0d2622bc43a83c707a20ddc153801c8e3b0bbc38e4b3780b221d40d181ca8e3b23cc47382d5166e02f43ee871d0f2e2e2615982a317112e7e03980770a5212cc4f984fd09862e7a5d6c543120d2eae00b80190aa52e7e34a8b9f1752243a58acb150fad2ea647984a9171a239a5d3c7ff174b1c5c3eb8b349747025c0488077115e016c43a83bb072e0f625d0cb7b120d2e7e47988f70d3222bc43a883910761c8438b87e10fae11fc23080cf015e02b45cec9d5120d288e45788750a96288a5c7c5410d2927ce4798b8f121e27cc27e84c3012602445cd88e70232045416a80af14ed2e6e1738b9983221a7429c8ab5956a20f25c7c07700e6016c02b8b8f0a5a1be427d4b8f971e1aba5cbc1bf05712e561cc8097012216dc1eb88ff06f22e4e0df855c97230a3c0fe4b8f89fa130c4798b8d05de239a5c6c0bd08c2) (ReplayFast.packedGroup 6 0x15fc0e980bf05d6083c0d9855b0bd2015439588490e6e01c4145866f0a66074c45580950122021c438820f0366156c2f4866900aa1cac424873700e209b416d83608ccf1a6441e883f10021eac4208831105e20ec42a880d1156021c43886250c5601c439c884d0e5a214c29f86630cce156c57780bf00a92bbe123835f13db0cdc37b4853810e21c4299818f00aa17a41468670902302bc0498091019e0bac0894709815e243c47f8699107a20fc400883b10aa1da41cf83a10af2024c048850908fe14dc29c80cf013606240c781130e120bac2e247099156021c43886610b82114c47587cf0fa2212442687090e6e1cb4004807100aa075c0dc821b03391f6622f8a6b0ab91c76479871d0fb2245a3eec0cf09011f662bc8479012e02440398057115e01dc34c8c21108220e41bc883110c22ff440e87e107ae160c24083bb03a6033c00c83710982311c09a834905a51c762848699184220e41bc886117fa27b232fc65f12161c7448188110fb2122440d885309ce1c5c26188f301260244039805710ea016c3ee89170df21bd46268aef17fa15f440c881d10aa20c43eb87e708c2120405780bd18352bbe1cb833300320dbc2608695060604d23eec097012214243138c1907322ff41ee83790b86117c47587dd15de2e52408c7d909121c7423c8097012222bc03b8bfa8fb3197c485885317421be438b86f5066e1c744818c4d120e31543eb87d90fb6215441f88310f5220ac618881111fe12a44738ba906261b542f1855b0cda06cc1478b4b11d530c63d586f90c021b541898c310b6e1ab262ac4a918aa239a62bc5e90ab5315640d885309ce23cc2618b3497530644618835d0d5a0b8c2e188ea97431224429881b09ce130c48b85091751286637c86f08cbf214c37f8ba110a61bfc38e85bd0cbd214e50c84a310a5314e37e86aa90a7214c48584890e3a286423c8c518b7a27c2627c28f0ce1214e48987170e3a240c4298c4d0c4e300448b485389121c744898a19189e11e452389f10b8623fc47585e510a62ff41bc855913cb203442a882b16f1214e489871d120615f435a8819122e21544298c0113c92ff604b809107320f5a4f2c91310361c5c43a88af0d6a1ae448b88ef120e1bd45fe869513ca0c0c53c4c4f89462862626c6250c4e1bc448b4bfb8b6e0f7c1ee8389077528a615182d28e3b206c51484e70b56241c2a4871709861a5452883f90982288c5fd86cb0d561c743564a29989a241c2a4881b0e2e1a54528854900b2016c1fc84c114460c1c5fd8a290c45313648385ab0a92206c03a805910ea22bc62689130c0215bc6278647122e0e2435e88ef13ca1a52627c5490eb5313602b805b0d8613ec523c4a3148d312e41f87d898930c1c34a4b9d94d61562407c83f101d122647b8489121e127440d88f70e2e12342478875115e03a46238b9c8eaf20fc3ab4c47987229441b884c09887175c2604bc3851e0d82244c8f709122f0a5f2c49713892f0e5f28bc5122d2f062a1856e8eb71a542ec85db07f22f02244c8f70912242c38b875b092a123c62183b714a21a542c4858f1785310e24f84891216240c1cc88e7173e0f1c4208bc31062189440e857c8eb7206c27388f311ee033c07188e7173e0b9c0c88843100e1d6c5d84be58912242c5e6848912162f946214c458032029c5b34c438e2e244c620c6f118031ae460049d58e0e2f4a244c489092e275261fc5d7061d30f62eb83109877189c61ac90317e715244834bd18e2e2fcc37a4a2380e6015c61b44899036275438b84c314461a64420883d106220fc40e87ab1002122461a8bd106e2130461c8694986b130c38b881b13aa28645118699108220c440e883d107e1eac400848918692f465288694891321d4457848917a21252244c69312060e6424485830afa074c24f82cf05a6239c16a8337032214fc333836094a321d44578a50987301cc02b82a3186f0a9c09a4a238e2e206c50c83b1092a03a45118c3580e621d445789070d2a125407482a3054a2c7c1fc801c97a7191c37849d58e2e2f4c24780e9122621d445786b9120e23bc4ea8c0985461a52600cbff11dd2f4e38b881b09ce23cc34c8843100e1d6c24780e311ce033c0c882e7176302f407c4b9d973a1a5240dc05700b613d460088fb012e024c04884c31036243c5e988f709fe1a64604883911ce21843f0847d08fe0e640678bb097a71c5c6008bd3138a240a5e9c717180223ec40d890f0d76245c2468399091e2f4c43a88af0d362104418881d0afa189437b8907058e03a44ea869498671bec31e86f0983311f42be8a4f941a1f9a4f8c097012222bc03b83dd07be0e1c1dd4817949e205a40dc81b13e2300438b8c191866245c3788be50de21bd4312805900ae30d42f18b810da930d648586ab11fe170c4758c35107e20b45bc4c358b8623ac407885e98671aec47d465f812e025403a80771786197c3484c3185aa0d741ad8191051e239c17888ea985f23ac2e183dc985b16ac3554c19903623ec37c8c18985716ac3584c1b819e045447349f180ae016c4f884f8948f16dc52349f198361b2c4f8890f180223ec38b80970122015c43a88af00b613d41c98a4707ae16ec1cc88eb05ca30ac47b84ff15572aac23e4c2b87260ea42478473014200742a38a17034615d2612c2c70d29306e60d88fb0e2e))) (q (ReplayFast.packedGroup 6 0xee014803a806321b401847a5803e1e92430c02d192921561388ccc809700a4025404581120112023c089008d01160198044808f00cc023408590de021200ac0150109004e009808480230044042401d91ae0072428c8c30039213e45f801c909b237c00e484b91b60072424c8e30039211e469801c907f22cc00e4837919e0072414c8cb0039201e45b801c8ff722ec00e47ef918e00723f6c8af00391fa6456801c80f701ec00e407980f20072020c041003900fe01f801c807700ec00e4031806200723d2c86b003901f603e801c807b00f400e40558f4a0152004c7a500111e8e3d287a28ea31e943a847298f4a1ca2038c7fb00e11cc641487308e2720a43894711906e1c423a6c8370e991d1641b87448e4f20dc393476b909a1daa3e5c84d0f951e1642687848ed321243b4478390921e0a3b7c8490edd1d26424874886d320fc1b4419d90aa06723dbc8550fdd1e6e42a879a8e6b218439a47b390c21fb239ec7b30e791d763d9875c8e7f201c39f47b5900e1fa2360c84f0d811dae42586c08ed3211c360476790a21b021b4c7b506d11cfe3db8368833b1da40ce473d8ed6067239ac767033901c639f80708e631cf403840558e6a0152397c72f00a91c4e398805480131c4c00447118e2200224f9c0ab13e532be2a18cae98a3128c6284b5385b22d4a591c095164531760208c5c98cb0a946324c8785e2321a516c04114590a4604682908183008c06041c3804a070a06cc03501b1035e01a80d683bb00dc0ee43a380720e8a1d2c03907490e1601383848707009c1c1404580420112229c08f08a5011e010804699a316dc5dd4c95849e3252666c09519992cfe2508b3e96f71bec5bd4b758b5a2dd2593c02f164d0eee02083ba88b3025c22c40c980560322065c02b01950a6e04a829a853f025414f42a1812a0a820cac0930329012e01d804a944f010451340ed807a03b2066c02b01990a7604a829c83a300b40e841938126064a0f7c03f03dd0e5e0178396839f00b40e741cd805a07320e5c02d03951f5e20a87d6866700bc1994ccf8b721ac2666c24d0539332e0c882d906b933260ad84fb198f019c19a4cc587ee12e2661c3f70bbd33061dc859a997f0fdc2ec4cbd889210ec3474cbb8d1210f43484cb987ee152432485d8996f0fdc2254cb58c02258a659c04902351e4e41f8792996307242b84caf8c06176420a856e995b05ec1854cab8bfa17fc0344ca9939a1b52653c22b06111cde39b8070994b094c11b4ca389fa113429e4ca181720ca4159473380aa1fec3994c9f8bc615d2418c4c912b920be417883110052ba657480708e1b1c340044c9d898612e2571cae30611326e02a83830e5e1ef641b87bc98fb06cc63e4c998626325e05782b28f7721343dd4c958342073a649c049022532460d481a70611323e34985430a8e323611b830899171894644c3990b25321e02484a90231321626185389907191c37b4c818c4a1bda5bfcb7f0d3131fe13c831098fb178c2bb46b38b86127435949cf939e01c263dc233061131e628e86f698ef0a1c0e9820e98eb0de4639c39918e5296e52d869898e711341eb4c718b721ab2637c5c3177531b62e186b096ff20e44308b7e98d70e442b74ad386220c240a789e28c37183c56946198c32019c30d47c190921f02634c64712c5319e0f282ca98cb07ac1694c6380ca018c30e4c6189ce1b5c62fc4bb0972097c0a78a1f00d131761a38a2698b709f411b4c5989e213bc0344c558a0e14f4215847c989b0194033832e988f0f2c2484c418d36296c2c14c31838a15c255bc03f156d306e1a48a2897f719141a586f2978716fc17686ac975319145d0c34f0de52e56015802f08e52d2e2d8857695df0d4437a4ac18b7a2a024eac49908e1214e20e86d2907b0d4429386f4903b06fc3f0885e9023236c042480d82fa125239bc8490e6d1f8653082b08faf0db41fe4791894626123adc02b02ae184238ec02b005e11d2333c9030cce245c07a865f0e2e1c744ea89068e5b1c1c378471d9206199c48b80f512261c5c31e8c408ccf2f1407ac8ff0cce1c5c32f890f1036240c24484e711e611e404b809109861a64610871d107620f441c837911ce12ac42a883f10c20f5c1ef87d70f561f841cc858d0b5e169c230848108fa23ac48580f101ea142448b86f7066e2f0a38ec9030912206c27388f30cbe243c2618699184220ec41e883906f20e041bf8855107e21843eb879110021f84230872d0a121c7448b472d815e240c455809701260244043887108fa11fc29b85390732033c215813f07b2044c1d285af05aa1f0c475884d0e5a015439cc1bb0e570c7c158471d90361c5c03a805910ea22bc48385490c8e1bc4365875a8ccf122440d84e711e611e432f890f0e2e22ac04384c30e3a12ac07786670d3220ec420883910aa20c443087d7103a1f84230857d1482160c240847d04de026c285874e8ccf197c48786670e132b043f0466789120e6440d84e70cbe11e42618717121e1c7425588ff11e6025c0488699184220ec1bc838110aa0f643eb84610e12245c5e684c30912197c40d84e708f223cc38b890f0e3a12ac1cc88ff18420e04048809706f20f6434c883b10aa1f5c2308709122e20f441f87ab108220c440e882f101a0e842bc88ab012a021c438890b0b8a204423f850b0cce) (q (ReplayFast.packedGroup 6 0x11c2720c4a9115938fe20a84be9c7b16dc2b84e3b8b7a1ac271cc08d0cdd38de0478cfc8be720942f94db185b236c271ac0cf08fd38ce2d58aba9c63038c2508118985712a46154e2f895216ac17786b09c5b1764715c6cb0971271624e89c49a770c5469d4e29857a1a52713cce1097d38962518dcc9c4727546fc84ba9c43380425c4e1f8bf215ba70ec57510de177a70dc86f0ae1386626c8e17817e118270ac2a70d29384e3828d2a9c2311443374e0f867a383618a8cca9c170a94704c5510d29381e1528a1689070e942414e0582f602b2701cdf9097d38060bd84be9bff14f420485389bfb07b42cd4dfb83ce0b2a6fcc14d014603226fbc5a1157537d630086d8969318042ba431b86362d226f9c5f110d537c6062815c9bdf34bc490483189ae20c26f6c541154937ae1c984729bd305a40b280fc9bcf05b428389be9bcb28ec1594de3802a00446f0c013100d377e1e0848c9bbb004c4254ddb9a520302120c19b048208726ecc74901ad026e04d847e9baf008c0108ad69bab1a744864dd3872615da6e8c0e3022d373e1c984749b9b0e4c236409f813e11fa695cd2b1b970bd466b4dc9886611f26e3c5490b35371636b86d50c2e27a26e1c737137e35cc53b845f07020dfc59d80b50e190dee39b89bf1ae629dc05d80b316760dec3864dc18a1211fa695cd2b1b7f1af44d94dbd9ae62cd26dbc5430ae136d60d382349b0f12846ad4d2b9b0e345c35e8945134e36d449782dd017a36dc3cb8aa914de1ea459a84c30dae1b4c18985fb1a5622326dbc2b3056a0c4c0df8a45132936d635e89a7128a36d44d882d71152245c18a80ef122a238445384a9185a267c6db8995037e22dc40e87950f2e178c4ff877d14de1b4c2ae84c313d20e041bf823f08c236ee05f80b716761cbc3858db98e4e075c02281fa9b6f291430085430b6e1b4c2b8825b13d136d635e89a7128a0b7c34e883b155222dc5a08995036618042a186d30aea36ce2618c229b630c546c94daf94ce11826d6c0e3093e0ec42484dab83d60ee46c24da9811202340ff426b84d609bc0fb4da58d3a20ec5328da49b4f1cdc4df8b3b1ae60e042324da58e6e1cec4df8b3b1ae60dec3888da3816e29da1bdc37b08bd36860718d9f893e123a5c2cb850225367624e8c2c9b3715d46ccc5431131365e2548c2c9b2b12741ef4d93817a332c55782b29b23154411485da9b1f0c540c4835c9b1b13640c785389b170c6c6c4c0bf0565361e68b82f50d7a245c4a289b312d6269c2738c610dae1b4c4d883130c020b5c6bf89949b0b0054008803e8b3b15042fc859c9b07150c30285748b3b16742b84d818bce11443354d7f837e29ea6bec1bf0ac135ee177892c9af301543fa84e298bf1b5c62f86d29aef11043eb4c6189ce1b5c369825f0e3a3184686815700d2287c25f80a319c1343627384a308e113362668d0c9aeb18d42c94d7389b21354387431985be0c626b8c315056535be3ae88209adb298415a4d6b817a29a459a4a818b6e2a02575c4a115d5344e34d8d13107535a63a680d89acf17d402a88269acb12643554d63920223344ed4d61837e2f226afc88d05de24ba5e4caa7155215745e482b49abb126c6adc0e3091d35660ec81d71381355e39b87b89aab06cc5a04d538ae615bc12e81ca9aa30a3c1ad4d4f81c60b3218cc31903760ac26a6c7c10f71352e147888c9a8b18046a28c590da535262db86aa9a8f0a3c3374d458c2e150c36a825b04a215d42ed85df071a110c5944d439086201429b4d4182b613d269fc0bd098a1182521c5b7148534f62d885709a770a3c16b835a9a7315042cf85929a6f031c23b4d358d260b32699c8b71a63283c58c40f181e214e2201c40307c534be2538aea9a5b033c1664d2b851e26b2694c7450e5d349e2518c2c9a4b023c045853c9a472bf448d48fb91f6005400880130fdd34861c28d1f80121efa68ec6471301346e57e89189a330bbc3564d178d7a1afc4c44d158bc61b4a689caa9116d34462f184c30da5343e26a8d0d8702117a45bc315116d342e35e86bb1295342668485030a1225b2684c97b09fe2622683c2250bb9341629285270029340e21d844507b934066738373092133fe1198ad299fb114422789da99f70f341e8868a99f309f414081b099ef07a42cd4cf5846632ac2ed4cf399561762678c083088233be2f088a5046933b635c895099d71114220837699d301e403e852899cf010401e849099cb11141dd4ce38d6e2602670c17b026928e651c89a099bf112432e8cdd80fe14b266dc07d00f214b266cc6750cfa176266bc6b919ab1ad44ac4cd38a9e1a52666c17f01d932562a58592947317944c648e3803606b41fd85e091bf11cc0ac846c917f1c5c27288be91b703a416648d78d6e1ae44a548d3807a00fc16848cf80ca04d2465c041007e166a463c5d9114a188a437c1a110dd230e0df8a38917f12c427488a500d122ee2518c2a916f0b5c459c1bf056122be1fc8376915b16dc35848a58bb2094c2f0488d83220b8c1b1486f849e072a435c1bd0ab520be29d882f0ce1007644e801c90a32224428484f910a213a426c8a51099212e450884a909322a442448479132211a41fc879107d20de44a883690532244414480790fa201a3fdc8810ff51fbe44687ee810b21d404247ed90ea1fb23f4c8730fd1) (ReplayFast.packedGroup 6 0xbac403828f1cc60c643388339067638da77fc05d005600a475381131d521bda773c0cf01c63b9a753c05d005600a47534ef39d6622a476e883b15520a8c440871d110a362c6b888791d82017c02e802b005213f419786d90bc63bcc31286f705763a9e1a882c71d4d3bce006800b001e0a8c44083151dba211438f8841183a2e1400e866b0cda14cc145828d1de60d726b8c71d110a3b7441d8aa9001e0034005887510960a8c44082e1017a35c2567c2e1141d10263168ace82830d840a0835a8293101c204845e828705241ae8143027e11820a4c149028a118277acec1005e00ac007800d00162e5423a84e709861fbc29f8537032213fc77a4355801e00340058b85003a21cc436801f051a0d546c48cfc9dfb210c4028841183a19bc1ac853e9df70bf411a4ef99d821a4c00780610daa1b6437485d9088212c41fd4ec1801e00340058ec09def194c0424ef590f2126c4284ef3866e003c006800b170a007443a884b10da007c27e816d0dee38dc3128e969d6f00bc0168eb68e5707043954b85970a3ad2763c33d1d8d3b86007800d001621d416d884a9d9b08c42ed4eab801e003400584c309ae1c744274b85970a002c006800f0df63b025c2cb851d563acc77088a89d57003c006800b1d9a3aac4544ee185761bca769c18d0a7d2e165c28eb49d571af47634b859dc20d44769802f0056002c007800d1d56213c23a84c310ea212c02e80290c861bc427e85251d52222458c8b9b10722e1443c4ef18bf2226276ec00f001a002c43a869910953aae007800d00163aac18983231dba2132777c3b111293bb60df8b6b96d61a6a775c18102f60c32755c00d0016003c43a884b05b63aac507883e9d570034005800f1d6622a443a884b05b6017401580291dd63bb44288eef02263aa475581929ddf121c0708ee30de13bb6007800d001621d4425805d005600a434e8839108a2bcc38f8eed0226033c23f84fd058e1bd2776c18506ba0cdc75486f49dd7003c006800b10ea212c0158029022e033c6e888890d3a0b1c41c86f515e613f423f4ee98bf215d2773c47f11113b960c8835d0f562a645cf4ee38c8a190c0424ee19d9a1bca76fc05f005200b4109821704e60a7276ec6d50bf6226276dca6708c93b6614781f69daf179476ac32310393b464158a890e35374601580291ba13b3e0df828f1d221eac1ad4ecb85b20c5474e41718236045c0b8819290eb21d475a4eaf857a165243ac2a3001600340078ecb109a3abc43a805d00c23b442918ece9da3003c005800d1d5e3b2c42688750df23b443798449010a193c44c4ed19d5e002c006800f1d96213443a81811da23b4e1a780849da31bbc349800d19e222624dac351010921d64da805d00c221d4767cec909e93b3631b8898936b1be437a8a1905060d34042864d113121d650c86f90dea0a0c43a805f00ba01841a88085136a110c2604ecb9d5e017403086c309f63b262518b949d8f0a8c3fd4eaf801e00340058eaf1d833b044264ec589fa1bd2761c5e500393b061518ebf8d72220275ec9f5038206e405f8ebb87023ae61bf89d29d6f178c2f2857511213abe7578eb591523ace15186bd11013ac622084be9d5f017c02e86f90dae0a8c1974ead89322e52755c1730de93aa60ba81929d4f064c08943258be20c943644ea58c0a180c0344a4f8902293c2c14ea38b7a0f7a4e0c39f07422702580c6d50da615c40ad8b009d430cac1968c5900d2108c3694e9f98c2139c36b86d306560cb421180689d3b02f453384629d370dac1dd4e99861609441884e978cd6295e52b869a9d2b06fc7484e779cee1562749caa710553a46407855a93a306e44e84d758a9235d2746c0391d193a3e24c848c9d1b1c3c7414e8b863a133c6d74e898a4a194437b4e878a963a162a688469d0710c40b689be9d03079417682129cff02c41594cef8d2633ba73ec38f1c8d39ee0098015007935fe16f8d7e9cf318d42ca4e7786f211b273ac5fb134539261bc8e48941f02f45cf8a0f056539ce05b87109ce31d743f545f38e6617ca598c2d9166138e60478e38951f18545474e6f9b5206fc47e4e6d8a861804016802f0ae939ae01c8035090139a639b8e678e460112732c0550fa535f61c085e71af937de2a08df69cc70c546a84e61916e25f26fdc2a51bf5397e1bc845e9cbb130c5b84e5785c606441b04e318bd219b270dc1d70afd384e2a486010b42386c2ed4ded8976372e6fc84749abf16846f64d2b9b961af44a2891511c2229c69589b31c261bfc4d6831505ae0a3c72e8e57132a06fc45b8795155230743be87a903fe07dc44683631abe0d6c021826d125e06140c785331c6219c44bd85e70bd21c3c6f34e5d928a1bfc4d6828f05ae0c5472b8995037e22dc3ca878f15521df457987a903fe07dc44683631abe0d6c02181d3125e061419b8e3105a238d44bd4e5b8e4e1cba72cc4e708d9395e4a286ff135a0a3c18a8e57128a0b5c18a82b10366269c30085431c79395e55487a9111a357c720892e9cab113c22881890672276a709c6bd128a26c4614883b1552384c45b89949ca314dc0b3853e9c271af44d98945136230a441d8aa91c2639445a04e5388a2103c3354e518366182c4d38e4f8a8616cc2b84e4d831e051c29c4e4b8726391a724c0af08e9391e24b846c9c8b126c2384e4389ce)))) (q (q (ReplayFast.packedGroup 6 0x3c8c007800d0016033c07c875315e6370424e885095f72bec3fec7fd02e321e425481708ffb35bc44485090e3a2214007800d00161ad442686ff003a3c8c05e8191171a13643fe853d1d0203e47388dc09d0311342848f2306aa00bc01480cf01a60b34167833703a637443d587e5176a11f45638399112a16ac1ec4dd1832221b400f8ccb06c20c7c1458e368ffb1c744428d6f11121424006800b001e2c844488b8d09b2064405e86b5109a1bfc00e8f2306aa21cc436801f10021ff44048c4b0eae297c38f80f9019e034c166833719960d84204831f0516369a6b7c00f001a002c35a884d0dfe007438e88851e460d546e8883f017a06446b7880110121d5c5da871f01f2033c16682cf066e074c1b08ac7051e2254740887c9adf003c005800d1ba220fc0c8871d110a02f435a884d0dfe007459088911e4600bc0148d6f1d6614f4226849d07be0f5c2e185ab0732201c41b81bf159629c440c4eb386aa002c006800f0d6a213438e8885098a1fbc34a84c31ba220fc0c880bd0dfe3c8c27e84bb09723ca43ac87ad01f2383c06787fb059a125409883451d653ca6007800b001a0074506849d001e003400586b1091a0e642c48acb106d35be791802f0052003c006800b0a7214fc27e844d093a0f7c1eb848f0b560e64067883701f235bc565471d9d921c725ccc33f0682276a38ec00f001600344258f29107e3ccc006800b001e3c8c1aa82cd066e1c7442683231dc91c7619b8f23001e00340058b850e3a1fbc26186a117322114281871f115238341a487fa9e67002c007800d1e523afc798c851092e2e52797c6fb0de93cae006800b001e017c02e86c3066a3cac35b87ee9e5b3c8c3504f2b86aa003c006800b108e1ae43fd8309046202146cd86b511513afe067800d0016003c791835500be017423c869d01da20e40be817715e605cc3f78b85109a0cd41858ebe82e713fc23f410586aa0174082819302e60b320b8c05d005600a40b84f2980ba00ac0148f25894a05c26e8c4a11ba13c8e16d88a11e463c944544ef7801a3bdc6cc4f2585aa0b5c43e85c31e493c9e26b845e9e470034005800f1e460b5c4034f2385b6228416a85c31dbe0b547914f258d5a1bf476f4f23801e003400586ad0dfe3c8635a884c9d0300a401685ad1d013c6e1aa82cc9e2f0d54167859b019e0e641dc848111113c4e0f28c6719fa083a75bc4b91cdb11242ec4d9b8c9a148437b4cfd84ea0a7265ec6f70cea1bd24dac34f13692c8675b8b20993f09fc0f74bb183222ec2590cb211e2622a2590cc9f1142017c017802d19fa227437e85b10d5a2c841768f21069e0d4414d80851dc632f45124cfd8cc200bc0168cfd1b35366614081ee99fb33f41aa85630d2933f602f802f00c200b467e4c9f993e22542a083550d29327e017802d1e2e003c006800b193e201c16f869b108a1c7c4208c1d1b320074147887310da3c6c336836306b6189c314862b02ca211c3988e6d0f3e213435c83429e37003c006800b1e353c861aa800d0de61bd477186451e3f05fc78ec1ef05a53ba61aa82cb05a6038c1794d999b323ba444c4f13801e003400586b51e25327e16d800f0016003464f8f1b86463c4a78cc77103b93c5e2f18d9a9d5709b47554f1583320ac2755c26706b5327e007800b001a327c00e8eab1e27213475bce6d11312d262a18b489d571a7441d8a891d563ada788c191173610b629f842d08a53ba6017802d1dd13ade007800d00161b247538eb69e1f14fc786c66906c53ade75b88470a862242785c4cf08c13c2618f82b10487090c1ad4f0786260c2a782c321031e3b82781c6370e0d3c0624d84729dff08c41884ef989362e5277bc6511ded3bd613c85da9de708c41a583109de308dc1874d8986423622770c69d152e0d7276ec5ad0d613b0619180bd09ae36ba533c0bd14ce2cd268acd150ab13a9e2f286c89d171a7472acb8b090133f62bb861f0a8615ca64fcef1005e00b42da8576970b00bc0158b5789ce11d243ac0bd1d150d56349802f005a327c43e8355112216ec2b94355801e0034005887510963b7441d8aa9054622045a083151dc23a9c422871f108230745c2801d10da007c0e08e5505162d5c3358cfd06ba0cec1aa8e37109e0c6c5ca84a510f133f6439886d003e063c0c48cfc96af0034005800f10ea212c76e883b15520a8c4408b41038239545c2801d16ae130c421880514ca155c3348ef508be221272ac00d0016003c1518881062a3b847538edd108a1c7c4208c1d170a0074439886d003e0d8c337835b031e395264fcea71dba210460e883b1552003c006800b054622045c2801d0d2600bc016828f116e19b464f88909d6b177c4234eb3887e0212753ceb5001e0034005887510963b741518881062a017c02e832f0c4a2d5c26188450e3e3b0475988791d4e1bdc37986cb1df22262753c2bb1d4d3ace6658b9b066e35c627e86f696af3b846b888791dba20e45798eb311523bcc7738b570c4a3b7441d8aa90016003c00682a311021c744428d8b108a1c7c4208c1d1d822e1400e886d00be017400f832f0db2178c335866d05160a3471b8d8f8676363a5abcedd10762aa415188810e3a22146c58d7110f23b0402f805d065e2d5c76e88450e3e210460e883b1552002c007800d054622045c2801d10ea212c436801f1dfe) (q (ReplayFast.packedGroup 6 0xa427e850909fe22a402f839907ae0f6c2e286830cee1bc223dc05d111200ac007800d0016201c0168f2305de20fc05e819110f21f8c3ff847b10da135c284884d11522bec37c8ec490db00b4017802908fa14f41cc844d07ae1aa41ec447b80ba2224007800b001a00b4177883f005602f47918191100e21e43aa80f901a2034c590889110321f8c52081bf10e621b400f8b8d0fb211ec1bf8d590b0500ae007800d0016213c764800b001e0034427805d1112201c7918b211122212c01587ef170a21340df889d864629ea440cae9068500ae007800d0016212c017802b09fe2e54252883f16b22e6a43ec02d1e46003c006800b0ef21df442086a111420bbc41f80bd10f11456069851508fd10165908891001e00340058807005a3c8c177884b0d323bb40df883b0aba2aa443e405f80ba22245908891001e003400588070d322104506883915e6290441d8aa710863c8c439886d003e120462080d301a207646ac89bf06fe1cfc3e58559080a0f9202ec05f1152003c006800b100e00b4791802f00520174313889d110222841778ead107e22140c880bd10f21d543ff8bb1093a123c6518ea291032c84448800f001a002c40381bf005a3c8c34b86991dda0bcc41d88411df22a9c554877d110a157443ec40f1d010176440887d13da146c773805d1d5200b4791802b005226d4071849f022927b6440802d13da3b9c16183ad092927b60168f231b4226d6006800b001e201c1aa883f05e63ab444280bd10f21d5440c8bb113d521e65908891010b06fc538405f90fa2204007800d0016201c2bc8f2306aa017c1a4851d10f21bd437b86251dc63bdc00e82d301c620fc4f689b50626278413e80851b3608da4f6cf2316422244007800d00161eac3d68a99183a1a845bc88a10bca1be4426488190fa003c006800b1102201a4dac00f001a002c4038191111a0d741478337113a21e477186f6910322047918b21112222dc554883b0d422284007800b001a0c5424e802d05de20fc3d48795141a26d45b188a8936b1474246848f07320b0c640857c90fb003c006800b0fde21f435f8880912b0c5440e487d8016003c00687ef10fa0d2435d88a890fb002c02e857910f204dc007800d0fde00b4791887d0f2e2aa4537883b0d4222841778ead107e34fc442487d801e00340058807005a3c8c590889106aa06fc43e82ef1d5a20fc44280bd1e0e0ae243ec57906aa00347748c7f03dd21e61aa800d00fe03ac78e47fd81d60b4a0b8c6dd1a5504160f782811de9018622682870d1500b6007800d001605c442587fd020a3b7c4038f230d42210460e88450e3e20e45798355005a22a443c888900c20e642408b03019e225416683af13690186007800d00160074147802f005201841ec844d0ce2351c2f18625108e116402f800d010610ec21b86f70bba0d2411a4879801e0034005801d051e00bc014806110f20f641ed844d093e351c22c883f0c4a395c21d89ec90f30d54007800d00160e641d683b1136a20dc16581d3188100b6007800d001605c442587fd020a007476f88071e461a844208c1d141a21e41cc802d15963bbc4284879805e00a4007800d00160f642268d470c4a189c4238b05112900b6007800d001605c44258105003a3c8c3508841141a20e4579835507322b2c2408895019e0ebc1668ee700591c7622683d8820b0414440800d0016003c18a817110962c84448871d110a3c8c1aa8b8b005a3cb416682cb10762aa445b82b310fa02f40f08f1710f100b6440800d0016003c18a87fd02e2212c59088911e4600a401683370d3a35fc422887d0e3e085c143835a97171ff4007800d001605c44258f23005e00a422a83d907320eb41d78889106e1a745c58b02820b1ff40178029001e0034005810510a23ca47738455075a0f62794c00f001a002c0b8884b0e3a221479183551e5a0b344218aa317613b9e1a383450109041638e800f001a002c0b8884b1e461a7441c8af30ffa0d54082839909022c0c0678895059a0b3c0f683af068e0212082c479005e00ac01483d907b6115425581050226033c06f8ee71b82021427e88a90c8a3c6e1a286f696073c8c1aa84811882033c5814bb1801e003400580cf01c62ec441f4f1781be0212759c6c518411ff6791800f001a002c0b8884b0d4221043be883b15522a9c38e88850ffa227475985c110f93c4e53284629d672c84448800f001a002c0df85a7106e15741c08e8186fe2c8444881bf10e621b400f82b50e7202f46dd47fd9e46003c006800b02e2212c350883915e621043be883b15522c8444883550cc21ff440385c5037e0a3c45b81f7108e1fec0e9854905960d1c1a280850c923c5a3fec6611e46003c006800b02e2212c350883915e62104506871d110a0d543fe88371d023c6c165800b03a607842bf8ac70c4a22a437b84fd02fe3b9c042852519993a06007800b001a19843fe8837108a1c7c4208a0d00be00ac014802d066e33f410781d305922b1c454834911020c54507835d10f2061464947fd86aa017c014802d1e2505c63fe81709adf27dc44a47fd8ffa22a4006800b001e1c744428f2306aa03bc57d82cd1d82213437c86af093a333437a4afb866e0d246d888808ffb0034005800f0e3a22141aa87fd0d5e1ab457d883f1ade0b3416785c30b56327a6b7c191017a) (ReplayFast.packedGroup 6 0x21c03a807310e201dc23a80af01f203fc06980d119d223ec27f847d18aa2e6c679840d09960e0c3dc87bf0f821ca41d2886d008d33a61bc847503221a744218aa3015e03e4068883915e620ec554845b115621c467484fd1736103467983830f720d543854cf386ce11f2674c4bb01de372a673c5e30cca336e36c831306c5002e0058e9e9957002c7504ca9801639ea547c00b151d328e0058ea49933002c6544b0180162c0262fc00b18bd32060058dc498ff002c6d54c738016361262cc00b1a892ec60058cf4972b002c67f407b801601ea5c5c00b19b52e160058cf2917f002c45f4079801601e201ec00b0079234e00588d280fb002c03e403f801600fa5acc00b19cd010600580409197002c4654b2f80163402590c00b18b1186e005861a95a7002c5694afb801632aa517c00b165d1846005861093d3002c4f44a01801628ba034c00b00d1278e00589e2939b002c4e649e78016279a4e8c08710e222a605e819100ba03fc6de8725008d228625f8717098122660ad8151061919fe75e846088d3002c020803b0fda11a42f188a9114220a444c89d10946212c500801d0d3220ec5538b0308ea0f643ad867f0dad280600588a1105201044e888990946212c23485e300762bec34c883b154e2c0c1ec841f16b1274644c84a30016226445088a908d21fb44e886d707a211d43ad8157139a2c824e8c00b007a01044e8800b1132212c450882908d219f400e8a0109fa1a64422871f10762a9c45485e30d86116c3f487a508f233a4256855b094a0f442ac883f08ea06445cd82e7169a10346bc813b0191226600584690fda22640058469115211b421188a106f211c441485e3008200ec0638157107e1b5c5ac83dd0cfa00742ac881513fe1c7c420869910961be42e18849100e0a3c7638e5696b3002c234807d0cfe1162450c8a108d12806423800b115211a42f187ed139a2d64238846d018e0de441f8a01173d2d8e553855896b3002c3f68469139a04ec303803d0082125442886611152178c01d807d00621fa43d284a50d3220fc22c883b108220e442182e1154e2aa460e8af315462c0c23a83d9015e053433b8355056a12ec0df81c10fde201c27f81730b5e11f40688837073e2704385862b1b022cea581c3790ab12bee00585550cc222a4234803f00f600ec3f686d70626097c59089cd039e2c0c0ab8afb08ea35fc1e88211100d2c8612f861d18c62ba61c78a7188da11d425280c89153002c23487ed0d961b4427888a888d3002c01e804108d2274651e885088d3002c574884b13a229c434c8843100a01f4277845909ce1fbc261803d008200ec27f8539030a11a458e8191107d2c76252811495d3274c574885093a7002c4e94ae9801629c4278807909de064c03e89d108b2139c3f784c3003a00f4020803b09fe11a425183dd0b86201c1478115107e0644171853910121c7c1b18e5706263b1c36a86f9109129c636986d914e21be400588490fda128c238846d02ae0e3c034832b0d7a1fea538c00b00f61b645828a710d2601f44258ae908ea3ad4583c41507f52c161288efa9607095c14e4afb88e22ba66988afa94e3002c03c86d914e21b4c4e88ae90df21bb4425869910762aa457d847508e2002c425869910762aa418982db056206cc422871f007e00ec46984a5107e0bcc0c883d106c60a1c1084afb862602bc16d82b295d3002c03c807d0e0a14b44e9c49919cd27460058079007a010403e89d10da61b645af86ff062621244258ec713a629c42968b1d107e2b5e1738ee494e312ec50e89ed829e04d24e9c8490d761fba4e8c4e70fde27445b286bb10912746005807d09de139c1fd87ed18b21a4c1288eb488d3056427a846b08d20f5a4dac24f046922a66548846914318044234899939a211a448c51706821b9a444c5090a6d22161c0837f13a121f627386d9193211d243cca41073e0f9439f486d88f606dc135886c90e71204218847e836f156c43581b690db35644df81f7048a1c3a135c1d904d615fa33bc0d308fe059c07c447b837a06de0db89d2880b06fc15a435583720ad2193cb0708c500b62a4864b1d9900ae32386f280531bec379401f864e29ea005c00b1131003e19b8cca80170d540058d6e801b05dc076400b8016003c006802d00560bb442582eb107e00a44428b2111223c8c0f886991076210c5518aa9017a01746c48f1316422244439801f07021c3c392805f808e2b5a02ec31f03820ae2017c4ff08f900a6007800d00163cc4005800f001a01743f7802d00560bac41f819105da212c34c88450e3e210c402883915e63c8c1aa802f00523afc0b984ff01a62e6c23e853d09960e6422683d9040e170400e8b511ba10176007800d001600b401582ed10961a64422871f05d620fc5c2884d0646332c19b805d11123afc007800b001a00b401582eb107e0644176884b0d32210c4028841141a3c8c1aa802f00520b4c0e98207188215fc1cc862507b2113429e84fd0a121bdc454405d801a002c00788450e3e2e14426832319960cdc795849701d6147c247402b80ba2224007800d0016201c01780290056116c43e847b10961a6441d883910862a9c5798805080a20fc255819100be11f4639853c80bf003c005800d1642201c02e8889005611ec425869910fa20ec5538405107e116c2558579005e))) (q (ReplayFast.packedGroup 6 0x2d165538289121e3acc2ac44e19156021c438835508c2118c27084df1d71230e03b807500e601644838551039e18842a787ed05d211d405184bb1de91cf63858ca116751c66455808710e215f42bf8399092a23dc288839f0cee17046ac88ea8c4323fc144890f120e152448186991082283441d8aa7012e025404883790ab215741e885e30bca06fc48588eb168a1a2a2b4c289121e1a644208a0d10762a9c04b809501222a4c5b6890b0bc617041ec8b770d15121647f8289121e15244818699108228343be883b15522a9c422854f0aa21fb404c869300ea01640e784850bca17bc2f8890b0ad223ac0f782df118606fc2ae826b06f20ca4310837f11e611d405082ce8c4321c4043872f115618840eb871086530ca453d46219156021c438872f16761c443c1821f0e7915a604a80910b82085a269c0e909291216144890f0a92240c34c8841141a20ec5448aa70a9e15443f6809905d222ac04a8091010e01d4039887100ee30fc5b6855910be07040dc8379081a23ac10781d30b060d9c3858b3b09c2134c47988fb08ea028c25d42e9976e0a2448786c300b2016c17485e30e322f9c24286210aa2153c2e687ed0ad22fbc77d8b11187d2fbe04b809100e601dc02d83bb0a520f5c25f8c3b014611c22b4c2e90d86016c02c871917ce12143108289121e23fc2f184fd0d3220ec41c8aa715122bcc2ac8c3f1df623dc6798ef8890b025c04885450b6615a41ec83df090a33925f3c05900b6187c2a186228e33016402d85490a821882174cedf17de242c5f38289121e16cc2e088ff11d61c6477d84d711ee23cc23684a511ce1a64174883b154e06fc674855c8e330a244878edf17de242c5f385a71206170447585b311fe13f478b88f308da129438c4f178512243c27e808700ea01cc43880770d3220ec420883910862a9c5328a0d15e620146f985370a721adc47d851d11ee11840a48a411e0f04fc732ce6508a53bde3e8845297df0a244878ef708da23cc26b8bee9df701d403980770a3a132447d4bef9622241c2a18bef187d3bde2e38289121e3bdc47b84fd0bca1a6441d8839154e2a2457989070ab233cc61f8ef9881a0a24487808710e2135c26e88f3070612943df88e700aa0b8400f4c3f8a9e15443f6869300ea01cc03b86c90d6e1ae418988fb11de04cc61f84be9def01d403980770a3a3bd635b88fa9ddf1fb4774c551120d3b7e1bc8289121e2eb447f8edf12162f9c2e088eb1dcf1a6441d8aa717253b7e144890f06f23a8e2f28bf3962e15625f3c097012a1a2c374869085130a242e34ba389fa13fc76f42898512128c5f98be71216155414480970122016c61d849d0b7a2e8c1b983d89cef174425c4be78512241c2a4849d17cd30be35386a3042d2f9e5f3854f0aaa0a2432f84a31746170c35188eb10be178c2f286d312252f9e2aa82890cbe22ac0438871102620545378799094623cc24e84a911ce2cd405e84d909ae118c48389130a9215442a787ed174602642e186a3110a23ac36b82dd178b0c4c15c4b978952128c066428997e6197c5cb88f308da0dbc5d688ff178a242c23880af06f20a2404b80911206241c2a887ed0186239c617891714da2bb4431880f176a157456581bf17cd30be37c891305b217941918559102a1e641594be7873230ba5e2c2890dfa245c37f8bc4972f025c048805b08b62eb461d8b971d46242a5cbcb9700b6116c5d68c3b0512197c04b809107be170c5f389170df2244c26b8e7710b327fc42c871a9cef23ac42f88fe97cf29b45f38a0d10ca2bb261dc36f072d2f9e04b809107be0f5c2c483991596240a576cc3b120e1af457688ee94db01d4039807700b613f428488f7091a123c2818a6d06e623ec1fe84bb0aa2029c3f64b97975a23fc22d82890cbe01d4039807700b6179448989070df215242a8854f122e240c3f6839718762ff45658a0d10ca1af44778aed09fa140c50288fa95db15442a787ed0d2601d403980770dce1aec19b88fb026630f425f4a9f826612fa144cbad0d5e0b54355865f11fe2f9c48986d70da60c4c2f1828911e611c473b80af102a170c3cc8b9711d50a2647f86ab153e242c32f8be712261b4c2f18289122e016402d861d0a92240c2a780970122116c1cb85c307ae23ac1cc885f15da2b2a5f3c289176f1ad448b42898d560a242de890a9703025c04a8be685132eb447f828912261abc16a8ed7176d171e483854311fd0a2632f86d70da60164330805b0d56158c30e85c717021bca0eac28903aa07f2772c0af08dd3b8e18086d89913322423e4edf897223ea764c50917353b1e1ee8e9b07bd3afe1bc8bfc9d7b1dd40ee46038c060e2c2ec844706ed17ce5448a6509ae117c4fa80bf0be61b2275ac2cf193e0b32758c2330bbd3ab611883090506176a752ca350af93a8602583d89d3f12642364e81884a056c0344e7b86561b526e8c6d70da60cb43084dcb83c616526e2c3ab0b2d36ae01380250ac136865548a8914ca0b6c191871b13ea29ec7598d890be70924442840f0be5361675884ba9af302fc6c68adb95b611826b7c8e700260054008883e9a8b114426a88889a63055c0644d018dea33341694b8180b2015c5c04cff86ba0d8c1348cf5851a276a00fc1c1003d33a61bc869d10862014551883915e62104506877d10762a9c0c8845b1156) (q (ReplayFast.packedGroup 6 0x243c02f88f30d3220ec55385e30ab606642ac837f04de15e41748913115621c42a987ed0bf602642e2870d03e23c6206cc485091a123c1b989070aa203da004cbad11fe0a24487805f11e61a644208a0d10762a9c27e8485001206cc06c855906fe1464310890702ce15442a781990fda160c1cc84d28c43189402f8bad09fa1214144857900b630ec174891301ea025c04a809107be29b424789170c421bc437b86fb0b8a0b0c10741679082283428c8435108a1c7c27e848508f22eb4174891301ea22ac043807500e621c403b849f120e239c2a8854f0fda026438687110f860e8c2c1826f0e7614140b388fb0b9a12e228cc48508f222ac438857d0afe10c41d181990f86241c38685510a9e02643f640d98512243c34c8841141a13f424280d90afa0e64602849481ef03a43f640d9975a002447f85570512243c02f88f30d3220ec53280d90822117a06cc43500122eb447f85570bc60a24487805f11e61a64422871f108620144208a0d1076299427e848508f222ac04387190b060e64246849f1036239c3fb8167137e18cc22f84c50a3100265d688ff0512243c02f88f30d32211438f8843100a210450684fd090a11e42708b6d07020dfc00485830afe0e6421883a3091a206c3e14009975a0a2448788ff16da178c02f88f309c20dfc1c080d90d32211438f8843100a2a8c4208a0d1076299427e848508f222ac04388710e3215f41cc8431074612343e387c5093e1ca447381670e76076c0ec8009008e02cc0c880f682cf0ba44898bad01ea1b641898289121e05b40b382e706b91c66137871902da059c3fc850f122d1fe61748913175a03d42f186d906262d7c485835f8cca0d7a38cc4350c4a0ba44898bad01ea178c36c831309fa11e402f88f31156024c0488087137e1cc43fc881b14da245c28c8b5f0dee1314485833708c2199438c835b015e309a40dc2e912262eb407a85e30db20c4c144890f093e239c38c890b16be245c37282e716c11c6602f88f3175a23fc04388710cc617a46b98ed30e1d0366144890f0d32210450684fd090a11e44558087019e05ac24a839906e615f42c1843504de1cec3a680d901323bba242c0770af2171c5d68289121e017c47b869910722bcc02d8c3b05d2244c07a8097012201d403983d9090a033c23f84fd120e15440b9854f0fda23ec05384ba8c4315e403a81d3035615fc0f786250b820b2448586f7158e245a2e3c37307751216144890f05b623dc24285c705d2244c5d680f50bc61b641898289121e188453d4717848a0d6a310cbad11fe0a24487805f11e61a6441c8af31082283441d8a65108622ac04388710aae09240dc845f08c6104405f80b70e5e2cec38887c9098a21e22e3cbad11fe0a244878699108a1c7c41d8a65154e1a4c2ac855b05a6241c2a8854f0fda026419b805f11e62eb447f88ab010e21c40a18884890b2eb447f8289121e017c479869910822834422871f10762994553857905d2244c07a86931156021c03a887103a606ac2bf81ef0b82081c48582cd120e0cdc2a787ed02860264242855b110a1562242c5e30cca1b64189835a80bf0a244878bad11fe0ba448980f500be0de41b7848508e202bc48385510fda030c47382e10d3620ec5538aa90ab2178c36c8313056515a6169820705991216242890689c31a64508855c890b0a244878bad00be125c47b83d106f223fc174891301ea025c04a807500e601dc34c883b10722a9c52f85590bc6121448b852d0a122bb435d890b11f639dc345448585d2244c5d680f511fe0a2448785491206017c1bc869910762a9c2ac85e30db20c4c2ae81b3108a1c7c4208a0d094a239c1e8809501222dec48582e70322339c1b1857f051e074c59c405f85d2244c5d680f5012e024403b89070a92153c02f83d91c8e0eea02fc07300ea01dc24288fb05d2244c5d680f508ea23fc23689070aa2153c3f680c311ce0a2448782e1015e1524481869910762aa41aa8843154620e45798841141a028404c88ab010e21c4270849711ee19dc27f847d13820e7c385872300be2dec38c8633122d017e5d68289121e1a644218aa30b8a07c402f44e1890a2eb4174891301ea01cc03b8e470a5112161748913175a03d423a89070aa2153c3f680c311ce0a2448782e10d3220ec55480a3097e173443e42e98b8e0a2448782e910361c5c26186930d6a1a6448b883b15123ba424286c90d720c4c477890717fe153c37887ed0ba6137e099830e890b0ba42f2890b18022e02174c289121e2c5c26f848511e611b41748bad11fe0dbc1bc84e10aba15642f2890b120e15242a887ed0142123c4f881bf17d1121627080af05d20a24487807500e601dc02d84850a8615141fe84b911f62c4c785448589ae13840578289121e1184532883b0d420b54242890689c30a2448784e111ce0b84144890f14ea137c27088e708e223cc26b8ba489c30ba404984df08e223cc26b80910236045416a80cf01b6138447b848d06e63bba270c289121e1a7441d8a651d163afc22f44df975a0a24487805911fe241c2a485510a9e240c3f68699013220ec544848505aa073c31088c311e6137c144890f0d3220ec00f8aa914ca138405e856889bf137c2f78c3e8ad30a24487869910762994554801f09c202fc420877d1156021c4388b4506fe22142b48dbb11d5) (ReplayFast.packedGroup 6 0xb6c34c883b155200240578b890d29021e487869910762aa404388ef00b6239c17588b711d5021e16a890f14da245c04a826f0d3220e45798841141a1df441d8aa90df6242c02d88e71156021c03a807310e201dc17582a3069223ac0df828f03ee241c0e982d3019e0404071810911ee05cc47d8e4311e611fc202848109fa142c05b86f70c8e240c13581d71381199e55883d6873b0e742be45f1894a11c207ac2330bb5025648780f51226025402d808710e20b6c191869910762a9c5448aa90ab61c6c0e084d709b6137402a87130ab20acc3df8747018200141c1437b94ca117a07ac55501ea002402c80570dae3024197436583be0b2a174c2eb042d016e02d826f9226061e00486b90ff1025653689170bca2e04485405b812a016c4ff88410d32243c40a855501ea1b5c16c83130f320ac40df88eb036e025602d89ff108229b448b80950df2300a04ac05b13fe210440a879914da245c4898699121e197c37e890b0bca0b64191881d1d820ac415988eb11e606cc057826f08e1016e536891700b6242c0c3809505d21bf448782e7113a244a174ca6d122e2e042ad409594da245c333805b121602540c38913120e0644004808710e217c434a81bf038206e416c83230fda1cf426184db09ba1c3c3c582910f561e4c1bd836505d212ec77d8a9b18a2243a39ec3230c6e1cf438d47ed80ea01cc03b8ef48e7b216c42e88050e3e0d7419b8d710a7117c602d890b14da245c0c3891317021bf44878699108a1c7c41d8aa905ce17bc2f88191010e21c40df832319421cf2148c35d06c609a4148473d86ba0d8c38782690f160a4228cc3bb07ad061e02d81871215025602d890b14da245c5e68094830f29b45e68916812b016c4858a6d122e244c0c386fd0b7a29b448b8555012e025434786371645061e47984d700b6021c438890f0d32210c40285190be217bc0c382e7017629da28cc6991086201441d8a8914ca135c02d808710e2156c2ac86c90702091c23080bb030f1c3c3e88f1080b7016c48985e50ab20de454981b30cc2025c04881870e0e06fc475826f0b860f7a137c095012230ba0c3c26f121e016c48985e50ab229b448b81870a322e6a0c3c2e706f2130c26b818711e509be02d89130bca09ba1bdc8ab010e21c416c83231cfe1cf202dca6d122e155407a805b121e1be436985e304df217c47581b785da2b2202dc2e700b5061e2368ce91819016e34c88450e3e155407a818700b60644673405b80b615641bc855501ea03bc004805708ea27c4064418780b6116c33389030d3221045068c1d0afe15f46c0818710be15643368b7b06ce099c1c187b90ede07720c3c66712061a644208c1d1b0228342be857f108a1c7c4218805154620ec554855501ea22ac04388710bc617a436c83131cfe3c540c8805f1d56332c218816d1d1a1cec4e08d6916a5016e479805b0c4a061c2f181b6830f199c4818699108228342bf8c1d0cd619b42278267030d06de2aa80f516e22b3a02dc69910762aa4479805b10862a8c53281b710be27420dbc8f30cce1a644218aa310762aa453286970aaa198400480970122178c48385d906660f642e281f113a1016e479866712061a6441c8af31082283453689170aaa03d4004807700b60e642c1857d04de18a44838b390752061c2f185db0bb20fec28e87ec830f1a6441d8aa9017a0d544218aa314ca22ac043887110be156c0e08dbd06f61c940c381b696730e6403a807300ee23dc1dd847d06e22e8a333cbad121e2ce45368917120e191c0048bad121e16ac2c98399177a23dc33388f305ba06fc05e82b51ad61e3c26b8af3122611f427e8a18975b29b448b89070c8e199c47980ef0aaa1a5c1708bad0b5e23ac0df869b10762aa45dc4bad8012025c048805b0b262aec1d584ab072e0f7a333c9070aaa15e433380ef00ae2eb400c8387019211d25d6ca5113ed1fb63f684ba96f706642ad4b75866e0d2470688ee963718f458d4b61803203225a8c38118412d16208840b0a7d2cfe392804496732dd44754aed967e015c15182a711de032419e8db113aa23ca461c8c311dd29d616c8ec094db00245e34a238bd22cea508c5fb0db11fb603980570fda005c11981348fdb01d402c87ed026608d2507c5fb0da527c60528694936f0cdc51448c38546206a43ec65d0bb5206e00486948ff3302447747f78126024402b811b023202840654719851633d2310c5ed051a19b228cc4fd0dea0d245f64517834e0c42242c0d30a2e11fa21ac4351b910ba60558a2305521fb2144c3f9097106de02380fe82cf168c4db40f797aa0d6a06cc28f06c500260048c3480bf3c3429e4009975a23fc144890f00be23cc06c86990012211438f8843100a2a8c41d8aa7090a22ac04388711b1a127c473819105ce2e6c26a80f70ab2156c1bf845d120e2d3407f85510a9e1cbc3f68727013206dc02340f78512243c06c848505d2244c5d680f500be23cc24f88e705ce178c36c8313141d0366144890f00be2eb434c88450e3e2104506883b15520364242805b18760ba448980f50d26025c04883d70732122c2c181d301ee1b640b382cf11ce0c4c34982d503222d441ae41678626024c0488119022a0b5464b40f7975a0a24487805f0d322104506805b1876025c04883d70732160c2be837307be3ba45d688ff0512))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae60cf82d29d670d140094eb18db23a86196832b00d13a2e36b86d3065a2a3a743c6fb0e2e28bc1958b209d070c440bb82d28e2f1bec6e8424784961c5a121c24704853a0609b806902f20cac73fc227061139de37986f504fa11240084e65860a3002727ce4f0a9e15444034e4f8bb2177c13e8639194138c606185f0801300247404e0580123a826e8c0091ba1002e004800a995700246554ca9801232a2547c009151d328e0048ca29933002464c4b0180122c0262fc00918bd32060048c8098c300246304c7f801231fa62cc00918b12ec60048bb0972b00245ca4b8580122e12009c009002500460048010802b002400a4d0580123412590c0091641186e004861a98bb002462e4ad380122b4a57dc00915f51d6e004875a945f00245174611801218424f4c00913d128b60048a2c94030024500404b8012012a513c009144d01a6004806893c700244f149cd801227324f3c00913cd378e15882b50aba0514207872e9bc307042ad824b056137761d785989b93002402d8011002a004c0208598975f0bac5d74dbd8bf617726ddc00909d213940344db582aa11c26b8c2eb1a9d35a616c8e7e9ac7002400a8ddc9023002429085231021356639c870e99ef1bcc47f82d299eb14dc7268e6499e300242d583d907aa12a40254ce980121bcc3788abf03020d3c6f14ce7801227342ed4cad80120cb419582fb00d227a41f884bc9943002400a8de09217002416785971216165264bc44318e7130452a84b918a3054459b4c3f830232b261ccc3513661adc4c44c358d6a1aec4c34c2f93561ad44d64c278bbe176413e8234983f19341a88c0c982b0a347184c0d8012004c00880150ff5300e2ec8c030bb930160048637170a17743798c038aa2300613d823497ff00241c98dcd0ade15cc46f842504ba01a25fec69302fe38125f8c43f06e20fea1fac01b07ea08da51fc5af147d2fbe07482d297db194c37b4b3782ee2cda5f4c18117a92f9e2d0859497c70eb42464bd582f212ea5e8c44f0cd52f3632186f081cf039c03c4bc782fa02b25dec12f18ca01e25dbc1891c6d2eb60f685949747096c1844b89882e0ff25c0c4ff0a6d2dd64a681bf12612dc626084b902a204d25aec06309f52ce64a985e512992cde05381349647002437a890b0de12c16004801119512bb653a892495932adc26084b902a2107427d4ab7886e104c22c4a9b8666130425c8151084213ea53ec0bd05b22d72536c193032a054c024811694a3055c19a4a4785da0c440d381ee93e322dc5578e6293830d3c4e049e18a4a193437849c18c9e1bca4dac2830cb1245e32689a492270024009801500222132487c3db07ba106c1cb490b82fa289a483c1bf1ad523fe140805a91ef03ac247405b8012016a479c0090a4e3414009801111df00fc01e82d291b73a5449d45f3855e17ca1f3c54f07cd195e15388da8cab00240a6806889ef1954041865689e713cc03284f68be7008c2f948eb85ae3b3a23dc02508f52216012888491cf00e44e046038bf2393a1f3c3e70c05238e16f8eec91871a4c471489d9126358a44ac2d711291ce616b87388ff3112467847f780723a0a3a3c54d19ed197e2a88eb08a33191c6e3448985462782137c2791b6906860d68b04830f06844da40978a923a1a049c3db08720f7a048c0090026004400a8836801b029c00640778012004400a8013119501ce0048ab680b7004c6394059983e1a8202bc9b31b8225e2004ca6d122e016c47f80730b6e243c2d9890b0b7623ac14782db0d3609bc422871f0012239c4468b7506260c8c18a891311de2f4436c400980b623fc03985a10b7609bc004805900ae23cc1c985190aea006c0e5405780b623fc03985bb04de002402b83d10ff1015e02b88f708b6016c47f80730b6e243c53689170b66242c2dd82db0d3620e45798841183a20ec53288eb012602443fb8077015e045406782c308fe12046b88bfd0c4a0de46a3852f08bd01de02d88ff0b6e243c16d85a10d3620e4579883b14ca025c048846308c20de42618b3907ad015e02d88ff00e616dc48785bb05b61a6c137883b0012024c048805900ae1224071849f11e6045405780cb1e26005c1bc8075839615d2039c07305b60b64487874711cd01ce00488c3121e197c3a388e700ea245c03988f715da1a5203ac8c3121e061c48986f9113901ce23c805b11fe061c48988c3121e01dc03a8073148e23cc3a388e70cbe016402b889d0df2245c5f18509171a241c2628df511f60cbc4e8ca1d15cd227602d88ff030e244c461890f182a242c52388f30e8e239c05e865f113a1ab436b82ed062623ac15c8903851e2aa448148c3913a29ec18a88c292071ea4446489d8012016c47f81b3113922ae3ae87de8a33016c47f8097012201dc1c98489094a1462244c4790912016c72588fe91430aa434a489d84de15c2438c7d70971216e16d889c84df241c02d88ff0c0209ba40dc2a306920b2a3fcc575166e206a3f6c01701911e2e42b871a8e8f016c47f873d85de3902089c2f10d6104261558694812b0a8c573408783a629f202dc81b00b6197c02c8057054623bc19780870dae2fc2043c05b14da245c37c8bf080b7021c487869910722bcc02d88e70012024c048807500e601dc04a8113019e038c48388f702e623ec34a8a5118720fe44504095921e) (q (ReplayFast.packedGroup 6 0x1f5c7ee500d9a562562805c3030aca08e434a84bb097202ac803430386063e2417d86d920130d247d050078fae0db403e500587a2390a801c51b200300540088b589fff0bb43574ffd814e03b2181c3031f1205e47e5cfd51f953f2634285c1039a0cc413043039f920ccc7ef83029ff712fc0998fef96b22e2a181c30304723fba7f8c01100393fbe7d083331fba27247fc43039f920ccc11c84bf02660c0c7f7807a9f9308e47f883331fba0d4c19989c9119e3f247fc48cf802a004446783969ff300547fbc011108d3fd64f686d89fe7269c35e89509fe308e47f84fd581463f527f8c34f00fe020c19984b90a5a0f4419984bf0782124405382c7007a3fbe1b786949fcf33b44d24fc793460b6c34d883b154e3f1a713c957116e250a11cc23917d2004c7f38e271f120bec36c823917d2004c1a58fa09c4f08e45f48e2700253fb616187030d5d389e7138fe78aa23f82713c07f1c4e005c7c48fd51f95389e11c8e271fce151c2b68fe91fda004c0988181097a1f5c11985db0b4216cc32e4fed855209fc7f5c22d03613fa61a5834d00253f9e713823906663f9c25c4a39947226927f3c1811d653f7e36c82fb097d3e8e61489449c4f006c00b8fa30aca0e5c19980651c4e12e27d1c2391f4615b47ef87d71fc2004c0c08fe117aa004a7f2ccd71fc71af44ab4fe1850609ec2ed4fdf89720604009807304f60a940d84fa380360e5c1998fdd00ca3e8a7eec18102f212f27d1c017026a12fa767c3511d9d08e67d1823907a2020400b8d851faa11c27edc17112a13f667e78fd79a5633527eac14d02693f3e69589569f970f4423843278ab2253211ccfa3010602047e585470ada3f3c1fb8443088238f41e883d30b7616cc11c835285830c9c34c4239802e0cdc39686d9054a08e40d882c90582045c7eb896512ce3f5458c4117822e04640a980ca9faf3f4c7ea8b1912aa36c44954fd5908a1c7c49e8d3b12a13f4e4a98db112513f464b28b4712513f3e7d18083010227241a94fcd9a5625426efc3d11bbd3f2e7d180830102006c00b83970666019409a83531f93148425e4fc7931a3f162ae8fc3837e24f27e0c6b513493efe4d88fbd93663eac4b54fbb908a1c7c66589269f7326c427089949f6f26c44a28ee713292f7e14d8bde9f6b26cc28489789f6714244b74fb1935a14244ba4faf853e09827d6cf2712d53eae26b8c209f53151c6044fa38692361417d8fa307ee1b647d04fa78a1225ca7d2c50912ed3e8e6c282fb0db20d2432f8fa1934a3e7e35a89a69f3b1c143694f9b8a9a22827ccce570e3e20527cbc32d00d13e5616a82ce9f27213c5678d6e9f231ad44894f8f80d20fc45c24f8d82fa05dc18841fb837e0b5c0fd4817902e15fa7a5c0131e953e2e2f28b6c9f1336143eb84be9f0f11d40578de49f0b139c64086d30c022a3c0a781571f07361425f87d708e93e0631c863b16091ece3d988389eff1e841a14bb7976e0d827bec5410b4616526a8c2e51aa13dee19983d89ef32f9452485270a4a2c127bbc59b1e6a29527a8c0db05e5398e02a88270bed344e15382a508d133a62a085a117fd330670a80788b1305ec1518311187e094411b43b38766149c29285890dda1ba455088f30d2601da550c5270a4a16440f68aa10d260a947ad859a954307b41698f5109161d1a2c8c2a7002207b45f7458987661494293858901d20a9c008834f19ed16261d985250a4e16243798ce906920d3c7b282df181a330403b85411a2620a22c4c3b30a4e194c3238d051982211a1d9c58907661bc431e8aa08b13005c2698589069e0d447a0458989a60a9c37b859117dd0ece1d986f71eb231947ad849487670d3c1a886eb19823d042c4807d0a960ecc164859a8b1332a42c44aa1957e1bd47b282db066e0d241a78351181a33040088807003a2a847314f75854a01e27b9c5e319b53dc609880909edf0c841b14f6d86223dae13c82d2805319140144f69815e0acc55c80f897c7125c5f14f6783c20b4a7b2c34f06a20052064c47311be03227b1c1e105a1040e23a810308d93d862d783ab138d3d5e1758f5e9e5b134c2938f56876700541d98f2c9bbb19446ee4f5f86a23d7606f82d09eb70edc0204f5981d63cc27abc4d30a4a00427a8c7fd05a62fbc7988f351ea200f23fec3510ff931761dc8c5d068a0d1c2c44f4d9e923d327aac8ff0b2d059e2a081669ea72f2441d4f51876e166a7a7c2750d193d360c0844905063d2e008801510913d2622481810506004a347c64b0c922c1212cc68f0d0e096414d4f478a4e03ac2c884949e8b0fe46134f438c8e211a7a0c3b7077200440204cc183d61534009865119813cfe00a8011002621422c4cdc900ee162424a4f3d83da31fc24a4f3b8e6e1c8c0234f398e0e1bd214ec2150426095414e4f378c9a1bda79ac54d0a9600f2799c1ed069e0b2a798c6510ca62c12796cd05092906a614b868a834706a40d182109cab395434c4f2b97f61bcc3218b049e5307941674f238d0a19f41304f1d898a29da78bc4bb097204ac1f880689e270d6c788caaf05613c2e17782ed0095329e1958ca69df7170c2518ef985da1ac2777c2e7124d3ba625185bd18a508e612882389dbf0d3c5f641c5838a15ca72bc28f1cad3b4e32789729d9f0d3c009422f845e004a760c2db14762d0275fc6530de5) (ReplayFast.packedGroup 6 0x177425f82792111421e032839708e2031c06282f3210d422659b82d2a10f0b34165803d03ce2c12842cf891c86420e0bd8fd4a10307b41694ca9802232a402d82d2a01340242e08fcca0ff146c28f84910cae2c146fd8b58a0fb12e48178332a0f70cf44a65079867a255a83bc4e7164d41d629090738a4640ea838c011026940be25c902901021f5a804c2390b4e32f429185212012154c0d780130356191437986850509402634a9033054a0a9c03d80792075330e14b8b8383c20a1256fc23b050a15b62c58694858713f42604239858641645c182390aca15b471e4239a01208e42108b830b7a0b0c1bc83c1072e13a423584e71b760f4c1e785c30b5608ac66190570aa22b7c1fb8f99868e0d147c88f4a95bf1774141902f08922b7c03e4cc3866e0d2c1a6905d0326330c0088b051226328400e8829163a17942ac8f991add4026161901b201141be0098846a01308e421082c3072e139c804506d84f609d41304ef1868a0a8c778506b92c630844d150698696148400a50638456177a5c1c2c3170641661b78c08a09b112c00a4b8384724164826846b07a20b0c1e083d317053b264ca89ad17ee26ca5c1c4e709d2130c19b8347068a418c0c98b83208e409435a89791d9224b2823c9b11366411c4974a3d830228f2833c5650d29419615481cc9f032c147c083f70bb9418e1a3848d0a3641860099002a0bf147482d8a270de14176290864d196d2d8e5b1898ca0b71474246505984720b0c80d8b26a0af3f8411585db0bbe0fdc32e505593d20cac829c7051901414618284c0a09f27a41958c80a09b0d2416150499842213a181c51d1bbd0b0e11c82c30aca15b41818fe1209a38f4824504d803640dc3fc81810029412e25885d908921972824d04906060b0c2b28239209a11ac7f0904b06a541361bc85bb0986410a824c303058615942b68239209a38f4824504d89621bbc2ec504984720c0c81b82c30aca4124274846b08ce36ec7f0833706a2064c661869520660a9c15d8d63181a00ec08d831515ae35ba824c3030586159411c85bb1fc2130c1bc83510d2a40cc15282a71942358c42782e500b140de00c83f91e993e4e4b58ea9971a24ba181c2c307120c0c1c982c286070c0c11c82c30ada1594261837907a238f41e985bb2086060426183790dda148434a903709da32047548313054e032c1a78ecf17063e4c6b15037934640c434c883b14ca1ae422f8968a04701ec8114303847240dc1815045a01e269c0b890309db7259c4a0892b017a0b7476d43038586159411c83031fe5410e8078d2b206330844a34fed836201ea7a7c94702e225aa181c34f206240cc34a42c3860608e416184b1201606047a7835309ce3f2e0c08fb98a4240427a7c421164e30ec00d87f900290b0e181823907820de41e883d3079e3f2c23584e71b760e1c8228f4f20960b0c7dc8d9106a63f84805807b1fda4122161c2c31f730a0c1a94cc38452004c2a88cc2858732dc6c8904300e609d47f0900b00f6371c34984b50b8a02b4161820f03663f947dc4f4f89ce16f47a7904b9c1605f40bc8079054e02b2822c23906063f2c1e783c109ce4112824c693096a02b2823c32315ad41161a8834f208619348085043996e4042820c6b912993d3e1a9870105063d3a81fcb3709810c0e11c8303207b139c7f3503b802a40e60098ff6a06f00641b68f4ca06b27cc09a5033854a0a9c03e5031947a1f5c0088f4c947b02040bc87d709810c0e11c842106660f045938c3b00320f4418184c1030228f4818852d01060d4a818c695058e12427efc95f184226427eec81313fe29bc420869908be259a7e5cb27066600647a6c303098138fe4b48c21135d28f62908f64860705440bc813484730c0c51e8e3f0aca08e46fa832b065a0be403484150bbd08e61818e3f0aca3f8451e82391f963d340c0901d07123c827a6cfcb060628f411c8289140a3c8271fca3d1e9a1b64195832d05f638fc0344f4d9f963d345f48a3d1fba3f7c80e8239070e3c8679088489fbf0d1451e4fdd97d228f418182390512281425d807b00fa0bec36c89131f961ad44244fcb869228f27a6ca3d060608e41998fdd153e12e47e5902d0dde3d3422480151fbe3c82817c5bd0b561972816c5dd060a12fa7e5c283137a01ea51eca3d07260c0c51e85651fc208e47e581810ff240bc489902d0da540be0c0902aa04700446b180151f56213a7e5c303147a15947f08239066e0de414485bb0b6e16cc5ea8cc5100e212c00e8fcb1bea0c4c54bcb19152e3542662ccc500213f2e427884d1f56212a51ec3030472408c5f48a3d1f961b4c814902d8dda0d4a7e5ca3d04720c0c8118be9205240b40088fcb1b0940b651e82390606408c5f4902d07a20e1c8018b8aa05b28f41818be91396244c1818be9147a272c815c6b9181940a67e584ba947b08e4181902317d2020c14189bd00f60f441e084711faa028425d8a3d069e14b2813c9b1204b1ad44d7502386663f74805902109721fe42248c3b00ce300a810c333119e12fa805c2831a0e300a181c3032036402a80fca05200e12e280ec01108822a7a80dc5651811406654f8846a02f265c31389a0a02b135c4b150138cb601da807c95502e226c2805d00b1fe521de6eb8876a017402c80785210dda1b4c1a79011981a1ae4489500f8102))) (q (ReplayFast.packedGroup 6 0x43761018284a1b7082c40d50d9837e250a809c07b00fa01e48094b099612220a86bc9a101b224f286ac233062141fe4278829003a21342f28b9d1e4d41be0f38284962f212c03d807d00f22c5a7f5cfeb00254026098906e9f1f18dc7c748598cbe01f432ac5d9215e197211ac239046a2bdc524885920ee1b4c36c86a30d4a1bfc62683c1072e390c80485c30b56421c0ab8655088201a483f8cdf0a5a36447ba817f1d6933760418cdca1a7421c23850d195be3ad27d5cfab12893b6e8438f890fae38f60408fd497c342bc75b8be095ef216411a86f918c21b4c36a8b2713d2096c2b28e3c94c7174434a4859949208d41bc85c310b2298c4ab4859846a170c76d8a490b7a2bdc26186b9129a2dd44a98b3910b22a4a867c98b116e24ea865c6a50de52bde2e183d10b7a11c405786b9129a24c45ba895315260c8c16b8af69db708d41bc8a490b7a170c76d90cb129a2dd43ec8946a197432c866c6b912d1432e35c8993128606fc3ec4edba1823b6c4af896912ca410e4998fab8bca225276dc4d714c7264c4a181bf14c622da524c5b704690c0e181896090e3135c4d5430389ae267211ac23510e229242dd830309ce1f76261837920850c0e11a88711492139c2d985bb0b420f4c1e884c30aca0de41818fab113e24344aa899b135225044b38977051e0b5c18a8edb08be1f543ef8af30f321c7c15882b306c634ec6c781b5015e02dc0c2833911ce1f7408a4fab89ce130c34c883b14ca1a5415282a708be213a689cd130d2921c611a88711f561b4c2d9870482030b2c08082d2a193016c58282d0a18f2cdc25d50c582e2254a861c0a7007943064ab84d7128d42fe19e894ea17b05fc85e4fa59f4a26c285ec177097942ee0ae8068a173031c2384eb787ee3ada117c22f1fd939b61fb8e6ca16b14244a450b3981a1af47a54fab90e208d41bc83930b763d3c7e78fab201d426e297866ea113053c61b4fed8bb623fc7f6865c90e308d42b28a490db24224438909aa13b12ec25f85210fad426e34a82a5054e401c4f684bea11308d452486d90da615944e590890a461ba434a90930bb60684153807aa113272c11a8a490db2159425d84b9029e105403490a3200a41c2842c66f048a19aa81ac91d1a9624ca811c0d91275408649a80d912e940167ba869490e3148c04088709e3f004409490a300d1292611a85650d2a0a9415389bb909a1ae43fd48cf8a42408c4264747851e24e2347c0770e8e232a11aca4920ee3c7c3698705149241dc11a8e2106660f4472180810fae0f4c1e08f1f0472148c84e84bb0b8a05bc0bb89bb1bf108d64678a4920ee3c7c11c868f0b8a0f441e082350db2390c36990291faa055c382832f1b0a1ba4128909319ce1a4c2b48adf814200f211ad077072e0ccc03284b9097e30dc11a85212042193c844468f919e292483b82391972426c81483d107821a3c84e852c919f292483b907d119e0f4484283970666019481a84be919f233c52490771e3e3e72467ca4920ee41f478f82390a421f5c25f9087200a0f041cb88cf00ca019c2d78653186e0a843a38adea15f176413e85de94933c7c52490ae846b2c9c1cb833300ca019c25f8e21166e338400b849119be14b42ee80830469292652490a6962f2c5c5fb50a792aa427e35c89ae94933c7c7f38a4904720f4484f83c1079e417482d90b30a460de485a8dbb096242dc8538912a16f193c68350b59e3e3f9c52483d107820f3c82e905b213e148c11c90b3071e0de423890b500d22c3c11c8379154e2fdc3278b83852608945c14bf780222fda85ac0c50d3220ec5538bf70c9e424c03d4bf79226004c4148bf7003942ce2918b27072e0ccc03284bf186e32a2858c969168e24b284fcf1f213e42be1bc9027214e42b66df89568cab12e41fb847120521954855c07f0cb9429e34c883b154e429a854c6c90d722ce2853d0a50d722fdc4a650a58d72254a851c64f044a176a850c12f00f13dd61538f74a13f3c7c11c8f3894933f9c78f823906f217141e08a49213b320c2a48cb90056148c37485190bb609e403b4a499f9e34ac807894d12622dd459c856105be2962347c54919721234524851f160a1a3c2ed859b044a09ba84dc54919722c9c1cb833300ce177c710822f184d32a6654909983c20b2c16982eb1ff9422e37b8fc9097140be38386f2a01340bc7c4908308e13f2622187d69e3f170480485a707820f4411c8fc920ee2d7c50786d90cea422c1c78e43210e19540ab832f07ee36441288ce70d264254296807f1e3d422e83b83970666019403384b9097e3884845509785aa0b4284ac49101422d62849c551045e176a845c5d90bba33840538551046a1244041852c8453154411485de9f9317047e44bdf9c420fc403f9091097605fc056908b17bd4246092812f211601a27a8c2d305963d4401e4fc99f920de46958955129a2dd4270508f9afe244a846c4910d2a03a42a8803ca10f12e484184be9f9340247e483c1079e417411c8b271b7617048434d7f802232846068d63062f20a418b8d7ea10f18dc8438cbd0a4612c46838ca88cab12ec81486550146422e6c880789f9317047e49087854a0a9c426880710521fec18b8d7f10953f2611c9009197a148c31b86f307a217044e586950aa2421c844838f08e201a47ea84bf0bae3f22844c3332042) (q (ReplayFast.packedGroup 6 0x12d41fb90191d320bf41864fc784464132773c387020241fc11c8379046a17047738fc6a00f130480c8e990556401a773cdbb04562bdc34985511d3204cc7734af79b76177c25a8c2693f309442ef48cf919e040425984b1084208e480f8af70a3a146c28f909507a20f042db85c30b56124461d8b050caa3f344fc8a1b13d127e627d815b13f1425657b851d020212cc11c84671b760e1c11a8e9920320aac7f74fd7a14a26aa57bc8cf0202130c1bc8fd7212a27a427386f90daa0cac1288af713ae16dc2e18fc2a12b3f5c29185210472040425984b10842427427d815b212a30ec1cb8015215e27e47f3509d9fae04046dd82390966309c84bc38715ed41fe1c690de9faf407c467810109860de47eb89e909ce41fc66e836f212a170c2d5904b1f8726344b18fc30fb13f5e80f88cf0202108411c909519ba425c1cb8c3b09f6006c2e185ab00c6412c11b88991fad425e0808dbb070e41fe08084b3047241fa84ac5b7119d41fe11a90191d320aac5c5501f8b7a233a624c6fd1891233e080901f119e130c1bc906a84e709e41395077831226fa50dc32b1435407e467810109ce407c7f35067973624b280fc23902023efe2598dbb184f0a8c74c48cf919e0dbc00d8101096210841bc89d71cda42bc00a8523203e3efc613806304a213ec82c86550b5e1f7282cccd90da93efe29184c3045627a47df86b51c7d407e467810109620dbc8578e6d002a148c4eb8dbb09ce08ac7fdccd72159233e08084b3098608e41bc82351ff6233c83b89e909ce419c80c82ab109e308442548cf88420de480f839720ce0aac1548f2100f2233a80fc4b31b76406474c82ab108d4066154822706213fee0808239046a0a8c259831120ce08ac6dd8b269feb2de44a14fd79fae26927f5c51b0a3e005273fc4490cb5312629085230de6191400a456585e60b32080c10106da00642b28c49097e38847fa4c49820215941b6836f045e3f9a5fbc1bf12652f7e067869914b3210c55188ef92c629f4493468d8d1a3c8a139c27304c11a3683283088cf3088c86e82608acb416408042b788761124346422f9c423adc8578014820308d411c822f056e040450284b9203e287480d833307a211c4604909d1a61040615b822f0aca08d411c8d77153e12fc17f81010da61be435186a50d2a3fbc0d582ca820308d415b822f1aee12fc17f812b153e08e487790670d2a06ac0808cc7072d04061e88471020234c220ac6fd17f50ade117823504720adc80f90f3055239fa15bcd7720320aa418481af181108be2b28235047223bc15b8a05097212ec78b90eb143a04c412d822f14c61bda117c5bd07ee08d479085511fd608ba15bc8ef0aca08d411c8bdf056e0cb419586d300d21be435184151ff50ade11c823517be19e447783130aca0de452c89d1003a213480d907f105217942ac88150f320f442e18471100e02bc0df82b694b308e411a8bdf21ee08e411a8bdf0aca110461e85ab05fa1a52477c23504721b644778f170456277a477c239046a31ec52c89d1007e00f487a84bf21fa23ba52cc239046a31ec87c90f691df31242ef46798b7a15962b290e3046a08e41bc867921e22f7c4778a59212a30f454f84bf1c42212c03d807d0602425c34d85dd1076197455386e90da62fda84ac37921aa10547508bdf10fa274458b4a59a1e223bc11c82350aca19e45ef837914b230f436c8a9f162d296687190f111de08e411a85650cf22f7c1bc8eb714b22a7c32a85d90dd21b6c58b4a598aca43c44778239046a19e45ef8379096e1b6418582ab162d23be2e08a59047208d42b2867917be43c41e788ee97bf197c25b8fec91df2f7c3498c3d153e23ba61ec693096e30f25efc37921aa1054750909521aa12dc1518311045608c42ea806902ae3b9c5ef901c94b3159411a823918f6170452c50fd8d260b4a63dc2a918f5296687883c107a219e42b2823504721b641bc8a59212b27447734a59a1ee12dc199830b08e20aac84a8b8a90fb435425b8fed1d6e0bf4188822b046201a40ab8f2114b2407217ec2ab05fa01ec43e50fb8caa43e625b830b05563c8287bca9f1e4143d625b8a02a1e3159404a8234a1ab12fc18085de9fdb0aa486a4a5982fe02b24e8c523055604cc779901c8cf31594871823504720de450284b909763c5c87583f7026208ac4e883c107a219e42e08fed06120aa4425807b212e29627f6c22b0262281450e825b21e23fb42a88f20a1e304c482d8ca894b329645fb467993a2159411a8f17045612ec09884b907ee438c11c83790b8a43c41848ae320ca19e413050f1940a287412d8ee70aa22e5467c80129dcf212c4148ee7100d274611a85651e2e08ac11c89df0aca274411a507582560cd22b2d0750aca0de42e08fc6a13b06ac0805075a0ea3e747d0420b83be0b2c10581b0a0eb43d411a90f1047243dc5af909d02560aa483a8645045a0c2419a829520dd43de11c908aa1eb08d484e813121e20aa42b290e3047217141e883c120b6422c2908ca88acb08d42b288a121e143ce25c84bb082a04ac03450f1846a407c877cd772031425e01e803f212d43b60988310a1d708d478b90e986561b62871d0e3046a439e2a48c08a1cb11145b4c54d16d1438e11a8f8902663e6c4234feb8a9a3fac0f48012a1c3089c0d850dfa03608d2809c2a92025) (ReplayFast.packedGroup 6 0x6445a2853f080e15620ebc8450e3e210c40285fb03ae023c04587c5811a14fc2618cda83af210450690f121c620ec55381d7037a15741bf85090a1a143c39d87c507461b7c2be4245848a43d635a899c848b0914879c6b51285091634c90dd05ca091284ac4530a7d22be2a788ae83af210450690f121c620ec5538acd14ca1424286850f212a075c39d42459082283487890e310762a9c56688450e3e1df453286b5122225a428682450dbe21ac70d9094a1e30764319857e90d7211438f883b154e21aa71fc969070238fc877c4110ab143ae1158068a1c700e401b8582a1bb13f40d88de3212e437486fcd2b129943762fd90d504560cac4eb84df105215441548c7b137a29241878179002543564f48f16a13b0fc421350978d6a264a0ebc7c503ad0bfe1bc8bbf05fd21ae123886a848b0b94287850d0dca0cfc70d90950e7621ac0de824504961c9c0ff888d008942562878dc283af001c0eb83a30b0539ce6b9818f0a7d378e0d886611f421b0c48288d1112e26344cb893d11c606fc16f85e30d36040441d8aa9212a0ad44b1482385be17d4412907f0e650ad60df82df0d3620ec553855d11c6103c4208a0d0efa09ac422871f15520ad431888230682091c2fa88251b121cca411c2df0e6e208c6f085f4856b06fc16f869b10762a9c2ae837f1082283455488e31c361ce46f18e730569425627384750db202bc5e2507f817e0c8415c505388ea12946fc5031892e1232773c0e9075201020d8ca37206206c430085430aea16cc300905304b63b9a832c9e90db1416635e8946836306c47f9505593422de449e5031836240c44d9904f8d722562826c4c102a2328a824c0db0079411624a83c7091d40c60d88fe4a03f04a425d501d8646379280dcd2b129d28de2b582fe85bb28dc15940fb85ba03ea80cc5cf061d06c60d885631811401e6dd84ba9ffb0ff454f4fdfa03a28125e6c52117993f1e18584b319790bf62a1825b20ae0bf46fa4fc3a09e1b4a0d8c5b3036241547ce4eb3868e3aca773c9e91f392bde19b8899934221f66a8893c90b30aa418882850262004a26fc2ab09bd06c608085b31f42150c44c887d03623b344248af71cda21647f081811e9521f643e8e6d10b23f840c08b5c9133150c154865f04663b2c1f883f70bb6071c034865d02563f847f6487d9d9a2bdc42541b19f42150c2d981b11cda21647f081811f212166736865507f212dc25883f11fda21f487d41b19f4216cc08086991082283461786b5133a189c2bf81d30a863b3457b8859109a0fc41fb82a9046606c40e385db1e2e01a432e8fe111312bde15581331ac6281426090571fc20fc41fb806915ee0042766c3f906ee176422386549d97197c11981b107ee176c140865c9d0b0ea41bb4d638266281474c830b098236ec0ad841709f5323e6dd8a70874f0e9c03e4ba3820215d257bc17d15ed2d760088d6295ef05640564a498c763b324eecba3039526f61fb86390bb109ce2698272919f3a646dd47dd836a075c39a468d87e6005233cc06716b9112e2a2854700f6323a139c235092908e66488272846b15142a3803c82030bfc2d582ff119e0404261823906f208d4641844b09ce41aa225c239119e08d437a8cbd0e0d0e5e00a8131098108d617f8101046a139c2d787dd020208d427389e90842130c1bc901b066630ec80c4235919e29241cb8235079f0e1c54d43978202233c11c90491b760f3c25a8e99200e1a4c1cb43cfa0920bfc46781011b76130409983cf06de152474243cfa0c63e821cbc22b15ed0bfe4678239209a0f3c4ee904d079e233c17f8101084229241cb85c30b7a0ccc26084ed003230ec2258135010219547e6444b85fe04042108a49079e41342e1833313d230ec261837920c63f0a1e7c2ff14920ccc0808421072e233c82684c113d208fc276801907a60f4461d84c306f20f3c80c8b37026a05bc22585c520d626f44eb824d049e18947738fdf1fba032c08a867912ce24ac76589548cf340c434c883b108221145548c1d141a1c7c71c8d810cf22b342be857f03a6083c16a8c21123a0c545cd8ccb06363aac746467998422582225c39706f2407c2e08ffc879f0bfc5248333020210841cb88cf209a130427680191876130c1bc83cf026a0204225865520d5112e17f8a49066604042108397209a0f3c4f48c3b0986112c4eb825120b1112e2e0837920890f3e17f8a49066604042108397119e413426089e9079e30ec1e082390656418c098868d0b8a13dc2258015052619e2346c2ff14920ccc0808421072e233c82684c1026227a419583cf078208e42e0868d0da92e4e4a08b9313211a3633a8fc70d19413617f90499492233c54d5019a0c641aa7fecfdd1f8a3f7a139c27303dd292680d838914913ebe32c86f69dcf26a46108964984f405c4d343079ac6004c82442ffa032425c77388cf020241fc1e08e8f203208e437a86a5197a36ec23584e908ce0f4c1c385c3184e04cc098819302363ff4166906505520bfc183807b1f5d40664678101209a139c2749019046a00641b6836f098204d404086551f414066080904d09ce08e47d08dbb203208ac4eb504d8b7a3b9a80fc63713793b9e80f8101119e08e477384e71e71407e08084e704723b9c1c382351f4240662738dbb05fa1a4c2a88e9902663c8217ed0630456)))) (q (q (ReplayFast.packedGroup 6 0x3262435c45907ad092e45290308417179426b86991f1620ec5328a8908c20abc36440b5816a075c4d681b1132a26cc2f2899f11c2229c48a902705b62c641918b6b1076210441c81c1154e2a245068af31d920bfc38d84c309ae136c26e8de512d61cbc38780af0f7a11bc1c184a5092e0d9c823897b08fa160c1368de6816b075c0d890270b8a02d484b90f503e21ad44d588a311ba244431382db1632205c41d88411072210c0e98aa7155230745068a5f1546201417f8d8115963f8c1cc8fc11bc2092c373833706820cfc10581f316fe43fc067873705a21c8c59d82eb008e39340c780ff1259082e15184971d0a44145ac85510466082a05ac1b1212e075c81390f51ee21a6441d884110722a9c5328aa9183a283452f82ff0d6a3f8c4d58acb0c4e360416d8817122223744518fc11b12378459d80b51f6a07cc37390ff11220cfc39b40b583a6189c23c8e85016a1b9c1518c09066e15445f78f20816b189c6c0850d0a1e1cdc05a828b213502d62308c2106fe0e8c3e187c70f821c5414581db0cda1c342f480b5167510be35e891a83eb246c35c892c83e71ad44bc41d78b82075c0d889b115c2326c4a284fd132a267c470891505ca1a6c41d88411072210c4228aa7141a2bcc55188050e3e0bfc435845b09ce11d488f8e4708da02bc189897b094a24bc0c88ad7111a37fc29e80ff01f205a413481f503e615742bf8cf3085e355c1c1486b83ae40340eb81b11362326c4a282e50d3625ac4ca883b154e0bfc55486c3114e24543308fb7037e238c20782a3134e3e8c411833710d53e8e87b8f96993717047d143298652326a7d1c1b103ae25144d9899513623e8c172883b1552425619188b290f321e43854ae183ae06c44ca912715c2425288fc6d70cfa1b6284ac1d7223d1f4659d870f0e6e1f440c49094a23f17048064ae195c2075c4d385fb224a27a488f86750da92b860eb81b1132a449c570512983a6205a870c2a921c1449e4d8831305b61a6c41d8aa9056206fc2e0894495c3075c4d98cd703ae2b844d39125940a0a244248233055231ec18781790256448e57d911095c326cc4d889a70d72256426189b311c2229c48a866115c217fc818912495c3198481291272222448c5708848a24f04c489390070456137c18782a91091449e26189b311c2229c48a912592d61a646d0883aa24744447a588490462137a890c2a9061d447e11590251b22137c4244f8384f60c2a517ca6b10bd088e11183088eb7139c5178a0f0da618443ad814f1f05341e57d863b1a0d44765d58108a23327a425884b32231446e75086daa2330cac11590630d260c3a88bc31505b60d6a1b2c2a506c944560f0805a8bfb17f4260511380fa0ff20ebc5c103ad44462a889bd2222004a7a2c01b0a9e3d12888c63b2125443e31d8012a21b153c1fc88a4a2171ae44a7510987e2197a828c3f102b201a26b1c4d7109d2f1e1558d63178e0042812c54f07f226f452483969ceb04ac26041d783ae414473a9024a0a3075c82889a29bc7363429b870f08561f446f1505183ae4144883c6bd12a941460eb9025020243dc82882a31f2e06041a28b5d07ee18e46de902d045627a2828c1d7204a040487b82a31f2e0d1c1a28b5d07ee18e482885dca20b04cc1558d6315220c44881c51f046200425cac55105522e52812c1d7204944061558d6296df015438787d316dd43fe31883a10af92dbe4df845316dd43ee1a3834516b9378e4df845310f7062429d45fd8cbe04cc42541d78bfa06c46f181d7084e43ec273887b21bd43ee0d885fd212d40c66dd8f169d0b153c1fc8e848bfb378c0eb85fd09ce17ec08086d908da391c23a84a51bf20bcc69884bb1b0a005c050852d19ba2fa40f782d09423238c49845fd8cc217f241bc04503fd17f635a88a31222250c86c90fe884f17f41f88457071e139421345f5811e022c29f42b5811602341b0424b89fa40c47da41d7836219840eb8901112624ec4c5896121ea1b0c34c883b14ca2aa468781bf05be238c53d824b1045075e0eb81b11bc6198441b85fb020243dc15a888f11fa257c35e894d0bea21ee7508a108beb1a6442188051082283441d8a650986308429b840721f63c1a15ac2b512661a6441d8a651a1e17d2412c011194117d634c8843100a20ec5548aa711d222d443d85fb0d8619846c682db1bc21ccc41285f50ab2156c44280b71b46397415942b58d86198415a88f111062fdc87fc8e305ca30a441d8aa715520ac439c855d0642103c6b350fb8c6243e6215857c9e0f130c4f484610a7214dc11f8f06856b30a441d884110862a9c5068805159a438c69282b4a1ef17ec1f8845709d6109a15ac6c30cc20ad2879c3f108ae109a7cbc245194e3e5a41bc1b1212e20dc87950eb956a349286ec8a321b2217c6f08822906f075c6148843100a349441b8f718d6a25a241bcc2910822834871883b154e2b3433086b5056909161858309025643aa0ebcde309fa437412281d7106e336e35e894e906f17ec86a822b0656275c26f88370aa20aa44de8ead1ee20c3a0ebc4fd03ae336c0b8893099b717ec86a822b0656275c26f88070aa20aa44de8ead061e04c465041d785ca1a6c0eb850912b6210450685fb09fa1af436f89470afa0a8c86a822b07320cac653830f092a0d140bc8f80968b210c402883b154e) (q (ReplayFast.packedGroup 6 0x14c2378bd497eb031423a4683869e2fd2237c0530df630041988685020218dc2e086830a42148c88881cd188608bc847842700f631dc034815d82520314237815d094a065263bc2251e45310e29185211b7612c445f90b70a9e423a341c685084e300408080530c6e1a0c14484bb212226ee7ea84748d07014c65e86851b76014c37d8c010662170431b8d91039a3c8c1128683206e26ec62183510021310e080905d07ee0f1c26080a308e5300602986fb100f1704342805316320b6c883883b1b763c5c55489d1045e148c8888829100e425442646858b821a125eac6370de108be2a783f9045d22ce00888b310992c260998c4309bd22ce3f4884f00621e946d0468580a62c6441d8aa917aa1a144f48b5e8d0b2c6441d8aa917aa22cc7a280530c6e1a145e686f10de6148c8888dc28d0b014c4598c01163220ec5548bd5020243cc0348f450c6e19843428b0913764444291835119792c2609489cb097e12ec27e85230dda004458485d71c292c2616d8b191076098c42188051a4a2aa4553828503a62c2475e899312d2250c71f90dc96130b6c58c883b1612210c4028d2515522a9c63b88dd133a264c4b489431c7e310439c8de298ef1ae45ba885a980322cc58c883b15522f5402986371f0231dc66c815102b230043794f818aa2176c0d6869499b3014c4598b1910762aa45ea8f450c6e26ec63b815102b230046cd8cbd0a4612c40088cd90bba09e43498f5098033d144dd86371802176c34980ad02fa0d3c7c04c77963220ec5548bd511663d1402986371f1e01a434983f1180617741378f5091672c6441d8aa917aa040402988b30df643dc4f4911a91672c6441d8aa917aa014c31b8fc718ee04ac5f58053224e402c4e885230a420b6c31b91250dda0c4c8958231002a32844598828a257176c3498310a24f44441a68feca24b014c31b900b0a42148c4e886ed15c608c400a8913194220a40df885a9f8f014c31b8cc917d6014c31b912500ca0fc48848f8f0bba1a4c2f88fc6a24b014c80586ed096209143498cd8a017014c727c34919792f5602986371b22441c5ea86fb179a1bc437985231c9e12c45af4e4fa01600540088c0d1c9e22dc4144bd580a6441c31b8d91039a0cc45ea8bcd0de21bcc291906d223f00546bfc01113752f560298679220e0cc431b8d91039a3c8c1128bd50a42148c48980151afd2f561448cbd13762f54662510780a618dc11585db0bba0d24823cc3d19793e8e3648ebd8d724302732c51d0de1212642480689ca325e435c89489b8726ec1a7801098ef040431b806907e2427481686830de530161a68fe9002a0044427484987e230122f8c6ed1cca1302133c0c70be1075e5068c1d0c5615fc133866c836318ac3318e51137d02d61158dc313ae2122029c0530362075c4d880b50b8a1c144d3899511c2245416d8b1910762a9c17f8c770bc627345998b6b0ab204ec2768959062a37940578d5708ea25aa6abc0b7110931de58c8843154620ec5548a65132a229c48a81f118ee24bc454896b09ce1b4a63bcc7712d6139c84b4c77932a1b4c58c883b15522994470891509862b846d189591b162d04442845e80a706c4029898d00a606c40eb80b50e0a1af44a68b3315c23e72029c0531346014c0eb8c7701692cce4e684ed0ccf279c36b442f8ab622142ac40b9854e03a482284b30159014e0298997016a014c0eb842f0cce411c35e8fa3129d014e0d881d70b8a199c21785e303e2355c4d08b3308b61a6441d884110863af45538a0d1546014c493855915960b840c680b906ce03fc1c180470e531ca43df4b338d3207c475e8b3309b2258a87acdf908e1426e6fc8f889aaf06c40eb85c5016a10bc2f181f1139a04ec6ab86991d7b189c41d8841154e30745068acd0ab6156471c866d1ca62b1c0dc81c104ce1ccc75e4d5783ae02d4333842f208e355c7d1c9e71f45411e26184e713d21824599c9271666258a7f1c9250986139c5998960885f075c05a8f9d0cce02d40eb8699108a1c7c41d84e709861c14570842f174a383c4a34dc38456137a570c4eb1d421b52368c13300f9199e57089a315c2265c0eb87051fc60c4c0d885c515c2268480b8049016a411c2f186d104be318c1978069143e108c54f8b6d191e00940dc81c116320b6c41d88411072211433388171d2e29945068a5f0e3e127c01b8eab011e2b2c4b9842b12c622446e1504783ae1c147f18ae1016a1af436984eb208d425e252846ca08f3a844a84fe395c2265c0d881d70b8a2b844d080b50e0a1b542f1901700921b5c26184e713d208fc58c82db1072210c333881716d6297c402849f006e00944b189730a1222244488d8d0dce3ede19f8e3695c302d40eb8ae118ef31dc382910713ce3a8466dc4eb0da531de0eb80b50e0a31dc4e684ed0dad31de36a80b495c302d47db8fe315c2178c4f38cdb0362075c2e28f8b0d32189c0248841183a28343368ac705d631da570c1d70e0a2b8436980b49fc73edc57080b503ae1c1436989e71aad3ede57080b503ae3e8e38286d69f1706cc5b646678c4e20ec4208aa7183a2834335844d0c4e0bfc3334c9b939a1b62570c0b50362075c2e289e915c2326c195825705d601241078d5719b6074c7b8ca5b158d355e35e89529937075c05a870509da3262570c1d7016a1c144f484ed04b6) (ReplayFast.packedGroup 6 0x285c34a85630db227b40538eb505aa1a84422871f0f39226661b903300ca0ff23cec56311321b6210ec053142212ec0b7821d034909960c88926843b07c408e85550dee0cdc34c8b0d107625443ce87ab15520b6c18a8b41222e090c17b819b04ca070c10e87830ed928460ae891702de014c0d28a37142227a430b84ed09d63f8c80586f111660a7c3678d83047a40cc6094a1193d2185c51b81c90de21bdc367833720da08f41438b0d12a21eac88b41a582ba05bc0d28f230b8a245c50884bb0972110c4da8659208e42648449015186d411e83e8e47208d28460b789170986139c835869910762aa45328951004e263448288d11422258a823d04517bf038c5ef503f92ca29f449441a582ba05bc48b8053034a12ec7f189f313da04d480acc630db1069648b8053034a1b2c37841a580a60694805c34f0ded069648b84ed09d605bc02981a511663f8e1a886f6834b245c27681a51b07020400c83f3026a13020d2c16f122e254402986f7066e1bc436789e920661a542a981af034a09841438699108a1c7c88b467f9bea12ec12d814f00d105be48b815d02de171402985430c0232fc51b8575036621bc2ed864f163220ec554867f13ae401233fcb41181905be48b816f146e0b1e6c189e91bea0cbc0a784ba82df0b1c48b816f09760a2425c85d10b921a5436c80ab1eea27b2218d05308d90c1e22784310a6d05be48b89e90c1213b427384c300a60b1c327864d02de326412889d70d3220ec5548a650dea0d447678011202a30320b7c91709ce014c16386c30dba12b434c883b2016245c27386991082283441d8aa900a61bac27684c30c9e193431290250d2a0a9415380cb168205bc012830682df27a430481011eea0fe445784c107320f1c1e5817702de15f408a8fe2860f1a6441d8a65002a0c1c41487e9006219fa814c399115d409634985d1207e15a26efc40d21dd0b1e34c8053122e11bc0ae86f7069e0d4416386f706a20d3c19b88450e3e20e45798841141a20ec55486c30dba12b48058ddf09760a244e58cc5012241c40098f3f105200743f480310f4a213c5a082db222e04ec52081b90382363c7c0c28b1b49377e37b8351069e0cdc378883b1552299426186cb1f0240dc6ef8011202b2d0418388290fd200c43d2867f8cfe213a6efc83b0f360fdc26085dd023a086418a82f6858f377c742904501d22c141638e0900f9402e5548a65154e253443f88ed128e1b0416d8d0f1bc23624389446f89ce12ec2378289097204941f889cd21213f1e4d08d4712793f167c786950aea0a9461b806303953e3e34985450a8e3d4244cc31311313cae223844306ee01f2791c08100fe196278fc4c10452428265fc64d197d325e2238c96988b029c62284c1082e12ea776c15d1d870d4479c4e4f851219e47274ebd849e275a727c3f9051241347a24d838392360a71fd0931e3e01ea6f1c4e91b76328c6c1824f0bb536861fb88a4847b360c2ba823d04c1245e6f18da100a637cc48b88498dea0a0c4244df382ba1cb402948c787ee231a6f1cda100a61bd437882831fce19341a8902a9b8700440098ec3105127f61f889fc9b4305743834d63884a12e266ccb3512d105762d9815c997b0d34880807898ef150c4de414b82de052c8384bfb882e1302411c2e516820c646c78d8b036a369211ec547047919f62a18fe10bb6061c2ba45fd93d2184c73d415d9046057402985fd1022268c63b867d17f531de11886450696292482385dc98870aac46745fd80a632f40ae805310460d2c1a68b5d0bfa2f32125c3f7049517f6029815d10460d2c1a68b5d0cfa268c1fb90250bf9208e0ae8053104631dc6218029102131de0ae805310461bec63b88110dde268c650c27b1b7a12c45074c7780a6310e4d18bd58df62f525b3cafb1379208e0ae90a68d0b0d3c5ae45ef85460d247958cf68653004c00a882882bb2d9c2e0832900a6057458c883b15522994330898d120a225c4b1893d18ee06fc47186c30e2e343c4f4823f10450ca60ae80530bde1d6c2e0868508b62c6441d883915e6310c27e83289887014c7278b66919f12cc46745ef80a6310c27e86fb02ba19842f786991076210c4028d2518ef2694468889712c630046d045ef80a6310c28e84fd0df6057422d8699107620e457985c106530b6c553898d134a241444b893d12e63f146f98eed037e33cc2f783289887014c33a89fb16cd300680a89a496cf05742e0869910762aa44a8898d127a06fc5a04a118cfe2d024ddc4ed09d60d44459d071002a2d9a339c6f10ce62d7a424c35112251a1628e8cbd0d0a125c82f46858a3a05f482245ff862a0b6c7c3415d80a6057433e868517f618dc2fd85e30cc217fc34c883b15121bc429085231092274400a89130026358c38d48498a46148426184b10de628ac1a59069116517fe0ae8afb0d0a04ac02986370bfe178c2749031139612fc29189d107f2201c00982db105217047768ca0900f0d2c5ca807a8d0b057402986370cfa17ec2f18bcd0de2148c2e088070d721a12403ca11129911be814846e8d0b270448943178022303418b8ca088df26ec25d415d8d0a11bc3ad880700a61a142378c01188608bc29191110a4204042e0908f22220734198822f00f631dc0ae884898ef0cc431b906d0de5310e29191110c6e139c2e08c429803))) (q (ReplayFast.packedGroup 6 0x3fca38ec37900860e6438e4fd39fa61b640a7832e9fa7106430e4ee7893a123c773848c9af725ac60f895899a30bbc5784c5f867a3f4a60fc97b114e238448a892f209a26b24ddc6ff1902182c36989e904b6095c5a583cd0d2110f60d180d90dfe05bc35682d51a322f0c21e84c309da184436a83131a56251c533891a887b1bfc62f41a381b21be40b78d19183e036437c86f514320d44513816f0d5a3c2c68c81a3136a10f41ec83791376320418986f90d5a0b546bd89629377286422184b909da26ea0d1c0d914321be437a828317aa2f3450840d999a203640d1816f093a123c24683ad07520b1c81482bf8a860afc34a5029988a1f5c1fe82352051414e823896a99a3036466881a2a05310642b74e9d884215ba6bdce9d124d03666bd90ad1af6255c4b4897912222374451816f205226ac06c86b1209a12a4496504d862a064405e82d91b622cc46d7833b06721e3c3cb8aa915e620143d48c5506c626fc1468d72a0532be44d24fdda15e061c2ef4f2b971a1cf448d4e4f8952044a6bdc1a31af61cf47f385431c9e1a5415282a714ea20fa6bdcd7b0345307e60f86f09af7258c2a18e4f0d2a0a94153884e91a70bc472041a3a09a3f744b481a301b326ac4ab8d7b062a0b540c880bd05662aa417687a901b2250a0d1cfdd1ff641340b786b1095224b44ab8315133a26ac4b4816f1b6202f40c882d9066e0acc37b87950f2e2aa43128a0d15461ea453e80ff06c6033c0218287051e0b3416889430d26068c15381d303c22a6c79588d30b0240a432c4fdda09a3f748295055893a3c2c1ef4fdd9fba0bbc53a86b912353f764af82ed1fb9414e0b786b9128e29d4578891aa09b3fec57c8fe6a08f26cc53a892ea08b3f944ac5043a19a251a820cfb520672e3449650258a122e3251bc6bd12d519ce212841d0d2105be0b78a370ce6318427386a308e212ec236814d0202273476d467382de16dc3394f4d9292256c6d8891e973306fc7894673973228dc0b78a190df219cc37a8afd183e26d422184b909d640547a64cdb927e254c18a82d719b540564f99014a03702f44934fd39fa6259260fc6f506a20a0c19b8c1f0c9a3d9476780111ade36c442749bb9b062c9a339ca3702de2e6450c86f90dea0a0c5ea8a15137619ca80ac019113213025ccc16f0b6e2e627ecc0e91d692e660b785c317313d3e4a6899512be248c19e8db0973340540b78a3711de411424e80e9058e12341b8843f00820a9434a85511fb123be86f874da03619847a78d2b201a21fc4768949117224c45ba86270a120a3c60c83a10e9a2e6418986d90bc623bc749885e97330a3c16b902509b213545cc5025851e0b5c28487d91af20e045ccc81d1e2617a45cc474d85ae142426189e90fb22e346bc823f07021cbc393874d008a07fc3bc877714ca297c57989f51122035c6e0501582de170c0b785bd1fa940162618a0f12a13f661fe806509d6431a7afcdc112e53b56885899c90931bc43268848946f05bc2db8a36983f1bd437889c1183d28de0b78a370b863f6476a89571326250c86c8993135622dc16b8895051e0c547898795155228e419b877d0f52366c37a86f703ee2234352864f03a624b47af89129dab41040b78a370b8642942f286b912620b5c76a4ff7802220a2734c5c31fee255c46e89111356264c4a1897921b222dc16b828f062a1e543c78aa91e261df45068af30f520cec19c81ff148222347344ff7a082170c85285e50d7243044988e950f153f764b29043128d3eae7ea8fcf19aa05c47d589949fab43144d64fc59356189c4d94f8f931e189c4ca4eed810242aa761c9b3125a37ce83c8db099b333644964623884a188a66dc96514ce24a2628c07900fa01ec459486b808201f44354c3782a230da57bc0131fe10ca60088328946f16f40b74a1186a23b3c7b28ff68797139c62f421d8c2a336a0b7c16f043a268a163c4b918a2130210ec21d146e05bc02985430796180465f8575058e21bc4eb85db0c9e40145ae43cb82ba05bc0298df30c9a193c7618b5c843b05bc4d18a1102de0874029899b02ba17141e5864f0c9a2bdc5ae43cb93d2182408083ca98270a2485084ba95ef0a2425d8be902ee2bda586ca350f4d2bde7ba85688797139c4b384ed0986193c3268b5d0c4a0d448128695054e3dd406583f9115e13041cc83c707962cdc0a5857d022a20645d2892a942305bc10e80530c9e19347768b5c843b05bc10e89a2922f1184237c0bf1aad08760b7805308de272c10e46859fba10ba10ecfe3043911be6f989e90c1205bc029846f1b42428c7f18b5c88df37cc4f486091b2213b40b7805308de259c0ae85c50a9e1bdc4258337047b25547f1900b16ba064c6d883f71256130417580db1faa324a10ec6850ded069630b81c70ae905be0ae816f043a3c8c029823d0972110c47f8917034a317c37584bb142228dc3128b19108230747e285e320a923be4a98b791261159e07188ee847b245c0b781a5146e27a430b8b1910762aa411e857503662d044a8423d9422245c0ae816f034a28dc10e89e90c2e2c64422871f0ace08f414182811f1d08f62a3829f03de08f47c7831315ed285e1479116942316ec0d2489988860ff23ceca8f0db215d42b1c25b065d087610e8917142212ec029815d02de069425c8fe320161bdc34683371132) (q (ReplayFast.packedGroup 6 0x3d3479f83371da61bca688c6f9036e34446df88c9111e23f482689229b7f3f943ca879713fe28344028acd21c634948268d239ade27044934d11931e24fc66d8d11112928de451891112f226ac46e904d12591ebe4b28a371e5625a427e87af196b1be457e4c858026213a3d7c6f9062a24740c881b7206a314c3d7895f100a14e42618cb50da5314e18a8933206a2abc45b4b7d81963cac27e8b7d12ae1bfc69189470dfe40145c64b7d8196314c7958b7d1a5616fc6428dbf0dfe3462642cc851d852f0e37f8bc296fb032c6298f2b0a42148c37e90030b6226ec35682ef16f9400e0658f2b18a63e8c8015013869e00a2801c6fd0a46148427e8b7d062a400c79f891f00520cdc6c950038dfa2b447ec900312462e342618a0f1319400e3308fe50f1e1e5c5798a6f100a11f469283a12006343c78350038da6283c2f1889512793f9618a8b31116e24627ecc6fd17852df64968913062a364c3228b7c98a73cac4b48c53190926ee37f85b113761aaa642c6ff178634aa629cc850b6226ec6294c8589fa257c6428fa38b7a12a46294c858dfe0c5448e82d903222f0c499881d116e178c3cb86d3100a3212795cfa30d72251c36190c109fa35e41918f2b11da22e459c894d2152215c4078c4b1fab27d4217441f883e11627d1c6c30d72411429085230dfa2ea46064f059a1e3b6c3878d731c2d3b6e2f481c10ab5032e06c80cb12a933d60118cf48273005c09c4e81802e3b6a72fc2ab1cbd399628f900295430d3c550458983021622613c661184d2fbe1538bee98b33e1462c4abf8c8e39942a4802b157e1bc429380730b3601dc13d85e11fc210645f848a985b222a25b7cd2516dd33d66928cf4978f04cc5e34d9385b2364a435c03b10d504e674081389db70a9c7ec443189ce10c272fc6932025378e03f90989543194c550458980fe1622479c52511e535e626c8d789b8700546e14d838a86378a6bdc46b1db52e062628b8098e714746394d5785b63c12133c4e904cd341e0318d06900f193c4034c278af2309a4e8c9d1140931fe81b828897cf15045f34c7d83da31fa5d8c551176106962a381a487eb020c1fa4b0786da2c1a004c25f001131de3878b3b137e1ed43854bc58cde21e629983608eb30cec0c48ee08d0b1a6441d8aa9168206cc16d88450e3e363c4208a0d154e0c546f280bf016e230447a888707ca0e744b7823d12e50e766f0842f0372179c6d28b3b0c520e7438545f3811602341b142bf8aee15cc54785450a8e13b480f8846847b18046db40cb857e1d6406c816f113e2364486896712ee2a344d48315209a24ac2f980cb0d0a052e05f84d91b5d032e4b382d505ae2504024887901960a9c06d82cd059e0cdc1a8834f00e6331432684ed0479032e425854f05120fe427689e909820b1c4e680cb1b06428c0a58c9290f30d940ef834f0539216e2858849831214e23dac62b03b615fa342c31512ce12b41b485430c0215c42b781b306f20e44158879714de117c33fc4c30cfd0da64d4831512ce25dc4cd890d11b2227c4c88369016e0acc3ca878f0f2e2aa44ff8a0d15e629bc3d48a4108c6363c342855b0bd20f946d346858382155c0eb8da686d30c541b487950f1e1e5c55489ff141a2bcc53787a9085e29046878d8f0bd22cec39b83e58c563aac2bf4369862a0acc15881c10372355c1b485e709aa1a121b4c31516761c3c3e4870b073e0da43d58d8f07ca207c2c1857d1d561cfe31489be87cb1ed439f847d0a0e0f921b4c39f0fca2ed41b48a4107c91d6606c816f0eb225544a3895721820c8c58c883b18422a241bc90a91f4631f442d475981b23f9c383874d0d7221244d94333816e343c6f081b91aae015459d87cd10f10afe06c816f0cc20ccc3ac8bd50bf62f144a78955128e25244ac8b190a120b6c41d883910862a9c5328aa914be2bcc4028dc108fa36341d08633117223b443f86c3057e25342a18db70ade06cc1bc82b11cba117a15fc2bf1bc2000c06a8da48c670cfc31986e6978b0364199875917aa17ec330816f151a28dc361831505b61a7441d8aa714ca2aa45a08a4b0566362c0d980b71b6e1af44708915057e2652546c6bd13611d664a8833312c617cc18a82db0d3a20ec5548b410566362405b81b302de25cc34e883b1552292c41c8af314ca2a9c36186611cd63fcc48282bf131a182c5af85770986397a2f9c0d913450cce33080d90be60ccc7f3474d8dba3f922f9c8ed12aa251c4ab88b921820b6c53b8b19107617cc42d433381b20ccc866443d8bf231da199c66102de0c5484f82db0d3a1ae441d88a311ba24445538a6515522d041598d89036602dc15f8a8d13250afe6878de11ace10ba0d1ca75062a2b3c4d740d982de10f481480d9093a123c35882c7156e0afc199905481b335ec06c902902de068c39e826d8a8618042b7857103660de435e89471292246c28480bd05b22d1c5c687df09861e645e28df48347068c06c843d02de09b472790df0e9a3f52136cd7b034610f40b78c5f04da253c44988cd120225844b8904d124909b662f8f4f0c4e1af443f88ed128e22e44a4891b0a12064405e82d9171a306426184d907320e8425c8ab706660f6402180ff0eaa1d643a98a651552283452f805d158e2244373826d1b4d317e62f89529af7068c21e816f201a393c6bd50298346) (ReplayFast.packedGroup 6 0xcdc1518ca71f2e334c4f4860707e2442454f801c96df0b5c484889b18961dec3c987e51a1e10146e080bd019e3564494872505de0a8c02282cf03a607ea3dfc8a5001e0a747d88d790f7e1eac4008863134222940078fb1133226b431988d51136015c34b80cb197a1b9c3188113125206446658dff063e2dba65ec5c3066e0a8c17686b1194e3e5c16682cb095227a41f890bd01da2bb60f08fde8f7f07c4484889b10e6170c7278928853b229400780570d2e032c4ad8961110623c445e895f12d625942848627053a24cc5fb82d7051e27942f4826b0f5620b4431866f112218cc71b818f1edd09ae31389e50bd2179c14782d7101e1dec5da855d04d62b2c87f836707061ee43df873700aa0d041908f1293cb279442f429d92ca189c28485c312c62bb44318757176a2b1c0e982a305da1ac416582cf09520d14067891d053a0b64602c191008603f2576c6e7066e0a8c1768ca71f2e334c166836513d20fc454f803c801f015c34b80cb0df2073c599898d00ae1a5c06586f9039e2ccc2f188a5001d293e5d58e14801f003c4b9416b832202f45d285390eaa29f407f816b1e7521ce62587570f2622a2007c96310e61eac400882d1342265c37c826d001e293c29a84c30dae0c4c570c93d05ae435a007cafd001d293e627893c93a30a2c33648db807200d401b8a4e801f236c3ea87db146a27fc0eb90e3159a3b6c4938191001e14fa46dcb35124d21ce4078c4b0eae1e4c54186f910be06dc47488a91a35003e0c8885b0a7238dc27e8321001e1bd20e7cae10da5015e45286970196073c3818cef12f226744b488a311ba24447e28993135626cc7da8d79182a1e4c3f28bb500ae2b1c06781d305462bf40db82cf125a436416a8bb8839f229434b80cb039e26943118807122621b61a68302839f229434b80cb039e263431182ad855a0c0c1948807900e0aac0998ef2860704c47f68870855b0d2c7f4834d002a3fda0e7c8a5039e1a5c06582ad0606266419185e50d92215c57684a905de1ac42e188da855b21b42f282ad10ae135c38d487180fe148c1cb8cbc855b1794407885f14ea0ab449a891f022712a42e18112855b135c3f28c4b101e118470c89f51cd60ab2436c97510e20c8c43688570d9226842f1862310e627446e1864f0462201c099912a93a301fc291813122023fb400e839787f20e5a439c34b069a370a436c90911aa226c4078c4b0ef61f945da8f2714ea343c70c89f506fe24a417784a905460d2416686b1019e170c23f8873127e142c16b886c839f1a5c065895f12ca0c8c4b18623180a073c42b8ea70986274440387970a4604c41448d22900f193c11888070a9e36fe1fc85e0839f258c2f2880f176a3a542ac893306f2073a311c5211b360fdc32689c9098219e431183050bb9073e4b08697019630140e786f722021894327857d0f2e0e6409888af1a473fb44274c05869630120e7c523039d305660c83a1100220b44318d450c66224439b8c15167533be35a896b11c224544ca89ad09ae0c8c2f286c910ae203c6258ec9122e2a4a156c3230bca3a9c549842f10ba0ab438f85f299b719e431148a58d2e032c45285fd8dfe17f46e84af199920c2a452ccef114a336c5784d1f8a9e2d9a578c9690106020434b80cb05462bc42618fdf134a0fdc31c8cd3145601f2677c8a50d2e032c677852d19ba05ec0bf8181148f0a8c1668a4705a533be45286970196336c4d989691f820a8c5788cd3098628144268eb3172a33bc7f64d119e122cea578caf12081336e45286b519b533be098910e99b725ac53a8cda99bf11bc1584cdb925e2bc617784a91c75229634b80cb082a1bf45e688a50a461e5c7d18af099430fdc73a8b66951b01fc09884bb0982105c664867909f60c3c0ac8bc7151a0ff400d8236951b0fe41198078914b1bf420a86f515f23fa41a68ff8913f27a425d43698a86387a138c42b19e909b637c81b6839f170c0db82ed0d621bb486484a903c20b4416582a701d9032e136895501962a3435c85210a4620444d781cf1346193c2a186012126428c7a28e151095083e1758f62839f09b44b3890d12ee255444f88d9019612b454686b9135e32844d4904d125613f46bc881113460da432782d505ae25041a7804903c20d9416882cb01b61a4c42583f9114a17840e78271041d328640886450df6268c014cca100513216598892e983f0e140688d1e96fb180411e81870bb52bc66b78a75122509b6065826d129e2bc435e899e95e3148c290894f0d72267437c80911382265a51bc34f0f1d23be32789628f5f2cd4497479780220054642478f8dfa1914379426d81963cac5be878f04da1e5c1778e4112a6255c51b88ee8f2f1e5c4ab426d928e13f44a98f2b12ae246c5c684c30f2e337c4ac87af11de16dc13689508f5f337417687af181a0d4c2208365097e00341668cef12a11ebe0c0817f1c420b347ba83f912a11e5e29085230df230344e089508f1f032c5be87af0f1e34ac3cb8a37895201242e18d030a5a05fc0ba8c868f2f1af460f478f96fa1e3c39e8cb505de39a4578478f81963cac291852116fa1ebc27e8a370df2344464083130f1e247c0c882d916622aa40db87a920411e3e68886f9036e336c6918b3115a21e3c3cb8af3100a39ac692904c99b7336c26186d30c022682688c6f91a22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd141a3883f1fbe04cc27680cd0159121602b84850e82003c576855516e61cf43df41bb8e462cec02281bb03fd2dce3f28e6b18962a0c5da8757017a0b640c88b3514fa2d1c07f84d501a22d0c5b987288f7f312c44487e51cd62a0c49788e5123214243df4aed8d2e032c00780570e821cf40f88bb50eae312c2aa8aed017a0b640c88c1f966a2d1c07f84d516861ca6023872907092bb65da87e5125e2bb46e047418d2e032c007821d00ae1d042aa8c8112861cf45da8e1b11ba228c3ab8c4b125a33648588a7d09aa2d0c60f4c818eae234c59fc92d14fa033c151834905da0b323a0c485001e015c62584d713ea1f947358f2714ea1d042aa8b3f00ba1cf45da8b4312322dce70d8d2096870e7c2be4b3f8d2e032c5da88a585da2d0c40d48519252105437e8bcd10f235ba242c00f0e7a12121b4c5b106d1121602b87e51cd6312c541848510a22ed43ab800f0aaa222445289bb12523f4481f8fb1127e2cd40688cf31c36135469048a5989626ac85885b111491216007873d0d2e032c0078057043a1d5c24289ab125a105437e8a7d179a033c489834914d704c45234485989629d4793892906f216c42424851801e1cf402b8851001e1a5c0658b3f137622245354b3f976a1d5c81f8aed819e2dca535c5b9189626ac85888a586f20da44d2488994ea1ad4497485180ae003c34b80cb043a214243cc523069a1bd2428c8d310a23f644d548518b72312c53a8f2712520de4242c369124d0a761a08fb680af003c34b80570195087637c8c81043a3a8202ec5eb08a2136c768866a80af02544b1400f914a003c02b86c30d2e032c14e805d132a262c44788c911fa25bc7d98f8f131e35e42428939051e1efc416886302d619b444886330dce178c4c68e37066e08fc1518f9713d2334c1f89109153e20a23dfc28f1af2312c3c987e5176a11f470d87bf10ca219c60e88050cda351439c8e628f7f0e84448863311ce26fc4fa87391ae5121624288630dce263419b82a305da329c7cb836519a60b3416589e907e220a485e8aec890b25bc6bc88fd1192223c4c587e51b8211f42e180cf07420a8c17686b1059a12a419b89230dce0b640c88b8d090a21a426a87190e3e0d8233bc50918320e7c1d0880f18961f945da8edb1afa3c1470c8dc121e2386c39789bf01aa1c420c6c18d0a71077e400882d0cde0a2c0b5850f0a1a26fc739871882d7218c4168801111214f202ec8a500ba25d44b8800f12f6189c14e80570d2e032c0ef87ab105a218c0b58973126a0b5c14789e50cde178c1518cd30cee0cdc43c86e68cef329c7cb89e90af70fc4884857a82d725ec0ef88630cee14340f8882d10021eac4ba89710c4e230447a87bf031e1364190853f0226247c16c8f0d02d51efe4bd850d0a1e25d44b886271b02230447a88870e3219bc33685330bd238dc089833f123e0b641b0467792ea25c44bd86270d2e032c08986e7123e25cc19b8b8d05460bb47cb83650986334c1f8857b953e21420efc97511ea221c407877b0f263b6c0ef893505ae06fc1478d7d03fe41fc3878725177201120efc1f10b86393c47a888710e6247a02ec29d001e1efc2bd81df12760a3c0df82d7133e14246bc8901119a224c53587ab1002351459f862f0c5a33bc2ad880b102620545798a6f15461e043cc81ff1b86011405e867700ba369a6e1c93b05ae240446688930e461c9439b870f03120c7c8114cef8bd2198c44e8c15831214f259fc863105a0a3c28488910dce19bc5bc833f0bd238da535c28f037e0b5c407877b0f2635f420281ff017a01146ac872491131b9c1ac866e83bf267c28486970196265c089892503be2e322bdc7bf053a003c02b86970196236c4448a6b0af614243138d79167e2b364008d25182929ae5418a6b15992cfe407877b159a2cfc47482d71cdd2cfe5da8ac703a61f946e080cf167e21cc48c82a305de0b3a59fc2d7051e2cfa2bdc8db0d860bd425688a7122a251416b828f167e1eac4168cef0af6141c2858dc30c561dac4df4dc3851e0b5c4f2866f0bc614cc1b1836106260cdc36c8c7b016a27a22bdc2d7051e2cfc40081bf11b635e46e1862b0c5215ec42f8d7d1db6198c38790770a7915ee405881515e61e0423e857b03ed370e6bc82d7051e2cfc41689e51b0217a45d2c76916752cfe0df880f18961dec3c984051e0a07fc05e8b3e91130a743df88db001e1a5c06588890f5620044168cef02262e9428486271af234945688c14974b07c446d88a7122a24bc05e82d90322370c283850b174a18ac4df87370e46011c07f8755154e29947824ba58a0e064416c88db1b0205ac2f48ba509b20c847874ba58a16141c0c882d9017a2cec38787370e4a0a2c023866f01fe14bc5d2875482d70b64335866d0a5e0a2c0b54dc3925e3e4c0efc4c31a36033c15182ed16de334c166827f03be00fc691c3471fbd346e53e8e7108fd33be41688db184e38e44d385091af2225c60a488983e21a5c065880f0fca2b3408988891b82189c0678bb516e715fc0e98b6f85462dca444c91510e624ba3dfc29d001e015c452869701961efc49f82d71f6235e4484889b135a26643618b6f0f56200443189a1197a1b9c67782471ace102c208888899df06fc16b885f103a202c4098815063e2bcc53787810f3211f46878bb90af61c3c59f81fa997b) (q (ReplayFast.packedGroup 6 0x1274355810901b2147c5358ab904f6146c4ef8c5f0caa0b547a7804b09fa1acc3138b0d1a56178c48d81911126006448783990afa207c5da880502d6222429c489393fa224c34a4655801e127455c810901b2146c4ef851f14d609ec7a78e810d5e27f434a82a516b20fe432a85e3165e256444a8944965f317c82c86b3161b189c69589e5126109ee24e80e305de124413d8e810752079c01f49df8a86180434a8e151127195415283f916b1121e243911504f70b3c1688693054a0a9c1a9827b050636fc03d46b3a17e24946d8894e89ef08dc186442382b20332150c2ed18e1073e2608b890975042608481cf1f4107ce17686b2839f04240f9800f223a12740e74235912624044548924839f277c0f9810909ee003c1518c0915720a84535834515da122c4d3800f14d6146c0258c09046a2b8435281cf083e0f5c2118c3a95db2cbc0d582d295c30f6c1b7890e846b0d14151823503a609e41848313202e265c132857f161a2b82150cc09054612341b98b59035606bc1d68eb310b20c2412b82a095730bb46364a6b8a36147c83049df801e29ac00782f10b862bfa0f9c1f3093a003a0f9cc090a8e15143498109001e2d6409981f30a36147c0088741120f04cc53580e9068a02b418581570199228655c8a7c83e712342478c45087e13020e8c4ed13d22a3c6584109801e074436181090a9e1544790910502662a447cc410983a20254361800f03e622840848f2083e71b0c1fc81f319b60a2425f8feb025608c42f0828313be21c612f833483a302540078871120e264c4ce89ab12863f144f285e303a2153c2a88aec83a30a8c00781f315da08cc765865f0bb607441fb865d1613096c7564aed893a3c847738e65068a4412535c2a31b0e038c1778d4f0a363acc75a4907981226ec34989fd0266241c548830f22062c224fec5510a9e1a4c5ac803f007a1a9c16749bb9666073a438c871001d241e3678ea107e22a7a438c2a318120bb466985511012195c09980e9068e2a44428c073059d202601e803f059d06660cc906287170e2c2b747d5928a241c49747bf87ee12fa391c6c910ba1c7c306c26521ad17c67fa89aa8af7405c373435f84720bf643885ec8473201c0098fe9060508764fe806883e70fe45f08ecd215e412c54d41d58c1a31aa02ec06500c6187a02bc575020215c2007c6970196003c02b805d043a25cc2a1880703e60d3479f8521197e0fdc32686f10c0a07520f9c8071b360c0c79f405d80ae25ec0f98057001e1a5c06589bb12e6150c300805d1f861b3c4f4822b20c6415c0ccc4b5061901763008df5045e15ec7504057801e015c34b80cb05462b9c4cb40578d2e032c007805d0332189402b823905fa0d7c4fd85210a4617b420a8807134117b602d8b0518351216191862b0f56200442b85f30e36199433185ed0bd60d6c29b870f11b6379a1afc6970196135c2428c4b14ea27d41af873d11c90d7e24287e51cd618a4315862506be112c23f435f86461d3c0c4885b02d21ffc4048a890e3e0d7c38d44858c4a200442b871b0cc614dc225c4fd13f50bf631289a50a860a8c1a48e1519a62e5442642398d2e032c00782390d6a1c8a11cc6970196003c02e8199012a26920ccc9bb043a08e44d68199202d08e610e89bb0332309a0eaca2b0be217820ccc6010a8608742db823d0ade0e241c882fd1d4241920a5ce99046d017600787bf0332121441688010f56015c34b80cb0472135c42d8a7503aa017439e885080bb29d426b832300ba18840a541d58e7a24620a5ce3911b60b5c147814b1b5e19bc1b18023016e14cc71b870f167630641f28725073e2084022870b0f02075211cc21d12861cf42db8349125a08e44d586fd179a1bd429185ee84730d24151828f16f222342f1831314061224099800d10de0b4c2b8823908951efe02b8199090a003c34b80cb0f7e218c39e90470faa142435a86e71f8226ac49683370a8617e421e8a491a36244c0678a6a8fab1eac39e87d51366251449783231a951f564168e3910c620043d585090d6a22443198d4502d635e4451894311ba24b422787191c6e0c7c44647bf833212144318057001e1a5c06587d50f7d22262f188010f56130c29a805f8db20c4c02f47d5905a1eac34b873d0faa14244a2892f1cae2de4147888d05460cdc2f1831306160c2436c800d10de27a411c82d28fab20b471c88010f5635e43ea82d90322346c5c6853d1bfe00d456880d30986113c38c8f730cd91f56431882d123224bc5bc86e702d60a8c2f18927066e11346538f9713d20e4484e47bf937626b47d886e7197a26823a0c2ed199d1c8e1518ae7134d066634b80cb001e015c242882d10ae1cf40cc423585460b2a0ccc1f10f7e1d0405e82d9032208d43ea87df146a2bcc3ae8799168639ac6eb8a7d01fe034402387230e1615fc0cc8bb8846b1d040c882d9017a07c42aa82350fce1fac506875d183d1d0604a8926846b222454181f10aaa1d0405e82d903222cd45a384c309aa0de45768235103e2a8c07f8089008e1ca43928cf31ae614bc8428fb0846b0a8c1768c090afe074c5b782cb046a0d146914aed937622961b489a48e831d0449647bf8f7e1f5451a88a48f7f08742dc88a5103e2a8c59f8a7509ae3c9c38d83790bc62f044934741925e370415182ed1812033c16685450a8e) (ReplayFast.packedGroup 6 0x64c0a98db494c7150c5ff490b90f2019c791901516e23f240644879a00e36ec87a4721898227cc5b84293844a0a4c14243cb818611ca15dc4a31c4a0e4c5ff84e50b8e11641ea400b8016270415d88790692366c2f642bb8016270463082bb0dea366c2919010857727041a88fcb0de205bc32686ad00220aec5318b708017002c29086f50692002c29083cb1fcd002e00587210cb241cc37847218016284437a8c490a4640e2005ca3700151aa6867894e80172e846978b3f0d2a01fc312828311fe242c00586f50a3a3334151872105a201ec17689510d5228e435c8aec8d530e346a986a901912dbe698830c967f01fc14188ff12161bd428e86931a01002e27386d7001634c423a490b92163852570c4a31ffd242e5218baa918f192c6e5465b8c92231a2c7c1e505da242c63344fb8c96178227bc041007e01ec61d85990a92196a04bc00f019a025c291834d026221e464186f905360aa462f830a853704c41a6852300fe12ec62f867909ed025e066800f05460d2414d8097003204cc27d8a0b0616148473b85ed0df2201c2c7429b8692153463281eb1e62206c8658594812f03341a482a3001e0a6c04b85210bda3ccc3528ebe85370334007829b0a420ed42f649c380b601042fec519108d16462a682a900263fa43298b3e876b194c03d83ab1929025e007859f09f6025c27d800f019a0ed42c880151e8601da2c8c0cd001e194403e89c314322a6a27dc00f019a0ed400b8133140a0044260865107ee0fa450c8bfa876b0d2c5f6429b819a003c04b8c3b0536314c5f68014853719441da8592819b003c27d8c090a9615342a480cd026206045e040cd819a17f400785a5181215242a6854b0d2613ec14d851b151a00441a28590951b15342a58f20853714b466e8b8b088a10ec22481331fbe16640a5867903ca0a6c77880090d15163e6238cc91ff9041e2a083b1093a2b8424886b1020e012a066cb6f001e30242a6854b0d2613ec546858f088a01046e4852d0266122c20980ad02ae106c0664a8d801e30242a085490a9a152c27d8a8d010610ec224807d1fbe2c9c5fc4a8d951a01cc6228598951b2a346e4859900f6307e13c8a0a951b39fc13e8a8c978301fc03c82ab02952cbe22284490b25214623e89748297052c18847af8f5e25aa27dc00f10a217f4597854d0a92025c0998a051712130433c808307d213ea5c4c13317122812597c00f10a2169460f8b2f17810e6e1cd870a98bf332425d4c4780ca331a60fc00f10a216945e0863f1666164c26083b50da12f064288bc1001e16941a38c5297f719e427dc4fb046e056c26f485190a23024007854d0a9601f409984c1087e110c55b8541140a2c9c2d58bf98b3207946784b4387ee19245154227844e0c3a428c00f10a2152460f8b4302662e265fd8bf890a32f04759885087930f24108485190a22dbe2d5800e90a32dbc5e0800f18a6311c5c48131001e214426083711cbd311e0988c4698a72cd40398a270b29311e00784bb0982332420b83f909f630ec0ac82ab178f104c5e34c458506196a61dc03f0082165a613c3af19e1270e1da89c2983f025c0074be1888610fc5b44bcd802a004c2434bc1801e2f0460486930a96153403e81332202281474c89e8965f07ac5974bc1801e2dbc880809718112e262cb85930502196a5b9cf550d1d2dbe0078c090a922d0c2758bf9012d2d0e0078a05012d2cfe2ca81e9034e43b46e4419989d63a844f484ed139a08ac0cc4a1d8d2a435450e86090db12cd62cb88ff0b252cce221843f0b252cbe2ca84470b2d2c8e2a08c08961b0d341a585ec90b30aa442c83090622095c83a4aff8826137c154807a95db264c4d589e512852b562a2854700f52a36505807a949315142a3807c94170aac56a49fd85a6003418849df8bf2150c52449078a8608ac65185de912722242b7841900d122262b9825d0add0c0e06c813122023fb403c40d980fe02041cb400f801e02e428e80d9093a416c24783ad07522c8c37c86fd15920c0c582834b18f2440447f848705523ea454d849d08362ae440d804b0d4a3652181c08114160d341818f2290a30204546476d8df21ace1a486f48cab225c468890513b5187e44788c911fa276a2dfc4250c3d121e020803d0929106e07182ef10a2353a14bc353219109ee14b81e1042902e613d86b3001e09ec06c851f0a3602e420d84871f9e195435a9052890f147c28d85bf05da121c358441b8dfe17ec50786d513d212c41288d070bbe0d4c02d8b0521f9104e7c1830e84f7003c24e80b90b7a1ac42fe827b05463024785876d08362b8488e83ad0752010475981af06122bb4664848b09722a6c1fe84131b29106e151849d0a8a151c5ac841b1dcd1db6151800f093a07cc6698ee71fde106e4838a6a84ef1a443438277053507ce1548e0883870f741ed841b08b104263b681c28173042400780b90e0607cc24e8d491f5507ce05c870303e6003a05cc10901721ace13d8fcc8cab127407182ef15fe311c07182ef1d02045a13dc00f0453127455c40b9801e042424e8ab9201a1954007849d1572042406c851b13be147c535827b1e9e317c44988890d661a9458685e302021b4c74284ed13d212c4066822901722d62444c109001e127455c80d90a36277c28f8a6b04f6317c7a788891127314c4a34889801e))) (q (ReplayFast.packedGroup 6 0x28e41e3c00b078e103418e8c6d1377148c7dc41c58b7607123cec34f1ecd1036291852119020c721e3c5230a42147418e800b09ce39645ab84a50832421c1fc83c7081a150c3ce81571be910362068ab7198e382c4dd86950ba2173436c86d302ae34c419786ed170600424ddc0a508d10f1e4fb85490c8e029423480770d1e0f1c4f6441998d626ea18ec00b13462c3c1c98419063a002c4f989f10e5a293c7918fc916e127c650b84e913e62c3c1c7838708320c7400589f10e5a194445981cf0aa628f40978c6518a1285e18e84b9161e002c62f89f3961e0e4c20c831d09ce12ec25c87d71fa60204031813513e62c3c18e84e709723f2420c8d7b1c860f441df859921160cdc0f282db0d3a2544422871f1342285c49e4b2b887e0dc40e74b0f883240f418e8a3895d33c8c6584a39a12e37b2111c34b044510c62ba81b314e5106620c84e7063a002c1a48f3888330c7425c8a05097604ac5388fc913f50c7600589a3083240f418e4419863a0e5e1a48fbe863b0e5c1c98dcd094a10c420c89a512a2249c18e82e11f0d10661cb839308ea37342528df9097e28e4218800b0e0e106251cc5230a421b440088ae907f910661c9834b083209f43794431872e0e4c61d83971f0a1bb41c984751b9a12946fc85230a423ea421886d100221c8c0a54431872e3e143768393083211d40578dcd094a09e47778927163209944218aa301f2033c5144419941610c21cbc00b1346148c2908be1072e1ba43778a3908322fea51cc39704fa1ba420c86ef1472282c7f34a39872e1ba420c8b2b06f22c3c51c8b6296570e5c37484191fce0e5c13e86ef086311b423a84a51bf22dba20cc4e70da61b5c218825f0c390e5e20c84e70a42148c1cb8017003200444238fe6872f148c290868d0832139c1cb8fe693db312459547b1989218621cbc00b06960e5c37944198a46148420c8be0881b0dc46724407881a101c29b461987560dda20cc61913da38c420c8f8901561474006800b069e0b346f182f28833002c00c80170a4211d484380a507fa106463187b10e0e0322631cc4d0db127b630c852319923e2467089ed18c61b647f34cc9801611d4538815718c61b641a7902e998f17147024ae980ca2ba230cc5230a4218645f04c8f8d2a31262a5854d00f518660058619069640ba30cc61906961b64750832b065a0e3c6478cc716ae005c1558a0b15be3daa30cc61918c60d2c2918521198e10c41fe8ea1153e312403d4431871e106421884be998f00641c38c8f0862286a436c86d16b932f614484b909760fc40928afb212132c60bc86f6849719341fb8a2b049532ae273860921d1320640385ec98e31774126868a98db1c1c4e045ff8bfe3032635c6e90dda139c29188071fbe07cc36884690d2a3e5c61e86070bba3b8c25f4c6186920a8c4fd8e990c8a190c09885ec838f151c0e3857098bf3f243964c498552004c1168fe906111a36009868c9887268c61dc5ff12a12fe665586d697c31b4481c44d39c1a255a049c51d01060ee426980929757264c4718942966704bc0e748938c8e1bc4005839680bb150459987d70ade01744494b378dea18f43834a319346242e4858b0e93fb152c2a680788ad715ac08049f18ca61cb2485caa919da389c4c948958df61d6a42ec5210a4601da423c34b188601ea391c2a908d11a363688846872f139c383400b801616ac45d83970a92191c75789f6872f002c25185ab0d561be41cb8fe68abf25345ba855e872f128c00585ab1dd23e6c1cb868d0e4619444fd472397121c8c1c3803b0082070a391c46d09ca21ac22c83ab07a91a361cb800b1f36128c2d586ab0a42148c37686e91b920ed41558133119e3e242364553858e0ff40e78065166d0e5e00589f70c8e15240f988070556092c46586d1072d078e0f1859885fb063c1ae42bb8322248a0d7c63d1449046e1a7908081930d3c75f409396e21a345f091128017002c37c86fd012614746c38499146203ac5f18ee71df63b3c5828e071c1631e46fd827d147218944858e2305aa122457684c306261c8a049c00b0dfa1be42518efb012606bc17e811b05aa0bbc3528f0b01920a7c4e58d9b09860cdc7eb82bb05ff250c4c989f112ad0aee19190a910ba1c7c35c835d0322246a14fce9b0385032608d8f0b00161a9417786fd01263bec0d78e0b039a128c064829f07b60064672411b80161be437e80931df606bc70582fd09461ac45d585210a461bb437481532192046c15d8387020201ec2f18e150b9a434c2618fd70aa604042f183230e36215c42e880f0e3e0bfc1e9c7471246223449c42bb88e6032415380a10599046e15d838707a601ec061811a857711b423984e5117e030c2a7886a8127128c45685b707263c2c04982ba835f002c37c8c3b05de2fe41c381af1fcd154e4a18993112a255a0d7c34918120a8c2a981af035627f2622c00d05a530ee00586fd0df2186477d84a30d6204042368bab0dda2fee7df8fe697f3293c25180c8975705bc4fd8c09103606ac6cc429f90f2002c37c82fd06621bf423980c91bf2385426085d10b9a175c37b8261069e0a7a17ec349100e07cc6cd82fc97430b5c48c4b8b8d260dda59fc5210a461bb486481e105a20b2c1538ccc8da3148429180148497148432683f7049613042a786d08327004400a803a82a7) (q (ReplayFast.packedGroup 6 0xfc05281cd070e08440ca889503ce0cc40fa80a104960a7a050c00b007e029429181cd070e0844213863715f601a48888cfb214601ec23886930142046a108ce3104ce448c03d41f5884e1a0414a911100d201ec1338195049507362918521001600fc09780a50c6e22540f381cd09d236ec11c8d8309622bec8868d070bba204402d89130326061c1268211062d07360f3800b0a4614840fa81cd138202920e6c1e70016148c29081cd03eb17fc40841cd8dda00fc44a81e70662148c05284270c6e07d41108afb00d2444411290a304c2150c66181cc849704a46f84221814a079c23a9087018a0fe414f41f58d020a54888822f00d22fd403d41e78a46148464080a48353006411040ab80922c72052c0a5007e22547f340a581560e1c052803f03523f24322864309822e2480441a9814a27ea055c1e703520294005803f025e02ac2748dbb09ca07d430d81c7111215dc2a2825518a2088432184550d15088659988b283eb08840558dbb047e139427484c303ce06a4052803f112a1984005824b0dee190c45981f5092e23da0fac9a30d3220ec421823b155220140fa8ced1146244446e899312ae25e45cd82e106722d14283831b0fa1092e0f38221001600fc44a8337161e08ee422871f03ea33b4269422d83ca3772110c0ab09ca36ec27481e7014a002c01f812f0442186c0e38889079615146284221894a02ac27284e903ce06a4052800b007e04bc44a8d5d044222cc1a886f70dea18f433d824b1461088622a83df009228c20f4cb2b0981079e052803f015631846dd41a9807e0294080c645201502ae51c80a5801600fc09781010a42148c00880a5015600fc6dd8295072619141a78a4f03da166414283bd04a61a2a0aec049042104be2d3815c815714842918101002202947c480a70156002c718811a814b002c08080a5007e16cc29085230022191400c801709fa225409784c309d236ec423861b052a1a2c22690a71a862c62097c03f0b66191400c8017025e11d406290870c360ff42bb806708ae06a40e540a5807e14842918101002202946dd8295002e0064322800b0796293c153834f0236169c79981ed149a2b7c179828508e621841e4411b869e07a2052c1010a42148c00884750142029408d8a4e825f006401f889502662a7c155834b0616311c1fe41018a46148481d8101070e00fc322807b025e36ec14a8221069e41ba097c101070e01ec28e812f199a07861a781e7054a0b4a097c101070e01ec6bb84a521a600fc3228521112a0d2c11681e710b1040629185210d1a148401f81010b662b545ff857303aa22242528dbb08ea37e469884bf07fa006c0e585211b7611d46fc84bf07fa006c01f812f047619141a78cc2825f37e45014101807e0404258812f0016057428e8dbb112a0ab44d182950c8a242c1a7827b03c2330c66688610442094c3ce821100f61a2c34983c506ed09ee175804904f504be624812e855b0e5c08041e98f3a15920a6ce6f11d104be30c8b1b03d201ea080c00b08da29c423a84a51a6205345018c42807f0ab4080803f063a002c1af812f0e590d7e00582ad020227c418e42ad820200fc00b831d09ce304c66282938c9e402a125c0491d8d040618e8521007e148c008800b18da002c28e831d049600fc290852300220e4c2738e31100e13f41bc82a71c2a04044aa899112ee24ac16c831503220a4c4a08b9314c222da149c34f0c9e1e7465481e1019e12fc2eb8285050e0d8c3d587e508fd040601f8e150a42148c008834f054e002c28e831d0496193c080839309ce38c4403826309fa005c1c383790d3220ec4208845154e2aa4506871f05260b6c1798f51059a074c067800d097e173436c83130d52438c2bf82ad078215741af81bf063624621e0c3d3131d0d7e34c884315460b6c43b88051a4a20ec3cd8aa717e615740df891906be24fa156c9530abe199409a429384960e4c18e803f0a42148c008864f0a3a139c7188699108a1c7c70a89c1069e0a9c27e8099071e0de422d8ca9167e078425f82d50526175c2e68069050a1b6409d828706260ab45a78922855b1a644218aa3100a3494422871f10762aa45538bf30aba092443b82b3169e0ab21afc2490bce18a459d872f0f061cdc3938241008e03f46f4816105ed0ab649480c10bce34a209acb4f123504062a489f7014a390c1df83d10b2500fe01f800b04960e4c1c38379063a382c58b403f84960e1c18e8b630202139c25d824b071e0e1c18e800b026a018c095826710f2125c076803e826b01a465581348473148c29085510026193c45f410180160c74125837907260e1c080823913760a7e705807a8473148c290880704720ab440889131d460072080c00b0a3a0c74125838708320404666803f9c161fec01f884b107e11a41698315066e2b5a080c4e7063a0e1c1af85230a4214742528267139a1b4c08086e9053e424c01d435f8a4614842a486470d1e217446583c113d9092e1af831d078e103412589f3025f1934008812f0982174470a43cb894a0f2a125c40d063a0f1c1258a170016224c4f984e720220d7c3128a3d073222bc5b1ce0b00f128f651e8b0f8d32429a51ec841141a15f476a435f8016103427383c70e59092e18e83c7081a27cc273824b06bd285e04083f716e127ce18e84e7001627c6327872c881b) (ReplayFast.packedGroup 6 0x24144d0898d0a163c144df4211956e3dea0f3c00b005223bc805416380523b7a018c28f106d00a600585210a4600a4368805b0022004c02080310bfa003a018c0290a42148c0b180911022004c36880110fd21e94018851d1e7e002c3cb84fd0bda30340d1cd7916320b6c18a883b1072210c4228759159e29945548af3100a1c7c159847f08fa02dc1d0874f01ae0ce43a58f090421058e01486d10a46148401fc0110026270a014c03f0052002c00785490c9e07b42d5859481b700d43a740298a3a00a401f88071ca2002c28e8163007e201c0658699001613f428e8263007e201c0b180cb0052036c76a81e71072210c422826715e6201438f803907320e8423f80cf03c2349414a826305b6068c6c7874e83cf1a648608b9b11da22e441d88391086099c5328af3100a0e84230847f10b609ea06dc00b007e201c8214029807e00a401f800b0a3a058c12981e70a8615442a7807b069e13f440380cb0d32210c4028d25108a1c7c551883915e62104506883b15522a9c04c826301b600e41268971110e25244ba896f1b1a0b6c5a08d8f0739093601f800b0a3a058c12981e70a8615442a7807b100e032c34c8841141a20e4579884315461a4c1a780db09fa2014692877d1076299404c847f019e0b343ce82d305aa074c6c682850072254c4a7894d12620e7c687828f08f607da06dc6930a3a13f423e89710b06074c16980cf01b629f448f41e784a6058c0f3803f001613f4403851d01961a6442188051a4a211438f8841141a20ec5548aa704c609fc01c828512e2221c1268974850b0e6401c834f0d32210c4028d25108a1c7c41c8af304c611fc06781e1050a0e8414a82db062a363c567874e852b1a6441c8af30132026c03d82c106f222ba142c69910722bcc23f80cf107629945418039108a1c7c4208c1d04c6266416d8315209a363c6f289250136083c3a7893b089e10cc6a3427f8d32210c4028d25108a1c7c41c8af31082283441d8aa9154e214423e8971110e2304126cd8d05b60c545a08d8f1bca06cc05b839d12de18045d1823c83cf00fc005851d02c6094c27e880701961a6442188051a4a211438f883915e620ec36182630dba12b443f88b9129e2524126847f1b1a0e8416d81e684f7026c3a74253807e201c28e800b02c6032c4b0800b09fa098c28e895b100e251c34c883b107221141298aa915e61c7c478888305b60c545a082b31b1e06cc04d88e7037206d44af893304eb16ec11e425390722bcc4ad84fd08f900a632786fb0051058e0b1851d12ee00fc40389550c9e13f40f68dc717ce0e644c88253128227bc45b4253807e15242d788c682c71a6401f85490a3a193c4038163129207b42ca8be712de16bc1294163807e20e457985490c9e13f423e83991bf902864988b751db100fe00580a10c8a00fc007878f0dfa169413f8275156616641e18b24807f058c01f8fe682c7404c050403f934614744b98b19001613f4050866112c6098c41d883910862994579880508fa11fc7358d25007e135c79385370a72101c215845302c6273a01fc0a1134a0d2c01f871684cf20e4579847d1ca1094e4bb8d33126909364aa894904971c2423e423992ce251c4af8d3312650286050824b04722682125c00b001e194c2cf8541175908e6110800b0142025c007851d131a25cc4a8890511a2225c11c893d209a044c4934239851e0c540df82d70d723c4c4d283370df23afa110c00b12c502864d180a1134107d615181f4842335cc387820b829214da050c51d12e6082c050800b12c613f434c883b1072210c5328af3100a2a0c23e8e6b1a4a13f4579847f04c6265c4a882db062a0e8482687591bca02dc3a7420b801613f428e86991086201469288450e3e20e45798841183a20ec5328a990142098c4b18973132e386423e847f05b60e8410588d1112e30044d2853710b612143108e36841714744b988d1112e002c4b182f504c61b7425686c303cd07d634a8ad5183e0b4a0f3caa90ed21d9c038885b02d2135468841e3832a1a6442188051a4a20e45798841141a20ec5548a65154e258c44b88d112e626344cb8951039b2d0470c82db062a0ccc6f2419593420bd434c8843100a349441d8a65154e1b744b18897131a082c097ce19014b3b6c6878ba48143268c05086530016147405281ed17cd029627e86991086201469289630d32211438f883915e620ec5548a6504c6225c4688973131a25445a08e1908fa0b6c18a81b90382343c59d870f1b1e37944df80b70735028605280a11345029629185210b4216441da82ab171d028600584fd0a3a1a6441c8af310762aa432980a112c625cc4c6847d0732029449e811b8b5e078a052c2db037e101422e84e0814313f428e869910722bcc1a586530a4614840508591076a282c13c8599073211f44b940a18ca60d2c3798707001641ac1bc80a10b5e323c34a80170032162c7a840a18d260aac154807b07561ec42cd84b707da09e4750830c807f27a42598a1a801700fc052863701423f8c052800b007e04bc050811b039a065444a86371b7613a457d81e71b22447a0f3c45507ee31c20e6c0a51396046c050803f0c6e32f444a8913205602940508195807e3184818411b814200fc34180a48143029401f811b014236ec2588d068237079c01f88951375028605289c10a46)))) (q (q (ReplayFast.packedGroup 6 0x294080802918f23cbc32c80cb0262130459580eb14fd032e5828a2d14a9029600580a5049a04bc06586470a9207d41fb8da10bc209bc1d7859a83eb02941268029001604bc065810100ed064e5328aa919be117a097c24d014a00a409781930c9a366c3788707039b0fdc326800b142e272c260867902522bec6014195815e324a0c9c02902020294097824d02ba31fc76783511afd057637b8f030de904be052815d025e150c3008cbe825f00a4052824d02ba193437b8bd5001608440b78193025e25244ba868512e104be0f3802917aa1b0c36e84ad025e1a6441d8a651506211438f883915e621045068aa9154e210c014864d0dee0cdc2148bd5095a06540fa8909039a263a0fac4290c9a1bdc19b869910762994422871f15061e6c55484ad05b6386418a8b411b1e445c78482b51bca0a2c05b8da5137e066c3b0812105ed06565418901133207d44c5412f8d3220ec5328a83154e23b44a9812f1299064e4a38699108a1c7c19b82390326065488b81b305d60a1c0248216842302940ae864d00520fdc37885491c590656706891c82bb05740528029020201dc4b8824d02de2524005895b17aa1a144ba415d814a00a4126810102ba002c03b854302de08f40d981930c0215bc1c883790cfe30820c9cec1128d0576052824d04fe1894014810100ee2f5434c883b108220e44228a65183a2bcc38f815d03ce2a0c0c98337032a0d4471c8c0d01220ca412981f59a1e0b6c6c78e190e32445a0c9c0a500522f5408080770d3220ec532815d1506079c554824d04fe18940b786f505360a541dd819303ea382c6604193820200a400580110026064c1088b70852b1a644208a0d15620a5214dc0290dea040403b894f0122262c14d829f03eb15442e881f518263c7c4f4429f97aa2664660894f12021aa41b2904d05d6249214dc9010512130c22f89171681057600580a500522f5408080770d32211438f8843154621045068c1d10761e6c554824d04fe18940b789650f2e25844af83510afe36040e9857d073205747ba82d30596033c06f82d509562474602890e82bb1bd40058bd512ca251c478888305120fe42a782c7098627a436584c10bbe0b4411f811d0432061c42a82d50472057418a891d05ee0f9418d8e8d173509fe014810100ee05bc5ea800b0dee31fc7678351077600445b8827f0326084203bcc830c8e15241a88076852b0a246d988ae84ff150c5be419984422d7406c834d033209fa126c0a5020200a412683491b360c0c2f6424d814a0404014824c8443193411086f0833304c47f6819900f2174c505424d86920a8c6cd8ca71f2e17b44f483f1026212f20ccc199143908861fb89c921aa1b2c11585dc83472cdc37b40a5814a3f9c00580a5020200a44fd83490dea1c1c32185ed02870a6c098801b039d02964d18101005202944d08f2f142a2842052c0a512e505060a08bb6814b002c0a180a5132e00a4080816f052a10a41108951120a1a6441d8a651506211438f8841141a2aa455381e716820b6c18a81a31c32363c0d9824d057e0de483584d50a6233fa126c66107ca093214ac6610cb2284437b40a58016050c0808661005227ec31286991082307471c865908860a8c17a86c30dba12b44b182850d3220ec5328e19112e2a9c052898c850b1a5426081331491094e1d08252829338e4541866d0cd6052438c427f869a1bda0a1c0291866050c4d0419586a23b3c7b28ff08287268c16d8143032a00a4619800b0d3a20ec4208839108a29945548c1d15e61c7c4b1889711a224144b98951168238648268d8f124e09fc49e8d3b063206d419c8da51c6e10d47e3427f82ce079413d8f57145909ee0f28f7c82870b6c005819502021a7441d883915522bcc0a1903b12a2258c1338973131a241444b88b7209a24f449381e51ead099e01c8035090223020a1c00b032a00a432886f7066e25444b1869d108a1c7c15a842910762aa4532889711a226345a081430372363c7848f81222d094e283847c83cf00e401a8e5511810656014800b020227ec1a482a30ca217b409883110296069c632881b019e037c16a89a314b21a820b1c65120750406005810102c6003a080c1e7032a2554014810112ee002c4b3807f0106402c1a7864f11fe2fbc5b8825306e2295406780e312560c544508b30832b079c0ca42538106154c0f0807a83cf00a414981e683eb173471541e78052079c0b186991082210c5068aa3132e402c312800b0afa0e6452a80cf0acd079e0808972832b201c4d14101805204040148293005206540b18083201626d479c41e3940207240344195805206543228a12832b058c014819502de078c0f3807f0106193c2a18601195e428c7a28e3f113d079e005847902c6065406581e3005205bc34c883b155225446aa81e7010600a415f83790fae327461041e380520a4c0b1800b08f2079c0ca80cb095a265c23c86991082283441c8af3148239ac41d8a6515062a9c131824d03c5065640389a300523c6c13e8625100e06544d0869910722bcc73588450e3e210460e834b100e0bd423c826300fe020c36e8e390a16141c03887a1054612241a18311062632a443e41958d3220e45798195069611fc06781f4832b079c40381630016098c25686991076210441c8aa714ca28345798a831cd606544cb8a41049b) (q (ReplayFast.packedGroup 6 0x4c00a86bb0fde00ec370801d0dba0a5c8598f91108a1c7c42188050c4a010402d82a31b8e02440298627005217ec40482d505d635bc0c8836100c214f201dc2970652218c54c803a86531b74582805b216626dc3734297802a004c00884fd0a120ca201fc4c51ad500ee00e869916b900761b2801d007e024200ec297002600540088041007600741af81c2803b00741afc365001623ec00980150022128c42784c5095235bc1af8f3f09fe2e3200ec015002600442db88290b8620942bc836500160d7c0fa8297003a3bd442686f914321bd43578659066e0b541c88397164e13c464c8313051e0d6c6b087a8872f004c0088015052e007436986d70bc60c4c4754391808200ec43583d70c0e214a1b2c0110026005414b839106ca02421c8c5ab09ed0d961af8f4b03ea15e400a801300221ad435d86bd109a1fbc81d87fb001e139c6558f16807f005401f435f893a004c80042978022004c00a829713a607d41af8af920750d7e0088013002a0a5c7a5835f0d6a21343ad86bb11f50d7e1af8f4a852f00540098011109e0d947a5829706bf1bfc7c84297852e2b0479f429780260054008884f06ca3d2c14b8d6f160a016c020835f0b4a2dcc3498a8d05a614241a98b8d098637421afcf4b00260054008884f001e23ec2898b8d001e23ec00980150022213c26184cf06be21321b2c2971ade0b6400a80130022002c37e85ef11f61fec43a8315109a299c261835f941e40ea14bc2ef1f460054009801110120a8c14b43338c162d7a198c3e3095d018e031822b19cd0ca62438f3e863b25ac26b89b28633122c0bf8b34862f140c5c6430d93ee2602174c00902b6153c210836d13f201a216ec8f900162452165c06309f10b1e4d98503130d0b061bd87e2857f22ac07f42b59d32294418542ad89322ae2137cea104de0c2a14fc9531596253a14dc6bb1301089e1548226852b390c2738e02850b179c511427f83ca28fa137c2ab0e4509360d982b884771e4c598896a831b132c0c6423986ce0e8a11ac831130e13144b442218b5a1ab210bc5490b5a163a108c17f03eb14a4005852c83d3109427a41cf8016014a0d7c1af08c1073634c89ae835f20c4262898683470e4c46f417982f2033c4ac8315125e003c4b58c8515521ea45aa82d9032226b46c98363066e0a3c16881e51289060e2a189a682f3256418a892f05b206447b48959062a05e4686896a82f324bc4508c8482df221423141638d262cf2080c00b129502a637486eb0305029624684910a4a149c054803d160a193c461409389ce140c4a540779d7a3d1202ec28705d100a600a8af68017002c01481010126003c02e8647014a34e403b800b075e003a052c0930052002c007805d035e0294080854900ee0fdc65c8d630cb5017601480930016003c0d780a5012e058c2cf854100ba1a5425c84c1186e002c049800f014a058c2cf805d0a8200a425c84c10cf216fc0928e9d00d1058e0b1802915de05bc37580a501261bf40b1800b012e003c0148a9b159202040bc81a30aa62ef40e741a38b560eac2a5858f19e105e67ba8f61075633c20b7c16300523f8a0b1c1630126002c007810100522af481d416382c60294049800b001e040401486fd0dd616ac6e4822d15362b2461341638126002c00781010052058c37b40a58052024c37c86f506a2002c049800f0052286432386f9157a040481d409382f202940e6809307ee05ba049c1cd02f2024c052810100522d7403b835118f218940758a550732266c4aa800b12ce07d41d4892b1eea1ff416681d305aa0c5405e82dd0b0106667a387fc82f3024c0808029033205e40e681a310d905e60cc8093014a040400581cd10da19341fb8a911b36188c515812b02660c140bc884a839b024c4d141998126040401481991345032e09881ce8127029401480cb03d2325c63c8093075a29541398c24825f183c345409383d200a405280cb192e31e4097872d039a0cdc0498a5501c608ec34c4093992e31e439681cd0126020421f8720812702041dc809307d231ca0f4c12f019600a41a489fb0dea190c38341a38c9a10f4396417995f6275a097c0cb014a00a40978179192e1bc40d183f70a8638b20d1c029014a032c09781791c0e020408081a3163e3cb41f483f32225068e05283ad019505e64fd82a308860a12097c0cb014a00a409783f7044205be1d68c72825f002c06580a50052020409781790e4210fc0b741798052032c052800b13f6111c0b7cbdf14a904be06580a502023a241dc865114aa3cb41648f768197029408080290286032c097835102b904be01480a50202050c1a8802902020294065812f02f205bc0a18c790dea07a40d185430ade1a541c48f748347029463c8625005205e40808143001603ac52a83990d3220ec420884314ca2aa45068aa303460ea40fa8f75059a0b4c17981d303e2161411a898a83eb03846cf41e98b9238aa0d1c57d12c105e6014810100ee032e05280290202050c0758a55073205e463c81a303ea18940658a5d1da9068e01480a50202050c0bc81f5034505e60be817903d229520fac029020202940a18c791e5e19647ac8f4714aa31945f78f5a828700445e6412fa1aa1824115832b09be275c0978c7b090d032e05281010052002c5c4812f0196050c5e6412f869a3fa400a84868197) (ReplayFast.packedGroup 6 0xd940568059001618042f18323162212f635a831d0d910e9e7f68f49145502b6651812b0c0a02b202cc601097a328c09586050a8626bc02c8969015b36ec25f83f905562b9a02cc4fd025616fc15185cf15221efc16d8979098605645c38059019e0de405683a68b9f04ac1518405002230fc1a3815b0622173c09245bf9fda08cc7a485e108823aca25ecca3025616fc7f683c502b612f42e6c3f71d6516fe651812b14f20aac3028601078e16fc03c800902b22f1a2dfc3c707ee13040a8813300d20f9c03c42ab85520aaa126c6d90aee0c4c126459588f213fc2ca8fb08b331a4c16781ab1d69165e4d586b7185e165600589828b2330244a9458b894e1ac22c2c4f30656279c59086d289e71b5c2788c988943357c1c986cb1a6e2a3a06ec0dd1e69106e2d58d9d15761be4279407b85de12846ad89b9077216140c0807b0d26106a2c2c6570b0901ee25089b90772356c0c0841b144e0a94153807a8b0b3d6c2458c648acf060462945658b56041c14b456389462f722afc18f0a7914b6251822086330e6c2cc429786322aea110c2ed1db9050e0f2859880c3055c2b1403b80c2002c7f98097094601840058fa11fe600ec04b846d1c860de47c480af0256050c55c898d127a06fc2ae82d71ad9050e1ca8a8f1d6101864c0829b0aa61be4296806103e2050c11040618352154c14d8297124e0b6437c852d127a01844c681bf007e30b42518962852f0a6c2a986f91b2e14b2064c34d0021018637c859f0a823ea46a982a301920d2403082968aa7338c4d2452d853606a405c86f9014d14a67458b210c2e39ea053c2a306921acc37984491e46196467b827d09120c4419680a7026d0a6e14d89a68a470b645d045218c9a193c008417982f225aa28ec3371d89144e4a589471a7e246a285c5490056191c5e9818103ea43943fc44f78daa313426f43cd817a29a205cc5bd0171039645b8aaf1c1d02e637f80b90bf603946e88bc31fb61bfc07280b91ba217ec4d3800b03510f0e19e894a841302b403c40e58dfe1ab417680b90412039213bc01103ea191451242098c2617ec308815113d2002450181a881cb02e42fd82090dfe184c59089e90986178c68c829b128a265451787ae807b039401e41a992a21afc4c040b983521bfc36986d502b61ab4355827700d2095c34884a30786137c00580b91c52165a0d4c6ff0da61b540ad86ab04ee01a475082570d221a2465d84a3172e0f0c26f800b017235d41cd864113fa2ff40d442778dfe056c03384ef083a09dc1f6832e84131bfc2d8860b079a1ab436986d502b6095c0348421083a2d2c1048276852f0a5c36943cd8c1616c437f86910d561b4c36a867302b601a41e6825b16950c6624e85ab07622714224831889e712746ce83b10e061ba47ac849283ab16cc0ea41e98dae07a436a44e993c2270441e801089cb06040fa44df8da6350436a44d38a8e072a267c10505a512de37a86f31e46121e22481f4890b150c2fc8d3c89032bfc20981ad05570aac03c447b888a05fc008446985d63d72232c4a314c5115e2a1856f0ae23f744378447960e110c2ed443f8c7218ec00844338e5e36e475d442785ae021220cc62921f219aa206c5db0886177a202c3451dfd05e62628988819b1034176845b080a003c0668c2b02f110166378d090809103677d896a880b116c202800f0226103208bc4a90092170c08b8c87003229b404083bb038510364c484c51d51101622d8c2b1f2613144c480cd02f10fce4e38f2887db08a404b84f3036e1be42618d0902263e4c1f686bb12b90fb668486bb07a50fa620b8bf087c702f40c88b1508c90f5e5538a651fa90f4e5c6892087a3149c00843cb8bf626021e4c4e9001d03160628078878f0a245028078878b08cc89041c5872607121e0c3ab070e0f5218cc491063212321decb2f16690ed632483af8c96004203dcf5b0b3601ec039407d8762125203dc181101901e603c807d00f60042092c125097d0e760f285a9072d0e6e320863f00210e5e2a48e7886cb1ad44d843518372000c1aa82b1028a376a116c34f06a208b400841758092356c0718baf02ea29b21afc5bb15490ca62a186010da615bc14bc4211601050e176893c82230d4400840919cc224da029c0530dcd016e14782e303ed014e35d8627130501062a286948077139c066402989320ec42d58be50027340c0e1401186ca00745ae803b104a0b94029883914be004414b83288023004c00a80110052024481d805b008218946e34053803a1a745ae4029802a004c0088b0500b60d7c7a58053002a0044009801d16ba00ec41282e506be3d2c350883914be15e4582805b20761ad435d86bd109a1fbc3fd82a3072e3cfc1698eb502862d6427e86e70c4a189c01485fb223240b41f884b705e63a841878111021e08ac85d4397802600540088479072e213c01d8825003a2d741af8f4b05ca1a844208a0d21fe1af43fd82a30d761fbc35a884d1072297c81d8843100a20ec53287e90f4a2c1402d81f50a121b9c313802905a617ec65686d90986082c7834397802a0044009835f1e961af43fd86bb0fde1ad4426903b195607d486a43918c02150c70e403b80760d967a5835f801623ec00a8013002217b435f87fa80c32a3c30b8601065a3232029c337067a28a43fd403b803a2d7434c903b0022))) (q (ReplayFast.packedGroup 6 0xebe7f68b95168604c41d744e594760ae2078c4ff01e205ca03ac0670c2a01d2269cd2b012e01da250c62b0e7d124649080bd12b905c60b880768193190c06486f488b3426c4c0441f82f6291a1e8c52507a10b265b480e90592152c2cd41438b52050a18cc34706310f0601d89a2877b147c28d8010862f0b6449340e19a5601da06ec491091a038406e83bc852b0edc093428986f233aa00cc01902ee005a00cd0c302ee0062079cb3b050a07042b040778cf203cc717891b052a251c14480771296002c01d89590a92085c812894880ef0c5c14a894701e638bc48d84ad00ee0b541768b75079a144a18bc4ad01e638bc48d85ab0d621ab424e86f91a120a544a38289171901de14a894705121cf448d867907821be44ac8077062e252a03bc0f30a8216ac03b803a878319e407985ab065200ea1c6cabf0a1501de094865700ee15c21b2c5ab00f612741d88e3300960d9214fc44109c90a5614f80f3071a252c33c803b0cae128c1fc8294871b19e40798d270df2147214fc38d01e50a7669384a709410a2614e89530172255c264894b01e6169414f894709860a2424c89d51d3e01ec7118a6b03da0e5c6bd428981e60a744a985a50782130c05c89570992252c1448950878318fc079429d8782256414e84c301e604ec26e84cb12ae252c01d8549139a1a54117812687830a7c4a380f30016252c26489570df2349a14ec29f128e107c14e8efb12610a7648d81910cc203cc2d5887f117207c4147804b00522524284829d0782113429e866f100218943f289510a9232221e0c0f30dba128c2d586ab0e060f047ed85491a250a761478191106620d4402871f0a7a223472b831f0539107e079829f128e0e3617788ba853f130c262829f12950da62878c14853f03cc01d8549042e16ac2a482898b7e0eac14483f9192a380424342178b560a5a080c137042d03ce0808947001e252c2628101001e0a7c07988011896144a079c101001e252c685895901e616dc27b86450d550a7e39e80f282030404079873d09460e4c2db804b07be0f6c21c8369026b0e4c20f8459154a15dc03384d2820303cc2dc81010d26049c1c6856f08ca2542080c0f315ce2542079c1011df60a7c0798ee9020103ce08080f3123634bc4a789310b8a0a7a079c94f12620a7c2e2893105c603bc0808953051e0a7c005894b12a213a45ba89490cf213fc2798313026a1eac3bd87930fca07fc15c80f308fd0a7e14f80b90cf10a7e4ac8101129a254c66a89570a3a252c01d84e70cf6252415684991d3e434c1bc8b7507f2157430d880b073228d414f467b929e040401d8e0b09ce116c4a6887f11da22e42518efb1cb2390c4988387018a0a3c5ba80c3193609ac48d83130f56223228ec6bb12b104064a3800f129604044ac851d1236131418b451d820219ec82244f78952127448d8c071291040633c8951129a251c007894b098a02e44a986f910fe23b445c84f70cf6178c4e6891b0a2604ec05e82d903222e3462589d90a0a040428e83810e3114763d5880106c2147429c467f824e2b9a33dc00f196a342c4ac463f8a9225420d4c63f035119e64ab8ffb0016235a339cddf16a119ae0938694864f342c3a686bd0dba3fcc34b832716ae196c4e681570e0a13ca32dc4e71f390c9e2738ff30d2e0de434c883b154e3e742f18129064d19660f2813705a5040628685010202256232bc5490b7d171632b8953051e07c44a6857905ae2dd44f28b3912ae1be44aa85c5185220ec4208aa7183a1df4506855d0cde07fc38e857c8caf002c4a586dd12a6253443f88ed117218a4315865712aa30a44218845100a1c7c32c831306420c8c471828512ae178c33187370db2130c282887a8cb30b941478d5106c6059444046578016191637c88d712ad0da61b489508c830774620463f80163fca0bac2eb093e05d2311c6f90de50afe15f84608c43438c63b40a78016029a052c00b014906be22d81ae816b002c05a461b824e423230cc17b15d1183e0968bc0880b0a8c20242a78c8e2eca09bcf61024f0a9409b4079824e01e2096c12d00f103a607480788187030c03c4133826601e2051c0a300f104de15380788133026403c4019803204da00bc017026d03b600b80ec89270eb424f84928be324c454b895281a718040948c3908ca034c2fc86010e0e13a21c2c4c51091034e300897908ca26bc1c2892d0252261c2fc89ab133a244446e88a3194604ec2f186130e0e173c1738b9f1736210441c8845098e3074579871f187214440b980d30e322f5c33643858c0211944d781290c2603bc4c389790aaa17c44b48699046a20ec41c8843184229945798805080e33cc1c281af02e6026c42d8dd90f7117c623285f90c021c1c2f181291872261c2f886250de60d2435f89568be326ac4d7899d0be21a6416d88391d2e3a942268399094a0e4c2dd83d48be3250c2f882e514ad1816041807f03ea0a4a232c6010252175c2328607046a1864307898711a61812307c6b70c26183a30cc9690d6e2572309c98709fe25e2307c8d32065181e2eb849d0e81181653a89208bff05c44a545fd8e06290a2f6cd050919175e2a185b71c0e354c1c48e1500f1173e0c8892c88cb16dc23245bf9c2a382c03c43658c92070a094c00b0c0201647fd40ad825201e202cc059015a025a02cc00b00b2) (q (ReplayFast.packedGroup 6 0xd961f48909085a23f42db806b00da013c037804d00a2021c44e81f1011a023c233877b105a19c433785e30076189c48a800b06c9119e6d482d50d6110b6046808f037e17945498e930ce107e6361808b011e07e4251853f001608d21f4c1f105ae0c8c2f987ab0ef60534482832305ae17cc3d5877b090a06cc6d4408780de01b40358051009a013c0438654872f0e1c23641fd862617ca0fcc9151a4a17d4284849911e9021e0fc890903fa2444046808b06460b5c043836283f30fa40fc859d11f907e60fe8911085a0e5c0e981f906461df43d682d70be507e60df808d011207e21f4c1b303fa2444046808b06460b5c788836287571a6c5298da883fb07c421681fd11fa180411e83ab10de275c33f41fd85ae07f2043c42d0a92023404487ab0f5a1dec60e808683fb10b423389090aaa15240f8808d011e05343bc877d0ef62aa43d6882d116e17cc3388e3911da0c4c2f1862500c61b642c985d913d20fa2043ce39010e07f2233c0b9121a0b94216808d01121a6c420877d03fa074c1cb442d85ae10b42d5890c885b16840f8869b10821df40a6431da09208220e7c0430325071e2168538819b10fc0c94043838e033477c8042838f170c02140cd8946010c4b584a9019a411a0d2cb2f0acd060e34c883b14ca27d46108e191d7502d61c38b6108e5015e00580b51366060c02b80430e82269c2a181290ade119c2694057816a002c4d889b300ae130c0c9869d1076299466b8f9f0546150c4ef843d1e960d1c09883031fda13f42588fbf077a08444b5897b1f5a29dc5558379015e0e641bb82088307002c0c140b5801602d40c1c1cf0a82168c34240b5838e27a40d284ed0016060c05a81c9049e096c3498545201a0746099830e839f002c0e780430b72073a0c1c1c7151e15da02bc05700160c7202bc00b03a2060c02b81c913d236ec4d984d305b626c2269c00b012e413a0c1c00b03050746021894505be26c20e3c3790986002c273896b038e15040078c211361071e2b580b593d2185c0e3800b00ae074412d900d016a269a25ec5a9039d11de22785010a6d0c7609489a6832726c40c985fd063a265425e847707263ef223bc9b308ee26c225ec9b313620de423bc69910762a2416d83230e3612f42618f86863b26b40c985fd136626c434c883b151218fc38d83790d32211438f8843100a2a8c41c8af310762a9c4d98915114e2384261831d09ae137426d82db0646134c76d872f203a1c9c3a287bd015e011c1c18477000a125c060897b0322332c62a83631bd21c6231fcbf3136117f60c989ad134e26cc2f289950a861ae46048958870b0e946a6838286f714141c241938326256438289b1201a0b6c18a837b12d61a7441d8aa715520acc4d380af18b2265468b8b570cb60de45df437b92b20c544d8869d10762aa415980b706f626544d383918b760ca21bdc95913621a7441d8aa91b162d04553891511c222141bd84c31a29064e4d88391132a269c38285fd122a23842c2896b18421a6441d8a6505b611840c9846f06262f645b54391934e1c147458a4506523a8450f84210b760e422fec4c30bae269a22ec45d0565175e33386d289a717944714031837e0b7c62b872f0e4e00c2092c15b02ae04941fc8208888f030c23944338036154431f41719872025c7fd40e1886605c407080970aa505c6021809502e10d962a183650ae110ce26985b700760eae2a1823d0c020d96437856f088e177a021c0430bae269a0bcc5430b6e17f43008aa4808725144ca8179008616f40a9804b134e40342de8153017226cc19184a305ae06fc1b283790fc215721b2c2a308e60f7c6fc8455056a101411dc3470021010e0bc84a3132a25140df89a70c8a010c40a855d06f234ac03b811588da2c8419582a30456334c604830f0aa2028c2394043928a26540bc89a70c8a26b414782d7037e1e043cc871f03fe22dc02180770b0a0a8c669823b16421b3c1158ca718120c3c19b83470aa2430c72b8115125d08ee251823b06263a8415c838f1dc908ee1518cd31936382c062847082f308ec0078179131225ac4ca899f128a06fc48a88a711c20d944d980b9135a269c16b900d0faa00fc177849312f634243ec8d7907020eac42f881d07ae204c18f877914de27d421943ab851e06fc2f482850e1e1d24392804503fe1de43bb877f14ca2bcc40289f502e6216c06b43658d86171211dc9a70b5608ec6ba83ab0a92162c806423b8b56269c2a48689047622ec34a8d13057a371211dc9a70a920d944a28e2f135a24bc346809700ee0c5411d87ab1a951a3668481791f251a264d987031a4e17162e28cd68d0b3024806468383220b8c07e4681818611c233dc9e3078919164a282d7135a265476b89b28c7f176c2ef844307f5186e67c865c8c2b0c241a383450021171604b8c38821716dc1c98a8702163c02116c22d05da04dc63345bf9c5e24b42d2c61312d208d45c642c1858211f22ccc4a319d1162e155869482a70bbc2c54115894e054c06181148ac30a8c6698c091c160f1c0998405097e36140088be91879124e15180e31a9e3ad42cc82331d66124c7a484410bc1085e0078541042d126624c822909a620c228ec51d082612ec25f8441002114760988a068a2716bc596450b9bf20ad209ac3930b6e128c1ef83db087204d227bc5af1589) (ReplayFast.packedGroup 6 0xd3c08846218a863f742ba46178b66374a30acb5b1245181e0c484c88bfb099c06a82f081b315442ef40cb8546032c00840658bfa019406c83f90a9e38846dd822b20c6097c77545fd80ca006c098807f0546032e1a3814a810304c403f8e990616052c092833480cb04c4032900705560d1c74c406580ca0aac0c0817f119e17dc7104065855602040658181119e38841fe806502620c4430781a702623e24236847502fe06043f6810f05a117de098830b1d320fc47f6812500d117d631589d08be704cc25f42fd92ee3e9427f800b1309060e19082fc809b099c07d4033806601340c14031809a00c2079c04d01e51286019804d09410a16026828487af00cc02683d686a301341a845b98066013475d416f809a00cc0b74141806605020a4c0330291036e02680da8b63013478245ad809a18822cec0331a41077e026803303bd15ae0268d668acf0134731450180662b320ddc04d037513ce026887284d70134019826a89a700cc0268676899300cc026871888df0134019846e836300cc02681b0885f0134019842e896300cc0268822893f01344544499809a3562242c033009a2212233c04d0fed111e0268d72885b00cc0268da487e700cc71b43e9806601346f343d580661c321d5c0330e210bc6019870a85bb00cc02689be852f00cc026873a84cf01340198736844300cc026871483fb00cc026873080e300cc026807083f7013438941e7809a1cca02ac04d00a9054e026872e829b013438740fb809a2cea028c43f170900e6379831102f6121a01bc5c107a900d60a68678806700e446c803311620b9c028403382a600cc45a8037119a20e457980dd04cd00ce01c88d903ce00e446c82e50072236434d8843154600dc4668dad006600d407d40dd8b5e0ec424f80dc82a70bc401cc15315e600e4133415382a622f43a98037119a00d453e8e2f1161054e3a98037119a16ac01980351df6054c45a80fb8d0622c201cc037119a367401c80b9006e233424e85ab1776088414b8f0b0052041a01cc8dd0072235437e83aa80732374330870300161adc4624037806e00cc87188210f0203ec46481fd05ba00e207dc821103e2a8c1f488bd007207ec46d88c1006600d457582a1116222d405e80fa87d31e0401c81fb11b6230401b80331aca2a142d885b905aa23545c888b4877f2ea41e84051806600d40c8805086cb125c6f542f18d3223620fdc1fb007300e401b88d905b631020fdc8db118200dc01982f111920d9447083bf11aa2b1c410878103f608a445a43bf86ca02e446e83ab8d6a23821b2c00b0df2231435b88dc85e3236c460860711a10b7646d8229118107266e981c9164107f60fd88b483f3151c2a2844683470f4c4ae40ad815a08220a6c8d70d7e261a091c6b70afa25fa08bc34d061631ec669812c820b08cc115812d02460fbc034408f81021852046c2d3059a0bac082408b930602e44c2406d809a008472d804680d70134010803313b50136036890d011a013447c81a3001d01360fc81171222053447a806d121a0134474808b011e01ac264853b1002312c77d8d3f11e107e6472806d121a013408988e8822f045c036890d0347013477d88e8822f01b4486808d001e23e447880b9029a23d402688e9011e068c05e88e505e201ac5c088010fca38d408b41a380da2434046800f11f2053447888f5011e131456d8b80829b01b4486804d11d20bb40d1408d809a23a4036890d029a16b4046808b011e068c47a806b0a7a20043f28dc108fa033c1cc83f283470134474806d18de24320a6c04d11d201b4176890c811b01b44868915009a23a42d6822c81130abc07f4087892e068a037c07900d101b616d804d11d20234044808b0d3a43ac421884509fa01ac55188050e3e23d42fa85f306c2130c1898315066e23b4151830b1ae237e447280fd01fe033c05e88f108ea11c41df849480d713fc28482dc80a32ab407e404f872e049a026c1f9121a0b940fc890d009a0534488869b108a1c7c242404d83fa01ac036804f00de01340288087113a07e448689090c4e295c71c414d83e2022c04783651082210c422877d100a1c7c0a6860b0f890d960fc8dd483fb07e448682e50d3607e448682e5122a0d9448483ab122207c442088450efa1c7c0a6860b03fa2d921d5c1f9121a1a64422871f03f2243416f848486cb07e4486836512220b742648ab50be90d9636181f9121a0b94035806d009e0144046808b011e2c6442088450756307438f81bf189e17cc1b083150bee0d0c3d1882683f307e44888365122a1be400582dd01722424046808b011e0fa4312803b0c46286427e842d11e2131441785e30daa137c0338a1f0bba0be4601442d83f224441b2891507d21894311833700761be4046806f00da01ac028804d009e128c52184f30d5e187c18982d517310fa60fc891106ca245437c82dd017224240f88e39105a20cc3bd880507d22bf447282d902990fa60478a43150223c45c088f486cb07e448880b903e21b741b288fd02f303840bc803a86cb01ac036804f00de01340288087113a07e448880b91212189c71c882d0ef607c42aa82d7029907e6361808706ca128c25481f911e2003c4728235174d0d961f48909085a23f42db83650366119c41a871f115a0b54242c3230be5119e484808d011e19c42f18db70075))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc2518efb1832012c29183990386004c79b833706920bfa059c9790c26228c11a896918320e841cf8b5b1002312c3f28bb5035e145405d80b30b59016e01c8029132626744d589a500162eec16a82ef05da24b44a190d9051e016c11a8969079a336202dcbbb1e160b5424e82cb1c1604440e18ee707320ea4245812705a6074c0fb8a210b01013e4d5805b093a013a02dcab915d9013e014899d12f2002c309802b094612a460c823512d224b41d08b5b1002200c62587e5183a06bc28a80bb029100a67178255125a1bf401c804f00520854083841a80530ec437e8e8f1ef200a4374811b0095013e005805b098608d4251804f13ee269202dc92d0016184c12a85cf0dfa26ac01c8539100208b42df877b1286012c09a8993134a43642a4864715ea016a12ac00b1a4e367411a89690c26365c8194039934a16ac12a800b00721a942e180350c0a206c70581ee833f067c0f7425584aa269214ec3491729095601c86a50b7a26ac2d5899d0b8616dc12a86250c5218ac136895706920a8c5ca8cd307bd09b64a182d71326436414782f5062a22dc17f879515520cec3be87a904ce07fc6a58e6684ab170c4a182d70b6e264c86c80390d4a1a8c2de89ab051e16ac4ce88a315da17a412a807705fe0c5445b833b06721e545548c1d0f5219bc1b1818f07e5095614784931036012c0e98ed90ef21ddc3bd8aa7146a20b42ae858118ea19ba01cc03909d2269201cc5ab0b7a170c12a895706920a8c35986f3096e00e422485cb0ba608cc10884ce84ab002c35f802a84531bf454542278ca635941e8858d1d1d0856005823512d22e341148612842710e437b41e980fe0d340a541df8a8a0db42b741b78a660d8a0d1c14f003105e62ee813307ee04e62028010822b1a64421880510822fcc0eb8407070617f43dc41139242252c170831a821713bc59084e71d4204e411340f7872607e460b40c985be0322070cf530d3503260df8a728117084c12a8214810b0bac65940538942351a015c981010a260c07080530116261c37c802b0192161403b865b1bdd0326045898700a61be406486d703d2054436a85e3010a260c0708937051e00ac4be81bf05ae03dc18a8a0300ed0326042898301c224dc14780530116261c37c802b12fa0c4c06485e3037e0b5c07bce910f5620b407b40c980a6022c4c386f909be1b4c2618c4d0d662bf427e81a28117022c3d580e1126e02144c1802b12fa1794045882d189e0a3c06485350d8e0b5c1b140c9810a260c015897d0bca1e2a045c085130600ac4be85e501c23a5449b4085930202e44c380530dfa18dc37986b9069201da03dc6fd05ea0a7c06440538086038449b802b12fa1a5c03d895d007630e4685808b017206fc085897f0c4e279415185e30f22021408a8379071e1574750880b0db2297c5908053066e329a085cd0b21ce00ea080c7031a4d021627e8d0918123b9c2a8898080f701ec156898680f7010c34b808b00560384042897d08b624dc445807b12421244080856512fd04061478627084e27943aa87a9103220ac2f48a7d1a96395c878866f02d20c841f9407b8086038403d82ef0bfe124c4c040859a1225b422d8043010a04042e28986820325fc34b808b01c224dc015897d1116189c6bc84d30a010216021896d1a12116c015897d01c224dc34b85ab1c5e248408982d5034634ac0808491037e08d403b80cf01160a8c085833705a6074c76c80850ef1042e07089371cae1e9c4c085490215044e71789210086116c0708937005625f434b8101019e044c04582e302f20a8c16782cd037e074c19b8ed9152a395a0bcc6bd00ed044e68482350345040668489211a3625b2070c0e102022602085ca5f15e61b9c645847c81c325fc085826d0226248477d895d03e200ac4be888b01c2204c40a8a6f15461e6424f40e18d2e042c04580431df62574089892101c200ac4be80b903e2222c31384d509b213cc76d886303be03ec227852f00a618cc1a0826682173bec11a80e181c23bec4ae40e181c2044c49040e181c2261c0778229036e1be468483d281c302f42308c4b10ae038435a8fd900850386015897d1306179438d402b807600ac07080430df2025401a40ff90de2772070cc350dba03fc114810b01c103fe07f897f02f2167c2a081370b1d05e607f897f0dba02e40708135053a012a07fc6dd017205e434b896d0dba342405c855503e20bb43a0873d124203fc431879100a6342c4ae8337054634b468d40ff92420b640c88c4b0eae1f943c8895d09222e345a380ff09aa33cc394402b854200ac33342ad8d6a010a064c077082a0324378402b8056260214fc3490de6112451b85ef02fe107a015c5430056119415084e913820a7c0d284870dde05fc0bd8a470b6e115a14fc6b315f20ab2015c5430b3e00ac5e941a58de60a7c2ec402b834a00aa333ca4301c1196e18a893712060242156c9c10de20ab437a45c797160aaa21cc08300fe07d214bc2970ee60772156c2ad0c9a04421efc12701d23ad21edc39307b60f7c21c85c717fd0d4e1238140855b3bb41a9410b855a02e409a810b009507262dd84f10391021e2dd8e4b010e072654781c8859714945f1406780ce0b2a322c349188a280a31fc6cb217227322cac6d904c22c821a7c59512e9042e0858134858b049c16282088223) (q (ReplayFast.packedGroup 6 0x3d62a880f4855b0b6c1aa81b916f6378472684e1081e15aa152c2a3181227dc2a6854b0c1e03a479e82d2821f038c1518d5b092a0edc62e8d4f05a6319408782c5025a31f2150ca7d019e01f214fc18902da0d7214ac40707050a4e0bc8980851b1b64571822b16410a1e6c6842e82f318dc37d81790de50a06041823106962b8c2ee85db188e0dd213ec1a312fd09662618b2100662572120c4a5038506c631481b0842b12244fd823107a1042e278810a83d7154400d858b042907a60bd81e88347068c02d8439048207ac042894b05460b4c0bf847b1e6214645b4859b0296152c86141eb83d60af418641eb83d609040d1805b087202144a582a3059a05fc23d8f310ada27dc64a90c3029509060d183490dda0e344c041a383460856042894a82db05a40b6847e83870e5c10a41a39a3a27ea0cdc0c305e505860d18310827f0a0c090c18108920042082d0c305a501be118822b020a00441f583f500dd044e01582db130902c65898460813b0c24188832d00310246151827d0502101418481a305a5021617a80850786262413b883b0d72261c19c833b066e00ac4c28aa9168206cc16d83150566211438f8843100a21045068c1d04b2222c0d4809106c62d34147893704ea25f40dc809d09fa02c204ecc83013a25fa058ce4d0385027649b802b130a222c37b82931e6e1894008857f03a60a5c0ee846908321dbc0898284812302141ac802b130a0b6c18a827710762aa4159813f0d72261c17a81a906720cec5a081b3108a1c7c4208c1d04b2222c04e893701221ce411e8b4907e616841c9866f12fe257431484b0813b09dc41d82f5032224840c2802b130a0b6c18a8aa9056602bc41c8af305d605d4649896d019e066c23f40858056261413b883b15522d040d986b9130e0b6c18a82b3108a1c7c3cd8aa704b20bd4784835d06b634ec49b828b0352021413a897c810b061409f8315111606e4042824105ee058404e81210ec61d943af83ab03f60a141be8558810b02bc44587890f0e1e0c0f382850ab20e041be895d075602c449084a5010909664c182f504b109de0158b19130909b6337866d0492102c0a6419b88f213f44a583150056261416d8d0916321d64283883b108a0964554879b0e3e260c0cd833706720fa437b862504da0d8c29885331df909b64a583390056261416d8315163220ec55482b3015e09644c18843100a29943ac828f051a0d6449b826d02763864089895d05d60124792426d930600ac4c2888b07e6053429f84111d2d066e015898505b60c541598b4103063c241ad8e0d051601c43c4819b013a090417b419b83fa1d9413387430056261444580c1024210b40cd82f684d703744bf425992961ae44c386bd13121bec12c86f30c6e260212cc111066e00ac4c286fb12960b6c18a8b19108a1c7c1ad8287079606ba12acf2f142a04420b8c3490546190c243821102f605c2126c97d00162652123c3310d81085e2a08217026e1a52116c4fd1a1236ec51c42178b4215041c98b8f054a354a0e2c547038908562368471071e031403441d180e23dfa0e1c3f30a7903de25280f6835f0adc50a4179869a0d2c00886430bf6285422085dd05f21b520b8c5890a2e0b4a0b2cc330c7a2a2c0a184450221052633284a1027b0d6c0b283628043008401281fe826b05d4492411f9c92157208dc64f07a1041e22884c718150406038878c81f311d4057824c81cb091c1218b6c8177142c2388473084213e40a88a08805300a42ee40b3846631ec623843280b72a841e8404f80b6013c37b405b8ca2194c7ac80111e8e1ff414a8494809f0444025c3b90592125201cc09d027a047a009c12d0615003e007801302e1003e00989b30072003c01d874d186a0a8c2b0806519a60f246dd843f1c162bec115817880530fdc008400f8a5a250c014892d002626cc007899301ca255c87389a48073004c08080131872004c01c870315c100e6009800f132626ac4a190d91f9e26941518065133a004c014892d08b6003c4c989b3114607cc2b08c091b76153c115813303a2101418980111a962a443d5826b12f100a600982ef0ac5003e009800f15021c0c009800f0e7a24b40148969114a0de410b8235058e0f8a014c00f093a16dc53189a4801f003c2cc802905da004c39e892d12d23ed45c68d2b046a025c4ab40298026003c39e892d136622ec4b48fb5171a08d404b8df300ed003e39e892d00263ed401484a3001d00a60098fb50e7a24b42db8bdd1e160f6c007c00f12d22e342618e250469004e0098039001600ac39e892d0b9e013c4d5802917760b541768f0b128604d411a8969171a34fc05e84fd0fbe3b9c3ae871f054a03e472b8d4b019e0cdc189831505a632444ab402980261cf4014803900b6128c77d804b07b5013e009873d125a002c37e8ee915821692009c039134a004c37e8ac115f218dc3798439030209dc22a8fd904b1004e4d28029133a00e400589ab009e1894314862b01662eec24e82ed1e1609b44ab834905460a744fd88f31a06004c1188ef30752122403c8c4710e20fec2ee40b3807200a4668899d1356013c31586290c4a269402d84a31df6012c1368957054627ec6698d030776004a02dc03919a224b400585a4809f264c014899d1356269401c800b0056013c2f485e700b6184c4bc8cd1125a) (ReplayFast.packedGroup 6 0x2741a48097094602ea006c1230692024415180a70d2a038400680e906de3a7a006c0ed218600341b7810281db0c4474c814b18b6084a070c12301220a8c34a809d06920b34177850b0176275423a86a706de1acc379860f090d029e091807b06920a8c7cd80a705a607846488a47029e186400b40a78246027403d834901220a8c053881b05de142c07089d501d90386791817f13f5029e0d38161192102761a480910df2188c3b680a70b0a089c3288487042231942c44097894e1a02048c0970122051c007407b869208a403d409180760a8c4fb8097003e024437c80e08123024404b801f06920382048c5d7012e068c60485510a9e2bf42118091003e0a8c04e85d30de60382048c5d7054608240a889cd193213d417d8301143e0b4c2ee809103dd068e0d183ed0362070c053c6f90bae029a0e1c097024506c6176809703ca206c09141a3801e025c0a3c6b7003d048e00f80e18d76010a05cc18906820d72011c023004a0ae2053c0b90df2029a042c07712a9017602189b0806708ac091402b9642070a00fc0790536007c4c3827710762aa40158985010a252c16d803312fa180402e87051f3a29141898ea1056210840d98b4880bb01e414d8085129600cc4be801f130e150c02e81d51d41017603c829b010a252c019897d00ba08ac00f89870c02150c13b883b14ca37d42618b2112ba180c22f886f06f216d42b7405d803e261c03c829b0c02150c13b883b155200ac4c282db0bbe176c2218b07169215bc0d982b10626291433a8704806700ac4c2801f130e09dc41d8aa900f20a6c042894b1116057402e870501c206e40a380330b0a2572019c1b90066130c7ce4147805601e4382829b003e261c042894b0c12279c36b802b130a007c4c3827710762aa40ae888b04b10386015898500f21c1400f898704ee20ec5548aa705b60ac45ed855a80bb00ac4c2801f130e09dc41d8aa902ba01e414d8a65010a252c2fd805d0802343c750895d0db2130c590814701c201e40158985092e12946848b9b12410386015898505b603820a3c079053602144a5822b003e261c2fd81b3037e051a0aec2db0e550176330802b130a0b6c00f827710762aa44218805108a1c7c03c898902922a8c41c8af314ca222c2b580fb03ce0154471878d0fa61fd449b805d036224840ae81a306820d5c133817518aa25b20d8c191093e138c0e341a38056261416d827710762aa44218805108a1c7c03c89890292222c07d866102ba068c089836904cd068e03c898904ee20e45798a5f0a1a1b9c21a863104d625b20aec0790536262413b883914be0e740ba897f1a1218ca02ec9370b82198413b88450e3e20ec554802b130a0b6c158829103660644490804902ba01741ad415d832224840c480790536262413b8841141a0cfc1ce817504ce25fc87f896c82930c840c182b30dc639320a3c93702470a641304079803e261c042894b00f20a4c4c14079824625f401589850dba007c13b88450e3e210c4028841141a20ec55482db010a222c3b4876b034625fc03c82850642060c0c782b307ca0d8c0a481470cd215f4233853a80f3068c4bf888b0056261416d801f04ee20ec554812312fa1b7404287690ed626045538edb108620144208c1d03ae01e416e815f031214840ae81699bfe14e407d814706420aca0aec0850896252a0a2c1bf11c603241588145050904f629b855f1bbe03ea091c6dd010a252c00f8987130205e43b4876b130609f400f89870c02150c0158985024624dc09e835f0b762574611856e827b007c4c3860104ee20ec554802b130a0b6c26186d906260ac40d982748247007c4c38277108a1c7c42188051082283460e883b155200ac4c2808512960b6c4458739051e048c36c84c300a60c8407d8451189e06c46a34053851e0f941b1813d031e0fcc029412386263a841b18401031e03ea089c14d1ded03064fd8c38803f1b0c61c81a312fe007c3618123046a130c19181130056261434e883b15520acc057883915e621045068a4112da125c23840798c522f4200fc1230d8a136c26e802b130a044c34e8841183a1b0c61c8ce31116007c31286370a42260c0af84c90cd9007e67186c303d600ac4c281130d3a211438f883915e60c8c61c88d702ba07f400f836315b20cdc134826702d211fc15189fb12da23cc10a8281080a097c19a8cd300f1007e445812309b613740ae801f02a61d140fe84d70646044c01589850d3a20ec55482b310722bcc3618c3911ae06240c882670182098c04d896d07a227ea00fc6c3024608d42618323022600ac4c2869d10762aa415980af003e373c4be41fd8246136c26e84d70d8608d42618323022600ac4c2869d10762aa415980af108a1c7c41c8af314f6222c3a180fb169a064449080c11c8a026c4b6415d8d8630e422588d68247057419181130056261453d869d10762a2438d8249108a1c7c4218805108228343618c3919c61ae435a888b0c4a191c31b852112fe260c0af85eb07ca048c183826703fa03ec3cf8343030505763618c3911ae0d24015898502261a7441d8a890e36178c14086c31872338c138896d07a20572138cce300562614089869d10762a2438d832314f6092455482b31086201441c8af30d8630e40ae86f309fa1c1c29b847d0cc2102c13842818d8630e4671828111ad))) (q (ReplayFast.packedGroup 6 0x30401a4051801a007c35b869d135d00de0048035187227ec00480350052150c2ed82310bb230e422083d103ea2c1c1a685750ade00dc2da886e8053002461c80290bf2014401a4029801200d461c802900a30d2401bc00d205d00a60068009003e1adc2f189af006a30e4151834913f600dc05488f300f21a641758839059a2bcc0678028806f00345d589ae805305cc4bc4015801200d414e8c388013002c7fd8009002a0aac09982330aa200a42f085cd15a500a6006800b1ff60024098843f00521ad40c940298012002c7fd801502660aac098812b00e600a402c805080530024039800b1ff604c421f8037002a04cc2a882ab025612b401480510bc6172425c8f4908920ebc7c5861a80a315448848eb700d200445848cf8806f00348134015801a002c7fd8009026204ac1fc8015006e12e4066854f221a087201bc00d001600547fd8009025612cc1178afb03250056256800b1ff60024059802907f2153c00d813102561ad403983c7045e178c57d8597006e20ec4208aa7141a15641bc837719d60e6400a8acb046213ec4ce4037801a0732014c9930d6a0932004c00b1ff60a8c0068051001600a401b86b507f212fc53c84fd0a9e3fec188830b04620ba400483bd06ee17640c9897b0732189431a8c19133d01460058029006e1ad402e83f9097e130c53c854f1ff604fc0c085e1117e08c44b5801505123082014c00b1ff60aac03f802906160c3c1e2822b0a3a020402b8050810306040be84c120a2082202bc00d00163fec1558029061e08ac1e2851d1b76130c18584810d6a017402b819312d626543308699184220ec421838114ca2a244028461064a02bc104817d002210a41fb82c319e900a60058ffb00fe02c40058ffb055600a41e387bf080a00440c0817f010100a600580290d6a3fec03f80c306260aac04e8009015a08ac05785dd04120fdc7c681388187002c01486b501770b6c02e402980fe002c7fd82ab080a02c405d820902ae0ad443882f9068e00a205dc00b1ff601fc0588405007a004402887be816328ac2e68fec80ff002c7fd82ab00fe0fdc2e885d50b920c447f0823a815b002c6f2805c80ff13040058ffb055601fc1d385f31b7604fc578407f9d320a0c09084c0806f0fe401b84be80e7002c7fd8073006e04ca039c00d096a002c7fd8131025626cc4d782a90466154451580d9087e109400489ab00d2091412e90e103a601cc5a18f711339014601b800b1ff6014409984b514550146006800b1ff600dc15584c3135e01440ad815908260f140568011152241247da906680a3002c7fd80510466154433d4051801a002c7fd80370556130c4d7805107ee130427e8b9b125a0c74061807e80a3002c09c8ffa806f002c7fd8037016612cc028800d001626bc34c883915e625e47da847d07320f3c4574037801a01444bc83f90a9e002c7fd89af14f213f401b818105460c2c17483770732092a01bca790a9e006c24388bf006e07d2028c00b1ff6014453c8405077901461fc854f00163fec09581310166014405840b3826204ac1fc854f00b2241c857806907ce0042058c00d1356002c1fc854f1ff626cc4d789930d3220ec4208aa7141a02c445783790842156403485e320c502c61cc83b71596267201bca790a9e002c01b8e6d0252336a03fc00d12d226bc05780b080cb0b6c6f24037801a30e47fd89b31f8219844d788a3010610a431c843d07ee02cc3df8037132613044bc84c3128613f434c883b1072210c5538af3100a11fc29b80cf00ca2d9c4de88bf0276178c4b48b6d0ce606f40894065801a26bc349854f041202bc064403793663f040068ffb1872019421f80a900220fdc51580bb0f7e02cc4bc89af087a264c1518fb500fe1a641cc883b107211545538af3196e11fc06780d1137a22fc2f18b03006d03460068c391ff60a8c25e854f04121c040ac8afb0d0d02ee0958d1f026502ce1de8a911942153c099407f801a26bc4bc8fb504950196006839d133a0a8c4d7807f068e0194098830306163fb474c84fd02fe0ef42fb812512f2388457d80690842107401b8aab08fa0b543f382d11a6a28340e985d90c4a161a01bc00d097a0e64457803707b2082408684aa815308c41a28cc280f300344d78661125a0b9c4bc88a3001601e42e786130d3a2e6c41c8843108a132c2638af3100a1c7c28a847f18aa00bc29e80d1073202a44ce839f0226114c5a687cf04ce0bc40ed821b0e6902a631e8142814f12941ed4097936624bc24d82a31aba2f2c0718c09088a0dcc04b80c30412390c096852a812f0a8c0d58eb305a5024634e805c80f702bc0638a8f0db211ac0fc8430809f016c0274077916e24f2021c73907e50036006807700ce003403b86bd0085019e00586bf00f100ee0058078803b02a42904019831e181a00bc2ab179e162a007c3fb160e105c23a400d8122003400580430076158427386b5001d00360068efb01210036091834901220a8c006801700321be4311876d1642161422481e90656088c00e4019802e00340918067013a0d2415184891406054400c82d304f207bc4fb8236802f0034091807b06920244151810b00ce025c7cd809d140618640a88016813b056c19a409798f615441198a32801b048c1a4809d001a025c63d8fed029e21c405940978122048c151800d19a6) (q (ReplayFast.packedGroup 6 0x6920e5cdf916c209ba0e3c54f07de1762069c0d3003e066e0cd811d087d022e175808a838b439c1e041c38b0a05e431f8eb082f705ec23841a38346015c36b41a38c221b620bec1a3039d05ee0be817b08d906f627f850312f506ee5f98994819303242448349192209e465241b18596088c58683d11ef23eba0d7c575036613920d3c50505b9055e30e8069164211c40ab86d88237149c1e882cb092e42dc08d90930055068e35d81a2834b138c0fd87f28347043436e80570dae0c4c19382db17f23e1a0cdc12103322ec4094419981b2153c2ec41958a8230420c9c2310c9e176a062c5490c9203120b3c5d901a601a20b0c00b078104be262847f08c2033c0ca412385e20a12062c0ed0bb1029e090801e810f0f0405380090392373c04383930b7615cc0d980af14e5029e16d83c0810f021c05380c505b60b6400d40c5801207240e28dcf0a8a031454786d9062616ec1c98577036602bc27283c0814f16ec10b8049014d021e043800882233a8418540cb825204aa006c127001a4342030c6d900c211d2061c04b02c100f62a085a3030209ec0f281670ade19441b58a2d0222049c01e82d28153048c09486d90a8a0e2c75040a38b6a06040518121025215140ef856f0186108405440a38b6a04ac05181250216077c1fe889900d210dc14c812e80830a8c6048fa90082104c06580e1075a09ca0c5ce8b0daa042c75041818a8e30c20bfc12502fd05c637d825502e22faa020c041025105fe085806881d702f416c8bb90aae118a070c10301c2004203ec0eb00f905f60549083003d05ee6bb87d71c7a04aa0bcc4a51539052e0a58439025501360c78189009905de1cf837f0581012e088865100b6012a0b2c4ff01e211fc0178b0b170233cc0c4815882c3016c74486f717da0664008415988560e943e187c70f961d4406b809f080612ba09cc4c7027104f631586290942099c3dd82950ab217a4331813c829f0e8c3e187c707aa1ed41104147859602c424b81f3161a3a8401586090519050e01d82cb0162125c088802b0dee18241e890b7044a04b42a785da827f1bec1df8254827715bc2ba85bb10dd04e626584c881a3142406840f5862e1832039c0f500e504de37d8164826712b427a4131895a0ffa096c4ad07f5007e25f801e825712ec00f41298266007a092c4ed003d048e259801e824304ac00f411d8262007a086c4e7003d042e275801e8207147c00f40ed87ee007a070c51b003d03661fc801e81a70fc400f40d18c4e1402010c021037500060008350804b009413640cd8be20212064c2a30c89030e2da81e281830d9c1c24027804e16e2059c0270b3901be119806e816313bc73e40ad85b60162045c0490b5e022a054c4b9003d028e260801e8117079409b8513011633f463340838d2615340f6854b010502762a2854701d10236071820e810703a4169400d801a066a040c00d05f901fe00690fa80f300348074071801a0bca02cc00d1281015e0068704806f00344d44035801a25da014c00d12cd006e006892a802b00344cd400f801a2642005c0090bf62d9437d8a0f0bf605e431b800b02b60cbc12b8251035e339c2a78b291b790026004855300163e82004c00d0012007c61c80350d6e26bc00786250a42191c1a6899d054600a4004801f0d6e30e401a800f0a420d3400a8993006e0a8c0bb830b0712002400f86b7187200d400785210c8e0d3400b80151326034c2ba8009003e1adc61c8035001e1484323834d002e00544c980d3006e006c12d81cb0ade014610190da806f002400f86b71872003c32380350a420d3400b80151326034c32780371fda014415582d3059a07bc10382010ae1014600480351872003c290834d006e3fb401e4037801200d41558c39001e14840bb812d001230e4007864d006a007c35b86470a420d3400b80151326034c32f8b071d7215d200bc5510a9e04b400b40138556004a00ac01500ae0164004801f0d6e30e40078647133a00d4290834d006e00340048c39003e1adc189800f0c8e26744d786370b2e14840af862511461afc61a80df01d624b44bc8051102e20ec4208839108a2a9c5068af30e3e29041f2826700e207443ba8ee11aa207740c5828516f501660068009003e1adc61c800f0c8e26744d780350c4a0b5440d81d314b615fa02bc009003e1adc61c800f0c8e267401a8521069a0c2c0bb8037801a18944d78029859a0b4c16a9128802b00241518034801f0034004801f0d6e26bc34c800d10762aa402b8009187200d4014800f0a9e176c11883d10bb211040fa8371003e1adc01b8993135e069400a899d0b260a8c61f83130e0e0b6c2d490d90561005602b8029001230e401a800f0a9e176c11883d1034a007c35b85d9088207d41a68211002a15e400682a305a60234383807903dd003e006800f00ae13f4004801f0d6e00544d7803518720aac77983d112f21a6441c8af308fe033c10483490569003e006805709fa002400f86b7005200544d7803518720474039854f0146016429283d1046217741f0800f046a1a643d984ae80b30034004801f0d6e26bc01a8015005201cc2a7805712f2016427e8b7e80e7176c03785d880b3015c0bd81f5002a002401a82ab019e015c0148c390106110421d82a70bba0c14379800d059a0b4c0f78569040a1a2c38340578012) (ReplayFast.packedGroup 6 0x5f43058005072603dc30b8061098607248068d2b01262e6c48d4005800205f4305800505b614a41c98c170b6603dc30b86930a8a151c34e883b155203e459081c90d9e093c03880ff061e327c86182ce800b085c000c0010066004c03380848003004c019803b00020262001c3d505e2014c0844001806600ec35f80330076004c16d80170352002c34d883b154e2b74422871f10862014551883915e621045068c1d0f6e2aa436e845b129e254c76d802b1292001427f808f0a220304001800703721ed46c08e1b0ab601b402f80010b5a37a433481408057382c24b802b02860ea432785ec800b116c3618949012213fc0b9808f0a22001404f809b022a0a146f285e30bce1f2418986d903f6130c1234091929213fc0178173011e0242015c03b0162125c16580a1025a00ac304811b216e123c073801081430b2c01d80b1025a125c2a88695035a02945bb85e0802f004c019803b002e026635f894c802f00cc00b82db0026013c01d869d1076210441c8aa90efa2bcc04c86bf0c8e00ec4a4802f073227dc28c816303a6028204cc00b0076254c4ba88b7005e24fc1cc81e50a31022606e893c802f06a4009c0330026005a02fc04d0a7e14f4265814d034d004e058849705963a84586805f0b0a051c0f986e90a4212341d4801280bf02c475082cb092e3a1c01d8157026206c415583870752171a024c2a30185005e019801700920b5416c881b05460d2434a801b035612941e08ca70055012600b808100663a1c01b803515a20bd401d86dd038a00541e080490f521f8c3ff881908fe144406782a30692181470582d3059a074c0f782eb0afe006c31581910a2a031c29c404980663a1c00b8035038a0f040078015010200dc568803b154e2aa415183491c16334c65380991642090400d804906aa06e408f40498322116c76d8049073e00bc60c87e70fd61f943158a0d0e3e20042c1805f031a37fc42f814d1e31012617883d5009220043f28bb508fe145406784a113d501263dc8295031a37fc079401780663a1c16d869d107621044218845154e2aa460e88050e3e005c024888712de25d476d897321ce25c415183491c16329c5908241123e064429e8169089e1dbc3e0805f11c62db42ac85f5037208e4320405f8bc6017a024c03305b6005c34e88450e3e210c402883915e62104506883b15520bd401d86dd02e6033c0248a4b017602244c5898d0a220a8c1a482d30c0a382c16681d303de15fc175862b1246185415d8515018f04e40e88360811300cc05d82db0d3a20ec5548a4b0092005c01d883915e605cc067847d08b6031c151834905a6181470582cd03a607bc0f882eb0112205c060c69d10722bcc23e839f108a1c7c421880510762a9c09e816d03122b92044c69d108a1c7c4218805154620e4579883b154e24940478edb032214540838c5509920304036836301121382063c03301760b6c34e883b1552292c01d8049002e20e45798173019e11f44218805154e116c4cb839f05460d2434a82d3059a074c0d588170c4a04f44fd85150872249c17581ee817700cc01d82db0d3a20e45798173019e20ec873898d05460d2432c82cd00e224f42528d6080930b6c34e883915e600cc01d801708fa0e640b980cf1086201441d8aa91d0e226c4c7815d1342161487389990a2204ac49484a5038618fc6b08bc909862c84367893f03662c2c29b822b009206142268595023208341ee4017806600ec27e84ff05460d244fd869512e6005c29040b586420a12048c511073e048c08a408f831e132c58540338066023c4ca80bb12b20c54048883b15520acc05780b5092e11c435f810c816b02ec4ac8315012220ec55482b3015e01740ae88450e3e210c40281cf0cc240340f8897b0d7e363c18a88a708b61b0c0868471094a24bc0c88e0d0636069414883390a0e0402047c033011e02ae35e8084812f05d400d408f8d76023c24b82db006604340bd8471015e0c9c2fd86d906263792047c6bb05b61a74422871f1086201441c8af310762aa4019845b0d8604340d4808f14960c9c35e85fb1292253436c847f0292057418980cf034a29ec159818503222dd405780ab1235023e35e90b480671b0c0d1805d039e00cc0588497012e3a8407780c70296130c59084f1173602d427e82ab134e08ac0ef808f087d052e0d1805d006602c47508e470db20de42f181ba818f075c0ed4033834602ec4ca8091108a1c7c421880510722bcc41d8aa9039e1984453805d12f6031c0de89a70b0a17ec873899f0a220574095892f094a070c5e48d6116421b3c0d98033128904ae4218805032207540c681130a79031e02e88a708b61b0c086812b018e24bc0c882a302960cdc6ab81791995076e24b810d018e076a0d1c1a30d76075a0d1c1a30781077e11580b100c636f42a78be30259068e35d810d03ae031c0d1849703b7391c22c84708347043406381d705b6116c361812b0d3a20ec421884515522a8c402871f10ee0a8c0a583371f7605241328179863e0692063c4a502f211c475080c70345052e0eb810d03b63a84196838f02f211d46fc87ed0295076e08681a302420c2a0ebc10d0b0a015c2fd86d901a63a82095c10d09fa04ac09081a306563a841c7822c83ab131c5a241cd9812153460482a50a960d141a380e91e8212520d2c5391bfe)))) (q (q (ReplayFast.packedGroup 6 0x1af4032905912a621fc1978e19047e094420683910cba033413183f31df9009630086d3148a056c2a185db0bb2094450f8068802700140e780010d860b6c34d883b108220e454c8aa714ca307452f8add008600ac02980131316386403086e702d618cc1a0806b089e0b741f984c9004a0c7c53d40618d3620ec5328aa91c32211438f8841183a143428786e31e12018414585f51c22159a030c2dd00c2111c729845e80d713542288efc80c3187c2649085063e06da009c6c30002073c00282db008600ac029869b10762a9c56e8843100a20e452f8841183a2a646c080130d36210460e8d8110762a9c56e88450e3e210c4028aa90a1a0222029c2db0d3620ec5538add108a1c7c4218aa31072297c4208a0d183a2a644af896100f6360476d881715960e6403586330dce0d04030805280d713f4286850f092a033c071891d03222d4c07e84c900d60cfc1b0402b8d3620ec5538add108a1c7c42188051072297c5548965131e266440b802b08f201346c68633055a19cc6f081e70ad61dd4031c8e303b9013652e8aa9154e143433981491bc205342b587c304721562015c9650d3620e452f8841141a0d3c4ba863321fe00aa021c1cf002e001402b80430c4e1aec35e802d129d010e0e7801700ae1aec35e8953005b175c092810b1d423262015c69b1086201441d8aa914ca2a9c1a78d8d1a1e37840898086800b005c02b80050b420ca2003c063000e04942eb40059586005c0e7802d008600ac16d869d10862a8c35e894d0a921aec151804d01c208c43258004809b043c150892280570134016807d0055004e373816b1b1a0d0419f844f0025010e0e7804d0d7a00b4015807d111e25bc7d9894d11221b9c1518337067e0b6c34e8b871af220ec54c80cf15520b4c0f28939008605aa03ec1cf0d322a6416d807d0d32210460e8d81107629945418843100a023c3738d8d06820cfc009408f8d32210460e8d811076299454188450e3e210c4028aa90113143c0a486e309922f1203ec50d00c3113c0b5404d805a00ac00b8057039e0b6c2a48625009a1af44a6806305461aec0038125065a048405390190db5013634c883b14ca2a0c42188050c5e18b436f804d0bd20222026c6991076299454186df0dc21a64422871f1086201441d8aa70c5e18b43398b6b04860134572402d8056005c2a481cf0002257c030905900f60b6c34d86bb1082307404785e3005a0314070807d0021023e5bc808e80f7220c4ad86990a12224441d88411086211454c86e7154e2aa460e88050e3e05ac19f8d81089e0b6c16e8edb02920532030c00112be00ac00b81cf00f6018434c408f84fe24ca030c62510821df42a4827f00c224cc0e982e5006501ee317862d0c4a220c2a4895b0d32142441d8843154e201427b893317ee3b6c03d80898bce198c043c04d0a7901ee1728b6a8057005c2a481cf0d7a1642011c1990cad005e1e08017039e015c35e86bb00ca254200bc69905b6073c00b901710762a9c56e89a1004611e441c8a5f00ce26344208c1d132e3b6c52e8d81108a1c7c5548a65153236242d887c300560d0419f86e307e605aa015c57b0812143c264823906c214c422f4023839e005c4d0883b154e2b7442188051532019c4b9898d132e14246c680d0802f06a402b80231d16150401586d51d4210847d480168057015c0118e8b151e049435d81ce8047008c0e7800105b6258c015898d0d3a211438f8843100a21043be883b1552299455389a10bce225c0758927029200c4044402b8056258c16d869d131a210c551883b1552299455381f11b56127c06e89268047073c35d805700460196745818b024a2a3a011c0570046042c750808f0da9008e0338057011e1b6c189898d05b61a7441c81cf10762aa401188450e3e2bcc532808712e602e46e08e1900f6268414280650e9202dc06b408f80ce178c4c6808785b61a744218aa310762aa4532802b03e2022c43b849f124d01ee05e8d6902de139203bc4d11c2d01d6554807712a1019e000896280c30ec46e3405f85ba099c0a6828507021562029c69b10762aa45538267028a0a5c5bd80b51e2900ce4998bf71db100ae1e0898d11c624f200bc19500e9004e13384c9050a19b2003c9cd02cd00161a28ad28003001c01d800500020f043008543072604ec2ed852118b20d7c10b8b490c9e067c3758013001b1afc0424007800a01740558001012a0f04002c0050dba0b6c00080070726085c00680170c02150c5a4835f027606cc2ed869b0c4a148441d8841108a057c5548c1d0efa1c7c5258b41129e254c498828f16f2351c0fb844f03b207441a9401780020b6c0028007001a021c1c9869d10762114554871f12a20c5415980af08e6129407a400d8666303c3058b2104b6185a003c00505b600042948393042e003430085430326001c5a4835f02761484375819f00270a8c741400d802600040028e87010e085c294803b05b61554361800d09862c8427884ef0d9e08fc00b899712e61a74421880510722bcc4208c1d09fe023c42d85110a6e26842288897127a19542b3862b16f1005e1b2849705962c3403d81ca801b000410b83930db2373423a832d094a1fb45b0800c8027000400285290d961b347258dcd094a0322003c54300c62c842a186010db20c4c750839508ea02bc0d740058002) (q (ReplayFast.packedGroup 6 0x2e345c085390036114400c808b00b206fc0ff802103ee01141338eab0e4a0c7c0a64011817e0c846d74007806e15e401d84c5001e2b445328aa900ee133469f89f508be006c242837f0116016445b828f09320214392874b0f8601240228035010207fc3bb877f15e620141bd847701ae120a001c00505b6001c00880230006002c4c6400380761a7441d8a651a7e248c262845f1b46210c402837b1e3a262c54188450e3e20e45798841141a1df460e8aa9131e1afc4a682a30692004c4b780e31ae20b4c49c874703a61ce42c181f706ce06d415780028027131423b845f09fe05cc679801301b61ed4059402380220b6c003800500761b0c34e883b14ca133403b8a83108620144208a0d0efa2aa455384c51a7e0dec6d1845f090a0dfc0ae8b6d0ad611dc01885ad127604d40114011800200140178001000e258416d869d108a1c7c421880510822834002803b0dba2594008818f0996060c190853908ee0f9428286bf03a10046000800505b6001c34e883b10823074506883915e6210c4b2895f00762a9c44189611db600444ad8963154600ac1518033029a00b40af852113f60a7410a83d10626279c7508a7b038e2fdc074879c806710046c08ea10c4a0852016c34905461c94250857f03a6206c16980cf01c62474038819101fa07c4023401192be2584441803b09fe05cc06080cf0afe074c60d802a800f0b6c002803b0af200b4003869d1e3a20ec41c8843017a29943db8af3100a248c1bd801112de03741d94007805a001416d86c3000e1bec005863d026e2fac34f80751075001e16d80330c8e152401d82db0d3a20ec5328077099a2a0c421880510722bcc3db8aa70af21b740208edb01f607ec3af87c90d7e131478e837b08be11dc01c837f048e13f44fd8c830096001a020c57900760dec27b8011076625d2019c03b0d3a20ec5328843100a20e457987b70af234fc1bd801112e636b4493402d8002257c00082db000a00b44b2802f8016258a016c69d10722bcc420877d0076258c0168519073200bc4ad804b00b6320a016c1d303ca00ca015c6bf128d009662587e5025d008e421880510722bcc41d87b714ca25c41bd8010803f0dec4b98011898a117c23084ff005e05cc5c080f119e60562003c4c502ca2522002c011000a1aec02e400585b6004400280070bf60004361869d1076299400f896b098a117c1bc80230a8616cc2b7402385b61a7441d8a6512d6131422f8f1d00ee229c5548661132a13342378b6d02ba15aa00fc6bb0021005e1518073022100460028007002e2b9c00885430bf6049c0cc80d90c76177c7ee81a1047a19d45224017800e001400b805d002202aa00bc005000e004433080010d86005c453896b132a256434c883b154e299455482db02ba362418a82b3016e10bc687856a802f001400380110cc200043618017067a41ec19f887f128e0b6c34e80231076210c422894f154e299455488050e3e386401286e10ce6057440b814d0ad60ab400f40258a121b940264017800a001c00885fb0cc2009416d86bd0d32211438f883b15522a9c361894d10fe03940c18673002d008e2fd86350045009600280070022000482c40118bf6066c008810b01a5004620282a31d420c2c18783470456004403480ed024a029a00fc77100c5005e2b5855907ae397422e4007800e0f02009c4d50415001e4d386bb0352001c00b82f50002258c4d38897000a001c3058973164614244cb82db0d3a2aac6bc883b1072210c42283a11552297c57988050e3e18cc00f801305ba24f43c28739043e1f74216401f90b6397414f40138b66182c0c080130b1202a40fa848708aa1104345801f053205fa00bce07054630242a2809d0252005c06580e1068a3db200bc0650d9e0102009c60b0145001e1e089a70d761a644c68001000e258c42188051b1a2a8c41d8aa914ca2a9c00286610d86225c009867302ba15ac42f893d093e05d449340139072297c0038013000200143308963132e18cc44b8843100a3634579883b1552299455386c312e63d7c1298d0f02ba15ac32a80d5050d004e4c6869900ce001435e801312a20a8c0e6810301c20e6c0f6834505a6020c2458dfc8027001c42188051b1a20e4579883b1552299400286610d862a0c4b981a91ebe11f40678d0f073205742b585a711c624f40f283190cb1001e4c68001000a198400382db12c61a74422871f1086201441d85090d861b7c44b804d132d001e7d384fd0d7a07344a84005839e015c00380050d760192002c01700ae001c002839100f1001e0e786bb000e00140008029039e004c0428079067a36c404b4013802e015c0164007800a001c00a800f00260004014803715a2073c01a808118320e7c1d08d790d7a0344042880f0fca2ed476d8dc1158e033c0e982a3004a21944338869183a201438f80431f2a00aa021c341067e017a015c0d10fca37046258d0f101e3b6c5da802b03120da406a83610cd210ba015c4c90b5a0d84337853513e90096448863300bd001e0e78005002e015c2a480070d761af404283b50c92047403f82a306160c4475085d50216007a009c1cf00ae005c0028625006e189c00a8549000f1aec35e80070109001602b801700260094312800105b61a6c422871f1076299430086d3098629140ad83130a8600140e780b90d76) (ReplayFast.packedGroup 4 0x1400082db0d3a20e457980030a8200ec4ad84ff08fa0e642d08c690b25000e001800502c2000c0078007000a00ec00080290dba1b0c01b801105aa0b5c16c80ad0036005c3f187ff103205d4262847706f600540168ad1006a02040bb8d790a72061409780250fb61fc44ff8edb00aa07ec2d687cd013e1afc12340178006001400882d900360b54000803b001e00dc01484c5154e299476d807713ea117c1eb80270bc60f040cb86bf010a0a8c1a482cd01be4124290854f038e005a008c001000a00ec001800f006e00a426280190ef21ea43f187ff0042004401b803b098a11dc1bd802d15a21324015802302a6006c393804502ea01640df81fe805b179c1c08b9d099900ae76d81c1063e1f82011c4c5032202f401f82bf169a06fc03640218076131423b837b15a200d404086bf171a35e40b98b81010a006c067845105460d2416682d309920bac0e98059037e07da00cc005000200ec001800f006e00a42628aa714ca2aa476d807713ea117c1eb8485004e178c1e082b1032e0c4c18a808505460d245018489022e01bc10c85210bb206742a781d30209001e0028003000e0b5c16c80ad003604dc0454007800a000c0008007000a000c0b04007807600a400780070ef21ea43ff804f010235e401b84c508ee0dec56880350102))) (q (ReplayFast.packedGroup 3 0x1e00282db0d3a20ec554800314ca00ec00884c508be0de400b8b4903662d042a180071812253a007c00f0546254a00bc00505b61a7441d8a6500760044262845f1e3a02dc421880506f634fc5548a4b10722bcc4208a0d000615544d08477002e004c80d89730352038c151834905a6074c2c18367029d005e003899680230b6c34e883b1552000c033854300220ac40d98b49071219aa00ac09500050046001854300020c546048946801f000c57389a0800f003c002804f00760b6c34e883b14ca001c421880510722bcc3db8579003d003e00180050c02191c01e8e12800f00040038963000600143238df6800f) (q (ReplayFast.packedGroup 2 0x4fc09981711899001e000800505b61a74421880510722bcc4208a0d10762aa453280030aaa00ec0088f1d1a7e13141bd80b708be0de400b86010a862d242b781b316820ac41898a451bea003c003801300322524310891b01c6105c099815102aa007433e85db10de02340c3401985460d240288c7b01fd) (ReplayFast.packedGroup 1 0x48001000a00ec00180150019000e1e08001800e000c0028c0f0666056c005803b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  intro h26 h32 h44 h48 h52 h53 h58 h59 h61 h64 h90 h91 h96 h100 h105 h112 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R u1 Z6 1),(R u1 Z6 1)⟩,Z979,Z1905,Z2784⟩,⟨⟨(R u71 Z312 71),Z3912,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2900⟩,⟨⟨Z556,Z4003,Z556,Z556⟩,Z1462,(R u48 Z2384 48),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u71 Z732 71),(R Z4135 u53 53),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1710,(R (R Z2617 u49 49) u52 52),Z3515⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3792,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1031,(R u70 Z1949 70),Z2804⟩,⟨⟨(R u65 Z396 65),Z3934,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1215 u96 96),Z2259,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z602 u5 5),Z4023,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 (R u26 Z1493 26) 32),Z2422,Z3341⟩,⟨⟨(R u65 Z824 65),(R Z4158 u53 53),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1763,(R u100 Z2676 100),Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1063 6),(R u71 Z1999 71),Z2839⟩,⟨⟨Z443,Z3959,Z443,Z443⟩,(R u91 Z1353 91),(R (R Z2328 u105 105) u125 125),(R u61 (R Z3129 u53 53) 61)⟩,⟨⟨(R u6 Z647 6),Z4045,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1544 32),(R u121 Z2516 121),Z3390⟩,⟨(R u26 Z863 26),(R u100 Z1828 100),(R u100 Z2692 100),Z3642⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3881,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1105,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2859⟩,⟨⟨Z507,Z3977,Z507,Z507⟩,(R u26 Z1391 26),Z2348,(R u61 Z3226 61)⟩,⟨⟨(R u7 Z688 7),Z4117,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R u32 Z1612 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3443⟩,⟨(R u91 Z929 91),Z1852,(R Z2752 u125 125),Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3764,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z988,(R u6 Z1920 6),Z2788⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3920,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1170,Z2205,Z2907⟩,⟨⟨Z563,Z4007,Z563,Z563⟩,(R Z1476 u125 125),(R u48 Z2388 48),Z3317⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4139,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u100 Z1722 100),Z2623,Z3524⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3823,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1037,Z1958,Z2812⟩,⟨⟨(R u65 Z408 65),Z3938,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1260 121),(R u100 Z2269 100),Z3098⟩,⟨⟨Z613,Z4028,Z613,Z613⟩,(R u26 Z1500 26),(R Z2430 u112 112),Z3359⟩,⟨⟨(R u65 Z832 65),Z4162,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u100 Z1774 100),Z2680,Z3615⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3866,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u6 Z1076 6),(R u71 Z2004 71),Z2844⟩,⟨⟨(R Z468 u90 90),Z3965,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u91 Z1365 91),(R u48 Z2332 48),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4080,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1573 91),(R u121 Z2525 121),Z3422⟩,⟨Z884,(R u100 Z1834 100),Z2729,Z3661⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3886,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1118 7),Z2156,Z2875⟩,⟨⟨(R u91 Z516 91),Z3981,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1395,Z2362,Z3245⟩,⟨⟨(R u7 Z703 7),Z4121,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1661 u41 41) u49 49),Z2573,Z3479⟩,⟨Z937,Z1880,Z2766,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1000,(R u6 Z1925 6),Z2793⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3926,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1186,(R (R Z2220 u105 105) u123 123),Z2911⟩,⟨⟨Z572,Z4011,Z572,Z572⟩,(R Z1480 u125 125),Z2393,Z3321⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4150,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u100 Z1731 100),Z2639,Z3564⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z1045,(R u7 Z1976 7),Z2823⟩,⟨⟨(R u26 Z424 26),Z3943,(R u26 Z424 26),(R u26 Z424 26)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),Z2304,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z622,Z4034,Z622,Z622⟩,(R (R Z1529 u90 90) u96 96),(R u48 Z2439 48),Z3376⟩,⟨⟨Z840,Z4166,Z840,Z840⟩,(R u100 Z1780 100),Z2684,Z3619⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3871,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1091 70),(R u48 Z2025 48),Z2849⟩,⟨⟨Z478,(R Z3969 u53 53),Z478,Z478⟩,(R (R u91 Z1373 91) u123 123),Z2336,Z3204⟩,⟨⟨(R u70 Z668 70),(R Z4085 u53 53),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1579 91),(R u121 Z2532 121),Z3430⟩,⟨(R Z897 u90 90),(R u100 Z1839 100),Z2738,Z3690⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3900,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1139 71),(R (R Z2166 u105 105) u122 122),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z528,Z3993,Z528,Z528⟩,Z1421,Z2374,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4126,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1679 65),(R Z2589 u122 122),Z3500⟩,⟨Z951,Z1886,Z2771,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,(R u70 Z1941 70),Z2800⟩,⟨⟨Z368,(R Z3930 u53 53),Z368,Z368⟩,Z1202,Z2252,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z578,Z4015,Z578,Z578⟩,(R u26 Z1486 26),Z2408,Z3333⟩,⟨⟨(R u1 Z795 1),Z4154,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1746,(R Z2645 u123 123),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1054 u69 69),(R u71 Z1991 71),Z2835⟩,⟨⟨(R u26 Z433 26),Z3951,(R u26 Z433 26),(R u26 Z433 26)⟩,(R (R u26 Z1295 26) u58 58),(R (R Z2323 u105 105) u125 125),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R Z631 u69 69),Z4041,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1536 32),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3384⟩,⟨(R u26 Z854 26),Z1789,Z2688,Z3632⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3877,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1099 70),(R Z2061 u112 112),Z2855⟩,⟨⟨(R Z500 u27 27),Z3973,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u32 (R u26 Z1387 26) 32),(R u48 Z2342 48),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4089,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1595 32),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3436⟩,⟨Z905,(R u100 Z1848 100),(R Z2747 u125 125),Z3710⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3904,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1148 71),Z2170,Z2892⟩,⟨⟨(R Z550 u44 44),Z3997,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1456,(R Z2379 u112 112),Z3291⟩,⟨⟨(R u71 Z726 71),Z4130,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1693,Z2594,Z3509⟩,⟨(R Z974 u52 52),Z1895,Z2780,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R u1 Z15 1),(R u1 Z15 1)⟩,Z981,(R u6 Z1909 6),Z2785⟩,⟨⟨(R u71 Z313 71),Z3917,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R (R Z2196 u41 41) u59 59),Z2902⟩,⟨⟨Z557,Z4004,Z557,Z557⟩,Z1466,(R u48 Z2385 48),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z735,Z4136,Z735,Z735⟩,(R Z1715 u36 36),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3517⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3810,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1032,(R u70 Z1950 70),Z2805⟩,⟨⟨(R u65 Z399 65),Z3935,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 (R u91 Z1255 91) 121),(R u100 Z2263 100),Z3095⟩,⟨⟨Z609,Z4025,Z609,Z609⟩,(R u32 (R u26 Z1494 26) 32),Z2424,Z3351⟩,⟨⟨(R u65 Z826 65),(R Z4159 u53 53),(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1768 u36 36),Z2677,Z3612⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,(R u6 Z1069 6),(R u71 Z2000 71),Z2840⟩,⟨⟨Z451,Z3960,Z451,Z451⟩,(R u91 Z1354 91),Z2329,Z3158⟩,⟨⟨(R u6 Z648 6),Z4046,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1560 u27 27),(R u121 Z2519 121),Z3412⟩,⟨Z868,(R u100 Z1830 100),(R u100 Z2693 100),Z3644⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3883,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2862⟩,⟨⟨(R u91 Z510 91),Z3978,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u32 Z1392 32),Z2354,(R u61 Z3227 61)⟩,⟨⟨(R u7 Z691 7),(R Z4118 u53 53),(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R u32 Z1613 32) u64 64),Z2568,Z3445⟩,⟨Z931,(R (R Z1875 u5 5) u53 53),Z2753,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,(R u6 Z1921 6),Z2790⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3921,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1172 32),Z2214,Z2908⟩,⟨⟨Z567,Z4008,Z567,Z567⟩,(R Z1477 u125 125),(R u48 Z2389 48),Z3318⟩,⟨⟨(R u32 Z751 32),Z4147,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1725,Z2624,Z3546⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3827,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1039,(R u7 Z1965 7),Z2813⟩,⟨⟨(R u65 Z411 65),Z3940,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1261 121),(R Z2272 u112 112),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z616,Z4029,Z616,Z616⟩,Z1516,(R Z2432 u112 112),Z3372⟩,⟨⟨(R u65 Z834 65),Z4163,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u100 Z1775 100),(R u100 Z2681 100),Z3616⟩⟩,⟨⟨⟨Z188,Z3867,Z188,Z188⟩,(R u6 Z1077 6),Z2005,Z2845⟩,⟨⟨(R Z472 u90 90),Z3966,(R Z472 u90 90),(R Z472 u90 90)⟩,(R (R u91 Z1370 91) u123 123),(R u48 Z2333 48),Z3198⟩,⟨⟨(R u70 Z661 70),Z4081,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1575,(R u121 Z2528 121),Z3424⟩,⟨(R Z892 u90 90),(R u100 Z1835 100),Z2730,Z3663⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3896,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1120 7),Z2161,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u91 Z519 91),Z3982,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1409 91),Z2363,Z3246⟩,⟨⟨(R u7 Z704 7),Z4122,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u65 Z1670 65),Z2579,Z3486⟩,⟨(R u91 Z939 91),Z1881,Z2767,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3782,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,(R u70 Z1935 70),Z2794⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3927,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1190,(R Z2221 u123 123),(R u121 Z2943 121)⟩,⟨⟨Z574,Z4012,Z574,Z574⟩,Z1481,Z2394,Z3327⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4151,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u100 Z1733 100),(R Z2641 u123 123),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3831,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1048,(R u7 Z1977 7),Z2824⟩,⟨⟨Z425,Z3944,Z425,Z425⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),Z2306,(R Z3103 u123 123)⟩,⟨⟨Z625,Z4037,Z625,Z625⟩,(R (R Z1530 u90 90) u96 96),(R u48 Z2444 48),Z3378⟩,⟨⟨Z845,Z4167,Z845,Z845⟩,Z1783,(R u100 Z2685 100),Z3620⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3874,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1093 70),(R Z2034 u36 36),Z2850⟩,⟨⟨Z481,(R Z3970 u53 53),Z481,Z481⟩,(R (R u91 Z1374 91) u123 123),Z2339,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4086,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1584 u96 96),Z2537,Z3432⟩,⟨Z898,(R u100 Z1841 100),Z2739,Z3696⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3901,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),(R (R Z2167 u105 105) u122 122),Z2886⟩,⟨⟨Z529,Z3994,Z529,Z529⟩,(R (R Z1427 u90 90) u96 96),(R Z2376 u112 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z720 71),(R Z4127 u53 53),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1682 65),(R Z2591 u122 122),Z3501⟩,⟨Z957,Z1889,(R Z2776 u53 53),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1005,(R u70 Z1944 70),Z2801⟩,⟨⟨(R u1 Z370 1),Z3931,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1210 u96 96),Z2253,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z579,Z4018,Z579,Z579⟩,(R u26 Z1487 26),Z2419,Z3335⟩,⟨⟨(R u1 Z798 1),Z4155,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1757,(R Z2646 u123 123),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1055 u69 69),(R u71 Z1993 71),Z2836⟩,⟨⟨Z434,Z3952,Z434,Z434⟩,(R u91 Z1349 91),(R (R Z2325 u105 105) u125 125),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z633,Z4042,Z633,Z633⟩,(R u32 Z1537 32),(R (R u48 Z2459 48) u64 64),Z3385⟩,⟨(R u26 Z856 26),Z1798,(R u100 Z2689 100),Z3633⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3878,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1100 70),Z2117,Z2856⟩,⟨⟨(R u91 Z503 91),Z3974,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u32 (R u26 Z1388 26) 32),(R u48 Z2343 48),(R Z3210 u122 122)⟩,⟨⟨(R u70 Z679 70),Z4113,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R u32 Z1609 32) u64 64),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3437⟩,⟨Z911,(R u100 Z1849 100),(R Z2748 u125 125),Z3712⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3905,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1150 71),Z2188,Z2893⟩,⟨⟨(R Z551 u44 44),Z3998,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1457,(R Z2381 u112 112),Z3292⟩,⟨⟨(R u71 Z727 71),Z4131,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1698,Z2613,Z3510⟩,⟨(R Z975 u52 52),(R Z1900 u69 69),Z2781,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R u1 Z16 1),(R u1 Z16 1)⟩,Z982,(R u6 Z1915 6),Z2786⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3918,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1158,Z2201,Z2903⟩,⟨⟨Z560,(R Z4005 u53 53),Z560,Z560⟩,Z1468,(R u48 Z2386 48),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z739,Z4137,Z739,Z739⟩,(R Z1716 u36 36),(R (R Z2619 u52 52) u59 59),Z3519⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3816,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1034,(R u70 Z1951 70),Z2806⟩,⟨⟨(R u65 Z402 65),Z3936,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 (R u91 Z1257 91) 121),(R u100 Z2264 100),Z3096⟩,⟨⟨Z610,Z4026,Z610,Z610⟩,(R u32 Z1496 32),Z2425,Z3352⟩,⟨⟨(R u65 Z828 65),(R Z4160 u53 53),(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1769 u36 36),Z2678,Z3613⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3864,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u6 Z1073 6),(R u71 Z2002 71),Z2841⟩,⟨⟨Z454,Z3961,Z454,Z454⟩,(R u91 Z1356 91),(R u48 Z2330 48),(R u61 Z3166 61)⟩,⟨⟨(R u6 Z650 6),Z4047,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1571 91),(R u121 Z2522 121),Z3415⟩,⟨Z875,(R u100 Z1832 100),Z2695,Z3645⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3884,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1113 7),(R (R Z2143 u44 44) u58 58),Z2863⟩,⟨⟨(R u91 Z512 91),Z3979,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u32 Z1393 32),Z2360,Z3231⟩,⟨⟨(R u7 Z694 7),Z4119,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1640,Z2570,Z3446⟩,⟨(R u91 Z933 91),(R (R Z1876 u5 5) u53 53),Z2764,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,Z995,(R u6 Z1923 6),Z2791⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3922,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1178 32),(R (R Z2217 u105 105) u123 123),Z2909⟩,⟨⟨Z568,Z4009,Z568,Z568⟩,(R Z1478 u125 125),(R u48 Z2390 48),Z3319⟩,⟨⟨(R u48 Z752 48),(R Z4148 u53 53),(R u48 Z752 48),(R u48 Z752 48)⟩,Z1727,Z2626,Z3550⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3828,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1041,(R u7 Z1967 7),Z2814⟩,⟨⟨(R Z417 u105 105),Z3941,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u26 Z1283 26),Z2276,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z618,Z4030,Z618,Z618⟩,Z1517,(R Z2433 u112 112),Z3373⟩,⟨⟨(R u65 Z835 65),Z4164,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u100 Z1777 100),Z2682,Z3617⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3868,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1086 70),Z2011,Z2846⟩,⟨⟨(R Z473 u90 90),Z3967,(R Z473 u90 90),(R Z473 u90 90)⟩,(R (R u91 Z1371 91) u123 123),Z2334,Z3199⟩,⟨⟨(R u70 Z664 70),Z4083,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1576,(R u121 Z2529 121),Z3425⟩,⟨(R Z895 u90 90),(R u100 Z1836 100),Z2732,Z3670⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3897,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1127 7),(R (R Z2164 u105 105) u122 122),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z522,Z3987,Z522,Z522⟩,(R u91 Z1410 91),Z2365,Z3247⟩,⟨⟨(R u7 Z706 7),Z4123,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u65 Z1673 65),Z2583,Z3488⟩,⟨(R u91 Z942 91),Z1883,Z2768,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1002,(R u70 Z1938 70),Z2796⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3928,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1193,(R (R Z2222 u105 105) u123 123),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z575,Z4013,Z575,Z575⟩,(R u32 (R u26 Z1482 26) 32),Z2395,Z3328⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4152,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1736,(R Z2642 u123 123),Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1051 u69 69),(R u7 Z1978 7),Z2833⟩,⟨⟨Z428,Z3945,Z428,Z428⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),Z2311,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R Z627 u69 69),Z4038,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1533 u90 90) u96 96),(R u48 Z2450 48),Z3380⟩,⟨(R u26 Z847 26),Z1784,Z2686,Z3625⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3875,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1095 70),(R u100 Z2043 100),Z2853⟩,⟨⟨Z487,Z3971,Z487,Z487⟩,Z1375,(R u48 Z2340 48),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4087,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1589 32),Z2541,Z3433⟩,⟨Z899,(R u100 Z1846 100),Z2742,Z3707⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3902,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),(R (R Z2168 u105 105) u122 122),Z2890⟩,⟨⟨Z530,Z3995,Z530,Z530⟩,Z1428,(R Z2377 u112 112),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4128,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1685 65),(R Z2592 u122 122),Z3505⟩,⟨Z963,Z1890,(R Z2777 u53 53),Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3789,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1027 u5 5) u53 53),(R u70 Z1946 70),Z2802⟩,⟨⟨(R u1 Z373 1),Z3932,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1213 u96 96),(R u100 Z2257 100),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z580,Z4021,Z580,Z580⟩,(R u26 Z1488 26),Z2420,Z3337⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4156,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1758,Z2674,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1056 u69 69),(R u71 Z1994 71),Z2837⟩,⟨⟨(R u26 Z437 26),Z3957,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u91 Z1350 91),(R Z2326 u125 125),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u6 Z638 6),(R Z4043 u53 53),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1538 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3386⟩,⟨Z858,(R u100 Z1826 100),(R u100 Z2690 100),Z3635⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3879,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1102 70),Z2135,Z2857⟩,⟨⟨Z504,Z3975,Z504,Z504⟩,(R u26 Z1389 26),(R u48 Z2345 48),Z3211⟩,⟨⟨Z682,Z4114,Z682,Z682⟩,(R (R u32 Z1610 32) u64 64),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3439⟩,⟨(R Z919 u27 27),(R u100 Z1850 100),(R Z2750 u125 125),Z3713⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3906,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1152 71),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2896⟩,⟨⟨(R Z552 u44 44),Z4001,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1459,Z2382,Z3295⟩,⟨⟨(R u71 Z729 71),Z4133,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1699,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3512⟩,⟨(R Z976 u52 52),(R Z1901 u69 69),Z2782,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R u1 Z17 1),(R u1 Z17 1)⟩,Z986,(R u6 Z1918 6),Z2787⟩,⟨⟨Z315,Z3919,Z315,Z315⟩,Z1163,Z2203,Z2906⟩,⟨⟨Z561,(R Z4006 u53 53),Z561,Z561⟩,Z1471,(R u48 Z2387 48),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u48 Z746 48),Z4138,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u100 Z1721 100),(R (R Z2620 u49 49) u59 59),Z3521⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3817,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1035,Z1952,Z2811⟩,⟨⟨(R u65 Z405 65),Z3937,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 (R u91 Z1258 91) 121),Z2265,Z3097⟩,⟨⟨Z612,(R Z4027 u53 53),Z612,Z612⟩,(R u26 Z1499 26),Z2427,Z3353⟩,⟨⟨(R u65 Z830 65),(R Z4161 u53 53),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u100 Z1773 100),(R u100 Z2679 100),Z3614⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3865,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u6 Z1074 6),(R u71 Z2003 71),Z2843⟩,⟨⟨Z460,Z3962,Z460,Z460⟩,(R u91 Z1360 91),(R u48 Z2331 48),(R u61 Z3168 61)⟩,⟨⟨(R u6 Z651 6),Z4079,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1572 91),(R u121 Z2523 121),Z3417⟩,⟨Z878,(R u100 Z1833 100),Z2727,Z3651⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3885,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1116 7),Z2154,Z2869⟩,⟨⟨Z513,Z3980,Z513,Z513⟩,(R u32 Z1394 32),Z2361,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4120,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u1 Z1644 1),Z2571,Z3477⟩,⟨(R u91 Z935 91),Z1879,Z2765,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,Z998,(R u6 Z1924 6),Z2792⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3925,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1181 32),(R (R Z2219 u105 105) u123 123),Z2910⟩,⟨⟨Z569,Z4010,Z569,Z569⟩,(R Z1479 u125 125),(R u48 Z2392 48),Z3320⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4149,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u100 Z1730 100),Z2632,Z3563⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3829,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1043,(R u7 Z1968 7),Z2815⟩,⟨⟨Z421,Z3942,Z421,Z421⟩,(R u26 Z1286 26),(R Z2298 u41 41),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z619,Z4031,Z619,Z619⟩,(R (R Z1528 u90 90) u96 96),(R u48 Z2437 48),Z3375⟩,⟨⟨(R u65 Z837 65),Z4165,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u100 Z1778 100),(R u100 Z2683 100),Z3618⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3870,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1089 70),(R u48 Z2019 48),Z2847⟩,⟨⟨Z474,Z3968,Z474,Z474⟩,(R (R u91 Z1372 91) u123 123),Z2335,Z3200⟩,⟨⟨(R u70 Z667 70),Z4084,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1578 91),(R u121 Z2531 121),Z3427⟩,⟨(R Z896 u90 90),(R u100 Z1837 100),Z2736,Z3689⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3898,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1129 7),(R Z2165 u105 105),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z527,Z3988,Z527,Z527⟩,(R u91 Z1411 91),Z2372,Z3257⟩,⟨⟨(R u71 Z714 71),Z4125,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u65 Z1676 65),(R Z2588 u122 122),Z3498⟩,⟨Z947,Z1884,Z2770,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,(R u70 Z1940 70),Z2797⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3929 u53 53),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1196,(R u100 Z2251 100),Z3052⟩,⟨⟨Z577,Z4014,Z577,Z577⟩,(R u32 Z1485 32),Z2401,Z3331⟩,⟨⟨Z792,(R Z4153 u53 53),Z792,Z792⟩,Z1744,(R Z2644 u123 123),Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1053 u69 69),(R u71 Z1988 71),Z2834⟩,⟨⟨(R u26 Z431 26),Z3946,(R u26 Z431 26),(R u26 Z431 26)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),Z2317,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R Z628 u69 69),Z4039,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1534,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3382⟩,⟨Z849,Z1786,(R u100 Z2687 100),Z3629⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3876,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1097 70),(R u100 Z2049 100),Z2854⟩,⟨⟨(R Z495 u27 27),Z3972,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u32 (R u26 Z1386 26) 32),(R u48 Z2341 48),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4088,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1590 32),Z2560,Z3434⟩,⟨Z902,(R u100 Z1847 100),Z2745,Z3708⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3903,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1146 71),(R Z2169 u122 122),Z2891⟩,⟨⟨(R Z549 u44 44),Z3996,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1449 u25 25),(R Z2378 u112 112),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4129,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1687 u105 105),(R Z2593 u122 122),Z3508⟩,⟨(R Z973 u52 52),Z1892,(R Z2778 u53 53),Z3752⟩⟩⟩,⟨⟨⟨⟨Z35,Z3791,Z35,Z35⟩,(R (R Z1028 u5 5) u53 53),(R u70 Z1947 70),Z2803⟩,⟨⟨(R u1 Z379 1),Z3933,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1214 u96 96),(R u100 Z2258 100),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z601 u5 5),Z4022,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 (R u26 Z1492 26) 32),Z2421,Z3339⟩,⟨⟨(R u65 Z821 65),Z4157,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1760,Z2675,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1057,(R u71 Z1997 71),Z2838⟩,⟨⟨(R u26 Z440 26),Z3958,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u91 Z1351 91),(R (R Z2327 u105 105) u125 125),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u6 Z644 6),Z4044,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1543 32),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3388⟩,⟨(R u26 Z860 26),(R u100 Z1827 100),Z2691,Z3641⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3880,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1103 70),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2858⟩,⟨⟨(R u91 Z506 91),Z3976,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u26 Z1390 26),Z2346,(R u61 Z3225 61)⟩,⟨⟨Z686,Z4116,Z686,Z686⟩,(R (R u32 Z1611 32) u64 64),(R (R Z2566 u49 49) u58 58),Z3441⟩,⟨(R u91 Z926 91),(R u100 Z1851 100),(R Z2751 u125 125),Z3715⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3911,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2899⟩,⟨⟨(R Z553 u44 44),Z4002,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1460,(R u48 Z2383 48),Z3301⟩,⟨⟨(R u71 Z730 71),Z4134,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1701,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3514⟩,⟨(R Z977 u52 52),(R Z1902 u69 69),Z2783,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
