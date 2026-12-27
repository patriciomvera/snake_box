import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 14362001415) (lf 55528357437477) (lf 55528357437477)) (lf 6644342851) (lf 999920078253801626)) (node (node (lf 1433745) (lf 3457321) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 139649252048936) (lf 129204361732267) (lf 129204361732267)) (lf 8486466157489772093574) (lf 13134568226422339960868)) (node (node (lf 10268893331) (lf 3490133) (lf 10268893331) (lf 10268893331)) (lf 417827) (lf 14832738507) (lf 136904835670185)) (node (node (lf 12684861595) (lf 3187075) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 121510330785941) (lf 140753327947952))) (node (node (node (lf 1597603) (lf 3326217) (lf 1597603) (lf 1597603)) (node (lf 10847144907794660253702) (lf 10200743953) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1613893) (lf 140202699612367)) (node (node (lf 1450129) (lf 3391797) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 128656283091016) (lf 7315234859) (lf 7315234859)) (lf 128106595147973) (lf 61029942616135)) (node (node (lf 10330428900450345582600) (lf 3440993) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4093943829) (lf 14027448523) (lf 129758144512202)) (node (node (lf 10805829787) (lf 57349) (lf 10805829787) (lf 10805829787)) (lf 8389107771) (lf 188022327492630) (lf 25233924152))) (node (node (node (lf 1122439) (lf 3195157) (lf 1122439) (lf 1122439)) (node (lf 31339370061861) (lf 15435874321) (lf 31339370061861) (lf 31339370061861)) (lf 125908377182403) (lf 7181475939)) (node (node (lf 14161191059) (lf 3522881) (lf 14161191059) (lf 14161191059)) (node (lf 15906218149) (lf 136353804124246) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443769480) (lf 127008761233574)) (node (node (lf 1269787) (lf 3539303) (lf 1269787) (lf 1269787)) (lf 104465954128038) (lf 941365585509941392) (lf 15906726117)) (node (node (lf 2214830105) (lf 14227767301) (lf 2214830105) (lf 2214830105)) (lf 1564735) (lf 136903762043093) (lf 208915598770236))) (node (node (node (lf 1286289) (lf 3195163) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 125354526933016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47834057990211) (lf 15772442819)) (node (node (lf 86321931657363) (lf 3490121) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 138553901154406) (lf 12819243183) (lf 12819243183)) (lf 120410416439491) (lf 128108608659625)) (node (node (lf 120407194820755) (lf 3342703) (lf 120407194820755) (lf 120407194820755)) (lf 12416524441) (lf 14698602707) (lf 9298226494919463764140)) (node (node (lf 11208532131) (lf 17046683653) (lf 11208532131) (lf 11208532131)) (lf 1144019321196232862) (lf 190221619183690) (lf 210015244632126)))) (node (node (node (node (lf 286739) (lf 3293443) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 15301640199) (lf 95119098552483) (lf 95119098552483)) (lf 6644392003) (lf 139103053766869)) (node (node (lf 1695879) (lf 3195179) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 119859250413626) (lf 102816082649251) (lf 102816082649251)) (lf 57729796874311) (lf 130307497681093)) (node (node (lf 14429659287) (lf 3424599) (lf 14429659287) (lf 14429659287)) (lf 1532083) (lf 15906513101) (lf 61030211084363)) (node (node (lf 12684861589) (lf 3416479) (lf 12684861589) (lf 12684861589)) (lf 102816351084699) (lf 119311307415701) (lf 1153051262549885104))) (node (node (node (lf 172037) (lf 3260685) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 12482723857) (lf 127004935774371) (lf 127004935774371)) (lf 55530505150531) (lf 1144036915530088654)) (node (node (lf 1812111379) (lf 3522869) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 117661971955796) (lf 4094009381) (lf 4094009381)) (lf 128107668906183) (lf 13208364209916567371814)) (node (node (lf 101715094462601) (lf 3309923) (lf 101715094462601) (lf 101715094462601)) (lf 1387141673934684180) (lf 14966972619) (lf 129207784521898)) (node (node (lf 10671579287) (lf 139269) (lf 10671579287) (lf 10671579287)) (lf 499741) (lf 122610110881991) (lf 141303956185305))) (node (node (node (lf 40134926082057) (lf 3162391) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 16643981329) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125908377247941) (lf 6913024067)) (node (node (lf 12013756563) (lf 3178821) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 126458467762266) (lf 3288719403) (lf 3288719403)) (lf 58829979623499) (lf 57731273498665)) (node (node (lf 50031738740763) (lf 3391851) (lf 50031738740763) (lf 50031738740763)) (lf 104465551376534) (lf 5704933443) (lf 139104127639781)) (node (node (lf 88521290481808) (lf 14630469637) (lf 88521290481808) (lf 88521290481808)) (lf 8523341871) (lf 136903762043033) (lf 141304224653533))) (node (node (node (lf 1417349) (lf 3359011) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 138548666662936) (lf 1400875) (lf 1400875)) (lf 118210990497987) (lf 59930430972003)) (node (node (lf 702645114753925252) (lf 3244363) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 855780697969082534) (lf 139653681234026) (lf 855780697969082534) (lf 855780697969082534)) (lf 981897982156300482) (lf 136904835915977)) (node (node (lf 981871590655615122) (lf 3424627) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858360472) (lf 14698569875) (lf 69826438324303)) (node (node (lf 11476983971) (lf 1105937) (lf 11476983971) (lf 11476983971)) (lf 4228325409) (lf 122610379350227) (lf 17181958334)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 774711505958748292) (lf 15704342535) (lf 774711505958748292) (lf 774711505958748292)) (lf 14161584323) (lf 139103053717709)) (node (node (lf 927837191354318982) (lf 3457325) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 136351925076026) (lf 837765199746654370) (lf 837765199746654370)) (lf 57729259970569) (lf 128108474179749)) (node (node (lf 14429708439) (lf 3359067) (lf 14429708439) (lf 14429708439)) (lf 12550824083) (lf 8707854109071898132676) (lf 61030076801099)) (node (node (lf 1302559) (lf 3539325) (lf 1302559) (lf 1302559)) (lf 846779546229620890) (lf 990910679573217428) (lf 203416228479026))) (node (node (node (lf 1220741) (lf 3211535) (lf 1220741) (lf 1220741)) (node (lf 11745419427) (lf 14227767313) (lf 11745419427) (lf 11745419427)) (lf 55531042054213) (lf 1144036915261587614)) (node (node (lf 3422740499) (lf 3522875) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 128657088397396) (lf 11879686315) (lf 11879686315)) (lf 128107132035269) (lf 128108608643239)) (node (node (lf 119309428007061) (lf 3457381) (lf 119309428007061) (lf 119309428007061)) (lf 12416606359) (lf 5436465229) (lf 59930565189677)) (node (node (lf 14966579351) (lf 10200743941) (lf 14966579351) (lf 14966579351)) (lf 8389107757) (lf 118211661586583) (lf 140754200363224))) (node (node (node (lf 110512261243017) (lf 3326231) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 17046683665) (lf 128104447402149) (lf 128104447402149)) (lf 8412670172895966150788) (lf 106993846205060452603936802)) (node (node (lf 1677893651) (lf 3162439) (lf 1677893651) (lf 1677893651)) (node (lf 3154468903) (lf 139652607492186) (lf 3154468903) (lf 3154468903)) (lf 12175256455500821782594) (lf 66527500738633)) (node (node (lf 10404369013426501156891) (lf 3195245) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 991289) (lf 5839151123) (lf 139104127639725)) (node (node (lf 2885984291) (lf 15435874309) (lf 2885984291) (lf 2885984291)) (lf 11732696719070832476190) (lf 136903761928345) (lf 140754468831420))) (node (node (node (lf 1679533) (lf 3227941) (lf 1679533) (lf 1679533)) (node (lf 58827026554915) (lf 116559507521576) (lf 58827026554915) (lf 58827026554915)) (lf 127008023060679) (lf 55531981545509)) (node (node (lf 1237015) (lf 3211601) (lf 1237015) (lf 1237015)) (lf 3288703017) (lf 5436448843) (lf 15638241481)) (node (node (lf 2214830107) (lf 3252619) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051498) (lf 186922681647172) (lf 13503516619794991923246)) (node (node (lf 15235113123) (lf 11274616839) (lf 15235113123) (lf 15235113123)) (lf 1441185969646010416) (lf 121510733439131) (lf 141304359002361)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 15235342531) (lf 1135028616360984732)) (node (node (lf 401425) (lf 3244337) (lf 401425) (lf 401425)) (node (lf 1053944579064422562) (lf 117661166649416) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12101532526851584983048) (lf 1062975421309026468)) (node (node (lf 13745439023113) (lf 3539291) (lf 13745439023113) (lf 13745439023113)) (lf 4094058533) (lf 7449747535) (lf 13355938164155175485482)) (node (node (lf 2080595991) (lf 3441023) (lf 2080595991) (lf 2080595991)) (lf 4094124077) (lf 1761367) (lf 15168323762))) (node (node (node (lf 73735) (lf 3326223) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 14630469649) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117111478853827) (lf 23622975520)) (node (node (lf 82814444134824463330082835) (lf 3408193) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686309) (lf 119861129461846) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769540) (lf 127558852821158)) (node (node (lf 7969822190145161576596) (lf 3408231) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819259559) (lf 114912858317001) (lf 68726792429613)) (node (node (lf 2214846489) (lf 12482723845) (lf 2214846489) (lf 2214846489)) (lf 103916332482716) (lf 972895731106496662) (lf 1153058409375531192))) (node (node (node (lf 368669) (lf 3473689) (lf 368669) (lf 368669)) (node (lf 97318121808009) (lf 109961363914776) (lf 97318121808009) (lf 97318121808009)) (lf 56629748359235) (lf 15369789603)) (node (node (lf 46731190542357) (lf 3375433) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 138553766936676) (lf 7449468967) (lf 7449468967)) (lf 129206509478091) (lf 13282196222757367775272)) (node (node (lf 102814874558611) (lf 3162479) (lf 102814874558611) (lf 102814874558611)) (lf 3825541145) (lf 14430150867) (lf 16980484301)) (node (node (lf 3422871587) (lf 16643981317) (lf 3422871587) (lf 3422871587)) (lf 140200551866543) (lf 1117012018962432152) (lf 2089087))) (node (node (node (lf 647199) (lf 3326247) (lf 647199) (lf 647199)) (node (lf 10994736874783114616866) (lf 126455112319016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023109831) (lf 13134568226422340206660)) (node (node (lf 10256524826167014998022) (lf 3375445) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11879686313) (lf 7315529805) (lf 128108474212521)) (node (node (lf 4093911069) (lf 3449251) (lf 4093911069) (lf 4093911069)) (lf 105016045559979) (lf 121510599237843) (lf 17248919729)) (node (node (lf 55528088969251) (lf 13422362631) (lf 55528088969251) (lf 55528088969251)) (lf 1441184869865881632) (lf 122610245001371) (lf 141304291885304))))) (node (node (node (node (node (lf 155655) (lf 3227907) (lf 155655) (lf 155655)) (node (lf 6778331173) (lf 14362402902) (lf 6778331173) (lf 6778331173)) (lf 5033746499) (lf 990912328639266970)) (node (node (lf 1695889) (lf 3506473) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 109963645616186) (lf 102815948431523) (lf 102815948431523)) (lf 8486466157489704943750) (lf 130307766132963)) (node (node (lf 118207768879251) (lf 3539285) (lf 118207768879251) (lf 118207768879251)) (lf 417811) (lf 15906480331) (lf 9150634525732254580904)) (node (node (lf 14832345243) (lf 3219847) (lf 14832345243) (lf 14832345243)) (lf 105015911276715) (lf 117112149942421) (lf 129757943038128))) (node (node (node (lf 873787397950718084) (lf 3178765) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 10201735192) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 46734143692867) (lf 140202699612319)) (node (node (lf 1712273) (lf 3424565) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 136352864600136) (lf 3288703013) (lf 3288703013)) (lf 110514274869385) (lf 61029808365639)) (node (node (lf 101715094462613) (lf 3490145) (lf 101715094462613) (lf 101715094462613)) (lf 1387141674337452068) (lf 14027448519) (lf 129758144512170)) (node (node (lf 10805829783) (lf 1105925) (lf 10805829783) (lf 10805829783)) (lf 68723570860077) (lf 1540278906820018198) (lf 206716307046456))) (node (node (node (lf 1237127) (lf 3227925) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 15436226662) (lf 57727649128485) (lf 57727649128485)) (lf 117111747322053) (lf 6778806339)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 138552827412566) (lf 15906349229) (lf 15906349229)) (lf 8560262142083443753096) (lf 1908841)) (node (node (lf 32437673631771) (lf 3178857) (lf 32437673631771) (lf 32437673631771)) (lf 104465954128022) (lf 1728595) (lf 16980484331)) (node (node (lf 270365) (lf 14228168788) (lf 270365) (lf 270365)) (lf 4228341807) (lf 119311441764505) (lf 25502392380))) (node (node (node (lf 1417361) (lf 3244315) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 126454038577176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687883331) (lf 15772442787)) (node (node (lf 117108257235091) (lf 3539273) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (lf 129206509461699) (lf 16712016103)) (node (node (lf 120409073901723) (lf 3482023) (lf 120409073901723) (lf 120409073901723)) (lf 16711622825) (lf 14430134467) (lf 69826438324327)) (node (node (lf 11476967587) (lf 17046741118) (lf 11476967587) (lf 11476967587)) (lf 4228358201) (lf 190221619183642) (lf 210015244632126)))) (node (node (node (node (lf 548883) (lf 3326211) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 15301927012) (lf 125905424130211) (lf 125905424130211)) (lf 97322144410151951708749891) (lf 121510733455517)) (node (node (lf 1433759) (lf 3244331) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 125356808634426) (lf 129204361715875) (lf 129204361715875)) (lf 44535120453641) (lf 130307497681061)) (node (node (lf 10671546515) (lf 3473751) (lf 10671546515) (lf 10671546515)) (lf 1466531) (lf 14832738501) (lf 61030211084331)) (node (node (lf 14832345237) (lf 3441021) (lf 14832345237) (lf 14832345237)) (lf 855787295844221098) (lf 121510330671253) (lf 811091))) (node (node (node (lf 303109) (lf 3293453) (lf 303109) (lf 303109)) (node (lf 11745435815) (lf 12483436602) (lf 11745435815) (lf 11745435815)) (lf 55531042021443) (lf 1004422578034032798)) (node (node (lf 3422724115) (lf 3359035) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 119860995244116) (lf 7315234853) (lf 7315234853)) (lf 119310502125705) (lf 13208337187768711561254)) (node (node (lf 119307280507017) (lf 3375461) (lf 119307280507017) (lf 119307280507017)) (lf 1387141674337337364) (lf 14966972615) (lf 1941613)) (node (node (lf 12819095707) (lf 1187845) (lf 12819095707) (lf 12819095707)) (lf 1024061) (lf 122610110881943) (lf 141303956185273))) (node (node (node (lf 79790579942186610048679940) (lf 3211543) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826477860678582280) (lf 16644186232) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7822338331541218279556) (lf 6913024035)) (node (node (lf 14161240211) (lf 3195205) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 128657491050586) (lf 3288719399) (lf 3288719399)) (lf 58829174300739) (lf 66527500755017)) (node (node (lf 50031738707987) (lf 3441003) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 5704933395) (lf 130307900350669)) (node (node (lf 88521156264080) (lf 14630821978) (lf 88521156264080) (lf 88521156264080)) (lf 8523341855) (lf 136903762026697) (lf 141304224653501))) (node (node (node (lf 1679493) (lf 3391779) (lf 1679493) (lf 1679493)) (node (lf 25841543503907) (lf 139648178307096) (lf 25841543503907) (lf 25841543503907)) (lf 127007083520195) (lf 57731139264549)) (node (node (lf 7822122132367603810436) (lf 3260747) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 138555109113976) (lf 1450033) (lf 1450033)) (lf 1053955576194228418) (lf 136904835915945)) (node (node (lf 981886983952629915) (lf 3473779) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 8043744303020015894674) (lf 69826438324271)) (node (node (lf 12013854883) (lf 1187975) (lf 12013854883) (lf 12013854883)) (lf 4228259873) (lf 122610379350219) (lf 140754602934462)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 1026913085091496068) (lf 15704580202) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 15235326147) (lf 139103053717661)) (node (node (lf 1187857) (lf 3522861) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 138550948364346) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 57729796874249) (lf 1062977070778040516)) (node (node (lf 7895918115861830975622) (lf 3391835) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094107699) (lf 1695823) (lf 13355938164705535475786)) (node (node (lf 2214846491) (lf 3359103) (lf 2214846491) (lf 2214846491)) (lf 855786745484361882) (lf 972894631594852500) (lf 1859795))) (node (node (node (lf 1351813) (lf 3244303) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 14228267092) (lf 127005338427555) (lf 127005338427555)) (lf 55531042086981) (lf 2883664)) (node (node (lf 5570224147) (lf 3277119) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 136353669906516) (lf 11611234469) (lf 11611234469)) (lf 114912455598217) (lf 128108608413863)) (node (node (lf 119309428072601) (lf 3506533) (lf 119309428072601) (lf 119309428072601)) (lf 12819308711) (lf 5436465225) (lf 68726792478797)) (node (node (lf 14966841503) (lf 10201636888) (lf 14966841503) (lf 14966841503)) (lf 8389107741) (lf 122609976533143) (lf 140754200363192))) (node (node (node (lf 6198790635083801870468) (lf 3375385) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222823) (lf 17046839422) (lf 101716705222823) (lf 101716705222823)) (lf 8412670172896167501956) (lf 15504023779)) (node (node (lf 46730922074131) (lf 3211591) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243499) (lf 126459138850916) (lf 4228243499) (lf 4228243499)) (lf 12175328513094859710530) (lf 66527500738601)) (node (node (lf 87421711769747) (lf 3244397) (lf 87421711769747) (lf 87421711769747)) (lf 3825541145) (lf 6107586627) (lf 16980484325)) (node (node (lf 3422855203) (lf 15436128358) (lf 3422855203) (lf 3422855203)) (lf 12819325103) (lf 1117012018962530504) (lf 140754468700348))) (node (node (node (lf 918828892453732484) (lf 3211559) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831894059) (lf 117659019165736) (lf 58827831894059) (lf 58827831894059)) (lf 118211393151171) (lf 59930430971941)) (node (node (lf 47830433718291) (lf 3260753) (lf 47830433718291) (lf 47830433718291)) (lf 11215841098488869093392) (lf 5167996997) (lf 15638241449)) (node (node (lf 1946378261) (lf 3375481) (lf 1946378261) (lf 1946378261)) (lf 11584834534455804051482) (lf 186922681647124) (lf 13503584176538449985582)) (node (node (lf 8338730055520019054755) (lf 11275395112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1441185969646010400) (lf 121510733373595) (lf 17249067261)))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 16912539772) (lf 56627600613411) (lf 56627600613411)) (lf 14161633475) (lf 122610245099727)) (node (node (lf 663569) (lf 3260721) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 119860189937736) (lf 1417261) (lf 1417261)) (lf 12101532530700077023240) (lf 1062977070777794724)) (node (node (lf 10330428900450345598996) (lf 3318163) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 4094058517) (lf 5302214727) (lf 130307900334283)) (node (node (lf 4228112411) (lf 3473791) (lf 4228112411) (lf 4228112411)) (lf 8389107771) (lf 47834326425623) (lf 2039929))) (node (node (node (lf 188423) (lf 3490067) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 14630920282) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 23622975520)) (node (node (lf 10134659219) (lf 3440961) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 125358687682646) (lf 12685025453) (lf 12685025453)) (lf 7969930299079227113608) (lf 1044962122311188646)) (node (node (lf 7969822186296669536392) (lf 3424615) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819259543) (lf 14027448525) (lf 13429720636300764741676)) (node (node (lf 2214846489) (lf 12483338298) (lf 2214846489) (lf 2214846489)) (lf 138551150198956) (lf 999917878962077846) (lf 1153058409375531192))) (node (node (node (lf 630813) (lf 3490073) (lf 630813) (lf 630813)) (node (lf 101716705222793) (lf 116558433779736) (lf 101716705222793) (lf 101716705222793)) (lf 47834058006599) (lf 15772475619)) (node (node (lf 5704458261) (lf 3408201) (lf 5704458261) (lf 5704458261)) (node (lf 7449600047) (lf 139653278580836) (lf 7449600047) (lf 7449600047)) (lf 120410282221763) (lf 15638257893)) (node (node (lf 120407060603027) (lf 3244399) (lf 120407060603027) (lf 120407060603027)) (lf 8120639529) (lf 14698586323) (lf 16980484269)) (node (node (lf 3422904355) (lf 16644087928) (lf 3422904355) (lf 3422904355)) (lf 140200551866527) (lf 1117012018828214424) (lf 25636626542))) (node (node (node (lf 647215) (lf 3375401) (lf 647215) (lf 647215)) (node (lf 10994736881380318609451) (lf 128654135607336) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7896134315035445444742) (lf 13134568226422340206628)) (node (node (lf 10256777031044749778950) (lf 3391829) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 797232803100295312) (lf 7315497029) (lf 16712016073)) (node (node (lf 4093878293) (lf 3473785) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 119311307530437) (lf 17248886993)) (node (node (lf 3020202019) (lf 13422878792) (lf 3020202019) (lf 3020202019)) (lf 1597507) (lf 120410684874907) (lf 3162371))))) (node (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 6778363941) (lf 14630469639) (lf 6778363941) (lf 6778363941)) (lf 5570617411) (lf 999919527894007962)) (node (node (lf 1302663) (lf 3522857) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 116560715481146) (lf 129204227498147) (lf 129204227498147)) (lf 1646665) (lf 128108474425541)) (node (node (lf 10671562903) (lf 3359063) (lf 10671562903) (lf 10671562903)) (lf 3959840803) (lf 14027432133) (lf 1925227)) (node (node (lf 10805813397) (lf 3375485) (lf 10805813397) (lf 10805813397)) (lf 105015911276699) (lf 121510599237829) (lf 140753327751344))) (node (node (node (lf 1089541) (lf 3195149) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 11274616849) (lf 96218610196643) (lf 96218610196643)) (lf 55530236715075) (lf 140202699579599)) (node (node (lf 1204243) (lf 3473717) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 138551887888456) (lf 4094042157) (lf 4094042157)) (lf 119311039013063) (lf 61029808136231)) (node (node (lf 119307280507029) (lf 3514795) (lf 119307280507029) (lf 119307280507029)) (lf 1387141674337452052) (lf 14966989007) (lf 129758144315562)) (node (node (lf 12819112095) (lf 1089543) (lf 12819112095) (lf 12819112095)) (lf 68723570860061) (lf 188022327394326) (lf 206716307046456))) (node (node (node (lf 1368199) (lf 3277077) (lf 1368199) (lf 1368199)) (node (lf 89462576903014139050622984) (lf 15704342545) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125907840344261) (lf 6778806307)) (node (node (lf 12013723795) (lf 3391811) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488486564) (lf 139652339056726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1663051) (lf 66527500755045)) (node (node (lf 50029725442067) (lf 3342697) (lf 50029725442067) (lf 50029725442067)) (lf 101167016493206) (lf 5839167571) (lf 15906726093)) (node (node (lf 270361) (lf 14362001413) (lf 270361) (lf 270361)) (lf 4228341791) (lf 136903762043081) (lf 208915598770236))) (node (node (node (lf 1679505) (lf 3277083) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 128653061865496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687948871) (lf 8634112179769926238370)) (node (node (lf 117108525670547) (lf 3162443) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 136355146301546) (lf 12819226795) (lf 12819226795)) (lf 129207314800843) (lf 15638257865)) (node (node (lf 120409073868947) (lf 3359091) (lf 120409073868947) (lf 120409073868947)) (lf 16711622809) (lf 14430134419) (lf 61030076833871)) (node (node (lf 12013838499) (lf 139271) (lf 12013838499) (lf 12013838499)) (lf 4228358193) (lf 190221619118106) (lf 141304358756543)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 15435874311) (lf 125905692565667) (lf 125905692565667)) (lf 13356277955) (lf 139103053766861)) (node (node (lf 1695903) (lf 3260715) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 126456320278586) (lf 129205167055019) (lf 129205167055019)) (lf 57729796874309) (lf 130307766132933)) (node (node (lf 118208171532435) (lf 3490135) (lf 118208171532435) (lf 118208171532435)) (lf 1466515) (lf 15906480325) (lf 59930565173323)) (node (node (lf 14832607389) (lf 3473789) (lf 14832607389) (lf 14832607389)) (lf 855787295844221082) (lf 990910679573217476) (lf 811059))) (node (node (node (lf 565253) (lf 3326221) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 13422362641) (lf 127005338443943) (lf 127005338443943)) (lf 46734412161093) (lf 1144036915530088606)) (node (node (lf 5570207763) (lf 3391803) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 125358553464916) (lf 7315365933) (lf 7315365933)) (lf 128106595147913) (lf 13208364209366475784230)) (node (node (lf 119309428007063) (lf 3391845) (lf 119309428007063) (lf 119309428007063)) (lf 12819308723) (lf 999913480378728646) (lf 68726792478821)) (node (node (lf 14966579355) (lf 1089553) (lf 14966579355) (lf 14966579355)) (lf 8389107757) (lf 119311441649815) (lf 141303956054201))) (node (node (node (lf 79791760533807327459983364) (lf 3227927) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678565896) (lf 16912449553) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8412634141899923931268) (lf 7181459523)) (node (node (lf 7748434236364146507923) (lf 3227973) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 136354072559706) (lf 4228259887) (lf 4228259887)) (lf 58829979639883) (lf 66527500754985)) (node (node (lf 10404224882845128286226) (lf 3457387) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 466985) (lf 6107619411) (lf 130307900350637)) (node (node (lf 1335331) (lf 15301640197) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 119311307448473) (lf 141304224522429))) (node (node (node (lf 1417373) (lf 3522851) (lf 1417373) (lf 1417373)) (node (lf 58827026571307) (lf 102265856147496) (lf 58827026571307) (lf 58827026571307)) (lf 118211393167559) (lf 59930162520133)) (node (node (lf 954848892909928580) (lf 3342667) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 26941189365801) (lf 139654620758136) (lf 26941189365801) (lf 26941189365801)) (lf 1053962173398221003) (lf 128108608430249)) (node (node (lf 981886983818403986) (lf 3506547) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064487963) (lf 1744981) (lf 69826438291535)) (node (node (lf 15235080355) (lf 10200743943) (lf 15235080355) (lf 15235080355)) (lf 4094107681) (lf 122610379350171) (lf 140754602934462)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 16643981319) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13624729795) (lf 995415378645057692)) (node (node (lf 139273) (lf 3178801) (lf 139273) (lf 139273)) (node (lf 1053944579064430763) (lf 139650460008506) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101532530700077023300) (lf 1062977070778040484)) (node (node (lf 1253401) (lf 3440987) (lf 1253401) (lf 1253401)) (lf 3825623077) (lf 5436465227) (lf 13355938164705535475754)) (node (node (lf 2214846487) (lf 3383707) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 990909030104334484) (lf 1859763))) (node (node (node (lf 1613957) (lf 3260687) (lf 1613957) (lf 1613957)) (node (lf 15503515811) (lf 14362001425) (lf 15503515811) (lf 15503515811)) (lf 97926090784102505085681668) (lf 2883616)) (node (node (lf 3422773267) (lf 3350935) (lf 3422773267) (lf 3422773267)) (node (lf 12684992683) (lf 138552693194836) (lf 12684992683) (lf 12684992683)) (lf 128107668906181) (lf 127008828350631)) (node (node (lf 6789122479188201341064) (lf 3539301) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819308695) (lf 5436448841) (lf 68726792478765)) (node (node (lf 8191210140627843104918) (lf 11274616837) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 999917878962176198) (lf 140754200232120))) (node (node (node (lf 7379382255801213173892) (lf 3408153) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 92369177608216) (lf 128105521160359) (lf 128105521160359)) (lf 1630279) (lf 15772459235)) (node (node (lf 5704425491) (lf 3227975) (lf 5704425491) (lf 5704425491)) (node (lf 7449468971) (lf 128658162139236) (lf 7449468971) (lf 7449468971)) (lf 12175328519692063703115) (lf 57731139051561)) (node (node (lf 102815008792731) (lf 3309933) (lf 102815008792731) (lf 102815008792731)) (lf 8120639529) (lf 6107586579) (lf 15906676941)) (node (node (lf 6644080675) (lf 15704342533) (lf 6644080675) (lf 6644080675)) (lf 12819325087) (lf 977398781112287384) (lf 139104060407996))) (node (node (node (lf 647175) (lf 3227943) (lf 647175) (lf 647175)) (node (lf 58827831861283) (lf 119858042454056) (lf 58827831861283) (lf 58827831861283)) (lf 127007486173379) (lf 57731139018789)) (node (node (lf 47830836387863) (lf 3342673) (lf 47830836387863) (lf 47830836387863)) (lf 11879702701) (lf 7315497035) (lf 136904835899593)) (node (node (lf 4093878299) (lf 3408249) (lf 4093878299) (lf 4093878299)) (lf 11584825526706189451290) (lf 1531270608053633044) (lf 17248919785)) (node (node (lf 1351717) (lf 12482723847) (lf 1351717) (lf 1351717)) (lf 1441185969645944864) (lf 122610245066955) (lf 17249067257)))) (node (node (node (node (lf 1335443) (lf 3211529) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 17046683655) (lf 56628003282983) (lf 56628003282983)) (lf 15235375299) (lf 140202699612375)) (node (node (lf 1187977) (lf 3309873) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 125357748158536) (lf 3288703019) (lf 3288703019)) (lf 12101532530700077006856) (lf 1892455)) (node (node (lf 10330428896601853558792) (lf 3375457) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3422855189) (lf 7449731147) (lf 130307900334251)) (node (node (lf 4228112407) (lf 3506559) (lf 4228112407) (lf 4228112407)) (lf 4094124077) (lf 188022327492678) (lf 25233924200))) (node (node (node (lf 319495) (lf 3522835) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 15301640209) (lf 26940786663461) (lf 26940786663461)) (lf 117111747289283) (lf 1859683)) (node (node (lf 10403094675) (lf 3473729) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 126458199326806) (lf 15906250925) (lf 15906250925)) (lf 8560226109437932765320) (lf 1044962122311188646)) (node (node (lf 7969822190145161576584) (lf 3457383) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12013854871) (lf 14027448521) (lf 13429788191944845393964)) (node (node (lf 270367) (lf 13422362629) (lf 270367) (lf 270367)) (lf 138551150198940) (lf 999917328870719638) (lf 2072701))) (node (node (node (lf 630829) (lf 3522841) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 117657945423896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630151028807) (lf 15504007363)) (node (node (lf 5704491029) (lf 3424585) (lf 5704491029) (lf 5704491029)) (node (lf 11879702699) (lf 128658296356966) (lf 11879702699) (lf 11879702699)) (lf 129206375243971) (lf 136904835916005)) (node (node (lf 120409073885339) (lf 3285391) (lf 120409073885339) (lf 120409073885339)) (lf 8120639513) (lf 14295916739) (lf 139104127590605)) (node (node (lf 6644129827) (lf 16912449541) (lf 6644129827) (lf 6644129827)) (lf 17114325167) (lf 1794139) (lf 210015244632126))) (node (node (node (lf 9961593105864873607174) (lf 3408169) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 96218878664867) (lf 136350717116456) (lf 96218878664867) (lf 96218878664867)) (lf 8486430125394151096454) (lf 13134550210374361710628)) (node (node (lf 10256777031044682629126) (lf 3424597) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1466419) (lf 14027432139) (lf 16712016041)) (node (node (lf 10805813403) (lf 3506553) (lf 10805813403) (lf 10805813403)) (lf 103916399648939) (lf 119311307530389) (lf 17248886961)) (node (node (lf 6778298403) (lf 14227767303) (lf 6778298403) (lf 6778298403)) (lf 4765294659) (lf 999920078253867210) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3260675) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 14630838362) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6644359235) (lf 121510733455565)) (node (node (lf 1433735) (lf 3162411) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 117660227125306) (lf 129205167038635) (lf 129205167038635)) (lf 44535120453701) (lf 128108474425509)) (node (node (lf 118208171548823) (lf 3408215) (lf 118208171548823) (lf 118208171548823)) (lf 3959840787) (lf 14832771277) (lf 61030211084387)) (node (node (lf 14832378013) (lf 3391869) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 121510599237781) (lf 140753059315888))) (node (node (node (lf 73733) (lf 3244301) (lf 73733) (lf 73733)) (node (lf 11342766243) (lf 11275477032) (lf 11342766243) (lf 11342766243)) (lf 46734412128323) (lf 140202699579551)) (node (node (lf 1543675923) (lf 3506485) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 139651399532616) (lf 7315267629) (lf 7315267629)) (lf 114912455614601) (lf 13208364209916567371846)) (node (node (lf 119307817394327) (lf 3539297) (lf 119307817394327) (lf 119307817394327)) (lf 1387139474911428628) (lf 13893198023) (lf 1062978719843958954)) (node (node (lf 14966595743) (lf 1106053) (lf 14966595743) (lf 14966595743)) (lf 499757) (lf 1540278906820018198) (lf 206716307046456))) (node (node (node (lf 1630343) (lf 3293461) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582308) (lf 15704662122) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125908377215173) (lf 7181492323)) (node (node (lf 14161207443) (lf 3490115) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (lf 50032947060803) (lf 57731273498697)) (node (node (lf 50031738724379) (lf 3359083) (lf 50031738724379) (lf 50031738724379)) (lf 104465954029718) (lf 6107603027) (lf 15906726061)) (node (node (lf 88521290514576) (lf 14362386518) (lf 88521290514576) (lf 88521290514576)) (lf 8523341883) (lf 119311441666201) (lf 208915598770236))) (node (node (node (lf 1286277) (lf 3408159) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034107016) (lf 136349643374616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98531217785703672605851654) (lf 1876069)) (node (node (lf 117108525703317) (lf 3195211) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 138554169589866) (lf 12819226791) (lf 12819226791)) (lf 129207314768067) (lf 15638257833)) (node (node (lf 837756402579759250) (lf 3391859) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 14698569923) (lf 61030076833839)) (node (node (lf 15235063971) (lf 1187847) (lf 15235063971) (lf 15235063971)) (lf 4228358177) (lf 1558295504352788506) (lf 17181958366)))) (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692598437) (lf 15436144742) (lf 125905692598437) (lf 125905692598437)) (lf 13624713411) (lf 139103053766813)) (node (node (lf 1695919) (lf 3309867) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 128655343566906) (lf 129205167022243) (lf 129205167022243)) (lf 44535120437257) (lf 130307766132901)) (node (node (lf 14429642899) (lf 3539287) (lf 14429642899) (lf 14429642899)) (lf 12550824099) (lf 15906611405) (lf 59930564976683)) (node (node (lf 8117414157133615939732) (lf 3506557) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 8117540287063797563540) (lf 679987))) (node (node (node (lf 1122437) (lf 3162383) (lf 1122437) (lf 1122437)) (node (lf 15503532199) (lf 13422960712) (lf 15503532199) (lf 15503532199)) (lf 55530505183301) (lf 1144036915530023070)) (node (node (lf 1812127763) (lf 3440955) (lf 1812127763) (lf 1812127763)) (node (lf 90673421238059478307651620) (lf 126458065109076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119311039013061) (lf 128108608643271)) (node (node (lf 119307280490633) (lf 3424613) (lf 119307280490633) (lf 119307280490633)) (lf 12416606375) (lf 1712209) (lf 59930565189709)) (node (node (lf 12819095703) (lf 1187973) (lf 12819095703) (lf 12819095703)) (lf 8389107741) (lf 122609976631447) (lf 136904835801273))) (node (node (node (lf 79791760605864921497911300) (lf 3277079) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 16912621692) (lf 97318121824421) (lf 97318121824421)) (lf 8412670170696942895236) (lf 7181459491)) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 138553095848026) (lf 7449485359) (lf 7449485359)) (lf 58829979607107) (lf 57731273269289)) (node (node (lf 10404368998033204142098) (lf 3178861) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 466969) (lf 5839151171) (lf 139104127639757)) (node (node (lf 2617548835) (lf 15301910628) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 136903762026649) (lf 140754468831452))) (node (node (node (lf 1679517) (lf 3178789) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 109962437656616) (lf 58827831877675) (lf 58827831877675)) (lf 127007486189767) (lf 59930162520101)) (node (node (lf 954848893111279748) (lf 3178833) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 3288719401) (lf 139654889193596) (lf 3288719401) (lf 3288719401)) (lf 1679437) (lf 16712016101)) (node (node (lf 1286173) (lf 3539315) (lf 1286173) (lf 1286173)) (lf 34638576115739) (lf 46734814781461) (lf 69826438291503)) (node (node (lf 12013887651) (lf 10201653272) (lf 12013887651) (lf 12013887651)) (lf 11806195463340117327904) (lf 121510733439179) (lf 17114579134)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 1026915284316102788) (lf 16644104312) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 14161600707) (lf 1135028616763637916)) (node (node (lf 270353) (lf 3211569) (lf 270353) (lf 270353)) (node (lf 1053944578930204834) (lf 116561655005256) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12101424440460528091144) (lf 1044961022799544484)) (node (node (lf 18143619768341) (lf 3490139) (lf 18143619768341) (lf 18143619768341)) (lf 3825623061) (lf 5436465223) (lf 13355929156955920744490)) (node (node (lf 4228128799) (lf 3408255) (lf 4228128799) (lf 4228128799)) (lf 499771) (lf 990910679573102740) (lf 1728691))) (node (node (node (lf 1105927) (lf 3293455) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 14362484822) (lf 15503581351) (lf 15503581351)) (lf 97926681079912863791333380) (lf 23622975520)) (node (node (lf 5570256915) (lf 3375425) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 139652204838996) (lf 15906218155) (lf 15906218155)) (lf 128106595131529) (lf 127558852821190)) (node (node (lf 7969714099905612644488) (lf 3359079) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416508055) (lf 12396576851988690042896) (lf 68726792429645)) (node (node (lf 1318945) (lf 11275378728) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 999917878962176150) (lf 136904768684216))) (node (node (node (lf 7379454313395251101828) (lf 3424537) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222821) (lf 102264782405656) (lf 101716705222821) (lf 101716705222821)) (lf 47833655337027) (lf 15369789635)) (node (node (lf 1946361877) (lf 3342663) (lf 1946361877) (lf 1946361877)) (node (lf 4228243495) (lf 136354743648356) (lf 4228243495) (lf 4228243495)) (lf 120410416455883) (lf 66527500509225)) (node (node (lf 120407194837147) (lf 3342701) (lf 120407194837147) (lf 120407194837147)) (lf 8120639513) (lf 102157552558725185994768402) (lf 15906676909)) (node (node (lf 2886000675) (lf 15704563818) (lf 2886000675) (lf 2886000675)) (lf 17114325179) (lf 1117012018962530456) (lf 1153060608667254972))) (node (node (node (lf 385055) (lf 3309863) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 125355600674856) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023044291) (lf 59930162274341)) (node (node (lf 47830836371475) (lf 3227987) (lf 47830836371475) (lf 47830836371475)) (lf 11879702697) (lf 5436448837) (lf 136904835899561)) (node (node (lf 2214830101) (lf 3424633) (lf 2214830101) (lf 2214830101)) (lf 11584834533905444192282) (lf 186922681532436) (lf 17248919761)) (node (node (lf 2751766563) (lf 12483354682) (lf 2751766563) (lf 2751766563)) (lf 1441185969377509408) (lf 122610245066907) (lf 17249050873)))) (node (node (node (node (lf 1597587) (lf 3227913) (lf 1597587) (lf 1597587)) (node (lf 10846892702916925472774) (lf 17046757502) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 8338874188302428700867) (lf 122610245099679)) (node (node (lf 1319057) (lf 3375413) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 126457259802696) (lf 3020251173) (lf 3020251173)) (lf 114912455614661) (lf 61029942616163)) (node (node (lf 10330428900450345598984) (lf 3408225) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3825508373) (lf 7449731143) (lf 129207851638955)) (node (node (lf 10551816850933027127318) (lf 3539327) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 4094124061) (lf 1540278906820018198) (lf 206716307046456))) (node (node (node (lf 581639) (lf 3178773) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 15302008932) (lf 22542605918217) (lf 22542605918217)) (lf 125907840311491) (lf 6913040483)) (node (node (lf 12013707411) (lf 3506497) (lf 12013707411) (lf 12013707411)) (node (lf 12684992677) (lf 128657222615126) (lf 12684992677) (lf 12684992677)) (lf 8560262138234951729288) (lf 127558852591782)) (node (node (lf 7969822190145161560200) (lf 3506535) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819161239) (lf 14027432137) (lf 13429788191944442740780)) (node (node (lf 2214830105) (lf 13422862408) (lf 2214830105) (lf 2214830105)) (lf 138551150084252) (lf 119311441764553) (lf 25502392428))) (node (node (node (lf 9887797121271134814212) (lf 3162395) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 119856968712216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687899719) (lf 15504007331)) (node (node (lf 83418980732527781374738436) (lf 3457353) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 136354877866086) (lf 11879702695) (lf 11879702695)) (lf 129207314784459) (lf 128108608659657)) (node (node (lf 102815008776339) (lf 3309935) (lf 102815008776339) (lf 102815008776339)) (lf 66524279021593) (lf 14295916691) (lf 139104127590573)) (node (node (lf 87650737709102135901454371) (lf 16912523388) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17114325151) (lf 50033349713947) (lf 25636626494))) (node (node (node (lf 1302673) (lf 3424553) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 138549740404776) (lf 102816082665643) (lf 102816082665643)) (lf 8486466154191170060422) (lf 13134568224772871192612)) (node (node (lf 87421443301523) (lf 3473749) (lf 87421443301523) (lf 87421443301523)) (lf 483379) (lf 13758980293) (lf 15638012073)) (node (node (lf 10537361557) (lf 3539321) (lf 10537361557) (lf 10537361557)) (lf 103916399648923) (lf 121510330785989) (lf 140753327947984)) (node (node (lf 3020234789) (lf 14228185172) (lf 3020234789) (lf 3020234789)) (lf 5033730115) (lf 999920078253867162) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xcac3c783ab13ba1fcc4f087df0fb6335c2ce819d07920f94366851f13512e9660c80f1174a335e60c80f1005600a4013879f12e625d44bd8819101e204c4c988a111020c9c5d4824905fa26e410c834917c70f041eb8be299ab1cac3494cd38dce1ae2663ccc71815334611a8344999f275439689cc972700b401386cb172533362e189c11832332e01680290f4231ec4ba4cc9979a25d2663c9010f3e20544be4cc5857e01ca654c9010cfe20544994c578cb61ada60cc9d918ae306464189b1187632a41a587b49987302c4e24cc184320d12654c5cf0b92270465489c49973206462ac9050b3930ee1a587b29833315c4ec8c3b069a306261dc34b190626c465c89c50f6e173c4e08c55075630ea65fcbc5130932e664189b1196f17243db4ca5994e1aaa62bc9d91972320c4d88cb7138a0d943d987b5194a173c62b4cb7990626c42e48cb70f6932f60d381c6997332e44ec4cbb8df61eda65cc7f713ba0eac65c4bad805600a41938ba905fa26e45d68342997300ac0148c68996f320c1b289b0996b0eac3e14cb38fbe32c65cc859c995f25e44844cad967a1672655c995120932a66058ca591fe204c4988ca4994f2dfc4954ca58d861b8c3778ca393a22eec4e64ca18cfe273264fc83512ba22ca4d4c9a90489327622f86a69937156c3cc4c998caa1e6264bc6550e821a525d2c6cd0dae2e944e84839805a00a42bb480d80fa203441c4c9587420dca649c7df1923264c40c8c8f923a18d2646c54d0bc5322e3ca8722991305943024c83869e320a643c8fb1312247a642c40d08f9320e0148027038a0484640c85718ff2044490863498fb1db43ed4c7b901e23ec2bb4c79838a048263bc165072531d63aa807298e725fc1248885902e2212638c7410f0521fe4bc887e98df2f144954c6d86c631ae37e87b698d30cac633cc630f852eee016802b17753196223869296271d645894c639606228a630c309071930ee61d8c0a98bf2c0c47e4c5d8c7e1a9a62dc45f18b318fc3554c579816270262ac7f713b9314e11786b898a30c241eb838c989f11b45c54c4d8c4a1f9a625c4710d6d312642d881512fa1e82623c635188b1f6c621cbc51239310661a8854987f0b9c0484c3d9022248261dc9010f8620544c74c39986a22e261bc5190fb530d64c488a098671b2c3d14c318dfa1eca617c989125930b64be8c2b924a216a614c6fb0f61309e206858c984b111c34b4c238ec61ab2610c4430b19307e408897690bf260442f4c1d92ee25e445d4c1b9306218260cc6fd1369305e3d08c15978e1f7a609c59d0a3e1f6a608c819181f264c3ef4c0d86120d0a605c02d0052301a604c6ef0f61301e2a28574980b0e6c3e14c0390262202600c791113e26544b24bff8c3613943024bfd8ebe01ca5fdc4770b792fe63e18bf792ea2fd64c4898697e7203c4c387c297e32f1444f4bef8b821eda5f6c5c10f692e36016802917192fae37187b097d317045f3c5590b712f962e287b097c71f7c4f04be197c22282454c81711512f864078bdf92ea1e825eec7530f112f6e4ba898911420c9a5ecc81512012f5e2ba8bd59262258c47f4bd3864e2f464808bcf924a229a5e6c98911f52f2e5a088a497931f745e3c973178b26544c94bc396fe25ca5e0cb510f452efe30e85bc977b11743534bbb8c7e19f25dcc99310322ede4b987a0976b268c0128bb3861a0c2c01149a9935200044d0807d044620cc5d8c97110e92ebe37787b2915720644554bad9356268c1ea83d301212eae37286be97530bfc5d3c02b00520c9a5d2c9bd174711c45c54ba1888e130a5cfc97d0932238640a88e0973b1fdc3d84b9b8b961ec25ccc90912f226625cbc4710d7923564b888d4972b191c3c84b9388be12625c8c54d171f11942ce4b8d8a8e15d25c5c5590b7e16e25c4c81912e61e8a5c3c7a3169f2d3c4504b8588e21ba42e286bd0f2616e25c1c865111b25744464b8185fe0e841914b7f932a24da5bec4310cf92dee31f867a96f3151c3c84b618a022d825bbc5590b8216da5bac2c904ed2dce1ff84f309a210dc472898111912dc634b86950a1a1d5c0394b6f8d2e1a54286844a96db0a3c3944b6b84521bac35e4947932a251a5b4c7f50fcd2d9e32f802296cb190438c4b6385120e4a5b0c5030f9d2d7e3cb837f0bfd2d7613f838e96b70f6c1ec809096b31fcc3f54b578ae21154210841e96ab19643cc4b538fe61f9a5a8c92d169f26244ba4b4d92c624f2584cb09001d2d2e19181f50d312d261ed86270fdd2d1e3f987e8968b06341c64b4382ca17fa5a0c81312612cfe2188570967b2cd44824b3b8e861c8259cc65b0f312cde3ff800e966b206447c4b15801e081458a4b338c1a01ca598c3b70e9d2cbe187831100452cb639187290586140c0394b2b8fe61f42594c7430fa92c9e3f987ce964b20c4591c05f10022092590c7fd01aa2c7e3fd800e963b198427387269637198433180229633037458bc00f162b017c3fd898110451d463a8882e96271d6c0394751930223ba3a7c7510e9e01ca588c4e50c4217f2587c79515e52c361d587c0961711c42da4b0980fa1ffc4c18830960f20c403e4b058f7e2c0e408898a960325944ca897295ff104c207872095fb0d8409e4afb8ac615940114af984521af257bc1090b712bd62388af3845e1af2578c6b50691) (ReplayFast.packedGroup 6 0x289a2bec57d125a203c4ba8d328afb1e6c6d281151b12291c32080a3013a020c03f80650cf619fc36186d30d8a1b442108a27148628bc6ae84bd0bae18c423585870afa13ac2fe4da5948e1cb45278da50fee36b65258dab86ba07143d08c7f98fe25da6d4c4eb0c09369e1e387de9b4b362c3958a470e5a1f445274da3878e36860e283f29b17362c5258395019e36241ab8d9f97c20caa6cec35d0f45362e08a8061135e362c51b85c101dd366e33f8d959262204c47f85769b170e5408a8061135e362c6ca872b1ad236662c380ee9b2f19943cc48c1933e0fcc40bc817118136561ca8d8b0fee0e540678d89148e19046c686c30cf624ac49888191026241445286fb145e36543718a429b2b117c2ce878f0651364e22f8d918ec61a9a6c7c395019e0d2c1954d8d814602843c34d8b9b12291c3208667014602840328063149e1d843968d7513162044497867b0d861e0a6c4c1f51b02292c6c58d891ad9362e6c08a4b04060d8c5134b358a8e2de42ba8b3512c93626050809d0dfa099a581cb03125d350e050809d1a85360633a880f12ea07d46c08a431b0f1b143ce4d8588be1aaa6c0cd810f460d2c1ad8d849b03028404e86c30da636045134d85944e028404e822f04b9360e3b186a89b03099c1a587a09aff08f41f84d7d885e19e26bdc42508ae12626bcc54f163d35de0e2811a9aeb1cb43e04d738b8e170c5178d29146535c62a4854b162d35be320872f086619e233ac6751adb080c5134d6b8dc61fdc3d94d1d932a214a06cc0a301423472069c9e71356024c06980d9162d35a63fb87ce9acf17142e08a2f086228ca6b2c81113321f7233ac675148607d4050809d0dce08bc1304d6387820d226b0c00f10e6357e4c187fe9abb028c04e86ed08e212f259bc1c507f12006400842b166d356e0e18b25964a01f26aac0a3014201940318d3d1aa71d843c14d4185520a8c1fc4675930e23ec0fa8a470cea35046aa87ad14961e744b988191326354c6acca5310eb1d8c3ed480580fa20cc4028875043d355e38c871509ea13426aac9870c82028404e825d04ce08643d48a4b0f3a25cc40c89370d521d8c5298d538fe6293c6a8c72d0f7d350647d80a3014219d46a08d4f8e561e126a6c81912e61e726a5c0d7064919d636286c70cea292c51785cb0b8a17445198a371446301e06d8c069a8324b40fa8a470c8219e46a28a4b06a2291c32081f51a8228bc2188a331a8a292c3d189771022248445d8973103224dc2128d4b0ec6294c6a686ab08be28dc2e18a230fd20f041eb8a2b038a0e5c1f94d4d8ec6294c3b381cf047622b445089e71356087c3f4887307820f5c4008a2b0ffe0bfc1cb8373001e02a41924d4b8d4e117c2438a370b86288c6a4c1c50c71351e0e2811e9a8b028404e86fd1a870d8c1334d418146028437f87869a7f0d4417f8397064534f605180a11a771fcc3c34d398dda1ada69bc22f069134d6411805e9a670d5c3d04d3187560d4468bcd170f852c1658289769a5f17142e88a37144634b62a28d2b81b615ca694c6d1086219e2693ccdd0cf134961818b1e9a470f041c54d2188aa108425e4b1f8ffa2c7a68fc45f0b39346668c897c9a3b1cac3c44ced814233b268dc0db131e34665ec85729a2f262c68ac81112ee1e82689c0db0649344621886791a1f2c144974d0d886219e4685cbd50ae12ffe2b08bfe9a1301f43b888371236257a683c26f04ea178c2f081470296133c2648b169a0b2f2c33d48e5930223921dec40f09fe11421ddc3bd00da0eea681c55b0bfd34063e987d119ff184c5894cfd845e099267dc5090a0a1a4a67cc2330d7133de5b084e899eb11e435b4cf38a16112a678c4770d6d33be285845099db018c03280a30ec21e22675caa70daa2b6a674c6c3006600d44df86cf0daa274c4e78ce78ca61a5a672c3530092048266dcccd153e1b5453c4ccd8d8e1b245374ccb8ac218142fe85bd0186183c0b34cbd8b6e12942de4b338c1e2cca650c5210f0d2f9e29e8786974b11bc35b4b938f26164a4d4c5c317cd22064d489b5183222041ad802d005600a43d08975101e2284496832b064e0e541d5878d13ba1f44395875319412bee37286b8935330641a88c8313620d8460c89a9137a2bec4e280f1005600a43d08b9312ea2744407822f11420d1417e832695f730641a88c831362333466d80f115f6115460c89a9137a03c45d28cca95f72bec2dc49a99832320c4d88cbd138a26a42e689c1181623ec4078ce392ea33861a887a099bb2d443ce49a9990626c402880f119b604f409d818518320d444d581c7011a26a265ec9ab01e2320c4d885c700a2336c09e813b030a009466e80ed0aca32f42db4cdf87820d0a66ecc831362014466d8c83136203c42e3813d0ab216dc0d3813b030a26ac0e34cdb99060d844d84cd992ea1e72440cc1906a2220257dc9a3004a1e5c57d8cd7844e0d12665c9d1045e11dc5da8344974b1b2c5d24be393322eb660f879c974b00b40138bac91bf258c46f4b9397261b2c5d24bad89322e9646f881312f61e72440cc191102332c4e0488191023064078802b00521e844b989751032203c4c988a1064e2ea417e89b917c60d0a4d4cbe101e22eb2440cc19190626c40158029004e0d844da8ba5138a1e844b9897512f620644078813120a264c4508881064e)) (q (ReplayFast.packedGroup 6 0x1c826d2ca2316af042409e481580ca018430c4491810601fc318806500c2186403f80830c5617ac5198a371b4a377c24888150616292c3ca89eb135e0c340118ce10a8a25cc4ba8819101e241447d8b570b39205640a830b0fe21ecc51b86ef147e34843ca808100c61fa43948383052120561b288149bb31d4c34a4d2f80c626bc0f28210902b28cc51185d506960bf469780db12022054453832506123762248cddf00fe020c31585ed092236926fdc131025a03326fac01d003e19926c0c9071312259a248c799146e28cc6c08a4b0fe237ec59c865316ce28fc0608491019a34843d9812d1be934863618d209bf728cc51b8545010627ac4d78a431bf6195c32c8483004637f451785d508be1674482881911f2370c0678101019937f605180a1013a1bd425e86890f1137ee5218a33146e28fc59e8a2f0df637ea59ec54508be10c42ce8b3d0ae137ee051809d1bf2106420984bc9bf3028c04e808313d601944d7848308a212f26fac0db144536065198a370f36174c67085450146027404089eb00c601844d7897312ea25dc40c880f1022241447d892d124216842ce8dc30ae218cc31a80f1014e1154067842107fa13dc0e180cd097a2c6c3618b67148637d414980230cae28fc6c08b7b0e562cac1dc8df787ae0e4a6faca4713ce26ac04981cd0cb2003c51f87fb1b021ff45bd88230e62017a5b3c9eb135e19745b34df38ca61e626f5c09f013a0d2c1ae813d1445378e36187869b4b28cc51b8deb1496378c04f809d1b56288c09e81370696033c6d287a0987b30f44bb4deb810601fc03280611bd618c43f886189bd737ac3da4df1872a1f0a656ccad1b8537be101832a9bd728dc041807f00ca018431886190fe21ec45198deb1bdb0d945114deb81b6370c47d880f10aa0d8c51381c519ca1bec5174de3946e28cc041807f00ca018407886310c3237ac52587f10f6a378c1a58a2301b6370c47d81c5101e215408d4deb946e03c42a285a11bd324146f3c8191bcb25cc6704de3813e027403089af02020d94076813e9bc3130c5174ddf80ca01842f486149bbb32ac4b94ddb8dae1e8a6ecc3971455375e03f8061019605a26e8c81901e237426eac137066a04fa6e8c9050b41373e05180a10e861e126e6c7f50f0d37066908667014602843c38dbd8146028403280630fee354a690cd89148e19046908a530df63744517867b1256206449b8d369a431ea46de87a91b12291c3208d210cf61cac3e786fb145e2df45198dc10af2373c2a68a3a9a4324ac40c86fb0dc628bc5218dcd0a8615142a68a331b9e28ea409c5450ae1124624886fb0922172c51985451b12291c32080a3013a03646ea88f911fe2064409890512621674690867e9bab172c6e18a329b97115425e4491945e124436186c70daa290c5138ca986c6372a248ca2f148e362432086670146028403280630922294c6e8867b1256206449b8d370f061e1c3fb8760892328bc248854d1476150c5238d89195228cc6e7c0c10cce01fc032806300c226bc3fa8dbb0ec218242ca87d3089a103c209801f0c061e641bf8166892312446e0cd89148e19046e08dcf14a6374433d892b103224144b289930b421e4407882fd0686374e1e087de9ba3291c05180a10e5603643d487849b9f37046c480a301421fd43d986e31486373440c892b1a9e2dea6e6c45f18a9370605180a10f5a1ebc3c34491948e36246548a330b9e288c32086c30d8e1b545218a2701b2370440c8853125619fc2488dcb069631e26e5c0a1013a33f26e0c90512ca16843c880f105fa08bc6cdc3630689036639680d8995319042a284310aea23fc40989310cfe2df439686c301b3036452740c19b12291c32080cf0182288c6548a4f1b3628cc6e085c90ba228dc5178545086215d447f8813126219fc5be86c301b31fdc06c4dc19496291c6c480c11446366c51986411b8228dc2e38a2f1b931b4466e8b7c9b83292c5238d890182288c6cd80cf0262028404e8dc10d861b4c3628a2719fa290a6e0ca330f3a36964ba880f11f6370a6cdc0cf1952293c32080a30142173c2e68587149628bc3688d7312e625d440c880f13262284496867b0e562c9c52987db0ec61e0c52186e7144e0d6c19583950fa935ce1a887a2995319043968ca91466173c2e68a4b145e1b446c54ca99952292c3df898b102223f44978dc31ae628da654cd9b0ba228dc51784311952370a060c66700ca018c6d280c10ec237046e3c6c31b8b028c05087829b8715142b94d9b8b82359c6cd8a329b83291c3208d89149e36fe687867a9b7b019403186670ec236ee05180a10f0936e64ba87a29b6f2c143d04db5901e261c3df4db3814202741a58cfc9b63291c32086671b161b0c6aa4d8b99ba19ea060c0c10fe6362a6cccb510cf5362e08a8d8b00c226bc6cc4b018f222c043d14d999b321f4a69bc6c30dc6364c52140c19a6e362c06080eb0fa536be11a86c09abb08d435e457d8da228ba075c06500c23572060ca470c82362408a8d8b1b4a34dc067808300fe019403089af0fa6161c51980eb003e030405e84eb0c0a18c42be8a4b1ace366a69bca531b4a033c6c48d37148d35762c386149a6f19043fb8a4b06ba07143d0897312ea25f440c880f102a264c496885b0fbe1f6c33d811b07820f1c3b186d301e228ac52183091a6e) (ReplayFast.packedGroup 6 0x53275fce171d550dbe755836f1c2d3af622f8ebb8b3a1a9c75bcb4d12152f1e051809d13d6020c26084c30872120a1b7ca4306de3ada388cbc70fb50dbe7578a4b1b7628fc3628eab01d628ec24887cd0f921fcc5298711146e0dbc33a47118e2238845c4cb890fbd3ade7578a4b148636ec51f86c51d56124475b8eb31d732f8c3ed4eb3814602843b187850e86291a757c4911d5e3acc75bc7e714a53ad61eb83b89d673aac75780eb1d621f6c4c98995123a1ed41b28e5e9d63028c05087851c2a1d0c5218763148d3abe3fb8eaa9d5b380c3ed4eab80c2019430b4ea98f7e262c753c97912121672752c13714453a8e05180a11d431cac3c14dbb80c201946dd86169d3f39343cf4e938d861b2c7494e9d872a2fe274dc3c106813a6636e86b89d2f1bd45d04e958ca61ada749cba1145d1ff61e083c70ff936ee0758a3b09223a0c5258dbb0f9a385c36d86f10de61fcc3618a43145e289c529835b0f4e25dc4b98979132a266448287df0e2228dc709c54d1a3d0dbe2a6897512ee25cc4c48979132a244c4cc836e8e230f0403f8061078e28ac184838d02d2375c06185b686df1c442f187df05fa05041e0836f1c252e86051809d17413a4622a859c9d1f2cbc1484e8d827e288a745c79d1d1333242b84e878106019401081e309d21c9a742c6f118c93a0e3a980a301421fdc37787889d0315642da4bcf92022f3c1924e7f878e1f726ddc7531b7539f64c48269115a0dc22b5c01d004215aa73dc39705fe0c92736c6410cf539963708692906720cc03e4d37960a1e7249ec6db0d251e96078813481d728ec248809f013a018403286150c2e03ac732893d026a0d2c3d28b5314a51e962e78a4b0b8628dc2e68a2f022a39b42a68d370fbe06743ed82db13ce024c70b86c30f4a25d44b98989132a244c48285e10bc6167428d80af1ce301f441a895d109e03e269bc999132625e44ca890912ee24742ce87a7091312243194b899712264a49ec4911ce2292c2e585c1145e28dc2a68e791c2a1fdc52980a30142290c22f859d1216258c49e8e170f0a1bbc3a18a3f148e18fc69b4e798fe21f9a73bc7531655378e05180a11bc539d64bb89791cd139ce71087a69ce3288c734897912ee19d470b4e6f8de6289a734c9211c1139960788e6514a639a4736c5c30b9e28dc525854d0b4224144868995124a24744b9899d0c6a1f7c70b86c307d21e9a734c0f1144639a451b854d0b4239ae4828995123a3822734c5c11496399e6d58a229ccb12445a94e63838a18d461e87a69b670d7c6d98a269cc31b0c69e4e5f9c12288a491c925124539762ac8b0a9caf0f5c72b4e5b803e05946d44e59897628ba72bc4910fdd39561d58d168f8f2fdc3e34e5388aa03c42d248198a861e62408ce4b0c691246248881910221fd45258d31149d393640789749023124452780a3014239345258d8d0d861b8c37786fd148628fc5138e530f86262c408892f0f0a1cac70d4e5389220eac5274e4d9c9a293a728c6cb0f39393605180a11c99393e1eb87e89c9b1e1c3c286750e562c12725ccab123919d6361879c892319d4248808300fe18243154e4987563912723c0a3013a1b0c36984c3088e28fa722ccbf0f85390e3df8e41997e1f6a71fc7bf0e5638f63fc87849bc3028c04e86c30da2378271dce39144538b648f880f901e261c65a46758cea20665298e2d149e020c03f806300c20efc1d587c3130a20644c987df07820f1c51583090c5e17b41c64e39838a38de1d58e358c6a1f0c719cbf5123d38c604f809d021238be1b2813c9c5b1244041807f0c1218ba715c6470d4d38a60a085e29c4f0c241c54e2587821fa2711c0cf1c45388604f809d06960d7451181090b8604f233ac06100ca187430b80a301421fcc33a87849b4b04244d4492d88aa2bda33ac06100ca187430b87f31b9e1cac3a98a3f1c42292c496809f013a19d46d58da49b630f9c31a492d9b1236c233ac06100ca187430b8753147e38843f98dcf148e19042488e170696292c39585590d861e7c3f48975101e24b433d8335065a16e43cc86af0cea35b637f8d6c9c430184032861d0c2e1fcc24885590b823882711c4210b2538863d886e30df61ed433a87e89c3f37d43cc4e1b84062dea33ac08313d60cd419685b90f32106423e449180ca018424886750c3a185233ac815092228cc032806114a618542f585ed0cea386c6e74e1d840619f270dce170d861d0c04080630f9a1fdc3928721149607c43ca879d052225cc1c68c0f90320f046074e198fb6379e6f389928ffb31845154675948e294c4f389ab012619d43ed87df05b61da43b18a431c2a292c670897512ee203c40888fb125a248431a819700fa20bc3fe88231c2e1b0c36d86e5147e28bc3208d6f08622df46948577055605dc02f4e17814602843c387c90f05385605180a10fee2f7637187868ceb028c0508993132e2064407892b12e6338452587f70cea28fc3778bdc8ceb028c05086410cea1b0c37d8a2f086238443c246758c821c1406c87b10cea359c33f4e13871a28aa708c72b0cf1383e051809d1c1b11c437485c50981382e2e287b69c13071431a4e0781b60c9a702c6fd144d380e4cc8e0192f224ea6ffc20306462f2c5be4dfd81b634643d14711922225944c985e10f221f6c262863d0e221c845234ddf8cb6))) (q (q (ReplayFast.packedGroup 6 0x182451985450b32028c04e8e8b0ffe108421885d7145e1b9426147ff86de03ac3048a330a8a15f4525879d1d1625d44bb8973084210cc218842b131225e44ca88fb114224844828573019e28bc52189e70146027c04e8093135616742d086330c6a115407880a70a2e05dc25e813508ce1bb41a588d3144e260c41287ff00be003c0ff83a706020c8a135c36f01d6182451985450afa292c51f826b1a9b361c65cccb912e509ae2be8a4b147e1b1413588159a9a2412135c36f08aa03ac304857d0b32292c40a85d3147e1b145198545014602746c38e8b12ea10842198989097a23ec2b98a4b147e361c4bb8979124225d44c4886b08c611942d086330c6a029c0de81c3090a18fc4f3809313561bfc29b8a2711de23c44c089830ff620bc412800f00fa017c10d81fd060209ac0ef4ded85fe0c8a62ac57117aa19f240aca3f102a28ca497c3d70691205636285451b0e3a2c4b98421132a359c62a457d81d620543048a331d0628fc1b7857d1486385c37d8b3d145d205640a892f0b9e288c71c8a4e925f03ac40a857d06de124449786ef1bda294c71dc7f50f6137b624880eb06de15f440a892f0dde290c52780a301421e0c3958741148e264e3b18e42925f293c2cc8a3f1326290c31f8e21145e117c4978ded0d4d388637d8bc69bdb24ec4bc89990fb62da45294dbb9aa2291a58dc72b0f7d24be2cc8a3f125e264e52186c30d8e36ea497cb6914a628fc521863f0b32028c050892f178e1e0c517872b08be1efc4c58985130e25e44ca8989121224ec4c9891f0b4a1aac3ef863501e208641e081c51bda0d1a497cb6914a61d8c5238a3f0ab6020403189af13d61bf45138b1b1d1e1cac3df898b12f224bc70d4b1b8df6156c4d789eb00ca2c6c330844d0b26038c71d4dbd84321aaa6ddcbc7145d359e051809d08aa117c72c4d218bde1e6268ec309069115f62be86e31c2d15f62be865b01d6124403080650c32156c3cc8bb30cb6139c3028dbb07121ca2638c0a3014231c2665c5cb1d2d2e7662f857091fb25e447e457d8dc615f4075806100ca2e7452787b10c32156c72487f514a61f7c6de83c70ca628ac597c3090f3115f62be8a4f00c2019430c85cf1c7524de4bc892e8afb0dbc2be8e1692632434492899d0fb515f636e8d21147d0dbe0758491146e15842be8a4b165e16f44988799067a0dbc52186e30d790dbe0758e210c1228cc51b857d149624dc2e48a230ac224c43cc89eb09222cbc03f80db135e0dbc52386471a3a28fc6c48cca9a3b38842be8e831495332e2e28a2f1ace1b1c6ca867c926328dc248857d149603ac2b08b2f0b7a24dc2e28a2f0b92288c7108609146618f46658a431d8a347432b89309d8b12440758a370ac22cbc2de89af13d6043c58d4d1d8ac216f46658a430c7a171451785c9144628cc04180651d8a3b1c498ca3f1ace1b1c6c4867d1262258c47f80db0aed332e041806516ce196c7624b2f946e15f452589370b8a38844f58083199610645974ccb81d628dc2b0849119961e62597cb2f08f924de2be8a4b1c4203ac51b8561092216dc49b87f10fd60cd43da493781d628dc2b084910afa292c2da84550b6e03c47108609146626bc4f58a531c62043c5118ccb0f3218f458d8a4716ce3b6452187b50f621d8c1a586c30d4e036c49b81c51a3a046a76cc57d14961fdc710485792f2215a665cccb1db22eca766cecd13353b6620a86049dab1c7c3024e21946e15f452580eb0ac2124403080650c3217045bb85b5021e3882765c6ef0f6d388652785c11c62158403089af13d6020c7658e210f6e1bec64280e90b2538865218061135e27ac041836301d2289c65a85931316108464289791d2e24bc51f88dd8c7e1b2470e485b92f223722beca3700c2019442d8e210af939762df8e5c9c43388430c457d8afa3b543cd87f89daf1b9c5134ed5949e028c05087a112ea26244c38d4f0f7d3b4e05180a11a9d3b460bc863497932f243ce4e8f8f321c8439184e703de3a3a597c0eb0ac212440408063135e27ac041806508ee3b4c3cc8b2f1b76181427587430e4607bc148485b81d628dc2b0849110b616f42db8ed108ee2ecc3cc8ed38d5e385a768c0eb0ac212444f580831da2171c23e8419082a1e6466586049da303ac304879b0bb612a470b485b81d618245198a3701e204245118d3306ba07144be892510b63b3e06d811a9d9b2d343534ecb8ac22d9c23b8ec997661e622bec49116a615f2763c9af13d6008c5d98b549d8b007c0618da88afb293c03080650c3215f4761c79d12ea26244c38e57980a395c515457d814602843618e9314861e0c761865b0d6e1d04238857d147d3b0e6aa86531d853a4e36286cb147e28bc2df8e929d87355407585610f32124436d8ec18fde0ce435c4eaf8e3e0e4a6ddc07f00c221825d9c9af13d62eca665c07f00c20c24430c30d02cd0dbe2b085bd021e0c241858ccb09ce008a075c06100ca18546dd8a3f1d5e292c0758491135e01941b78861146e156474085b708ee11c42268de10f3a25dc4bc8e691d7f04245114eab84060c9a430ceaf14963aac248836f16a6294c51d8dbb147e279c049854d1d7e1b0c3738a271d721e744ba897712e626244bc89951142244c4908999120a17842f186350fbe168428e80af033205c416d807d1062260c43082031a7e) (ReplayFast.packedGroup 6 0xfc2334437805a10da5b9c02d16e510d6016843496d7197c5b5404d804e0132025c027009514de04d8536809f009c0274f3d8dea382a718c2b31e79142605185089b9f17247184c718db631c2642c047190933ce3f98dce99df00d46794ca98dd632a25bac03519dd120e023848288f7011c23d447f808e11fa240c047090111f6023847c889f00d422740578082015a2a0c0a30a8103a601880e881db00c407642fb81420bea0e4c09f0391014e02080528397027c0e540558082015214ec29d16e9044e0218112889700d422540ef806203ba10bc033042d071e04f81c68473011411c4451806a1142226c0350899114e01a8452842b00cc10a42138066084a108c03304213cfe0188f3e930f13fc4c343bd806a0ef2437c6f70f6d1fee31f86490c96003c10387fb130221ba7bdc3091e213de60e2834f07e53dde0c686191eeb01c41df4f7389ca17f27b8c4e50e4d2e5623c86c092cf26244b38b949edf13943904f6d8a4a1e1a5d6c6d117593dae2728dde92ef26644bc89771b0d3da6272852c929b258c4a647c78f8e1e824a4c051027d228e4bc88a2906326244a448259eaa1da403e8831130620943df87350e66017a7b3c74b0e4213fc3494f65835a0e327b1c7450e8e01ca7b0c287071520be417807c9ebf0adc1494f5d8a161a62715c45f1c553d6e29786389eb306dc31d4f5785560c8a7aac3b30f853d4e06b83b3064920ae02f891b10553d462a6859c9e9f1e2c33c4f4d8f862fd44834f4b8c7e2ab264fcc9f00f9357e6af800e9917322c1c54f4980be10d441388cd92e223327a3c28d07153d161ca80cf0649232e478898311953d0e3808f418ba21eea484c54d12f224242d04f358e023cd279fc0bd02fe03b279ec1e304293cee2978455098107ae0f581e907153ce63ca86550cb20a4c1c54f3780a2174409e4f358ba21eda799c2e307251ee638085c50f713cc629b87518ea201f2797c28f07153cb638087b69e5707d412f4f298c3a1fba793c5610f313c8e22a8f229e4b058c0da4f238a5e12ea790c26907253c7e37b87b29e3b15345554f1b93321f6a222c4450d253c661c9838b03022cb278bc7490e4531d63ab8c749c3f032c70f4f158faa1dd43e948d193022342789c67b0d02190c21a4f11845e0d02787c23506913c362ad86090fa6340c785c5fd058606045b080729e131b2c22f879d1e0f37742d24d659316248476887c29abb197c6ae493b9aca24ea782c47b0a461e0a781c6130c2201ca77ec06f00e20ee277dc1b307c13bd63628ef38f3e2f0c3554ee987362a3a5b7cb6f1dbb00d434b45098a121502686c63f1a193b6617e87989d8f259c3c84e978b823bca5f4c4870c652de6105869492031fd44808b5b8c3a1f9a480cec70fea30a45f48b791202006400d89a714161bbc3a987b30f621f3c59585c1031a33cc74b83b50c2a3b9c283821104ae1e22480c7f50fd23b1c5f48b791dfa3b745ad8ee91d2e17042e48b2b0ea62b4c5638ad515162ab453085470c8e0bfc06d89010ae53b1e77e8edd0fea2d4c5f586e30fd2189c2d486bf187f011461f4be99dfa3b743fa874316561fa474b837916b61c9400d8cf696f33bf43fa8c291dba39645bc85c10f623bcc77486c30dfa0e547808ed917d23b1a5bcce591dfa1fd46148edd1dea1cac5958e971e023b6476389fb140e27fc21885470ae224064808b79124a25b277acefd0fea30a476e8ef51df63c061ec87e89df73b6477d8ec69deb1fd477a8eff8dfa360277ec62516a53bee72c8a0f13f6281c4ff86c71dbd3bd677485c10fea30a474b8b2b0e861cac76e8ef516a61b8c3f485a90f663be619986be9deb3bdc77a8b529def0f743f44ef58c4e189466d8e591db202444fd8a071dbe27fa774c7f518523a5c59587530e863b745f587b10d861bf43f387e90c3a18943138ef307ba024450789fb140e27cc5098a0b13fe080c32385471dd13bce2ac8d011de300c401a85929ddf2a145418a891ddb151c59f4c298b8a30a25f4c043008e27ec5f489f29dd7080c774c43118a93b9e377869a9db30bf417f8ed89dcb1f3c3c4818d1dc70aec1dc4e97872a3b743fa87e70fd218943138ee30f661ec42e085c90b8a0d8c1a583dd1d2e024417f89fb13e627fc4f78049038a036c0908c4106493b8e3fa8edd0fd21f9c3128627072a1b0c37186ef0df61bf41ee8e9701220bfc0218047141e27ec50589f30c7e2fa61a68dff17d227fa770c5590b82164276fc43116f219e45a0896a9dbb1fd42cc806100c60dbc3e983b91db71fd47274ed99d2e3b1c0218045125d3b1e0488b5b1d8d3a5e4fb8e969d8f189c3f54ca78406329c70d4ec5942e0242761c1af0b793a5e0488e8f8c4e0f7c3f5441b8bfe180420d84ea9cb318fc3208adc9c2f0604301482f930220ba6c0c3630f65329e5e58322930f103c2754959959a172c54d49058d4e329c33c48fb8062062458948d38f2236042ce4823806200d42ca47ff90461ffc529826b149e15f47618a4a9047290c3ff8a53147e15f452586c30da6289c6aa865b18a51ffe1358a4f0afa292c51f809313561ffc3ce897512ee26244bc8987124226643e187bf0c6618d43ed87df02f20ab43968737186e0b6c02f8771104622864c089588fff1f6436187f91b1909ae51f826b0ffe1b0c70b47ff8afa292c0758a4306de)) (q (ReplayFast.packedGroup 6 0x134c36a842f09ea1a02338c2ff0ce227345048a3d15b62aec563854d1ff62f3446288c70ae2370c2f185e10802036c06a814909e63ff42ce8feb2003146c7ffc4371192234458f864b08cd3ff6448899d1b4d3fae2ce85a10a36121c319891d178a1f7c1e68e708ce30bfc7f385471fd62a0451289b513e23fec5e688c70ae218fc218867114f229bc7f186e918753fee4cb8da69ff30c2c11c4ff7918e265a7f5c79b1fd63f5e2a38ff1120e247c2ce863318320d3404d8517007e080c2a38ff70c8619147f688f91206230c45485e30bc237b40a3814b09e23f5a7f6c6450c8618fc01f85711b8610c406a8fec9fef151c17f8ff58f223fce45489f29fe330d44f94fef807e146c7f6c467001e235a7f5cfd515893fa65008a35138a0bfc5e688c71fc615c431f834b08622af454c86e90f653f9e5688fe59faa29d27f1c2ff179a30d446383271bda190c32280dd01aa0e7458f8d351fc310cc2b84fd18fd63f427efc80311d13f76463863f15793f467ec8fd114fa2b5c7edcfd515213f467ec8fdb150a27d45148a6d15162a2454386d30a8e1e7475c897512e625f45e688c519562f144918dc30bc617842d087df0c66037406a8fd09fb73f2c7eccaed15b6278450e8a5115022a545628fb3156e2b44101854d0f3a0d5417f89751d162f3461a88c5118e10cc21585730646178c32280a902e63f5e1ce8b169fab0f1c4f98fd397e21f7a7e8c199029a145416d8fcf98362c1a7e6c54d0b413f2e1a88fc98f423f1e4b98fc5978a369a4f9c39713e53f0e14087249f83164c20685b89f7f1894313801a9f7b149429584c09f773e7c20c85b89e330a3c78c4b37966e29527dcc4af096a1e0a5fbcbf71ae93ede0d681689f6b020c03f862e9f672b6c3698a809f6331d403984490d313ebe11986c09f5b0a3c7b187229f573d8c3904fa9811e14a47d3c729134e0a427d2c6e50d6d3e8e2958529083d3e8604280890c553e7e02380430b713e7629584829b07191c6c14f9b94f629940e2835907e53e567ca8f9995d21cb456d4f97835a059a7cacae91f162b6a7c9c0c1147d3e4672c8f8f8e5a19e27c6c963124a3e2e32086789dbb00cc76e462d811618c2314c62d011a18a27c4c089010a18c27c3c7750e413e162ae86610f313e0e0d881129f0310e425d4f7f8cba1ada763c09d00ad38c67048a5699e3329c30b858c994f164c0c5858c943f157c3cc49ff8922181c4ff4a1b821e0d0a50bc2b10e45284e0378166941f011c02286c094171a644cac1e31329281e1018b8094070d9453049ff8bd6182c4d3807293f7172c4fbc6e90f6d27ce17f834d13df080c19149eb86160c344ae49e98caa156c22089df89ce107a4e5c5cb135f1bd43db49a78e420adc39449a3838a0d641fc4995856608424c4c4e90e41260e1008b7a93031b2465349798cba33c24b8c57d1ad1008e4e3802292db270c4b6496b93be25aa4b4c9db12d125964f1896492c7275c4b1495d937e25724a8c9b312a124a64e98928924b273c492491b936e246a48bc9bb122d244e4e58912812326bc0484911935e2442486c9ad121901060178040806f269401b48b5804a22d24b7c0331c61015e017805680a700bc0294055805e0152026c0950099012e04a804a809f0254027404d80720132025c0390095013e01c804e8123269c048401b8036024200cc0190121005e00b80908047280c011496d93fe008a4b5ca1b004525a650b802292cb287c01149639426008a4aec9fb004525464f780229253283c01149259416008a48dc9f30045245e4fb80229227281c011491193d6008a486c9e90045021e0438022810b02140114047808e008a022c045004501060208022806f00dc01148b59346008a044c0890045010e021802280bf22d402f400f916a003a428c8b510a121e645a8878904322d4410407d923601f2404c91b1011211e48d884690532574414480b92ba202a403c95d100d23ce4ae88f291d72574475489b92ba226a2abc9710aad200e4b8880290e325c4438484d92e22132421c9711085207e4b8881e91ef260c4a848e79306239a444c983111121064c18840910f2604443484993022122435c97910d5231e4c48ec68817262420541df9312077a462c989122522b64c488ac90d326544344835932a20d2461c99512210abe46182ae906f230c41b40b9918602e2458c8c311612176461885c907b249441e482d924a20b2449c925122d2246492890c9077258c41d479192de1e42436c96d0f2121ae4b4879090d325943c8486792d61e42328c9290ca1155e47b855688172314205483d918e102a157c893055d20ee44882ae83bf21ac0ef483790da077a41ac86903bd067e433819e817320f405c482d907602e203ec83700f920a641a807c80bf20b402f4827904e017a405c82900bd003e405800e901320240074807900e003a401c803001d2db63318b6c9bff1b546ff49058c7e2412686c6c71a193c160238f049c3f032470f4dfd86ae37f272dc5691cb51fee01587fa9deb18fc77a4f678caa3d9a743c1e71d0d38862e58e209847191c6114f4386ce3d0a787c30b1e1d3cde1b38f369c371b2470d4cf98cbe33e27bec65b0e510bce04c82f281bf00a406f42078056081a07ec03b01f903e601d80f881f700ec07d421f807a087a110c03d0441088e01e822288cf) (ReplayFast.packedGroup 6 0x2b442a282ff0dde411c5748ffd0c8e234c463886908aa117c483891f11f22a9c2d086330c6a15cc2b8852f022e108425c85d114d53ff617f8ac5156e15144f087b10f660d9453585d501b612146e188f91956230c434859d0b421784326864f01e63fba7cdc8af122a20ee68383708d3f1a7c5548a73138a28d45008ab90a8e0bfc3779047157e40d455e8da71332265c4cd88fd10d623142b985710c9a193c68385e101ba03542108b1f09921c346738d3503ea0e74178883a8d3f1bbc823869f05fe2aac5658545206a2b243d9834b06ca297c06d8da7133223f44518575064e10840fa8ce68d3f0bfc823854d1ffa40d434f8aa10f6217441e383970fbe41047cd50478caa1d243e787d10d26142c818c18d0c291a7e2a682ff08be1674469890b112218f446f899d0ea61f6c349869f08421dfc29784949ffb3ff43339031207f153481f5045900e213a818c54d13a2369c658803f05fe2abc6d38999133a23f4435892320051946338865120622bbc37787b10b9e0f1c1cb8a6920871f7c7bc9041902e267a818d031158a2b4417f854d14a6278c377904115c6410c574864711a6117c5cd8aa6a08719543a486950f9e1f4415f8f02a083153437787b10b9e29ac7348caf207f167422a8e94a07b14cc592503b8dde1a52818d0311b4e267c40b83c7072e3de452e85cf181140c617f856d206229d481cc3c7069a0e5c3ef8999132e267c45188ad102e40de19283731ef20fcc0b880a90326053c06f884310c540c617f854d206226d44f883c7072e1f7c4cc8997133e32bc43588ad102e16742d0837106e63de420381dd0292052c80e50358c8e1d8c4639033932e1f6a818c54d05fe15b41e3834d072e1f7c4cc8997133e228c657886b115a205c6f683250b3a16841b98f79005607dc053803f080e40be0a390089d2b194c36e86b68ca319c43288aeb14fe407c57746518cce0bfc74a8aed13c228745408ac515a20d542a687a112ea25cc61a88c7195618f42ce85a1080e0e5c69f832503ea07dc05388091bb240bc57486510e92117c34c8447154d179e0cc85e6a05f191c36d8ae29d2b3a547f2cac1203e29ca74ad0171d2a369c4cc8c1f1fca266460f8fd7133e205c7fd88ad186a0bfc2b689d9142a0f1c1a683971ef20c941b983711bda0fc40a3814b03a207fc17780df107e221c58f864d04f140b62ae8441083d40ae36d86b69d2b0bfc8158a7d14ea153446988c708aa25d44cb879d0fb61b0c3508e9514f140ae17f8ffb118e153480f8acca053194c3494fdf8a461502338c62906d619c47ef8adb20522b5c6d3899f102e0f1c1cb8f7914c2173c50187b4a05329dc80fcfc71fad3f7e314836b0ce23f7c80f50278cf62c1c3978b22a04b0f3c1e68b24a0471e541a1501fa03e2bb4540902193e62d3c670501f9faa405e7e58a7c9fbf3f7c5628fd514e53f9e08b86349fbf3f7c7f3500981be201c422439984020e64178826f2011404e361867a9feb173c7e84feb82962c5a7efc54d05fe3f7c5408feb118e3fea7f5c9f1136a0bfc2b686430c8a0f1c1cb87df1332265c4cf88a3115a205c1b98f79028e052c52a8b1f0b9e20fc3da80df06960c927efc2ff0a9a1e6c10190171fd62bbc3ef89991fbe21aa7f5c2ff0a9a3fd4101854d0f3618f432090130c2615f47ef87df13c62ba478189f30e9e227c3e888c3056a178426287269fbf190432286430c7e15344cc8997126e32bc462859d0bc6178401f8c1902963f7c7f5501d9abe212c07c501785fe153480b8ff4a037210c41350198dc61eca80bcff10c8a190c2a6879b120e247c2ce85a1007e30640ce80970c66145c4f983c3113e2c1c4618d5f015e178a80ac95f0ee1025e04d80970c71404e3208fd515d240463a187ce9ddf1b8c35b46718ce20f043f38eeea01f23142f1900f0bc123ce43288f30a6d28ee51d801b002e0064489500b86aa0bfc2a287a112ea25cc4be8bcd118e32ac802c9230b3a400e7f486329fff10dc00788ce9fd3101c28b85730ae2035424384f71ffd3f662e88fd186ca1ed2777ceef1fa23f643ef8999132e23f46578c1f1fd24014805854d0b3a16848018a711fae2aca801c8c5171a15cc2f08571014e100c2189002a0172b047eb8a72a00b2b5c7eb8a76a0074014800c2ff118d3fa653a8fe5959a3f5e1aa87a09ddf2a1454a89b913ea2a2c5448a870fbe402c2a38999179a23146578eef1026370c2f185e1090a10ac06e80d5201d3f468018fd115762b145398ab90fbe080c2a38fe9132d3f467e88ad11fca2b1a7e8c5451fa227345048adb05fe1f7c4cc8997133a23f4657886b118a248c2b88dc30b3a101c2f0863309e6121c06a90009fa31e6c7e887df1fae2a027e8c2ff0a8a26644cb88fd195e21ac4628b8d0b3a178428d8fec8ce33f443f58671150a2a544dc89f514522a2c5448a870a8e402c5e688c51dde15c46e185e30bc2121421580dd01aa403c4488cab133a24743ef87db0c6a065c28e82db1f9e0532807c59d0b4240140cc88c7029a0c04806c80310c5402e5428a890a8e28a44fa8907123e265c2ce85a10c6618d43ef87db0a2e065416d880d105223d4432900b0bc6245447e8eef0ae212142198536a0170654057817102994026398883aa00f0d943d950058c7e19147f746718ce2400e55b8aad1faa29c27f5c51b1fde)))) (q (q (q (ReplayFast.packedGroup 6 0x21a431f908285db077c328906318120bb2849c35520a70bfc8295091864e15be3c5856f0cf9302680f906285db0bb455a8acf15d6369c2a3899911fa34ac53485c91faa302456c42ed85da369a847c5c9181141260fb81ff1ae1341e58380af1abd2f4e1a98a0381b62f4c69542ed932e23144cc82ff14062acc4ec8a1514922b342a3886b0bc617840a3814b02923f5456b82af20922b92157c409132e23144cf8d070c9e1324266870d1abe2c7c69a8b07073a07fc17682aea08f266445189f29407280c5558fd5158e423c8238acaa11f28e450289c9133a248c4cc88a311fa0bfc60485c90b8a297c54d835301b60c9c19281f503ee07fc1cf905b1a6a422481a85751592108436e8ce6a11315242a58b1ea0d31b545be4a039faa280c4cf8817132e2314456899911460bfc1e38397069a3de41b98ded064a0dc41f88ba7028e052c0fb81ff05de09e4447888b108e037c2a385e110d610244018a091422411e37790469407267c40b8997118a22b44cc88a305fe0f1c1cb834d1ef20dc41f88ba70132280c2e48a5b13da151c6834a038f621ed43778a02a0c729c453a854720c629f46d38999133a23f460f89230ae615c43ce87a11a6618cc31a80cf091a0d2c52a81b714de171c0848138a0c70f1c1cb87df133e205c7bc8a55201717247e84e978aaa200a0efce972016194417f81df20d20d541e383970fbe26644cf88a3183e205c19190630f3d420639e805f12ad41a67ea8ad70b82369c3da899f102e2cde1e383971ef2280a0efc1df1d2e402c3288a7714f60f1c1cb87df1332267c60f88171ef229542e18b3714fa0d443cf86d10d8a1b0c5378a790cb6312a59bcfd114a9088613c888d1089077e74b900b0ca241a453b8a2714ea077c361908714fa1b443628a6f14f216fc72e8ba3189606c432e865f0c5e422448d41df83be29f42e087b504422fac53c42218696170432089f1136a0bfc2ac8763206a1f6c2aa85531332265c4cf8e012102205c6c181fd1abe21cc1a5821f06ca0b2c1cb8b3683bf27c44da8a2520ca3ae43ce908f0ed62ec411089750c820bfc46390770aaa200c0fe827503bd423e75c879d0ed61da44b98833178a42361e787dea0d33a5c80590690ca1421e2e087b0a0d3421c7ea9068a11729045068b24a0d32b1c56b85c11b4e1ec44cc8997133a3804456892320d21bec54e5069a0d22fac5695069947a28244e682ff20d240d2843d0870b7e3f1c36186d30d9a391c5698e5d1746312c0d8865d0cbe18bc49290899f7a040c02950879f8e1b4c83fc6d715393f1e1aa8fc69d2f402c3288e9715a13fce0248d469d2f0bfc5778a8114a628744f08adb06d641fc57685c11fe627cc1cb88a5113e229c5a08b4d12462fac6148ae31d2e2a9a842c9a306ca29aa74bc5c10f6a0d2c3d886c3040618fc4c088690cfa1cac27d8e970aaa154c3e7818d07720a6c5f4873d0d56253c10d8b1e9fe717043d88ff30df62a9a7f9c5590b821ec47f990838dc62b8a7f9c7b10d861ed41a58a51143a27848418ff31269420e10182ff0c82420449c891f0cf619f42108593019e0c9c44f88c310d22fa435386ab0ece1c2410d85e50eca1a7a840cc2f186a19f47118326a0ff2b6c5408fb306aa41f63cf8ff19fe225d283dc5590b8641e608485b6a0ef1934837c553118d416610e821b1611402e805865120b2278c5768a5315022bbc568867106aa0bfc574906f15c61b34323879f12ea231c2aa855315da2a041aa8ae30d9a1e7c4be892312ea30d460f82ff06aa28744f0856d072e34fc734832503ee2c7c41f80df20eb070c31a50738a5e1e12837ca8106aa194c36d8c4b154e376c4ba8c350db641ba838c5c30b1941be32987530d2a41b60fa8d3ea0d71d8c388c7110f3d4166805865120b229fc575835520d62b843668fc79f8e1e7a835c6530db6369c4cc8c1f0f3e1b5c6258aa4a0cb1d8c75c5059a0b2369c4cc899f1146380460f881719c229f41e3839720ca0d341f882431bd941a62a985550c8e1d8c17f86cf1b061a9c10e821b08ba200c34f8b1f10660f3c1b9839f073a419e82d8d34a0cb0e5c1e389db149629f4338834d15ca0fc46f6823d1b05416e29a8632a0b3416c1e387df1332267c4518c1f102e41643298ce1072e29f41a687531bda07d434a5059872e2b7c53c905906a234fc831c24307e1418634b869320bf0b04108505d8ea61dfa67dccfb0a81416e36183c70fbe266460f86db20b32b7c53c905786aa1e7a82ac1090685414e1ce904d83fe0c8a468c8d11191402e32890058b823022338c7490ce23c0c3e7469f8aaa154c0a48b088ce31d7c32a87d1056a1c8a328c6710cce194434f8ab5143227745618aef05fe400e6d38fe58a8a26644ce88fd195e4014435469f8cce1a7c7f28aed13c228745408ac520162ada7f2c69f1fca1a7c826904720060bfc5558a75159a2b2c2a28355206a1e8456489730ca632ac828c59d2097115435b500385fe199c6d3854d1332267447e8caf183e21ac491859d007e412c3d0835514e226d4801504f924618ca826c2ff209a1b0c5558acd0a8a1e744ba8973118e32ac5e2859d0fb61a8c36d8ac8a09b0bfc36186671b4e15344cc899d11fa32bc60f886b124616743ce904b807e30648018ab2a09319543a487210f9e3ff63e88b6120611a7e34f8ac5156e) (ReplayFast.packedGroup 6 0x147c2ce4cb1996231f2875c1c521d3248c31a50e78fa61f443af8b329c2f10c424c4baf8dca312a16ac6450c86357a0efc1df1c2e0b545d78aeea1cb34ac871c5490a96357a870c8a717b222945a090c2a1bf108434b50dd8caa1a5286dc82f1066200c2138d34a1b307a41484baf94fe0d3453f85dd1f922bac1e387df1332265c4cf88ad102e30ec5d750d78ac2172483c42d59c2e0b540ef50d581ba035469a8827163e207c10d804d049111864ab873c85ab0b54540834d08c1434e1cb8d06a19327cc56d50b58ba242d2822c54515891186540846115da0bfc8228ac5219229ac06d8397064a229c5ec8dc2a1a30bc469a50c99502118457683650f6a1ecc2e88aa72192080c3778adaa1930e5c6f688a5114e2d045ec86ef21862b6a822c2ff072e402c53580db038a0c944538c2b19ca30a4553446194a228744f082ff0bba0d543d0897512fe2f3461a88ad102e428c82983971a7e0c940fb80d5219e118461d814f06e511861aa87a112ea30d417f8a51143a27841cb832501b6035469f81f720a6428c4b98cab07860f1486490bd158a15142d0859d01f2118482250cf90c621944018427101543262b083550f4225d461a82ff14a228744f08397064a036c5358d3f03ee414c851897d124625ec5a683c107860f1485e90c9154e43362998632a193042486385c715c616e4366845508d23f3c3cc83490c7a36f27e7c30b061a259216ac2d51f9e43241a88a7ca197042486350c9869a3f3a863c5c708e216e2862c23508f2428204cc09501320932861c4310daa15c43c58b7c859f0b3c16c8246a17b1e844ba8bcd105e20cc69a84271006152c06a8408884f152421385709f9f0b5485e8fcea183307c45750bf8ae218f42108698a17b17744468da6a14f30dc319488d9332228c82990a305fe2e9c4cf8817132e22b460f83c7072e30ec1f8837306e237b419282ef0486074406a879d029e285443188651006223485282789f9f0f1c7e787de85ab0b541a690a6a177288c6e78a36a15f121c31c4dd19ba204d2853c2d5214e369a5c1c14f170609e2853d0af079e429a857c5dd215d42e63208abea16f10c42bb50b58dea1ec2859c5c9136542c610c8d82a15f26644cb88ad133e205c5d750ad8ea6273a854c5c509852ebe45190a305fe2e9c1e383971faa3de41f88ded064a0dcc1b882ef05e207dc06a814f10c621944468279214a200c4f68a0906ca2eba852c5490c9a21aa683c0db1ef230e4192431f8cc60a1439142d593e226d451282ff063e0f1c1cb87df1332265c4cf8caf115a205c1b983711ef20b5452a8fcf069642b43da85c914e61514435859d0b42077428f84071a0d3f3e4cf8817132e22b44cc88a3072e0f1c4f88a250bba37b461d90a51f9d0c7e18f83cf0fb6265c4568999195e42a4856c34b05fe0e5c1a7837314aa06643da85c914e642ae2a285a0a1530c7c1e787db214f267c40b8c3b872e06f41f9431f8fb6265c45689b7144e0bfc18f829b073a2ccc3e78c3b04de1d0c53d50a5873a0bfc14f8c3b878e0dc218fc7db063e1b0c61d89f1144a17747e7c9991146428c4cf8817132e22b417f83c7072e3f3c1f88373064a01ec44dc0a9029e219444d82f2863f1f6c4ce892320ea0c7a80bc54510d50c7e80b87db0bba0c7c1a5899d1246265c4568999114626d451282ff078e0e5c1a7837306522954054814f0f6a21942e8880b20b629ba18fd01706961f6c4cc88fd063e0d3c52a87b50b92370c53950178fb6266445189b7144e428c80b8ded072a1f4c3e8860f1625428e17f839f20c703741925017932e22b44cc88a3126e27c44da8a2505fe17741e383971f9e0c941b9837100f603540e8814f10c62194438888d1016081c6b782789f9f267c40b8997115a266445182ff078e0e5c1b98371064a0fc4054814f05923f3a70bc1df1c2e405c8318aeea143006c00b8044a13f1c5427a8718a0c729fc57585dd20c5417e34b869303c2417a84bc6530e82425a84ec6550e9a1a6284dc653212f1b6c34a506386aa425a80bc36b202e278c5298a81156e2bb42ad860906aa1f4c3e78f0b072a0b0c5c38adb0e92418c1dc50278c821dac813509585fe0f1c1cb9094a02f40e480b4b8784061b4c5c38deca133080c3404e1783be177470b8aef14fe0d3484bcda7206f267c40b8997115a266445182ff078e0e5c81b4e1786d6385c5298bd3156d385e70b903914e14256192837307e23de41f980a902e20bbc06f884310653c2e3e987cf1e1617fa841ce6d156140e617f85dd20713c363a787d09c2f0dac70b8bd38c121f4c3e782c30ab6208c7868bd30e921d7403990638302062430185951fc714a44c34e178c121f4c3e782c306d601841dc4d1985da0dca5e9c6090fa61f3c161855b10463c345e9818900e62d8430180bd1f2d2f4e161855b0c12208c2c885950b9614342268073081e385a328c8ef0a6d102668c87a085db22c44cf41df85fe077c32882ed13c228745288a8115de2adc568854708122bb41aa87a112ea2f3461a88c70ae218f45e98adb1a7e10840fa87530d312f4e1018fe288132adc2a38a8114a228744f08bd315b6423c53583530811302620685bc8813151c17f8a031a5607dc0ff88f9179a230c434891f0bc617843198147029610242788b1697a70bfc1018bd314d617243d889f3113e)) (q (ReplayFast.packedGroup 6 0x44e2120c3f304820fd21d2c3a50f8543e61859152a0cf24846b29066822f32bc47e90ab022e370a879c4251abd3196378865518c9433e1ac83f7838a0fda864c64b04361aa285fc58d210b103c824c4ff0899077e8a7859480af01ec54081df069a2a0402b8adb0a6344ac5034057a2562a0488b8aed0a622adc4f08a81170207dc65a898b11fa428c5289053143a0e8417f832501aa433c4c8881722f629ac06791711c6e06f482483f100ae0f0c2e890db0a662a9a824c9851186262c47e82ef07d6436c87c85150a8e17825c9ce330c7514c6540911715da2e040fa83a105fe0c940678531154e414c5c985cf1c7229aa5c9c0cf07422a045288a1d13c232d48b8898f132214d42998923102e41d431a8057164606f41778b068a63172c37a844717261a5a0efc07b03be2bbc3fb853080af2a0452989a307f2421453581b7027e26bc02b5009838a037a7ebc3c3164914c603d8a8115da3f5c4ba8c35219201ec57790090a613d7632a8f5d231914c603d8a8115da3f5c4be892312ea22b461a8bcd12e62adc4f082ff06aa0e5c19280d5227e294487f8a1d1a7e07dc86781f50ea618d431981bd0a6242fc43445319a7e07dc1cb913f21fe0d5417f8547209243cc2988373078642f28c6c6550d321a543788aff0895402603d8a8115da0d5457787a112ea30d42b68a1d13c236ac535918d231e2b448048ac4a31f170c2ac8a8115da0d541cb8b8715b60bfc19280cf0f42164c4be844712463b1c31a81b7021204da804c39706aa0bfc670854d12ea25cc4348c35118a32ac69f832522ba16740fb9113080e40228c6ca6b06aa0e5c17f918d0b8646140678325169e3f5a8c6c39706aa0bfc68a892114d615b450e89e1158a33844ba8973186a32ac69f832503ee033c88991850b9a2a9c83a80df107e2c7c8c5c45722e546262ac85bf0b19461e2e18590a30b156c3048590935f17444d74fc59f8a26128c1c34f2303449c8bfc80f117145f634a86990dea112a8bdc3531a2545e6631832480f743ec03d51778eda11747668c7ca2eb111c2c951738a9e16728b8ccb51c6618ca869c34f21a540e60c281c6a03b32bc17f85450b3a440c855886b080e06640ee901c80f740e40ef807b0fee29fa81cc07b03be40e43fb8ab5069a0f1c8698a6913ba286417f8fd50fbe2b643778fe5158645be1b28cb6a2cf15142ce51578dd2312a4fbc5d113ed38be08485c91c5d40e617f856d2072455c50c89dd159e0f1c1cb834d0fbe26644cb899f114622b440b8ded064a414c1b8837322ca0fc40fb814702960bbc8b3516b918624728b3c0df107e221c58f907704f140e62b69038a2af01ec3fb81dea12b453c6815037a2ae17f203dc1df00f61ef43fc488d8e821a4a423c84301bd01ee6d38de714fa0d3403d42af8d322654393407b80f6369c6f38ab3149228544ec8aeb14fa265c462899911460bfc8518847159a151c46385e10bc618f4262814b02920abc7ea8ae515ae1d2439048479b4e01ec6f38ab314fa1774446423d8ad20886186879880f7369c81b884714fa2bac566916722d62b7c1a68a49142a15b44cf8817132e22b44cc8e0111460bfc82983c7072e30ec84a837306e20fc46f6832500f6051c0a581f7048608f406f8d83044145b622a8da4a2d729f44cc88a3072e0d347ea8ded15ae07d46ecc6db0ca637628b4cae50c822b5a8b3c99f102e45961e3901f872e3de2423cda71332307c81b8d330ada407c53a899f102e265c456899911460bfc1a883c7072e34fc1b9837107e20c94151814702960b2417980df108e227281bc5dd0ada369c6f38a7d069a40da8b1c30b22c3198c3cc515f86162d528aec1470bc5456e07c85a6a2b3012424c514b8ed2452a8abc1ad0c05455611b86c0a2a708c41a05151957e315c55e514f82fe02f4074514d915a22e28a5c2030da6409a8a4c6df1895451e1cb8372a28b07dc19351438e921a62869c2ff21a545061348722a27f0d543d08b4f214543fe1aa90fea27b14cc22d849aa2771ce44c15139878e449a89bc35f0f4144d6072818e87471f7c1e683cf0f861efc31990a7074613e4592513389fa1502893c39b1b4143f64ba840197ea30120efc1df21fa2a042008ab7224e2a042008ab7196a263c491898b183e1e845768ff5226338245354ea79332117c753512f8ab2164a4f2c4d311da017c4f2800ea25b13c4319512786aa0d4c8938aeca25722a44c88cb4a2530664057814ea24f3fd45355125833a065c08f44978a66116c24b51238c7e1b2433e4c4198820482890cbe10649447e2e787b4a23b006c00b911b8032246a88cc01912d1406e80d80dea22f0d5472a510d8b86443288ac5a50b3a02cc07c5113814e15442d051118ec62b7a887c5330c714436084834313520d1c185830d0b1a1034022510b888e1a6a884c1090275441e223858ca20b37b482981f7162d440e2a880af0b414406220858ca1ff2f848494401869a1002847c1970c69100665a898b183e228c47e8a51143a278417f83a10f4237b48519053064a281c57681f503ee035406d8adb14d6423c5628545102621ac21084010c7a1a5c58f86f51a6a10b455350fd83be43ee1e390f6a1f30bfc4c58985114622ac8798372a1ef32d46088984a1eb037419450f385fe428c19280d5029d43c62a580d50ae543be31f8dfea1db) (ReplayFast.packedGroup 6 0x53292fc2e3052549763d08ddd0b45496e01a80330de61a6a92cc0350062182492bc55b0b2949563ef85e3078205041c652538b8249462ac8ef0a49f37c41c6524d851a02425e8c54717a1492e2de85bf08f9492667389d297a3036c5e8524790d225ca61dc3c5187543be078810921dd491627b8812a487490c1f981771b85490e0bd8dc2a4830e843e35233840a48961d383229047208c912521f878e487a6e8c28d0e45208e6e88011002600543f9896b104634c44b44dd19ba248cc4f1832d0fd148fe3df896a8cdb2fd43df8bcd118e19b42b8523d8f4225a26e8cdd1244b48cc4f14dd18fd20f7c912803100220054009882312d2019c01787e70c4a188473689c7122615346708dab12e637444d9523b9b5625426ccc6d3040636643cf5239836606b41c75237826a03c4855523592e632ac8555233861226ec1e3801500260044411896924630d4460b521181e247ce0db8134a1df42ac4e350e1838a0fcc45d90ad983e34ca411c01500260044877896b0fee208a76ec6430c8a2c7a6cac20321c20c9a411c01100260054411921113861e548568edd0f621ecc4e785c50b920d2c4df89510862036c6ca91f306c626da8f9c9bf05fa080c674919b88622df4193878b233542ce00a801300221b8c37e892911ba246a856c8232422270c0088013002a0bf485990ad072e487a859c82306960d3c85987b4a1df0eac4119211138648cc4e7923123e60bf487752338dde47ca918d2310696208c1a789b3221300c40179108a46347cc4118015002600442e4895106a648a637e89b6a3e7208c00a8013002247cc1a587b70b92489e1a78950a3e744ac8f95221931632d28f9c7951dba273c411921113860bf400a8013002247cc06d89b30b921edc1b3891b075627ba8f9c2fd23e5487e1848916a15b1bbc87789ce9047271c3cb8067006a00c401792271046164c4e1922f1366068e09f813b0346071a411d227138e00440098015243e25ac41189c30f2a1fdc3d990ad0df6273c91489be9047489c91089e3138e00440098015243e25ac41186090b96244c4df854d1ad624a468f8907195e23144cc85e1098a1e5400a801300221f6c3b18b3b12c5489e4e380110026005490f896b10460bf43cb8795244e182477885cb12261ebc4df854d1dba273c9188907118e18fc4e9832f0d7148c668f859d13a6115491152278fee489a917c1c51a5a48b66438634a44f270c2a2834b05fa1e5400a801300220d944a892270f5e3b744e78a0306c648ae101891aa44f270c3ca8015002600443d890ad139e489c914cb3d243942b600a806b0066199c856917ca44f1bec4ae5221861200440098015243e25ac3f892210fd1488e3ca832f0f5e1af2910c9c7104600440098015243e25ac73c81b3244224a4911922587ba0242911c3c113760bf43cb8795135a269403380150026009403580110c423ea4489861513ae153477885cb137e0e5c68f8caf1f3548860d98795244214ac19cc3390d8148863ca801501220b9c35c86c10dd211ea90fc82300ce01ac3de87970c323bc400a80110026173c71c8950a1d743ac4c7501d8d563cd607a90589047271c3cb80150026004441189c30a8a407479a896aa43b1b8c4e94f35861226ec0098011002a270c602898b11fa228c2b88d2b13660d9490e89cf13e610c44db8f3512b948763ca803500661bbc34b50ef802a004c00886e30dfa1bec494891b21de26fa90dd0f1040a07f490cc0dd242f10cc2158b16a42721a44c2501d938e484c4f187971046270c17e89a5004a0c244dd8397078e1f7c8698999132e22b41b8901d06e548562948602a42701a403387f10fa60c241dc52118f2e17047784e6d834e071a3a6c2051cd91d2e3a6874b00e5483e037806d0ec148362d18eb79d6e1aaa905c6fb0985482620b85230905481e2318465161133163e887cf0d2a06346625205876a0edc78180730a1a1f3a901c5a3118e241a900c5471a5547fe0ae8602a3fb21ac8fdc98b0f8147e62068482a3ef153443551f585e60fe28f9c3ab064947c61c682b507250b4616881d704ed47be1d5834d040647b649b88a323d719ec8f4c78d0645479e1eb838aa3cb13cc21a51e3a33219e28f0c64523bf0c044354b1583fa2c5274dc2191d3547761d887390f81476e3228301118d2f461d0832517a215ca8ecc22f06c6098a8ebc0d106060c928eac3ab069e228c49b832b0646035c068878d060219ec33e87370e72109458b4fa78f2a3e9a8e9c6d30f3d47462219188a39f006400d8042970f0d545c351cd8a9e357a8e5c031006a165a8e4c5b9238f14ac64251c5884216328e1cbcb22454706224893ca37f026c04a849d1459420e3958743210546f62a385e2a37702ec07451b9853e0dc28dbc0db1a662d3e5a78324853f074414f8278a36b15142d091b39bba1e828d8c0db023946be4578999235146b608f91ab90ba243a8d4c3710e161f728d3c98511861782458c8b1132146960a5814701bd468e5ec886c9a270d3c68951a18a8a29c28cfc4a1081a11328cece01195e46328cdcbd10ae946665a08866a32f00e401e8a09232b080c1244bfd8eba2ff204cc099040628f28c9c42d0929464601f803b0b45463e02f88f4a1eb0bfc1cf90f496432c8469a51498ca645228c6c45f22a71a9c3c5859ca27f1b8c3db50ff86b2))) (q (q (ReplayFast.packedGroup 6 0x48744db8263045e099c49482eb0c7e2df463d80db064226cc8f9920c824f004c008801500664a8c6bd89690346270c913802f0a8a1e844ba8973185e2f346558127137e48744db8263045e24a422f92ac824f068c4e18015002600446bd8969244e1e844b98cab0a8a4a8c411812708aa168c95680f113a60d0c1a2823708de0f5404841278b32270c01a8031005e12fc2eb812721de04d2957c3d30fdd4ab691380b7139e208c2d18ef5198303c466052ab8432098a767c0150026004407881091d9e2542954c72d13ad4a9e0828090a547489c00a8013002235ec4b486c30f4e25ec46f8c0312ea30d45e68c2f016e273c0d189c3134a009495189b70dfe1b9c4df8929086218fc33c8b7d055607f463d80d501b6037495384f9084e127458f881b00954a9e4d689a5004a2c8c69a881d254b2c7c025845909314a8e36180b7139e26b44d28015002600940088203243a257437289291c36448c219842b24520c0c1808b1f10064a0c19583a70752209a941c0b7139e10ac2198203135a269401280db24ca4354153824ca45302dc4e78203135a26940128327209a036c86a521d816e273c10190c2a213204c859c8fd244135ee0098011002a068c4e188231af61ed43d990b312a244241a18345243a257438086e9247d487605b89cf038a036c90e8ce52451487606d8855179a42da884c1c501b602dc4e79227002a004c00880f1023621544298bcd195642ac01185c5216e26fa859cd7b0f661ed405b89cf0346270c018802f2212174409389c7137e04d421880f12156241c61790b2a42306f45924d7b8022004c00a8d7b0fee25aa6bdc013002200540d189c3244e32d44c5898f11fa32bc4918d7b004644244a88f35a4de1e3c6954d7b806200bc69690ab0c6a48444d941a3802a004c00881a3250625446bd81c50fee38dc4b54cdf81e2337a6bdc0150022004c94189510f6a1ecc2e589bf24a6271c0e286c3244e02dc4e789ad134a0054009802500221bf4371891b1252080c02486351242215c43f885b243a047c1248d7b227a02cc79a521d995e347c90e52a187962c920d1c0150022004c4b481a324754a763688e62a4cf489c05b89cf10461e9c6c386d313a63c444db41a38026004400a9227006200bc0d185c3138e33844b98cab024e04d40788fcd1226496472a896a824f208c0338127038e06941a141a380ce00c401781a2a44f0054009801124ce25b4913835112d1489e1a5801500260044913928380ce00c401785cf0345499e941898b195e307c93389db25424a7495152a18026004400a9226a2131724884529d8696019c018802f069a26dc94e92a0a5470d2c41190ef06854a860178033253f1bf4131520d816e273c363863f10460d0c1a080f1021208644e3854508be483294ec33f026a06940e352838026004400a9283069a246a941c35113b61bf41a59282a5371fd43d95283802a004c00887b30fee4a0a94cc02f0066476637591d8a4cf0d2c05b89cf005e00cc6c389d324ce02dc4e792978da61e72926d249249947ce018802f07820cfc8f983f4a4cf26dc373822f04c5496e2a285a2a49318843f74197832e1f7a691c33f0b7902de01a8033016e276c69187531dcd48fe17382389a8f005400980111a8e01244ae85cb13863b3e0e28ece9a4748fc4f18011002600544b580b713b6208c0348067006a00cc77386ef077e1cac3a0869719ce2c344eb863d125226344c28763129a2f1473f87150fba348c48b523f816e276c03487f50dde1ecc1b187e907ba0f7c17d80911eda2da205bc035006602dc9334d7f97ea22e205bc0150026004492d891b06aa492401a8033016e1a64395875312d62c143cf40b7802a004c008925b12360d5492487a712fe205c4ba88ad186a2fd432a89d70c7a26b44d280251afe271c94b89e3247e0f041eb83dd07be26ec04883971a7e0bfc1b9851306e230741f881f7118e02dc0c982c90a9e2c2294bc973178a195443a89d6a52b0c0c463523f802a004c00887e90fe648fc1d5896aa52706c411c8348a47f005400980110fe61f0c4b54d7f92ea2fd400a80130022246c1aa8d7f0ec6278c91f87e90fe64a0a91fc8ad17ea0054009801107820f5c1ee83df137602441cb82ff0c4a0dc45a9870b247d35fe4bd8b4d002a004c008891b0f36208c35482191afe0d041a4928d82120da26bfc97f102e25cc5e28975186a0f043ee89e307ae26ec1cb8d7f1a7d1e963d285a2a4b70d4400a801100264a341d5896b0ea6496a946d28d0e56496a947c2d7251d4a460ec81cf06454a3e16583f0a28719548a1528d802a004c008925b0ea61f1c4b5528b88be14da944c7f717d54a1e2a38572a09b0e9c82642a3874e0c8c15183f08173035405c52858752070c60e5283996a25aa897c5c3225d4a061468392a4a3170c928527f90e2081a93ec28d0e5149ee14683d9072549e61d583f0a4ef0a4c1c850638752418a60ec7a1183a0fca22dc45b0b3949d644a82f28cd719ac3cf52738c7e24a2938c6eb0f6d49be1d580db24d92f3e06d8bcf1a5949b689583249b2b036c6ca51cb80ce00d4018806b0b26472c2ad8616a337080c36a919aa2f345e43e0526b85c61ae2934c769105d499e4e986db19cd492601a80330d861b349244d2384d2348a932c8c91036013406d8434a4c71cdc3df52618152) (ReplayFast.packedGroup 6 0x2dc4e78033005e26cc1b0891b04060d944b492270da61e9c4ba8c351a7e245c5fa882300d2019c1eb87e90fde1fcc4b583bf0756479c6288fb7035a0b2c95487c085970f5c926403597f21e9a017ce69183e32bc451887f016e273c165820500220054009802f12da045401889d3244e00d41d38f5912d60c8c92c878f12261e844ed929924a6246c4e382f1038a3f344d18119117e093449192c119d10b2e0088015002600bc4b681150062274c913803512d639a449b885710fe216c60f923d00220054009896d038a02dc4e780150026004494c891b0406494c4e389ad134a009437192890b96351c4df8ce901ea01246728ecf227a092412680d7085e0b2c592519b87823de263dc1a9022506fe0d48168806b00c44e98033006a06fc4dbc98b161906fe019803113a600d491380150026004460f923d0f7a02dc4e780150026004494c891b23de33a42e591ca806b1ef405b89cf002a004c008872b0e5a258c32d803503471b9c62940358cb601a400a836924a61b8c62b86b9046e0bec3c18f05094a472a017c0db016e273c91380150026004401783a71eb230d445c8975037e246c17889a2805f036c05b89cf022a00cc91389ad002a004c0128011034608ec1018369005e23fc4818b4111520c9c195878d072a0ea41d5896b136e02dc4e7867f0e561fdc3e8402fa44e00c44e980db034600cc08a823b06d200bc01a857497af1b542188bd7254500be05b89cf0406005400980110f1e15141938023114a00bc5a0919b137d00d605b89cf034600cc08a823b06d200c44e9801500260044218895d005e34b44e3402f8dd200d401784710b8a12fa63cc0b7139e26b40128bcd186a0c9c195878f075215d44dbc4332561068e91389b7037e25d44be8c2b034506fe00a8013002200cc1b18969244e1e820d1c0db016e273c4d68025179a30d40d1906318f610cc2188b23103a013c63c41a381b602dc4e789ad004a1e3c2ba8433086210ac0d1881b1a6a013c0df81209eb30e9c102832a8063004400a8013006600c41b0895106c648a2778c1110c3e16da735c47d0b7900c6008801500263bc47ac896d0062150c90e89c7006a00bc735859d1a3e11544ae85cb0df612fa735c011002a004c019803106ca39ac4a84f59802a0044009803300620d944a88ef10a8648744e380b7139e246c91380db2572236c483891f25060714960895c9e4703c41a440319de2150c05b89cf002a004c008921d138e25a46c38973195625f44918035006200bc2ce8d1f0b4211544ae80f11e4625b491d89b30b9a12ec09b852f1eb148ee00a8013002248a66d589689e4700540088013016e273c4b48d8712e632ac90e89c71de2150c68f895d0b3a11544be892312f6300c4ba8c2f006a00bc2b6922912a2175c0e28f5b09753bc690e89c7002a004c008891b016e273c01a802f1de215b42a292bd247625a46c3897512f625cc4be8c2f11be32ac491922912a2175c0e2928312ba16747918638a58300cc01a802f0b3a18e422a852f09761ebc25e523ba43a271c00a8011002600cc1b28951245e3bc690e89c7016e273c00a80130022246c364803312da48ec1b289511de2080c0e285cb137e117c960896b24b2244c2a688110b394b0600a8011002600cc1b28951016e273c4d689a5004a4afe8ea9220a477004400a801312da48744e3891b244e02dc4e789ad004a25a46c3897512e630bc5fa8c35195648ec489925912d64afc08a82031c360eac39b873906560c8c7aa830320354afe1b48032993f327c1e8523b802a004c00889690a9a347c4ae8ef10b9a48ea95ec0b7139e1b240199227002a004c008887d180625ec3d389db06ca254406d92b8a45302dc4e780150026004448d86c90c7e00cc913836512d2361c6cc820312ea448c5be8c3524514aee1788201048d4a0e364845f0862456290ec0150026004448d8033244e00d4017921d13b60d9492989511386071406d92b910aa247c672895d0b8a3d6c905521d816e273c00a80130022246c10186c90c7e00cc913879b1b0e36641b4897512f649446178bcd186a300c4e19123243a48a695c84fb08564a0c0d19228a57302dc4e78203185e30d470d912306560c9c15683a925654ade1cb82ff13014ad65828d86a56702dc4e789ad004a13ec958c42b034634d2956cf3304714a9e1e3920c87670ecc06b832aa547080c8cd878d16f9499e3a1896aa41b1d8c3ee4ecf816e273c10180150026004484c867d22461cac31e864113a6258c62b86b908aa086424a82471af714bc4ddc2eb0f050c8621286430cf9068e4d2802506060c0458f41278a5e12f2019c1271376004c0088015072e0bfc6bd8969016e273c0d189c3244e208c190895d1d9e00cc9338343068225d461a89f3064a26dc06d822b254e26ca019c9bb0026004400a8397254635ec4b480b7139e489c017803307821e845c3897f136e205c13382eb07e13b3e9518015002600446bd89690346270c9138035005e14f425e845508da11bc4e389290a8a1e846ee92ac824f4a8c01a802f002a004c008812700460c844ae8ecf23e614f423684bc9d9f005400980111af625a40d189c3244e208c933834312fa30ac76751f387aa0f4c0484321a546005400980111af625a40d189c3244e02dc4e7802f00661b4421887a712ea25fc6178bcd102e)) (q (ReplayFast.packedGroup 6 0x4122902c7c3131623f460f886b0ae60c5c3d051f3868a48fc1a151e9851e1c9a8e7c7db0b3a147c233501d96fe32ac8a9859d0b4a1db43c5854f0aa240728a9cb7f1956454a337c2ab063a017c69a88c712ae19bc0ea873b0c9a2c7a8e5c893133944362ac910ca2e715a430f81610bfd44362e0858ca1df143c0c680729d2f154c74b50e7918a17848de87df0a3a066c054817305b620a44198b0710ca200c16a814d060a231a798c79d12ea25cc4be8eb91d1623145e28923086610c48de87df214e18cc0cd82db1e6143961da87d0a1c31f4c3e783b713c543162a38b00a14324dc45191e90cf93eee373822d0d7135f639b8d7c82f3416c31986350a6605e45924fb1805a00ac3404fad8d721adc2358235008d3eae02f89570e753e8633791e89f3f156c90a8d029f13037483a8c871b8523ae26988eb10c9031e0638f829ed7288c00c801b002e25427b1c4c3241212fa7a2c18901d13c6625a8cee9d6b018c0308eb49e1b0ff48b94f0b8a861672008c01124093c0e00891ce97fb00445fe474b80221d2a772c0111e1933160088cc49d9f00447854e698022439a731c0112219351e00890c49a0300448504cff80223ec2338c0110ce133a60088fac9993004478c40878022021a63cc0111f1131d60088faa93ff00444ff408580220212021c011008502260088088808b00440224b7180223e7a023c011008d283e0088a0e966700447dd4b3180223c0a596c01118e92c860088f629627004468049e380222c4a4edc0111665275e0088b7080e7004403949d380222cb23a7c0110e9d20760088b30809f036c0e2802f0242439440e804e938f06340c1838e9387486c6e1483b80221e5c3ca8045008e0104488883b0e56270c4e9892513ae276c35e892913c6172c4b486c51b0e25d461789c70b2a12f447d87770fa5278e4e189e30fa62c843fb8968964300444e189e30fa620ec4e98045008e1e544ed86bd125224944ae86c70e5601046c38975185e2dec0fa8e1b12361de413049e39386278a4edc9d7138620ec3cb891113b61f4c59084b511f61652590c9c313b61f4c4f1c9d3107624444f14b158a1a11324f1c7970eb223ec226859493b71dd441d49d7802220ec4888b13002220ec3cb89c30b1a14344e9844d0b22011c02081890fa6275c3ba84c093af1ddc41d49d38ea620ea4e7c5cd01d1271e0088795008a011c21084b50cf21af493949c3802220ec4888cfe937f173409b491389fe13a241dc83b0f9e2c9c3fb891312d126ce1ae90e0935b06040b3491392ca487c918483b802224443cb80850086011c0448037121a22d478186090536244c41d8d0116561fdc4b2862f12d216f4011854d19c225d44b9897d118a2f1449185e30bc21f7c85386330c6a066c27883c902e22c9241dc0110112184430484e91226244478182fd0f2e1e540428043008e00dc48688b5072a0ed415a89170e4e258c4d689650c5e0f1c2de80230a9a1f7c4cb88ad118a20ea4d6c0110112184430489111e060ed43e68043008e26b448089a9171625a44a8854106a2398c3618ee4935b00447d08b52934b191c435482385660a4235dc65b0d8115be219842b16290b3e304855b0faa3d142ca42cb8022011402386c30d8a24a432d86ba816f2e3c23184d5107900ce31f80690066024405b41f98dca12f2019cb7b130600ca05bd059160e091c1538b228123087416786a880d703d42d04069840200ce0fc8b1680630044022804305fa0bfc4978916805f07f41808326804b33242ba401581b62f5a009d12b1701004605b89cf002a004c0089227006600bc4d9836506c225a448d82030da61e9c4ba88c50596278c01289d70c823664396873112d600c44b6925924a2244c4e38eb90a9a019e38485e0806330bc05b89cf0cfa31e42b780dd2566231a012c011002a004c05b89cf006600bc4d983611236080c1b28969244e1b4c3d38975186a34fc48b8bf50062274c32d8025066647cc3608527137d00960088015002602dc4e78033005e26cc1b0891b04060d944b492270da61e9c4ba8c351a7e245c5fa8c2f0062274c0348067004a1cac7b581b700d602420dbc65b1ba101ae01789b3002a0044009922700660d944b480b7139e0d8448d86d30f4e25d461a82031a7e245c4be8923020a058c0da81b70c69009605b89cf0da6080c4d689a5002a004c0128011161a19ec340896b0f1a19143219259209a0c8c19389c3075210cc59040678022005400980b7139e00cc01789b306c2246c101836512d2489c36987a712ea30d469f89170062274c32d8bf51046019c03589db071a05a404684e9137d276e1ca80b7139e00540098011006600bc4d9836512d20d8448d922704061b4c3d38975186a0c8c3c68d990e561e3c489803113a6196c4628721098a1782034c011002a004c05b89cf006600bc4d983611236080c1b28969244e1b4c3d38975186a34fc48b803113a6196c411806700d601a47db838d072a0c8c3c68d990e561c8429484e880d300540098011006600bc4d9836512d202dc4e783611236080c91386d30f4e25d461a8d3f122e25cc655897b18062fd4617803113a6208c034806713b60e541df832b064649643c689c31b3219f487780dd25660d2410c92ba93b7196c4118015002600441c685f9137f1c843958b0d24cd0b2e00880150026) (q (ReplayFast.packedGroup 6 0x198c3308911017a499c52185cb145e170451b845f0f261c6c6a28603125628ec6558f5081b3499c33387fd014602740328a332476036451785c50df637e206cd2590ffa18f406c8a471b1237045be8a3712562f146ac8971149e1cb46884d59948e499c521866700c601943b089011ab1036606c87fd0f52496431e80a3014249cc3c252998a8a3af206cd2590c7a028c05080d90f0649ce39587431a22293a06cd2590c7a028c0508a4701b2344452787f70f0d499e333865b0dc6354a92cc7fd24ce172c51786c724b2290a933c6c30cce1ff4051809d00ca48ec92c8a430d8e28bc2e28df8a4b31b0c333865b1aa7028c050806300ca38546a94df99bf2106425e4d459486198c0318667042a1cac70d8d45144d494e1ca832aa28b1e4c2e58ff70b291ff63c9857d228a28cc2c680a301421ff451f8d4f8d0a1a243c147fd80ca1e4c2be9145146616342098667089a1bec3db834b1a9e1fd452987f70b22028c05080631d461ff448886631aa51ff6527806300c202f40718a23077e07141d58b0d0ffa49466bf83f2a28b353c3c9863d0146027404180650ada451451f923b0fee482c5278a2f24a2290c3638b3d1a2228dc3968a470cc61984488847d021e16e2928c0a30142018c032865b0dc6354a91dc41308a1451632a8a470ca6290c6a780a301421fdc3fa86ef149e294c3c18e438ec61cac7214eb182ca180a6a7c7b10dde28fc3d886c30afa1e4c31e80a30142019437d8a2f1fee163451984311d62293c6a78d109d63451452987b10d8615f431e87cf1d621cac33c892b178a1f6a8a2c7b10d8615f43c9863d00ca2fac37786fb148628fc5178ff70b1a28cc2189145149e1f3c480872b146e19e42a29229925632ac68f51458c7a3b4c6884ff78826113276bcc2f120d3aae2098b14974315347fb87de937f028404e822f06c209922cdc6df1741074e0e98a43137e1b6c2cd4ea586123e146b3c7990abe2442613c3012289166e76b8c270b36153c2a8878f0f16150c0e98a43137e1b0c51f879d12e62f143ff8d6712ea30bc5178bcd12f6237c6558b3f14661f7c3ed82db033a30d47528519092a1084373858f144e033c7554ea593ce024c4d58b071066357c42681fd222a19f41ab8421005e033c2c74c2783a6290c4df86c3147e1e744b98bc51ace25d46138a2f1dae32ac3ef87db05b6067461a89e7012626ac22d859d1066115422b86c1045e476c513880306aa080c0538303064d309e4df86c31dae03c46b38a2f03a6290c03287930ca6197451f87ff089a16343ce8a3312ea10c45e68ea4937f3b5c0788d67145e074c52180a3014201944df87a112ea30bc613863d0f26194c32e8a3f0ffe11342c68a331d4234a2613cd67145e074c5218ed701e226fc3d08975179a16640419229147e1ffc59f8a330d6e11ec2ae8c26967f151459f51018aba4402914d229149e074c5218ed701e226fc3d0897517ea028c0508ea10f7d48d62108692a4531d4c6b381d314863b5c07889bf0f4225d45e6859901061a4c2108ea51466110484ac47b0d6d3a9604f809d0a8a15d406780db1d4926fe04f809d137d3b5e84a8a331dae359c51781d3148648d491d4cd5884233543df50959dae359c51781d3148649442d085a50a861e2c22a92290d7e08bc35b8a270ca64252928cd67145e074c521889112fa48ee3ce92298da21b5c51f8a27243b194c6294ed783a6290c36d86c303a6290c3ce89731956168485585430f1628cc76b909583a61e743ff8975185e42542c64eab86aa3aaa84aca3f084238726b3c1d314861b940e98d67147e290c05180a1013a13042618455081a108484a87a112ea25cc6178bc5195616742d2878b01e21f7c1e08bb3069208bc51386d3238b3a8433c50958142027c04e834b1b66288c09e813f0176244411a82651d1b0d545134d6783a6290c051809f013a1b7c5d084c1098628cc22a84210a8a459c4838891179a25f42ba87a1019e0d2c6d98e8c937f0d2c09e8db31445074e2cc80a3013a160c4df897b12e62d3465581d31cde28bc6b38a330a8a167422a86f1098139be6558bc513ce028c05080931356117c68f85a522a61e2c2a8854f0ec61db43ef86ab148e06743a090591cde1e0a0e9ca3f03a609ac9138a4e9acf1a742cc86f1178d26fe2cc879d0b071a74051809d01061b0c365921d145d074e51f8d8712e632ac4bd8b4d12ea2f3461786c503a6288c91e9095013e02742a18f0b1a3e16846b38a2f01e2160c4df50958c7e471433e863f0d3a16640fe8203144e425422f8a2f0dfe2f1a84accab178a279c04989ab0b3a169435591530aa2153c16c876d0fbe200c0ce883283a728fc6c38973195625d45e687d90b3201fc0418631247a48a491d91c5022a361c4ba8c2f0d8a18fc040807f010619f40e990951475493629b863883a7361c4b98cab178a25d4362863f13ce024c4d5854d0fbe3f3475c88c70b3a0b6c07a80f303a6481a91eca330a8a16746b384210ae148ee51f85912453361c4b98cab178a1b144f380931356150c2af855d1e16168448880f501e607343ef8eb905b6481a913c9e7012626ac6c3897512e625f460f8bf5178a248c6b287bf0fb631f43ef87390e6e1dbc8478b24a43f19f43c68326a43b13048fc84c2a437105439052158842359a904c6d5040634144f9504995fe) (ReplayFast.packedGroup 6 0x28fc2c680c10cc6198448880e3144603645258357019e196c5218d8712ea30d40178973195625ec5a680bb014a1b144f38093135625c49588a370a9a01ac2ce920719e64a8c3b78a5292e30b3c1898a3f04ba293c13587930b2a1634060866f99e63ed2167c25d149e0c4c13587930b2a28fc2c680c10cc6198448880e31446036452583570cb6290c6c3897f102e25d461a80bd0f2a180c38d871f059e1f5417f83951456466c1c940eb8c1203aa189c25d149e0c4c337899901b2292c3298a430caa291c12e8a4f0c7a028c05086c30d061e744bd8b4d0de228bc4b8836f08be364452987f30f0925c612e8a4f164e25c4529466f81b2292c60f867504ba293c189c0a301421d4c3c1425d84ba19bc189806500c21ef430c466f8d3a194c3ff431384ba03ac06c8a4b0922020c0328a43062628fc32a86570cb2244472d8a2b0cde28bc3658761a1fa1e72337c25d06de16640418a43062628fc32b84830146027422386f109790c4e06c8a4b244e361c529897517ea0c4a2c1c16507210c4e72b825d84ba036452587bd0b0628cc3378a3f06261b1452187611b8d0c4e06c8a4b19ba01943c9825d0b0628cc2c68ecd0cde3fdc51f841308420c4c31e867d0cf21cb4523865b0cc6244405d85b71ada2f1a337c7931a9e16322c1c313019e097476680d914961e4c040807f0106019433786530caa195c32c8a43122213ac05d85fd0b6e28ec2c18dbb250d19be12e856d0626033c06c8a4b00ca28fc91d8de10cde15cc6ddcbcd19b119be1898ecd0ada1e4c040807f0106151c51d8f3f0bfd0c4e06c8a4b0626288c1ae866e99db1cb433d466f8626288c12e87930b2228cc06c8a4b19da28dc2a2866e9aab10c45174ced81b2292c5ef8ecd04ba1e4c2da84190b6e0c4c51185911466020403f8083179a2fd46768911018617fc9008a3a86273b3404f825d0f26164451980d91496027409f8137069603c40808b6714861e844ba8bf5062628dc2da8419122233b632c86631b7628fa189c0d914961e844ba8bcd0a8a497490a881284bb3b343c9808100fe020c032825d0caa195c32c84eb122217f451d8d55146e33b451183131466038c6a785948627288c2a686570cb2244432a8a4701b2292c3298a4306263a843d0840912ea2fd44b3831b0f853a8604f809d0696040409a431381b2292c31e80cf250e102447c9205062621a2676c0d914960d5c03f808101061e4c766806504ba195432b84eb0bfa28ec6aa8a370a9a036452586531486196448880630526291c3de879500c21e8467689751466259c6a78595017a0bfc51583bf0721353e2238d4e9aab020c766825d0cae036452586530cb224447ce8a231caa03641ab8a4a99db151c06c8a4b0cdf036c204425d9d9a036452587bd010201fc0418a3f19da355432d86630cc2290c4888d87014a25d45e68bf5186a09741a58ea11466498c3378a371f3a288c06d92871476463c51582ff07420c927cec7930b8e040c735466f81b2292c6c38975179a370c06d80d91496361c4ba8bcd17ea47746e180dd0a8a25ec60189e7012626ac3378431085615bc7ce90d5144d19be06e8c2f0c7a279c04989ab0cf219bc33e4ea18106020403f8d550cc63a8406c8a4b147e196c5218d8712ea2fd43de8ced04ba0d2c8ee8973195630d43308911014a3b343c98595019e02f405d802f1a0628ec9588a3724c64aa2958c6610cb61e4c92552a997ea15342ce89e7012626ac2318b1f1eaa34d2951c7930c7a279c04989ab0d4e1aa422a85bd146e117c2a68b9108c628bc03586ff20b2289a750ca3f01b2292c6aa865b1486361c4ba8c2f0f7a33b431e80a3014201942108ff70cf212d4750518f8f262d0a7cec0d91496361c4ba8c2f0c7a028c0508d8b16fa1cac5178a078dfe1e0a12eca3f01b2292c32d8a431b0e25ec5a68c0312ea30d4617897f0cc2198c48880a50e0a3b343ca87930c7a020403182151f3a1cdc39c825d144e08e41aa8a07040619f4048842124ce463c2158a330b2a02ec1a2518f9356024c41389e7231e49ce10d8802a4cf2fd47aa518f93ce024c4d588271a6a200c443830104f620da12eca4312221e4c31e80a1013a020c133825d0dfe0864517847d0d56117c51b810f0b793e7606c8a4b0cb64ad45214d558f7a33b451f80d9149618f45238d890e5a362a676ca3f01b2292c36186c51486196c6aa87f919d9353e05180a100ca353c7fb4ecd9d9a1ef43b08a43231e28bc7ce80d9149628fc362872b1a6d3e76051809d0cae1bc434484bd098616a47ce476180c6019432d86530ec149663658d36a31f036452586cb0f3a25d45fa8b1b1d99451607185d89aab196c3298d549d9b371406c8a4b1bf31b0c6acce4d0f3935160bb87fda31e14da345c8f10a6d0366051809d01061ff406c8a3f0ca6195c3458a2f0b8a1bd424184bd0d123712345c0d9147e1bbc6e2872b1d06293c3fe868b146e17042e48a3314461efc4c5898511fa2f146a28a530fea1ecc1a58f349a8b036451f89718caa291c329887514851a2e06c8a3f0ca619543778dc50d16291c52187fd0c7a028c050809d08be1e1c3d687f504ce294c51387630fb61b3c76640d98ffa15f43ca80650cce499c06c91451f26198c3308911017625c46e287af0dfa47ca4b8c083010201fc06c80650afa1ff433391451f26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15746eb8911072607a41a0834906ca044a5e4d21514862f245259283146e1f844cc88fd195e38048c68a2f146e290c91e8e21146548f6517856d247a1744951d22f14454a0e5e48a4b0b3242ec0e28c910fb9489e1848f26a42b48545138ca91792292a90ac7dd1332265c60f8bf5252e292c90a8a4f1d471efc3718ea2a42b1f744cc8c1f252e385452552058612015c51551c5933232bc8554eb38fee3aca8cdc0a1013a099c0f08264a31f105423e50d5814602843c387830e861fe2764c3c11a3915ee060857b08823b227fcc5591f6b03045974f9d810601942ad855f0aba13a45b689109e7f00740b34ecd8fbe3afe0ce85a09ce715147454e67885a15c272bc09f013a018409f813d017603b270ec3650f6d37ae4df8a269bc30d0c7fc8346981b0f5c6064dcb88623a2a5eec0a301422f72336c66d086d36ee941845f203a23626d9c1e90725363e2b38798982732ac5e28c12968715a45a14d6393ce024c1e483cb160d34ee1e4876f0fb9349e4cc899711fa2fd466a857095e7317c943446183ea0922189c39b0f810b3e1d683f084bb139c2fe41f98dc22bca06ccc53144d034e6f5835d1d7d03060608a33062628fc1678a2f086203645258065247607e46f080d31486196c523825d149e09ac31e89e7012626ac23087a712ea25cc4be8c2f178a248c6b786790e561cc45938a5320ea2d9e3ef87db1a6a0f241e5926888c307e40698a4316ce03645258deb06ba040451142cf83f2034c52180650626030491d80a3013a130c35784ba83f307e4511831301a6290c32d8f93059e118451f8d89018228cc06c8a4b0f2618f43d08975185e349c8638a2f0da22df2693c0d914960c4c0698a430cb63e4c0fc8a23059e1e844b98cab00ca030491d8a330146027451b85d30a8a1b946e5859c88c3034c5218b67018228cc06c8a4b01e2040c8da8a36859f034c5218ea116cd07e60698a4300ca0c4c060923b01b2028c04e81150bae176c23881f881a70c4c51f80d914961b14069879d12fa248c167907508c228bc2e38e6688c30c4c51f80d914961b140608a3301a61e744be892312ea30bc12e863d012626ac5be8d2920b63624155846081a70b3c34e87930106034c59f85b90212349a069c0d9149603041898a3f0d8a1e744bf881712fa248c4bd8b4d12ea30d45e68d3b059e019491d825d149e09ac3ca863d0146027425d84550b661aac10c80d30faa363c1a28a23072a1e541a581c51ac60fca6c7c395018228cc1898a3f13ce027c04e809300c226ac09e81370696033c6c780ed20ea0c94052878f0ade15d2069c63d062628fc06c8a4b0d8a03043ce897b169a019491d80a3013a12ec22a86ab0d4e34ec16785b30832130c34e825d149e027c0698a23026e36cc0608061003a03b2069c313147e036452580c114661b143ce8975185e1cac5bd81cf0c7a19e42158433179a0b3c040807f010636ec3318a470ec61bfc5298a270c3a080451d80d3250d36ee189869d04ba293c6d9c7430cc934ee69382cf0f2641e2693ca2301b236b259fc41908f90b3e1898a3f01b2292c36280c1146628dc3ce8975179a0b3c59f8a2e859f020c34e8483062628fc06c8a4b0d8a03045198a370f3a25cc655854500ca48ec051809d097a12ec16780f10b41120e20c8482859f1a743ca82cf06960d141a181ed0dfe48fa167ca37059e34ec693446180be1c142304d3b84ba293c189826b0e561f541ca8a3f01b2292c36280c114661e744bf881712ea30d42a287950c7a279c04989ab1a7625c419584330856476c06e80d510060d2441383c11adb0a9c1f84d3b862628fc06c8a4b0d8a0304519879d12ea2f3433b88129a4f0c4c51f80d914961b143ce897f102e25d45e68c2f0f2a18f433c8b7b06920c4c51f8d890cc6198448880a5146e0f040608a33062628fc4f380931356490c2b742cf8d3a02040f686ff0471030606c8a4b062628fc12e8a4f04d61e543c9863d0146027403280c10842104c7fb82cf0b22033c693865b0cc6290c48886c50176038c51183570f3e25d46178c350cf219f439582030faa289c1ca832505fe28ac69d84c1171628dc0e98a5307ae353e1a48255068534ee1898a3f0f260974527826b059e164406084131a4e198c488863d01b2292c32d8a430d8a10840718a2306ae1e7c4ba8c2f0cfa080c5138063042a01947fb80a1013a11542508ef504320982693ca471a4e28dc6a78313147e0364525806501823fdc16780a3013a13042388a430d8a115469d8b4d12f639ca69dc313147e036452586c504ba293c31e80a30142364469d8a529a9f0c4c03280c11fee036452586c30dfe289c6a78b4112f6415a6a7c0c108420c4c51f863d1c39349e16780c1084203645258313147e0974527826b0c7a074c5298e61164e1cac69342cf80ca0c4c0608ff7084203645258a3f0c7a12d42e68a23059e36244b886c5148636cc3d08975185e3a8c33f49718f3a2d4433e42cf81b2292c032831301823fdc25a8421147e18f405180a10cb6290c6c386c512ea30bc8e240c184ba293c189826b147e1e4c051809d010616542c680c10cb619844b882cf097a19be8c48482859f0b3c12e8a4f062609ac3c98595147e163406086630cc2244407180d9010602ec2ec866f256125c603f808101060b3c51d825d149e0c4c13587930b2a) (ReplayFast.packedGroup 6 0x1b1c33c84211c42373a25dc08114a61fcc333826b0f9e1cac6798a43097636242e58a4b0d8a2dea25dc4bb0102294c3f9866704d61f3c3958a430c7e028c04e8e3b09862f1c52584211d2619e225dc66704d602045298cf31d3a1fcc3e7872b148618fc051809d01061b0c5bd86791b12108433784ba9a8728cc2eb8a430c7e02045298dad0fea3b4c6c686c30df6355433c4ca58fe20d2c3d983591c09175e6a18a2f0dca175a3ffcf4f0ae1175e72f87ff1a8628bc08a86670182028c04e80650d6e312c23585d708a2130a3ffcd43145e397c52587ff148e32941ae822f144e1b4c5e082030c82028c050867b0e561b943c14e9d8aba10e46e747ff9a8628bc333869d0ffe04540308e9d003e157421c80e90b293a766a18a2f0182020c0328bb31672156c2af84e912221ca40f48afa9cbf02045ee8a529b9f16347c985949a8703046a181a3144d350e6e7808114a62f74525835d0f4e25ec6018d430092465270ac08114a601fc0418e151c4315642ad862b0fcd3856333869d0ffe163459c8d889b9f020452986d114962f763fa8bdc9b7f15647858a369b7b19140e7867a9b77033c92b4d439a86292c10c80c10dc61ae26b0cd61043d350e1ae8d43253a28ba6a1c0c104322bea652c0c115f50b5e3b787dd05ae3fe25e4ce9d0f392bd67008dbc9313007c07440d39c8a1f72040c0a301422f240698081146e2bd44c48ca9148618fc7598a4f0dfa1e0c6a1872b03ea36fa4c4c0d3010228dc6e7857d00c2289c4c48ee101d2156406082209313020451b80d30cce028c04e80651466262451785c50df6482c260840d08a126260698bc9194a290c7598a4f0ec6291c31f8081217615f451b928315ea030404180651a221cac6a985610ac626226a9c0c10f313296069808121760d6451b8af50182455c51780490862329424c84551ddd3296069808121760714471885d03a7036c090408181a6030405180a103a6288c7108a2f194a289c0408a331aa6290c3718e150d6e1e0c52784550e56397a6a9c6d513ce024c4d58dba994b388451780d30146028404e8ca906c6290c31f86c708be1bf46a1878304ca07d43958219194a19ea040c0d31c4228bc0e98a23038a16645e4857d0fb2199c4f380931356289c902835900921b540408a430ec63acc22f8a47149e407445b885311b244e409084991456033c2108f9d0b2902062be80c101460284040807f01061b8c3c38d530d6e1ae423d840d046a007c2ae8ea5022616341f087ad068538862cc80d30fb244fc7108ca90cce030437486b900ae08d45158ea51aa544fe0e98a23245e28ca86ac6351c6738cc3df41d381a60d940e990d5148521ce4398222a1ab030405180a10dc638543c186b7149e1cac22a8e5f14663aa62e7913e9cbf151475441d381a60d942cc8bc901460274041869d1d66293c0e98a33167a28bc2e886fb241647e426041d38d3a166404f809d0b9e38843db813f027a28bc37e80cf01e20eac22f8a270b4a0d34101890701b330d419540d39496036452186c50f3a25f4491897319562f144bd8c030fb22f243b18a4721aa1dbc3b689e70126034c51b81d31cbe466c31c928b022a1764242853711de4aa6951882ea517034c51b8a4b01b2290c362879d12fa248c5e4876d0ede1f643b18a4721aa25ec60189731956074c72f919b0c722f1494592a387961f7a945c9e7012620cc406884d11ea4a2c88a519b8d8a279c04989ab038607140de8833105e213469a91150d4a117c51786ff144e0d6c95d4e5f8d8a1e744be892312e632ac4f380930c6a07140de8a231066213488a845f145e1734519854508663a2a069ca4b01b2290c362879d12fa248c0698e5e9d470a9c15683f89ac713e431d40d3979203645218763149604246b180d31d45358e52580d914861b143ce897d124625d46178bc90eda18fc04989ab0b8e170c5178a331b9234a491e82ab1ac641d482d8b229d471b143ce8975186a30bc31f809f013a024c4d58137027a033c1b08f59144e080c6cc9123065613ec1d483ab210103667518a37149603643ce897d124625ec601919b1446042491e83c1078e28ac184834306920d2c1b08219144e080c31a83eb048d48f660a879ca337292c06c90af9cea1e72751ca4b03a6166406c87d91d461b9c3729205145e174c2ec811501b21e744b98bc50182369c3ef8a2b215e3e743cc50af87920f2c0e9879d12fa248c4b98cab12ea30bc5e489e7012626ac5238d890c821da44b8867b10661cc44269027222a070c8574ea39496028c050878321aa1cac5238d891c1f19046c540d981821b0c36980d8979303045e486c31c1e292c36986c5144e314c5214e0f9792383c6548a270daa28bc8cd8a330b961f6c9448997149e2fd4751519b97922bd451b8e0f1952289c36a8a2f247a27ec51989f72545383e5e486c30cce018c8cd4af58d86199c0318af51496383c8cdca430d92289c1b18d4323360852707caf5149632a47078a270daa28ba57ac6c301821b4c36286d1144e290c57a8a2ea507373c0308309061a28ac07483c721a63b845195215814e0c925e4cbc91d72292a7fcc63f0d512f265e483c714560c241e08ff914661f6c4cc899d195e248c90a90ab01e20d0c91ec3652545485670490ba9e6b0d3c79a4ff99ff20c2406087991baf0c2403f855b0abe)) (q (ReplayFast.packedGroup 6 0xd64126406180c201fc51f80c101061a4a030c07f147e01843778a4a80c301fc51f86db00c1024e18483d706810186041807f147e1bcc0308a3714861b0c0608e8d00c6294c3d1897517ea30d434c81f51a5e26540498a4f0fe62c9c59584911d6a1faa049cb81145637c48f3406380fe28fc3d3897b12e62d34737406180fe28fc37786f31496289c1aa808300fe28fc37786db0de61b0c0308a331496290c3d1897f102e25cc4ba8bcd144e01fc51f80c113ce024c03189ab0d3234bc10881cd03c2354c2a185611d0e291c8788dfd0ae615c43238a2301ba10b421188690212200c18d8349104e0f0417883f080c316641b7807f147e030403180610ab21a642c685950422170c04fc01d01d1020e03f8a3f0e561d4c0418a4e813b007c0b34083810628cc04f809d04d60d2c2be834d161a0d3c513898b144642ec65488fd195e395c2e885451b86290c51780cf08be1e922bec351149509ae13588fd136d09ae4db8db71496020c5198caf04d628dc6968dc31446033c51b8a33013e02741b2923684d709ac0418a33018215f440c8d2a8afb16646db90bb149515ee3778e3a84d709ac1848a2a84d709ac5258351248112261d0917884d70c341358a270912288c0418a3305fa0d4c9374489961a262c47e88a3010609ac5138a33022a01fc51f89e7012626ac5d98365061242ec1fd89af145615146e18a2f074243c406e8e67069a4412135c08300c203b403f8a3f0dee0bf40418a3307562c344c588a304d60d2c1b3926f144509ae17e80a1013e0274133826503ea0ca406d8a23067a04d2041c07f147e1224525857d04d63b8451b80831486332c517845f143e16542bd8590943f3c2c488c80f120d09ae2448a4b04d6244403f8a3f137f1bdc6b3491180c203a400f8bb30182018450f80e88913344403f8a3f091209ac4df820b1222038c7508db6937f26fc1a58db6937f09ac03f8a3f0142027437982668b370e543e3448980fe28fc030801f088215742cd859906de163424485948b3701fc51f808304d6166c37c8d37178d166e0418a4324b228ba244c5c301d1020e2cd826b010626fc2a1855d0abe1564244891108f62dac52549bf84d601fc51f86e11f6a28ac1898ca9137e262c52590ad1445359e2e78d4386ce1eda244ca37145e1efc4c5898f195e307c491879d091216722cdc07f147e332c2cd8a4b1a6f1734688ca2318e32c14699426b944e09ac6388a4b0dae28bc72385cd14462c1489b4c71944e09ac6388a430d8601fc51f8d371a22363269bc0c11a8608d469b8bb31acd34de03f8a3f018234da6a1c5c100fe28fc66580c101061af423d80211a6f11048304c7180fe28fc36686cf1496332c517426b84d634dc5254bdd8db61ae2135ca271a863704521826b08aa01fc51f86dd01821ada135ca271a863704521807f147e170451b8ccb145e09ac511804918e22f745238a531b9a1264210826b14460d640e280c100fe28fc36e869703ea332c51780490afa020c74a86b908f608642ae82490b2a220c0678c2b024137364f380931356236c46c8bf5178a32ac3ed87df0b4a0b6c0ce88249b83170451b807f147e1bbc6658a2f04d6288c05180a11b8237345294dc1838a117c4f38093135640746474d4380fe28fc6a18eca9b1b1b743db4d4380fe28fc3778d1184d638ec5298a23038a0d2c03f8a3f199628bc51380490afa2c341d5898b1322215c40b81211b460fcc0678a2b078216447708dd684d701fc51f80818b9e1bbc70e407f8102294c13587f500fd33ce31f8d1080ff0204529826b17ba290c31f8cf31b1a1bec51786fd19b6293c6a1807f1a2228ca03fc26b00fe3fd45114cf384d602045298901146e2f745218cf300fe288c6e78a270d9237047e84dcf84d601fc5118c3186ce30c26a1cd431da536fe20a8fa69a8709ac04087f514a509ae0408a5304d61fcc6a14d9d8b9a16426a1ca4f14960d441d58d43006a292a6c4c28f0e45350e525807f14461b0c36286d31bd6290a135cde3149609ac6a18a4e977f15845df4d439da634da69ec3ab23de47ea135c26b14951ffe5e68c2f0ffd329611383408baf30bc61a91ea84d7175c521808114a634f43728a2f0142028c3c2872b0dce289c6798a470c82199c135905712ea30bc33c8d290cf610845198d890b1a1e5c70a45d78102294c6798a470c82199c13580a3013a1e744ba8c2f0bae28bc3e7872b0cf219ec2108d8909861bfc70d8a268baf02045298cf30f3a25cc6558975185e291c320866704d61f3c39586791a5210845198dcf1b7e156422f8a3680ff350c2eb8a4f1da6343c03f45d780fe2d044bd85d71486329452586c51b3932960408a530cce09ac6a1806300c21f4c65283b9072a02045298d4300fe24d44548eff1d6a289c10180c106460cac17e80db0f3228cc2ac8dd69a8701fc5a0897b0bae290c0408a531b0e1fd4525407f8bae290c31f808114a601fc6a18e050fea292c362879d12ea2fd4710ccb5149d381676990131b19350e03f8a4f038a43540408a5300fe293c76987f5149619cc3ce897f102e25d45fa835d0e6e1ce40e280931356080c1d58f551a8536b60e283ab1aab0fcc1fc82cd05e5350e1f983f916460b34337c89705e512ee5fa8d5080ff350c2eb8a430c7e0204529866700fe020c1358cf30fe61f3c39584bb145e) (ReplayFast.packedGroup 6 0xd240df8392a5df1e4c34c84490afe4bb63ea92eb876e4ba61da8072a5cf1f4c3e783b717f93c5e3c98f16a5b313245924b1b8ab22c6c56292d919c225cc5e2897517ea1e5c9728ac30f860e546e9838aa5cb1564562855b0abe157401187970f261f7c3ed83c107160e4c66483b7157e05a43b181a91e1e2af258dc55916362b0c971c7f325ba2c4c970c3b516612c6e96c8ce112ea2fd42ac87931aa22afc58d8722a5b333844ba8bf50ab2157c2ae8023051e2afc96c92df9aa22b0a96cc55925b22b142af855d00460a0c59892dd8fe6438296dc3d701261fbc1a483611f054b662ac855f0aba008c1478abf0c82156c55c81e919c225cc5e28975118a150c3c987db0ec62af435c86e714e6019c6c64c258ab24b6455e86c30abe1574011879303c208a453986d30dae2aec6128a98a5b31b0c2ac855f0aba008c3c986cb0d9a1b1454c8a731576082c61252d78f261fbc96ac52b0d814b4e22f88d29adb0ab46b652d182d201cc0d583b505060e2a967c387231d4b3639086610cc6246a965c0e31b394b269648a770d9a2b4a964c6c50da629e2877cad90da629fa030c06121dd438603090e0802301840084f0380c23c0a5fec06117f91d2e030874a9dcb01847724cc580c23312767c0611d9d39a60308e6897a701845e94d4780c2351a67fc06119fd19c6030867099d301846744cc980c2332263ac06118e900660308018802f018400b401b80c2006a7dfc0611f7d2cc60308b30965b01845964b2180c22c8247dc06111f52c4e0308b1293c701844f149db80c2276a4ebc06113ad014e030805280ab018402a407380c201ca4e9c06113a51d3e030874e903b018440e52478a8a491c3d052c78d8a08145bd82ad06454b1637292c388de1afa960c06113ce005c00d8019257b011c35f52b995f61adc2378a1ea56f18fc362867896af0d845ab52b38e861c92958c0610c16181c0394143904e050c4194ced8c8233b294ec2bf04294a2e1b09054a5070d3c8eb526f8cae19644b4511980c2006c88c525981a20c92762c0610c42188c762520780c2481c3138625002d48de6af8b230602344291ac72d19e5481e03086270c4a00647df89688ffb18cc83a87fca40b0f043f7511d80c21fa43f38c4d03660f7488e51f980c21d3c391511b80c2006c88d51eb8ac218145df85fd23d3060c7554f6583663d928f3c45d0a66126a8f2c7e11c063fe28e0c6070c0546de0308019002e006c48b51958e424654392519b80c231d439287e9232b198c8c7c2e50521455e0308447220e1a4c34b8ca70a1e0b04039513f8a4e1054274513b8042138c14951398dd61ae25cbc6ed172d44de0878348a267022c047847b21b3007c0894f318d8a151c7984eab83523aaa85dc63f1a5141660d99058a15b1b442188494a1171b7c35c5059835617fa82bc46d0b69413617c8264a05b0394066501385ea1e12086c10d0109403e59e85451332265c4ce88fd195e2fd449188131b8616743df87c30c6610cc0bd84650e721ff2719c7870f0214bc3958e330c65096e030825b00a53fbe290913281ff03fc0424fed85620bea7c8c4311f213fa611b86b89f8b231c4cb87e29f8339046a84fb58a56287a7d7c2bf0715241622f876312093e767e283129a132f1446187df0fb6178416d851d1a113e3e3208f8e9f27139c23d4f918d8e24127aec50109d53d3e2a28f0ba4261efa769ca8b040629b275ac6050bfa060c0b34eb380da1862755c0c302cd3a9603080171e053a865578e9d9e6a298a749c54903fa2c62746c3bd0c0a17f40c1850b0c313a1e0e2922d1a553a0e11583409aef036c1a78d769cdf071c0e4818500a204ea731c189077d39861b1839303d208e272fcdc50b39395e03080190036005c4b54e47897e130428284509c4334bc52e49e780c2279a70ac0610c4e3efc00c80171c0b011402183489bfb05041c94deb8f163fa26f1c5451fd933ce3638cf29b2b0d4c6ca4dd786ae46da6e7c7051f211d36398874c94370c3450d4dcd80c205fc0394dc78a9a403a034c02b00d115be015856e9b8b00fc9034dc18e823d7203dc7d900f5366601e90589b231b2c75e4bd185fe2f426c6c3551b31356e2ae8fc09aa727448454d37869a4ada697c34f24dd34461a6904c9a031d548e04ccb8ab2398a4c1c6c9130532a62018fee98f7191c6c84b338f262cca61fc6c922752f1e32f8fae9767198c8f44ba587fe47925b5c30923cd294e32b902c949f0b8c86c4a4b8a4e463a523c6891d55208e0f18822948712fc29184c2947f018400c8017003624a251bcba5145528ce2378fa4945f030c63d4a2b80c2005c00d8019141d289e53e822f15bd288e07180cc943f018461f49e78032340203fcab521562b0a030c061145e01fc51f86f1143d0dbe108869881d7217448140c193161f0a051c365135d028661a8dec81070f043ee4065a46a204a030c0611496020c05080a300fe28fc377878280c3279c3ce897517ea0184710406391ee2c1a030c08300c2108403f8a3f1d06292c0318a53164e39841b780eb1ce628ca031c07f147e3a0c52589e70fb2018424280c100ca0d4450f86f30db6015c5218a2b00c628dc59784110ab2112a50fc0831b89279e0418dc6936f0c3c3cc49ab837a356a3d2c5590f3115f63e18635055a12460cb8178885b2f34409426b8092))) (q (q (ReplayFast.packedGroup 6 0x24dc60f87d50d8610845d9879d15ca2b5c7c78aeaa73b4c147cf837b07ae156c01086c30bfa135c272844d0dca10843ea83c127374e2463793979ae625cc60f8bc5272b4884573920d15c131be5728ad715be2bac9068c6f1b9d4e265768aef0f3a2d447ca537da7024e549bb897122234444572537795aa1d8c569530580424c1437d86ef089d4c161878021003a0f0436193890cb21bc434886f30db6112c037807109fe14145d9937d26ee186c9cd87d501da0e541bc81f304320cfc1999305272e2bb44d98a6aa737023c9c3539995da3a2c55b5377a7121bc49bb538b8f3a2b7a9bec6f10c424dde9be9376a713008421086c308a20ef422780710a0a2ecc37286ff27161e4c9ba8217011e4e249c0830f07820de40f98219271e4e5e60a879d15ca300456f53958fba266449b8c1f0cfa1e7456b43e387c62b829c2d38515dd4dd63109374a717180c2fe837b0c424e2a9c9c97115b14e4656f8a79271a2b4a9c7caed15022b6c9c6c20312e14e2e04793898faa4e1e17d8e3c87c70f8c56f538595da2a0456d8f991b194e0e32f8798a703396456a864715a54dfe5628813156d4df632c9226a6f719044b853798c020dec3ea53778d2219641878021089613fc28286010a5a0e1c23f86b303e54dd62fe855b08a2113c28284a10a594dce1db8072a6e312bc9b7c5050895441e0df9106a6db25b46eb8f6aa6d701cc26f8c74a6d306bc0d48392a6cf080c1a6824884bb159c12e4c3386ae30ca9b2c7930ca616e42db93638a562cfa0ddc1bb0c694d8610e935f8ece1aa298dc01926354d762188c2f179a35bc9adcb7d1d2743c42bb8e930ae14d662ad8f9f130e180a890c595019e44829abc6090ab639a43e7874917fa06040c48f9f0c06261c2ca53558f0a1dfc16e82b10de60bea9a9c8130ae2151c55c5351860e21a29a7c20b16dd041e2da85b708f2041c752534d8bc2230c4b9534b8ca61b8435c4feb828e3faa9a4c6270c4a279a9a3c10106d14d16186830b10754d0e32986df22ad4ca60d6830907263d9415a8292972b3efc3138625172a1f9488e8e150f2a28aa88ec6270c4a41f411b911d0f2a0c2c99586c0a23b08dc1a493290b662f1a83ec30d002e08dc89b4b959f7e18943138b951dee005a5cacfbf0c4a189c3f4911d07ae0f7499c8355236e2e5451592c10ca61b0c83e89249f7f3efc00e93190fde0f741ef93149f7f1fbc1ee83df172a4c549a180890cba3efc19f86c0a6873c0c988534182c628fa99fc85f02994cf61c982e30691415e2df9056a67708ac1a4533987ba0f7c00d53378b26329c074533584560d1a092c595024a1632999c6ed08d62c3a998c6ed25853efe00d84731f7d4cbe1ef810b06914cb60828346a65711dc0235329869244dc985932300854c9e1d583f2a64b11e41e983d5262107e632981f8a64711dc36053219746043c9854f819cba16fc2928f80a63f0b843c2531d8d8642bc535531b802e006c4b25319821e15942de42bd8f0e1dfc15e82faa62f139c390531588ee11e400b8046972b08d432f8b9500314c4e00d80170032008a988d2c114561abc3c985bca61f08dc6a385bca61b029c07e530b8cbe19740214c2d86be01243d38c2d02394c26291847aa60f08dc1ee83409f7f3efc2b185bca60b3b1c2e9813aa6070f5c3f7530185ee1e0a97fcc450c6d4bf62a288d2a4d31c9439081f10521464e3b592689b6349148c94d918ec6191c6c843ed845e0d121f1d2fd0f860f8c3d0897312fa2f144918db10fbd0f8e1f183ed19254bf64c58985131e307c5e289230f421f7c1f48634a5f71df43ba82c48813151c20452f3a5e617fa97cc55b1a064bce2fe815d09be01ca978c5670ad224a2972c3f118720c8a836c36506c6014a740c5c11d013d861da8f609fbb1c042e58fb786c61eda682c5cb0df638ea612c20b0d2d30063b18ead1b050a564f9863f180106fe670897517ea156414a8ac3037e2c6e6028a868cd706c40d98f0e85170a2c00c42958ab22c6c55d8fb70e862afc320875b0e5606fc543855f0aba008c2a182ff0cd6309414a8c0120d919ae543839706a22afc32085431fba0a540fa8d051a7d0a56543839705fe1e5c2a1879303e609a414a82e5168e2b141e3866b115e0dc27dbc55916362aec0df8a870abe157401187970a861e4c9728b3106a20e5c7db8ac516560ad415f81f3184a3f7617f8b870f3e29cc4ba82291fb94b962ac8b1b157606fc5438543164e2b147dbc3c70fbe2664335cc1f11460bfc1a88d3f0cd621aa58dc559037e2a1c2af855d00463edc105820d16621d4c58d4fb79f6e1d4c3c987d50afe1a627dbc559037e2a1c3c98fb7031a1d4c5938695158a1bcc03d4fb78ab206fc543879317fa1a6434a857f0de62c6e5938056837f33844ba88c512e62f142ac81bf1f6e0e545fa92f319c225d44628973178a156458d8abb037e3edc1ca8bf50abe157401192f925ca4bc297cc79303c60a0c67f4fb78ab23edc56252f787a600627dbc5590ab63edc55c52f58a561f6c360876315793ede3cb854324a906fe2ac8ce112ea23142ad8ab90f2e150c0df83d71c520e320dfc3d7072a156458d8abb037e33844ba8bf50abe156c3cb8fb725e70edc978c7c315853ede03982b507263edc3f741bf8ab2157c2ae80230ab61e5c3c9806f00e233fc0f081e307ae) (ReplayFast.packedGroup 6 0x25746c88928973f2bb45538a8115c62b14535845f186601245cf51599b421e744ba897b12e6307c5fa88ad11be2d345e2940b22b248348d78ae0a2b32a8453d8add157e456453251afa41a2a3417f83a1235e0c4aa05ca9515d22bbc5538ae3158a0bfc1d087c10c8e117c353870b06e136462a28d90a80b13fc207844aa7ff13fc20793749a174ffc1c286851b26342c1f0808f27ba261ca0287d50c060604a04c22102cd501e54882ff06e550161c286ef1a164ffc1f082e1011e4d5a8acc45f22b14d5e9f38e3c9b432bb45728aa315824fdc56f49b1990626c2685d3ff070a1a146c983c11b4211042ad935902823e3c68587e50c424d5c3cc82fd0192059c043896b0082010c48b817d07360cb41b98135115a3dac45c8f789b430e143778da127fe18843f287cf07ba395c6988ec4a807150c2b38569280325b47458968a7ff02344c393b8a28f0bfc8a353fd956e2a545748ac515c62bb417f835127f7191c923517d975226e26d0c3850d221a146c983df1a161e5c2b38569008a0104021931d068a18047c7816700de05f4225917d096a1be409b83689a171e642ff85fd01924c721c2cd0b0ab636846c9935902ca4c742fe837b0faa0e1436183d70ab64fec3cc841318f217045b853fb87824de621093e2a63b261c20780889b43342c9e4855b07821b0c9bc87d526b21f3c1ca8f8f030246140b38eab096a1ea406490850bfa1f941f0808f05ce18c42e1834506964c743ef8999133e307c40b87a71b42299a98ed31d15d94fe656b8ae515d62a8c482cac115be1cb448253f78ec61f8c8ce8998a7eb186c00d801716e14fce25093f0a6f3342c9e4937907c20b849f9808f27ce18c43c287f91dc23e3c9ac53f39a16156c04789870bf94fc6206847aa7df030c08953ed95ce1d8c57053c1a7ce1e143d487f8a6f3342c2ad935903563e3c9e086210fca4f9c98f801b002e059c0379378a7cf12c42828540a783342c9ac81ab1f1e156c2fe84ff081e4de69d8844c9f1b1df437f821307760b12685cd0b077a3e349bc87cf0fca364c9f3856727814fae10982c4a7d32b6c5748641271d4f9e1de844f096a4f9c2b0856918f14f9e301816527a32dc463c4f8d9b26342c9e88f8d077a1bec22785670826180c9f2c3850f313e367c693e18782108436193e29f1b0ef49dc84210d864f9400d80171cae113c4b189250e5a3e345a0897b0f3a1bec88c53d187a6342e1de93b91b264f4468583e1077a4ee49f28a1327c21802685c3bd27724df436183e1077a4f942108a131a154f9631085fd260b159c2b480889a174c14301801b002e287c72b87930a8625b44b189250d82342c6e74a138036005c5098450a5fb117c97e53e3a7121f7c4cc8997183e2fd43ce8ad715ca354457553df935a1f529e8c08b077a364c9ee860327be17f49f093d1096a023c9be86310b723aac0c087d4a7c31f943e753df877a364c9ee860327be17f27c7c0bd1f1d4f7e04593d105c24edc3c286fb0fca1fe29eec5670ad2021a9edc5b90c614f6656d8ab7154e2bbc5718f9919e53e567ca8aeea7af31bc9c08351270a1e7c4ba8973185e30d45e287dd26ee4e8c9eaca9327a727cc53f53d1889e114c00f8a12a76f12c42828452a6fb1284206844e9b274edc6c9937d27924bda9dbcd9326fa4f2400c93b70d22287c00c82e50cb20c2c0f953cf8b5211ea9e6c5410f094f260d981ab1a054ede9db93c8a797263418953c981164df42ad801d279212d42c88f8f26b14f26045937d00420074226806f02ce4d629e3c2e11c794ede33193bea6fb364c01093b726fa196434893c70032058c0d98601130e137c9ba53c7861e0b9c9e2c28903e54f0e1ec83db00314df69db8d93004210841de844f09424df40d992f6a7831f541bd8602a6fb2ecc18783c126f218042fe8163070e1e4c00c8a1f07b207cc5e381f50df64df29ded29715014ede6c993b70de24ef29dfc2e50e454ef66c993b70962008422883bd277201bc00e81670c024ef430185610c614df6361938118de25c49be4c6f98de2bb29bed37d15b54ef600e81670c0200649ddc2e10fca1e129dbc021089e112c32c869100de13fc9db93b9836606ac30053b7803a006450f816705ca180c3cb81f2a76b0f7c1ee8018a767023c1f04f8f82fe059a6c9c08d1b26023c7c783e09b0b2b145718d85154d4e965778ae718022b827c7cf8f0ab6364c046801d0c4217f47cf84d702ce05fc9d293b1896a164264ac2ff19294e962ad802122be11327c7c0211f1e4e9426b9374804b00943ce40ed827604f40c280eca75f2a3480f8a62a75b2ac43238aaea75715842da53a9950e151454253a5811a364c04793a507c14e9e3ce8ae4a74b3e3c6c9808d00420074982816700de4dd6378844a9f1f364c0108f8ea60b18843004f8f877a023c046937507c1364e18793050ab62d54982802108423e3c37d844d00e213fc28293750ab617f430d8bb31f3e0dec3ea830f136e07b46c94ed7926e38049d193a09b271b8c9c086fd0df6023c1e086c305f61e143d5834501e23b5c3ef8999126e38049d093a3154a2b0c5738d9315c14e8e9c0939ca7432b5455d8ad3153a4e7e22f8c7aa73b19f46e7820314f53b5e5538aef158a2b8c22f8f951dae16927c7d3051f3e0dec3ea939d0a522ecc361842107ae4e241e087df1332)) (q (ReplayFast.packedGroup 6 0x2e7e1c293b3027e162c7b886db088e1a149e392b10c163c6421086c3244e3b1c1e083d5038e37545cf922b247a36827b8c3850a16113437284b1096e4f1c9d992b10c12162c3058f19027e108436187f9263e3dc29cdc30f04253dc61e083d50612071c6ea836927360a1c7b8923f068a506675284e50e494f1e1eb813e9ed318847b453b3870a4fcc5ba4d17870e18120f3c9db076a39a209fc38503ce1a1468b93bf27661bbc09f53b3804246bc7d481b300353c662c28f18827f04fc0f3838527e6111c30486f300ae2a4c5488a6d15060d547268dda827f345c0f38685070a0cb4377813e91630e6c4588cb4865b17ac390413f870a345c8d781e70d0a50642ad860b0b16161495893bf07820f7c0e38f710f32503c186832d223246dc020813f072e26cc7b551af8ace007c27391ae9a2f079c3778d16a6af015c54a4d17a862345c0d993b303ce4f1c68b81b3070a1a4430d801b27ce0b94170935713b60b143e6931ea6af4f1c68b81b30c36006c170935728634f1c68b81b30fca188400d93e7263d4f1e0f386ef2862345c0d993b328620e14a0c86091a2e186c9f381b3278d50c61c294190b0a162c30581e7088e345c2f486850fca18849f394310f6a0cb43cc54318fca06cc36186f3263e3b1c7368019002e44646ea90af12a1505655a854515854f260439414a2b32ac48ac8ab69a2f345c2b3840f27920e12a17cab315222b945608adf0a8a204c32382ff234550b64c58985183e2f143ce87dd15d945669068aae9a2f345c1c2941903ce1b0c37986db0dde18242238ec70b0a162c305855b07821084a1693ab22b250440e38dd4a85b11f40468523278d345e1c281e70d0a50642ad83dd1a2d50660f3838527e71bc467753e180ae364e54293a91d15345ea0c940f0f31079e0f38aff03ce0e146c985eb1a1606cc9f086090a1611340d986fb0dfe0f843108d16a7c3142c5ba923b00423ea400d4d9383ce0e146c984b127e6162c21c93e128593dc614280190cc63dc2a16c6090ab61bec9e39163285306bc0d58085061a0332458c8b106e14f861c281e71b2612c4285919f15fe11443048f6916d21bfc68b53d7980a2a2a68bc3df07ba395c00b91b72232446c1cd835b1a2d364e285942908a5079e0f393d70366364c9d9d3b30c61364e1c2850b233e364c2ad858527c216e437d8ff70676326a9f0c1e7070a364c30493e0a857467c3728ff70d814f1e9e383e0a7af4f5c37d942aa7af364ca1581e7070a1b0c21086090dca1bfc1e093d6a8570e142858d932853156c84293c90899509e3c282f91c1f015c5478a8b15262a44769872d1c1d508e2dd8eab0c09079e1c28d930c12142c21086c303ce06cc3f2862127ce508c98f801b284b1bec22654238c421f940d9931f2843395c7628cdd8036006400b8963124a1cb466e8f8aa83b18f4360938083cf364c2ad838503ce007c20791ae83cf364c2ad9411070a4ac430485850b16182c2858421089a12dc37d81e6a81f0c2c186808883cf0f040e3940f1baa1b0c37286650fce07c40f3877d058a0e54a0e941f95ae2a445728aeb0e5a4f2c5a08dcea83b1e744ba8bf50f8626cc5345419a822261c00b91aea82302340d589870c09503e1e083df038e1e646ea830b061a254448b896b12d20e6c4d94d93870a142c1de937d276e2dd491d8453003e159c25a85f50c0a364c0d9856707c206cc04786311e4e0cec2dc53ff92662d045ec897b0f3a2acc4098ac0a7e72dd42b383bd2793007c8d7c5f50c09412655a8ac31ce62baa6c9c1b30fca188498f801a8beb060c0d58166870b0e148248d930d0a46bc2fa522b850e1c8a8d7c55b0e460e0c3cc45f59b261a148248385235e505c39185f5070632628d7d049070a364c9ff94109b2746bca0c93c920925074a0f940b070a364c1e086c3245610e4a07522ba10a505a8d7d41927924124a0e941f28160e146c984210c3a188457f941727e6287c84286bb147e249431f922b235e2492a0fc3d320915076a0c93c90ab641241c28d93084209745a192f90bfa021c4928089050e4214391863d0df646bc88c5419a0920e141de9416a81f1beca0754178e421c943c983870c0550462fe86010f260e1c3935049a09250442208d9327920e1434293bf282e3ea41e086c328321bbca0dc017281d5066a0893c9070a412434293bf1b26505c7d487e50e464f9c14882b10f09505e9df8d031ee6059c036918f0e454fd62b093f4a82b005c88c801b12da1874a09ce73004550461c2904927cb1a1437893b89ee715a47b98016a77706ac04285690bfd4ee6a028720a0934eec6c9838527724f241f08d93070a4ee49e493bb0ab62c4400d8017124a287c02386bb147e18fc2109049235e48ae37d8968a35f006c00b86c312e21bfc9155049a09246bc22653b18ab617f42ff90851f1e4ec29ddcd93070a4ee49e4855b011e342c57f9049010e12d425084b10b223e3c05d8d0317164eec31853b9877a4ee46858a13260a17f47d4923b235f01c48ca4a13877a284c30187930e41342e7e19194870b0e146858685235e156c9f29358a35f0e143778d93070a46bc685540f92d248f44b2540d96864c742fe51af87ae1bc48d7540b802e14a46c851af8d0a0c246c78685244e50146c889690db630ca758c3091b1d36462b48eb0986725944b6802312c6) (q (ReplayFast.packedGroup 6 0x2bb2091c34102460d225e1c76317863272a46c3c715055216300948502cd4e2ea45938b0f3a2b945518ab315821d8c3239298a91725d44b98bcd178a1f6ca448763157a204c5575489957e204c5585487806a2b9aa40c7df290250daa42c5690bf9520e4f38ea5068d52063b1944aa8ff14ac23e547d86960d1aa3dc0c3008551e654883c71b414e669cc9045a08a2adaa3bd3550e4551b6a36834903621802a38d1b71b4e4c6aa2bc18110c112de59384b6a7cb17fc3018621130d4f6e1ba83710336053a25bcd15096d0b4e1ba837305a609e268ac62313d704fc3f744b7a7b6080434284b70ab62c449e084470de61b6c09f86c31e5227aa5dad237160d27ae3cc82fd061a2ed44f5896b122e008c486803712d2246c4948ce106a20e6c68a8f0912ea25cc5a789211aca30d465580a720b6462c88253db840212dc223855b26b23e3c2c8856d0d0a04fc3f7861d0bb2045437986db0d861e6443080c902de0bf41858bb513d625ac4948917004624344b4891b12c63c241d0835524822d3c39a8733014e406a25bc201027e4f6c9f284b6a88b446400c8e8b12d912de2b085690f2e12dc3f754098f2e08c41a444b788421b0c37886db0c4212dc9e453ef955e2aa468f8a96896f006425b823106920d2c07893ef15d62b845618f0915494fbe72a942ea79318849e453db84021a1437894050896180c0379408969f2d3c3cf53b18f32353c33192938176010a603cac3156a301c5344f0385021c8a509cf0304560d041a4836127dd1286a22935928b61642100c2011426512493484a128ae4eca934c7930ab640441de8f86894308047c686e5094212d409f8a1328922c9c3ea926908864614a3093b103120ee4272831f056a47e43ca94710c62022c9495269a89211441de806f00e217f4301903724d23e5c061808f27b5284e1008a130f26156c1de8720a8eb0bb41b8547387420dd2a38c5b901762dc29e0c66305161c8a509ca1308421b0c9e0850b089a4ecc3729468a8d7021408580cca783284c100946b27661bfc037807109fe113ca21860328c23e5c00e87250522164404782f72781516681b84df011651bc68181b1019a51649c3546f82ae0584a2c8072a8db06a40b0834903d202129a3c34906824d1c021546b942608047c686e508421b0ca34c05715222a2c5368ed3151a0d443cf946796a2448aa32d45f1cad518e2dc8799021e198c02154618bfa516c3014f8da10a377c3814a138402284c285919f089a12c47b4813f16ea4ac49d98f8ca8bf005c88d91b722325176492839b170d3e367c687ef0c4617ac7e18f02a76317fc9d88dcd017a516618f80849427517437f8a131f1b0c2c186896b1236249448b839b170e25a2509c13f04021fbc31187e928ba12d437f8b110f32198ca2f8a13088616440398f8f0c061c7c7c64a13877a284c392860305c65162a2fc06f08a2164407380e506d212daa2ec13f0402421422687210e4a180c03780710f2a293ca2cceab0691514e68f8a8ca1f32b0c5708d1f1549383e58f906684031b0c87c82010ab62dd4228844f0dfe515c7075427a86e1f7a25bc3430682010c1188ea48403509ca24945328b212d437290f90dfe128425b813f0d865124a2e83bd0c0611440378f97017a00740d68eab26ae16e4318808f04720d1c1a587d51cda0e5410081371522299c6d390411b4551769ac918528b706b47c74201a892108422883bd00de13bc30181ad1d5616e431885130f3a25cc4be8bc512461f7c3ed9437289a1d8c9bd8a41141a274453c8a8d040241d48125459a84e512422694579dfa1f52a2ac23706913c0e00b8f0313ce0d22a13d42721f204fc36194550dfe383aa2ac4210d864214226844f271201bc27791c11f2e3aac0d680c928ae1b9ca2a861b2676511aa2bc6c31c1d31be637879d12ea25cc6178bc50fbe1f6ca1b944d0ec6373c5705455a7f24e043ce897512f625cc60f8c2f11be2f148df87df0fb64ddc4b8867900560aac9f68dcf14222a3c56e8c7d1aca40927cacadb15d22bbc7ca8b031aa1514e2fe9445077951465488ad715ca2a8c53e8aeb0c821cb4904544f95162a3c76986410cf951361e38a8aa8970f1c5465427a8863a3425890f90ff21b0ca139444a8874214226850b0bf9509ea1392b0a87b0f1c5494c6f95220f1c6375437878e2a3a87cc13f08421b0ca1b855b0ac21fbc5ba844f164e1b9437f942127ba4e0487c834b287a2b64575944314fd51263048b74a84318843119420a88f005c0b354458bfa4ec40468986a88324dc60f8dcf274d50de09f94370fde188c3109445168e5102a22c66503e200640f687e90efa0ba2a21c2032725510636184210f32503c185830d12d2021c0428cdd12d550f6a1e943b287f2b5c5568e73157550f65728ee9006950ee3968dcf28732d044bd93cb0f3a2a42a1bc6e5210a113422787e90fde01bc03891c10efa188c310816710c2007400b829705d21ac43cc543584064dea1c2d3d70f863544774413f827e3ac41c24b9f8df6114a1c2cb9f070a142ca12531f8ab63a0498f85b8a84b1bbca12543385ca0b84162527787a60c2493b543187b2188400d5411850e1c9a5cfc13f173e3ac62098eb0a78f14b400d4b9f870a142c5cf93b38de61bfc226531f8c363a92915c1b3282142e63cc8311061e2dc27b8d0b91575) (ReplayFast.packedGroup 6 0x13fc9d9844f002208042fb92f3050e2d8c09f84210d86322c5a18b5f120a198c664490592d22494494891b1ae6080ca334805985e448a227c201002217dc97982870d0a1c8a008cb63280249a40e69273270217dc100813f08421b0c9be8fe30c0640dc48287bd1e3608ec37f93b3089e13bc3ea8011072a0e043be93910032144c30d8d8528ea28545248ae515be36841e483cb100a3002a3ad3810f3a25d44bd897312fe30bc46f8b4d178a304440b91bf274225c433c82ab0fb6018e16d93e90ec6284439e83cb00c54fa65068351079620bc6a9889527c7070c6aa4d8595da0d446c25391844a0ba26c2c79f12fe205c4b98cab12f62d345538ae3143a27845628d851e12462c68f928f0166358278dc90516c6500493986c30faa10841ca93e91e364e169c08eb9294e25c49c882030ec629ea482c5f704024df47f1903716c65004934830f039a49cc09f84210d864e1437f948907160a2400c861b27124f8c5e189050f3a51d4a3e490595ca2a8c4828ad6a8eb4e043ce897512f625cc4be8c2f11be2d345e28923237e4e843ed867912e2373c16d873900562844a3a8aa0a9134e149d98071040217dc9be8fe32792180aa3ec97512f625cc60f8bf511be2d3465587c1237e4e84396873914222b744ea8abf15423c248c58d1f20ce02cc58f544195b62ba4a558aeea70b500493982010bee4df47f1860302ba40dc5b19269061e4e0409f84210d861c0c9c2947d071607ac4ca828303e24f14039861b08865264a1f948b296651043ce898b1aa22b92a3ed381270a1084a36c395294e51b457294ab15d54df6a00820124d20c3c93985f7027e510c9be84b105060e2c1da82bb1c7951b66b98975185e4e04a53939d296619f2a22c5452069500610085f724d249cc09f86c313d62c9c9f2815d061e1084a10828907160efc17a82e903da1e6297acae515d652ac56b526996c617dc100813f0d8650347f18d9112d224a44b1926925ea08042fb9273281a3f8c6c8808708421b0c5939420a4e717dc1008685136e49ca9e4c15d077d4df62fe85ff09fe057403952738d221a145b185f7040204fc21086c3281a3f8c6c88603206e25a4494896302ba49a437986f11236257493992f5a0d62592939c9690c8e243445a803725ba1874018896b00461e8422f93c912f625f460f88d319fe2d344918d650aa2153c14d86ab20b649cc413526980860114a3e4b6396c61b6c7c651cd82c60e4a7c6c6e50dce3e325b1c5f70db6080437290850d861b9c6c88d1916c53c8e58385512399346632f89b696c71084a1a45f78ab617dc68c86ef0bef15a42ad8797040204fc21086c316c6114422793b7077a4df40389401288a1f541ca8b2724d21bfc10b94350bee058c1c981e928d917de2fb9381271e3c6e53e8ad715be2b94101834d0ec6428478d45f78ac21e744b987970a861e4ca44852d0bee0e4c0f48f2325e952263cb8793222d50d64b48925123650d44b1425184a20ba2a22d4010ab62d8c227845109de0ef42b4820108421b0c37f948917665112a44cb632802156c22786ff0ac2150c21086c3270250fca4c94b3274624ac499886917b2522418c94aaa967080c53f54018ab62d8c372844e998f331c4e04b638db615a42ad854308421b0ca0085610ab61bc4a02820108421b0c5d98b6327174e2c9cc4b638ab61bc4a02879716c54bd65e28cab0b422afc97a8ac4a963071453154af851e0e4aa56c6850f312f0e5758aef15c22b0c5738aa50f3a191c5e154ab9b9e2c0c6ba54a995d629fc57087631a29521e5728a7b06b6521aa53cad714ee4ddc68a54a585be1e12a4cd43f27fe19f2a22c96912da246c4948087124a00dc486896b0112021431f879d288a25d44b885490a962f345fa80690aee05ec3e1540395ca4a5c53d53c5a78a006288bc019051208c40f94c33986625a268ac35b0e212d8e68a86850402364409f84210f321b0c2a194030fde18842fb8b6328890a468558abc840308043718201222e156c25b94990df65094842806f00e2142ca5185c10bfa180c81b8f970c62007470f808f052118b6047862c85230a4439254a38ab651842c854a1846e0d02a4fd29323e552762ad946126b2261ca4dc08d1f1d526609f93f30401525e56989f314f1470e10191c313e54fce3fa87e8a22f080425b8d198df6113a25bc6ef0403080425b8d190c124fca68ccd19222d524602b879d1c9a2a4aa3ad08f02f13c9e6028cbf1cfd346609f84b704024fcc2ad86851a321fbc3cc8ec506160c340434d19896e08049f9855b0d0a1b0c6ac879906160c344b544b784021b6c25b9475040252443ea86f1072a525c5488ae515be2bb43b18f2726b2050417f8d189e4f2bb434286c3280a3c9ca3c5497896e51d410086c30de60d44a4b4d19878e346473f5497a6ae015c547906b15193c9e2b08603206e515c7935495956e39cc562547584021b6ca3a5345a68a1e62a3ac201096e524437987cf0faa1bc41ca86910d0a04fc21086c31f0e1c8c272940504d20ad42ad8cff149e06040c485ff230a52545488aed078e0bfca3a8da6a92b35cc4bd897311be2d3465591bf00ae2a0c5368a8d292a170c2d58369068d525654a89b90c622a1c0c88d1f231a462c22f878b0aa21db4a49cd990d55524625b911784021bcc02b8a9114da445c549548fa8f2))))) (q (q (q (ReplayFast.packedGroup 6 0x16ea482c0110c122dd421086c3120a10e457f8f95178635649fc4905802218245ba92b10ab60cf4285813f08421b0c10093b3173e3e548df8165120a0c3c141946d071546fe30293e523e20c4498e4b9fa5620a1c5cf87950cc647c40b2890496eb156c2208b7504012e7e95887270be64dd22f4c6ef173d0cf619e80110bd617a4285813f08421b0c37786fb0dfa1b8c7fb84530c124fcc3909013965e50e47ca4e3d8a162bfca1245d3a96218d219ed31f202604fc00885ed1c7a276c2e991bf1f2e2d7419e840d0bd2142c21086c32422114c25a86e50dfe4e14a1c8aeca70b4e148578af714d54e162109384a4234c7c809813f002217b471e89db0ba646fc7cb8b5d058e0a6c361843b0db64e2c4ec8a1514922b945768adf154651d43239177133a248c82d9075242218d29c5c6db1c7a174c98f813f002217b44ed91bf1f2e2d74361947d202638f4379813f002217b44ed85d3237e3e5c9ab8b5d876a2d728dfd013002238f44ed833d263e174c2f6850b027e46fa809c0111c7a276c2e986210c461fcc9f39013003546fe21086c3237e114c3729375285e1e744b98bc528ea52528dfc6c308761b6c9ba943a9c7b0044285833d0c3206342f6813f08421b0c8df861d1c7a114c37286ff18c251a271ed1bf0c364f9c98f861d0ba63e5c008850b067a18640c685ed027e1b0c37986db291218741c782dd1c7946fe008850b067a18640c6931f0ba617b421086c3237e114c37286ff209250fc9ff93a2a37f46fc21086c30db641246288d59285d46fe21086c3273241248df8453287e4ffc3728dcf29164e9a8dfc4210d8610ec36d938a867b510400886090b0a174c220931f082610342f4850b237e108436185b902121e6419e942b290e507a8dfd31f00221824a2085d3088210e4209840d07f617a421086c3289250848df8798a90f1e744ba8bf5070a513e8578a68a37f0bf41639155283e4e043ce897512f625f45fa88c711be2d344918cb5237e277450c8ae715862b645528ae1272618d4319855103fa38ac78481950a322c22a24c44126f1510609f8011282717b49589375861247c25fccbf90f394c7e57f85d29e333e1c3e845d3802217b42f4813f08421b0c1008f190ba64c7ca2489db0c1252b49f2831112da25a45b89412a63f142c98f937508a14c7e2f68f190bd24ac49f291f1062210843618b75263d4f96187828307254c7e043942127a12dd618494ac8ba7004409f8201061217b42f48393295a0a1c9588b74802300442e9840f0ace17f27cbc61b0c3e006a76bc5c1263d38165528ab514fe2b646ca8a689ad33e2c84c8a7a8ba7174c6b48011081e104c3908e050ba61bec37e86e30dde159c00f84210d863b5c229806f1f2e4f949ec9439a8ea015c4cc8937289d3b5e09f8011081e174c20987211c0a1b8c37e86fb0dde108436194390b821ea43f48ed6a873174c0088567081e104c3908e050dde12829efc05715253b5ea2093df1dae2664a3a53f78c422d8c00d53df95ce2a945708ac3287a4fda858cb4d2161174e008840f0ace174c2fe4ee995ce299477494371ef14e261b483428ba700442078567003e38142e98603206e4f7a9bcc6c308424e249bc944d287a50dc320872d287219e2a1dd43b12e61e74a47543b978a32aca3a8eb1954e2b145718c6fa08a347a2e9cc6f0c4200442b3840f206e006c30e802108261c84702801f0c063e5c036829702fa103409f84210d86174c75884390dca1bfca1f904928763ba4a434eb19d624e4617b93909d63455438145d388421b0c21d84410db61bcc2e98ec7295a1fa43be82e9067a0cbc09e942f0f3a25d45e68bf5196a301a637c0111c0a159c207903708261c84301801f1f2e5264036840d18de1b9c3fc8eb1011e4f9ca5286c098df10843618c6f28832a54577839b2881526636186db0de65226a448a9515da2bbc540839b06b600d2a44d47d29032a4487d8aeaa8fb2f8ca3ad4810fb5519e1018a70a5d31f5421e92e8a8b32ec410f5269a4d22a82a00cab11aee29929cdd2fb27360e2a9c8c22b05d14df69bb8eb8a4e72a8440a926995622b7455f8f1b8a8a347a758c01b05f617da702ceb1002117de292878489633ae43ed8ae515462b7c560844f9332191c7008c9c802300442fb84b1002235a42274b638fea3c02227c44f040217dc0088b631fc6180c0ae8f7528492d8e22780110bee080409f8b63061e0e2c0f88b2e96c71b8c3778665165d113e00885f7089e12c62fe84ff2849113e09f82011e36113a1c4c72707121e62227c0110dde080437d90851b22010c022942500e201bc09f93908023080400885f724e6113c9d984ff0c060e04392444fa4e604fc1008011089e3c6c9348b630bee1b0c38184b11c093c6e5d985f91b09381678d87951d5e36447024eaf8f2a17e47574f1b88423c6c27f83bd25d64df478d85f906120e4c143828d00e606244829459281549ce0088201027e3cbc93993b300de01c427f8d91008a010c9c8d36b271b1e541a44f2f861e3cba939d2690022080409f84210d8649cc31e879507160e3438f8165259a25a49c68924a4e72d8c934844f0022080409f86c324e54df65af8904a4e7108439085f9071a0c444825269802217dc100830919313c6e30183810e4d361618794ae96bf188c188816524f6502a227c5f70bfa) (ReplayFast.packedGroup 6 0xcf45408ae315da0d6c55387a712e632ac4b28165096e17e40d983d32636502c30d86090d2117e68f8906a896f32ac5538ae31686182425b8690867b113c32c86570f2a1e4c0bc86f10de61b0c19e926f15ca2b7c2fc8c0104324d1c1e083d507a6368430d80168bf305945a184b713b636841e091f0867b113c34386590cae1e540bc86f10de600443618351067a30cc7c687cf0faa1dec1db83b500e614442fc8fa320d60f54412506b8726497c9a34fa392c641ac4944f8d93b618242f683b523e23d946b9943312ea25ec4b9897d002e2f345a68bc512463e32619c08d011e0224a0581651f450cf632c86570f2a1e4c91e8c3316861f542ff833d008a0dec1a44c33967e1e4c30686091cb63ac4619523d811205945a18fa393b648f48f8444f82f21bcc0088699132a113c7d1820d03c2276c3e787d50ef61df41db80730a22135c9c593849f471b0c0bc8aed0de6004434c8d7312e632ac3788aa715c6265410882bf0faa39a42c186090ef625942b393791f464dd29bcd37927170f541e9931aa6eb138429684730d21113e37886c326ea2b7c5728aa30ec6489c2278ac0a6eb1bcc00881790d3226543619375041a07844ed87cf0faa1dec3be83b700e6144426b9385247b0f0491e5385861e0e4c17481630031160e1888582a6eb004434c86f30d864dd27c6c96312ba24a448688b5123625b463d8d83241a0f2c8538f8ca6eb35cc4b98211057e26549ba537984220afc4ca8e26a6eb0c24607838aa26f11a420f44db8bfe17f40ae84db00e544660b28b4323e20e3430292b1031a3ebe2808618896b265425a82109e8f005c88c417982f21bcc00886551cd71a646e0c9950e4532269df8f4697873ebc108457d949616f21d8c01b1d4a39aa0bcc3b10de22a9c3798ae915c61b0c540864715da1e744bd8b4d26c225f4491897517ea2bbc50e89e114a21f0c3df86350e6a06f40bc43b18de21b0c1d8857d26e90ec636180110de61bc45e1861b0c3e0ec456f8ae518020864184922724de44dc412c3d3002d0ec664485610762290450689d115c229e454f8add147e0d5416387a30e2225d44b9897d17ea2f1449188250fbe12440ce858d0b2a170c0678c2d14c50ec664485610f3a25d44b9897d183e2fd45e289230fb61f7c63e809705b61d8c50889d515ce2a8453d8d6520b612442c685950b86033c5328c2d033a2c1c59183b10f8512463ef87db05b64ac43e1863505361242644c57d13b228545248adf156629f45518aeb15ca1d8c60087db043626644cb899d11fa38045fa892321e204fc3df8f5520b6116439a8b168afb1e744ba897312fa2fd45e289230fb61f7c04b82db0afa1d8c50689d115c2423c412457d8fbe1f6c16d8097142227545738aa10afa1efa5e1c6c31b821bc43798c890d862f0c9bacadf15462b945608763089f113c3ed4bc38d862f0c3ce897512e62fd45e29375148228344e88add18221f6c3b583cb10494dd63ce897319562f144bd8b4d20ca29144ea8aa1157e29ec3ef845f18fa3c2468f918b033a1e2c2a89492a63f25cc98ecbc510e932263788c890ab612de91386570cb212dc939d3191d6148468f892b0a33f1d8c75d4f8da1e211646cc4f1983ee0c0410d88349d67138400d4e3d80e23aca644c6f10d8632242584c338cae196461944b197860f8c6ac8aec87c70f8c71e8ae50ec612c271ec3e31ae625cc5e287db0ec649ca644c6f10ac232242fe8a4b1c793ac619e85bc9c7b16f42da81090bb532263618c891b832bb46c9cd5915dd32263fc8c8907824e5c56f8aeb15ca1d8ca168cb499130c247bb838d0716060c30c850726a931be401888a981336846b98973183e2f1465593951d611a466378ac48d0b195c32c8045268d17a615f83be896f292c6448046896b0afc1c7433d8cae1964021413f95be31ec572401184021b8c19e813f0fde0042229c5670036058c3024011802212dc30482010a1612d422944b7840212d425b8f8d26f112de25b855b0402004428584b50dca3fdc59744b7896a0044285820108a71b9422944b58db608062f4833d027e1fbc10043bd876a2caa100c201096e0ef4008850b08a2159c19e86910c1e1a148cf8453096a508c4ed923b18122c7415a8f189813114c37f84210d864f84a174685840212dc1de80110a1611442b3833d0d2218140b189db076a114c9db919f027e1bfc34287d093d72b7c53e88dd15ad1a16342939a8d23080425b80110a1611442b3833d1d1912de25b85e98022142c10085e8896f0cf409f87ef0402004471e84b7087627ac3488dc10de6108436193e128f24ff24f5c0111c7a12dc20789eb0c1e159c19e86051d5630224f5c33d13d6364a8dfc7c32091364e71e84b7081e159c19e8011040210ec20686c315fe364a809caed1e4e2a426c9c6050842404c824948f0ec2364a809c1831f2b3aac2de4e3d8d22080419e80110a161bc4a02844b0ace1034302818302c601cc71e83b51cd21dec34292fa9c7b080437894050022142c22582010022142c19e85670c0a060c30c4201867a04fc3f782010022142c37786fb0dfa3fdc304855b08421b0c80982011c7a0042720c63f19392e7e7208cb4840304fc100833d0fdd241632386aa840300442c2833d0a162414100919f27551a1613f93c6840324143428441244e08025bac0470086)) (q (ReplayFast.packedGroup 6 0x3d142ff8f9f003a02ec318862d20b208e41a34dbb82f21c0c9cd8c891a2a1b0c6dd872b27f229e469e8ae0a7f305e49fc8702a7ff36345364dbba7363224361801127fe29e45708057151a080c1aa879f12ea25cc5fa8c35178a1f7c1e08df1075636ec19553ffa73632240bc87031a2a4fe636193f91ab229fa9fcc63f0ada121402b8d7306a23ae44ba897b12e625f44bf876d0ede30bc6018b4d178a248c40b8bbb285650b43ef83c1186a30bc31f870507962c1c417884111ee23bc9fc8a9329663634891948b061213ec18193410e7a0e5402c82f11eb2268c06f53f9985e50bc61f93fe9f8f36ac52b4df1a5621f0c1438395191534563a284df0a7e110c303851099134e6c0bc87030d86322453c8ad31a2a1d0c00894890f3a25cc5e287df0782015c9fc8a8c9a2b27445068a41090a1b0c5708d1509de1e744ba897312fa307c6b28bf5178a248c3df87db0fbe429c6f84d1595c21b0c68a4df18e720b6ca054d15a52e3f1c4ba8973151a2fd45e287df07820c246f89340991305e49cd87030d8632243a18011291234543ce8973178a521a594d2eb1651521e3ef83c127f2513268ac4850d863454538879d12ea25cc4be8c2f178a248ca43548f802e446aa43ca2513e218fc3ed8c7d0ede521a68ac74300221b0c68a548b8c7e36341ad929712ea30bc61a83231a22448c1d484fb210135164ed85730c6a18cc14d8d449a2b522468a92971f8e25cc5428bc50fbe0f049fc4d158c7e4a5c4ba897b12fa30bc5a68923177650b404b8d14a9131d0c26f853f0c1a1442a43c6350c66065c41788ef0a6e10cc27c86789a2b18fc3de87051a2951b626f94398a7e14429fcc30926e74d047b09372991305e438184850d8632244e68a3d14122b643ce897512e625f460f8d6517ea2f1449187bf0f861f6c63e8633055a1dbc27c940a991305e438184850d8632244da89f1144a29fc3ce897512f625cc4be8c1f1aca2fd4a178b4d178a248c3df82d718fa1ce4a054c898c7e05e49cd8703090a1b0c94b897512f625cc4be8c2f17ea2d345e28923177650b4a1d809719122ad48ee942f18fa1f7c1e58b07105e23bc9ff4c89a52e18fc4bd8b4d285a25d46178bbb0e0a322461f8d14a6830e341c5815d287132264bd8b4d287618fca168975185e2eec4b98bc50e0a31f43ef8d1517ea50bc9fc4b1d8e86508414383b5163a160c4948663061e3dbc6449341072151261e09449289551a61e083c7150a51261848f61284151064be892312ea30bc0e28d630c7613dc95b49df8cc2277a9d5c561275616dc2368469021e4f045ba543b843a1dbc7fc53e792fe205c4ba8c2f27cd412655a8433209150e61438072a85f2fd4931542d807e00f4355542b86aa0262a11c05715153cbe3a19421050e0ed458e8583124a198c1878f2f1ede37441c881ab003150864ed92f2a83f137c28842cf85e20b3aa05c05f164623d45838537032e18e2708c6c30842384410053ff964614dc0e18636a7f33d5495053e79ada260a9f2c4330e6e19e29f0c4bb12e94ede5fa8d5115694e6e0bc93810d864e6c3de93b7148a28444ea8ad515ba29ec6c6820306aa1cac3cf801112ea30d49298d15156134961aa873d129e255441580dd184e34941934d1584060d543cf8975185e19f42158d8d09f625ec5a68c03012225fc40b8973178a30d468a876d27ca0f2c9f053e586aa20bc4a7873d00b24b1c1818032a7c335b439e894f12aa20bc415819707520fca9dbc17927364e0436193b714f22b4c6c6820306aa1cac398879f002225d461a9253155e29e41aa8ad304064f82929c60924ae1f540679252a7c31e7c4b98bc512ea30d461789d1141a290438887690fbe0f2c81393c781ba0ea419553b78ec61b0c75c53a780be3c349d1c8cf08694e6e3618df929522b9a9ccc10f08d2011a2fcc35b06ba29521f1ca8d0ec62a3a0bcc5f907c61bcc3a9817926ad4e5e6e286a6a72b25344cd50659c12299a2fcc3e30ea605e437991170d8617e402b8a91151a419454745f98ea617e29c5c10100854bde2de84a90b6d30260c1860483bf41ac95881de87c70f8c37992f718114de64579375a2820dc297bc3e30de61b0ca48525f87420bfc1b8523d87562d3a87ed0fd0f3d445e34682009813015c548468f8282501a341c0db06a60472258c2b707150f8e0bc868f0d1a1a0c3a086f10eae2cb436184b102ba0c2491383e3071a3d9493b83c1222e30249588f9e87c71cac1ca80610312495c1f18aed15de0d443e344b182ba41ac36184b10782489c604506ba562340a258c15d0d860c24913838d00c2340c25849659e1242ac557468587ae1bcc3f786210cae1e54342816523e20e341df806f031a20962758d908d0b1e543424691a8162d0a2fdc0110d321a443798179132a209410885fb042226541eb830f072605742f445fb861e00444b283910ef605743cc80730bf614427d1c6210fcd3e361c685ed0fdd1a460bc80110d221a62619caa508be2b0a348c6f3132a1a4410892b1061e3ddc61983908d231bcc4ca86909b4313843024c338be21e624b2c30f07220e2c0ae83d9278601cc17d853b0f092096379899502f21a4615f8b6a82f300440bc85f98caa12de34c86550de637020f3c1e70f9d113e1da89da867b0f5497b417982f21b0c37986f1089e1e4c3ca86570cb2) (ReplayFast.packedGroup 6 0x2fd45e28d651afa30f45b34be38d8605e4205938117c61f6c3ef8c7d0ec61dbc5228a1113aa2a843ce8975183e2fd46f88c3d8e72362c15487c088174fb475c409b8136102ca40451f86163292205c09b0d8604fc37f8aa315d62b7c0bc8ad70c7e45dc5248a1513b2102c61e8999132e24dc6578e0117ea35f428f902d1b5a2b048c68d1f23161dbc2a88f5523ba209c69a8803105e07340c889690d2218b45a14dad8816026c6d690591ead36b61e0813f02f2102c04d8aeb187a265c5fa86c315be2b5c4cc89370a3e40b437f8dad12d205948b98d9117fe506c26f854105ee38fa816d2b10f861d1c17c8395292530f604d840b0ab604fc37f81790fbe0f047ab81650622529482c91f10c5a4ac43488c3d0362288c2ec84d49eaf33242ad922112d21d1c59084e7256247fa248c3c1068d026e0bc86c301361e744b98bc50fbe51340bc809b15b21b0c09f86ff153a102c3ce8973178a1f7c1e08ad30fb61dbc4ba8bf5141228f44e6897d1246124463e8cab186a307c8168abb1a3e37c43c783ab06a23d5c586502d9992416493e892481371b0c5f1809a91433aac5b8409b81361b0c3ce87df1c9a50f204dc6c317c6102c04d851f114136b6331828f16da0c3c674872309ca01b439592f916f6187c0fa8a1f278922862ad87df078233244b581650622529482c91f1071a18b49588691036240b41df451f8ab6139c5f8815d0c16180a04dc8a1081604fc11d86c30fb61f7c16d879d12ea25ec4b9897d12fe307c5fa8b4d1956248c40b80970136502c4e88abd23ba416c6b2906707560d441e58b2310924fa444b851f1b5a4452a05c7db0fbe2fd404b8c2f05b6502a04dc7df07822fd404d8cc920b250bc494927d8cc2139c12e927d1f2d50be3ef87db17ea025c61782db0d86502e31f8bbb285a31f48ee8df1a0ce0f2c417409ba5621d1c6f840958136025451a845f093530f6100908523fe2c82450c13f0dfe2a9454f86c30f3a25d44b98bf5285e2f148ee8f55137a28b44fc8c7d0fb61dbc3ce8c3d281513562ad858c88171c140bc813f0dfe1b0c2ee88a113b228545248adf15ae2a8c5758ab30c7e45dc2058907132e1f7c26a94b59b4e2a42472c22b13cd13561e08ab315d62a8c6798f1b0e562b0482c9220881710c431f8c2f17ea2df49f291dd1eaa07f469a882711ca422426a88c70606200c22c840a914305e409f86ff04761b0c45089539ab22b62450c705114218fc6ac8952a15b07f416948a19482274454f8ad3155e2b843ce897512f625cc6178bcd17ea237c5e291dd1eaa1f6c3ef82db296a34d445087710a3e146485654b59afa1e2c7334953954a254c55a54b1863a15d2a57c79d12e62f14a56d44b0fbd529ea538a8aa953369c54254a797c6369a0cbc1970c694d6e2188c2f179a4d6a6b8c5770ae203746b85493850e160c1048968a08f022427549539b921e744ba8c2f208e0aac4a94eab8cc63dbc9e04bf18cc2139c63a457d9d5615f2104c209050a0b124a9c9dd14322b845528ab50c7e10c46e4879d1d1607f44ba897b0a9615244019089179a1ffc46f8953103615dc39e80db17e1521e33084e7134d4eae6028a8ca62f30145415253980a245a85dcad9208f2b8455290bb1569345e26f8bb2991319842738f6f1ba2114a2f7c7930bde50425f8c04b09f2127258cc2c50b0607d41048dc912b904fe5f8813f0eb6276c3a18775191205e48708b1897e33224575813f0e5629f40bc931715ad2c665488a7d15ae2b7c5728763208e39fa09fcc8915be345c57287631632004453e817915ae04fc101834d0fb62fc4929413f99122b7c68b8ae50ec629f40bc87030d8630043ed821d1332267449b8e01124604fc5598ad71ade292450a89d9090a1d349c3d0750c662c8c28b8fdb91e2521a68bcc8902f229f456b8fdb02f21c0c6448b190022522468b830926e606cc1e98f4709ca4acca0b828713b5345e6448b1902f21c0c008948906124dcc68b83d307aa1e4c7b78f469633322458c9386a7372b7c57287631f814e1e53e817915ae2bac572872d262f2b7c88ccd0f1c352c660bc8703191229f456b8b1900223f54548830922324c5c31693870c6206cc0b18f6523e24ac41df818924ad4e1e3fc84e50a7a17dc39282b1270d4c5e2ad8d17294a4882956d1f120d548866648969237f198498b4d1787aa0f4c7a384e51a2e1c9288cc55b0b7e446430f861b1e8e0a346e883d31d5e1c9288cd2f702224eaa58cc011163141662b08165062244645ff83930c3e0a3400b4cc98cc60c3c6644b1982f232245598a7d15ae080c5758adf0c7e1c0c24286c307560d347ea8dbb15220c2458c856120b2489c331939b292625a49a3816525592c665598aeb0c7e292450a89d9158215148df863f2442228c85091e110d60cac2158303163152961889118a37f10cc9f28b03237d52663b684650d4d525629b8632a927292450a89d907821f7c4cc8997133a38045fa892328763d5402f8b2311ea521c289949187aa0f4c7a35487960e14dc0de8636a7371cdc68793e49b7730fc58191dc991336ec0bc87032736322468a94870c122ca4a1152f9a5624be2a43c1790d8636ec53b835528571e7c4ba93f997ea44de65a8ad8a0b3198427391369b7705e4381939b1912156c6dd86090e8600443ea858d2312495c2e6914f06d2))) (q (q (ReplayFast.packedGroup 6 0x207640e87d2a0672dec2b786789e2b40048194e1182ca02226cec5cd0b19364e2ad8d9c9a4b0f1c1cb82ff26f1207e4d392f88fff0a3c0f9417994ae301453440e9985e2df4102935a80c7018c69286ff154e364c0bc8aed15c61b0c40f855b0c123c541ca87ff0eea1dec008879d12e632ac1a891210f1e0bfc68f8a95158a4baca0f80e88fff18243ff481f80c6349437f8aa7047605e456d8ae30c7e2bb450e89e114a21b0c55b84311b921e744ba897b12fa30bc46f89231a5241d482d82ab1a6a209c40f81fd2112009406a80db25493496031817915da364c3818a8115b62b8c31f86c306b61e7c4ba897d185e248c7088d250ab618242c68f958b9a44c2692c06326ae018c0bc8aed1b261c0c540835b0d861e7c55b8adb15c618fc4ba8c2f1c2230d43de8a1d13c229449c782031b1a13ec21583091f2a1c148488d2507824f9a7cacaed15020d6c7ca5091a9124dca82cc0ad01bd3d269338f48a05b34d47d7d08926a22c7a7cacaed15d21b0c3cf8975185e2b6c6b7874d12fa248c4bd8b4d186a18fc50e89e114a24d7455386ff1502080c9b08eb9278e3cbe5918fda9d731d949c386a69c7f002418281d127b5364e0318d929c3f2c847554d9395da1b0c6c94dad8c0a062c7d74ca5861e0e425f8c2dd0f092f8e04d893897ab0b941c64bbb85fe21a258ecbd51c3526b63048b130fff40443e789e311f60604112d35924ad08268a7925681b303644ba420196423f0a09fc20306aa36e404dcc2f186a4244463406382f21b0c09f86ff013608249c0806315be2a8c57287630ffe182411288751332267c7008817193a2b0430f80e915222c7410093590eea387c4d68b12963b156c2c685c322ca299a074c6090ab643843ba80110faa163492b83b70b8603a426dcdf506221e62112c09b0ffe18242ad820900c604fc37f81790d86340c2fe8ecf210a292c3ba925702fe08947ca9478844b18246819257017a1f542ad858d0bfa058c1da92eb06f6453c26d84d7024a04c44b48f47044a0d1a3ffc6c302f204fc37f820900c62a8c56b8ab308622b9456f8a49142a27649c088751802266449b88fd1ade2df47c581cf0e6235c2031c1790412026c09f86c326fa1b0ca3e93810f7a1bfc11d86c30ffe156c30490e10eea00443ea9257072a4bac06784ef0f3a25d44b9897d12fe30bc5e28923102e2f8c04b806315ba1d343ef87db07921da49f440638f3a25f4491809712fe205c4b98bc512f62d344ba8c35185e2eeca168351224200bc7ac83030fbe1f6c63e83cb0792018c58390f3256d1ffe9c0879d12ea25cc6178bc517c61ffc5208a0d13a22b7458e8aae8fff25cc5e28be312fa248c4bd8b4d12ea30bc43a8bbb285a291455887ff1b912f8e54f887515412ca64b98bc528e92c766b78d290e624d6a3ffcd2905561ffa58ccad310ea2b523ffd05b26b5082604d87bd027e1bfc0bc86c30e0a1d0c008820915be2b5c551863f16322c7454887ff165226644cb899d133e22b4491881705fe21ac2a18be315661f5477e9257078e451c0c4814100e62fc48b2831f12d2299c949830d14452f8e49b843116fa19e41558a1513b20bfc0fe886b2112253c82d873c96532c74a5a47ff8c121ffc5594b1d8e8600442058e3f0e86102c9764b19827e1bfc1048aa302f22b5c56f809b0d862c645598b1d15221ffca5a8999132e32bc4568f1b158215842ff8141078e451a3ffc4311492276438287bd13b60a6c6d38999132e267447e87ff124615dc82d863502ee420258ec74319122f8c4ed942116861e4c6c489688413026c09f81790d86082458e94a70e86102c594806f00e2137c6c88bb3124a19849b5440b93b617ac2f6840a963b1bfc3618b1d194a52bc3618dac994b1b0c37f8b1d0e860044652855b0faa1f3c92b877b03121e744b98bc517e2507c03982b50e461e543ef83c12761329637f8eb90d861e744b98bc5194a52a275cc6c3163a36b63ce8973178a1d0c00887df078236b49b98e3f89be14443bd87ce9b5b1e54391837d0fa91f5e97587d6963b1d0c4ed85eb0bda1e744ba897b12e625f46178b4d178a248c20587df134e512c31e8bbb285a36b2205c3b5050e50443ca83908413026c09f86ff02f21b0c58c820915a62a74556879d12e62f146558f1b157615847978da71515082636182090f3a25cc5e294ad0e862c743c98d8925e1082636186ff16321e744b98cab178a25d431f840b0fbe0f041048e3f0a8615849f788c7291a10c46e4831d004938fe3ce897319562f143ef83c1041251a4652c79d12e62f143ef87db0ede31f44be89230c7e25ec5a6942d12ea30bc5dd8da7150634a46e482ab1949082631f825d04122d0c66485430ac2008c68f895c88171e744b98bc508162a7c55784311d161f7c2a1944888171e744be892312e62f144bd8b4d12ea30bc31f8bbb285a102c6d6c9db05361f6c3ef8c7d0ede5234652c09720b641d49504c3d872e451c1fa81c3029d2f8e17c874319120ed4a494b67872e0d441f84b198e8600442ad86091a0617f43ea825d24ae137c6e6946f076a3e3a2f7c2ff150d102e4ed87430bde08263a18c8928420ed417c828704122c642c1896c813705e404d840b15ae4e6c575440b813604fc37f81790d864df4361817908164e045f18a41141a274454f8add0f3a25d44b98c1f185e) (ReplayFast.packedGroup 6 0x63e00b91b728ba446a011c55b0bfe3e3c2ca400d8442018c361800d16b626b40c789ef0dfe155c8df87e70c462d7c755879d12ba24344948037124a22d4011896b12ea25cc4be8351075600c431f8c2f186a32ac4918323169e4b1c6be918b03fa41d48898b168aaf4ac430387d705f21e120c7c063044200342ab895b237e188c755862108162d6c00888790dfe51947558213077646fc2ad808712c2063c8cd4961877650cc3f448798d861c0c2a0879d0f0a25d44b9897d183e0bdc5fa8c351956248c72b809710f1256e3118eab0c42102c30492b11ee61bfc644455780c61f9c006c2210022018c36187f30ef634841dd8e0f0e06003431086230c3a1f94755879d12ea25cc4be8c1f17ea30d46558923012e155c8df941f04a221e472b4251810e094403980e524ad09463be8f8d0502094243cc017236e28fc989895d006e249445a83511702462c68f91dd20ce07f42a88b1e8aaf188c31092b10bd63f0c9ad400d9a421dec110855b0022003412e85ff283e3b52006c6c31a42383c031870304761fcc3bd822100224ac418f92cf24421e744bf881712f62d344ba8bf512e6156c2b687050fb217749ad85131ed213947b784550832011c302863d08fe02947c792490b3244bc1e093af0d4e1aac16c877312c2256c43c821f001a07642ab8868a59f018c966c3dd0fdd383e03187f31a420eec11080110dfe383c31086231d56084c7b991bf28ca463e68a855b010e3e34039818f82b603942c7818f0b9a07227c6c28125f53dce3118621256217ac4ff8fc30cc25192707c2211a2a34842ad80111c1e09742ff8ed5a8de3e3c92b4e0f80c61fbc11092b100c61fcc69083bb0dfe0c7c10992fb05021b0c6b9897517ea1dec8d792f109520f7c00b44a98ab600447b484e50952181405e85929a43018c3f982210d8627bc37f93030c4618743f28eab0f3a25d44bd897312fa307c5fa8c35169a32ac49180971a422d7c8df895d125200dc49288b5004625ac22f8d1f06a20eac01891dd0c7e462c35585510646073c7074d21a56217b4143934093df08842ad80630d8635cc1a8937912ea4ac49798c3516be46fc3118eab124a246c4b583ab13dd1f5e3f386210a81102e03780712335088611086ff00c61f5c2058fa3164e342e4ed860d19130be49e6440b80c61f5c5ad840b04421bfc361879d12ea25cc5fa8cab1636322493e47d78816088437f80630d861fcc3ce897512e62fd4655927d0fae1fbc30e8b1b191332d43f6cae11e362ad23ebc0630fae0f7c75547d780c61f94361840b0fe61f5c3ce897517ea0f747b947d78f3a25d45fa8e3d1a4246bc9789195231e15a426f85f30e4601cc3ca818b1f19102e11086ff00c61f5c3f98c890fda102c5934c898fe61b0c1ec83db1d561e744b98cab26a11f5e11086ff00c61b0c3eb879d12e632ac3f483d907b63aac9a847d78d861e744ba8d0b19123b54967815d26820a343f786210c461f5a76accc91eee322c14687ef0c42188c00d80171da932261ec83db0fca3aac64492cd0d223b52966cf771daa15a41888d170f313b56407896a9a2f1e4c0b28ed50b05342e14387230e4a13949b983d907b61f5e4078e568443018c3618d7312ea2fd461a8d0b0442276c59342218d8635cc4ba8bf50fae46fc03182211f461f9c3f486231d564be2110c6c300c61c0c3eb8d171ae625d45fa8c351a160044a368073237e12143be822125e23aac311922187be1fba110c56902b62c4430185ff0c4618743f2801724421c7c1105221858e0ba410c83511ae625d45fa8b1b198e25f44918097186a32d450c8ae115b22a4c53f90491dea4e1c17f8d109a2f1f5c3618d7312ea2fd461a8d0b00c6348468b92cd0306062c91087e89a43198c391872103de3482966c6c300c61f5c6b9897517ea30d468591bf25e2345c0c1818b244249243f786230bd6005c7c3872505c61e549a35221a37e35cc4ba8bf525e215a48c787230f2a3e3606681af07ba506268bc6c31ae625d45fa8c351a161f5c8df936b00e61e5426f91950e4a293c9a347d78d8635cc4ba8bf5186a342c381801100c6345c3f9948913b61f5a68bc6c31ae625d45fa8c351a16018c68b92cf02ba393c0319221259a2d7c311862106a23e343f2839526820a3400d911b124a27be01889eea6831c8c3ca8392a4433aac1ed8d849f1b018c96686210c461f94645828d196a395a68bc0631eee393c031934100de137c68b936b0e4a1e4c3ca92211f194d0603192cd0fca17ac9a087951f0d4b3698180629a17018c18f937926fa1fcc7d187e70fd2188c68585eb164d342e685801b002e46dc96689f312494df60319379063e084c1dd937d1f461f9c3f4862328664d6e00d935aa6fb018c71e937907760c7c10992fb05023dcc31086231cae006ca2f4f7384ba1fbc97893bb1ee54de603182870e461c941eb93739d5e1fba9adc01725e14d461ed8b5b0fce3e8ca188017262628fc4b68f1b12b94c5e3f48fa32769466e8cd807293bf159c4ef4b1b96362b0a97cd2f107ba005a978d25312d54b3e008807309be507ca0b877b0fd14a961ed93c300364a8600b896ca4fb4c5c55252678206010a8cdc4df23351ff65c787fca4431f949678604a3ff039c6c940b7816e2c7a8b9c0d50add2306460920ca1e71e3c83150338c7e40ca848c74f0c1e)) (q (ReplayFast.packedGroup 6 0x3d1a04ac0950d8600345758ad715220e6c6ba898b126e380465788a329561cb456f806301d23ca43f78ec5058e075c09fcac1142a2764361823b0dfe2a8c22f84251a3e31642a88dbd1ac103a604a86c3001a2bac56b8a91073635d44c58937130a22ac70088a317ea52ac56f80630fca03a409f81d793e629f209fcac107821b0c575872d15220e6c37f8aa308be38ac2178c590ece1d946de813f0d1e340a09fca9115d60e6c958829b04760f045488a49142a276410f8bb10286501a074c0630fca0f041108a90812b018c04a87e70fd2003403183dd1d890256031800d15ca2b7c56b8775027e24e404a86230c3a1f947628eab01d21c0c3ba86231d5600441dd82131ee646fc8c740e995821df43ba86c30dfe2a8c22f8c5904320ba414092b1237e03a204ac0630fde00345758ae50eea018c56b813f04a224e4008877b15be025495891af063e25a40eb870309520f7c1ee8f4683af2b0431f86c30dfe2a8c22f8e4118b20b640eb42798bb2164a04ad1bf283e02520ebca9105fe0f045728a1513b24ac48d78cb511620a6c18f89691316075c052886b04f2153c637425180c600345488f290782088645c901f20f6299a09fca9108022baa074c77b0eea0044a0f83bb04a1025676a8d028123290404a8a2c801b018c33a8b5b001a4e043618f4910f21e744ba897b12e625f45e68c35169a32ac491809701d2121437f8091027e2b4c53b8aad15764d842a290ab171e167423182209307006400d892484432ab483a8a09139a50fc87886350c66065427b8bb4827f4e0404886230c420d443ce897d1246025c4b98cab12f62d344ba8c2f027e331c1108a0d155e28fc3a68d6f0a8a0b1c9c3859c84430d44663879d12fa248c04b8973195625d45e68c2f044235bc2a28dc3171e18d431981770a6e23c43a68b228443519c53886350c661d3489181c309ee4e9a09fcabd155227145008a731ade41d49b089831d723cba048c3510f3a25f4491809712e632ac4bd8b4d180625d461a8bcd185e4e0456a8add142227545588a7b157e088410190750a8a1ef4a45912301222e3c7f08303085648dc7ed40e98d86018c33a8f4910f21884074800d0e0604fc68592dc877b4b744ed875b07793d2603188790c46188433a89ad01d237e47808e569a434f846b949838e62260a4a9ce7315391ff62f692108ceb018c43c861d0fe6003436186750f3a25d44b9897d185e32ac4918097027e1214110895313ba2b8456c8ab5158641242a2874d0ff9254e3ce897517ea35444a9413f8f3a04fc4ba467580c621e43f2861d0c4618843f980e9001a4e04361856d0cea25d44b9897d185e2fd465589231a42121437f8f49090a15b489b861d1aa227745268ac314fe52cc3a68d8d27261cbc7868435119e41d402f4f49985e4e0456a8add15ce29144ea8a7b157e4e7461f8d3d1e1a1cdc7a44d2180c61c0c2ad83091426353c8f8838d07263a9495883bf05c6180c03792db003e13aa43cc063260603a209fd38127f204fc110c80f15cd04fe5fa8c2f1aa2277450c8a4d156a2a9485d873126b903a603182211a42003407484850dfe3da430e86c30f3a25d461a89ad27020d4409f879d12fa248c04b8973195625ec5a68975185e4e0454589b913ea2a345478a87150a4ea443c8a6d20ea35bc5c7873126c23cba09fc2ff027e2ab49238aba827f0d4409f511b87ba2d1a09fc2ff027e491c7e1413f85fe2aa409f8a729f8727cc53840e980c6088469089ad0d861e744b98cab001a4e043818b5b1ed218849348d0b1f1a270c0748e7395a62ab478d8aba93872a5c54c89658a8a2eea074c79d12e632ac7c6897d1246025c4ba8c35179a03a44de89f9152e2a6473989c31a7d03a63ce8973195625f4491809712ea30bc074918b12ca00ec4408b270e56278c6c586791a5205bc21793ef0e9a07f42a88b1681d31e744be8923012e25d455489c51402416c0744f8d951a2a1c54193a91a3d342e4ed875b1a153da603182210fcd3c8e1ef8da9a88e006c6d44d218d86348456c8a930f3a25d461a8f230dfe4f4a791c00d27023484361806304422d6c561879d12ea25fc40b897b169a2b9c5498ae1149a28644ee8aa508be327435587650ece383e61a82ff06a20e5c61d88c725223c8a690c00d0d861e742abc97517ea0e12110c0630442187400687f3270219d44ba897d17ea248c6908ae715862a4c56c8a4d1432277461a8c2f0d860bfc4f98d3f0e9a231c53f81fd0a9e154483a86ff1006155c39788269a4300341c2422180c61fcc3ba80110efa00349c086c30cea25d46178bf5186a08844b0838513ba28645268ad915262b9c55a89f31ade03a453f86ff1549322654989ef872e0d4417f912092c3340c92b8f8f12b706ac3f74221915a30d45fa8c2f07761b0c1c289dd1432293456c8a9315ce0e5c4f98d3f05fe1d3453f81f50dfe49f49ae8ab525620b14134920506e10036031800d0eea088478087430e561b0c3ce897517ea1f9c3108623161a395a494c3d91992021a110c00d164205bc031877516b61d0c39586c30f3a25d45fa8fa30fce188c2ab86ff10f20c4c110487995162a3431f93fe8aaf1e744ba897312fa30bc61a8cab1246025c58289dd14322b8456c8a93154a43e4561863f1b164adc1a882ff258e153c2a881fd085e2c5a110cef71cad) (q (ReplayFast.packedGroup 6 0x43ec56c52dba3d243ec5618b3d154935fe55a8ab714b632d46bf9164a59f48bc52b521195b64114553863f0862466a8f4cab5205b43ec55b4e79951a2b8487d8ae29a4b40b45454d038a1e141c3c44bd380ae2a123d4c6cf14ed0e8e00683a31a4a156c5e986090f521644681858d02fe00443a7949c9a4b0e8c0068e79001a1bbc69251a1821e47ca8c7caa715023654535504995162b6c5568a611bff0f1c8694d25801a1bf400683a320922a345578ae315a629e417f86fb153e525c1cb834d114637fc31e8e590e863492824c00d20921bec00690d70d86463ca11519ba34615c28c7c63f00ae2a145368a831da6295c2188d950f1e3152824c00d0df64124a1151379a6e29ba895cab121562afa2fdc1fd0bf5445e12e85610bfa1e6452586630b7a4c6402150ff95262ad485dcaef213b29a4849d43d21a5018e0318a689eaf021404480871b5131a62188aa69307005c4c143a387462b8400686ef0dfa2a348959496874700345b486fd26ae0e8c0068a9316d21bf402b43a3801a2da437e86ef0746508c37e86ef0df61b0c02b89b9145229b44fa8a831da60d341d58f570ab6173c7fa87750022164c0678c689ed329cc1a682ff1bfd0e8e1d1800d16d21bf437d8f692093015c8164cb388be32ca816ca87150a405e59e8a829ee746845394f69801a1bbc5b486fd0df61b0c76a85c900ae26e451489f515063b4c7abd2bf14ad3d268ea898a9dab158476a85b68747003437786fd0df627345048a9d147a2a2c7a48e73120e32bc5fa8921133235941d14f4994ee2a2c00693d71322205c87f90d714c13ab643a94269b9f3ab464e4d0f8e5a343c6e74f2f85fe0e5c6ff4ed58b6a292c6044eb9958a1d8c55f4e6b95421d8c5534df9a6ee2b6a6d0cab10ec62ada685c55b0c123b3a663c75d0c1a1f3a604c5fd23d218125d8c0dd22e52e0e80b8ac094171d7c106869892cb29e453d864714e2259453949a7950a35dc52b486197fa1f5434c8837857e0ee23a5c1c514c91386046801f09c2059c30246879a7e46da2fdc3f107e60b240c98b82896f191c5dd42418c164ac43a5909d05661c8a0f3c4e5134d06960d281af02790686037850f2909018e55a8d2d1585003600681e7001a1bc403182410c422ec400681a115be018c1209117043e2bac3f2877d0eea1bc4551861d1582117c7628a910de61b0c2ee8c0915ca191c25b82190d5624e449f8941169a380445688911246347c8c5905b0f1e15441cd8a49142a27649e58d650e6a34d442f8b1f04ea38fc41b44b785d2282c3ca86570cb24d1a120c06316a6068403182410342018c2fd81a1001a1dd43eb8ae50a2612dc0318aeb15222acc3798a7d149228544ec87ef078230144c88817130a22ac4c588a311fa497c17f90f1069a418c61d82a304e609d486d44b780c612dc342c7f3135912de0d08063096e17ee96687ef07be3d1a25bc0631f46018c0069117011e023425b855b0fde0ef430592b10bf61e64a0788611b4117ee32c868705320eec97d44b78caa1d0425b41a1801a06840f3c6f3222e30240f38e4f00c5079e03181e70eea1a142fd41e78ea6079a637c3db010a2ed62b494a483cf1fcc0f347d78caa3dba0d0c00d0de2018c0d086210fae2ec63a987f3164e2ec459547d780c6068400686f10de6445c3618bb4881719543a0840b0fae51da5dac61d0c4618846048d591769302632a87411cd52ed64ee8a19149a2b845498ae714fe2a9472b8ac30c8e0b1c22f835b0f4e25d44bd897312fe2d348a988170d561d9470741a180c62d4c0d04bb193b61834347c2bb27990686031868f0fdd05f60d0817d288d1a3e031868f0fcd2e3e280860496bf1d0404a468f801a1bcc88b80630d861dd4347879d12ea25ec4bf8c35169a205c04a8df913ba28645268ae115262b9c55a8a7f0c8e4d841ef83dd1cae144c1ad8d3f212630ec85181f721791a3e03187750782003437886f3222e1b0c2ad8095077a182c3038df913ba28645268ae115262b9c53f8aa50c8e0d6c3d3897512f625fc5a6881726c20f7c1ee8da90a26407c534907b1586117c70786aa877b340c92b81ab1f1d025632a93bf0e46208c34c400d80c602541de800c827f276c3ad90e4801b003403180950d1e3b145af82c70c3a2bac56b8ae50e5a2b7c36183ab161a4bd44c58937195e38048f7813f14f92d7e5af87751e012d7e14683d91ba24dcc39248799d8a0f647ab8b5f103f0c443fe468f80c64c0c04a425189ca09446048b108ceb139440f409580c602545a3800d00c602543f980e889530b9495985eb202109465908f6e848303a43f74095801a2a44575839b15be2b5c31f8a1513b2018c361809515661f0c4c58985131e24dc47e8caf12464f941208b5b04a109063618aeb156618fc548839b0f86262c49b93e5131e248c65788fd130a28544ec82411e52094656088130a8a370c218842b10d22e3c05583051abe23c4a4a42418eea1b0c5758ab30c7e2a441cd87c3131624dc9f28991102e263c4918c1f1c02292450a89d907821f941108aa30dfe29f461f83df07ba3d1c289825128064d846768f2f03860902128ceab09ca4c148ca8e3d0bf9088631f87c3131624dc9f28985115623f42188b7d19e615c42bb87390f1e15241b9837102e607448164095801a018c04a821f8fd203a61ef83dd1f46) (ReplayFast.packedGroup 6 0x194c8454a238abe288a86ec55b2381309e1aa8c269a8f08dc6a34ce98cc633a2505c6591415135630484d4a14714ac9e74d25811e44ea680c6531a0130761bf9456818f16bc0634913881e244a030c2c300c12ea617f93508cdf0f140de8c1c81ef1d2486e40e9837a18d205bc0d50a8a3f8496381fd22e6017c69a88ed016d019612d83a30cde03a45a98743175226e45148a8d15222a1454393a9152a33841a8897512e625f46178bcd186a2f1465589232156167483a84651a76019418083030fbe0f2c6e2406593ea28a44dc87050f7a03dc545865500c903de9ce92c7001203dc85e4ba984b619bc0748b530e860e8c2ee8b591a4a1c143de82ff072e0d443d0897512e630bc5e68c35178a34fc5d48325214607d406a90dd1b4e2b8c50e8a51208a4e7456d4d259f962ada5acc9d9142a2b7c5598ac115da151417f8397078e369c4cc8997133a32bc43588ad124642ac324864b280e41d48949103201903a6337825b01d22a345488a8f19c225cc5e2887516a62a52074c66f22b203a41a887a112e62f146d3825b07462d645a98ac496b30bfc92393fd0c7a4e043f98d2481d3096c56f8ac115ca151417f8647118e265c07492a715d903a612d87f301d22d628acc66f04b62acc6708973178a2d4c55b83c722b1325e2a88ce112ea30d469f897f102e30bc1cb82ff06a22e1c96381fd1af220fc44a93e301bd19be12d9341192e096c9a0866f022a496264bc25b192e4e4a3ebc7410fad325e38283a305fe0e5c9cc83510f4239544ba8ae113ba28645268ac3185e2f3461a85451a7e0c9483181f501aa4e7464b8ad8a73b1b147f092c7210240ca9ccc2ff07462b7c5608aeb0a8a32d45ce898b08422e0c31e863f111a2b5a9c9cab326e334c455a5341952234c45495259a68249629a8d21319694d0617f934106a239545708ac327f62b9a9a0c2ff15be2b045758ae50a8a4e7465a525995662ad455789c114622aa4558835119c249041cd82ff12ea1ccc39a8bf5186a259c1d283250aa2406a337c66f231e4d02337cab3156a270451889fd1552296c55893ad06a234cc920839b1366071417f897512fe1ccc39a83c317ea30d44638817074a49642a783f916464414337518f85fe463a9a0ca671a6229a28c7cd2f072e375c57550dfa91a434c52c509da2ca2962767c6550e924ec2176c3c71cfe0bb48a3412788aa049a650c52709811e262e285b7273216d225bd18f15b5096e25b83a30fee096c228901084b712dc3fb83a30f62180412d856108a23b3a300c7f71cd21d4c69287cf0cae276c15f82bb1dce4dc43c4425b896e1fdc1d1900704b6114630789db13c61f4420dc2bb0f01096e3fb87cf1d9e1f4c4f187590ace06043d987b108a2180420d85d51942149c290825b09793c9e5dd889e9a4b331c3a98cc496eb217c0a744b7a1be3c9c69283a3278e12dc3fa8b74896f0e8c69290df278e3c9c1a584b70f6217243f38f3d25f62a4c84e8ab4a5f73cf497d8ee9150a296c558839b22830f1c0e288c0a1bf12dc2b085c50b6a11a469283a30f623c9c3fa81e516eb437c9a841e58ac216dc32a87410f321a5406281e516e9437e79384b721ae0d8c801cf3d00f63ba45424f3da2822ada793c4b71a4a0e8c3db85c91e7a437c80193c722823ba484e8a929dd34bec8a08cb51316264447e88171dd21d8c7938f3514ad450657793411529437e25b8d2507461edc2e48f3d156a2a145578a5b073607141a79003156e4f1c1e388c11561400e1d1929a9af315446bc47bb86ce1eea73cc7570d2512de25b8ab5158628644ee8a931a4a199c17f8b6920062bba25bc4b7155e4eac4c28e79157a15145468d2507461fd43d98bbb069618f486f44b7a7264e9c7568d25074612da756ccb5131632bc7c644b7a3d232d44c28bc5096e18f432a8ead208a2eea25bccb5130a2f1425b8ac505fe0f1c75688b10e82450225bccb5130a2f144c588fd0a8a204c21086930e823ab425b8ae8a78f19543a093b1a7721a4a9d3d393074638ec3fa90070ba94e763239212a72734949c9939b950a2a1c91780a314ad4e4e5b48d250746015c90885d11a8526964c58985178a3ab482289a515d148469c79393242219543a0878b0d2610845ce5393996a48444c28647178a509c574538f956e296c9c3c3c722ca41043ef50df80262e740fa90de973b2e7465a537d8f32079434a49af86ce26ba9bcc4550a5e12e29b9cabd14f2298c54f8545002b0d4c00a535d9c02475462c92ab83ea4aaa97dca8d155e4bec5314d2596d234929a8ca93156a2bbca1e93df21a60d9c534500f8a8a40066d39001132d34966928e789aff17246a14d259a4a0e8c8078d7f0f6d4b3e3648ceca01f34942e492f084431b1c1104e5fa3d226e45148a87152a2a4c9d48a8b201e32d43ed87df13161dbc1e588fd195e47848788e5e9a4b34948f483a326a21edc1b18057259d4d4669283a31c3934968f48d2526a24b3e9678a86a6a347a4824863f24214d0653592fb85fe34ba908c2ff1c424b6a692c5d11a4a174417f92109aff35fc97d8a93196a262c47e8f3521ae295a97dc36300ad35fe5428bd306ce35fa8f4d1e915094bc69788a8515264be652b92f3996a317e62f8f34a5e335fc85d82ff1a5e43ec53552db958648bc5344e21996a262c43585451c4148468f4921125b6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x32d4530898b131e23f465789231026254c2ce863308421bec2e893789ed3151465a898b130a23f48f08bc51826200640990f10fbe10c41e488009cbf1f7c1e08cc89bd732fc6f1879b00ca2abc5568b9d0612363c72487df07822ed4664896c9b1f19846c74de395b62adc65a898b11fa4dfc79a843114d62a9c697c36519ab174465d4cbf8f3601945b187f51f462da431193f7002e28fc6c08019262624940188b3d1a5e3ab44ae4b9d9b423f045584b59997e35d2400c545196a262c4c788fd195e248c7f088131816464404b88011fb52236273828f0109192e5e68bf519aa204a10fc6551119077632586490c7e1e2c1cd87c31316263c47e8caf1246204c6058dc31e3646448558633014e49147ff406583ba2b7c10f864715ca18fc56b863d15222acc56080650bba2d647628b9d0e923c0c4ed9398973b2e7457549a586c24cd210fc1dd15662b0454885dd16b215145d48aeb0fe6087a254c4a9168d1eee37e87ba865b344c53542219a2629820eec0650bba08843c5878d134a283455789d1157a2a346f18397065a2b8ca258da71f1226644cb8caf115a42ac2ce837306e2101c881912903ba40326f1c9a5157a2abc57089d10f1632d44c59171173a23f4657859d0a2e378a4d2c6470c7e26945458a8f0dde4e6c9e34d0790461c8a4d2cd070c8e18fc3c6878b134a18043fb8eff284526966f580570dfa3da472f8fd9278e2694807ccb515cd3f6656c90fb15b53da68249211217537ae5428aa9156e015c9c783c71cbe32cc54b4b9d8f1632d45ce9171131600b447e8caf1bd61672683cd070c46188419686470c7e1e347b48f271fb140063c385098a121e027ecc7f5002e006c00c8963216a2492196c7f50c7a18049c090110e860cb27b4cf271a5f3dac6978e569a0f188c310863f0c7a4eb45568d811a0e4fca110c06504422af45578545151a3da48008ae29ed3188c3108f27147d3cde6968a6a9b03005c00d8d809e4f0f749f94e5f8ba201443808fbd0c6206c40d38f3692bb005c00d801912b9389677b8f6a9b0300644b649658e023602110c065044225945438a93150a1fdc3008a8b1c4a295c7ec90169c4b2a149178a869a8b1954683c741277d25960328e5f0442259402b86fd1a0e35143fb90069a8b2b0c8078aee9a0f3dcc85d4c318fee3bfa4b2c0651cbe08843fa89650dde18043d983651c49259603282211cbe0bfc6838ead1a8a30c44b28abb15320e5c7b4496584420bfc72f86211a8a0bfc1cb89651412254c54e89cd147a29dc7c489071216243c22f86cf069a2f3461a88df169a205c1918d111b621aac61d8d35251e08fc8f3882e92cb1fd44b2860d0c1e276c2a089e316560aec3c2496599b61f3c80889650e5624ac89b84311ad1351656192fd1549341e3fa8e250fea0bfc1cb8d071e4e175471d86fd183235144a98a61120e30d46894d45a542351444f8cab1e35341e52e8b470782341a793c2ff0fea306424283970a8a41cc6a28a7714c23c9c8bd4d458a8a4a8444f88a719562f64491859d012e11944b28fe11a8925963e790110e5634dc4b252a1872e0bfc68991e993e62952839c7f51dfd389617f8a69072e3894683502d85d641ca72fc221156a397c7b946018fee1bbc30087b09ee71fdc77f80569cbf397c37786011c75397e3fb89c1155228c417f8aad1cbe3ab454b845f0d8e30c453889f324120d34452889f186a1cac5a6915311721f3c5958c59187617ac4ed82b51ee64acc5584f739386234c2a887651b3130c63fb8c309d5b1bec2e88e3a9cbf1fdc52d81c51dfe29c44f990e9114d3886878903284431ef411088711d5a4e6c72f48718c42188c3fa8ef7236d0886110902d279a43ec562422190e2188431191e90fea1fa471090b51c420f041cd8ba90a8a28d465a89c514022aec4c5822111462a644f98f431ee5388617f8e20a3d31fd48f487e8a16b42d420551e99dee4c5c99c92a090e30bfc3de8871134a2c6c9e687bd23d121c63fa88710dde0bfc9e290071c414f362a28ba8a78b1bbc80393bb9c72296a4e1c54f08c6234a438c7f505fe0e144c58985132224dc4518e0110d6205c4388545157e2aec3968e2113e633cc4b28f43153121c63fa839b155227044fe8ab1155a27cc2a7855112ca21c47a189c308be1b1c7208c5919da0b640e78d6090e31fd452d8e251ef1081e69a8827163e21c406a832506520d3410353b1878a451a9d3c0dd0ae5439e2a390e68943156c250416d803a05b28d0c01d23414e7630f93f4a23b0f7488e532983664ca2720c6c71c814e663a18b2681730c0c05c532f861a4cba968cb5b0cb61fa462687e70c4e28ac1728729277e140c50f913f0d8100ce36480329c1f00f4707404f869e013a873c02921cd409e3b49026894312842c64d07869e341a6f5c03f1bd53c4e7d88f1291630bfc458416da5a205b2658c4651961468618691a0985b1b5c61653119d4a4c42994c08b265138563128e148483195412042518c4209429b0c6c928754d062c5949ca59706cc9dd52b9861e4f127c0c46d1f014a9e3239360a3d718748f552858dca4ae2244c2ff091149ce1a892848173152c05c51ff8c1647fa100c06d04013c663258f18a4b31e4c9394eb18f263ac28e0c2ff28e546be8d7825ca2e706cca1851598abe4b2a89dc65f1b5d415e2ac9056a117) (ReplayFast.packedGroup 6 0x16f40788c311ba2331c5578a6315c23cd40758d76998f018c91386fd06c61edc6378dad1bea16b42b08d9b0b7a03c46188dd1198e26644cb885717ea500474e93b715593a7665a8d7714d1366e1b18e831b35331e03192270dfa0d8c3db8c6f1b5a37d42d68c311ba215842de80f11d3a2ab45588a5b152e2ad4363872d097607141a783ab198e215408f848f29553a7674e92f31f2f2964532923514c13a769f68a6915b22a9457387dd1aee1b1c1e08859216228826e8c3630612335c74e4dad80c618046d641d394d207140e943898ac2195485a8741280a37441c486050c063e5c6775129965a1a4a6d6c56106120d8c9138e830cae19646038165021e286c06683d522521a4430d8daca1bf437c54152a58b8a15840848365196e49ec25685b8a4f704241b291a1a34203b2908c3631e592e7654a8ab705fe12da472c5ab11ca0d141a3879506160c341f082e5173a021a78fc3631e3d3d763028f5d0bfd366e30d861f0b56279c6cd45ad8b8a16b459f84191b36089c0444b33966607b41a44e47897e104c72351c58c36187c00c939c9d070c241e98e828a231f5428892eaa357083c34d4c438c72310c43a40ef82ca1584656810f07a603341c6818901dd44a6188810f21230f4c1ea89e706893c9616183be99af042466b4e9d8b92435c82a83d3273932b618490d702120d9482a861b067a47ca227d091089d31be184922706c6363c3318c071436059408783d517fe302e50f8344980f010c022834496db10fc3494affa34634aa497d1c510e922367b485a290032e9433f47f18a8a32b2222c92900324f0c63741338eaa1112031c79b00ca018c0998b630fea3e8c7b493128267018c5548abd10022b146058ac3196a262c47e8f3514ba04cc75c86ef216a1d047b38aff0146112a099cb9f1585018e400879b00ca2db4031888d0fe22b841d587c3131623f474e86ef1c762d8c3fa87b31f4604b40998a3f0c460f6c792488d8a8a2b8c446860115c232d44c28bc518261f7c16d90c2911b2b8c3008b9f15c1018e3cd806500c62da4310862316c6168e4f38ea5061224ba031cb6d1002018c300888d2252294450e85451d26262c4c788fd195e248c4098f3521e243b4074842114d642d46038ae908be1d9c73885a2a2531db43b790c38a8a32d4917898b131e23f4657892321e2464485580e9012e39c2446c79b00ca2004031860115de4fb432a87410fae37443908723111a395a85dc423246d405e8f8829280c7018c3cd8edb00c9018e0318c0b1332262c3ed8e93996a2bba605c6011001114622890e094430c241a049af903634d402681ff04990646210849880c728840c88b6d100226bc605880100c62db2605c3ab11fa405c3e18985178a1f6c54086cf180f028c55349af94422db4400879b00ca26bc031c5452176180447e8062935f23f44099017084226bc85a83ab1c0232bc2a287c3130a2f143ed8aa715d2117c32385a31d261ab2510c19116da20043cd80650fe241cc5108b630fea3e8c72b862316d1288647e85451e6a204c2108c070d8638ec3fa8fa30f66288431e87930f2a195c32c886b218600c2603cb630fea3e8c7b48f6a83232db40c885451002301c60590bb8c0232bc8944c0b91fa204c2108c0b216b1bbc10f4c0b9c02028c85d4c0796da151447e8c0b032242d440090170c0232bc47e8a4d00fe29a46038a7f0dde03d4079859d1e1a10842328d99043e4e920c8c801032245ee37787f5200d430e0b28dfa94431a5c3499061132a2cb49e1830f02ba0e4a0c8c79b00ca200485a88fd16da302c3f88857032229a45b187f51aee3e8c0788e5707ae058c73041919c0223f479a881321e2288452a84210dde2d8c3fa90c9043e3e8c5328f6b0c8e4a9c0c89396a16b41cc4008b6d218642d289bc63d165d430e3008caf0a8a430c894c0a321f1430e37b8e0111fa204c21089af043e42ee65a8985178a1f6c5538e2b15d142d65b6907310021e6c032860111fa405c37b8caf11fa01fc60380f10842087c6cd82192749405e79a8b9f14d53da63118e6987b61faa5b6c8010f3601945b68aae998f2e4c58647f18fe239a466392ea96db2db47b48da10caa1d043eb8dd10e421c8c6c0888d911a15a45974f6996da2adc3008b9f15693a4e10c80f11b352db65b187f51f462db46c086230fd507060e086349bd7080c49b88fd2185378e6bb91ab2155366e1848d9a9a8737d411e444f8f9e113c3e8492992520c440b2927a98df058c6c2808b0c46303c6374cbf8ba21c046a14c0f89ce114a494c28d125219845cec4e70e512db61ec92a490031e6c0328801027f1fdc09f90e090033da440089c5146a28047498aa8900332fc6f18deb16da15144008cb5245e262c53088fd195e204c4a9859d08421bec29e85d108aa12e2400c5130a8a32d44c5898511fa47845e2880096db32fc6f18deb0f3601945578aad173a13941848b6d1b1e02246c881651eee32d41c68c0f130937ae65f879b00ca37ac318862d035a06c40d98e60a01b0c447b291f11cc60332730c309068639841a44fd986860d241b182389bd737ac7b4cad9156a2b8456192db167a0d9466a8aa49bd737ac7b489c5146a2804749cabd157632d431f898b126e23f479a8a5d06ca335454c84310d8e33cc6be867d0e723a4a7b4cdeb197e378c2a28f691d0e)) (q (ReplayFast.packedGroup 6 0x1ff45da5227a44e4a6a93dc30b270549ae14c93ea9d673acc75a52278dc6102a823c64124113ace7598f97208d102e3fa840aa4230d3452a41df8ab6077a8e6c6210c46006a893c40d288544166bc8d349ea7005c00d80409c97071c0c281870b21389669a8d6383fa35e25adc65522ad22fe0718592911b392c31c4871a10a22fc392440b9dfe393c44687e907822da43118d051f4626b420587a907ba3fd498b88712672389472b895d002e523c4c1834f224e22d401b890d0406475445d48bfa10a291c394488d9f462d6c7fa89ad1e4e3bfc44688bf0fd6188c7b58e391cad22fe1e083df26724ed451f80171ed6395c98991b7291e0d644b188b5006e243489381c50736191c45d88b9117e0bfc451886b17ea248c18992831ea6153c6b19104a2c3525c5465117948e004280bc44120c21ebc99b4dad87560c8a5cdc6f5173531e637192c0978f42c46e8860488972dbc830821100e2112a270c6050bfa060c2704b63827e2d8c3fa8f6896c704fc03186e30fea2d8c7d192c08d23008400c847b178d19ae043862d88d63dfa2c1c4750d6d04fe03185830cd6197432f865b027e058c0d98f36827f04fc03186e30cd6196c32f865d0f2a160c316861b09b61a4400b83d320f91a4632f865d12da36b44b5462d8c6218b463c852b0a4a059434886bf200638f411782fb24ee403603087829c8f08dc35f48259c223ddc41241298ca61e4c23885c51c8e16e43db812900a53cde04580850622400a722ccf9003131de72287da8cd7160c03186e3216231dc67c866b003131de03185830dc642c409f8f2d18ee315c5c7936b02ba3cdc8068ee909ce40dc7bb83091ec93cde7778f37258131de031858326521b8c8588eef202e3ba400b926b18ed405e37190b1003e405a858c52b0d6d405e318932b0d6d40360d881b32019400e80b83929e6f0a343948c7709ce011a746c2df0d71381655b8f3715892e3e14387470e45160e03186e3027e38143c9865f0cb63a340b28b43171e181471e808f09ae160a5c7c165171e2d0a702c0630dc638147bac2350d7138460378f749c0b018c3718f2d1c0a374435b860508ea3842702ce0500c61b8c1ea8eee8b071864149818d0b053e5e293913a9cb70a0c1c84b8f971e396a7a4c4ab04c13cb62b385691dd13bbe50f86b89d3b1c4c9ca87dc9c0b04fc5da80630dc63a3470286b90d6e11d411a80889d1b1974022c65f008a4af2702c0630dc63a341878e049d1b04fc5da80630dc63ba42b38e9d1d1a1054229860502ba1ae430c82df0a1e141c3c14ee9808a011c35e4e9d8bfa1adc20a80469d1b3bbc0314601803600643004e6b956e2a9c5408a6b002a2b6a702c6b9046607a48e692c09beb0d8c7bd4deb955a459c55d4dd18a4e1ada6cdce6b153d36561b18e829a2f0c3c9c2838b07260aec9e44cdb9e4a0e2a666c6470e2932b632b8659010d31de1888c768f53336c54e87a915a531be17d82b105760e2a62fc2c10429303e73c86930a0601ca605cbd502c62ed46c2808497ab022c0468c0e80c7018c0418bd38c3a2da2599c0db065126de4ae8d81291e3dac6ca898292a3368455748e593aa28445228b24914327345048a3d1649180602380430b7917ee2e28f2c8b5b451c2fd837089b704241b28c0b20a911461f0948284cb0bdc1158264889f4eac570438995c22b6431f8d9a84b71bf46bf40838106018c227825b0b5a136c9ef8451070a4a941c48f3c89b71bf426d45ad84b6113c04180630fee30c4614900b26ae4124a3a805713322a145418deb14d9096e031808304b6187c30d860111424f7c2d692a517a6015c97c45ad8106018c76385ad25e1228630f861b0dfa0d8c47287b68c031fdc3a190110fa2276c2f582b504021c9c1f089e71d4a4e32227c0630106096c30f86ef0c02113c26d93df08a2028c801445181064f7c0318ec708a216b62e4927a89b735fc87f84519dd24bec1a78a5a889f1bbc2b08655278e42d43a0823d0b8a10ec45043899316261447e8bc51d4221d45588f3514c9074e32c89b681df2f541c8408380c6020c2e286fb0f6e04fc22885610612489c83681d301de391c26d846d08d2011c19e81f107162ccc7bb85b30bfa3a3427584fd215103be18485c50ac2195c32c8b7101de1e220e9c30900c617142b08cc71b1e1e249e880ef81de4712041c13f08a2018c0418aef156e32b45358c5f1d25020e2d68389027e11440318309244e020c5578ab114b629c454b8ab506b2071436783ab11820f0422781d302ca043c0778e60889f2ad41d589fd1462270455687c304063d220e9c6570cb225b2041c4510106018c31e92f3196a298c52c8a5514ca262c7cb87630d9e380432b86590d4e254422a925881070c240318a7f154a4fb46378a69069a012432b865903a625ac4298165021e03bc5e280831cc10e2622880630712113c2d68c6f1a2e2abc4e08a3113fa2ab452d8a9728ce333495f4d1780c60c246c78561198e345c97989518c3e186c1848f6b01de254268bc0630612363c9138561198e445c7bb8d171b5b4bcc4a84c6f956a29a47028ad914fe2a943c780148b5b018c2288cac889f1fdc227445180c611442e2921088a31bf422885ad1b5a4f6463780629b371b1c5be4cc7861e4582228c7f708a116b603192270dfa0d8c3db8c6f1b5a37d42d685611b36) (ReplayFast.packedGroup 6 0x25d44bd897312fe2d348a988170efa1aaa2c7c55b24ae1634a3085d901ce038c60786570cb227bc48b451989621a140ef861d0c4618840918519058e473451f8017003246dc72b89831b0e258c1cd8bf68a33156c2c7842126b2050428c49a59b0e25865a892b68a334e044b08a130052269456e8a45157e2a845478ad51b0e1b1422f835112ea25ec4b9897f1dea237c8a988171c1e146424a49a5934a2b4c55d8a9d1516117c365835119c249044ba8973115a454c38591c08b1f4e042b68961142600a4067858f0bb204546068add14222afc5508a8f15aa117c64b82ff11a5303601489a515a628f455d8a9d15160eac784835119c2029c920866f183e03e439a884920cd284e60689a515ba2a3c3628a12981b2b4c54e8a8b0d96284e17f8351247926963968b051b0e1e743688a9e92c34e0457089dd149a2b0c5528ae715b22a4c365845f1b0e0d444ba897312fe3bd48a988170efb1d9470746758ab6495c2c685d901ce038c596926f0d25135656f8ad70d8e403422f8ae50c8e2bac50a89d907562c3497a898b084a24dc6578e0123de33b468f86ab039e15446b044b18c4618842ad877d1fc64d646c884b10882074c26a44b182ba048c0ef800d0d0a1874311862107ae0c2450985a30f5219d42a084b100e519d6210843d1c2219d4a1a44b185ea40043c187e51e4a12c23bec61d03be156c92b858d0bb204940988c0c8d1b0be413382c10f0519d6187801905124f0c1c5425187422b820f2c3dd1349048e091861d0efa1fbc33a91af04a21a3436d8b5f0b0a0792128c1230efa196c2ad82510c3a1fbc33a91af288625843058b21277e0f7c9884d2192ea25fc5fa881702f232d43d5d01f15251a363f7865b0ab62c442ff83bd03561a3477746758cb61874957867516924c423bec1230c3a156c3be86530db63ca467a87ab1ddd1df60918f2907be048c30e877d1e523484303855b1d820f749884ec18c3a023c23c93191d6534863be81231e5218742ad85fd210a0ef23bec1230c3a4c0a0b3cad91b1a29fa0b0c1611eb9048e0b3865b0246156c3be87ef235e094423d86bb07be287a3bec1670cb61884311881f04f234847b442798cb609e4273847b0d76287c17187e90eea1c8a13cc65b0e523e1c17287e882cf156c0b3877d04f2194c760879884f31df40b3855b04f2449c7bf944284f33e8c30481df024609e47c7d451162a338a13cc55b02ce1df43d585f504f11eae04687aa8beb1fbc1ee822f2582149c35f427982ce1fbc09181df0ab6302430285f503563e3c06483ed06c209e27d1c1670246156c2fe908512c11df636d877c8d1b1a34008477d82ce048c2ad86850fde1b9c3f3877d0eea00441de860b2562181c96683df1b523acc00e83bb24d5059e0b386db1f45059e311862102ce4b04690847b1c8d348632e8fe882cf1a140ef86210c461a4409186c302ce4ac414d903d1d8a4734690503d858e45143ce89d9142a29245518ae515ae2bac32083851316263c49b89231afa18d431980e9038640f28a2c97512fa2fd4491927d070a025c4ee8a190c6a18cc07481c30a6a40f258acc3517ea0e14250d3d515b1059e37386850c42188c348812303be059c76291cd031e395a0b3c16709422c5400844a18c42188c3488167010e077c09191450941059e31086230d22048c77b865d0c46156c3be87e522aa007c20a86b30c060ba40b3806d052d102e11686b908161afa7d1c6210c461a443298fa308823da28a2d14524ad45ce5fa88ad161a44168a38a928247048c32d8929103e19d43f783db1455207e31086231455048e98181230db61b0c0ef855b0c42188c3489105256218242f59173103e3b14690c0171306395c6908962903f0f6440f8086a2e719748b991cd0fd209fc17a877505d20044359841ea20b188c310869102461b9c36d81df25ba441423d929b1d8a005c4f38983291e395c4b1941d0e5a363294dd2dd010e0c440b28d9101de489e70884eaa20b156c32e8b2ea1bb0c3c41d50959af2419a774cd652209114e8a2858c8247156c09187eb210a114c31086231c8a4fc435b92c11efe3fdc043816521b91fae329844103a61fac3cc4453a55e510c842858308a5048e09193028b0719742c147eb86223ba2091c1df0ab6188431187eb25821f941c792570b1a176418482370245405e2a08782a01b2b9456b872d15d53e9e36886d314dd0e3e95886070bda09fc17a8541201a0e3a7d1c6531cf21a5c7b48211239a08b49a541df9a0a077a5e9c9f314e5077e5e981de9ed3188484a4f23845a1afa507c1c307e51fae78092c08f571fbc0d58f5d0c0a138620a8f7e8817197423d432f8fea40620efc40b0ab649ec0ef865b167208f45978a0f09ce3c9c7d341df8ab6102c93d922706ca0d8c0ef86530dba08f480b8ee883bf489c205855b03be4214791832f0c42188c9f884e100de181c86e94a3288e1eb477b44e1889a3fdc8aa91cc865f421489394430cba138499c87990fd60cbc3d586bc9e4742142ad840b24f62cbc32e8ff72886181c31086231b22135604385a283bf0d9420584d51ed21eb47d18ef703be188c63c41df9dee3e8c2ad81df0fd601c40368f229ed3156c2058593266e0c3405d8b690c42188c00b8bb587ba515226ac36507ae0c2426a87ad1f463da477b85a289ab156c26a858d266e))) (q (q (ReplayFast.packedGroup 6 0x75a011c1df077a04d408c8b5315d60e9454881230746008c30592b10c0e2c841c784e50e4a09a492483c111610e3e1c78f46804704d408c83a5004512065528ac318b62b621dec3a50246077c0068135023213542408f29235e19d423e83bd035e2efa33ac55b1622139430592b123d62c842918444877b04d408c8f290246156c1de83b08c7709742fe85ff09be055c590946e890304d409181df001a0e9424084d58caa1d043eb8cfb0d2a1c8c24ac78310460bdc4ca4481890212542588d588047156c12e944300450ef62ad91af05c2510c1de860b0c0e2c8480b44958902048c54f8ad30da23562240c1df026a04645a983a5024600345708aa515861b2c22f879d12f62d34240808b092a19543a08d070d29125608c8b5302462b8455286cb15b2316424a8219026a04642ad860520d6139c3a3831f265e021224ac11912b512060ef813502322d4c0918ae1154a1b2c3ce897d124625ec5a68975186a0e94549800d09022b6432a87410fae33ec34a87231cae4c044ca448196a62a9422f86cb1432293438287d91c82316410c82d90902395c289877312be03a403e44819a7e07d4a5982f704c2097c1b08054874b046498142098ab608242ff42998c92270a08cc1df026a1884091800d02323b1443c868515d6135430e8623001a2b7c24a8aa31582117c5488481074a0a6224acaa30d9e1b1c53e8ad705ee19543a08cfb0f050e962108a9115be2a8c00683a5092a263465a44959682237c24a852f0f064c0416e89eb08a7195439143a58e561d049e58ad7168218fc33c429985fe2a8c560845f149228544ec89df0cea2b5c31f86c711a6114c395829927962d046be42998e562c849e5816f168219ec1028e2484a324a42d14119874a108409a862102461a1430e84810c460a6431d82510f8a04624b4cce112ea2fd49ad47c58f8a33844ba8bf524f91f163658d588233293450c8aa51586395c54986cb08be3c241638ce106a20e5c17f8b4f12f619bc05388df092a126429981191ce109462ee89d1141a290454f8abd15c22a341288a3f0b1e3384395897512e625f460f8d651d5630d44568cab1246021c69f918b20b602941558d3510be38fc58f463ba37e27a4395858f09621e744ba8b05185e4adc56c458f97ee2b8214cc6230c42187449491cd05310e9609a86210246077c00684d50d0a1874240862313be0a641d244d58c164ac430385eb16421504222c72505621e0a1d2c48113be00342c7844509621e741d28aa512ba2c1439584539d56114a1d2c00d0b1e1114258879d12f6237c048897d124625cc6558975186a2fd424089df0ab63224582872b1d56114c8db80172626260c34383a520b622d401b8d1f23ba3892229c0870ab6114c92b44458ab627bc54642999252111400b895d147e4c4c72b8031121a22d401b86cb08be33841a883ab12ea25ec4b98c1f186a2d3465583231a3e1e2c3e386ab0556073c84a41358532077c3e2896915d62a8c09a812309aa3b5454885c30736299c61e92b105360714548839b149228544ec8cb505fe0d3c4c7899124da248c40b80d70c76407c61d85330a6a3f5a61ec1df02463b542e18a670ab617fc0a08f290782303ea03914d1ef10a660ef87c509aa2a440918969001a2b045728aeb15be191c5518a49142a276409a855b0bba0eec17f8c970c164ac465a9351181e0a6c4c58985131e26442a78551028224dc70088ab1246205c30280e91a162b5c596820d187a1b3c53e82f9041e1a6c1628987011e0a6261ec45f0c8e327435587670eca36643f7807d10520f0444e886505e630f2685c6c719da39040fe87670eca2c2264bc1df0f8a13544b48aeb02462b045728adf0c8e2a8c09a855b0bfe0504607ca9105fe292450a89d9196a4d444c2898f0a9e15444558923238203a413982751abe43345834969826a1fcc68547c58f8a18244b481350246135476a85c3181b34c45a8cdab14d1284e297878292d31f1430484d502461df66988ae113ba29345618aa515ce2a4c32386cb19c2117c4ba897b12fe2d3440b8e2b0d561d9c3be47c589aa156c09a86850bfe05043f783c106a21e844ba8bf5115a32d48824519a20a4304670420d8cb2083434a44d5826a4c0a258c6c50d962a721c7c2f5202d04d631081350c0e1504958860b0d0a077c091861d0c4600342588f4715462b045728aeb15be0bd41c7845f0c8e40043c18a9107361f943958b2d056e1f1456b82e913161b1c57a44b18246077c0068621026a181c2a092b10536182c34284b1058e0bd41c790010f061f9459682b705d245143ce822b259112c631186210c3a473451f9313002e257400c8e570d96117c4b188b5006e24343ce897312fa307c8a9892320ce1d943b380e9105d0e3e31083d9071d04d634286230c42187409181df0ab6003409a8f47058e05f433a9359088211242a08b51165a056c8af896882fb2b0426a8aa2826b048c0ef800d09621a1430e855b0a32163c9a09359088211242c885d9022a188c310861d142628fc989801712ba006475291b71ea6395c0be8f0908be1b2c4b18037121a04d41cd879d069625cc3378cab22a6347c3b287670aa239c2509c6210a8218745a8872b058e284c5fbcb0519c12d463c182f500e6056c656937d010d284e57089dd149a2b0c5528ae71526117c365864719c2) (ReplayFast.packedGroup 6 0x25d44b98bf51956459c58d42319b5629820b0c62104621f1467c866b003e09040b0823707ba0c349a3416199f20bdc116818f04be098425383dd272205843c1425f92de085417482c10fca1e02120c01f00460f640b28311168e209407742318c3a188c310869127ba08c412083dd168e3e3a128ca831da619046e4424187b20c2411b8b2f0cba4d1a118c6e70815082659192450c6502de05b8b4e83bf19045dd418f8dda3c8a0b0c2b7052d03264ed85ed16b9008e0b092210192077c01187c502c2063c10493030d0a4ac43058b2104620c7c4b48f46846314f427284448427196c51b42098ab60324588818f02c218ec3428e5703be3d1c2ff814119c225d44568209236e481464a420982c24c0a0c7d2cd02c303240c7816104034ac42f58200831f008c0c78439088e10840ef86850c46188430e87c501923b1496080171cae00649898a3f130600c416588b5006e2434670863f12c225c44ba8c1f0e6e1ce40fe8ee9118d05860b08ef683931de416e872282c3188c01180c9031e10e410981c90d0a05841dd82090ab6090425982308483077c01180c90c46063c21c82131a2a156c59080731d563ee478180870b221e5405d825e842745648ff8e1f010d082668a877905ea3aac039808723fe0724259418f8c4618840ef80230f8a032434281610412182c95889eb048217ac590948704021c9476289e71cae3d4c41182b104c2063a104c16103be188c310855b04263bdc0b081df0c4618842ad820904273b144f791b684131f9434281610776188c01180c91a2a08241288b2100e63aac1408f03058a19549c882128967056c89a4251819205842ad859528c203942738231a2c6021a104c55b0ef20bd475591bf00e6021c072859482c3188c31082510191048e964879e819327fc0118161088e077c34280c9024631c43f7412382c208242c2860b13fe4d0401184430872111c06481df0f8a1a142ad87ef2456071c1ee8dd51b52128c2598051281e14b409185f325863acc19f8a22841305844ff86850046111c0ef80c90ab617fc0a082090fde0f041188bb50973309467042318a322baa104c02302c227fc9a08d9282c327fc11880c903be008c3e2855b0412182c958860709722cb41068e790d36195c15c8f5702c214f43c1416182c236a225cc0c90fde27fc25c81df0d0a31c61e08c2519c2316e5488c3d95d6460c5334c2592ea25fc5fa881702f20e143d548bf845e4b0a25cc2090c0e4ac430589ff0192077c01187c50ab612e4596820d1cf222fc32b8f568973008c2e682090c0e182c4ff82310192077c3e286850ab612e49108da8897314f426184b900a211bc0914c0f835621e643c8604976b0eac6078a6693ff0324981423385262daa118c0c92599048e4ff81228413032410480228247403411940c983be008c3e281230c42188c00b823101924ac417a8023088e0f746a182370d7e0ba424f82b70f051f16372800c84672a4456b8adf1a6e29f2064c6210c46048c00b802304624d6406180c903be456412f423183be008c09182330de2188431180170d0a08c430592b1165a0bd43c1852f176a1f14670423180461bc400f801d0ab608c492b80e528c22cb4275869b00e214fc9808210976b45c4575427d846e2bea119c6210c46048c00b823325620bd400e801f0046077c2ad88bf1a860c341ee825f0dca4c1c11b8bab25260da4174859312de3d2212fc3dd04bd08ce09186210c46005c92b80bb017e2ed46a14231803e1a140b28d9106220f64913838c8247188c31086850046077c0918421088e08c47628e5719ba260c36186c5258228fa118c023024610e4043823325620bd413e83dd04620ba2119c123004610e4043861d04663e0c520c3dd04620c2c1a442338246008c21c80871fc61734a5186210d0a0f6414482311a2d048e31186210d0a008c0ef81231d8a473472b801912c6011c7a9823313061bc425f84bd0b9a14bc7b5891b9a661f16827897c846700647a980470c821cb46c6891b0dfe12fc2e68c711ed5048e31080230ab6048c3788cad22ae1a5c0998e790b9a4ac492b914f1e8a180c275802104221884958855b24ae453c30184eb004208cc14b83dd272108ce8a78c508247156c01181230bd608cc0ef800d0c3a4ac434287c514822a4456b8aeb201a2b7c69b8a7d144a2c5671c8a66948308cc17a89ff07ba289411593911f0625bc13e82b712b6098404387830f2a129c20f4a2586c201441324233826a08ca3e2c7c50245097e4ad9388813302645124233877a2bec119808682471884342802303be156c2c6812304be495c2e6806d019e3d140bf860309d6008420e841518a20a5c8aa8a4115222bac8068a67069e1222520c3dd272227fe9648d73162a25d24f5c66313fd25864b0879c93d32b6462e8ae0917f173445f49cf811a139475a49c38df230924adc3dd267522c636f86531cf121e629384151eb908262ad8d9d04111f161eb94128ee719046b18bba8ceb13dc31944d597762a4a24acae70c822b621dec46b083d0e9631e879884bf01bc2218122826b197432f80868247156c2c689cf24ad0466376825e804704d40918119074a0e8c26a8022871f125434a402383be0ef409a811916a62bac1d28a9102460e8c2ad8ad70046023431d860b2562181c65a8b210a82262c3c188a305f2)) (q (ReplayFast.packedGroup 6 0x90613e8ab283cf1d1c50b87808343006c00b801912c505f60fa826a81931084361869a816f1b343d1402381922da40114065882a11ea011c065019205f40f383bb016e1584011808d249213945ff8b11139e056c71e8619034246520f3c33b02fa0eec0328f290782079c5df810918b5079e03283bb03ce0cec5728023156605f4575846d08f22a8c56f923504822b5a1d1c8ad228d0e760b18f5c867701942b080c9016e05f41dd8f29073a09045df925906761e62189c7570f0509060648f290ac212a418983a3011a0904011846d0a4e11cc2918eb50bfa1814604940f1c7a33bc0ad8b2d0f061a6c17d8257049e0d121cec3bb0192019405b8f2902fa158425483c1073a2efc08484b8873b3ca42b084a9062602342938d431d690c4e046856108f23b0426b91ea8597194c81540b780ca158412080c9244202da0f3c0c9048201942b080b71e5215840d781ab10f22efa05bc0170c010196064802305960e7405b80650fce079c165839d0192008c05b80650482111205bc39d05961c1401180c90bba05f425292490fce1f5c0f384a90f263dbc395858f06a21e844ba8bf5163602dc18992b5151502de55a8a4d13ba28645708a93016e2b62254c4e50046273c58886051c7a056c5909194816f361c4b98cab12ea30d45e68c2f12fa18fc362854506a20bfc1cb8d3f274e02da0f3c4e50cb63df40f38f87149e1ae2252c0c9048205f41ce87ef276a0f7c4b444458fde196c1ef8a2a873b0b2c12080c902fa0f5c9248c0b0b450e66143872485d32c7c4018d3510c609bc1ce814f06e90b2e064817d0fde0f0401182cb15822acc575824105d2247c0748ae50a8a292450a89d9196a262c4c288fd11564e9c87883bb15220f7c92f8f4704e609d4137851321b50ba64078aea859734c4670817d088a0b2c56183bb0a8a0ba2165c3bb02fa090406482cb15862c6c1cc898b183e1fbc3d083df06960d6c96084a514e50b2e69882ca894b160ca0787ef07be314c1f687930bea30221ccc6c30f3a25d45fa86db07090b2e222817d0776090406484a50fde0f041ef8e5706a21e844ba88ad0596194c13c8235260a2f1c0a091048597090406487ef07be395c1a883c115ce125456c8a931432277452685450f42491c4ba897b12e625fc1828bcd17ea205c7f08813248610c4215927d1f5e0b2c69a839914fd12962a286c30f3a25d45fa86e50db649f46e58ad8888b05f4011937087770324981431f88ca459a173c22f26950b9601f803b24b62802165c22f26610b064638cd8804b10c4012427d954610c456b42798ca62f72120c0c9259908264eb820f00e505f65a980c98046188431180c902fa31e4031417d81921884311817d147e3b1400c91cd002e243445a80370c3a4c4c0118d810b4646dc17f8f8919c20d441cb897512e625f44bf866f1bae2f3461a8cab1246205c19290ab22ce03542328e7101f20f0c42582a3041105f60648ec50c4618842d191b70c3a4c4c0118d81103e0d4417f863d248d0326064817d04824fca12fc03b1ce1090601180630cb6188c310861d05ce0b9477786bb0e521ba47c9417d8046187413c817d019224a403282410046187413c80c91252019467080230c3a0b1c064892904f201940be800d0776102c13e854512ea25cc4be897f04be0b045fa8cab1246205c01f845508ca42ac16586cd180a463c18f42cb81e2290404b82cb058e0d448c78c3b1ce109f66708dab145227d44ba897312fa097c5e68cab124611946e190ab01d209f2205cd3115c10eee011861d019224a40328aaf07761b2c36286cd152e2ab45388741144a4c0452d852f12350eee01180c912522a143b08ab482fb05f406442cb8a8a1e744b98cab014a444c04380250842277a13ed1131ce109e630e80c90c46188432d827d046e09e435c417d8fe612a2064c6210046032403193f30fea1b8c17382e117d61afc8008161894a1e1a064c61d00460584006817d01920194165911b163636ac4c58a5d183e1e841ad8a2514e50c7e53f8a2514d10b2e011911b02c2187406480650596151467082e992ea25cc5fa844f201e191c65a84d4819318740b08023058e032418f8ae515be2acc575864715be2b0452489d9196a262c4c78caf1706248c1749166863f032430e824119c2008c0b080c9059615140be8485058e25d44b9897d179a32ac49191672156464404b88130c6618d433a85170a6e06543a842e986060c040748dc48597270451889fd15624eb45578ab507560d4467087c712ea25cc4bf8c1f0e6a1ccc61a8cab102e3594405882b1a6a211444e82cb10d21674181830108c62c7a165c78f0aa235e4191832503ee037c0e28d54858325d44b98bf5195649f468f844e856f12c414bca9f05031b44569417d8c3a0584011817d00ca1df40b0800d0c421fcc80082e1168d05f60b0861d00460f6414080c902fa2b0456f8aa315d60eac7a68f1a82fb032430e817d04830adc671417d99c218840be82410046032430e816107b20a04006897512e632ac14b4241848232b215bc80f15850a5e30e85450c9643e20bec0c90c3a0584163817d004603240b0861d19c225d44b98bf5195649a44a984bb25be1fb455240c987b2032496e428195662aa49d68aaf152e1b2c784845f19c203c44bd8b4d0d56086468e416182c21b6c3298fe884bf) (ReplayFast.packedGroup 6 0x6400b88b50f4625d4020854d2626151c4b68047178d010600d8019002e0104492863f1665010600c801b002e01044b680231476151c01b948f08a23d1c3668e8b08420ec44b5879d12ea00c44b381a10e921954157869909d201c410842af8e92195415743b188a23d1c01b948f0d9a006400d801717d21e72020c0411cae168c2288f4719c225d45fa801b0032005c9294041806e523c2288f470d9a0d6c3d389731956006c00c80170cd6257441d802314761a7475289e70b460d2448b91f300821f947099313037e0ec2020c037291e11447a386cd06b61e9c4b986710342191c1b487dd177500de00c801b002e011c4f3804113061af451f8bcf116a2ed498d801b0032005c01884511e8e1e844bf881712ea30d415188ad004628ec11d8037078a15342d189170d0e0e5c8a388c7064a02a43fd43c588a23d1c00c801b002e0f144b680471d4a4c4c5e3c9a917b91af637086530d7922d622883511e8d01062288f47008234c472b40418032006c00b83c512da2ed498d84511e8e199c5e78023147601044f387f316260e5494e8351006222d45988611057609843d086c30dce1bfc9d9897312fe2d3c51f895d1956205c0678e131ef24c4c8978f6a916b2ed498d801b0032005c1e2896d0fe600c42288f4706a22c4c1ca8bcf004628ec45a803725ba404448b81a10c821e844ba897f186a22b44639077102e0c9419183730aaa3de40fe902e878b2ed498d80231476151c2288f47179e08ec00d8019002e00dc2d1891706a200c41cb87a112ea25fc61a88c7102e1a1c19282a3078a03545e34bcf976a4c6c2288f470036006400b8bcf1cae33845f4c97517ea168c9294bdd9b563daa5e7cbb52636168c22883c1176a4c6c7a38ea5003600644f38017122e0d1c1a4836100620e5c41d936c978f1fec51f4bbf878e347448b4bb588a23d1c6708973178a1f6475289e728e23b243ef4b718e9e1f523eec0190036005c0238ea50a9a151c98989a912d90f1631e80190036005c02389e70d761af40d086e10c8224921d1c7dd208249e20cfc14903720f1407a83a3033d20b617f854d029603cc06891d7105a229a14ac2ff05292cce01888c6936f1b8c62b4451802e006400d89b7166612cc5b4845096bb1534969445196ba3dac0e280170032006c4db8ea513ce0d3c98d845106c62dc44b5883b06922e161e08c92966717045994b7180f6245c184834907821f7c8209326936f2d747b5801b0032005c4b689b70fee4bcc72b49b78032006c00b896d16e211441b18b5d1ed6036c1a78bb5262626dc0318c290032006c00b896d1476151ca47804712ba2f5c4c186ef089618bc75849b7a91e3dac00c801b002e25b406d80471d4a279c1658b85124a25745eb878f136d2ed600c801b002e25b45ae922f1ed52dc65ae8f6b069e006c00c801700461fd472780311476245c5e8839712d624045e7931296bb006c00c801706ca114463c87f51d5a28fc3d98ff520162574377896d26262cf449244518036006400b8c0706121142599c55916e12c463a98b268cd7111c02380850112021c02086f10cd61d4c25f869b0f26194c2e585cd147e3d1c7b58b3316221652599cb31041e523c36690ae96233d143ea4a378a9e193446349ffa00227fc15e47d797d6172452c88cf00462a6c90088fd131632d44808aa48a131f5c7468508945716cc35b48cf954e15b452c90df027e180454d486fa1ce1f6a336c1bf0b2117ae1b1886e8b0713343b2871280172fd45e685470f861efc2b882ad02f613ec69a805f119e255c515800b0636160c2f588c68017002c055866c94572f342a385710846160e5e6857109f643c42c18b1e9447413c4ce4a17a3da47ea4ffc54100e20bea4f7c91b004624324f5c06d0c2d277e3a58634939f298487593d692df423c2cc916710260b945f484b8885b10b44834969838a43524b1c7931eea3cb24b0c7df1732459a40fd045004612be40f84af155124a65458a931aea2a3a48dcf9915dd24365638acf0e5a2b2a412caa508622b6240fc4af1e3920367048a5c8faf3a343c347c5811e0bea075c0eb02411df68f88e63071918ee975863b07191de61878e5a8ec317042ac91c916ed1d5e04681b10ea33214740473b8ab2164c99b80bb003e2ddca3f85b8888b2b6c2228bad15d91116242833b156e2b6c47e873b04062a042b88ab7208a151c56884450b9229ac06d90b68e7723f456d8ab7090a0cec39d88a3126e2df467586c715022b8c2b8878f208a151c5688b63088a2a542e48a6b1c0e2ccc1a583a11ad62bba39dc78b0ae11a463688d7281db0424076468583c21ae2335c7531d0918ee18890dc8c57164c3c985590abe3eb47b1462383ea0caa310c8a311fa2adc68982ff152a04fc9008ad08c3b339417880d71645117622c845d1611186656386018a8e3a1a256c4ad1d8d17d661a88c723b60cac18185f3963e0ea469a45eb9dba193439d4583a3b60c0439d864f118d146632d84d78dd6314a26acdd109d512ee0d884b28973203446b854521561674738800b08cd12ce31580230c6112be2a38545157112a617783c3219d12961ab830301a20c9a093c97512e625f45e68cab1246204c7a886330842049a244c693011e1dfc2578cfa88e7151c568444586c649c4031441590ae046a1ddc48915210cee55b8c6915b5)))) (q (q (q (ReplayFast.packedGroup 6 0x4e7c53940cd819a0212022c4890eb61fdc08580450fd20b8477f82fa808b1fdc77f84b718be12243a1875b13b604d459884af0216278c0c581830fee406494482fb05c20b7c16e8e8d0d7e271c31e87930f2a19740228455019a37ec0788c690bde1674487885d00ae269a634d203155229747b88afe826b30c408584890eb60bec047808b05c212dc83e81351d19042e3fb87b306c61fdc08589010fae280c58ec4b316d1280e1ef87e880830bfc02047d79eda2d4a085c10b096f12243a18c5f27021fdc3d887b306961d6c59889e30306276c030872b200e12dc2e287d70c3212bc58e8a0314e629549178a70963b2abc531922f1579280e70d86c9125624cc49a8b7f1956230c4348923110a4d8418083031362203404c859d0b42371403581990bc6297a3ebca8115b62b8c58e8e04896f1f5c2a1878f08e618645018c89096e2a7c69b8a8294070c241c68391165e07c493b47d79cd61f5c184838d07220f04134861914062abc6348ab09407233c6868e8714c5186630c8aac8faf508c02b8a8d15063434542410b8fee1ec43d9848913c6060c3ad8b3118be1d0c030900718e2280c3c7810b0b8a240473594230fae322417f8a85002a295a085c4890eb6278c0c187f70f66401c3d8818b1662042a5f3c2ff1529280e24487430eb601844f181830fee1ecc638900706961ec40c58b311406042a0b0cef716a62f9c00b81b30fd1042e2ea81611925010e08580429927488c7d286bf1efe1e4c02283370199280e3ad8b3113b6317c3a1872b0fee24045014c7186120e341c89277066607c435c4a038b8a1f5c82484b7896e32245018c70991329b452a8dff14e11f5e3eb8a9694071e2c3208a03156131c636a82030cf624cc49a8bd9115200c45448eed1509280e5018a7b14aa190457f4a038406280c52f8a6514b2190436a8ede896f12dc55b447388e62ada634c7630fc64e5466644898fee1f3c3e8818d0912106c03944898fee122262fc7f70dde1d4c62f87cf0fa2063415d80730913141c3bf425784ae122262fc7530dde1fdc3c044898f02122434a41338de204ca62dca7b0e5a29da614c4410d3130962d18e708be700bc7ac85f30655006600c8a5a9447288c6d34b0b989a3bdc4d9ce8f002d255e8e585e2927b1f3c81887d08913122415c82fa8d1b194c49e463185f61e0a255c9570e7d128e24f936e87ef4ca425941f988aa07e2188c6550e8240ea130c6eb1afd06ae188808482330d9c75440c38a5606c400b40bb8dce2b6c492822f15d219046128fcf02320d2407886b90f264c2c087810b01862b1435f845501762a5417f92030a9a2b4443c852b0c6102ee11786e7184a3f3c08c8349124a04041a5836306c21ae498586bf08aa2bb40878ac5018602ec32f879301e2400c8f882f72266085413084ab0946164c40f925c823308bc37386b9078230947e7810106c62bb41b08a6b06962b6c4928ae90c8208bc3c9865f02324b140d5801707a62a541cb89b2835750a41ea81ab0366033c54a8f5d05fe0e5c5688325113e2eec2a68547158a2adc2df8b0a82332b6c6128fcf02020d84535836315da2a9c1a586d10f4625fc40b80550cbe0f0411786e70d7e046413082eb07ed0466373821518be095c0388f050f0611e42a04101845e1b9c78883ed035e1ae4985865f0d7e043c0808119261201543468263842a098a08cc22f0dce1afc962801705ee099408c84a718be1e0a612c6e7181708bc32e86b898130d849964c078cbe1ae25ffc6c726b92fae6188be9838a38dc5774bdd8caa331c64c90610622110404245f5869a080c364863f185e30d470d867d1eb20c9c27d842b0f1e17d25e7c46915ed2f1e5d58df28853357c2148b22977f1e4c39145038f26158c2b087230e52140c2744bb58f5a16da5d5c5650ac602125c4c3d325012d5e97587f70c2243824b2c7f712c92c3e58783ec91d703a4319814d0a2a23aa30cc61914c12d0e06d81c5245a15da599cc2f179a388251fce8714bd28ee1ed83d9002d28ae31380168e031c045f249e78c16018a072c0e50109097612e8b430109273e1478ca49387469c3df46498c9241ba4c1c55f0aba02143c98447138525b68098aea8b6b16e451585b492d7196c281913f0d6d15a699586c1010e287a2b3c5690ace0212044c5bd0b6e11c42ed408783663b0a042c0850112021c00b495d8b2e16542ac85d882af055c3014925845e1b9c48bc65b0d7122fe32d8c74825704ac02a48b5939e2b6241dc6250c4e11c40c780168ff7151c78547e583fa0024017832302f6406a3eecd5f21c60ff42ba46bd87ba0f7c45f80168d0f230c4c2467180a241e40848b57034e39ba335c70d0bc1168e3ed82db0fbd14362a38ebc87630d8c53d422185e60fba023c3df002d010640f8869113e00c61cb832300624a84a33403794ea27cc563403184422ab200dc50d0b1900662188a58802f2ed498d80231476006400d8017008e010451f89e70d7622d401b948f08a23d1c5d5895d0596507436b89250f4625d461a83b112d61fcc36b8031218a080c191896d072a2c4a1d8c4511a623d1a020c01b002e00644f383b107823a940208bbf26350f1633a8570876311447a38037291e0d6c366804117124c6a0d0c78d06020c0c4018d9910661dbc35440419d4a008c51d84511e8e00dca4786cd0036) (ReplayFast.packedGroup 6 0x117c75d8907185e420c49e807116c2141c3c282fb05ba3c9c3928da0812301340228161006e1b8c37e86c318be1fdc048819f151628a44dc8a6d15122a345428a870c7e3fd452b804906b23b4c11f87d714062c4c58e83950a2607147098135120e243c6178c3510ba0c8494189da847f012422f89b913ea28a48cf901d151e21ec46c874304d640b424d419f809a011401b86e30dfa317c244804502c200dc37186fd18be067c5638a75052a2b220cfc0910fee3fd402280370dc61bf43618c5f0eb6067c4e88ad3141a29e453194970092080c1a988a511520e5c17f8c030f2220b49b3826b0c8a0b541778872833f317c01b86fd0dc60114048875b0fee3fd4361845f1ee62c4c1ca8a03163a144c3f483c11a3e241c485890f112230d446288df102e08fc30c8a7700920d4c0cf81c522ba126c1f7853505de0bc445046198c7e0cee17f886c847f47a4530413588be3adc68f404d809a1fdc727823f009a24042b68045006e1b8c37e8c5f067604d43ad433b82c200dc3718c5f0fee18f49c090110e863ff439041358d860cec22f88d3026a0bfc545433b95a629e4546834d1e5d08fe0268045006e1bec37186fd18be12dc3fb8e4e812300dc37186fb008a1bf462f84b6809b00dc37d8091119e045401b86fb02c2024454d8aa70dc62a7c62f8a9d0c7e28b437e8a6f137a27e402286c30fee12dc1b5900b04062a6462a8cb11f1210ac219804d0a6e18cc490891f11fa32bc8788dc6809b0d3447888f516462084178804d049a21f45e68c3521e248da048c56d02c2317c3fb8091201618643fb8091201601140b080370dc61bf419d823f14ea005452f433b94f20054531423f806e1bf43fb8091201610c411f8b4314a908fe2188203224624cc5ec8eec812315b40228161006e1bec37186fd0d86317c11f809115b62a04571833b040618fc62a423f958e2ae453a8ac90862080c9149122812300dc371856d008a058437d86fd0d86317c04889cd141228f453b8ad3157639cc22f8907121632cc6588f890fe22f3461a88df07920f2c06a93531b6242ec5834091886215c447c88ff19562d0446f82e5138e024446e8b3d047e04549b948dd91ba2af211fc4310ae223e446191bd19562f1422d8fcd2206066461241359a3e242c5a688df120e30bc22f84310c7e26b462c849916fa08fc09a404582c201143fb84af20162cdc01b86fb1862317c5ce86fd16ae1e3c3c586c306a6080c61c8b7d1796381a61cc0370dfa05840228b570fee12bc8058b370dc630e437d8c3118be2e7448084730f1e1e2c3618c6994622704101835300921ef40e286351242247449b885711462f1470d867d0242344443a842f01ae420261ccac90a8e2aba618ca9b0a8e2a5a5cecac70a8e2ab25abca750a8e29c259bca5b0a8e297a022c0450b82150c3fb8c5f006e1b8c37d8ff50e76020c3da8a398ec20cc458987991dfa3fda51acabd18022afa022c7f71fea020c3c58161006e1bec37186fd0d86317c51c89c515762ae451a8a01153229cc55e8a8714ba0d34024820313e6071445288a71682300c615867d26ce09ac090842f04360bc406b8044947315342a78551158e2a6c53a89c914be28e45448ac9069a27cc02481c5114a229c60188df18562cda4edc9db023d2cde08f936723ce276e07a8d98938f29bc5398d1f14f126b631f92d28faf2b6c54a8a81052a2b8a3adcabb150e29cc14a8abc896f2a745418a6f052a2a7a244caad150a29c414a8aae82c300dc37187f7135a018a041c7f716ae2c4a022ce97104d01064f98c3922c900de62f87f709121d0c02290e10fa60e5461887b30f620d2c01b80830b8a174402087d9284613840b0807b150d05863ec805727522a147698a2913ea26e452b8de301b603cc07a832b113e229c5e28cab10d2304c5ec85a322ce0c043ee8b06808330c43fb80450f6612243d880830ba2171401b834b21c21d6c3a18c5f00823bdc17d816080832b6c5748a950c820102041c0370fee1ec43d98c31008a438404183650baa317c4808b9c810700dc3fb87b11862122402287d3072a43843a1872b18be1f6404184b70b921f5c8248c890daa271c55890471509271e2188d69126a22a440b8f792542295a3ebd0df152d12de3fb87b306ca12da270c64100f62a3a25bc7f7006e17543d84083806e1fdc3d8848913c601143e9818121c21d643a19007010504d617f8a6c81071f642ea8135084a020c2b086030bfe14a427084ea826b0f1c04cca850c02295a01bc7f70f621ecc1a58c310912278c02287d3072a43840b787430e56317c4d685cb0b9e04d401b944d286e52341e383cb145227d44dc8a6d14ae026445d892113321f6c4d1905b23264342212c3c7151104d661887f7008a1ecc24487d30f62172c1a588fb0eb61d0c3958c5f026a12dc56d4135826a109425b8a80884b43842128a95096f3bdc17d87d713fd109610187d3072a37b45e58424826b18f49c0864115d23bdc09a8b52884b34dc101867f241210845538a9f0b2a3bdc5a98793026b42c44ff4037806e1f7a04cc8a3040637b40c591ec806f0d2c4cc8997133e22b440b89b1013200dc09a818b94da1b545414135a13a1b548b28a5481332cdc545403790fe0264451893723da3b4c0fe8205040635a417f8373213a00dc4f8842f084a3faa085ca7b14de)) (q (ReplayFast.packedGroup 6 0x2a2428a8d05150629b45468a5706b2071402483b3150e15642e086351242215c08f812101e2033c3b085928767204470942f58d9218fc6178d7d064230bc61a8c3f0766475c58b420184022a1c01b8a93151a2a5428a8a8b0c7e26e451489f505ea173c2e58a5715060154363845f1b9e45dc3b78b77195e38042ce85a52316316405980f51b3229b437e836317fd2dde4c591dd13324aa483342f596ee2a3401b8a9315161b246dd8c7505ea2a2264accb31d3604d263aca8d0a2a2a5401b8a930ab62a2c6dd86c9047626e451489f51da60eac69e834d0e6e0f8c45190a11c460caa1f1c98b13323d5463e92a30b462c92100c037151a14541008a890b820f8c5bbcc6d14d90f8e5498a8b0d9236ec17ac23b15262a2c51489f51da60eac65a8d3d069a15a44c589850e6e1e3c18183011146428446189010655080628a85c118da2a2c01b8a93152a080454783e31f81080628a85c10402198427394a313ce31d2100c5150ab2458c5468a8b14da1b242e0803715262d840878b770c36471423e8d3d1a2a1cac10086fb221a3b8424f80e50f060bd40394c938df61eca28ac03715162a4c0318a890a2a32d2644ccb5152531c62e787b68317194c545865b151e1cb4536818b1a7931a60fe8c3123b523ce4998bd91025232e117830d069110de21b88cb0a6d14565428547131626144c788fd1186248c9438571086210cc2f185e1015205cc0748633029a14544794c678b661b02005cbcd00164a1a62fc3550da6426433e937b21020ab47d04c4b86c2171c3384c39860603541934c318f161e3c04d4c2585aa19ec33c81fd0851303e32e865f25253026021815301992f2e2438570972f05a43cc41358c7e04d2075c0eb0ae524060148900937b136c4de4b8982b24d1a208c16908212d860ac94628b07191c2c14b578616335a59bc15f1e6d2c762b3940c8f132eac3c4455f86122e22186d33302b105a62ae830c82b30c2c0b4408582b202120a9c1530109057e0af8084821f043c04240e181c20212071c0e3010905960b28084817f02fc04240cb81960212062c0c501090c362af8084817b02f40424169861a0212052c0a50109007e00f8168803b00740b44113803a044a2ddc46d0b8e16ea57ec08f011612cc9664af380a22bf2537c1ab19311046225841120c128e60e28a68847b08f48b1808482b7056c0424a318a8a32e43d04a2d8a8a304a50dc54513b73a243d041ab861e06aa311c7d50d360e5431149c78f2a0d140f691f2937b04241b28ec7234126b60848760927b486419549018bc617840b983ff162d12b62ac810906ca0c2457b81c7095a32da3e9c7d30c263b920e3c343027a04ec0d280e7038d237636e900690e71ba48638c4b0207040c985456998ce0c8a26dc3650212136c3cb8cd11755136e1b285c920f22bdc23c8873036615a43ca84da90e7286c43945698b922bdc23c90790366136c185830d0ad1233e77786b921620cfc9874873a65616cc787483783663bba410c421224504a60948c4a8923156c958858d0b224d642218dcc8763172c65d4119804604646cd80371bf24fb437e9381027e1d8c3b6876f0762359c53243b188be08ec1d88f5523ba12444cc8937195e35f42d280f511c912464ea8a4514221f7c6f88937195e35f42d2819d11c90ec64c58985195e38045e285a50d561f7c07883b1043212423fbc5c104b61cea375cadd1542373c55f4119827e04641f0c7d70b9601543758820842b1bac1b1821484c3246c586422d8a7a130209fc0630fee0d9c4fb87f706ce018c3758023027e08b441b8c5307c21e54788422d8dd6023c11691390d7e1974130847a906f0d9c3758023045e135c0828c09161e3bec60747f780c61fdc2b0882d8dd60d8c2fd927b00aa08568ec821519f920861b1822f23b233f46038215857208523fbc0370fee008c09f904921fe0e144c28bc5284e1904396882125e64e3c542482194b6295c52e82ff1e9d1fde011813f1e791f5e1b192708ebf062441b4565872203bc1494563a5ce2cc43af90e481db006412d80191d8e17242ac856506ca03b229acaf31969006629a8559175615842b185430f260062211ccb501b62bca00cc0370032296c71c8ab4803300dc00c8e8714d10fbe5358d1b1d2505869798a5e80330fbc0e68a3f2166006490090f10ae24e9c41c8cb50dde05845b789ed084626144c7879103ea200c46189230026218c2f18635037a053200ccd2b0ae20064530461994d22ad430c8aa489af1e4c26b4791869e484230cca7f002a2b6229acbab27e61fd462693b48a0729a46958ab485172eac1458502896f4ed423c913a8123024455843ef919e2a5a0b0c659269d024653292011595020e1148b96809b133496c40458cb61fa43f381b309663ea4295913a806f013402280370df61b8c37e8c5f01222a5c04184b6812305843fb80912016013402280370df61b8c37e8c5f091217042ac87b514721cea11fcad51516298456d83972281067e02b8a6c82c31fdc048900b120201340228161006e1b8c37e86c318be020c4e08a3113fa2ab45558a71155e2adc52d863f28ce31a40248359038a45dc31a8921123e24dc42b8e01118a0c8408f85e303320682048c04d008a058401b86fb0dc61bf43618c5f0fee02448708083155a2a5c5558a71155e2aa470982030c7e) (ReplayFast.packedGroup 6 0x287c9a485250efe1fe426d85c113ee4bcc64b459fa2762eac1c2833f0b7a021c1e087bd109628a462d8069119e1b048aa86e3269240341fb891a867f44ec087833f0cba1b022abc2e1002d0e16425913b175601a4242872b0f7a0e1480686e312f21adc35f803102b2043c811818b046e16e463787ad0f010e163de884b1452316c89d8bab00d2167c36b879f123625d44be8bf51856155c2de819d070a0c2470a484b8dce18b611786be8b3f01a43de8c5b1452376c4b9897d183e2f144918d650fb6168c82d87df07962eb4450455781e204247f989f687ef30546ed43398f2a0ce20cec237271a45520c7c7bd201a0d44047891b0f4225cc5e2818f03461adc23a855702b2167a0c7c7bd201a0d443d0897f102e25cc6558bc505d6023c3ca818f0b3e155a0c7c65d0cbe1e543c987bd045e1afc295818f01e251ec7e688791219063e1178349078249e2034c72b18ea1b940c78069011e26ac29e8783033a0fda2cfcdd318dd0fde3de900d14521e844ba8bf507ee246c17d82b105762dac1c243f78f7a1f643fc419d80d231d429e846f031e1b9446e89f700a64bcc26085cb192d01a663a86e50c5a31d43728069033a391c00b419d833a27dc3de83f7094e40342ab8d32894f00c404c43f78dca3574132c3d5166d0676253819d02b21ef4132834306ca06ba132c18f0dca1ef41e083ab04ca0f7c48d87df00ae265c5fa892884cb287c35f419d82b206748488342833b1b946ae81591df20d2411b80b3966e005a034cc7508aa01a41328cad0f7a063c5148c5b11ba04543de900d0f4225d44b98c1f186a2f146558f51121a008c48d87df146235942d2859d007602cc440819d01f2153c42588411abe037c613406988aa31d41328cad0f7a063c5148c5b13ee0fdc80687a112e625f460f8bc51956248c4d88a311aca16942ce88f5012e00ec059878b0a9e1ce439b86d300d2017c9d1897087ef099465687bd006202642cf8911121a156c68c816507ee3d72488c54d122216722cfcc970a8a42cc69544a784ca32b43de818f14521b94253845508de11ac51e8a2f161e40340788cad0f7a12ec0188099173a24342a689110b3d2e765b1855b1eb92c3e0788f070f4128f60828e452715129e3728d5d094e3dfc02144a78dca35740c7872b0f7a3e9435f8f7f046e0cdc9c5801700a614f425e878305f601c491d89fb035d099637284711aba2c3c3de86e508e235745d590cb13ee16e42e28dab2019063e3de872b031e0d8c0d7cd312019063e11792c5061a1b9478883ed035e005c1708265031e129c3c1428189620a0211fc61f0c36005a018cb9d0f7a32944868c5b05fe0e84514856904061f0c4c588a319a21ab43de8a2905fe0dac8b08067047e00c43fa8a3d210e32b2668cb9d18b60bfc1d087bd145215a410186e300ce330671c89f6994b2e74011805698f32b4c3968adc973b1ef45ce90fb12352e763de8023121a0e8417f8b9d18f232b25cec25b173a0d3c4fb4c798f7a008c48687c313161534435863d03464e025cec6fd04b627dc5e88c970b823eda51ec2ff0a9a4e049a847b58fea015a356c72b00ae02ae37187f51dee2da43f4877f07be149463c406780ce0eac356406786ca02ac3fa87bb00cd1ab63de891b1bf231da055cad327022b543998735147a28243de85c90b9e17446568c9700c631d42a2845f121a254c65287f1120e242c0558bcd118a2d3440985e112021c240ec86ac80cf1fd403386c31e821ea2033ccc1192e1ef4031890d173a2b4c9c08ad50f6a17242e88953195a31d44839299118a019a3dac7f50f6933067548ad32702173c3de911f18e233543fa86c30dfa31d448d8df91b9e2aec02b8cb9895a02624f7c057013123d656a87330e6a28f44e687bd1aca017c47a86330a6e145c61b8f5113dd2c3e4bc810e840311dc23c820095f30d84587410395f216e408186b695f31e4c57c8baa961f042458783ed08ee05625d6c769214e2b545d6892091cb1e844b9897d183e2f144918d6520b6429c3d08973178a168c95188a191422b5439c88e491431cd439688a0995b2afc3968aba994b12bc8cd886d086222444a94c9795621cb45564c7595421cb454e4a2994520d3453f4a29869a316a4fbca650e5a29824d5c6e50a7a1dfa40dc81b0352007240dd47b0352007a2bbc27907091276319863509f226aa056c0ad2011012e21886d10f1625c46948203040a07f4844881b1a6a13e42bb849d01b6012a4b7c4551ea123761b289f6808b4b440224099994a295c46e80990dc6387246ec8dd0ba232b246ec037152602643718c75150a1a745148a83195a04542e48a87275232e4545865311ba325c3fa898b130a263c6938a9511fa32bc49187df18260f244b74cb998ea2a14218881311fa262c64b4cad94ae329601b8a9318ea4bcc5424c75806e31d452b8e39152508f632d823c992f00dc6444c75813230fe1b28ea8822706bc0894b1783c20842100c10f0222391204cc201187e028c58b806301322a224dec5c9137930fe5418b17150a018c5448037152608043778a8d196a14d44c580db195e295c7098365196e2a1a5ffc0f10b4d2c5e01b8a9317fe173c58b4bff806e2a4c10086ef0f6e0d9458bce3914ad204608787608a2b21d44cc8caf1c0216946608c228403080483982010a2a1fd47fa82010046))) (q (q (ReplayFast.packedGroup 6 0xdc57789ad0dc60eac060892d154e23f4222937f0ca6108482f86b8935b00dc5778ab7158a29444f08a1d15c6018c5688e130016241a0e3c3651d8e173c7fa87a9006e1bbc3ba8aef00d24d5c1848f85038e4e2c33188e4925b3b1c47a85c9125a2adc2ac84db135a38bc83c8ca71cd9258e32d90b8925b23d42b689bc925307141ac811e91eb29ac01b8be891cb2cbc6c4816888af0c2422b48db87160f541e98016919f459c450cca90bc120ee07a80f316111ede3db908a905b023c04584b3255d1fde01b8aee885b10b48b347b78b964d0c223816903c2339a3d4c36518e1086e2ac85c11dc2086c2c9475d90763972375d1ad1f9909761848d8f0ab62cbc8b1825d02ca157c3018f9f002e4b2c75746c18612042482a91f3138e0a3c19e85bb0a521ca2359c6dd20511ab6173882c8b3f10ac33e45778cce3ecc362892515c50e8e3cb858c85df0d3417783c90ed60e8a284d2a323261f6a253d14f0ef911ee5d18471066e1afa22bcc9b16c5108e830869703c23a6220bcfe71f990dbe038875d06dd0cc628489fe84cb032c6cb421d95922abc5e88a628403196c1848b2f036e05a45d9828f1f2e0cf400b93691e1d042e32e810e80d3173c1b28ff51d521edc66a87f50dfa173c1b287b70d860044586898b1c0201a456a8ad315b64e8463d80ed125901a6586898b1c02173c1b287b70d8634f453c819f150212b408540118f7a004463a8d31201a01a469789f680d301a464b81c5002231d43de8d31201a341448d863504ca080448f891d17ea2f142d1821c80d31ef4698900d00d215b4031842312190bd62a6806a85b30fe41758784843b31f49518f551141086e2858ff682771aac16c86a68023121403487bd002240341408d58806349443e14011806232b42428069002204ec0768cc120f2471c57b40118f7a00444868031195a17042e48c97084627da09dc031195a1214076821b04b641e41b281091d8e04f409d81a72071086e3de8011121a00c4656848500d227dc39d8423192d00460188cad090a01a40118063002201a43fb85c100ae32e439d40678b82019a08cc5c10f6e019e1b2873a802300c4656848500d2018c2e0872b00221edc3b087bd004615846368331066a015c04c8b2f08263fdc0878e1103e20e2a018c26502321b1c56a806706c6117c3de803105ea026448d83090a290466033826508be1664242806927021ef410d872d05ea246c375811904390bd6132845f0f7a008c10ec9111219086e03384571dfd019e132848500d21ef462d8a290f52105c01e821b00ce27dc10e826500d24e043de81c50766243401182f488af099403493810f7a1fd417ac91b1bf2373a10ec0490756099422f8ccf04021cac3de872d0e72080c52291d505ea21f446d824d09360bac29787850fea0f8c48d406798b6099420b821d007a01a424287a90f7a28a41d585992702333c033872d0406291422b8ff50fea246c8bb8b7708eb228c65783230f1e347a22bc069090a1ea462d9381192e018c2578eea882f01a424287a904ca117c9c086ab07ef203c49c43df81c604ea0cac97512e625f45fa8cab12461f0c156819486db18945154195918a15342d08ed10c6a025c46385e3032a02c469a836d267d09960348c78835f1534580418b82ca0332034c7bd035e246c034818f1452062c472900c84031cdc3998ad48317063c0d789ef04021b8c03484850316063c132865d1efe105c59742658dc611ec89d86bf0d5a08dc04c8265002d0806371879b031e06bc3de891b031632b40348513040244ec35b8f7f014a18f43ca86ad01320f7c486854d122232d401f8457131626144c78caf10d62f144918ecd0602168c04b8c1916110f7e04787bd035e246c0b29003070b0f0487b42018dc6063c0c58cad0f7a06bc22a84750a56149c02b8911013224344b186051a3205920c7c1af031632b403484850e561b9c0d1884b0f2a1974782847b031e0d8c08041af8e5602ac3de81ae83171ef40c5847702b20e14100891b0fde447470a4201831611dc0ac8385040204441a4822f18b63c3c1ef806907ee136c66043f782b204441a1834b0f7a40346ed897517ea0eac1e38b37125108061ef8385031611dc0ac847908aa01a43de8d47002e0d241a082c701e20804084834b0d861b8c37389f7201a316c0248ddb185a25ec4b9897d11be2f14615849b023e449427c8c37094d0f7e1c2818b08ee056403487bd07be351c1a4834104020d2c37186e7201a0fdc62d44a782ee22821efc3df09b627dc1d5917f1ef10f7e0c5847702b20e140888349045e316c1a1834b00d21ef41fb900c870b062c23c859f002e0f541c286b30aed0e160c587bd08f2167c00b83df07aa01a42428385045e27fc25387f8870b062c3de84790b3e005c1ef891b07aa04441e0847702b20e122cfc18b08ee056439587bd046e0f741e982e10b3e15dc35c82010f021e4c1a28bb50ff115de3de86e70aee1b8c80645778f7a28a462d80691bb625d45fa85768b3f062c3de83dd12360f4c11b83c108ee05642d98385868a0d2c3de8c17094e40320c5c069090a1ef489d8bab109628a41c283c1010e0cfc2de859f0d821afc36186e3201a1e7c4b98bc5119e0f741e9891b1b4e062a467c7bd002e18943ef891a8d83167c395913b17560e1419f85b90b7a021c3de82370d62) (ReplayFast.packedGroup 6 0x3401f803d142a0d4477a8a090ff21d4c0018a0100761e844ba897b12fa30d45a68c2b184635dc50889ed0caa01d402b89f5165e2eac1478f1680eb1bcc1b08b570d2a2eac0fa8b2f1a7e27d2006c00d141200dc50c803d007e01d41fb8c5880eb000c50086c30d8e1b244fc89f106c6382a006c075001a00dc01e803f02ea308c5158a1082eb0fdc50c40758fea2872006c003140200344fe803714321bdc6bf92f313d900362e085ea8007000c50e800d0fea2c74502854d007600fc00685a7120e2f340018a1d102a01d450486c70d9227e44f88d051e8627f469589ec80eb2c74502854d007600fc00685a7121e21740018a1d102a00e478f89f10d9e27e4756892913d9003650a8b1d140a003450c803f1221003640a86c51412000c50e800d0fe61d4c3f3905d0fd21e0450185250aad001e885820f1661000e58e8a050a9a00ec01f85a7112225f4001800599c22852001c03f007a2c74502854d0076169c4858b4d1846241c4628bf500ea001c0028003134200dc50c85e10bc62d2c3df87c30e721cdc0ba89e496972c74502854d007600fc2d3890b169a00dc50c803d1846241c4628bf513422d2a40acb1d140a153401e803b134200fc40a8a190b4e241c4858bf5118a2d3462c86ab0c8e2d2e04b87bf0f8617842f182ad09ea05d47d54815902a00dc50a4815963a28142a68814963b2c74592ca15007e00ec6f485a4963b1a74031800d161e32bc49087a91c1227b2587c03b007e1692006c03d007600fc361800d1412316449f88910b49003600686ef14292c269b389f0801b1a743cd800d140a15343618815902a4642580c6590cae21f2170c6e50f0e0b843f44a3f947e2aaa528c8c523790556147828702be055426e8072949b00dc56648f591da134a239c697081a2dba083c36d020d025e2398a4d1c5a025a239c8f508e529262df84471306329a522c7930d7128f6042807291b30d0446c834891eb0d4447a87a093d3312408f49ad9b7e05621d1c15908720e8a47ac8f512f925962ac85cf20f638bc0d38e4a91eb248c04b47f7887216323dbc6df0f6d11ce01b8a4883cf1c8c3c081e705ba0bea222caef27da27a21f7d38b01990d9e32d8bae818303041f788f506ce31aa1f7c0c107de173c5f58a6a87df030455b83ef0b8a17444b28a3c87df0fbc4c580371d250fbe55380c1088a1fdc3de8ab7148a1bdc1b189ad196e0b9c031847307dd26b655382e7135929163de85cb0b8a174455b8a3d903e0fba514c45d18b127de50a89d91611272e22389830b2920de8588836927b117c28a493b8b9e31b224cc6d7093124b65d590ca91c710e44c4859291b30d8451748d182ca0e42467c567163a3f8c30148bd8872043a453c46711a210d240ec645060a21a23e9c81d25c21f4a441c79505fa2d2a40ec81d0f9d055e2b3818d0312055c27380cc90fb038c2c946b3857e0624039462182b21e6224bd3610ede0f2449d44618caa370434a42cd9046023c48941c790261084319937922cd03ae37a8be4818300dc57780c101d62a041a683ab038e32d44c58621014629aa0e3c9cb088e2e6c2e5803715de0eac37a80a320da29ac31584c3019e14bc3bb8ee703ea0cac45389231a9103060758a8115b6071c57186c9059a00dc37d87a900a61184060935688c32bbc56d891b1a79030637d87a9006e2bbc1d585cb069a1b241018411084242840604411861218ac261914f0a7a1df42af83d5002d0b360e38adb15021fdc55b8ae30d9229444f08a1d04c3080c1a683ab196a34f42b4898b0e720c0c18088a3127a42820e3ca8115b6080c075848513c21a741a6803715de0eac0e38ab70ad232d49ab878f06060c044c5898516c60fbc65788c315a2136c4678ac4838f00dc57783ab15020d3407586e915b6080c2e589fb038e2ba448d82610c82262c49b88a30cfe0cac21080cf20da18aa0e3c0eb0dd2245c0e3823502d1071e07586e918ae11ac32d935702fb06ac3cc40eb95022a9c0e38a6b009224b41a9817d156e207c06d81c501d505f60e38a6b154e24b45628a29006e2bbc0be8011059905f601b81c714d62a9c4968ac5082205f439582cd95de2a041a9804914a228740e283ab161a262c4c7899110ae248c40b910f264e268c166805713ed1046514803715de2ba454081c714d60d4c5538049125a2b1452889e1143a21f44418c0317ea30ac49188bd038a0eac58689291eaa443c99389a30e661cd407a82cd164905f63778a81038e29ac553892d0822238c0be8ae30ca61acc35c909b0882078410882b91e0a0b2a0bec6ef00922b14367845f0936126429784210f063b9c175817c882300dc5778a81038e29ac1a98aa7009224b45628a51143a21744548817038a0eac208932713460b342308ae30d9e015c89e89f688c30d4c0e293270756268c16680490ca61acc23084210486125c5c089f6882323645bf88a914521bbc01b8aef1502071c5358353147a194c35986b9213607840fa841117021fac04c4a3d902e217401b8aef15d22a0455381c714d601244968ac514a2287457186cf1c564a9c02b876513ed118636e86b90d2a08642304a29945228ae32a87411b820c42514c03715de2a0456d820319d6071c5358aa714a2278450e92be93ef0eac4948f7901ea327a3a7c55d0b221634073874f25d1071e0e3892d154e)) (q (ReplayFast.packedGroup 6 0x58c0ab906b03560f548f84157873a06ac2ad81b303621ff40ab9036873b156c0d5808d073a06cc3fe903709d601bc0b18393166e07a42ad816326b216342ca81b10366027c098834694df2bac6ba8ad682af058c1c691f109be36140ab80729457074c5378b3691a3195c32c88d094030d141a182191401079608481e5240d28a608987de943b1cd43998174943345740264a15838606f45ba81749423248c0e34a0fa16a2b9a230c74108c123d602f88f4941b1a7c4324a098752283a502cf4b155d28061e091e493fb169c0ba4097893205d2001c003012e28a24fbc09713ed27e604b8faa8097000c04b804a9077000c04b883a893b000c04b849c8a13000c04b850884c3025c0018260809b025c001804c93eb025c62f49f1812e000c61249018006025c48043e3812e000c1f1400b8006025c00547dd80061f724f6c003012e2cca214c097000610a23f2c0970fc917ce04b80030be517d600180970be91176001809708b921be001809710dd068604b80030341187604b861c8973000c04b84b893d3000c04b921685d3025c00182e88ee7000c3b9425f812e097a4f2c0031af1081e0018097040d26be0018ffe9343025c840499b812e26ba4a0c09700062ec2487c097000640ca027c003009d242e00180971fb5238604b80031ae1217600180971fd520ce0018edc905f000c04b91928287025c00181429057000c04b8d089053025c0018f30904f000c74b4815812e000c80e456f8006025c2b74033812e000c019480b812e3712404c00321c5201e00190889007025c001902685ab000c16a47b98006025c85e47b3812e000c81247b18006025c86d4701812e000c8a546d780062022007c003001d1a7e00188068d2f000c6af4683812e000c7cd46718006025c34f462d8006200a2d3c003163d155e0018097160d126e00180971065126604b8003105d0d7e0018097105101f6001809700f90d5e04b880a85cb025c415405f812e017a12bc097104d064604b8b2282eb025c69a411d8006371a089c0031fc9041e7018e4081d7117c3f8403f8d9e327201ecfa720fe29da01dcced15b22ad424a88250cf900e653e8ad715be4b3c572400d868a044c1a0400595222a1c5188a84800703ac50a8351000603ac50a8543000a00e40df400381d628541a880031402003450e8023140a15340758a15007346cc8c84003801a28740758a150322000c50680050b8641ec88e8106801b03ac50a800d13e20d6c0ba80eb142a001412b81bf140200344f8835b0006283401c803f0076432c32989f91bb6047401e425781d62c9208ec97b03ea237c24c84210db61a5a01ec0eb142a00f401c86d718e6376a01dc0eb142a28248e986d312f6300c8cb400d8006283417380eb142a282400689f90da2000c506803b06a21e7c4b98bc5023a27b41b083ed0612369c4fa418f961a24940c7403b81d6285400689f90da200ec0c8c19113d900ee0758a15021228043ce897319562c3a006c003141a08bc376800d08d600ec08e89ed180e4e2a08ec0eb06ad00ee0018a0d061a03ac50a83ed06960d840ba400d80062834376862c800b03ac50a89fd000a27b41ae87a112fa30ac01d4005800a00344f889fd000628344bd897311be32ac172810313f2047450486e115f104760758a15007200fc08e400581d60012006c0eb142a095c5db80eb142a00343698a090dae27e44fe8003141a32ac8a482e482eb05d44f6400d81d628541ad80eb142a1e8c0018a0d007a00e44ba897b17ea300c12481f5232e3764006403b807200ec8d8425781d60d6c50a41038dda11c42e38102823b1b4470b40eb823a280401d803f0b4a03ac483411d806e04742e085c913da286497989fc823b286408e8a090006283401e8039196a262c4c7887f1246136c3eb89ed00a627c46a493670a5e1b5470689f8823b000c50684db13da0b9c4f88039007624a442a80eb97ea00dc006ccb51431000e08e800d0006280412b80eb14121b1c36489f90e0227c2075c00314020474006825701d627e43678f1f13e1095e08e800d06be18f4323863f142228243a086ef06221e043d982570f610fde3f487e7277e0db21afc03d007250b44a0888506be2824584942d06be282449f88e1023a00340018a01007200fc1b18bed0f7227f470b89f886bf24fc615835f13fa04740068003140200e401d900b1e3e27b434189f086bf04740068003200a280208eca150006280408e8a1d001a2c2a1abca1503230d740bac039007607144f4411d82ea04744fc86cb001a00f401c803f0f3a25ec46f8b4d0936308c62c852f142228243a086f30efd04760018a01023a06445d5824b02eb05d44f8424b86c22d5a0c8c11d000628042e3817513e20d84338417586b605d208ec9ed023a27c41af81758d9a003401e8039007e1e8c4bd8c0311be2d341258c2318b20bac5088a090e821e043c286f113f214bc24d411d93da0d5c01e8039007600fc77a8d33141225ec4be88df169a30ac611811d1422036c37986550e8227f474289f9043e1b2c0c840758b7e45d2006c00d142a01d450e87f31a62286203ac7d9001a00fc01e8a1506a23bd4504800300ea27f40df81750de60fdc5088c99043e11040ac43f7807a00fc6118b4d133621d20bac00d142a27c402b86cd13ea1e7c597897b0c7a2d34a1640758fb2) (q (ReplayFast.packedGroup 6 0x3c49c389ef1526214c5ee8bc5149b21d45734a0f852a0f8c3dbc60115691716377825b14d20b9c1b18bef156a018c0b0c60102c1028e0518a690b8a2ad43db842116851ede14a8a0f0dea028c51c8e0b20da2bbc8a490b51499171614a8a0f0b8a1bd40518a391c1641b457787b70ab2111c5ad8a4da1524fb429792fe941f283c3db80a3142329a45088ac2947f2d8c8498098941f028c5708ac3052a2bbc51c8a3f0b962ad431a8921123a23f45e2881310ea10845074a3f814629a456186f5197641b42418a11a45e2ad2473c5d11c390a5647387d9142229a414a85c50b962ad440f8e86852b0a5471d4a119d5a239a505c3d71991239e83982951e4e239a4ffcb69176a239a14ac9bf1586008c030854d0fea1bf437786e314fe2b645708e4f052a02624f7c049125126fe3fa8b0a849329fca5983530491259604583db2005103e32b840f0d2524363ca890c92b3060440d494981aa03744fe493d8e4a0594272855f002d243632b8165255912a602484a907be2e722c0ca0b019e1e4c2c086990faa07d41ca80d981b21e7a46ec78d06020c0c33e800f27451de630989e282db1844598860925d605b43bc4789888e3a143abc79316010d561aa820317b6474a3a8c7930b21192e37f864a845308a448b464b8a7e130a2f5c36127160d1229cc3c7174111be073818712910f7e426849a845b11bc11642e180a20d841708073148610e4826822727160f7a170c4430a72130a15ecfbd097612cc0d3813c838f1b9417082bc80c3071c53a8061158e00dc56783e30fea1fa429883d7013114c61a68530895b06042af43e3838e27bc3cd8a4d159e018456381611556071c53a8203069a0eac1f18acb121a01a43208d751a7a014c4c586c30daa24dc4518a9b12b219fc1958421019e18aa1f1c79b149a2b3c1d580c102c22aac1f183b106ca2fac52f44758b960c247c2855906ce2d848b1846d0f12043c317808b07aa2fa21f1c3091f0a071c53a834d00c22b1c1018acf13922a6c36a8d3d0e561ce439b820111ca2b2433183e31572170425688110e750f8e1d5847507c505862b685eb17ca2b3c0b081c706ca32dc37d89bc8bd71e6c55c85eb153629340308ac70862442456745fb91fa32bc50845eb838e29d40308ac7139217ac56486c917ca098456745eb91ba15b42578a3e838f071c55580370dfa2b3c65a898f1246359c7048a5e884b15642e0910d194e185a0e3cbe5159e109452f86fd0bd62b2465a898b131e23f465789230bf62a6c2e88103038d17ee5f28acf0bd62b2465a898b11fa109452f8061158e10c426d93528bd72f945678061158e272431f85eb153633cc36387390e6e10c465a898b126e23f45be81fd11c117ae2128cbf14bd071e0e38ab8884b036c0308ac70f36109454d90b721662f52212c79b17aa036c8598d2d0ae62ae43c785fb06960eac9364061980e01843fa80c0841b028c2e485eb1d8e25944de406197ca2b3c49e80610dde43dc1e0842506ca1ea41848cb715560d0c55c80f12156241c32586590ca62d5a030c93d0dde26fc030865308461104522862080c326fc5f287d90dde297c0e2893d14ea0d645678ac90756015c04c8309184a2b2c3b1864711820f04106865900c21a248858a9b13fe1b3c6e78ab88d1326545e140618cae19643c98b2d0d120394042859500c20e32106cbe5127a1f64564805701322b3c6128acb1c862b240e28be5159e0eac49e8a7506b21f6402b8099184a2b2c46083cb0c8e1d8c17786ef13923a143498a9b0892110402486cf1b9e2ae440887570ec208343a880f100e6144c494816f0932215450e8db4984b19543a088e4927b24f455586f717ca2b3c6128d7f157212bc65a8985178a304c2d190c2984b24f44dfcaab17ca0584567493d984a2a6c37b8be5159e26fc52f836317de2ae41d590430782109428f830902d232645658f7b127a2b22612ccbf14be2f945678fdd25e62aaa603c79b180e2f5260bc1ff02e9301e37790071c72297a5f5c1c51c692fa60d68e6097cb1e6c5264bd5949a2b3a5e8c7410de61c84290877e976b023c04584b29763516424d46858ca61a1434a4bad918a241a5cec1c506b224a49868120809b09cc137804c97373f7c15e430b91aa126a006c30b001927fe2e08b810bd612fc220873a897f056408791f28907111c25f84c30a46120c7b191568eaf1d5c3b048e78fea2da44ff85250579134e47384d28ea318bc3a84b81970211040334b818ab2019c8af881096ef05641a4441b96621f3420d40078df2184c5fe800696eb278c3ea4b6f8ab2461a5abc6572716271a318c08f0c61194624c865093d701c44f54b4b948a4d1235fc4790d7d2cce22081aa964b2cc42c291aa9417165c2c98b31141605a21dec65d07791d663088759088650e2473c8e70aad29160b4823514891f163bf87810f8a1502591c9d702d11d56224875493af08a4603433782b20cdc06642b980da0c4c15c89d68847194c2114b1f88aa0b2a023c3dd008d0dbe379836e963b2a046d38a6c961f33d47f4801696131bc48854b079c122982467c165119d0e76184839d002d1d563aa869a90f327844e8876313a90b0e2928782847f156c11f88791d01055e58381570ab62f542738661206e4ac41439411058648e2583c1570042058c57cc08b06120e761ea900282af) (ReplayFast.packedGroup 6 0x3b42e4810920aa2bdc83c8345034a3ed209fc12b0032003455a8825154a2b645618b3d085a2b8422a89b6814704ac01dc51915c20054552800d156a006456c8b3d04b62b0a00ac12b001a2ad414a803b07c6151c00c8825154a2b6457789dd14d2015430c801501b615d447c88ff12062dfc5a088170a322b8405183890c7e1b1c180830303ea081418c8315027e086462c86a908b21dbc34b845d112e06e41e58220827f0d8c94f412b954a003455a801915b204ac53f86d5092a0a5401d83e30a8e3baa095c13f15260c2400c836303161f5c26b83ed270604ac10a418b86c604fc54983090032125414a803b07c62a940068ab515b22bbc57093ed0d8e1434561818b021228020c5caa500322b6457086c7052a2bbc9f68363001a2ad401d83e30a8e2094534805501b615d447c88ff0dfa2dfc5a08ff925560e2209fc00d156a0a5401d8019092a0f8c2a3882505fe466a059ceed156900ee552800d156a006456c806316c6026417f80f514fe52cc36a813f15ce00ec49a88a90166136c53483531c0d02cea0a80b2827f006456c8aa5052a003407a8a7f0daa52cc5b1809905fe018c55a882515de196ca1e834d072e27cc85088a5115e2d041b8909904d21cac39140f580c6249409f40b395b22b9c24a91990075028e14a800d156a006456c8ae100c618fc59a83e280832c84143893c801b003456180f500822b8400c8ad90b820a546368a7f0d92028c0298a3915de1bec08c80b303162b9c2228f3b1885062e18485c10df631b4029855908ea10446c7825d22c6162c087818a816731b40518a39127224fc61789231eb602ca07ac0a3001a2b0c14a8a3900822b845778c9110ea1f7c57385c10ab20104051829515de50f41848cc70e763e14408400d80822b8400c8ad901ea172c55286c7052a2bbc2cc8c330146015453489dd038a08b453f86fd001a086424090e9127d00361b18599001a4134131422d838a1b1c40a8c8e81eb0a54577801915b20104570863f014629a44ee8c6d14fe1b2424b835901ea248448e887f1c022f1440a949910ea1f7c95187db0d4a2b9c2ab92bb111250f45e2836b0612397c7c280a504f63c6440540f5814603ce51c86348167028c0298a7f00822b8400c8ad924161084a5991228083028c3718a39148a09ac05180f500a6006456c8a7f01e61b5455286e30b960a545778a69045a28e44fd834b08f652cc0208a930166033c315842101ae277489b867f0c6a1cac48e892704022f1440b8ae725461f6c751872f049320bc0ba40b3958632040208a930612277408d80f10c6a248448e88a3195e2f14193802f0fbe168c3c783c11826167478783491076115411b83fb18ae02ca07ac0a300320f82079c6e3014629a400c8ad9052a2bbc4ee823b14720d3ca598041152603cc2e0855917de44dc23d8aa501ea0c8433e8421085e164c65380cf1312027c67280a510aa30d42f940f5814629a407985c10dc62fbc11d847b154a01242ac801915b20a54577804115260c2451c8933126a30ac44289ef19ca092407880cf043216dc10d8837069103ce0518a3904d6277400c8ad9014629a411d8053052a2bbc51c834f29662b0c07985cb0ada03d46478bc5090a010454983090fb64a8c211805d00b6200c573865b1cbe2e5a211d2a30fb6168c1f286391242228c68883230752095c40188cd13423c4a1f2cc370ca103d6242878d04d619f433d842109f6482c46e852f111a3c32079c0a314d22b0c14a8aef00322b643718041152608eca59834f147227745528a45084603cc89b80f50f1e0c041f2892b178a32ac60985a3231620ea1f2c0a314d2012400c8ad9052a2bbc0208a93047652cc1a78a3913ba0c8433e867b0c5a10bc395820115ce1d3412b80d7188217ca07ac01915b2028c534829515de1b8c0208a93148a44dc51c80f504d743a449940f5814629a4561829515de28e400c823b069e2b64a59804115262a9421180f513ba19ec395820115ce1d341358ce501ae200c623426b90aa21644298c3518062f14191826b07ca1f7a211c04900322b6449486eb10aa214c42b8acf185e32ac49084570b4a18e431e84870cf9028e49d8365187e046418480a30ab62cbc4e3810915862b843d485cf052a2bbc37d8c33222e14545738f8522c621f208cc29527bd028e61f83650f52173c051855920f22bdc08490550a560d14075c1b3143d028e14a83e315c21b0c00c8ad915de2b0c2a686fb192a2a9200cc0191586028c552829515de108c08c855b08962b8461980eb0612326457393ed0a2a21d41b1899914fe1b3c8ce40eb852a03ac5348aef013250f46d3899f102e1eaa225c11901d628e414a8aef0ca6115c04c8c911b4d04660758a3900322b0c0518aa5052a0f8c1d9863502322b82211c019142203ae05186ef0f5203ac329921d08461ae411a844b081a3a52075c2950032505455a8ac301462a945778ae100c61fb46598cb107c6241c65783c707960f2407588c51242155c2f18c1b20ea498208cc921195e40fa00cc0a30232171400c8a690ca61bbc2da86210b823bc45874621852a2bbc51f8ab48b6b0a542e28a6907c61edc05181190b8a006437786530b8216d423b86208b8b136c08cc6ef22de29a437780a30232018c5c08bee82331bbc0518aa50b8a29fc570829515de283c2ac81190ec2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6c28ac5c5159d0f6e0308acd037e150c28c8acb07b62b446f28bc5195621d43ef85a115920f040788f0e82db184c0b643db8a6a1fcc58983db0a29146628c86a90b4a0f5c544451995a2146429a8973178a397a360c7430e451aa62d286a88d5b060400e46a999922a22341c1ad12c919ae56685c58b8a3952286cb4707ae1432328c653165e1b8452241ef82d21fdc0f7422d8df208b2315c0e306d1188e3a780e28c430c2446d861992b20e4a2fdc551118d02fe0b4806f089216544c4914f017e0e320aac28d050e055400b84d91a4a28f22eac73703211716030835115990b862e686ff05c116d64ac838a8487369c0c9c39705fe0d444cc8997133e228c60f88ad102e34fc192879f06e2451c1f982a307e2090c0bb82c90326226a2d2c36b0a3114d60308ce1159914660308acd06a21e8428aca8912ea25cc2008bc5159e369c568850d8fe61fa45a980470a4a0f040308acd0fe63bdc1b68ab91512272417f8351072e3384939897512e625f44bf8c2f186a248c40b8d3f05460fc417584610f0e1cac3a987430d862b1c56587731f1619d40ba45038aea2aaa26dc30f0ffd135e8a786b307210e0e36f86530d72111c45886df19ce08bc58b41ef82d216342c8844301ca01ca062c975118a2fd43df866b032902563d287ef0e460e0c2ac87230e4202540f78a4b088203142de44b79666220a09dc63f18b204ec5d84013996a318c009425d87563e7463b876904b9004e1d5856900260cac3c783010bc6178463b81730a3a097224bc5cd0f111206435868288f71fa459882bb0ef2011c230c5f716a50f6e97092dc87b30f6c1ec80170e862d4c294872506f21f4222ccc1b02c1115e6268f01002e0db4734444b96a61fa4425852b008d0ab6559854712cd09363df87c31eaa0ab427d89f8804f009c015824c888b499c2de42118cb21e544ca821111a227aa219c595019e188a170c2e1144a005a211c4c90bc10f8e625824b1755065e4be892312e62f140cb43898b7e441a1a9cda707120d4c030438987120206031808100d10e263ed83ab07121d8c5f58a6287130eac3a58e3486a703043ed83ab012221e41318295067f070c71a42958146210465a898f1246262c45183ab04ba0024180832504d7382406f426398fa1da456e425d996a261446187df0796168c1d580a30936306c41385e302c20972110c4a70b2208842c9425da4da096e181814c845b083c88542218a16185c0c18b4480830c240ab855b198e09747c289e700824ac210ecb991ea106e60dc83cb1181085631688e880cb374403241a58e463fb43c240f588621b547c540ab918646f2048c0ab06ca024419780f48157024407a80ab034a077688e836c834b03d40488fbf0155045e25b847917560cfc2de40ab812203d408b87bf0e5602aa08bc56d131e248c319852f012203d43fa86e31c7641cc0e385d4812303d43fa80f5042a08b42b681a50baa1214011806104b60d8c0ee8667022e08842a3856d1316261447e88c3107215cc2b88ea1012217842f180a909e60ffc32391df135d07761b1834b01ea0854116856d004601842a38edb01321d6c10e81dd1751096e10a822d0ada069464985d4845b0eac0d285d1045a2a7c07a802300c2151c8bd8edb153a026431f87c313160bfc435422d834a174410a80f50ada08b412d917b1e9a254a12dc0f51db60e6c04c422d81ea008c0308eed11fa262c110cedb180a02620d2c0f51db603d43fa8099004601848398e3b1fa21e4437d81a4842b03d43fa80f51e4e31344d941a585fe151c65a83ab1d0e14d44c589850ad2295452c80d511fa230c0ff81f71cce24042b841a189ae136c356418b8eda028a07ac0c101ea018487d818a81eb15b40318b630132015c17380f48317151c65a83ab130a31dc5e288c30b464a8c2f085e30a3a155c60d81610a69061636a8eea82c302a40b9814c82572f144619254822f1bd4230406b8dc627fa00cc1850395005601b800d802a045c534800d197e0062006c06b002a00342a188732829006600a811714d2174414a8aef001a01ac34e86fb156a006456c8161158601ec5498b6302560f8a0b0c11714d2136c035412b890a04fc09587db0b463b3487684b8822f003455a862102c101ae0068ab503162b0c031829507c6151c00c8ad915c218fc00a86fb15de069453f94b30d923154215806b00ae2a4c09f811700fe1f7c1b2830919bd01ae55a89dd14d2140c06d8aff11f21fc45bf8cab08ca01ac0d041a5801a2ad40c58ac300c60a541f1854700322b6400a86fb15de04fc08b807f0fbe03c41e0829515de0d8c1a183092879062e0068063052a2ad41f18547002a062c7438cbf14d1062e53f800d00c60a5455a83e30a8e006456c8ae10c7e005457793df03162bfc81a8a6915ce0d94360418b80322b641018ae10d9200340318295156a0f8c2a38aef13ba062c47c88ff178a2dfc4618b4118fa1f7c2f19123033610ac0d0418b802a1bec00688e70a05045e4ce8923133200540068ab5025618d42e8811714d104fe4838caf179a26644098573085621ba095c9990bf6267208cc15f071903b62198812815f265c462899911fa15cc0b985e281474a8c2d185568077151c40988f9178a32ac46192a30b463f342f180af04bd0056095803b002a0c2408c4015802a0d940518ec7027e) (ReplayFast.packedGroup 6 0x1ef418888e50cc61e4c1848f8500260e64021887d0b1a088439d85070a020f541e9862904bb11fc0a240438f7a0e6402a8e1102520c4447286630f260c247c280130b82173c314847f008616548a784a70abe0e441ea80170e3e0972021c1290b9e17041848f850a0e14042c38043019a099c3d787ad0efd099e1848343070e1c92021ca2f0086157c0a2c52d002d015609487bd06222394331879306123e14060801300060ccc1a9839919e20f842e7805504ce165430b8183031a03341c680f1078205143ef426782520c247c280e5252601cc8f9828705f21bf426b826687c304a467883091f0a0d8c3d787ad0f021f1415d89eb050e0e4405e8594873304a41d885cb0df60d94836841086a704a43de831111ca1e4c1848f8504021134a1283b11fba172c3d4906d04420f541e980170a7a13043c1913f07320bea199c12906123e1400987bd08ea204421243118e562c843df8985178a04a41848f850182397c3ef8b97010a0f0438e839284bb14ec2964201825230940608013196a0eac4c28e35178a30441f48352828b26644ce8caf12463f344064013802604a436e8a450ca62cba009c12906121b8c00989170cb608d45cb40138006030410087bd0f7e263c49189851316228c09486e30f520f842b6836b0622230c5e2879107561a2c009825d14ee2aec56a854d0289097610181fd14f629540e0825c862304a437187a9061215642e082210dc604a45f783d507a60ccc35f8450852b0c2459c420182521cac100801083ef0f2c41541a188aa2442094c037001a3b6c06081290342024453889c116c6000c1a68cb5130a2f14461801303ea519c1888aac82533b6c0d0803703ee00340608091052a04a44a88b9e852b02444de93ba83ef0dac5b181a1006e003404880c1095e2ac453889c10006051665a83ab069a261463b8bc511861da414a85e30bc2004c0518145099e07dc34b421d843a1f7a148c291155d068601b83630612068437e8785181604023c2c00d01222d8c4e0800306d63b6c55786f701811d8e63e80a28def0eac65a8c771c6a26143b681c3178a0a541f487de83431e6c78f81a10fea14d20d0c7d9001a02441d586f706c631dc71a921d038a254452d8655043e1d0466a93b882531ba40d081288d4b06f41e583f28d1700a4015832a8c47037c19445a581322a4229ac0c115d9132626784c913f9062e3d08973178a00ac10281fd04062c7429a8973178a062c434863f295a2b8a0c5c97f102e25cc5e28975186a151c41385530aaa226434b869f108a062c54a83971aaa0c940e281c301bd062e3ef87db0316512a29ac973178a25d43338925045e1b9c05d87df0b461f6c1e094370c821da435c88c70f2a197c32e854d104e0d2424d810f211a2a1a0f7cb3103dd1456311866c8a1b0d4491942c585f20b12281c9a10e7a28240e1895507960f24887807c88ef0e5497583f909de070c0ba43db83221a2a030c6330b3a145c24e400380c22b34001851486df196c49281b7171e1c8417d81a50f021b947f743418e8219543918e850e423fbc9aa400380c22b341a885a51512143429a897512e630bc61a8bc525460f6c5648c7d1a76155c444836f0c7e11dc38283410e861014001830103fa20d4963827a880b198c6c440038a1a0184566853512e60d044e48975178a4a8c1ed8ac91a760dbc31f83511dea17ec55c85a515120c2422a84770d8a31f42ab897b169a2f34617840510d20c0c34b800307f60ff454d810f0cfa2e2c18e8502880b272420288090d2e2aac7c280a48bf7202c18185fa868311dc3828061159a0f6c564836f0d8a143429a8973178a4a8c69d8c7d093621344be8923195625d461a8c2f0f7a27243ef87db0d4a1d8c1a08bb11572205488a47638d8a18fc1a8830103fa36f4963907512e2146627d89a08683086429a8973178a018428683db159234ec63e92a30b4a2a241e0830917620d241a0823b251911de1ed8ac90a1a14d44b98bc510ea2b2a1b7cac707b62b2429a8973178a1694544850d0fbe21d41e08acb0612397c3a186550e462cec0aa838d25d613fc1b78f6687b71694544847707820c243b18519158e0b9c3298b2f07b615ac3448dd88a3314343b18ab908ee0f240308acd0a6a25cc5e292a312ea2f341a88519236a28b424d8dc3109a035406d80f88a3314340308acd0a6a25cc5e287630fb62ae42d28a8908ee0c241e483c1254625f44918cab12ea30bc4e48aab07b62cbc59c865f0cba2b2c28c80a50ed223bc2ab87791536525402e84ef00b61c0431d8a7528f6232a3bcd18b0da21a5c3a681fd20ea200a3b1c4770b4a2a2418483c10a6a25f44918975186a30bc3de8061159a27243b18a5f02124a2c787834914ea24b45d58a9b1be62b1c3bc8aab13521ad45974779840641d482d843113e91dce1e492a30c6a429c1f58499182e091a3b1c0611b562b323adc309165e2ce432f865d166e043c987834888ef143460a8534866f042418490790b7a11dc992905506923c3c098833702be351a1edc3db02d110d633a84348cd71f541ca91208a1b19ac567850d15a11d3e32b8c28842b085426846ef87ae2d1a370c7d30f921b82375c7d50dc3322c1438b3087b31fcc1ec87e88dbf0c0c316466b80c219aa354c5cd03dd17165b59303051a0db228ccacb105e1f6a1edc061159a)) (q (ReplayFast.packedGroup 6 0x176411043658046000c3ec881f0f86261446185e286c70db4981423387ae0c2401182330c320e2a119c23307ae0c24011828926062ed408785af0cae2cba144d003052601b440d423387ae0c240118335051208ca19ad36906a508ce0379303001a008c078800306da34c45608cb51212262a037c00d07ae0c24011800315d60cd4981806f06a60a240f4836d06922b0c0788de91f9901be1eb830900de0d241198f33200508ce18483d700de0d24981833515ce008c0a0823305c60e2c0c0801f019602f40068aeb0612256c53f83d7069208dc57086cd011e08645da836308aa11f44828075127223141974363801a0c241eb834306962bac3d38975118a0cbc6d2944e865f008c00191bd156908ce18483d700de4c0c19a80170a561494119838b03020b2c596832e84674c0c19a80170a4a14ac18483d700de3d7c165832e80df0f5c1848023046600340789303066a2bac1eb83090046023c31082e304fe024c1a583630aca51ec40d806f030613b41b28ac321b246d4096910115690d960068aeb0046000c2d9810914a629a455a80db08110d8e01183d7011e188413f83bf001a008c1eb808f0c420b8c049834b01e22bac0c68211271604240969101158646d455a435387161ab41c9433d8606132219ac33503624c0a19ac3d706120d249819329035a36ca08cc1ab02310cce39181550e410cbe1a183490472353c1298782862300340b38aea847f3f34561423d801a2bac6a68ac2844b37746c3421b851a0f4c9c84211801a08365a88aea840f00344ec8a9115ca052c0a384c883771734241419f826a3484670815f801a30f209aca931a621692094c6cb06860d241a582191de503062ac8b2f06120244066816502be005c1e98349046e18bc92585b681332bbc2ac8a6b0b860c2483d8da502122cbc29584190122038c066918502be18ba048c30903da0cf41a4406b8f4214d2033c6c70269018e03c814e809327cc53d4037878e410a009c85d0bc90036031804900260cbc01b800d06ca04a2031c04900261fd43718d05210e41cc0354013818200dc0094049806e01240608013801a004c87d80988093018c68280490b82173c03340498fea018c6828e3b0dfa01247fa806680c700dc0068013013230144c588a30f3643ec29a81290026026401b800d0802241c0318091033e17242e884af27dd067e3fa8037001a024400980990af61eec7e18aac82af008c00141298122004c04c8c05131e248c7048a5a809b1c540268712810309bc103406780ce0204531406780ce2974040c1c5006e38dc00640678046000c033845f006e244400640678026026452c8037072e071471a800c8093004c01b800d0122019c0248aaf0b8215ec060944b0026026410693af080222e2024c037001a01240338013013217042bd8056809302442cc8013013229c454b86cf180a262c4c7899110ae216c4918817137a296c02491e7037612a2033c037001a0244009809900ce29c42988aac80cf004c04c80670f6a2fb2033c013013200dc006840110aa0d9403384210ec203c4094808114f2298c4f78a9e825329dc53089ef153902060098099238626fc0cf40698cb60a340db896b0e51006e287801a80831634678850f0a021c82009c3090252004c2ad80691f0a08f40204069802604a4184803700d20d9419984a7010247c495882248103004c01b800d061204a42ad8799047e055c03483650666129c10d8081145e0d240f681650cba104c11c859305be1eb43d78e3282af08fc0348013061204a42ad87990ca62e040ab86570cb205948018bb51219055e0098023006e003409483090ab61e6404080690cae19640b280c102ae0f041e983351822005c06689851f3e162c0728b2d0f863b9c1ca8210847f01a48368365002600dc18481290ab61e642e5849100da238c18886590ca645d437a8165094e120c1e9823e86230ccc009806902520d942e5849100da0c4404f83090ab61e643a881f103da0e4c3fe8349071628bc15d905727090cce0098037001a008c65a8985178a374c060431180d20d9409485cb0026156c248806d11c641b4184879902ae19940b286e923e20f4c19a8451019a3e7c2c58a4280d304a41d880810612004c094855b0f3201a42e08bef222e44342c98ca7062210643578b3f0a5612fc86b809e862304a400981571dae3a041e9941280d304a400983090ab61e6404080690cb2194c32b89c71d964a4c1888585119d0c4600983090252156c3cc8081006e16543058b2d1dce17a41084069802600dc00683090252156c3cc8023018201a432f865d02ca0e1418494a1200501a60408013006e003418481290ab61e640ab89c706220f0451081ed0cca01a486c4311802600dc006802321ee0302040c013006e003401180c1070a36541b18013006e003418481290ab61e640ab8df50a3e0d0c801816508323b5c0408a2e8467400c40d806d030208ca133c18d077d004e76d8012802b07a430c81ea8027004c00a420190be05d202ac66309b5010e2ac83091f0a331c08740138402004c094804300d203040088db5132e247c3ed8df913be03046a88985131e2f1449188750ba5010e10080130f7a04a41848f850622239433180551c22010c22190850a0a2044314847f04ce0e2c1c6828d28f63f62133c3d507a60512021c0550252) (ReplayFast.packedGroup 6 0x2ac034872b012a010401180030e0a0c2498183d71416393c57e8775018605e40bf87bf131632bc60f87a106960d0c0788fcd02a905fe04a872b00d24c0c5058afd0186393c3bb877500822b6457089a50c7e30cc2108311097a0144108417982f22b645618ae1044a3d420bcc705160a1efc4c58caf1ea2055655d8d8722a1030e1eb8309018614ac1a48343002e08e41a583611eca166c10840ab80d21cac04a8041105a02ac0aa8a3b25821fbc0d681b1061231444928343072a0d2c67087c712ea2b6487794b30bad055605586b70a564c0a096cac3154a3d44448897d0d222b62055c7751c9d01a6006836b164205bc39580950082008c001870515d62b5c3df898b130a263c65788c3124604b4055863d0c7e190c56f8069158206a42f181550dca2a8c881905b11d505560069051158101a6006804115ae2c84011812d015618fc56f863d1692115c3ba806919ea005a096c00d0046000c2a680cb158102ae59080ab01974c0c2e284ad06d902ae006809515d61cac0118f0b05fa000c3df898f12462614461898b195e0dac590816f0e0a2b040d485e3028202d41eb8e4f07261dd438e80ab15be18cc2ce84f108c623aa055c00d15822bac011800303421ada04ac74316561fcc808874307b2008c0c683b905760ad423091f90cc233dc959404180820f5c02080cb0e82101432a872102aa025410f86990de612d204ac0410e8219543908023122614a498140418caa1d0439080cb004601043788695059a087a020c6550e821c840658fef071e1b0c32a87410e4201047f780ab098a032c9aa87f30046000c3ce897517ea23142f0854d1635010605586550e821c8426280cb00460fdc3f9809504663fbc0968179011e022c0e4891305161e0c361817f0b8601020bfc02300061e744ba8bf5118a32242f08547180a2ad20bcc74101961954390812d00460db43f7817912262d7a0bcc7ef0e82032c32a8721025a08cc2938da5280a2d7a096cb49080a0a3400b8bab06da04b204ac1790fde0f5c0bc87ef1a8a1d0432a87210196208c34a8699212e1bc404a940482f31d0432a83f70fe602ac39080cb00460db4312828d0392244c0bc86f1043d05e67f787830d861e744ba8bf5215e05e2055c00d0caa1d040558a6702fe0fdc3f981c51c6e2baa0bfc6550e821c84011817f09fa14847f784e90de2103a0bfc00d13b219543a08721098a199c011870503da2bac0d4817f122a224c74288fd131e093455940ab801a276432a87410e421314065866700461c1411080ab156608cc14181ed15d606a448a889311fa263c126c24d26a50a0e3a086550e4208843788023050508ce378802304660a0e27e8521081e13a2119c5c70f060b7415882fb00a21304261846d1225088632a87410e42031c0bfc00d154613140118003158215340bf8adf1a3e2eb40d441ed81961d043f99354835300340118003158215342f0417f85961b6c032412d89c6149c22240cb8e82114a063c00d0046000c5518b0b0fe62bac06387ef260641ec5488ab307361f0c2a3898b11fa15c42108b5f0481031e0068b0b0fe62bac3ec89d906da07941638a7d07561f0c71a834d17e6262c0e181bd1172247c451905b0c6614cc24c835f02ea22cc82983d1059d02ae3a08496812700343f98039962a2baa00fc439083d005603783d70612008c00a808b00720d2452082e3046e0e2c1c982650302007a01cc015011e0f5c011862105c6024c1a58039021202ac72a8b5081570034037803902122bac806896914cd00e64168015801a0c241eb80c7071a0e54055802301960cd40f8879903da0054037812d15d62b5c8068a7d0f82262c981893706da12ec96a8203007104b6006830900460f5c05580cb002a024c063838d06960cd40f8879903da150c0f1828301e201bc3be826706d20414084812d257215ac33692d7024625cc65585a0818f0c2401183d70156032c00a809306960cd40f8879903da078c14180f100de000c0d4881b03064ae4907817f25ae4c0c1b680c70a4a15ac09685970c6210843618221024606fc4b98cab1f9908860068aeb15ca343c56b41ed87ae147c1b080c72605032e80182890b6902ae055830907ae01bc1a18349044e032c1298d4f26064ca41b682c30965032e90781ec81570c241eb83490046032c03780ab241e0c241eb81ed9ebe336a055c30907ae0d24055879903da08e4358865d166e4c0c960852518de1e0a055c30907ae0d2401180ab0472032e0f48353072606b498140ab86120f5c0118f0f2006032c110829307160604055422187ae3c3c184802300da02ae00f8683260501be119830907ae0d2403781eb16d60b8c7af829300e201b4158830907ae0d241b28d4f04121e4c32b8a2b002e0b0c981406f86120f5c119834900de07a41718381200501be18483d7072608cc0378221070a02ac1b687ee815701bc119822103022cb40a0839506120f5c1a183490046023c0458a4105be08dc00f8bab0d120e1c36186f108fa0034011800306d236943e18bf9130a02ac55943878f061a6c28283870a82127c2dc43878a0a3ee42a0438586120f5c1a48385105a0d921c2c30907ae0e4c0118353035a1fba1b2c23905961b6c981852b26524b02110c00d03022cb40a0839506120f5c1a183490046256c1b08227077e0d8c1b28169045a))) (q (q (ReplayFast.packedGroup 6 0x43ec2d28e4925461f6c3ef85a307820c24022807d0072155c447895f0ee2019402e827b075600344ec87c31c6a262c4c2898f038a23f44918a670cea4a2c2b88a7d1e322022032c00d21f6169418487df0782168c95180cb13b205d41d687c31c6a262c4c781c507d221fc4918a670c66042494583e5069229f436782190ee5011671690a6808300345758ab3001614d456083ab006500e695185a3093100ce2a287c31c6a262c4c281c5037a23f46578bc5182615cc2d091130047168c12f400b801a1c143ec80230006010404a806500d200e440f803300e227645758ad715be2b04559800b167a032c0638421008a204a038c023000634c456c8ac315c22ad408c82111b0e1bfc0288126801700343ec881f0046000c4ec8aeb15ae2b7c5608ab3018e032c59e8aa30dfe01149a9842b0016248448f8caf17ea23145c891dd11ea06a2005c00d13b218cc704852f14ce002c028890712de12f2022c8f9179a23f4655891f13162e4431991dd07b500ce006803313b22bac56b8adf156629f436482608067008c00192c90f3a25d44bd897312fa30bc5e688c518062d3465589231946011456c8ac315c22ad41978a7f01d23d445c880ed20ea440c1ad8463006501169648d58807301940348045012a010401c86610e4213140388023000634c456c8ac315c215349a68d8680e30034330872109c61314010802300062bac56b8adf158206a4059863f0a9a24544498333147621ac4c782fd249d00e6006806900ca011404a8041007202ac2028afd07ae08e45c44039812a01c4606800d007101c600680230006010404a806500d201c40918aeb15ae2b041d5863f0a9a1f0c4c58caf10d6384c17f8aa30b4a0d8437f80510b9a0af4981412399c225cc65580230006010404a806500d201c402281230dfe01442e68137026a1c8433180e3025904d637f813509fe192a09bc7931ec61c84221813589d21484650412d8b9a014401180030b22164c2218617030e04dc0788d31047d048e6988119986604b2065c3af067d031e39b8db51386247c89640939f9a1534058910310da224c2f14071801a102c56f4069819601c40348065012a0104382823b0046000c69889dd15262b6457082ff072e1b1431f8351169e1e7c4ba897f185e30d445688c70c92205c9638d3f0a8e15540fe88270b4e222c44c883f05a635540e291a480e30034034809515d62c2c065809300e2031a065c0692606086c1b64071801a2a44602898f12460f8c8324069808a02540118069011e01c4065828d19161c8c39286611c2213a2065c041012a0194055c00d010e32d44c588a3183e02ac56b81d7152102ae9648d72810f00345758a9315b2408453f407187ba01a61b687ef00d2011c0068065008a010423685270a461c0c3928783056218c2034c36d260601a41b687ef00ca02540208047010e01c42de4087808a1e4c5d58bbf0e420a14290863080e30f0408480870bf234840914069801a0db43f783c10fce0194022809500821dec3818069080a01c4084819e810f003453e8a6706b2032a038c7ef008e0f042dd819e80d30034381836d0fde2eac97b8087002e14b4271810e80cb011403481b706c600340228069080a196c1998ddf098a0254628839500ca2bac0d486870f8501960228ddf0156196c03286c3098a0254011800300e22b0c3ce854d26990436100814c8157011403481b7080a377c32d8095004628cc3728fa5042611ac51d913f1c220462038c04500d2101432d83331bbe01943618bc918a1019603286b680d301146ef84c50cb61c8c04a8041004601a452782e303d201c489f8c570d861b9c05580b30f3a030e4ba8c35101e1282059c00d15d62a440d48687180902ae1b68bab1a461fba034c00d0cb602540208afb19a6245c361806915d62b5c548853114f901a66ac8a9315b22a9453f8ff10d210116011874700d202ac022877512d6245c5278f7c815701a43958095008202ac0598b5101661efc4c588b5183e34cc08640b3801a2bac5488a6707362faa055c00d0046000c02080950e5601a40558115016627645758ad715222b7c56087bf073618fc2a68db51c6a262c4c2886b103a241c0de83071ea23f3407c84630d3e213a059cbf715262b645618ae10a9a1b1431f82ff058102ae006806916421cac04a80410156054c0598adf001a01a4548804115ae1cac0638d3707c629f2059c16f0046000c084858f02aa1e5c17e815902ce030c2e384b10f3a25d45e68bf50f7e2b640598aa4818704d4011800315ee11a41a884b117ee030c31f8ad882cf170c0738d5a82ab163c3cc87a510322eac12592c919c22fdc244897513da2b620a9c00d012a1cac10680411b6a247c4ba80e11b562c1c086cd8714c503860069064815702ac58540cb801a2bac548918114cd030e16090fd0a8e2ad2055c00d012a2c8403487930f2a198c33080c30e361cac0208777015618943f7852d078211b40878a470b6e032c0668141030616542ed80c70b1e12c41a891731b71032e00680e501c2176a061c10d0c4e054c3f780cd078203840cf40ab8e3a18f439580950082005c055800d15d60f749c881668157003400b871d0cc2198c39580410f7e262c60f83dd021e4e44811834b02462b5c56f911914f901a659080cb164201a43ca86630cc21c740428df680d3) (ReplayFast.packedGroup 6 0xc0a085a5078e1f7c4cb88ad02cd0cf67f1908508a23ee40c08ee2803f108c3ea839507b214d433392eb003e025408680c704e2046408382e10b2a1644842843d08a6000c851913b02c90b8659782c78cbe19740714107825a01c4006810710e909c62e68c20821b108c1ec86670b860b7c5b7858d210a10f422980e3081602346428da4811b197c85c401f8a6a007c1e083cb079204340468998821b108c1ec812d021a01dc125c87500e10436184812d10ea092c038408d86120d3c08a842307b2228c7009283011a031c086824b965e197c32e8165040f400c5da8450821b04b43208071001a21d47208997023220c43ac8443098a165438c914f1e4102361ec8c1905be046403b8071001a1b1c7fc8c5d2522117203bcb2f0eb6197c11f865d081605941ce401fa08614d2009c667030e04b403085350e621cbc3958013040e007c1e487e1133a248c0468e090a6a0f243f08997118a267c40b88311332025416380170b4a04b460c830902fe041403b834b069a41541a38135018e089c2a68e290739023629a83c90fc2265c462899f102e26744918831133238042d280ab183202347048095061201dc1a5834d026a0a0c03880790232173417083b708de1f5203cce410d8e031c7fc8219049501de4518641000228241ab825710ca209c03b833d10d501de03b871904e2209c2f2825b10d5007e1038667030e02ac00980610a6a04b4398872f0c82136c09687db132e231426680790b4a30642f085e5003e15540e1810c803f04b426685130fb64bfc4cb8533118a20c408c85e10bca1c642a1854d028209a406382df25d611841c88795035611a400f44db840e136a26fc1c3037a025a26dc0610a6a04b43988c19188a1272261c3090985081e030812d0e62081c38485350ed61da460c85e5118a247c24e44c38ab22bdc0848af1165d081e096870900c214d43b5800d0ed2004c2d287310e5e30640a0820707820f2c417849b028e22540ba81c3075205cc26185e1122a246445188171bde3552261c3091832150c2a68827165e031c0e6823f2005081e29a8c190fbe2674491849c828f0d2c1a682830269004e03085351ff6018429a83c706d604b4398872f0c82306445688c5028e004c38784c3040d004e0308535183204b43978731028e20c446286410025051e4628146840f178c1038fc489871e3c2ef837680271c642f082750aa6004a0a3c7690ed61c242f28149028e025a030c667030e1cac3f9806101562c4c23d8b2680c3199c096818700c2128c063406182ae151c3f987310e5e190460c872b0b321fa43f38a03176a005c292877f0d86130c0388b3d02321bfc09a806109820f5c2d242078b4a0c1410344d79d0e0252030c9390e624a9c48f890702ae153460c806089871fcc5a98b47176a06cc00b89ab0a4a04643bf81850dce04d2260c8c50982133c2f0442d88c610ac21644c1918a231c8de830510b9045e02381dd022d12f60ee87ee896b2b0c0918a31156912be28b854d08ce235c42880f92206178a256c4711aba24b2251c7f316a63bdc1b644a18c8e4a3c9af44918c8e1d945de40ff81fe005a062c54d12ea03143998db48913151c90987c2804b1b4401244838dce08bc35f400186020002199c4050665112e3f9844a88fb177430b44758bba18ba235c5dd0c2900762ee801c88c31774276416b8bba05aa22bc5dd0c51000e301800288a717f400144518bfe000a0b2c1650005056e0ad8002889b181c00144458c16000a21bc60f000510a62f6800282bb0574001416382c6000a212c5f10005108e3048002883f183400144118c3e000a206c4e50005102e30d800287ef139c00143ed89be000a1f0c56700050f762b0800287b3156c00142e985fe0ba209fc54d027d009e013899a800300043f243d19f6227c2057c547015d0eee32a8bd087631574471410182b20402104c6f304110ebe27b8436875b151c2114399805225221c7c1590bd50e260ac8c08870f0ff4453438582d221f21b4cc8310750d96016842886c700b44f4435da77a14d21a9c59907110cd632e9322865f0c2446d430f8dda1af217dc6ff14490a2e1b0828a80eb156403a42df8c2247420b6c30f02d90a06242828085a715dc29a40838cbe020a167c35100e10b361a88534858743bc09142bd9f6614d2158c40d09450a2e084828a81d74a2c075824a855b2ceca3a428b845e0fb43ca932302b10a263028002850b1b2c728845f12e632ac8a991150eda1dbc1ef42838dce08bc425934b18a610643ca810084fb125c22385cd1306329c596426186a2048a126c5bd0a4632f423e424b821209061b08344847f1e5432f82370cba0882119c6570cb2043a112c1c506ba18e46bd83f88443043c1a4400d801a4442109c00d0c55084600682ac841b00349c94201801a29ba0f6c00d12b9079600681e48113003404441e9801a27da002c00d0009075e0069168836300344b641a9801a0eea0d0c00d0481067e006827c830f0034806417f801a52420bcc00d1705059e006940682ab00345c44153801a289a09bc00d06d104d60068a7c825b00345724127801a1fe2091c00d15d504660068aa281db00342ec40c7801a2b02055c00d156502560068a6680e3003456f4069801a2b5a032c00d0e05011632d8b3e808300340208aeb001a2acc00585350e0a)) (q (ReplayFast.packedGroup 6 0x3260b280028167055c00e80950166180405540b3812a02cc9718246816707140918e3507360dda00ec01300d204b460c872b019202ac124815704ee007409180150e6a16940598307060a0e6c19f84c8803b0bf4123815707ae08e43cc816925de05b40f081e30faa0d241c983b7020a007211cc6530cae19649c5834306920d8457e823884ef0bf42ac85c31b4a41ec084852b06da011c17f83490b4a0b8c00a8b6b165e4bac22487568493004c03480c901560bf413b82490ab2170c08493650f3109de06480ab002601a439584968493031c06480ab0a6a1e3c0098069025a04640c180710332091e17f85a48333194c36d8a45165d060e75388748193004c1e68123049214d40c18069025a1cac0cc827705360a9c15582a10192091c60888f8862f0f746f942478f1e1cac2b884210d1a1e3c2b98071241a267c40b83171ad9032629a878f0f1a0bf409683c107920f2c82a928b02120d2c09a834904322c5c18083031bb201c400683df11f221ec2b880c9048d0f7e5e28b7f128e31f46118719080607a20ccc78f09f213ec0cc8570879f09a4975838a84ef09dc29a878f18321f7c02f899911fa4e9a13bc53518320f1c1e483cb06060c043c7878d0e7e017c4a793a7110e169c417849911f209dc26589470e310f3612485350f1e04b460c873506020c0c65a898b130a263c47e8bc512464e9c95187df214e0f243d8424984921ef43c7878d17520dde00a85a48493060c2518122830704540c180130246031c3c782fd00d21cac17f85a5049223bc377853505a20ddc1e6899911fa32bc2ce8517179614da1e6c7df0fb60f0400682e70db6426c342868886ef0c0c17f85a50dde14d4319833d818e1e3c490891d195e2f146098ecd00450b4627c84fb0c66321c409424985fe16940638f8906060c04091878f002604b460c85a704920e9c15382d10dde14d2168c265116e0b441e581bd07e90b4642480f9105e24c48554265978a304c01c42499832017c27c84270333321c319405f80be12aa0c1c0c70f7a0bfc2d283ab0066005429a40238f1e031c01185a08153060c0a0801300d2005423e85351a0200340314079801a31da031c78f12ae1f6a030c165084a195c3cc401380f21e3c03185a5002604b403085350e621cbc3208c1901520c0418187df1332265c4cf88fd195e380441888170ae60c6c18e831701ba036c1cc86a507e20fcc1ab82e502ea0d8c04a882f109e223c85080f9053a1b0c8558719018e133c26584030286137c038928f1845046e20f8072815314d4096878f18320c0418183cb079202a424c8175274e2f3448f907481531da43ed8999132e23f441893a705ca05d444785a704ee132c5b2407980c61694009812d00c214d4398872f0c8230640548071001a09242a58545018e01e41e083c907960c241328095038a06641a780db10aa265c08d8c7d07be03f2132c109251641541a4813506960864364820317c63fe203cc013049215242a5812d0c82018429a8063015201c400681870e6230649068999132e23f44518e01106201e409a86c921923fe462e862d111623a41688b650a36355a03cc0630b4a0c2400982490a8a031c030853501520034038826507c601e408c4265802604b4398872f18320992124c061015214d4096903500e1061e2a390348153018c009812d00c2061c2a386412346151c29a87310e5e190460c857310d624548de817306ae2194054419b8dca12b406d80948153151c4358915133217848de8709015205340cd87e2830f004c09680610a6a1cc439786411832061c063854510d624844cc92a320ea09243ed418780c616940c383c106770f7403b41878026018429a812d030e26643ef4199979a30d40cc418787ba1cc43978c1911fa228c0c38265812a066606d834f20c6381c01781750cee201c2ba4187926e19048658119051604d4101906882870f7419b816b07a608fc7f44063825a018400982ff00c6050a0b5c4110816005a031c5350e621cbc3208c19067a018c3b4876b02d6031c2a2886b067622bc5ec8891274e42ac0c887b30aae06641bb416b878e3f4c1324063867a14d4398872f0c8230641e3816b079a152c2a481870fc607f44cc8997114622b441890f506ee017c1ab88ed10ca018c6ab43cd8a6a19047e2416b8c8230640b5433d8a6a0f1c13a870b0a6a1cc43978641030d06161458135030a0464175c6e50959099686989f3012a0a2c09a418798323f143f18807133205d447e88a321ea19dc4704143825a1904398806100261cbc17f8c19025a14d4006816b06d651d402b8f15078e0e5c1768999132e26742a5854921a628540bc88ad124602541f18371023209cc13a910f0c5a050a0b5c54710d63f1448a83cd079e28642f0409d835a05aa009c667030e02ac030872b00260f6421187d5003e04bc17585950b220cf42298003035a060479f809d183a0992175c5350b4a0f1c0968071241a267c40b839507b2136c237858d05d6170c8b2809485d714d41e3812d00e248344cf8817018e041c08c85cd012a07146d183f518860d64175852f140e04d2097c4230faa0f64333846109b611bc2c681890a6a1694271812f02623b8c02b86e719f9138e1ca80370129136e229945b000511be7f1898729361142230c53508461f541ca83d90b2a164419e842307b2) (q (ReplayFast.packedGroup 6 0x2ac0d088f301e90cfe31e872286531c5c38a876909a10c4e0ae830b19d20592185c3f70cc21c82183d263160635f2182c6531cc90bbe5c98f5485cb1c845c783ed00e50b465098632858b18fc03842b18ca633d2153c3ed08a50a860ae8002853315343ed85a31d9a473c876830a83771be41c1805103750a4e00a8a9284ff4bac1c6427782ca1142139c6c70231093e36d865303460b2c63782b10f0509262a383c70fc6265c46283ad098109060a0839084730f7459742138ca61b6c58741e588421a320f1c1590426527a0afc5bf1b4a11a41c2407b8faa1d7c2ca405f83ca41ea00ec11916ba031a009c12d00f601c4323805f0a6a055c00e801300d2044c0a7812302be031c2a6935082bf017c29a80130226007403d872b00d2053c091801502be1bcc04280b302b2043c4ad836d20f609220afc1230b4a30144c58857073604d41a6856903ea2c243a7811902b205f404a815f026e337c4f7417d9b4a51fc83d414f8fe62c4423d8e76822704b403d80710c8e017c29a8157003a004c08981230946045e055854700e2031c0bc919b05322484469863308be11941d74113803a017c29a807b02ae02ac09680710c8e0eac244407b802601a4329872b0db6426c13c869305960414291807a820b0ae43c1824f162d034e08b84bc80f7127c67d405f81a6004c03486db0ca604b400e805f00f6169408981050a8625e40be41438512114428084d4820b044c08288f9029e26644cb886b118a1c3403486db028602aa0a7c10511f201a436d80ab0fb61c1c384886d1126050e69585e102860252089c0ab1832031c2a282d1020a23e448e8813029e044c319908f0fb6168c1f284870e0e234a082cbc510d21c1c3ed407b820a01ea0c3cbc71be635742d88f0e829f306451480c6820b004c03482e701a7017c05587d9003a004c034812d0e5601c40828187029e02fc0f1812701a6082e17b820a81a702ac3ec800d025a01c405f8069030e078c09182410de6049c3c082f9052608e41ca80d307820c2494582499c720252120c0690de602ca11cc3ab01a60f04713420b8de61e020f1c3dd03c21bcc05981bd02d60bdc0e981e3086e107c3e68073041e09fc16241e38faa000c97584fd0f05074e21481650faa195c5b692ea837b1bcc05981b102ba059432b840f0d260824285845283631bcc2288289086e107c20784eb00e6148417c8312829f1694009801d00be04140c3823b025a01c4323800d0fb202ac60c8e7f078e26644cb899f214a21ac456881703621ef41cb854b06e20dcc13982a104ea201c3168895129e218c179873f07ea016c0de814e830f04b4038818701550416038805f015604b400e801300d201ec2d280bf030e0f741848b2f03a6195c1198165020a1144205816b02fe4cf2082c061020a3dda030c3dd06122cbc0e9806101de0e740b59259051211b452541e1a5ce1f44082c41f25d502fea2280c6816719645bc40858cae1104349405f802604b400e808500be02cc038800d10ea26744918997115a26647008caf0c8e025409180690e5602fc2d28309092e046408287d525d611240dc80c70306117c01f8543184604d40928219048106e62ac9070820b0464211816d1c2605a406385c3165e04249b240bf824601a439583c7017e2cc41cb807b06e2083c13482c50de6106a05fc3c7024601a460c872b0faa0e541b8849704e60a8408c8a230a661272059c0850246004c03486530e561b6c3498441169502a608c8c19018e462c82d885c80bf07140428123025a0074009806918320d3c05985a5020a3a8c0548f79078202fc18481991332265c038800d114620c432381b91a96017a0dcc4ef079e427a054c085024602cc2d2812d002601a40e28c190e56078401884f901522cc42a192ff001a194c36d87eb1cf1041605985a5002601a445b8bc5017f04b40cc824a816704b400e9165078e0e5c45c88b7115a2f148d44085825a1ccc39a801300d215b400e8c190e5638e41d58cb5131626144518bc5010a04d4379887500e2194c680909b04121a4c0fa820b02de110419480a5108e095a042ccb5130a2f141a6856903ea21d484d807080630e541d587d502450076096878f003a02540e280b30a6a041404280570b4a02a41818301026a004c0348c19017e00c40cc8071037207861d383a900bd06e61ac81c5118206e41e48c8f178a2dfc1f286cf08ba31ea018c359038a30641d582ef196a00c44c5898513220f2c42b8bc5102e30dc1f283f90c3a155a05fc0570b4a02540e285350332003497f40a98e5613bc27c84f50e66048c97587d5084618dc8b585e0810b007404a81e1010a4bcc0554085802601a40f0824701661ef4093823b0a6a007404a81c50f1e0bf4096872b07560c04181834f03c6082c1078085077e01cc680807111820f041c680bf01520182042c1690e661cd404a81c5183205bc50e82e50b4e22741fd8d5501ca021445d80cd195e03c408785a1018d078e379812d0e9e426c34a875500e219643c088c105f20bdc1e08073010a400a0f0c0b3003a004c034872b024604141238535012a071437981e11612376434a8755023201c497587d508462c941d980c704664d920f0c095069e1bcc096820b041e05a459887d525d61124680843300e24c7444f4105803a1e3c082411b886e046a082c4d70155) (ReplayFast.packedGroup 6 0x45f43ed87df284e168c3b4948d289a1b443a683f480cf0d84141401d8032108c033801d0a6a27841668be7152a2ba456d8aa7158a33841cb86410da219bc4ba897d22420b046178c35115a28dc49184210aa234fc33c81fd0e5e41d41744067884600643a187d51dfa06241dc82b5093e16542c684db01da0fdc071866313a50076211801907f603b400e8119018e01a42d28397078e369c0838997025e22b44f1816701ce0504214401d8032108c1fd80ed06a21e844ba8973185e2f1400e8595084242142128453035a12cca3a87df0a56212ca26805709c23b4c01e867c803b0d4421183fb0b12039c4f19475058e3b6433540198032108c598801d00ce14d45538ac519c225cc6558e1315c6196c5c740679662108c00f8119018e15341848b391ec2008e03883c11965007e59883b506a22ee43ef83c10dc1007600c8b310536108c00e853513c20b345748adb154e2b1467086410da215340d7897512fa0c0418188c5124632342f0863502e2132200ec01902da18443098423003e0464063806903ae15340838309165e19747fb80a5003a164c0768115271603340a085e3122a2314657886b123e265c22d80e9004500761708095003a07145c2401f8032108c59883b5053615b41a887a1177225d44be87db0fbe30d446289230782007c08a8309071a05042f185e50f1e15542a685530a3a2e9c54c8abb0146416c0008696803f0d445dc87df07821e844be892312ea2314406854d0bc60504630401da29e262431d4019803e1d0c3ea839525d60edc05e8019023214d406380690a9a03fc06785950842421445f80711c2632cc31f8cb100ce007448383cb079207645d8831d100903fe063854d02320c2459c80711c2632cc31f8cb100ce007448383cb079207645d88c35069a37ba00cc0bd08ae0d443d08973195600645538ac51c260a54571401986a21e844b98bc50fbe0f046648125035600642c8859501da42142828871117e0a341c0847f019a14b407f40199992038c00c41258cc21374390401981da00648a78989237616340da90850a0a21c445f828d04b902f61f683130005007e09281190a6a031c0348107003e115c1848b2f0cba197c05e85910b2a03b48428ff7148e4e2c28287d5019a0dec0a240bd965e197c32e830905c2303c07280bd012a278c018904307820d2411b9002803f049403484c113c6007a092c3510f4225d44b9897d185e32ac491812513c22ba456d8aa7158a1904368874d0262416c7e6854d035e462c05891db077904c60928ae906a21e844ba8c2f15b62a9c368874d158a27844be892312e632ac61a856d09822dd41ca92eb09de04c4067859101da0454000918b20ea444c4fe413195b60c946f7878f150202ec68f8ae2824b0d443d0897f102e25f4491897319562f144ba8c2f0f7a04c422b87db0fbe0f0409285910b2a03b42109085022a0adc3ea839525d613bc21e8505028a0f5c9c082631b360a14140867d0cf20aac18e83b3035e21d455e414586122cbc32f8b3727160d2411b86b502890ade5238b2e824b0d443d08973178a1f6c3de80cf056e04540738b75072a4bac277812508420b841318284856f033c1a887a112e62f1409887df07821f6c4bf881712fa248c6558975118a30d461790e10f7a03b48a7858d08420c241c68393072a4bac1db87cb09de141404f91bb2006023c16e93f10f06067436183d7270219f433c820507660c94384878f0bc104c626089e316ea4bac09885910b2a03b4842842525d21414229837b06fe05948518bb522760adc63780650f050ade1b0851e826313045ba92eb09de0e543de80cf099604540988421210a10942298163176a005c28982e1050b0adc9c083510f4225fc40b897d124625cc6558bc512f62d344ba8c35185e4e8433e85a30cf20aac1d9832510ea1e3c1818abd1d9a1342098c4cb024b04541a887a112e61634092813105c230441e0834704320adc3d0897d124625cc6558bc512f62d344ba8c2f19464e8451a87110b46098c9518d9b050a155c8908add06061de2268c25f0b41132e076914f084a1632260c15d084a16542c680e701d912f629a80c70b4a075c17f8538831306240c08595210a000a255c7d5076e4bac8a785892376157c28884d9002e0f540da437986f22ba224fd0851fee1c9a237c3d9217e114a234c4690b22397c0b44469a29e11a40c483b5013e07ba234cb71139e01b40f74461a29e109222ec3d903120604214c4250b290fee1ec83fb0b21109e5e08680884b000c7f1845087f70f6426d846f0b190fd682d83df89be18d21ebca9d1576384c56943cf95b6269457143cd8432054c3638c0086f30b3456d86410a6a150c3cf8975118e0c0c617874d12fa248c4b98cab10622fd43828169039a06fc4f083bf06f22a046c682030e5e19f478683bda0ea27f21bccbe706062b6c3208535037e0f642b689e106f207d433d867d0e5e02ec5718f0d1c2623721bcc169044e2b6c3a683d90a6a06fc3cb879303e609a41de8379069203c47e643bf92362c3457743bd8c820f640b481cd13c205b43ea872b0e2e13240b789e287672a844ea850281b31a4c34c86c303ea03621cec073166216440c487d484930f1c3f18249132e09bc4188ccc87371b6c662438591b20e321b9c43907790db6206845286b3004c096811900d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4da00fc3511772000400f82df25d616fc3ef83c100da1b84032846880db0b7c97585bf06122cbc1c581f103de01b40468665179e0ec2046c10b1745007e04683510002121422b87a112e62f143ef87db01de007c03284690e861f5497583b701ff110c29f81cb09561652077c2db0f4225f44918973178a25d461a80ef138a2afc55d8eb925461da455e855709362cbc32e865f014a03043c7882703fa18d41f38322818323148ed80c10bc103be16d8cab178a23142a68f511d7e304c24d88d50142473c34e86a326ee21e48ed85fa8143100c2f0409f8c7e17ea046c00108460064032808d0b7e46242308590811b00041a887a112e62f141848dd3008901962e682710b224bac0738b74808b0064211804525d60edc22182710b2a453c04f8206808b108c5ba815d0719008e03e90148033108c3a187d5017a4baa000c00107b2006405085590a86008c08c80c70b4a0f1c02b8cb300e21b9c591402387b205a41a881bf0f4225cc5e28cab0fbe3d44a46845508be44eca254019800205a43c980190a6a2b6c55386d106f2007614786c0803300040b480210ab2150c00c8119018e00741a5834d026a147c0808022803b006403480010ab2031c08c816902da0f642a190e1003a26646578f511a3e115489d8070803b156406383d902d21e4c3ed87df1cbe0f04009800d148a3c3c0d186c30eea03c409a80311f9a080c2eb8906803300040b483d906a21e844b98bc50fbe0f040df8cab1f9a03c47a8845512fa248c0b6879728120d2489d90e103d6089c3e5806518de0b42000c019011a000429a82cd17ce2a5456d806b12ea25f461a89231a7e062c07f91308003023400c801d008a046403485a500020d2c1a6834f026a025414585c315ee042483c807108aa14ac23a8da70d8e18fc0d9899915ea0d1a000c11900021692047c28b012900061e382ff0ada3f549c38da700ae02544cc899d133e170c57b828b11463804491881708aa01c4151905b18761b1c31f9177000204ea022c08d06a201147e48a82808b0064046801d06a21e844ba897312fa30bc5e289231b4e416c4dc8a8b0da203b4547808f14ae170c57b90790a56011423a808b22c626b43cc408f8f4225cc5e28da7137225f4491905b12fe205c4ba8c35011e0c0c0c584a481db168c3ed874d0ed20f7a00ec08d003203fc00e8095270e169200ec351003202343d0897f102e25f44918973178a108c00e80ed01fe369c0778a5681ff108c5b781b9210a136a077d163084607143a1830b0faa0564087839516720fcc11283c11a9e0192076c35102d6108c1fd85ab0b521e844b98bc528ea1f7c1e0819c811b023429a801901331ef404b4091965e197c076408d80320234048806901322cbc14a866102f9026608c8599012a0d3c0e28b2f052a010c31e86610cc601c405286c722ee324418481c50e861f4c2d187df2546126c1e0884d0dd60d241a180fd25d61f3409b825504a61e0c29785050c72165449080cf082902460468743003216641a880910b86026436184b1052e25e44b140998fa61e7c4b98bc5080a1f7c28a83c10f9a1b82048c351011a1d0c00c87a112e625f45e289230fbe0f0437592eb024a06ac0218349068604dc12a825305a1023e0e086d1038a443c01c80a302ea0b541028ea31b1502360468019011e02642e18b2f20f62bdc084852b083211d4048817f166d0266046808f003202540e28c91165e0c24096887500e2197432f80ed021e4ca423a87df078203ba047c3511772006404785c30fbe0f04597907b15ee130c9b1408f86a2023400c87a112e62f143ef83c1165e0264047914f035a11d4289810d01fe08c2086cdab14b103fe1a887a112fa26c44b98bc50b46248c368905b021a2cbc18483510f4225cc5e287df0782164407f85ab06860d241178136811f0c241c981f12652400c04784748133006404683510f4225cc5e287db0fbe0f04597830912fa26c42d189230eb6098c6cd93770da2416c04c80ff021b2cc431a829b09bd03fe1a887a112e62f143ed93770c7a1f7c1e0897f102e25f44918975118a30bc3de85950842104c4b886790cca08141d9870903e237f42f240998612453c04c839303e2400a077c343090604da076cb2f0eb619741e983d5021e4c542de40c1899e1a5a04cc309229e023c1e980ef047e2cfc1db91bb0b79023600c87bd011a14d404bcdab0131023600c8423003a05ac060808d00d2025c4ce892301c2108c5b780e716ea043497540cd8926123c7c540978fb61f7c04b800c8183108c14692b30e860fb4976408d8032108c00e840b011a16442ca85ab210a0a844f192e90181023600c8423019a170c0dc80e716ea4bac21e80e3011a05f2066c423003a0d443d08973178a1f7c1e0816b0816453c21280030b1a16ac1848b2f00ee4cec048841d03c5025e1e0823f165d0076237845108a6170c8a7908503d9006600c801d012e028629a82cd17ce2a5456d8ce1072e25d40c580a0812f007400c80cd0e86025c06385a505fe0e5c1e38da71742265c73e833e812f03343a1801d00320d443d0897512e625f461a8bc51956248c8be87db0fbe5234a2682db20b603b40c58323064e0e540bd87d51662429c0cb829b012d03b617e878f0bde0bfc59c9452819b007400c84bd06a21e844ba897312fa30bc61a8bc51246) (ReplayFast.packedGroup 6 0x60008157003a007c60c80690b4a0bfc01880710c7e1fcc00584a31626004c09680c708f6153459388c710d6219c4f18907123e22bc4a58b4102de3d445c88065009a1d9c350855723c61d3433a819080cb05249d840318002007c018800b03ad00c601888b90002007c00e85a5072e01a43f9800b0fd22d4c5898a0300260f0423d8f79164e025447d8b6f0966112c2928135038e482408c40318002007c00e85a500d230d44f9844b0269007e000800b0002007c00e835102ae15b42518030803f007c1a8801d0002002c9c087a112ea30d48be8065072e2e1c17f81570ada30d4463850d1a7e0c942aa855303fa209c34f884500861e8444c839712fe205c6aa4065a702055c54686c50f3e25d403288c70a9a128c5434065951e1b143cf8975185e1d344bf881712fa248c4b98cab12f62d3446281570f1e0c0418187f309462c4c54383951ea23f3483a84a10992179c2fd405383fa209c34f8899108a3554021c1c30159007e000800b003e034c000401f803a0d4400081570ada1e844b98cab0062007c010865f268a06fc32f81571ea211546d740318f4225d461a917d12fa248c4b98cab15762a2c56a90750a9a0bfc69f8397177628dc19281d52226169c41f826a803f05a41a887a112ea30d400e800102ae1fcc5a9844b0fd2011c29585250672071c3cc83a5007a1974052801f17a62a1a00fc3510f4225d461a917d12fa248c4b98cab185e15348ed88c705fe2a0c54790752316416c3a689fc803b4b8c000c001003a007c29a82cd17ce2a5456d806b12ea30d469f803103160f62018cbe7059a2a541cb806b12ea30d419280cf0a6a34fc4be89230316108c7ca8590803f00740008485003e0f642ac8169006201a42d284bd018e0f1c17f8057174218fc03886ed0451007e00e8001003e01a42d283c700861f7c4cc899f1146205c4f99165026a0f8c04a4043803e00742d28397078e0bfc0348001018e015c6d39043132e025445681670282010c25e8ba10c7e01c41868b388087173421183fb0006114420684b30976069c579401f8002007400f804306a215b40298999132e267c4518c1f115a205c8be879f1a66019417f83c7072e34fc8a38b67064a0dc40e8814b0592469441f88870b4e41dc14f40659516295c8e986c514da040c54640538002007400f804306a21f7c6d3944d00a651d454686c522c61e7c4ba8c2f1b56295c1f1815f163a3b4c41040539746397423890cb2642044489d8d3908ea043c0298f808087010c000801f0b7e108c2c8801d00ca26644518c1f06a21e7c06780010846462421c801d1a6639ec5458a5723a61b140718a6d01062a32032c16b0846462421c85bf0b220fec3ef83c116c20e8c03291630b664cec0f140438002007c21185bf0b22114483c914e803f0d4400e8001090a1e844ba8973186a2f14655801f0fbe1f6c8be944d05b623146d392a3150e3d442a691db0142027c14c401f86a21e844ba8c35003a25cc5e2842322fa0004655897d1246010c4bd8b4d0fbe5134032944b0d8a18fc3a1830b0fbe168c6d383cb150e526400f849b022a173442691150b2217ec0e680e280cb2ce40ac83f706e5010e21183fb0b9a007e6d38e30803b0004242856d003e0f642ac8169003a14d45628ce112ea25cc4be8cab1246010c57487430809007600f81690f2600740008485003e00c40348c1907b205a40e687970a861e4c2b68013025a075c0328071001a21d481a8999132e0c0c49b88311c361c54389813504d2133c11381f30b4e07d4464880080cb000400f81690f2608d457d403187b205a40e6854306a206fc3d0897512e623145e28cab1826168c3ed8ecd1ea23f342ab849b0142220434b88d50162119c35188c6803f1ef400f8535012e007c1668adb00d625f44918973195625d400084850ada2b14018854d1ea2010c5748309052a2b8c5c884630c7e0b34035897d124625d446289730a6a278424291db10d2030418180650d2e29ac47881c528824932021c5351ea215344628adb13c219048ed88c70606010c5718b9108c61a5c2d388f1119218cc21a85370e5e0f3a021c9e10d3a2282018c42300ca44c200fc00100620b7c2df92eb003e1d0c1ce8287065e010c62740458fbe0f04375401f800200c416f92eb0b7e007c0348013025a075c0228999132e24dc4188309165e4c84038800d1c361c5409a826907c60e44197914f08da16442c98b8b02da22f2022c87500e24c845974031803e01a460c8001018e011400c84570a9a1d0c0468999132e267c65791e1118a205c184829500e218fc06080650062025417a8f791ea20f242fd40c18fa62cc43e685e3050e0902046c7d30e861f7c72f83c106121bac7b092eb076e1f3435480ff03dd011600f80c700d2000409681d7008a26644cb88c5011a15348f0886b060603041e483cb0bc2133c26681e8818301144cc812d018e02342a6886b060647844cf8817132e20c449b801318320dac242856d0182003438a8713099e18b42d3888b11920a745d2867f06320c541f840c1808a2664063808d0a9a47844cb88c5195e121434e854d183222847a8408d933a248c211806501c1011609680c71832168c3ef87db25460f0400687690aae126c1848b2f0cba197c4268045014a1534060890700db3d447e6845501e203e44258343022a)) (q (ReplayFast.packedGroup 6 0x1f6c2d192a3145a008a033c975179a330c4be892320ea25cc5e28da7195630bc32087df0fb6168c95183c10ed220bc1af884f06a2019c07082fd0612491c54340678c820454071806b0da6019c53940e3a156491c05880f881c325cc65580d91cea297206cd0ab22ce03c422a8343109604da04fc8c71fc202c404f825f1a520714064c3e50c7102de0008ab1155a02dc0648999183e34cc94b8a5b051629c2064c3dd0002369c3ef8a8501830f0403b40b799c200045548aad12ea25cc4be8c2f178a32ac4918da70fb6168c95187df150a1da4417835f078223bc42780b706121b44369949514e213bc11792eb070902de3b489c10d3a1d3431990af222a11544258a7128ce1c049bd805b090e0e1a044c09101120a2c86580448113022407889a680d735bc03540ad883e0a9a054c0ab018e1514743813f097210c401d402da1e64e9a015c7490e461c844ca9405228500a601680290056487a052d1bd08b2028a050d2e703c210dc5fe409f8e6209940ba409d840a268204cc12d0c8e004c60c8248812f30bc5e688c7296219fa042c2ff072e46e469f408386060d8ca58867c80f70d6c05b406b8e9a05d2023c547274d01161288a8e807f1b9c0d24037985e2f3446394b116f900762a38fe080330f8413b4007968e0c3c023853d038d0006000814f00020064003874918c9001e003812d000e000400c838300e214d43a98497012a071464888748033001c29a8001006e1d2432a80190b4a0bfc1cb83c71b4e265c45693748033000401b86550106001c29a80370032000400e80710caa1d2408c80c708be384c10e8caf07822664022401987b2006201bc0070a6a004c096803f0b4a0bfc1e3803700e2003473f864705da3a744cc886b028213142a185df0846000a01bc007007e169429a80010ca600dc035834d05ce04d2035c6530ea634046ec86db03ea33d42a08043878e0e5c17f89bb25c900de0038535007e16941e3839705fe04b400087df006e26644cb899d012a32bc456892302ce0dc40a0826f04ea02a421183d9084a16540738860807f001c29a812d002604640008753003a01c40068647007e21d44cc89971c0220c438984c50086156400380710c8e000409a86cf0d4e11541848da514a62d5409b84be8087001c29a8001003a0034096807102321d4c43a899d124600fc379808502fa038201fc12d0c8e004c0638875030626644cb85430a9a38044188423193a00fc38986c3026a131404280b30191007e17f839f02ee0c92003c0070002007c5888e770ea62cc415f8b08803f001c000801f00861fcc5888e77189a2cc4308868e803f001c00f806b02ae0d4400087f3162239dc3a98b531662184c20d82bf05761d3c04e85f709661b0c379807b0af215fc2c0407b82b2457c0f1946a80d70004329800700861fcc680839a80871d4c000401fa5c6001e000875300d6007c2238e85092e2c243c9807b000e015c7e3401f80d600043a9801f06a215b404b809913c22a9c54a935717ce2b8c365839704761bcc0598e51169e0214052897512f625fc61a88ad0c922d3440b8d3f00ca07d407b8ae912ce1284248849b00fa210c316889d008607ec8fa409986a22edc0008bc51956369ca3a8a8d1506195470982ad150e292c6d28fc6812f01ac0008753003e0d44333842307b21f541ca8efd0f4225d44bd897f012e30d44568b4d102e2a9c54a935717ce2b8c3658d3f187608ec379866b03ea03dc22e842515d201cc0a084a109220a6c1ba849b03a249fa04bc01f00d6108c00087530faa0e5404b8efd0f9e25cc5e28099082205ac20594751a8a15049e086550e460c2c0e482e30f061bcc0aa409987b2114422981810af9025e1a887a112ea25ec4b9897f186a2d345e28cab102e1a946d38a8d15062a1c69d86cb1e12117c68f918d23161e2c2a8876d0d56097c948836880d700043a9801f06a2158c03584471d0a1bc424b8b090f261e5432b86590f4225d461a84331662001c3e682b3026e1a241c8923f28f60d12035c00106a2007c0358097013200041a887a112e62f143a987df013e0f0432a8045808a397c3918b8f25d60edc1be80ac813f027c035800106a2007c04b85590b321f7c95187db0b4631f443a83c11b36126c1848b2f1ca221348af863d0cae08cc4be80a502fa30ac49180fd0e96299408f8639091604a204fc06b00020d4400f80970ab21d4c54f87a112e625f44bf8bc51246205c3ef92a30fb6168c82d83c106122cbc64c86570466408c131817d069204dc5318255038208941d38d52812f1d4c3d0897512e630d45e28cab012e027c05086550ea61f7c0228e5f07820e541da92eb076e12dc056ccff1ece1bcc344409f812e1e844b98cab178a158c57189d1153e2af495187db008a397c2a690ed2316168c97587cd02d2126c224808d0cd5025e3d0897319562f1404b809f10ea02865538e131589027e55f8e131541025e3d0897d124625cc6558bc512ea30d457189d115ba2a7c55e92a30fb61da482d90752316168c6a9849b05360e9c59887d525d611240468323224207d4977408d86021b7a041c559165d01ae0008753003e0d4421183d90faa0e5497584490b2a033c6cf80d903ea195c32c87550de6078a00fc00107061d4c680801f1bb100c65f08d3e803f1b6c32986b90d6e3f7c082401d8332) (ReplayFast.packedGroup 6 0x19e000806312a23862031c309001e1d4c00086db0ca61a341a887a112e62f143ef83c11fd2093a030c06115d2018ca1b942703262a3a031c00f00c6025c00c406386d601840008ab115d227540078abf00ee2b741a887a114623e244ba897312fa1194231845f186a2f144918aa11a7603a40338557093629ec444808d1a2209ec78c87b880c3023c030864700c6003c0538ae3151a512c0c99474814f1e2c050c7530d1a10841a889da811f018431e823900c2191c007807715c60184323800f00ee274455e864d0c9e1e3403183510f4246d47c4897512e630d45e28a2d2546168c1b487b904be0e9c90a406180c6003c04780a1012e006454a835117ce4d5c03087a1072e1bcc0b589751bae0bdc1158c3514d634fc1b08f2a8143023c0318ac50142023c03180a715c62b144f0800f06a21e844ba897b12e625f45e68c35169a32ac491802d063e28c478d8463154e019c54086cd254e03a42ab849b011a34440c886751435019e37887530166019c1f0932903a612cc29e85290f06000c17c811a814f2b14007807701432f9c1a89246811f003c047809706a21e844b98bc5003251d2030c3dd001e1d4c37980610f2a0564349843f081e082421b845280c30f74007875303621bcc04b801922be1e6432b8233049a056c3c182f91dc601cc20f87d480330f748af8309165e195c119816500c200640b583d32679018605087cd00c1025e1ee831704260564208811117f5023e031800f0002023c1a887a112ea2f34661897319562f142d188750fb64a8c55e82910ed2491c51880b104be155c18080db0fb9023e00083510f4225cc5e280771b4e2c7c00240778ca61b6c5978f7507c1019e3a981bd0de602cc1f0406380022adc0078063155e0d4498f87a080c700046ec86db0ca607d41a887a112ea25cc61a8cab1a7e2a141848b2f062e150c1f08aa91d223572007c067000202ac0078535025a01a40eb811300ee151c0968c1900e2003443a90351a1a018c4cc8997133a02bc05a88fd1062248c7f085710b063334074863308560f6c0ed826d03d101de00080ab00d2151c29a8c190d3a3a1c04a8185018e04fc8b3809300ee26644cb88fd23c2231477688a080ef4a8c3ed85a30ed202a2007c0670a6a003c0388069025a000408980ab00ee1e3c2a580bf011e025443a8999133a24dc4918e1b20ea04d448783e304e5023e60c81c5069e036c43a8c431332265c49b88fd10ae228c2fa8121019a013a03bc0670a6a003c006807100d2075c0968001022602ac03b83dd011e025404b840b10ea40d44cc82fd126e03ac70d8134812f042483c85bd0b8e11547c88118811f306406d88751332265c47e88571146025c2fa8431009d01de60c80c7017e24bc43a8cb1016226644cb88fd195e20c47f09167199a1c4c23181db0429003e03380010156003c2a18545018e023c2d28091081605fc03b408f8a6a0f1c02b90d3011d003e03381d7025a00040898535001e0f7405389971b4e1f7c06085a4814f01a40558c2f179a30d446391db012e02e49d3830303420d8c04a819b069e3d62007c69d0a6a01a400080ab018e003c48389971d9a42ac8b387db1b4e1f7c2d184550ed216941e0835f028e212c18480d9109e04d408a80f90972029c5eb400f818e3e2460c8c2f179a30d441888c723b6025c7f08303085610c42b78363011a003c36b85a70d2e19ec474894510ee1b64194834d05e209b42f9822301b6499419e82451216304c43d40b9a1960a2c08c80f50269019e0338adb01c20d746c380b881c300040338ab715b62ba44f08975179a30d41a8802d00d60af436280b981762b8a052c97d185625d461a8bcd01b60094027406b985e01ac3a68bcd0c8231a440388c706060d8c2ba831d26f5027e2f0863307fe133424683ae80cf019c67040898a8e1f6c3ef92a31b4e1da41f480a30c6a306c490891f11fa01b6462857302c246f2033c06712e62f143ed8975118a2f3400092a31b4e01b45568ad50a8e1da4052857280db25cc5e28067254600040368ab10a8e20a4415406d92e62f143ed8975118a14243b488ef00da0eb44be892312ea2f34776949480db25cc5e292a30b461f6c3b4835f109e21d43208da70fbe0f044be8923195625d4617800113822abc542830900da31fc0e28a5b05160bac54b803d20b603b2036caa90a9a4a54036406799c2019c4b98bc5163203842cc8973178a019c0009381011251d404f8add1a761b144ea897d124641d46d3897f12ea4a8c63e835f09360d44432884f1cea31a40a880fb0f7202e4102862d085625c2070c973178a019c0009381011251d404f8add1a7625f44918cab12ea2f3455f912b0a8a0c7c78d8fe1016f4a8c46383e5016218e40e2825e813f25f44919075061225cc5e28975185e21d43ef87db254627441e0882f013e01ac73a92c92516298a04fcbc50fb61da443a89d12546168c83a8cab179a30bc55e82910a8a027a044cab1155a2abc4bb887480cf338405b806715aa00044b98bc51b4e1f7c3ed85a325462a2c1e0876906760d444b98bc51b4e2a2c184897d124641d46558975186a273455d80e11bd642ac08a845504be212c0048c3914ee07fc3dc406799c202dc4b9897d178a30ac6d3806707ba00043ef83c1011205ac11b823f066a319c5bb406792e61a740338abf178a))) (q (q (ReplayFast.packedGroup 6 0x58c00b4001800e001473b8b11031a055c000846b0dde3bf2003c007000202ac00281570056247c0748907001604b40898069001e01c431f85471832128c06386ef245e2e440498fcd0b4a097c17f8397003a0b6c240402b800e0014005812d001e01c40ab80010dde091c108400f800a055c00380010156151c03487f300162d1c5018e87012a003c48f86330a5e034c22580c7026a071c1ac400f82ae151c5e688c51dda15cc8de8119019e050494287930f2a197c32e83ee800f00140ab8351000e1e844ba8bcd001e2e342a3897d124625cc0158ad301d2002c56a9381177602244b3402b801e0d4400387a112e632ac4ba8005179a055c0238b8d0a8e002c2518e590dde231c17f83030bde2a34776842d0239003e00080050fb2003c251881e801f001c0008a0506a21e844b980050dde2eec542400786a200140ab80010d3a00ec01580070f4210244ba897312fa036c5e688c51956248c53080e9001e2aec1458b94800f00ac002835102ae1fcc005844b1c9e001c01e87a312ea2f345c68047007a1e8c4ba8c35008a01ac024402b8002001401d802b155900ee3ec80d3103d00ae00083510f4225cc00287f30016393c55881df1509007617f8547183205e443488af129623e403280470099003e2b885731ea23f3431984171e1a2f2c25740058002003c002802b015614d400e80690086369c01d85a4808719542a387431332265c47e88c50ae2178421084c50d261bcc157403b8caa1d0c3ef83c100c6020200ec5470a6a30643828043003a169402b8da705fe24944cb82c5118d00761b58309003a265c4ce803b00cd00761b585472546168c3ef80671172247c85386350c6600e41f583e500ba007447c812b07d211da033cbcd21e2019a021c5471dda23e447f8bcd178a2d0448f92a30b46429c31a905b1056137c31f86c7040a2df2015c351000a003c3a180010f4225d45e68043156e151c2b8842100da195434986f1005501b61a887a112ea2f3455b85470ae2102406a897d124603a44f08c3515b6250469f8067979a151c2b8842b23b62834036404380020d443d08973178a001400787430e0a010c32a87df0782018c040806100cd0206184833304fd018e32a81331ece00ae379802a80870d443d08973178a1f6c2d187df12fa248c4ba88c5186a1c149518da700862ab48538dab0c6a028c01181c307ce306c42086c50c7e018c3c790590649018e2f1825b058101862a3897512e625f40cb8bcd118a2f144158923078a15c42f085a318fa0ffc26940438a8e25cc0cb8bc5011e20aa002c00f0002018c030804300ae00142d240438102025c32a87430de602cc76780f70d260f840998721041e10ec104840d086e056c3ea80430d6601de1c484b2800b0004007806300c20d4404080970f4225f4491897319562f144ba8c35179a2a5403b80e9151a34ec002409787ba3262040c74306160562002ca85005a2a344dc93a9150e00147c683c5063e118c37885570936023407b819103ea4892031c00f0e0a00043de8081183214d4055806900c216941e382ff21a60254031834d026a249403887df0c7e26644ce8179126e248c1f18119033e416c36390750cfa027433c406380c216941cb82ff0a6a0f1c382806300e21f7c31f8999132e267c47e88a310d622b440b802d05460c8c2a585ac80c7018403185a48103003c030870500021ef404089e1156e2b6c54a82d300c61e74571897512f630bc5e68c3511be0d449ab8be70a1a418c1cb8325065a035448789a11fc2207c02583e3154d02060078061000248c41e3944d07920f2c4dc8a8506a21e8403b8975151a2f3461a8019805a18fc36287a112e62f144ba8c2f18fa31a400c849b0f720234102859e80ef01843a180630616056459c83dd07c2001422a913a80c7249402b40618e860c4c030841f07da02f45d983e080c3157c18492eb139e0e341c883e107aa0a1c00b8073081a10dc1504043815a114421b8072803318fc36287a112e62f144ba8c7d18d20b044048556801f01840968001015614d460c80190a8e003c038800d10ea026481a8997013e267201dc92301d1003e0308001015600642a38535001e1d4c7438095025a376436d868d03ea10842b888f9179a230c48f85e10c661334297803b018e0ac41458135069a010c2d2830902fe061a00cc061025a14d400080ab1832003c33380190b4a0f1c17f839721a60254031807100ae483405f8999132e26741f188a3214a22b4491811906e241d482d82750101018e29a8097018e015c0fc89608033018409685350002044c055800f0cce01dc038800d0032191c06388750a8a26644cb8183196223f4418871316e6204a030c061001e1d4c000806301422adc5748ce10a8e25d45e6857108421a345718be712cd02860318061001e1d4c000806719c2151c4ba8973179a2f142b881e528e9019e7e58a8480c73384031806715c601840008ab70a8e2ba44f0836b12ea25f44b3809f924603a4044c8c50a8e178403684cf011a218a033c0610002018c55b85470142003a031c36b00c2003c333806700c6022456e8de7011f1f7c3b192a3183601b448f89750c6a0fa43d0406d8a8e2f3403640898a8e02244cc8997133a23f460f88c5124615c404f879c81131f6c2d18769254602242ab87a10812306c4ba816114a1) (ReplayFast.packedGroup 6 0x1b143cf8973178a25ec5a682d718fa32ac4ba8c35185e013c9518557005e0024561803b10ea153c2a880310d2d00be362879f12e62f144bd8b4d05ae31f49518499112a155c47b849b12fe205c4ba8c35185e016402d83a9038635541018e1b22460c8c39e808d07fa31ea004c6c50f3e25cc5e2897b169a0b5c63e92a30aae21044bf881712ea30d4617856d00120e9c10292c71eb2175c18190091d450026362879f12e62f144bd8b4d05ae31f49518557108225d461a856d0322510402a800901be00ba02ac00114d21b143cf8973178a25ec5a682d70c7e31f42ab8841093625f44ba856d00aa1e3c82c835522da04ea02ac191185e231c181808d07a20d946d284f508aa20f2011c001287a4834011404f8d8a3a7a026c44d0e8a02f2025c16b081a0a22022c001149a2b8201dc63f118e476c181800115de2774561823d1d9a202a01bc7390f820aa433d4031800218fc36289dd060207f4017850d06462dec33e817b0a3100b64138898802300040088e5515b1007e000803080233954000801102ae00640058495005a007c3688aa50eba2b0c2a687a1006325cc5dd8292803f0004018800b15ce1e7c4ba897312fe30bc61a88170cf219ec3a681fd0526000411d89dd02ae2eec2a68827158622643ae8aa5085e0e5c12b801f1aa900c6000800b006e19cc0188292806f0004005829300021e7c4b98157177615340698ac2805b0044000800b002a000453f80c323a5008e0008a93287a0212008c00100462bbc56d8011154e1a444ba8c2f17ea30d47aa802d124a0efa016c00115de2b6c8ee86d113c22a0410192630642095c0468dac802300040118aef090a004449280448023000401189e115b62bbc00c856d15020af410191d312ea30bc5fa91dd1eaa498c12b88cd00223c4a011cd31004500a601d877e8047008c014802d005500ce8999002805b0004670897312fa0c245e289230fbe0f04788836101e500ae0008a93287a090a011c00100462b641d587c700022b64008c1270021008e0008127004636dc008c72b0022196c391872103ce1b947f78bf10349008e000802900ae00641ec82c314fe52cc549879f12ea30bc61a802300560c4484c878d092a10841938037005900ae00082c30f3e25fc40b897b1806015c54980190e5600cc016802b15cd00b632d81b705ca1114003402b80022774015402380020b0c3cf8973178a4a8c34e8ac30fb6168c01183110f16190401640238002015c54982c30f3e25cc4be8923178a168c3ed92a312fe205c4bd8c0313ba1a74019802b214e008a015c79f12e62f142d1897d124600ac24e403d966e4c5201bc0cf164211142ca402d9826008a014c02901761e840168029006e25d201dcfef0e4100de5fa818e805b00a43d0800112e62f140168ac300021b9c6d387df15260f04184822f12f2275c110402d800232ac5e2854d0fbe0f04a1e8309045e212c1a4845517fd00a6000802915b22b6c6db800115b21a740088705005a00f41b38abb0a9a1e840cb882b12e500b6000942a805300a40008aef150239348e94029805a36dc000802d0d3a00642b689dd058629fca5983110f3e109c3c5878d0c821914321897512e60d546178c35118a175c1ca817b006e021c286817504ae0c242d388cd01a23c4c5348029158606fc19b8da508f23d9423a403789e61782016c02d00221cdc74f86d3007a19a43d089b506ce0654539402d80020b0ca59879f010e25d44bd897312fa25fc61788c518062f144918817006e00cc83a802c806f13ec27a867d0f161782019c00114fe0b0c395829b0e6235b495d821715ce0f0410c80550cb61aec90d8154805b00044ee89a10a1205d2014ccab178a15343ef87db1d9a116c16d80228033000400c81230156010400981d70052055c03287fa8053000400c8123196a26145e28041025a14d412580010032048c0558cb5131623f479a8095126e01040968013075601a401481191dda00941ee80b88053000409180ab196a262c47e8f35012a1b942568025800214d40918033018d0066000820d06a2000401380190f4225d45fa8cb500021e844bd88df12ea30d45e68c2f13ba2a9441286d1005a31a402580251fc200dc3c686430a1a0e6200cc351000208340008019004f34c456c401980021e844ba8bf50032055c0058547196a12544638015009900663d0897517ea009c65a80010f4225cc5e28975186a2f344ee8aef15c234ec9518018804f3954000869d0f4225f46158975186a2f3424289dd0052009c01d823b0206013c53440298002277437287a112fa248c4ba8bcd12e612143c6878f1fc2019c1b384ad005229a436980a480cf00045778cab178a2b0c03f85a3145a02da026c00105fe2a4c204801106361f1a01dc00115de1e844b98cab178a25d4a0a8ac300fe12d42d191db118e28b4766840706d212e2013c0010f4225d461a8ba712f6300c5e682c314fe52cc63483550646026c7038c31187203743218fe11066009c1528398805300043c7878d0f4225d461a8bcd185e00a4026803b15cd019600082ff06ed018e1a78094809b30bc5e68bf518d2231c8ee8f55010501260008260808f05745908312808b00446db40438d921b540388baf023100ee9d3806a80571da4388401d8aaa19c426485e4801f412c518400787ba05ac002c36d08a2)) (q (ReplayFast.packedGroup 6 0x5c010800d000a1b6c3298e5500aa003c02b802707ba1b6c32980070426104400e4021801a001400b8d3107b2015c3298b2f004d0036011800d000a005c36d86531caa0154010800f801e00ba010c0171caa00ac002865307ba3eec0b58090801b001400b86531a020f641048021007624941d587c70f421cac4ba83050802003454a4021800a005c72a8651005500760b18af90042050a00bc01d007e008c00e80170136015c3d0897512e625f45e28cab12463954040804f011e34ec01a8033000f011c1ee855f0096001a00bc01d002e00fe02d85350756010403c4017802e008e698803a802f007401187a112e62f1404d8e55009e00cc3d0897512e62f14655897d124634ec01a836b011e019c00280470776005a01acc7d179a00bc042807f22ce3c6c3ed83c50d4602da00bc7a112e62f141b5808f000f0c242af8007002e01b41ea838c8047008c59487a080471c143d0897517ea008c0308cb50055008e02a840115090076002801d00b614d40388067068202b2008c5a5002202b200ec01d006a2b8c01d8a810756008a01ac0050f42019c4b98bc50682393402240238d9a00d200ec7a112ea2fd400e8cb50075007600e87a112e632ac5e28005004639540278093005e01147a8802b00230c24008403981ca0e22011c7a112e62f144ba80050de6111c10f8023008900ce43a806a80471bcc223821f17ea2c34a3a872b061209f40338e85045a1f7c1e0820b01323ce404e89ca803b0014033801d1a6200ec02780311ca225d44b98c35115a2f1463e8d3b254601f444780230612004402240298de619543a08028803b1bcc22385bf06a62924596822d221601cc32582591a0500463798741193202cc0b4400d82ba111421240098ab2170c3ab8ca722510016004805b000a055c0348c19003215b4005801303ae019465a8f0b132215542a98817075645e42b48203040a014a002c00900b6392400c800900d214d40338011000a1b0c02d83ab183215b4951800d018e369c3ef85a30fb616941e08097161a262c4c68985132224dc4518caf129a205c00e812d03ae1da44178557093623244a18889109a00cc09a82030daa19fc1918ba50f1e0c04181808d0e2e0a741fe89a322b500ce184869d0d8608ec629822f1096275c36c865d11b20d241c78485006500763ef83c10d3a1c1432d8e5f1fd20074001400d8a6a369c2d2800d007a04d436a804326420462006c69d0d86196c48b804302a5001602d83ab183215b403886c9000a26644cb899f11462fd440b91dd24c63d543e080a106ae19cc44b884506460cac6aa83032011001603886c9026a016c60c856d0072369c3ef87db0b4a0f040068cc904361bdc001c16906120134023808723e20e34039818d000a000c1fb840d00ed00e60388c7d0d921b1c02d83ab014e016c5868991102e263c4918119254604d41d585a3007222541f18095038a355402e80c88023019c004805b075614d40348c190022031c01f8e4900e2031c033853500b61f7c6d383c10b4a0c2404b8d3d161a04d40a9898b10960d246578e52812f1cac1b78012807f18fc01f8999132e267c7008bf5102e526405086a50aae0f243b7928f23c900fe31f8c7d2546168c052849b1a7a2c3450b898b03fa380409d8463101602342a88f0a8023019c004805b0756004401f8997015100fe034805b17ea100404b85a5007e04b2054c00900ce004429a806900b6369c2d2803f002634f409a803d8dce1f7c1e081a31096275c4bc823f007900fe02d8367007e1cac69e8925026900fe32d81b70e4200a47f7803e8023002429a8069003215b403880a9002102b60098993025902a602d83ab1c9214d402d8c7d254602a469e8b0d142e04d44c58991040a380440b82d7093222541798d5524f207141e0809506124a2a054c535014f016c60c80a58e6e1ce439592a318fa34ec01c84df0aae05d405082ef132214bc40b82d8814347749318f55032100762a681f68023016c2d280110e5a0072000c00108f901060008040813f0004227401580020052037c00100dd027600082668137000410640998002129a04bc0010401024e0008c328113000451c408780021df2042c0012829020e00087aa810300049ef407f800201fa036c0011eed01ae0008ae680cf0004093405b8002048a02cc00114d101560008ab4809f0004570403b80022bba018c001154900be0008ac2805b000453f402780022a4a00ec2ff08020e844c08939132e285c63e8d8305ae42340fe8bb08023000431f81231832169417f8401074224e44cb8c7d05ae423424d807d0aae210c4478011003a1f040d48a171316261414f886b115647040b99058803b0e8417f8739003a3d544c2926d0ad222ac0b990ac8023000409185a507423064008801d0f8206a450b898b01a2081449b83d0803b1ce42ea401187420bfc06b926c8013000401380010022002472a8ae080130004004800b0c7e1b140ab80110f3e25d44bd897f185e30d45a688171946203c573801f0e9a1e3c00e83a90386128419183f9040607f401682f2803b00040ab86c50f3e18fc005801f12ea30bc573874d12fe205c4bd8b4d1062231461a82930d8a0e5c69f84a103fa007441385830e5e095a004c01100122f7c000880f15c10026000801100321b143cf8975185e2fd46518e930002) (q (ReplayFast.packedGroup 5 0x14d402d800500060d341d5813521f600440074003822a000400380c700e214d460c805b000a0064034856d0c7e002408c86c708be0c1c083834d075604d448890fb0196169410d80031332265c49b88a3195e38045fa80371a3e31641ab81750f1e15444f281cf108a188a001c7df1cbe0f04001400980d2006406385351832016c0028485069a0eac09a82fb21f61694004812d16b221d2004ce490c7e00149518d3b0fbe31f472f855709360f041f48003014215344c58985131e21ac4618923011a178431b84c707c90006002800700c600040038535000a0d340338135001a0f8c0144001800e001400c806900c6156429a834b021241ec2e18da50a56002423a808b034e06cc09e813919960d1c8118de100a2039c11d8119149600041e6801b0e4204b2004d07b0a6a016c1a5816b069a04d474190fb0b49001e1a88005800e055c002801700120b2c22a8013018e244402d4013800e002c00b8013003a00140048653000e2ebc16586db002e016c1d5800b00ca15a40fa865303ba41ec2394009802e016c1d580070016004c096806502ae01c43238009018e15348fe4009800e005c00580130012007604a896900b50026003800b002e04b4038864700b60eac009806502ae001424491790156033c2ac80090b86164c220817c802f001c0ab8005002e0b2c22a801d0f4225cc6558e551ea200ba00ec005000e005c13c86db0ca6055c5d78cf512f200743d08975179a203c02c920100aa15646808cfb057201cc10982350071007600280170ca6001c5d782cb0db6002c72a87a112ea30d4329801503ba009c83d8d3f03ea11ca00bc0070016055c002801d0f42007c0378016803f055c017806b009e1534323801e803b001c0058005003a3954044804f00b2055c3d0806b0c8e007c2a3805512fe205c4be8c2b12f62d344ba8c350f1e166400a802701060e5c61d8d3f07860c941fc8d41019e01d401886cb09221264254927480131bc4004401d800e002c0ab8005002a04240108e5500d6013c013802d072e191c17f86cd00f6007c5a78547019e01542e1807500390026223800880430424003800b002a055c1f187a112ea2fd461a880f013e01ac01380310c8e0e5c17f86cb064a431406780550b8600766ad817c802f25d461a840122fa2a3c0628a86801b01c4056805a800f001400b86530db6001c02d8535001a0eac0338041196a43ec00789850b4a33d45e29149007a0cc2007c0250155001e003800d004634c402a87a1081225d44b9897d032e037406a88c5178a248c8de8da7214e053460d80a2801b001400b83831a02019c36d865305ce3fa45cd82ca800f) (ReplayFast.packedGroup 2 0x28001000e051a000c0050002002c00a815700060d4402482cf069a0eac032812d0b4a04d41a786470802025448380090232384c063805f091202aa004c66707c606ec08b40038002002c0ab800500324e041a88049069a32d40328135069e262c04a805f23ee031a000c005000e018c000800700e2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h44 h46 h47 h48 h58 h59 h61 h64 h90 h91 h119 h120 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3320,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z3959,Z858,Z858⟩,(R u1 Z1650 1),(R Z2326 u125 125)⟩,⟨⟨(R u71 Z302 71),Z3512,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,Z4047,Z1034,Z1034⟩,Z1797,(R Z2567 u58 58)⟩,⟨⟨(R u91 Z503 91),Z3713,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u57 (R u26 Z1225 26) 57),(R u70 Z1940 70),Z2693⟩,⟨⟨(R u70 Z667 70),Z3866,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,Z2150,(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3359,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z923 u27 27),Z3979,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1693,Z2422⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3564,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z4108,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1828,Z2600⟩,⟨⟨(R Z553 u44 44),Z3760,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u26 Z1286 26),(R u71 Z1988 71),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3895,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u26 Z1488 26),(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3413,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z962,Z4003,Z962,Z962⟩,Z1727,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z403 65),Z3619,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1102 70),Z4129,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1850,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z580,Z3792,Z580,Z580⟩,(R (R u91 Z1370 91) u123 123),(R Z2059 u112 112),(R u120 Z2780 120)⟩,⟨⟨(R u48 Z752 48),Z3917,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1534,Z2252,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3443,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z4025,Z1000,Z1000⟩,Z1757,(R u121 Z2531 121)⟩,⟨⟨Z448,Z3658,Z448,Z448⟩,⟨(R u71 Z1144 71),Z4156,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1889,Z2677⟩,⟨⟨Z619,Z3825,Z619,Z619⟩,(R u91 Z1409 91),(R u121 Z2102 121),Z2804⟩,⟨⟨(R u65 Z821 65),Z3937,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1584 u96 96),(R (R (R Z2297 u46 46) u47 47) u61 61),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3325,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z3965,Z872,Z872⟩,(R u1 Z1659 1),Z2361⟩,⟨⟨(R u71 Z310 71),Z3519,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z4081,Z1041,Z1041⟩,Z1805,Z2573⟩,⟨⟨(R u91 Z510 91),Z3719,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1947 70),Z2703⟩,⟨⟨(R u70 Z676 70),Z3875,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1471,Z2158,(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3376,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z3987,Z928,Z928⟩,Z1699,(R Z2429 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3570,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4113,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1833,(R Z2616 u59 59)⟩,⟨⟨Z561,Z3773,Z561,Z561⟩,(R (R u26 Z1294 26) u58 58),(R u71 Z1999 71),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3899,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 (R u26 Z1493 26) 32),Z2201,Z3095⟩⟩,⟨⟨⟨Z161,Z3422,Z161,Z161⟩,⟨Z975,Z4009,Z975,Z975⟩,Z1736,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z411 65),Z3632,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1113 7),Z4134,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1860,Z2651⟩,⟨⟨Z596,Z3803,Z596,Z596⟩,(R (R u91 Z1374 91) u123 123),(R u57 Z2072 57),Z2784⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3921,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1543 32),Z2259,Z3198⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3477,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,Z4030,Z1004,Z1004⟩,Z1774,Z2542⟩,⟨⟨(R Z468 u90 90),Z3665,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R Z1158 u119 119),Z4161,(R Z1158 u119 119),(R Z1158 u119 119)⟩,(R Z1900 u69 69),Z2681⟩,⟨⟨(R Z628 u69 69),Z3837,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1427 u90 90) u96 96),(R u121 Z2109 121),Z2820⟩,⟨⟨(R u65 Z830 65),Z3941,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1593 32),Z2303,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z892 u90 90),Z3969,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u65 Z1675 65),Z2372⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3531,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z4087,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1815,Z2583⟩,⟨⟨(R u91 Z519 91),Z3733,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u121 Z1261 121),Z1952,Z2712⟩,⟨⟨Z686,Z3879,Z686,Z686⟩,(R Z1479 u125 125),(R Z2166 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3384,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z935 91),Z3993,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1707,(R Z2433 u112 112)⟩,⟨⟨(R u1 Z382 1),Z3596,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),Z4118,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1837,Z2624⟩,⟨⟨Z569,Z3780,Z569,Z569⟩,(R u91 Z1351 91),(R u48 Z2013 48),Z2760⟩,⟨⟨(R u71 Z730 71),Z3903,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u26 Z1499 26),Z2211,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z187,Z3430,Z187,Z187⟩,⟨Z981,Z4013,Z981,Z981⟩,Z1744,Z2511⟩,⟨⟨(R u26 Z424 26),Z3642,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u7 Z1122 7),Z4139,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1874 u5 5),Z2661⟩,⟨⟨(R Z604 u5 5),Z3811,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 (R u26 Z1388 26) 32),(R u57 Z2080 57),Z2788⟩,⟨⟨(R u1 Z798 1),Z3927,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1560 u27 27),Z2269,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3491,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1017,Z4037,Z1017,Z1017⟩,Z1780,Z2551⟩,⟨⟨Z474,Z3690,Z474,Z474⟩,(R u32 Z1174 32),(R u6 Z1909 6),(R u120 Z2685 120)⟩,⟨⟨(R u6 Z635 6),Z3854,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1450 u61 61),(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z837 65),Z3945,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R u32 Z1609 32) u64 64),Z2309,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3975,Z898,Z898⟩,(R u65 Z1682 65),(R Z2381 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3547,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1056 u69 69),Z4103,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1823 u44 44),(R Z2592 u122 122)⟩,⟨⟨Z529,Z3741,Z529,Z529⟩,(R u26 Z1274 26),(R u7 Z1968 7),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z697 7),Z3883,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1483 32),Z2170,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3390,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z947,Z3997,Z947,Z947⟩,Z1721,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64)⟩,⟨⟨Z391,Z3615,Z391,Z391⟩,⟨(R u70 Z1095 70),Z4123,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1846,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z576,Z3786,Z576,Z576⟩,(R u91 Z1359 91),Z2038,Z2771⟩,⟨⟨(R u32 Z745 32),Z3911,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1528 u90 90) u96 96),(R Z2220 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3436,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z989,Z4020,Z989,Z989⟩,Z1749,(R u121 Z2523 121)⟩,⟨⟨Z434,Z3652,Z434,Z434⟩,⟨(R u7 Z1129 7),Z4151,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1881,(R Z2672 u56 56)⟩,⟨⟨Z612,Z3818,Z612,Z612⟩,(R u32 Z1392 32),(R u121 Z2093 121),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z806 1),Z3933,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1575,(R Z2274 u112 112),Z3211⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3506,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1027 u5 5),Z4042,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1789,(R Z2562 u58 58)⟩,⟨⟨(R Z495 u27 27),Z3707,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u120 Z1202 120),(R u6 Z1921 6),Z2689⟩,⟨⟨(R u6 Z647 6),Z3861,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1456,Z2144,(R u120 Z2900 120)⟩,⟨⟨Z849,Z3955,Z849,Z849⟩,(R (R u32 Z1613 32) u64 64),Z2317,(R (R Z3313 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u26 Z860 26),Z3960,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u1 Z1653 1),(R Z2327 u125 125)⟩,⟨⟨(R u71 Z303 71),Z3514,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z4078,Z1035,Z1035⟩,Z1798,Z2568⟩,⟨⟨Z504,Z3715,Z504,Z504⟩,(R u57 (R u26 Z1226 26) 57),(R u70 Z1941 70),Z2697⟩,⟨⟨(R u70 Z668 70),Z3868,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1465,Z2152,(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3372,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z924 u27 27),Z3980,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1695,Z2424⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3566,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z4110,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1829,Z2606⟩,⟨⟨Z556,Z3762,Z556,Z556⟩,(R (R u26 Z1291 26) u58 58),(R u71 Z1991 71),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3896,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1490,(R (R Z2194 u44 44) u59 59),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3415,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z964,Z4004,Z964,Z964⟩,Z1730,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z405 65),Z3620,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z4130,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1851,Z2647⟩,⟨⟨Z583,Z3793,Z583,Z583⟩,(R (R u91 Z1371 91) u123 123),Z2064,(R u120 Z2781 120)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3918,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1536 32),Z2253,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3445,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,Z4026,Z1001,Z1001⟩,Z1760,(R u121 Z2532 121)⟩,⟨⟨Z451,Z3660,Z451,Z451⟩,⟨(R u71 Z1148 71),Z4157,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1890,(R u120 Z2678 120)⟩,⟨⟨Z622,Z3830,Z622,Z622⟩,(R u91 Z1410 91),(R u121 Z2104 121),Z2817⟩,⟨⟨(R u65 Z824 65),Z3938,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1588 32),(R (R (R Z2299 u46 46) u47 47) u61 61),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3327,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z3966,Z875,Z875⟩,Z1661,Z2362⟩,⟨⟨(R u71 Z311 71),Z3521,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z4083,Z1043,Z1043⟩,Z1806,Z2574⟩,⟨⟨(R u91 Z512 91),Z3721,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1949 70),Z2704⟩,⟨⟨(R u70 Z677 70),Z3876,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1476 u125 125),Z2161,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3378,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z929 91),Z3988,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1701,(R Z2430 u112 112)⟩,⟨⟨(R u1 Z376 1),Z3589,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z4114,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1834,(R Z2618 u59 59)⟩,⟨⟨Z562,Z3775,Z562,Z562⟩,(R (R u26 Z1295 26) u58 58),(R u71 Z2002 71),Z2753⟩,⟨⟨(R u71 Z726 71),Z3900,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 (R u26 Z1494 26) 32),Z2203,Z3096⟩⟩,⟨⟨⟨Z162,Z3424,Z162,Z162⟩,⟨Z976,Z4010,Z976,Z976⟩,Z1741,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z412 65),Z3633,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1116 7),Z4135,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1864,Z2655⟩,⟨⟨Z599,Z3805,Z599,Z599⟩,Z1375,(R u57 Z2074 57),Z2785⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3922,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1544 32),Z2263,Z3199⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3479,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1005,Z4031,Z1005,Z1005⟩,Z1775,Z2545⟩,⟨⟨Z469,Z3666,Z469,Z469⟩,⟨Z1163,Z4165,Z1163,Z1163⟩,(R Z1901 u69 69),Z2682⟩,⟨⟨(R Z630 u69 69),Z3839,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1428,Z2112,Z2821⟩,⟨⟨(R u65 Z832 65),Z3942,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1595 32),Z2304,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z895 u90 90),Z3970,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u65 Z1676 65),Z2374⟩,⟨⟨Z315,Z3534,Z315,Z315⟩,⟨(R Z1053 u69 69),Z4088,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1818,(R Z2588 u122 122)⟩,⟨⟨Z522,Z3735,Z522,Z522⟩,(R u26 Z1270 26),Z1958,(R Z2721 u61 61)⟩,⟨⟨(R u7 Z688 7),Z3880,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1480 u125 125),(R Z2167 u122 122),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3385,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z3994,Z937,Z937⟩,Z1710,(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨⟨(R u1 Z383 1),Z3610,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),Z4120,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1838,Z2630⟩,⟨⟨Z572,Z3782,Z572,Z572⟩,(R u91 Z1353 91),(R u48 Z2016 48),Z2761⟩,⟨⟨(R u71 Z732 71),Z3904,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u26 Z1500 26),Z2214,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z188,Z3432,Z188,Z188⟩,⟨Z982,Z4014,Z982,Z982⟩,Z1745,(R u121 Z2516 121)⟩,⟨⟨Z425,Z3644,Z425,Z425⟩,⟨(R u7 Z1124 7),Z4147,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1875 u5 5),Z2662⟩,⟨⟨Z607,Z3813,Z607,Z607⟩,(R u26 Z1389 26),(R u57 Z2081 57),(R u120 Z2790 120)⟩,⟨⟨(R u1 Z800 1),Z3928,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u91 Z1571 91),(R Z2270 u112 112),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3500,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1019,Z4038,Z1019,Z1019⟩,Z1783,Z2554⟩,⟨⟨Z478,Z3692,Z478,Z478⟩,(R Z1186 u56 56),(R u6 Z1912 6),(R u120 Z2686 120)⟩,⟨⟨(R u6 Z638 6),Z3858,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1451 u61 61),(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z2830 u56 56)⟩,⟨⟨Z840,Z3946,Z840,Z840⟩,(R (R u32 Z1610 32) u64 64),Z2311,(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z3976,Z902,Z902⟩,(R u65 Z1684 65),Z2419⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3548,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z4104,Z1057,Z1057⟩,(R Z1824 u44 44),(R Z2593 u122 122)⟩,⟨⟨(R Z550 u44 44),Z3756,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u26 Z1275 26),(R u7 Z1971 7),Z2732⟩,⟨⟨(R u7 Z700 7),Z3884,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1485 32),Z2185,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3408,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z3998,Z951,Z951⟩,Z1722,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3616,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z4125,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1847,(R Z2643 u119 119)⟩,⟨⟨Z577,Z3787,Z577,Z577⟩,(R u91 Z1360 91),(R u120 Z2040 120),(R Z2776 u56 56)⟩,⟨⟨(R u48 Z746 48),Z3912,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1529 u90 90) u96 96),(R Z2221 u123 123),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3437,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z994,Z4021,Z994,Z994⟩,Z1751,(R u121 Z2525 121)⟩,⟨⟨(R u26 Z437 26),Z3653,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u7 Z1130 7),Z4152,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1883,(R u120 Z2674 120)⟩,⟨⟨Z613,Z3821,Z613,Z613⟩,(R u32 Z1393 32),(R u121 Z2096 121),(R u120 Z2794 120)⟩,⟨⟨(R u1 Z809 1),Z3934,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1576,(R Z2275 u112 112),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3508,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1028 u5 5),Z4043,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1794,(R Z2563 u58 58)⟩,⟨⟨(R Z499 u27 27),Z3708,(R Z499 u27 27),(R Z499 u27 27)⟩,(R Z1210 u96 96),(R u6 Z1924 6),(R u120 Z2690 120)⟩,⟨⟨(R u6 Z650 6),Z3862,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,Z2145,(R u120 Z2902 120)⟩,⟨⟨(R u26 Z850 26),Z3956,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1640,Z2320,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3322,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u26 Z863 26),Z3961,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u1 Z1655 1),(R Z2328 u125 125)⟩,⟨⟨(R u71 Z308 71),Z3515,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z4079,Z1037,Z1037⟩,Z1799,Z2570⟩,⟨⟨(R u91 Z506 91),Z3716,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 Z1234 57),(R u70 Z1944 70),Z2700⟩,⟨⟨(R u70 Z670 70),Z3873,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1466,Z2154,(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨⟨Z35,Z3373,Z35,Z35⟩,⟨Z925,Z3981,Z925,Z925⟩,Z1696,Z2425⟩,⟨⟨Z368,Z3568,Z368,Z368⟩,⟨(R u6 Z1071 6),Z4111,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1830,Z2613⟩,⟨⟨Z557,Z3763,Z557,Z557⟩,(R (R u26 Z1292 26) u58 58),(R u71 Z1993 71),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3897,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1491,(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3417,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,Z4005,Z972,Z972⟩,Z1731,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z408 65),Z3623,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1105,Z4131,Z1105,Z1105⟩,Z1852,Z2649⟩,⟨⟨Z587,Z3800,Z587,Z587⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2067 57),(R u120 Z2782 120)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3919,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1537 32),Z2257,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3446,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,Z4027,Z1002,Z1002⟩,Z1763,Z2537⟩,⟨⟨Z454,Z3661,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4159,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1892,(R u120 Z2679 120)⟩,⟨⟨Z625,Z3833,Z625,Z625⟩,(R u91 Z1411 91),(R u121 Z2106 121),Z2818⟩,⟨⟨(R u65 Z826 65),Z3939,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1589 32),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3328,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z3967,Z878,Z878⟩,(R u65 Z1670 65),Z2363⟩,⟨⟨(R u71 Z312 71),Z3522,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z4084,Z1045,Z1045⟩,Z1811,Z2579⟩,⟨⟨Z513,Z3722,Z513,Z513⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1950 70),Z2706⟩,⟨⟨(R u70 Z679 70),Z3877,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1477 u125 125),(R Z2164 u122 122),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3380,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z3991,Z931,Z931⟩,Z1704,(R Z2431 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3591,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z4116,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1835,(R Z2620 u59 59)⟩,⟨⟨Z563,Z3776,Z563,Z563⟩,(R u91 Z1349 91),(R Z2005 u119 119),Z2758⟩,⟨⟨(R u71 Z727 71),Z3901,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1496 32),Z2205,Z3097⟩⟩,⟨⟨⟨Z163,Z3425,Z163,Z163⟩,⟨Z977,Z4011,Z977,Z977⟩,Z1742,(R u57 Z2505 57)⟩,⟨⟨Z417,Z3635,Z417,Z417⟩,⟨(R u7 Z1118 7),Z4137,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1866,Z2656⟩,⟨⟨(R Z601 u5 5),Z3806,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 (R u26 Z1386 26) 32),(R u57 Z2076 57),Z2786⟩,⟨⟨Z792,Z3925,Z792,Z792⟩,Z1549,Z2264,Z3200⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3486,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1008,Z4034,Z1008,Z1008⟩,Z1777,Z2547⟩,⟨⟨(R Z472 u90 90),Z3670,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨Z1164,Z4166,Z1164,Z1164⟩,(R Z1902 u69 69),Z2683⟩,⟨⟨(R Z631 u69 69),Z3840,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1434,Z2117,Z2823⟩,⟨⟨(R u65 Z834 65),Z3943,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1599 32),Z2306,(R (R Z3261 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z896 u90 90),Z3973,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u65 Z1679 65),(R Z2377 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3545,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1054 u69 69),Z4089,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1820 u44 44),(R Z2589 u122 122)⟩,⟨⟨Z527,Z3737,Z527,Z527⟩,(R u26 Z1271 26),(R u7 Z1962 7),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z691 7),Z3881,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,(R Z2168 u122 122),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3386,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z939 91),Z3995,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1715,(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨⟨(R u1 Z385 1),Z3613,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1091 70),Z4121,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1839,Z2636⟩,⟨⟨Z574,Z3783,Z574,Z574⟩,(R u91 Z1354 91),(R u48 Z2022 48),Z2762⟩,⟨⟨Z735,Z3905,Z735,Z735⟩,Z1516,(R Z2217 u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z189,Z3433,Z189,Z189⟩,⟨Z986,Z4015,Z986,Z986⟩,Z1746,(R u121 Z2519 121)⟩,⟨⟨(R u26 Z431 26),Z3645,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u7 Z1126 7),Z4148,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1876 u5 5),Z2663⟩,⟨⟨Z609,Z3816,Z609,Z609⟩,(R u26 Z1390 26),(R u57 Z2083 57),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z802 1),Z3929,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u91 Z1572 91),(R Z2271 u112 112),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3501,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1022,Z4039,Z1022,Z1022⟩,Z1784,Z2557⟩,⟨⟨Z481,Z3696,Z481,Z481⟩,(R u120 Z1193 120),(R u6 Z1915 6),Z2687⟩,⟨⟨(R u6 Z641 6),Z3859,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1453 u61 61),(R (R Z2141 u44 44) u58 58),(R u120 Z2896 120)⟩,⟨⟨Z845,Z3951,Z845,Z845⟩,(R (R u32 Z1611 32) u64 64),Z2313,(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z3977,Z905,Z905⟩,(R u65 Z1685 65),Z2420⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3550,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z4106,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1825 u44 44),Z2594⟩,⟨⟨(R Z551 u44 44),Z3758,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u26 Z1277 26),(R u7 Z1974 7),Z2733⟩,⟨⟨(R u7 Z703 7),Z3885,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1486 26),(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3410,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,Z4001,Z952,Z952⟩,Z1724,Z2488⟩,⟨⟨(R u65 Z399 65),Z3617,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),Z4126,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1848,(R Z2644 u123 123)⟩,⟨⟨Z578,Z3789,Z578,Z578⟩,(R u91 Z1362 91),(R u120 Z2043 120),(R Z2777 u56 56)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3915,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R (R Z1530 u90 90) u96 96),(R Z2222 u123 123),Z3158⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3439,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z4022,Z998,Z998⟩,Z1752,(R u121 Z2528 121)⟩,⟨⟨(R u26 Z440 26),Z3654,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u71 Z1139 71),Z4153,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1884,Z2675⟩,⟨⟨Z616,Z3823,Z616,Z616⟩,(R u32 Z1394 32),(R u121 Z2098 121),Z2796⟩,⟨⟨(R u1 Z811 1),Z3935,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u91 Z1578 91),Z2276,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3509,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1031,Z4045,Z1031,Z1031⟩,Z1795,(R Z2565 u58 58)⟩,⟨⟨(R Z500 u27 27),Z3710,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1216,(R u70 Z1935 70),(R u120 Z2691 120)⟩,⟨⟨(R u70 Z661 70),Z3863,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1459,Z2147,(R u120 Z2903 120)⟩,⟨⟨(R u26 Z854 26),Z3957,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u1 Z1644 1),(R Z2323 u125 125),Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3323,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z868,Z3962,Z868,Z868⟩,(R u1 Z1656 1),Z2360⟩,⟨⟨(R u71 Z309 71),Z3517,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z4080,Z1039,Z1039⟩,Z1800,Z2571⟩,⟨⟨Z507,Z3718,Z507,Z507⟩,(R u57 Z1235 57),(R u70 Z1946 70),Z2701⟩,⟨⟨(R u70 Z674 70),Z3874,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,Z2156,(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3375,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z926 91),Z3982,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1698,Z2427⟩,⟨⟨(R u1 Z370 1),Z3569,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4112,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1832,(R Z2615 u59 59)⟩,⟨⟨Z560,Z3764,Z560,Z560⟩,(R (R u26 Z1293 26) u58 58),(R u71 Z1997 71),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3898,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 (R u26 Z1492 26) 32),(R (R Z2196 u47 47) u59 59),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3418,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,Z4006,Z973,Z973⟩,Z1733,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z409 65),Z3629,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1110,Z4133,Z1110,Z1110⟩,Z1857,Z2650⟩,⟨⟨Z590,Z3801,Z590,Z590⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2070 57),(R u120 Z2783 120)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3920,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1538 32),Z2258,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3462,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1003,Z4029,Z1003,Z1003⟩,Z1769,Z2541⟩,⟨⟨Z460,Z3663,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4160,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1895,(R u120 Z2680 120)⟩,⟨⟨(R Z627 u69 69),Z3835,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,(R u121 Z2107 121),Z2819⟩,⟨⟨(R u65 Z828 65),Z3940,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1590 32),(R (R Z2302 u47 47) u61 61),(R (R (R Z3258 u119 119) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3331,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z884,Z3968,Z884,Z884⟩,(R u65 Z1673 65),Z2365⟩,⟨⟨(R u71 Z313 71),Z3524,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z4085,Z1048,Z1048⟩,Z1812,Z2580⟩,⟨⟨(R u91 Z516 91),Z3724,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u121 Z1260 121),(R u70 Z1951 70),Z2710⟩,⟨⟨Z682,Z3878,Z682,Z682⟩,(R Z1478 u125 125),Z2165,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3382,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z933 91),Z3992,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1705,(R Z2432 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3593,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1079,Z4117,Z1079,Z1079⟩,Z1836,Z2623⟩,⟨⟨Z568,Z3778,Z568,Z568⟩,(R u91 Z1350 91),Z2011,Z2759⟩,⟨⟨(R u71 Z729 71),Z3902,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1497 32),Z2209,Z3098⟩⟩,⟨⟨⟨Z164,Z3427,Z164,Z164⟩,⟨Z978,Z4012,Z978,Z978⟩,Z1743,(R u57 Z2506 57)⟩,⟨⟨Z421,Z3641,Z421,Z421⟩,⟨(R u7 Z1120 7),Z4138,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1869,Z2657⟩,⟨⟨(R Z602 u5 5),Z3810,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 (R u26 Z1387 26) 32),(R u57 Z2078 57),Z2787⟩,⟨⟨(R u1 Z795 1),Z3926,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,Z2265,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3488,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z4036,Z1013,Z1013⟩,Z1778,Z2548⟩,⟨⟨(R Z473 u90 90),Z3689,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u32 Z1168 32),Z4167,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1905,(R u120 Z2684 120)⟩,⟨⟨Z633,Z3841,Z633,Z633⟩,Z1440,Z2126,Z2824⟩,⟨⟨(R u65 Z835 65),Z3944,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1608 32),Z2307,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z897 u90 90),Z3974,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u65 Z1681 65),(R Z2379 u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3546,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1055 u69 69),Z4102,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1821 u44 44),(R Z2591 u122 122)⟩,⟨⟨Z528,Z3739,Z528,Z528⟩,(R u26 Z1272 26),(R u7 Z1965 7),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z694 7),Z3882,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 (R u26 Z1482 26) 32),(R Z2169 u122 122),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z88,Z3388,Z88,Z88⟩,⟨(R u91 Z942 91),Z3996,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1716,(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64)⟩,⟨⟨(R u1 Z386 1),Z3614,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),Z4122,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1841,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z575,Z3784,Z575,Z575⟩,(R u91 Z1356 91),(R Z2034 u56 56),Z2770⟩,⟨⟨Z739,Z3906,Z739,Z739⟩,Z1517,(R Z2219 u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z190,Z3434,Z190,Z190⟩,⟨Z988,Z4018,Z988,Z988⟩,Z1748,(R u121 Z2522 121)⟩,⟨⟨(R u26 Z433 26),Z3651,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u7 Z1127 7),Z4150,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1880,Z2667⟩,⟨⟨Z610,Z3817,Z610,Z610⟩,(R u26 Z1391 26),Z2086,(R u120 Z2792 120)⟩,⟨⟨(R u1 Z804 1),Z3930,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1573 91),(R Z2272 u112 112),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3505,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z4041,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1786,Z2560⟩,⟨⟨Z487,Z3701,Z487,Z487⟩,(R u120 Z1196 120),(R u6 Z1918 6),Z2688⟩,⟨⟨(R u6 Z644 6),Z3860,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1454 u61 61),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 Z2899 120)⟩,⟨⟨(R u26 Z847 26),Z3952,(R u26 Z847 26),(R u26 Z847 26)⟩,(R (R u32 Z1612 32) u64 64),Z2315,(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3353,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z919 u27 27),Z3978,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1687,Z2421⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3563,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z4107,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1826,Z2595⟩,⟨⟨(R Z552 u44 44),Z3759,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u26 Z1283 26),(R u7 Z1977 7),Z2745⟩,⟨⟨(R Z709 u47 47),Z3886,(R Z709 u47 47),(R Z709 u47 47)⟩,(R u26 Z1487 26),(R (R Z2192 u44 44) u47 47),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3412,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,Z4002,Z954,Z954⟩,Z1725,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z402 65),Z3618,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1100 70),Z4127,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1849,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z579,Z3791,Z579,Z579⟩,(R u91 Z1365 91),(R u120 Z2049 120),(R Z2779 u56 56)⟩,⟨⟨(R u32 Z751 32),Z3916,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1533 u90 90) u96 96),Z2251,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3441,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,Z4023,Z999,Z999⟩,Z1754,(R u121 Z2529 121)⟩,⟨⟨Z443,Z3656,Z443,Z443⟩,⟨(R u71 Z1142 71),Z4155,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1886,Z2676⟩,⟨⟨Z618,Z3824,Z618,Z618⟩,Z1395,(R u121 Z2100 121),Z2797⟩,⟨⟨Z814,Z3936,Z814,Z814⟩,(R u91 Z1579 91),Z2294,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3510,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z4046,Z1032,Z1032⟩,Z1796,(R Z2566 u58 58)⟩,⟨⟨Z501,Z3712,Z501,Z501⟩,(R u57 (R u26 Z1223 26) 57),(R u70 Z1938 70),(R u120 Z2692 120)⟩,⟨⟨(R u70 Z664 70),Z3864,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1460,Z2148,(R u120 (R Z2906 u119 119) 120)⟩,⟨⟨(R u26 Z856 26),Z3958,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u1 Z1647 1),(R Z2325 u125 125),Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
