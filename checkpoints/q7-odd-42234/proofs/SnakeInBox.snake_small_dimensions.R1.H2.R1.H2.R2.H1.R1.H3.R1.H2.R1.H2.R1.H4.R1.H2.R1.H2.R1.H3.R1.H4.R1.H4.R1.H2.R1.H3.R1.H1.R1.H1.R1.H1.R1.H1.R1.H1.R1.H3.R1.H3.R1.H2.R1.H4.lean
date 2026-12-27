import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15704563818) (lf 548871) (lf 548871)) (lf 1035920284480454790) (lf 43985364615176) (lf 136905372803303)) (node (node (lf 1712273) (lf 98966247473176) (lf 1712273) (lf 1712273)) (lf 7449468971) (lf 1712209) (lf 62129856897071)) (node (node (lf 119309428007061) (lf 128657088397396) (lf 119309428007061) (lf 119309428007061)) (lf 136351858458776) (lf 136904298930389) (lf 2089175)) (node (lf 1318945) (lf 4026925088) (lf 53332689952801) (lf 3162395))) (node (node (node (lf 565253) (lf 12483354682) (lf 565253) (lf 565253)) (lf 128104984289445) (lf 8560262142083443753096) (lf 9150666052579048063176)) (node (node (lf 29138736029715) (lf 116559507521576) (lf 29138736029715) (lf 29138736029715)) (lf 3288719401) (lf 132506252353741) (lf 132507192058063)) (node (node (lf 102814874558611) (lf 16107913328) (lf 102814874558611) (lf 102814874558611)) (lf 103366643761306) (lf 122060556427466) (lf 8523595838)) (node (lf 1335331) (lf 46734412128323) (lf 141302345474257) (lf 3309867))) (node (node (node (lf 110512261243017) (lf 2031623) (lf 110512261243017) (lf 110512261243017)) (lf 102815948431523) (lf 7315497029) (lf 130857723322538)) (node (node (lf 117110136316053) (lf 125356405981236) (lf 117110136316053) (lf 117110136316053)) (lf 483379) (lf 46734747664404) (lf 62129789599792)) (node (node (lf 10805813403) (lf 16644882534) (lf 10805813403) (lf 10805813403)) (lf 103916399665325) (lf 121510733455565) (lf 141304291852528)) (node (lf 55528357437477) (lf 125907840344261) (lf 6913024035) (lf 3277151))) (node (node (node (lf 1695889) (lf 1785873) (lf 1695889) (lf 1695889)) (lf 11611234469) (lf 7449747535) (lf 132507057873101)) (node (node (lf 963853893275631750) (lf 139650460008506) (lf 963853893275631750) (lf 963853893275631750)) (lf 103366442524820) (lf 51682885648454) (lf 132506789224625)) (node (lf 2080595991) (lf 4228341807) (lf 69825364418591) (lf 3178765)) (node (lf 8412490009117514285188) (lf 98530627489893313900199942) (lf 1892455) (lf 12482723845)))) (node (node (node (node (lf 1597573) (lf 2031749) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 119310502125705) (lf 136904835915945)) (node (node (lf 3422724115) (lf 117657945423896) (lf 3422724115) (lf 3422724115)) (lf 11879702699) (lf 62127843418185) (lf 61030076833871)) (node (node (lf 7969714099905612644488) (lf 14631485526) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 279256166205636650) (lf 136903762026649) (lf 17249018073)) (node (lf 6509830175) (lf 5570601027) (lf 53332622835744) (lf 3277089))) (node (node (node (lf 1613957) (lf 14362402902) (lf 1613957) (lf 1613957)) (lf 6789194545579406164104) (lf 113813212455107) (lf 9150666052579047833768)) (node (node (lf 46732801155093) (lf 125355600674856) (lf 46732801155093) (lf 46732801155093)) (lf 91882494582086001678942224) (lf 8855446076609906966672) (lf 131407411994831)) (node (node (lf 120409073901723) (lf 126458870415456) (lf 120409073901723) (lf 120409073901723)) (lf 499771) (lf 122060489179290) (lf 17249067231)) (node (lf 2886000675) (lf 55530505183301) (lf 9445746397716005191888) (lf 3178821))) (node (node (node (lf 368669) (lf 10200743953) (lf 368669) (lf 368669)) (lf 129204361715875) (lf 15906480331) (lf 1941613)) (node (node (lf 7822230218758660702340) (lf 16644472884) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959840787) (lf 119311307415701) (lf 132507192107217)) (node (node (lf 10805813397) (lf 139653681234026) (lf 10805813397) (lf 10805813397)) (lf 103916332482716) (lf 1008927827197329612) (lf 3162371)) (node (lf 88255274378863047984037892) (lf 8412634141899923931268) (lf 59380406698020) (lf 3342703))) (node (node (node (lf 1433759) (lf 15301640209) (lf 1433759) (lf 1433759)) (lf 12685025453) (lf 7449862223) (lf 132507057823949)) (node (node (lf 13745439023113) (lf 123158724870216) (lf 13745439023113) (lf 13745439023113)) (lf 4228177943) (lf 423386199232135190) (lf 8892402629997261095088)) (node (lf 6375858207) (lf 69823216705567) (lf 123710025195727) (lf 3293453)) (node (lf 56627600613411) (lf 127007083520195) (lf 60480052543526) (lf 14228168788)))) (node (node (node (node (lf 1335443) (lf 1187975) (lf 1335443) (lf 1335443)) (lf 26391030824968) (lf 128107668906181) (lf 132506789388457)) (node (node (lf 5570224147) (lf 126454038577176) (lf 5570224147) (lf 5570224147)) (lf 11745452199) (lf 101553901283135817486237712) (lf 69826438291535)) (node (node (lf 7969822190145161560200) (lf 128657222615126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279255615845777434) (lf 136903761928345) (lf 16711884985)) (node (lf 87046200935750735069642768) (lf 13356277955) (lf 141302345490653) (lf 3309861))) (node (node (node (lf 581639) (lf 15033491552) (lf 581639) (lf 581639)) (lf 8560118009301034123400) (lf 120410416439491) (lf 495455339820105802)) (node (node (lf 86321931657363) (lf 16644374568) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833321) (lf 5704933395) (lf 9372026984762366017742)) (node (node (lf 1286173) (lf 139653010145376) (lf 1286173) (lf 1286173)) (lf 4094124077) (lf 53332555767837) (lf 17114718399)) (node (lf 11476967587) (lf 97926681079912863791333380) (lf 9445746397715736690848) (lf 3162443))) (node (node (node (lf 1679505) (lf 12080783412) (lf 1679505) (lf 1679505)) (lf 1053937981860438178) (lf 14832738501) (lf 59930565189677)) (node (node (lf 47830836387863) (lf 117660227125306) (lf 47830836387863) (lf 47830836387863)) (lf 29140413874196) (lf 120960776315028) (lf 132507192074417)) (node (lf 14832345237) (lf 4228341807) (lf 1008927826794610844) (lf 3227907)) (node (lf 99517413499043) (lf 1630279) (lf 130307766132901) (lf 1089543))) (node (node (node (lf 1187857) (lf 15704342545) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 16040730831) (lf 1080994218401956012)) (node (node (lf 17593863946248) (lf 131954818023496) (lf 17593863946248) (lf 17593863946248)) (lf 4161060886) (lf 123709622509781) (lf 811091)) (node (lf 14966595743) (lf 140200551866527) (lf 140202699612375) (lf 3244303)) (node (lf 6912532515) (lf 8486466154191170060422) (lf 15638257831) (lf 1785989)))) (node (node (node (node (lf 1089541) (lf 11275395112) (lf 1089541) (lf 1089541)) (lf 128105521160359) (lf 7969930299079227113608) (lf 136905372803273)) (node (node (lf 10403094675) (lf 139648178307096) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 132505178595529) (lf 140203907735787)) (node (node (lf 1270046982769180699) (lf 15034171488) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 105015911211163) (lf 122610379350219) (lf 2089087)) (node (lf 725166411895472272) (lf 1613893) (lf 123710025113761) (lf 3309863))) (node (node (node (lf 1630343) (lf 15704342535) (lf 1630343) (lf 1630343)) (lf 10994520702001000833058) (lf 1053955576194228418) (lf 131407546245291)) (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (lf 434227) (lf 1744981) (lf 1974385)) (node (node (lf 2214830101) (lf 16644866148) (lf 2214830101) (lf 2214830101)) (lf 499757) (lf 6241820701) (lf 141304358969585)) (node (lf 29139809902627) (lf 117111747289283) (lf 6778806339) (lf 3178833))) (node (node (node (lf 918828892453732484) (lf 13422960712) (lf 918828892453732484) (lf 918828892453732484)) (lf 3020251173) (lf 1695823) (lf 7584194605)) (node (node (lf 84023517438318590189256710) (lf 126456320278586) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916265447573) (lf 1761367) (lf 141303419347153)) (node (lf 2214846491) (lf 516127) (lf 53332690001951) (lf 3326211)) (node (lf 125905692598437) (lf 56630151028807) (lf 129757943210148) (lf 10201636888))) (node (node (node (lf 663569) (lf 2031761) (lf 663569) (lf 663569)) (lf 3288719399) (lf 14966972615) (lf 62129856929895)) (node (node (lf 88520954912905) (lf 14631469140) (lf 88520954912905) (lf 88520954912905)) (lf 136901614280857) (lf 123709622509769) (lf 2089209)) (node (lf 12819095703) (lf 139650795946142) (lf 8265145767599913156766) (lf 3178773)) (node (lf 127004935774371) (lf 44535120453701) (lf 132506789404901) (lf 15301910628))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035923583082487942) (lf 114912455614661) (lf 132506789404873)) (node (node (lf 1204243) (lf 102264782405656) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 53331750412361) (lf 69826572574799)) (node (node (lf 101715631349897) (lf 131955623329876) (lf 101715631349897) (lf 101715631349897)) (lf 136351858360472) (lf 123709622493337) (lf 1892567)) (node (lf 2214846493) (lf 1597507) (lf 53332622934096) (lf 3195163))) (node (node (node (lf 1122437) (lf 13422878792) (lf 1122437) (lf 1122437)) (lf 128104447385737) (lf 1663051) (lf 9150666052579048063144)) (node (node (lf 46732801122323) (lf 117659019165736) (lf 46732801122323) (lf 46732801122323)) (lf 7583703087) (lf 132506252353737) (lf 132507192058031)) (node (node (lf 120407060603027) (lf 2031834) (lf 120407060603027) (lf 120407060603027)) (lf 104466155389082) (lf 122060556427418) (lf 69826371108926)) (node (lf 2617548835) (lf 55530505150531) (lf 123709890896033) (lf 3178801))) (node (node (node (lf 6198790635083801870468) (lf 2031751) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204227498147) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 117110136348821) (lf 126455917625396) (lf 117110136348821) (lf 117110136348821)) (lf 417827) (lf 50583239688212) (lf 62129655382064)) (node (node (lf 10537361557) (lf 139653412798566) (lf 10537361557) (lf 10537361557)) (lf 103916399665309) (lf 121510733455517) (lf 141304291852512)) (node (lf 55528894308389) (lf 125908377215173) (lf 7181459523) (lf 3318163))) (node (node (node (lf 1302663) (lf 1786001) (lf 1302663) (lf 1302663)) (lf 12684992683) (lf 6375989323) (lf 132507057873069)) (node (node (lf 963857191877664902) (lf 116561655005256) (lf 963857191877664902) (lf 963857191877664902)) (lf 101167217803412) (lf 51682885648406) (lf 141303419117745)) (node (lf 6375596059) (lf 4228341791) (lf 12913153249393488019486) (lf 3195149)) (node (lf 8412526040113556504708) (lf 98531217785703672605851654) (lf 61029808365639) (lf 12483338298)))) (node (node (node (node (lf 1204359) (lf 17046683653) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 119311039013061) (lf 128108608430249)) (node (node (lf 5570207763) (lf 14630977560) (lf 5570207763) (lf 5570207763)) (lf 11879702695) (lf 62128917192781) (lf 61030076833839)) (node (node (lf 7969822190145161576596) (lf 123159664394326) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 279256166205636634) (lf 136904298930377) (lf 17249018041)) (node (lf 53328528777241) (lf 6644342851) (lf 53332488618016) (lf 3178789))) (node (node (node (lf 73735) (lf 1785863) (lf 73735) (lf 73735)) (lf 8560118009301034123428) (lf 120410416455883) (lf 9150666052578913616040)) (node (node (lf 46732801187861) (lf 126455112319016) (lf 46732801187861) (lf 46732801187861)) (lf 97318524526761) (lf 8855446076609772716176) (lf 131407411994799)) (node (node (lf 120409073868947) (lf 128657893703776) (lf 120409073868947) (lf 120409073868947)) (lf 33539064504365) (lf 1810525) (lf 17249067199)) (node (lf 3422871587) (lf 55531042054213) (lf 8302034753247350751392) (lf 3342661))) (node (node (node (lf 630829) (lf 10201735192) (lf 630829) (lf 630829)) (lf 129205167055019) (lf 14027432133) (lf 62129722712165)) (node (node (lf 7822230220957683957892) (lf 139650057355316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1482805) (lf 121510330671253) (lf 132507192107185)) (node (node (lf 12684894365) (lf 16644964464) (lf 12684894365) (lf 12684894365)) (lf 103915929829532) (lf 1008927827197329564) (lf 3187075)) (node (lf 95119098552483) (lf 8412670170696942895236) (lf 55531914428452) (lf 3252619))) (node (node (node (lf 1695903) (lf 15302008932) (lf 1695903) (lf 1695903)) (lf 15906250925) (lf 14027448523) (lf 132507057823917)) (node (node (lf 18143619751945) (lf 125357748158536) (lf 18143619751945) (lf 18143619751945)) (lf 4161159206) (lf 14967054551) (lf 9445818464107209818288)) (node (lf 10805829787) (lf 8523341871) (lf 140202833862875) (lf 3326221)) (node (lf 3154452519) (lf 127007486189767) (lf 56631426072614) (lf 14362001413)))) (node (node (node (node (lf 1597587) (lf 10200743943) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 119310502109321) (lf 136904835899593)) (node (node (lf 5570256915) (lf 128653061865496) (lf 5570256915) (lf 5570256915)) (lf 12819226795) (lf 101553901350691461298487312) (lf 69826438291503)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 9150593986187843240136) (lf 141303956185305)) (node (lf 123705863954589) (lf 13624713411) (lf 123710025179345) (lf 3326245))) (node (node (node (lf 1122439) (lf 15301927012) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 129207314800843) (lf 495455339820105770)) (node (node (lf 99516071190675) (lf 139649252048936) (lf 99516071190675) (lf 99516071190675)) (lf 797232803100295312) (lf 5839151171) (lf 9372026984762366017710)) (node (node (lf 2214830107) (lf 126459138850916) (lf 2214830107) (lf 2214830107)) (lf 4094124061) (lf 6510321741) (lf 17114587327)) (node (lf 11476983971) (lf 112713432342723) (lf 9445746396616225063072) (lf 3244363))) (node (node (node (lf 1417373) (lf 12482723857) (lf 1417373) (lf 1417373)) (lf 1053944579064430763) (lf 15906480325) (lf 7315742797)) (node (node (lf 5838675991) (lf 14631256122) (lf 5838675991) (lf 5838675991)) (lf 270245118056103956) (lf 118761551593620) (lf 141303419363537)) (node (lf 14832607389) (lf 4228341791) (lf 1826911) (lf 3260675)) (node (lf 125905692565667) (lf 47833655337027) (lf 128108474179749) (lf 1187845))) (node (node (node (lf 139273) (lf 16107044881) (lf 139273) (lf 139273)) (lf 8707709976289488486564) (lf 13893198023) (lf 1067481769849749676)) (node (node (lf 88520954929301) (lf 16644636744) (lf 88520954929301) (lf 88520954929301)) (lf 34088216215574) (lf 119311441764553) (lf 811059)) (node (lf 10671579287) (lf 105015844126878) (lf 122610245099679) (lf 3260687)) (node (lf 6912598055) (lf 8486466157489772093574) (lf 128108608413863) (lf 15033171973)))) (node (node (node (node (lf 73733) (lf 12080021511) (lf 73733) (lf 73733)) (lf 128104447402121) (lf 8560226109437932765320) (lf 136905372803241)) (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 132506252353743) (lf 132507192090831)) (node (node (lf 87421711769747) (lf 15302606948) (lf 87421711769747) (lf 87421711769747)) (lf 104466222637226) (lf 122610379350171) (lf 69826438225983)) (node (lf 1008894837821505680) (lf 42336097181763) (lf 141302345490593) (lf 3195179))) (node (node (node (lf 1122313) (lf 15704580202) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 5167996997) (lf 130307900137643)) (node (node (lf 117110136283283) (lf 117659824472116) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 51132995510293) (lf 62129789829200)) (node (node (lf 6241394717) (lf 139653278580836) (lf 6241394717) (lf 6241394717)) (lf 499741) (lf 123709890978005) (lf 141304358969569)) (node (lf 55528088969251) (lf 125907840311491) (lf 6778806307) (lf 3211601))) (node (node (node (lf 9961593105864873607174) (lf 14228267092) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288703013) (lf 5436465227) (lf 7315693645)) (node (node (lf 87421443301523) (lf 128655343566906) (lf 87421443301523) (lf 87421443301523)) (lf 101716973625493) (lf 52232641470535) (lf 141303419347121)) (node (lf 2214846487) (lf 1040447) (lf 69825498701903) (lf 3350935)) (node (lf 125906229469349) (lf 56630687899719) (lf 127558718357668) (lf 11275378728))) (node (node (node (lf 1187977) (lf 17046683665) (lf 1187977) (lf 1187977)) (lf 4228259887) (lf 16040714439) (lf 69826572574827)) (node (node (lf 119307817394325) (lf 123159530176596) (lf 119307817394325) (lf 119307817394325)) (lf 136901614182553) (lf 136904298930391) (lf 2040039)) (node (lf 14966579351) (lf 4161241136) (lf 9371954918370892693662) (lf 3227925)) (node (lf 127005338443943) (lf 43985364631620) (lf 136904835916005) (lf 15435874309))))) (node (node (node (node (node (lf 1204357) (lf 16107217008) (lf 1204357) (lf 1204357)) (lf 1035923583015338118) (lf 128106595147973) (lf 132506789404841)) (node (node (lf 1543675923) (lf 109961363914776) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 62128917192783) (lf 69826572574767)) (node (node (lf 119309428072601) (lf 16644735060) (lf 119309428072601) (lf 119309428072601)) (lf 1531963) (lf 136903762026697) (lf 139654621610198)) (node (lf 2214846489) (lf 4765294659) (lf 53332622934048) (lf 3244315))) (node (node (node (lf 1220741) (lf 14228185172) (lf 1220741) (lf 1220741)) (lf 101716705222793) (lf 1486230763086635074) (lf 8855486620552901755048)) (node (node (lf 29139004497941) (lf 14631108648) (lf 29139004497941) (lf 29139004497941)) (lf 7583703085) (lf 8265082710607389065360) (lf 140203907735759)) (node (node (lf 120409073885339) (lf 17047437438) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 999920078253801626) (lf 69826371108926)) (node (lf 2885984291) (lf 55531042021443) (lf 141302345441441) (lf 3309873))) (node (node (node (lf 7379382255801213173892) (lf 17046683655) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167038635) (lf 13758980293) (lf 129758144315562)) (node (node (lf 6641530511650192507012) (lf 128654940913716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 417811) (lf 121510599237829) (lf 132507192107241)) (node (node (lf 12684861595) (lf 131957099724906) (lf 12684861595) (lf 12684861595)) (lf 103916332548268) (lf 123709890928845) (lf 141304291786976)) (node (lf 55528894341157) (lf 125908377247941) (lf 1876069) (lf 3342687))) (node (node (node (lf 1433735) (lf 15033171985) (lf 1433735) (lf 1433735)) (lf 15906218155) (lf 6375989319) (lf 130307900350669)) (node (node (lf 963857191810515078) (lf 117661166649416) (lf 963857191810515078) (lf 963857191810515078)) (lf 103366241058964) (lf 47834259308566) (lf 9445818464107210014928)) (node (lf 4228112407) (lf 8523341883) (lf 12913288357932668928030) (lf 3244301)) (node (lf 1368103) (lf 113812943986883) (lf 61029808365607) (lf 13422862408)))) (node (node (node (node (lf 1335431) (lf 17046741118) (lf 1335431) (lf 1335431)) (lf 26391030841380) (lf 128107132035269) (lf 136905372803301)) (node (node (lf 1812127763) (lf 123155503644696) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 62128917192777) (lf 69826438324303)) (node (node (lf 7969822186296669536392) (lf 125358687682646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279256166205571098) (lf 123709622395033) (lf 16712016089)) (node (lf 6509830173) (lf 6644359235) (lf 123710025212121) (lf 3195173))) (node (node (node (lf 188423) (lf 1785991) (lf 188423) (lf 188423)) (lf 8560081976655523119240) (lf 120410282221763) (lf 1925227)) (node (node (lf 83417800140907063963435012) (lf 128654135607336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030849709) (lf 5839167571) (lf 140203773485263)) (node (node (lf 837756402579759250) (lf 131956428636256) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504349) (lf 53332555767885) (lf 141304358756543)) (node (lf 6644129827) (lf 55531042086981) (lf 9445746397716005191840) (lf 3162439))) (node (node (node (lf 9887797121271134814212) (lf 11274616849) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167022243) (lf 14832771277) (lf 7584194667)) (node (node (lf 7822230220957885309060) (lf 109963645616186) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 32988906012708) (lf 120960776315076) (lf 141303419363561)) (node (node (lf 14832378013) (lf 139654083887216) (lf 14832378013) (lf 14832378013)) (lf 1564735) (lf 1008927827197264028) (lf 3195139)) (node (lf 99517145063587) (lf 8412670172895966150788) (lf 59380406452260) (lf 3187075))) (node (node (node (lf 1695919) (lf 15435874321) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 14027448519) (lf 1080994218402152652)) (node (node (lf 17593863946260) (lf 126457259802696) (lf 17593863946260) (lf 17593863946260)) (lf 4161159190) (lf 14967038103) (lf 9445818464106941382832)) (node (lf 10805829783) (lf 8523341855) (lf 123710025195679) (lf 3162383)) (node (lf 56628003282983) (lf 7896134315035445444742) (lf 60480052314150) (lf 14362386518)))) (node (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (lf 128104984289447) (lf 128106595131529) (lf 136904835899561)) (node (node (lf 3025491222364862709779) (lf 131951596797976) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040452267) (lf 132505178595533) (lf 110620845065368920025317422)) (node (node (lf 32437673631771) (lf 16644751446) (lf 32437673631771) (lf 32437673631771)) (lf 105016045559963) (lf 9150562459341049888920) (lf 136904835801273)) (node (lf 123705863954585) (lf 13624729795) (lf 141302345490649) (lf 3162407))) (node (node (node (lf 1237127) (lf 15435874311) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 129207314768067) (lf 486447590205374506)) (node (node (lf 117108257235091) (lf 102266661453876) (lf 117108257235091) (lf 117108257235091)) (lf 1080961229026328720) (lf 5839151123) (lf 9372026984762097385646)) (node (node (lf 1946378261) (lf 128658162139236) (lf 1946378261) (lf 1946378261)) (lf 4094074925) (lf 6510321693) (lf 140203773386943)) (node (lf 93469629776035) (lf 117111478853827) (lf 6913040483) (lf 3293515))) (node (node (node (lf 1679517) (lf 12483436602) (lf 1679517) (lf 1679517)) (lf 1053944578930204834) (lf 15906611405) (lf 7315742765)) (node (node (lf 5838659603) (lf 123157785346106) (lf 5838659603) (lf 5838659603)) (lf 32988905898004) (lf 120960574849172) (lf 141303419347177)) (node (lf 8117414157133615939732) (lf 8523341883) (lf 53332690001999) (lf 3285391)) (node (lf 125906229436579) (lf 56629748359235) (lf 130307497435301) (lf 1089553))) (node (node (node (lf 270353) (lf 16107315312) (lf 270353) (lf 270353)) (lf 1433647) (lf 14966972619) (lf 1080994217999302828)) (node (node (lf 119307280507017) (lf 139651399532616) (lf 119307280507017) (lf 119307280507017)) (lf 101716973658265) (lf 136903762043093) (lf 679987)) (node (lf 12819095707) (lf 139650796044462) (lf 140202699612367) (lf 3293455)) (node (lf 88859811084653856798556166) (lf 8486466157489704943750) (lf 16040911047) (lf 15033475168)))) (node (node (node (node (lf 172037) (lf 12080701492) (lf 172037) (lf 172037)) (lf 101716705222821) (lf 8560262138234951729288) (lf 132506789159081)) (node (node (lf 84672462880915) (lf 102265856147496) (lf 84672462880915) (lf 84672462880915)) (lf 8781505959783715651750) (lf 123709085556937) (lf 132507192090799)) (node (node (lf 102815008792731) (lf 15436824678) (lf 102815008792731) (lf 102815008792731)) (lf 104466222637210) (lf 121510733373595) (lf 8523726942)) (node (lf 1008894837821472912) (lf 46734143692867) (lf 123709890961617) (lf 3244331))) (node (node (node (lf 40134926082057) (lf 16107044871) (lf 40134926082057) (lf 40134926082057)) (lf 102816082665643) (lf 5436448837) (lf 131407411765419)) (node (node (lf 99516339658901) (lf 14631206964) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 50583239802948) (lf 62129789829168)) (node (node (lf 4093878293) (lf 128658296356966) (lf 4093878293) (lf 4093878293)) (lf 4094074925) (lf 123709890977997) (lf 141304358904033)) (node (lf 55528894275619) (lf 125908377182403) (lf 7181492323) (lf 3227987))) (node (node (node (lf 1302673) (lf 14362001425) (lf 1302673) (lf 1302673)) (lf 4094042157) (lf 5436465223) (lf 7315693613)) (node (node (lf 118208171532435) (lf 131953878499386) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 52232641470487) (lf 141303419314385)) (node (lf 4228128799) (lf 8523341871) (lf 69825498701855) (lf 3211529)) (node (lf 125906229502117) (lf 56630687883331) (lf 129757741613220) (lf 12080021509))) (node (node (node (lf 1319057) (lf 17046839422) (lf 1319057) (lf 1319057)) (lf 7449485359) (lf 16040845519) (lf 69826572574823)) (node (node (lf 101715094446217) (lf 125358553464916) (lf 101715094446217) (lf 101715094446217)) (lf 101716906541208) (lf 123709622509721) (lf 2040023)) (node (lf 14966841503) (lf 4161241120) (lf 9371950412022486253726) (lf 3277077)) (node (lf 127005338427555) (lf 40136872591368) (lf 128108608659657) (lf 15436128358))))) (node (node (node (node (node (lf 1335429) (lf 2031621) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 110514274869385) (lf 136904835915977)) (node (node (lf 1812111379) (lf 116558433779736) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 53331750395977) (lf 69826438324327)) (node (node (lf 6789122479188201341064) (lf 139652204838996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638576050203) (lf 119311307448473) (lf 17249018089)) (node (lf 53328528793625) (lf 5033730115) (lf 436900847076114464) (lf 3277083))) (node (node (node (lf 1351813) (lf 14362001415) (lf 1351813) (lf 1351813)) (lf 128105521225897) (lf 1486246156383649867) (lf 9150634525732254580904)) (node (node (lf 46731190542357) (lf 123156577386536) (lf 46731190542357) (lf 46731190542357)) (lf 7583703081) (lf 8855378520966094717072) (lf 140203907735727)) (node (node (lf 120407194820755) (lf 125359358771296) (lf 120407194820755) (lf 120407194820755)) (lf 4094124085) (lf 120960977551514) (lf 17249067247)) (node (lf 6644080675) (lf 46734412161093) (lf 141302345375905) (lf 3350935))) (node (node (node (lf 7379454313395251101828) (lf 17046757502) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102816082649251) (lf 14832738507) (lf 130857655943338)) (node (node (lf 7822122132367603810436) (lf 131953475846196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840803) (lf 121510599237781) (lf 141303419363565)) (node (node (lf 14832345243) (lf 16644915306) (lf 14832345243) (lf 14832345243)) (lf 103916332548252) (lf 123709890928797) (lf 141303889133792)) (node (lf 88253503491431971867082756) (lf 7822338331541218279556) (lf 59380406698052) (lf 3285391))) (node (node (node (lf 1695879) (lf 15033573472) (lf 1695879) (lf 1695879)) (lf 11879686309) (lf 7449731143) (lf 130307900350637)) (node (node (lf 1253401) (lf 14631370824) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 51682885550102) (lf 9445818464107210014896)) (node (lf 6375596055) (lf 69823216705583) (lf 123710025195735) (lf 3260685)) (node (lf 2751782947) (lf 118210990497987) (lf 60480052543558) (lf 14227767301)))) (node (node (node (node (lf 1597575) (lf 1187847) (lf 1597575) (lf 1597575)) (lf 26391030841352) (lf 114912455598217) (lf 132506789388489)) (node (node (lf 3422740499) (lf 125354526933016) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 101553310987325458780586000) (lf 69826438324271)) (node (node (lf 7969822190145161576584) (lf 126458199326806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270248416591036442) (lf 136904298930329) (lf 16712016057)) (node (lf 6509830169) (lf 3615931174303144902723) (lf 123710025212113) (lf 3227941))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (lf 8560118005452542083208) (lf 129207314784459) (lf 61030076801067)) (node (node (lf 83418980732527781374738436) (lf 131952670539816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030849705) (lf 5704933443) (lf 140203773485231)) (node (node (lf 981871590655615122) (lf 16644833376) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124085) (lf 6510321749) (lf 17114718431)) (node (lf 11208532131) (lf 97926090784102505085681668) (lf 9445746397716005126304) (lf 3342663))) (node (node (node (lf 1286289) (lf 11275477032) (lf 1286289) (lf 1286289)) (lf 837765199746654370) (lf 15906513101) (lf 7315742821)) (node (node (lf 1237015) (lf 116560715481146) (lf 1237015) (lf 1237015)) (lf 32988906012692) (lf 990910679573102740) (lf 132507192074449)) (node (node (lf 12684861589) (lf 17047683198) (lf 12684861589) (lf 12684861589)) (lf 516155) (lf 995415378645057692) (lf 3219847)) (node (lf 125905424130211) (lf 8412670172896167501956) (lf 130307766132933) (lf 3219847))) (node (node (node (lf 927837191354318982) (lf 15436226662) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218149) (lf 14966989007) (lf 1080994218402152620)) (node (node (lf 13745371906056) (lf 128656283091016) (lf 13745371906056) (lf 13745371906056)) (lf 3355754518) (lf 999917878962077846) (lf 9445818463007429755056)) (node (lf 12819112095) (lf 140200551866543) (lf 122610245099727) (lf 3211535)) (node (lf 6912548903) (lf 8486430125394151096454) (lf 16040927463) (lf 1785861)))) (node (node (node (node (lf 873787397950718084) (lf 11274616839) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335497) (lf 8560262142083443769540) (lf 128108474212521)) (node (node (lf 10134659219) (lf 16644243480) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 123709085573321) (lf 132507192090855)) (node (node (lf 1270031589472165906) (lf 139652339056726) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103916399583387) (lf 9150593986187843141784) (lf 1153058409375531192)) (node (lf 123705863938201) (lf 111063963566275) (lf 141302345490641) (lf 3227943))) (node (node (node (lf 1368199) (lf 15436144742) (lf 1368199) (lf 1368199)) (lf 58827831861283) (lf 981897982156300482) (lf 131407546245323)) (node (node (lf 99516339626131) (lf 109963242962996) (lf 99516339626131) (lf 99516339626131)) (lf 1080961228892078224) (lf 12470386349580669698066) (lf 9372022478413690945710)) (node (node (lf 4093878299) (lf 131956697071716) (lf 4093878299) (lf 4093878299)) (lf 499765) (lf 6241820749) (lf 1153061708313116862)) (node (lf 1351717) (lf 125907571876035) (lf 7181475939) (lf 3342667))) (node (node (node (lf 1679533) (lf 13422362641) (lf 1679533) (lf 1679533)) (lf 1417261) (lf 8707854109071898132676) (lf 7584194661)) (node (node (lf 5838725143) (lf 125356808634426) (lf 5838725143) (lf 5838725143)) (lf 103916265447589) (lf 990910679573102740) (lf 132507057856721)) (node (lf 1302559) (lf 516143) (lf 69825498701911) (lf 3293443)) (node (lf 99517413531813) (lf 47834058006599) (lf 129757943210180) (lf 10200743941))) (node (node (node (lf 401425) (lf 2031633) (lf 401425) (lf 401425)) (lf 3288719403) (lf 16040714443) (lf 1957999)) (node (node (lf 119309428007063) (lf 117661971955796) (lf 119309428007063) (lf 119309428007063)) (lf 136901614280873) (lf 119311441764505) (lf 6577340466)) (node (lf 14966579355) (lf 139650796044446) (lf 140202699612319) (lf 3326223)) (node (lf 96218610196643) (lf 1646665) (lf 1071984270166769830) (lf 15301640197)))) (node (node (node (node (lf 303109) (lf 12482723847) (lf 303109) (lf 303109)) (lf 97318121808009) (lf 8560262142083443769480) (lf 136904835670185)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 132505178579145) (lf 140203907735783)) (node (node (lf 120407194837147) (lf 15705260138) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844155546) (lf 122610245001371) (lf 8523726910)) (node (lf 1008894837687255184) (lf 55530236715075) (lf 141302345474265) (lf 3260715))) (node (node (node (lf 79790579942186610048679940) (lf 16107233392) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129204361732267) (lf 6241787981) (lf 130857723322570)) (node (node (lf 117108525703317) (lf 123157382692916) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 50583239802900) (lf 508967238280806448)) (node (node (lf 6241624093) (lf 131956831289446) (lf 6241624093) (lf 6241624093)) (lf 4094074909) (lf 123709890977949) (lf 141303956250849)) (node (lf 29140078370853) (lf 117111747322053) (lf 6913024067) (lf 3211615))) (node (node (node (lf 1433745) (lf 14362484822) (lf 1433745) (lf 1433745)) (lf 11879686315) (lf 6376005711) (lf 132507057873125)) (node (node (lf 711652314142883974) (lf 16644522042) (lf 711652314142883974) (lf 711652314142883974)) (lf 103366442524836) (lf 47834326425623) (lf 141303419314353)) (node (lf 6375612447) (lf 8523341855) (lf 69825364418639) (lf 3227913)) (node (lf 6641602578041397330052) (lf 56630687948871) (lf 1062977070777794724) (lf 12080685108))) (node (node (node (lf 1450129) (lf 92369177608216) (lf 1450129) (lf 1450129)) (lf 4228243499) (lf 8781650092566125297862) (lf 62129856897103)) (node (node (lf 119307280490633) (lf 126458065109076) (lf 119307280490633) (lf 119307280490633)) (lf 136351858458792) (lf 123709622493385) (lf 2089191)) (node (lf 8191210140627843104918) (lf 4161142816) (lf 1843297) (lf 3227927)) (node (lf 783718705347707014) (lf 43985364631560) (lf 128108608659625) (lf 15704342533))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da2570c6e7089e1bb256fc2b901a60bba3a6c74d00052b7613d827905d52b6e04f82ce95b3187c288871695af02640a180ca95ab06cc18d4ad3808214440874ad181a6221a567c26106352b360f885c10bd12b2e343871c959312444b3c96700b52b1e126831a958b0a7c0f2822895832b042f34ac38cae1af2560c6f109c92afe1e085d693bb0c8c18d814512ed19be33589dc8cdb19b402b866e8f5b1f343d6437785820d94185437586ee01a41ba4abd86da15843904abb852a094255cc48d0cf2193435d4ab785c60b7c0a780c69323264401485da956b113c2524ab38b6a27fa558c2c1069e0baa557c1cf0bb1272e01b89ca955b009401484d2955720b40374aa989ea1342553c84300dd2a9637c870112292a8e2da85b712791db63e6876c95430e4c21c4a9f80a221e254ec1bf066a0af41664a9b85760b3254cc18f06f901464318a6b00a214ec43386f90fce21f24eac1e50bd50ba615386c280a329ac37d886f0202020403e804f00a2216c2a884ad05d216c4287850b10962164408c3db1431167e37c887c85d329ac37d886f09b2020403d881100c2167c39d873f10fa21d41748859153221ac2da865713aa0f4453a84189533184c210841f076e0fd2174c6fb10de21f443a867d14d612b41ed84e50bda0ba438f4a97875612f2535ca6b10bd2a561a78a1295270d6c5094a918b7a1a1c5194a8f866e0b3a546c5b51517195c4ff4a898756130a543c34d0e3d2a1653e886e9507076c2ff85da95030f6c4e94a7f8c9628fa53ec67d0e3929ee176898705d51dc63b8805a94f317e42eb4a77802604ac51e4a758732171a539c6570b8d040608086f910f129c60db85c894df1cbc31f4a6d8a76218a080ca6b0202018402e857b0a7615f2535c6fd10f129a62da8a2094cf1ad431f4a6581820442531c6790b7a179a530c2b90599297e05d82e494bb0bfc060830294b7070c4cb4a598c92171a52bc48d0b0516360e182cc82030404028804f0aa2159c2a7410180c20174080858d0af50406028804f0aa215ac2a740f7820203dc04e4a53895a280a2c6c58d10f2216c03d8a5300fa295c087884b10be12b42a98a4494af217c42d85530a56295c4288a5910960bec42782b90df61be4437887d03de286a52cca57140e214252bc4ad05f229144254a55831e1612529c85b0aa6033c42f8a51895a138a527c2a70d7929362b585ae949712b425e4a498cf61c72523c64f0b91291606984e2948712b425f4a418df621ba51fc5b70b9128f621c852894771a1c2f34a398cf628de2ab871c946b034c16082ec946707bc2f44a31891a1b0a517c3db0bd528b634385e894570ea42e34a29873e0f4c1fe4a2789661d22512c0d314470d3c1764a2183de17aa50fc64f0b8d287616086f694370d6c17549798b6e192c2e3474d8f9e1d323a7c74f074a25e24b9c97300b5096e12d837a9433034c2724a17891a1aea50ac35901ae284e15c82ec94231a1c3ee4a0f83120d641bf4a0d814a0b3a505c32706f9282626382e48ec31d840264a07895a281605484be8e970d3418d47498e961d22501c3db09c1280605482ce93ff0eac2e34347872611141e64345868e014c1a249d78942275a4fec44f0896175a4fdc451078d27e649384fb121927de22883cc93eb245c27a890693e714342d849f18aa61f5a4f7c6ef13db0a3c37249e183ee08ba4d4c3c309ad1ffe1b289cc8fef1ffc32787f68fbb0d6c38f47c1900e1f044d487dc93370cdc1bd47e78aae1f5e1ad87208f8327843e087d705f227b44cd87e693db14243f3c9b90fcd266e3e980190182266c17089eb84da0b8a108c2a7042127a60ed86110bb1279e2de89e587b6179a4e4c1db0c22197c2ec49ad88be27223e0c9e5100d1dde010801d13591d6e02d875b0eed1d563b987550f82158a4f2c0d313c1278e197830a93c31bf43f549df82560c8a4eec66900b1276e348871c93b30f0c2eb49d78cd21bba4eac67d13a716d42f349d18b6a17aa4e7c5b50cfa17a24e6c5570e41272e14b806e9393118438e49c78cfa1c7a4e2c3bf09991e063e68780938705f41bc49c18e4211a438f47838f9e1e0a4dfc657132d26f627084670e3926ee341871c9373008400e89b2936f1a9424d86ea936b0f1402c49b3895a13024d8c56f086614a24d7c3b9099926b629784c29357154c38e49a9803e007415c82d0934f10d429449a58a76148a4d0c5b50b951e5e3e587968edf016c4d0876e93470f7c27084690bcd26863a78783022d267e3c3879f8f8e1e7a4cec2bb065e0b324cdc4d109a60b840a9845100b126661d585ca932f16d42e44995870e10ec21283b10f631ec43e687a89327176c2ec84530cd601624c8c5db0bb2114c1e3498f849a191a4c6c5b70c9e18c24c5c44904ca01624c4c4490a4d261e06b80d5130b07c40f9895d92ba000a4c1c31d02fa148a4c0c12b0a4525fe06982ec92fb07bc175497b88aa18fa4bcc74d000525a600181c512d125de320864704e2112402c4975852e06d24b9c76f0ec701343a7876292e319e42f447498e92000a4b7c4350c8925b6055896b800625a602687490f9a1d824b3c76d0f9a1ee24b2c43312c715d4290496186ca1c7a4afc3e508620e5a4aec05b0e9a1f3c3b7495b8ede016a4acc3930c7d255e05d84d292ab073417149538182134a4a8c1db0bb5) (ReplayFast.packedGroup 6 0x12fc0d28b9a975f02ac1694ba797561c842ae871f0502273454d8b87065606e437e8ba6972715745c988b0975b0aec5c382cf0146045a5d5c4b1014612fa5c9c52f0eee0aec1978a9b170e0cac167884110ee06e40518b92937b157c4de4ba98abe276a5d3c82710ba2e4e1d0855b17250e863b683a112b52e96463867d11852e8e04282ec87431d841d0874c974316ec2dc874c973f155c5284b9d8d0e24aa5cdc4af09621d325ccc3990bb52e5e0d9824e972b0c9c54c477f895a245a1d0c4af074212f206cc2ed050a1dfc06c4b93935a160a2e1c5c304752e461d585cc933f045c4cf823a971f16dc4884b8d82c20bb22e1c4af0b861bda5c5c2430c812e2625686f6970f0aec1968b8581560b3a5c1c00f001600da5c0c2cf026a0c2a5bfc77512b52df632f8b7496f7199c2ee4b79890e2dde01e840096eb17e42ec4b7385021dba5aec08716b92dc623a8aa096df17ec30689290cfa24b2195c2bb06552db633e896096d717ec2ed4b69895e12c43a44b678bb6175c13781de93fb27f4252432b86562d960df82cc96c7251424688ee96c318342ec4b5f854e0dea5aec117015e1dec3c24b5b86ca0bb25acc3db11cd2aae1de839692e70da41b389728efb02bc3a9877c90c701e403a85888f5b218c55543e38762000c3d5438d871a117425f84bd01460fe421e83b10f521eb43a485c107c51dfe3bf877096af16ec2dc85b5006212f452183ab01460f8c00187ae96ab14b45a9c3ad09792d463a887b2969f249448c855712112d3616082ea969708fc3214b4988de11e420f4b47869e0ca41bd4b45849a27725a1c48b090a25ca5a0c40b08221ba259fc0d309cd2cf63378059078a177259dc295053206d259cc24d15d2190259bcae90c7d2cd603684750c8e20841274b3388f211d41cb4b3182f6038a597c47907e928b62de8a2c964b2c94596c9490c9e24ea595c949129a250c594c6790c612c9e0bb812c964b2524590893a943f2a8c50f4b238f9a1ed4590c5b70b8d2c3e58789450c9e24da58fc3650e412c7649d88b314d2250a58dc47d0d6a2c66034857a962f019c031857a962b1b3436a863e96270efc20c4b1182f60392023c07b008d2c3e326865712692c3609685269613034c4454b0789a60544266483382021504419497d84be1902423c0c1021520c600888309087015409644df89be0bba41fc63f104219d241dc5dd103b06c440e483783862672419c5190a86208402c4831817620b617182e104da0782414c435085e14641e484cc904b0d3c1bd4823886a0e5a410c63f04ca191a40ec26103bd2066160834f12f920560e08996900b0ae45844017900a005a400c7ed10411fe63f4881c8fe31fd440c47e3901220523e7c80d0f9d1f3640087cc8f971f943e547c78fbe1f1a3e1c7d90f851ef63fe87bc8f6b1fe43da47a78fb61e9a3cdc7e30f351e563f887948067008c019406f85122c1a023c023008d010e0118042808b008c022401b80e600ac00d400f801e01ba006c00d00dd002e005806e802f20fc00b48219052005a40ec825002d20664188016902b210c00b47cf908e005a3e6c83b002d1f2e41180168f8f207400b47c3902a005a3dec837002d1ed641980168f4f206400b479b9042005a3cac82d002d0196032801680c7018c00b40398072005a01bc037002d00ce019801680cf019c00b4035806a005a026c7a70099000e3d380028f271e9c3c9405b8f86016a3abc7c30ead1e3e3e187b48ecf1f1c3b347598f8e1d623a9c7c70ea512de3e584b68ea31f2c3a8478d8f961e3a3bfc7cb0efd1dee3e5877a8ebf1f2c3af47758f9e1e6a3b9c7cf0f191dae3e68794896f1ef425b405b8eea016a3b3c77300b501363b5804c8ecb1d9402647598ece0132001c75900051d5e3ab80028ea71d4c00147518ea2000a585c6570b91261e0168986930b00bc4c24ad98cf2279a569c2fb15b1265617d8ad281b300b406c42a980ee0aa20c8c075032102be00e80ae838f007c0e341c9803e07220fac02f03e90f8601883e087c700c41f143b180420ec2247c02113290ebe01083ae807f01e4247401b803600fa249c0790925124603c8490815b00740564b0780fe2c1a55ac081156927ee01489fa93ef00a44fb43f580720fd21f6c03907d90fc601c83f087e700e41f943ef80720fba1e5c0290795011e01980468957020425544a581021292254c0810951129e04084a6818b009406240c9804a0322063c025018d032e01280ca856701fc15942b780fe0ada0ccc07d0331067603e819c808700cc021419f80fa067a022c0330089037e01a80de81c700d407140e1806a0382101c037040507fe01b81fe81cb00d407243c780520f1a066c02501990ad603f82b4833701f40cd4201806e0802102c03704090f3601483cc879300a41e443cf80520f3a0f1c02703c5078601381e083bf009c0ef4ad7804a2b5a550c44515410d1e014834696131bcc16181c70b912c1e12f82b4960b19942ec4b0382a61544580c05706952bfe219864495fb11f423786ec95f71b9c23886ee95f310cc354863e95ef010420f4af5886611fa579c36b0e3d2bc6020811095df18ec2934aed847a0a72575c17706392ba6330866300b11db63b6805a95cf09941284ac187b62b02142c287050a0baa572c36d15c7157439047558eaa016a3b4c04d0f86)) (q (ReplayFast.packedGroup 6 0x197c615c949185316f437b49a1895a02a4260438f981e0e6415c86fb12861bf448b89a105f6226419b8c19071e0b3a613c4a3083d30961c883f49847128c2d9438f838a06f405280a101a616d443d884510160e3c2e34c2197e22492213c555167d0e3e2da864f0cb601343b287b70ea212cc1ee84e9071e118c2134c19866e29824d0c9431166070c4d04c0f85721c3c60782fb1166306460fc337059930760a2834a9837051c1904c19836e070c2ed893a981f1c4444c8c0f1825305e1a788e0982b0c7419182630695304e15c8a8e98230c741318322981f027c05484d3120d303640c88b2981705ac2d54c09863a0c841498ae6980f076c2ec4c05866e070c6004c0385da2fec1ac876c980317245ffc6f3059920a65f8853b16e6148c414852697fb16a42d981710331273e21d83ae92d3219c006800b0fe11ebe2dd82bd0ded0fe60de8968870b16d433e83850bcd0f860188bfc870b19f438e846507f200c438f89cf02d216d432b8bd70d761db43ad87b90f5e171c2328385087a0f842ab803e97fb1d8c5fe43f98cfa16d432b86bb07f2171a4e7c283139d037e0b980de97fb11940b4895a97f70bb414182ee97f312cc1e984e497ef028415f82ce936b1344269815313692f4e30b8bd1808210725bbc949128625c62de8970900717442e984568b870034007803487370f1453c42f385e622bc1b288b10e3e19f437d88aa8657069412c823a85e700041798bd1163e20f4401887306ca0e6c280832b12050e6e4398803107a0e6c195c32f05762674167832b06120c2c38f89c10372028c0b182810ee2016c3a887a10b850e6e481832f05762fda179c001163e252c5bb835510ee210419782bb05e62674167830b06ce270448281b902c60e6c4ad4b7786ca252c43b8841065e0aec49182f3059e241404f8bf085e70cbc15d830b06ce270417944898cae1aea1cdc77110ee210440384ff0a0623cc44b80a117a61d44244839b16ed2fde167809f17e224825fac9c712392fce202839107912fc629d84d097df0e5423983ec94ff070c53f4a498e3a292433e893c97af01e45eb436786ce2fb6342871e82032fb403e8081020216ca5f6c07d010216c25f5c031005a13925f4c4ff0a762eda5f3c5e70de213825f2c18f06fd2f8e0f78b4c83d317040f485e897932f243204be1899a2f7e1c98bdd888a0f225edc52317b32dcc26a42a18ec60624150895a97871bf448b4825854e20923afc75f0ec9110624584410d752ebe11a8113061d2eb61e98bda972713cc266476f8b6a250a024c0490edd2d7619782bb14010bce0b18bac809301245c98365139a1bf44514049865e2e4c15d8b5d06ca2f0c185872113821c7c0b182f3009201dc412404985760c24140830b17b2016c3b3895b0f421e1c02484b11736045c0dc8bae970317642ee8613078d2d7619782bb09722c7c2ae836516d62e041678b5d06152f6e25984e097b3007400f82d297af01dc3604b4380f22d0a5eac4ad09c12f4e196832b0ec52f461aa832716bd2f3e2828bb6979b2dcc2914b8d971a14825e2c65f0bad2e4e497832f05762f141b2890506121c7c5c98720978b24bc5e288b097270a045c94bc586ca2e0425c836517892f2e40e8644979320742ec4bc7928e16dc49c43fd807a0ff25c6c1770a4d2dce0a180990189283615d82cf06160c24051816316e5121e1b28b9485e700b401782f2865b0aec1968a0c80030004465848717192f0632e881496b70b045ad4bb186aa2daa243c487163d2e3600088c896f3110c2524b6b86522a6254dc8510016003c00687c6890f22fc2ab86fd117506b629788f8800306b400088b312620d3c243475982c2023408b4487929e2e0443d880b05760cbc54d82cf106e24ec1858b6b090e2e343ac4b6b810e02bc3bc878105da058408b4487813e06dc4838b7913ea141447a803d090e2dac1cc840096d70ffc1ed8b6b12852de6269839907862de447a479f82d215544ad400180021dbe1b28865105e0aec19782cf06161c7c39089c1026a021c5d881630edd00060d6836500021e7a40bc00d0f4d1e7e3908b81102e213415d832f0aba156c167830b06121c7c0438b72896f00343f1400185760cbc5c08bc515360cac167830b0612273438f87210372021c140855d022e1e143c3877b0f3e02bc11d862f0dee12dc0008bc10dfa21725c0c2bb065e2e025e2c2bb065e2a6c19582cf06160c244e6871f0e4206e404382810aba045c3c287870ef61e7c057823b0c5e1bdc25b800110ee2f025e1c7210aae1bf447b4bc18ab6157415d832f059e0c2c184871f01422dca5dfc68712812ef604f84d0977710bc25245df8786177a5dcc4d112092ede1e184cc976b0ef4266475985760cac1678759010e2ece3c38116974f2b6c26841ad835a24c4459852f10f6211440582bb065e2a6c5c3832b059e20dc4a781b70372028c49d86fd122e12b452586f707320e2c2ed87490c261d841d388f4835b0d945d3892f035a1c842b086fd121506b60d6871f17630aec19781bf85020c220d6c82f10ca2ec2024c2bb0dee0c2c18481ad0c5e08ec02481bf022e028c1694bb193822eb619787670f0e0aec5d6830a974f0aec19783090e3e1c841408b930a5e1c842ad855d0e3e0cbc15d830905020c2c3bb8bab174e213440b876712b61e1c08b80ab05a6) (ReplayFast.packedGroup 6 0x325615c82ce992704ac1904c91899a135405a8516991f14bc25e4c8d81761352645c73b070a21f2644c12b0a4d321e102822c949b01445264c858586079c50d4c838732175a640c08100fa154c2ab85ab10cd025e0878111012e039263fc4910b1131f606084d098f7107c612842098f30fd41ca863e98ef19941dd863f08f60e5a26fc6f509bd2f764ac8bdc98eb238454888da98e705444fd8013018d31c6126864498d30b8c16f814f18d131be16f8c6d86820d0c02c4c6b85c60b7c2ec85db029e114c634c27100b125d631b826f12ea2772633c24b0d5e19025f6c24b06360a6c320427b84f62fb2632c31d0646054c131805898c70bdc17c804298c311540a9805898bf13542ea82e497ff2ffc2e54c5d894613fc2d44a2b8cb628aa62dc53b17911736010801f0b99307660e85228f87212c006800f00161f0a62cc2b905d5315e0a780c498ab19e44624c53989a0bac17681ef01a62242628c89b1186206445a4c4d921e2f8c46845c3882227ea002c0050b852dde0028b76936b00144da4b83800a2e0a59ec00516792ce60028b38968b00145a24065800a019258bc005162d2cde0028b36906700144194063800a018a01ac0050069019e0028066806f001401b4039800a00e2337c0050cdd277600289dc95d300145744ab7800a2ada4c5c0051315264e002899280b3001402c4977800a25da526c7ad010201f45264c4788a60f22619c50701892d96283810895bb111421b481584d20ad2406c14502592026130824e8ffb098417241a9835207d23fac5570b050fe61d683a507f11fb60cc85ae88cb139423284e28fcb265c40a87e4838307043f2c1bb12d503b606980ec85a302a416847df8d5631023edc6c90b5d082e078820b06fd0ff61ed83ab07f91f561c2801685a3070c16886f313311f46343871e8357063c076415d8a5e1e5437a8a04805314bc52540278a42009623e863e803305740af8720800f0a0c00340098356068c166400784f20dea002c009000e00143f1801900521f7c012802707ab1c441714023895a204200cc0290fbe00940138b65101a0d6c00c87f505c60b94192837d1012063c6194019800a001c00480290fbe009401382e305ca0c9400c801716ca20341ad80290fbe0dec40482a705ee1f6a00cc0290fbe009401382e5064a2d94406835b000a001c004802305860b1437987d50fa200644e0871f0e420df41bd880904fa154c0af81810e7e1bec3f6895b0b621ef43a684a30bd60f543f2479f8252148a011c009000e001401187e306b6311a011c2ed019e00a43ef8025004600240038005004e0b94192837d06f606040ad8add02121f0c069818f000a002400388010e021e7c40647ed80521f7c0128009000e001401382e305ee1ff2014cc4d0fda2d9440680290fce1fd261fc1e505d52d9637c8c3e866b0cd45b2425b866a096c1664c4f84b225aa626c009000e001437e87e2981f13dc269475f8ebe006a3ecc4650bcd00a6014880d000a00240038c0f0e022002014c005000e002419b80290fb2303c40084fd05720094011835b05da033c084818106f91e5e3cb81f498970a6c1bc4c4984960dbc1914c0f987e303c623c6f91019303e01487d9187e143c15c835b05d60024003800500521f6426c8c0f05f61ff63d381ef0df61ff2622c2cd05d608244cd4c3f8012001c00287e294170d3c5054c0f804a008c002810d02222ab60b680e48fd30e943a8479f8faa1f4461f4029800a001c00487e30572002400380050f2a00a43fc4795866e2802014c79506b20d5c19b80290fea2ab460785050fda1f9406982b90faa1f4400c8bf7059a0bbc5fc81a30e9a1e7c4ad83d7167d1e5619b802915321fd2014c2b9066e00a428087e88053001400380090dfa1fb401280290a56281c3ca87f880530cdc15c8029004a135c3f4ca010fd11e565f8879495c71a343b6436d86da0bb40b38720884b0e1c21249bb81ae138a21fc5770a410da62df8986827f0da4571413d887a10fc525413b827a0df409d8139148504f609f813d14850a1615182850d791e062af89ba82331e0408c4c4381460b3a620c24b0c8130fe3eb89c10ea930f65b4878b038d0b460e182d0987701ac1f74c398b7216ec4b54c378b5e1c4c2d54c35895a2912619c2f90fb130c6088810d02da066a616c18f0b15307623a8526981f13d45564bcd82e2066a5e4c4f109a128fe0e28a3e96ef199c3328058960b030417049a180aa014c339438f8c321082107c3dd07be2572058c38f12761c3c05886490bb206dc60c41b984da3072058c38f12760ae437d89430dfa245c387871110fa21ec422880d10162f244a689a105f622cc0f78337054e0bbc1758b771032083435e820f0702033c06a80d7069a0d5c47081b7037219dc33f803b030227742ec8b05168a256c08482650e9a01641c180b10f9d26861c7893b181e0e6437d89430dfa245c3888899179a268447a83c3120d2fee092852697930e3c49d8c0f07320b2c37d89430dfa245c3878711185a23d41ed8bcd05f622cc0f785ed0bd619dc2de89490cbe2f225e6c3db05720b2c43d88451016226406989a1120e0bbc5fd82ed09ca2fe459f81f1096a1d342a989250f3e24c45f8853b179930b637e8917181e0e3c49d83c3120e12b415c86fb12861c3c19b8c2d185f06dc1664c2d8bb2))) (q (q (ReplayFast.packedGroup 6 0x3c3e74d318dda1b9413582b29a5f1e343b24d2d886a33aa695c00f001600344004d29846208bc13382b49a4f01641e284cc9a4b140c67784d09a4707541714d2183ba31a42ee45a5808e043408385a50a2533762b68cdc95c70abc37441ab81a606aa3b5c68f15c5096e36f86d504e508262918521024a10bc02c41c9866e001c1bd82cd04b608240fa876b039117961ad85e50e3d347e37b85bf14f525ae131825286630c4418682c705920ccc198896a9a3b073c2ed4be5854e2f9268dc1cd05bd3466124800c9a2f1b742d64d1585be29741724d138b6e193c3194d1184820c6a687c69b0d3a002a4bac0b5101d013e027897498c3013c6304c63809e318a632c04f18c931a60278c6898df013c6374c6b809e31aa5bbc04f16ed26d602789b4967b013c59e4b39809e2ce25a2c04f16892cde0278b36801b013c006400b809e002a007c04f001d19be027866e93bb013c4ee4ae9809e2ba24c5c04f1315264e02789928087013c0214045809e011202cc04f00b125de02789769a1b12bc25889849a17013c2a1854100b134260608d07829a1342682c765022a1dc2523c5b7148d340e13782e4896f013c00784b6954f013c2ba8577154d2a763a68a9d0ec5340602781db180e176c2298c6899ff0d6c4a64cfd94421bcc1774cfb83de24a267cc5ad0b6211342534c6d809e31b267bc26d19eb054c1a447db84e209bc17346c78d8e1f6a40bc04f001e205a679c14719492bae0be8aea87b30f6424183fe99e3134426a84ff079133be02785450a8e0162676c5410a4d33ae322863f052a093a674c04f001a002c007879a99cf1cc431f4ce582a20b82671c04f07862edc2eb85db160e1154137805899c3155c53e4cdf88e60e5421b4cdd809e10bc02c853f19b7047c2914cd98b5a16bc27c84a6994b05cc6524cd78b5a1b642d54cd582fa1e2a669c125064133461228640999f1a1c4624c198c3a30623c5c1750a451dae3b5878a900b07bc0f881c686730ce4152837a850b1d843b2876d0f1a201414240dd81ba018a666c1790139332e32484810dc9097612e8cc9809e08940214b7988d62de2663c0db00c533161c288c699871b9c660c25f056513a60fc822e82cb1584390816509d132fe34389d2997b013c21a842f024a04ac02c897500c932ee58f88b499731a1c0804cb78c32142c20b4cb5858222d2659c447087132c646e88d7113a1da446c4caf91ae070c44e4cad82f20dca655c5290a42051c0964ca980a61542653c8dd0cae235a652c09b0259328e440859f1169328646388b911862a3445b4005809e002c0024c9f8b6a171a62ac8c718aa230a0d6c1ad1231322e25781bd12d932062358443095131de1a385290a42051c2288550835702a40d5419d833606740a4804102193066020823096af0a6451f4b4d8f2a222251fc04f1699287e60288aa871b1bc41c646b3895a2d5a179c71905e51ac63168a1e8ca3194451f454b809e050c02c45498d6201b435941c18a9201542a5401f803e07021fcc01f07f1083e018820e85e70b2c1794429885231da1cdc66907352cd623e8b34947716f451d49cf870e273a058c6f901612e5e1488b9680f711cc03d48098362202206fc09b01bd300e027800d0016003c3de4b83816a02724e5c04f13952d360068b82953f00540ef4a9b8bb206dc5304a6d8aaa1382535c3c309a929361b28b4c94830f6c1fd487d9542148243cc81d063521d62f7864090df1bcc50d486b80220312433c32f059d217e2ad89da90b7030442cc2f505c521562568a96809f013c43c485186522092427c1b103c1212e1268640901f141c26847d385ea141c0608af08ed3195c52d459f869e2daa1fec3df084d013e027859e87df0ae417743e18b76068c2e442838d261c7c141820a874f0ae44bf425d871e309420f421184ba0aa2105c5b50bd104062da8a32809f013c43c40818e1a133203fc1c31831013e02788670fce1bf442f407d8cee1c7a03dc39507dd01762a98b1e809f01ec640807d00ba0204027885b10f214042d585530e3a01fc645807a80ff01fc43e821100f501fe43a807b0e3219f4520874080f7013c42d81010a0221e202ec04f14da216a028c537074e12f2027c87900fa013c287805d10fa014404089f10b55018632c82a50d790176108805c80bf26142f5405d809e04042878878809f21e403d887d009e017c02e8061149901ee0278101010201fc03e807b10ea2a7c2d785530e3a19dc376887914d6212c285860d0c36180442c886b109e0ff4437407b90f2013c040807d00a216bc2a98a7d148101c60c28a9a809f29ac256884b0972017c02e804f00c201ec29c85370f5a21e439d873f10fa21d41bc818510a201c4192832910aa0c7409580c70e160b82038c35b01a60bc41bd8a4509ca119438f8007054a19f403841858572326a038c071101e1f4c3b08c0305861da43cc876307c2256c1788185041607d2579c68515e50346068856109c532760ea82e480f701ec43a8c8b8e7e21e203dc07b190321f4108c73b10f101ee108885900f621e4309860710d6322c437407b94d612b4040807b10f201442858c81083e2a161e884e0842329ac256884b152e21e44358a85097a281c1cc88510bb6076c0db884f007a0842542c0510e2617ec6408a8499370d6c4bf4c99886a148264bc2c11445) (ReplayFast.packedGroup 6 0x38a470483789c3301b4149828d154232242938065062a04941dd8e189c57002c23a8c889c530dbc55381c9930237fc290400980120722713c94911ea25344a18ab91261388e7138e231175389e15c82f31c4b236c6c78c2911b1388e45a88c51172379c4614e139c26251a07ac0f50451388646c8c7598ea227270fc44507260f1a70ec8df129e0bcc4644c4d989a228a702ce0506e9386e46f88c905760c2a70cc27300b1385e46882f31175385647a891714a6250a709c8f3125e250455c894a9c2302dc04e4e0f929219344a64e058e663812706cd8f11a2233446c8e0b9022220a704c06b15423702703c00111c13816291852102ea2a84700c06d06e5356e6ad82151a9204ac6ff8521069a0e647008dcc9c071d0c37586209c031ccc2904dff95420e4c0334caf995e22d26fec5c71b3937d66fa8524999f333c4614dfb9276245c47a8df99502250a6fbcbdf0a41356e6ad83749beb36ec2684df38b2616543754df1963e24ea1f6c39107d91c4e6e786eb0e261d0a6adc7331ab537be46482b913c6237a6f5c2f505c1373e206844b0949356e6ad8d4902ea36ec29084450726373a6adc2151bd6356a6f6c2b30dd5356e6f6834d073237346ad4ded868e37041cc8963001e002c3e687b50c9e2c8a6f5cdeb068e0d341b78521073237326ddc0991b7537ae1a385211bd31ccc1ba4de7858237962568c28991f241448a84ad191d378e49d890711ea250c5968ab29bc30e144a5484387960f3c00988429bbf103422583ce9bbb112c3754dd980aa015c1a44b0d880a0e441e54215842a33540068b0d1bb6371c6ec4ddb8ba637526eccb0d042a3354006836f154214842a9834d0732372a6ebc6190dd6112c1e44b0d842a3354006829313962c342e981b49b6736cc4a54b0d9b8e01a45868015002235240968dbb00aa373e6db83c8961b085400a8b0d1b9e174c6e88dd5001a04a40be8525154210bc12683c70c8217f430786b49bab0a5c6e9c247036937461b783710019373e5868215069a0e641a38c710a4205f4006836f1b9b154c6e5c72116493716390894e9aeb35d449f4b0d842a2c342e98dc51542371c006817d1b8e1e2c0064dc98e421c7c6bc867d1af9371e14d82930c813716290817d001a272c14981b4961b00541e6834700aa2c326e1c8b31276250c4a4894d054e19e45614b0d961a37060be81750a492c360088b0c9b7f00046dec8e111ae23641c288dc9b77050c0964db98c1a185400088cd11a2236446d8ad911b936be6d788c6945f245c4a18a2f11e936de20884d09b6b0aec4f14db3928223cc4a38db195b224526d7c8c31176231456c88b6842b08546d6c06d00d60dca6d5c2a70cf236a632686bc9b4f04340878149019536962de85e89b47240c256891299f733ec4534d8f91a212b44674d619ac223f22f9c5750a4908560368215183a0c642f985d30c2217e46b845f3842a00542f98619079211146c74da192921ac449d4d9f9b3a35ae5518d6a9b3b24d4486893311d628ee1ed8a3a9ad7172c35888c5038622b22f9c5f3042a0d346b58d9f08ea31c44a78d9d0c0a36526cec5f31b3e11d463882151ad615a4237847d00da00546c580571b39367e10a85f31ad60054290842b086636761e486031b370d346cccd95129d365e6c9871e9b2b1c7c5dfcbbf128d364e49a8687126535ae60e812500d600542ba8963085611ac1e48411082a18743808d6b1b231cf42d44d6b80b2066c2688a5d012e2dcc0e88c6e8be70854036806b1b220de430785750d4a35ac2f94d91868e363e4b18d649b1b01b46b84d8b856636263a186ea9b0f18546b84d1b85ee346a6c2ccbf14922c926c1c2f705bd32fe4a6893f128a24dc4898d77197d36066bc8d7b1aff35f41c28d639ac624326bec9290aae243a6bdc8b31276250c3b4c769119535e64a689130aae24b251cc9431252243c51c893c945b253449f8a2d128935de49f83db11e135d64bc893c95472a8c49a85bd126535ce1c288c09ae3080c0da4d6d9ada245a6b7c173036935b64988029120d323e4828c8f125d35ae2e9806d002a1484291870308560c641e38d69836a185c1014215842a35926b3c9150aae24ba6b2c06d00d60de26b1c557124d358629789269abf0b7c17282f5018d085637c82149ab70d1c29042159ab6174c6af8c1d07860f1418c8315024a1bfc31481b500b208541394d5f9ab6174c2ba806d0dfe357c30b8203036a0c642914d5f802a0f1c22285209abb0ae461445f38ba600541e384450896149423f831907e217cc0da4d5b9ab60c5460e4d5b8aea1cac37f86230c4210346ad84110b5231da6adcc1d077e0c640928059039609cc10a81b49ab3102c6abc44b078d355603384b69aa704940a783209aa326141754d4f801612da3eac7d50f69353602c842f166d352e320866115d2334e6368cd282e70a5c1bc409b82e6026c0724aa98a862aa21b0c74d06c10d8e30789d886c30d841b1895a9a6700346994c8b93322eac2618c8b0979352660e8aa10a4d351e37586e50512097c30882b297bb2cdc5748bdc89d3073427449f3894627ca69dc4ff1a750b2616486f69a8b13dc63e4d4383ae0b9a3afc18d031e1d7a6a0c75d003534fe0608c0e9a7b19345274d3b8bfa338a062c4d3160e031269cc4350c7d34de19b837c9a6b0a343754d338016)) (q (ReplayFast.packedGroup 6 0x170c10a845106e600141c983911c0a391c1de8d9b06de1054007846f093614a40a385508b870dcc00285c31c0b0e4c3228dc712b20c64294817d1c09170e2e18e398732376e49c89470b6e38fa2e5c36f0aea003a2e1c00507260dcc10a85c31a1630ec10a85c307320dcc0028393072214ec6858e470b96366e3a18e6b06f1172e1b78415001e1b8423786ff0a522a8c18c831504e606dc2e54c3b848a19122e1c21508a20f3c3018373000a0e4c1c88ddf082a170c294831912de366a368c25b04e634d43688b8f88fe003a2e1c373000a0e4c1c88ddf082a0e640be8e391b8e256434d800e882b0dbc1b8800f0aea1a9423f400586e6085422885c3000a132c6858415171e39b473783c30bfe39846d98c3b09db0dcc10a845100da376c032812b013a13b453b4e6f842a001420a8451171e39b41b983990792182c685834d1cc239ba738c93b14e62532737cb0f1ab539b6308861d0791399e488855712552e3e7338415042a0014685853b06e611445c783c30c521c0c43a8e6906f2391e0be8e469cd301b40348ddb0af629dc0324b8f842a0dcc0028d0b082a14ec733834d0732188c3818b8f10eb091443a4b8f929e372c71f892f0aae2e3c4864e67842a001473485f9078614ec20a85c30e8639ac3828c3b9cce30ec1bc4e6b80da373c69a40df81be13ba734c21508a20f24301840d17e61054002853b0b861d0c69a87051ccf0de40bc817d09dd105610a80051a1614ec1b9845106de0dc420a83c31cce17fc30884ab0e020fc46d98aff1cd5399e1b982150b8600141b884150786011c29d85430336132c22885d31c5a0bfc08887011cc70d347314415842a001429d83730a860dc40cd836f1a16132c2e18451069a0e645f983c9082a10343808e6d04da09847338e690c16072c7208e6b95ea39aa733c61d1cce0b84190830301362d92736c7011c5a39b257ac5750d5a2bd2736c37106de0d347338e690c1639041228aff0c821ab4735c00b0fc539a637f86229ccf187417f81111cc5399634c86409cc724544648735874e225a002c2150b860dcc4fb89fb080a17f430b860f0e6a0012730cdc7048a19043228e3d88661ad2002ce5f1b8e32b400284330c8a0c6429440059b8e1c14277817900091cd610a89f713f6183c30b85fd06e6114472f87350a7e38f402c47358e6a0dc41b78551024a14a42198d4e9cbf251c45889411b56252a72ec679149d38c60008e17913a22d446c88d1110607bc56f4d559c2e245a656c5190c7e11f435a45c3898a170a1b9c37306e91cce51b88d086e70dcc10a87350df21cca39ac5190e6a18fa399c21506e635546568733042a27ec2fe86171c61355600984351aa916462b485910b1e34d40074e5b8a7e01626f4c8e5121624444878ab912250dce6f483729c9b01945534373842a39341b94e59920a292c48a4e558e3e253a700c15102a60b921b9c3751caa0dcc38086f90dfe1ccc1e18db286e7085472a8e470a760dcc7008dce86e7391c1b9829b051a1cac3754e558e66174c10a89fb0bfa185c72a4e57836a019272ac451170238c61a68e509c0b11f400747338e66085471885191c0a05f41b94e319c620dd271bc939128216d471f4aff84862bfc0064e31842a1ccc7188e37076a32b62658d0b0e622e2c6738dc70a3a0dcc6568e53813a018a728c8df11622f8c4a04e3188a238c269ac29b1a6938c65ef8e3107911cce39983749c8b13bc65285288e671ccc7224e4f961e171c46b893710a222a2722c2151c8a393600983931aa93916723821508a20f2472283729c9724e4724c6b1128d391e0358175154214a2722c40d07320a6c146872b0dfe1be43758e41954638fe49c8a73129538a65878e289aeb35d44994e398aa60d346e54e37868e27dc718c0131aab35542944e29869a356e5518b250b8e365a6aac14702ea04b210ac34d042a356c7188d550ba6371c71483bd19aa38dc71c8e2b00ce38d271cce371b8e2604104852300ce091418a864104e61b442f786b49c6f1ccc71f4e299ab635546e38e31042a0d347208e3702fa38ac71c83b71c5138e671b817d1c62356c6e38e41042a0d3470f8e3908fa003c71a4e379ab635546e385d31c62085464c89810a421e2c71b4e418e6638c41b88d5b1aaa371c2e98215193226042908e3780ce10bc5c084b69c5b31b41724d559c8a38dc66a8e311c8238b47158d5b042a391c1da87b500ce1f3c6aa86190c0e005c1c28c029c8f2f7c29383190c89391666a8e311c8238b47158d5b042a0e6439a857512b238e45ef86ff18061ed42da87e30c3229cc00b4e439af62532720ccd51c62356c10a8c9913020824290824517be3904320806500ce38ec25b4e419ab638c471fc2091c7b091439886409c6f38c46ad8215068e370464485211c6e38e439a847d001e0f2c03387e31c77186430386b49c73190c18c85269c6f0a6c4ac80649c6b002c7144e099c3e38241e34e339932174c290842f17021f8a718ccd51c5a0dca717c5210a462f7c6dd8db69c5b371c6ad4de19272253c6f089408b97172c49c4e0980ae33aa702c29b0c7d356e10a8d5b1c0a0d3470483bd1a92072409587331c531f3c70cc5530e41382610a8d5b0ba6381470c8e091c5218342fd86150c26387c1bc8c8912c6003c60188170f9a36ac00b4e29842a356c2e98e051c32) (q (ReplayFast.packedGroup 6 0xc3c185827f047510fe08f805880df01bc2bb840510fa1bfc03485d3087e148c22281271d16018c33b863d0e0206d46b881e50c2e23cc4a0891514df0f6c2f6487d8aee01ac43e40f58aee01ac21f8523088a2a8434c8e8a80df10140028e33078a0f0c037856b0a4636ec62d80f512ca3aec00581230b973abc02c40f58ad6148407a86ff1b6503de46f834f1bdd03d62b5873d1d8e1a6439b406f880a38cc1e185d3000a172c76886ff0e0229bc31489650e8e3aec00586af1d5e3a4c3208737172e1344037851f0a2e03dc07a809c9d773aec25b4ed19c66172c4b28dcf080a174c34c86411da2148c3948d469da31a6432085c31d9e3b4459e45cb880a38cc1e185cb080a38cc1e186110bf21c0476bc94711e622c44a089150b7a3b561ed8a209d9323441a78c4c9c673b242b584050dfe148470f86170c1e38cc72f4ed38c2e0dca719c9651d960f042918e330e4e170c3208ecf00b23b467578e689d9f014c0918065049d3b36485852f11ed38ce4b280050e6e1abc005800d1c6529be53785209d97387c7048ea900193b261cc8701191d3b1e5508e290aea1cda762c61106e53b064588eab90322502697cd2f038d38e60f980d5041d302e29789288ffb04b468c847d0a4910163fe8e47080a15b473a8523082210346054405880a1ff47608e391bc13a6674c88fc9d273aa421785c30c8208fc7494ea98c7e0a543224e399c721ff47628569080a391c7548eab0c5610441df8ec700163a52763c6ab0b86190411f8e9309a13b163fe8e470a4238bc1a34ec392c2235a760ce470ad639d42908523082210341a385ab02d638ba75fce710cfa2c7c46e4e71963e23623eac00b0fa91dbe49d876f1ce11f56601800d0faa34ca75ec23f00ca07dc0da4ebb8d5e3ae62e180649d6f072c0da4eb583362d92759c0690d6a3a2a746c521086613447178e8d00d21ad23fec4051c721ff47558eb1873238da757c6af047e1902756c12700c53aae3058af91d522f7c1e48e750c7e33b402a86ab02ee39a23fece39080a188c7548eab0996342c37f86231c3a17bc32082630ff93aae71c84050c56188c2088ea90e060efc75586ff1c3a134405d80c30bde2c5c5c580589d5738e4202862b0c46104475483bf09a217bc7464ea995f227dc1e6834700ae19145c68d1919d539b61cc83471cda1482753c1d705bd3a963a085af02d60662750c5670e093a66481838511fd39de37f86209cdb15ac6474e39880a38e2651cca31a9239dc2684e2988ee2a82389c32f061d170e68c8640880b170c714840508a227dc2658d0b1c8e0f24736840d0c063a6403487131d42147431e8e971d46018c04e882d01b60c0a751c1d11ae13a8674e8063024e14a474fc17b01393a7612186448e271d0c3894e998e861c4c34e8d0f0d363a5600687e28e2725f437544058b8638a42028e6d0c3a015402b8445079639d42938e91171a2c9c0088d0f0c86093c268806d055e37cc3894e8b823e049c7458058880b170c7148e8f0c0610142088e95171a0d1c2688e991d3715cc3824e998a46050c65284ef0e093a567148e950d3a343c34d84b69d2b38a474784111d320efc2688e9108663a5274cc3470c7d3a5e00088de9d2b190468c8e93047e353a749c059049e02e40324e918a4239dc2934e8f97be189c34b863e8b87170c22886ff1cda0dce1b98e508b87170c30e840d082238a434c863f0c8210bc1a384d11d1a1ca4375828919813a362918e2f0a960264745cb8b00c53a266dd82e4996b0ae465a4e87922224ac73989cc9cef05dc6dd44df89be17aa714ce291cee3a162a98e83929e3a0658f88de9cff39bc4a74aad822220c4556810c9cfb104420685a89cf714942d5816b1be939e61aa88d69cef38a473a86030c3a0e645928e211c92364c4b04e7597be0f2422885209ce70d5446d4e6f91be0d946cc4e6b86060b82734c00b0259391e29d89f69c531bfc6adc3991c95328e2908e2f00d62a822e1c6ff17be0f241e5862700aa112c2288ced12c610fc290812d00161a9c15784ed8e521baa1b9c34f11bd085665188be800b08542288373000a13b41c98e051c8e170c2e983b70c1a17ec37c8d5b1c520de271fce3f0cfa19ec49e4e3f927e1a1c4a24e29869a366c18a85290dfa154c39086d09ab70d3402c81250a7e14a470c8e268b870dcc2768e05000a0d341cc85c3161e1be437d8d5a8b870dcc00284ed042a170c29d8e051c8e1be41bc87071cd5170e1b984ed1c0a001410a845107320f3c30c85c295ff15a423f44ed800a0dcc10a8451082a13b457f85d30bf62e0468586f91cc12bfe276821508a2001420a837307322fcc1e683c91a1610343038e6106de0dc457a8aff1806002c00b87b50cae327a276c0051c8e1be427683788da3250c47a894d122e2b644a444ed86e6001410a84510da2174c5c086f9099614ec2768e688da308542288005082a0e641e485c38c0e1be471445919546171c49a8937165224ca20ac60d0c320f22002c0050b860ef41db85d306e638147238393042a11442958399082a164429f80590b961b4472c4d9b85260a3413946d18ace14a418c831504e60a341bc45cb8dfe1c046d94591869a154409285290aa6172c6e244158b86174c1b980051c0a391c1c88393042a114420a853f00b216442948319062a09cc37086d0882b) (ReplayFast.packedGroup 6 0x3c7e6448f1d98e21f8a78dc06f000a36fc27e8e4d1d4a1c126ccc35b1b31393607a860f078e112c2e9806f1912148439785750e5239343758d47001a3c6614581b49b2315ac6c84af58d32353227ec06f0ba600146df8c8907323c3c31483c700aa112c57a84fd1c263b7e63880671e2913f63a084fd0b522ff42a9856910b2027c76f8f151e2f38fc38e4f158c7e3aa435a4af580de00146df8c891e1e0f1c225870107e23c547098af51d5231c403184b69e2b00146df8f138ad61482788c97112813c3e2e983c118da38b418d831d0a963a4e12087e29b7f11141a38c6d0ba60c6c18e8e2d0256152c12282411bfd34f673c8d9680df01bc37d8d3c9b0b00047498ebf11ae227453f88b49a7b01bc69e879b1b7e186420a8bdf1b092c660368b189dfb1ccc74387d70d0e35f26dfc06f1a7a1e6c6df8bdf079236162288efc9aff2c9465f8d7f1b093bf63868e8d9d221342727c06500ce018c3ea4dbf80de187c77e8e4f0f3636fc0378d3d1d1a132c6858f0d8e1e38cc13682e09e170e1446b4e8d882234f42688e171a7a0efc037841109a2030c02c80bb1c9e1e6c77e8e8d0dfa2c5c58d8b8a9c9f01bc69e879b1c8e14045f88e4f0c0e3bfa784c2f31181393e0378d3d0a022fc43cd8e471c9e186477f4e4f80de34f42808bf10f36391c7278eff97be3a42727c79b00de34f42808bf11c8e385c77e879b00de187c7278e431a7a0efc2808e4713e23a323b4c7691165393e0378d3d0a022fc4061879b1c8e31f42068e158e0e2ff269ece1500de1e6c1e586070c3e18641a389f71dfa299c69e4e1580de1e6c1e586070c3e18641e689f707320d1c02b8dd91dfe07840d886451546393a3fece15120d1e6e03785d31dfa1ff43cd84cb1c66183429d86150bf6314470382f311b23c1e46e8f018cfa1f72759cf031c7e1cca719c70f05c5388e519889a8f37388c3fe83c500de184c30a85fb0c1a174c77e879b1a7b3c0c69e8e3185e6230c40c889a9c2f3a446a48aa100d636ea69ec89d11b2238446e88db0cfa34f23cdc6fd0f3614242808e308f37009c2688eb30a46129c02387070e1e1e6c628857b02e205ec0878e1705e63c0a3cdc0271c6616cc0a48199016a35c43cd87ce9c471ff403785fb0c1a3bf47118a671e0137d6253806b08de37d2782c93d103222b2780cb8d1e01299e754802714cd388e0378efd0ba618342fd86130ffa0f147118aa100d63c02781c8e1181a250a780cd491b761c342684e238866129c38686fd0e0e1c3c2688c7d05be030c759834917fa148c1318b1b0c811ff603786130bf618342e98efd170227ec3fe86131c3e27ec2e986130c2a17ec3068dd91dfe1bf47118eea9dff3a441724efd8df201ba658ccb111693bee49988ab106e230a77cc93f10a222aa77bc81911513bd646a88cf00522342779c81911413b4e60588fe9d8b206445347f58a5e24b2202c2e505be0be4063406f80de101476285f90bfa27ec29d8ed311e6252c497848d129e14ac381892f0fea2452769c6ff1d8b10147628ed29de320644584ed398b601bc2028ed31dde0f0c380839911be24547788611069e3942778c94111e60f6c497894b091a0fea512c2c114493bbe2958eed87321c0472c4ed380de0e64380853b120a24542958a4a9a1f034c5ad406f880a3b4c30885f91a1e01bc4a7894711622a444a04eeb9292250c45981ef0b7a28ba774c50318f93b9e4a088f31dcb241452989149dc71c8473986871cad3b7e483877f09813b4e687806f1da53b764b088de9d4b159c29044fd8e82159c29285a909fa3a92769c94f11be251c4a583650cf63952767c6171cbd38864b08e209d7f237417988c69d27236c17988c49ce335f47384e5786aa23626f9cd67129d1dfe3bf89069a333afc38e4d0f9d26101468c802700de395c2e98df31b9e343a749c4051a32009c1e2806f1cae174c7048dcf0c2217e403482031c122e343a18ec70cee18f474985230ae63aea749c127036a018a687cd0f0e863b1a6f9c0271a1e19042e18df31d9e148c76984d11d2633a41aa8e349da716542c98ec69d9f3b3c59e823f1cd137ce01385c30c8234cc3e78e93051208fc2688df3167a3b2e09185229a1f1a7468784b69d8f351c3204ebb929e1cce4b0873311a938262b685231d1605ac36686cf0b5d34662028e570c1e387c704863f0c8a1a6c5c68d189caf01bc20285d31d76395c2fe85ff15f23b1c68a8e1c9d8f387c5c68eca9d4315b4292816b0b5d395e0378ebb080a174c1cc8ed30c521ff41e280271cae3a8476e857b1d8e13ac00584d11d5202e474980590c7a0a3c1394edd9cae148c763800b02463b7a763cd711d8d3a866f784a71d423b72770c0bf1a493b763a08edd0a0616a272bce331cae3b82013c433004d3b4e76984049ae334646b8402588660092770c8f3125e25044a58915091a2902759ceb31b753b7e02c823f055609ca76ec7410a4616bc0a08ea48ffb387c1e38e090c7e1914754805500221ff403586b49d770c942028ebb0bfe237c458882512953b6e69283029db319dc768c8df12c2253a763c065096d3aee0378c5a9caf01ac75985730a4538ce6f7856d1d66148a3cdc79b05e61f1a6f7c4330ad214826b8c64116ae395c35a4c5b91be25044a7894b06aa19f472a487d8a46149c2ba8aa084ff011418082288477))))) (q (q (q (ReplayFast.packedGroup 6 0x1403780f50bf638545334a39800a01bc56380f50df203d4306806f0c322f7c644806700ca39d45c68ace81eb03d403780051b7e397407a806f000a2b1c6df806f000a28e272ecdcb088a394e6e5851f01f60c8c122824b00b2053c3f18e9f1c5528e670a8a389c9b3c5470ac51f0639375e0a7809c9b97149c18b86449b8b15dc0958c491c5536fe07a806f0412091429181290a4210cc002831b130209b43f18b4516760032691c9f70fc52be60fb829c947f253c72485948bdf0ab427640f581ea17bc6ad4591961e164207ac5ef0ba62be451f861101ea01bc6918b71171a1c14752856f1b9e1d0c7944d97824a0d2a07ac06f01ea348c2ba856b0e5236366e78f289a4714846ac8aa10482363251fc06f15f217bc69185d31cbe185c58b8d590aa62dc42938b8d024a01641e28a3f1ba615bc7734a3f83ee1c142b78a3e9ab314842918445024a0162691c06f15f2174c2f7839910fa1c040948d230a4215d42b58dd3001a07dc31483c3191d348e43e81250ba6111402c8b1793ee2c360f289471e22252a57cc06f03922dc451c48758c06181474747f593021f8a2f7c7f500de001443a85ef168921d63fa806f0fbe1bfc57c800510ea28e4222851f063a0c8c1318059029e2b3c0bd8e52959f154c52ec7d71a6528e664487e290eb1fd4037887504111fd63fa8399128e24e43278b2092f3374c0fe800c8feb01bc2e989791a920f14094812b024a01642f887f513ef09040da47f580ce1fd24bcc5fd00de174c1cc8e1f19122e3429087030fea15a464747f58be2374c3f146df947224fa315c9430a2b23d448b881111310ad63268632820b1fd448140fb849a0c8a01bc06f000a00dc07d84510996342c07fcc6d159e38b207dc0fb0e1a03ec37d803709a202ec15a806f01f603fc00281051cea1be437e8b1701f60e64037803701fe0ad400284d1020a39d42a98bdf0df231c427e83c900ae2e342bd806d08fa14522cac35b1b2d145630d87070566375a27ecf171649041605d80c301fe1be408242b581f61bec01b80fb0a022fc405d80c3000a1be4774806f01fe04141e4844b1c2904161df861918da01646888e4e81ff174c1e2870f18dd03ee037803701f61044264810517be0f2473a8c8900ae112c15a84fd0fc62e3407f86ff0a2e17bc2bd806d0a2a073442c45159b1618aa27ec6271e3a13f40e687e289fb189c42c85170ae2365215ac03701f6104403784c9020a39d42b5894f0ad6154c114c35b1b8904162e983c51c5903ee01b84d1018613f4002806f01f6041405d85951cea154c5ef8b8d073208a403387030dfe15ea114cc710dfe253c1ad8dca820b174c1e285ff14ba31ba07dc03709a202ec3f1806f006e001463e84d1018602ec07d8105088a0efc0228627171a0ad41148c7112c6365207dc2b50ba60f1459e8c6d01f50ad615a85950c4113f601b84d10176030c63e806f000a13f428a89790c062f7c1e48e75171a112c3f185691e5e1b7c5fe4979800a01bc01b851509a213f405d897917be18ac73a8b8d0ad21f8c0e681f91ba525e626884fd0176030c1cc83bf18da016418d8245048225e228ac4d109fa02ec63e851513ee2f7c31380451cea2e342b487e304530734006824703ee0abc18d82d9045127de26880bb018616561df81048a2b13f405d80c30c420efc6368059063609141208e4f0ad6072227ec0bb01860ad61e2810598da016407dce93063500de0378005006e11444fb89fb18da184c18e812b1e1d00de002806f1b7e322427e84111ab20f2c1e3805701fe00dc2fd85f90bfe144c28a82b71e460ad437f874101f61f3c3d380170f9a0a9c33d8da881f703ec2d785691e5d03ee07d81051a450ad66448af91c9900de03780051b7e13f420880ff006e1c3428940ff89d6148201bc4fd08220f2c2e9806f000a36fc64480370e2a143c55b4037800a01bc6df8c8909fa10441e583c70ba6015c6ac80370fc63c8c29085690b2a3ca201bcea50a2a0fc4644862905ea216407f80370fc63c8c789854915fe00340fb8dd2806f31c47548037056a08a227ec06f000a36fc644839909fa0f341e58ddf161a015c73e86190c3e181c7508e5d1c9e1c0478f4e5d98e22a8c58785c71cb93cae29789009cbb2c3c49989371152397449a4f1f8ff21fc401488009d43322437c8f231c9e31c4551854915fe1f541238e35056e38fc6ba829d03ca17a273ec3991e563a8427e83cb1e560f3402b806f000a36fc6448f231e3e3cb4305860307320adc3a08e7d0ad23cbc4bcc7cd0f6a25e400b4f2f801a07f412385ef05393cb67528e6c9e3f01bc0028dbf1e3d3cae27e806f000a36fc64483990fc631c47254f29801a374c59d828b0dd536566ca894e9e4f243c4518cb912213c9647f88a1197224026cac35b1b293c8e094856d0a4913f603780051b7e13f430685fb0c2a322437c8edf1e4338d478dce3f0fb93c66477893d14de244271ac9431c1f253445989491c1e397227ec06f000a36fc27e85fd078e112c37f8e3507323a863818c8e9c6b174c5ba874100de32242d48ea10ad217c478c8dd300ca0d6c71a4dd39ba6003278cc7cf1ba634ca726cea9096d13f62e9806f000a36fc64484fd0c1e18441e380570896393478d8f1f1e4214842b78f190d6e2cec0324f198e86351c6c586eb1e320192790cdf31dcd) (ReplayFast.packedGroup 6 0x11441cc8bb91a2e2fcc6c28393147e39126c2c03708a2345c6858005073201bc632851d147f30ec51f4d17977200dc29d8d0b098a086c22880050ba618441de806f194614a409581291a2209040da82030e8601b46c64d11807200d42774ca38a3a31925dcc037164f14ec554cdf31ae128e668582451a161914303c51d1821180609587e289fb183430c83ce843713f437e821a89fb13f437c821a89fb180410d80370aa611445548b27163213f41e78607195a28e227ec21b0df62c9c01b8d0b155218042a98399163613f401b851912b2190c122806e964f2aa4300821b006e14642a984510732391c29d8d9f079e3aa430384fc9553180410d80370a32154c2fd8aa9163618fc51c4aa98436184c2fd8601006e14642a9853b0ad23c5468b460184361be437e8037043618342288619079e14ec68586010a3600141cc8aa918221662554c037043618342288619079e14ec685861b082a18044ac896f0cee09143998f029087233444f881911d920b658f88d48437210c416821b07322c9c5548ddb0732323c1db87031c252aa65938bb90ade373c2b8821b155200dc22888430aa2054c28d8553000a3a0c2b8831f05120a546c44bb9806e210c29583991cb12c9e1cc80370a56159c72c8843905a086c1cc83bd1bb600dc421853b1a163a142ba8aa71b9e3672421c0370a3611440028c64905b086c01b85191d52009400785771b0d164628d8c6488df0904191421b806e1144002851b18ca01ba01bc0370726086c29042558a020aaa10dc21b0df216442378037072603d410d800504a91826063882c84ab18246c28393073209545dc806910850ade5518dfc84ab36141c98015002618542fd85490a4e2c9c0298255056e3442304c39300260ef41da8609077a14046514d858aa6367c51c4aa98ade15cc00746098732149c5c68e9119462c9c4068aa90e2a182459282e11b09367e2b4856d001d164610d86f90b2200dc1c9846f01ea367c10d4bb98c0e2ee26cfc55314712c8e795892a8c1318246bf4a3987322c8a2c8c037072603d4002821b0df2159c23785530b2228e430f86091a2f3c5c3fe4a3987262e342b4800f0df2149c092839914721bec5dccb251aea37342ca838519fd28e600a85fb077615241008059047a0a744d9c269063516461cc83bd076a164430484fc8b231bec312446f806e0e4c07a846f04361864300860d0aa6004c2c883cf00aa2c9c43e84ed1bc5164610d870d0b21166677e8da08b23086c01b839301ea11bc3068ca288df086c306861908de0f3c02b803707262e3437c85910dfa186c2bd806d0e0e28e2237c0370726149c09283b900b2086c5c686f901ea1644300860d000a0e6437e8da10e32180430d86190c1a15ec6cf8c6d0e0e0c6c12f846e8b2300dc10d8591072615b430c860d0b32210e42185268b3314047464591806e15b42b4800f04361cfc1c98527024a164400286f91d52180430685670c36186400a83991772166468b83cf00ae06646b382f9105a027c6d085951e4a26cc7934d6786960c6a68bc73f07320ee402c82ad0dd619dc0cc8ee91b3e37ea5dcc3930a4e04942b68569001e1cfc3068bb91bbe1c342d94bb98e7e180430d80150a020ee42d9805904021b843678aec843700dc1c9821b0a412b3e46f8d67163d17be4068e888557345c2d5421b806e17bc2b8856b04361bfc6ee8621076a39b210dc5ef0ad615d401b8393171a003c2b8801501ea0aac0098527164e014c12a814100aa3a440028399159e086c3018e4a84371a9c1e784b91c760abc14e82190436026c0838517177138ee37f86269c4f0d3c46b4acf876e17e43088ed68bdf0aac74244ed9dc61c72155c0371b0e15c42b58ddd055639b41da8e76855700dc1c98527024a03d46c385710ad62e342ba800f1b9e1bfc15543b3866e1632155cddd055613b41d98939128e25044798acf120913b635385ef00b10aae6ee86a7076a0ee43138059055613b26eec399077a323a6cec6a70bdd361e2a98d718fae253a586c00f055608f4586829c9a23080414e4acf8c9e2aca51cc00f056611ba2c8c2890b2111be237847d0dd5164611e82951bba016207acb8d004e3aa4007403781ea01bc1cc8a391a2200dc290852303923564211844515420c5c37d826d082a01b46c385909493367449d403781ea1be403780f51a2228e45b88527159e1bec18b8553073200dc27e85530ba617ec30a81b503ca28b65168a491c6900de51c806f006e03d46888b710a4e04945808414959f1be45b88d71159d344651c80f500de00dc0028e27039234446ac4e278df22dc45c68553073238ec567831b048e00342b48b238df613f43098f171c4d2b3e5b88c8907321f3400b864d164632243e785fb0c2a2b3a71dcb71171a0e6430686190c3618046b8831b048e00342b78dbf9b3e2c926b8c6010c3632243e687cf159f1ef454887a6947303d40378a391b7e26042908523041204a418b826d0df2111420a843300de2b3c4bc8d70959f111420a843300ca2b3c3204dbf947201bc6e58dbf000a01bc01b851f068e2f7c20884d11c2b053c60a4dbf800a01bc07a80370c26372c70f851f064609143868c15029e26d251cc06f000a28e4104824506352b3e35a8e3b0bf62f7a51cc0f50df228e4002806f158e03d45678e1519121bec7274acf9472)) (q (ReplayFast.packedGroup 6 0xacc35284950dd511b6308881d19f2099c13681d310ea324c43c836f06e21f8c00786a508621bac2368aaa9b0f02cc1814d238e4235f43e88e6699fb0c8c14e8129001933e60028cfd1a46362467c80251b1a361a6cecc6d063936366e3817d1a9d3626638824d1afe10bc219864103a6016435a81251b8e03ea67ccd8519f21f8a6c3c0251e2a10d428c842f1ca6393267cc12b1ab626042948e611b8e10bc219805919f2002a6c2c435072e18fc23d8f149aff31c412681b50866190414c86b49a47348c4a74d5d9a1613521f3c3e7072d348e67e8d230aa63c5a691cd230c2e33f40028d5d0bba073c6bf89810fc636062918521024a10b402c4d7f9952384a6aecd23000a07642ee4d5b82562604608831d0a52342c6548153088e154269ec12500dd348e67e8e5e9867135461984cc92bf257c0334cfd9b2a31046518cfd1d36353a67ecd951882328c30880051a9e04a467e85dd03ba0754291852919ba342c217843518ca15443f18cf982f233e267ecca31882353c2ee8129103a191467e842f0412207467e805902a60c8267ec26d064133e60a8809c997f32a41044c418d3a3102654c53d1cb5328e219869b0c7d2fce29d84cc97af133426a80c10a2d2ee6008812b130202ec2a4854103ba38b25c7ca91128d2c9e6088d0a959f09b46854abb8862019a4acc431001d21d602b8ca88c0f155c3f845f19576351a2a4c529088e31b427ec31d06420a4c128421b8ea21e72037c26d069500160b486fb02d21bfc0024037801e04a4294400582d2086c01b8451000a13f40378013072614a40a3812d02d61c0c2a4895910ea19dc2f8853b1d7517c66ef83cf18ee10443a085b08ba70d9472a454988a21c0c2a4853b0b332b3c4a7454987320f3c3018dda89fb13f40b480370e062c9a27ec005006e11440b4821b07320d1c1e7860318ee14fc02c8c3b1bb5001601b800509fa342c1de806f0c0e00dc27e8169077a01bc68585d3043614a409585f11a4513f60b480370a560e643818e58882b34f449d41698b321be42a48415006e11440b483cf0b32187c27e83cd00260d1c10d839918ee14a429f812d00d63c545c78b248a93105401b845102d2166427e83cd1bbe0d1c5f9821b000a0e6463b85290a7e04a402c8c3b0a9211fc007823d0a922c3c5518b251c7e35d42f481e5053a0a7c2e386bd126d166620a8169006e11441e68013079e10446ef834704360e6463b85290a7e16645dc812d02d616c439e8e369773001401b8451082a05a41e6821b18ee2fcc2cc853f00b20d1c2948399025230ec6ed8d850e7a003c58ac6a70e6d166601b8451082a05a41e6821b18ee14fc1a3852900260f3c2088ddf07321664096806b02d616c45dc8b151e292ee67378b248f370cdc4644599806e114420a8169068e086c63b853f00b230ec6ca41698b321be401b8451043610540b4879b0726166427e8615002614a40a3812d00d63c547818b8f9c7e3882586c70d0e0e33e2576c1470a5128fe2aa89868b33105401b852b1dda1662360c8a3121e24440f78da48b3305a43cd8e7f1db225620b4c1690df205a420a8eef006d05a62cc8415043600dc22881690c2a184c70f8529028e016461d8f208c531dfc31545639292232c3bf8d5c84f731b42024169806e1144002816900b204946324169800a00dc2cc816917723b3a0b4c415006e14ac1cc8e59000a00dc10d841508a2014c2a88e1f078e166461d8c1102520e442bf84d90c5205a471f894e82d315244a787d70e3e33fc5868bd70e3e05a422c847f09021b0435d856304f619343e288390eb5166620a821b006e1144002860d0c22183c2cc8e1f078e00541c88c651b0a08040a38129001e016435382ad15d9166620a803708a2183c70f821b078e14a40a3855100b20e4400a8611000a08042cc867714731f744a745998a5204a42cc862115da003a516cda50bda0f6c477462189362bfa2ccc6e1055a2e3a20ac6210df21052255c1d705c51056310821b006e12ac37e84150a860e642cc806f00260e4c1da8529025a01ac78a8aa3197e29cc52445998c4200dc22884ab0dfa14ec20a8d0b099600141cc80ff147235fc592861f1b023c5a255c621006e14ec20a8d0b0436114400285d30c2a184c1de84ab00de2ee42a48c110256147409486fd07e2166423f80651ba6079436f8e35145a38fc6bc89711e3116662a483f108fe34cc0068c031a5638fc3e589e70f991056310803708a2183437e86190c3614ec68584cb000a0e6420a859901fe36fa20ac6210c1a18645ef803708a21bf430d84150a76342c265895912de30ec33b826304c20b9451f4b179156250c1ad8c52947f1ccc7034621806e11440028399162e28fc31083b500de328c7204a3f947e2c5c67e8d5b0d3225626c2c6a50e6e1b7423f4cfd800a00dc2288b171a160e640378c650a3a30ec7254b17947e00dc228800507860ef4380806f162e36cc651cd0b194630ea58bc037077a0f0c29d8005147e1314380806f0ba6342c265854308a218446328047013604ac094819b02121f8c12081b503ca250448a88f31162225c1ed80d319f928fe01b8005073228fc58b8621076a01bc51c8e409a2f07dc75b4b17947e00dc68584c5043600142e983c3077a01bc5dc8b17182204ac6888db29773181c61d4a3f806e342c2a184c50436) (ReplayFast.packedGroup 6 0x68e61e84af03460694105871b08d20cc40b18bb2844324140f6861d11e61b7449c894110ee2104403855304422324645892f1c1236de36a86d70cc636dc5744e099c1232fa645c3ab0b6a0eb42978ab30cba322a704c8c903da187447986dd12720eac4a085b510ee210440382571c1228ac6454e098f1614ac2978981125e1f8c5c58d8b0d9a1b3c09485af02de3042110c90503da187447986dd127225041108649156508860f6861d11e61b7449c8905128216d41d68ab30cba088216ac66305a9336e1228c9304e61f8a3fac22700b2336c76587e28443154c3c58221125e156c2ae87f5085e180630085289bdb0d047534db7995216bc0a0852297671bd42588c3d03460694105871b0d260c441848767026e2eca6c6cd0b0a921484217854b09a9336e66d8d8b9946362c0064d2d802a34b26c5c69d0b8533c602b853b134a32647048dbb19e109ce0e5824304e534e621a882090b302cc42c4cd3885e31c2666c42f02a201624b6cd5b199a002a401c30d085e19123c5c4351946310401b449199ca0162186ccd300b108860028221044f12846f64221861a08841138c6e85ab0d0415882d4861b384c63682d500b232a4092832105261e2c1bc42d5848a075c13941ed86e622c44b6830d0c9222c436e89391282189c35c866315d219840f68db714b623220f6c6dd0c4e250449c88b11a7204c42da88771082201c1fb890505aa24bc29783ad17821d8c3dd81ed13b6124216ac6dd128224e44588125195232fc2b388031192070c5e0879b05a9200e63688029a73049409885b510ee210440385530a92241465f892f0ab615741d68bc10ec607b44ad4b8f8f763912186c8b1061a25b65c789408c0f0ae437b43e7968a34e43f1430d861a0f9a248c95b092200642c343e78dba0f9a16ac9050b6a21dc4208807122a12b41d685b517fe1ebc37b82d5074a0afc4b643e7916224e446481c30f362982186c6dd000a24e44a088b10c4e0c3430388df07ce2c7a688c69107be179a1f3cbf30aa637cc27983e71726134c68580bb1a22090c0e88b8b036a1a7410146079c56384c1a687211c562fcc303867702010c3636e89391282189c458830d1d0236347268e1300ae10bc24f8d8b0cee1c726c5c7431b1539361a687209c8b256c24881890b0d36362518e071c2639142b48d8c861b00142a98e4d085e127c7038df307ce14a4089860111be0d5419489610cee190c11a830c8c0331c43004e4d8aa62f0448280050b6a39444978df30ab615741f383ad1c9a1fd67098a8710ee210440386770d26256c3b1813100b215445c587f49ca3154c7228e4d9032237a722cc6d1c8a260464c85210fc610cc1268c41064204a425b4e45995209144b78c9306421f8c28e8c709c83342c10443e7886a0f9a6dbcd0b1576030c6db4e3b95760162715c661085e127c1df854108ad37ee03a807706fd181e2a98c6d1c5632644c0820917262e2c3038dfa9c57342c1228e1b0c85205e00588169c4311742f34e1b8a3a0c826c5cd8b0dd60a243214e1398da37f618e831b024a37f2703c661000a37b20f6c1ed0d26082a6fec24500b137ee1228b8b12de20026f6c661085e14f422b4ddd9032235a5f9c4ff17e529661cc8a5902d1213e130884e875b0eb432d85c69b9f04942914dcd88c610926dfc16b1a4305040cc4c5d8a7631720b0c0571a4102361608db51446058404689849b43258446e4d958ada148a36ec6dd129d357621a8d8519322aae294814716ed1b764a08aab129619f436e8edc92a7141c4a94cf98ba219946344bd98b7e179a577c5491a162f62555caab129d2aee0618d5c95571b7430888df06ca3942078c16701e1057e19782bb061103c60af80f0947314ec7744a2d8b9e05a24dbc1131c35200e57783208dbb1b744a0894b129e19f451c47318aa60822395ce3f0e3d1b86132831a8dbb33e432f8d948be30d6c4a745499a16148a24ac8e30a5e23a216bc2d719f200142ee849503aa15241b783710be217ce71589808be311b425b4549800a177424a81d503ba0b5c3078cf90a9231b42f886dd08ae17cc39485228be731b421581d5025604a418b85f28be333e437083230be2110c29346e1825604a418b846d0be7184410084b70d4e019414e842d0dc2200a2a4c4fd063604ac092825108da0164032842d072e1c041f94495800a177416b861119f220742a481df092a17cc03781250e560c8a2f9c1df002220742d2836f062a362415985f30d4a11ac37545a59a7a0c8a24ac9b709291526308881d19f209b40e98c9308da362418d446d9576258a16bc60f0c2233e400285dd08da1cc40ee81d51a1628b416e82d70a921cac1918701013616944a088f3120a2a9401188968a930c5c3948548945b13f4095851d0e021cac18d825100da01941f983968e631cf4308881d0e62342c58189b78e560c6a398c61104da1cac43c446d800a17743088cf908da07740ea873118da11342f889b706de0dc41598d4f0d4a1baa4dbca2d19f111b63088cf9103a11b40ef8d0b19522aaa236c611103a33e4133826d08da26dc43c8c931b130dbc1b884b6945b183c30883230256146c09487370e0219dc35386a50d82205c60181ef14591cc627e81250a3601642268d8906de1cc46f64d8986361cdc353825095572c0c24ac321063604941b78dd100b2))) (q (q (ReplayFast.packedGroup 6 0x24e412d808f043205a4229867318da25ca047c92f122a16d443b8807120a12b42978a5314a213842c286f711e6023c0ad861d041e291c0dd88b084b724e44a3864f128223247258c0504b622c2114cc4115d20494624413b954e1a9c1b78229164e371200fc15f011a250449c85b510ee2104403813b0e022a946ad84c30daa1cf4366800507ce251c10c8905095a268c37b82c3058a392400f83a506ae0d644ae4219928e24bc046893904320ae44648a890c01137e26f84d48433251c10c89388c0313545eb895309bf027c4db4219928216d410c83df0d12179a10cc9410b6a21dc40386010dee0d6425984b5130a137a09dc15f011a250449c85b5069a0dbc1b88d4f0d4a1c0448a8219120a12b43c889470dee0b1400fc64f128216d443b8841156623cc30e83ad148e1ac445883a50276007a3c8c43305922bb44b24219922a057c1b783711a9e24e43c689470f220ae44648a891302148c290846d024a0c54215805903a20b7c68a821913ed2a2648a853b1a1624bc1a08a47036e0b9404f80c1136f03b444b479182be0dbc1b88d4f08b20d3449c860112811e362198e068c0316d443b8841100e1bdc2598a7a8bd310cc3c58600898716d42f443d9896a15644c242c995d2328a046c8df128224e42da815f0e0224540468e77120902360af808d0e7a15ac49c853b134a31746738521128e2f7c3278a890cee1cdc0ba8af4811b237c4a089390b6a057c04689050e02096673b891483e316d429783ad0756266455984bd0986197437a84af06160c2409a81a50591023646f8941127216d40af81f10d6209643808915011a0f642f4c7370cee27942f488f303de1874458408d91be2064458808d0aa6096a12cc1f11272237c52386b1128216d40af870104b20f662a98ef104b7245443b88070c3a23cc1ed89e7073e274466d84e684b31c0448a81b711be0ca44208807069e0b0440c86f706160c2425984b5022608d412c82370eae152412d8791068a0b2c0e3408d922a0d34523839911be0ca430e88f307b6279c1d4839f13a21a2c344808d0a462f5c4db408d869a237c19488771082201c68582570582023418588050f1a34120f8c92f11be24e44a088771082201c0af89471cca1c0448a8ce70aa62064458861d11e60f6c5018bad13a2139c59f84b503e2261c3a68d4107b1339e34c88df06521cdc673834d15d2190411a8e929ccb057c4a386d511be0ca47328235069e3a4e160830890af21b403988569d1f003400787b49d033a044754b278a362c9a03cc68900f13a26380815e9d0324cc47e8a53121939fe2568af89cfb236446888cd1b1e280a51ece69001e28f26eecddd115139de2568a1c81db063c0764ce78a86339a717c36f168a0192673c523023e2eee7178af58a4636ec26a4abb957615d425242e780aa0b9a55dc6990e6e339c6518bba81eb10d407a480f80a62aea173c05715e9088e17a811104460b9a13cc0bf101d082e340820b04f21af21fcc0a307f139be74884d49cdb13442668e6796e6352272fcc81095211c431f4e5d848a324a72dc29103660812729c12b00cd394628384cc9c9b02fc5f84af18a1a0bd405e819715e1391625484189c13075c02c4e07904239025b4ccd30182254c5b48d0a9c070e144964db798c2082236ec24d0369057e0af86dd1bc136660a4814b05c1357e6af8d5305c934be1c2890299e30e1448940af811602ba66dc689130d334e2838c7c96d31f6c0b442c98ec22da41648748991719846694c3d83c206c4401415f82be253a607cae91b152ece122832096970a4c18e4af985761bda544c53b127225042da8521084618c24b9c23d063525a600789688feb2ba434e8b4a8e37235415d88be8ba723942ab88e886632b2c4774229968a0f9c3f1866315d210d46858bfa82bf057c1144079930e17aa039c07900e621741ed83fe85a70f6c59f427f85ea225a110c1bd047507b62508e0682bf057c6cc41a387561ac20afc6dd127225042da855303da068c11088c904fe237c15d815f1a16152464c8521022610bc2198059023e048c6a787e30d3a0abc1248af9069a278a0afc8df11921b7449c89410b6a07b430e88f30aa6198c6788a2b125e15742ad82570c5a250443b8841100e0cc415d832f06ca25841bb815f0d2604d402d82d30f420caa13fc8c90aa618747208663056200143c58cdb064a09b415c85f114261bdc26e82cf18b2245404f81e5181e09fa110c1a30aa607b430e86dd0442342c64c85211cea10bc71d422183da154c0d1822111be1b7449c89410b6a187447988771082201c12b8663056233c4002892f1be6156c2ae8d3f112e28ac198818b0ba614d42c5867709021b7470143318ec225cc3b686931ca9088616a8e4083471b7449c89410b6a07b430e88f3120a0eac11081a311920cc432e85c68663201c420887711be0aec2da86f71456266425884af037a1d443b2853901562a220d1c22111be24140f6861d11e61b7449c894110ee21044038553040e0b2c0d1892f1b6e07b410386dd100e210443b89411272187447989050442237c16581a3125e154c1988d2d0e35068e1d585b5075a14bc559865d1332068c25e471b800a32a43fa43318442095c16588df03da187447986dd127224141d589410b6a21dc4208807040e28ac4cc81a3097a1bdc29c82c71a5d) (ReplayFast.packedGroup 6 0x99c13482e4907b241c47a83ab164903a602680e90df220f2439c3db1432223a41ec1a3103f24dc249c93b0cfa3b0a074c04d0df203a20b2c9131b4635dc50c889481d3013440f861f0b6a03a42bf81a3141e244c4a6883d10e6240c6d188f11aee0eac5d485c714822a040b2865b09261a4c4b34a0f870a241c54688f4934710bc472c53d0a41207e02686f9034606040ddcc5311c1060678183851645041e51988ae81d3068c02681bb0c3e03a446788cd11ae0eac77a40e985ee207c475893711fa249c6b0890d07b612b424684bf07fe13942c5809f0076033c0748181020e223a429c00b1d1d207e17b85b510a639dc40f48539226239454688f6903f23ec48188e3091a195c1ed89bf07fe274451881b700762b123f0cdb1127506ee0d18e070fc2214c46e88d1113a233c6c7881f11ae329c46a82a7137e06ec2da8a7317120e94162820b0e9a268c507895a9c0f3bdc7798ec91b8b16d473b4db18b6a241c73b891698a73c2c46e4bff9a0a1c641c282199af22c7a0d1c04d0df2068c4a18bff04322eba5ffc1a317fe0134306861b181b3bec46c4bff809a18340d189330c3223b447f83ab0df2250c30d88ab11b2011c5ff873f0dfa243c1b28c0d05f2143c525852b0a4616b404d81951b760432606c8d90582314a5ffc1a3009a1bf447f804d0c3223b4494860d12660eac014890e8347013437c81a311c2186c60641a3809a1be40d182190dfa186c306861917fe23446c9c7e711a92ffe0238001155a2ffc657c90b176222225ffc36510322c7651a887e955b030417c85091559068e026860d163a013430c86fd0c1a186c0d18d93119e233445a8caf07560cdc5ff4d938c36339c19485b50b1a36362568d6b996a1bda2c6c8a311760aec2c64ce7914220dc45c41a3809a16d430c86fd0c36068c468889d1daa23320d1c04d0c36068c67386190dfa210c6b58819114535ae2da873f07b635ac4f286771b1a206450c887e9b1b0be42878d8d069214fc0cb85ac9b1b0f6c2da8d89144222826c4c2df036e2662682cd63163d339e026861919ce33cc54885b50c36174c6a08d049ad712b477945d38ba62c7a6a0c32906aa27343f5885d104e07c447b4a9191a2233c4668a9111a934164538ed5121533ce37e804c99cf01343068b1d8c363772399ce870d0e1cca0d1c2b5009a068c58e8be392862ebe37e8e70963b0ad4026860d0c3618645d786fd122e23d41ed8b1c975f01340d186fd1d0e013430c81a30c1a2a8c37e83310d0e25845d743318ba60cc25d7c9e511a12dee1d58b2095870d945f14a918aae294a4ffc90706a628da480c90704ab0d4c4b041c7875635aa0d1c2b5009a186c30686190dfa08640e388e5122223dc0d1890c838f24040e342198a762694280825504321342480c4d915463bac48089e513c7227c54888ee92030fe434383db144222b23c9c47304451b3648b86871221144e55189e4892b333c46543f991de1a1c47a43879b2624ea1a9c9010d0e241a15ac6f90099071e55181c7127908de4f28842838f24cc47f88ed0c9e27fa026c15f003e01340e3894b128e0dcc30b88f30e0236c44a042238a4233cc29441c7809a28b40af82230d5a1abc6a781c71932148c2908127023e10bc3f1805903a62dea0e3c04d145a088c11b867712823a241b9891511be0ca430b81c711e6199421789e50a5219143798bae846f1b341b9422391be319c0268a2d06e61b344a0825b1d12071e4828915095a14ac46f8841100e185c4798e5907b60e7427284e11486059c04f81151192076c24a85dd1952016450c8c610a2605341118896822b021425682bb01561bdc2e087510f0a045c0d24093897e02ac1fc404d803e237c4a58623040e024c49c89470c96250433c85b510ee21044038ac31c960ad415182a5046e26fc35d8601087a0e1c22d84250f6e1e4c026875b0006071c1a98115057e278a66dc0d505d9319e2918c05822606961608329069e0c2a049c01f1c6e24e44a0894b137e237c31685b506520a8c420880705820d3c18583090dee069419583890126086a5d6cb8912290a8e151868115852cfe23b8438965324fc591c819115d2c1e0358013086204b4294499f84da051402c427786f60df413b8159133d2bb623d8477072e019a544cb770c6e14fc5444abb8cce2aae6548cdd0a412a2608f852492f716f457c483b993221d436ac43519322aac69646cd9b1a12560ec8b7a820b041424a8ecd1da62b6459146018b7a2ca22f4c5431a162ddc5bd82610c81130e2198820869325dc131834885af05bc0bc810e84b710bc4bd401f82be007c307894111e60b5c26185530ae2096c77244c382be007c16b84c30bd2180434c865f107517a600f860f11e625040af8701122a0f6c30888b10f22251c2de8a208987057c36a86cd0bd2130c41dcc670f1619046a7824d085517a636a85e909850b5e46f801f0c223b0212dc15f0ad615c43078611145a096c16b866b0cde342c58384d5017e145a300c2d70cd21b1453b8d890e6d130e36a82d688570dc46ad806287cf19ac33781250a910b9e34c865f05ce2aec763425b8ad615c434c865f0c8220cc5eb883a845305ac0a08e68843305ac6dd4169885601620adc4470a51023e6e3808d8c8220242ee401f82be023400f8aa70452251c1b782750ae224542b585531282)) (q (ReplayFast.packedGroup 6 0x97639f84a30b6216a40a68ca9033201ac034825d164b1bbc37686630d6d2c1e08384fb146a1cfc024850b0a1e2214583832905821be428a89f993f2280417b88ba960f1cfc285850f110a1be4561cd0f0a2928d637e88cf146a23f446782f905f6339a3f0c6f9120d13ee083873f00921c5c27d87e111b2363c39f87170a16233427d88d10a1e382a4fccac3114514563bf85148fc3041c024873f0e2e143c27d850b0afe28d43f0893313f2223c01188ea8fc3041c024873f0e2e13ec2878a350fc22b164488a25121d1f8639f87170a1e13ec56286f9133e148c2ce87e112c219dc376829f168d2b1639f87170a1e13ec2858cb50df22b1446588811a1e22ea562c32914022216442821f111128d6443834f146a23da54bc52910ea111c67a8ce50aa1041e37c8be30dfa041a548c9271252380c4984a8b95161bc454b4107820e06ec5ff87e08ba734bc47e4107820e174c46a89310652148c524c11306ed174e2e989431cae27344f145d38dfa174a4cfc1f105c20b8c6ec899e905b09b402c45d3820e148c08985d3105a1f9c468482d86520dda2e9c7e111c111363f38906843f16d41d58a811482171c33b8cca83e302640a180c6820f2f8c083882f10ca249c47d88d5126220b42da832906aa2584234869305820c2c37b8163095a1d52083c6fd020d078e10784e0820f041c15a8a490fc1041e2e982b5020e0be417d8000820f041c43a852b009231dc10f800103e201041c7841d09321b8c1fa8233002a078a10fc87519ea012417082df02a2154422a8447089a088c2948dbb00d601a40b58809021e191435b86e9043e0aca2e9c5d30569068e0d1889916ba232a0d1ca910576068a548c7ff1175174e2958a90881b174c6a08d0483471bdc2568b4c820f14ac02481070dfa2a34507840d1d8a000417c81a29523283c3f081f10a222922083c7170dfa041c2068a8d91a229be6c988e0881b283c5378927081a23ea537ca0f0fc207c45698a4986ca2c7c2ab8b6b111107c651881f112761dfc54b88f483e3283c51883650ba634141d584bd065212b43f5885d104e07c2518c9070ffe23da083c107141d229e4938931114e32e44954a0f91b2250c6be8b1e820f041c49388fb11aa10366e2890a820f041c28881a3056b23443f388e083471f843ff8cae820f041c0b0ca9111c1041e08381611a0a24ea0b0c1611016211443d8c1711ea0ca40f841619a82174a074cae90aa21134377408d80262cfc294404d91ae230449d8927090e223a024c2b5009a058407488d9128610345168615094e023402488c2811b03a40d1894311b20234360ce3f12c10236206804d03461bf4046440d834603a44a18161009a2ebc29d8501094e10345ef800508a637d473d4161809a1be40b0421991fe3b4c42a416181d223fc0b088c3034603a44a188d9009a0864499861505e5086607488d9034624fc43688350ff6013432b82f30c3e23b437e83ab1722243c2e381c5095a215402884c10a72028c61c41618346013410c86c1145a0582360c0e9009a1b044f1c6fd121d1b0607488ff126601340d188d91df2187c47683ab127e195c4a1886d106a1fec25685c70f0216e42dd8961034a2c7c34281630ee21d4404384c0843303a446c894306ca068c6798dc881d3013437c804d0dfa03a402682190c2a184c0d18f031462355433e86c105e6227446681ef14dd1b0645a841596da232a10cc04d0dfa013410c861f1bba068c074804d0432187c20a85050b6a32d46588c510652296456d84d2881b14ec5f9840d186e26940b58bba8927137468f4219856a03a40d181bb082a0134249881f196a16d410c8385101621ec48b88f512620f6c37b89e5145e12cc25a867f130e26142ac84e6892714ec2538bbb17be2e3210cc2191299105602686f9009a105430f80e90346013437e86c1141e124a360c1bb129a24dc2da83550d811da651881bb13c61da449d4a319d7e253241ec83d1275278e1c28f088fb724dc33e893a8d8306ec36082bb0dee368c4e3877e8d83328446044ab88aa19d220ac1a301d23c0c75f83851bb903a602686f901d108de11b86c086632c8c46e40e9809a03a41988a2d094e18540d186fd011a3aca198c04d0df2013420a861f01d2068c255866d000a129c37e8aa314921f6c71f833113ca33c23edc94d11ea245c31289e48957013417b861f034612ac5ef8e75000a14841dc867509961f6a255c04d0c3e1bf417b81a3101e278c2558e4f039a346c38684cd0a82342c6348ebd1d3a38f41a444ab991a02ec2558d0a93c7208c58383f2882b013437c8414883300e40338e44882b03a40d184191b86105471f83851b41189671f8679129110660d18625009a106400283bf0cea09bc3878c688833068c679804d0c4a14142538953099a134c02185411a1602ec38789e305be31a41318e5f1b0a191420c843307e9278e13781d11b0a393a253c53b0887140426640e9856a03a2083cef3119d03a66798a31009a03a430a861303463bac4f1810718e90586309870f0e0e1c340b08ca90a4216a42358443094d041e71f81070d822b647824107928a16f40834a31809a1bf40d180e9011b013430a8613008e28b4387870d1aba058467c85dd03aa33ac219842f011a016403480651b3202dc091809701c60272046c6b5011903a667980e892cf) (q (ReplayFast.packedGroup 6 0x14bc25e8bad07162eac25f85b50b821d5c3a9800301561e843c387ab0762012c21e823b0b16056408b4945920a2514464472386ba1a4c39141f38d1607cc6d2497b8cbe328a4a2c2bb128224546f2894689f713ec2ec4901917e22040698b9e90e7245c470886d944a2262433c473083d1ffe3778afb09491d7e56888f6820b1bf4082473383de3162360c8db11c2284446c4255896a289a11bc1d518d506063af883a820f143c3994105820e04140c086f9046e095446c8f0711c109560248107020a060437c823706623c0c77c89610cfa2c8a11bc6f900921cfc13b88190a2a383419886291d920954256823705822c5a11bc7ff1e0a1bcc343823684ab095447f45158a1e0be438b40a98576241c05488988303145437c8105020e32d4360818111b2363c47088b5082b0d6c4424181809210540c08872882b0ca465a88ff1186250c5ae82f31122325c28782fb019e298416781b7013e1764085819716ed06060c08415118d060643684ad196a06041aa8884830332d443684ad0c5a253460b8cdb0652219c0d280ab0dee17040c08308910b1bdc2f28c5890db241c5b689028d8332d471285150df21b0443689170d9a2582436c9010d8221b425688849203232c62a89608d831b044a14885910a18944b0897b129122164a68cff0fa22512436c90111fd210e2d78d210a4914560828515020d20ee32f85d70bb2387c5e5451580921be413b873f196a210c28a88d911fe230c1948a01192e224406782cf013e20ec40f4843996a23dc46888bb06520d3c50088890a1e3134399c2fb0e2d1456399881f15ae026c28a883b8e7e143c38b82fb008e04240cb81950cde04b42eb80131c3e27ec290481f8a4614a46548e1f0cd6175a399c65f0ebe268c2eb85d9078e20744b74515996a145447088b5030a220a28ac515095a289461488928a2b289444342778e7e142c25187170b6216a412e81971952068e4c9866f04ce1bba082c10502c31be4507410583461be40b08049020a041c13b8ec506630bdc6804277820e068c37c810504ee0cc428a4277820a1be40d181070092206413b873311c109de02481070346041437c88190a2a09dc40f48198cbe175c2ec8e1f03ba07546754277907609dc32f8819180e228a41dc2770cbe1c6e6418028820b1be438d81a31086041c0248cb50a2a041441d8991036e21b43f9882f10ca242c498892d095a0d543c08d1e90db0ca4436887392262db448b486d8fce2984465471b83461be408380490e35210e46a88d111c2155c73e481f8e6624c238dca8d00021c6c3afc65f0bae176470f81d9039e33aa36ace1f0bad04561ed84ad097a0e745218a5309ca059c08a40a98152219a198c04906621d7c40c86d511451d7e256852f0eee00a41cc85db0bae076c324884316460f6c246805107fe0ba4361858b10ae0a943af43319bd20cc40ed85db073200a2198c3311d8a3c1455c8842820b32d46f48daf095a1bdc4dc8beb020a16f4495887116c60d3c1a347ff8dee16f4782476983aa264236ac1db180e264433386d489f7387c249cea9101219121a3c2bb0b06284c2aa849283471be45468049020e1be40d183470a220be438b874509f6044c19482770cbe175c1cc83771ad913ee54b8522868f1be41a3859f144a242a13bc2c10b19085628a88ce83471be454680010ed21d145698277068e32d427d852f03461bc450282148ed31be408380490002121c28882fb00822b4c38d865f1076328c2ec83f503b2107c36986e30c822e5c60c471b996a1636399877f1855145651888fa890f09dc1a384870e3613ea243c52f090e068c32f86f10bae0e6425e44fb8652280445f4487834616f47438948868f223444487ff113109de47d89071172121c443421f836e2e620c0c33904ed059639f850b0e2e27cc12e41078dfa041c27d816512662434256858d1266087c08381810e76207a0c0c93300921c5c46b8ddd0582389c17d887282cb087c0b288d90df206ea0b2c4fb043e06040b287fb106a21b449f890f11da195c25683ab10aa14e429b8b910b8e130437985b90b760ca41a781a50612021c62741658b6a087c08381650e76267c50e41658302087c083804902ca143c3b4416582ca0e1437c85148303087c0838049110a060449f850b10a222ac17d8041068e1c5a0c0c885020e142c10f804913f21cec0c08041068f0d1c2d08ac308410d1e2908523068e026c2858041132a169c21049f9910a041c285821f00921da638b82fb05f21be43b44885910a2b124cfcda3070a1dfa442c21f110a33c437c8916910b16d444285b509f6087c6c682f716461be41c28f02910b041c28584fb00921c5c6c68049133e148c29485a1068e105c1ca847307e913ee10f88ff11fa34bc3f043b387a2120420b42d1918622ac44882d111d9087e37e810709f6087c46b8d8f110a0be417d88b5196a0ecc44e488591a223640248883102223342858884843f13ec10f890f069e0b044bf889105f20bec606421f89f6087c1a782c113f20bec77b49f9921a21ce4bf888e8b1b142c287887311d5087e08384fb146a2c1c10f832913f20be417d858c93f30b0419488890df227e448b48858df2097210fca350e7e012444282fb13e6087c42149f38e7e128c4f985a902060e3c561c41f0722391a442c73f00921be412e8ac31109) (ReplayFast.packedGroup 6 0x1043a284210db2175a0aec3530df205744988565830a22320aec15d146e22621a9c07511fe0d4c2b288ff0cfa1f822dfc1af0409086e10d823886a722e448186f9066e18342b283530b1b197c54d456591f61be451b89068aa313841ef83dd01230ae41ad8a0c80eb024403a88c31182231c1c286f9119501d604886f900e9138e1b8848e8127024c0958c48891f04a407d80690aee10ac10cc435006d024e357824b132210d4323407595221d140498e9900ea24cc6b187db0e3901d62978075121e24fc5038657043222444768ad3143d01d603a8cf081272a444a18907108a21ec3bf893b129a14bc3b78093137d121e247860087670ae450a86f7096612d410787510bce19fc3b840918df2024445d88bf0fce232a0ddca1518b20bb471c84e081231be427181bb07662174413890f121624342da815d05720d6c3038ae505da1c7c4e0809101b10ece0dd86f909c612b424389271ac63584502888f00523a0427085830732186428883b2890f12b435c855112523b4c3d789bd00522eac4e683ab06ba121a2a8c4ad0b6a181a289c677168901d62ab852f095a1ebc3bb8bab0e46160c03a858483771be40dd44e3928624ec2da877f0c0d121e2ab852f095a2d5401489b917d6218c3a78b8e889b23dc47f83530a26238a145c9690fce34aa12cc0690252148c2948447160621d42a8832102a225b411d8439002a094211dc435049a018a0ddc8f702cf113447d413d99e22432082c5d3120d02a6082856b0152236445a88e1027a154c271413d820a15ac0b385690c1a04f440c86c082cf04142b588cf0ad2154c46c88d10376159409ec619030102a6054813d020a154c58f816683031cfc28584a30e2e318c63d4167820a15ac781816185ee1854680413d827a04142b5805d128504f6082856b0aa608ec082856b0aa604f42da8df0827b39dc082856b02cd02a6082856b00ba232a042c1db046e04f2010c0210006232448a80a9128216d449c892f11be24140428553009200a4755839912a222c209ec233045e0a2c10240a98042241412c88de804305840c080a90df204142a980210476121c042c5c10b7e16d4378852f005226e45218a5317d629442c18085027a0f8a243cb1f126102a60548181820a154c37c87d711c102a60c080a8881b29444c389708303041437c85531cee08ea054c6f90043241c02e81048007013400180210ad63a12010c04d128202a42da8905122a000c2a98021125d02a6544804d8006154c026856d0ad215ac20680a911b233a42da85bd11ae236c47082cb09c616340c04115986a2262054c56b0aa6121c2a9856b01522c7c08a891714a623d20c0c5e30cb218340c08e730e41196673c87208bc724ec4a4860d030102a62a9856b0ada2c7c28580a91e0602c456980410b36025a10ec50b0e7e186438b84a3054a1bbc2ec800d04ce08740ef458d8cbe0a92243cb1f128510362068d8f090d159652988cc89c729f446e4487859635aa17ec2fd0e2d11762858c22881b000c026856b0aa6045473f823a871b02c438b42a58e7e186425189ee811f0abc047404d80060a94026890f11fe154c60589290ff61bc42c1802109c2117435942158cfa2252026c6f9151a1be42a9823b0df2013410a8553071a24b453e8930871b16d4010404d8df216d437982cb0002186c0268171071a06042c6438d92761034493404d8596121c02640218de214bc25e858300420e34270445f8dda2ad4373444f948a22621a8c00b001e0d42152c2a5000505c628880410c3e2d242bd817b02e226521d0c00b001e00343e54351801a1fe219aca61059e06f43be4327889e12a2152c2a50df22a32152c55305761be40b38b8904772c7c48b41678aa6045658f8906811f186c3734003952e04144a085bd128e17042df85b511be000c2bf8915120a12b44208877100e023c4a58ac30b8216fc2de84ad022a1964152823b09ca13841938b6d02cd0c9e234845f0d7d059e0b385650f7e1f143c1875b0eb20d446da423b8bc6018208ac327057608ec29b811484770c9c15d84ad17561d443c2879d04761d6408b816309c5023e082893911be000c48a8905095a25044208877100e0124047894f17520cd41d08ac3815614e425f43a1864e0aec08a853712c22eac58f86930ac20e8219ac65f020a237c0248003120a2d7444b897b05760b2c12b83351a5a22c41fa81810a1a128c57b41158ec2310c3a4408f8cbe1cf434c87370dca18fc04784a31c3d000e0828941125e237c4208807122a2414165800311e614bc08a4531815614c425f4a97820a2a2648a8905095a2be446f4a278bf6289a51ac0411d6928c638c8dc88c4b1ae43124a0d85da035c06a8d50850b1734142415988d2283203ac07502b11f962e687e4944f184c6dc496d825625b21c6c0310719106601984189403014c65f47d5801e1f524fcc63b1979013e126804e93e715b454447918aea1e4207fc05701fd268e2658e16933f140c72642798a8609e23fac0530fe926463578e2e8c4b1784312471385761c4a4a2c4550ce11eae2518cb6887710ec6e64425887610923a9c4cb18e50e4e1c98adc8b0309c463041e388820ec203bc07500ee0e02001c3f7000505660c4858103c5012e2ac81890b09000e08288df020a2514316880710822504482892f122a23243cd84ad0576)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfe4080889e8923193c462448f855e08c21f1c2b90f290ec633785d6873b107c20e844b09510e2e59488dc810b185417b808480531bf401443138a5232cc29140cd829e033216ac27106950a2e427831a847716d46c4419d85722e22053c12516ed00a637c8028806f1b343ee40298052245c01b89111422243a01bc029122e3b3401b835b121e24342da88f71216209c42e87eb0fae15742ad871f0d261dc402886f51a1a286a028c6f7097a0b1416187e8806f00a448b802100a20d6c518860d12f60d5c32f80e906d208542ec8d2b025200dc400823b05160b6c1c54037877638147094029833a00dc1ce802911fa1be4792890680531be41ce819d00a200dc1d884ad1546229c16a82f907c614bc1898b8900522d545218beb074a02243f3887b1166226405387e487c724ec6b18c35111d0e7601b86f9073a23fc4ff88fa873b0e741d8c9431afa1f5a1cec051006e0bdc0ce82d51262284449542d595460b54189852f1486027c53882e286271f9c59642d5924e24ec1c38a36843f0b143a841678b2a24ea01bc02100a2087c07486f9006d03a612683691a961a6c00681290642322c636403780a2087c0ce802106d2059c01b812b073a0784035828b071602dc16a870b06261c3c72e831d056603a466a42d586d20e74035812b05160e2c05b809f18de015c2178d4d191219dc2958a4311fe23f408088a082cf0084028821f06d20bdc16a803702560e74035828b04760e2c6c18c6f013e19842178dcb0a56290c0b3439d82560de400585f3063a1604651423b825601ac145838b05ba324c575823a871704ac04e8b3112d90a2e05980db013900de0108051043e0da41458037095a1dfc3f388fa86d31a741258d4a806f10d4028821f00420da40358b8d006e154c5758c6d08a22a144114369801e0de416480551c250a2e3e7806500ce018c145421f8df2087a1a9c093001a37442474313825631b416c842f013a2cc429441e1909e07841368c92843f06740108051043e09341898d7f036a0d4c1018297053227721a9c0211b060d041a1858112ee2c6c1044105820a23fa189c02100a2067410f8a91049a06dc0e681d1187a0c343248449131e19dc51b8943132e24ea10fc02100a20c4c1a982df05ca0be40f88321063a09141258379043e01ac0318cd50d6a02dc12dc25b00b10d4e6368341085e087c727812b04b214a40128f148627008418981e1109e09bc1368e6106350c4e01082f703ae087c727812b04b2200c11d80250af63c54575842f18d9096633a84ab131108ee09582091ab614a4189842f0921087e21a821f0cea12ac2298c99171a2ccc2bd421f886a299c6c28ea9195a31da0cec6f90339078e3348abe835701540298670833b0084028819d0356183410a81e3002a07544c980551c020d0c092830d063a091c1bc806b087237020f1c21503c607a210ac05303ba264a0f4cc6d00b2049427e41e38cd2175c0f4866903c507a622283bb08a232243e741e38bae11141dd845119121f9c3f841ab833a01440b086df1c1e1f9c1ad81aa837738fc51b419d804201440ce860d12f60d5c32f8c410bb207540ee81bb1c2631b402c8e0506f22bac03180b712d906ee21783bb08a232243f887e70f9d0676028802102c20464709834d012206ac0ce890311422f9444341ab946224c20cec4ad033a250c448855714890676256819d0aae28dc5228214833b253444c8be51165024617c8090823319942178ea91e2a299c65684290a5204ac76f409198da31bc17081dd017a016203ac665061901ce2ee80050bb1014637c80511176243c03a8917066e1f74366867d122618342c6405180a21be449487e71285014603a802100e6014404886770cfa2dbc343892d1256197c4bd85d9188218fc320896904c204a411d8d4d04b22bac0bd8dd680a31be41a9807500e601443f388cb129a0cdc3068029043e2982028c4ad0d0219fc33e88cb1016211443d83370a5e14c40148bab0732298450a81b712b6176c309861511ea22cc028839d1539024637c893080ef3044128407386a601d403b86f900e6232c35c80911136388c04ac1ef10dd024625688bf0aae280c45b861309c20f445cf80cf12020bec0208511132a2f4c20f819d078201ac25440738df201cc0b8893110ca1fcc5d4809080e705c41a980770df201d401083051372046404a83db14a62b040398a3f0bd905c61ee8bd8812b12b45f589b90a62171415c8a15159a078c29680950982028c0b881e903de286c43d4171857222cc426817082330d4c4dc811907b6294c4f28ac100e617b42aa8368823301d41a980770df200840d58305095a2fac4dc85310b8a0ae450a8acd03c614ac29680950982027c08c885711ea05c62ab835b0375046617d804102e21444291809b0219025656684ad02ba12ec1d883e30f52035408c809483c72b342568beb1372171425e8bab02ba078a0d5c1ab137212b444c88490aae15420f1c7490f52078a0aec3dd0716179a03bc6f90b821be41a984ad0ba60d4c37c815d137214bc5d5807686af18345e24077866e01dc51b88b303d307a40f78a150bda31641ab820e82bb1be40ae85c1917e28dc465415d8df201d41a984ad02ba17042e9c931082b0ae420a45c18c2a00a41cc85c10ba62f1451b894c8ba728dc47a89e71291170630a851115a6) (ReplayFast.packedGroup 6 0xde40b7870d0b61089e0c980290152021404780c700460de4094816f05a230dc1138ca904d2097c19042d1811e02140548029018e008c1e5819306f21b5c2e08ca919a2071a113c3cb00521cfc2d886eb0a1e192410c84ab089a165455982d0832700a40548085011e031c0c986770dbe0f2c3a7869b038f12ac22681c70b29064e0548085011e064c3598226879724ec465835180fe22ca113c029044e120424d88531a560e841a88c0307562902113c029018e1cfc375821913420b54113831a86af0d5c28785a8844f2b9c4c58015001a0fc4310421994022ba20c9c0a90052031c6ad80230252064c01481290a1e065415580ff982232a2063c5530ad215b41e74023811e021405480290e7e164c011837900d604a406386b7043203a41e58cd500c6089c6548c6d1cb9031e69884a118da0c8466182650f69008e01480a90e7e164c28a808f010a356c359875f0dbe008c24d8afb0d360d5c4d08ca9018e03fa3afcae10dce31b47098673134209bc2024593811e021405480290e7e1dbc17e859306f201ac09485230a5232a42ce8d31164a1adc31e82690641164e6ad86b30b2619dc36f874f09362bec3af83568edf023c02380a90052021439f850f0e2e1dbc1a6837900d604a40ca81790a46042429e853f1952032c53b8e5d15d209a437386770e3e02c23b7c76f0d671acc159476f9ab6164c33b86df0e9e126c57d85a90ebf32a42c086e08e9f205c429810118051b7e035858d0d6d164e6988ae10dce126c3c28129024a003c0068c031a662ba42c7ca110f99023e05480290e7e186c08380450b1e154c2b4856d14ba0abc04782f70e2e08c42c982990dd9023e05480290e7e186c083858f0aa615a42b68a5d008a0214047834d022a1d7c3b784ad0dbe12b461a8891110a2202047c73f055e186c3a7808f15c21e5460a8323049626822c7c02901521cfc30d8107008a163c03482af0f3a0bdc118823302e607dc0eb8d5b00ca32a46c0479d8152163c157806900521cfc30d8107008a02143ce8c4b02e6023c570822d04de1ed665482090ce51e76054858f00521cfc30d8107008a0abc30d874f011e2b843c28795824a016416a89728f0b3194291474f80d201b414a8b5706460c6c69e822c8b1f00a4054873f0c36041c042858f05ee1c5c3c283791ab62adc0eb81cd195236043da87f90f961ef43a7823a8f0b01ac0948523195216741588b248b1f00a4054873f0c36041c2c783790db2126c1ab853f19520ac457d82650efb0b5418d458f815200a4035858f0d6e04a430d873f0b8214fc65482b10dce1b4613282d50641163e01480a90b1e0d34094806b0e7e186c08380450a462aac1588245164a0c842ce826d0e2e08b40f286d1016302c446546d18da21d7e45c875f15251b463b784ad18b21b423b7c8bb07c6222236fc2b90da3220445b88111185163e094873f0c36041c0f8cd5b032703840bf81931829021601480a90e7e183404285690ada1b442c780230dbe07c4625828d0526275c373866b061907c63b7812503e219bc07f8059094227b44eb476f863a0c8c636828913ad1b7e2b6860d0e7e0bf42c986df18961bce14686ec8b1f1b4401480850ada15a42a980a90c1a1cfc28a883b079e1b7c625828d0dda275c373858f0cde04942938e1f087200545b346df8dbe04944c9806f10f11b7e60a83230a7e091c2938e1f16cd1b460548029010a154c39f860d020e14c63eb8115920e045448b408581521834014873f0da20214036849b06f214c436f83570a7e32a43378afb0d67097c4d945318936183439f810706ae14fc654866f05622bea1abc5af1b7e148a042c02901521b441ab80850dbe1bcc01185310a7a14fc6548a770d6514c639f89810e9e14c40ea81dd0edd1dde4c08247047a1dbe6c080648e9f31b41a184a10fd9008e69583a106a2300c01187c28de71b7c306873f0db20bf440f81250cde264c2eb806f103a387c18d85210b3a34d236fc0470c1a1cfc2878515103e049404d8ad70cde264c08485d700de207470f831b0a42312c1bc828d0b461bb2042c0290c1a1cfc0838045010a1b6415789d70dbe14fc6e746df855e18343378059011e07645ab822c8db334ac69980710f850d5e39f83570cbe387c3c589fb078e12842d4850f10851b4630680290252207a1e7c3511a560e845298c02815300a41e7804d809a02a2360c24516ee19121e7c3cf0aa61f5c3fe45f3874e22622f3c5d30bae112402c413d827a243a2f2c891112a0e1444740a79932260476f80a70a490f3e01485f30bca179c1e7853d1952091435f8c4b06f239842f189f9107d1afe6fe8c650b02147432243cf930214846f78209079e00340278bed04da35fa2f2c5f30bca3c6c36846b383ba09ea2f2c0290bca0de46e38667197d179608c80291ab637f470986590bca03ec0928b7700de2e022f2c7c70ff21f2c00b87bd10021f3c33e83db095a181c2f285ec8cb310d464c8ca90b0230ea1e7ce4f086a326429e83cf107e208c57683f2803300641be45f3805201ac09485230a5214f46548c651c3e05bc58685d30bc6179e78d883c8bc7398412285810641174e2ed826f0bad17060948d948b1b08640948d5b01f6018a10cc06900d608622a8c8c3119633144604531880a049425ecb4b064112ee37786e5051e0aca255c8eb11da)) (q (ReplayFast.packedGroup 6 0x1a74376406f92f6197c10e403b80de00ec04280cd1c6a0d3439540cd805203c406680ff18da19d40298e5d079d03fe29e842f1e46312c1bc82930c8d03c608c80cd0cce32a4186824b0c763c8c1bc4085807601bc0148085043231b41a08f210a7a10bc64480f1128624ec45985b5146619dc5a287cf193207b46cf40f186b61f5c2a98d811c9e144c38f4085807601bc01480230a16184c04280ff020a12741e08421008603c471a410598da1b8433840ff8bb2175c0ea81dd078207a2078ce3f0c2600a404880550a7a0f042f389ab0a41031e2de8632810b0464709403b80de00a4011861f05ee0584063834d010a03fc3958943122e1dfc405887b129a252444c862501a6113c4bf82f108ca05c46d482c503ca0a7c4c28231007603c207fc0cd01fe0a6c1468297052608ac32381d7085e19d207fc3790ada04a43cf85e3155503366e38e6106f232a42b68208818f01bc01480230a16058430f80c7161e3c6c4a1894d127625243128a630d760f44240841707322c82065c42d08ad031e014850b0c3e384c02b853d093a10bc1048def1e2a154c229841707a21f5c48b877f09c101be014802300de032c04280c7069a0414721813d095a1c7c5d282b9066e1bdc53080cd0b6a070c45540cb818e01bc1a680cb0229031e037834d005203fc0c980c70e55064e4a188cb0e6622ca063c34d018e371c3338ca90e621c8207fc029004601bc1a6808501fe1cac08ac9170be6232a07fc02900de0d34011808501fe371c3338b771952049429185530e42045207fc02900de031e1bc856d1576398465485c0810b142c02082fb05ae0de403680c680df01bc042810501fe232c1f1889881ff021403780cb827a17941ad83a7118e35cc4614085810a01a4036806f004600a40638e4306b61f5c2a980cb0e55033649984151181032e125831b0496032c29e86be8197356c64c806503262cec5a240c78a16187c020810705f631ec2d38096810b01bc0428aa31e361dfc30388ca814f125c1f2895915fd0216014806f01521f542b484331ab602147278ac701f6031c6384085805215a464c86590a7a37f2037c0290046142c3098085019a010c17e806f00da31ec2d0859713020812037c0cd010a00a40118613014e080c06586d90ad2356c03740a7810a029c01440cd810a00a4011861301fe01a407181f10256027406684bc83e301a403681f100ca07dc0e78dd283e30edc2e98ca91b02154c29840ff804600a40428613014e032c36c85691ab603fc10081cf035607c42ed8ad5078227dc02c4201955e03fa0f8c1ab05a903fe4af83b700cd032e2b6812903e1029e05486d90ad2029a054c56d0b19021601480230c2602a406580ff00da08041028013025612f4608832306960154654843901090816102824706360c8c0c9812505aa1762100c06d049607b414c820113be0812100c201158d08165b383b700c908060c98dd281ff080c30980cb01fe15a46ad806f014f10cc053853f0d8232a2037c06f040a089c1db83c10baa0804033422790f2176a102c8790bb101be10285db0bae06ac0374205876e0f0403381930bb208064fb8670832720742d240ff801e00346998c0300163c0400b40cb825203fc2e040a98c2600a42858041020e0bec0548069012e166c6ad80e51b4d02a66948205039e2b5440a8232804700a4011804c811f08d414e4085862e149a011c0a900521cfc04280230196023c34e829505360c6c63684a10a7a089c1ab408f805202a439f8085011e032c0118193051a0a4c100836904f6128436b8c6d061a366c0db823b154616542558999089909ee05480290046032c042808f0e7e064c1b48d35134209ec113c553044d08ee4a1890711ea24ec31482f9047509ee149827b192612f4202826f195216a42d7850f1b7d09ee63683150b021124292420195c21b9c636830d1926014c1e741938052086463684a10402154c0c982278fae378a10cc31d06360494095884f0809032e011808f01520214065869d043107b612589dc8197032c2a9808f010a1f5c1e541938496064c32041c793421df20c9cae9024a0c8a065c023011e02a401480850e7e032c0f682930796064c36b8641038d064e1e581931a6907b6065802300da0fcc04780a9005202146ad82011bbe07b410cc1c70795080639f8357195208f415686eb053a160410040cb8046023c02380a90052021439f83cb01960a3437381938432071a065c02903261284034873f1ab60394113853f0b461674065810905f9089e3bb8523024a016415686e7053a0b54100cad5040107b65a2882300c9064e39f86ed055a32a41ab40c7824a0b52011c08f010a02a4014873f018e008c0c982270d9e07b41bc8d5b06ae14f429f8c6d051609ea0f6c6c5000a1b3c03586df07e61adc0b780e903da208c61b8c6d00c639746544227805202a4042808f0326031c01182270942126c16883790016003c0068c031a66384c2c742d198da04a42e083210a7e32a4427824514ee1012113c73f044e0b441bc8d5b0d660d5c375853d0a7e32a41e7c26f04f50b4639f806b05a205bc61b85b10a7a14fc654850f0e2a29dc13d81d10c110b4609486b3063a304419186eb068632a44c58f22844f03a40f6821918da384c375878b06f20acc72e8062832700a405480c700461cfc0c982270d9e) (ReplayFast.packedGroup 6 0x17e37c805f00362694089846d0809017e37c846d11be1bfc00d804900f2017c099811f0a86342c5bb85d9036e07744ce88c8823f32642908523085e047c093805916ee0e9c3f1413380be055c37c88f3129624bc24686ff128211b446f88771082201c03c862d127216d4241852b1a16095c32b8a7307f21aec1d4867f0d02256c3ba87630b160b04195833302660c3a241c6f91272017c479894b125e120c33b8657142d120e00d86f90a4605d43a3873680bf01e402f89650d5a130c685405f80f2017c37c88f3129624bc24686ff1282353c380891507b6120c2a18d0b16ee3aba241c01b08da1be44798af5073f0e641fd405f8dfe1be44a089390b6a23cc4a5892f08da237c00d8877100e01e4380891507b60a742958a7313ca295c160839f0cfe156437b84b500bd11b603c845f8df2024c225c25d0857138c6a743ff80d60b9c2a18d0b0a822ba45c584a50dd2097c134826712de297c03142e799321484291842f023e2ba4745429d993239d457a42258d32022e0a58e4080371be403c85750ad6006c34c86ff003e2a9c4a0813b07fe15c42bb822517ae0e6414e80f501161ca4173408b97be0f24321844b0115089600f894111e624541ed88df07e623241128399128223cc00f829d07f6120437483b18512190214ec6490cbe327c49c4225857623cc48a88771082201c41183b1127216d437b829d1456192457481310b92071411243ff8a86342c2a0851915d2129419cc64304be1ba214ecd8b19220192045c2890dd1006e37c85710ad61bfc2a9807911e62a9c4978941122a252c04983db091a237c1ff8373040e0b041a78877100e160c299853506721d8c3ae82ed01a6006a03cc70100f2022c4d281130dfe1be447989471282245456c894b053a10121f2c3db01a628645fc8ac10de21bd425a867f0bd625fc1a3c35913090a764d281290a76148439e829d0942126c21c895906de2c5214ec73d134a14ec6c885af0a0636fa045c7010dfe1be46d9801f01160a741a38d0b04ae08541f2427f9d56289413f88b087cb14ac16588f3128224544a3892f10ee21042158938868f01e437c85210a462f5c1f289a3088a2f7c5508e2909a201ac235845f0a2d0a7637c808b11be1bfc48a8947128216f447988c905760a7429586f70966237c46482bb125e21dc4208807069e0d1c2418a0c853b1be404588df00f2319a045c6f90dfe36cc00f8915128224bc4a388f310ee210414e852b0a86342c12b808b059610ac10a893888570f6c5238a8113a2012c3458689100a1dcc4ad408b928e16f443b880711921e6c15c8c950dee022c2598a61142a06dc2158993127110ae1ed8a8113a21a244c2429d860a1be437f8db3003e24544a389410b7a23cc43b884100f21484291898108460494094842b07622f5c49c836911920a746a7865108b211b40d089e50c6a1a2c11c8a1516fd144e15881d7046502360958105011a14a423586e904be09a4649445f842a113402c82b302461ba42ea85ee88572f7c0e48d590cde0e9e0e985d8853b1a9c036836f024a1ddc18d82d50696041c0c9c2ad074d01e62b5857500f215042528d0b08561be437f85710aee007c6a788f3122a251c4a086a7055a0f6c2de845f0dd21cb413289d5053901e60c9842b0ad615c42a986ff0df2007c46f8079076230146a441938ae2154c37f86f900f21be421586ff003e064a1d8c4d5099a145c05f83b080f32454479894112720f6c4a385bd10ee201c725839f17ce01e427341938e5e1ca4215856b0aea27f437286690cde04940c984ab8aea04940a78527097a0b4421c4465856208cc13786e8889f00341238dd10635113617a8d0088571be437f85711b65109e0938312880b069446f43f992962c2c49c43f18b9e00121f2c52100da01a45508af487c724e445888df106e23221e7c0bb062d0ece1b78b26874f12943744369928e193c49c435791921e6c167433587d2105a18fc22308720c4c02a8ca4862f38b41a0826106410c56009812b0856038c4c0830d898e0272070c3710252038211dc23b012d0b462ba8577001d0a6660988c684f7083c13d428b81a62fe413dc0d3084e09de4c283ee84bb15d4356878c84ab002c00780328477066c0a48d06844f19e435d42258ec208760de8254843316d476a420584160eca100c0b509a507c619482cf034a04d419a41ed97be191a0e3c2f71bd9067e62b831e832721f426a4181886a32aa0bfc6ab0c8d01de03b832282cb040c021415b929a293c459414b848a198c32041198df60132082c12b020a2602083c055160104160ad8a7681ff12f44b640f182a6148a070c0e1033e05fa066c2b91181013637c804c81530fe447640858e7e186c083406f88e6105a026c6fd004500ee67e831b064609a46cb40238052013401480230a1600ec39f861909461c5c042806f030214542b4825c810b02a42b6816f0b6101be03780290046142c01d86190e7e1c5c251808502ca15a42b68c7b019a186456982250db21bb43778295038d021630c873f04ee15a42b6821d0cd619bc654812508ba052c18e406f8052008c01d86190e7e128c042806f02ca15b4054cc4b0de60de2037c61904ee15b403740858052008c285803b0c321cfc38b84a3015201bc0b2856918f60214066c2fd0206117429e8590810b186456982250db2))) (q (q (ReplayFast.packedGroup 6 0xbfc0854079876615c400d86f9099a30cc26a850718ae050c25e818680ab020c2b5801b134a13fc02a809917e1015603c80830ad614ec37c801b17d226940898c9912ca0154271840480ab3a5403486af00aa1102102c2e1033f0734181418184e209bc52f40db81b62e0a041c6f90036020c1e186ff1d61055e21f8548810701e400d86f9060e020c4a98157017606040cf41938b02340a0c0c09304ba25b20abc7010036020c4a98079060e106437f85411a161be40ab804907c6174c25481811a9e081433b820b082e131c0c9420b87a2112a0c9c5d31046106c0c9806303ae090c17182170369081668585431a72018c1fa81d10486105c4bb8a08830301a40c083f5047e064a0abc45f00f1020e1838419061a01e437f8d0b040a0d4c02485d30e02082c37c8079060e106437f801b040a09ac18680830cee1ab4225800b02ae201c43b88c91282245444b83dd07be034c13b420b8df201e418384190dfe006c102826b061a0d4c0418d0b196a0ebc0ab880710ee252c49788c911be24e44a08915112e0cbc2da86570dee082c60084b3037a09ea1d7c0790986002a1a9c25d09c6002a135c5070401081618384190dfe342c1d780490ba6106403c830706a6031400d84f3075e0f8c37c86ff061a353c1358677089600c41e8882300c6068440388771296232449c8941122a16d432b8204889724e44e9894084d71be420c8307061a0ebc03c83e31a9e1bfc2a084a90092342c00d8d3907ea018c0c98b8b039609ac23681e51192245456f8896875f1be403c830708320c342254353860e106418680790dfe150400d86f90a0e0d4c0248ce307c61c041d743e380d610cc65543af809212a463d804107c50d4e03c801b04ba0d4c27183ae861b01e437f85411a16006c036806901261abc25480490bd2116c24180130e02208407183f50a3a0c3420b448380f201b4034809308b60124357801b0df20604062806509e6170c1fa826f04d6064c0fb846d860208aa22dc0490036141c2698417016a060438083f488330c1c03c801b0df22594291841919a6203c6468b930882061c37c81291a9d1106034809302591066183821c87ff0fd420b43078df20c1c03c8aa70d5e20ca11fc065047e345a02ac05500a620fc33a84351d710fe630b8d1c860f15c4183801b099a141c1cac6f9030d0c1e03c86f901262a9a0c3c8df122a03e6512889680f3006c03c853b0ad613fc4d28be90a4219b40c38aa1000a01ac24b84730b56107c0a0819901f22fc20c3c07917e6006a03cc01b0df2252c03c839907861bfc49c8aa314e501e637c8187003601e44a9819f912e237c2cf892e80f3006c37c807907320f0c6ed4079830e01e400d819f0316342c11380490ba5089e2fe85d2833f006c1fb86f909722c3c4a3894b12720c1c4a086790c02089c22d819e860f1be400d80790e06245449c88c9128e252c0c38a7f1162182c2db88df161e1014089852905a2108c64084170c6a141c183873485a311cc1ca8312843b006c0c5ce5117b5061e03c86f9031608745dc86ff05a214842118947030e252a168c01b0786342c2a081dd0682032c1e782d11c5a113c00784c708310f3e1b78972831701e400d86f9043a0f0c0c58d0b0dfe251c4a589411b5622c430b85d2875f003c20c4315803613cc283801106290b46036801b0786257c2e981d3048235a210ec01b07ee1be425c8947129624bc49c864b0dfe250433c86bb090a067e2db8a73066626320c5c5231302049461940cb86e204a4608407980361be406583c3128e252c03c818b1a16174c30b85fd116236ac4a0418b80360f0c37c89471296135474886ff0846061e3268601128101e637c8571122a24bc00d80cb078601e44a9818709bd01e637c8aa706de2c9c03c41878a361504685801b062e0f3c1a084bd098e15dc2ba82d1001a106203cc0cb00360f0c26a8bb70a0e2dcc29381870aee15d400d82d1001601e421c418780360f0c26a8bb70a0e2dcc1b7815d9c2a0c72065c6f9128e252c49c85b7033e057437c8aa704ea24bc4a58841100e154c00d8953112e032c2958d0b04ae160c2c2818b030e2d0a065c15d0036254c37c88970dfe032c37c88df0ae2289448a40cb8df2251c4a589410cf2323440789390c962a9c1b7866d0d76120406583230636147c22b8c6c819708f4123805901961f8a0aec6f9128e24e44a585b702ba067e1cc8a7282bb1be44648947125e15c400d83f70972067c0ae86f907662a9a0cfc6f91192251c497857100360fdc25c819f02bb237c37f89391296192c2db89151082201c4a086b10b9219e4220815d075e08743d4419f8df2251c37c893912962a9c1b786ff128219e437c894b0c960fe400d8d13046a067a1fcc5b713be322411a84230c690ea62428333939e1ec4212430f98da113a0cfc4cd09aa141c5b9819e843b16dc10e8af8853b0fa41cb41938c4604ce021841a80f301541df8c3280bf02d428384ce803704cc03c805f0d321bfc00d846d0092064c32f897b13fa19042ec86e9051220220c9c6f900f2006c02f869908da237c37f80491272064c03582e707fe150c685854111922ba425286e9056220dc45841938df201e400d805f0d3211b437f8049053a150c685854115d21e440c98d4e853b01e400d846d053904ce00d846d0df2269408fc1130809) (ReplayFast.packedGroup 6 0x13440378123028a0194170819f05c9020e01d8523022600d404986f901ed01be5748059055a2d0201dc03500aa097401d8d0b0a321fd202fc6db076100ee01d805f0aee15c401a86f911be245400d8055076a01bc37c80f880f32ba42e5406f92ea09e4607806480bf1be402a803500be342c28c87f5154d017e02f803b0ae20e5202fce51003500ee37c8055027600d602f806f0a86342c2a0801b00f20ed426580350df2061c01d805f00de150c6858541003601e41da84cb006a1be402a84c501061a7c71486a70d4a14a41118229108e1f4c3808ec9011b09fc46f408380be01bc685801b00f2132c37c805504d6020c24c819312ce1ba2041c03b00be01bc2a18d0b0a82006c03c83b5099600d437c805504d60c4c04180690dfe049c0b580630fa60744751896b05c9020e1da831f099615046858543033628f45b28193055a103c374403580361be46368e2d062e032c17081d703a204ac0cd8303006600d45b240798df201e400d805f12a6061a03cc01b00be254c03785411a161be402a826b18da032c1e787011a9e1a9463683cf1a9e126404b8e2d0326099c374406f80be00ec37c801b00aa09ac290852319a601bc03c89a309a2104c37f89a3154201ac00d83bf0786015437c808306060b84418880c81072a84036806b0106048c6ff81cd0bdd020e02c812d03ae0ac40088c8680f31be402f801b007614840378aa108e6015424c83bf04d607246ac8c6d03a20b9416f8d150992107c10b89f680df017c26a809f00362e4c66986f900f1017e046810b01c201bc2628543011a268c00d83b5078600ec37c805504d61bfc02f8041020a01ac24c80830f26107a082c313063e020c0b58b6481c31be401d852302261014046c01b00de0ed401d80550df2023471486a70d4a14a408281291d29023600d806f077e1be402a803b04d603842a18d0b0996081404680830e02398c37c830100360efc1028d0b076a0f0c02a826b1ab6304428e86ff030212dc24c847f080e119402f4181860201940fb805e811b0154380809b01ca1b4404640e18076006c03786f90a4604a40928701013603845b98e631ab20724120805500360c6c13882690415038610e808280df0384037810a823f24bc46488df172a225a085c6f9030d038600d85070df208fa037c03b00de1be402a801b04d60f9c4ec406f823e00ec37c801b00aa09ac08581810a861c0403782430d4a038425b42438df2006c02a826b00760604037810b0a82047c102824280df015400d831500dd090e1808d0b0a8609ac25b849904aa090c06242558086106c1f5805e8487126415884650dd2102416a82651c3611fa085c11f00761be400d805504d6141c121854100de0814085406f820a04ac0378528821700ec02a801b0df209ac08f85070486150c085420582520dc4632410b8a0e066c25b849908420104102870105fe027c072810a84871484291898102522564037800d087200e412a849f162501be24c806e823f1be401d806d048609ec009811f0625020e0cd8507010509ee12181810a8601a401d86f9003601541358cab0bce1be400d805504d60604034803b048632ac2a1812d05a21bfc02f827b030f1c040c3427b8a0e2f42121c0550302342c156852b0d4e1be400d826b079e16043748481048624bc61688968487141c11fc4d3043b027c102cc131191060601d821c80bf0da4121403b8df2006c02a803b0aea15dc005805f0d4e2dc41028181076615c411f818683030efc6a48c891d1a048c02c82ad03022d0211fc03b040a02ec37c8055003615d42bb800b0d4e154c1358cd30a56342c1568193047d081637c803b0aea15dc0058205076615c413d8186860f0994374427b840a150c5e6803b0aea15dc00583b300be132c262801b0df2020c06788c9152a237a13bc041045909ae301801e8487232449c894114b622c2102c0550aea15dc01d800b0036017c1df8d4902460164156820516e21a9c746840b08221ca4376423f84861ba202fc03b0ae2006c02f8c8d0176254c28d8b310139017e2ba85770076002c02f83b30ae2006c37c826b030d017e2ba803b0aee002c10286f90ae2006c01d805f030d0816009812b19120dbc18e8107087100ee37c8aa7003608fc1df83b5007615dc2ba857100aa1be43538065061e268c10285431a160ab40c980050dd22f34588840f16ca061a102c5750aee006c1df83b500ca0c3c4d186f91a92334c40682050bdd08fe11f825d8df22a9a123c66f06c508fe01d801b12a615c437c823f0766061a121c4810b0624ba11fc03b09aa006c4a985710df2025e04f8079925e26dc48a403b8df22a9c00d8079076a1be42b880650076150c685851b099608fc5e68097030d07de156861d03ee072c115423f86de11ba01dc0791a92044c00d83b500ca1be401d84051a922dcc02a86a7003615dc2ba844f024a0b541a582ad04172d04268403b80f2352400d83b500ca2dc4283803b1d19025e2838b1102162d9402082fe8077006c28380550d4e15dc2ba85710df20dbc2278125048e0b541a58bcd0076001415681f70dd20bfc207809680f31be45538055003601e430789d903c6174c3378d0b09aa027c37c84ab03e332d41ab40798dfe2a8c37c8571097201e440388411192237c49c891505761bdc25984b5057628940f84083946a)) (q (ReplayFast.packedGroup 6 0x128c30e841e8017025c699835b001a002c0078033002e1bec4e38c0280731bf412740338dfa0034007800b007200cc03883a1048625a4127cd2b0df21f9c69940958c321bec1194071801e00340058033049e1bf403887c30a1202543d3808504a9025637e8d2b0df6300c1ed80971a66025451040718df6300c37e8d2b00e2205c12eced50de22042038c61b012e34cc12787e712d21cfc280871705ee01c212ac2fb0475093e37d824e8487142c121424f809a1eb2121c619184d08ce284804115a60bec11d806b00d231ec3718c190b7e08ca11fc1530a9d08a60618c5e833331ec0358b490b5216c40a68198844b2184001887a84470fc4253421d88a2153210dc50117e1085e00181f6841f1f5c492420b9432222a102c321063605d46254201869a0c6c0ffc35b182d07de48d864f123d07ce25084ba82d305a447c41e191122954485411b823638420d9c94f057224ec1fb81b30df60cdc4a182cf059a16d404f81b7038622cc37e861b145e24940f2822b09a20ac468541c98a1208020d9c93b05f60d420cfc093129d066e02689248327070c32b8c00830f05ec0b5418187d20edc20d4171923a246c1c2892082d715e4001857a82bf000c0af4169895a242209ec13d122d04ee238847d0b6104b630981278a0a338a088c0c305f214246848110823f23d445986fb0dfa250c315891702171bc476a40e1820a175c036828f01c21b92082c5d715f61bbc070c40b13f9036e30f833080f31bd416282c309ca01e4107409382322492047c04d11a5023619b8b5e80df0cdc1ad8c448093000c469403b971a003200fc1e50bed006e047890480071be400f856b007601bc00f856b0dfe1c0400d80930006232446f82c10092241448a84ad12823aac04688b11a0224e4063c5b50ded024e01d8093085501be03686ad00de012a053c66312fa1b9a037c4330d5a007c2b5898f197e14a469c8e5280c317fc603403b803e15ac03780c700c2252c35287371b5a031c00f856b00de01844a586a50e6e0d3424d86ff128201ac01d80db01c2041410188b11a62189c0f780a705d60ae4464810b03a207843f1410b80ae27dc7168c6f1b0e1f8a082c0c700c2252c03786a5003e126c06d80e112720da44a3801b120a1bfc4a085bd05621bb430e808f0b8d0186380801b120a245425686ff128e25042de80cb100e006c48289470dfe24544a08de505860b14182884100c1031e380801f0e7a252c4a386ff1282031c6d588b0818f201c00d8905128e01bc00f873d1296245437f89411bca0ae446482c111be0b0c16286790c9a11644208601018e08d4082893903b6042c1a080da8217006c6498d5e80c3193433c80c702e207cc030821a820b327c0b88b51084901be380803b1a9e01bc46f82c10036241448a84ad128e1bfc614894081f307644c940db803e15ac06d40e18cd601cc13386ea81b732a429080f90a4501be00f856b06e204a43c2853d0a4500ee37f8701003600ec4828947122a25046f388de8077006c00f856b00761bfc1b787370e021a9c14a831b120a251c48a894b128212b432685bd0dee0ae4037860080771c0437f801b120a251c48a8941095a16f401d80cb943a237a01dc727007501be464842311ca31b201dc36f0dfe25044a3801f0e7a252c33c864d0b7a36940f2803a803f1be400f40558cd61ba200fc7010036007c037404b8866130c32383e30022093a010c1b303fd007e00f80550096006c21586ad0866258c2948875024a096a00fc01b0dfe24144978915128203844a385bd004214bc08288c90196171452583990216252c00f82150bae176c33480da82172ae432684868197251c2de84ad0a5e2104403893901961a2c0288a4b0f6610944c6410585722eb207cc12502d103de130825081c30f7c2aa8bd4811f23cc1d5893880ab1be455282750096006c26c86ff125e2504010890501260dbc02a801f0196023c38d40db83aa07a2065c9470b7a12b429788771082201c49c8b89058a0b0c02880790ee2083c5364055928e24bc43b884109b2252c02a8c8f0c9a15542ac875b0f6e1094300408f8cde19a409287848107264c0ec805880f315644dd404b8df22a9c00d85710096024c037c6ff004101564a38905122a01544a5404b8df215c400d86ff004201e41fb85710dfe01bc00f801b0d7209d42a9884110ee251c4978915128224142de852f095a020c464808f12722d545ea858300960f7c56440839282245443b8841100e2eb40418bd4811f15dc2ba81e3042a0c3c0f4408387ba0f7c15f82bd041e1d2402581890f7214b463f40798dfe15c42a98079122a250452988f280f3006c482406f8df21bfc2b8801b120a250448a894b128e154c02ac4ad09c20f741ef8877100e103201dc6bd0c6600d614f808e8037006c02a80350ad61cf462e40358196342c02a80350d32150c5748b8b1a7201bc01d808301c2018c1a486411012297a01dc0cb1a16015401a86990a862ba45c58d3900761be400d8e2b00f203840318e8b11be036c1a7811e81c300d437c801b00aa09ac03780cb0d32342c2a18ae91a9e12642198338819700d44b2806f0076015434c82e7012f1be46a74083806a00ec03cc22500a901be00d8055006a38ac037854300f101be01d8055006a1a640498069003638ac37c8c990a4636ec0418cd315ea) (q (ReplayFast.packedGroup 6 0x1d63338b77002200940918ca90a46000c74240118cce32a403a8011063e046203acb77017201d437d804d0186086a05cc6670cca152c10d811880eb199c6548b770a46154c37d804d133e086c04f802500060324280822300ea304c65d407586e2232a012c66716ee049401280750232342c078899f04360c7c05c8c57061901d603a8553000635c2078c07516ee04943338d0b0a4e307431d83230642354c0be89b509d605aa03acb77024a01d4078830c80eb2ddc09289a70cce0c3c0e480630b02054407f402596ee049433380750c7614a45bb81250cca31b425e8aeb004a005a03ac0751005009600180250cca359470941c9861e10cc294814702560164214806282230edc19a410d8df60d1c37d893f022224840868a2d126e16d452c410d8a121bec49f810d118e24841d4800319fe1d1462c871703de0bec457416d817e150c26841118a12134c04f8299021b142406084d3057a039408680c105f2142442d8b0507f2075c03183b906a60162086c5090022004c0e4885918fa076c22882fe81cb030417c80470222039437e8aad078a2c1441682e281cb043417c850914ca05b40e48d3f01c90af649082bd15a6144437d8003009a1d1451c8bf1070e231a15ec2bd079d0a862da81ef178228cc4e8837d06f6119c0c682a0879f1bec1e7812d068d0f3e45786fb126e01fc46382f9079e22bc49b807f118e1bec28887170e8a248451c804c87cf0af44a643cf92422da402643a997e20e1e04f8c12868f0134490428b929a15fc1f3427f9a1613342688d49077e152a0f4c0031286013447a86fd122e07a4023811f0222142451c80c1186107a6001816105d224ec4988a8101531784001804d03d213d428486cd0fce22640548003044a1784551827f009902a62f0804d000607a428284f50d9a02a43f385091132202c11283db092a0cdc08a835917ee0a2a0f4c0030dfa1b340f487e70bc201340dd80030dfa1b345518225113209fe06989490d121a2c40585e104fe01e405486f712fe0bbc5fc84b5068d07a600186fd0d9a1784026809b092a07a404a80a90fce067a0f4c0030dfa1b340f487e7129107a62f08003092a0e1c37e82070c4a07a43458689044a211408a889906b2063c15c833700b6307c3d28381038a0aa2174c09b0c360464280873f0e2e046417d82f708010b765ce893083d3026c30d86fb02321a1c0f489290a02086c39f809f0e2e0bdc6098cce83d31bec34387e713c506ee17b8509018231f46f58acf05c5026e37d81190cda026c30f80050006129c54881bb0dfa04f204dc11901360bec17b84010df6000c04d82f70aa20bec1e78119161e12e454886fd027a034c0f4409b82321bec04d80030dfa0b74282833285bb000c09e8a91037706ec4a483f5129907a654983a881370b7408c85010436129c29d87171346352404c809b1d4e346c0f483b900c5026e08c86fd094e14ec6a4809b0df6000c09e821b0a022dcc17485210aa6166c4ca87d7129225344a1893b11ea19e454042e997be2a84235804110cd0b76336811905d2129c002821b0a76268c6a481290132100c51c82f705ba37b46368d59077e0ee42b4804500c6278400b440382320ba410d80030df60c9404f8c950aa10ba600186fb023212e454886fd05d10ea65518003129225344a18b2b127619e455c8c9f07521aea174cb0f154604f417481bb12750cce3a2871685d306ec4a4894d12862cac56c8c9f05d20cca1fdc2bf0bed03161fd85291bfe0312200c21b094e14ec73343fb802601ac21343f985ee25521fac8f515b2250a1f3cd790fad0a5e1ee891c84070a5c10143e38bc2232c1efcba50fb90f7615c835b05d607bc45243d3857201ba0c9c33703250f3e2f288988793047419143b38de2239c4528ed512390ec603580690d6d027604e8062803f0f4400f4097996a025c60640e1820a03842ec423984721e843c7843a83c7183c0f143af915a193c45443ab802a1da21d1c3bb00b10e860be816a81c3038413382b2816f02dc03143958806355a1b0c65f16c1069e280873f071903ae47a894d091a2264470832f05760b2c43d8845101626741678bf7013e13541cc840107f603ac1e983d70b12136c37b8115034e0d821b8c8e105760e341b8865f0cce0cbc56d84d119de1d121b8c8e10bb206dc4ce427f8a0a167c4708925038e342c13f436f8d361a7400b436399ba2e32174c67f1c421aea0adc6b902b622cc23082e8841f2c2454941b38e9a0e8c3b1419f8366067a0bac6990c6e1a7434d8017041e05d431c832106e9083e0b7817d0cee16046e086c7041e0d3472a420f8dfa2d3c10743578c82191c224843686a702fc0a984d0821b142417c80c102190ce6190831b02ea0de2198c54300990c7e28082e709a22ed418ac0b900c50c4e026891c861f32644c08062861b0934190430187860fe217fc3c912ae018a173ccef1a4d0b562ec85d703ba0f1402c42d18186151c26840678d521aac00b40658cf6252a031c06300ce019400b42bf8d461a8400b42bd80062482143c003124509de13b846c84ff133426883bf01860162007c50d0082003a13dcd0b19a509e630b844c84d7342c737402f805a00bc1f742558e3a0a1c390424f8a2a3ba40608f0d19dd025e37b85b51bb901c62ea84d68067133426884530a95005e0058d4e801f) (ReplayFast.packedGroup 6 0x128c1b184d301fa0e3a1b1c73f0c321bf437d835f0a161c5c25186f9076a0efc1b1824301fa040c10d8d250b620da41b8c06d00d215f21b4cd31027610dc59286b70d96097c3224363984a01b423d8d3086bf128c39f86190a160cd602186fb0dfa0662199c4a30e7e0a9435986ee8393026c0cec2bd0fb9026e049819d0136232c19b82b9059e027c199419d9292253432682bd033a0d7c47a419d86c622cc19a89071292026c46586fd0392245c2de819c86c7026c4658949129a29fc49d812d0dfa158c0e4435f929a285c49840db949e253204dc949129a1bec37e8943122e2b646d588f51166036c04d4347871a088c4924335825a026a199c21b12490c6603683ec8137026c49242bd8df638fc15e833300060c62199c62512850c6648e8679123d0af671f83e6856b17ec2eb42a18d2e1902145c249097a148c2938475002d09260948982845304640e08003125a1bf414542179c2603a421786610a82149c07a812a83270e140c988aa83fb24ec0fe894c841f0e1448e41fd832622ca0fbc5b50bc228741d9890883eb0ca41c5837b054e2c720f0c73f0a021c5a04ac36903fa08a40f082b503ee083c587821703ea01fc1d786fd0129085e10b8b2d06b60da40fe82bd0452078415a864f10e220e40fb820f0a222c3c30c87f70632030417c86fd0e2e0254170873f075e0c94150824883fb0ccc0fe836884530da437e8369161e0cd439f82490df22cb43f38228866b0da458781f7041e1be459680e70666192437e833504521f9c12443358c32128c28586ef0e2e33240cc429f87020a7c375401986be00620fbc1f706d1001600284a683ef07dc37e822883ef0fdc0fb8003165a0d6c0018b2d066601343f387210492154c253853b1bed0af615e83338df60da218cc65b0ca624d2189c47908e6148217fc2bf139617da177c5730ade005a15ec9330c9e24f215ac6fb0df21654596429980020122147c2bf0dd10926493864f125508a6488864f1219083e477864f11d507f602681f683eb124446041e19126193c44741c98df60c4a0d7c8c3123a070408c41ad8092237a0bfc9db0d221f6205cc5d905aa07740ea8090811f06bc0ef40498df6023c37c80b9116a06b446c8049113a1bf409688d1119a039412e888281732364024889d03de07fc62c404980921bf4468404980920bdc45a82fb110606140bf404983921bf446880490e721cfc53740498dfa23440e488d911ba012446a873b1e022382024c04909b2237405c88d8839306b430a87170dfa1be42808a8c835b01240e488d5035a023c28088d317e2129c29d8efe835b36f40e488d50e7e023c47081ad0fad072637e82b480f301e417740b98afe02e20e0c387043506ce234827d0ed906b6469855318b905fe02488e082df1e640fa4159974217242e381bd036505565bb82d482a313cc67141418a0613445da80b4825f2e1c0ac4095810a025205dc00314cd017e147805e8047000c01140638176018a090c12100c502d605a8062816702cc031412b8256018a04cc09900c5004e009812e824f02fc2a389a88053003432f80290dfa1be4093810d004a2492093c1231249047637e80eb0c2a199c5bb865f023a142405f82fb0df23494199411d81d60474006865f124224243f78861123a239c1f2888a8247242410788bc823b1854093411b801a1be449240eb801a1be4014865f124a24741ee83e280531be401440918a8e0c7a038c1d5036900a601481610cca02440218c6d001a199c5bb865f0dfa03ac038816901fe0d34100831d0496152c08e80171c5a17542e8811b06b618aa08dc50b092e108207fc92117ea2492038c0c30a8e14040388e2c81d71994014809118da03ac37e800d169e199c5bb80ff063a0c6c0a3854b024218ec1148e2d00c606b40b485d503c20e5c1e8820a81ff00a4332809118da03ac37e865f02c2010c0068b77069a359419380ff049618ec18c837902f205bc08d8063024638b463780c30e221c3c0b48a3118f618aa091c00d169e197c5bb85d50ba20e5c1f98127038206b4518815503c2241c04f8a4281ff35941a686650052024463686fd0cbe0584021800d0cce2ddc1908205028e152c32382291c5a0b8466f816914621744388839d0c5503ae12681d5158e375419c40759e06247449088a50cfa293a014c161001a197c7818921004b3c0448e400d96ee003403a802501d600a4198880f018617541ea84d0804b197c01280ff0006316a07fc003001a0094381859880eb01d4075c00301d603c637d894e81d7009400686fb11be2c7c00187031be501d6001865f001a009403a894d12961bf46bc8d1880eb000c006802516ee03ac03a800302da142427b894f128224bc670891481d703ac001802500eb013403a40eb8006197c00680250cce342c03a86fd0006283c5e7800301e224c448b80eb119503c60018b6d017103261b28db48173238446a8ce111a101d64a788df16da250201dcca906c5003601d8011001a000c382404b8246018a01dc0110cce32a40018b770cca197c2b38def0a4605043a08cd8801b197c008802500ea00ec219863b009600340fe8003036a07540e78e1c809700ec3338cdc807701d43338ca9004a02e4064803b0ad2012a064c0750d5227cc00640b9849205fa03ac0110cce32a403a80631932154c01280031d05))))) (q (q (q (ReplayFast.packedGroup 6 0x186c04985050a12011417b85131262226449280a509ea07a42cf88e10412085c58c89c28307250c44c8931101621ec25c850513ea23d41ed80d307de28645fc82d307fa0f620b5c66f0cd63b820afc841100e257208cc05700a6153a052c00301e224ec012815f129a046432b80a50376142437d88cb1286327c1cc838709a50296001815f01e2046429d8d0b0a56089449d894d113224c45e1818f0cae095c0128207108a034c2cf88e1038e232c609858b14260294242848b06b20a120afc1190df6150c0af8d0b0a76059600180250a0a24c430d86fd122e08cc44c80d30b3e23840e388cb14260d3460a8b7309a60ed409581cb13ee07941f7415f800603c449d89430b6a009468582b10c3623d437e80b102b6232c0af8509033d057e022823103ca28ba0adc61b0376011428940b1804a0bdc058411b82560c82078c0f102b6000c0af811b0049056e0ad800301e205940b5804d0136342c00681d900e505ae001894e82cb000c012894e82b7000c078894f0006009407c804c81e3000c07840f99a16150c07c411f8fbe005a08dc61502bd036e06d807282172e340b58520820f17f40af41038b760b1c37b40eb8a761702072c26d029e016206dc1cf03b201640258548811b1bec0268921011a0094026820f123502360468025033a1bec07586130bb2175c0ee81d501ca0f0402c83b71aca036c63681210639039602683931e29036e024804d12420ca441288a4811b1bec0e4861301d601342ec85d7103a0f041db8074804b0234012812d012500961e586fb0dfa0234012892500f30be4026827b018227ac5824025922e22cc4a181ef12760234012893110f6202c021889901a62494026850510e601e44a680db093e126463680e5069a0bc2072cdfd06360c7413f823d0252005a06dc619009a14141c78c7b083e0efc0368d65062611ec63686b306720c1c685407981a607bc1518078811b23d4459808d11321bf437d80db1285023647a80930a120394465808d020617140cf410381260394465808d0572142449d860d066e040c337816d1249040e61785d881fb074c02c408d804a024c07288cb11661bf449888f5122e253404d848d054e1bec4a181ef07b6023449d80eb01fa0e7c2ee40fd91660a9c0db820c811b07bc0e1820c804b22cc01288f501261bec4a1808d01ca226437e80da811b232c049808d129a069c30683511275023635c809b011a24ec08d810b01fa040c00a86b90136023449d8025023e04641268c710c8201d470f8477020e0ad45f686b4823f042c35c809b011a24ec012811f0bf613ec15a411f8336042e35c809b011a24ec07e81030df6046c085881d1e0631c432084770d6a0a6c5f681b901f5042e08180150d72026c046893b00e617741e2810b049a01d2085c08d127617642fd8f0281fb040c07e808d1276042c0ea87070bb1042e35c809b011a046c49d41038d72026c046893b02361ae404d8103124a046410d81190a7603d405a4103804a047a07ec02511ea023449d80930a021bec4a186fd1166036c44c80e5068e232a06dc9170216204448b408d811a024c2538924811b0e6432b86fb193e250a01fc5c511ea092c0f686770d5637e2012c6fb12860234012873f116615fc1fb893b129a195c2da8bc10b8e22cc4a682a70cae250c43d880b108a036c361815b0d0210f401f87b90f761db43b1818306760e02012c0250c322534046893b01fa232c37d89430a163c0c4df81b70e1e38cc63782df029e12740cd824f0a8a2ff207ec08d004a18640fe408d8c26009437d873f0136046c30989d9033501d6320864508ee10da012c50b0df601d40468497093a1c5c04b86f9004a0134253821b0a760ed404f80fd0206304c1ef410385a20b6416d806300b203fc5c589a313ee080c56a40ff96761ad207ec09b1e0602c4636824917da005a012c50b0dfa1bec03a808d092e127438b80970df2009404d8f03016231b46318bed0d6a31e431f83930839009604b89210df6009203ac09700ea043428587170a2a1be437d86fd016203f42a8813d05721f5c1ad8a93032606bc2af802d0f8213744348d1e81fb1be404b80eb039101d6324808d093a142c04b86f90df60bf437e8013025a03ac026867100ea03fc13282710e95004e3368675027a014c137826504e20b9410080fd0636081419c83211baa2084034809913f2004a07ec1f50091023628583350df6025c086851501fa1be40e480290aa235ec0c9835b011a22a207ec50b0e2e025c37c81030b62059420f86fb01fa1bf4239847b0332145415241038a161c5c0818c63047d0cce7188048847f1be4285823e854b02c431f8f1a847f154c38b87d70161040e2858b4901fb142c37d86fd18f5025e30c873f09460ccc04b805708a612ea04bc33301fa0d7c28586190e7e1c5c251809708ba16a40818195032e2d24121801707220a9433783cc812f0ccc07e850b0c321cfc1af851509461be437d86fd009a08fc2a78053032e12ec2d880970cbe0dc4698813b0d6d025e02984bb079a268404b8015166a01b457e8d650d65025e0b4857d15d6025a1b1c05708aa12ea199c7ab0e7e128c28586190e2e0d7c1c781030b6211e42d980fd0a2a1be437d86fd009a2cbc0b4857d002a01a40be817716ce34c435b80970666198463240fd86be142c30c873f0e2e) (ReplayFast.packedGroup 6 0x174c1de814c808f0af437c800b008e0c840ad40478dfa1be437d8daf0016044c02380c90091011e37e86f90df6011c005402780da003401b86fd0df61be4005807303ba098413680270bae289c023c31b069a348a013c02700da00dc03981d9008e09b40e9826104ce077402b800d0dfa1bec01186f900160fc41de84c5099601d4190809d009201dc3ff870b01022cc406280e281031bf4663823a80ef0bcc6d740758dfa1bec0118037077a01b403981d903a6077437c812b0531009e036803700e6074c13381dd03b2003437e86fb00461be4005802707e235241de8099025613440248709020a38c2036c00d006e1bf437d80230df2002c685807500da01cc01383f11a920f141de80590a96012c09284d1039e012438480e11c6101b601b800d00ea1bf437d80231a1601dc6a483c5077a175402c804b024a01b4550810a80db1be4005804906ca32d40368253187e06d203bc037001a01d437e86fb0046342c37c800b09aa13342848bdb16e6154c58c8527183a005c224843902fa005403b84ec80eb1bf437d80231a1601d404085271a92112471d40818dfa1bec0118d0b00661c3438882370102203c26a85e70132042c599852081030f142ea8c6880eb1bf437d802300e6075401383f11a920ef402582d4804f02042eb400d806e1bf437d8023001a01cc0498d0b01ea009c085842f00b201d406181d502ca012c0c3854880eb1bf437d8023006e00340498d0b004e042c21780f500e601d402c86f903be0a647208125074203ea049c037001a01cc37c81d903ba09840e9826d12de046c14c40378dfa1bec01186f9034600dc049869b07e6036c02b8663094a04cc0858c3b0c8a3a7402484931cb6098c12f81af008e000455682e50ea6208c03141af8c361bbc385822a8267068c01b809306de19dc37c800b0c7a04cc0948157950e0c8a099c0930cee1be409940db834600dc049836f0dfa1bec01186f90016342c5c6842f0c7a036c02c81571aa6154c58f8048812700dc0d186fd0df6008c04581af1a1606e408585210c7e09ac0498b34837300dc0d181af1a9a1bf437d80231a161be4005808b00920d945ef80db101e02fc70c8aee835f198c410864116f2097c37587070dd1022e37e86fb0046022c0a588331a9a0494293828b029e036a01bc6fb0df2002c01b81a7125223a451d892a806f1bf437d86f9001600dc48741a38df61be454886fd034604f20d3c6f903471f9c00541758c8a191c574817507920dba06dc4d509a214145ef4093802a311a03ac0db03b2073c0c3851f00b20c5404e403b8dfa1bec03a864103360dbc04983a70075043e37d810f06dd067e5ee814b19de110a0bdc60d0cde0b520a6c063134604ee37c83391baa0c6a09bc085012d04ce0ad800a82331cfc30682fd021e1bf437c8133027615f408c41338b4605341b181a300b1046639f860d05fa043c09d85b1002e1b2414a85d70bb204cc08c8a9f13f504ce0db86f919de09b41028049133a22f2087c50f008e1cfc37e86f90cee01ac1d88195026e043c38781330b6216b4364819b02f60d842eb881d072619120cdc53b004505ee37c800b00de1bf40cc80cd0cee05ea0ccc8bb07a6228a066c8b707a6227a037c8c1019a01bc454417b950205de461807f115504ce382850f008e0654005855302fa05ec0bb810902ba07fc392410f832a1cfc287810f02661c5a09bc1950e7e143c17c8515021e04ce367817b0b6101362868132806333bc5e4402f8582237a016c309062204dc3ac402b908200ac37d8834805700ac41386fd108100ae41588410bc200c4026853b00563ba4017881a8057013410d809f005600b40778812831f1cfc026853b04361404251845d02922ff2018c003108a20bc2ab802d0062139a0c1c2c3043d0596025809c80d301a419c415b92c2012208ec53716a5041e30b8ce281e3140c69280bf05cd03b6060885b03ae3492058c8771bf60d6c37c887a814f0ed426640a58cbe0a8204dc6410dce029c14482b281273ab46ca4091801a2ecc12c4039801a041c4ec402580b233bc4e2400b812600e40058025066e142c15c82cf013e3082012c025001600e428588cb05ee1bf448b809305a202446f681d711c2216c436409199de01641df84428017002c049403f8bae17641e281cf03b2024402c400b924a00e4012800b1276185401f8011013602c40f0403f804a00e429d8073039e076418f400b8072129c29d8501004a17141748bdf1bde3a345c68ea5001600fc48b40398df6024c01c809b03060094052893b0c2a04742ec85d7039e07641de83c500b20c5426880f1124902964928039129a195c4a185b50126060c0528a75099900e60498025030600e407688cb066e0ae449280a5174d03b617d80c1160a31f40dd84d306a6087201cc039004a060c498889901da1bec17b892503d2167c13f8ded11c103b60c18039124a02947364039924a00940c18931014a134401c88e11d1a10bc21a80ed1132063c50588cb0186016437d82f702ca056a076c1bb02da02d41a28ae900b20ac4139403983060294268893101da22640b68ae901ea009c62080b5007209340948cd5064503b6052818309a2027c49886fd01da245a0c1c6fb012614240cc81831195066604985091132250c28288f5097227d4405887b03320f944a64199804a)) (q (ReplayFast.packedGroup 6 0x2ea01cc5fd19c6141469d83c313b200e408285f707d60d5a082c6a9064e17d420d41018d2e1ba207fc001128103ee30783c309fe128c07a842103b2010a07ac4ff19de2eda078c0e9061d03ae5de8c128157015c0f940a38322008c3c4402185220082037c0a3015601ba036c06d02dd038e1f58499083d038611782670461036e000892281b31a0c01d40cd86b63162064c35b0e6503160ca8cc7021102ee43584d481730bd46a140b180c6134204bc05300aa099c4c9408d8c1e177a032c2bd00c9021663684bc80cb01944a3407181ba0272024c6550ca6001201fc2871be500a600b89cb052601c2000c029000224640d3804880531be40058001017200fc37e802902d2105445e8085124202341c2816112350216285873f0c32025c17b871680df011c002403f80021bec48e803f0092000444580290dfa00040b4881111cd012637e8001121100fe02486f9017200fc042810d0df2271c00540498a1e000437c800b0dfa1bec02482f900de1cfc38b891d0dfa00044848001114a1834058891a816b00cc002406f821a247448488a50cfa07bc5ac85ec8093000437c800b0df60a5c45e403f86b6002a014c0010df61404014873f009204b4306806f007e02140b580f10bae17641d383bd04ce02d4373811909a100fe01f806f809200a428082d102f5012600086fb123a00a403780490c360bdc0f040498002229401480970e7e01bc12786fd00922434447825d11d50126014809700020124058c21911cd012637d8029012e01bc28082d100021be400586fd02023c9c33b819f03ee0122037c6f90052002c37e86fb007e021409b806f033203340bb83db000229a4452403f8df2000400586fd024500a605d86f900161bec0588615007e00a40ce40b18df2002c37e86fb0162243c780891281631bec37c8001001624740588f01021902c609686fb000202c205dc6f900021bec0b8800a81731bec000891c81630ecc5ac820a805700ac0c140a98162057a04cc0b100560562049c0b1005606ca028c02b00a1024601580b114f5022e058802b0ea9020601580b10ed501e60158b9a80eb02c4015812e80e700ac05880d880db00ac3ab405b80561d42023c02b0e9100ee01580b112b500de01580b10ee100ce058802b0ed9009e01580b10eb5008e01580b10ecd004e01580b100b500460588764801b02c43b1400581621d82000c6fd0df6008c37c80010336086c2538501001a35244d18129000a1924019827104de099418d8011176a35bc04c4011894e0e6400582e9040627dc09583b5056d001637e86fb00460004253819b001a3524280821b0df2002c002801305d2004404b8bdf13e21482009c143176a0b9c1d380988023003415e86fd0df6008c00084a70732066c37c800b027a0ba40b380751aea15441c28a81008e23c2006c001001a1bec00886fd00461be4009802703821542013c6fd0df6008c28084a705a20bdc01384531c1231a2013c2f70dfa1bec011850105a200340cd8def04361be407a80bb00c610bc0e68d1b18de03fc1a440138022000400686fb0dfa066c6f780230a02129c10d86f9004e0b4451c801301ea02ec031842f00b2074407f8b8a80271be437e86fb08a6004a013c0110002003437d86fd033637bc01184a704361be4005855105e6012407580170496354c013845300b209c40488dfd13f20a6c41f40278df61bf40cd8def004603ac00b824b001a086c37c80f50176371c5f68641085e057407280ff01310046000800d0df61bf40cd8def0046129c10d86f90016004411183c5007e01cc05c881d01ca190435a8bed0665003637e86fb00461404253819b001a00441118bb5078a0d8401f80b9103a00ea006c6fd0df6008c280800d010a186c0f0818f05ee20a2006c6fd0df6008c28084a7001a05b409b810f17b9003637e86fb0046129c0cd8def184a1404021824310522f7c1688b8d06de2cda000c6fb0dfa003400086f90016008c0968079006e009c03680811216243c486888911462ec4045810081031bec37e800d00021be40058023025a01e401b802700da0204446888f112221fc2ab8101163e022e33b808b0091020606986fb0df2002c036835b0fce33ec178406d8dfa1bec011800d0a0a00dc00086f90c3e0bdc38b874500da0cc468582c915d2071c75381d70692098c17186d312de132c1ff406d8dfa1bec011800d0a0a187c00082f70e2e1be401b806d0e8a002c26684d1076a030c031805915d203a45c581ff00f9000637e86fb0046003409686f90016009c37d86fd0df2008c00680010102187c11986f900161bf404985651215024e19b86f900160d6c37e87e715322222040c00b11761f9c45f40018dfa1bec011800d025a1be4005806f0002154403ac1930451000637e86fb004601d468580370df2000402482450016052c0ba867706de146403bca870b1901d637e86fb0046003409686f90016009c37e86fb0046003428284d1006e04b437c80010092022c1b7812919aa0572036c541138900de00686fb0dfa008c09686f9001601b43eb87dd006e35f2036c7d71afa358c45387e71e4d011e37e86fb0046141413f8057099a13446a483b513460264636824103a204ea01bc0a905b9009e54887e70279003637e86fb004600dc006806d004e19ac138826504de011c16f82e50e1e) (q (ReplayFast.packedGroup 6 0x4be085818e81ef0a3414d80e481eb05d40bb8058816305f40bd801680d3387c2f34047825205f40c740298346000c0a6800b025e192404a80f5005205d40bb805903ba02c2014c0290c92011c07a8095000605340058c6d00d2000c0a6800b088a0eec06d810b03aa02c65ba80010e3d01a608b8a79033d00a6324812f008e03d404a8003016203dc18d8069064235940148125021601640c084a10776115a07bc0b10c92011c07a809503322dd453c81b101ee033e09283a3021502de08b819f001502c632480f5000602540a68117001607740d040ab84be0ab419c4047808e021c0d6834f022e02542e28003013b002c3e88008808f02540d68649008e03d45ba80030093045c07f834f0fa2002a023c0f503b604ac0d6815103b607540ee81ad005e045c023804901e2078c02c80b7192e033c025809c8093045c05881ad005e076c0ee812f008e0ca43248a790bf207541fb819d078e02cc055873d0016325c0678a490139011e3248a7902560d3c08c838307761c0c02c80e90262012464b80d5008e079c175419d835a01e43818105944a03a2058c12f0c92025407a81a301620e6c2fc8b75033608540ea80630062041469280e918da01e406981ad005e288a058c1a301ea02540ce80f1025e192407f81a7005e27a409581a903ba07546778ee900f2097407484f1176a02c20d4c9e902760d041a18b3c834f068c324809501ea03fc4f4812b03de000c0a682ea8347045c04a80f5010e045415c864906b6307c0db81a196ea067e3e880fe833b0254097808d01e9059e2ff86a303f60abc2fb86e902ce175a02ac2b100a9066e1de85d68333000c0058117142203fa0cbc11b03271f9c074412f800604bc0058703031b00040c4c14d0e3d049e15c808681ef0c8425e80f681f7325404340b5831a062405a40f5822e1934089408d811a049c123408d81f603d4335808c8323065c0bb85aa80a7014c36040db8a4e036a0c7c52301b5012e02580da831710c406d41878a82036a0c1c51d01b5049609280da825304a406d4181885a036a0bec56d01b505ee2b480da82f3159c06d41778a7e036a0bac53d01b505c629d80da82db10cc06d4169886a036a04cc42f01b5020e2e68098804b13fc012406f8c22020a00ec01d00dd0136026841680af015c18b40e38c06038a093c507024d04462fe811082cf0e441ca41658a42036a0b0c2ef01b5057e29480da82bb14bc545400180022efa082c001020900fe000803e81970004065402f800200ba054c0010151056e0008bc682b300047684155800209da0a9c00103e1006e000801a82a30004755414d800217c20a3c0010f35050e0008de0827b00041b9413b8002345209bc001060504ae00088b08237000449741198002201a08bc001128d044e000894a821300043a140f1800223ca074c001122903760008904810f000446440798002225a03bc0010e0901d60008938806b0004001800b026e154c06d80350cee0dbc03b8ed0806b0004001892f120a04bc09b800b01b615742ad85530a5e201c07488df1da20d54194807501ba044c2948523006a10bc43a81a100b204c403c803b050200bc18440798f0601e408b8087097d037600088df005e0c2a01ac0010016237c1aa89b10a52269c291842f10ea016405b816501ba005c1ba803480eb000446f83290006002c1aa8075119103a60748119061e046c078887502120c7208cc84b167209340a581251b6e0c82078c30f023621d4084811881d303c40748875023614a42178e1318da046208dc125023604aa08cc9b1097a269c08c8016826f000c3eb800a826737f406d412f8002000c554412d95ca095401940c181823512091c0011c95009e01387c8823734e412d411982fa05e42948ccd0139030669f84510182216c6368cf681ef06c407b41158006002a087c54301b5000e00180da821b2fec06d410b8256036a084c1530695002e005894e811302245d140c1818237aa016c1a90059041617282e103b63b6a07cc2050c81029e05380b081cb1b9c2cb86e8806b0b041948ab1168e0c240f2803480130cdc62c82b90011003632d800c817726bc058408f8f2e00da021c3e105860baa01cc7a3055100562fe89d90786054469d8ce30a0e0054541830100722ddc021831514d6023c1a686ff0175023e02185fd13b2005401c8b770cca0f0c5418ce30a0e34ec0a886ff011d010e2fe89d90072197c1e1829d0c6e010a047c08f06020c5453580bb18ca07fa021c0150bfa0f0c2ed83e90086084c2fb40398bfa338c28383c3002a2a0c4ec8227007225145358b730a0a039402c85e719da248a072c5fd13b206ac01cc5fd19c6141401c8922811f051c0a18a6a807317f44ec86ff1a76338c00a866f00720f0c54183010a0e054411380f90316154c58c82510402023a05dc543169e023e39081148073053c2c08a6a802b17f467185070a0a34ec1e185db13b200541cd866f007207540d886ff1d2e023c26a85811835023e5b980e5064100e62fe89d9002a19bc67185070a0a0f0c0478b66802b17f467185070a0a0f0c4ec801500720554047c0c309aa160473540439a760f0c2fe89d903020a742358326807317f41e185db03aa089c4ec8945035613542f3829d00c500562fe8ce30a0e010c1e182270bb627640478b67103a005401c89450356) (ReplayFast.packedGroup 6 0x1562fc80530d2e02945be8bc5172e202438183190bed014e10a80008097012c0cf403b8002128c286827905ea0104289842108a619ca007c0010946180c28682f50082003c27480e307d2014c05980c4804b0004251860309fe05c4168803b1dd2133401281d1026e03641df813b18d205f4134828e80a70afc571801680130004251860309fe03b40b880d905a200ec0be8009004a07e415f81b50562099407240438c8218fc04d8d470c1e2de201dc00109fe029a004c00103ae073467780ba800b0b2c000c1150e32021c00085e100120012000c003000100c607f803100150006000800b022603fc018c67d031100660ba86650132014c0d1401182f203d40ce81a6801b091407a4007808e068400b4001800600340088001010e002c00387030032010a003c087002200040d6832f001617842e286b90e0603a41b28b5b149a035c3ee809d1382001c013402183f6123a00cc5f9003200840be81290062011c0af817700d100c60ca812902fa01ac2fc84a30a1a04440c885ab0cde05d407a8071020210e40af4021803217e415f803100e6005c010817701ea19bc15686e70b421ba2010c2bf0bf2005c01d870300aa01ec092810d17de17dc17f8021064501ee2fc866f01ca03dc15682891acd01ce2fc849b02f6015404b80f480e309a40554055831e0594092806880770afc38185f90076005c0fd816707f619bc5f78177021900ee2fc849b02f600ec02a80f4807717e4098818f024a19ba018c2bf003217e4251850d022200c40f18097007603d402c8191021a05ec21c40318a1a128c2fc800f00820fac210801703f6059c15785d502a900661cd81710a0605ac2688b75028202fc07e40018062021c00580ff01ba000407484ad082900060a380ff001601c4006857f002213640398117005200042de80190e3e1c74318835d02d101ce32f81bb02f2063c0bb80f5035e091433b815680e3002c018800d0afe021c07f80dd035a0cbc15d81df16ba0d544b0801906fa270434980a280630034008807702e202342788bc902f201fc038816500e600c403d83a7011e13ba03fc17109e205e406f40738cde052466b407182e213c40bc814101bd00360058087001a178400880098b8a0022037c697013500ee052881d16f90036006800b006a0632006c011010e002c07f800d019204aa006c11b001600340d680770212002c083818d0c22197c5e2819b078a00ea006c355139a0032036c10f00b100ee308865f01e601bc557836f02420c540384039821e061c02c401180060016005808700ea051c00281130cae0764063814d01f6022469b8139010500160a3800b000a021c03a811900221ae401c81ad007617840a6807f057203346098c1f037a0224039802902b6171c303838900d901ce609809f0d2e052c3818d25008703a40c280788077002c0438075023203fc2da803b01d2053415c841509663444048403b810e001400884f102e203aa01cc2bb06aa1c844cd871f183e0064049827d0386071401c403386da010a002c003000a016c0a14005803a046c08487030009003657282bb12c20d5458f8469172a2a3c0448072800b051c005808700ea004425c80ff001a0c140028029022e00040918c010ca2263468981bd050608e45654005828e021c35c800b10be2b94002807f1802071414180330f460aa40a6899a800b1ae400581190cba196c0028553023e06ec0c7810f00b230441a6828300fe072a002c65b0cba192442f87230e3a04b405a8677000a06cc240829e801b06b4006868712c100362da8087023206b415d832f02fe0a0c09f8037002600ec3bd87a1014200340a98c0106561bdc3898135015d003619782bb0cba003416782cd026a0882050c087035a0cbc08c832d001a054c60080a1038a020a006c65d001905a6231808a823f061c33081c8823b066408f40f38dca2de431f40d982e20472004c35b0011023e07982aa80bf1a5c320860309460364374805f1981010e1b28a4d1382010c047412782d2191a06cc4a30c061b92063caf3003200ec06c89ad0911016e381801d832e002a008c01d01ba03fc03a8127010e07742da83ad010e077c08c8147018e12c4257801100b606f416641df867e2e120eec65d03b30cf40e28c008377049457481ba839f05e427c84a3023b073c2d5401d8e06037407484ad010e01d415c8a8f0c0e307c3d785b9038a047400e41d582ca05a409741d382c205b2016cb6d149a2d6c1608365005905b60b6818f0252005a06fc165031e01ec06f41cb8ab6157400980b50f4a072a0e7cdbf031d072e1bf821106f9034606e80e9095a0342013c0270d290346068807880db001c03641c182d207020e4c09901b606ee0dd812906dd071e30281f90bed053e0bc8be102c905160a7814509aa067e06d8b71031d062e0c5819e817702ec02c41ab8abe06aa0e0c3b5053905b60b68164837704940dd8b39021506ee0b4863e83730dac349871e826304c436a8164836f07e436e41a39d52005c0be816480a705b402981a281b31a1406c41b38a6a161a0ccc6a9033106c65f7847902c906be31f814b01320162098c19b026106ae1eb84e681ab035c06a80a88353154c0c841a780b204940c741a381ea06860b6819f82f60592018c2e7017e00c20cec09902c906660b6863e820f13cc0834131955e)))) (q (q (ReplayFast.packedGroup 5 0x1d4000800f00d2053401a815b007a005c015c11902b6045c06e84ad00ea1c7c3eb868f0d1a15840288036802f128c00086030012037407484ad000614ac2e3804707320e9402683eb002e09d408c814d0016270455e803700561bda022c00b0102062201ec15b019500d6000800f0a1a128c001800b001a017c0d68ae903522c7a012c0010006016a00acd0f03590026001800100120e6c2fc805300b2023408784d5077a00540258145014500560008009002a008603780548013000c0128049001600d403c80750002029c0a680e901a600240788045004204ac01e80ef05e2321451481ab157a02240f580a8804300040048171008e0afc010806d00fe071c0d8897880db0534005806d0216024a010c0010c0a05c40c58017055e07ec010822d07f602141c884d480db023c3908553010e04ba024c03500f206b408280438e06000201ac00300d6009608d800b00021c0c0c94001800601dc00580250002010c0c64001835a01240d6802500020272012c025001602840058197015e00940a680b700da00d2057c025001602860a680ff001a1f4408b4025804a04f2045cd0f01d1009605080dd01fe01d42da802501d212b40654025804a15fc0d6832901fe002c26c81b90fae0564348808b02c60dda050c025014201dc053c17109e2029a012c1ad009200d4012813c813b054409540258236009403c859f035900960d6800b02360d5401289cd01d1007e33b801e81032af40404097858605ba049c4bd063a270c0c7408d811a19bc04e4083810601843328b77011e049404984bd012d01be2fc80010cbe0034084806e815b023c0994087830e06040b240438cbe310400081bb001a010c0e9816102be111c0474073810e09144108183064100360398087001902ae03f81b6812f05b406d89c30132025a053c1cf029d01b608f81bb011e12f419081d3048a01b2000c9c90001029605c80008147327400040a181da0002031c0630001027e0598000813b0b54000409b87560002030c0610001025e6ce800080af015c000409595e20002049ce01000102462748000811f31b4000408d81860002002c0050159021e1a08000810b0b6c000408383b6000203fc1cd000101ee17a8000808704240dd8c41008603e40b0863d02bd00ee03d80f514f200ec067819e80f7000432f866f0686049405e8c9d181101c6307805300e201ce07a803a80e3000430781e3042a31b402c8125017a327427e406b800205c4774400d8376003401dc03b000101a6324805f012900ee0dd803a801b0034190403b81b6001c04c8084801f00043028af1001e2ba401d402581820002004c0090049) (ReplayFast.packedGroup 4 0x25843428032802b002c0a6871f00120014006800b029a005405580170e0603a410386850d06006c06880790026034c64d809705e1006e00480ab0e06182c005804100f61f5c00e85530a1a07540ba80f5015a038416b8172802f00240e08063021601b402b8038802b0024000870301d2182c0d6802f0652258458f8677007e326c1848079046a010403d80950c8e049c4bb86410122026404f80a50ce9003e00280090c92195c0308074801b1784004c0030062001608980018006002406e804301d212b40128005000217e4029800d0136005401d800e802b005408b814d0012037402180e9095a002c0d6802f0652258437b862f06110056006800100420012006c005000217e400480dd008603a4256800d001f01e4069800e801b001400085f900a6078c02c80250946002c2868071032201740d6400580ea002406e8025000a01e4021801701e2003408b802916f5003607480030016003400a4017808603a4002807901a6000c004800101ba12b4301800f829a002c17884e5003e0622002c0250006002c00480010bc21ae4073804301d2003c00d814d002e053406e84ad0016045c0ad802b0a721bdc26082c5008a1de400240178c5a00340d6802f0652069458f896102c6157c0df8026801f002406e804301d212b400180250016)) (q (ReplayFast.packedGroup 3 0x1e00480ad02ea001c0238066800f02b40ba89dd0496001a009c05b0011003e00780dd035a002c00880e9005e00141b2807506ce12b43c086f7020616e406a82ec80231c0c004400f801206b40058703001e01e4035803f163d003e0048703011500360018009001a020c00281ad0016081c4b081a5163e1a1434181630046004c3c3879900590036005801501e2003400780dd029a1c7c004800500ea057408d80ab0cee005c0748179002201cc0ea4017801202ac03a88550a5638640ea400f8016053403e8009001a1c0c07480ab00161f9c08d817100da001c1258126801b002c002800d005e06b403a800f040e) (q (ReplayFast.packedGroup 2 0x23c0568125097a0c844e1863b02bd00260048007000a0044005811d0fbe04a40cb80190162023c19c830d048a005a002c005035a0034428812a800f000c002800f001a04ac0098007069a2d7c192801501620ce4122824d002f03d40ea401580121aac00480010fbe092c25e81270c8e042c04c804f0ce9) (ReplayFast.packedGroup 0 0x60014000800b00ca0622002c003000a001c004866516ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h44 h45 h52 h58 h59 h61 h62 h64 h91 h105 h122 h123 h125 h190
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := posOk (f:=f) (i:=190) ((endpointIff z 61 (by decide)).mpr h190)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u209 := (R u210 Z3333 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u148 := (R Z3509 u208 208)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3930,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z948 u91 91),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2678⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4016,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1126 7),Z2011,Z2813⟩,⟨⟨Z569,Z4118,Z569,Z569⟩,(R (R Z1424 u91 91) u96 96),Z2261,(R u123 (R u121 Z3037 121) 123)⟩,⟨Z739,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2444,Z3441⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3952,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z990,Z1851,Z2694⟩,⟨⟨Z424,Z4037,Z424,Z424⟩,(R u32 Z1168 32),Z2051,Z2838⟩,⟨⟨Z612,(R Z4136 u45 45),Z612,Z612⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z792,Z1698,Z2475,Z3524⟩⟩,⟨⟨⟨Z187,(R Z3973 u60 60),Z187,Z187⟩,Z1035,(R u6 Z1924 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z463,Z4056,Z463,Z463⟩,(R u57 (R u27 Z1229 27) 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z661 70),(R Z4155 u60 60),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1512,Z2360,(R (R Z3312 u96 96) u126 126)⟩,⟨Z858,Z1731,(R u57 Z2503 57),Z3754⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3997 u45 45),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1089 70),(R u7 Z1968 7),Z2782⟩,⟨⟨(R Z524 u91 91),Z4089,(R Z524 u91 91),(R Z524 u91 91)⟩,(R (R Z1318 u89 89) u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2904⟩,⟨(R u7 Z697 7),(R u27 Z1545 27),Z2401,Z3372⟩,⟨Z894,Z1768,Z2594,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3934 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z952,Z1834,Z2682⟩,⟨⟨(R u1 Z376 1),Z4022,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1139 71),Z2023,Z2818⟩,⟨⟨Z575,(R Z4123 u45 45),Z575,Z575⟩,(R (R Z1450 u61 61) u157 157),Z2265,(R u123 Z3084 123)⟩,⟨(R u32 Z749 32),(R u1 Z1649 1),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3472⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3960,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z998,Z1879,Z2698⟩,⟨⟨Z437,Z4041,Z437,Z437⟩,Z1186,Z2061,Z2844⟩,⟨⟨Z622,Z4141,Z622,Z622⟩,(R u62 (R u32 Z1485 32) 62),(R (R Z2328 u105 105) u125 125),(R u123 Z3243 123)⟩,⟨(R u1 Z804 1),Z1705,Z2482,Z3632⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3979,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1043,(R u70 Z1941 70),Z2753⟩,⟨⟨Z471,(R Z4060 u60 60),Z471,Z471⟩,(R u57 Z1235 57),Z2158,Z2888⟩,⟨⟨(R u70 Z670 70),Z4161,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1531 u96 96) u126 126),(R Z2376 u126 126),Z3317⟩,⟨Z868,Z1742,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4001,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1097 70),(R u7 Z1978 7),Z2791⟩,⟨⟨Z529,Z4105,Z529,Z529⟩,(R u27 Z1339 27),(R (R Z2196 u59 59) u171 171),Z2908⟩,⟨(R u7 Z706 7),Z1550,Z2410,Z3378⟩,⟨Z902,Z1775,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3942,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z977 u28 28) u52 52) u148 148),Z1839,Z2686⟩,⟨⟨(R u1 Z383 1),Z4026,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1148 71),Z2034,Z2823⟩,⟨⟨Z579,Z4127,Z579,Z579⟩,(R (R Z1454 u61 61) u157 157),Z2269,(R u123 Z3088 123)⟩,⟨Z761,(R u65 Z1670 65),Z2464,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3964,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1002,Z1889,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z448,(R Z4045 u60 60),Z448,Z448⟩,Z1202,(R u57 Z2074 57),Z2853⟩,⟨⟨Z633,Z4146,Z633,Z633⟩,(R u62 Z1490 62),Z2342,(R u123 Z3255 123)⟩,⟨(R u65 Z824 65),Z1716,Z2486,Z3661⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3984,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1053 u69 69),(R u70 Z1949 70),Z2760⟩,⟨⟨Z481,Z4080,Z481,Z481⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R (R Z2166 u105 105) u122 122),Z2892⟩,⟨(R u70 Z677 70),(R u32 Z1536 32),(R Z2381 u126 126),Z3321⟩,⟨Z876,Z1746,Z2580,Z3897⟩⟩,⟨⟨⟨Z315,Z4005,Z315,Z315⟩,(R u70 Z1103 70),(R u71 Z1994 71),(R Z2803 u126 126)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z4109,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),Z2250,(R u57 Z2926 57)⟩,⟨(R u71 Z721 71),Z1576,Z2420,Z3385⟩,⟨(R u27 Z913 27),Z1796,(R u123 Z2629 123),(R Z3922 u45 45)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3946,Z35,Z35⟩,Z986,Z1847,Z2690⟩,⟨⟨(R u65 Z399 65),Z4031,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1155 71),Z2043,Z2834⟩,⟨⟨(R (R Z604 u5 5) u45 45),(R Z4132 u45 45),(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,Z1468,Z2304,Z3211⟩,⟨(R Z786 u96 96),Z1693,Z2470,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3969,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1025 u5 5),(R Z1901 u69 69),Z2730⟩,⟨⟨Z454,Z4052,Z454,Z454⟩,(R u57 (R u27 Z1220 27) 57),Z2117,Z2859⟩,⟨⟨(R u6 Z644 6),(R Z4150 u60 60),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u62 (R u32 Z1496 32) 62),(R u62 Z2348 62),Z3295⟩,⟨Z847,Z1724,(R u57 Z2496 57),Z3689⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3992,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1063 6),Z1958,(R u62 Z2768 62)⟩,⟨⟨Z496,Z4084,Z496,Z496⟩,Z1307,Z2170,Z2899⟩,⟨(R u7 Z688 7),(R u32 (R u27 Z1540 27) 32),Z2389,Z3327⟩,⟨Z884,Z1752,(R (R Z2589 u113 113) u122 122),Z3904⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4010 u60 60),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1116 7),(R u71 Z2002 71),Z2807⟩,⟨⟨Z564,(R Z4114 u45 45),Z564,Z564⟩,Z1417,Z2254,(R u123 (R u121 Z3026 121) 123)⟩,⟨(R u71 Z729 71),(R (R Z1585 u91 91) u96 96),Z2430,Z3412⟩,⟨Z928,Z1800,Z2674,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3931,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z949 u91 91),Z1826,Z2679⟩,⟨⟨Z368,Z4018,Z368,Z368⟩,(R u7 Z1127 7),Z2016,Z2814⟩,⟨⟨Z570,Z4119,Z570,Z570⟩,(R (R Z1426 u91 91) u96 96),Z2262,(R u123 (R u121 Z3039 121) 123)⟩,⟨(R u32 Z742 32),Z1640,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3443⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3956,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z993,Z1852,Z2695⟩,⟨⟨Z431,Z4038,Z431,Z431⟩,(R u32 Z1172 32),Z2054,Z2839⟩,⟨⟨Z613,(R (R Z4137 u45 45) u60 60),Z613,Z613⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z795 1),Z1699,Z2476,Z3545⟩⟩,⟨⟨⟨Z188,(R Z3974 u60 60),Z188,Z188⟩,Z1037,(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨Z466,Z4057,Z466,Z466⟩,(R u57 (R u27 Z1231 27) 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z664 70),Z4157,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1513,Z2362,(R (R Z3313 u96 96) u126 126)⟩,⟨Z860,Z1733,(R u57 Z2505 57),Z3756⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3998 u45 45),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1091 70),(R u7 Z1973 7),Z2783⟩,⟨⟨(R Z525 u91 91),Z4102,(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R Z1319 u89 89) u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2905⟩,⟨(R u7 Z701 7),(R u27 Z1546 27),(R Z2404 u45 45),Z3373⟩,⟨Z896,Z1769,Z2606,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,Z957,Z1836,Z2683⟩,⟨⟨(R u1 Z377 1),(R Z4023 u45 45),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1142 71),Z2025,Z2819⟩,⟨⟨Z576,Z4124,Z576,Z576⟩,(R (R Z1451 u61 61) u157 157),Z2266,(R u123 Z3085 123)⟩,⟨Z752,(R u1 Z1650 1),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3961 u45 45),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z999,Z1880,Z2699⟩,⟨⟨Z440,Z4042,Z440,Z440⟩,Z1190,Z2063,Z2845⟩,⟨⟨Z625,Z4142,Z625,Z625⟩,Z1486,Z2329,(R u123 Z3244 123)⟩,⟨(R u1 Z806 1),Z1707,Z2483,Z3641⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3980,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1045,(R u70 Z1944 70),Z2754⟩,⟨⟨Z472,Z4062,Z472,Z472⟩,Z1269,Z2161,Z2889⟩,⟨⟨(R u70 Z673 70),(R Z4162 u60 60),(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1533 u96 96) u126 126),(R Z2378 u126 126),Z3318⟩,⟨Z872,Z1743,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4002,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1099 70),(R u71 Z1988 71),Z2792⟩,⟨⟨Z538,Z4106,Z538,Z538⟩,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),(R u123 Z2202 123),Z2909⟩,⟨(R u71 Z714 71),(R u27 Z1552 27),Z2411,Z3380⟩,⟨(R u27 Z903 27),Z1778,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3943,(R u65 Z32 65),(R u65 Z32 65)⟩,Z980,Z1840,Z2687⟩,⟨⟨(R u1 Z386 1),Z4027,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1150 71),Z2035,Z2824⟩,⟨⟨Z580,Z4128,Z580,Z580⟩,Z1456,Z2270,Z3095⟩,⟨Z769,(R u65 Z1673 65),Z2466,Z3496⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3966,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1003,Z1892,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z450,Z4047,Z450,Z450⟩,(R Z1210 u96 96),(R u57 Z2078 57),Z2854⟩,⟨⟨(R u6 Z635 6),Z4147,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u62 Z1491 62),(R u62 Z2343 62),(R u123 Z3256 123)⟩,⟨(R u65 Z830 65),Z1720,Z2487,Z3665⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3987,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1054 u69 69),(R u70 Z1950 70),(R u62 Z2761 62)⟩,⟨⟨(R u27 Z484 27),(R Z4081 u45 45),(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1294 u58 58) u154 154),(R (R Z2167 u105 105) u122 122),Z2893⟩,⟨(R u70 Z679 70),(R u32 Z1537 32),Z2382,Z3323⟩,⟨Z878,Z1748,Z2583,Z3900⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4007,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1105,(R u71 Z1997 71),(R Z2804 u126 126)⟩,⟨⟨Z554,(R Z4110 u60 60),Z554,Z554⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),Z2251,(R u57 Z2927 57)⟩,⟨(R u71 Z723 71),(R (R Z1581 u91 91) u96 96),Z2421,Z3386⟩,⟨(R u27 Z916 27),Z1797,Z2630,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3947,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z987,Z1848,Z2691⟩,⟨⟨(R u65 Z405 65),Z4032,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1156 71),Z2045,Z2835⟩,⟨⟨Z607,(R Z4133 u45 45),Z607,Z607⟩,(R (R Z1476 u89 89) u125 125),Z2306,Z3231⟩,⟨(R Z789 u96 96),Z1694,Z2471,Z3519⟩⟩,⟨⟨⟨Z141,Z3970,Z141,Z141⟩,(R Z1027 u5 5),(R u6 Z1912 6),Z2736⟩,⟨⟨Z457,Z4053,Z457,Z457⟩,(R u57 Z1223 57),Z2135,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z648 6),Z4152,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u62 (R u32 Z1497 32) 62),Z2356,Z3296⟩,⟨Z849,Z1725,(R u57 Z2497 57),Z3690⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3994,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1069 6),(R u7 Z1962 7),(R u62 Z2770 62)⟩,⟨⟨Z501,Z4085,Z501,Z501⟩,Z1309,Z2181,Z2900⟩,⟨(R u7 Z691 7),(R u32 (R u27 Z1541 27) 32),Z2390,Z3328⟩,⟨Z886,Z1754,(R (R Z2591 u113 113) u122 122),Z3906⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4013,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1118 7),(R u71 Z2003 71),Z2808⟩,⟨⟨Z566,Z4115,Z566,Z566⟩,Z1421,Z2255,(R u123 (R u121 Z3027 121) 123)⟩,⟨(R u71 Z730 71),(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2433,Z3415⟩,⟨Z931,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2675,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3932,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z950 u91 91),Z1828,Z2680⟩,⟨⟨(R u1 Z370 1),Z4020,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1129 7),Z2019,Z2815⟩,⟨⟨Z572,(R Z4120 u60 60),Z572,Z572⟩,Z1428,Z2263,(R u123 (R Z3050 u91 91) 123)⟩,⟨(R u32 Z745 32),(R u1 Z1644 1),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3445⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3958,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z994,(R (R Z1874 u5 5) u45 45),Z2696⟩,⟨⟨Z433,(R Z4039 u45 45),Z433,Z433⟩,(R u32 Z1178 32),Z2059,Z2840⟩,⟨⟨Z616,(R Z4139 u45 45),Z616,Z616⟩,Z1481,(R Z2326 u125 125),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u1 Z798 1),Z1701,Z2480,Z3550⟩⟩,⟨⟨⟨Z189,Z3977,Z189,Z189⟩,Z1039,(R u70 Z1938 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z468,Z4058,Z468,Z468⟩,(R u57 (R u27 Z1232 27) 57),Z2154,Z2886⟩,⟨⟨(R u70 Z667 70),Z4158,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1529 u96 96) u126 126),Z2366,(R (R Z3314 u96 96) u126 126)⟩,⟨Z863,Z1736,Z2541,Z3757⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3999,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1093 70),(R u7 Z1976 7),Z2785⟩,⟨⟨(R Z526 u91 91),Z4103,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1320 u89 89) u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2906⟩,⟨(R u7 Z703 7),(R u27 Z1547 27),(R Z2406 u45 45),Z3375⟩,⟨Z898,Z1773,Z2607,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z973 u28 28) u52 52) u148 148),Z1837,Z2684⟩,⟨⟨(R u1 Z379 1),Z4024,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),Z2028,Z2820⟩,⟨⟨Z577,Z4125,Z577,Z577⟩,(R (R Z1452 u61 61) u157 157),Z2267,(R u123 Z3086 123)⟩,⟨(R u32 Z755 32),(R u1 Z1656 1),Z2462,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3962 u45 45),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1000,Z1883,Z2700⟩,⟨⟨Z442,Z4043,Z442,Z442⟩,Z1193,(R u57 Z2067 57),Z2846⟩,⟨⟨(R Z627 u69 69),Z4143,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1487,Z2340,Z3247⟩,⟨(R u1 Z811 1),Z1710,Z2484,Z3642⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3981,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1048,(R u70 Z1946 70),(R u62 Z2755 62)⟩,⟨⟨Z473,Z4078,Z473,Z473⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R (R Z2164 u105 105) u122 122),Z2890⟩,⟨⟨(R u70 Z674 70),Z4164,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1534,(R Z2379 u126 126),Z3319⟩,⟨Z873,Z1744,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4003,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),(R u71 Z1991 71),(R Z2800 u126 126)⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z4107,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),(R u123 Z2215 123),Z2910⟩,⟨(R u71 Z717 71),(R u27 Z1553 27),Z2412,Z3382⟩,⟨Z905,Z1794,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3944,(R u65 Z33 65),(R u65 Z33 65)⟩,Z984,Z1841,Z2688⟩,⟨⟨(R Z391 u137 137),Z4028,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1152 71),Z2040,Z2829⟩,⟨⟨Z583,(R Z4129 u60 60),Z583,Z583⟩,Z1457,Z2273,Z3098⟩,⟨Z772,(R u65 Z1679 65),Z2467,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3967,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1004,Z1895,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z451,Z4049,Z451,Z451⟩,(R Z1213 u96 96),(R u57 Z2080 57),Z2857⟩,⟨⟨(R u6 Z638 6),Z4148,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1492 32),(R u62 Z2345 62),Z3257⟩,⟨(R (R Z840 u89 89) u113 113),Z1721,(R u57 Z2490 57),Z3668⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3988,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1055 u69 69),(R u70 Z1951 70),(R u62 Z2762 62)⟩,⟨⟨(R u27 Z490 27),Z4082,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R (R Z2168 u105 105) u122 122),Z2896⟩,⟨Z682,(R u32 Z1538 32),Z2387,Z3324⟩,⟨Z880,Z1749,Z2586,Z3901⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4008,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1110,(R u71 Z1999 71),(R Z2805 u126 126)⟩,⟨⟨Z562,Z4112,Z562,Z562⟩,Z1415,Z2252,(R u57 Z2928 57)⟩,⟨(R u71 Z726 71),(R (R Z1582 u91 91) u96 96),Z2422,Z3388⟩,⟨Z921,Z1798,(R u123 Z2637 123),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3948,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z988,Z1849,Z2692⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4034,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1158,Z2048,Z2836⟩,⟨⟨Z609,(R Z4134 u45 45),Z609,Z609⟩,(R (R Z1477 u89 89) u125 125),Z2311,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z790 u96 96),Z1695,Z2472,Z3521⟩⟩,⟨⟨⟨Z161,Z3971,Z161,Z161⟩,Z1032,(R u6 Z1918 6),Z2742⟩,⟨⟨Z459,(R Z4054 u45 45),Z459,Z459⟩,(R u57 Z1225 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z650 6),Z4153,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u62 Z1499 62),Z2357,Z3298⟩,⟨Z854,Z1727,(R u57 Z2499 57),Z3701⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3995,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1071 6),(R u7 Z1965 7),(R u62 Z2771 62)⟩,⟨⟨Z513,Z4086,Z513,Z513⟩,Z1312,Z2183,Z2902⟩,⟨(R u7 Z694 7),(R u32 Z1543 32),Z2392,Z3352⟩,⟨Z889,Z1760,(R (R Z2592 u113 113) u122 122),Z3907⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4014,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1120 7),(R u71 Z2004 71),Z2811⟩,⟨⟨Z567,Z4116,Z567,Z567⟩,(R (R Z1422 u91 91) u96 96),Z2256,(R u123 (R u121 Z3028 121) 123)⟩,⟨(R u71 Z732 71),(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2434,Z3417⟩,⟨Z937,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2676,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3933 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z951,Z1829,Z2681⟩,⟨⟨(R u1 Z373 1),Z4021,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1130 7),Z2022,Z2817⟩,⟨⟨Z574,Z4122,Z574,Z574⟩,Z1442,Z2264,(R u123 Z3083 123)⟩,⟨Z746,(R u1 Z1647 1),(R (R Z2459 u64 64) u176 176),Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3959,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z995,(R (R Z1876 u5 5) u45 45),Z2697⟩,⟨⟨Z434,Z4040,Z434,Z434⟩,(R u32 Z1181 32),Z2060,Z2841⟩,⟨⟨Z619,Z4140,Z619,Z619⟩,(R u32 Z1482 32),(R (R Z2327 u105 105) u125 125),(R u123 Z3242 123)⟩,⟨(R u1 Z802 1),Z1704,Z2481,Z3613⟩⟩,⟨⟨⟨Z190,Z3978,Z190,Z190⟩,Z1041,(R u70 Z1940 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z469,Z4059,Z469,Z469⟩,(R u57 Z1234 57),Z2156,Z2887⟩,⟨⟨(R u70 Z668 70),(R Z4159 u60 60),(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1530 u96 96) u126 126),Z2368,(R (R Z3316 u96 96) u126 126)⟩,⟨Z866,Z1741,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4000,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1095 70),(R u7 Z1977 7),Z2786⟩,⟨⟨Z527,(R Z4104 u45 45),Z527,Z527⟩,(R Z1321 u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2907⟩,⟨(R u7 Z704 7),Z1549,Z2409,Z3376⟩,⟨(R u27 Z900 27),Z1774,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3940,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z976 u28 28) u52 52) u148 148),Z1838,Z2685⟩,⟨⟨(R u1 Z382 1),Z4025,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1146 71),Z2033,Z2821⟩,⟨⟨Z578,Z4126,Z578,Z578⟩,(R (R Z1453 u61 61) u157 157),Z2268,(R u123 Z3087 123)⟩,⟨(R u32 Z758 32),(R Z1661 u161 161),Z2463,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3963,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1001,Z1886,Z2713⟩,⟨⟨Z443,Z4044,Z443,Z443⟩,Z1196,(R u57 Z2072 57),Z2847⟩,⟨⟨(R Z628 u69 69),(R Z4144 u60 60),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u62 Z1488 62),(R u62 Z2341 62),(R u123 Z3254 123)⟩,⟨(R u65 Z821 65),Z1715,Z2485,Z3651⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3982,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1051 u69 69),(R u70 Z1947 70),(R u62 Z2758 62)⟩,⟨⟨Z474,Z4079,Z474,Z474⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R Z2165 u105 105),Z2891⟩,⟨⟨(R u70 Z676 70),(R Z4166 u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 (R u27 Z1535 27) 32),(R Z2380 u126 126),Z3320⟩,⟨Z875,Z1745,Z2579,Z3868⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4004,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1102 70),(R u71 Z1993 71),(R Z2801 u126 126)⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z4108,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),(R Z2218 u105 105),Z2911⟩,⟨(R u71 Z720 71),Z1575,Z2419,Z3384⟩,⟨(R u27 Z907 27),Z1795,(R u123 Z2625 123),(R Z3921 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3945,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z985,Z1846,Z2689⟩,⟨⟨(R u65 Z396 65),(R Z4029 u60 60),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1153 71),Z2042,Z2833⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4131,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1462,Z2274,(R Z3104 u122 122)⟩,⟨Z778,(R (R Z1687 u105 105) u113 113),Z2469,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3968,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1022,(R Z1900 u69 69),Z2729⟩,⟨⟨Z453,Z4051,Z453,Z453⟩,(R Z1215 u96 96),(R Z2086 u45 45),Z2858⟩,⟨⟨(R u6 Z641 6),Z4149,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u62 (R u32 Z1494 32) 62),(R u62 Z2346 62),(R Z3261 u125 125)⟩,⟨Z845,Z1722,(R u57 Z2493 57),Z3670⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3991,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1057,Z1952,(R u62 Z2764 62)⟩,⟨⟨(R u27 Z493 27),Z4083,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1306,(R Z2169 u122 122),Z2897⟩,⟨Z686,(R u32 (R u27 Z1539 27) 32),Z2388,Z3325⟩,⟨Z882,Z1751,(R (R Z2588 u113 113) u122 122),Z3903⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4009 u60 60),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1113 7),(R u71 Z2000 71),Z2806⟩,⟨⟨Z563,Z4113,Z563,Z563⟩,Z1416,Z2253,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u71 Z727 71),(R (R Z1583 u91 91) u96 96),Z2424,Z3390⟩,⟨Z925,Z1799,(R Z2643 u113 113),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3951,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z989,Z1850,Z2693⟩,⟨⟨Z421,Z4036,Z421,Z421⟩,Z1163,Z2049,Z2837⟩,⟨⟨Z610,(R Z4135 u45 45),Z610,Z610⟩,(R Z1478 u125 125),Z2317,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z791 u96 96),Z1696,Z2473,Z3522⟩⟩,⟨⟨⟨Z162,Z3972,Z162,Z162⟩,Z1034,(R u6 Z1920 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z460,Z4055,Z460,Z460⟩,(R u57 Z1226 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u6 Z653 6),Z4154,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u62 Z1500 62),Z2359,Z3307⟩,⟨Z856,Z1730,(R u57 Z2502 57),Z3752⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3996,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1086 70),(R u7 Z1967 7),Z2780⟩,⟨⟨(R Z521 u91 91),(R Z4087 u60 60),(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R Z1317 u89 89) u122 122),Z2185,Z2903⟩,⟨(R u7 Z695 7),(R u32 Z1544 32),Z2399,Z3353⟩,⟨Z892,Z1763,(R Z2593 u122 122),Z3908⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4015,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1124 7),Z2005,Z2812⟩,⟨⟨Z568,Z4117,Z568,Z568⟩,(R (R Z1423 u91 91) u96 96),Z2260,(R u123 (R u121 Z3036 121) 123)⟩,⟨Z735,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2435,Z3425⟩,⟨(R Z945 u91 91),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2677,Z3929⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
