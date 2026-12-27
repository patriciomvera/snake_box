import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2459143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1657386792661942320) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 3506547) (lf 6644097059) (lf 6644097059)) (lf 1564831) (lf 1008925627771322520)) (node (node (lf 253969) (lf 3162371) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 1187847) (lf 97318121824421) (lf 97318121824421)) (lf 117111747322053) (lf 53332690034719)) (node (node (lf 117108525670547) (lf 3211559) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 98966247473176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314768067) (lf 7181492323)) (node (node (lf 1286173) (lf 3457359) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 131955623329876) (lf 31339638497305) (lf 31339638497305)) (lf 132506252353741) (lf 130857656139978))) (node (node (node (lf 1597603) (lf 679987) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 3506557) (lf 55528088969251) (lf 55528088969251)) (lf 17248542881) (lf 121510733439179)) (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (node (lf 10994736881380318609451) (lf 14630838362) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127007486189767) (lf 140202833862863)) (node (node (lf 10671562903) (lf 3309873) (lf 10671562903) (lf 10671562903)) (node (lf 1466419) (lf 116559507521576) (lf 1466419) (lf 1466419)) (lf 14832738507) (lf 1603336999258325028)) (node (node (lf 12684894365) (lf 3359067) (lf 12684894365) (lf 12684894365)) (node (lf 32439015923739) (lf 136354475212896) (lf 32439015923739) (lf 32439015923739)) (lf 14698586323) (lf 8389533773))) (node (node (node (lf 1122439) (lf 16712007896) (lf 1122439) (lf 1122439)) (node (lf 810742502000967812) (lf 1187973) (lf 810742502000967812) (lf 810742502000967812)) (lf 5033746499) (lf 68725987057755)) (node (node (lf 3422724115) (lf 3326223) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 17046757502) (lf 3288703013) (lf 3288703013)) (lf 119310502125765) (lf 1585320401457348640)) (node (node (lf 10330428900450345598984) (lf 3522875) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482805) (lf 126455917625396) (lf 1482805) (lf 1482805)) (lf 100949364644900102929465414) (lf 1071984270166999206)) (node (node (lf 10805829787) (lf 3228003) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844221082) (lf 15704490090) (lf 855787295844221082) (lf 855787295844221082)) (lf 117112149942421) (lf 61030076833871))) (node (node (node (lf 237573) (lf 140754603065566) (lf 237573) (lf 237573)) (node (lf 127005338427555) (lf 15033475168) (lf 127005338427555) (lf 127005338427555)) (lf 1613893) (lf 105181121517887267174711324)) (node (node (lf 14161240211) (lf 3522841) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 15033573472) (lf 3154468903) (lf 3154468903)) (lf 50032947060803) (lf 141302345474257)) (node (node (lf 50031738707987) (lf 3342661) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996881045) (lf 139650460008506) (lf 103915996881045) (lf 103915996881045)) (lf 62128917192783) (lf 1117024664621465768)) (node (node (lf 123705863954589) (lf 3244397) (lf 123705863954589) (lf 123705863954589)) (lf 12685107357) (lf 1540282755110715414) (lf 140203907735727)))) (node (node (node (node (lf 286739) (lf 132507191877809) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3408249) (lf 11208532131) (lf 11208532131)) (lf 12819325103) (lf 1794139)) (node (node (lf 385031) (lf 3227907) (lf 385031) (lf 385031)) (node (lf 128104984289417) (lf 10201653272) (lf 128104984289417) (lf 128104984289417)) (lf 954875284611965060) (lf 69825498701903)) (node (node (lf 117110136316053) (lf 3408169) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124826914795126800) (lf 119856968712216) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5436448843) (lf 7181459491)) (node (node (lf 6241361947) (lf 3375445) (lf 6241361947) (lf 6241361947)) (node (lf 1405154423310975000) (lf 123159932829786) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 8855446076609906966672) (lf 1071985919098699946))) (node (node (node (lf 172037) (lf 1728691) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 3408255) (lf 55528894308389) (lf 55528894308389)) (lf 17248428193) (lf 122610245066907)) (node (node (lf 1187857) (lf 3293449) (lf 1187857) (lf 1187857)) (node (lf 129204227498147) (lf 1106020) (lf 129204227498147) (lf 129204227498147)) (lf 1035941177416278150) (lf 1144037465621479630)) (node (node (lf 18143619768341) (lf 3424565) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840803) (lf 126455112319016) (lf 3959840803) (lf 3959840803)) (lf 990906280989769924) (lf 61029808136231)) (node (node (lf 1302559) (lf 3195229) (lf 1302559) (lf 1302559)) (node (lf 11584825526706189451290) (lf 15704342628) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14698569875) (lf 13429788193594113032236))) (node (node (node (lf 1122313) (lf 208915598639164) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 11275378728) (lf 56628003282983) (lf 56628003282983)) (lf 6644392003) (lf 51133398294557)) (node (node (lf 5570224147) (lf 3195157) (lf 5570224147) (lf 5570224147)) (node (lf 499757) (lf 11275477032) (lf 499757) (lf 499757)) (lf 128107668906183) (lf 123710025212121)) (node (node (lf 119307817394327) (lf 3244351) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538661834789) (lf 12080611380) (lf 33538661834789) (lf 33538661834789)) (lf 16040730831) (lf 1071983720075411622)) (node (node (lf 10671579287) (lf 3424613) (lf 10671579287) (lf 10671579287)) (node (lf 1548349) (lf 139654083887216) (lf 1548349) (lf 1548349)) (lf 121510330671253) (lf 69826438291535))) (node (node (node (lf 630829) (lf 140203706269886) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 15436128358) (lf 1384489) (lf 1384489)) (lf 46734412128323) (lf 123709890977949)) (node (node (lf 46730922074131) (lf 3277083) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468967) (lf 15436226662) (lf 7449468967) (lf 7449468967)) (lf 12175256455500821782594) (lf 141302345441441)) (node (node (lf 102815008792731) (lf 3342663) (lf 102815008792731) (lf 102815008792731)) (node (lf 99517749035156) (lf 13422592072) (lf 99517749035156) (lf 99517749035156)) (lf 62128917192777) (lf 1925227)) (node (node (lf 10805813401) (lf 3211631) (lf 10805813401) (lf 10805813401)) (lf 12685058205) (lf 1540282755110715414) (lf 140203773485263)))) (node (node (node (node (lf 1204357) (lf 1153054011731804368) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 3506553) (lf 11476983971) (lf 11476983971)) (lf 140200551866527) (lf 12765570287955625001034)) (node (node (lf 647215) (lf 3293443) (lf 647215) (lf 647215)) (node (lf 1044931881915957384) (lf 12080701492) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 5302198343) (lf 6376087583)) (node (node (lf 7822230220957683957892) (lf 3522857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702697) (lf 128653061865496) (lf 11879702697) (lf 11879702697)) (lf 5436448837) (lf 15504007331)) (node (node (lf 4093878293) (lf 3490133) (lf 4093878293) (lf 4093878293)) (node (lf 34638710399027) (lf 131956025983066) (lf 34638710399027) (lf 34638710399027)) (lf 6107603027) (lf 8389484645))) (node (node (node (lf 1220741) (lf 25233924152) (lf 1220741) (lf 1220741)) (node (lf 88255274414894044026257412) (lf 3539327) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1153025970829394080) (lf 8191345281055680184474)) (node (node (lf 663569) (lf 3260685) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 15704580202) (lf 129205167055019) (lf 129205167055019)) (lf 40136939708425) (lf 1144037465621381278)) (node (node (lf 31338296188951) (lf 3178809) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550840499) (lf 11275305000) (lf 12550840499) (lf 12550840499)) (lf 6376005711) (lf 1612349146650951718)) (node (node (lf 6375612447) (lf 3318163) (lf 6375612447) (lf 6375612447)) (node (lf 103916399648939) (lf 17046683748) (lf 103916399648939) (lf 103916399648939)) (lf 51132995624981) (lf 62129856929895))) (node (node (node (lf 79791760605864921497911300) (lf 210015244632126) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10847144907794593103878) (lf 12483338298) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14161584323) (lf 68725987057749)) (node (node (lf 10134659219) (lf 3211543) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 12483436602) (lf 11879686309) (lf 11879686309)) (lf 128107668971721) (lf 123710025179345)) (node (node (lf 7969714099905612644488) (lf 3547567) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638464533) (lf 119859250413626) (lf 31339638464533) (lf 31339638464533)) (lf 14966972615) (lf 136904835915977)) (node (node (lf 14966579351) (lf 3359079) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 972894631594852500) (lf 132507192090855))) (node (node (node (lf 1679505) (lf 141304358904033) (lf 1679505) (lf 1679505)) (node (lf 31339370061861) (lf 16107217008) (lf 31339370061861) (lf 31339370061861)) (lf 55531042054213) (lf 123709890928797)) (node (node (lf 46732801155093) (lf 3244321) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 16107315312) (lf 12819243183) (lf 12819243183)) (lf 120410416455883) (lf 9445746397716005126304)) (node (node (lf 120409073885339) (lf 3457353) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819259543) (lf 136352864600136) (lf 12819259543) (lf 12819259543)) (lf 114912858317001) (lf 7181459499)) (node (node (lf 8264866511433774596240) (lf 3375473) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216705567) (lf 136903762026697) (lf 8855513644349823500462)))) (node (node (node (node (lf 1335431) (lf 9445818464106941382832) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 3375485) (lf 15235113123) (lf 15235113123)) (lf 12819341473) (lf 12765570287405265141786)) (node (node (lf 1695889) (lf 3449251) (lf 1695889) (lf 1695889)) (node (lf 32438747488291) (lf 13422878792) (lf 32438747488291) (lf 32438747488291)) (lf 6912860231) (lf 8523603999)) (node (node (lf 2080579607) (lf 3260715) (lf 2080579607) (lf 2080579607)) (node (lf 132503030833321) (lf 139648178307096) (lf 132503030833321) (lf 132503030833321)) (lf 630853) (lf 6778806341)) (node (node (lf 10537361557) (lf 3424599) (lf 10537361557) (lf 10537361557)) (node (lf 33539064422427) (lf 15033204832) (lf 33539064422427) (lf 33539064422427)) (lf 680003) (lf 8389484589))) (node (node (node (lf 73735) (lf 141303956185305) (lf 73735) (lf 73735)) (node (lf 99517413531813) (lf 1106053) (lf 99517413531813) (lf 99517413531813)) (lf 4765294659) (lf 999919527894007962)) (node (node (lf 1712273) (lf 3211535) (lf 1712273) (lf 1712273)) (node (lf 1053944578930204834) (lf 16644104312) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12101424440460528091144) (lf 53332690051105)) (node (node (lf 84626873552489231146975240) (lf 3359035) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1466531) (lf 116560312827956) (lf 1466531) (lf 1466531)) (lf 7449731147) (lf 131407277777063)) (node (node (lf 4228112407) (lf 3473761) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 15436054630) (lf 105015911276699) (lf 105015911276699)) (lf 1531274456545771540) (lf 62129856897071))) (node (node (node (lf 7379454313395251101828) (lf 141304358887647) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745435815) (lf 14228168788) (lf 11745435815) (lf 11745435815)) (lf 15235342531) (lf 68725718556749)) (node (node (lf 10403111059) (lf 3408153) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 14228267092) (lf 1433647) (lf 1433647)) (lf 8560262138234951729288) (lf 141302345490593)) (node (node (lf 972865490711117960) (lf 3490115) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11363464596172608782356) (lf 128655343566906) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1712209) (lf 136905372803241)) (node (node (lf 53328528777241) (lf 3506535) (lf 53328528777241) (lf 53328528777241)) (lf 11658617006051033448476) (lf 6376022039) (lf 140203907735783))) (node (node (node (lf 1417373) (lf 17249018097) (lf 1417373) (lf 1417373)) (node (lf 10920688686960707141640) (lf 1089660) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 97926681115943859833552900) (lf 1826911)) (node (node (lf 83418980840616371454885892) (lf 3522851) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040452267) (lf 1187964) (lf 16040452267) (lf 16040452267)) (lf 129207314784459) (lf 6913040483)) (node (node (lf 120409073868947) (lf 3195211) (lf 120409073868947) (lf 120409073868947)) (node (lf 12752142486) (lf 123159530176596) (lf 12752142486) (lf 12752142486)) (lf 132505178595529) (lf 13355938164155175485482)) (node (node (lf 3422855203) (lf 3359091) (lf 3422855203) (lf 3422855203)) (lf 12819325103) (lf 123709622395033) (lf 1974385))))) (node (node (node (node (node (lf 286725) (lf 141303419363561) (lf 286725) (lf 286725)) (node (lf 3422904355) (lf 3539315) (lf 3422904355) (lf 3422904355)) (lf 2089151) (lf 1117015867454554264)) (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 1105937) (lf 128104447402149) (lf 128104447402149)) (lf 918844288368394372) (lf 6510338127)) (node (node (lf 117110136283283) (lf 3227943) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 102264782405656) (lf 1450033) (lf 1450033)) (lf 981897982156300482) (lf 6913024067)) (node (node (lf 2214830107) (lf 3178833) (lf 2214830107) (lf 2214830107)) (node (lf 66524279119913) (lf 136353669906516) (lf 66524279119913) (lf 66524279119913)) (lf 132506252353737) (lf 130857656139946))) (node (node (node (lf 873787397950718084) (lf 203416228479026) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 3539325) (lf 55528894275619) (lf 55528894275619)) (lf 12685025441) (lf 121510733439131)) (node (node (lf 1695903) (lf 3178761) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 15033171975) (lf 102816082665643) (lf 102816082665643)) (lf 127007486173379) (lf 140202833862815)) (node (node (lf 10671546515) (lf 3277107) (lf 10671546515) (lf 10671546515)) (node (lf 3959857203) (lf 119858042454056) (lf 3959857203) (lf 3959857203)) (lf 14027432133) (lf 1892455)) (node (node (lf 12684861589) (lf 3391835) (lf 12684861589) (lf 12684861589)) (node (lf 11584834534455804051498) (lf 15033401440) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14295916739) (lf 8389533741))) (node (node (node (lf 1237127) (lf 140754200363224) (lf 1237127) (lf 1237127)) (node (lf 810742502202318980) (lf 10200743941) (lf 810742502202318980) (lf 810742502202318980)) (lf 5570617411) (lf 53332555816989)) (node (node (lf 5570207763) (lf 3358995) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 10200743953) (lf 4094042157) (lf 4094042157)) (lf 128106595147973) (lf 12986944728738600452128)) (node (node (lf 10330428900450345582600) (lf 3277117) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538930286643) (lf 128654940913716) (lf 33538930286643) (lf 33538930286643)) (lf 14027448523) (lf 8781695141208057757862)) (node (node (lf 10805829783) (lf 3309923) (lf 10805829783) (lf 10805829783)) (node (lf 855787295844155546) (lf 139653681234026) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510599237829) (lf 61030076833839))) (node (node (node (lf 368645) (lf 140754603065534) (lf 368645) (lf 368645)) (node (lf 15503515811) (lf 819205) (lf 15503515811) (lf 15503515811)) (lf 42336097181763) (lf 105181121531399715324264476)) (node (node (lf 7748434236364146507923) (lf 3162395) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 819217) (lf 4228243499) (lf 4228243499)) (lf 50033081278531) (lf 123709890896033)) (node (node (lf 10404224882845128286226) (lf 3162439) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846776247694688404) (lf 116561655005256) (lf 846776247694688404) (lf 846776247694688404)) (lf 53331750395977) (lf 1080992019110232232)) (node (node (lf 10805829785) (lf 3309933) (lf 10805829785) (lf 10805829785)) (lf 103916399665325) (lf 188022797254678) (lf 140203773485287)))) (node (node (node (node (lf 548883) (lf 141303419314385) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3424633) (lf 11476967587) (lf 11476967587)) (lf 12819325087) (lf 52233044189211)) (node (node (lf 647175) (lf 3252619) (lf 647175) (lf 647175)) (node (lf 792726454291169416) (lf 11274616839) (lf 792726454291169416) (lf 792726454291169416)) (lf 1630279) (lf 69825498701855)) (node (node (lf 117110136348821) (lf 3424553) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524526761) (lf 123155503644696) (lf 97318524526761) (lf 97318524526761)) (lf 5167996997) (lf 106993846205060452603936802)) (node (node (lf 2214830101) (lf 3391829) (lf 2214830101) (lf 2214830101)) (node (lf 1405189058262892568) (lf 14630551642) (lf 1405189058262892568) (lf 1405189058262892568)) (lf 8855446076609772716176) (lf 7584178277))) (node (node (node (lf 303109) (lf 15168323762) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 3441023) (lf 55528894341157) (lf 55528894341157)) (lf 104466222547104) (lf 122610245001371)) (node (node (lf 139273) (lf 3178765) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 15435874311) (lf 129205167038635) (lf 129205167038635)) (lf 1035941177349128326) (lf 1008928926708908190)) (node (node (lf 13745439023113) (lf 3473717) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840787) (lf 128654135607336) (lf 3959840787) (lf 3959840787)) (lf 1695823) (lf 1612349146651181126)) (node (node (lf 2214846491) (lf 3244381) (lf 2214846491) (lf 2214846491)) (node (lf 11584834533905444192282) (lf 16107044964) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 981901281160872082) (lf 13429734147099646853164))) (node (node (node (lf 40134926082057) (lf 2089087) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003266595) (lf 12080021509) (lf 56628003266595) (lf 56628003266595)) (lf 97322144410151951708749891) (lf 68725718605901)) (node (node (lf 3422773267) (lf 3227925) (lf 3422773267) (lf 3422773267)) (node (lf 11879686315) (lf 12080021521) (lf 11879686315) (lf 11879686315)) (lf 128107132035269) (lf 123710025212113)) (node (node (lf 119307280507017) (lf 3277119) (lf 119307280507017) (lf 119307280507017)) (node (lf 33538661834773) (lf 139650057355316) (lf 33538661834773) (lf 33538661834773)) (lf 13893198023) (lf 136905372803303)) (node (node (lf 12819095707) (lf 3457381) (lf 12819095707) (lf 12819095707)) (node (lf 33539064504365) (lf 16644014200) (lf 33539064504365) (lf 33539064504365)) (lf 990910679573217476) (lf 69826438291503))) (node (node (node (lf 9887797121271134814212) (lf 141304358969585) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31338833174565) (lf 15704342533) (lf 31338833174565) (lf 31338833174565)) (lf 55531042021443) (lf 121510733455565)) (node (node (lf 46732801122323) (lf 3522847) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 15704342545) (lf 7449600047) (lf 7449600047)) (lf 12175328513094859710530) (lf 9445746397716005191888)) (node (node (lf 120407194837147) (lf 3375433) (lf 120407194837147) (lf 120407194837147)) (node (lf 846776247694688404) (lf 126457259802696) (lf 846776247694688404) (lf 846776247694688404)) (lf 101553310987325458780586000) (lf 7449960523)) (node (node (lf 123705863938201) (lf 3285391) (lf 123705863938201) (lf 123705863938201)) (lf 851282596235411612) (lf 123709622493385) (lf 140203773485231)))) (node (node (node (node (lf 1335429) (lf 1153054011731804336) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 3539321) (lf 12013854883) (lf 12013854883)) (lf 17114325167) (lf 12765570287955625000986)) (node (node (lf 9961593105864873607174) (lf 3326211) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1044931881915941000) (lf 12482723847) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 56630151028807) (lf 69825364451407)) (node (node (lf 7822230220957885309060) (lf 3162411) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030849705) (lf 131951596797976) (lf 132503030849705) (lf 132503030849705)) (lf 6241787981) (lf 15772442819)) (node (node (lf 6241361941) (lf 3539285) (lf 6241361941) (lf 6241361941)) (node (lf 34638710399019) (lf 136354072559706) (lf 34638710399019) (lf 34638710399019)) (lf 5704933443) (lf 7181475917))) (node (node (node (lf 1351813) (lf 25233924152) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 57349) (lf 95119098552483) (lf 95119098552483)) (lf 140750240481440) (lf 999920078253867162)) (node (node (lf 1187977) (lf 3293453) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 16107044871) (lf 129205167022243) (lf 129205167022243)) (lf 44535120453641) (lf 1144036915530023070)) (node (node (lf 31337759301641) (lf 3211577) (lf 31337759301641) (lf 31337759301641)) (node (lf 12148170915) (lf 139649252048936) (lf 12148170915) (lf 12148170915)) (lf 7449747535) (lf 13208364209366475784230)) (node (node (lf 2080595991) (lf 3375457) (lf 2080595991) (lf 2080595991)) (node (lf 103916399648923) (lf 128658296356966) (lf 103916399648923) (lf 103916399648923)) (lf 46734814781461) (lf 69826572574827))) (node (node (node (lf 110512261243017) (lf 210015244501054) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 13422362629) (lf 96218610196643) (lf 96218610196643)) (lf 15235326147) (lf 53332555767837)) (node (node (lf 10403094675) (lf 3227927) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 13422362641) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443769540) (lf 141302345490649)) (node (node (lf 972865490711134356) (lf 3359043) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 33538661720085) (lf 123157785346106) (lf 33538661720085) (lf 33538661720085)) (lf 16040714439) (lf 136904835915945)) (node (node (lf 14966841503) (lf 3408231) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 990909030104334484) (lf 140203907735787))) (node (node (node (lf 1286277) (lf 17249067249) (lf 1286277) (lf 1286277)) (node (lf 31338833158153) (lf 16643981317) (lf 31338833158153) (lf 31338833158153)) (lf 55531042086981) (lf 1008927827197264028)) (node (node (lf 46732801187861) (lf 3277089) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 16643981329) (lf 16040468655) (lf 16040468655)) (lf 129206509478091) (lf 9445746397715736690848)) (node (node (lf 102815008776339) (lf 3490121) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819161239) (lf 13422788680) (lf 12819161239) (lf 12819161239)) (lf 123709085573325) (lf 7181262891)) (node (node (lf 1335331) (lf 3441009) (lf 1335331) (lf 1335331)) (lf 1432179320012783646) (lf 119311307448473) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597575) (lf 1153054011328954544) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 3391869) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 17248542909) (lf 122610379350227)) (node (node (lf 1302663) (lf 3482023) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 14227767303) (lf 58827831894059) (lf 58827831894059)) (lf 98531217785703672605851654) (lf 123710025195727)) (node (node (lf 10256524826167014998022) (lf 3309867) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174686381) (lf 98967321215016) (lf 16174686381) (lf 16174686381)) (lf 761933) (lf 6778806309)) (node (node (lf 12684861595) (lf 3473751) (lf 12684861595) (lf 12684861595)) (node (lf 34638576115755) (lf 126458870415456) (lf 34638576115755) (lf 34638576115755)) (lf 679955) (lf 8389533797))) (node (node (node (lf 188423) (lf 140754200363224) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 139269) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5033730115) (lf 1810525)) (node (node (lf 1204243) (lf 3244303) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 1015815) (lf 1417261) (lf 1417261)) (lf 1477220814650114056) (lf 53332689952801)) (node (node (lf 10330320810210796666888) (lf 3391803) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1466515) (lf 119858847760436) (lf 1466515) (lf 1466515)) (lf 6375989319) (lf 128108608413863)) (node (node (lf 6375596055) (lf 3490145) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 139653412798566) (lf 105015911211163) (lf 105015911211163)) (lf 1531270608053633044) (lf 69826572574799))) (node (node (node (lf 237585) (lf 141304358887615) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 14630469637) (lf 127005338443943) (lf 127005338443943)) (lf 14161633475) (lf 68725718556701)) (node (node (lf 12013723795) (lf 3424537) (lf 12013723795) (lf 12013723795)) (node (lf 3288719399) (lf 14630469649) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443769480) (lf 123709890961617)) (node (node (lf 1269787) (lf 3178821) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 131953878499386) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 53331750412365) (lf 132506789159081)) (node (node (lf 10625473221738958618640) (lf 3391851) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11658900734477227884572) (lf 5570617367) (lf 132507192058063))) (node (node (node (lf 1679517) (lf 17249018081) (lf 1679517) (lf 1679517)) (node (lf 10920724715757726105608) (lf 17046683653) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 112713432342723) (lf 6510338139)) (node (node (lf 99516071190675) (lf 3178789) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 17046683665) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 7181475939)) (node (node (lf 837756402579759250) (lf 3244363) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11946737814) (lf 14227898452) (lf 11946737814) (lf 11946737814)) (lf 132506252353743) (lf 131407411962059)) (node (node (lf 6644080675) (lf 3391859) (lf 6644080675) (lf 6644080675)) (lf 12819325087) (lf 136904298930329) (lf 7584211025))))) (node (node (node (node (node (lf 155655) (lf 132507192074449) (lf 155655) (lf 155655)) (node (lf 6644129827) (lf 3252619) (lf 6644129827) (lf 6644129827)) (lf 17114325167) (lf 1117012018828214424)) (node (node (lf 647185) (lf 3195139) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 1187975) (lf 128104984289447) (lf 128104984289447)) (lf 954873085387358340) (lf 8523620447)) (node (node (lf 99516339658901) (lf 3309863) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695688745) (lf 109961363914776) (lf 62125695688745) (lf 62125695688745)) (lf 1053955576194228418) (lf 6913024035)) (node (node (lf 1946378261) (lf 3211601) (lf 1946378261) (lf 1946378261)) (node (lf 66524279119897) (lf 14228095060) (lf 66524279119897) (lf 66524279119897)) (lf 8265082710607389065360) (lf 130857655943338))) (node (node (node (lf 1089541) (lf 1859795) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 3359103) (lf 29140078370853) (lf 29140078370853)) (lf 17248526513) (lf 121510733373595)) (node (node (lf 1695919) (lf 3211529) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 15033491552) (lf 129204361732267) (lf 129204361732267)) (lf 927851487757353094) (lf 140202699612367)) (node (node (lf 711652314142883974) (lf 3375413) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187619) (lf 123156577386536) (lf 3557187619) (lf 3557187619)) (lf 14832771277) (lf 61029808365639)) (node (node (lf 14832345237) (lf 3440987) (lf 14832345237) (lf 14832345237)) (node (lf 11584834534455804051482) (lf 139653010145376) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14295916691) (lf 8389435469))) (node (node (node (lf 1368199) (lf 140754200363224) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 10201636888) (lf 1368103) (lf 1368103)) (lf 6644359235) (lf 51133398294605)) (node (node (lf 1812127763) (lf 3522835) (lf 1812127763) (lf 1812127763)) (node (lf 401453) (lf 10201735192) (lf 401453) (lf 401453)) (lf 119311039013063) (lf 1585320401457250336)) (node (node (lf 88520954929301) (lf 3162431) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638579237) (lf 131953475846196) (lf 31339638579237) (lf 31339638579237)) (lf 14027448519) (lf 1044962122311188646)) (node (node (lf 12819112095) (lf 3375461) (lf 12819112095) (lf 12819112095)) (node (lf 846779546229620890) (lf 136355548954736) (lf 846779546229620890) (lf 846779546229620890)) (lf 121510599237781) (lf 69826438324303))) (node (node (node (lf 368669) (lf 140754602934462) (lf 368669) (lf 368669)) (node (lf 15503581351) (lf 1089636) (lf 15503581351) (lf 15503581351)) (lf 46734143692867) (lf 123709890978005)) (node (node (lf 1220629) (lf 3195163) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 1187940) (lf 7449468971) (lf 7449468971)) (lf 58829979639883) (lf 141302345474209)) (node (node (lf 10404368998033204142098) (lf 3211591) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366241173668) (lf 119860189937736) (lf 103366241173668) (lf 103366241173668)) (lf 62127843418185) (lf 1117020816129196200)) (node (node (lf 123705863954585) (lf 3342701) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 188021991850006) (lf 131407411994831)))) (node (node (node (node (lf 548899) (lf 141303419314353) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 3449251) (lf 12013838499) (lf 12013838499)) (lf 17114325179) (lf 51133398278171)) (node (node (lf 385055) (lf 3260675) (lf 385055) (lf 385055)) (node (lf 1044931881915957412) (lf 11275395112) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 4899528771) (lf 6376087631)) (node (node (lf 6641530511650192507012) (lf 3457321) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 10201366552) (lf 11879702701) (lf 11879702701)) (lf 6241755211) (lf 15772475619)) (node (node (lf 4093911069) (lf 3424597) (lf 4093911069) (lf 4093911069)) (node (lf 1405189058262794264) (lf 126458467762266) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1728595) (lf 8389533803))) (node (node (node (lf 565253) (lf 2039929) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 3473791) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140750240579760) (lf 120410684874907)) (node (node (lf 270353) (lf 3195149) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 15436144742) (lf 102816082649251) (lf 102816082649251)) (lf 1646665) (lf 1144037465621479582)) (node (node (lf 31337759301653) (lf 3506485) (lf 31337759301653) (lf 31337759301653)) (node (lf 11289668610479358230546) (lf 131952670539816) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 5436465227) (lf 1612349146651181094)) (node (node (lf 2214846487) (lf 3277149) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559987) (lf 16643981412) (lf 105016045559987) (lf 105016045559987)) (lf 1744981) (lf 13429788193594112835628))) (node (node (node (lf 79790579942186610048679940) (lf 69826438225983) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10846892702916925472774) (lf 12080685108) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 13356277955) (lf 68725718605853)) (node (node (lf 5570256915) (lf 3277077) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 12080783412) (lf 11611234469) (lf 11611234469)) (lf 128107668906181) (lf 141302345490653)) (node (node (lf 119307817394325) (lf 3309887) (lf 119307817394325) (lf 119307817394325)) (node (lf 29140480991253) (lf 109963645616186) (lf 29140480991253) (lf 29140480991253)) (lf 14966972619) (lf 132506789404873)) (node (node (lf 14966579355) (lf 3506533) (lf 14966579355) (lf 14966579355)) (node (lf 33539064504349) (lf 139654620758136) (lf 33539064504349) (lf 33539064504349)) (lf 8117540287063797563540) (lf 110620845065368920025317422))) (node (node (node (lf 1286289) (lf 141304358969569) (lf 1286289) (lf 1286289)) (node (lf 22542605918217) (lf 15704563818) (lf 22542605918217) (lf 22542605918217)) (lf 46734412161093) (lf 121510733455517)) (node (node (lf 29139004497941) (lf 3178785) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 15704662122) (lf 11879702699) (lf 11879702699)) (lf 12175328519692063703115) (lf 8302034753247350751392)) (node (node (lf 102814874558611) (lf 3408201) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366241058964) (lf 128656283091016) (lf 103366241058964) (lf 103366241058964)) (lf 101553901283135817486237712) (lf 7449960491)) (node (node (lf 15100813469) (lf 3309935) (lf 15100813469) (lf 15100813469)) (lf 1564735) (lf 136904298930389) (lf 140203773452495)))) (node (node (node (node (lf 1597573) (lf 1085498367650955440) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 3187075) (lf 15235080355) (lf 15235080355)) (lf 17114325151) (lf 12765570287955624935450)) (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 12483354682) (lf 1400875) (lf 1400875)) (lf 6912811079) (lf 69825364451359)) (node (node (lf 1237015) (lf 3195179) (lf 1237015) (lf 1237015)) (node (lf 16174686383) (lf 136349643374616) (lf 16174686383) (lf 16174686383)) (lf 663629) (lf 15772442787)) (node (node (lf 6241624093) (lf 3359063) (lf 6241624093) (lf 6241624093)) (node (lf 34638710399003) (lf 14630748250) (lf 34638710399003) (lf 34638710399003)) (lf 5704933395) (lf 7181475885))) (node (node (node (lf 1613957) (lf 25233924152) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 1105925) (lf 99517145063587) (lf 99517145063587)) (lf 140750106263712) (lf 999920078253801626)) (node (node (lf 1319057) (lf 3326221) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 16107233392) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120437257) (lf 1843297)) (node (node (lf 18143619751945) (lf 3277113) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170899) (lf 102266661453876) (lf 12148170899) (lf 12148170899)) (lf 5302214727) (lf 131407277777123)) (node (node (lf 4228112411) (lf 3408225) (lf 4228112411) (lf 4228112411)) (node (lf 103916399583387) (lf 131956831289446) (lf 103916399583387) (lf 103916399583387)) (lf 51132995510293) (lf 69826572574823))) (node (node (node (lf 6198790635083801870468) (lf 1720444884026638398) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342766243) (lf 13422862408) (lf 11342766243) (lf 11342766243)) (lf 13624729795) (lf 68725987057741)) (node (node (lf 12013707411) (lf 3277079) (lf 12013707411) (lf 12013707411)) (node (lf 12684992677) (lf 13422960712) (lf 12684992677) (lf 12684992677)) (lf 7969930299079227113608) (lf 123710025179297)) (node (node (lf 972861642219094152) (lf 3391811) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93089501971846011145191444) (lf 12483067962) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16040845519) (lf 128108608430249)) (node (node (lf 1318945) (lf 3424615) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 990910679573102740) (lf 132507192090831))) (node (node (node (lf 1417349) (lf 17249067233) (lf 1417349) (lf 1417349)) (node (lf 89462576903014139050622984) (lf 16644087928) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 97926090784102505085681668) (lf 995415378645057692)) (node (node (lf 83417800140907063963435012) (lf 3293473) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 16644186232) (lf 11745452199) (lf 11745452199)) (lf 120410282221763) (lf 9445746396616225063072)) (node (node (lf 120407194820755) (lf 3539273) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465551376534) (lf 139651399532616) (lf 104465551376534) (lf 104465551376534)) (lf 132505178595533) (lf 61030076801099)) (node (node (lf 2617548835) (lf 3457393) (lf 2617548835) (lf 2617548835)) (lf 1432213954964602910) (lf 136903762026649) (lf 9372026984762097385646)))) (node (node (node (node (lf 1335443) (lf 811091) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 3416479) (lf 1351717) (lf 1351717)) (lf 12819243169) (lf 122610379350219)) (node (node (lf 1433735) (lf 3514795) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 14228185172) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 113812943986883) (lf 140202833862875)) (node (node (lf 87421443301523) (lf 3178801) (lf 87421443301523) (lf 87421443301523)) (node (lf 16174686377) (lf 102265856147496) (lf 16174686377) (lf 16174686377)) (lf 14027432139) (lf 55531981545509)) (node (node (lf 14832345243) (lf 3490135) (lf 14832345243) (lf 14832345243)) (node (lf 34638576115739) (lf 128657893703776) (lf 34638576115739) (lf 34638576115739)) (lf 6107586627) (lf 7584129101))) (node (node (node (lf 319495) (lf 17181909224) (lf 319495) (lf 319495)) (node (lf 774711505958748292) (lf 1187845) (lf 774711505958748292) (lf 774711505958748292)) (lf 5570601027) (lf 53332555817045)) (node (node (lf 1543675923) (lf 3260687) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 1106044) (lf 3020251173) (lf 3020251173)) (lf 1477224663142154248) (lf 53332555735073)) (node (node (lf 10330428900450345598996) (lf 3440955) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550824099) (lf 123157382692916) (lf 12550824099) (lf 12550824099)) (lf 7449731143) (lf 131407143526599)) (node (node (lf 6375858207) (lf 3514795) (lf 6375858207) (lf 6375858207)) (node (lf 102816351084699) (lf 131957099724906) (lf 102816351084699) (lf 102816351084699)) (lf 12544200348022960848916) (lf 69826572574767))) (node (node (node (lf 368657) (lf 141304358756543) (lf 368657) (lf 368657)) (node (lf 15503532199) (lf 14630821978) (lf 15503532199) (lf 15503532199)) (lf 15235375299) (lf 105180088500219139439820828)) (node (node (lf 14161207443) (lf 3473689) (lf 14161207443) (lf 14161207443)) (node (lf 4228259887) (lf 14630920282) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443753096) (lf 141302345474265)) (node (node (lf 50031738724379) (lf 3195205) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464594523139899412) (lf 136351925076026) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 53331750412361) (lf 136904835670185)) (node (node (lf 10625756950164884652048) (lf 3178861) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12685107381) (lf 6375923735) (lf 132507192058031))) (node (node (node (lf 1679533) (lf 17248952545) (lf 1679533) (lf 1679533)) (node (lf 10920724719606218145800) (lf 17046741118) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 117111478853827) (lf 53332690034767)) (node (node (lf 117108257235091) (lf 3227941) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 17046839422) (lf 16040452263) (lf 16040452263)) (lf 129206509461699) (lf 6778806339)) (node (node (lf 981871590655615122) (lf 3260747) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12752044182) (lf 126458065109076) (lf 12752044182) (lf 12752044182)) (lf 123709085556937) (lf 131407411765419)) (node (node (lf 2886000675) (lf 3424627) (lf 2886000675) (lf 2886000675)) (lf 17114325179) (lf 136903761928345) (lf 7584210993))))) (node (node (node (node (node (lf 286727) (lf 132507192074417) (lf 286727) (lf 286727)) (node (lf 87650737709102135901454371) (lf 3375481) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17114325151) (lf 1117015867454455960)) (node (node (lf 253959) (lf 3219847) (lf 253959) (lf 253959)) (node (lf 128104984289445) (lf 10200743943) (lf 128104984289445) (lf 128104984289445)) (lf 954875284410613892) (lf 6510338079)) (node (node (lf 117108525703317) (lf 3375401) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672361) (lf 116558433779736) (lf 62125695672361) (lf 62125695672361)) (lf 1679437) (lf 7181459523)) (node (node (lf 4093878299) (lf 3342673) (lf 4093878299) (lf 4093878299)) (node (lf 66524279021593) (lf 139652204838996) (lf 66524279021593) (lf 66524279021593)) (lf 8855378520966094717072) (lf 129207784521898))) (node (node (node (lf 73733) (lf 1859763) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 3383707) (lf 55528357437477) (lf 55528357437477)) (lf 17248526497) (lf 122610245066955)) (node (node (lf 927837191354318982) (lf 3227913) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 819207) (lf 102815948431523) (lf 102815948431523)) (lf 1035937878814244998) (lf 140202699612319)) (node (node (lf 1253401) (lf 3391797) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 11275108392) (lf 3557187603) (lf 3557187603)) (lf 14832738501) (lf 61029808365607)) (node (node (lf 14832607389) (lf 3490139) (lf 14832607389) (lf 14832607389)) (node (lf 11584834534455803985946) (lf 15435874404) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14698569923) (lf 8389435437))) (node (node (node (lf 1630343) (lf 8389369917) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 11274616837) (lf 56627600613411) (lf 56627600613411)) (lf 5570650179) (lf 68725718605909)) (node (node (lf 3422740499) (lf 3178773) (lf 3422740499) (lf 3422740499)) (node (lf 368677) (lf 11274616849) (lf 368677) (lf 368677)) (lf 114912455614601) (lf 1585320401323032608)) (node (node (lf 119307280507029) (lf 3211583) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339638579221) (lf 136351522422836) (lf 31339638579221) (lf 31339638579221)) (lf 14966989007) (lf 1071984270166769830)) (node (node (lf 14966595743) (lf 3391845) (lf 14966595743) (lf 14966595743)) (node (lf 855786745484361882) (lf 16107143280) (lf 855786745484361882) (lf 855786745484361882)) (lf 119311307415701) (lf 69826438324271))) (node (node (node (lf 630813) (lf 1153061708313116862) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 15435874309) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55530236715075) (lf 123709890977997)) (node (node (lf 29138736029715) (lf 3244315) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 15435874321) (lf 4228243495) (lf 4228243495)) (lf 58829979607107) (lf 123709622460577)) (node (node (lf 10404369013426501156891) (lf 3227975) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103366241173652) (lf 123158724870216) (lf 103366241173652) (lf 103366241173652)) (lf 62128917192781) (lf 1117024664621220008)) (node (node (lf 15100813471) (lf 3162479) (lf 15100813471) (lf 15100813471)) (lf 12685058221) (lf 188022797156374) (lf 131407411994799)))) (node (node (node (node (lf 9518817198302440767492) (lf 132506789224625) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235063971) (lf 3473785) (lf 15235063971) (lf 15235063971)) (lf 140200551866543) (lf 52232909905947)) (node (node (lf 647199) (lf 3285391) (lf 647199) (lf 647199)) (node (lf 1044928033423917192) (lf 12080021511) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 56629748359235) (lf 8523604059)) (node (node (lf 7822122132367603810436) (lf 3506473) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 126454038577176) (lf 132503030849709) (lf 132503030849709)) (lf 630859) (lf 15504007363)) (node (node (lf 6241394717) (lf 3473749) (lf 6241394717) (lf 6241394717)) (node (lf 1531963) (lf 128657491050586) (lf 1531963) (lf 1531963)) (lf 696403) (lf 7584178253))) (node (node (node (lf 1122437) (lf 3080313) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 3506559) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140750240579744) (lf 999920078253867210)) (node (node (lf 401425) (lf 3244301) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 15704342535) (lf 129204361715875) (lf 129204361715875)) (lf 44535120453701) (lf 9371954918371161129118)) (node (node (lf 18143619768329) (lf 3522869) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482931) (lf 136350717116456) (lf 1482931) (lf 1482931)) (lf 5436465223) (lf 1612345298024710182)) (node (node (lf 4228128799) (lf 3342685) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559963) (lf 1015908) (lf 105016045559963) (lf 105016045559963)) (lf 51132995625029) (lf 1957999))) (node (node (node (lf 79791760533807327459983364) (lf 210015244632158) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144904496058220550) (lf 12482723845) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 13624713411) (lf 53332555767885)) (node (node (lf 82814444134824463330082835) (lf 3162391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992683) (lf 12482723857) (lf 12684992683) (lf 12684992683)) (lf 128106595131529) (lf 123710025212065)) (node (node (lf 720660063086346376) (lf 3350935) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 33538930286613) (lf 116560715481146) (lf 33538930286613) (lf 33538930286613)) (lf 16040714443) (lf 132506789404841)) (node (node (lf 12819095703) (lf 3539301) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860085) (lf 17046683772) (lf 68723570860085) (lf 68723570860085)) (lf 990910679573217428) (lf 110621361578709332567638062))) (node (node (node (lf 1417361) (lf 17249067257) (lf 1417361) (lf 1417361)) (node (lf 31338833174537) (lf 16107044869) (lf 31338833174537) (lf 31338833174537)) (lf 55530505183301) (lf 123709890928845)) (node (node (lf 46731190542357) (lf 3211553) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 16107044881) (lf 11879702695) (lf 11879702695)) (lf 113813212455107) (lf 9445746397716005191840)) (node (node (lf 120407060603027) (lf 3424585) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819259559) (lf 131954818023496) (lf 12819259559) (lf 12819259559)) (lf 101553901350691461298487312) (lf 7181459531)) (node (node (lf 15100813465) (lf 3342703) (lf 15100813465) (lf 15100813465)) (lf 69823216705583) (lf 123709622493337) (lf 140203773452463)))) (node (node (node (node (lf 1204359) (lf 1153054011731607728) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 3219847) (lf 12013887651) (lf 12013887651)) (lf 12819341489) (lf 12765561280206010400794)) (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (node (lf 32438747504683) (lf 13422362631) (lf 32438747504683) (lf 32438747504683)) (lf 6912794691) (lf 8523604047)) (node (node (lf 1677910035) (lf 3244331) (lf 1677910035) (lf 1677910035)) (node (lf 11879686313) (lf 10201563160) (lf 11879686313) (lf 11879686313)) (lf 6241755205) (lf 1053968771877191842)) (node (node (lf 10805813403) (lf 3408215) (lf 10805813403) (lf 10805813403)) (node (lf 33539064487963) (lf 139652607492186) (lf 33539064487963) (lf 33539064487963)) (lf 745555) (lf 8389484621))) (node (node (node (lf 1105927) (lf 25233924152) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 1089543) (lf 99517413499043) (lf 99517413499043)) (lf 1597507) (lf 990912328639266970)) (node (node (lf 1450129) (lf 3162383) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 16643981319) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477224663142154308) (lf 53332690051153)) (node (node (lf 31338296188949) (lf 3309881) (lf 31338296188949) (lf 31338296188949)) (node (lf 1532083) (lf 109963242962996) (lf 1532083) (lf 1532083)) (lf 6375989323) (lf 128108608643239)) (node (node (lf 6375596059) (lf 3440993) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276715) (lf 136354877866086) (lf 105015911276715) (lf 105015911276715)) (lf 1531274456545771588) (lf 62129856897103))) (node (node (node (lf 7379382255801213173892) (lf 1720444884026638398) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774371) (lf 14227767301) (lf 127004935774371) (lf 127004935774371)) (lf 14161600707) (lf 68725987057693)) (node (node (lf 14161191059) (lf 3375385) (lf 14161191059) (lf 14161191059)) (node (lf 846773498580123812) (lf 14227767313) (lf 846773498580123812) (lf 846773498580123812)) (lf 8560226109437932765320) (lf 123710025113761)) (node (node (lf 972865490711134344) (lf 3457347) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11363464596172608782372) (lf 126456320278586) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8781650092566125297862) (lf 136905372803273)) (node (node (lf 53328528793625) (lf 3457383) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810909) (lf 6376022087) (lf 132507192090799))) (node (node (node (lf 1679493) (lf 141303956250849) (lf 1679493) (lf 1679493)) (node (lf 10920724719606218145828) (lf 1015813) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 97926681079912863791333380) (lf 1008927826794610844)) (node (node (lf 83418980732527781374738436) (lf 3359011) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 1015825) (lf 12819226795) (lf 12819226795)) (lf 129206375243971) (lf 1859683)) (node (node (lf 120409073901723) (lf 3162443) (lf 120409073901723) (lf 120409073901723)) (node (lf 12752142502) (lf 119860995244116) (lf 12752142502) (lf 12752142502)) (lf 123709085573321) (lf 61030076801067)) (node (node (lf 2885984291) (lf 3482023) (lf 2885984291) (lf 2885984291)) (lf 1564859) (lf 136904298930377) (lf 9372022478413690945710)))) (node (node (node (node (lf 1597587) (lf 811059) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 3441021) (lf 29139809902627) (lf 29139809902627)) (lf 17248542897) (lf 122610379350171)) (node (node (lf 1695879) (lf 3547567) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 14630469639) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007083520195) (lf 123710025195679)) (node (node (lf 10268893331) (lf 3211569) (lf 10268893331) (lf 10268893331)) (node (lf 8855234388183685070992) (lf 109962437656616) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13758980293) (lf 6778560549)) (node (node (lf 10805813397) (lf 3539287) (lf 10805813397) (lf 10805813397)) (node (lf 34638576050203) (lf 131956428636256) (lf 34638576050203) (lf 34638576050203)) (lf 6107586579) (lf 7584129069))) (node (node (node (lf 581639) (lf 17181909208) (lf 581639) (lf 581639)) (node (lf 810740302977712260) (lf 1089553) (lf 810740302977712260) (lf 810740302977712260)) (lf 6644342851) (lf 53332555817037)) (node (node (lf 1812111379) (lf 3293455) (lf 1812111379) (lf 1812111379)) (node (lf 368683) (lf 17046683655) (lf 368683) (lf 368683)) (lf 1477224663142137864) (lf 1585320401457348688)) (node (node (lf 10330428896601853558792) (lf 3506491) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550824083) (lf 12080414772) (lf 12550824083) (lf 12550824083)) (lf 7449862223) (lf 1071984270166999238)) (node (node (lf 86441664369572614550798358) (lf 3195235) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 855787295844221098) (lf 136355146301546) (lf 855787295844221098) (lf 855787295844221098)) (lf 1531274456545656852) (lf 69826438324327))) (node (node (node (lf 630801) (lf 140203773386943) (lf 630801) (lf 630801)) (node (lf 11745419427) (lf 15033171973) (lf 11745419427) (lf 11745419427)) (lf 8338874188302428700867) (lf 105181121531399715726917660)) (node (node (lf 12013756563) (lf 3490073) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 15033171985) (lf 7449485359) (lf 7449485359)) (lf 1663051) (lf 123709890961569)) (node (node (lf 50031738740763) (lf 3227973) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608667668) (lf 12483264570) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 62127843434569) (lf 1117024664621465800)) (node (node (lf 10805829789) (lf 3195245) (lf 10805829789) (lf 10805829789)) (lf 12685107373) (lf 188022797254726) (lf 140203907735759))) (node (node (node (lf 918828892453732484) (lf 1157564758855909600) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920724719606218129416) (lf 139271) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 117111747289283) (lf 69825498701915)) (node (node (lf 99516339626131) (lf 3309861) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 92369177608216) (lf 16040583343) (lf 16040583343)) (lf 129207314800843) (lf 6778806307)) (node (node (lf 981886983952629915) (lf 3342667) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104465551376534) (lf 128657088397396) (lf 104465551376534) (lf 104465551376534)) (lf 132505178579145) (lf 129207851638955)) (node (node (lf 3422871587) (lf 3473779) (lf 3422871587) (lf 3422871587)) (lf 1564847) (lf 1117015867454554312) (lf 7583965233))))))
set_option maxRecDepth 524288 in
private def p2459143 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ec24a8cc714cd33d643c8c8299e31a146784ceb94be056c0158029004e33ac5398cb306f20df4525832110520cdc6368a4f14ee0f3c1ad89271252225c44c8909143e33cc219883d06060a146724cf390f22124537863b0c821e3452d8a6b0a0218da677c3c9085d33ae6758ce3149d338642782eb07e533660ea80611476000435a81dd11da220c471816302ca33bc2018a7b0d1e33cc539887b14ee00ac6708cd9188e292a679c40314f60fb4678c8331912214a677c02b005233ac539887b196610bc52583c919c20d7a675cceb14ed33b62ef853d109d33ae0158cb31496312c6234ce98f76213a673c31d0865339613a8a4699c70cdc1bc4ce1925a22744c88cdb14ae337e2f6883e99bb09ec5234cdb805a00a466a4cd9805a00ac014802718a620fc2f685f714ae294c2c785bb1316225c484896d04f6335e25d8a47092a09745334cd58b1e16ea669c89b121933464118925144e27e2667c7d91025333627f8638999711fc2e54cc98ca216fa663c753107933163ec8862998720d4660c849197f282465eca1d143532ee43d883a98b700b40148c5a997319e44294cb787fa2f9265ac67f10a532ce197837898b3316413d4c7598ea2432626ca3b146620cc50388a1144a214c428853f1965093e18e843480c704c40d9811500c6093a1bac5a1196d093e5238245005600a41278a7318a60dec1be8a4b06420cdc1f68a4f18c60d7c493889712da31341ba8a6698ab140431c4c4d98da00b4013875317a6122c24f84bb14a50dd60308a3b005600a4001800114660d7c49288a1127226541d182e1049a240448188871116239445d81650d1a024a127c24f048a0184001800114660fb4173824d1202221c4728163073a0e546268a4b065e0dd2127c24500c2000c0008a3318aa32d41278901110e314c4728a4b0646058a65acc55104220d450388a1144a27444ca881f123232d265bc6650c6532d61908061147600045198c5306fe292c1918a4f02c610344728a7b110e214445c8cb38f96024a497c89f125d31566558c54995f32bc4c54cb1914228944284caf912e32b65048832995700ac0148ca9906a282450e892706b5329e2dd8ca5913a2642651c8971943271c3904c9f8e4232762dd8c9b939627dc4c74c998b76325e1ad8c959322324e4de892c992325b4647ca1d13153236643896a9917305c4954c738f6a31ca644ca07190f289c5124c858eb6320e537879b14c532063958c7f988a281a63ec641109131ee249872a98f31be43904c7792e231d64fb8a0e98e7214462bcc57144931b651a802518d70cec19c802286ab2814481406380c6091409881b3022a018451d802b004e0004519835504fe241c48488a1112e28944938c6d149e058c19b8c6b11ca0dfc295888707da103445c8a7b01260ba44284c6d98a631a45254355848a319416d8c531496018451d8001146631b404988b9110e23940b1832318c60d54638c3a318df228449c4c6d8a5631b2635c33718d60dfa636ca3d146a0df420083ff014d31ae51e8a35081610240534c698646319e015802906b531961f6837c98c70f3c53b4c5998b22432630c4bb12ce243a624c4bb12cf22744b949198932177c29f872a911f26645068a2a874321e441e439f91760e66502896680c706cc1708c4907320e841cf82450262045403180611476000c0008a33111e05942cb891906aa22844ca89f90d1a024c45c8887122a0a7c62fc70110453176529849509751a362cb868d0932177a1aac02b005224941aa8c549233165c1708245147600ac01480031466299c1288903111622ec049852b0d1a31745398c5314960d5449289271142225c4ca89f912da24643a885df09161d1437b882298bb28f451a8c4d149620dc1978a0706fe2284512885318b9246648c8a5298bb29ec20a8413014d316e2c885ba98b3226c507883498af22845038834989b00ac0148355189720d4613cc27124d246601680271899223e1708245022a018c51d8003146623944748887111e22e4480891901260a7c6258c559496314e197837a98a31d2c627c8771075312e098802b00520d5449288a113a2312a626c4bb0a5e12fa625c0031466094424c87010f821caa624c06300c2000c0008163053a23a44f58918988f0c8c1e78356988b289c4e84c4388e21c82620c86d187f17ec41f4c3d87ce01fa61ac553186930ee3f78553014d30e61598788986f1f443c44c3585fe029a619c86b10c130c63888022985f1bec3bc4c2d8f622e6a615c829076618ca614c9c7184f28745044c2593ee275a611cbff0c71308607285b8983f10341e04c1d8b4a20aa60dc0e506b530464558c10983305e43194c179136272a60ac4710b6d304e601899498231e7c0354c0f881a21a2606c3370781302e386882a98131f4c4314c07910a003a602c0eb0b71300e4508988980322844ca85de97ff16a42d3802297fb0cdc1df4bfb8fd61fa40534bf9942e23ba5fbc8b917eb01ac5f9c88711592fc63d8872c910322040074bef8e2614043c34bed8e261c540114beb81e62fa6007806b110228544554be789fe1a943174be586620f741e04bd3904e2f4a5f1c47116cd2f8627d845e97bf003c0498885142e22e25eec8b901252f6e3cd8b9e97b3226450f4bd793f2289c5034bd588a6113c3c04bd384ba1d125e8c1090ba1) (ReplayFast.packedGroup 6 0x262c4c78897113625b44e58d0f097d35ae2fa8d409ad31f4c6194c498ea2298c6248a669acf28744844d0f97f2343a6b1c6851a76358644785de9aa728344cc4d279826177a68aca27132933962fa85fd14ae294c66d86510ad22634626cd210d7d31060308a43005a009c6268a7b188221ac52f8a7714de21042fa85fd14ae294c66d86510ad2262c44b896d136a12e42ee86be989b018452181151ab221042fa85fb14ae297c66d8c031a752fe63a589c79a4e299a031c1d502ad018608a806314e601841c38385148e292c4e38c529297024c1f988bd13d6252a030c06314e6046408a806114f620cc2018cb3149600ac0148a09112e249c1ad832106f124365fc89a880c300a401388331412284444b889d124e237c0a180611a2a292a030c833141e226c4868a07114228940308a3b0056009c519832f19660fb41bd885310a234ec122869703ba23b444188b7189a024c53382df04ba33926a7c7011a8b12543954d438b4220aa68acc691a7e293a4e3c25d14ce271c4174d07919e285447645318a623452626c32f189a33de1f6837899930c442154911805a009c4884ca1805a00a46644c99866224e61ee836491830c742154895812622544604063822a018c09889391932292c1c08a47005a00ac41e8d43198e25b45338a63112e1be46504c99822a018c09889391a8a228441f8a251932297c2fb8a530bda295c659840314f60fb4016802719b6262c44b896d1ac13266659840314f6320e1f68d3a98bb0f3c1d24939805600a449c8c5d149621ec43788791a7e297c53b8a7b14de293c3428323079e354c1ae8a57124e17c444b8a53136a318e2b486c498bb24e465983ed10f621bc43c8a5f14ee29ec53786851a76289445089b30d8a1b042b4865114a617c452b4939908224e45258381148e21ec43788790ea6297c53d8a6f14ce298c3428c498f6a33cc683884e9273210451a802d004e32cc629832f07da0bec3ff887b10de21e420d8a5f14f629bc1b28d3b0412289413388a10ea225ac69747ff805a009c67c875314a631245334063822a018c64187ff1272292a4b9c58f193124e669f8a4f064600ac014835b124a249c49688a1112e227449c890912da264467b824506fa0fb463183a48fff0454641883f107a009c093802b1966314c19787ff07da100c1ff8245114229ec4e88d4f148e09ec487889d12e6317453387511ac6294a6b2c5970cf6184a6b1c02d004e241c48788a1113a28944b98d6190a6177425d4d5f904e1e0a6aec90704f5356e0bc86389ab30fb46594d57931628744da4d55904216ea6a5c7c9109d34be52989118ad212fa44fc89f1221271e5048897138e349e6798a62921728344854d07990e2712611cbd91091237664e8c4280c7018c08a88dd14e6308c1f68d2f1a0d33ce016802b18f1308e0ad8d07070e0e145238a4b147a28d46598c5307fe100c200825504ba29ec0538c2314cd31b6141881a984728d4012882f140e2284512885110a61efc33c868f14d6296c27f8c2298c3100c65948dd80c6056c08a88dd07da32cc5258d3f06f20df45278321105231b46308395107a349c1c08d45148e22844e88d4a98c300ac014887b14be29dc1e7835d19e62f665ec892891bb018c08a88dd18c229ec43784031a8a32cc1be88a1149627441c0883d1a96291a624cd4b092a31244ec4d538ca2347c66d4d5197b22632630c11500c623740938c831a8a22844e88a2518c2292c1c08a471a9f20f4663875d0eb2299c5298a6f14c612546a6c7b51a731be43954c61836604541978c53196620fc12283ff107a352c5238d4d14ce1d4452981b3005a00ac01388531a72177463082789a9b291c122802b004e31744b9889d121e34e413c4d4b848a09743ae8a6714a6298c6a4c4951a8f1be43974d45824e25ac3ff8a4b0702291c6a1883c8fff25ac483802d0056009c1978c53196620fc12283ff107a350c523827918ba299c3a8874b14a629bc3ff84be98bb28d40168027004a1c8c133801d04120d941b483e9021e17c462e4d43805a009c663875d18ba299a641c879190629da6a0ccdb14ad34f637c87b50e59335e3c88a6291bb009c014814311ba226c486897111ae22845128d3d19ae292c69388d9112e249c0158d3f149e0e5c1ad4d3f87ee338a66ec25d0e81335e016802b004e314c122883d19ba09ec66b8a52983f0cdc60f4d3d90f621bc52f8a7b1a771a144294d3980c228ec0008a3310a6214434b868f05be336269bc8511a6b2894699c8a1140e20ba698c7ed10c134be1c28379065e292a683c029004e341a696c25d18a534ae4278d29990e26ca693c02b0052009c0a1835f1a4b344446c4d2385f6029a690c899136d347e4c88849113a2882601cc03144934761228c529a37237c689c89d1a2534663448d178d8a3456299884e99bb00ac013875d19b9344e50888329a2328744934d0f8ad229ba686c5830eb6206a685c96d1a1328744e34d079066050c682ca111a0726f446f4d018eae20ea67fc44d0b9533f624085ca99f7226450548e3942a238a67cc75d108133d6429853f10a133ae19883c099b3024c0b288b911cb285c472406383660454098806303aa336452f8ceb07da100c53d868519e229cc53b8853144a2284483896b131233d467bc02d0056009c66d883f14ae17c413d8a53148e)) (q (ReplayFast.packedGroup 6 0x28ac42483c9102e1ebc42883ed08613af605c80b7102e1f446cb4ebb831a1b0275cc87310c13ade3bf83c69d6b02540368eb298d729045428c6a9d670cec0bd4eb18fc62182757c337105537d66fa87809d5b11c42df4eab8f222bb2754c22906b53a9e612899a9d4b02e40598a850132136c26e847d09553a8e644884e9d43353471388529d3f05445624e9d817202dc3c888150fa22bb274dcae510ee396a36ec6c90dba01b4038867315ca2be405c80b50de61e6c74cc87d15e13a5e1e48cc09d2b0fb41bb4e938b2e368a748c46119253a3e26f878093eb27dc4fa4e81892a15a425b4e61866220aa649c82f19ca16da512c4951c52398c2ef49919322324c1ac46dd9d021b7456e86c90c76165c7308af50bda17dc56c8ad515ca11c42db8989144e26844e88a251d1e2bf434786111c26137c5748e351c463732747c8610f5e36d45748e8d892a34e26dac7d90fc636d2745c7b5092a39ce6b0884e8b57007401085aa9cc301b40388e610ce922ee45d80929cc32b74739868f15fa3a0436e85eb15f22b5405c80b71c92398440b4e89892a1792730c7af0fb239845748e87892a3206640882e9d0b32fc4174e739d0a2bf474086dd016e02d47398a0d1456214c1f684329d0b3a0436e8e1a9d0704540a74e8180da01c43394e7f812622f44f588d5023539f65068a0b106d39ee6e68ae49cf3125473bc5df133639d64fb89d70e5539ce505882e9ce3024c45e89eb11e6076a737c32f105537ae1c38deb159126ee4de89ba9bcb007c0bc8de49cdb135456a4e6b8fa621a21dec8290a0218e41de8bee9cd3209c3c04c4d8ad231344cc4e67879e2122364caf91c921b2443986c915f238ee71d87d31b2d399620688629cc734544d94dff9bfe2bb2730c7d90fa62ba43808aec9cbf1d3457486f915c91b263648099012a1ac433286b29cbb213c3d788169cb71e6c5784e59925e0d5a4f8ca25144e27c272bc10902b1395605b80b5086610d41f683c910a6394e62088489ca30f242154e4f9c8e2be2726c7b51c6d392e1fb8ad09c932bc4723c79b15c9391636088491c8732f44da4e41891637d271ec0e51c7938fe081836a9c7b11842e84e3b817202dc40b4e399c4220aa71bcd35109d38d63d7884e9c671ed4427489993aa2264515884e9c630cdc15a439f873e024a717ce291c5b34844174e2b81e20d6a714c5690d7d389e5158e25941a2752645c22906ae322c6214d9d9b3a20d2711c70d0f011b2604c80951c461b243584e2380e201b433b869d0ce9388600e801f0e2d387e20188629c3b265c50e89fa9aeb35d44c54e138b1e125423885df182616da618c0b9016602645428071148212ac24384d6912f2a14520870f18611b2636488969c23055c56248979c22384c57a863b105e02dc05a8a09112e286c21a83c910922be270dc0b7016a366a70cc0b50166055a70bc0e51c2b32bc6f74e1180e201b47084d219a42282a709c07100da20fc708c6cd0ced383e1e48848913b22744c88dee9a4f349c6f74e0d84520d7a705c22918f122864ca88a113661b02704c47115c9381e1c388349c0b34545034e038bc6344e689899c9c03055c4508115132a178a6ffc7d3102d37f608a8cb29bf7163c2db4df98ad237de33d86be9beb1ebc3954df38f66213a6f8c5a902f535e66bc8c429bdf163c2dc4ded83ae1b126f5c0b7016636225ebc82317ae20d26f4c2630e91379e13187449bcb141431c4de398960d7a6f0c7bf0e55377e342884e9bbb12543974ddb816e02cc12e828a9bb31efc3964dd788ce123425d4dd58b3222026e9c32f06c937462c9859517d1373e0728d6c980f0f241b24bf78f5e2052442ca171109221e443846b180d240e5fb80929117024c45d888b12060932274c7790a1e13a26e6caed1b971e4457c4dc99a6627426e3c0ed06b137160788cd49b8709143964dc186462b426dacdb515d936fe3aa873e9b7b22ac0354dbb8cf21bc26dcc229188536de05c80b7103536d63c58af09b4f19e433f8da69b670fdc2154db1902a2bc26d7ccbf1065365e6cb8aec9b5b163c6d5c0f10b7136a61c288329b4f18bc56e488388c2135a440c883110136961f683c90861368e24a85de9b4320bc0788d9d9b3a28426cfca211b3b32942dc4d9b880610ca6ccc0f106b1365e3c88ae49b2b024c3e688bf136227b24bbca1512ed364e227851f090d364610483689b1f16843194d8d8df21bec5db87d1177d362e1e484349b1309741484d878a4e121a6c2c3811b07012c0a14d818fbe15e440c4d7f880621926bec1ef02ad35ee2fc86f29acf128439f49279ace249a6bccc29105d35de40d82f3102135d644b89b50d8135ce504882e9ae333ec417497193ee25c26b7c2391adb0cbc1b4489b92e2226c507882e9a5f09143a44d0f8cf61b0266bccd714d533966478a0898931c3439f47ff94e61ffc68749cb848a0dea3ffca730ffe0454016802b0052009c624887b10f2297c53b8a6f1a7e293c19183cf06ba249c4958897113625b44e58d6d1a5d31260308a4310f621bc43c8a5f14ee29ec537868519ca2102620cc8714311ffe5258a7300c2290c08a8a3d146a0094620883910f621bc43c8a5f14f629bc3428cb318a631243ff842100b2055a6b6c751138d35ae45089d10e5d343e0308a43005a009c41e883f0bfa17ec6b58a5314be) (ReplayFast.packedGroup 6 0xc4086410f8062043a088c03102210c7e05b831e80ab010402a40578082015a0f8c0b503e130d60238c34824b010c09241138062044a121c0330485099e0228266890f00d42434483806a120a244c035091109060198240847b00cc11e423f806608fa11dc03304753cc605a8f309dc3147c7704d93806a364a7c4c3371e313e1e02981569f0b13fc3174f8389fe1e1a7c0c6f10dd607bc3024c5f93e221424fdca1d13f6317a7bfc4ff0f0120662aa854710313df6409854910353dee27f870d0fca1e02301c3f70c053de602984da9eef13fc2ab4f7580a605627b9cc571bbd24a650689289ee31a3c5bb49db943a276a45cc197085d22b67b287c5012622e450b88ad0f321e5c0354f6f839a0f027b6c5810de13dae15583be9ed3064c42448b7916e024a7b3c4bd097e10e423c4f658cae3d8e1eb88489ec31a2c4294f5f81da0f5c1ac4f5d83260d62459c06b136222ca7adc68f1eb3165c2ef4f578c822dda7aac6e710353d4e23084b69ea3071c2194f4f997a265a442c885001d2fce0358bf3123d357e6af83be9e9b01ac23a88af12bf28144af4f4b85620efa4aeca1712b9266650689990bc53d263ae85fd10853d1e24585e69e8b014c0a74f43842608441df4f4180a617f40ab4f3f8bfa210279ec2cd077d3cee3c88b7e9e731efc4274f378cfe38da79ac2b3077d3cce122828a9e373c6c5c04f318382065c0f849d588c226562ac84d48c070cdc69f860317062b6454e837704b226545c3825d16fa091408a89d51e3e3ba45c04f1b8f362e124eac87910f63c6c5c08b7914561ed43428a0d133227542f1881d0e593cbe18e8812932b21bc4ca4f2d97023c7e78f8b849e5713f43c04f298df22dea5fdc4fd08bd275e2bc8814932b218c432855503a2029a301c603170e0cdc1bb825d16fa09641228d3f022a20bc5078a0713ee289c4eb899517f607444328b8510e62ffe78f8b8097f72a7456c80a717fe21a43d78bfb0e5a1c045bf4bff8cf21a945f6c5e311bf165c5bb4603866e0ddc12e8b7d048a34fc08a882f141e281c4fb8a2713ae26543018b63092a1cbc40e85e48c07296456c8a9d066e34fc1bb825904aa2ffc3d7825d16fa1ed45c087bf16fe0c747948b39105a04543ad8bed160e282c5bc8603070a237a505c87d0b06206246fca11137a237c5038a27132a282c50689b70d0a179c2458f2b03aa050436280490ab2136a795cad914b210ac1f083df00fe15fc40a4bed8eb60cdc69f837704b2095418e8f29023e014c5f682930f060aac1204f2987ba2f941df80d903920aac5f680a71e521e025ffc33706ee09745be8255066e0ddc1228a9d14b220bc71b8a0f0d1e27dc5bb89d70e5a1bdc5ff4f2989e613f403f802307c205b41e04f27848a3c9608a837c9e470f742154f218e1a1e0a71cc2f50f0503860708e3892c728544b14f1f8f362dea78ec79b17013c6e43c887b10de2e045bc8b871bbe34ec3da83ed16fa3c6612e83769e2f098c1bf4f15892a3c46788882e9e2720cc788ce050bcd3aee50f89b70cae3aec4244de78e22379a787c4a50a8a154c40a4f0d881630d2785c6830d8a14bc2ef4f0988360dda783c83118fe1cba782c36906ca068c0874f03880204841bc4f0193f6208a77fc4af0d7d342e68584ba9a4701146914efd881a3b3a77dc7e1081e218a77cc3130fc2206277bc031006a174277acb4f169a2d44779c59118293bc61148eef88e23aaa776c41510c93bae4358ee98eb220f2773cab9014d3b96319863508b61412771c6f90df62eca45bca15116d3b8622785049dbf2e4c2f88b649c3b208c70e85de9cb700c401a85d294372be45728e5b15d2286c57e86c91d731f6475c4a1b95d22be44c58af515ca1b7431d8a1b15c2199456c858f192611c456a879b15e23b763a68e9c94372be44c58af515ca02a451e863b0d0a20bc5048a0b143a283450d89b71456212435f86c11bbe34ec0c682c90f361e443d2853105d622ae03587cd1156279e50a89e69db7122c72a4d339a66265276cc32306ad3aae2db8c9b99361c8272ac1150bc9324623884b7192216da724c1291bdd262e7278af10dba262c3328ae115f21b2431d8e491b6e20e45728dcd1ad22bf43428e549b6f21e46db4e499c9e2bc436e898b0cca2b8472486c91d553b56435883a9d572be45728ae90df23b5c56a84951daa3aac3954ed78eae3a92755c9d5141a28ac6ef8afd18661f4c7554ed58f5e02e405b8ed390f2205a74dc2450e5d39b605c80b30916125473649d1865e0d9a4c5caf91c922ba436480b9016a01b4038863b15b219dc2c78e9b0de617ec2fb8ac515aa12544c58ae4913b03c444e8a20931702e405b86f908e216dc4c4898b144e28744e8896d0e5612ec3cd87af00962bc4564875910313b3e19b837e9d6b0acc3c34e499c9239ec38686dd0d9201b403886770b4220ac63585010c720ef475a4e499d9e1b7405c80b3148201c43328e4915aa17dc26d84dd093e121a724ce7b0dba2be47678a85013212b476987d11c912636506898c9da71c3439f84a51da314043c04ecf8e962b94766caf11d971e6c57c4ec98bba12f24e4ca0d13912ffe5ff882a91b7283446d4e759cea28b2763c86f107d3b1643c883e9d8720842dc496f941a25ba6fac48b1be93b0640187809d33393c74c4ebf9412282c50e8a0d1436))) (q (q (ReplayFast.packedGroup 6 0x164431e86bf0d8214c445888f303b6060c0c58fd58c2616e44c689a497db2fb45a98b4f15262b3c5a8863d0b2220bc79b8a09140e284464789811a2a321c4dd85b90c2618442f188530d7e1b040c580bf0366058c29682eb1fa323945ee4bed97da3f2c5928b2716422c6c59183230b2e34d45458a47158e214c1f883ef1fa220ba7e9c55910213f4631e8a091422323c4c0899d137616e430986110dfa1bfc35f80bf0a5a2f7a7e5c38316722cf459d863d0b2220bc79b8a09140e284464789811a2a321c4dd861310a6057c1f78fca97db20cc5048a071422323c68889811a2a321c4dd8853109e0fc41f78fcb064631a45f68b25164e2c845638a8b1646165c2ef863d0c22178c4ce853d0b6e16e421d80bd1f9f1bfc5ef4fcb96722cf45478acb167618f42c885df0b721b0430985e30a7a062c05f812917ba232407a4bed9066281c643885307de0fc44278a1113763454504898106462fb45bd8aa715c62e645c585970bbe18f44ce86110a7a1afc22487750a122f744bc84ea97db20cc5048d1118d20c8c5038c8710a60fbc1f88a11137634545078cd304520d5c1e483cd079610bc21681d5060609dc13f8245007a02ac1be81151f962fb27e6c5970bc53f2e7e48b890b22178a7e4c6c11a32193c4814fc79f8e1a143478b889f8f2e9433d8b969f8b0a943c24fc3974219045c94fc18a8e154426d4fbf8ace15844814fbd93821e444fc4fbb82160fa41b34fb9870e012c13f4fb7974a19045cb4fb5838e07c27d9c2f905fa086a7d8c2610e913ebe5d68fad8f222efa7d5c2b30f053ea62a687809f4f1d3439f4fa58aa2153422f4fa38aa212aa6ecc7011bb13e865ce8641171d3e7e0e6817a9f3b2f0c3c88bb095632ac45de879117553e6e2b4804b09793e662aa87f51f2f02843584f95806600c41b446ad8e2a0ccc41546a98d5a028c3544f93813e026c3584f918b461c4c4154f8f83a20492780c48109a930b623e84d4983b1c3c39f4ac1985a2e7255ec36706da0ccc11e4ab98166016255ac159099e0162558c78d0f362ea2556c79b17592aa654c879b173219045c54aa58e261c540114aa1866a307254ec2cb0f0528e600e833514712a667338a958f362cfa548c7410e9213243b34a8d808601141be4a8980f605ea542c047008a1d22541c21106ed08ee105823a94bb08a46234a418c3a1e0251cc103146b0da41b382d50479289e0d688b6943b17c450bc75110812856280845e84770b3411d4a0d8f061e044158501042e0cec4e0402394e2008a502ca591409280e53c8a029403298450049ff94ea27fa4feca7d13f927e653689f893ef29544fb49eb949a27aa4efca4513bd270e53489c2938329944e049bf949226fa4deca51137926c652e89b0814f290405349a9948226a24d3ca3f134d01060178040806f28dc01b494f804a253a02cc02f00b10156017805480af00bc02b404f8156013a026c0ab009901460558050809f00e4027404d80720132028c03900a1029e51c80a68037006c05340198032029a00bc017014d008e55a8022940b2a740114a03957a008a500caa5004527fe55c802293fb2b0401149f99562008a4fbca99004527ae548802293bf2a2401149c3955a008a4e0caa9004526fe5468022937b2a5401149b19542008a4d4ca850045269e5418022813b0274011409b8136008a023c047004501160228022808301040114037806e008a4a7ca350045027e04f80228087010c011406b929e01aa007c94f001d024e4d88092912326c444848f5936223d2454c9b1115122c64f588b0912727ac449488d93d622324bec9eb12f923de50288f69113281444448fd940a23f2469ca0511a5232e50288ca914f2814453470b942e1c2a4d1ca1713bd268650b89a892f3285c4bc4915942e2452464ca171191251650a89449227285448948cf942a233a4a9ca0d12a5267650e8f00918b28744624981943a268a49dca1d1275248e5138922917f289c45f48bd944e22f245aca271169254651389a0840f254410341bf92a206fa067c951019d25064a8894091c3254447048c3937a230a4acc9bd134d255e4de899c8a8327dc2a0444b93ee112a411ca0310452556500882292a727f4411492393f2208a47cc9ff10451c2e4df870a91ef270438548eb93861c2a2a0c9810a81112e4ab844a918b255422548c392b2112a45fc95308950cb6491832c840f23e410348bd91ee081a0dfc8eb037d033e46280ce916b230c0674093917e024a458c8bd012501ae45a806a915f22bc0354893916201aa007c893001d2246448800e911b223400748899112003a61cc71518713e364198ba09e1f011c78740e181be03826f2c5a91bc93c1e37c8f069daf17c476b4d91867236427c5c7b11a9d3c360238f0c9e2f0ce478b4c3b808e30ea184c0af061130de3868c3683b702b40ed41dd815a077207bc02901ed03e601480f8846300ac118422d805608b2117c02b045d046e01d811a849b00f41264251807a094224dc03f093511de016847688eb00b423a4479805a11e22b5c0b10ad5013e013804e809b009c026456f816215ba2b6c0b10ad90146013805081eb00a407a4d87806a361a255c0470955129602384a4894f011c25344a9808e12a2242c0350909016602080588b1702e42c54585817216122c4c0b90b11161e05c8586821b) (ReplayFast.packedGroup 6 0x3f6c5ca8ba316922f2c53b8b31179e165c80d8229203140965ee879317e9408e429884f0f8a1e4c3ca83cd20430fc480fc3ef120540764138378a0370e0c41950199412281c5088d111302345464389bb0bbe178c7ff88529fb73f1c7ed501782521b027edcfdb17293fb607b888d11992fce5f983089fcb1d2c41e4fdb8b2e20b45d18fed07da2d2455d8af714ee2cc45e78323045234ec51589291aa6254c2f186fd0dfe3f94321863f1fb640568088b169fdb3fb45a45013864204541bc500b82c22fa27f6cb310646165c416900b20262f3c69d8a2b12a63f9637d86ff0dfa165c5158a291aa626042ef85e30c26184401f87ff02c23f947f650138646165c809899d1452214c5e750138c7e190c11485970dfa1bfc55d8af714ee2f3c69d8a2b202224a46a98b170bc63f6e1c081171fb63b62808c5f5107d402e11483230b2e20b42d6900b124625544ce8e1d136624944ab89591452178c3ff8fff179d403e46588ae9fff06e47f7803f07de213c29e88b1116e2334479900d0c261b040ae8ffea01b0c8c321863f1b7a0f2c1ae8ed9017a0e0407b500b84520c8c2cb86f90dfa1bfc55d8af714ee2ee441f883d143a17d43a58b73162e2f1c2b483810096401c68889811db20d6c1e5839501ce22041e686130a3636f2803c909136a09fc3629005860607542194fff872a076c1c08ed89ff3031430c4ff38ea220ea1cfc03f07de213c29e839f09353fbe05880ad0d893bd641f883d0be22d9c24a874b17352fb65f683ed08063bd27eecb990cf62e2a56ecadd0036005c00c89b09faf26ec2ef8f8d0d7d341e68386129f9711dc00789609f1b111429785b90b6e03ac257851120093bd67e38ef51fae3f744298a2b145228bc4c68d5319f626ec7c68fef1ff2165c2ef85e31fe62c847e58b829fe7260462d863d0b7218442db86bf0d82062c05e84410a1611c40588ff29ff32eb47e58b269fe700fc7ff4ff1864626727f7cb2317263f2e7e588329f1b2c945d08fcb1f193bd67e38b53169e2d845278a9316aa2cd45a8863d10a63fe42c88a2b191e26046a98ef51bf637bc3098611095a11ac07980eb1fe13f5e5c28fc7172a163c7eb8a63154e2e6459f8bb10c7a0c8c4298a2b145228bc4c68d5312a626044dd85b71bde177c22286110d7e142c25780eb200d3f5e2c78fd716962cf45258a8f1596214c31e8a2b145228bc4c68d53130226ec2db8def0bbe178c30886c108e211cc235818b017a3ffa7ebc82d1fae214c5d28ff316653f5e191858f145628a44c68d5312a6260462d85df174618f430885351fdd2fb65f688651fad40263c58bc69faf3f1c7eb8b53169e2d845278a93159e2d5459a8b510c7a16447fc8c8f13023bd42db8def0c261844256846b01e603ac7f889571a2a28bc4d98853109e1b040d7853905d63f467e881629fe3177c2f18ff1036626740b183251112239a7fccb4f16a62d442c8863d159e2a4c4cb89b51452177c2f186bf0d82214c427852f035a0bac44a88b112d2261c47490030c2626944c68ef50b6e3fe425684730f6a15b2801c1ad018a060c0b14ff9969e2d442c88b530c7a3bd42db84ad08d6126a7ebcfc71fae2d2c59c8b3d167e292c5478acb167618f42c88ff9191e26042db86130c2211c4239846b02be05740b08fff0bbe255c5178853109e0fbc1ce853917ba267437f88849fff14d47f8899d065222244bd88af0f2a13aa7f8c6f90dfe3fc27fccb39167a164431e8acb151e3ffa7ebcfd717093fb629a850f09d53f5e1918fc71fda298c5938aa715c62e645d88b8b0c7a165c7fc8c8f130226742db8def0c26184421f80f101d6057c2858fd70bbe400c803c535200b11dc4ad896311021c1424d4fd792ae345451789b310a60fbc7eb50038bbe178c29a84af0d7e26cc643885320030fbc73f4ff98b2e18f45718aa71212265c4da8a290bc61b04429811503aa06b41f78fd708660e04097837d0606091413e4fed86463f1c5ca85911ff22c94599863d2002323c4ce85b70df211c45948fed163d4006592863d15162b1c2c88fff932e26d451485e30d82214c08a81d5035a0fbc7eb8127086620f441f837d06f2180417787511ffb0ce41334ffb933a28a27fccfc7105a2e8c7f9c591064618f47f98997136a177c2f186bf0d8214bc3ff81ad1ff20e046838613134a26347f789529a0f06b40ae816103b6341c08d4ff9816214bc01f82290b223fe437e86ff1fde26244c98951125e184c3088ed902ba05842848fda9fdf1bfc37e86f9007e16dc6f7847101d63fba7fcc0b104521644191895312aa208c4d28ca5125e184c3088def1db2057428480f107963fde0ed8ff5912623ca7f9c63d0b220c8c6478981133a316c2db8def0c26184437c86fd0dfe1bec238847301e603c4075815f1fe2177c68a89b30d7e1b04296897d83b613ac4be88f29fe300fc29a8fef8936003c4b44fed8ea220f27f5c323191e34444ce835b1db21bf437f80f301d60f2c4408dbd1fd3193c7f3c4730b6d3f96444897a97db21945f64fe38cf62cea7f0cb791fbf19ec5bb4bed9fba3f1c5f64fcf8dfa3f3a7eecfc7179a2ec45d28a7b157e2bec5998b61170e2e5c5a582290b2e20bc31e8383064628246498c8f1a2226044ce847308d616e41ab86130dfe02fc0c28fdb87962fa25f6cbed17953f6647681da9faf)) (q (ReplayFast.packedGroup 6 0x24ac6698d3b07da0e0441e90c316e6012c6c2900504fd430e3a8875717722f1c860c6851c651af66c286bd097d42be85d838101e20c8c1ad892d1a062494643892b19a60f2469d83ed085a10bc18181d504ee3c9c09e4feb870229dc57b8abb1b5228247f58baea11f084415a5077966241dc1c18bcb211e049c57b8abb064642bc41f883d0bfa1a142c78b73175e08a41ae80f301d643044cb8a290bbe178c2488d3b20030fc480050c194ee2bdc55d8d09191e267485b86ff0df21bf43278bb911121d2c457879f178d423e598907707062f2c1a78a7715ee2aec191883f0bfa1a142c78b73175e11c42dd89891a2a321c49185df0bc634ec42786fb0df212440dc83ef211d41de5989077217708a45d75077a15e41dc76c50af925a32944928c871a2a049c57b8abb06461a142c78d3b0bbe178c427892307e20fbc2228baf0a7a1c9485e50778c122cc48578bcb079229dc57b8abb0d0a163c85d8853145241dc5d750bb8b1e29dc57b8abb07da10b42178303107e05241be8baf048a41dc4848276a15f20cc5048d11024e29dc57b8abb215e3b6453b8af710662824688903f1576049c85790bb07de0fc45038c87142226ec8118fc90d122f7483a88b71b7a228c85683ed141e334c64783230792163c4ce842d04020c0c13a85b708da013a857c8331412344481f9023142226ec5038c87043e42c485783f107de21347e44e918c763a4285fc339067627f285ec895117625a4469811b01d6126c852c4710b753f2685281db1f9142ee1918833141234441ad80f101d640fc8118c67142226ec5038c87141e334c49d885110a61a2c34490b5215a22dc5ee88a311da24746de88e520ea076c0b286c70756158c2b381fd009e0c2413a50b9815602bc13f50b788e216dc40e8c42a16b0b7c1748276a1670b9448148eb933a16ec21f88eaa15b20cc5048c8f215942c64198a07190e214c344868b10a2282468890231276323c10f802b064642c449d8c8f044a087c114802b0646193c83a906d11662f744ce87c70f960b94475843f07460d4c2dd50b1a15642c42c985b7087e2672858c88d111223a445d816505ca0eaa854c22310662824688902312760c8c85590b106a642a2858c8331412323c6ce85bf20ce11cc6de50af906628246889023140e321c647884f10a21a2c34483ef215b22dc45d8bdd1b7a41d423490ab11113fae6888d09064608a48388feaa15716540758d9c88d3164c23485b6a1530e9466c83a2a14f20cc5d650a591da23bc45b9075214714c435f50a1a1320a7a84fc0eb0b75423e1e683cb211d42761148a64a13717f47f950998b261c1c4a950978e2a0aa43c150958b1e178a849c58f12a5408e19183cd01e60d6255acbed156a408c5e750918036005c022508f97ba024c5fa89ed0f3a1f32811c685204542361ac818507491de628787789a5f34bc13d5023970a2cc48118baea117239448a829f0752422605f8164a0b3012c25f5023979616841c18833140e321c42787af141234448398a11137629dc57b8abb200e408c1e68bc120b2421e5dc870d10560ce419d8ed11405417611486f90f964172812c7c72049420e0ed86c2a02b1e2c5e250078452312c76c4ab597da18245c28bcf0b421a145d78b8516622ad41c09014956b2cc45c2822906462ad469d83ed202220fc58b85f116e6012c803835b125624b46698d0304f63c9c09f5007970a404458b883f0be22dcc025883d1a760fc41f6822914ee2bdc55d80ed01ce420c1e48ed9125634446698971200e09ec6eb85310ad2412c5e3874b1771420e217842d03aa0c0c13f8909121e34444dd8ed90796421255acb31170a08a41918a2b145e242c49489bb1db20d6c1e483cd079642140728b3115f207548418b170bea174455a8844a10b29dc57b86c10d8a144c330c06b135e1982841c1d5026a10d4181827e99b30b9466c50818a9a3b8283fd07b0749407e2c888331412281c6478981190e16dc309861110a6213c0af850b0a72407a83ec7d10e7d41ee4a08a30a0f32e6c3da8b9ea0ef08a47f550758ca6193c5fa5073870640fe191903ea0e30d6c2d9c81d0b661c82837c43f08ed41b610f82251ba141ae2388baca0d318f42c88323070203c46d58989132625444978613072a0d6264bc0f1192e36aa833c5930b2a2202832c64f2085418e0788afea0c3167c444505f84521be46a5905d8e422f7482dc51917e9416668482290df21ed439085191fde415e3d6806b13c9415633f8b94a04708a41c188311412281c6888c8720463b62829cae71556240a71ecd091a221c8471e835aa0a31c1c827c59d133941360ed86c6a09709241238bdea0931efc823cea31061411631f90438ac61afa820cbb720362ca281fc3cb044a0d5a81ec27f04fa07d4128496392c6256a7ebc58f145628bc4c68d531fae254a81dcc01140d40e64dd86bea06f26043b78610a06b1ed46958e28a067223c427503181e218f42dc502f9d162dca816c7010f7e2674815ca29109d40a62a984a4a04f156480cc7af10214036007888112d2231c24d8e290c8618fc80682251b793ffe2c2881a9fb70e0c634885307de0fc4427881d1066281c5088d151376177c2f18fef007e1114392853d1ffe22ec10f8fdb11ed2fb65f68bae9ff30c144004fdb91121dd47fc4bed8d520e3c5f685ad1f8e) (q (ReplayFast.packedGroup 6 0x1c2c3938276a21f182452b910ea243287c7338655079e3d94515893d07de0fc41918c671db240fc883821f1b7a0ea4489829f0eda377a655ccab214e287a88fc7c5053d44765ee8bf50f2e422a88dc7bf06124466128827c9957410465590a7925233ec52e90a6a0830f3c579900715c532ae1918cab208200a4013806118ce445e4968d03027d41066558a2b127a399c32a83cf1eca0fbc1f886090646410401d800700722adc4198a0914223444681903f220e050445983a90d72246c427876d053d41063049115125e284c4958cd3145624f41e78e670caa18ec7b283ef07e220cc5c19117109e22b45df904122131e9c5d650419456213c3d7893d07de0fc4304832317ea2f746a590410e1a1e0c14a91090751445e1f783f106460f3c33c868917ba2fd415f83a902b6363a88aca2b127a399c32a8f6507de0fc419183cf1db240fc883821f17ea22cc1d48bdd12361a2414f88ad109d442e1f783f1221532ae1918685222e44546558a72a22f00fc01d8f13156d44567338655079e3d94304910ea2273b6481f9111843e2fa2887c685127a0fbc1f8832322023e345fa903f057e24941d48d1502ca44362cd80c50bc5442e4198a091a2240fc5fa8bdd0d123e32884cbf51166224c480891f17ba278c4748d4b0f76059418487ab001208a41288276a20f0c8c81f8359112602fc882c8e902c93e3651589b711de3e345ee5103989641ca880ca2b136e23a447188b111da1a247c6c53103b61b1214bc60906462ad41e78297174a29ec55f8afb166619447338a1f143228844c68d5318de26ec87d83810b1e37ec6f78c0512a610fc0798f8d074a0e8c102888911ce059434381ab0d813e367c690fd837a06bc3604f8d9bde03cc6fd843f180a163c19190fd05c60ea40b288e711c6234c44488ed02361bfc0ed85e51f1a1b1a87ec3f5129a23d404981db1e1543ee32890f39cce43a650f892921a329745d8429786462ad41e790d121de297c56f8297011a163c34c90fd10a50a5e8798b2515c22b7c52f860906460f3c87d82d921d20e04585858f220221445158a2912a632f449d86f71cce0e941d186590cb61dc414a829711262e745f788e90f0605943c380bb0a9e280419c8f03003144063de87cb173e3f945cd50e995be297c19183cf220243a4428510186460f3c17283a3127a43fe4948a5d173143ee5928adf14be182419183cf0b1e43ec87eca2b1452254c65e893b1cce0e8c32c865b0ee2081415f88b312360a7a87dcaa314be2b7c1e7885119ea22c404988b711d2246c3bb8e670cb2196c6de87a717311dde1918a1f143224a44a98c6f074a0e8c1028777053e0194112816521f303ac1ae50f786460f3c87a8cf521d328ac5148929197a24ec811903f1cce0e9432c90e911c636f287ac323079e22c445b88e921ea399c32c865b1b7a31c681f82bf18e2249287ac323143e28644948c6f21d20e92879cb25079e2e841c190f1a00e2e62877c6511cce43b650c8c871a7543ae079835ca1b7182486d50e98646408c1ac80eb02c9436e3288e67143e24a44c68323079e328486d8383156e2bcc5ee88e5180a059407990e586ba16e4871c21f200930162ca8c04a1b719447338a1f131a328451089bb1432321c67d892906460f3c4198ed9204640fc1ac8ab715e6087c07590c8a1a32ad41f883ef21a2436c59290e307024392873cc2511f143962c78b0b1732439432c865b15be297c55187a70f3636f45cf88b7161620fc41e85fd0e962d9c5cd849121b9439611483231cce287c4e4898d12a642dc37c8b6721362e6a645c6f91915438e5928adf14be2a8c5cc8a5d124a24bc68a8c871446399c32c865b0f4e36f445b858f19db1a5c67650e18a7a177a86ec6971ac2352a86dc3ef07e20f3c3288e67143e2864510898d1252354c64389bb21b643745458a47158e20b419190a3116e2f74498838d01e236ac1ae900504462c9a86eca8b148e2b1c1f783f106463b64811835901d6321c86e82230456432286fc7a517d1436e86d83810ca2399c50f898d079e328450c8c87144226ec8518a1f1aa624a44c6832321ba08a41ae80eb0d0a163c2f18fef0076400286ec6850b1e178c35f85df124600ec7c650db8ca2399c51089bb1432321c50f8d53125226341f783f106460f3c6338ed9204640fc1ac821f01d61a142c785e31fde00ec86450d1a1a22c9459790d98ca2435e7428e66a1a30fbc1f8860921a22a8c52f8adf17420e0c41990d587060c8c1e78a09140e32f4688893b1cce41cc76c902306b2146c10f80eb0b6236f445788891246238c489870702ca434e14f83a8a1a30fbc1f883ed071e19447338a191442321c4dd90cb07060e0455b8af3219f1a14866c6c1109e1afc0ea8533085e10cc45b82d311da0fac0c081daa19719447338a21137628646438a1f19f624a44c683ef07e20c8c1e78ed9204640fc6338359043e03ac4198ab715e6432623490a38d12428a234c8b708d22f7255acab51691431e23884baa18b1be462150c3916e2f7483a90c3200a3672861c0ef01d211a66de8469110942be4bc8bdc910f41dc49187210652221a83bc6ff0dfa22127f5c68521292ad655a8ba297db37bc28b85ba956b2fb455a8b31179e41dc58b90bb1fd540162c9859511093fae078832307023fac5e590af06b224b46818925190e) (ReplayFast.packedGroup 6 0x295c3048323228e452c8a48853145645364948a5d16f5452e7b28bd91ebd4526344868b06460f3c8a48a1f143224a46378c8706b20e941d1885101ce33628a4c6890d160c8c1e78e670caa31c45fa88b317ba278c8a48851145628a4494893b220e0e928a4c323079e1f1c17287bd07461eac49e892914b931c61918c70a28f2b5c52b8323079e1a1469d8a2b145224a46a98cbd207e0d647338f65226a1954807d00f01ed450656b8a570c122e0c1c18833227b0c8c1e78a09140e32f4688893b190e399c7b283a510a61954345910684eb0a5c3048ab507e20fbc13a8b2122822cbc41e883f202217c457f8b1f0d0a451c89e86571eca07648a2ca2113761b0289eca8b158e45145ee8685148e452451089bb227a410e32a9042a28b1a14248855d228a213c515896f1aa612f409985e6a28f1a145458ac706460f3c8a388b101262f7447488ff1236452c7af89291d75452e19183cf2292287c50c892918de3b641ac80e702ca0ea40fb82bd045e1e4414f5149948e2b1c73386552279451e34284910aba45144278a2b125225bc6a98359097a04ac2f351458f761f248a1cb2d0e962ca28a0c609098a0e141f783f1227f3a143428a8b148e2b1c19183cf1cce3d9432a913f109e28ac51789291aa626ec78588c917ea0b1c89c4f0b91a223bc5ee81db1e1544fe7b286851516291c5638f8d227b2fd43d38b269f1b23447c68bdd1aa644ee29e91258bce177c064811a898b2a2c5238ac707de0fc419183cf098a20cc5048a07197a344449d8c871cce3d9476c83590caa0b1c073868517ea224c6de88b3109e2f74474891313c622b43dd81650f560ea4111829e898b2a2c5238ac7079e20cc5048a07142232f46888c871376399c7b28ed90caa0b1c8994275852e2ad413a9125098a0e04884d10f07de0fc41f68323079e0e3c41f85f50be22b0c5218b050d0a442450f8a19144224a46a98c871376433432a86572266447411288c922730d7489bd13501ed44263428a4315860fbc1f88323079e399c7b28655226e2fd47c689291aa64424695911ca21322cc4f18bf517ba1a1445687bb22121eaa89bc7a71619131613a83810d0a2b5c52b910f07de0fc41f68323079e0e3c2628a1f143228844948d53190e26ec42790cd0caa195c899822506ba44d407b88c7119e22dc08d853d0bcd44d605e859b0bc544ce5fa912317b913163428ad714ae443c1f783f11cce3d9432a913117ea23444778f8d17ba076c6a984c5145e26ec785c6c51e1614bc2cd811b0bcd131656b8a57109e22b426251318f4e2dea897c31b103544b63df8bb6a257213c6a587af176e1d3438691299026449e3a0878305de0c6c13182b4a24b2ad41c7829704ea0e0c1c0868515e62adc1f783f107da0c8c1e78d171252354c88c8a191442321c4dd90cd0caa195c88d511987060e0468b8d5312521a141f783f106460f3c7338f650caa446c4d98c872232213a88fc22506b944764778bdd03b61574362511b87060e045798ab714e6446c11487a706ba2fd444988ef17ba23340ed80f70b363c2a88dc383175944661e78e670caa3d9468b8d5312521a145798ab714e60fbc1f88323175a442611487a706ba2fd44498bdd119a14f407b80bd0bcd345e3428af3156e29cc1f783f1143e3aec7c68e670caa44245fa427599560fb413a80ad015602bc56b901115861a147f789b711b6242c0a08f2704f909d61f6860904ea236c4858d17026a00ec01c803d02820754219830304f904d61e7832312520d647af8ed9043e40fc633890b07de0fc488c8a19144231bc64389bb223a213c09a91071b7a0ea4489911f116d04d642783ef07e20c8c1e7865521461b0435f809317ba04d47df89051242446c845511d87de0fc419183cf0d12447288cc3cf064624a41ac80e71ebe297481f8ed918ce0fbc1f88e670caa441c6de88b3222622dc4f1868922320ea44a08a31109e22b43dd87aaa23324a46338f5f0caa36f4489821f220216644a94d1792520f3c19183590c12345c51089bb221e446432b818b0d0a1b0288ccd17144226ec50c8c8718de24a481f832318ce0fbc1f8911922471a2485185310caa3fdc3625119879e24a476c821f06460d6481f8c67121622c404988bb17ba233447989051242229c5fa908b01ee076c32a80c30d8e254c7df85630e020c2402791189a2f0f3c4948ed9043e0c8c1ac903f18ce0fbc1f88e671eca19548838dbd17ea224c48988ef119a076c07b8005018622dc4a9868922020ea449f8941137628c468b51018ee20a7a13ac609127a26dc50f8a2b1cce44844958925125a334c68a8d03220209d401f803b0072050435c85e684eb210c3428274908700a40138061027d09d64278d151cce19547b283ef07e2182445687270a6214f43dd86c507de0fc41e78275044a0b142f3812f04fd09d61918dbd116622bc471892113c60c243d582290bce177c08b812f0b32059413a888903fa0ea2262c4c516fd1c9e1f783f111622f744748726898b1ebc2958d4b0f762df45c0870d0e961cfc4088781108614742628584a2034404887ca9b20222a1a880c609224224ac6698925143e399c32a83cf1eca28ac49e83ef07e244043428f8d109e443c393901114851c9e7338655079e3d941f783f106462fd44568225057e1e9c16283a902ca0334004800b1246))))) (q (q (q (ReplayFast.packedGroup 6 0x1b040988fcc98832c94591867f15162b1c1c290cc980319fc2c88dab21991dd609a81ab156a0e0c1c0877518822e245d08b0b20223f1c5bc88530c8e3002620d14d17263d5c7e3850921a130066208e668eeb04d41c0838303560c8c55a83f107de1dd45518a5f15be2e245d08b0b20223f1c5bc86470b22399c50f8a1912a6254464386110c26213c29c816117ba41dc5cc4775826a0e040d58ab50eea30042d691089eaf40445844c01826a0e0c1c08ab503561a141f783f107da0e3c7e18ab715e6399c50c8a21190e26ec866477587de0fc41f6838f0a12399c50f8a191442254464389bb180219fc427877515ae2a6c86647758cfe26341f883230b22254c30886130a721dd4224815d12fb16dc36086bf0a2225f2600ca9f15b63f1c86645098ca23d5a14bc3ef07e20c8c5c18b931f862adc57985910cfe399c50f8a191442254c4a88c8713761844309884f0a721dd4224815d112a22c44bf88f309d6076c28486c2826b06ac1918ab5079e04d45928ac7148e2a2c59186410cfe453473383f107de287c50c8a211252354c67d8951190e26ec76c8359109e20cc59782971642404457f86c102523f3214bc59101d6254c30881fb052d04d60d58ab5026a300277aca09140e24ec64383a50c16214a600cb89219243c45bc8fc70b2e2e643cd8a5d173e249477a8c00a1e3191c87f8e66a1930f3c8788ba09dbf24ec8ac413583562ad409a90c921da45342d6914e826b43241f883ef22de20b409a892b125e25c45118e671eca146c3208a5b153e2b6c8088b09107e3b7c025892717ea459a09ad0c922de0fbc1f88323079e319c76c903f06b2087c09a86410cfe399c50f8a191442354c4a88c871376443c8a580e70cfe3fbc3609171025245d601f85e6a21f399c51089bb1432321c2d6910f1fb33fbc85186c1116e062c7ec4135953e2b6c8909011026a2c228b7c3ef07e20fb419183cf071e312c3208e67143e2864510892919f6254464389bb18ce3b6481f8359043e20cc55b8af322de45ce8a580e722e319fc85186bf17ba2fd444285090b3a18428b7caf3156e19fc8664c4b972636bc56d8a9f14b6312c73e9114a1930c8c1e790c9229a296c54f8adb16ee19447338a1918de321c1d1885110a633d4172868b21e94536320867f21a3399c6208852a19343245bb86411cce453450f50c986460f3c3288e67143e2864510892912a2321c4dd8c671db2408c81f8359043e03ac864867f0b22213c30889530a721dd422490d122d713ac4bf806b14fe003a868c5090d7d432607586511cce28844dd8a19190e287c4c683ef07e22a7c56d90c8a113432c5bb8b830973190487442978a7211245ef41ab852e06ac5998b8709721af61c1838122d62f3225cc29703562e1c2d08b3315f629ec5d2860906462ad41e784b9211a458c5e690d112562494496892f182e25c46378d0314460e941d18e67057e195444988e922da404458c86bd0be22dd40258141027e075c844516d836603140b2516ba0222c62874cdaf1ccd12e614b81ab16662e9455a90e9170e2ccc2d09163179a18241e78e671eca195425c892b125a305c66989711a0645ac3d38bb0a2d72e1c57d8abf14f62fd48088b190d7a17c45ba804b0ee6459c173916985ba09f28b3cbdd1fe7157424884bc8ee706e40d781408d7b18ec2e785cb0ee603942308b7500961af23b9c5cb08c23fcc5d88e0b177512e631d8afb157e29ec1918ed9207e0d6410f88b301ca246c2e785d30bea17c42308b1916ea039c02591130b3212343b99165075224f44b78d5309721adc2ef5165836a441a3b9c2e3053e44043b988c312a9458e1e790071761456605f80c307522674171910083570a5c3048ab503564564592516183120e928accb7922b20e0c1c08ba122bf4044585515996f22b7c52f9159174220fc80885f116162d9c025915d21ff43fc50f515d8646399c28d892722b6063c0c98f5f1a4a050a8adc65d112626b2493c225207e0b14493827ea2b336bc1e78adf14be0c8c7338275228f064c8a1cc4b06b109d628d865d135e440c03541ab852e18241918ab5079e09d48a38b21158e291c3428853145628a45178d5319f632f449d89bb1cce3d941d283a30caa0afc44988e9105e2cbc41e883f0be22c7c8868165036606ac2f386c5092a15a48a15151803226fa859c3231412281c688893b190e3b641d18851058e42ca8a3c323079e451c8a8838307021a144298a2b145228bc4948d53127626ec1d283a3197a182419183cf1cce3d9432a82bf22aa443c41f91578bea3fbc5218442a2ab18245398ab715e6110a8a9c01913fd454630490ed229f423419183cf1cce1954638868510a628ac5148a2f11b624a449d89bb18ce3b641ac83a50746087c05f8fef17ea22bc459914ea11b0c8c1e7908ca29f441c4c288cb1236453a820d0ed0c120c8c1e78e670caa31c4820868510a628ac5148a2f11b624a449d89bb18ce3b641ac83a507462fd46de8893043e02fc8838985122623348a7c08d011e06cc0d580f7053e1e343628141009615b28a4c833156d451e3048323079e295c56b8a9b228e0e043428d3b145628a44948d53197a24ec7338f65074a195489884439b7a224c45788e3119a443407b816506ba06cc10f85e70bc6110c444508d9eca287c50c892918de42328a3ca9b15ae) (ReplayFast.packedGroup 6 0x4154598897d170a214c834905b1726194c32788ea94632ad43428b3114622e14329864f11d62f2a7e4c7af1f9123ae078838110a60fbc1f8884f064636a40d58a091422323c68889bb18d20d6c7f78229043e3f3c459808b1a961f1483688ea946328c45c24f5d879a3d72884c1db1f7e1b12518c65314622f2a881c84f0f6a214c1f88925125a345449189bb0bbe1b142228569073d28c642983ef07e20e0c0d5901b1412284468889bb18d23fbc51850f3a0ea2f72866d0fb0a362fd2861c4bd15a5413614f83aa956b2ad48268b31170a416e42983ef07e2416c5e550a9843e0d6a82dc38101e2430c6d48fcf142226ec851504d8c120c8c3458689209a2b1c5238a8b165e2c841c28da901e228246478d110b7e408c1ac835b0796416c42890a9164d416e344905b21f541368268b84a1630a7c0fe827a9b8f0c8c1e68dc6a09b0e0430480f1218641345e580f107021a2434583231b523f3c50480891a2242c41ad50c3816202b405586c70286236c4db504d87de1a243458bcb1f9f03c41c083231b5206ac5048a11191e34446818c6906b6087c861803b007204fa55acb310d0a25f65c28ab515e625f47f74ab5956a2f2a7e4c2950f052ad642983ef07e20e0c0d581bf203628245088d11137631a4518cabb1f9125f6690901a8eeb33ec1c5d01b179506fe1c18833184e408a0d5c383220504c655a813116962c6c59e838b167206fc59d86410eea06ac5158a29145e38944dd90f283572cf459d867f0c822b2c5478a4b10a6213c41e83f107de2cfc2cb852d109206ac1e9904c8eeb2c6c5a38d35168e2cf459d867f0c820e3c42983f107de1dd450f8a2119f626ec703885307da2b2c54790cd16791dd659e8b3b0cfe214c1f783f1168e19045658a8f1496212416483d30eea0e1c4188d211ead1dd65a38acb151e292c3ba8b3c837f04c455a8b4b07162ce459e8b1b12fa3f3c5158a29145a28bc51888db12de354c71289f5137643cc32a86570d0a06fa87fc3d1057e0e8a0dfcb3915962a3c5259011160220f441f85f1166e012c7f98fb717ea22bc46590fb21fe2f7408c81d7037e04ec88680f8a1ff43fc5a285691ff31ef47fc50ff8e962cfc5a084950f9634e287dc3f107de2f72879ccbd1596292c42483d107a61a1487986c10d7e075c28a8bf515962a3c41e883f0be22cdc714855d168a2f743a58b3f16821be424a82490e5d43ce8088b009f9f04c455a8b4b12fa2cf47e786550cae1a14429883d07e20fbc8268b3ea19f14c429e84bca09b2b2c5478a4b0f4e1e6c8264fcf87162ce45658a8f14962cf47e78b01219e28844dd868510a60fc41f7883f167e17c485186c10d7e2cdc5ee81d90ac643c63d38bf4a19f2b2c5478a4b10920f441e990cf10a620f41f883ef03562a64826cbf5168a2f743a58d4b16813f3e1c59011167125f6098897d1f1b28ac67d8c01905e2d1a4bec131168e2ad41c78b4b07162ce45658a8f14962cf458d897d070e20cc5048a07142233ec65e8d1513761a144298ebb07e20fbc7ab863b0caa30045a5884f0f5e214c1f68b3d0a5634646a5853d0f8a1eec0ea8b4116862d143868f8d0f060b3c1f5819b1b1e1ac405081d11e2e0ad27c6c70d08620c5418d85e7022a3c5c15a87829eaf214c1f783f110921afc85183d10a2a240a620cacb151e292c1f78c0198022f724becb471d0a2b2c5478a4b167a25f432a86570d0a214c42783f107de3e34600cfb717e925f65a38acb151e292c59e884907a20f4c342885307e20fbc3bace2d180114b650f8a1912a2184c3088161073a14e47e7895287172cf43288b1b071628ac5148a2f1392263465e89bb1092433c1e483d107a625f21c5c38b167a1dd451089bb21e20fc41f7852c8eeb2cf48268b47188243c21c5d04d0eea2cf45a386511596292c7ab8d3b145232f442483d107a60e2c0d58bf512653d5e328838f07da0fc41f78c411432288464389bb1ead41363ba8b3d16360e1c8268d3521e334ec59e50ed8a3a1612826ce8507de0fc43288acb151e292c42483d107a635c44db8a2b18011dd659e8775168e41348768b3d16361dd45a3904d0ca221241e483d107a6433c4298a2b145e27244c689bb12fb292c56586510d7e14545fa89850d820754547842f07fe1004868852b167e2a644be856ca1a32b3400b801b003227aa867c68516794136328838f07da0fc41f78c411432288464389bb1eae14b63428fb70ca21b040ec8a8f1596428c2964fb78f4e2cfa296cbdd149614b27abcacb151e433a620c3ef07e20fb43288acb151e292c1c7884907920f441e9842f085a07540d58bf517ba1a2436089b3190e213c6a587af0f8a1eec5a08b43168a1d2c38691268eeb2cf432888331412281c5088cbd190e26ec42490a307a20f4c3ba8d3a9803428c45b913311da1454826497da16e11c43d282211ba216da3bacacb151e292c1f883ef17ba14b65fa81ab8f4a2cfa098cab5035604c429646bd89c21842296cb330a5a2e1c35e8b331f6e43ca296cfb71cce28844dd8a1912a2287c4c68b97157e29ec5d2832321f616441c089531f8e1844309815d02c2057c22486c10d7e076c29688ed12fa1c24440413183560e3c55a81350eea2c945638a8b1646190433f914d1cce0fb41f883ef143e2864510898d1aa6321c4dd8c0116423104597901115fe)) (q (ReplayFast.packedGroup 6 0x28bc494896f1aa626ec6e3903f1a5e2dcc0258569230a416425e858d0b4a168c21c8a03092a3fcc2f181f3022e4032697c3230be224a443c8bc7143a38f45dc8baf0b1a34ba330c38110f22f1c33f8a7715ee2aec2d68853109e37cc1f883ef0f5e1eec3da8bc1112a43ec5dc870d12c228745b9804b0ad2421c846892b19a625c425e86611ecd42361c08dc7207e2fd2843d045136e25bc82c846f175d3a862cb8d2f8df2254a4adc6c5208a075c4814661891608a469744b9852e04c425c8d3b145628a451789c91c4a26ec43c8bc7127629dc57b86090b5a0c8c34290872176256c5b98e290cc20f348b0495b94ee2aec2d684ad143a2ee45d786f91d421e7469e899d0e4210e4123847512b6166c4404e3d8702423431d8e3d16e61a147144e3d943a2ee471e8baea11b0e0468bd17f0b9d1e3e7cf863689730a5c09883f107de12e45158a2f139224a44dd878f10f22f1c34290bb07022c5c2fa85a10646345c1e6835d01ca064c0c585d10d8611842b48b73143a2ee4820cc79175d345e8438381162e17d453b8af71a2e4102843c79f175d41061c08a7715ee2aec84188ef17ea3f3e3ce8bae9a2f168430485ad0c7619842e780e519570c8c1e5911e8f1f04c414b84b9145e26ec51689f5145224ec515892910f22f1c3428af7157640fc1918c6707de0fc41f686090b5a32ac68b8fcf0f1e0f3485d8ed88f1f40fc1918c671f7e420c40086c311de0c0c0ea8bf508561e3c1e483591db2087c8454fcfa07e0c8c6338cd90cc1345e57b8abb07de0fc43dd87b521f622dc5dc88ed143a2dcc89d8fce99572bdc55d903f0646319c1f783f10b5a371c7df86610d7d12e634284b89897113426184828973213c3d785a110f22f1c6f987b5210e2f021cfd17b0c5d0a5e1cf84b9165e2e84625838119562e0c68b8b93052e453268bcba10ca2399c51089bb1432321c6378a1f125226341e783231a2e214c42883a5074633d434582e521b5345e5798ab714e62e8419183f107de1a147ec90a306ba16e487190fa995712e4597839f18960e045d083cf0d0a32ac7e18e67143e28645108929190e345a655c4b9165e0e7c6258ba107021a142d683cf064632ac5158a291252354c65e893b1cce3d9432a904121fe45541d2504189720e7c5978c4b195628a465e8ba10b5a4462655c4b9165e0e7c6258ba107021a141e78cab1cce287c51089291a2f26ec42983ef07e22adc1918fd923120d72655c4b9073e2cbc62583811742195c32a868510a60fbc1f885ad079e0c8c88c8d17144224a46a989bb2235312e5d08b2f189632ac8778b8298972bcc55b8a7317422cbc1e7832320822e4c7e1867f229a399c1f883ef143e2864510892912a2321c4dd8c4706b240fc10f91731fb1131644290fa89730e7c25c8b250706432225cc39f09720e0c26290d91641131625c839f1a6a0e0c342838510a60fbc1f885ad227d12e662b839f1896131425c8b22898b2a2c5238ac70c1213144298cf50d1620cc84683cf141232f473386552165312e1cf90cb189632ac8a6914116ed432e32890e8a11332fc7334caba112432c6554c4b873e463c33f9041189620cc52d8adb227941062d68cab211a16b46559040a31f16b44298cab0972312a8c6c65301e637ba8c5c6f9175946261148baca0bf16a419d882a8a83190c82f44e397ea36f45ee88810f76138c2a051878f162efa7fac6c10d7e06b40ed85671fe946161c085ad145e26ec515896f1252012c2b4904520b21afc45784610c76257c2e98f6701ca3aa21cfc39f145633ec1c58b30a307172c2308e0b175944ee2b48e29031e1b12330c51b0cc1442e5159103870639f21cfc39f1745421619c90698e2a20aa82fc15d0c254096309850d0c310e7e1cf8bca91d7214c1f883ef109e1eec45888f303b6165c87d8979119237cc19188eb220601a41e5822506ba03dc0058161226a13ac4cb89810c3123ae2cb83f107de22c447990fb22122fd44db89b50c7e354c4c086130bc60584800439f8d0a23ac2d68abb15ee29dc598839f22160e0c57b8abb10a60fbc1f8884f106606ac5048a071422344468a89bb20b642140ed88ed119e44ec45b439f96620e0c53b8af715761a1447585ad1b5206ac5048a0f142234444b889bb1b8e40945ca839f109e214c025904520d1409659883831b5228246888dc70356342453b8af71576214c1f783f1109e417c1c18d111b8e29dc53c8af715761ebc1f890250b421c34415833b06723b445425181809612ea82fcbb920be2eba812cbc1175e1f14812517f81ca45f685d835aa2f7073431b50839f7e420a71ec2290df238f2885c38310a60fbc1f8901b1412284467d8d111376416c885863f0d82428c73851798d8a144c36051778096433a8b7c2650e91459e01c803d04f608a45535159822a04fa893c117110a16644ce910f888a177a7edc25f06ed0e7e6d48a1113763fbc5038d1514122604688885307e2213c1918597133a177c7ed86fd0e4a0e7a836c19901a60432834d0cf2041416e42983ef07e20c8c1e68cd91fb20d627e7cbf503b6158c3624f5d81ee0d6a66cc3231eb923ae4758ba2956b42f4004870a94631bfc37e851b17d125f61918359074a0e8c07581b719b10e661f783f1191e43ec800846911762fd400683990b1e17944ce85b70e0a11b424d48eb9462) (ReplayFast.packedGroup 6 0x38a455588eb152d29e656b865114f1416e1e7832312520d64506905b109e0fbc1f88fd921e3195432890210f762e02877c3ef07e2399c7b286550ca2295c56b8a9b17021e8c81088930f7623cc4278a2f13764422874c3ef07e20f3c1918381229643a450f8a19144224a46378951190e26ec5068c4706b240fc427821f01e2039c56b8a9b170237cc3dd90fb2042422c3259170a1d30c8c1c0914b07de0f3c73386550ca2190452b8ad715362e043c687a3204222cc3dd891b109e28ac5148929127642ce62391652165421e2d08fc69ceb1f242498e751a9540e62cc85de84e31a141384fbf8f424232554c79b16192836014802b06b914b6057880088871e8c810427180c609c42968443145232f45544661892a179a221c06304e2110c01f803b153e19047338597143e354c2f444438a5a213c3da87bb10a60fbc1f88df3052e018c138813108860f3c5068a1f143228844948c6f1376198453c90fb122a1b040c18e7094f302c405686c28cc3283451089bb07de0fc43208adb210e22c45b288f30cc128367338f650caa19043d18a5b15b64082296c131052e018c1388879156629bc5778b910c82453473383f107de2864643884f0b2e14b45d5444390f20f3c19183812296110c5068a2b145224a46a98cbd06b2319c73380e70caa190454f8adb222616648878952941b1e6c429884f1be61eec55383ef07e20c8c1c0914b141a236c4948843207e3efc53c86411e43399c55ace430d7d29e656d8ab4941b287c53c84638c82399a221c3230702452c1e78ab314de2bbc5c88641229a399c1f883ef143e2864510892912a2321c4dd8359188e40fc073821f22e109c614b813110f2018c1e785a108c640e45158a29145a28bc4948d531c4a32f449d89f51376399c31d90e90f362a9c1e787a30f1a399c32a863b1eca168430485ad064628348a783a50746455c2e780e506ba00ac1358271043e110c3da872d10021c0c05888af221a2222221c5a10c76173c072835d043e00ac30485ad1e16200405884429e170a543d787bd053e246c4598aeb1e422b9a506c7a30f1a399c31d86551eca0fbc1f885a1079e0c8c78585cf01ca0d641ae802b04e23efc40087af0f761ed45064fbf81623efa785c5f51fde3c2c5218bf4a1d30c8c58985f50b9e03941ae8229175540e643c884f207200fc01d8039150e2acc3da8aab11d62a5c2b484bd0bce438e68a896a83070194191818b03060d74859c3a9043e0a7a81cc8792072214c6f9884f0f761ed48598d5312521ebc1f783f1141a17d441c8ac316222c3c458870d11aa1cfc2459124941b421c8648a0d0cae3d9451089bb21b738a485d50c98f362b8a506d087079e0c8c87d88c9141942ee3cd8b68941b16b450682292271283642085a10ec62ea43868a0ca167213c3dd885307de0fc44db8a1f1eca1fec7f78e710d89421e50e90758f362e9a81ccb130bea214c1f783f10b420f3c191903915722dbc83a89c91252354c5d5822906ba03940aa85d1022a11842f1881d0e4141d65778a6f136e3aec88e904317ea1e9c5d5503995de29bc42983ef07e216b419184ad11d62ed45d58d4b04521be487d88b712ba403450f89c912a61c842cc87a508e940367338f650caa3a863d38dbc88c7182414b813110f216b403183cf06460e048a58463145628a45178929197a24ec4dd8c4718ce0d6481f8e67229e087c073865507e20fbc7f791071b7a0ea44899101053e26743c68ab30b32444a231c297026221e403184630e4f2acc25cc79b154d118e14b8063026221e4304884f08c61eec6f983810f363a844294463909e214c191838122960f3c5378aef09722dbc0258727125225bc6238359219e087c07390fb110a42342318563097d3a8653c88db1252210c5718ab58702311c10f903f079e0c8c1ac83ef07e2452c87d8fbf211a422c32a9039127d29e61f783f106460e048a589b7143e3fbc73388b7224219543d1892d1b7a340c4214727927a287c88a892b124a334c4b890cf0e4d12e650e8927156612e2493c79b0f6a2e9a25cca6f15de2ed45d58d4b21f61e94878406396620a5c0988063170a21e45e384b90d0a28bc4dd8a2d13ea28a45158d5314ee2bdc55d8927162e29e47508b730ad238a483288010d8a194c182830717ea2ad488e4ea1864623ac5dc8baf1c7b1be42c7899c9a5f1be45d74a7995ee2aec3d787bb0f7a1ecc3da8bc117721c3453c8b730ad238a436286531ce22ad60d6909494f31d4439f848b142f163c2ef4927945624a4191838101e245f225cc68510f22f1c53b8af715760c8c429884f1be60fb41f883ef0f5e1eec3da8bc117ba22c45dc870d11e6249c5b984b90b1e19844db898d1aa6254c84a85df2002111455a492795f229e43a8873f0e82127c250826304ca280c848833b02460de2475c5fd142d19862b486c52276076a25cc56900960e0442787bb21f612e4494896f211a11b482c44b9936e38a4493907480c712e45ca867f052e04c443c8bc70cc22c5c2fa88eb145628bc6a989bb1a5e2ae45b985690b2e178c362811500c534be4758a2b052e12e41918b95143a2ee47508bae91d70a5c25c8131172a198443c8bc70cfe29dc57b8abb0b5a213c3da8bb9143a165c5b988eb0a8244ec4a889b28cc321e45e3867f14ee2bdc55d85ad06460e043308a2b1452))) (q (q (ReplayFast.packedGroup 6 0x2c5c5c2897316e5464643d883e92e70e04078847112e5463e64a85baa30b21ec8bec5f7107d08061008b30a2f7305c47c452d816214b28b9c3ef22e31ef44285165a172458e1148ae2a2c307bc217515588da12da364d155016a02e436486f4a2ab02d405c86f2a27300fc01d85e4a217144481050eb84fe433613d82db061142c60358986a09b1864308816102ba19145f4477586460f3487543999412406a1c5d10b109d0806098877515722f2c5e3838b16e628245078a07142234444fa89711a2a321c6818201209a2c5c0f786790706344481f8bc716e629dc57b8abb0d321a5c3478b95073221443d987bd17822f748588b850b1e408c5fa846d0a36324a858c5ef0b42199431786ed09fe13e42c343998d1e2e5458b81ef0cf2344453b8af715760c8c1f6884d07322e142f7866502b21bb40728559219a0d62826c38314ee2bdc55d86b50acb371c025903f0d321a5c82688510f7a22c45ee88f3211a07742b28ec99d920502826d0210aca146482c4201871628446818a07190e3454507897119a628245b98bc7179629dc57b8abb0d6a214c4278df307e20fbc3d787b50f7622c45ee88f304022ee457b83ef15760fc445888d517821c3489288e589161d9c39f42019a220e0c191804b1b8e42340ee8565028212f489385db043e2674100827a8eeb04c447287749f9f401c5d548e597962f1c1c58a09141e281c6478d111276334c68a8c871f9e33d442887b30f7a44e4839838314ee2bdc55d8679095a0c8c34c868f11762f745ca88a7122a013c4728b850cca363c5d7815b045242c41d54bed83fa0a7a472cbdd122a239483983830646163c811897d12462fd45f6832306a603ac13d81650402413289cca7715ee2aec34c913917b93f3e4fa8fcf162e17e40f7884d07da3444839838314ee2bdc55d86790d1e2e541cc8b850cca1bb45d78559200e433640083c9060610aa1ccc6971a22323c1919023219a30141cc4fcf9a220e0c6e3907314ee2bdc55d86971f9e40823bad1550eea214a8aad1550eeb1dd45155155909e0fbc1f883ed095a2aec57b8bcb178e0e0c3da87bb106243ec45d8a09141e229c1aa8cd322aa2c5c02781ef207a0c0c21583c922af401c5d751559a2229dc57b91399f9e4232098c131058221e489c514f892a4536395881d0bbd452e3d191450f4236f28a2c657227b0f4c4244fdb86723f6a89cd10122722a5654a8b44a02f26dc75d90431b7939266a9898d1c9242527dbca2b145e26346a989bb1bde405c84a42c1a27244045a58b3d026221fc34282c09f1b0b7c174827c988322dc45d891d06aa300481e42c185823e3442942c1967a1a141604c01858a0c22160c3ef07e22d1c5658a8f14962cf458d82c1105e281c5088cfb190e26ec75d90431f6e20bc50889bb19f63aec5038c872086213c507897107e245dc62042c1963630045038c87109e0fbc1f88b4715962a3c5258b3d05820e1c4178a09142233ec65e89bb1d763d5c32a8fb79f6e44ca160cb3707de0fc43fc8b4715962a3c59e8831141e281c6698d15227a45143e488b71176228c48e88d3009e452c13e827b05820c228a5c729224945165808b3707de0fc43fc8acb151e292c5a09145116e22ec451891d06aa013c81e830900ca01a48a051458e9a1ebc5668a4d0a561f145a1870d0e823e9c1318265093e2a14848833b1e0544f64188a111376282465e8cfb15962a3c5258ebb1eae195489e87c91f6e408289eca4b159620c450889bb151e33ec75d8a09197a3d5c32a8a071a2a283c66987af07de1fe45a0874d228234643e2853d227a2d0c3868741048a179c097827b05822fca8a0c3ef07e22254810913f93de1e643e6513d8f5e34643e2853d16861c343a082450bce04bc13e5139a2022d2289bc705048e1cb2891c44f2243147c241511f8c66442683685d2a20304c40319109220144765e4911b8f362ec2721ce430d8544265999109179a2ec43cd887917911c1e38387aaa2334514733511593761b0a887c48d0bbd44261c19162a203018c5e750e3a1c612da7f6c48d20710a5e89a8fec80c704c414b887900c543e60c18b9ea1e3081488050ef845243e483b50e986460f3c6cc86590cb6408465580eb20024252859c8b312360f3c19190b2a10724944978c871446213c73387bb0887196432d8442a0df146c8ad406380c6416e5cf8ba303071e6c5cc406383060a5c098887900c63f6659682718f362c9a0c1c063052e04c4138818310f21a147ec47778646286463783a305ca0e9450f8929141a024c4588bdd123623a43bb8595200a059410f90ea9fb3214c5148cbd1cce19445ff4bd997b2399a6ccc3811b31060e43c8685030529e65ec8358830743a482d90ef1432321c4278a21137644248778a21137629e450c8c87109e287c6a9892907de0fc40c1806519563f643288b810f7643ec4649136830743bc51089bb14f22864643884f06460f3c50f8929141a31bc4b7898d21e2060c841806701e60d74139821f0452443c83790a321f541be4c6895d200a254c83785bca21f433c2dc900521f5420e19183cf125228341f783f1224639c43604183909e0c8c50683ef07e22e046f987bb21f622c448a88f32106060c3fd86c2a1e3195c878505ba1de28844dd8a791432321c4278a1f125240fc82d910995362a1c55986510f6a) (ReplayFast.packedGroup 6 0x33d40db82e517b91ff619184e1125242641ac80eb2225138649e8a2b09c11c9643d90108e172bbc5378ab30abe0f3c19186b507e20fbc8c885fb0bda17dc5898b8116de36640788697232e24b445b8a1f1a0623b47338d850cb607722afc3cf064646442fd85ed0bee1c94305855f10a628ac51489291aa632f449d8a0d1cce1e8c1d183a50f421e340c4889311d21c2c1c08b070c8e4002385c323079e28340c488b3123622bc6238359043e02fc14f808d0112441c44486470c1a443c5b1455f86460f3c305855f07022a1c5218b071f7e2c122afc323079e182c41686b50f36009c2af8a1f143224a46438b7b1b322a1c385460b815a2b0c56b8d2515a5157e1e7878d0f421e8c733879b0c161ff42af40278052009c3ff8c67222e290a3fece670c8e0f3c3c687a30c161e841f888930ffa23cc01d8039150e077484a814111c2267a2afcb071536295c5b188af2042012c4af87bb0abe213c6468f668e4b0f3c1918ab314de2bbc5898b8116de0e046cc858f232e012c4958925124628ac6698d1510a6213c2ef83f107de1c9429e8c408ffb0f3c73387a30f1a182c3d083ef127e420c3dd90b320f6213a305c3ef07e20c8c66c8189125624946698c6f190e0ea442787b50f761ff4305829f1236245c65580928c17087c0fe8276840b0804098860b04090a6614c8a190eee32c214cc58f079e0c8c73387a30cb619643cd878d112622bc5fa88e917ba45cc5158a291aa6254c49d83a3074a0a640b2916d0016179424a88f69e1703cc8104d2581e236646928d849dbf0f3c19190f7220e41fc8b9476d879e0c8c6378c87074a45cc67a81b721e91af63c68bbe8c171af455683cf06460e0c4188a09141e281c65e8d11127627d46438e670f4628341ab917319b21e843c6821f0c160e8c42887b51e15182e66c8323079e2834426852d1b7a42cc489860b21a51af61e783230d6a2f145598a6f15de0e0c803901b035628245038cbd1a2224ec6438e6719b2146c45989e30f561124270c3a30eda2142224ca09197a399c28d8d11070633641f883ef20421a4c86a8274840b08041e783230262112480f8edf14e62adc57984e110a628ac5148d5319f632f449d8e670f460e8c1d287a103122fd46de88d111c61af41c08b150bde2e0c1029001a2da4252270cedf15e62adc53984e107022c542fc85ef16e22e0c7dfc58f0e1628ac5148d53197a177c24889408e17420c2c7884f1be61ed43dd870b128203ac50f90011331138676f91a509c217ac2f78b71162a012c7df87bb0abe12444278c8d09793efe5798ab721f62bcc53985ef1f7d3b7e1e783831062401c8d28a07190e214c4278ae31dbd407e1e78bc5156629bc5778383200e406c0d58a09140e32f46888c871cce214c4278cd90a36408445987c513c61eaa7e7c3ef07e20e0c0d5901b037e4354323901e9f7f3efc58a4edf8f761ed481f832318ce0fbc4188a09141e32f46698e6719b21e843fe88af204232ae1aa803920791126098820108923f3a102cd530b2e057c0b08953023608142f48445110125062218e668e1743ec1e7832319560d7410f8229127e399c50f898d12a616f421f870a927f196c32c9020889311241c18aac89c7192c326902088930f3c19191a518ce0d6481f844909c2214c5158a291aa633ec65e893b1062399c1d28af31706196c32c85b10c8e36f42f188e322d91386845893f0b2e138c2708a2b145233ec65e88311cce191c5c144e395e62b5c41886472111138642787bb188e087c81f8323079e0d64633879b21f6138c4188b83204603ac3239021110a399c2708a1912a21842271c84f0f7643ec48a87b51be60fbc1f88323079e0d646338a09141e32f44ce8e670e16111466c864b0ff63b7c271493f87de40fc1918c67127e28ac5148cfb197a24ec4188e6715e62e0c32d86590f1a42ca49fc3ef07e2422c4278df312821ed449f508b807e2adc54d903b9062163c81d493f988e087c81f8af3127e20c41288a09234e24024a0c84f0f7637cc1f783f1188e087c81f8323079e0d6463390fb234e265c50488311706408c874908b1cce250451151a786460f3c1ac8cbd1276399c66c908aa34b24bc50986bc88930f3c191835901ca466c22491a510a5112622491a5945633ec35ec831155911261f78c47043e40fc19183cf06b216b43cd884f1be61ed43dd86bd234a165c224890104a224fc87d803f00762adc68985e8927f02ac0578af3106231d413e44499192245414f91a7075224f449f895312b21c2c2248618a34f05840ae80f6a34b311c10f903f06460f3c1ac8b93234a20c466c90888d7b213c3dd8df307de0fc4623821f207e0c8c1e7835918ce3d7c07391a50b2e469c50f8a1919f625444188ab715e622ec81088890c961af28d3c3231ebe1eec81f8c670f36399c3258aa715c640828d2c3ef07e22e4c54f8adb106243ec504893b21153f3e5e28383079e3f3a8a0c597070620c45048a07197a34546438e670bbe213c0c9864b092a12448a0420184022cc28d1c5bb234332944aa519f83de1bba8cec58f1641466e2d086650b9d46660c781dca14b03c485251978096163c07883810646263446d892912a616ec09f835b1b8e40fc236843f022e44428cac4550a9612928c9ce2512e7354c8a7420184020c8c0988baf045246442fd85ed0bee)) (q (ReplayFast.packedGroup 6 0xf3c28d8d11070633641918359141a06ac35a8a8715862c14385914104e9167e2fc85eb160d01661008131071e0f2c0df887d0d920f3c1f6859f00b232aa2cfc3cb040204c4511859e9803069c1f5499f8d26352a0dfc3cb079e0fbc10087f9064604c46008c71037e0e042218d99175a2fb443e88f78b0623da0dfc3ed133e0fbc1f8901b196217e40df4cb1941232f4733864706460f3c6888a0d150e2b0c86a4c7198020f2c1e783ed040204c45118c71191a267a638c87d0eed288e1e783ef0ff20c8c1c78381088636645398ab715e62eb4492892f17da21f46438a230b06399c7d7863b0cb2196c3d386eb204219e4895499f90fa267a0dfc383079e0fbc1f88323106a282450781ab037e32f4688893b12e2399c50683590c8e19642d885b5133a23b488390b30ee20ea2600c3cb079e08043fc81311802310465585ef17060e0c6384cab962a2c34646c383200d31061e783ef06461ad41c08c710bd62fb452e8a0d207e0d645d68aa715c62da480d804b1412112465e914122b9309e3e8874098030804098887d07960f3c1f6859f0eee309c803899e8b3f04c4100887d0d920f2c1e783ef07da1fe4093838100aa31c4620859f17db0e041e78323125624944978cd318de288c5098e670a3620d45398af316e22eb402582290f221e9c13d827f1802247448f891317ea06245f683a88b3f0f3c1c08c7106461ad452e8a0d207e0d645d68aa715c62da407288350096466c2cf8c5f88924502620cc4118be18ec50f8e6698e32e0c8038b7a98bf0e048534c418b060e0443e86c912821bac37a867903da079c620892b124a24bc60b8c871426213c3d78811102e1d3418d8831176e01fc8c18f010b463e8a620c6790702049c1e7832314ba0d64072919b0baa173c23e88250b1a16943598f8f138215542a68f170f022e9c8168ba8984f0e0c4cfc42f03de2c524a0c031006a17522cfc38117262b6c6d7915c879708041918131079621dc66f8b850b3e0f2428685fb0bee2c5c5b980f11b32163c4968ca51281167e43b8cdf170a0fb42cf842f03aa03c441f85f716e6163c6c288d9191e25062dd893f88e22eba2b2c4610b95143643b883e879708043fc832302620f2c2b283c915762bdc53b8bcb0706406c5048a071a2234541ab8359043e03942868b85088603ac58b85f903de2ae45b9814f0b1e045484a85e50d2e1234262450da036281c6438a0f12e2334c5048d1103560e0c2f78b171b8e143247bcd9901e224944968ca50b1e248c2dd86f91b1a11c45db88110e9a2dc2476c0b1015612fc56948db8d26213a2b2c3ef07da1fe45e5859f0706406c0d58a09141e281c6888cd312e2321c6e3850d0aca2e12286ca7715ee2aec1f783f10bd62dcc025850d092a124445d809306aa2484464c3092079143625e84bb0a62442a1e5c201026214345e583ed06460e3c1c183cb0792110c57c8b1710fa01660f7843305a60fac0d381a30dea05642c18058910f160437a47a983de05621e5c38307da0c8c1e584430b3d1dde8b08b0c87970fbc3fc83cb0acb2ebc1c18323045220c45048a0f140e34246888cd318ce0d6c8b380eb0b66221c4ce8901123e1bfc37c85648edb1644309450d979604c42868b8507062ebc114883114120c8c688835b01ca466c305c68f1729143657b8201026214341c191568b3f2c5c43e91608abf0c6c40b450d957629dc881901b0a1a2e14515884f134a0e541e583cd07060c8c5048d110abe182c87d9021119240942cf859d01ee42a4442460b870614e430c86150b1a18ec68b455f941234445c28383064645fc305450da03628ac42789a5072a0f2c1e68a071a2a157c2cb85df0c32184c29e850d20411596128830904ed157e1e583cd07060fbc1f883230d6a157c87d88b111e607742b280e5170a182e8cd8b948acb28446818a071a2a2824688835b027a087c893455f940e345442787f90f8a14f42f385df022e16342cc8b85141234441c1855f06b603942e786651729157e10f8229111227843d442018402009c7ec444381e236a4613835885cb07dc15e829e85331eec2488e7283f707ec11742058b1e380a013c201064604c435a8205105a157c1728443232217ec2f685f70532290c1c0802685330c8c1e7860b0aca0e045438b07160a1a5c34c868f0531159619183cf0c16159434b876d143e28644948c6f190e36641d28851150e06dc34787768edb0f3c1918e670eda191c32c865b124a366454386991dbd1ffe8778bdc8edb399c32d87a30cb222cc48d83cf0f1a191c1918c6f190e1db41d19173000e0a7a3fec7b518be14b2221c2e50abe0f3c19186b5232217ec2f685f70c161ff41c08b07150e290c34b894121f6287c4c6892908861e8c87287a11e151ff619183cf0c1620b401385650d2e1ff4496892f1a06288c4a0803b00722a1c078813e8ffb0fbc1f883cf064636648118c4706b240fc543821f01d624fc4a08d5108d1159619183cf0c162c1c54d8b630d1e012c8ae8a1f1432236c494896f190e1592385d15b0d264082172c55f156629bc577870b232217ec2f68b1317020e041e783230ffa287c50c892918de321c6238359207e0e8c1d2885119ea087c07581b705ca22ec0498889123642823fec3cf0646399c32c865b18e222cc5fa89e30ffa1eac52e892518de321c1d183a510a2) (q (ReplayFast.packedGroup 6 0xd5a8d5ce050bc946a62d085d2928719fc429861307da056c1e043db87b6224c4a151a7806200bc3d451a58bf61ea28cbce0f0781463e2c8918e9cb7168472d43d99126250c1ec518f81e228328c1c923140d45fe7ca8a4ca2bb0f741df515785e60c7a8a0c11521293d861f88f60a25714442898dfaa24f06540c88deea21f0ec415a4135802a004c008813485331a5c14c50898d3a2192800c7ef014d3bde12c83ff06f904d650180150026004480080150026004450181351dee21f45304ef7802a004c0088ef713fe20bc8878a09197a212419b8a51079e4222718d0a3109e214c51f8a37004a21341758ebb1c621b0288bc2b10f05443e41480150026004431d86511cb62812885c59717ad42762da835aa107323c4ce87190b6d38c60d78902826b005400980111dee27fc414803500620cbc4f58135140a174c31d8a03105e282465e8e67210504d67188a65026a29f40098011002a0cbc4f58ef713fe01d40398a03213a0e0c524831d066e100c1f5842ca13b005400980111dee27fc1908a3f146e00bc0128033106a28245078d11184a0d5c1ac8229044608ac07580f314920c74883875b0e9e0a2c52a89c3048a1be4397848f21bd38c609a8a7d0026004400a832f13d60f2450183cf137a0ff477d886310ca10bc3ef81c7014d0dc60f78432826b005400980111dee27fc19789eb104e01d401780332216283c61281350706292418e8e31220d04d60098011002a442c5078c25104e01d40178033026a0dc418e8e318e9e299414589c3048a1be46ec872d13f21ebc3c182f51c610dc60098011002a0cbc4f5910b1412344419089bf06e20f2484e835686e3004c0088015065e27ac8858a09137e3444190837113be03c484e835a86e3004c0088015065e27ac8858a09141e334c4df8371086a212c88743719a22323c6848015002600441908a3f146e00941818a6504520d6c13f80f101d603cc2d98a030f4e26745f686fd20ee22044528dbd009e196485b41358026004400a832f13d6442c5048d11064200c40178a65220e26fc114835706b60f240788a45026a07bc2178371029d04d600a80130022212c09a89eaa21f07bc09ac1352105441e0178033220d442e00a801300223bdc41789fea20f0c7414948fba0ce23ec1164fcf845228fc51b80250f3a3f3c62151038dfa1bfc44050f7845211c4621835b103a463a872c015002600443a587591386382c4df50d38f4e3f3e37e86ff17d13bde1908015002600447e790d31dee296419789eb21ca277c53290ef14e221dc41e80f1002a004c008874b0eae1d644e18a55137e08a41ad90f5892a012c078858f1256249449689711a2a329468184bd1b4616e46c285590cf218ec0ea86f110721bb2877c01300220054874c79b140543967e790d58bf6004c008801521aa280a77bc8290bda3bda869d0890022004c00a8a031f9e434c52285fb21ab20fc43b9000a1a70044009801514063f3c1c08a4910f620f43ac9000a16735fc53e4fcf802a004c0088fcf140528962c78a24a14f1e2c0115089865e293283ec3fd20f721bc4324fcf94c23f3c31d807300ee19cc41486771dee17c400a8011002617d44ef907d20f62992841c337137941f653280150026004441c908314ca0054009801120fa299400a80110026270c37c8a55092a0c844df8763211229f43428e1d0b32166c34286f9092a28fc51b80251cea429c4db8a2b1d761b04821884f10a6075c3d382eb1205429e51f8a37004a354c71285e721431cbc08c904aa113422435286a7014e42663f0908b8826218a844c829002a01dc6198d6910ca1f843ef8505014e072c31c4fcf94c220a400a80130022396c52c8a031f9e299283fc67910c93f3e0098011002a0cbc4f5833714a20f3c328858f20f641fc4df82291f9e29542388eab0df229a4841c74b20613f3e1908fcea0ff0054009801120fb1d64818507b8026004400a883d10f240c63cd8022a05b03cc80fc473200f11ac5f4500180461e6c5324fcf802a004c008875114ca270c37c88491f7f248c50c4faf8fca39a27b3c54d0c6d3c2e018802f03c604840a74edf82120d9a739c5e51c073a9c3974daf8eae13726c6c49709322f7a6a8c591206134962c780f1132216ea68bc58309b532c622684aa99570f0416783c685c30704376429d85c207f414e4c95903e0d5a638c50b08e9317e5708019002e2802620c6ff064a254a61ecd3d10a2091474a4bf18e1a41f25f6c6ff064a2672511c03f17ea167a506c3cf0c8e23de1ac8c950b711ffe387871113f1167e29d81bd17b911262cc848d0bc90f2e12e828e84eb039c1938358837f3eec61e41ab8e022fc202cc3cb079e0fbc1f883ed04021fe41918131071e06fc43e8059035629cc53a8af5156e2bcc5d6822904ea32ac2fc85ef03de2ae45b88b83086611c4169831507d6069c0d1814f022a048408f859f0e162714492852b0ffe1c8213ac7f903562eb41e783ef06460e046208a5d11ee2fb20d5c3cf0d6a323480d81ab14c62a9c57184491f9e310413a470b8032006c021459f9706163c5b8887d1a2a248c2f185e50dee19e424584951f022edc40788090e7d13162468491098909d680d8a091a220e0c65e8e6719b20c8c1e78359141a06ac35a859f0e1617bc56b8a9b16c6317c13a470b8b3e406c5048cbd1cce) (ReplayFast.packedGroup 6 0x26c472d863b232d3f3e432886910e61ce43af4a498026004400a8f9513d62654532807500e6294450183eb14ba10ac1428a4899ab165c8db4c3d802a004c008807713fe3e544f585ad132a20dc5038c871412344465e8a65026a28fc0128d3f06f229441f684031b8e29f471e8d3b14061e9c1e790b3109101de1608a55132a04d400a801300223e544f58cd51f9e281461e8077107247e487290e91a7e0de45288403220143a603a8013002204941b980a10386099c219874b063d439609a801121ab0ddc1bd840102493f3e5308a650026004400a8f9513d611c48fc89bf0b1e3f3c4e68ca523ee16da7e7ca6508e20054009801121ca29b401180f301d61e7c7e74cd594ca004c00880151f2a27ac52a90d510f6277c66f8a5908e203c487489cd194a3352874c0150022004c7ca89eb10f6337c52c8a6508e243948744a6d845243dc40f8c4285830b0453a83a124090b0652a899514ca00bc00a8013002200cc1608a49051e097412289c3092a3c1a160c135006200cc8f88a55240a265441b8a0f12e2334c5048d09240e29941148341002a004c00882c114da1e4450144b18f7e2142160c011002a004c5328a5504d204d490489c305820ddc1228f07096209ea160c82d07ee0ffc200840314a2029c16087d510fa469a904c0150fa21c345f88741048a09dc1818f0ea40f29941148015002600443908c790dee1bec53489f90fa22fc43a0848b048a12dc13b855906062052902ca65002a004c00890e8a407119c37e8720a3ff01d400980a50a8e150c4348785081a0ad28fdc55909ad272e08a89caa36f1a3c2f151a78af620428a0c5310add43be53286f9048a1cb469e87af14fa21a433c914099ef045467b50b38f4a456a71ec68f10a529c64ca8836948b165c33d85e2932b0054009801114e2281471e89ff1f2a27ac1c28a4507062924532802f0066469c4e186f9105e42cc5078c2521de0a2c122872f132a17cc24a8a54932b299400a8013002229c45028e3d13fe469c4e1882f141e30947ca89eb0706292437c802f00660e1452290b321de0a2c122872f091628444dd907f14c200d401881591282075431d84950d8e26544fb50ef806200bc18e842921de05628d3c015002600445388a051c7a27fc7ca89eb070629241c28a4520fe04d478c8d3523e942ce00a8013002229c45028e3d13fe3e544f58385148a0e0c5248a65005e00cc37c882f141e284461289bb216617cc8778a55063a125474d828aa167004400a801314e2281471e89ff1f2a27ac1c28a4520fe2984018802f02b225040ea863b0d8219e434290b2a1df299437c8723005e00cc2f98a550ebe125474d828ea0ff17bc8d34e3d802a004c0088f9513d630f44ef8381149246dc8778022987b00c401790110bea05644a086e500ed29c65388a1f1432354c67d8c87105e29d461e8e3d21aa47d271ec0150026004490391fb14fa29248fe8e3d0eba270c9028a54987b004c008801514e2287c67d882f14ea3e544f58a19190e3894532813513be0e045248e3d236e480c4e18023187a29f2538ca65026a0054009801114e229d47ca89eb23fe274c514907f14fa48244ef8381149238f48db89c3004630f63da8c3ca41341fc53e91ff1452265c5388a75240e0fb486a8d3b14c147d68fa8a60a40f04d41bc81151fd64354530520594ca1be409a837906ee0454122858f092a39ca83fd1ff132e29c453a8135080621bc1bc811520fd480e09a840306ee0de44378013002200547ca89eb13be0e0452491fd050a10cc0e18124a003004c80091e2a40319446fd51ff8026004400a8a7114ea3e544f58a6523fe26fc1c08229148a280c86a8a61191e342453291b90ca242dc52a51ff94e229d48fcca65002a004c00891f9220e43a28fec86f107947ee09a8379022a004c00880151f2a27ac1c08a4521aa29847f58a7d10de41fe83f90949f2b04d47ca51f994ca0054008801322ff1d64874d0e9004538f6017803307971d4c1e54a71905e28245388a61140e321c8bf801300220054019813500620d8c4f583831492323c8fa8e3d10420d1c2dc91f78ca2280a8fac3ed080634ec53e4e3d94ca04d400a801300223c6471e89c2a2ff0f2400a80130022280c328884894e3281c68a882d0b5a04d401880150026004401990ef14e245fc4e18e8313be0e148f8517fa2fe29243a79106a3e7163c2f251f186d22932877d0ef14c93a0e8d385f91d0547be2fc91a6a3db1c0c3828888a3d718bc8f4c5550f01479e3f486a510d106c60d781b110a54796434880310c90bee17d8266a3c70bf413351e183de10aa8efc327133947764398e1ea2ff04d41c1917e9d07296452a8031005e18142ff858f092a07bc74185e4a3b707fc0fa8356a3b314bc2b74dbb83aa36ea8ebc647109147562c886470b71474e39485de819f03ac06751d18ca2399a8e7c2b1078d473647e822ea39714ec39550018fda40028e4c2b1081e0f1a888c2252221471e4388860a38b1a5c24885dea3871bf44444a31947e28dc0128dfb14621c828e0c753108146fe442859e93230be41e3467381e226446d6407780e600d401880770ba225042d08672a37b1d5c81851bba36e40c28dcc015002600442fe90311a0321e468051b78eb2441a8dac3c90c7621228d9c7c5116d46c6298856aa35f02fc0b151ad908e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cdc1758d8ca44f1a1454080a9147a20bc5038a1119f6321c4dd8ebb1bbe004c69d87a70f4a1f2c87e8902a44b2b34911c1090b9d4886390881f06b5487e26d8cb109b9487643e8ecca4372414126521990623c1c5078495184a2b5469e875b15e13c8e05b80b51e45485e1fb836703322f9290ac49b12ca25a4442889504420b7413b512197aa4482909c37b05f60de2908c01f021d483e1988365241b0f8c1f2807ea4170bac3428feb0b1e06e42ef853d1b29482620787eb10d145c616e9170a40f21243d083d31b7942866228d15229a177c2f387c9103a16642cd90a0a29b311468a914ca40b256451750618b3a41828ffc3311dbd47e64c086110eda214c29c81b5017e061417588b111762f74474888920ee058c194899c9fa3186430881b503123f428fbc9c91252325439051f58b0617ac37551f184b61d020efc87923e210bc0ef807ea3e321e48f7c31b085946fe1e783d507e625146de51bba0861afc360855d031a240a8dcc7ef211546de2c1887d0de9465e03589e50f55443e38d8c949ecf16847b38d8ea20f2b1400c801b002e277a2b3c5670c9e396a87bc6530d81435641490d4a1df0da406b8f04a07310e481c41bf812e025404c858d0b42177c33d8adc802300440df470b80221c2a848c01121210276008809c9f2700447c9409b8022026a021c01100852a360088a8c813f004404f404580220112023c011008d2a160088a849e0b0044782407f802201fa874c8290ba6404408650e58d1e213a859c5f302a141fe167910ea003066c0bd4fcf859a0ad27cac47119253d7600880450086314a785c19f08613a0e38687489cb71a1435f4e31903e030442788510e561cb421c81ff05ce46fa3a1c70d0fa21d0a461c919092e13b44614cdf8df2304c64e8cde9b77160c3a684d699bf412c5ee8277058a2fd264ec249216a1cb261ec5e31b7604f2609c22704422fa2604c58f0b7608a453e846b06b60d7c193912711120b244574bd987ee3e2253ec223064a0d6a53ac40306f929c63ab82de94d333942dd4a6581e20d8a530c5f71a0129663ac884494ab21ec66f4a5197b2311a526c70d0fce445a51fc7e310c528c6025905923b212ea4cac1c9024925063a78cdc86c711c464e8a6c85bf17dc41d42c1892a04d62cb867b0bbd029e08c8691212901ce24a803588e24602017c69510a500964398c08802b0f5c076835e80271a5c6a54011826a25040128a7d08060de41bb802f0022218c43281d1200100465328015002600444399030805f009453e8073005e29d43ae91fc805f299400a8011002604d40128a7d08063c644e18073006a008c37c8377048a0de44ca8a711e0e283c503848b184a3454017872c806b1d6c883402f8f5e096401a802f002a004c00890ef0f6228144fc886903a2029c8ff84d50be63e3a012ca65128201cc4ca80150026004401282df13fe20cc5078c2505821d6c81842df94ca00540098011237500964a08a65002a004c0089031002a004c0088025137d00c661e8266804b25044ca8a65004a24ac507803114622942018c94100e6299400a8013002234fc538811514ea46e452c89de804b1fe4532894100e6265409a80150026004416f91b913fe293441989bd1412281c1fb8031197a321c1bb89eb048a00948f78a6085bf334c3fc894100e626545328135002a004c00889df14aa26f41fb8d3f06ee04541228a5913fe29c45048a07197a321c01889eb0452009413b8a61060621f4092803383ce10ca018c135006200cc1ee8362804b29946698a3f004a08a43d287a71eca09dc459892106120b7c16e885094b3005400980111f2a34044f585f10bee296453086511fd6304c6d64a55928201cc4ca8015002600445268a751f2a34044f585f10bee0c8c1e78a5914c219443394a4d928229944ca883314123444518ca5d1f2a29324a0c0150026004450142c194ca00bc00a8013002200cc147910704ba09140118d3d138501de1f6885280eb0bbc2194073932a299400a80130022295403b89ff106e2824647894114b211c46fd807323ee2982039c94114b20054009801100ee27fc4ca82c1106e281c68a8e311d0629a45018013002200545328a5513fe265441b8a09140e3e544f5858f1a2201cc03a8a510646311c38d892280eb0fdc7c4916110fa1d9a039ca65132a20dc5048c8f08e2163c2dd8013002200544f580eb1bf6064c684807500e60fac1fb8f890f4e26fc1148a309c63250452c8a6514aa11c400a8013002201dc4ff8995106e2824647858f0b7604d4018803313be03c48f84c3d85fa38e2524c647192528de217842b101a21fa4a0c995002a004c008807713fe20dc5038c87026a292483f8941022a47d41bc4941949241fc5308f0b002a004c008807713fe3e544f58995058220dc50889bb140e34546438a091a2232f467d8a55026a250453e840306ee29144d88403002a004c00889ff14aa3f3c33c86a51e2a029c1328a689283112409385ad132a299451f8a37002a004c012801119aa26c450187a7187a25042f78a610d0a3d942f190172086224c410859b110223341118f5c987b004400980151406299431d866514c21e943428e3094930054009801100ee27fc4ca82c1106e281c68a8a091a2232f409a89df21ca30f408a81251f1e0dcc0e481c31492280c7e78a7d19aa) (ReplayFast.packedGroup 6 0x2bd46ff8afd1c322b9433c80b9016e025404c879b105e2bc45038c87109e1ebc40b86d30d6138ee5048a071302321c308876b109d38666ff8afd186201de03b8af49c2303f43034dff9c8e2bc44398e3a9b6f42c42b64db1930a15b26d7c097012a0264328864715c21a7456e4c3198622b926d3ce250e5530c66d7898b104e1bdc0388ecb15e2369c5748c310be217b46d88ad515c239ec24a87150e2626a40688db70eb2484a6dbc0b9016e20543d787d30e562bf467fcc25145a377a618cda71d962bc405c80b300e22b646ac8cff15aa1d5c6184cff9b9a3b2c5788db71b5e20e405c80b7102e3b2c5788db71b5e20e46d38ae913161bdc3d787d30ef62bf457c8dff15c233fc3288e129bff262c05c80b50de219e46f5c58f1cf136de7658db715e130c6618845909ad36c641285f1112e174a6d7cae51d9a2b9457c8825131636bc56c85cb08a601c424187571d3a01c4412898b1b5e2b642e584531dae120a6d7c83f131602e405980710b5a2b946ac8e4f15e221ac43b8daf15f22bf45708ad50ca239b46d88e1315d136c65728da78e1a37326acc453090d33fe4128da698d705e431b4965817202dc3c88dfe912f114c24145db8646392a2b2c5971ff638f2289c63315b90cb62458bf082570c94854407792ca0cb42ed85990b36208440e858d0aca2ba40958ae5105e281c6438a1b1cda01dc5048d0915aa323c50789711a2a144c56c8853109e0bac0dc8d11012e025404c889721a233fc29987bb096e2bc4230874f0b9a2b240728c6a99ff2a040548a3d17ba22ec44288d304464494390838508c229f407285cc865b15945748ae5105e281c6438a1b1cda01dc504832d15aa259468a8853109e0bac3d781b91a222a040548097012a28f404c91c50bbe22ec245848d112e1d24868825d17da2b244448383045202f4193835a912f15944178a07190e286c73689650b83214c1f68dfc8a2704542388deb159a13166ac8852865b259408a807715aa15945748a81015228f403886f7104a1c3c44b8ae51436120c05d8e6d0b9620bc56c8a09140e163c2388d09191e321c68a85df133a37ac3908853091a07e4262888d065904ae4b281150aca2ba405c80b70b8220cc5038c8702561c345768a1b1cda213c6f987af1b6104ae03b8ad50aca2ba44b281150b8220cc5038c871a2a283c4b88cd31412323c04c8ae5143639b40958ad9109e1ebc39f84a50b4633fa095c115150202d405980a9147a163c23885df0b6e16ec245848d01ca064c89a8151158a04ac25f85130e8a091412e8ac9182609ea6f5c0b50166163c2dd80e501e23a7a2e0c0b5016617024b2c96515b21594417858f140e34542f18a1b1cd925966f5807715aa02e405b89650dba19947088ae115e21a144178bf71d4525966f580770aca2ba47368d330bc6179c2c6881d0b36122c4178ea31c3209744b28ac89c331ebc3a34e118c761b743328ae10d0a38ba6f5c0770aca2ba40388a1b1cda20bc7518a070f5e34542f385e3212a163440e859b15b22594564874f15e21ecc57685cb17aa120a4b2c565105e281c6438a1b1cda214c5048d0912ca172a635c3831d51259656a8ae5150202a451e807108c2120c39084530452088456684c51cc22b4203bc56515d22a0405c80b3147a12b45728a1b1cda37ac3aa874d105e2b245788a09140e342468a80770bce178c751848b103a166c2cc87bb09aa126c23089650e42088444240778aca2ba46f5882f140e34546438a0f19a628246848755159202d4059811500ee0e1c7084077822a01dc70c8ac480ef0454574874d15e21d545648a1b1cda2b9425680b9016601c408c811700ee135423090b31d4a121c2ef843715d237cc576870d150202a451e884f10a61ebc3dd8749048a485203bc73b093e31ac03b837ea1671d345788df315da1d54564846108fa130c427870d150202a451e87af0f7a1eec3a48bdd04c641dc4d4872104522a845664ea5950202a451e881d0b32213c39087bd0f7608845ef4deb8aca286c7368ae515d22a0405c80b7016602a451e807109b61374245844d08c2121c6f588331412281c6848c871a2a177c2f3881d0b36166408a884f10a61ebc1f682eb037231ac1bf825d15921c841108815110a2bc43dd8bdc9cdb02e405a86790d0a1bb45704deb816e02d40598097012a02646f58ac502ae056406881091352098c868829107062b222e0c1571bd62b122b2cae50aca487431d8ae1244e2be22b2cae5243a2b843428ae5243a2b844178a071a2a283c6128a09191e34244258099012a1ac49148ac52456159405a80b30b1a06fc6d185e31cda2b5408a85c12165159637c85650e42489410e8ae10df21c8c05b80b3044608a45649233092a2b54752875b15e23ccc69e52339a2a321c54080a9147a177c2f3872f229a166c2cc82e90f9234ec4449231837222ea90ed21d0d9148a6572882f140e34545048c8f1096025404c8ae10d6248ac9148565105e28444dd8a07190e28246848cfb0df22a040548a3d0e420b1c57c8ddf0f363aec3d280131a761f2c0358bf5130e2f740dc81b1245f3c54916c56d0d8948ae04b8095013201c456c858f0bbe39b423084871b2616dc228863d0c5e2b72914c82f140e34546438a810152025c04a8a3d013216342d285a10b4606fc2f189a915ba046408b81f31c7a)) (q (ReplayFast.packedGroup 6 0x144c0388ae90df23b349148dcd00da007c2d284830ba60354415406d95d2087c570868515aa12542fa8097012a026403881250bb64344036858d0b42168c0df8e771352140c4ab87af12aa30e46e045db843e2b8405b80b508660fb469d8a2b18a6389474d406d8bea02540928ae9043e2b843428ad5092a212c04c86b1131602dc05a809700da01c4868810d0ba6120c2278d3f086605ec2ed86311c3a165c56e5229907e3b3643c8ecc9daf02e456c90a91dae3b32913ce2710a902e605c90a915d102e657c80b9043e2b843cd865115e221e405b80b5086610d41f683c91da7394c42840b9817202dc3d787b51da62bc2912c4731925487628d85150d8d485611e8364a3271be439650b3865e0dda854caf90f362bc43a58e9c9ffb082411e4f8994563afe6a990949d331ef4400421f9d32087a72fd193145539762f78e569b6b0ba45ee4daf8b2e1a3c6d14da582f2363a50dc64d0c962fd2467ca810152252a36ec7f50f051b2600e817a843f02e405a86dd0de2087c34e8afd119e2b6436485ed15ea19e44178a07190e214c1f680b70865087e4678ad90d9217b457a85eb15aa17bc56280b9016a1b743788679150202a404b8095147a026456e86b30b2e286c578882f141e281c6698d150bc6368c2ef8fed022a046408b8ae909223694122825d15920e1c025827b04fa0c146308bdd21a2087c4424da5919e2b6436480b9016a1b743788099012a1acc04b8add0b2e19e42f68af5105e281c68a85df091617ac56a8da315d2144c6da4a1b919e2b643648095012e026456e859715f202e405a86dd0de217b457a85eb15aa19e44178a071a2a397a36ec8cf15b2199436e48cf8b1e286c85485fb15ea20bc5048c8f1cba36bc57e8a1b215217ec57a8af90bf22b544178a0719da34546438a0f19a627d47fe85ad150202a404b8095147a02646d2863b0cb63afc57887a31b7a233c8598ad107ee3c8c86888b70f7a45c4428880105ce48542f2849509662ba47c48ac9070609f290ac127016a02cc03681150236053c05d81109cbb286c85485fb15ea36bc57e882f140e34546438e5d21c3214c85ec1b90bc542ce51e80a917ea2a04810917310a642c634c8bdc9e470fdc7914ebf95f2286c85485fb15ea17e456a882f140e34542d680b910fa3e0433c8e5e9b4b36bc57e8a1b215217ec57a8af91b4a1a5c34c90b115e221f441780b9016e02d475f50b19b5e2bf450d85fb15ea3ff457c8a81016e02a451e882f1412281c65e8c8710920b241e491271b7a22dc8b98ad107ee47826d2caf9143642a42fc8ad51b5e2bf42fd8af51ffa2a040548a3d1b4a2bc441782991412281c65e8c871a2a212442788530bc60b2489387bd0372240a6d2cdaf15fa286c2fd8af515f221f441780b7016a28245038cbd190e21246d28852a15336bc57e86c910f601da7fecaf90cb2286c3d0851915e221f436485fb15ea3fee2c78c929d7b196c4244e8f8cb211b42db4e5d9b5e1a6457e4db595ca36d43a44daf90ea36ba704c3791ffa0df26d7ca1b0d9217ec2fc858f15ea2b546d78e091925386e74786109b5f2be405c80b50c7636bc3784a1b94362bf474c8e1a9c9f420c23b4a1b9d3202e405b80b51c9e2bc450d86f10cf23af472e4f69892a42844b54ebd817202d474c8a1b0de219e47278af115f21b242c78a2b1aa633ec71885f715aa397e6d18ebd15d1286e57c8e99016e02d431d8a1b145232f46c5cd8b1091286e2d68e990d92262c3028e4f15e2163c50d8e31905e2bd250dc63b150202e405b80a9147a28245078c8f184a16e42db8a1b15d2206c40b8e5f0f5e38c44ce4ea984220f1a752c5a710553a7e08c86990bc539ee29f90e099db34546438cec983316a460c4e6d86620daa730c82b0b52043a725c5010c5d38662c78d150bbe178c6438a81015228f437c8445109e214c3de87bb03722f7483b8117217937fe64488508a27144c57c4dc986d203447824d55870a110c0788d549b2f075c3604c3188b212aa576c82f18521c82566cdc91f15144e6188af50a26286c70c8ad90c76163c5748ae500e201b433b8c9308e22b546ac80b9016602644178a09197a1e445768713095613542fc8ac51b422b3464785b901ca365c413806f10920f2438f836b1bfe08f250dc7231435386628986dd0cca2b845748ae518622bd4289863b244e386457e4e4182f20f1270cc79b15e22596439896499cb33944174d978e2a365a289c5131b2d37fe6188af5105e283c6128a091a121bdc05c80b701661e6c6218e4115e1144e5728c3115ea1c34574882f141e30945048c8f1a121c4c38a89a9104e209437b80b9016e02cc70c85131bfe0da410e879b0e422bc423085d315b2310c720cad50eb6135c72088149bff37fc4128097012a026407280d3020618cc56c91d515b9144e6ff8827104a025c04a8099147228d456c80e501a647542894e1995ca30c457a870d15d220bc5078c2519a628246888d0914261c4c38a89a901761da441388250dee025c04a806f01324344120879b0f4a1e9c5788e191592099c1c18a5d04521c8464e84611c8e081c2358ad90ba603441bd4207947a02a44578a81040e091c4444e479a2232f41eb8f6906bd081e54080a9147a22bc6de888912260c9415082069c332ba437b80b701660a4c145875b048a377456a4dff9862) (ReplayFast.packedGroup 6 0x3640bd522b8f362d12914c06d002e1c2a284c50916f2191c5c44beb8b26088c5f552198a8614742c4520b9b2618e4317819d0a4e19da8e1c25906ed46fe1e3821104cd463e17b8782a203074482650f1882643c2879c7e910c143c63f58862a1c7163c24a84710ad2438c6d150cd80da006400d8017140542a626c84db0a46121a848c7811561423e0e78c34a0ff014c149505380a60a42826c2fd15f301b457c4dcb9b962eba825c04500860dfa02cc34100b1009e1348026941b16445064443870a110a100c84b0401018e1a08062a02b01b40cc807ea01b16448264ff59fde3fd27e7c3d7237d01661348058804f212c0134c138056304a6c6c03f1b1928361918a0c84030d0410040639096018a7d8c03d20953c8e191918e9ce302b47384edd94ce414a76bc5551f5137863808de08b3f00fc2cf4ecd8e223ec275ac7151d693b2e3f18e8298e310ec6384e9d857e43c274dc2f5211d3a6610b907e9d2f082c7e747ff8e1a1ffa728cbb30f1a2ed2718c4d90a8a137270cc79b1769376e0368019002e006c4e14dcd8f362cb26e5d0091781359e6b38db2932b03644ca4dc1a02a2efa6d9c06d002e006c00c8a849a4707441bf4c9781fa038a57ec06d1a452be600c909095eb32f44244af1970a3fac5e74ae991c2264a572c651192d2b86197807695b303941b3406d80da2b9256ac33d10552b4633f86410d7d2b266478dfa958b039c1ad4a81a2e23a6251ec6851be526a619b840d06ed262e2f3888f1a7525961049212919f1ee487948b5865e3c146e4801d242518c63448ce88a271a246a544b582120da210fc5f51081081e43c8844837f21bc80840b9822a291205bc20b047902d62f985ce816711c410e85bf015303941b6409984aa0dda04bc5f302123dd2036caf91d962bc4036896515f9025600e82091e0901de201837680df03941e4836680db02e45078cd31412344404c8097012a06fc868806d15ea02a451e8077158a0e140378ac9045202cc40e882115da0d5c1ad8e2b0592146421e80ed00d622cc4b0892115f211d43cd804b219a3ee2059c0b315d2026404b8095037e43440378ac90452087c57080b9141232f46848a81015228f457c8f650f4e1e945f688af016a0c9c444879b24062bc476e8ad4816b28f4054806d15ea026404b8095037e434410f8ae100ee2b141c280b9141232f457c87a71eca01bc56487a5115e2fb41148d1115020d6c4ce80e7238502ce57c80b3017228246848099012e02540df90d100de2b241148c790a321be403b8ac5043e2b8450889bb141e309465e8a81015228f47b287a70f362fb44ce8dbd00d60c9c44089870872480c39587c920ba15b40eb868b0d8902ce05c8a091a12026404b8095037e43440378ac9045201b457a8c790a32283c6698c2500ee2b141c286f9193a087c42591011a22284c410843d06ae0d6c16480ed01ce372c103406f8172281c6438a0f184a282465e8099012e02540df90d1043e2b8454080a9147a02d47b084b500de2be48068297116d01be574821f15c201b457a80b9140e321c05a84b51ec2026404b8095037e43441918077158a0e145048d111a122a0405b80b3015201bc51e8d891bb61d543a7821d04822b54578835b240607cc8b980e717bd12d610f8ae1016e02cc3448d4b109e2ba43dd8d890e9e2bc205ac21f15c202e45038c8715a22be405a86891a96213c57487bb15e21d3c74e40b580da2bd404c8097012a06fc868821f15c201dc56283850172282465e8af90f4e3d941348a111376340c5038c87141e30946888a81015228f476587a500d622cc5fa8987120a0fdc19b80b51e320f24574910f052e2f740eb868b0d8a214c2b68773096a12cc576872f0446093214bc7cb041b21441739192816b02dc05a8db280ef01dc56c80b9140e34546438099012e02540df90d1043e2b84342858f212a34ec4278ced041a06e41758323119d08362c7821f15c21a1405c8a071a2a321c5048c8f0132025c04a81bf21a22a040548d3b109e267437c86fb1c32482a03bc0b9140e34545078c250132025c04a81bf21a201b457a821f15c202dc059806f00ee17cc56a86851fda144c14b83831592083431881f30dfe09046ed828b15d209146ee420d9a2a01bc2cd9135221a368c45a8ae9022a09746ed837b041a0902318c21f15c201dc34280b9140e34542f98ad51fda2a0451e888115f202e467d821f15c202a451e87a7202d0a5e10f8ae10132025c04a81bf21a202e450380770d0a34542f98ad51fda144c2d68127052d144e10f8ae10d0a34546438a81015228f44108327064a34ec4278ced0bc622241759230852f087c57086850172281c68a8a091a22026404b8095037e434442580b7016a0a5c2898ac9220208a4568835707ee394214bc099012e02548688a8100de28f410e824106ae0d6c0f98191052d144e0368af5016e02cc6ed829305162ba4122921880ef01b403b41bf80da2bd46b981bf15b22be410f8ae10a26025c04a80990c62190456e85a11cdd18c665e8af910920f2405c8a07190e02dc05a8631085506fe0368af51a6a3c8c0df4631843e320c57041bf843e2be45708651037e2b422edce97105d06fe10f8ae1150202a451e80b91412284465e89bb228a1a147ab40b980da38c2038c5d50b9e168c241406da1523b5c05c8ad91316))) (q (q (ReplayFast.packedGroup 6 0x34ec56053a5974a48045c353a397022f145cf93a18ca2324a9cfc68517414e7669a8852a7371c44415539984aa086a9cbc68517314e563288b98a7271bec576539196f62dfc3c58b80a4d72d249358b44a71f3ad49c5538d8c5e168424384850a46130c2ab538b9562372a9c4cbc10f162eba9c3cbad270b2f143cd8bcaa6cb027404d809f22a6212c3fc87f3095a1ebc2d08665105e281c6438851109e0fb433c862f0efa13e42c386eb06ea19942d0919b03324d940bd842703de0efc9c1c33120d94e06332887d23e94dfe81889c0a6fb01fc27c8780a4ef483493b537b839e07241e35379892a163c25b896712a94dde03d807d07d549b643e926ca6c34d848c94e4b8b4e392a0ddc1d70d8206ec0a047c384921f0c396533180324cc2443c87d110d4dd629185270de94dce188937187fe10ca9b7c31d0e9e0a425f5cc43180a16fc5f585b6a6db16847b38ee10c6d4dae2e980e522854da63ea87d724514d9e23d84d70a3a117a927c235249d4d9637685cb0a46161a9b1c2a90f0d4d8663f88349af7160c6bd535f8656248a9aec7e310d14d6e11c836c8317062c738500b82ba402a9accd9309ad4d5e0e68337078e3dbc16782b6a6ab2c5c5e38f9b17454d4e0258474a6a30ce404d416391c6058a9a7c78d17714d3612c837ea697104c20a801a97a71d5424f8bd2a6932e149a3cf3b16f54d163c68b48a6870c441455341882a4cfe090837ca667270485389f8a65f4cbc999533da09a1d1299dc7110e921f6c3ee8018a6732ec43cd8bcea66f0fdc1e05335a11e3c62996d32d17911b4636986d1102d4cce0e9855505fe4cc600b801b13f94cbe2aa81d305fe0062996cbc30f162ec2995c40115fa0cbc1ff922906f54ca63f387e524514c9e3ed87dd24514c9647e88aea6471e345955321879231f298fc791174d4c763ec887310cd4c6e2809290a6330cbc78c531789de155c291845ea62b0fa40f851d98976476425f529f8fd64a7a989c79b17714c463f48868a61f0cbc8e1530d8e221c3c021530b9e0a043c984c07904794c1e3c88b6ca60b2c5c3c88b109a0b0e1c02588371a0a04fa981c79116614c061c3804b18b14bfe3a082651acd4bf6168831e8a8b151425252fb8bde4a5c2e752f98fda1fbc91452f79572055a940c69f250134ae69586c2a5eb0cd419989fca5e7163c70e52f185de0c7a977c7850f02086415a51b38f8e46ca8aad12b22a94bb62038862a5d71efc3808e78a357163c8d5882ea5d33bec43187df24514b9e12e837aa5cb191c30b480d901a0b5a971c3e907ce01fa96fd2df0c654b862d08d8f25bf18bc0b892dd89f201fa96dc8250f014b663ae85f110814b5e86a825500893b562f887571da930ee12e840314ea0ddc090882717a630ec66e52d5882649f2969c3ab074e0ca419583d307a22fa2968c7bf11323762967ccbd18f940a611a836494371d04814874491b7282465e83cf06463bd473344e39412281c65e8c8722e6286c27187bb11b5138e1f887a309c622dc9034a1b940e321c8b98a09197a1e8c4298cf50d2a22dc5ee8a1b240d4b363268902a5970abc00c52c98fde218a963c80b0ddd4b162048018a5870f841ef807ea5830fdc1bb4d9590a233d46ca52bf854e0efa95ec3bb25114aee3ea87d7002d4ae695c87130e2a26fa95cc7810f0e0be43ea915083bf2e8431e8b9280db01b40ef520f80da483a008c06d00211c2e036870a803301b400c401780da005a00dc06d00353c360368f0c987701b461d405580da015202bc06d00ad30d60368c3480ff01b403f52b785920f6295ac58f17ad4ace28c88aea56308ac1648356a55f1d343ed84a10e8d4ab60368af9002e006c00c80470e8d4aae036866d0cd601fa954c8290b4616941b4823500854a9e16a8240a2a701b400d91529dcf01b435286a71dcd4a96431904d06fd315e62b8e3ca41b01b490652a380da004476f52a1905e28444dd8a07190e282465e86850b1e19446ef8f650d823684851885303620bac738515180da006c8a8508f80da0dec3a2908f0e814a7e3c68bb2a53b06749184f6f83a63dba94dc4930aba12f294cc5cf0ba617ac241529780da19bc338807ea52b1ed49138d3ca52719ac31b52918f0e1e0417c82b4a51f01b400c8017003626f2945c78125161e12946c1d119654a2e38a928985ee0ad2943c1a506cd43066128a2d2181296643c8a58a50b3a9c2f35283804213f415b528180da13e403f866902d618ca93fc01f024949f63f78868a4630724918527b88e212da93cc19117e949de0b883c4a4eb49c45a252738f7e2d0a829c75b20a549c69248b3ea4df21f4797526d83de1bca935c78d168549a64898dbca35f185c30881b7235d499e3ef8860a4cb1bec5eb5263880e10148685261839e038a92fc7a50ad9497632886851c26163c5158a29145e26346a98cbd137637ec6f785df1092396c239819109321e9c6db50ed8a8643b292dc131166949660e98378a4af1b5c40b52558196058a929ce490d8149460c2916aa49f095c147524d84ca1d02925c99d1452215a924c79b1691491e2a88afc8407080c14f52458d32214c0dc85e8a487321c4a88853109e184417585391b29490627f8501094948fe3c88b42a47b1484282523b96aa08a458e52398c7218bc0ce817aa46f01e433b523596b648ce3cd8b54a463) (ReplayFast.packedGroup 6 0x5174a39c7570ea21fd2a38c7810f0a20941dd8636a8db0bfc5ea809ca8d718bc31a882507761e1a9f5ca2910a13e162d48f85002d44860e5809b0b5218ca544c3ff0d7a0ee454494190b42519ca35801f002e3d9c2aa942527d64482a35c67907fe1af41dc8a89283251ac2d083ed28da11f404f89fd1f262954a37d39d22a551b6891863702f601ec03c8897252151ae1ff86bd07722a24a0c85a117ce433435e83b9151250641ff85a117ce006c00b89c115fa011c7658ddb0df21184a33885f10ba1a74a219121099a12042e79469237a27faa34c01b002e2bb43cd80230eb626fc11490d1021651962af807ea2434484a328482a8cf16843178633224650949f54a899b26500ca308a89286218bc76b85551ab2519603e928a9513364c544801b0c6e121c412946380fa4a42a30c2ff1f8a4a2aa2fce27096151764ff939d13f9516e60c93d30c5d516600b854d18d5515e19b8ea498d716a4635545597862dd45e48acd177538fe97183351c7d0046197801106c946065b68b2b1766460458854538b16155aa28c7f31b6550bea178b5ea89f4f7c28f8d6d284a18d2a26cb5d168e0c8c1d2544196be2f3ca17c2011691460624a9180a813210c52153d99a6a5002634c13116c12af66348a4e87734f642d08abd0d7a4db40bc93d30c5e0ee4a0c8409081a502434d801b285550262d0882b08a63e4a9eac3ed27a94f4e770844f013d2af655e938aa47748ec59a5273a4e62d0255ecabd27b2506435e83ff27a61a6ca1753d3a7b22af443e85a123ea513255ed44127b250641f68461281219e4a2784cd0b8e1ac42aa854727aa1d643a58879102e0c6c20b8abd27a5513e33c8ec527a95136891862ea8971bec5ac5449a63e2ecaa23c749276151165e087bf177151069ec86bd26da072ca2086a510be217434e9443285e501e1789406a887132c2918584a8834f64a04d36d039650942d0862f0a3e113ca04543f847e0b5a9ecd3d9271550f600b8022a86716a4a0ed37f14054f6635e93d9283a50cc6c98757090a169c2298637077220aaa19d43307da50f2853d0a7138150f69eb8d93183218bc2d394399f7a280aa19cd93280650cca17541da7b2364c35e94210c6e05e41dc809d08a620aa9ecc6bd07fe364ca0183ed27b250e4a0e9425151250c4317869b27ae1d5c3ae8dcb27ee50ee1978a34a873364c31b94379052169c2d49435808601141bd53d99b2650cc54493d8a8671a9431794318b4e16a404f53d9a7b250be00d942d802e50ae7de90cca8531e444e04a898036005c5448486a78b28ac67d93c4a84f0874145542581a64fcaa11d3bb02624ffc59a54218b4e16a404e541f975a1e6c5e2541d890a122400f8a88a817132c29184888f1f130c22684848d7b502c35e878f28324b12a0dc23705ad502e35e878f2832502c00c541983a6072c6c7541783da01faa0ac7911765502ea058715231d502e050878f0b42008400e936d02f64fcc03d9409a7d6120aa02c2ad04354ef6207841100311e3e3c786bd1b264ef40e992c4a30f2f148c38baca77b18d40bb92c48f1f008400e93bd104a121c6c9807b0f1e18baa00c85310a24ea43da93aaa31f0bfc8c753bd8d7a501426584c3004211842438d93280601eca00821d003a00640bd82ff0c6a1e0433c94091d9a4ef43ab8ac107da504c4298a2b1392502aa09d11d179d4ef610e83ed277950465e7940f8f362f229decac127862bb49de540d90fa205aa05c72117522ebc3c68baaa77b4ef45d85409803a05ec31a801905e20bfc42e9407902e4e2aa02c02109095006a00940383a6072c31a5401803a006457e817b05ee18dc414821aa7db105420980188d7b0fdc35e93ed099a028c2d0801d1ece4fcc2e753ff80c64ff65af93fb96aa1e445ac53f9a7de4fde0989234a7eb0ce49ef810b046e01fa9f9c19902f54fc62a78816a7df04c45af53ed81460fdc35e8021003a120c03d817b1ecd37765dd8ddd16e94f4e0988b3516c248ec9e953eb899a173a9f4c32318b929a6534882ea7cf1c0439653e58b1e2e029f1c78d17394f865bf92d116f94f7e9718364a7bb163c5a753db979e2f049688bb8a78f20bc5df46bd87ee028c010801d090e364c242807b00fa05ec35e87570c6a1554945938aa72b4e545bd46bd87ee028c6c9801d0042121c03d817b27b21214261807d07da11849e386350c6e1a6c2aa88250b1a4a2c6f486bca7b31a9431a53c7890e01f403d8d9307da11849c686350c6e19e434d8555104a16349be93c727414f5e33c93d5a78e4eea9e9d3d115822724712872127994f465158852a79f2b049e553cd97522e9c5b484951bc14f2e390879127932d0c1148b2aa78f4e749e153c5905e4f0e5df8bad0f222f2a9decac1277a4f04576912da25a2efa9e0cba90f7e2e9a9dfc8710dd54e865e68bcf170e4e845d253b5a76a2d2a9dec8511456272467d8721105e2eb29ddcf9d179d4e3635287df27194ee65e693b795da2ec29dacbcd16662ec49d9c22915d94ec65588f8b96e63e2c5e353af979e1a145d153ad8f364e5a9d5c68517354ea65e48685173d3e2e5e78bc117462ee48608f8aa74f04541bd53a397922ed49688bbc9dc72ed424a8b6e95833b8c5d48701174d1af635e8bc7179e2f2c5e08ba3105e322451e46bda7461af44178a09140e323c64393a510a2)) (q (ReplayFast.packedGroup 6 0x1d343ad93e0a96720a41bb53e180f652cc9dd93e10d3e52de34d94b586f20ddc021825f24514f8633c8f9328460ddc12293e0a96718d40bd923103821bb4a5154b1839a5092a49c0e11f3d4a8e24b85de857320ac39b837e81b70beca4992a30572133426594950d3e1a6ca58848110fa46dc0f681ef00fe157c826837d1f1e036c1bb54b1a92a1a7c34d8ee1090e18dc03d9231292e21f418a8817295f41341be42b9a93e524c951949505f6120c03d807d057150ae3ee93c5862a503215cc69b1dc21a7c33c942b0eca18dc7cf9497003a0c4c12c82b906021ebc9dd93c5109d52ae6438e34a85718dc9188eb3292e09941bf470b802e1c2c57c837ea547524ca4f82fb29561d343ad94af090252c4a1592a3284552c6a15942314723e4c7c7837d04120da42e4810b1f3e4db2a57cd87090e364c31b807b1f3e48c40e6801d0d620294a56c26706f952ae33c84612246120c24293bb00f6141c9498f9f2462037ca55874f294d52ae3b2837f0e6e2a84a1153e1a7c2364407294a9177e4b445db54a98b1e29a2a53d3c3158220bc5078a0719f625c464388ed10a6213c9e08aed00560b1ca228791155e2d645d98b9d00263aec8105493a93e52843ad949310fa5254a525493a942482c240942b28464b8ca4985c906cd529626684cb0dd5528e6599422a943448c24185270c5d527e17d91e529321f844398862a93b08a45a4549b862a205aa4cc6a50d4e51daa4bc01702f552563328d86a92718bca3380a31dc151be3c893c6a85751bc19c833b013a026ca155491975a2dec9ca8ffaa72708a49c9548fa91e1ed43d98bb2a91f2ed43df8bbc875b52041d6548d8d36155aa40c3312901522e3ab84829b834e44a348ffb1b8152261558786a8af114ca2b5487875e2e1aa42c75b09050bee1fb82faa907270457689fea9030cf411f546d904e1c54a36547f8d4a1fa47bb43b986620ee21dbc3bb0c710eb61db83ad05ad51ae30e87810aaa1fd2a30c131251d501e5ae8e67168d4f66660882e8d7b169c35e53d590561ab419a809a8d7b007c28086bca3ff2ccc5a58d99163146f6334807e9c7f163c5c24caf931a33ec8ff4c4b989621245af8b8517962d2458b83230885312e50f8a1919f6321c41788511799217e19793de901b086c04e461b969e2e1c1008b38875f32bc6fd42fb875e203417d81d30c3a518430d8bd50aaa006a30dc80d075e0bec30e946103a6312c9558f830b92199430f861b0a4e118424184cf0996217c8de86b11f261554a37878501c63a5c16583731c7e0a2c9fc51bd83a61a94a03485f83a63e0c3ab875b10be1ac476b946f0dee28d40988b5516ba48ec576485f90ba217c2af4c4b8a4e361c6ac8ed700350bee40683af0a4e312c2308a89099a133c26591bd0b42199433685c9255611f49ea947f05f54ee691a8b5e85f751ac9dc875d0ea24f6417f94731f0613fca3782fb0c7248c41bd53d99eee0ffc866932b27ed4ee643f83ed27721ebc17f8f83283a005c7bd84ff0ec218e418b923102aa3cc421a82d5059e0a2c3c382450dee4f64a23c82f270d4f665078a07184a321c396885117753e0e15480190e2a3e0a9dcc3ed1eee511c57e82f1231e3a0c37b8761051608749dc93d9270d51fe95586650b421d6ca3f87d70faa10049478019287604c2a35d08528d551fe7bb909728d60ffc2af928f08362744098546b839e072c04d833b01c54f561d7880d151246f423e84cb0a4e312c9ea946aa8fb0064a03546ba8d64aaaa36c0e3013551ae20a8413288e1fa49f69406a88f3ddc84b9407a19a005c9bf53d5875e203454484cb0a4e1f4c5ea8487255621cc2af4a898a4e2a24244480d875e149c625880d0b4219942e485c32556501ca3581d327aa1ac42a3855528da20fc20d944708fa1d74a3783672845511e44b882b06de511aa3dd2e306cd4f56a358679280e4f52a35d38b101a51ec23e9407075e168433283ff0b921d6ca11852725c651aca378366a8f70ebc293880d151316848918a89090551e612e8748a8db21e42af5407875e2034332946d0d4a510c352885f10ba074ca039477a19a51d600d80191f7b005c7de546d901a16841d7946d003e113c35e546d901a16841d792ab0a4e120c265840528da51aaa37c3390676027aa36d38b10e61f7c2af546ba8d63b8400b86bca8d7028c0e58ee10c7151a65bd8ffb175951764e68c17194a283c8ffc82f1bf62e0a406c3af0a4e12246c3940b1b260fb440691ff28324f5a8decd93237950663ab938aa65f2e147fd8bcaa3ff364c1d791bd9b0e169c544c01f0d7b1af431c480d803e1af42d3863903a6217442f86a5280e006a35ec19d039605ea1dcd20d06d50ebea36945d28322a241d7880d28b20ee435e83ed23fe11f44e08a03237a27f404f867928dd47fea0c94590cf216841f6912328e218dc3d78555265e0eec00d878713ee1bdc3868ddb10ae28ac7128d44901b102454443afa8ba50642d08a8907721af42308e4b18324b846c7862f013a270404f807d05560ebc89184cd09964334a3694750f061bdc2e7879b00461d5c3ad9153137e51a4a35880d182e08fc50791ff1c0e277aa3ac9fd013a027c1f687af28e634dc8a9546d881a2a22a35c7210f3608744068022a8bb2a241dc86bd07da364ca018c6b28d651b4a38885f0aaa006c33c8485013e) (q (ReplayFast.packedGroup 6 0x36c17d952f0ea2448c241848500f6149c2d08eb3298220ac2e787352a7154be17d80db2a6254bca9d553d8ef620aaa9dc5a12246120ca50807b0a4e4a4c35386a529823e7ca4b85cf01c21faca9cc83910c554de83a8bb4aa6b0cbc6b6882b041e28d2a99c3390676008aa98c0db090a54be2668ec6aa5b163c755552b82022df2a94cbc70ca22e7a080c10117713ace4148637073e3aca844c86d2111549e87e91baaa4b2ee45e38ba31d022dcaa91c1212451486e0498705243554867d8872eaa3f1a6c375551d8f7e31fc6a2551b8bde488aa8cca09140e323c643884f2a2e1efc5dc8b7d24022e6aa8bcbc1173a48045bf551595f248a41be4c77905e31dc82c551396b608045a2551181b2010aa87cb5f16a619445a753a1aa0e4e82a84c1d12a1154369cf8bccaa17377c5a95455a8aa2f32a84c1c90c69541e2c78b86aa0b1a7c6c794c70382540e40188050de154060cb8eb2a3d713fc8f5430d854a0c3416b54ffa59620328f4c4ff23d153f63428b52a9f70b4c1f554f989fe1a6c317480d8f06413440687f4a9ef18cc31b86a51dc153d61d194f3836a0592a6ac82906fe2be4a6a8044a9cf0ea41d282e3053d538e0b5807ea9bf319c52554d7905e12548a68a069173066c45c54d59052097c1bf54d396fa368c5b154c3905e381484a4f0b83463c2aa5cc0f114d1460e7f78ade90b34c9411644cf94d2064c649430ba30620ba179cdb31d9a2a12170c0d10085036e17d94d301b620942d084871b2601f43c39291042252ca080c6511735036e080949501b61a7ca508633099a132c17040db81b6534c08082fb10b21a6c185875f0ec251f426684cf05e6209c8e142f3a8fa5254a368d9328fa51b427c85cf29720bf4179828b298601fc119809d01a20df2a61c19f034610aaa5cd46d09f2532c3c182a5298551b63c082f90f0d0c2ea6981010616216434d80db292a0beca6a94b90ece1334240946d002e48a400c928f266208044f5832f057151b638687e729961e0c15294c30b9d216608094950c5e519c6c9430ba92a1a74a50862f0c6613342658d930dda0704a334101a9a6036c17d885929721d7ca6b830b0e161204a6f80a3014207440e381cd0fea538c7c98101203a21fc3c182cf059610c2080c0a100fe0ad4080946d0f05538e38a90970f063a6c1be54df81b6534c42c94b90ebe1334a6b830b0e163e6435880a509fe1e043c288270e2a3a5c15a82cf29be1724a6054dfa70e538c2e7836b0c76537a385cd87090e364c03d807d0c6e0e7c7cf801d1f321ac4261c785014a0ad2185c0db270e036ca69885929721d7c17d84cd29ae130c265947f0e16120435394e7061618ec955861d29e2537c86654f18fd63f12185c0db29a62164a5c875f099a130c265947f29ae1a9c17d870b0902173ca78807f05f651f43f5830b054a096418054f1820253bea6c94ed8fd653aea65809ca9cf539c2e494e99ade4aaaa73c5cf0206042c03f94d90fd6425c04e470b8d4e361c2438d9300f618dc759870aa9cb2e145a48dc5162d535e06d94d310b252e4a6b875f2416120426694bd0c7617249558d6f270e537ca71cbc717722e8c5e787b50d0a38daa70c233043552f631784ff0b9e519ca5e94db81421fd2a6bc0db29a62164a5c875f2416132c26182fb29ae19b4a6d54df905e282465e9233a9ba2a6491954dd96b6399c5a254dba8fe21a43f594db0e2a1dec31c949702ea026aa6dc8690fd651fc41594db26a30cec9a854dba45252baa6cd0cd26ff00649bf54d7a9a618cc31788592972036c3af84cd2416120426785cf28ce52f43bd81c903824f540ab906ca9731d547bd870d29aa448c24194a10f024a4c03d87e7039a525a42cd4d301b60bec3b3876109865354a5c885926b952e63b0870d27f252e4550941c90b31c347bd8a3f0d4e2164765878305ea36caa6ac70d1ef6361c2438d9300fa1e1c1cf92cb2521534e06d938a8e17470c38554cf8fde096c3a454c990d230a431754c584720d92a5cc333273530a62a78ee084170b3c1b540db81b60bec23094b9104a20a42d085a91b0e121c2428d9300fa1d343ad87810f0e3b0494887d3100e1f5410592cb18521a7ca524c29985210cc0f18f04a9731184a5c94c50a4e525424194850e9a30a429392e31b0e4aac18d948501b60beca648803085953262938d872556172484b94c90f06209c51a54c9859a217aa62d4b901b61184a64839f09f2364c8919485099a1d34a6288070efa534461494cf0b9d53460f391b6a99f042c08192e300fe506c04d54c581b653241cf91230e9a133427c94851b2652e423094c71b1e173c34f8c290216040ca624c2982622d745aa8b1d24762cd45ab83831851532606d82fb299252143ad807b00fa147ca5086371f3e036400e901d252153361e783a8a993036c17d94c90faa41349b4837ca993036ca5f84cb099a52e4a64848128ce173ca6084ff0d6221f48db94178abe505aa65c71525961e0aa64c4871b2601f431787810f0a1c5415a80a5062a503435853638e2a4d8aa63c16b02ea5316a5d807e985320c46148c78a98701fc15a81010139530631794b10c6d52fe89187650fa2388aa5ec63328ce405406994bba12e026aa5cc0db293f1f4c8ee53e19772368c5b940db85f61184a4f80db105216842d48d87090e1214a058d93099a) (ReplayFast.packedGroup 6 0x18ac1e083c3067e0aac7c9807f03da46da36ed2090c560ae48f583b1078e0aac158807f03462a34406945887630cfc1d8809d0db90e2e635839f0f024ae44ff89eb13fa1ebc1c552098c6e0ed43c342b9867a0ae2406c1d101c5132e353833f02f24724a2c43b984762b543c780db05f63064317863325be147c27f817705560ee4a4284cb077e0cf49b644cb855605dc60c8c2b05aa132c40687152839132e0bb920928f90ee611d80db0f1e4b7c1558ad505f61d841ef83bf1abe520440382d6855b2b044178a0f140e28444b88c25190e26ec47693cd109e2bb43c882eb0f4e211c0158aaf16da549c5ce423ba71608eca4285230eb60ab41dc867915aa547c0f98461063a4f0c9dd84cb2a3a20bc5078a0719f625c46128d1511da4f343c887a7155e2ecc5358b6d173a3c547f68da3202e032444044cba81a1ebc71b423b855a0a8c06d878f0772420431b8171073e19e456a951f067a2b0417d84610eca4eec9c683bf1e8608ec1538219277e01fc34d848109954e368408637277605c41cf833d08c20f7c03f84810cf20074a5b8ac109975174a48951928de4d921dcc0db2a3e0cf43c782fb077252fa180d48f109d0ab6a8f878f01b60beca7b81772716132c3ad9123271a00643f082ad04a60c4c18044cba7162b543b284cb29925264aa0c7e110e6526aa64c78f05f65322a8fc78f01b60beca2d90812a2f31ac5465509a10231ac99954bf8c5e18cc28f817100fd52f60bb83c6a93b1d343a794bea9070cfc41554759832507256ac78f15aa036ca0cc70d1d5d2b563c780db27161d3489182a30e9e31ac56a846122fd4e4e2a885550e912b563888ad4a71f1c449df82610031460619e90a68f1f036c17d88290b4216a46c991810b421e3ca0c8484a3033ad4825517f93fe27ac4e089bf272627e23c7c5a11b2616a441480db0f1e3ad4a1a4fb38cf2411a3c7c0db22fe1e3c2d0848700fa0a8c242875b048613346c9940b08c22b048c0938f289e3eca9c7cac1292251749b293cf139a32943c89516a6cb52745984fb39052209443e951f1f6546062d084850eb616a423089ff13d627049d989be8f1f45fc2d0878f1b26502c2d4882501b64604385938aa30316846c985a9104a4e2c75a946d28fe52f28bfc5a1090a1d346c985a9271e036a853c09d013e026ca28504990fa3e0279ed5291701130e03f83b987be4afa15cc2b3078d0a8e06d82fb0662542415185270b924aac9068f3d07710a8ea8485a101b60cc415182b9099a171c891848306d220ac635807d041e08f48bf89c085730a8c06d95090b42488c17d85cf0572448c08184c319653da65758aaf16da2ecc5358b1116563da48c042b98206042c15c4f97a14e1ffa15cc33109021d5caa042a381b654242d0833108c20a8c26685c7224631ac15c8c0b28721684198939a93bf0cc41ee8ede85730cc43b282b915820da410e823529050ae61988eb513fe27044e186f915da08741b442a381b654242d082fb0b9e042c08182b90546448c1cf8f970e9e52fc7578711013a277a7cbd5090b42173c08582fb01b60ae408182a326321d9a151c3310902483403f83bf19d60a9c15582a302ee277e501809f28e90ae606d95090b420bec91185cf0216040c15c89df0a3e4a4c79884810eca55141ee88c093bf0cc4906807f077e0a9c1559438857354242d085cf0206488c06d833105f6277c7cb874d2246130c15c4f9785f6036ca8489df0b42173c0818f9722461d9ca50839f0d3a1a6c82489f71382008c4fe93650f1627e43ff8780a0930cc4388823504ae4efa7cbc5a10b9e040c08583312a85277e2d085cf0206488caa389df22461d9402b94a1073e1a6c7cb809d2a293e5e11a801904a60c4c14549df8b42173caa381030216488c19884cb09021d6c7cb920d00fe0efc15582a713fe27e4a2d89df138626fc4fe8679070e4122aa3c10302165516198875f2a871204aa0d20d00fe0efc153941caa13361ca84551d97962f3c5dc8bc116e620bc380951caa7f19445bf550981b6121417d95090eb6121c03e953f19313ece00c93bf1f660bbc40b545da9221c84576945d17062f2c3288ba0a92352445d7553f86623ff41bb553b852e240aa84c0db1b2631ac9c7d38f2839513e0bb869f0c6950165d694a916f54efea0280189f2f1a749df47f58fa64df2385ceb5013e03863c0946d0fe9036e39a80db0e16513c070874b0ea64fe43a89123090601ec2938eb30ea61684a9885c7273628d2261d50902490386a2780db0e16168439a84c30eae522c891807b00fa149c3178637073e3e7c358801d01c202943ea95389dc302947cb44c3a89e1c2c39a8ee12246120c03d807d0a4e16843178637073e3e647cf86b1003a130c0705539856a1e12a98c5a12982173a770d44f0e6a036c3ae93f90e16120406d875d25c628e477085c925560db411b941ca97b026ca3e4ee18e1613342d085cf1dc21c2c24084cd0b42173c085807f0206513c39a94bd1f263e6484b549384ca0ddaa27c0db14aa1c2a9b6c09d28f91c2e39a80db090a1d5c3ae870b26da4fe2385c0db090a1d443ae8757090e01ec6c98d870e6a0bec9b6944f104a18bc31b870b2925513e03e8d9319660cbc1bb95091ffa513c7cc878127154db606d8485099a4642770c5a129824db477080a3284954be2fd91908e6b))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec601285270546121c2d3830f241619a403f8d931ab252249c580250a4e0a8c24385a7061e482c334807f05f64b0c18d887d08594e865e28b8127ca324a91fcb790ad22d8a83dc8751afd0ec62bd948c85470c3c17d82a320f60c3c0128665247e19b42d083b101b6007c227845308fa18e40bd80a301c24ec21d8c025247e0bec9c592ab07620aac5f7523f85460c3c01285270eae1d6444b91230cca19b42d082fb0c7248fc7579231294548fe1518757224616841878639004a149c44b948b25560bec5ea8bef28da1f5440382cf003645fe0e0842a8547009429382fb05461d7c23e80db27164aac8bf923ea50b4ecc5cc523fa5560aaca4486250d9d0a8e17d82a3061e4792151c02505f60a8c3af847d01b60ec49c5520984a653821d8d2ab076245fe4138715195605e4a0e43b1a9120aac31284ff285232ac1d883c2855b18e4a148cab067e4f4a151c0250cca4aac31d82fb08c20a8c227845308fa45fc9dd951d278620bc5078a07184a321c9e68791173a1a141568d3aa2ff0c6c5f78ec1059e10b2151c0252556149c17d846101b60a8ca4292c3047e0cdc1e083bf02f20a9c8bf423fa5860aac1c5823f23d147ae95587870c4a4f7a8f4c31b25860b5a657c75109111cd65968bc717562d6c5a28b1304520e0452846cfa5860f0a366c6cd17511b2e6a7849525090c3e18786a70d4a1b2c012861d0a4e1cd46ac84870d9e006a39ac6cb061e009495586a70d4a0bec30f861d195e1cd400d94f1271532be6558827101b52249c546cda7923aaa187c6cb061e0094293880d1dc21b346ac84890ea251ac9c546cd8d964e2c406802525561b3422982fb17de47a416782cb0d62071c21546cd804a187c17d86cc901b1b2c012861d292a114c96386cfa8da4e2a366c0db285232ac19f8f928d970c3c01285270eae12242e18ec4861f32bc9c580250a4e48fc1878caf101a19e431d86cb0d4a1a9ca2192088d9711849d0932f091252443a687912a324f1a187d23f195e009431d84611b820094293866900fe1b3c36586cd101a4b1c91f8caf0c760bec230830f102e1ebc34e869f0cf24cbc9dd884f145232f442483c923d548fe657938b195e0094a2d880d0cca19b429382fb247e1a94a4c94432a8148fe23e923f0e9e508c9718a371f6a51761978edea8b70bec012861f25564f7e19b8caa855b4eeca8e93c3055a4f62657c80d08a6009430e846117aa47a4a3687af258e006c9ef8caea8af521c5e64caf8d4e19e431d93a1109e32bc51553df901a009430e845328da47a400d86a7038e4b1c5f782fb25560b3c16593df287321fc21853df901a009430e845328da47a400d8bef25560b2c16781c705f63b04218480d804a0bec06d880d0a4e121c30f92ab0cca50a4655833f27bd50a619e82a7078d4f7e04e94991f25203601282fb01b60cdc30f83c705564aac6c34025804a169c227880d0c5d4f5e9cb93b38f222e729c7c5f524454e362f692bea6db08e49ef52c78d361a7c00d5001a60e2da2406c025089e2034229821927153e7ea9f8b9c901b0094227880d2002169c00f82fb10f218dc45c8f9ea003009422785a7200218ba95fd2c70dd94ae610e885ea47f11849dd867927ae4f0ca53951d105e0ab45048cbd0a362122800c02508a6113c10c938b20021a743529443004a169c227839f2413550400d5001804a113c229821927160bec012880d0b4e113c1cf8637003e40047cf8197146e47ae43e869b08620c5400d5081967208a45904f3586aa0932635d4cf0ecd30ae3e689e7202d2b562c78da2937f2cfc91f8b48901b515c012478f8f224e5211dc5470aaa205a10cc5a7073e47aca36801a804b00943c7823b043218bc28f948b27151dfe5d58bb1279a43045cc46dd97662f0c5b68b9d177a523c315d0c11a890ece4358efa843308ec17d80db0f1e086431590810c6e0ecc757821506ed18ae8408c6b2871086611d80250f1e036c17d821928b652fc19e92be877350a4501421987720864a8443b98772086619e83bf04323aba265d23f167d0ee63a587171d5d08ee012878f01b60bec1dc823b183218bc31992df185605dc16a84cb2a7a21a2265c51f291613fc06d84cb0e2a4e3ca7f44cb8a3e522ca0e423b85f6036c75b823b0772132c17d80db1d6e3cd417d80db1d6e00943c7854d1c6a448c3a883b110550ee63c780db05f60ee496f82ab17f90ee61dc82fb01b60e2c3158f3487730bec06d838b0477009406d8757224631ac4e08759137e1d2c4e18461054627ac1148c79138a321c04f809d008601143c794a10cf20e7ca45807d00f60bec3bf402584762b543c780db05f60ee475b8025101a1b7471a8c6b073e0274825c09f28f91b76904851f1d6e1b74265c4cb2839203601282fb01b608ec1dc8eb7101a3cd6635941c901b08ec01282fb01b60ee475b862b8c560f0419f941c804b009417d80db04760ee475b878f10193ade75a862b0571203640688271c6a31ac8254e35904e18ac75b480da412147c904862b066e0f1c15583e100fd009611d80db05f60e2c01294850a3e545a3bfc77f0feb209c1bf477f8fea4df471a933087170cf479a4025877208ec06d82a305f6118401286f7104e0efc1e08f6f0efe05e495c89ff13d64ecc4e0402595aa1d9426683b904761e3c06d82a305f6009433c838b0a3e) (ReplayFast.packedGroup 6 0x2b8c53187690c12477c4288cf50f961a642c792b511762254192832712fe019c444806907aa089446194ff1091019e34c8cbd191e550c033865908d1477e426872d0e56092424b91de917b1d943fc88bd26062ea4a9395512a7e281c6439555178154fe5958831070e54fc58855559766213c3e58d4b14d62abc57584ad142233ec4dd87a7054647ac5ce8ebb0f4a554e0358bf5130e2f742b681b10d8947ae2d085eb23d555465958bb317522b04aa840b7859a02daaa8c82f140e321c5bf8bc110a60fb45358aaf15d60d045048a07142233ec65e8d1513761e94aa58b9d10fa55441c38b110bf207bc8db842f0cce4b8aaa8caeb155e29ac6a58853109e1f2caa7d095256a163c0dc80c70bbe55360498d8d129a0ca41f9554b8ca23aec7ab92b71091549e9818bb317522b043b2882f1412281c6438bc12a4e283c61282970f4e32f46478a6b155e2bac5bf87a52a8e29ac5578aeb109a1cacaa4c53b2a85551e67a95438d322f745fa95178cb6449c4245303a6064f2e5d3879117714c0e9e593032a8a545caa155458f7e38daaa1cd73158220bc6848cf3141e281c6128c871bb2378425887bf037a14ec4ed8249007a024c4a683f30bae2674195839b1f62110461755178f222bda9e5cb270f7e22f43b293cb2a2e0e1c586953f854652faa8bd0470cf24e049cb53cb8f7e12b49e58387161a20bc5038c87109e19e49cb945990fa50160f78d7aa7972dec5538ae314c61efc5608831208e28245078a07191e30946438de10f8644dc258859f037a2574802899d1b1a2dec5d7800b018237bca0293618cb211da98fc229070620c45048d090e4211ac5078c2519a632748ef4cdf870622dc4ee87ad00ca4ac41938cdea3bf0e0c4188a0f184a44dc395872d140e321c504904710a214ec0de859f1f6240148ef48bd917a2aec57b8bb9175e2f04598944516920e0c418904726c2283c5038249184a321ca8b8de0917b2b043b284ad117a16b498f8aeb14d62ea45d98b43165608a41c187a70f4a20c40128a09141e281c6848cbd1a22334c6128d152796297464e8b592a321ebca939459173a3d9403590392a7b258423a54598b4221f42c185eb0cca53448db940d23ea17340f681ef062a516408655278cf21a149c08b9caa3f19948fa55199062281c6438a0f184a411c39588510b3e10e44ae8474a45b261c916531fa63e2b043c887bf15c62a9c5938b3f070620c48238a0f140e30946438de10f86545e258853b2a1306f402c894a917b2b04a848aeb155e29ac5d48b4316562dfc1c1822910621e9c3d28a091a124f2c23592b5064a0c9c7238be885430e0c3288f65215622cc457891b11120a8445e505d8f924172a84d31f15821e443df8a6315c62c9c59f8b7b070620bc95a858f208e283c503832719da1a646128dd91bc2125c7d854ff8b6a0d7a728ce511771203e43e8581101e15ec971932b085953de9958378a99f040c8d454c98cb619646de54bf8be62f42a5bc11f008552b6381872a97a316845e84fc999f60f3c7e45109a9164aac88454398b42042ca1c54a782de18caa4cc895130e52627e4c93d14560e8c7e48850a437039c7d84dff892a283c6128dff1a8a1cc41f783f12435528e1e78323074552761c18387160145a61249168a93312ec25e85110add1de62d086652a350e4e1e883d307261de48105495a5864cde19b9336a9174aac6c7548796e62d8c3288b66a90b516460c54818d4a499aa37c49516e551ae3ef8816a8b715d440b52c588164b12720c33f1c81510e19b83c4a8734aac2e954298c6618bc0b884f500fd508e0bc8c1919560f0431c92ab237a069c2908676a81746f426853df8dd6109c37644d18de2134437753d3867e27fa8a9c01722a54f262d385a901354e862c78e88a4fb0fb43d78dfea46f1f5c88b4f4ba31e3d2a8dec6672379482e27f87d50f0147ae33285ca9b830f544244d938b96174c08486069b0f1f2c45b4d5999564aaa48ec8b7123a0c22657c7bf1ced22f619282471179203627d801a8fdb01f491b444f8d0a2802187c1ef257d0bee6768edc855b05e45f240db8af6157a012c2a301b61d440128527195e19b42d09123061e18e41568483003e05ec0e092ab05f6113c5f782cf059610aa227c74b2715036e17d82a3061e113c9ae886918521ce43f6927d004a203406d85a7003618e40e48a74912f4b8c16b480d890e361c2d0863902ee51da243c5a7003605dc31c444f85460c3c01285270c760bec15680db003e169c2278639033a05ec03f81c1090e2fbca4e82cf059620343329438901b118499793a10f3651a2243c5270b4e113c31c819d003e05ec0e0863b090e19949c5874f28464b8c51b448788c212243a68dc0855b009418782fb090e1684955880d0c4a32ac156882723d5203624385a105460c3c01292ab0c7205e444b880d08a61c343889332912f121c2d082a3004a149c3a688971d5d121e012852705460c3c6c98d590912121c3a685a7241547ae15591eaa78f3fec5be4e0b976e2cbc5d68e0b168d4ec605094aca417482c334880d00fd0a8e15180250a4e121c2d3801f09121334a058d93061e482c31c8669278e4ec40bd81c110ea1bca9e3c0250a4e0a8c24385a7061e482c3348d930c72007c24484cd281635649d8817b0146070437993c71d8203829e3c87d2715)) (q (ReplayFast.packedGroup 6 0x1a6c4278ddb0f5e526a8a8c01722a1556615587850c4a0f12aaac6c10d7e06c445b89830a2a15b28e9c57f0a51301e03388bd0eca12b43fc8c0714c62b8c5538baf23a62e649ca882f1412281c5088cfb1d7632f464389bb1092213c6a586bf05921f2c28a9552980f019c45e8765095a1fe46038a4715162b1c59891d3164a551e4178a0f140e284467d8ebb0f4a309464389bb052e352c3d39552a3a734d443e8583019e213c42987af07da51949b081ed0d3e1a6c21983152a29301e03391d3180e4df67169182980f474c0338765095a1fe46038a9b170a295c5bc882f141e281c5088cfb0f4a309464389bb1d761e9ca058d4b2aa54cbe6a5902110a54c0e8a29020980f20bcaa383870706474c37c8067117a1d945048a0f140e284467d8d09197a309464389bb19e60a8c93c884f10a61ebc1f6930300f601f428384f90afe4df429488270e2a1c4c31d823d180e2d2458b8a03023e32ca603d54b1092301c59e530380ce551c1c191d3117a1d943fc8a07190e214c1f68d4b141e3094a0586f924f228444dd84ad2aaa2e8c5a4930325c62d7c51b932f1ec2075445b86c52aaf260c2b65555940e321c42983ed141e3094a0586f924f228246848cf3142226ec68a8cbd19f61e94aa58b3d2566163c84a85df16a626740dc80c706523632aa3c6f900ce20c48238a09141e281c3e487cb1a1230946438d1519e649e4aa35551a5860ac46af436b81a60daaaa7cb532a934084a9fc65b2279474e03388bd0eca160c06791d3070e54fc34f869b1a6a21f42c1884f10a61ebc1f694650cd207b48db84330bf20c54883553f8b06033c4178a07190e54fc42751d3917a1d942c180cf0df2019c4188a09141e281c6848c25190e33cc93c91d3208e352c42995490f5e2e143d287a710fa51940c09021169e05c4a4a52b3a5c60cc49598be4aa9320c45078c2528161be493c8a091a1233cc5038d15190e352caa3d54f10a5474e4188a071a2a283c66980ab015e2b5c13e858f23a6411aa9fc7af26c1549e1e092b3877e05c495951b585761eb2033c8bd0eca019c5dc882f236a4eaaa8cd0b510a20b7417382769ba3088438f85bf192606446e851b58cf208965038c87141232f42c180cf10fa4d843d788070faa1f5c4288ddb07da079c21891b50de1033e01291de80cf019c0678b31164220bc5038c87141e309414b8a090f4a32f46478ac71516291c3d38a14819f20bc0678067044a1d92a84c983031a52962b686c6844b1fe49d78a11137608945048d090f4e1e945078c2528161be493c8cf3142226ec65e84ad294a2de4344868b17ba22dc5fa89830cae15b442494ff831a1b1aa52ca091a121e9c3d28a0f184a502c37c927919e6281c6438cbd191e28568b4954694271c4c50a4225816202b456b8adf0ca21b1a067c82f0eca160c0338679117a283c66982a3019e477c509822510fa4b8c9b088070faa1f5c866946983ce10d2a05c2490f96464a997cb8508e6146c99742258b06477ca0582249427160ca34838714262b0aa34d2b92171502e5038c870f4e45a442887af0cf24d862c1887d0abe4c7e03f81ed28154c0e971832f07ee485c1df92b3855601fa8efc4f919bf199c294422594121e945038c87141e309414b8d090f4e33cc37c8cdf140e321c42887af19ea2b5c5078c2524f2160c34c8bdd17ea060443e855f237a089266fcad70df2283c612927914123424679884d037a44dc395853b012636342eb894d133a0cac1f940cf8df2283c6129279141234246798cd31a221da43fc90ab019e2d245c2936507064c7c64e87210f921464235869919bd033e37c8a0f184a49e48ef80cea4f300fc01e872ea3bf281c6438a091a121e9c8b48cf50f4a283c612829719e632f46479542a2d31be45048d090f4a281c6438a0f184a0a5c6798cbd191e21348c9872b007a5522855cacb07064592067ca07190e283c6128297141234246698d110b061be433c84ad1672420456b838314ba1e943908b4f2a321ebc43e940d0abe0c0c8de940b04ee4b7c60c81ef048a4352033c8bd0eca2e9c0338b2680d31c5419e838b241648dc1e281cb0031019e4178a07190e2ebc0338b7b154e2b8c5318a09191e32f406786f7103a42ac0348b99272a1a2434588490b6e16e45ee82c90a3249e2034c6f721561c14381881d0d32004c03450ab85b21f2c42883ed07de2d545f2817724165452034c58316f62a9c5718a630cf212b445d816712be2224034847714d203a485540cf819e4e5a855cb0d142717e493640cf895a298c5718aa716f6033c42887cb19ea160c504867902ce0aec8de887d281652940f6822580fe13e42944167997a323c5bd8aa715c6298caa186590a3251a2067ca0f184a2824647884d037a44dc396872b0492167c4ae90051b1a125c4ce80c11bde4d845344067975e2dec5538ae314c62cfc1c1882f1412323c65e8067103a1c0c3828ebd019e4e5485588490b6e22241ea92b2819f20bc5048cbd1d7a1c14381881f103a1bdc5078c2519a6323c5098383154e2b8c5318679095a18248ef884d00b206f4009950904920b748b4873104ee08942ee80cf114636f402786591b59033e471888102ce033a75ec3d71d79477e4288fc90f5e2d5443e87830556502c0f6937c80cf2dec4178a071a2a283c6128a091a2232f45088383154e) (q (ReplayFast.packedGroup 6 0x550a93ec2b3057249f43c152e18df222f4155831917de28da963c71504660cf49cc51df8e2a48dc00c4a37a58628dc3014f5d809a145425f4e0b8bb628de16b8e41043a08cc6bc89f6887b009421e88bd8b02477a21ec43d050e483a112c3e30632089221ec331241a089403f91bd02e2392c60c83c505663d721d6c04518a50896155823905ad080e0d786c2802300445d68bcb1f5a00445e58025165e2eb43b28203168e08a411285a1146e0eb45ae8131079e0c8c2f58665117a173451580e512520d721d6c7650022080c5d68b47044a28dca8485ad17962edc37c8af314e612b462092c317420eb45158a29139232f470587a71eca1e94035896108ea10f44a9832107ee549a6f6c3370b4237b411f90070faa1f5c8a981771956522a803ceb713fe3eae3898ed09bdb102c204915309fe1f541dbc3b70f09310601291ea946f19e49c0950c844b00441018b4717962eb45db8b2f15e62adc5398765095a1fe45c18225146e2e8432887a50f4e37b44c68d531c4a502c2c7925d1fd6177c6028c4110a606e46c64eb78e2a3eaa6f6c9b7143e28ac7b28d4b109e01ac5fa87cb130e2f742b68c4b83621b0a51bc2030eca00441128b83168e2f2c5d68b2f0b1e22f43d387a5146d22f642988bd00b22d7251bcb47175a2edc37c8af3156e29cc5158a29139231044a98cbd1c160c9c75e9006917b160c06792c3109e214c3d783ed281a4d8475b9527062a4b1c9e94225844a543211fc33f2845089633c8b4717962cbc2c180cf10fa4d8498f87af0faa1f5c112915316ba079c1e7805909a235ec31d8c4a844b0e9c11f420380222f2c0128bad176e1be45978af3156e29cc3b284ad0ff2080ca8494bf23d62c545d0822516ba22f451b8a2b145228bc7128cbd13761e9ca05914518361e94603c06b17ea261c6034c1b8f9212643954c0797ba15b46f64a37a5c6214c1f6832f1f7628dc1b381f103864fd49d848bda3d65432112d5090662483495983a709fe1f541129470840700445e58bad176e1d945c188bd04062d746038ba10f4e2bcc53984ad0ff249746a58ba10f4a19445798ab714e6213c42987cb260628844dd9554980f00443b288bd2a19080e19883dd2a1a301c9598be5077e13e4101817705621c4c905801a980f2e845c18bcb15e629cc3fc83ed24ba214a45ec58310fa22f434f869b22a61f5ca4d48bd8b06033c971887d263e4d8418d87d50fae51a48a943a7881610248a942039d6a05e44ff406792761e9c4598bf512362f740db83a704060e92008cc1b164e019c45e87652ab6004459f813107062d544188a07190e0eb460d8b2700222cfc1c18831140e321c45e80672ab604c45aa87652a1219e460387af10a20fb411f90b1a5564b82008cc1b117a019caad8b99175e00945d38aa715c6298c3b29509105e28245038a1119f632f464389bb272e3aec6a5885307da4acc5aa8f570c7619548d4930300224fd415d823ca1570aa4a0d4c1ba1621d9445e80672a12556c60d8b29215604c45a08b57070620c45038c87075942ae5dc8b9b14ce2aac57380251ae652fc65e8b0f070e20c48238a07142233ec3d78c8713763aec42983ed25662d5c7ab832f25c618ec51b8fbb1f6a4fca60dc7f90eca22f4033950921620094aad8c1b16622c948558131163a46d696183f72ab10eb642788530f5e0fb41d650ab958e2a2c52384ad105e283c5038a1119f63aec3d28c25190e26ec14b8d4b2aa60aeca1c807e98371fe43b288bd00ce542485880252ab646d441781310ff254242568a09141e281c6888cd3190e42ac42788530f5e0fb460d83ad27de283c612940b0df249e45048d0919e6558a1d6d5092586549c1d6823f0716209c19f92e10f0214047c94c1b967a2d4c11483832586549c1d68321183646a28dac4ad105e4b8c37c87691412283c5038a111a12309464389bb19e649e4a058d4b10a60fb4959956115ee2e8c5af90fb065e268c51b8fbb03aa01fc8bc91b4aac3281c64388531a9628444dd87a50f4e55848c195638f4e1e945038c871a9628444dd8cfb1d76554aab0c3ed25662b7c5a990210302004403f8a39059a08dc5f78a00aabf3d94481555d8c764aac42482ab0792357aaadc02523d61d92858c765117a019ca8490b10cf24e049d5550989f215fc240866b0a5142c63b280670cf24e048588685164942c669a882f004a1be43b288bd00ce19e49c087f91412283c5038d09184a33cc93c940b2ab642c442691370e5654243428adeaa1314ec0de8093129a0fcc2eb892306563632858c6f9141e309493c8a091a1233cc6698cbd10a242c409893ef21562cd45a987a71eca1a2c82e50b190a21ebc5078c2528161be493c8a091a1233cc50889bb0cf24fcc31d92ab05764ebc85880b1015a1b1c56f50b199ea32f425687a5109242c43458bdd116e54245fa50b196a60f4c5fa90b0aab74b0c60387af10a20fb4aacc3372a4d301e9618679180e0eb4970831b0556425ca1f43ada5864aac112823f06360eb29f9cd8f1c96533c8d494c727e53696906833107da549a603c679241a0cc41128e4b1b4a4b8484b844e844b55649554067917a1d940338c07174e2ee45be8a6715562b9c25687f9044a20bc5cd8101140e284467d8c8713763aec427885321461e943d382eb2aa50896417887d0b06281c1128c870d3e) (ReplayFast.packedGroup 6 0x43416b8a09197a4c6c33c863b1386212419a83c9263e13e4943531f866a16a431c80d306cd02a610e80a8a6370084389931a938704345048cbd0c762124008875b06820b5c963931f07a61e9416483c926c21a2434589c3066640a24e1ca07190e283c61289c3006e269c4a7953aa6c32d9c52f8b7915be2a8c50084711b7a07cc8338c92a63f1e945048c8f169a2d3c5278acf08e216fc0c892b6a58f009433c88bd237a01fc96392e18b52529a963c679237a392c01288bd00fe1d6c95d8803a58e200c40286eb0de207ac30252c78e2a482c19982350eb6532c0f092bf0c0a04141b452bb940e321c5078c25141232f46478a05138600dc4fb89a7129e11c437c87a5052e1a5c57682c72a85225e3eb94ca889f21f412742d7804a04343b4867900221fe415d82d714c62b8c5d78b5525762e64344882f1412281c65e8c87228a113c44b8b3f1cce19548cb489796aa2a9c5718a6300fa0aec44b863b0caa4fcc98192e0912f08e444b444f96aa2ebc9ca844f1cce2cfa95dcb5515c6298c15d87690ff20dac5bd882f141232f495d8b3f1cce3af432c9196a5770dac6c5c31900f208e4186863b1c1e21f412791e906da49dc08742d7821a19e416b836b1b164eba93ec3ed203937d638985011bea117a6c5c679021a0b5c01280111b16363c7ae91df81a646a27aecd8f1c960c6403c807d02f6531c0e581c1100610ca6c5c679021a0b5c1b582bb002218ec6c5882f1412283c5038cbd184a321c51bc8490f4a3a14344868b146e399c1e98b411596292c547953a946f293c51b4e8596a6399c59e4a37966a2a4c5678a3716ad362e4178a09197a08e431d88979c1e374a1b5c5a100fa19941ba8e4b2a0a509494c42d7821a19e41b593af002220bc5038a09197a1fb47258079089e225c16b85a90c6648c40ba8ef71f09225e38a82a9212e482c3eb801926a24c7a227c7ed1c96004418c807d0472113c2d4863302ea3e141528896889f113c95e871505520ccc98f444f8472383c119844e93d7419c4ee436b86d60434008882f1b1601e433c8a0713d616a431994f9246205d477b949693d719e4725807910fa0b5c38a9097241620143eb86f103ce006216bc9eb013626f44e1832302f61be4491858d0c6508ce11982a905ad362e33c830d84720c6403c807d10fa4b8c70591e9061a0db47c2810e86d70aec086876900221d6c13487f90c760dac4f08e851b15278653b8abb17722dcc5c28b490df211c46bc882f1926088c5048a0f0b2a164c4449067191e25c44f088a30b7e1eb40788f5c9b1718ec18c8679109221f41e48d8b0e26140435e920b28da10c40f3801a9b1718ec18c8d8b03ce1b8c93b940d23be1f543eb80189b170c6431d887d1b1549de0f386e3257650328f4c1ef0869477e4de8e6713d50dae74280110eb639b411c83191c1e0dac16b8713054a482c705801a9cdb2dcc5c284711ff50dae11c83190cf2383c16b82a9054a113c2d4836b0c7213fc00b8e0b90fa079c127436b866a0daa227c041008a0a2a086c10d002219e4012882f089e4e5a6adc4f91d69113e5038c87141232f45d79237117a113c8de807f18324b7c0b8927d1381113e91b82ab24ee113c31d8c190c6653e44e0817723bd113e42483c923d2390411989c0821b19e491b8011089e168408690b10556356c5dc882f141232f4705863b1832363c31789c302ee13fc8ef4e0b80fa21241e491e91c8208cc4e14d5b8cf242c415592c70cf242c411282ab057648dc6ad83df1c81356e50089eb006e253c4d38a030d121a2c4178a09141e281c65e87a5184a321c51bcf652a7504362d08679246e19941ba8c1925be05c433285a1044a0c6401288bd10fa0f7c21a81ef021a4a62227c0110eb6382c4178a091a12323c65e844f16d62df45dc810108e221242db85bf079203942d9821d06a639b45a0444f80221d6c33c8e0b105e28246848c8f197a283c6128a37140e321c91b86f924f2113c6ad92df24ee0acc9b052bd940a19445005277905220943c187870f5e18b442883ed078d356e4178a0f184a1be493c8679246e356c15982b126c249dc33b84f90c7205e495e8a8ca6c316a49d789eb140a4a845005277834a05c431c84ff24ee498619f942324c2005a6adc82f141e309437c92790cf248dc6ad867709f23ad43c388250c7205e493bc9eb140a28049508a029ab705c40d39442889f00443ad86791c1620bc5048d09191e32f451b92371ab6306496f882524ee0acc2275277a4ee13e43c352378e2614049059237090d356e008831d0df200443ad86791c1620bc5048d09191e32f451b8a07190e180c1ee936105664e0427c93990b52356a9ccc9f700820114a138d78a7030f741989287a50e01fa9b0c33124ee0efc27c83ed0f0a4b863d78850a4ef0cc493b807e946f1fb418c82251c9628dc5b58b7d177204045a084710b6e21242df83530b6528de155807d0df228da705c0250cf200443ad88bd25c220bc70591bd00fe392c60c92df02e2270c93ec82524f9382e5be8b6b177211c4155831917de382c60c92c713854c7e12a94e09c170aac5f7882f1412323c31d85b7103a382a970c025117a19e4008875b0df24b848de807f1c96306496f8171104a16344178a09141e281c6848c8f197a30946438cf324f249f44d38a03140a1e9c3d2829719da)))) (q (q (ReplayFast.packedGroup 6 0x2dec4178a09140e284467d8cbd190e26ec42983ed2566141c01288bd2a962e620e2c011038a083430142d7905e281c64382a310a622f46d2420d8df20cc46bc81f5843a24e20e2c011021a1d6c4178ad3152e1fe45078a071422309464389bb05460a5c6a5885307da4acc45e816fa90e55545b3410d821a2eb45e58fad021a19e40e285a1041a07d4955948b1c9618bc27c807f02d605bc44b89fe83eb19e40fa420d8cf237b20fac36b2a1907160868bcb175a2edc008875b16e22e0c0e281f5168e1e9c5398ab715e62d7419186f9041a287c4e4898d12a61e9462185950b26088c44488af0cb603cc756420d96ba0c8c1e784710df2212432c820d0e4227144e78923125e16c41ae420d95e63af45398dbd1226238c19183cf08e21da437c8ab70c1210f4111898920ce254c49e94e7036e427c0b241f5821a1824008826914e62adc5798bb7175a1d6c5b88bcb170607145ae834103ea2e8433c820d26360b5a0fac4710df21e9432887a70756361c50f8a19139226347128c6f03e90eae23886f9145628a44e4898d1c4a24ec0facc4303ea16da16bc025237a14da106c10d038a2f2ca8682bb06822d74008875b16e22eb45c18471176e1be45798ab714e619e413486091b16287c50c89c9131a389463787a5188607d42db89530cb60ca442c41f591f6164c0fa81f72326213429f92d3036e0eaa0e2c10d17062f2c008875b16e22eb45db8af3156e29cc33c82d7168e08345d08dff0389083623886f90d121a2c3d28651041a1e9c50f89c9131a2faa106c6f90f4e3af46de88b70f9639b44e98a29041939b62388d09191e2faa0e2d237004a22f48de807f25be30640b8882513fe0ae41598897038a540c3c14dffa46e004418c83df10050b5e008810d05ad361e344868b228a4c0c6de8d8710a1200e1558e41046627fa29bc8bd00fe200c97089fe887b11c437c8ebd044636f4833897712460c9c440848f117e14dc27642d78cf210f4a8641e1821e0db2086c0110eb609a4304810d158207845718aa7174e4f045b482d7175107860868ac100221d6c134860903c22aec57b8bb917822dcca2282d7905e28245078a0713b630946438dd91bc212c4173853b0b3e123c0de88bb12f20d5427481fd0499078616b810d002207844174a158b42172a0f0cac103c1270e5a183cf16b10786151875b0c1207846ff89c30f221d6c3d3831d1429270e955943900fe1e443d3831d299e19e43ad89c3046a0a0c4fc84f50c6a48c46294dff8eb60a8c0f0860905760c647368791142b281c6438a0f184a282465e8aeb155e29ac5d98b6d16b22d0c3d28297142a282465e8e6706460f3c3d28a6b15d624ec68885ad0d6a37fc8ad880b19b206241c283a516220fb41b84e6d857608e43c889c3940e321c5078c25141232f45758aaf14d62ecc5ac87a5052e270c9d986890d16451448149c396da2ecc5078c250ef2015c24a8f331a8d07865038c87141e30945048cbd0b4219e43c88aeb155e29ac5d98b6d0f4a0a5c0f092ab29163064317942902e205dc4fc807f0a3a13c400c831304a6270c5a187a7142a37fe5078c25281a28de3d78d44938708d48d4810900ae0a2a0f0c79103c20aec5038c87141e30945048d11197a2bac5578a6b17662db45a187a5052e270c50ad3b30d121a2caaf49c3968629ac5578aeb06320aec13483df10fa47a458883850d2e1a6424a88bb116e351c1aa8dbd07ae476c12642d7821a00443ad82d7174e4f045b48ba9105e283c6128d4e85af043456080110eb620bc5078a07138630946438a7715762bdc5dc8bc116e62e146ec8de1096235e423887930f2a0b5a4e1cf3b0f2228243d28a07190e283c6128cbd191e2bac5578a6b17662db414b8d79058e285216bc2e703ea288c2cf9005099d078611c807d241d0436086867905ae4c6c0f089c30b424aac51b948a938704340f08b55175e00443ad8b69174e2a9c571826916f620bc50389c3167e0c8c34b858f12461bdc7e4884d1bfd270e0f0810d05ae4c6c33c801113864e5a51bc62f09f201fc0b5816f112e27024e1c025117a46f403f880325c22702401c75b1005078616b8025021a1da433c80110eb609a43fc822d03c229dc55d8bb916e62e145af86f91af220bc50382c713860d04191822313c2248c833851b13ba1eb24e1cb8516e62ee437c8d79105e28241638a0f184a24ec647847116be2bdc55d8a770ed21fe430489c317461a2434583ab1fd2133c82b43ab9042165447d81f503ee464c42687cb07560e8c45881872209270e5c28b7317721be46bc82c715ee29dc3b487f9117a39b403f851b0302415a116c5a12556522c31784f9202a46a20f0c82f021a0b5c98d867900221d6c1348a09141e281c65e8c25190e270c0f08a370c76543c96e8a07190e283c6128a09197a4af438a8897035208b434491450ca219545be8a9b15ae295c14b88b71d4108b65048b9b16f22b7c11683230f4e45a47e44a3790920b2451b41e1a636009433c88bd237a01fc97086792576225c0f0816b257e18cc4148f030c0928063d3954293870b5c086867900224b1c4e18a0125bb16a4319862f02de4b72500c75b0682282498d82690d0a08b244bc7152416225c00c422d9a122e6c5b38a5f16f22b7c5518a010df21e9423881f318861e9c11688fb11fe4a1e26788b29387) (ReplayFast.packedGroup 6 0x179a401c4950c764aac15d8803145628a45178d531c4a32f44dd914f0bce212436087cb035a46ea401c4950df239d442788531ec21f2c1d388b1132e26d446a90430d8244940ec902081330ce404c43a7997a1e9429b4225838a08345d080110eb62dc40868bcb176e2eb437c8e7515e62adc539816f0b4208945158a291aa6389465e82a30f4a23ec1d38d93229e368c7f68b470f96166c7b287a7115e36f444488b703e606a44ff94851dc230621d3c63b2556212418c83c91005089610681c502de168408680110eb6213c42987af07da401c0bc833f047e32ac77092ab290a0a8c0e88c970c0e2852106c0110eb607145b8810d17962edc5d686f915e629cc0b785ad0c121ad40678495041a2d744628a2b1452354c7128cbd12760a8c3d28d471a8a09143d787a71016368c2f38b47280e208408a915b0312319462e420d80221d6c0e28b71176e05bc24a86650b4253e4067810d175a0a8c1128a2b1aa638946a382450bce04541d3837c838b071408680110eb62da45d384951e2a20bc08a8a0f140e30946438d1510a6368c1f6881d12721cba0e2cd35041a0714086884f10a60bac45e882f1412283c5038a11197a25c468a89bb2306273c5558a6717722d5c5cd8f61228a1e9c8218edd226614f47f98d19025e179a4e7ca0f184a214c1f684951e2a268e7938d46927309141be48bd821a214c42787af00220fb445e48c590a60fb442787af1179202e33285a10b9646a4085807f27e60c64368420d9a6a23140b7810d002208345dc86f9105e283c61282a311f6213c42987af07da3adc5018179067e32ac955880a91f716846fa420d82de0434008882f14120a8c106480b8b421d6c18e880b142a181c961842b029a46a2106c85307da213c3d78cbd2aba168418e820d101713e494985290f0a0ed4405842c918b05bc08680111a6a2312112c6650449231633282a3019e089642788530f5e0fb41128a148dcf02c405584950979071608680110eb62dcc0e286e71a6a2cdc5a68b6b15a62a5c52987691a96268a373c75b169a2dac5698a9714a635c44db8a1f14561e9c6a5885307da0b5c5b39145260619547ab41c580221d6c5b98b6b02de04343fc81c5166e1b9c5b3882f1412281c65e87a5190e1e9c7b28a5315a62d9c54b8d4b109e1f2c4178d212aa51b9e06791b487574b0ca934225863a21f496184310dce505a0e2c5a10eb6089495581c5019e00946c941c580fe0a8ca1c416f8ed20434008875b0c1205bc5398ab715e62edc5d68b7117962e0c37c8e75038a2d1c1568997075522f618e875b019e21f4219842d03da079c0f7807f28ca015c16a857b0516096457c43ab97062b545b842ad88e21be46848cbd18861e943d38ebd044636f4457897720ce13b44ce83271112123c46241c597962e0c3ad8b71038a0eac5c186f916ba1d6c5b88e75197a1e943d382ad15e62adc539885307da4c0c16b8ba08757265c56a41c58eb62dc40e282ad9456354c56a41c5909e214c3d783ed055a401a0b7c769021a00443ad82690ff2071447d816f07561da447d86f9117a29dc55d8b73170a2d7c5a48d79058e0c8c417822313c2282428d899d13d61eb245ec6f90ed224e473a88bd15362b5c52b8b4f1672268e4178323079e28245038cbd1a2224ec3d28c871cce1e9c42990fb204224540c9818906ba24f611194e6917b1be473a84711af220bc0158a09141e281c6478cbd0f4a25c46128c8711da49e442987a7117a552459a493994a62a5c5698b4d16c62cdc4178a09140e32f43d28c870f4e3af499748fb95ce299c5b58ba716fa2ee45a0882f1412283c5038cbd12e2321c3d38ebd109e214c17587a51b7a279c3e6853d0a6649ea0b7c75b02de0eae5b48b7b105e281c68a8ad482df1da43ad82690ff21be40b78a7715762bdc5b98b85169211c46bc822b0446278428d87ad13ba278c833928682df1be43ad87f9075620bc5048a0f140e284467d8d09184a321c4dd8cf3052e49e46a5918302de180c64387a5197a323c37c84711af20b1c45e954b16790eae067882f140e321c1d58852917b3af41118dbd20ce248c21ec34d0b750eae1f6820da58655620e2c769021a00443ad87f9038a083455d8af717722ebc5b98b8516be1be473a8d79105e0b1c5038a11190e26ec42983ed21f60b5c4d18ba320ca1eb2106c1c5021a00443ad83ab041a2b9c5558a6716d62df45ab882f1412281c5088cbd190e26ec3d3884f10a60fb417583f105ae04045cd91bb10910eae1a0875b14c62b8c5538b6916f620bc5048a07142233ec65e8c871376214c1f682d717324194aa542d7819e0b5a106c1c50682043437c820d1cea0eac4178a09141e281c5088cfb1a1232f43d28c25190e26ec679927910a6460c21e8b79169e14de3d39302887b214c3d28cbd0f4e552caa743ab821a0eac008420d86820434008875b041a0eae0678d3510a60fb416bc31d10fa4b8c21640cf8b02033a106cb6315a62a5c529882f16ce28245038a1119f61e9465e8c871376552a0e2c0110eb607145b98b85105e28444dd8a07190e2ebc5dc86f91af20b1c57b8abb14ee1da408687f91cea213c16b87cb174641943d689dd13c622dc45981b121ed0716008810d0eb608340e28b6b16fa11c44178a07190e214c1f692b3004a22f408093c6841b0d045318ae3154e)) (q (ReplayFast.packedGroup 6 0x1ac4d7865e8c53169c2d492d68b5f17e42d7462590a2267417381ff111516be0f7805302b2135408285590afa200403f830310150dae008875f05420daa268c48123d50dae008938706d620bc5048a0f140e30946438d15052e214c6a58f1b0f362acc5378aef0df24f9484a85df133a06e4063954c86d700449c3882f00223c6c3cd8ab314de2bbc5048a0f140e323c65e87a5184a321c14b836b140e321c42887a722d10dae3e48a0084370acc10d430da6262ed2150c2a323d508b65da9313174d02ce0cf81a106cd01a611c8235237a50a4a3a401180d219e40088bb117761be45e68abf14f62bec3048bcf045a1d6c5ba80b3174a20bc5048a0f140e33ec6478cbd1276309468a82a3061a2e1c2688b611d760a845a583230f4e267480b88e31bba3c547f6859b22da22040fe94cc85432ec41b582a089a32f345d88bbb0df22dd44178a0f184a19e46ee8f15048a04541a9c3f706f90c3632884711af221242df821d079203941a9836d16950b5e06180f6854316846c940b3845a0044034869b0d3e4cc4189875b16ea2eec24a8bcd0cf202cc4178a071a2a45341518da30f5e16343689506845b00445e7806917622eec37c8bcd0eca0a845b0822d02620b5c2d0830d105e283c61282a3147246a49dd810b2a1237d4971807f1f260c6c85542d7974a2d845e68b870ca220bc62f8cc085431d94256801116662f3c034867917622eec37c8bcd14f62bec16b8ba5054216b42688b4b04520e0c41887a50f4e28245038d091a2a1c8481c8e471e9913465d88bbb0df20cc41ee8f6f105e18945078c250546533c358854d0aaa3e7447d8c3913f90a861c7806900222ec45dd86f9179a2e1c32882a30f222f0c2688b4b07060a82268c82f141e309419883dd1ede134431481791bea225c4fe44d187ba4cda16bc0110eca2f3c034822d8d361a7c2c19331062a27fc7ce40b38d361a7c998861d237a23149dd406980222f345e7806916c202cc2d082d7105e282465e82a309a22d2c7338f9d0c7608b47ae91df0c6513460088bb117762f3416b882f0546283c61280b300d22f3c1b5879117861df41f3822c86d7168437c92ab0f220f9ca628bc31bea4bd216bc01105ae02cc0348b610eca04c418693bb2a124b8c3be430f8be6488a186c011026216845e78bb117761be45e692ab06360f9c4178a0f184a0a8c3c88bc31bea28e485589fc85af02cc008806916c22f3c5d88bcd10fa1994a8f876505ae2d2c186830f16310c3619183cf17761be455f8a7b15f60e1441a8a091a2226743d292b104ea371c6238dbd0446375216bcbcf05ae0dac7ce42d79c16113c0f686650546533c0bd8374816700440348b61179e2ec45dd86f9179a2e1c16b8ba50ca220bc5048c8f197a399c42480b316950b5e16b8011170e01a45b08bcf17622eec37c860909a21d6c5ba8471061a2d2c191893920910c360088609179e01a45b082d709a24eec067830d25c601fc0f6844e89a321f45c38bb117761be45e68abf14f62bec3b28b3309a207bc58c83872a0e20d45048a0f140e2844647899d184a34543d287a7065216bca2b8def08d603bc2ed8dbc8b5f1be44ce832906561e9432d8dbd12ee16bc440879111850b5e008806916c22f3c5e6863b05ae435c5a542d78c7600445c3806916c22f3c5d88bbb0df22f3416b882f1412323c65e884901670f2462f875b0165317e5d28b87179a20bc5048cbd228a2ec45dd86f90f4a29ec57d83d11b7a323c5038abf166637449db846b0bb60ca42c790828bb7419c9af888085af0044034887d0cce46f4971831b0bb61d6c8f4805705ae4eea2edd1bd0636199c971887d00222ec45dd86f9179a1d945998583086a07bc36f8b1900aa0e1c41a8a0f184a0a8c26a848b0e561ebca06406980222f3c2ed8f9d183201a472592c31ab627f22edc63b00222f3c5e685db00222f3c5d88bbb0df22f344178a0f184a0a8c3c88bc307ee4cdc1c5862302f237d454642a197622f344178a09197a1e4437c87a5141e30946698a0716962afc53d8afb0f4e39b45ba875b16664ed4114846b193a0a82312cbbb0df24aac4178a0f184a0a8c3c88bc311f60aac31283c481672dd40598d788b5f11ac2d7899d06560ca444046258c4a05e49b189fc8efb168431784f91b1e392c01293f3100e1df48d494cf202a506c4fe40699832392c4fe82b300d1317619e83c48da31b442e54beb8646248a50ac0250a5127fe3eb940c93d70f7c96191bd1ed9278e4c48dac93c30c543eb9256934718cca5089a2939f18bc6f8863485af46f418e823305ae113c40586bd24ee0112187c5ef061d0dae067837525864b8c0cd836b07d5268e83691a8927315649bc48d58036317a462c7d71f8922f696183f9086122c66848d1120e22672405c23905150a769cf8e12844b160440b420d922a25e414e84e8838b0d34534416f8d0a2d9a086c0b1015a1b1a008c16f278600443ad810d02de54740e293c111324f320e2d415260e125478a882f022a283c5038c25190e351c429824518c905be08680110eb605bc2d081c514e62adc5798bb7175a2dc45e586f91cea08345d0822516ba1254401880b145628a46a98e25197a24ec1d382a30f4a453c2f387a7228a364c3e58bf5168e2f740d993e89017125437c8e7515e62adc539885307da0e9c4cb89d31346) (q (ReplayFast.packedGroup 6 0x42ac9cb8deaa0273e743c88b9d18ca25963428e12874f2b045bc8b4f14ae2b5c54d8b6316f62e1c84f86851bbe39d451483a712c93ef62d086650bda2a2601285ca839727fc11987590eae072c7508a8920e13a862d0866506ea17b49c68ea10b9d2a265608a8916be2f3c5e08b8516e651146a7858f092a274c3668ff1022a32cc5a44a89a0022b0424a8a891a8a274c4ec8957268e163c4ce90130bc92a2624a8ac1213e42ac2c784710d9a04546598379279e0c848bd46cd9ce617941228997083b0ddc190899c839741c4119875713fe072c544841d0f5e3ef41f686b50c121b345e08a7715ee2e145b98baf1a9e163c23889d3191e1e4c3ca85b720da16ea366c2330eae1d643664a8987fe1004a3b41cb8eae19941ba8dff03962a2220ed07113fe3ef41198a5515821d5c20e8b5f179e2f045c28b73175e51146a7858f13a63fc46848b492572310a20ecfbd046629541f687590eae1074366c6cd260e25965608d45184a28b44288f9c8d9b2b045d88b6916f62ea45aa93cd092a163c4e989d913f63fc44ab8321167e179442f811512ca314a20ec23314aa15ec56087590eae427c2c790ab21ae1b3431d86f1083a503287bd27316951b3623887911d564ae436650d796da1efc5ba50aba7822ec284fcb7f0f7e2e1a7dec0a300f6199c27889ce93ff08cc43588610fc2520443289ff082a4fb49a58fbca0e34f2c5d9506d83261b42815c62f253a18e2119c233175a37b49c24f33880a3cca7e4c41310d13eb6051801f09f605ec31c4f6f967e1be45a047f1814602843f84f5da37a4a0431749fd9c961fb498d42339bda00441198f6f10c23d7443282ff13f93e7e3f48f7e9edf00446f6823310ca218417f8f9f1ebb1fa49c5485baa2a10fe0908cb28467004443a8ded27163d740088fad0f5e1fac42d882f141e30941198bb9175e433437c91930e560a8c122848b112e4192119cded0ebe3d7411980111f5a1fac4178a0f184a282442d87af0ec254dc7e48e4b1ede48d421f8c859e7a1e6c9ca443f997a12b442483d107a6321421f4fc98fda18ec3f587af095a28245078cbd184a212491a83d307a2321498d8f6f087f3f245718bab29221e84457895f08ee10fc21c872a9f9341c48c94fad9eba00448158ded1eba00447d68868846737b49c58f5d1bda1d84008823317722ebc4178a0f184a401c7e48e4b20da1ebc3f59193219a41c61229064a0db168431784f91b1e392ca638fc49f93401c5dc8baf105e283c61285a125560c5c81587af0fd6464c86682451f9241941678beea0cb4d441bb502b90d2401e20289fc846700446f687611eba3eb41194aa1862e10aa119c8690fd63e4c1198e4b1b1e05d404c809a846721a43f58f93105e18ec5048cbd10920f2495583170b4208cc80385010ef6026c5509232a00f282465e8849079245fc31c4fc98856070c0e083790c7214049a84fc5a8ce23ea7d6c4051f3f101c7c9c01b1edf005c9bf4f5d9bda3d749c54f6d970a36b45a44f5d80221fa47a6c40310d13cee3f0840510cd3cce20a91529e4f104404d823f8b5208fa0cbc6330de207040cb94969d430704a124e6d8a4218e2705d0d1079e4a3a6ffcd8f2352072ca124da79b4e287a544ca8928cd37d620a84132902454a6f8c8731afd37b66f680109b0f0cdc6c34ded90e635fc35286a7080654543f091dc9ba31ebc8ee4da5870629726c5cae70dce2b4a6c3c40d25d24a926acc01900362702679cc5f16d1187e30f8d58998346a451a8369046e4aaa632cf9f1781317e5d38ad516f5284e5b18b370b1e2faa500cb57169a4f746d149ffa90221848f287e113fb105486649af8b6a1c824bec1ed0de124e675b809c91f7168431994250ba523162068e6a84331c4c2808218918701e4a1c48978b4e284a42acff5212917362c784d08b5f2cd41c28b0289a33fc4815436b82f2027a150c5f30b9502d62d080b4850b0b54169828a82cf214c67a897c80d317e408281eb1ee90046008941300224e1c034816717562e9c3da93971c6d059e0348011270e1d7c2568167105e1e6c5dc93af112d0786312885482cf2bbc5378ab3178e2ed45cf93a92a8d01a6008938705422eac5d387b51c6e0a8400887610ebe4e1c5d78ba717561ed435a84ad0cf201a459f81e1161a059c2d086650bd618cc83682a30b99059e1c28831141232f43d18a07190e283c4fa8c8f0d2e2b8c5318b7b02ce3af46d691710cb220045fa8985236107865d787b51a6a20bc42883ed0bf2014c0f7815902ae034433c81e10b421994268810700fe0c5c215863325860724a1241e194121e8c50789f50d2e19e408881670cd245c43768559100101a615080110ec21d7c9c38ba717561ed414280690bd613448f5919b27ea11f408189c080d32e9c5d587b5270e2ebc4178a07190e21441f68a090d2e19e4314806916aa45cc3d1816680d30cbc1ee921700d208fc0f042858ef207bc2fc805316f605640ab882f0b1e039408a8a0f140e29a48d589f5190e1184245885109aa16bc1f6857d050a4b8c21542a180220c34008938706d60a844178bc7112f1ed4751462587da3c9a150c0110ebe0a84312488b87fe470a312c011270e1894417477d84a64d0a312c0111e360dac5e387b515ee2aec37c876104d228245078a07184a321c6a68d3d0a76163c34c86248da3) (ReplayFast.packedGroup 6 0x1ebc37b815b0e5a274c647893b0e2e48d49f48a948e2f3db458b46dd84661d7406786218c422ebc4678b848c43284c88e445d819e1d8c119845d0bee46f441f86e10dba16a42d3862126c6507236ec6dd104e1c4c38a9213283a047c815805509fe12ac26a46dd90560ce419d941d0d7a1404815878106fa0bf4704445d81fe033c9fc420f912e3eb425440ff865e08cc07f85a1019e1b744158a251c420094461845d0e2e08541078c5306ee35b420a810902491176197882b1f5a11749a5902b1965289619785a10d5a1b2c7c8875d2942289441c85d1075b040c17083ac944b289443246dd865e168401286dd0be24b64a5f85cb0ba228e433593f5242604947c5c32f0142100413383768dbb435c012877f0dba3e2a3bfc5a10cca17b42e546dd95821dfc3c886dca1af0cbc2d086ad0d963e443ae94a1283a533c08194e8a11b0064a1e4f5d98a632cc12283ed28be06aa78dc2e1146932462388b7481ff033c07f938a944b21843f587e9082a41349148c5281ff033c1198c91144a21ec1978c3f0c521ab44158713283a3a8442f947b047203fc03f4ea180f601f427c86671eba273a648c233144a033c8c28762944b033c1198a25175e2e14467875d1d424e2a467cba30b1e1be45e38af7157629dc5b98471092a15a4871952519221a0c343896d12d634246228c431d1a0b1c4674ea1944a2ebc0678ea10d9620942d485a714063e7c19793ed19660ddca5a8209024222d2750cba31a3b2f1c5e793af0f6a213c5158d531c4a2bc469e81151a39356600b8d58944b28941198ea11b9e2ec2750c233019e2894a078dcf90de35fa692c21d1b9d2896067823314261d7491a81cb83962ac2509ca1316d22eac5bd8b99272a4e5c5124a1390963c6c3cd952916de4ea470949ff8f1a2ea2156c7911779072e36585a90b4e50740e588b5041243520e5c5a70b520cbc0938f031ed213fc0e58a6317562dec5cc9395272e1ed46ef8a2b145228bc6a98cbd13763fac3d191451fe9072e78d879b14de2bbc5cf925d1bbe1ebc96d40cf84661d640e58d69019e2d5c4ff80cf177208cc0e58d69055a2d5c5a083cf064608cc5d3875716d62df42388759165204c4509917b161d284e1c08d24855b08cc0e58759142621dc15640cf839608cc6b48759019e42342d08ea10d9631a2846c233039635a40678bb10df22d843ab8b750eb22ccc5c3908d10ee541c156917f1695423611981cb1ad2033c5d8875716ea2e1c23886f9179e1d645998ba50ca2284c5a582292a59033e0e582331ad21d640678b5f211a27fe2d08ea113fd42360678b8504662ebc37c875716e62d7c0e58759211a21dc2c782ad16924d941919130a11b033c1198b5f039635a43ac8131142708cc0e588792119033e11981cb019e3a842d08d690eb2284c4ff8b54942708cc3ab81cb019e3a842d08d690eb2284c4ff8b4c94271be411988790396033c75087590ff2284c5278acf163a2a4c5a991050f962fe459a923b21ae404458150d78d0a125402583812142286448387a50f4e3d945f9827e97f316843654a138466072c0678ea10b4235a43ac89ff8d9604c2067c2330eae072c4ff8759019e2da45bd8b55164e284c59f8323079e2fe48bd8b0c97f343d46cc40cf8396033c4ff4a1390ee1d6415649af92ae2552156c83f0d9617ec2d485a721ae22d2067c6f904661d5c06787690eb22ae430489af149e2b3c58e8b4f27ba2a4c5a6849521ba284c59a82ad12da265c03985e5160604540f785fb02ad284e971916c935f1be41198757019e1da43ac916917f22c7c5b18a13166e271450c892506460f3c1148e67135e0d725fcc6b50c1245ec033c6f90eb212542ec84710b1e43748d8806716360c8c8d08dc480cf163c23886f900e625b44b58d09191e3fc46228d1517f21e946fd8a8f15963a34a058da30cb6211c4268066a3632c0457f917f864608a4898c923138a310a2ecc6f914ae2b5c54d8b21167242045838323079e0e0476c8a5122621e94492892d22b642844918d0301da063c2ec813ca2f71d5c3ac8ab903de17ec0ab8159257e047c3348110a2db11c446e8321124627144c48c43015216ea46ec47106ce0d94072821d11b945a6365885f2a5e16a42d390d7a1aa427e104804493ff08cc43c89ff0466072c6b487590eae259484f81309ac712546b1509f846642340e54965969e2d345a9950f12c942363ac8757107e0cbc3658601104a16a42d38f0324163da6197932b296927fe119875714c62a9c5b48ae316aa2e649ca939718be265c6a98cbd136e28ac75d8f568d971ab419795351056484c38982e0839708cc43c9071213e072c4ff823315821d643ab8f6916be2f3c5e08a7715762bdc5b98baf16622e8ca2293af092a3514808914d0d96309458b892512d60454516804b10ae12ec7f983ed21f611bc659908d16913da64ff8f9d04661d5c3ac89ff0396427c86b85a115824c1c8b48b5914d62abc5758b9d0d0a39d44018131271e1a1424a8b2b15d62abc5358b111ed242842378a190f4e14dc8a28d3b1b7a28ac6a98e250bce502c08c88b6a2d308cc3ab81cb13fe1e4486b51059a8a3094516950aa1af2ec45d49397279a389c79c509fa0e2072c4ff823315821d5c84f8bcf170a2dcca2293af1bd5427e11989ff03961d5c836c3a72002404e56090131762))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ce6da84bf113a2df45cd8b57103a19e41a08101177217341198f551e42399c7a08a1f16d626346a99201095e177a2e6c6a50d4e21bc2e68dda913b1be45aa8cf70df2401c1a081311e5a19e444e8f411ea140be40e8bcf205e2f1a803c34125061d5c80352838cf23d42803c81902613d465d7939519e60f3c7a7cf4f1091206643c831d10321ac40e98f50913b2ebc9ca889d161933de35286a710de1be46ac85cd880a218c3f58ac0897f12fc5be8b5717364a1c5dc44bf9b6a12fc9dc900719ee12fc33c858f0b9a4a1c5cf91f91749173636d85cca00f12fc7964cf78d4e1a9425f8cf716b64a3c437840510c61fac5ac878d16bd33de25f86a50d4e33dc33c928310de401c5cf8ba311aa101443187eb27c5401e2c7886f250e401c76388630bfa1ebca378e76a5071a9c3528679064621bc2c79283200e218c826899d132e3c9484a52838b1e0c8c1e7899d1046265c4979095022a4a1c58588d51b323bdc5924cf790de48dc20288630fd64e4225fc67925064f745a78b532a1e4a8c5b08cf716064a7425f4cf79b5626246438d15124634ec84a832119ed4a8e35286a724e64a3a94ec5fd1a014a0e1a0928324454a4e3ab883ca50f163c856522390f2488a941c6a50d4e4a06939927788065452939c40524e548de00b801b246d49ce43592618fc2218a7a0c5fd00a61d747e086b103a2071c7a05257802e006c00c89f6a46f006450252338eba20f2918c2d3102d488e7748130a41f166424b8e1c9b6b03645db918b01b22eb490780d916ba03fc1918bb717960f3c9c38b830b1e26744cb88f9184a248c46b8925131221f441c8b71280a160c58a80f11b3237146d6835d165e11cc31d865b043a36d418e86f1022e0a4c0ea80490275485e2fc81e50ddd3de62fc85831ef1483e06c8bb7231603648fdcb8323f62d72903c0f30ca616e28fdcba10b1e42b45e551f98f6a13428f5c0f30b7146c62c891b0915b1f1c45651e58f46481a8efc84b2801216e987885aa2f70cfc8bd51db8d6a018a898c1d3226146ee2c892e4a1c70f948714f579fde3d5a8d8c02923f1302666d8c08980f3fbc60351a19fde46ea467c87d119d46063fc86dea2ff05e493040599096016286ec49921b927ae43e89ea923b02bc48e517b904e46028b4c01b28f944c605093568db31b6492b40278682009a4f0c6d913c141962009064a243074c8905105867a4efa3e1c7010f8543d631e8df692731fac49c480b862e202a874c32329991af635e8e4a9bd31c446f44c978b4a325a873c5a1252504ae1c1812aa1c70cbc90b4f3b90e63cea86bc0a5250543560e09500a1832fd46de8bdd21822202856c3230ca23efc7334db592322bcc55b8a73043a088c114822b165e2fd46de831d110241fc24b8b150e5e1cac2f281191b691a1e6de90ad11021a1c95150c18f72092c396502b8df22ec2813c6851e713e0e05f94e69eef122c8fd4f6d828e484a6eac81b1efa1612512cb9f1e7a4ea45128b129943166c6ea48558f4619443428ca1228a21527aad52b161e227644e8e669e7f17f47ba4f0590ee20f2750c21d06d93886a368e970f0d036606c80ff1c41392643d82de9073163c37c88389c4321ec41e4d1d90f631062fd884494cb163c4b9c38114c9259607883cf0646163c4918989124a371438f835c8bb32d8c5c384950bb1233e18e8291052608249538f55086920e6873883881b3373c06c48038f364f9206cc80320b6200c116880301b2233c5d786db16921be45c28b5f0b9b2f3c9d785cc919f200c06c80ff223a284c79f8f2d0ca248d4610879b0d0a2d1458994dd2232392450f40d99006036468e8bae81b3200c88e8f2d12ca30843cd89730d0a29bc57788cf065e4974a00830107da392c35683790c660364a0e4c218ca211745869397144b3edc6ef4973865e259446788030fda4474796879b0d0a29bc577925d28020c041f686ad26360de4170902b0a4251ea4b2c803223a284c07f8f3e919f0cbc2d485a721aa427c78248398df211c4746902726f1200e07f83a0821f034c0cc810e8ac7158c48146298642208461083668c431be42388196897f25945aa42a992e212fa119c13116ad083e1008bb0832f46842db40ff819e03fc1164113a1ce351207fc0cf01fe08cc0cb875d022631046e793f8832f065c1198113019e083c5e38baf16e62f3c24a8d4d21822e8c151877e841f044c06782330552083c5d58b6917624e5c22e8b991bbe43044b98a2a841f08cc08980cf01fe083a154c5a10cca1dfc7e29123073d083e91a8a55041e1e6c5e48a6f15662bbc5b793a910062e7a107c5a11b1e3f141cf840102d605d40e4912306f2172c41c90e88227044c0cbcdcf0465044e067938b0552233c06781970226083c8de4113855208cc467875d032e3a8424481128553033c11988cf0eba18820cbce4b04661d7406782a90c4221ec61f86291d4253e42c3888b032d233e06780ff0e2e510491a86df22351c5ea898bc88227033c089938a8dbf1e6c36ec201167d1b6e5e387b5179d11765d587b517610dbe05194da85530ce419d941c841f209441485a90b4e507412a82a929c1044e119845d0eba18ec07f80cf0dba46f4334887b062e20fc61f86db0dbe015c314811326e610cc21a820f07da100414284a728fa3e0c122836f06e63ddca0e882b01c6) (ReplayFast.packedGroup 6 0xa42838cbb9218a2eba836c82112e51e3e424878f18c941a619e9068a0572c443c88b0ca027136c26c85230b11401e6298afd19653e6e31c923d0c653e2657c83529eab136422990a89e830cdc20491c29e67102420591689ab70b541214a79886610b40d081f0942729e442443b7876e21e441681011e82356c8388d5b105a04041fb8d77048a3ccc5bc8b7f14262e1a799c3b71ab63d447998ba320262d9a7a8c87925253cce4168101066e0fdc1bc81151aee09141db8d5b15823ccc1d083b69e67163c3ab8e73092a2db45ba86851e65356e1db882d02020cdc1fb83ab1ab60de46bb88791dd220f441f829d04ce1d5c04e811f0c013a9e5d8845d1bbd0ede1db938a94271a1496843b7905a0404753886f076e17045094ea79e5a3a9c416810120b60e3c1fb83371a7e0eac08a8507223a19443428feb132e354c6478cbd136e28ac75d8cdb1092460c3608ddf1a764adc0d882eb1f9d3a9e82d882d02022ee45d78bc7179e0fdc69f8d77022a09145788ea71a793d26328868510a6300c6f74f41a4e65204509ca131be93cce7c48f389e4f103404c4d278b1e349a785c0fb023a038a40cc5c100324ef440c4efda8623aba752c3251f9537d657c92291df936d665582b69aef0cdc1bb4a259b5a371408b8a2499ef125ca564c21892a3e6a512c64f1f95284e353841110c926660ec86c0927310e4390489da19a215620888188b83170419f8179239120660bb82b901421a9c2438f268bb317f467c44878a02121a2e0c7eb056224e438985010f110ede35291e709fe1fa461c9431076d12be44e89b6874f213c3d78eb6853b1c4c752407590f64644197932b06ee1b5403a951480cf036434e8b4b0d361a7c33c8b3f00ce08ce9248b4480cf3dbc59f8b39168221ec35a8609022217645a48b371bd61efc033883c820304041198bcd16ba54345c18bb7175a2f2c2c790dd17422adc5798a730ca21e6c14e925d109e3d8442987cb116e260c1d389b524be396a1d3cc8f197a3fa429b423382022eb49c281cb90e6072ca408ee71e6649820e5c8731bea2192080c23301b219e41d3881d103e21540e58b9b16fa04042578bbb0b82420c5d345c1932e28a42e08fea895f20645dc41cb84660e9c37c8baf04660e9c42a84af0df226640e58b54933308cc1d38855095e1bdc06c8879065e20f441f8ac10eae1804781920b0d6121567b783a781b20e9c5a08bb9103208b41978bb910f23ba441e883f174e1d5c3008f030f221ac44cc8bb290331a94353886f1bb649cc2028bb5253e218a1d3c819074e4ee425783a701b219e40e58ba3179e2f1c36d884f1456354c57881151966314c1f68245252a2eba0e5c0d9223a284c42a8f4103952156796905b223a0cbc06c8f991dc230843cd8a6f15de289492e948f23be0fb465981d1245237242a68e970f090e9e43c84af01b219e41d388550d6220f47748757133241b45e78b7319a351146f5485590aa03621d3c879095e03645c288550d6220f47748757074e26663658825241521560e9928c895f036435286a710de100c85984af2a29206606c8679166a2cf440c8b4513322d2c3da884f145628a45178cbd1376354c4c68b391692215432892529333036459a8819168a1a94353886f24c6434443187eb268a2d0a40cc99902621d6440c49998d4a1a9c93990d092cb1e6c5af48cf945622766a98fea897f323c65e899d1c1e18a2257c2fd10c508ce6da8679041e2e0c5db8b5d0b1e08cc34f869b0d3a454c5e68011095e1c045df84bf178a1ed4100884f1dee28ac08a8998897f21f418a87d7102512be34e8011176e1a745e6869f0d36454c2c78679095e47e45e244af8b1e3fc44cb8ad516e221f42574233841e2edc8c591fb041f36d4119820f097e2d5c37c8b54897f1a7434d869f0cf212fc5dc95371bb621ec18a83ff1582278421944bf903e0d0437c84bf2056233c44e86f9103a2eac7458b68913b0d04088805706822ebc5b48b0d079e2b544cb8d111b32227459348cf90f60d042fb85d90d9a0802401d18117551b363ae8844841f36d4119869d0d361a7c33c820f17722df42c78b570646255465283410d9a04442ec8b0f16d637142388ba68d9b2d5c1e78bbb0646248c50c8ff114522b9c5338aab176a13444248ebd0f46214c28d87bb2041083e6da82330d361a7c33c820f169e4a3c9ee9185169a1254979832107fe0de408a86cc841f0c8c6da82330d3a1a6c34f8679068212fc107858f12aa255c56a918516e517660888757119d083e1a0869f0d361a7433c84bf10f617644018cf712ca33447a4820e92cb25943ae8cd099ef21ec33c88450bee3346191858f1c3a125477191f916e925961e7832306820804a838cd123fd200e19188031246267450c8a291cce3af43d386590f362acc5378aef265e2f222ecc341097e0c8c08885d90b1e25544ab8ad512ca1d5c5b44965919e163c4aa895719e5233e2fb858314b2015490f411190f634740f785fb253a1d6455c815902ae047c9148111062a0ffc78545d98bb21d5c191858f1c3a259424a8b048bb321ec191858f1072248c4ce8a191452399c75e87a70cb229845ba8ad314a62a5c99744bfa46e2e14796860916f60c5443d84bf0bb207bc9b845d98d6a015c2ec889d8eb217364678a58897f0c543ab8a0b0fae4d1a257c5831aed)) (q (ReplayFast.packedGroup 6 0x30a6614809c9bab0bb440a4c298b4238448d441719d8241ec0b8480d8bde467a18ccba71a8a2da20b8c1710cd6203417b8ec101fe4aac614938a85270c6411c829297ef15645fb4c2990e60c6c6ea480d81be0bdc7608171255619ac9c583fd1bda21cc18d88670fbe3ffa261c1771be905c60b88ec11be105c62d08ec10c5e30a417b8ec10b4218bc3198f7f02e223ec3f88dfe82e30ff460c817102ee2034999833d003213c42614c2998523d327bfcec11e764e2a760c0df27864e2c17b80df1bda1a9c35286791cda376c92b8495105e281c6e8914c9cdb1f84439923c9c7310bca7d843285ef4a8c17b8c6a9b67105457e4c6b8fc64d743868f7f25aa121e2038db285ef4a8c3f1870d0d4a4aec24382f7249a4a0a17bc7e30e1a0bdc28084a51c723b2a17bc70d1da23b0417b8a3e890f1a943538e6d25461c343f192bb01be31ac252801f090d31ae63591bea5474a8c95fceb9271537fe6ff8868a49b1c3c92652a3a7161a943538e6d25464af643991b8a5771a943538db297c31c3c5f0801a9c2338442e552b986322052959c1e308554ab696183bea5474a04a1652838d4a1a9c941529f84b61d1a94ac86b1fc94a4e19c939a996332c480951098b424422940c6a50d4e006a1b5c5a10d4a1fa427f8f7f0c721c4c1b550f381fa174283ec5f517a200944204eed8d4a1a9c8b44ccda2461e1206fc86f01be1a946bf40df999a037c4138eed10de005c2028863209a0dda666ceed10de168494986a520fa21842a7923881bf21bc77680df250243c400c86a521e5037e2d0886f1dda4a5441580df199a4a06940938a999b43c400b86a519994a5677685a125261a9404f84fb20fa48e2949c1bf1dda21bc6e7840310c63e3ca5752819dda21bca409280a51b100c7044eed90de1a9c77651f18fce47c2941c4a5237d463e12e9334a063422422a91be9f5b4c2c51a4efd8b4e140491c4ed18fce1e22766c6390c5e06747d64db5834a36d4353907c9b6b069406c8db50e9621ac1d994810fb24ab2736c021003212943f78ecc881f103c9644e538fde027424f8c1c834b036485380d90fe6036485381a49c83028404d833f077106960d28db502ee074c9c582b927923aba6f2ce53109d36d606c938b149a3dec8b44261aa0e09821ddc5510aaa1cfa1dccdb5078d08fe17a82f90e81069606c81a50776390438687110e1e20946f2823f0771390606c83bb0fe71c349c543bb834a03641dd87f31bcb1d2c43b87db234d1fce06c83bb0fe64e2a542cbab16262cb44b98b6e8fe71f947bf43bb834a03641dd874b10ee1fcc010883b0bee12946f347f381b20eec3a592931d5d0eee9c580d907764b14929928c87770eec2d39432877703641dd87f3149a005a3f9c4870fce45a2243ced115090eee24394830135069606c81a5104a1c4438687ff02f2306411f86390fda02942788de4847f05e41dd8c18834b03640d2874b0fe608fc1318f328fe703640d2874b252608fc3ed90890e7e18e4251836a847f069411f80d90e96102c94341a581b2069405287f3104a1c3c388870d013e05e460c86390a421fb46f2c677056e069c72047f3834a1fcc06c938b09fe1f9461c49918a9e152c6f447f39dfa069606c81a5104a1c344c8928302f20eee7368de4834b08fc962823f01b20fec1fc928728a206942d385a901361fca0d2c0d90ea208fc0d2817702f20eec5f79030834b03643a8823f0c7218cc29085010cee463c0d2917f013640c2949c5a70b523e5a943d1bf15fa30d43a0423fa2f608fa3ffc70f0e220ee61dc87fea2f70364853c74b07413e5e02280470e892f862518be093233e5c06c47f38b4e0364a108047150a4a1ca399030847f08fc06c8f7b2715188e05280a30b4e20343174261970e2dd45a58b33163225cc5d8423f81b208fc7cb823f01b24a4c94f875125464a5424f917b214e20ac130862313221fca951c23f24a6293400d8019008e4a1a94fd38b047e03649298a4d003640c294ac7450e7e0bf43f95293a71608fc06c92531c9640c43a89287008e4a3675b87e700314a1e99e82f2a063129417987e729b135668188d58a507036460c8f9684c31d041308211297a4ab27cbc7110e1e3e5a931cb7b17624e5c50b51bf8e8a413439f50898a9e152c39f4f338e82154c3a240d9876e019c34e80d9081a4222620d2c3085d04469b4878480cf0edc8c2806680eb1c2c58b4067876e20b403383b700ea21dc088833107ba0d9c1fb83dd17ca10bc0f7810e82230fdc03a83b71882029405081111e6634fc11f8124988301d41db88770b9a0cdc61f8d3f06ee26548df45cd90ee1d642e68c4100ad49864ca83c68c5b0bbc409420f970a2ebc5b98b491662299458b4075876e20b43168067841e036434d869f00ea019c59a462d876e18b434d869f1e6721ec8c883f70daa10cc6bb82ef2a292aa602b82928e172aa4589462da7160cdc14e9261104a16a43168f3309fe1c2a316c5a9283a209431682b8a4c30cdc14e9069283a05e411f863909fe3cca92fc5a72862497a316c62d0e15497e02194d4a4a7121c0bb823f0572026a243c0a10146121a924c3fd10c948f618a8812a46f2a64a6e520ba1762dba8ffc0f106b929e618a83ff14f147ee5358aaf15d6240a8fcca63154e2b8c48151c98a0251b28e1c8791dd1462e189918184b2) (ReplayFast.packedGroup 6 0x2c9c8a2832307060f3c3d089f722250fd657683f526ca08a491543f59b9a2cc206ac6a50d4e005c3f581710b421c346058a4101aa173c26084cd0e7d0dae9c582a507ea16841b584c287eb05c40bd847d2716168454c83f48a2f538ca4543f582e205ec23e94ef27150a969c5817b02e211f435386a529da3bb20bdd38b02e2037c28b817b255619ac635861d297e0a9400f8103103222741fa87e904150fd62c484ab07e922760818d6e903316842e0836b22fd0a960b8861d297e4e2c28b817b18d619ac95580df0b42206407f84c30b120a94461894509a6171444e4945986239ba44ec89707ea026c11c833306d121565d78d3917710a960508efd09560a941fa4819a71617041b5881910aa227230ec9452716145c2d0861d05421dee3f4801702ea18e43bd905e928b145c7a648fb86d6215400b461d82f616849c585170c3a130c06f8c6b054218ec46188fb0f5e251424588971533421404d4945928a20bc5d68bcb176e501c37c8da6928b28245078cbd184a08b439586f917562d5454c8bae91f705ec28b82a10c3a16849c584c311864aac7d594ba9187006444ed0cd0036356230ed38b0a2e0a841b58e6c8987028c27f9238854326e49c5417b8a2e4e2c2d08be71c9618cc15088c3299e05ec26188fb0d5a026a0bdc0a10b8205ea150c517054205c228bc5170c3a4aac9c594f11dd9145e6a4938b02e2168444e8945061e230ca6791a92982140427c92190a2e01fc35386a5271605c406f83f528fa0a9604e82a50e2a0ccc9044a9184b201da4a2cd490d4e1a940b880df0b42172c2f98a911dce433494790d1220e382c191894495234e2c3f5889d1a9216848d494c10a2e486428081710b9617cc06f86a70d4a0fd4a7580d501a2104c9a6489da7161c343f192bb1a924e2c3f1870d02e2037c2d085cb2352302ca6080d50a02027444e82131521352635386a51bfe4e2a61cc33506cd268e03d84f5013605ea150c5a1054211e24a2c38526d524465e38b45079e2d6a462c413261e50ea28bc4551f45144628b85110d7d22763aa825b1ca61c443a0476196be2fac5a444a997821bec5d744a7893e117a1fac76105ef015426b417181be05c40e580df270e05c6254817105ee0fd43e991c687eb16840b882f70cca12a4725837507ea05d404d86ad094d161e5b98d49175d129e25482f70b4205c43328be70c5e13e42c3837507ea070437685ef1c96268a1fac4a905ee168433283f5122205c21fac2f702e219942d08be70b823e4c253420ba12e168405284ff1d9a027c3c28e6902063a5c10542f782e20fd43e984a910d210541fa88c505ed161638f84b685ef0fd444e82f701be37b40b884a90fa62514335858510e620424a2c5a11223392ca5088fa918b21cca40489d82e212a446244a782e217041b5889c87eb0fd44888e11094e25147c984a902e216847a6832f210a3e449ea809b0ef605d431c494589520bdc5dc882f141e43043d78f4c92230fd47088171095242c41f1807d0662549c2088df506d71fa427f8c3906d511e62d0911e87eb3f2417b84a91c22168442584a71ffe1ebc8b481a91d8220bc5048a0f197a24ec4b88d8b218211e45298b6f16ce2cdc5a6914b1cce251431d863302b64fa487482e307e911e64178a0f184a1ebc2d6914f105e283c4b88d8b184a467c23c8e8d175511e64178a09197a45145078c2512e215a448887a1092a33dc23c519f9d1a2e628a7c7af1d1a2d52860cc2516e63a345d7458b99422672253c4a902e20bdc2d08be709fe3b3433584a70b1651fa7ffc4a91e993f2670884a902e242c41fe83df24a60e2c1b58df49cdb21546fa4e11895205c44dcc7eb1f9112a617b80df09523b9c4dc8bc5144f37b473649b981be12a45b8869d174215a417b8bb702e23b9c2e08b5d092a0b645e58af3156e29cc33c85a10b5a26e425b8fff08c22d1c7088d92937325b44b58971197a34548a689b92296179c3db8a270d893ffe19189f70ad23c8432b8655092a11e625b87a3115e1e6c4af847893ef1c0c90744a982e2527c35386a5095227dc9148c6093ef1a7417b8ec1105e283c4b88d8b0952282465e8d09140e19e40b882d90b823dfc7ff8a5316de2d9c5a6914b13ee3846955861d29e127de54b8a5302e21fac06f869d0d4e1a9433c85a11b2611845ea8e11092e532c4fb80bb066a040c440870506d208743908b689c23345470885e69fff19e476084a91e2a384608a8c6089531a74760882f142226ec5038d15141e30945048cbd0d4e1a9433c81711c2212a494088d5251e005c92b8019219a410c8a289a7129e00dc0118f151b463fb47ff914e89530b6434e8ec10cf23dfc254920a985353cc1d444a98cf21a7476081711c220b647bf82f7105e283c4b88d8b141232f420287eb218230a4254863b246d30a62308bd5105e283c4b88a071a2a309424a8f15229a368c25b8115103a1cbc122837f0ff654ca254c17105ee1a9425488970d3a037c3f586a7299630a2860c82f142226ec5038d15141e30945a98a4f15262d6c82184951e2a45346d18fed22763ffe2b487b7103a166c36287a3035a43027bfc82f142226ec5038d15141e30944b88abb17462dcc5e3914f092a3c5489d85690f6e12f436281ad025e39c2760c2f70459375689184830f0a148c6ea4e118d4e1a946ffc5c11be9))) (q (q (ReplayFast.packedGroup 6 0x25c3aa8053249e11eca5b48c5905e2f2a441cb91148a2e7a3bdc7551875025e04b85fd0bf2051c2f9814900a62e745f1836d01a6100c215828706222314284941f11061dec9144883905e3cb49c58a092622323c2a38551110637ea462cbcb170a2e8c5ca882f0c7a19ec4624be390e6093a5cec09701a605242f985f90bfa04541e48b9d15b20c744398d8120a636cc6734b9d81a61d6c56cd4471412281c65e8d1515b22e8c5228b9495b314244244097822a17f42fc85f315b20524029831d0eb641fc54e92e3046a17cc0a385f90bfa045408f804308f62b64029875b0afe025c26b4ad99e5a416c9c3858f105e281c68a85e315e23fac88d93a8958b142431e8b94953b0a441b9842a95330294050831105222bf42154a4180a63dd426d84d903d2148c214d2e326b601fa04bc053012e0a441978f03023e0964914849d144d025e2458115148210a479f80969483045441e8097865e0c749c391ab1e5a3b7c2118096944f010c512c23504aa0a3a4fcc7e52715268e08e894583c63d1247dc385064e2b12462ca09140e28446478d15137637ec09a86bf08c23dda461c21d1c421bdc390489d904e51e240ccb8719222ec2261c4c317051fbe54e88128d3b006c846461d82ca539a243c7970f3222ba150c01b002e00644fc40d381a61a7483d41718fde2182080c1e30865034e080817101a6036430e82a11ef6121a30ec10101a6187406c47ed84c60dda352c4550949141600b8f9b2472005c4d18504883b05dc7cd41cb848a01da080c0d30396107435281011ef6072c20e817101a61a9408082a1090d1a9620e81cb0d4a479c3f688251f3d1fb627f87e901a62f9c3f6928a8ef704840f181531c123d142ff476182ca07dc1d446a78f4653248f246a5883a072c06982a102e2121c2018e6b10d21ebc4178a09197a283c612822d1e5a133450889bb140e34546478cf719b6163c9dc905b0a2e1a943289201228a0434733884907a23e4c28c8bf500d636f40d48bdd12c21a9c59f8477196604549d046a78df2464c12585da8d4b20bc5078c25219a2ebc42a9193091609143529064890f4d743f1870d090d1a967258e91112d10760e582a102e210348f392531be9072e20e81cb230d107606981710c3a100c6bf886910e61ebc9c8858f08391a0e1978ad8883b2b04341882f048a10745044687a7ce2f02341cac1105e283c612872d1ca118760b892be8bc305941d445c38e2228d22e0c7f9271516260728368859b0b3415b45178932145a297c03f007647ca28bc683142d133601f803b2355131e2388a68898741ac5b8441396f22f8c5cc42a182e23cec0b882a0831748649ac41718d4e1a940b880192502005c2018a8c82e3062c0b880d301b21c343f586a504ca45bc3a0875123921292152c03b1cfd05d6386875323e105c60c581750b82034c152810105b219e4261817107ea20ba0b8c6790316034c15285c1020205d4261858f0fd6477416c8bc715ee2ee453b8abb16be20bc5048a071efe344468a84ad142e4254245811502e2318477b841316922cc4191838320e626744178a09191e163c9038a071a2a285c24b8499212a28444dd86f90e0a2894343864f1fe9130e3f591dd0b822e6c52f8aa315be2e8c5a98b9f105e28245038cbd1a22345450b90950916125c08a817118c23bdc2098e85167a2c943d088470cb60e0c88943f58ca2163c5048a07142233ec6478d1513763aec6f78a17212a44e435f86c10a5e0fd20bac0d3170a2ffc0c582a50fd605d2152c0d3031610143f585c105b219e495e870d09862adc5798ba117062f145e5865104ca45bc24584c7143e28844c68d53137637bc15286bf0d8202f40d681290ac239fa263d407065e52cc60544c383161c3420287eb0cf220bc5038d1504ca45bc24584c19e4a179a209c58f105e281c68a80bb226a02745348461112d06ae0d68e7e8317034c0c580d910de46e20c5c4130316289c8c3418b8826289c20980d3080a0b6433c84c103162acc5cf8bbd1e7a2f1c5da87010b1e20bc5048a0f140e284467d8c8f184a34544dd8ebb1bde246484a83f50d81062e0d58aaf173a2ecc632882f1412281c5088c8f1a2a26ec6f79095142e1b040948499035a062a0d5c82f141e281c6128d15212a06ac2618701269d130e08a858f18c21e343b041ab822a1e340d58bb88983034c9c84413a57a4e2a1fac1ad025239c21b5c4c710290a962c785e0835706ac1228ece84bf1d5494f420ba47e2e0206fcb9b16f22b545b340d381be527c069417b8af2204206fc0df1be2034a06fc6a70d4a51dc06987e101be4af40bac873062a37b440941718826097c19c837e8207014c8c540d59596459456340d381aa1a740b883750bd6040c069919a82074e2c06a869d0b4219945f38e4b054a45a404d85a1210a4e2a06ad38b02e216840bd848101aa040c1fa836b066a130407f84c30416028c0ba85170c663c2c2e18cb1113a0152105c0171f0a1fa410592aa89874e2c08189b8854b0284a76410381aa1a9435382a5003a040c462801681ab03541b5938b0b42130c3bd8f4c8987035415044c18b8223ea1facc6b271503569c586a506d61a9c00b85c10cf202ec0bd846101be03549c3882f1412283c5088cbd1a2230944dd822d23064ee419d905f15221bdc93c83f51756298c5cc8b3f175e) (ReplayFast.packedGroup 6 0x152638a832f0c1216ac4154523978e1904149832f024e165c33d8a3501ca042407d8b81286a37bc21b898912a218443098def131234546939095221a14d40d9811b11a225e43d284ea89af1c34188c753231d0a4e3b4938a83c334942dd41df83a21aaa0c5c89512d2163c84a85df1cfe002c24d414d85220a3c18b8240812f100461a404580a6025c3be80450eaa096c92781df00fe053418e936f20fe062c57c81e3029e03ec149849f213d062e2bf87db1029053629185f303be025c02280530eaa096c2fc814d066a03ec4d180171e8a12840c581e105220c441ee8e9b09ae1e149c544d780a601143aa825b029a03ec4d189f9002d0c460a680fb187107862118366829b01140298755249e053424f941c829b1df40ef807f008a014c3aa924f04b6025ca0e8549128a148c0a6877d03be01fc02980450eaa17cc2fc818b04b617f438785490e8a07841b08281085610d4203887e83c3077c02280530eaa493c64c92912715077e0228755196101160ef80e5008a0cd426b836682ff34fc0bf4045812e077c0728f4503aa148c2f985fd0bf201143ad8ac520b64e1c4178a11137607845c28b950c7a343a0f0c5090d8231847e34045812e077c0728f4503c61df4214805303c208d40228291063a0c44825854988f62a6400d4045812e077c0728f4503c61df42148053008a11ec2a48afd153312745f34549812e32ca26bc1df01ca025c7a284191965078604b8f4506da108c83f41df812e014c0ef81d5029e03ec29185f30bfa17e426b848b0a922a64796938720b6163c417822d1412283c5038c8f184a321c68a85b91e7a194435c8baf179e1b6c57881e11a792a663be831d0eb6414c149907f0042427a2a4c09718c1135e0ef8523012e31842f985f90bfa152412284d7144f0c7482944d79e5a4e1c82d858f105e28245038c8f1a2a16e435c8a1683bf148c2f985f90bfa025c26b848b03be0c74829824518c215262a48b8317962e84a8686511a4d15262a48b7b16fa27564178c7f1a8d15262c7882f1412283c5038c8f184a34542dc92631a8e54aa0efc1df01a63cb49c3905b105e163c5048a07191e34542dc8a170ca24eba26bc52313aa053407d877d0be617e42fe809700a6152426b829120fe08246308361052621fc21a49d5812e3d1442dccb3065e10641b3477d812e04140f48f4489af1524181831d03be034c796938720b620bc2c7822d1412283c5348c8f13ea11842dc84d71e7a19442ac86db100115263ad8ac503bd0a4e02982930a9201fa0efd05b03be20bc5048c6b191e29047ef454980a60c742bf905309ae11ec0224523812e014c0aa8d7d0a923e1c072810903aa289c3be89d510b60edc562852293ab1df451380971f0e078c029815502121d5412d801b2151216e42d8523a43e13648098523052601fa42dc75b0eba27523bec0971f0e014c0aa80fb144e078c3be885b008d289e69c8a2700a6025c0aa80fb021203942a48d7d15320edc5628c911a920c5c03f857109e2137423085270c5e4e1c796858d14d1352669c809700a635f40aa8109076e2b1407d8549052241fc1048045047250c424e8f5526ce01fa69cc54900a61d5425084db0ae201fc658c239062e41fa54cccf9012e3e1c0ea805302aa03ec08480e51afa2a644ea8c9180a60c742bc829120fe136c104849d00892a663ad89d593aa416c0ef882f1412281c6358c8f1a2a29045bb85dd0269077e5c18b9303be290433d8d74944f025c02981550212039454c8fc10aa2151c3ad875d144e1352635ca091422323c4dd8a410d8214245c24c3b972a30c65c58ad98f362e4254cc053012e3e1c0f18d7d0d551df611a877d00311aae35580d30d61216e77b801a8a93041408ec1e91ee9025e2a4875d0eb604841978c31187603940828145023a216c04b8a2788c23cb4a54938690b715dc2be922907fe2a6204bc053012e15241978c310eba1d6c08a84d509162a7208ecc3b028a0414072832f1862047c08e85490eba2b143ad8097022a014c56c8a270806156404c8a8d10b62a6423d8c65893a135261dc32f186204742a4875d158a1d6c04b811500a63dd40ea81ef13a930c604b810925521744a3d8527061d275682d89d517062ddc5cecd331489275682d89d51726077c33d88a1148927564178a111376281c68a8a09191e46ac522848b172a142490089d50d8d2b6679693871f8e530a562c0d300212a7679691ab270d289e82d8a27105e28245038c8f1a2a29045228b769483163c56285b8944f2e0c5c98a451cc643d22a4c121012e014c2a48a41153a48a424e811f144d2a760298ad88a93025c02980fb020a051454e82e10a92136424e922915b30c448c04a9d8042289a2a4c2e108f64b8c03f83171539047604b80530eaa096c08e92290942290426d81090a923d5466e411d8eaa014c9278097023a073c0f1809b1eea127c08284db09b2148c54cd2e3154201fa04bc0530bfa17e42f980970eaa493c61880a315320f249718b9d15b130c602980970eaa096c0a39229094230c49718c3b06da0a043a2882728f530ee3aa8d889863025c3aa8053173a30c212dc25b06220a4256cc115023a026c986849f26ce135c2d3857f15b12a660a380970eaa014c927814906da2a64914811d039e026c986842b093e0a043a24c3189422f9e2b884d6973b)) (q (ReplayFast.packedGroup 6 0x3eb63c1854f0f0d3e7e20491ce9f3717d40848154989b3134160497b8df211ac239802d1c4a164469e87b51a9a254c93c884f03fe28a44c0876d0c22032c29a888912f61e2c2754f978f362e2a037c9b7136a263465e8c3900de475a773c67f1dce1b345c84f9396de42ec5b94f898d9a2e2a179cbb516d60bcc5d34f8596de3bcc5d54f7f8f6a439260cce4b1832026a7bbc79b1ed33b8c6a34c35986a2ee27aac11f06f1037e6a9898d11be037c52094d29e8b2e1c5bc8b7704162b420f8c21d116902ce05981f098ab28245078a07197a1e946128c8710920a5c3d392cc8b4f169c62a4c5d8566317279fc7cb07de21424bec87d12f93c96381904e9e17101c20280108ce3127c23e84d28217042c33885ce9e0b2c643d98b109dfb4ca43c08a4d09e6005a776c82921dd3b9e5d88b990cfe2e2a3f3c7e50fce005a767cbcd1cd22e4a143c28708693b36386801720623eba501c59714052f9e3a7831d0519027699593188137026c04e409f9f764b8c5f3409d813e027400b4ec190324e920b5c16b0c6d3a462c088109ca34b0c1fd84309c1707bc2fc8f869beb09743a78c269bd72e0c3238b929bb71f743ed80168ddf1bc437785830c09358638687db10e63ea47584d5789423e9a657d3ff18d1309e3868c2695f30b2c18f445388a60084a314a75a9824e0c31b4a058bf2014c53a488f9c7a223c66a4a038d1e358471e49c1a5560c3a4dec223001229f41ab8191201d26c64429005087216ea4d3c641103a40da4a7c84f05d6214a4a1c74b0ea6080246dc68f1bd523563478cae8e8711c4582469d990e25444a14505816e0d92179ce290037355c77940178032006c00b8a03008f2be40b393310032006c00b80470022376c4e08ecb1be9059e0b3801b0032005c17983ed15190bce00d80170032019c8a9882f140e321c0088ddb008e214442987af0cf21a3c4d882f30022376c00d8019104a1c3428243db86b60d5c0c882c907b5144628885b6806f012ca4c4011802e006c00c8a0324ee4cc403391530036006400b882f002228140b38f69006d059e9148f88806f019c8a98a09197a434475e874322a20e0c5038c871276344400d8019002e269c01b89bd1c16016446d81671d210a861f68cb88083207c192832711123ec445d87cb0e59004600d8017003200442d6806722a61d0c8a89277266220bc504893b1a2232f44d3894f24522be47b490d10706394440f8353137a382c8ed805911b64fa481f8e67228606148374011903a019c8a9874322a249dc998882f140e321c5078c250036006400b89a7129e004c2cd859900221a642eb952080231c8c93b8067002e006400d8597136200442cc859b22a64cc43a19151105e281c6438013141e309476082a1103a011c4d38041129e3934429869d1d9a495ca848d1711aa3b3c7b091b513793b3e00d8019002e0104023872324ee019c2cb89b10022454c9988e4d0d3a253c4d3874322a220bc5078c25103a281c64380130b3616644298ecd24ae345c1f6884f0f9600dc9148093129a0fcc65981309a2f17ac68b4ecd892a3c5439781b91f613b0693b93311e72175c6f04e9180ce34dc8a9474380ce454c4178a07190e1d0c46a92772662006c00c801719062a32742d0a31ce21b02667c31d10e61d3c6674e6f83ae468253ac5830eb6136a3a1d22915f21d0c53a93309cd70c743ad8a0a8e871d0c00c801b002e507456ec31d10fa34323a1cadd219a006400d8017008e2be44e08f931bea1d3c3a14adda4ae019c8a98ddb1cd62b74736cd331b5d39ae4258067002239ac18e91689cd7006c00c801700822be41484e6999aa1a3c8194e538b2e1a3c745406780ce45a2728cff1133a26f419083f706fd393e3a58bf09c4317c46804067a452006c00c8af9002e314c8688879286a0df44e08321080620f48e187570e96454492b8ddb04521be47108a051886019c4e28add0b22248a710d22915f20df42018d3f18a62954a3041eb8bee1d5c68b4151820e07ac0a84e118afa3c026ffc58309a937d63c882a09bdb2e1c3288bce9b9b03bc2dc4db3a362213a366c79b1729188e43d85f70d99151e2a386228edf034c5c8949f171d1c1e56d80d315f515fe65e8c8f0b22475c2db82c9032214646de889300d623344b089e50ede36cc07a834b0afe1c1c4ce4db380160304727476f991e16442db8519130211c423287ab0afe03d406080bf133a1dbc8dd457f991e16dc28c8c050afe22024ccc9991841369e3da8cff0d0a20747454cff99fe3512293c4830a4e173a6c0c5ed233535d61e48de49adf41545e74ac99592265a6acccb30412034651a80d11f5935262a681de8b5320942d385a91f2e095c50d4d398b1e2de2692c6851a76223c50b4cb18d1e285a648d50701a6237a63fc74b1e0931ae5c58b950f222e3a61cd1d50b7624fe49f8b7291bf163c46f4c35979e1b6c4274c119092143c0c392b697cf531403f4a998bea169487949f98f3a30424d1c2c1172d26664b589699a2a0b024a2c64313311df62848b95174618f45c24707a2061c1a2bfcbed064a1eac384899c8a472ed431e867b1c2617645b742938cf60cbc1498bbd178e190429185d916de15245c08e1309ae2ed22a4c32f1dbe40442fa84b510820a0c784452385262ef41978523003a00842a48edf202204241b4909f1e11) (q (ReplayFast.packedGroup 6 0x2d1483e90c1172122ae0d2887b2136149e2fa8a1d1156209438787ff153203f429348ab8bea2eac84c8a1d16de2ae41568bc9178e0d04a89884127522e7c3918aef14de453c88389b513663f3c65e8c87011a023c3c887a50f4e3d944558ddea20f2eac15693a9173e2f24391812720861b0488381d5223d3f3e4da89b3197a321c3d288491a76253c7e7514f973e2f1c31d864117222a262d08a88a23f0ab49d48157022a178c2c68eaea1eb023487a510795de2acc5378d53136e28ac75d87910f4e377c4a78dbd2266279c87ac08f0f99426e0d28bc710f62e7c5c09201175611c44758b6e834b0ab45e48aef14de404484d8b8117562dbc2388bc7034a2d148798c3f173d43ce342865124022624647898d190e26d450f8853129e410c42490fd1f9d06961568bc71756426c5b79011170211c45e48ab314de20fc2fd8b9f1e7a4ea490082931312323c4c68b91190e26d450f8ebb034a3d5c5ad42ad978e21bc5d58403147e0ab2877c3fd085d43465c08b91178e2e7c3208aef156629bc647857f148143061498baa9847308c1ab50bf83a64a1a854cd89083e4c62852ca1b0299423684c91c10be2015c3a9908ca13f376c3a342418ea6090284cc5f52381425e8e1938a84830f2c1208d88a11b09741e58d89143609061688240a0f717dc6284be197c2026a698c25d0e8d05c64328d3102e210462088016a0df1e345c74e1b9302386a835cb17170a41ac5b9431190522094188506b96922cc44b98bae8e8716e42db80f10e862c32832c7e90fd6005a758c70d147e3ac40e98ed70d55414e1918954a09f12547018da2a097429457f4f8f86f20ddc7c7801d04cd40fe00b8121080238227aac1d125d13bf65c6859116f9341e5c5859116f530ce08c8fb09657165c5cb40e381c6026a546c0170d561f846194a79880e10c2091cb6106462d2a021c123008518b63478b8a85fb0bf4316480990de3992358c1ef10fa10d22b9c0a114f1151e197840306ee151c5f38867263a1f7c826826703ce0824219885f116a202433786f08a8f3cec81b86d72a810fae84c9030854f0c54202843283570fac58d838503562c8c1538b1d164a2cc41dac5970cf6190488c8e67143e28646a989511a0e29121d5ccbd1302212430983c902b60f0a153c3eb164a06ac5918d3f022a2e720d5c3eb16360e1457f80d302622c7419b83f71eaa0fac59280d3166604c458e83f7066e1a142b983ab03564cdc1df81771dfa2cac3589493076a0c6c15380171bb62a3492f8be1004a151c40a46b181a62cccaa28b28876b524c1bb8263056d06ae1d583eb164a034c5998b1b02622c741c283c925862cc41da81aa884b20542128810876b0ed427c8f76876b1684069862f0c6e0e7c3588555076a1e147bb41ab8d0a2b1c5458b21233a19444248a1f143228844c68d53190e33b44dd8c05212a253c0d586c087570fac58d80d316622ccc5928a8b075619ac9508b2087570fac0698131163a0fdc19b8b3107563dde5958791164d3bf61c58219151934864178d2118c515ce596827116610fae58d838507d62cc443e8b2d10ea2ccc1008b1d207e2bfc19b81ef05960f7c96183e11e0634fc1bb811f1dfa05f499191bd066e0ddc122904b0ae61a6c41786ed1832283c2fc8263184a2ca47bb8b26a0970cdc14e94b49dfb0f1c10882f504ce0ee43868efc85970cdc215904b05960efa825c33725e20dda1f5caff03de2c6c1f5903f086610bc81f82d322ae4bc482588631665412e81f82011aee2c7281fc40307ee2ccc1008b1c87d72bfc0f79037207e0fac2f79297063610cc20080170af6303e11d86f287d72bfc0f7903f166218ec81b8b21209e005c2bd904b022a0fac03e8079063619d421a843301a60f241f68b3320a6157a1f5cb31237a2c8c832842f0792069c8eb83eb143e354c66a9095166619e43ef8c0ea0cb0fb4201888f1665412e57f81ef207e18ec58d8b31209610bc21a83ed08060fdc18d8b33163a46f47338b23143241566438e3ca0972cc457f81ef206e413c00b857b207e18ec1e4904b07da100c20b8b33281a414e3d78ed2a097069c57f81ef209610ca827caff207e07bc2008121085e10cc0d3904b85a6413a81fc1ef206e2c6c81f801708020484217843305a6412c2fc8ab9029e068c827cd3f07d5412e0f791b725ed40fe59881ef148e2b1c2bd86f50de217bc33c869b0d4246745908b231666191c6b889a5143e28ac3098611109238f44a7850f036a3f3a81bc31526e140ce49189c51312310c1a885baa0632f9c6bf500f83de17e437a4fe38e0a26740ff872e8e871d0c5834a3d9fc61a140698b4a919f233c51e4335a40a184a199c333066a026a5f3c6a117cd3ffe08783669feb0e040a0813f03ae486a7efc86510c61fc47e4c5550d55067e0cf842f086a0bc418f4be78d46005a19fc33f01351d162a881d1002d15163a290bf17ce0c4e12e874f1e324b9c0e7908f264e4c343888747023e0c4c2a2805725720904147431384ba1d3c3a392af002e0c4c1b5918a97cf1d1485f825d0e9e34b498c81cf211e4c9c9868747023e4dbc04e84a100ad1d1612e874f0e1e1d14197908f26311d163a7825d0e1e1d1424f87411bb6008412e874f063a05342008be700ae4a9c9594a1b80421c4450d4c4f8bda313a7e0c7d50fae005a7d7c3310789) (ReplayFast.packedGroup 6 0x2f9c432841510c1228633d88a1058126665008999169a17c4680499996ae280407c8a9316b606fc5818b1d01a626645a84a9396aa3b545a680d316a21be42cb867b1ba239e207ccb5527722d7c5ab8b61140216b437c8a4f159e2a4c52a8879238640447108b53163a2c0c2b98b4d0d0a012c24a8cff1cea42843e588d712d61e943d38dd7019228ac75d90171a7622bc45b83ed035e232c0d481190ee6382409d838124fe049405d80f88193354c71285df0bce351c0648c32940303645a88a0116c246c45a9867f169e18f48dc8b570b222d5437c91c7169a11c481a8eab16b6087443c8ee9116a48ea8e3cb6116aa46ec7a88b5aa37719fc31e85911efe28ac4c6897b0b6d340668093b8a363280406c8b5116ae46145b08b4f23622d528dcca0116ae03648dc8b4e940328045aa8b5f0f362d6c3ab91fc94034ee45aa80d916a22d3c5af8647169a11c42c885b70f2226245ac8d151ad219e450051b996a22d545b091b9236346c45a651b9a53a4ee28d8c68f1c26191c5af51a5844622c45f64ef98eb63be28cfc51b2449466e18e8873080631848c98ce703864c528c9c4030859367632d80ef1b39461e1318042a303196428c83aea2ff1e94a9d4415882a1f7c94751698d1606c43604d978d16365a2bfcc8f0afe47528b2c3ff08023df400b5153864e03ac1ad48b1903a2084458515197ce21928a7c70f0e220b8288fc73704c643460be882aa1831be4827509b974615a45e345278052149a315c62b179d29062d68a409bab1e6c92e498b8d0a262a3ebc7d71ba92f86a1b8be09f3f20b402c47ed86721fb278dc3331e3529d64148a749c8305cc72049c18b4227021dec3bd067d2f4e19b8f9e8b4b1f8c711433b97a605b20bec5a3067505b619c817c813705b404d417382e6026a07ec0fd013503ee07d809a82f305e404d40d781ae026a19dc5a5013505f619d809a81bb037404d40bb8176026a00fc01f02f9007600e817c824b0074092505f897e2822817cb071612475c58b50259646191c5904fcf962e2cc46828b729373029405086ab13713e6e43a8f47a1e240c2769cb950cf62e8a61acd6f18693b465c88b97171a369c5b24e7f978e2f3c5dc8b951ca62dca6f6c0231625019e43790f110c221943f4840700cd1fae436886510c61fac5f343f5886a0fd42174dab9bda2e9269bcbcf0db634da6b3d05f210a026a658c6511b5518ae3da8ba3275e2dcc817862a91cb295c6728cda803300649658ed09107163c676433f867a0cfa3ffc0170fca359a262c619204a13aa177c37705de40c2144c6b50cf60a249d443ab904e0dec10a9212834b06942f98b810d6a049c5e384c501a62e44868867b132e425408a8c611a7e0eac5a244c58d6a06942f98bc71702008c5e28bc927520ed441743f585e24bf21daca0707ea321c4a741a59962047e5b78023178a1ad40938aef1566047c5da8ee30349047e0118bc50d6a049c417811f140e2f2468a80d31722220c08a8d3f18c22d6c5a283b5178d047e3428023178a20bc5038c871a2a131408a811f1c6e179c3ff87af11c9131669f84c52a252f86090811f17c132c601186b5178a0a4c4558bc92752325e12e8be91e3222761be8115178a20bc71b8a070f5e34547a3889c97d30fb4552cd351a752a660c681950d8122ae1498bc701a62e440938bd908062d6c98c83b516890a4e5b78ee300462f145da86b5024e2bbc55981a5905e281c68a82c11722034c5e493a90d6a368c2f3881d0b3639d44178a07190e477c4a781b91cfd008e0d28bb505262dbc0118b8101b22e4445585fb173e18f433d8e13175528e640f84950b22265c4e98ad50d1a17946a2872f0d22031c1748e7e91573b1c5e381a5004603645c88b8105262dbc5da81271155235655c91a491572f243238aef156629bc24a868f1962349c2bf89968a9312542cb85238e022352144c0d3172101c60848d6c804717d41498b6f034a2ed40df8bc9043e1d8c011807b00f2041c0f4807102b219b494b81a705122e445cf842b0cfe0fb44298a2b1aa60b02011c293034a1d8c2a4802316890ab63d7863b1da505fea4492aa80472f1c14981a50ec606fc5e48bb517561be45b7812714aa2e7c156817f06720cdc19d802316b64e2c67f83b50f5e3eac5c8417f82fe20aa1d5c3b516b50ab62c685a50b46026c6b183ed013105fe0bf8aa5271505fe7818a99023e325c012817e852706941498b9101a603642d0907d14aa4b649fc83f7066e4ea41bb8eaf055a091455293a2852717f45d58ec707562d148c88293173d0eae0d2852306822f1c30481271792165c34788ab173e4fdc32083f7066e34fc1bb82ad022a09149d18a391f22026c10883a7075628a251ccb9f17023fac8688996915717f48c846e582be240a291cbab034a188c96c8b9f0a462e02351c9a9081a21b443288630d461a8482645278c2618440c2843b17d10ab600e811f242506960d28b9f055a149c7e742ad855a06949d48b9f0dca323c4da8989131a2f240938ab317024f945e38d151fd6321c75d86511a76253c67686c1037239c20d2c87b03491b960d282ad179222ac5a288eb218217ec8e08bc71572426c83e810914723e6c72b8b910ffe04543728e690baa1ebc8919090a18343045d55107822a3352860c8ab173e3f3c5c088eb16de11c479e8dfa9f9f))))) (q (q (q (ReplayFast.packedGroup 6 0x219a4e6c1cb028e4f0c9dd882f140e3454036826f065e01c476f821d07920f9c4e68ffd0b420dec8838c6a939b0424560882f1412283c65e8c25109218ec18785d3279a118457648678c524f3442bc5f9236d18a63c887a715d645fc5d943ff8d3243821dbd05f105d051e137806d028e4e2a1d5c8df032e25542388957054d051e43c90a71d8a30fc80883b707fe16ac1d581472a690eae19783ab10550ffe1978f6d146909be0e58f772716132c1c193c310f23f940e5806d27163ddc2658383278621e48089347253a400456080d918d6237c3238ef117522e9c24a826f0a4617ec76393ba84df2b041378989131e345460b8db9054f3f74679426fa3aa16dc6028c5b1d1e03cc238846517522a9c5718fdd0f3222bc4448709174e091c82741cb80da4e2c2548baf1662072c5a4936507064f0c94e887916e640445c2893f1886273460b8ca5170a38fc2dd834711f1072e5d78bc100da4e2c80693c3039621cc43e93bb17462fa45d1832f275e20bc5038c871a2a409c4278bb90f5e0de41bb811504c6335457885e7296e2e54084848b183a009466041cba71601b45d7900d27860cbc13793bb03960ec41398121219a524c81b944503de0a9a1d8c3ff0802005a139c32f29ed072e13781cb00da09cc9dd938b175e40349e18bc10c520ec2139c1cb04de01b408a82728c53028c6ed8555177250145d18d35204d0ec69c5857927762ebc806832f09522f040bd8811102e2ee4a228ac518d61a3c2cb92d1048a0df41f684172496215c76f8a2b170a263471d86290c76403a139d38b0af24eec5d7900d27860cbc1d8817b1022205c1399445158a091463583770d1e0fb420b88571dbe28ac75f8b8487631ebc2aa9405054f4ebc71b4273a71615e45e0817b10222b145dc8c6b0d1e4b42137d38b00da0cbc069840318c231ac7818377022a438c13780a50fbe099c1668d91174603940848a45170a265c6478a4084df41348668867054e550436b81de839709bc0e590e3179d072e036938b175e4034137832f1e06376c9e184a904e6524c6598377002e045413194b70946072c5c281091469072e9e1858f03962e8c4178e051fd5072e9e184a9271615ec19084ef0762155c635867919aa265c0e5899c84e72dcc1978f031bb62ebc1f6932b04e615eca0684171dbe2e1471f88dc954b3ff41b64273954a2e8a137cbb9271601b45d7900d0eca2dcc1978b3109522f0424a8273170a01c476f8109043a0f9c7fe826f18f211846608c6b0b2e148c03b8bce84df2dcc24a89c5139a31144b385871a8a09bc3d78fd3097909ce5dc8b73092a2ebc49f82730b0e09ac1378d0b20e109ce4e989d91a12259c63c82730975403694e8879214e2dcc8088bb901b22db65c28c3f1da61df4709406da3de40ac7bb838109960cbc1c393c3271621e441e8fe50eae2b042e390b31966091408a806d24324034912857307ba1e445d9921b16d901b603e83e700da48a2912d1ef1eee40ac1c393c327160e0443c883d0eae2da47f28ba70996171c659811521660914560832f2449171e1ff8401002e21e47f28ec5065e171a8f7d38b16622c5c1c0838716924f0c19790a710f220fc8f7932b0802171e914922b1ba60da442f88b5082e15d42e285c727e214a2915c23d1ffa0494629522990f2429c197807d07ce0c6c42f8435046e02cc9098a5501a147be58b8b3127160e1c9e1887907022d2491483e723dd48a65988b17070e4f0c1c08b49196604548598245271621e441e875716e6429c5dc832f0952489690c900d0ae60f7490dcf8f092a033c739859718d5486652a90b31ffa22d2806d0b31ffa374a190c87d25c610bc21681ed063601fa166cbe710cd072e5b9860916624e2c43e882106422ebc5e087950f2612a453b8af71576265c4cd8d5312ae26045158a11106a0e0c1c38b49162e07bc81b81cb17720b347818b5f002e376c194832b0a56438c2bd93bb281a40341bc837704c652dc21b900b110a186487d876b10ad40361948b7310420c845d7879514ee2bdc55d83ed082e215c76f876b170a24fc806848d0895072e410832125d643040e58bce9c772e8c9e18821175e2f043ca879314ee2bdc55d93bb105e38ec79b8a09140e190c3e287c70ed626046438bf517ba18640da8852a1c74e2c3ec91dc82f71d340bd43c390e61f6473242cd87ba0cc487183f71a7e0ddc90783c305ea08441668c98a41f483c0e4801ca41f54440e4801e9b3721d46cd4a7983ce29e2904d26d240b55045f351cb9a961f248e551f3940e321c4cf8c54a3e3423c1bb51e7891649ea65fc82f197e3af28f2c2230e41476e3e48c7aa39f1d3c18e8f2f102a21f487651c983de21f4673512fa25e4a5a84ec71d213940b66f785b7180a40b28e3c0f9277146e63a9918f1866347419c832f00ae090207cd0a701f131462f68c509acf1c346b34cbb8bda32ea213ca1d065e42642fa90111dbe2ae42138e56a3630cbc1bb8c53039e49fa76ac32f04c63b5281ac32f252620ac38783ac9dab0ddc6298e1f839e0492680c70d105608640b64ce99ace392c28083bb073e1aaa619c33b09ad2ba6725833310552a4e08b80e90b762ba409f4a018d2e33a24b2c16d1055081e2fa8206882b190445040f996aa03e420a8eeb12ca2d6a4ccce790f5e387a20ac0f913322d4c43693b924e6) (ReplayFast.packedGroup 6 0x1c3c78741f59066281c6438a0f19a60cbc04880890106181428e87990f221f1c531885120420b741738b5503ea09da28ec833140e321c4a7868f18d628446818a0f12e204bc35a82d90106181455887f914d62ea43d38bf511de26140ee91410a3a40ac0258ec88a3b0cbc5588f030ef2005c9a391e703950bc668a84910a3a0bc2302c7a50f2e2ea228ecc870922220c29884bd268e012c3bc902a883f0dac8ee8ab087271d3c698437584ca1fd48b7436b8aea2ac43ec93bb1bb606a43ee87db0f5e073c2568723278614743c887a7155e2bac4178a07190e377c42890e5109e4a141f68c6b0cf21a5c1ba8b5907de22ec1aa836b0e9e097499f931900ae42921b5c3ef07da4f0c4178a0f19a606a455887f91eee051c02c84cb123a10fc815804b20790bc67ad8c6a839f2ac4800874d05e2073c1b580a30fb605ec6ab83930ce64f0c0a38ab1250a20cc5038c87083e21cc9dd441fa4fa34ea1c9cab106d61f6c800887902f50dae8008ab106d6429c558849f0e9a30743ec93bb0f5e1c3c8df82f1028e4f0c1c9902b1ee64a14558849f0e9a0bc40a385830bf2134c3388461268e0ebc31d94d087272ac424f874d183a1f649dd93c30f5e073c1788147024e20cc02a8a09140e323c6438ddf10a24a141f68dbb1a2e11849a38dc51966132a1b9c833191243921b5d00102da073c1d8837883d721f440841cf839e127c250848b022a0bc40a38ab10e9a0ec40f593c306d619cc2c1887d03ce074440886f110364c743d7831b277646f47348c6a86d7045455881df263a4eec1c98f1283d70ec40b68879083e461c1bb41cf822a0bc40a38ab10e9a379c1b581210386073c0e8804300aa30743d787d9277607ac1c98ea31cd220cc63593c3143a45ea0f5c74d03d6160c68b8dbb10fa11ec21786ef10360c8416992c318010dae558874d1bce0bc46ed8fa70e8e3074413914f04ca0dcca8885c3008e0ee4265817b10fa477465742f19562097e12e92af06761d3478c92e7039e005c6ed82f123160dac12f451d895a1814419814704ba1474376c401267d14760a3851d156118164168ab11412281c65e8c8710a2213c1f686790c5a4e5c34b8375142a21f40f38ce7164d147602b936e86eb0cdc0bb8cab07720dd48de8f17289e3b9409081c30a3a18143764a1587da2ea43cb879915c6298c553882d15622d5443e81e720420f4c02c8849099618ec139843f0dde07246c749fb8f221e945578aeb14d614dc5ac49d790e651aa4b4c8db21b24f0a3fbc8131efa1fda46dc96906821ad446d89d718d5236e4b48147156227ec3ab90011eee1d2c46d49fb92d20d0435a91fd0261275e069813092d3470c55848e1828e330a46dc32311b61e4452e8bb312d2249246dc59717522e9c16089fb132d15d68538ab0896715d452a934701b231ac1538ba715822ac4530900109664eec85588da8d47264c69f88e122b112ce9a3902b156221e44eb86a32386132c25991c693af100c1978c6106420ddc6e485470b020a0463649cd9562429c153c2a711933b1455843ab8c8e15fa153cba715822ea43cb879915c62a9c2fd85f50bfa4a149ca934701b24004464858f092a31ac15383ab1a4e265c4cd80c1191e260461292010c22149c3b581ff0e6523263428fdd01a64eea433c31b252d19ce43e8ddb234e107a2bacc7f156113be08a8d3e89673ddc0a3858f17521e5c3cc8ae314c62a9c79183cf064631ac6cc867301a62494494865b27762fd467690fb09c1107e6ed923d008d04be1c992851066281c5088cfb190e26ec8c18ebb208604bc851841e825f0e4c419851b142226ec8c18a07190e213c68a8a0f12e2195c20f808f0f8a33b468c849114d62ea42cd85e70f4e22bc7f988d3025e046a20fc833140e321c427894f10a628444dd8d15141e334c67d8ab10ff20edc7b081b103721b142f38f150966107c5d48a63174e2d543cc848717ea2f641aa891f11923dda20fc7910f4e29ac61543b7876e2ea43d391fa876f1e643c891f8839721f42bd948d0d36157c27881ca87271a149eb426f90fa337c2af81cb80fe46f44be4147a71601b4137814727860cbc1c98f031bb60edc659949306ee045400b8263296e128c60e81cb10e620bc9dd8a071a2a3354635802517c1072e0e58147278601b413783b727160cbc1c98f032926005c6ed8cb306ee098ca5b84a3183a045443383c925c615d4277841f198a4eea20fc82f1412281c65e8d151092335431d8a1518d50ede9c5826f072601b40e5814727860cbc7818ddb2656107c210817b08064eec1f6882f140e321c71e88531a7631ac33c83b703de4f5a210d2e3082e516a1dbc32f1dbe10d41db831b0af646f47c0441f8396051c9e18403277609bc1c9932b07da4e2c036832f1e06376c43e841b0842107c76f83b70e9a275a1dbd3470b1e2ae42ff815901ca3d242098a68872701b40e58147278609bc1978f0315824e2c1c980d310e6100c6308c6b06ee165c43383e71ffa273481b92770fbe0b340388509076e4d1a4e6cc61028a35b2433c42f085a051418d8aa48727072c0a393c3158209bc1a0806d277620bc5048a0f140e323c4ed8c25190e34544e6934711ca13342c7888307fe219c42391271ff618a428c8ba915c62e9c85592b7072612c2433d347099a239465e938b10921e3c31d865b03de)) (q (ReplayFast.packedGroup 6 0x93c1378583240a2ac4032887d04de160c56e81471062281c643815100aa093c33c882d2776213c3d7940d1022157c18a8ac518d604bc9a392970bd61bd4a6881ed008e01fc2a88f0084df093c5589001105e281c68a82fd04de0c741278679200220bc5038d1505fa321c9dd885307da213c3d78ab110fa503436b843285fb19e41ba80d31d2631aa127cab1049e0b7643e83ea849f2ac443e882d06ea019456093bb049e3ddc0a388311412283c5038cbd184a321c93c91cb04de40042c182dd0636157c40d87af158a411c428872d18d6111c12482fd00b6193489e894a85bb2ac4127826f2002160c03281471062283c6128ac127760dd45038c8723963ddc0a8902b10fa20b4156934705ba0bf42239047025e107a223c82d037a1a54428841f98d61ebc562881085fb0194560837524f2335c30283b70c521f0c5d442dd95620ab49a3858f1b390ab694b91f484df01940a38831141e309456093bb06ea281c64391cb12e2334c7bb815120562ac443e882d0c0a12b4025876504de0c0c18d83151f7209f412482ad146e2042156c2c70ab216042bd905900fe005c38f8181035247e2137c151205620c45078c2500ca2b049dd8375140e321c8e58a111a062ac443e86051036204c3fb85810f5e0b6417f904710a206f41db826f0642132a127cab110fa0c7412781e703da0ab4686900107da2ac418e93bb02a221f4416837500ca2b0466b84ad00ae20bc5078a07184a321c93c885110a612c43d793c115d63cbca068ac50b0215ec635807f002e2bf434a83f91016270c8f942ad95620c749dd8151205621f4416837500ca2b0430282ad070a10b426583c925c60f742c093fb281a206c3d78ac50eb631ac800882f1412283c5038cbd184a321c42491db1e7e214432683f1076d0ab612781e715620c749dd815110fa0dd40328ac105ba160c2bd900100ae005c41b8a0f184a107c5758ba9055a283c612806515824eec5038c8706ea472c93c882d19ae2ac417e8ac518d63154223802e85fb0c7417e8290888f4eec1ba8cd718aa0fc47a093fa883f1efc6a244058c9a3d8a1bac06528910b76558831d277621f44168065281a206c3d78ac506e631aa156c3c90859093e558831d10fa10cc558831d2776093c41983ed15620c749dd8a07190e21443d7940d0af60ec2127c3ed02a240ac558887d070a10d426583c9076215ec21082ad0de10546558887d03de093c9a385ef02a25014178880d24da0c6c31d857b05ba0dd41d88ce686eb01944168ab1028e1d9466188130fee0f2417f843085bb093c9a38ab110fa054440685ef24da15ec31d82f1063607bc79d8047080e29e467383c911c105460f78ab110fa20b4032815117ce0c542028ce705b90546558806510fa07bc33c824f268e17bc41693bb06ea051c82387af02a21bd42af929682a317bc43e85810b0615ec3b28ab910260c6c18a807f008e07440a84375956221f40f7831d19ce0dae11d83b0849f0dd433c81ef024e2ac443e841f18d60dac2c185f924124eec0978a19140e475c41883c9049e051a097c5910c8e18145588c8712a2213c429894f0eda18443d781b50a7239ac1db8147025d107e33c8ab110fa20b403280d3158a1a7c34d93bb002e0c5441788132956281a1bac1ef024e2ac443e882d00ca50141b580d3158a0dd418d87f710260bfc1b84375824e0dac06993bb00ca20bc5038d15190e283c6128cd7156246f4378858100fe13349e681810b1e220c1ff862886d74004032882f141232f46478ac119ae31ac8eb86470b2247541858c93032203041a5847101ea2ea457188cb090d0bc694b880c85bb55043f085830eca204a0fac57b13ad073e0bc80e2839721c477d8be710c104be02d864d1986061c30a8613088e14e43b584eb155e42ba06ac59108e22922032cab1039e12b41b5841f277614740a38575278620d40978065140e06a434c8c871a2a19cc42983ff07da06e42c785970bce4d1c635848b0cca00940e5801722de0dd48a791a880cb07d455881cf095a0dac28e81471eee107c9dd8605106a04bc5048a0f140e28446888cd3190e34546818065099603548b382f109220edc1eb82dd198619e466c894b10a5124641684910d2e33d4892805907e6234c4a442f1906a28446818a07190e283c4b88605009609bc1db84910a6212f2137c3d701da330c0c78d8480cb2ac40e784ad06d614747bb841f2776051c41a8a111a06283c4b88cd3140e04bc0fa86050ff20bc41db806504de40ac0258747043a3ee462c803d123909be1978ab1039e12b41b5851d083e4eec0a38835140e34546438a09191e04bc43e8f0303de19cc81b880f002e09bc33c869b10a631ac2a5c3ed1bfa3352137c1ef156221f493686f10bde18ec9a39127198507d655881cf095a0dac28e81471eee107c9dd82d90aea4f0c0fa8835025e283c5038a1119a6321c681894f2a3219e4347821d18d60b74265832f0e8e40ac78180170ce6072c2bd854b004a09ba3a3c04b065e0d946b683c901ca330c338c18f02850b76558887d07ae32fc66193470c76063c0c9880d1b0a40aa0fac0910112020c3028ab1106a04bc0fa8a0f140e21f42658cd3190e253c33c868f18d6546401582c7045236f45d491b310a20fb481082dd05ce2d5413e804b20561ddc0f789ea8a3b1d3c4a0831d0726) (q (ReplayFast.packedGroup 6 0x21b40b8840f17cd1246a8991c710961b7ca2044478e1a0cdc7578a4d02fa3ad41598991258a005c9bd8f16884b27c487244118e9621e42b9928d1b9e47742aa81de876f0cbc5dd90b319663e3c12282670412045464c8e7301fe2caa18cc7df05fb104443242a78b2e1a4408c85e2849f195c661420d80a628942c185f91ef2137422680fb296e05520f8c72f05d21caa0ddc37500ca2b045588047278621e40a881bb03e2132c17e9001041a17b42fa9285092a236c8e38ee907ee15cc7048d77022a091470185e6841b011c46493c283e306ec02393c3156207c4710900083e32ac402393c310f207c44cd8c25107a2ac402393c30376081c1ba849500ca2b043ac872f048a171c859420790f240420f8cab1008e4f0c0dd815106ea368c0f88597205631ac10385f5004a2f420f8c127008e4f0c0a88ab110f20dd477485c7065e0de408a8660837705445588047278621e41ba80650c0a4d1c06c8c6b0c8e0834127928505fa400415389cd20563ba47bb814700960c6446c890912da26d40dd929b128a0edc12481f104f50c6602393c3041a4d1c03280d918d616443238ac1097d0bf602393c31ea22ac2153c04727864d1c03280d918d6191c0a88e1306e9093e02393c3268e019406c8c6b0c8e05441ba8ab1096629847099000841b4d1c02393c300ca036463585910c8e2b0455884cb041a4eec1279285054e03e473383231f7d0a9e43c83b317ce4922127c047278608349dd84cb268e2ac443c86b512d2471c40483fd24921f7c0ef8ce2841b132c9a380472786019406c8c6b0b22191c0a8837515822ac41069285049e3ddc17e875720023bc45d482a71e72300c3a142fd86ea011c9e1806501b231ac9a38151156221e45608cd70ff20bf43d787bf10222abc57585590c8e2b444db89b5131a35442bf42fd8b22191c4278de5145626344a9834b23a9093e42588790eb20c7417e8f2f103607543d785591a550836265804727862ac4127820d04df188c2e6424f808e4f0c5588879187d08367bb8047278612cc9a3806501b231ac2c88ab1205625cc530900082a3011c9e1806502a24eec10680d90d1e31aa106c0472786083452a9284841b054434293ba82a3034c6358151041a19ec942420d808e29549e141519562011c9e1867910f249240698c6b00ca2b049a386470b22054494284b314c21e4480084710b6e263450f91d7079245b44e1415181a619ec635404780ca2b0466b8605008e4a14417815101a604bc635415182a2083429f824f20560dd41378047250a40044178a07190e283c6128a09197a323c0328605277642ac14b868b076e195c7b291451092132c9fd819113be3ab49a3420d80ca2b041ba826f1d0e40020a8c26f105e283c6128065158208340a884470f221ebc18c420d86ea09bc800882f141e30940328ac12776476c1ba826f008e4a14800882f19f63aec9dd820d00ca2b045078c2524f2281c6438cd7084a18a2223c26f008e4a144178a11137620b40328ab101a621cc63586410d7e15644088817063a1d92212c37504de400420fc82f140e321c42981b91e29093e0328ac106ea09bc0239285200220bc5078c2524f228444dd8a07190e282465e8cfb105a335c558841f0f22111c12793bb0922213c75d88530f5e18a41f689fb0362365c19b86c51f4215645628425102a0efc18d831515060ada248c37504de011c9429001105e283c6128a07190e107c12793bb052e28444dd8791088e2bac0328ac124f2340c5048cbd105a335c558867f0d1631ac3148ac50cae07648a288490d8e06442ac84910f5e205418e8f77028e360a248d27912962142127c41f0f222ac443981510cf2499c127415180ca011c94280d304de20bc5048cbd1f4221241e48ab110e628444dd882d0d821afc0ea855902a2093c5f187df0eca2042223d28506ea019456091db092615749dd872b01a614fc7d086be883f0194560837504de011c9429001105e283c6129279142226ec5048cbd19ae2ea43cc820d2776034c63586411092111c20f808f0cfa4682223cba906ea09bc0239285200220bc5048cbd041a4eec0698c6b0c8221241e48ab110e6283c61287c31eee0c748c9441f97520dd41378047250a40044178a09197a08349dd80d318d61904424879900ca2b045078c2524f228444dd8cd7083e39bc360441f808e4a141379001041a4eec302882f01a631ac5588873141232f433c868124920edc8a293fa841b2ea43cc8ae3105e281c6438a0f184a28244ed8cbd06ea01945608cd70c0a476c9e08dd91bc23ce42588f3705ce123c511859f228a083217fc0fd02a909be417826f2776011c942837500ca2b0466b86051412283c5038a1119f632f46128c87137649e428982ff17522b8c3cc8f391bb212c46f0868b05ce288c8a2894a85ff011c942826f27760dd42898cbd095a335c3028ab10ff21e443d38aeb05fe06c48bf8657031a212217fc2970a260bfc345917f116e195c4c194a485ff3aec6db86c485fb0c7479787f705fe10ca137c047250a01945608cd70c0a034c635882f025f19ec320812e849f2ac443983751e1621920b1ccef1091054633c8047250a034c635864100ca2b0466b8605105e04be5048a07142232f468a89bb10920b244c085970bc62a64360810d133a184c0d680c71b7a0e5c0b140479562) (ReplayFast.packedGroup 6 0x304421d900a844f29dc5988baf178e2e545dc8777186a164437c8a2b145227244c68e2512a625ec4c0904110aa44dc2de86130c221e7411384410a6a030492843b79dce416a116cfc7045a1714719429d908217f414e832f076e42cc35d8cb2853b0a749c545c58efa237c515898d0b723c7a14ec8410bfa0a722b3ca2f137628ac6a9898d1bf6336c2b39039180a3a947eb42dfa86e20aa091c33f105503e607c8bb10d6e2ccc5d885c5169608a407c82df174a2c641c094131c422f3c5c38c9115ca32c409189891b6a34545cb80b91a7d171607c85c511d6429c50e829d265917165d880f90b8a1ade94e94108b8b0b7c5d28bb101f20cbc1db90b3196604542e28b97148a354c51586b70d77025406846b7974a38845e4879b1869171607c80d90b423884365932c876f10041db927f0b890ede197837b2426025410485f11ba6106c41f40f9919203e45a58bb111b22eec37c83b712d631146ee824518a642cc8d884010b8b049478d43b781f22d2c5998b7505be232458c88d917760cbc5d286b71f762ec437c84950096308425e84bb1792156423088791d8a0e845e78573076e06ec1d884010faa108491489d100fe171427985288d6f2ec45dd86f916ea2e1c648881911de07844cb429d8e1a035a07cc8c9068209849dd8b3311922c641c08b7500962bec53d8bb104522f3ca0887f901f2243c496827f04f600540e7c2db0f4a1e9c5f940f996ea2ccc16f88c916322ec41149411123a2f3c48883810682012c5d28d0312ce255c25e84bb08c20a7433c90871f8e1adc35d8a510286050488480f901ca045415583bd17de42140e7429d96ea247485382df174a2dd45dd82c11b4631a42f38b970b1a41a47578337053a045438985c5039d247624584951c9e2eea488cbb11d8a503a464c2df1192504c43c8b75174a2f3c76089891a2a3f94477cbbb01b2268a464c5f5119123863b1821e91b7475c36f91d491933b14a0942df94aa4ce45e4850d170e2f3c16f8b75166617ec6488b1911b22eec06c8b970c8e23245a588b51762206410e86f91d5523265e784951191236699c90a71791232632383811e4636b48e389891a7e345472a40d7865e3b5406b48ab83ce394216fc2df10ee504a16fc2df0eae504a2a7c3370d01140e3c187870a9e140a212c4251001227622e8ba690db0efc204c40b0812005a41bc119022e2f7a40acac9142d1fde1d683668feb1fec72d47f189163d6a3f5cb910f662e3a0f0cd09191e078439047dd8c7a3e123e1c67b2276256a3d8cbb9178e1ec45e047478bda3ef44204563a06a54d223cc4790a670a7433591b488f3034c2d084790c761994955866b173e0aec3a38d6702da2ed49d4853326da1b2a299cbc716b62f246f6802315de29bc5598b450e6a2444790911925b2379429981d703b22dbc3e585628e8f2f1c0698bc91f223eac19787af12224ea46f244798b42008c23c8f910e26392c2808ed7073e29d46c086aa88f31f0c2d08d6701a62f2423c874725b21b2ca89447982da168484280230ba653041d682e109fe11e492c86aa8e8f16846b3908501a6448c24194a100fa3e647709538853b0cdc14e87468f871dfc6c085ed0b4242140698bc92a62140489183ad25b2544a3bcd3f507591dde36d8bb88e8f16847579085183205e45e986371ece005c8908e348dbf039436f46f58762524c00b46df87922742226c7d10f050a4e235872084a702941299104823f0f541638c9480ef008c5e280771722034c5e4811f089a2e7c64b8292889b047c03b8b9101a62f245b78023178a2bbc55986b50bde113408a8d7d009220bc5078a0712e2321c427894f10a6433c1f681b906fa526412e8ee2889b2f1c5b78bc51e2a2ed4226848b1e21113612e8e370f5e3a0c558411f80ee2e440698023178a2cb455c811f173e20bc0f785ef0ef2281c0ab81590e2e2d1468a811501ca0fdc16583830bc60f24410914280ef008c5e2859700ee2ae408f8b9f105e07bc2f78e01140d01de0118bc516de165c37a8bb500ee35c450f8a2b0dbe2e7c2f7844c8dbf008c5e28b6f0b2e1bd45da825d00ee22ac5e48be9113911361978bd9089a18eca6e8bc6889b07bc0b68829104e097436f85cf08fe1134083807f0e920c5c3d78d9b109e2f2203bcb6f0b2e35c451586f5176a097478c807707da1d0e71e8bc88deb34cc6d146df9052172a18fc3b1002e2a8412c828485a7100c0f78371085e0b4c18f91572115103e43a840e8daf03dc0048f828d8f3dfc7138d3c8d431d5466e46819a8636d2330c7bb0d26411a31fcd0513964c02314c6411b81156e33e863f0ab61afa17ecbe705f918160988db5238d17365c88ded1aa22d122e3d06f172115fe8e39413040249d22bac64d115d1576430908b17cd05c60b88ec6892706ec5d740d7905628d477680d7261248421bac6f908e2329c8294171880617ec43687eb06ea05c4431849310ca1fc45f386a105f20cdc93092a48a7f079c217843307ce0c7a1bac3750fd64e2a1bac7eb06ea12ce0dd8bc086eb12cc29f8bb90fd60dd229fc86d1989132e58480f116ed12ce39187010bda17ec2fb87eb099609a44258c91096606ec83544cba38e17ec42585ed1922034c7758b3116422bfc81284cb17d6278a265cb1b096722d4859832f1ab1124e43683b322a1103e964915082e3)))) (q (q (ReplayFast.packedGroup 6 0x178455f932d172e08640b68f1923da2eea2f0c3ef07e23a742f045f7a9464fa42fb8e9c91cf32f41e7826f0fae1fe4424851b0f461e3405a893b1a220c8c30491d70c9a37ac5c38a571536224c45988af119a246c01387e91db20d741c286d68fd332f41e788490c9a146c05a893b06461fa447342e585ca528a171c3cf06460e9487482e305c9239e364899c8abb21d43f1855c8faf0f2c43a903111ce2ac41e5887521e1121e05a8cbd079e212432687d7090d251665e85ad0f320f3c3c888490c76146c35a80b51a220c8c6338c4706b233648ad80e5090e41442e788fd0bde1f5c0038a87128a08ba3ebc51b016a24ec1e783230fae1fa44ce48e783760f2c401c8710fa615723ebc7090f321f5a372cb7b0c8e2e2a231cab714e62f7a14dc26f14e62adc05a893b29464fa414d815d0dc90f2e1e580d3197a118a3ebc93b20a21dc43eb47e98c1a41840fb90e88faf402c1d443cb81a60f2c2a6d49f03750f2e65e83cf0f360f2a14fd103133909be1378cbd037616f40b8893b0a9a0a7c3cd84639732118c5c547758f4e1e8c5d546c9858e4c940fd454d82e221ac6b487d310c60fb40e994a3052a1e142a68a8c8b7b034c137c26f176203e4a0743bb877642fa241c863251a1fa40ef43cb973e31f45c8429f973e118c5c8426f853e2954137429f84de34441e783cb053e21e45cc84831db216f47748b248b7b0e048af4483843a08a44d18b24853f32f41e788490c76146c7b28c7d07961fe413780b51a220c8c0dd8769053e2e2c5318879232e0b1c1ae80e52352009441e429f997a06ec3b483cf1092146c7b28c7d079609bc05a87a7053e296c459889310f2246c4668483043a08a44d18b22890716b449d8d11079e0c8c76c835d0dae0e047748b22853f32f40dd83cf109218ec1e5826f1a220c8c1c785a104320a7c1ae80e50ba6173c01285f10906448c3eb94a100f601f42de90e7073e155436482b519990a7e65e83cf109218ec10c826f0b421e9c3b4851b1eca31f405a893b064600ac11188b31126246c47494e7210a02ec0b2808d07e20a7ca5143cb84de32f41e783cb0f362ac45cf8c7d08f22e422fbc08d02c90f2e5cc83cb04de2e9c5d5806325b2369c7c943cb997a0f3c424863b04de2e6463e8b8b15621684680426f997a09bc1e585f723a22e622fbc26f197a1e6c4018879197a09bc3cd88030eea03641e785f70e1a1e3a401cf3d1ccd17de19183cf1a221dd406c83cb197a1e6c2fb826f079e0e3c3c787d122510f2e137877501b232f41e7838f16f61e6c3c78b810e1a1f4443c874b225109be1e58b7b07961dd406c8d1106821e6c5c0874b1a3a09bc58388e707022c821e5c77501b20f2c3cd8d1110f60c8c1e7883d0bef1d2c3a98ded1b322cb21e5c77501b234441a083cb0e961d4c40143cb90f60f3c1918d1d108a2c342fb91ff1b32015c10e83cb164d1dd665e87751385239e1e7832306b2311c1a08a5d20c642023bac8e712e621ec1e789cb0f363f945c088df14de2acc3ba49cb997a475c5bd497390f634444b98d1d0e9630c24b9cb77079e0c8c5848d99198e2c8a473c8e712e62e2a4e1c77d1ccd25ce4738b7b197a0f3c8eb48e791ce299c5be8aab171a3bf43bac7910f4a1e9c05a893b1a220f3c1918ff117da1bf438d900b29ce1dd493448e786461be446f899c889b1c34226458b845e07ec3cd8ab30b1502d64738ad7016a2bcc688897b12e6311c10e89a322c62b1a4d1ca590eb20c742fa85f1155125ee8648aee92e721e44b98afb14aa3ba40314973837e470c5618381158d02d668883cf064602d40728359070a2b0c02f805b0106021402e808123f20d74111821d1b4a2b1c41688e715ae29fc51d893b197a21243c881bb0f361c6c31d8aef133a0c744b98adb0c1a418448b94e692e7086433e80fd04aa0a3205acd1100be016c041808500ba02048fc8da5158e0c8c05a8adb0b2e267437c86fb15ce2bac6fa89698f362bba05ac8e715ae32f41e786090b421c1c42481bb0c7608642e791a908c202d44198969141e2b7c4b885eb11d902d62d080850106020402f805b00ba0e145618d67016a3b74569889b0dcd25a64198a1113761a147f74963941e25c4476495b87060e145638ac3063a100c1b848e7997a239c73349498e1a46e2473c58f06460f3c3238d11133a239c075835d0e362b8a473c323133a020c040805b12762524473891702ca3a7487449498646267453f8a3b129222245f68ae292931bf457141fb8e3607ea4a2c381079e09d452e8dc7154e444a4a0c0d3153d24b63268cc2893711dc4b1849a923b0f246614911891646aa481c82f1412323c6028c93240e407a477c239065e0da47c883ac91b305e41e248bd917a005a07cd1c301f1232652680168d970d2c761467d8e9e2b122b0c5610cfa1afa35dc3cd29cd1ade65e8ebc8b7b0e7c355862e834f1bfc0b5c3291245038ea1b81a7034605ac28080e28a07524ca918378831b06340c88142853b008438a8502844f461407c829d0ea20364796905b0efa0cbc1db938b0ed2089c2de8ab314de2bbc5968bab1bda2e445da87a70b221be43d284bf136a274c5148d97128a502c28989028b7b03641a0879b15c62e2c5d38b27154e298c68387b51bca213c1e48a2b14520d9c4c68e25197a260407291370f42184c30887a30b7a) (ReplayFast.packedGroup 6 0x2d449d832322b6062487481f717560a6e163802b12761e4438d94e7133a246c2cd8599112108660fd8027197a0f3c424851b01860b1c01580b506463d944578dbd11fa2eac111858a82cf030c01581fb04de02d449d8d11197a0f3c1918167178a2acc5898027109215d41c284431ebe09d4163851b112622bc8ad82e311d223f46d48791045e281c0fb8c8707523d840b24167997a0f3c0b3829b00c609a410c84e118fa2a8c2ba44e1997a0f3c424877d0b5a018c134851b01860b1c01580b5127634441918b0917120e147af82751b52224c45782e3140e23a447e8791190e08bc7b087608433182414d8cbd079e059c42480c3191e06ec3b48219272a1c7c27086511aaa2c2a270cd11079e2c1c1c2827505c508662d68cbd04de059c1e788490c7606ec10c87690536018c33e8609063a146c06182c70056087405a8323051a095405d82e3150e2c2c5868f6504461c6c45788890b322672171ccbd079e212428d80c3058e00ac0fd80b51276344419183851ebe224c459915b232e23a448d8da90446539c5038165190e3d8214dccbd04de059c1e788490a3618ec06182c7005608743eb80b512760c8c7e18ba10bc247447b288b312360a6c59786c9063a26741468255175a4f0c11187910432539c05d82e285370d04134813082cf030c13785f7231209bc2fb84e105362cbc43e81668bef138414d86b51a2232f41e78849053e17dc66c82be8bef21f41a0816703550afe19180b5018600ac65e83cf1092146c364899d0b1a0b1c459891b0d6a24ec68883590b62456c2ba860d000e2a6c4a294e6853f030c65e82c7079e212428d802b03f602d449d8d11064636947cf838327d20d6466c9197053e16c415f44e18d6a030c01581fb016a344465e83cf064617dc424851b058e1b5c6d28f9f07063364418919719f6138236bc26f0dae2a1c57f85750cfa2c222bac0c3197a0b1c1e788490a3600ac05a87e90ae91b5e0618cbd058e0f3c424851b005602d46888323070a110c7af877522b622bc04587e88bef030c015826f016a24ec1e78323156e17845c985f7165e1d3c5d68bb70456088c79286f9133a1e94830900b122e1e44a7345f784de462406145e18cfa178214dc87d0af617dc35a873304de2adc29580a3018600ac0fd80b5197a0f3c424851b058e1b5c5c9864d20420a6c5df91971f8208a440b831d165d1cce29580c3005607ec13780b5197a0f3c424851b058e1b5c39985ad0eea2a1c58484870c9a465c45782290fd11dd60618cbd058e0f3c424851b005609bc05a8d1106460e147af883122b6283c77a8c2507e2016481083ef0d9249e4545874f1db91cce0618cbd058e0f3c424851b005602d46888323205e0e142218f5f10622a6c5bb90211de91b5e5628f7b037517de2bd887d10221f540dd45e1a3122cba0a9c14f02a617e455c42bf8c1a456a0b3c31d076210cc0f38add02ce015c8c5429f84de24ec191899d00b21dc4a51412d90fa0dc2073c043002d030e6888323079e0d7465e88490326146c14f80291db21f5c13780b5127606ec3b480e70b62030c15f80f7070a04b41c08ab7179a2eb459787a71bea22cc5db891b05c60e9487494e7204207f43e485e10c123b3a2f0c7c9103a456c28984991456389439942e3912623a45c1858d0c76056c306915b02ca2e4c35a81a90c663d9c35542bf997a0f3c424851b0fae02d449d8323118e233447188930f4e0afc87f8bb107520fc4306816481cf344419183cf06ba32f442481930a3600a476c826f016a2674171838501ce2adc8698bac85c70c8c4ce8cbd03761da468883cf06ba21240c9851b053e00a476c81fb0fae09bc05a893b06820b8c5d68aa71762465c1c182bf21fe06ac6fa83a9174e02fc3828703111a224447488cd123617848eb80f685c732f41e788490326146c01480b512760c8c3d38bed112622cc47488cd12361b5ca7386470bed0a7e6888323079e0d740148ed903f609bc05a893b197a2f145598849070a146c0c981bb17561dd43b48893116636f4466891b0dae16c4075829e83f709bc05a893b1a2232f41e7832310921e343d1851b0f36239c2d689130c9a07ec76c835d0052224c45988cd12361b5c1c28bac83f7244c49d8cbd079e1f5c3fc878d0f46212428d80b50c9a00ac459891b05c6183447f879b064626740fd80271761244e47385ad197a0f3c3eb88490a361e8c05a8d110682244c4b9802b134609a41c1813119b2270e35a915a9347244c4b98cbd0f360f3c42487a30f1a24ec4e5491384de2ab2473ccbd016a09bc4e18a730fae1fe45c186a71226238c75e8bcd11ce0f3c424893b1a220c8c01389a306ba16c407585f7133a17841d249c391ce32f43eb87f90f361e8c1e7878d109224ec4b989c3170e009c4e5c9a3031243a417181f7239a245a4d1c02b197a1e6c1e788490a361e8c3c680b512760c8c44988b30d9223a447f891b133a08bc17180cd1345270e4b9802b197a1e6c1e788490a361e8c3c680b5127634441918ebd0d4e22cc471891311fe0b8c2fb8359070608bc00489a383ee53d22fbccbd1d7a0f3c424893b064616c4075899d02ca06d42fb4973997a0f3c3eb87f9109218ec28d87a30f1a02d449d8d1106460d0476c835d07060e1401481930356224c45988af11d2233448d86d70b6203ac4ce85f707da)) (q (ReplayFast.packedGroup 6 0x16c02f80b51dba033c579829b05ca20c45078c2519ee411c05780ab19a609f41238a111a061fe453f80ad147608fc0a080bd0bba22043958de113ba1be43d542e585360204041805d010a016c02f80b51dba033c5798aef0f6a14b473e89f285370a6c57b42bd8a8e0af46bf429b819e2bcc14d882e857b2f9c0f7903685370a6c5778afb019e2bcc05780ab141e281c6698d15057a2b2c1728387158631844398ae11afe0454122867904f2425410e807115ad0b9615e8acb141e334c57d80af015609f41228ae0857b283c669829b15de2bec0678af3015e02ac1c1816704fa2b3c122840d066e0dfc4398f552491033e57b897b016a3d446c5808101060174042805b00be033c565896d12ea001c44f8acf07ee35dc8fc82450579033e43c808101060174042805b00be02d476e883d0eae47e456986f905ea0fdc2018afb0dce0b9424a896b048a34546298f5b022a2b6c2f38679019d01be2c8806e85eb0204041805d010a016c02f80b51dba47e437c8879107a1d5c56990b3048a0b9637384951ad625aa171c3311ba642cc1048267014a0bd4436426f88fa172a05ac0b503762bda11fc3871a3602ac0568387028502d657b826f016a08fc579870d05ca157457d882f141e281c4fa8d1505c6122c1978f5b15b620aca1b835904c61d021acc0af01621ebc3e8880115dd0b8e3868bf10e7e0b8c57742e595be20bc50889bb2306043433c863b0c82194456d8ad70b422ba211fc0850106020402f805b00ba429c11f40b595ee0214041808100be016c02e80b5047f2bbc3cd91f8816b2b8c11f8acb15ee09bc6138245057a242405a8acf066e334c507870d07ee4cdc80d8af30d0221e469f82cf9172483a11fc44d159609bc38680850106020402f805b00ba47e4167823f1d310b3e167826f184e3a6c1378af70792309c12282bd19a6283c4848cbd0e1a406c579868115b6475c2238ad6857b08a405780ab04f10aa64188c75217109be15e805d00be0204041808500b647e457b826f05520b9457942a9870e0e0c5618acb065e3c0c57b8adf105e28444dd9183021a19e431d86410ca22b6c56b89df1f8909be57b82bd00ba017c0408083010a016c8fc8269015602c41ac8af3070e0e0c5618acb04de17e42f7882f15a62b5c5078471055109be1978f0303de1c343cd8aef0e9a21f44079037157249b400b87a904de4e4a1acc05d00be0204041808500b647e4172c74b12d10af615e8af30e962bbc14dc05d00be0204041808500b60a6c8fc42e38f5e14b215ec05d00be0204041808500b647e44188a0f19a60af485c42bf88fa174215ec71f106a283c4b888ed0e9a0a7e577829b8f362bda13ac70d0e924ca41bd426f8e1a1ce4131826501f63cac00b422f9eb62e42115cf5b172908665e7944510a907de2e984611185059e003839882cb001c6b9416183ce1b8c07ccfc12819033615583c4818701fc94b8cfc817f15145e4406381f2504a003cd1104de1f5c0318bcd000e2ccc6d28bb0811b17bc3d44007817e033413487d700c6030c01580b5127632f41e78323174a31f442482c70a36224c36488e9133a0234003800903ee30a205fc7d703f6018c5e4831d019a09bc5e680c3016a24ec191887d017e0e1458c91c907620fb47be94a327d219f40fb82bd172e05840b240bf8fae018c5d887d700c60f3c061826f03f62f24688832306b2059c05f887d063a033405a822b0446059410c8b1922ca472210cc323016a09bc3eb80c300c607ec5e480cd044634441e7835902ce02fc1158165043a2b7418e81271551059e68883cf064603343eb81fb00c62f2413780c3016a24ec1d290e907da07dc15e91c9163209d40b28add07da472418e821d1551059655f802b0cfa1d3c5cb8bb117763c9486f412d8bd646da066c7d703f6018c5e4826f179a24ec6888cbd079e0c8c4249145031233645d283a5070a0fb48e48b18811b32f41e78849018624eca5193e903ee183400340878cca2032031c26f03f6001455b8167018600ac05a893b197a0f3c42482c70a36018c04394a303ee02341348229232e1dc4061802b197a0f3c424851b058e02d46de87d706460d04243899d0262419c4e1408d997a0f3c424851b01860b1c01580b5115e09bc55b83230d921fa4003899c810f030c0158cbd079e212428d82c7016a059c0028063112624d4466826f024e344419180590d920e341ac899d0b620b5a031c26f03f62f1449d83cf06460d041c781810cae06245d083a510fa07bc1f68e38800b059c061893b1a2232f41e783230682212410c80050cae062466c829f074a43a40d583ed03ee0c740968aa305362e62002ccbd079e212428d80c3058e00ac05a893b0646224c45788b311d223f448d82bf00c609a4364899d000a15d4003800903ee0e8c1d483f102c9001e0618cbd058e0f3c424851b016a00ac459891b115e23f444988e912760c8c117879129ce03340b2808d036a0b92002c005010e001c551822f18fa1e4430e42bf818600ac65e83cf1092146c16380b5112623a46de821902ce24ec19183410d6a21f40f7829f0d920afc4ce81ab19ce0fb4a5193e903ee0334306915b02ca021c8334219997a0f3c424851b018600ac0fd80b506462acc013857504320b8c2d68ebd0d924f944ce42e383f62acc65e83cf1092146c06182c70056) (q (ReplayFast.packedGroup 6 0x3b7c1e482d525c627042408a9f0baa165c33785e515464b3c4cb403d8072021c0448ab7021a2aac5478383070a2a2c543875500a60cec12e8f19057a053201cc0391546050409c403982762a2c09c8a0f19a600f401c827d06062a9c0438abb01122adc0868aab008e1e6c559874d0fa2282a09dcabb0e4e2b74043413981124522043c13915662a5c1698aa310fa022455b829f007200ec01f882f141e281c50889711a2a340c25e84bb0bca179c2ac84610b2e19e454f86652352021c37880e5150e075409d42d381122adc41781418282281a166c791155d0af6388908e85533c0c151cddb25fd0a7e54d8089099a2ada14dc403081d022e43a82bd05a502260458aa30112050668a8140811304345558089152e1d44724810d1556022454b875123fa2a8c0868aab01122a5c3a88abf107a287454d8685007e285c6a98a2b136621e45598abb0ca21fd46ef4141807600fc2f38a450d0a0a7a045c089152e29840a04089957612e40868aab1566022494a8abe8113001414d810d15562acc6288aa31576022c044803b146600fc34285e71aa626dc51590431bbe2a9c75d87a717ea27a43c887cc853f250455f429b9536163c01c803f154e11c425d896b1a2a44e2112c0f114d908360c3916a8397001432088490c22184c164850f030e465a086c10d153e165c01e803b007e2a9c37c8e72821b043455b803d007e2754553410d821a1c8c0e58141189e03620e5c0d3157e043455186850396354c5158e3307422aca0e5c0d3157e2a8c342803b22e90436391803d007600fc0868ab7154e351c4ec89570a5e2a6c0e58a9f01a60a8c55f877f15461a142f341cb821a2adc09c8ab30eae2a5c01f803d154e351c4ec89570076165c16085e915461a3c0b8806282832acc09ccaa70f362aea086c723105a2b1454f85971a6644e207cc43b12ba25e4275879108ed033e0689212816b00142ef8d27132e19146478d11181102b6197825d263234b4847914f06cd02ae51e8b3c81370acc155817302d213dc03f4085814621b2041c6591fcd001657b80b5158e001457990c923862bba040c57b002d01a6337888680bf21c40e58efb0fbe0bf202ec09b00fd016e3238dfa800b02ac5658069000a0cdc067400580d220d402e805f0102020c042805b23f2043457d80ad15be02ac5658a09000a0fdc567800715ed0016504805d00be0204041808500b647e40558acb15ee1e6c002887d15dd001602e805f0102020c042805b23f202d4563879b000a2bbc567831d085a10cc96181e70b0203e40dd410d815a2b7c05a8ac701562b2c034887515222f9c92480cf959e2bdc058c007195902b657b879b15de01a405680b1021a20cc57d8a1113761a1436240ab81562b7c0678a1113763fbc33d86850e0d033e0348832815f058c067406995ee0504577806915be02bc4178707141e27d44b881390a59050657b806915be043457d868500d24df2086c0b5158e0c7405680b1109621cc6bf91930e0e19e41e486411c862122057c6411c5a0432034c06915860e1456580ab8156050457780af016220046b889f2828302ac05a8ac710fa0fac57d8af70282054441741558fb602720a8c87d140e321c428884f07da339c0f38fc102a1050643e80b5158e0fac57d831d015620bc5038c8710a20fb41128320815702d4563814115de1ebc7358ad3015602c44178a0f12e212f424583931b15050605a8ac7065e1ebc0a08afb113604e20a0c87508062a441664069816a2b1c0f7806915de20bc50789f512e214b43d7813915f621d42019373059904e63d780b5158e02ac05887b30f6a2bac573825d0e1a1d2466e848b0eaa430a034c069159620b405a8ac7010a020c040805f00b6017418e887d23921ac44ad83ed07ee0ec41e48afb159e3df4191874f0cfa20bc8fc8edd15b6282450386f91276321c7f883a50c1e214a034c0b5158e0cbc04280830102017c02d805d0282058c03481390bf247e40aa8053144a03ec228845709b1058e25a823502f9050605a8ac7065e033c0a0813982722b8a0a0c0b5158e0214041808100be016c02e91f9028205563ad829e8283017402f80810106021402d80b5158e47e4106829e80d32b5c05a8ac7010a020c040805f00b601748fc813900d235b209ccad715a620bc238896280d308e411a85f900a601a40aa807f022a52dc2be847b12221352067c109096a08e497d40b5819e2bcc14d80ad016202d456f86851c5a1b1205ac0cf15e604e41c38ac3016a2bdc4178a0f12e2362c2fc81ef13ea0aa457791b70c7621f45048cbd02820fb40b142a985360204041805d010a016c02f80b51dba02bc05887b51001050614d808101060174042805b00be02d476e81410ffa2bba0a0c0cf15e604e41c38ac3053602d443e882f141e281c4b88c871b16214c33c94048273050456180af0156033c5798af71062283c669827d048a284468182a9043a02b411f8acf02ce2b2c197837b022a162409c423f866e4b020a0c29b019e2bcc17280b51062281c643814110a619e450789710d0a08fc56f41418102020c02e808500b6017c05a8edd015e02ac0678af3053620c45078cd304fa05043948245140e34541f6884d0981050605a80cf15e60a6c1728831141e25c482386791ee62b7c0a08ac3047f21f4a028d8a82830204041805d010a) (ReplayFast.packedGroup 6 0x2e2c0e78b89029a29545bb885916ca11c446f887b187e2c241d98b2318fe2e3437c807303c225b20a6cb95039e2e2443d83b316462e2c59d82291f2e2e440a6892b182e0664584838105c62ddc1128a7116c90b8e0e78a55171106665c587251a3a4a745bb874b16ca43145c6414d972a3e5c5c88033238e0c8c1d98b23171608a41e481cf1712311c1ae838101ca298446a8b08810b21dc63f850d187e22d2019cb8b172a2b640cc92c3039e2e2443d8085167631ac1d982e3006605347488eb70e960c54133823e829b0ecc5308ab916ca2c8c5c58fc1100e053465d8b0914ca2dda019c58110f650340198fc085c70fec1fc84171f820b3ea06857b0b0222ac00b429d80fa0c6c155829d287d06660e78b89187621dc091cd3f07ee0b3c99b4085839e2e245c58b95010a17b40914085876631ac1988085146a16ac356412390c220fa042c3b318d602141f283610332484477681230e1a22d20cccb8b172a073c5c48861187d0216198836706ca02dc7d78085021e066400e801f01f509fe3c88b9484f70ecc5918b8b045241ec628874b16ca2ddc68e8b09070241b471541cf9f122e444818b77039e081c58441cf80c62e2c7c48b951722429c5c683b316461be40e791c712062ddc35a8a5b1c422d947e3804b092a39d42c58a1912d61e9c3d291451bae12e406493d0839f3e245c883b3039e2cec85383dd07ee0b8a0e7c90316ee3e245c88e2116ca0ecc591887920222c240258b8b172a296c1148381097a242c494827b04fe00540e744bd80c6240c5bb8f8918d61da45c8887920222c241d98b2307022e2c1148e2116ca012c5ca86b514b6287c51587a71eca1e9417a891f13d243ac484890f1a12340c4b38fc71a76377c7f9894f0ee612f43e649459d6e43424a0c7911715244e3dd83a892230e8c3b846df8dbe2122481c6b51f8e240c5b28b8b0b5a1ad43be8e131876429c5c6490397162e543cd8f51172123f603188791a7e23b61138490919f0454467486190ee2b621d9cb95238630c218cd1c707660c6443048e7881a218c2aa8d8703a2338a241d0f102e2100c24148e386624572463c0a501421aaa45dcf35074922e674d87850e72478a338c1930ce1148e24a8522916f1d342c18810916719e431a8fc6915f082409d48ad80d625820e9c1d3248d14362f6850c82770ce409d489f875a3e2c93f461f8c3e13aa44dc3ad0b9d225638688949133158c76a817c912b1f943c448938c3a184a253c70f094d058e41481628c3f25e41d4425784ae286a20ec8cb05ed0e7e2f985d482ff02941d88cc881c7107407185a10a021c4c0bf839e883b038c010817701420cdc20583b881c705dc071948b067e102c65540e3883a0cfc2d081d303a2187c071839e883b168419f80a3083a074c0bb83c71c8208440e881d306f9038e0bb83c1195613e415c80e300fd1e5e3cc879705d922465d0950d0cf6034c5c94047936e011a446c0b70f05222620783a4910b13dc3c048819e522df242cc62314c2089a42bc3c505d921363d282ec908b310c163870688c70e8c17640b59772182c3bb946f1132215201cc039016900160028462906f00148cb480f807200144814805800a3fda2b3c0390acd0eae01c800507551ff601c8005106d073e00281ce8feb001401c902c8f8700e400287c28fd300e40028a388193001406447d7807200144a547b3800a00e48bf45278072001429347ab800a43ca3bfc03913611dd60028ff48ee300144fc4761800a26f23a0c00500724442399c039000a36ca020c005007201020c5c039000a062a394c039000a407a393c00518210f6e00283da806f00e400280368e0f001442c46a7800a1a9a152c00505491b9e01c8ca08daf00e47e546d1800a415a2edc0390bb514de00280390a6d1b2600286d087b300141ec46818072301a33ec00500725262322c0050072365230ec039000a402a307c0392205183601c80052365138e002803909c517ee0028dd48bef001495b45e18072001492145dd80724a822d8c039000a3f422cfc03920c1162e00280392141162601c91a08aeb00e40028c128a8f00142cf4545800a405a297c005229514b60028d8c89c300e480244cd8072419a260c03920ed12f6002803920b912ee01c800521f512e60028039204112d6002915a890f00e4002913288d300e4738445780720014234445180723d5a007c039001d113601c888c888700e4442440f807222221e2c03911010ea601c800517b90e9601c800511750e8e0028039116d0e6601c80051129024e01c800501250d66002889285fb0014459406b800a01aa17bc005115d0bd60028bf485db00146de42e5800a3ec2169c005007222b2166ce271d190afe3d78d74857b0ffc73190fc853f1254693427d8aaa1aca0a6c1e510ee17ec0ab8845100a074437941459a1201945d78b85095224fc39041418bf20bda09dc37b1c3e0dda09ccc53216630fc70f410d828a0d9a043c87301a60f741988cb707fa021c45c81e3003e007407d836681130bb457c408787ba43ba023c039129e3aec742403f8be600fc76f403d866620a42f9803c807f0ccc414803d82120afa01dc1ef10ad00e601e8039010e022455b8abb021a2aac197803b150e0e1c545809d04ba2a9c05184a104ea0b3201dc03d065e0a7c0438abb007600fc2f9810900e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x906404886f249208fc69f8555220108b630091c0833f038c70940d787a612e2019d21100f2067a00cd4370e1a1a6c34f8627003100968258b1e8037006c7a88025006621845e7801b007336d40ba88ec806721845e78025178e006c5c28baf006600e43118ba32376035c5dc41e1932e354c6478a2b1bf616e4235873281af006c0128b8510c22f3c619833b25ce233c5e0403990c22f3c3058bc7003600945c282271692078458b80f100721ddc116824122f900e6012801b10c2089c5a48b8503c22c5c0788b31175e00cc71f8bc7179e182c1c0803909161d4406b802510c22f3c305801b109e39242e2424190f6171442741e183c221845e38bcf00662ebc12086c717710906475801a83c3009400d8861044e091411f944082e705cc1e040d78f5e31249c540c994522604515898d0c9216e40c28612803721840128baf16e6032401980d703c254bc00d41e181ae03245b98025175e429c5dc887916d9035e12b8025170a218406480330b2224fc5b98baf179e2c5c02b80d7169241ac07885bb131231140f08bb906ea2d7c182823e83c3135c19c824081af0cbc12b81e109ae1c3401280d6860b091469e91c3178d078643080c900662f3c5b98025170a2ee45d7893f0b221be40f089971b5d095e2548bc1019200945c28b73175e21845e7860b04ae429c804425799a22ee2064c25710f600940ba80c9187e083a12bc02510c205d4064860482eb36d406c9097062209743a984d70e1a25240ba89fd1d9a07441dd837c8193009406c90a7178e0cbc5d780c91daa1e2c5e0870d05bd0326a97832f004a03648538861170a2f3c5d1938b09ae1c3416f80d704c60ddc62983ed02423494245827480372f1c5c2877d0036234a05ac4c1075100960128a551745009635a8baf04ae2ee437c8861004a02d458b8bcf14ee1a1418285f116e651bc73a887923862cc42b9804b0b16235c4b58dd7019228ac69d83ed1c1204542f3899b184a351c122877521662d22182cec50049095e8538024843f14c410f422b8c1e1c8210fc3a32aad009610f8025016a226446a421f843e17b48e08024843f009405a821f16621d4c66392d900ae095c3a990a90481087e1348861004a02d45e7938b0e1a087c2a788990921087e0128861179e4ebc10f938b0e1a2f1c3dd87bd0f5e09a405a8b1717462ebc53b80330d5228745b9909b060a08ac522848b022a37a469f817d092250ec13983ad09fa4c5ca2943059aa626dc3cf87c2853311d4390421f978e02d458b8ba310c22f3c0128a77143a2dcc84d821f0b42213c84d8b17145625bc82c935508c2122c9c588971acd087e01990e50b2e109414c8a2f060e0c144dd87c2804b2f1c05a8b17175e21845e78a7717721ddc37c80250066087c5988f7f0d8e28ac12482471c4a306c67b87fd1cd115ae2b5806b130d087e430802525b239fa012c21f1f2617c467c8861004a51042998dca804b1c944308bcf043e3e4c5e38bb9016a2f042f885a110823d7401285cb0ba219ac9fa889e843f087c3a3905a843f12b45dc88610d6a18aa05ac5f521322ee410f87590bb2218431588610bea426410f87590bb22f3c3a380b491ab21845e78491088e372a2fac21f0bea21845e78ec511aa109c2488337223e08fa46aca550bea3b14808886111aa4fe419781091dbe28d46c88f0891ab2ee42fa8ec5178e29545d78861179e08fc12293af0d8e4f6c2998b948c5718ac5e348d397461df46b78e2890c347f4430875d8ea21d5c3ae886f00cf234c241806691a7100c43781711fbd22ae104826690c322ac1d08860915705c406981990b2e3b4c430874b175e2ee437c946f1ba239da430c86f175e218437c8b7302e2034c0cc8ed30b2e2662430cbb9271605c44378eb081c706ec33c806701c6018a35ed3ad05110c461888d6681c74e5c0718861214e1af2430c84b1f8e19e407f879b07424ea2071c84b1f8e19e46da879b275221e471080e28d7b1e6c14445a786661af42d390d5085d21663d182f485130a245cf47fb8336483a3b9c0eb01e6215a392cbf901b115e65e98016880f43e41dec6850cf6018c069819881c7038c2d090b120d23f041558fab077a1e1446c90ed2461040620381008ae31fec93d452583721f5a08ec1070239143619d918e801f207c19283270e42003ca9e42e387060b8a25ec8250b9d0feea5b837a87cb1c4c7d243b386120e4617e89208633234c1d242ff894215e426d42e3845232a2147c05304fe005c12c828f00fe120426e85250b950a460908f8684ff014c13f807f1c6211f41478255296e0bfa147c28f05a20a4213fc4810ae2137213dc7a5171508965ca8b97039e28245038d15191e06645c981ef16ee40dc1128b6508e237ec46f863b14d203940a981150242178c00b86790af63e02112cd15190e32f40f78b771af617e48db88df0cf218ec44183ff2106214c4a7884907221f5a0e7c199105e2e4a0cccb95186200cc3fc876f029b09fc5c5407390d60e3c473831880673e245c88073039e2e245c582e316ee00cc59d8c7f10b2237c5c68b650df245b2019cf8905c62ddc5c881cf17120ecc5918b8b00662e343a5827b20f634744958b651612305c1c08224806700cc8e38f89172a0f3c19183b316462e2c1718b771722073c5c48a6116ca322c1c0952f161101ce5c58b9515b2) (ReplayFast.packedGroup 6 0x1a92019c7110e1e03ec2e140198032052c04280f90b5a03640cc86470b2200cc50f898d0246029a019c5ad01b2066406889d3021a164401c8171010a03e47c98019104e1bdc8eb81bb07921c54389836711ba0b845d38c5308ba370a00cc039021a02142d680331756029c00c89fe814f043401c858f2a5e02145d580f916d2298c43d83410b5a05c403181990c5a1b947298ba7198e029c4d28a1f14561db430891d71c7a0e5439340a78332163c4c68c3901ca3b54a1d40338072043407c952f010a16b40b880630066066446f864727161da40538a1f131a048a053c64723ae0f243cd8b1316de11c48b6868f0b6e1be40f08989014e1782019c085021a00e42d681bb003321ec06c8cc71b6a4644a97801900660fd40f686d50b4e39841b3401987ce4b8c1f491bd09f23acc4158019139e0284a01853e80670db41b280330665048e60a8f9281a304346478cbd11b502160918039021a21dc61f8ee918fe16b4042832f1156314c09c80d0824702840528039021a21dc61f8ee90b5a0cbc803812501a1046e0f2812102ad043607c80390292043443b8ee9023606642c8817502462da45868b27009603c41c08a0d18721a8c8e3412382ea046c0cc86470b22043401c88771dd2052407c8123143e27244c68025033e36b4582419f845242da091c1990c8e399c8eb91c70792048a0bac11b0332191c2c8810d007221dc77487f9029203e435a8a4b167e2cdc5808b1b08e2012c2db898f131a25c450f905923ae14543d383c923b2261417a83d30246471a08dc10d007221dc07c85ad0235043601c817100c616b40ba810d1b6a1242086c1990c8e16440ba814901f200e40b88063152a2a143cd8b0d0dba18b4086417581f2052401c85ad02ea066438592750b22191c0788c39131a287c73391d7238e0f2443d8122829354bc01c411b81b236d43a581bb0e1a1f446138bf10fde3a6c9208c36821b36b40ad898881f3461401c40df87ee048c1bc837707c2483c15c8bd304cd03260ae80f5089a2332037c9510ed9019e4568476807300e4033806f0192217475881ba819300e4437803900ce28fc0dd406f9b9e00e2033c039019216b403780670c0103260378039033e037c1e4840310de10b406481a5085e0c7418a814925190326064806f0bfa42ea06fc06f0bfa03245b5812701c600e406981990b22067c32885ad23ae391450f8a19131a354c06f89510b6e425428b91350c22142c0d6811b01f22342064c06f0bfa038c0cf86510b5a03240868f4f19e5043601c886f0192038c01c819f0ca216b408680231c5226dc6a98c5e821b0f2403991c7079e2cfc2018c61085e0cbc08640c981c600e406981990b22067c3288ef3131226344a88a1f0c261e6c011886b00e6471c424839712463bac56084831ad1019e43791fd24661d5c033406f9d8e00e601c819f00c616b432883a123861d2c06c81990cfe01bc098822c80df067c03185ad00720e843a580d9033219fc2c88757238621e4328832f00de1b040ea903704ca22ac85983ed10a628ac51480c9131a32f44c084bf0b6e212430889a70a161c64164825684cb067c03185ad00720e843a580d9033219fc3ab8dd31ada0f2407291d701be287a0adcc8712a2214c0ad884e84b719fc643895110a6253c2898613036a1f5a116c5ad238e36d40cc859110f2048c1e491d71bca2864643895110a6056e4a786110c2606d429c87d6826f1f440dd40ad82b64cda01cc19f01c602b401c81370b5a036446f819900c649d417981bb095a08b4427894f04b6287c50c898d1aa633b42e68d5107fe3dfc0c5425b8f5e194442491d10792471c6af8337071634fc11f82b10782099c2ec8994845b16b406c80630ca228ac4c685cd0f36159a09bc063007216b406c80ad01c6067c32883ed23be28ac517898d137617343cd8e290ace49d201cc0390b5a018c056813707ee124201cc0390b5a018c0568137092208fc39b873904c634fc75780dd08b6424201cc03902971c340dd40398b5a018c05681370296098c132883d045a00e447e8199022a096c021849f0e7e1ebc734425b8ffe06ea116c5ad033e018c056865101c604dc0a582631082180409891c7066e34fc28194b70292128c16582bf0e7d052e0318d77092104de8e0825d0ea604dc1bb837d104e0cec799822d0242052c12d8016826f1d4c12e83b10fe63cca056c137053e331c98c8753083602b214fc19f0ca20a7c5158a29131a32f442483c913a203946f7429f8b5a089c09b832f01c6067c031829f10a6213c1f687af156232cc85985030e1a098c16f94b703321aa427e84a30aae15640378ad0853f0cbc76a80d1190632ca09bc0e3033e018c2d6865101b206641828227065a477c18883ed16de29bc5da80231bda2cb477190b311420a7c45a804b0b16091409b821d1ab90cb62d680d901c6067c3288a2b1452037c65e86de8623477c42783ed0f6a32cc5b58115095e38a2182c5ad01b20664071819f0ca20bcc2ec80751f6e067c2d680d911be066407180630ca2477c6ef83ed196604547f581e111390bce3288f93060a0bcc7098ea6860f1e9c17643058ca228ac517898d1376436c3ee425796d2298c7148836833f43e47a885ad21f245ec2d6850921f216b42098b99250a2d9c071819f0e960cb440a419f8b5a03645cd8509033d)) (q (ReplayFast.packedGroup 6 0x28446818a07190e283c4b88a09197a0cbc52d8365193235b442f83c916a2039428388491a0a050c08a86b918c22e5c429884f22ee14dc5c541d583322e4c0cf80971066282465e832f03aa0d946b6885f07921204424863b044a0eb45c581bb0f3613dc8e98b90844b06645c98b89033e20cc5048cbd19322d448a2885f0a0e281c093813b03e6067c0cc8b9314b609141318b8d17161e9c78386f905da0bdc24b86e726be103a0eac1991726067c4198a09197a049c0ea89d107924b8c42484810c76174c457817c83ab06645c9819f012e2e244198a07190e0cbc0ea820915c22e5c641837683ab0d841d6847d02fa025c0938b8b047a1e441688b8f0e26070424e8bfa83830cbc1d8842b0166070c1394097865e3eec59181c11dbe27441b28b0900aa039410e81d527ea01fc1d68b8b05a208941618b6508fa1e6c5c880f9281a37fc04b8320858706645c9832f0c7d08960cc8b93065e067c2f5883116ca284402593011a0609149d3813e83ab087458486b5033e06645c98a5b0a0e07542f5839516ca012c7038a0f1422334c6818fb9027e06340a182c3035a07741ac88f283ab19bc11241c19646070402a92e307ce4a5c1e4850716120dd4072839506d600840ea8b65090215f470884dd27be04ec39d8fa283ab141c1ca86b50b5a067c0cc8b9314b6381c0258a111a06050c0ea806917221e8c661818f09690e5635a85ad033e06645c985eb16ca381c0258a111a06050c09f81191986063c32e890d03b90dd65848507252e1ad42d6819f03322e4c52d8d6d043a0dd42f58b651c0e012c5078a1119a6340c7dc8cc3058a19c425a43759ada0896457836a83830f9c94b92e303de04242f78e570baa120455c419f9862040c0e0819f16ee06645c9887d05ba2e5c19e8b09070e2c8c07c831d04490d3e197809f0cde03e443e88870dd60d3c20c809906d705f46658256869f0c741b5842c867b07bc2f780691cae4b8c227803f1571067e0cf8b8a85e745cc1d186a6833f070408181991726067c1c3879b172221f407c83eb172e2c8c18e81c110fa06645c98225905e205c0a8c7af02a1067e2d681c102062c240cf808b15b221f4112419f961216b4081834103322e4c13480450712237c5b2893308e23fec26787a7033d0706081819917262e240e08b23070e2c245c5833916ee1b344178b9105e6021c5cb8fc707690bce5c58103038206645c98b23070e0ce45bb877d171220bc5048d09191e0cb4179871908d632f43d287a7140e296c5a8914505da176c46f81a6865b0f24196433983322e4c5c5832f16122e2452d89df02123b7c038943b16a24b8c104850715c22e5c7e3882f140e284467d8c8713763aec3d38f61129e121a196c65127b107065c5879b17221e943d38b89033207045bb8b93105e282465e8791171e28444dd8a07190e283c6128c8f1a121df40818a5b10920f24179871908e22d940228df523362e345cb82972396043410f94ff0f650bce2db85bf01ca3a842d941c1986207040818b8b03322e4c5c4882f14121e9465e82690682296c09389df07122d4449a91450f4e0d620e0c10317160cbc8cd8b9705e62d441ee83f711822f940e080b286233cc446042f383322e245c98a5b105e28245078a07197a1e446128c87228a1e9c5c78f611bea2e34147c6f923961eca08ecf970edd040e0cc8b9316760e0c1c28b2316120bcc1968b3b062217cc08e8291020630c213fc5f3023a0a440818053051e09fc41285a32026143425541038be61d6c081429183c60a42188c19917260c445c4819917262d944178a09140e001c6438b5106722e4419e8b971f8e34ec2898f15129e149219ec33707ee21cc69f8f0325d10ce619b83f703322e4c5b2882f141e25c439187f91d022b347688461171e2a447938d3f1e06005c0be94b707ca4c420e7cb51000e28240e742f3865a0bca188cb8d17b20c42196c19917260e0c5918385161230c40cc8b9323920fdc188c16516a10c1618e86b085e72ddc3be8199172635c40cc8b93143e21241a78ce51bdd0b7e21f8b08859706441ec42c78ff60efa118c44d11e5002e20683370fbe3f240ef81cd001507e6211836c818306645c98b91058e296c1ac88cd05ea261417689771066283c4b88a09191e1ad42c7823105961e4438d85bb18d60c2c0fc80c10e0e0f1407a82df171a1f445188b6503d71d342c181ea85bf281c68a8a0f184a246424b84ed117d08c616382fd11fe20dc11881f90e124ad2165c71f17150afe382840e855b06644198b92853f2e2c0698bb081eb16ec26780f484cb20cc5038ced2302118a10dc33d0435095e0be889a845b28444dd810d21461f5a023ccfb021a011a099c1330cf907ee3208e2e83eb1be46a381f1117507961229300834b26dc50f8a2b1d761afc42484510a2a17da033c32f1815002e8988ea906fd0006005800100cd067e0cf864b0c8e295c17a419f94b62ddc32c82f482eb0e140788e2b11f60d7c19283c507aa0bb20abcfc11022157c264807f09e6155a0a5c1ef07ba0fdc217887d0595052650481fb09c62cea091c5830bd655045f382ad0de60c6c0f381f5002d040e13f8103002d043650889bb140e321c8b440f98b0215ec1d8832081a30c748f440a7a4060102042c68f0df2311468a89510b16502c60d8e9f0c22125c30f4039a112) (ReplayFast.packedGroup 6 0x2c5cb81031412283c5038a11197a309464389bb1eca144c5c587a50f4e1ecc17a868b0362261442981b9245d085e17387d6829b253c116400b9f2e2e44439809b0ede47749248769001504761ee833106cd02ce3898780812f01743c04013972a004c1378b970166025c98c83ed042d02ce009826f172e026c5c4819917262e540cf883119f60d0452d877d1f8e0692009c32f03322e4c5ca834101362e2452d8b8d020628245038cfb197a321c08e8b971f8e085c00982251c9a06944a783ed012e2e4432a8b8b0a6e2d443eb83dd053a06a405988c0823b2e540a6811c817b02f4221429d87ba0cc40cf809b03322e4c4ef836716ee1df470b41cd808609ca008c1cd0806004210bc19f01362e240cc8cf1172500465c58b950022073443487d315b107360cc8b9317160a745c68b95033e20c45038c87141232f404d8b8914b62e5c3d28513039a2cec35690871a760e9c29b8b50839b06645c9819f1062281c643809b1712144c5078c25141232f452d87a7000e3d945a887b30d160e9a0cdc7a70f650046008838b057207340cd801c802300443d78679053a2e340f9809b16a2085c5c882ad20ca2e540cc8b9301362e2452d819f106628245078a07197a001c6128d150a5e2cec67b86e7078a178c08b82de855b15541b786ae842f026c3e986a880231c547d487150f06084410b82af053a2e346918010853b09bc04d819917262e5c3f683ed172a067c4198a07190e3f1c429426f84de2d441e18c3a84df026c5ca81991726067c4198a09079609bc59d427da726077a137c32f03322e540cf826f0cf22e4c2018cb31e32045404b820516ed09be5ca840326ba4c742e342578656103a0eaca07190e283c61287b5140212546a287310e0a22ea0bac5150a3231da0b4c17d04de095a0a4c33710da04de3fd83c68247166c4ce409b813630ea060c3370a05026e091863b172a04dc5b28add01822cec0a48a091a22001c5a8809b02d24a5c1ef829d0375026e0cc8b9301822cec09b8b6515ba2c8c1c1858301361ebca2c85f9241219e48238b9682d32ddc0cc8b9316460e0c5848da1104238ac1148b8a829306645c980c1167604dc5b28add20362c8a091c1991726030459d813716ca2b745918383106205245c6813716ca160c43e900f172a2b74591809b02d2048c09691f503ce09f20b4cb0901822cec265819917262ddc5088d03140e34545078c25141234440608b3b0706026c3d78a5b11be33dc70a8c3d0cb2196c08b874102e905260cc8b9301822cec09b8b6515ba2c8c1c1858310fa026c3d787d91bb62e5c0f38fb30de104de5ca819917262e2c04d87af033e20c45078c251d1a04dc5c640b1837a1f5a04dcb950376030459d8b9501623e245c88b8b02d2040c504800716a2283c669809b033e21f46af81d505620aac2bd8581029107566af838b17160664408881706060c745918765045209dc38682450f0201741e0833f08aa1d220b4c09b1f122e445ca819f10fa02c40608b3b0b0639ac591822902d22824507800719a61e445a88b8f07164f140ea8431060609dc122838b1abe0cdc99b805d0f021c4ca88837e83ab3e245c88e6b0b0621f405881ed03ce005c2af817b00fe099c2798781104e0dda0b4c0c11676066480d8b9281372e547c48b9101822cec04d85812586073a04dc3c91f122e445ca819f10fa06645c980c116761ad452d8817063a2c8c4188cc302ce28245a88d112586141c5c582290f4e443c6f18e4715da16d425a405d85620aac04d801709e6435c02e415185620aac0d4801709e6435c02e9494829301fc00b8169266d040e0cf82ac816303040588103172902c60608b3b03322e4c5ca815102922e442bd840901622d420a4c15103322e4c2018b97172a0fb40608a5b0ff231cc5c682ad140e05246438b5110a210243f585431c4505462018b9703aa2e441568b950182296c0a4815083ab503461d831d164606645c980c116762e5480d8a09000e05461fb8b5081833e245c8887d01820fac5cb40c19f122e445ca819f03322e4c07c883101820c740a8940c81832e5404b8b7703aa2c2459181991726067c4188a071a2a321c5078cd3141232f46478f890682296c5c588df1d3e545c8c080c12a321e9c13240c1833e0302127c31d085908f63d282f4844b06645c9819f106633ec52d8b890efa06920eac09711be06645c9819f012e2ddc4198a09191e08f4112823d03aa06645c9819f012e2ddc4198a071a2a321c5048cbd14b618ec3be81ef0116052c5cb8b5111060ffc1798b9110fa03e482482a1085d08f60cc8b93033e025c5bb88331412323c0ea8b651d1e2c8c5038d15190e283c6698cbd0682296c1e483dd065a2d444248b890c76196c0458b9711060ffc1798b91018203e482495190cf209941cc884f15aa44fa0eac1991726067c04b8833141232f446f81d51c1e06645c9819f012e2ddc4198a09191e0754112c6830b7107560cc8b93033e025c5bb8833140e34546438a09197a296c31d877d0116052c01d8b9716a22e4444183ff05e5025e04b8339012e2e2459181d516ca089410e823d25c6274407282c2847b06645c9819f012e2e2459181d516ca012c112821d18b208f44198a0f19a63ee428382db14b62e2c162879b076508f64198a111a0606341274225809606645c9819f1066))) (q (q (ReplayFast.packedGroup 6 0x33e011801914aa021424a80d900c6033c1f6832f21660de412281150bca354c515801b01c6025400c8a5500c602147458b9f2182025475340d981a6002c00d80d901fe1be4320801914aa038c04a8085189a2eaa07fc085092a006452a801b01c6368c4cd8c25132e034c005898101b219043088fe300e6471c309815f1cf2413c0f885391175036600c8a550036038c437808517321be44cc40cf810a025400c8a55019e2e7c74580e30035033e6b18084812b025400d8023214e21e477487250375025600585970032008c853809500c6002c52a801b01c6081c43c8ee90ff20d040678b0f1736299c32081bb034a0b6c3b48d5302760a9c10485e11ba6286499040cf812a018c00580230032295400d80e3214e021410388791dd21fe46d78523132e32f44c082db027609148608a6303962e6204ac019040e21e477483a114aa104200cc023010a12b403991c7012a09ec853801b01b20064071800b0efa237c52b8b7916f62df4a6990c1132e354c1228cbd130226dc5158ae10a82114403140958036006404a90a717fd025604a8023065e03fca9780ce812b008c197952f10f6025409c402380e6082c00d8023003205c40c1887b0422331c30d420b842a018c0c18023042202142568073238e006c00c8b391702082c5bc8007136a28a40718f450c36250c6f98f210b522dfc31d870d19d108564378211080628fc00d81831561008e108908d0046060e85382108047060c41680732a2606640b88b9f01a6002c011801b0c821cd20c1c08500e6471c41682150bda006c24880e30332034c00581830ad2190455a9236842b01cc763857e8423085443c8211048620ea108c21101a6085406c91c300e6471c12182270cca04c2121c21101b208548e180d300e6471c2f68130844f084454480d8842b08541138210842b08449c5801b01c60854069801b00c6036404284791b4e41d210ac21101a6006c0318073238e41e459e8215109d089e3a380d8842b16f45144211842a084435a8227167201cc8e3832316fa021446f8fe10659089e00582110036190435a80e3010a20b41388199037e0b4c1138c4d04850b4e8fe8eeb082109c642582110d6a01cc8e3801b244608440058085044e369c121c08500e6471c5a280070485089e00582110c82021403991c716822ed400389b51bf1084610a8211044e295459c4227842a089c52a8b7c844f002c0b8806300e6471c00d8007132e36bc04242118016021403991c7167a2e6c2cb801b01c6001c4cb8da2810b02141088b63042b006400d421184221d748fe4211810a03fc1088073238e08547248130842b1d5c13d421181fe3d4411340ffa38609ea042c08501fe29545b340ff8be2388441f887b20b5021635a80851c424b642f88a1d1d8e006c03180ff0016084401182d304e1084635a85f100e6471c96c8a1d1d8e20fc098832f1c420b6c09d8209042a08446e9841b06f204941b78783271503fe2f88073238e4b6450e8ec7107e04c4197884120fa03fc16d88c71f1e04ec104841b1ba50b4e00d89271bbe28ac514879b0f461e84712898114c62e9c67b913706e90216042801b214e482a042c085202221e47c9408586ce2c7c5b5801b14a61ad403991c7160a2da419c83a1082206ec031876902620b6c392813b0412002c42f8dd30b2e190428383c9010a0b4a1bac3bd00e6471c2cb864111250d9e8e18339a416006a196c4951102387216fc0d3001500ce413803285b70cbc51a889f24250abe3448e74855b365c2c4429d8e264a42143c28707e9090e4cb82c08483165c4d785e2847f14843c240df8a3e174a039c07301be14cc16140df8482037a09bc211026e3d0a06fc0df0035086e38a821a83871c54121821a82b70e9c18040df83860cdc0ad91c3037621e406f415b847e002c03183b720b6190469f83f700c601cc19b838f0376165c7c8815b143221241e4838b2a224cda11fca5500e5070e0398447037501ce6da82c3055e0a7411f8d3f00e652dc38980311b6a0b0c1578d3f00e652dc19b87131056116c78182ac80e7006c00c8d3f047e0fdc6da82c3055e01cc0318f7111be002c14e8337071e265499b8bd3078e0f241338c0b214e0374044927f038610cc43d877d02b60b4e50c884880e7006c00c807317fd0b0e0dd801a855f16ac84242ada6521e0214ec01b0032180a13dc01b00322ffa0cfd1c716b906660318bcc82a30bd46d841238a5a0c9c0914103849a07f400684e881eb207438e8a6881370bdc39488cb01e9004e193840e80172e540058941171d004634590f5109d002e5ca800b0f4e2e2a005c01316762e540cc809b1726067c0058b8d020620cc504800716a209bc5cb870d1f122e443e88781140e321c14e877d00221e0c0a88b8904f632f47b2876914b60bf44a682ad07e61912156c01316762e540cc809b1726067c0058b8d020620cc504800716a209bc5cb8a07190e3f1c4a7429d80162e340098b3b172a06645c9819f106628240038b511f122e443e88cbd0e1a21241e4805d8f021e0c159805d266d09ee13d8b9484df0ff49ae42259412281c65e8c8705a6213a081c01316762e540818a09000e2d445c5800b171a09bc1128b9684df026c42586a8844b0f0c56c41cf929e0ffc67687d680172e540098b3b039e066404d8b9300262cec5c48a5b1f2e) (ReplayFast.packedGroup 6 0x178e229800a8bbf090c09d836a873f12041cf416382fa058c09dc2550275006600c8e8d042101a60f785ef00d1176e1fb81ef06e217bc3d4806906364054a4a45d98076219c1b845d5837a42f22e8c2630275173633f9046894f20841ce861288fb11f425345c786b226b22e2c45b079510d638a9214851b120c29892e30636058421a428b85160a343ad805686670ccc81483ac8b87209c38a87130fed16f6414902902f916ce22987868b5f0f742a08a4d0812005c0bb8cea8b5702cc75b81788b53473c71145a790fa120c9bb824b081102ce22a80b28b47114c07045a188b61022161c79b0585025e526870d1d6e1e0422d845508a6102400b92c3012d15fe3de89128a831c343f285408ae7213c5fb86be8acf191c125455588aa002a011c873020221cc18e8f2f1efa008a2a9c45b0a9f12741e54543940e321c33f8641008d150622d87808a7f0d041c181aa8a73033c5af415d88120f0200fc64902ba007c2db453782f2132a299c68f15a905ae0b585da80f301f403c84d28a63120c248807e89b7136c2a9921e8a5f09741be4391802a0e44875424b8af6127437841038e02376460d824b02051496067819e8a4720841dd81b70bc50cd633f81a480df208433f8335109d007e0378988803b007c00e80fa8a3f0e0410a45178ca63732284c3cb2962002a166c2c704220064166902685ab06ec5d781bb15820b7c2848ba305aa2e1431e82df03762e8c33d80cf16be2f043ca879314ee165c4178ffb141211ac28542d5865e517403882d51be22b844398f031ffa0a0c7e48f2e8a1b125c23588148a1726044ce876d06521872284c1bb083214240a38d128a130b7c630811501a513fe074841281b313fc06c8403198a4e2a06ec13b01ba0dea019c7110e1e0cbca5b92e70065036606c84ff89fe071a280c27b20762e1227fc29b0fc616947a68d4918c1077e33c81de86f318f47ca42138e021f0463d41df8c8e164470d41c783be49c45a281c724e237c45a241df9f360b7493541c790e6231c20184ff0d56077c0e3837d06f210cc109831d198a099a27fc40310e61f7c43144fb86820e141f58007162d13e6388826323e113d628a880080131cbc0f888bb00120a920f0c68f03c1000e192800282e720840b943b58d0a0ed2278c81f213913a62c88c38810b3adc04244d78c121aca269c6090ce90076304801c803f182400f400b8c6e002a265c633001505e60bc800a899313ec00544c38cd6002a260c66d001505de0bb800a897f13d400544af8d3e002a24ec69b00151246334800a8907199c00544798cca002a22dc4ff00151166278800a88ab1404005445389f2002a228d4370015113e2d0800a83c3165c0f044219a6e09ea177c32f05dd000e001876087a31e9429b40d787a2035a154c74d0551106e20d8420889b165454944479f9e09ea189c16d0625060e0c182d2818717ac061443f870e360a213c0290ee50fee0b683fa82830504269406180c21ff2212c7b529ad106616e919a882700b43944411805a1b5a060c3b101810bfe3a682fe84a71d5428640a18142094a0bdc7db02f5103e3ed8d56881b147c22944078bd638421fac8e505a50fae2d7819e835706ac17c43939bb60e4a1f4c82f1c5e34845038a110cae195464389bb0f46253c0d8848687cb06bc3eb43e1a93e033a1e5c62f00150f1e31a800a877f18e40054319905e12545038d15229a44943e487cb06310e4e3a7839319ba11644138312877b2f1c13d8e4d1771006600c912c877700644484005803200121dbc0190ddd0ece00c8a9c8743006426143958032364a1bfc01920910dd600c938686df0064a2643678032501a19cc01928a9016600c8058865b00642ff42f980322cba16dc01917410b4e00c8a72858f00645df42c380322f1215bc01910fd09ee00c8bca84e300645b842438032181a117c0191705089e00c8b46842b006458a421180322eda105c0190ebd082600c8bac840f00643b341bf80321d920dbc94f0549060e0168ffb14ad05ce3088617036e49520b8cb490c822cf2063cfcd0b2e031c886895512b2184a09bc497026e33da01cc0390e7d052646392ee827321cc40187d31d72358497686aa826f07c43e740ff87461e9c0ae82ec81df001c50440d3948a2e8a067c0cf01a60366439938a81a70284052840d066e034c73292a505f20522067c33701a6103406c80cf026e26a2071c0192785033e1dc80cf058d036619b840d06f1033e1dc82b700f2483a04bc33f02e5025600c88c4810b025c3c14073873227ba031c01917964ebc69985de80471f8400b401b8b6e16e4077872880330064161801b0e1a008c2138ed5065e434200dc01b00c60254a9b4063812a02142568723019e09a43b180850e46025400c8a5523fa018c00d80e300e641e472f884e80e7021424a80230032295400d80e323fa1c8c03180cf01b2012c134809500e6471c6d38a6f0b1628644b5929b01fe28ac1808f61129e0e8c392854500160f4463e40ff810a125401191fd00c6033c1348723012a354c11787252715036607f8095003229540428ded01b2018c6d38b0a81ff033c1348723012a006404284ad11c1036604280951bda006452a80d3001606fc585801b080e190462640cf819e006406c8063012a2954042859700164e2c82d8da708f1036606985970015)) (q (ReplayFast.packedGroup 6 0x964040940c82430e44417405f9692292c118882f21ba28245078a07191e32f46128c871a2a545c1ff819a806b017c304805f045e089c104803502da09841d082710fa21da42c7819904f60b4c6fa82f90452048407285bb1312263c4c987a70f4a34544a88c17125e11348e28c432406191c347881f0dfe184c308835d221a0832090cdf515721f442c7887d03de40dc0a781150242005c25285b71312345466a844c894b18ec2b3426182da017c0cc822f041209ec24684f10c8e07820b6c0e300bf05b416f81c7293e017c13084a50c662d3c191910a894b05b40e3826100be527c16f85910a9a07ae25481eb16bd0996003944b133905b60b68b8716f600d49a48b3904c220cc5048df5140e34546438a0f19a6049c2788b63170a2ce43d38d1114ae2c8484087a51c8e546400182ed0dce47141ff83a2845708a480d8a091a1232f468891a50f4e3af43d2915305da104c115424d9a22323c6848baf16e64694598936514da310c85b9203192a146c164842683bb20cc5038d15190e0ffc132416d894a0934130816d03ba00d441a8a09191e336c3e881270ff20eac226416d83ba00d43e8870d1f4e127c0b682a8849b129413081dd179e38fc5d78a770ed21fe46fa8b3126ca20d45048a071a12323c6888d1509e22dcc1b18c4301e6443c12682c90da113c63e8870d091a1fc47d344a583ba00d44178a0916921fe4525812707561f44246844d8a8202cc252816d1bd21132246c7d10e1a1d347d38c27093e098c0b6844d88a2302a1c8c3ab141107760dd89bf178212a471f81dd04c3019429f41dd975e1ad41078667127e2dcc0ee8834841f2ebc53b8b3126ca20d431b926514121e4c3ca83251a12323c68887f50e421b242da81951c1900d601a949f01c600d4a4f934905be017ca4f81c70b2206ec2548b1716be0e140f5c32317ad07961e584550a6d04ae09582ec82f721f43e8870d0e9a160c5058e910fde0c5403f853103da25f4125861a827f1f4404b412b906628246888c8f01e229f426685bb09e219a201ac87d006a0824113822f042a03c42c7806505f2038c1c083630fa222dc138406590fa0c7426e8392806b1ad43fc80651bea1f4421f817b041e09844178a09141e28446888cd31a06502401a802516f62c84583908116c61e9c3d2804b0721009621f820f105e28446819409140e34546438a091a22323c65f8025164e2c345b480f11b8a163c1ff812b08ca04fa012c20f197e10fc4178a111a0650245038d15190e283c6698a09191e197c01287a7010608a417683ff19da54641d14035905e283c4b88a09197a323c107843f167e2ce45808b37163600d43d2804b2a2e11c4245848d089a3a0c2ba81e482f71f440f5406582f6015c2598065041d12ce18e874f1b1105ee4df93490cce10fc259866702f519a65eb8d9d064a0c9c209417b8b061d3443e81bb02f650ac40d8baf1662005c18d8637095e079c29883b68ccf1d3443e831d04ba094c73584dd0e7a427a218c23b002d05860b0843088df102400b81e7085d107611486fb1a1234443ca87211db20d6c23783cd083a0b5a1cdc68f0736315a332cc050825197e8ce82291161197634487c5208d193e83986d084831a3c12044dd83ce100421942d18bd61372000c001082107a60f4810502b107061688fad0381192e14480768c93220c05ec0bd0975140e1d885028c8b2c1c1c28b388c7f14242e946398b2218f434e461f854e1f5a2b0c455077d133e2e284cb02ee005a23ec44f08f9126e19f849f1b7d10fea4e81aa806b2c0458d8035166d0dce34783ff1c7a253c1f687d71e320802102c68f17020dcc62b903b040a0bac29e81b900e50ebe4d0832b233e110c23584cf075d08c62c78b3883bb188c504413f809610fc09f81dd022e08c215fcf25057e2672094c63d0ac216dc33d81351bf240e4094849a8bc318f43cf880e81eb109c07a835a8a2318f421dc67f0b2228245038a11021a323c4c08c870bc226ec09485b70c22253c4cf843b0c3d138637c8833140e321c5048513234a0c2c27083a88253193c288402b990e253c68a8c8f0b1e0ffc7f58a17133a3fa41d487d706560ca405e82a50efe087c09486c4805300b4014802b2442292a149c293008110f61938413087a1c8231bc2290b221bec41a926514120c941938d09191e1e5439084130c6b164432491ea873b2d0487b8d45166d0e6e1f883ef0b2220c49328a0906520e744c089db0c321dac1cd463396fe1bec5bd461782ee12bc265456ba25615aa29ac6930a6a184210bc1bd042d13d63868252898b13d430b40cb8a5a0ea40658979098918be2c7885107fe085a126c5190a3637ea0ffc1ff049917f62eb85fc8c5b11ac44446278dfa109a311cd09191e267421e8c428aab20a42aa816c8c3b004c1ab45719d1a12542b840bd9a2a163c7f69095098e069c05e461b895e005a30bc56b1001133e267865e8c17445c00b407380e61f3229bc4510a6d004e19280128c13527c07146078646167c30e89170d760bda302c48b04ba3b2a300c22315d917fe24581f488fb115423e45fd97da048a2fbc94f0beb0ffc3eb45f3a5621eb22e7c713110916ae229800b09cf16ac0bb8fc089cb14241e586d30b9d0e6e195839b185e139c27288888be3264444a454f8992153a2f6c36b00fd00e62d287e30071) (q (ReplayFast.packedGroup 6 0xb7ca4f81bb0b222e8c5e088350c7a28246478bed0f2a18d433285b6823f20cc5048c8f1a22083c3d3811f29be020c106c20d1065047e4198a09103e208408f420f906628444dd8a07190e283c6128a091a2229dc5e78bb917461be48d28297041e13844ce92b10d1606c408684cd22f2194c17640f5800203c407a82df293e0f0c2c8821304f209946564279a4ca2f02109c32327f903d600080f1106628246478d11042603d43d392b50107207437f8082827f04fc0dd40f58426000439180f1095a2e8c5e78833140e34546438a09275e38fc5788501129e2fb44ce888307fe1114030818a81071bf404180f484270004109423197b22d7a109c0f10ff2083e4198a09191e336c410881f142226ec503811f179e4ebc5d1939d01e7220c01540f1967a20cc01acb49038e0ed45a540018002082401a82110df208bc11380f104e20e840798609041e163c819420f84221fe435a82d304f606642c786f90c4618841188923234625b44e98659138a1e9c07591db1886088c10740f38df208bc13080f30332527c109426190420d141a38c9e81e71be411788210c46274c8ed896d0646067c3fc80f306c6327c17c80e3043a0fdc8e4808081e70c9c19288210df208bc13d82d30d6a03cc1a68eef0cb21e9c10740f180021824078421386461492078c0350002084411782270412066410982610b1e09ec3d3827b045e1be44918989010627144ce89d3121212b411387f901e216e431d803b048f08541c082e481e31be416980f301e203ac1a882f50e42229448f89330826013c1c6940b048e0c2413c426184220d1c1a28327064a208437c822f04f6327c1498821068e098413d4213800200d4109822e85cb2b7417c4213844e084c10442938f4e104a130cebd0cb6367a118c3d70cb603cc47b42138b1e066410886f904f60b4c86e811f132e274c51483ff052e0e8c1099093143e1e9c75e884c8427163c37c82d3064a0c9c29680050bca07d423582a50452326c6e241d39bc2376425882e70a59047e6848c8f197a46944ce87a71d7a10f2000c03500022dec5c28881023e084c0e9422b8c0614fa109c7f90d6a295c59c8b8516fa07c45b1420f80d60bb44c383c50ade119c24784b683e320bc5078c25140e321c14b91cb0f4e25c424a80090b32166c6a3882102da1ecc1d1867d05ca01044518385009905b634c841e823f00045bd803516fa22045c28b39023e05b40e9c54d170d0716273933683872fb414b8cbd0f4e1e9400389810d1e101471e82ed0f6616c41e28441248905b65c284ad14ae1e943d3816d104201040cdc5990b3600520b6cb8514ae002208fcb3903a61912020c3d7228e330a00ac06b05da25841e284750c0100264178a0f184a281c6438297239628243d38d151a220c2c5f683ff064e14b43d985e503ea0a94114838300290006000949f092600d4000949f038e01040dd8ac105be16445b9893f17722f04a5c8623132e274c50493e1042620d4a3786910706002474440418002527c0dd804080bf191c0c1812080830004020949f1782160c01a8ac105be164443881c70d6a20d41078a071df22fac5f3924916bd01060cd81c6800300d402f8041176200045b4882f141e30945d393cd0ed2298c5d7858f21ba20bc5048a0f184a12547f1816d161a281c68a8533000e2d5443e81ef023e472406885a72585047e5318baf0b1e43744178a09141e309424a8fe302da281c68a8c8707fe070c6478e8f1a2232fc3fc853f023e20da0e1c1f1038505b64178a09191e163c7478a071a2a4e8424a8a0f184a344465f83852972045c23283c500c20bb408f81f0800300d402f8041176212b45d78ba714c6163c4178cbf1412323c688816d0e061c140008b0d03a6460408f806b084e258423b85ba800320bc5048d11197e163c1c294b92302047c000416d8b1e2ebc4178a071a2a321c1ff8a0f184a28240038ba721ba298c0b681c30f9618bc39641c38b1e0c2c1938325105e282409182a5235505b62c78baf06160c9c192882f140e345464383ff1412001c5aa8a0f184a323c65f8ba721ba0e140788da1297246048ea863b082210dc21c903919ee07c43978679278247e412288bb0a6e0aec13481c2808300d402f8041025704ac0e286f9105e282468489c702da163c5f641c594ce2dac2c78471105e32fc7ca84c71412196407586230c1e0c1a095ce3f16e624fc5dc86f90c46282404a404180be01040e98035038a04aa0e9c53f28b2281451381d32391083650491a502d907164188a091a1246944e3822b038a1be40b641c58bf2160c594875b00a6136c735412b80be04ac0cdcadd0a7d04ae01a8bb90df238fc5e7804100be20d45048a0f140e34248d2899d184a321c68a8c1b07fe04ac13485ff140904ae37c8a7716624d941494041895a017c01a86b500822f3c53d8b19070a04aa020c041197e20bc5048a0f140e34246128c871a2a271c3d3812b070a2c3c2c790dd07fe1eca095c82f14121e9c6478cbf234a05b440e881f0df2020c841812b161d05b63d38cbf0f4a0bb4266830b064e104c0e28aec808329dc58b8e3f17720e1407886f9106a2f5c70a8a09141e281c5088325064e323c6128d151a06539460d8e9f08d60104009844311e2229402891990285017e01a8b3f1696017c5a0408190fa0c7426e828b1f82) (ReplayFast.packedGroup 6 0x18348724023968a008c060c0f1023d008e5a28b4b0046496c5a481bb0e1a1f4404b808502e2247499b40239062008c50340b590fa07bc2f790370496046c00b40918e9a17ac01d94d100aa376c17f8a0b01070c5400b4023968a21f459f8b490e4606ec3c887d1116e2cdc22680159a2a321c2cb8e3d21ca0ffc8e282eb00e50006000837500023cb40008023002a020c5318baf272a2cfc5d58ba7105e1e8c65f8a09191e32f460288490f421b2c17b80f50b220afa041c00100460054119808301220b7c2c886471ae634245f689c70f4e203c5ed4091a0b6504c1da882e8107000400a823300462e8c5e380951772282437c8c8f0f3e020c71f918d17da2674193841304c1020e5d18bc714ee02d416f80c08047008c5c28b7b00023c72011c001002a008c5d78b3f02fe2ebc9ca8b99175620cc8658a0927721adc3d187a103761c340418bb1053e09bc3f181de81072ebc5048cbd10920f240dd8a07190e18c408691f9129e19fc0484023800208cc011808302ff14fc5ec80eb82ca4ee2041c0230002020c1194023800208cc04a8a09004614fc118832303d638fc4ce86f704a5008e0008015012a28245d18bc714ee08cc05a82df004502d68d285910bc1008e0008233004602d200ac001002a3cb2048d41908a20e2c15985f12589005600a8875000200967a3938a802b000400a8025012203ac5318baf16d22eac5d88ba7105e11747268cbf1412283c5038007184a321c3d187a110a20bf40de894d07e62144095c2e7092a1cc2075c091004a04ac00a40918002009400a86b5095a05fc41880eb1412283c5038a63175e2eac5d88ba7197a27d464380071d7a1e8c3d0845d18e60bd442781bd128e0fcc0489171098905fe00080150a7e0e1403a85f903de0a4470580531eea0454072858f076629a4245846109aa15dc2be8017063e01fc0d1817e81d7020c060c831141234244e38a07190e283c6128d110eee2f1c5e78bb910a221544278297037a14ec48890230fad009635a80eb1762060c00a8baf000232fc5d5882f14121e8c53187a105ea001c5aa8a071a2a321c2c783ff0afe43943c68bd917521504060802481d7060c00a800101d614fc5ec882f141207ac003923483d720bc5048b73127e2f1c71f84c70c462fb43ce879f0c4d03ae0c18015016b00044188a091a1234440148a071a2a321c647808316e624fc5e38bcf049a38fc11885bb0c46220c1ff917301d602d20c1c015000206440c18bb117562ebc53184ad0d6a20cc5048cbd000e3af43d18b5517b22c9c4198a0f13ea28246478a070b1e220c2b58ff903b9064629f838517b2094c19d825d09ea1c443878f1907f60fb458c84fb16263c149f54183802a008e4198a070106008a01acbd916b5008e68a8c8700022f1c5e78e3f0f16220c5e0870d04a650bc19b83f728320dcc22882630716356c10d4015a4ea000600a8609004600541088001033208bc11382090df209ec16d865105a60eec2c785fb21ba42b4429894f057a1f5a011c015045e000401a8001002a066413d8023045d00d61d0819905b609c413d822705a61eaa011c2db0ca20824071848d03c213c200ac02316722e144178a09000e2d3c115802316f600045bc801516c61fe49a4949f170e2e1459c882f141232f43d38f6514ae1e9417a891f05ee001c5a78a111376281c6438a0f19a6344468486031642420487595192406012c2438013235a0432011c0010ff2008c01a8a63175e2cfc1c2812101eb03d414f40358002008c00a80350a7e04ac08fc4b300ae09743768392806b071c5a48a4b167a2d2c59b865108e220bc3c88a09141e281c508810d1686323c65e8c25190e26ec3d285bf10921e9c851819107b21ecc0988df51681008e00087f900462ebc9ca8b99167e20cc8658a0916aa32f40dd88490ed2527c1e48bb108760712011c001002a008c08f8001002a008c01a8083906628246478d110f4e020c68480290419020e40f8082806b000400a88331412008c1268df517b238fc0f54023838e2d245258b3d16962cdc328883308e23e545048a0f140e284408681bb0f4e1e94661881d0b2a164c6478c25190e26ec6bc85bf214606443d98575168237d458d4015802a008c59c8b850a7e180c0b28b4e804700540008035167e14fc1c2875b063a2c3407a8023176103d65cc85dd175d00d60008015006a14fc1c2875b063a03d4a4f88730806464c04c92a720fe4c1207ac001002a00d429f80f101ea060c5d28bbb04261be4648830a8307005400080350a7e03c410782130ca2060c132882f197e283c503810d184a321c13cc7a70a261eca132c651063a1d6c9d5858f210626d45148572842719441a383431a3e3b0a107ca5f17361be469c800881eb2f3c5dc86f9105e28245078a07275e38fc6128c871a2a220c9ce8ff1052e17d2078c2530e1e0c4a01acb3d006a20ba00ac0f100022de45bd84ad0ff24d24a4f8b87170a2ce44198a09197a3d943d28a570f4e0bd448f82f706aa229c1768007169e28444dd8a07190e283c6128cd31a22180c59090812a3243ac184804f04ee23ec3078015001a094428987b30d161a02078c0010ff203c407a8a63175e4e545cc90cb10662d545048a11197a1adc4dd884903760f241ea8769293e20dc28a8bb115a2071207ac00101e203d408fc7f9023e))))) (q (q (q (ReplayFast.packedGroup 6 0xc014949f17561f8c38682df175e02345cc8641038e330c1e483cf16aa09bc1fe80850cf20f040fd849b16d102fe00680030052527c3f1870d05be2ebc0468b990c82071c593883102ce28248488b55130209bc26f86790b2e1842046c0030aba00a6249800d801a1e6c0068003011a00a42e08831140e34545d182df0c0a04d2014c08d001a20c45048d091a2200a45038d150006071c3c58bc126ca0b7c2d284df1746260468485970cf604d45f686110c32190c88687710c1e24e41e2408d801a000c3c5855d17810036046800d0006071c16f88311412001c2a68b5b173e1e443208bbd19861c343f183c9010a307a046c00d000615740dd400d800602340064091940e2fac29c408d999e2f1a006c003178e527c0e38b31001a14e4011c3cd191900365e3949f019e29dc5e3949f178212a43c9879505ee257c1ac88cd05fa24840e39365166220c45048d090e42283c6698a0705be00042d68b5f21d60c8c5f582e320a24d4c16b400380064ce400180230002023400680910b82047c5cc88311412283c5038cbd000e27d464387a31eca2d54318818d16d215a454081748123047c05f8001011a11e4006844f004620c45048007012105d63d08174831b2e644188a07190e11f419f9397129e214c1d383ed02f20f041e48cc30caa05d68fc81a90069047e001879b001902fe2e08002812302445aa400d80062ebc9c48175174602fc0068b731062281c6438631142226ec53b86852276318c4a7811e801b1c349d7800d208d02fe0018baf1062281c6438175174628444dd8a0f13ea1fe459880bf16e6426c7fc863114ee1a1489d811f18c502fe0468baf095a05d40988ba300461a1405f4175800602340008175031a12b423c9389034715041d88f190a5e155422681c90fcd06360ba800316e613d49c441758002023423c8003175e1fe4227942f0f16185c01a8bc0823f06c4488408d9062023407aca071a2a321c04bce3d19aa0fb408a852e811b000c3fc8831140e3454643866100460804027c5970d1e17dc71e400d8f5e1a82001c003001a2f2407a8bce806b1504464400d801a008c02780c1106628240038034809f013c006c0010006008c0068baf17560234098813f16a902365938baf089e11e40b38b55012206ea006c00300461c8c046800d178e29bc38b8b2d173e20c41148a09141e281c65e8cd3190e1e443d387a51eca54645de82ed13ce00441d18689109e1ebc04b40f58002113c0dd870d0fa202cc4b2400d811a04c4001802301ea20cc50487a7140e321c5078cd31a22342467d8723000216b40dd87a50fa2025c5a994fd163a2af475d82fd05ee2414490895f001903d60468833140e34546438a091a2204c4001802326ca4ebc427894f10a61ebc5af8a77012e2f043c987c507b620842fa40bf9066281c643884f0f5e4d9468a8a091a22342400085ad16be29dc04b84a917821c843c99039001e0f6a046c00300460234000800308f2113c5e387170f222ef4048c097149a1f9c25784ce811b000423c8091011a06ec3e8844c811b20c45048d091a2200a45088d03140e283c669847901222ae4598936516e6023407a80bf162d03d623c80b4817f3ee41628175023d023623c80b5011a2c5c706804b0319000e00180bf175637d424940bf800602fc41980f50e46281c0cac791030f345464385970d1e439467683ff129e01ca0c1c74f03761f4493740f58006013e0608bc68007008c001804f176103c668a8c870b2e03c42ea8e3c809f00045d781bb0e1a2eac3e8878109be20c45048cbd080a28444dd8a07190e26043b48a630e46013c5cc86410cfe17343148cb50c2a253c41b81b50ab601ca027cbaf03761da45d5872302fe00545b440038046000407a8bcf166620c4504879117861c345e487d10f02137c65e87a50f4e29ec20282f5114a0bf449082ed141e334c68882290b5a43ac0018b75009e05fc47d8ba50c1e04ba001c8311412342465e87a50f4e10141ac88e905ee260468881670452480c025801300060b8c1ab859f108e46ba0b8c7a71062282465e84050f4a0bf449082f712be24145038c87141e334c6888d09001903d60118723000216b44188a09141e281c6848cbd1a22334c643802901ea10143c887a70f4a001c17e82f7120a24844a689ed12be00340b88b250cfe32d40088ce082e32cb40bf8170801b08a4a8c830904ee094400680030dfe3ee414c41718e46005458f40f5906228246848d110052281c643936501ea05c40988ba30cfe05360a68cb482e32cc45e38831141e334c50489811a12281c391817102fe2dcc55c8183023e1e5400a418394122604688808d06be0d6c0c388210d1e184a046c0e501da023458b417f90fa1d340488583225d05c628c850f0e4220743478610823f2f1c6888d090b5a1b4417e82f70df6248439090eb08c2012408f8b732406012c00983db083a248a08fc74d0b060b4207ad36516622f1c4188a091a1234440148a07190e283c66989810a36047c07a813117462d7c1ed867f0b9a32d44108327129e1ebc0b88bc10da21c3475b8085149a0b143c0949504ee13cc27b8245002e010c1a941718cfe19743b585b081eb047c28d863b0b5a1ad40488b732406198c07a89ab0592187208fc193032a0d7a07ac5c70cc5008e59f8b490f36008a078cc87002a) (ReplayFast.packedGroup 6 0x59a0c6c59d0c8213ac30a41758c82096a0b3ca1113761fe43628f1502a101062d68040823f005c3898f2a82070094008800d106228246848003138e28444dd8a07190e283c6128cfb0ff203445a540f78cf20efa068c6f923961e9459e87a701563aec14780bf80d606c40b6922c802300940018bbb000216b4001800d0ff22d045338b9b275620cc5038cfb190e3aec3d287a7129e009c41088331412344467d8ebb0f4e1e9417686e704460d5c40e82fd13da281c643894f142226ec0cd87910022211c2c440279a2a321c1ff82fa804b00340018b4917722f3c4188a0f184a281c64382971a2a28245d187f9204e34ec5e080250b1a165c2cc859b004e2d7c27380b5940e321c116863b0bc65252013c831141e30945038c87052e1be48e58a091a22342453b8f610976110c11187210a32009a012c6f9133a2fb41938024810b139ca4a8063898616aa012cbcf14ee018c1ff852c801b003443a8025001a527c0dd800d0006071c007949f0df20b7c2cb80911069003e5dc8e190a9a2ee2006c0030002003c00692750f362f2470c85ad010902c619f92ac810b20c450486b51a12271c020c6f9010a01044108008810b1e6c3d287a7023d012637c91cb1a12271c05a400d801e0034000887d063a02c405f8049169603dc2278479010a2dd441a8a09141e001c6128b611d1a185c27387af01a103de0248b4b017e02c4006800f000232b40038b6101662c6441a8a071a2a283c61286f9063a21f4134859717da246415381f5092a13745ba8fc11cd5012605f80b1001a0c7443e87f9001e1ad400180011062282456e8d09138e059c22784790092001c08180f680931be441887a7140e321c5078c2523960a5c4b88add063a21f43fc86b5166e12547468f0702da1ebc122828f0cfa0604024940d0b0215ec03f83b1050a10b20b3c6f9106228245038c87141e30948e58d15016a059a0b8d40d059e1604aa841679062281c68a8add1b5e2cda09ac831140e321c5078c2502460f4c49641238f4e1be48e587a50f6612e401740bf8162003418e887d001e000c0008b411062282400380bf16ae113c23c81038c2e139c7e080d18996002c36c849d08a622f205fc003177602c400687690ff220c45038add002a2daa059c87d01a201a496140b18376003e0018b49001a003c000402794ee0e641d289e5002617ca007c26917721be44188a07190e2f3c5078c25052e003c5048a77004e2f1c3bb8d4d18e6411c0de85fc804f1da45dc86f91062281c6438a0f184a472c14b8d151412344468482690ff2009c23c80850b0e2dcc0b68399074a27941aa88bb03fe088c39085190be502162f58e6b29a23f02013c68f21ca165c3d78e6b27c1003e5dc8bcf1062281c6438a0f184a282453b9445178208648238851037a151c4bc91cb074a0d544ed90e50206048a006c085004e00340018001016620c45048d0917762ccc3cd8bc9000e2d844e38a071a2a283c6128cd30ed216b4007844f08f202c430b80be801f3424114879b0df2327465e87a50f4e165c202899d05da003c4f3868d0f9d02ce0008003001a009c0428831141202cc70c879b165a08a43d2879b0f4e34244e386b50b5a391c08f40b3800602cc000411f8df207c40cd8008817f06fc041c87d1f822044409857b010502ce3fc8831141234244e38a071a2a321c5078c2519a6001c35a80b30df2472c05f8b1d016a02c40f88b1e817f20c45048a0f19a6281c6438d09138e02cc37c8c2523962824684822918f2118443e87f9138e281c68a8c87141e309400386b5016a113c23c80bf037e03dc30b84e71f82132c409849d010503de37c81f1169902fe23c844f0bd6172a05ac6f90b2e267419381c281671fe43d380071a1216b45948b5704521e94a8c8171089e11e430b80b11f822dac9018e4705ea0bdc48f88cb00263adc059830905c602ec7dc80f6810b009c001800124ea3dbc5a08085169620c45078c25140e321c14b8b35141e30945038c87239634544b887f916361ad443e80b515722cdc24a816d0bb600dc58040b5966a02c471e83ed10fa17643eb82a7160102c643e844f08f2185c8fa812d093a278400b408d8c3e38f2042c00d00062d045a58f6f24ea009c3b48001163620c45038a0f184a321c8e582971a2a25c45048d090ff21ad40428c7908c2023455c8b37092a36bc0b68479006e02d4580408d90fa2c6c68a8c87149617ac0468b0100aa37fc2458f5b0b1611e4053c67923e902164188a07141e309464391cb052e282468a89710ff21ad41108085166e1254783816d04da19f2042c87d184a0a5c3d28a4b010a267438f8028811b21f4a2c82a10bb102162cb85990b3611e422191f5097632e2014c82106560ffc296839907523d6c4bf844309da112a013c1bb0019008ea2c803b0bb24a5c1d8831b0475003e37c8d4519ee003a006c00317721be45e78b31169200044188a09141e281c6848d11184a321c68a8297239600340118bc7004e1ddc63980b1208d008e5a48b3117724d9463c85190ed21fe40118b5f14ee0f6c1fb882117721be48e58b3118f229dc014946f16e64914053402990fa118453b85ad095a17ac2ec800f00aa10dc21c8dff1eb612ac7d1844f08f21712011ca770046193a006cbb90df22f3c8e58297288a411c42881bd1f3e1f5a001c0bf001a)) (q (ReplayFast.packedGroup 6 0x6165dc8b73288a353c5e0410d90fa092c1d8843280e7190450889bb1a06281c6438cfb0cfe150c427894f021a428c4218073044a06920aec4e7077e115422d833f02b9060e5a783b516bd05365038c870cfe19040a6417397724ebc79c8bc082e312c479c82171bb10036004860900190246389809082c3185c27385530af105461fb81ef00d2310206dc07f01b6005a096c5eb0b06534401d91f500aa135c2a88c2d025902ce05287d5059d016600080b308f2113c30b831d07ee10b40a8835300b20a2a0a8c3370c2e096412a80170772153c0bc40ad863a0ec41b8828b06fa10b426e8059824a4a9a006c009001a038a009c3f717f900360048199001a0dd2008c4790e1a094c0d1400d801200341138001002600443e8870d10fa082413d82d3030605fc17c822902e2067c5268781059e465418187d10e461fe43b48e83048a09dc0c38906802300340048227000200440cf87d10e1a082413d81830f060be414a8a5d00b2249463794a2802311e400840138012082410886f90ed20034113827b00021e9c3d281730d1e165c0a8818503520be4114801312aa308c4ac83c9015a184a009c2f90452165c347827b05a60c9419383f702c2063400982f707ae101450f8a19125247dc4a885271c19058643e929706360f7c0b041a98012165c10486f9001a0c7456e82711cf21ebc0cdc3f7008106162cb868f04f61e943d382110df20b4c31d88470c9a003c17b8901030a0be4114818d00263964411418d85f2084443e82d3086e125c09682711572480c2ed89c50b160852096c87d0bd647d42c1812d29a200ec7d181ed1f8201542039464830b165c34786f904d22b74138904f092a39e417481ff1c3905462cb868f0df2089c13d82d3033e054419184d10c9a15943e484b882e7002413d82090f4a1e9c37c800d0d6a089c00085ad08f200440cf8323000e274c5148c1b052e061417c822914ba0164528892510a605cc49185d70e5d0616004820904f6089c000800d08f200440cf800713a628a414b86f9183625b43d287a70d6a16b418e8add04e23a3424a87af0e5e50342ac81730b0a29420b9c27b044e067c1e7832305a612d466c8189124a31bc49190e906de16642cd81fd07e200120b8c229000e294402c890914521934429885119ea003c34a90b507510546113827b05a6067c1b3832314a2287c50c822312a631bc2ce8606801b0024104827b05860024304800c826f1e9c3d28f6505e90036004837500120eec0cc82db044e0824000800d01fb03f40cf87230ff2082413d82d301c61e4409f870d0fa219042cb878109be18444d2898112b2354c5148a21129e213c7b2800f13d239ec3e640fd818204c2006c227042203f41c7827b05a6038c09b8a19190e214c1d383ed02fa01ac00686570b2e096a09bc27b01c60b4c7b2800f0f4a1e9c1c787f90b5a0fdc0358a2b1aa6021432082c1026e2122042c44f010901ae3d287a705da1e441c787f90a26253c1d383a302fa06c4006841500d503f613d879101f9023e04781d702a21b0a035c00f0cfe19043d287a70a26253c0a8806b075226cc6254167936e28ac289894f02cd01ae33f8c8710a625443d287a70c8201ac007897f075206d40c6825a826f0d6447482f70cfe1be409b89b513a628a48e5829702cf214c0a88203075104de4af86f91a1204dc792899d08ea47942cf413793023444684817306960d24638922081fb1be4113827b05a6067c00389d31452472c14b8f6101260ea448d83cf06461e9c0078f650cae28645098c2318de061449e400f8f4e08f2004c00f01fa00245d78b3f106228240038b5502073e6c067400f80122ebc0078bab01fa0b7c3d08a63167e20c45048cbd0f4610141ac88e9000e28444dd8a071a2a26045cc8641148a343c8018d6481fb002459f8003001e03f400040a18e2a028207ecba717562ec422e8f7317322ebc4188a07190e213c33c878d175231cc1f68a09000e2d547bf844f016311e405384cf08aa114c15880b0801f00245d7854d001d029e22784790795024607e84bc801f20c45048009175e2cfc003800f0b2e2ec43478003174e20c48238a070f921f2c6438d150bea38f2020c87d02e1003e007800900062cfc000847910fa2ebc5d888311412283c0038c2516aa004485593cd004b029c8234011889e139c00685a10015003e0048b99175e2ec43fc8003174e2cfc5318001272e20cc7b98a09140e4f043df8cbd1302001c6438b5510a60e9c1f6817d001a165c0e5400d80c6139c96186cf07820aac19f807f08aa13040054009800600240078011001a2e8c4188a09140e345437c8009038e0b7c5228597022a26741918d3f16bd0046001800d002220c45048d09138e00245ed82df10621be43d2812e8023002416f81c7293e20c40dd86f90b2e0242004c00300220c3400680030022504c00085ad24ea002436d93af208d0026a098831140e321c5078c250df2282468489c7197a416c3d287a71eca0a3c004816d0335004600680030002009400888311412342465e89c70f4e040c0038041174a2d847b287a527760bf44f682f71062281c68a8a0f184a282437c87f90ed204dc2c68597010904de4ce8919026e004a020c83114121be46848cbd0f4e000c4e38a07190e283c61280010f4a472c0208f65051e1a2c0d888530372) (q (ReplayFast.packedGroup 6 0xfc401740499a2a321c58987430b2e1a3c1538ced129e1f5a023d51703b9000e0238b490082012458b838500050126020800d008e2f1c5d18b4914ee049c0248b73105e28245038a111a2234544dd806505be100c33d8a4518c6411489d8115035a201469f8b5f0a5e06d2032c047174600345e3804916e620bc50889bb140e321c50789f52136049ca09863115024ebc89d8d3b18c606bc2344049808e2d24020800d001206443bd853e808f012402381c70082000c29f8bd9039501260208047038e100c004853f04ba3c642979341104e4be413e8f4c808f003493a8009008214fc5ec81cb008e05945a94047905e0104004853f17b20e140068191282628240238007149e0122023c127001a192c0234049a9fa0fa45a6404180922d240418049169201ac024800d178e00040208065175e2ee44178103179e281c3c58c8717823dfc042406580922d7c024804103de000403288751b364dcc18b809880cb2ee45d786f916920c8c0068777179e0c2c029c82f141e281c6128c8710aa175c427404980a641d4024405380a6003493a40538092010403280530206446a029c049001214fc1c280ab00ca1e6c3da83f700821ad400680010e16298c872868f0b2e10945158a29145a3e4c6a98cbd13ea382c02987a3080a04542f4848b0932101c26292c306064782055c00900ca14fc024878d0f3601040008ba9010b113c23c8f4100ed01260068b45009201aa03bc6170aa6005a024c00d168a00241c28b13176a0104000882f175617bc5048a0f140e1e440038c25190e34545de8b5b1f360fdc5e4804900ee113c14880b10cf2021204ccbe705e101de5b78b5b07ee01dc33c86971b5e05c422780b1177902467cd938a810b11e4227830102b6213c2a980910f5e182a034c69907e2214a020c06916920104041cb17070a0022040cd3f132a307a034c00d24ea00340208009070a1c2a020c0690082071c035c53f0011011e5038c87001a3cf4144804680d3010416f81c70806026403480cf066e3d0469f8f03296e419408f406980ca2ee45af83230b2e34bc1854065801a03aa020c00d282601045a08b450156393202cc14d16a501060069413024e000482d882f1412281c6438041000e05349dc844f23be1a146ef830102b6253c02387af016a18ec0bb81790e2611545ea845f079615443554041801a504c9d783bc8033281c64391df141e309442793ab037a0a240b7812b03a900360208019001a01940d58059293a147c113405980320104032887d03de000481b817f0bde01a455c81590236041c6ed80da8083010430480410332006411382db0d0a03f2020c019001a030429f81c7001a0064060853f167a2d240d5838702622cd45a5882f0a8604fa00cc04105ba0062020c00d0032527c0e380410a7e038a020c87308060c748c984330342008c7da886480470c744398df1020208ec355401980d60104113800d0046085443e838105f208440cc827b041202041388083058e00642a489d300b2001c1f54083841221f418e84dd044e09ec7e08083000e066c0cf4083892a000443e899713a636bc6a3844f08f209142a980ac8103089c123800c804701ac042887d00820664113827b000208242f78151033e001c4e9802304e22ae40df80190236020a020c00d00d6034443e843f063a13740208b0116962d040008b3f1ede20bc5078a0712e230946438297183604cc33c868f089e11e48fa839d0aa6020c0408283015904ce35a800d0ff22b7459b849502da04cc78a40d180d621f40208b4b0002034433c868f08f22032068c04100022d040358127169607d459b802390fa008a020c06b001a0e1429f8085161a35cc1c28b1710fa14fc18e84dd09f61e441fb8b111f820102042c87d063a47240f783b10af600042f78c0e80d701ac0cc82db0776059c10a8227001a0844169827b0002082437c80d1092a0b3467f8e750f9603b465e8007026e067c1d4808503ae1052076c99713a628a42f38d470c4a214a068c20905a609ec076819f01a2038a076c6f90646001c1e789f71452214c6a584bb07a2287c49489530b36110c111835d01da003a0b3c12700d60eec16d82110332089c169827b0002082437c816704e2125416682af19fe1f2c0ba849505b6066413d800d071a09a4098819f010a10541f28a0282eb24c449983a3026e287c50c8d53190e179c0dc885282cf0eec256820900020b6c0cc822705a609ec00681f10262067c0a380d18df21fe404286410b2e05d43d287a714323d9409b884902ce0d0c4a9406b8ff201ac5a58b41167e2d24525882f141e281c5088cfb184a321c4dd80d080d7003429f8385000207ec0f88b0b16322c5c5878a43161a1a14417939d1412281c67d83ed09f6321c75d806b037507ee4178a09140e34540fd8bcf17762e945ba800705822d8404293ba83f70e140fe81fb037507f69d78bb903ea2dca0fdc769105e281c50487f9000e07ec5ab8b6b002a02120fdc82f140e34540fd8085029a36bc5b341fba9fa2d340fac16d063107c63ad827e83d7048c0efc3d30c9a21220e5c4fb1ae5072665e91451ec20a3a025c64116f100de24a8037009609247c6873081e303c43cb41c38b22191c8c0883318ae437450480d715e906d68398b3083632ee45b981a99a2636ba0d1cb571cda2d320c6d1cb02e1) (ReplayFast.packedGroup 6 0x21f40f384af076d03be01281bb01d700043a6832f09f21c345f8840f0546127c0e640e980020cbc01982a881c300042f5813b02c623bc08580c281b700045dc8ae11f36038205ccc8f1a820eac5c04065800207bc43a840305de366a012c02500ca024406d80b881c309143d8868681b701940128831019f281c68a80cb8002318408a90f9148a0b7a05ccba3004a02545038d1500020b7c05c8c60816b29bc0908b80815b01ec570408580020cbc5708f03037626e4832903f04ce3d3438a8fa880f700040848d912875019603282dd004901960128001293e0b5202cc121160d014e000887d00f607b4248832104960ec2028cf031f81009e0048058804b009c5d78bb90df22f3c5af8a77004a2e1471f88351412283c503899d190e3454014c1a70df2309460d832b07fe467c79f81d30c5a00a2012c001004e2ebc5dc86f9179e2d7c4188a09141e281c6848981184a321c8e58047004a06c42cb868f1c7a43942f5899d288a1ddc1a784a710fa18ec0964025804e2ebc5dc8831140e28246848981179e321c37c8a0f184a472c0238b5f1e7e01a41d28a77004a1ddc67b80530616069c12b402588f220c45078c251412342443e80d1288a00940c2404796be2f3c643806917723cfc68a8baf0df229dc5d193af02e6409c42787af008e165c7ad830b034e125c065404780020cbc02892e3013e217c2e1888c806f00042f58168804f00040138ba717622d54531803716f620cc1da81c30b1e28245038b9921ba32f4643953f1e7e01a40ee82f305761e645d58531175203e404b8315008e0c8403f83b1093a25f2023c87d0a62114c97785291f82103424284af03ce485c1db4037804e2d5401b800117622e9c0d48b69008e17ac3478a631062411c03287af2782117443e80f90abe4a5c096404780121a3c5318b990c8220cc67d81a4806f00041978fbb004e2ec45d3844f006e11e44198a07190e011c04280cf1755026e2f5834e810b000423c844f0f1a39345d48679014e115422987792531011e1f680c1015900de0048a6316aa2ec45d38b99272e3dcc41987af0f921f2c9e08a0719f6321c75d81a500d218ec32a91f9057601fc22981490795009e00080b5006e299c5dd802716fa20cc8c083b50b1e28245038b9b197a321c67687a72a7e01a425c81dd05e6315c429885105b21f1c5da8679176621f407c828d0dd61bc41bf897d03ce055c00b4027804e299c4188a0709c60652013c831141234243c88bb3004e034470c402780020cbc4188a090f222ecc5038c8700d232f43d38d151a12299c5cd93ab1bbe45143d28d3b129e0bb476e83ed004e14f437385e703e60454028837d203a027c0184037801202d437c88311412283c5038d09191e32f46128d15138e1e9c023803719222e1c0d389230f4a54fc19582ed0826246404d897702d61e4405584ed092e112a01bc0471062282468489c7140e34545078c2512e2334c37c8791178602fc06d940f000221f407c833d16320a9c346808500020cf458c887d0ff21ad418e831b16664a5c096803716e9036e4188a090f222f0c684940f01a3000422784790aa60ec41978051064102fe000832f106228243c88bc31f7634245d287a5025e0144971809f10be01fca2e85c3016e0702028c001089e130c229850903ee0da2023c8311412342465e87a7138e281c6438a0f184a02d43cd829700a2011c79693e52a7e0772023c001106228246478cbd0f4e283c6128a07190e0a5c0e48047026a06ec04b887d01f20c7418a831b051a02fca9f8069051d02fe09a883114121e945038c870df21e9c5078c250f22472c14b8d1512762c8403487b3075206041e9891500fe330c22981890a524bbc23087af226e00a4a73404796f234e40234051800220c45048d09138e04d45038c870df21e9c5078c25039206ec8e582971422340c4b8832f089e014423c951b0aa60304067807500d21ecc1e98cc30326063c09e8115022e0df480e80bf01c2114c04f40cf800206ec22784790aa6025c190831508a6005c25780a680a3000409a844f0df2472c14b87a50f3601a43d983a507320f4c4538987198615bc31d8193031e03040288b67072a12547a94051800212b41878b0b027a050c08a811700a20df480e8269017d03061f683b110a619e42e240bf848a00c478381f30a5902d69dc8b57149e2d843fc86f9106228245078a07142233ec6848c8f197a1e943c88c25190e34544dd87a716b20a5c60d80b5017e4f740238b4e817f000407c832f067a2c0c046844f08f2154c1d8832108a614a4284846111860da205aca4f16a653f469d8ebb017e1f5a058c00923ae0b2c8ea40ad89622ea2055c5910c8e47540d380e90035026618e8097800203e443e84dd010606ea042c4dd01073f0440b406b800208e411a92970bd90196271800100ca04d41a78baa80cb00041a78bb480b3190419a404f83760106000832f210a3e441d6943a802301645b0400d8f4e0722004c3410001001e2018f1880070f7c7b54001800200341ba40018082000414d80028003000c020800d000e2d245e38bcf001214fc4178001140e321c68a809700224e22003c0410012001c5a5853f17b220bc0778b60800f001c0068a94800f002400180410a7e000403280110b2e20bc5048a0719da001c6438d15009d0196006938a805f)))) (q (q (ReplayFast.packedGroup 6 0x19e4008809700020cf403c863b10fa07bc197814701a21484094842f08023f042828784825300041e484171bca1ebc3c28e9b21650346000833d00f20cbc971832109a610d41d881051f5a02dc1b6406d801a002c4178a091a1204a4008811f00fe047c068806c8253014c04b407f964e0e1c58640538002047c029832f10fa0c5418d80f70a6201fc1db80fd0846005c22c8fff078d047e00080f910fa07bc81b80f70de2120c29892e306361ac207bc49d0c3503060d1882f1412283c5038d09197a309464389c703d502a659983871631003618e809700170034005407399f6150c0138387148d00364178a09141e281c5088cfb1a12309464389bb138e003433d8641004e1afc5dd8bb10a2a1be4097400d997a2e645a981df00e5002e005800d174a2d845dd882f141232f48a28a07191e2ec402786f90f4e32445c393a5023e0c2a006c00b002220bc5048a0f140e34246128c87138e030403d80f7025202a41c38b29001a2c9a07bc00b009d0306005882f141234244e38a071a2a321c5078c25197a013c0608d3916f22e6c5cc8b5307fe54fc073c7a7051d0306005882f1412281c643804f1a12271c67d81bb0182114c000807d065e3c0c7e085cf25de029406a40c18182115422d80d580020ec481f82731fb652da060c001065e3c0c7e092db00024b8c07b850901820f2c1b690b3118e22aa027c44f009d002e0058b9b17322e945a98a5f105e28245078a07197a309464387a700d20a3ca9f8b7901aa048a005c01100162ec45b0882f1412281c6478cbd228a1e9c0738123163232446d58b87274a069c27f8dee81cf002453d8269024e0e2411e89328017041c091882f0376002c03e845300020cbc44580e70faa4bba005c0b90262002a073c13b053a039a098c45508b6039e000832f111604ec0738272801728246478d41140e321c67d800b01ef002431d8677033a03dc0d2400b800203040058995196504a60c1882e82470004197809f0986177c08dc001065e027c2618163063a12042e9812306c20a2c12a811b0759048e0008163065e027c26184810ba60ccc08dc4bf0a11041e00482690022049c1c48931126624dc41788f51412281c5088d09197a321c4dd89c701aa060c7b0914503b6346490e83a305ea3cfc3d38ba681ab0004022832f02c601c404f823509860e540dd847f018252dc65940a99ec232f48a28b0f148609e4586407b964a0e1c58540739736048c5d2402580020cf40f78b85029e03942744011802204ac0124011800201cc0088831140e34546438bcf0a9638f2039c01100e600945e38117271101ce0088bcf16be009403d8b8501aa01cc5d78835140e1fe453b87230736061a039cb85106a282449f8107000221f46478073051a18ec24181450b7e4b8c0544107970a2dcc41a8a0701e72e8c6438baf179e29dc9d786491a750356008807b175e2f3c5af802501aa2e1453b80eb07362f0206acb85175e2f3c53b80d50d6a05ec5e084a91c7e20cc95a8a070652321c4418069075e12ec1d487c710a103565c288331412281c50889bb190e2e8c5d787f9179e29dc07584a9275e03cc69d407b80222f3c01280d51062281c03d9055020d01ee00083ed065e3c648598cb304c6045403d8a3501ca111a083c00101aa113c012804b0ac503be2b1800081ab009400080e904be2262062d41301de150c52f4011802206ea039c001065e03e41bf84af093a1bd2025c00102aa147201ccb4d169e03545aa4011804a1c3400880730096081c01c8011018a01cc012883102661da4391811b2469031603980110096081c012870d0072000403980110096081c01288311422340c50381330ed21c8c19784f928760424083404b802201cc0128831142226ec5038d151412323c09987690e4603142cb923502361574905804b1e5a3e5487c81291755046e5048c8f1a82046c271805a818b009405fc001065e0274445809f0fca01f427987851d2e0ad4038813a80e7009409c87f902661da4008872300e620d45048a07191e061c02dcb871032016a00acb63002a2e1a039c025002204c409f8011004a04e43fc81330ed21c8c4188a09140e33ec4c08d15027a01cc320867b14f62ec45ba87a71f9a151405f8d65018a183a09fc001065e3eec3e8887d067a03e42e8942b0abe50ec15a807f075a13dc3c2413d96ce00545d2404b8c8e012a09bc44f00cd04d608784288267045c01241318fa216a208bc001065e045c2a08502820f5024083812d830e2f22033c0670001004601280110257002406c410b970e042c5a74011802206ea08fc1a70656104a077ccfb2826009c5a984e3173d02e60008451046a3bb2008c025017200444198a111a06502408b80ef10661da40128723020e046e1028bc8822f00041978541076209cc8599493132a098c00b8451008607442b0401180020094386825300aa03bc4188103002217ac08b85d1006e50ec94b866f075a17241f3885f093e135437086e3050d045e00085eb065e13e401b943b075a172424f84d8802328446818cfb28260044a0484e3004e2e7a081c44f008102e600080ef004a0cbc2818103017206ea085c4e3170102e6012812701de20cc5048c8f1a82150405c8107a46a1e6c2718bb082070004197850309423c0c022803f00e20f9c7fe8275156104063a6867281fb) (ReplayFast.packedGroup 6 0x4e2a012c00b27720094006cf2d105e28245078a071a12321c68a89c70b1e00e45dc8bcf175e1be40064039905e283c6128a09197a323c5039517223a34244e38c87197a220c03482f3176a039c5d540298002154c22d8491090604d41df40258002002c00a832f02c63eec04f807d018620bc5078c2500720004005832f013e005433780111f76058c03e80c304164ee40128057144a0dac4178a091a12271c5038d15141e309465e850700ea010c5dd833917622dd45e480291d1a1e8c3dc87b703be0a9c23140438002002c197809f002a19bc0088fbb02c601f4061820b2772009402b8a2506d620bc5048d09138e3e4c9c58001140e34540b18769005236bc271818680530004197809f0cde114c05384e501ee1b549b94025800200241978269024e011405783891e5a20bc49b83f51412283c5038cbd12e23094014802500732ee43bb946f10a900a65dd8bb116ea15c45e44025990e220c034809305e63cfc5da401580020054005941326320fb49ce86bd275d006627a938a802b00240008015004a002c02b832f282609a482d820b105e28945048cfb1a12271c00c82430d0a1ddc0d283b50c763cb41b5809e804b0024000832f0016504c82d882f1412281c67d8d09190e271c012868506020ef40d283b50c763cb40b1809f0902114c31f40258cfe009c1de40158002002c02281272826416c41781fd0a86041a005c0010052002c0088047003e0cbc00a8bcf015232445c380e90a06047c3ed805b131234547ce802504c637a476d837a804b000419785030fb603e40128115296e425425184fd0cf2155a012c001065e140c3ed81ef003e03e443e837b02a603ec251807318390056014800b0022011c00f80250ba2015400d807f008620bc5048a07191e350402c801500720e1c3d380ab1641010e0008101014610041398321008611ec24f8dba804b0004014800b0022011c00f80f910fa0cbc09380e90066140c0f7811f0fb600545c2868f004a265c50b8cd50916045439f8de90e92054c07d814700e713f42af88b8804b00045c280e9127e047c2cb832f0a061f6c052801f157203e464780250b7637ec072863b06fe1d146f4943a80db20bc9ce80bd140d005600587230ff200e44178a09140e323c65e8d4103be0eac5b180f10029011e0058011003e011c5e78ba5015203a44178a09191e32f47608001065e140c3ed80a50066517403883c925c63a5c63e84590f12051a023c0290016007c008804716be2e1400d882f01d2281c0798b72808f002c00f8011008e01ec417807300b3045c0dd4047800200a4005801f065e1fe4008812701d200cc28187db105e282467d8c8f1a82012c023939d00b211444c88781028d0166000801f01d22ae4196832f0a061f6c019805913221e040dd4059800207a41978f030a0600cca1d80010cf203eca1284a309924c5c33b88b2808f0004197850300660fb48598cb304c652dc228804680970eac0138b78808f128c65e852b0992117c24481170a0e4fec06b878e8053002c008801f005217440be80ee8053000400f832f0a063c0c0848071287602dc131899106f604440a3401f8002097404e92af0095006e5988387162d0036014830a801700440058bb916be2f3c0068b17070e2cc40238b73003e01640008e3f170a0c7443e84dd01f22c5c5b98bb9175e1be453b8083178251140c292eb0226274c3ca867906560ca4647837f0c76006a02cc001063a21f426e80f9002e15240418bc0802f0004197809f0cde0d3c0b1831d10fa137408686d500b23bdc00b8459078e509442d4059824a265493f82e101be0f1a023c00b0022003458b838716622b7400f402b8136000200fc00b17722ebc37c8bcf14ee1fe45d1882f1412281c5088c871376144c00f802b1709007e0058bb917462f3c4178a07190e144c50489811a12011a006c00100162ee40088b5f001a2dcc5e78059067a047c5c28e3f28de36bc3478997133634246478971184a45547f1801f16622dcc5dc907104d6161a00fc00916e62ee453b8269175e24fc37c801f108901660058b5f001a00ee09381fd179d00360008127179e2ee453b87f9008a2cc45d786f9001a0cf40f794590076047c5c28e3f0cf218ec2868059132e274c34680c719aa502c08a82a502a606cc0728fd480b300246478981133a37bc3b6832b06520322006cbb9175e1be45e78a77174600345c280951412281c5088c871376144c015d3af005634ea006c001008a0cbc5e7803f00e24ebc1f38ffd1d2a4e72005c129001a002c00880a9105e281c03687f900fe03040ca400b8022003409480a900aa01b400587f9006e20bc5048a0f140e342465e8c25190e271c02c838716522c9c0f58b1c806f000407c85eb006e4a5c33783e70642217c4e883b1046e172463283ac806f000443e91f5006e00847d1840725c64fd44e841298002002c036800d10fa049c19e81290ff206fc0988bbb17622dd45c3805b1072323c3f4413180be2df45b1868f03e904a6000806d00160cf42cb81ef001a21f46bd803b0cf218ec0948bbb14f62d845d88b870df21434000801102620cf401d80790c7607bc43e8d7b0cf217e407c832f028e1e9c3d280d10a164dd42908997212a285c08a848b0282201c3c28e9b06f504c60f7887d1af640dc26e8430825300ec0f7887d1af6)) (q (ReplayFast.packedGroup 6 0x14ec6128c87052e1f5a00dc011003621f4011402d90fa00b400e80428047001c00e8023006100a601784e7019a003200dc7f90ed200045e78011170a2e8c04a85110035008e1fb824e8023004401440018066000401a802305bd00060038035000202440dd4035806a06ea018c00b000e4cdc009810f016e00c201ac0330092008c0198049000e000401a8a4d02ee102c60682b9079211449ec863b00ee3212024c1bb0ed2012402e803300021c8c0058007071e44744178a07190e3454096879b00fe2c3433090e50f7a023202ec0490066000488e80f5105d012609b8000806706ec00087d1000e1c3400e805c8047008c796400f801e0ea2000c0010053001c001c01d002602dc03240018376000c16f80230002000ca4f8bfe800706ec003802d00160004301802f105e008c05c801b006601dc07b8531005210240014043863a02cc237402d87f20ac403640238b22191c003838f105e4f646498a09059200b428c80228023001c017804300d2007400583f7266e26541be8281085a10ac79886e900d50006000882f140e321c00880070016007404040118f362e9c3fc81bb000e44747538f7f1c9a416c227867908f201dc0f28011014100060dd800105be527c5378bb517561e9437c882f141e04bc6128b9f293e2ed4003800b135203841228f688003002c003838f0126000488e882f0092281a000c1bb000e002c017801d063a013c03e80010112021c23f84f70b9e117c7869337012e0c42049c1bb000e024c227802f003a013c03e80890986021c2d18f4b099e11fc7d24093889e001c0178063009d0246017870d0fc6251201ac035271500062de800081170a3400040898b860002043c333000102160fc800080fb0474000407ba1660002004c009034901d607c800080e7052c0004071867a0002036c8e3000101a664c800080cb374c000405fa8ba000202dc41b0001016665b800080af01c4000404f813e0002022c045000101361ca80008097277c0004047a8760002021cfbb000100fe0848000807b2f94000403b865e000201cc365000100c61b68000805f0cc4000402587c6000200ec3dd000100661f38000802308d4000400d8a6200342288160801b000427382b318ba1c542d9920c80170004003800d0296001c005800d002200041ee82df196e0ff447180b701120db4215810503c60072008c2b700020f741fb842d0112004a006c001000e277c1ee80450c0600645d78b7300220b7c1fe802500190046000800713be180c022801916e6002c1ee838f105e28245078d09191e30946e5801109d203941b6821d046241c2008c001008a2dcc5d7801117721ddc746402590ea4582011cc8f197a02c200cc0010016011400389df0c06049c00c80b50c8e1644003838f105e1e6c6498a0914c62da42368c8f197a1e8c058401983760004022800b000e277c4178a071a2a180c0088f932a6e13bc9d040118b5e0002005c001000e277c1c7800b010e00445e7814b1c7e4ebc04a939d140e321c68a81ce80230004003800b010e277c0938019029620bc5048cfb0021006e000800707ba0712008cc8f0ff206ec008801b18b6295a00dc12100962e1a00cc001000e002c1ee833107ee03a40dd8003071610d401883768023000400383dd09ce2f9462e8ec107da11449ce867902b9002e000800713be01141ee83050c061fe40938bd907c200ec02f933709ce06ea003c011000e008c03f800b0036153400c40238002001c00582df004631840458115173a2e8a011c001000e002c04580090016001c06c8084802b02b4000400d8b220de45d140078002002c0068419065e001c00a882f0002318408a82df141e281c6128d1501b6034a00ac00b001a000420c8091019e20ba006c00b001a00046308065022a0b7c4178a071a2a032c069400d85ba008a005c01500160044006802480331e6c58983871659003600594130002003419785030a561c8c093800b003200bc53b8b5f175e2e145e38095140e321c68a8dcb22e601a408b868f00da062a017c001001a0cbc281852b024e002c00c882f1412281c6478cbd190e350401c9235021600bc090403980b20032017c1df22e600bc17983a9001e2dea006c019001600349dc4033a826416c7968685076a0ef200cc01500220064005802580361c2c1c38fd88033005400580191572009400081ef1cb90096000800b002a00641038109004a18ac5dc8001065e13e4a1d4025824e002c00a882f018a013a00cc001021200fc01e807125c60f9c7fe839f06f60ddc2619413022a0fb4447401580020094005931907da20bc5038c87002a2f3c6e58e3d022d00560008039001600940198019105e2824647825d00ae202c04e931902764a2400a8f9d00b6116c44a4015800200cc012800b0072005400c882f1412281c09d931908020cbc973927f0176097406e8c8f1a8232f491a811507da02749ce86790086138c01481ba8087350468a8b6f17562e049f287a70f4a069ca9f844910ad00ce00080090072009404e852b26320fb412e826900160044093804500660e244988933126e22a4026804716be010c5e74047801620bc5048c8f1a8232f491a804317622e1c5e495170f4a2162021c82f140e321c507897110a21ebc3a4848b008645cc03483a280872dbc5d590c7170100e6012800b017e) (q (ReplayFast.packedGroup 5 0x44dc030401787de489ca05400b8002001c005821103321a3c10486470a1a164437c87c90f9600148498241032e269408c847301fe1db2002c00700021a3c323832b065201840028cd502be265c4c0876c8023160c43e900f00f200ec028887d03de40dc01d80d1047e0ad474b8e9b0042035401c805b06ed003e0048099000d00360008009000606642cb868f001a0004108820900e2015443e86f900ea00dc13881bf203239e2006c00100060664004821100020c7443e807509ba00ac13880830a920b1a004c00700160004001820903320b6c004838f005e0074008822f0c72262450c87a50f4e02c2004c001000e002c104800305b619040cc867f04221be43fc819f001208bc2c8800d024e17ec0f090dd1fd6031c7b081b6801b00040058007045e16440cf82db0cfe190410486f9042a003c0138de512a60e5c037400980061fe40048001000e0be40cf819905b619fc320821104121be4006821500be0f242cb8c7d143e28644a98c8712a2129c69d400d8002001c0058209033e19fc32086f9001e213c6f287a70f4a28ac5148a2f07920f4c4e48e25130226ec03282f7281644dc395821d0b3e14d463c8eff0019003e000800b000e067c33f864104121f243e587a70f4a00340078853145228bc65e89bb055a31f2007c00b000e12e406b81d91c8900360008007001608243d387a5001a28a45178cbd13764514047800e801b001c00587a50f4e3d84429821f07a212e451081d9222900260008003042200040cf87f90076013c2838001000e002c0cc82db0cfe190410486f90b2e009c86e8d5312a63d640638da30652125c1e28443130612ec2b68d3b1a5237da001c0010012000c071811f00ea21f404580fd00a6020a004c0010006002400680e28013000c00080e300e2005c08140038016000400382090332084416d8009000608bc2fd802309ce320c01e40038012006c00140238002038a00dc0010012113c017804f00c6038a008c04b003a0fdc99b831100050026003800b0002067c16d821104121be40cc8011045e19443d383bb0b1e17ec004895321ba3d844a7898d1aa60cac19484570a2e148a008c0010332084400880010412113c00d8041058d006e3c880068023113c01d804f098600440918001041209c416d86f900ae1a14026821d092a118465180ec8023011408d400b80020b4a003c27b00030044000800b000e0164087807c801b00340128028800300040088007003a2f64018400180022ee4011801b178200045d786f9179e001c1c78095141e281c6128c870319008e0008baf17721be45e78007071e0ef43bb8421105e32040de8a0f140e) (ReplayFast.packedGroup 3 0x300020dd2001c0070002001400180e301d60e84095819904121e4411780090c8e1c8c3fc8dfb030e2622004c007000208240018791022e0b1a002c005000617440be806700450016000807105b600fc001803b00be015c00f80471e0600647fe8015267601ec1bd819909160fb408a898a80070004304800910fa000c002800d003a0fdc0398013266e10b421780b7021e0212002c001005a038a001c001000e00240018211041206640cf800d045e191c00782f90d1e384c13880230022001c00081990d1e0844104822f0b22191c37c82150a1a002c73b8499002e001447c8241184a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459143 : (runProg 6 (evenMask 217) (s2459143,get4 s2459143 0) p2459143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h43 h44 h52 h54 h58 h59 h61 h64 h91 h92 h96 h107 h114 h122 h123 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2884 u52 52) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z808 1),Z3840,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 (R u91 Z1566 91) 96),(R Z2271 u107 107)⟩,⟨⟨(R u7 Z285 7),Z3317,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,Z3940,Z978,Z978⟩,Z1730,Z2386⟩,⟨⟨Z454,Z3500,Z454,Z454⟩,⟨Z1158,Z4016,Z1158,Z1158⟩,Z1895,(R u57 Z2499 57)⟩,⟨⟨Z633,Z3684,Z633,Z633⟩,⟨Z1389,Z4119,Z1389,Z1389⟩,Z2051,(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2928 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z849,Z3878,Z849,Z849⟩,(R u96 Z1623 96),Z2307⟩,⟨⟨(R u71 Z311 71),Z3341,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1028 u5 5),Z3962,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1778,Z2416⟩,⟨⟨(R u91 Z506 91),Z3550,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1216,Z4037,Z1216,Z1216⟩,(R u70 Z1940 70),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u70 Z673 70),Z3733,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1445,Z4144,Z1445,Z1445⟩,(R u121 Z2096 121),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z896 u114 114),Z3902,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u1 Z1653 1),Z2332⟩,⟨⟨(R u1 Z376 1),Z3390,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z3978,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1827,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3596,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1269,Z4057,Z1269,Z1269⟩,Z1979,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z714 71),Z3769,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1477 u125 125),(R Z4160 u126 126),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2152,Z2818⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3258 u123 123) u125 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z937,Z3924,Z937,Z937⟩,Z1693,Z2354⟩,⟨⟨(R u65 Z412 65),Z3439,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1122 7),Z4000,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1857,Z2475⟩,⟨⟨Z599,Z3641,Z599,Z599⟩,⟨Z1312,Z4089,Z1312,Z1312⟩,Z2019,(R Z2695 u114 114)⟩,⟨⟨Z769,Z3813,Z769,Z769⟩,(R u96 Z1510 96),(R (R u43 Z2192 43) u44 44),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2895,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3859,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1571 91),Z2276⟩,⟨⟨(R u7 Z293 7),Z3321,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z996,Z3944,Z996,Z996⟩,(R Z1745 u114 114),Z2390⟩,⟨⟨Z463,Z3509,Z463,Z463⟩,⟨(R Z1187 u32 32),Z4023,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1909 6),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z642 6),Z3707,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1396 u27 27) u32 32),Z4132,(R (R Z1396 u27 27) u32 32),(R (R Z1396 u27 27) u32 32)⟩,Z2061,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,Z3882,Z860,Z860⟩,(R u96 Z1633 96),Z2315⟩,⟨⟨Z315,Z3357,Z315,Z315⟩,⟨Z1037,(R Z3966 u114 114),Z1037,Z1037⟩,(R Z1797 u107 107),(R Z2429 u107 107)⟩,⟨⟨Z528,Z3566,Z528,Z528⟩,⟨(R u57 Z1234 57),Z4042,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1952 u118 118),Z2613⟩,⟨⟨Z686,Z3743,Z686,Z686⟩,⟨(R Z1453 u61 61),(R Z4148 u114 114),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u121 Z2109 121),(R u54 Z2775 54)⟩⟩,⟨⟨⟨Z141,(R (R (R Z3181 u58 58) u61 61) u64 64),Z141,Z141⟩,⟨Z905,Z3906,Z905,Z905⟩,(R u1 Z1659 1),Z2336⟩,⟨⟨(R u1 Z383 1),Z3413,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3982,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1833,Z2462⟩,⟨⟨Z560,Z3609,Z560,Z560⟩,⟨Z1274,(R Z4061 u126 126),Z1274,Z1274⟩,(R u71 Z1994 71),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z723 71),Z3778,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1481,Z4164,Z1481,Z1481⟩,Z2161,Z2823⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3263 u123 123) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z3928,Z951,Z951⟩,Z1698,Z2359⟩,⟨⟨Z425,Z3446,Z425,Z425⟩,⟨(R u7 Z1129 7),Z4004,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1874 u5 5),Z2480⟩,⟨⟨Z609,Z3651,Z609,Z609⟩,⟨(R (R Z1319 u92 92) u122 122),(R Z4106 u114 114),(R (R Z1319 u92 92) u122 122),(R (R Z1319 u92 92) u122 122)⟩,Z2028,Z2700⟩,⟨⟨(R u96 Z777 96),Z3820,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1519 96),(R (R u43 Z2196 43) u59 59),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2906 u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3863,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1576,(R Z2297 u61 61)⟩,⟨⟨(R u7 Z297 7),Z3325,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1002 u92 92),Z3948,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R u43 Z1751 43),(R u43 Z2395 43)⟩,⟨⟨Z472,Z3515,Z472,Z472⟩,⟨(R u96 Z1194 96),Z4027,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1918 6),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z650 6),Z3713,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1429,Z4136,Z1429,Z1429⟩,(R u57 Z2070 57),(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z870,Z3886,Z870,Z870⟩,(R u96 Z1637 96),Z2324⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3376,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z3970,Z1045,Z1045⟩,Z1803,(R Z2433 u107 107)⟩,⟨⟨Z533,Z3581,Z533,Z533⟩,⟨(R u121 Z1249 121),(R Z4046 u126 126),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1967 7),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 Z695 7),Z3756,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1459,(R Z4152 u114 114),Z1459,Z1459⟩,Z2124,Z2807⟩⟩,⟨⟨⟨Z164,(R (R (R Z3233 u59 59) u61 61) u64 64),Z164,Z164⟩,⟨(R Z924 u27 27),Z3912,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u65 Z1675 65),Z2341⟩,⟨⟨(R u65 Z396 65),Z3424,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z3988,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1842,Z2466⟩,⟨⟨Z575,Z3620,Z575,Z575⟩,⟨Z1283,Z4081,Z1283,Z1283⟩,(R u71 Z2002 71),Z2681⟩,⟨⟨(R u71 Z730 71),Z3784,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1490,(R Z2167 u122 122),Z2833⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3298,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z962,Z3932,Z962,Z962⟩,Z1707,Z2368⟩,⟨⟨Z437,Z3471,Z437,Z437⟩,⟨(R u71 Z1144 71),Z4008,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1880,Z2485⟩,⟨⟨Z616,Z3656,Z616,Z616⟩,⟨(R u91 Z1360 91),Z4110,(R u91 Z1360 91),(R u91 Z1360 91)⟩,Z2038,(R u54 Z2707 54)⟩,⟨⟨Z787,Z3826,Z787,Z787⟩,Z1550,Z2263,Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2910,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z837 65),Z3873,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1616 96),(R Z2302 u61 61)⟩,⟨⟨(R u71 Z303 71),Z3333,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1015,Z3956,Z1015,Z1015⟩,(R u43 Z1763 43),(R u43 Z2401 43)⟩,⟨⟨(R u43 Z481 43),Z3522,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1202,Z4031,Z1202,Z1202⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2547 54)⟩,⟨⟨(R u70 Z664 70),Z3719,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1436,(R Z4140 u114 114),Z1436,Z1436⟩,(R u57 (R u43 Z2078 43) 57),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3095,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z3898,Z882,Z882⟩,(R u1 Z1644 1),(R Z2328 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3384,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1055 u69 69),Z3974,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1821 u44 44),Z2439⟩,⟨⟨Z548,Z3589,Z548,Z548⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4052,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1974 7),Z2627⟩,⟨⟨(R u7 Z703 7),Z3761,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1466,(R Z4156 u126 126),Z1466,Z1466⟩,(R (R Z2140 u44 44) u58 58),Z2813⟩⟩,⟨⟨⟨Z190,Z3245,Z190,Z190⟩,⟨(R u91 Z929 91),Z3918,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1682 65),Z2346⟩,⟨⟨(R u65 Z405 65),Z3433,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,Z3994,Z1110,Z1110⟩,Z1849,Z2471⟩,⟨⟨(R Z579 u92 92),Z3629,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨(R Z1292 u58 58),Z4085,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2011,Z2691⟩,⟨⟨Z752,Z3791,Z752,Z752⟩,(R Z1502 u32 32),(R u43 Z2183 43),Z2837⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z3308 96),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z974 u52 52),(R Z3936 u126 126),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1718,Z2382⟩,⟨⟨Z446,Z3486,Z446,Z446⟩,⟨(R u71 Z1152 71),(R Z4012 u126 126),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1886,(R u57 Z2490 57)⟩,⟨⟨Z625,Z3663,Z625,Z625⟩,⟨(R (R (R u91 Z1371 91) u92 92) u123 123),Z4115,(R (R (R u91 Z1371 91) u92 92) u123 123),(R (R (R u91 Z1371 91) u92 92) u123 123)⟩,Z2043,(R Z2726 u61 61)⟩,⟨⟨(R u1 Z800 1),Z3833,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1562 96),Z2267,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2890,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z809 1),Z3841,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u96 (R u91 Z1567 91) 96),(R Z2272 u107 107)⟩,⟨⟨(R u7 Z286 7),Z3318,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z3941,Z981,Z981⟩,(R Z1742 u114 114),(R u43 Z2387 43)⟩,⟨⟨Z457,Z3501,Z457,Z457⟩,⟨Z1163,Z4018,Z1163,Z1163⟩,(R Z1900 u69 69),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z635 6),Z3689,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1390,Z4120,Z1390,Z1390⟩,Z2054,(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,Z3879,Z854,Z854⟩,(R u96 Z1627 96),Z2309⟩,⟨⟨(R u71 Z312 71),Z3351,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z3963,Z1032,Z1032⟩,Z1784,Z2418⟩,⟨⟨(R u91 Z512 91),Z3559,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 Z1223 57),Z4039,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1944 70),Z2594⟩,⟨⟨(R u70 Z676 70),Z3735,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1450 u61 61),(R Z4145 u126 126),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u121 Z2098 121),(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3103 u92 92) u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z897 u114 114),Z3903,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u1 Z1655 1),Z2333⟩,⟨⟨(R u1 Z377 1),Z3401,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z3979,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1828,(R Z2459 u64 64)⟩,⟨⟨(R Z553 u44 44),Z3602,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1270,Z4058,Z1270,Z1270⟩,(R u71 Z1988 71),Z2643⟩,⟨⟨(R u71 Z717 71),Z3773,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1478 u125 125),Z4161,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2154,Z2819⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3259 u123 123) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u91 Z939 91),(R Z3925 u114 114),(R u91 Z939 91),(R u91 Z939 91)⟩,Z1694,Z2355⟩,⟨⟨Z417,Z3441,Z417,Z417⟩,⟨(R u7 Z1124 7),(R Z4001 u114 114),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1863,Z2476⟩,⟨⟨(R Z601 u5 5),Z3642,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1316 u92 92),Z4102,(R Z1316 u92 92),(R Z1316 u92 92)⟩,Z2022,(R Z2696 u114 114)⟩,⟨⟨(R u96 Z771 96),Z3816,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1512,(R (R (R u43 Z2193 43) u44 44) u59 59),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2902,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3860,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1572 91),Z2280⟩,⟨⟨(R u7 Z294 7),Z3322,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z998 u92 92),Z3945,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1746,Z2392⟩,⟨⟨Z466,Z3510,Z466,Z466⟩,⟨Z1190,Z4024,Z1190,Z1190⟩,(R u6 Z1912 6),Z2511⟩,⟨⟨(R u6 Z644 6),Z3708,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1398 u27 27) u32 32),(R Z4133 u114 114),(R (R Z1398 u27 27) u32 32),(R (R Z1398 u27 27) u32 32)⟩,Z2063,(R u54 Z2754 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,Z3883,Z863,Z863⟩,(R u96 (R Z1634 u92 92) 96),Z2317⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3372,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,Z3967,Z1039,Z1039⟩,(R Z1798 u107 107),(R Z2430 u107 107)⟩,⟨⟨Z529,Z3568,Z529,Z529⟩,⟨(R u57 Z1235 57),Z4043,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1958,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 Z688 7),Z3745,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1454 u61 61),(R Z4149 u114 114),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2112 u107 107),(R u54 Z2776 54)⟩⟩,⟨⟨⟨Z161,Z3211,Z161,Z161⟩,⟨Z911,Z3907,Z911,Z911⟩,Z1661,Z2337⟩,⟨⟨(R u1 Z385 1),Z3415,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1086 70),Z3983,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1837,Z2463⟩,⟨⟨Z562,Z3610,Z562,Z562⟩,⟨Z1275,Z4062,Z1275,Z1275⟩,(R u71 Z1997 71),Z2678⟩,⟨⟨(R u71 Z726 71),Z3780,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1486,(R Z4165 u126 126),Z1486,Z1486⟩,(R Z2164 u122 122),Z2824⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3295,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z953,Z3929,Z953,Z953⟩,Z1701,Z2360⟩,⟨⟨Z431,Z3467,Z431,Z431⟩,⟨(R u7 Z1130 7),Z4005,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1875 u5 5),Z2482⟩,⟨⟨Z610,Z3652,Z610,Z610⟩,⟨(R Z1320 u122 122),Z4107,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2033,(R u54 Z2703 54)⟩,⟨⟨Z778,Z3823,Z778,Z778⟩,(R Z1532 u126 126),Z2260,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2907 u118 118),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z832 65),Z3864,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u91 Z1578 91),(R Z2299 u61 61)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3327,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1003 u92 92),Z3951,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1752,Z2396⟩,⟨⟨Z473,Z3517,Z473,Z473⟩,⟨Z1196,Z4028,Z1196,Z1196⟩,(R u6 Z1920 6),(R u121 Z2531 121)⟩,⟨⟨(R u6 Z651 6),Z3715,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1430,Z4137,Z1430,Z1430⟩,(R u57 Z2072 57),(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z3895,Z872,Z872⟩,(R u96 (R Z1638 u92 92) 96),(R Z2325 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3378,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z3971,Z1048,Z1048⟩,Z1806,(R Z2434 u107 107)⟩,⟨⟨Z535,Z3582,Z535,Z535⟩,⟨(R u121 Z1251 121),Z4047,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1968 7),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3758,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1460,Z4153,Z1460,Z1460⟩,Z2126,Z2808⟩⟩,⟨⟨⟨Z187,(R (R (R Z3234 u59 59) u61 61) u64 64),Z187,Z187⟩,⟨Z925,Z3915,Z925,Z925⟩,(R u65 Z1676 65),Z2342⟩,⟨⟨(R u65 Z399 65),Z3425,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z3991,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1846,Z2467⟩,⟨⟨(R Z576 u92 92),Z3621,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨Z1286,Z4082,Z1286,Z1286⟩,(R u71 Z2003 71),Z2682⟩,⟨⟨(R u71 Z732 71),Z3786,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1491,(R Z2168 u122 122),Z2834⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u96 Z3299 96),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z965,Z3933,Z965,Z965⟩,Z1710,(R Z2379 u126 126)⟩,⟨⟨Z440,Z3472,Z440,Z440⟩,⟨(R u71 Z1146 71),Z4009,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1881,Z2486⟩,⟨⟨Z618,Z3658,Z618,Z618⟩,⟨(R u91 Z1365 91),(R Z4111 u126 126),(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2039,(R u54 Z2710 54)⟩,⟨⟨Z792,Z3828,Z792,Z792⟩,(R (R Z1555 u27 27) u32 32),Z2264,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2911 u118 118),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z840,Z3874,Z840,Z840⟩,(R u96 Z1617 96),Z2303⟩,⟨⟨(R u71 Z308 71),Z3335,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1019,Z3957,Z1019,Z1019⟩,Z1769,Z2410⟩,⟨⟨(R Z495 u27 27),Z3524,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u96 Z1204 96),Z4032,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u54 (R u6 Z1925 6) 54),(R u54 Z2548 54)⟩,⟨⟨(R u70 Z667 70),Z3721,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1439,Z4141,Z1439,Z1439⟩,(R u57 (R u43 Z2080 43) 57),(R u54 Z2764 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3099 u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3899,Z892,Z892⟩,(R u1 Z1647 1),Z2329⟩,⟨⟨Z368,Z3385,Z368,Z368⟩,⟨Z1057,(R Z3975 u126 126),Z1057,Z1057⟩,(R (R Z1823 u44 44) u52 52),Z2444⟩,⟨⟨(R Z549 u44 44),Z3591,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4054,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1976 7),Z2630⟩,⟨⟨(R u7 Z704 7),Z3762,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1468,Z4157,Z1468,Z1468⟩,(R (R Z2141 u44 44) u58 58),Z2814⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3246,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3921,Z931,Z931⟩,(R u65 Z1684 65),Z2348⟩,⟨⟨(R u65 Z408 65),Z3434,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1116 7),Z3997,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1850,Z2472⟩,⟨⟨Z580,Z3632,Z580,Z580⟩,⟨(R Z1293 u58 58),Z4086,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2013,Z2692⟩,⟨⟨(R Z760 u32 32),Z3803,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1505 u32 32),(R u43 Z2185 43),Z2838⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u96 Z3309 96),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z975 u52 52),Z3937,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1720,(R u43 Z2383 43)⟩,⟨⟨Z450,Z3488,Z450,Z450⟩,⟨(R u71 Z1153 71),Z4013,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,(R u57 Z2493 57)⟩,⟨⟨(R Z627 u69 69),Z3665,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R (R u91 Z1372 91) u92 92) u123 123),(R Z4116 u114 114),(R (R (R u91 Z1372 91) u92 92) u123 123),(R (R (R u91 Z1372 91) u92 92) u123 123)⟩,Z2045,Z2738⟩,⟨⟨(R u1 Z802 1),Z3835,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1563 96),Z2268,(R u54 Z2862 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2891,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z811 1),Z3854,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1569 96),(R Z2273 u107 107)⟩,⟨⟨(R u7 Z287 7),Z3319,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z3942,Z984,Z984⟩,(R Z1743 u114 114),(R u43 Z2388 43)⟩,⟨⟨Z459,Z3505,Z459,Z459⟩,⟨Z1170,Z4020,Z1170,Z1170⟩,(R Z1901 u69 69),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z638 6),Z3690,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1391,(R Z4121 u126 126),Z1391,Z1391⟩,Z2059,(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨Z35,(R u121 Z2942 121),Z35,Z35⟩,⟨Z856,Z3880,Z856,Z856⟩,(R u96 Z1628 96),Z2311⟩,⟨⟨(R u71 Z313 71),Z3352,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1034,Z3964,Z1034,Z1034⟩,(R Z1794 u107 107),Z2422⟩,⟨⟨(R Z522 u107 107),Z3563,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u57 Z1225 57),Z4040,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1946 70),Z2606⟩,⟨⟨(R u70 Z677 70),Z3737,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1451 u61 61),Z4146,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u121 Z2100 121),(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3104 u92 92) u122 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3904,Z898,Z898⟩,(R u1 Z1656 1),Z2334⟩,⟨⟨(R u1 Z379 1),Z3410,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3980,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1830,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z554,Z3606,Z554,Z554⟩,⟨Z1271,Z4059,Z1271,Z1271⟩,(R u71 Z1991 71),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z720 71),Z3775,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1479 u125 125),Z4162,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2156,Z2820⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3260 u123 123) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z942 91),(R Z3926 u114 114),(R u91 Z942 91),(R u91 Z942 91)⟩,Z1695,Z2356⟩,⟨⟨Z421,Z3443,Z421,Z421⟩,⟨(R u7 Z1126 7),(R Z4002 u114 114),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1866,Z2477⟩,⟨⟨(R Z602 u5 5),Z3644,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1317 u92 92) u122 122),Z4104,(R (R Z1317 u92 92) u122 122),(R (R Z1317 u92 92) u122 122)⟩,Z2023,(R Z2697 u114 114)⟩,⟨⟨Z772,Z3817,Z772,Z772⟩,Z1513,(R (R (R u43 Z2194 43) u44 44) u59 59),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2903,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z826 65),Z3861,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u91 Z1573 91),Z2283⟩,⟨⟨(R u7 Z295 7),Z3323,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z999 u92 92),Z3946,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u43 Z1748 43),(R u43 Z2393 43)⟩,⟨⟨Z468,Z3512,Z468,Z468⟩,⟨(R u96 Z1191 96),(R Z4025 u114 114),(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u6 Z1914 6),(R u121 Z2525 121)⟩,⟨⟨(R u6 Z647 6),Z3710,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1400 u27 27) u32 32),Z4134,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,Z2064,(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3052,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z3884,Z866,Z866⟩,(R u96 (R Z1635 u92 92) 96),Z2320⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3373,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z3968,Z1041,Z1041⟩,Z1799,(R Z2431 u107 107)⟩,⟨⟨Z530,Z3569,Z530,Z530⟩,⟨(R Z1237 u27 27),Z4044,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u7 Z1962 7),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 Z691 7),Z3746,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1455,(R Z4150 u114 114),Z1455,Z1455⟩,Z2117,(R u54 Z2777 54)⟩⟩,⟨⟨⟨Z162,Z3231,Z162,Z162⟩,⟨(R Z919 u27 27),Z3908,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u65 Z1670 65),Z2339⟩,⟨⟨(R u1 Z386 1),Z3417,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),Z3984,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1839,Z2464⟩,⟨⟨Z566,Z3611,Z566,Z566⟩,⟨Z1277,Z4078,Z1277,Z1277⟩,(R u71 Z1999 71),Z2679⟩,⟨⟨(R u71 Z727 71),Z3782,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1487,Z4166,Z1487,Z1487⟩,Z2165,Z2829⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3296,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z954,Z3930,Z954,Z954⟩,Z1704,Z2362⟩,⟨⟨Z433,Z3469,Z433,Z433⟩,⟨(R u71 Z1139 71),Z4006,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1876 u5 5),Z2483⟩,⟨⟨Z612,Z3653,Z612,Z612⟩,⟨(R (R Z1321 u92 92) u122 122),Z4108,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,Z2034,(R u54 Z2704 54)⟩,⟨⟨(R u96 Z781 96),Z3824,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1534,Z2261,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2908 u118 118),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z834 65),Z3866,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u91 Z1579 91),(R Z2300 u61 61)⟩,⟨⟨(R u71 Z301 71),Z3328,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z3952,Z1004,Z1004⟩,(R u43 Z1754 43),Z2398⟩,⟨⟨Z474,Z3519,Z474,Z474⟩,⟨(R u96 Z1198 96),Z4029,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u54 (R u6 Z1921 6) 54),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z653 6),Z3716,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1431,(R Z4138 u126 126),Z1431,Z1431⟩,(R u57 Z2074 57),(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z3896,Z873,Z873⟩,(R u96 (R Z1639 u92 92) 96),(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3380,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3972,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1812,Z2435⟩,⟨⟨Z538,Z3585,Z538,Z538⟩,⟨(R u121 Z1252 121),Z4049,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1971 7),Z2621⟩,⟨⟨(R u7 Z700 7),Z3759,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1462,Z4154,Z1462,Z1462⟩,Z2135,Z2811⟩⟩,⟨⟨⟨Z188,(R (R Z3236 u59 59) u64 64),Z188,Z188⟩,⟨(R u91 Z926 91),Z3916,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1679 65),Z2343⟩,⟨⟨(R u65 Z402 65),Z3427,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1100 70),Z3992,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1847,Z2468⟩,⟨⟨(R Z577 u92 92),Z3623,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨Z1290,(R Z4083 u114 114),Z1290,Z1290⟩,(R u71 Z2004 71),Z2683⟩,⟨⟨Z739,Z3787,Z739,Z739⟩,Z1499,(R Z2169 u122 122),Z2835⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u96 Z3300 96),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z972,Z3934,Z972,Z972⟩,Z1715,(R Z2380 u126 126)⟩,⟨⟨Z442,Z3473,Z442,Z442⟩,⟨(R u71 Z1148 71),Z4010,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1883,Z2487⟩,⟨⟨Z619,Z3660,Z619,Z619⟩,⟨(R (R u91 Z1369 91) u92 92),Z4112,(R (R u91 Z1369 91) u92 92),(R (R u91 Z1369 91) u92 92)⟩,Z2040,Z2712⟩,⟨⟨(R u1 Z795 1),Z3829,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1559 u27 27) u32 32),Z2265,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2926 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z3875,Z845,Z845⟩,(R u96 Z1621 96),Z2304⟩,⟨⟨(R u71 Z309 71),Z3337,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z3958,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1773,Z2411⟩,⟨⟨Z501,Z3545,Z501,Z501⟩,⟨(R u96 Z1207 96),Z4034,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u70 Z1935 70),Z2551⟩,⟨⟨(R u70 Z668 70),Z3722,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1440,Z4142,Z1440,Z1440⟩,(R u57 Z2081 57),(R u54 Z2765 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z894 u114 114),Z3900,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u1 Z1649 1),Z2330⟩,⟨⟨(R u1 Z370 1),Z3386,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),(R Z3976 u126 126),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1824 u44 44) u52 52),Z2450⟩,⟨⟨(R Z550 u44 44),Z3593,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1260 121),Z4055,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1977 7),Z2632⟩,⟨⟨(R u7 Z706 7),Z3763,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1471,Z4158,Z1471,Z1471⟩,(R Z2142 u58 58),Z2815⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3247,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z933 91),Z3922,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1685 65),Z2351⟩,⟨⟨(R u65 Z409 65),Z3436,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1118 7),Z3998,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1851,Z2473⟩,⟨⟨Z590,Z3633,Z590,Z590⟩,⟨(R Z1294 u58 58),Z4087,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2016,Z2693⟩,⟨⟨(R Z763 u32 32),Z3810,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1508 96),(R u43 Z2188 43),Z2839⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u96 Z3310 96),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z976 u52 52),Z3938,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1721,Z2384⟩,⟨⟨Z451,Z3491,Z451,Z451⟩,⟨(R u71 Z1155 71),Z4014,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1890,(R u57 Z2496 57)⟩,⟨⟨(R Z628 u69 69),Z3666,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R (R u91 Z1373 91) u92 92) u123 123),Z4117,(R (R (R u91 Z1373 91) u92 92) u123 123),(R (R (R u91 Z1373 91) u92 92) u123 123)⟩,Z2048,Z2742⟩,⟨⟨(R u1 Z804 1),Z3837,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1564 96),Z2269,(R u54 Z2863 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2892,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z814,Z3858,Z814,Z814⟩,(R u96 Z1570 96),(R Z2274 u107 107)⟩,⟨⟨(R u7 Z292 7),Z3320,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z990,Z3943,Z990,Z990⟩,(R Z1744 u114 114),(R u43 Z2389 43)⟩,⟨⟨Z460,Z3508,Z460,Z460⟩,⟨Z1176,Z4021,Z1176,Z1176⟩,Z1905,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z641 6),Z3696,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1395,Z4122,Z1395,Z1395⟩,Z2060,(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,Z3881,Z858,Z858⟩,(R u96 Z1629 96),Z2313⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3353,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,(R Z3965 u114 114),Z1035,Z1035⟩,(R Z1796 u107 107),Z2424⟩,⟨⟨Z527,Z3564,Z527,Z527⟩,⟨(R u57 Z1226 57),(R Z4041 u114 114),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1949 70),Z2607⟩,⟨⟨(R u70 Z679 70),Z3739,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1452 u61 61),(R Z4147 u114 114),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u121 Z2107 121),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u54 Z3178 54),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3905,Z902,Z902⟩,(R u1 Z1658 1),Z2335⟩,⟨⟨(R u1 Z382 1),Z3412,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3981,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1832,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z557,Z3608,Z557,Z557⟩,⟨Z1272,Z4060,Z1272,Z1272⟩,(R u71 Z1993 71),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z721 71),Z3776,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1480 u125 125),(R Z4163 u126 126),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2158,Z2821⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3262 u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z3927,Z947,Z947⟩,Z1696,Z2357⟩,⟨⟨Z424,Z3445,Z424,Z424⟩,⟨(R u7 Z1127 7),Z4003,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1869,Z2479⟩,⟨⟨(R Z604 u5 5),Z3645,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1318 u92 92) u122 122),Z4105,(R (R Z1318 u92 92) u122 122),(R (R Z1318 u92 92) u122 122)⟩,Z2025,(R Z2699 u114 114)⟩,⟨⟨(R u96 Z775 96),Z3818,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1518 96),(R (R (R u43 Z2195 43) u44 44) u59 59),Z2845⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z828 65),Z3862,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1575,Z2289⟩,⟨⟨(R u7 Z296 7),Z3324,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1001 u92 92),Z3947,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1749,(R u43 Z2394 43)⟩,⟨⟨Z469,Z3514,Z469,Z469⟩,⟨Z1193,Z4026,Z1193,Z1193⟩,(R u54 (R u6 Z1915 6) 54),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z648 6),Z3712,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1428,Z4135,Z1428,Z1428⟩,(R u57 (R u43 Z2067 43) 57),(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z3885,Z868,Z868⟩,(R u96 (R Z1636 u92 92) 96),(R Z2323 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3375,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,Z3969,Z1043,Z1043⟩,Z1800,Z2432⟩,⟨⟨Z532,Z3570,Z532,Z532⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4045,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u7 Z1965 7),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 Z694 7),Z3749,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1457,(R (R Z4151 u114 114) u126 126),Z1457,Z1457⟩,Z2122,Z2806⟩⟩,⟨⟨⟨Z163,(R (R (R Z3232 u59 59) u61 61) u64 64),Z163,Z163⟩,⟨(R Z922 u27 27),Z3911,(R Z922 u27 27),(R Z922 u27 27)⟩,(R u65 Z1673 65),Z2340⟩,⟨⟨Z391,Z3422,Z391,Z391⟩,⟨(R u70 Z1091 70),Z3987,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1841,Z2465⟩,⟨⟨(R Z574 u92 92),Z3613,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨Z1281,Z4079,Z1281,Z1281⟩,(R u71 Z2000 71),Z2680⟩,⟨⟨(R u71 Z729 71),Z3783,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1488,(R Z4167 u126 126),Z1488,Z1488⟩,(R Z2166 u122 122),Z2830⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u96 Z3297 96),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z959,Z3931,Z959,Z959⟩,Z1705,Z2366⟩,⟨⟨Z434,Z3470,Z434,Z434⟩,⟨(R u71 Z1142 71),Z4007,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1879,Z2484⟩,⟨⟨Z613,Z3654,Z613,Z613⟩,⟨(R u91 Z1359 91),Z4109,(R u91 Z1359 91),(R u91 Z1359 91)⟩,Z2035,(R u54 Z2706 54)⟩,⟨⟨(R u96 Z784 96),Z3825,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1549,Z2262,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2909 u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z835 65),Z3868,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1615 96),(R Z2301 u61 61)⟩,⟨⟨(R u71 Z302 71),Z3331,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1006,Z3955,Z1006,Z1006⟩,(R u43 Z1760 43),(R u43 Z2399 43)⟩,⟨⟨(R u43 Z478 43),Z3521,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u96 Z1200 96),(R Z4030 u126 126),(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1923 6),(R Z2537 u114 114)⟩,⟨⟨(R u70 Z661 70),Z3718,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1434,Z4139,Z1434,Z1434⟩,(R u57 (R u43 Z2076 43) 57),(R u54 Z2761 54)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z88,Z88⟩,⟨Z876,Z3897,Z876,Z876⟩,Z1640,(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3382,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z3973,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1820 u44 44) u52 52),Z2437⟩,⟨⟨Z539,Z3586,Z539,Z539⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4051,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1973 7),Z2624⟩,⟨⟨(R u7 Z701 7),Z3760,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1465,Z4155,Z1465,Z1465⟩,(R (R Z2138 u44 44) u58 58),Z2812⟩⟩,⟨⟨⟨Z189,(R (R Z3237 u59 59) u61 61),Z189,Z189⟩,⟨Z928,Z3917,Z928,Z928⟩,(R u65 Z1681 65),Z2345⟩,⟨⟨(R u65 Z403 65),Z3432,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1105 u118 118),Z3993,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1848,Z2470⟩,⟨⟨(R Z578 u92 92),Z3627,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨(R Z1291 u58 58),Z4084,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2005,Z2690⟩,⟨⟨Z746,Z3789,Z746,Z746⟩,Z1500,(R u43 Z2181 43),Z2836⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3307,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z973 u52 52),(R Z3935 u126 126),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1716,(R Z2381 u126 126)⟩,⟨⟨Z443,Z3477,Z443,Z443⟩,⟨(R u71 Z1150 71),(R Z4011 u126 126),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1884,Z2488⟩,⟨⟨Z622,Z3661,Z622,Z622⟩,⟨(R (R (R u91 Z1370 91) u92 92) u123 123),Z4114,(R (R (R u91 Z1370 91) u92 92) u123 123),(R (R (R u91 Z1370 91) u92 92) u123 123)⟩,Z2042,Z2713⟩,⟨⟨(R u1 Z798 1),Z3830,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 (R u91 Z1561 91) 96),Z2266,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2927 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z3876,Z847,Z847⟩,(R u96 Z1622 96),Z2306⟩,⟨⟨(R u71 Z310 71),Z3339,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z3961,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1775,Z2412⟩,⟨⟨(R u91 Z503 91),Z3546,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1212,Z4036,Z1212,Z1212⟩,(R u70 Z1938 70),(R u54 Z2560 54)⟩,⟨⟨(R u70 Z670 70),Z3724,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1442,Z4143,Z1442,Z1442⟩,(R u57 Z2083 57),(R u54 Z2766 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z895 u114 114),Z3901,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u1 Z1650 1),Z2331⟩,⟨⟨(R u1 Z373 1),Z3388,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3977,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z551 u44 44),Z3595,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1261 121),(R Z4056 u114 114),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1978 7),(R Z2641 u123 123)⟩,⟨⟨Z709,Z3767,Z709,Z709⟩,⟨(R Z1476 u125 125),Z4159,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R Z2143 u44 44) u58 58),Z2817⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3257,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z935 91),Z3923,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1687,Z2353⟩,⟨⟨(R u65 Z411 65),Z3437,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1120 7),Z3999,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1852,Z2474⟩,⟨⟨Z596,Z3635,Z596,Z596⟩,⟨(R Z1295 u58 58),(R Z4088 u126 126),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2017,(R Z2694 u114 114)⟩,⟨⟨(R u96 Z768 96),Z3811,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1509 96),(R (R (R u43 Z2191 43) u44 44) u59 59),Z2840⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3311 u126 126),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z977 u52 52),Z3939,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1724,Z2385⟩,⟨⟨Z453,Z3495,Z453,Z453⟩,⟨(R u71 Z1156 71),Z4015,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1892,(R u57 Z2497 57)⟩,⟨⟨(R Z630 u69 69),Z3670,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4118,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,Z2049,Z2745⟩,⟨⟨(R u1 Z806 1),Z3839,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 (R u91 Z1565 91) 96),(R Z2270 u107 107),(R u54 Z2875 54)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459143 ok2459143)
