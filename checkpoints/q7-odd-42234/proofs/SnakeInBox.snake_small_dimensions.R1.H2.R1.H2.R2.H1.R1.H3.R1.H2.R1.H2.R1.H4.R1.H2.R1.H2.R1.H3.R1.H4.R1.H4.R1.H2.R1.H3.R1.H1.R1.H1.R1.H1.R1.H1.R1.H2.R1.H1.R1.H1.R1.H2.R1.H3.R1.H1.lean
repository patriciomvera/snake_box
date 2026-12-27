import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1711436585126035516) (lf 155653) (lf 155653)) (node (lf 3557138469) (lf 2031749) (lf 3557138469) (lf 3557138469)) (lf 9298010295745849426076) (lf 123709890978005)) (node (node (lf 647215) (lf 3227913) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 102264782405656) (lf 102816082649251) (lf 102816082649251)) (lf 14295802051) (lf 141302345490593)) (node (node (lf 10268893331) (lf 3211577) (lf 10268893331) (lf 10268893331)) (node (lf 132503030833321) (lf 16107913328) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 61030211084331)) (node (node (lf 14832345243) (lf 3441003) (lf 14832345243) (lf 14832345243)) (lf 12416524441) (lf 121510599237781) (lf 132507192090831))) (node (node (node (lf 873787397950718084) (lf 1720444884026638398) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 14362001415) (lf 96218610196643) (lf 96218610196643)) (lf 12819325087) (lf 8265136760400524181660)) (node (node (lf 663569) (lf 3277077) (lf 663569) (lf 663569)) (node (lf 7315365933) (lf 123156577386536) (lf 7315365933) (lf 7315365933)) (lf 118211393151171) (lf 6913024035)) (node (node (lf 10330428900450345598996) (lf 3342661) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1466515) (lf 16644915306) (lf 1466515) (lf 1466515)) (lf 5302214727) (lf 1071985919098699946)) (node (node (lf 6375596055) (lf 3449251) (lf 6375596055) (lf 6375596055)) (lf 33539064487979) (lf 12617996332616565440534) (lf 8855513644349823500462))) (node (node (node (lf 1368199) (lf 141304358969569) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 17046683655) (lf 26940786647049) (lf 26940786647049)) (lf 17248526521) (lf 140202833862871)) (node (node (lf 12013723795) (lf 3178785) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 138550545711156) (lf 4228259887) (lf 4228259887)) (lf 15638143185) (lf 195720318058532)) (node (node (lf 7969822186296669536392) (lf 3375445) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973740181) (lf 8781650092566125297862) (lf 8389501005)) (node (node (lf 10625473221738958618640) (lf 3539327) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911211163) (lf 14564384921) (lf 132507192074417))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (node (lf 8560118005452542083208) (lf 15033171985) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570617411) (lf 9371950412022486253726)) (node (node (lf 117110136283283) (lf 3522857) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 128657088397396) (lf 16040452263) (lf 16040452263)) (lf 129207314784459) (lf 1071984270166999206)) (node (node (lf 120409073868947) (lf 3490145) (lf 120409073868947) (lf 120409073868947)) (lf 104465954128038) (lf 5839167571) (lf 69826572574827)) (node (node (lf 11208532131) (lf 12483338298) (lf 11208532131) (lf 11208532131)) (lf 12685107381) (lf 122610245001371) (lf 1851570)))) (node (node (node (node (lf 286739) (lf 139104127525053) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 17046741118) (lf 99517413499043) (lf 99517413499043)) (lf 1432179320012783646) (lf 121510733455565)) (node (node (lf 1695889) (lf 3260685) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 123155503644696) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 8302034753247350751392)) (node (node (lf 14429659287) (lf 3440955) (lf 14429659287) (lf 14429659287)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (lf 14027432133) (lf 13355938164705535475754)) (node (node (lf 12684861589) (lf 3375473) (lf 12684861589) (lf 12684861589)) (lf 12416622745) (lf 990910679573102740) (lf 132507192058031))) (node (node (node (lf 303109) (lf 141304358756543) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 15033171975) (lf 127005338443943) (lf 127005338443943)) (lf 17114325167) (lf 53332690001999)) (node (node (lf 1712273) (lf 3277079) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 16644374568) (lf 12684992683) (lf 12684992683)) (lf 8486466157489704943750) (lf 15504007363)) (node (node (lf 88520954929301) (lf 3342663) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286643) (lf 138554572243056) (lf 33538930286643) (lf 33538930286643)) (lf 7449731143) (lf 62129722712141)) (node (node (lf 12819112095) (lf 3391869) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051498) (lf 122060287959190) (lf 1974385))) (node (node (node (lf 9740061023700435124228) (lf 17249067233) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10920688686960707141640) (lf 11274616849) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 855787295642878112) (lf 122610245099727)) (node (node (lf 29138736029715) (lf 3293473) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468971) (lf 14631256122) (lf 7449468971) (lf 7449468971)) (lf 1044949476048404616) (lf 1612349146651181094)) (node (node (lf 32437539397651) (lf 3490133) (lf 32437539397651) (lf 32437539397651)) (lf 103916265447573) (lf 12396644407632502292496) (lf 132507057873069)) (node (node (lf 15100813471) (lf 1106053) (lf 15100813471) (lf 15100813471)) (lf 855787295844155546) (lf 123709622493337) (lf 141303419314353))) (node (node (node (lf 1417349) (lf 3260675) (lf 1417349) (lf 1417349)) (node (lf 32438747504683) (lf 15704342545) (lf 32438747504683) (lf 32438747504683)) (lf 15235326147) (lf 53332689952801)) (node (node (lf 117110136348821) (lf 3309867) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695688745) (lf 139652204838996) (lf 62125695688745) (lf 62125695688745)) (lf 129207314768067) (lf 136905372803303)) (node (node (lf 2214830107) (lf 3424613) (lf 2214830107) (lf 2214830107)) (lf 104465551376534) (lf 5839151123) (lf 62129856897071)) (node (node (lf 12013854883) (lf 14362386518) (lf 12013854883) (lf 12013854883)) (lf 103916399665325) (lf 120960977551514) (lf 136904835801273)))) (node (node (node (node (lf 1335429) (lf 1153060608667254972) (lf 1335429) (lf 1335429)) (node (lf 810740302977712260) (lf 10201653272) (lf 810740302977712260) (lf 810740302977712260)) (lf 12819325087) (lf 139103053766813)) (node (node (lf 1433759) (lf 3211535) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 16644243480) (lf 3288703019) (lf 3288703019)) (lf 12027664488512300269574) (lf 9445746396616225063072)) (node (node (lf 14429708439) (lf 3162431) (lf 14429708439) (lf 14429708439)) (node (lf 3959840803) (lf 138553498501216) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 130307900137643)) (node (node (lf 2214846491) (lf 3482023) (lf 2214846491) (lf 2214846491)) (lf 136901614280857) (lf 990910679573102740) (lf 131407411994831))) (node (node (node (lf 1351813) (lf 140754602934462) (lf 1351813) (lf 1351813)) (node (lf 15503515811) (lf 15704342535) (lf 15503515811) (lf 15503515811)) (lf 12819341473) (lf 69825498701855)) (node (node (lf 5570207763) (lf 3473689) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 116560312827956) (lf 15906250925) (lf 15906250925)) (lf 15638077639) (lf 1053968771877191842)) (node (node (lf 119307817394327) (lf 3293515) (lf 119307817394327) (lf 119307817394327)) (node (lf 29140480991253) (lf 139654889193596) (lf 29140480991253) (lf 29140480991253)) (lf 14966989007) (lf 7315742765)) (node (node (lf 14966579355) (lf 3506557) (lf 14966579355) (lf 14966579355)) (lf 11584834533905444192282) (lf 123709622509781) (lf 1657386792662171728))) (node (node (node (lf 368657) (lf 17249050865) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 12482723857) (lf 97318121824421) (lf 97318121824421)) (lf 1153025970560958624) (lf 140202699612319)) (node (node (lf 46731190542357) (lf 3162407) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 131953878499386) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 131407277777123)) (node (node (lf 102815008792731) (lf 3424599) (lf 102815008792731) (lf 102815008792731)) (lf 828761849185206420) (lf 15101206735) (lf 139104396091565)) (node (node (lf 8264866511433774596240) (lf 1187973) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 33539064504365) (lf 16711950553) (lf 9445818464107209818288))) (node (node (node (lf 1679533) (lf 3416479) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 2031633) (lf 58827831861283) (lf 58827831861283)) (lf 1017924579749298371) (lf 1585320401457250336)) (node (node (lf 7822230220957885309060) (lf 3309873) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11216124826914660876304) (lf 128657222615126) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 5167996997) (lf 136904835915945)) (node (node (lf 4093911069) (lf 3359079) (lf 4093911069) (lf 4093911069)) (lf 171527639466008) (lf 51132995624981) (lf 61030076833839)) (node (node (lf 8338730055520019054755) (lf 15033475168) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021021) (lf 68725987057749) (lf 136904768684216)))) (node (node (node (node (lf 1597575) (lf 69826438225983) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 12080701492) (lf 56628003282983) (lf 56628003282983)) (lf 2089151) (lf 139103322218701)) (node (node (lf 1187857) (lf 3326223) (lf 1187857) (lf 1187857)) (node (lf 4094042157) (lf 102265856147496) (lf 4094042157) (lf 4094042157)) (lf 15503777987) (lf 811075)) (node (node (lf 18143619768329) (lf 3547567) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170915) (lf 16644882534) (lf 12148170915) (lf 12148170915)) (lf 5436465227) (lf 1071986469458690250)) (node (node (lf 2080595991) (lf 3473779) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 12617996332616565440534) (lf 140203773452495))) (node (node (node (lf 319495) (lf 141304359002353) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 2031623) (lf 26940786663461) (lf 26940786663461)) (lf 17248542897) (lf 123710025195727)) (node (node (lf 10134659219) (lf 3244315) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 126455917625396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15637995657) (lf 195720318304324)) (node (node (lf 119309428007061) (lf 3244369) (lf 119309428007061) (lf 119309428007061)) (lf 11363464596172608782356) (lf 16040714443) (lf 7584194637)) (node (node (lf 8191210140627843104918) (lf 3408255) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 15101272279) (lf 1657386792661942320))) (node (node (node (lf 368669) (lf 17249018081) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 14362001425) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 8265145767599913156766)) (node (node (lf 99516071190675) (lf 3375401) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 117661971955796) (lf 11745452199) (lf 11745452199)) (lf 120410416455883) (lf 131407277777063)) (node (node (lf 120409073885339) (lf 3318163) (lf 120409073885339) (lf 120409073885339)) (lf 12819308711) (lf 16174948557) (lf 1135037413930401964)) (node (node (lf 2886000675) (lf 11275378728) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 9150593986187843240088) (lf 811059))) (node (node (node (lf 647185) (lf 3547567) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 17046683665) (lf 129204361732267) (lf 129204361732267)) (lf 5704818755) (lf 141302345490653)) (node (node (lf 47830836371475) (lf 3473717) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702697) (lf 139652339056726) (lf 11879702697) (lf 11879702697)) (lf 7315529805) (lf 16175145129)) (node (node (lf 85837127663781805736280084) (lf 3506535) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711622837) (lf 1531270608053633044) (lf 69826438291503)) (node (node (lf 3557072931) (lf 15704563818) (lf 3557072931) (lf 3557072931)) (lf 16980091053) (lf 68725718556749) (lf 208915598770268))))) (node (node (node (node (node (lf 286725) (lf 1711436585126035516) (lf 286725) (lf 286725)) (node (lf 88253503491431971867082756) (lf 16912449541) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 123709890977997)) (node (node (lf 9961593105864873607174) (lf 3178765) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 116558433779736) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 141302345474265)) (node (node (lf 118207768879251) (lf 3227961) (lf 118207768879251) (lf 118207768879251)) (node (lf 16174686381) (lf 2031834) (lf 16174686381) (lf 16174686381)) (lf 13758980293) (lf 59930565173291)) (node (node (lf 10805813397) (lf 3457387) (lf 10805813397) (lf 10805813397)) (lf 16711622825) (lf 119311307415701) (lf 132507192090799))) (node (node (node (lf 1089541) (lf 1720444884026638398) (lf 1089541) (lf 1089541)) (node (lf 11342766243) (lf 14362402902) (lf 11342766243) (lf 11342766243)) (lf 17114325179) (lf 9298154428528259072156)) (node (node (lf 1187977) (lf 3162391) (lf 1187977) (lf 1187977)) (node (lf 90673421238059478307651620) (lf 126455112319016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127007486173379) (lf 7181459523)) (node (node (lf 10330428896601853558792) (lf 3162439) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550824099) (lf 138554169589866) (lf 12550824099) (lf 12550824099)) (lf 6375989323) (lf 1941613)) (node (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (lf 33539064487963) (lf 122610110881943) (lf 9372026984762365821102))) (node (node (node (lf 1630343) (lf 17249067257) (lf 1630343) (lf 1630343)) (node (lf 31338833158153) (lf 17046757502) (lf 31338833158153) (lf 31338833158153)) (lf 12685025441) (lf 123710025162911)) (node (node (lf 12013756563) (lf 3211553) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 139650057355316) (lf 7449485359) (lf 7449485359)) (lf 15638143113) (lf 1892455)) (node (node (lf 7969822190145161576584) (lf 3391829) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996995733) (lf 1712209) (lf 8389500973)) (node (node (lf 10625756950164884652048) (lf 57349) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 102816351084699) (lf 136903762043033) (lf 141303419347177))) (node (node (node (lf 1417361) (lf 3195139) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123400) (lf 15033573472) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644359235) (lf 1843297)) (node (node (lf 99516339658901) (lf 3162411) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 131955623329876) (lf 16040583343) (lf 16040583343)) (lf 120410416439491) (lf 1044962122311188646)) (node (node (lf 837756402579759250) (lf 3514795) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465954128022) (lf 5704933443) (lf 62129856929871)) (node (node (lf 11476967587) (lf 14227767301) (lf 11476967587) (lf 11476967587)) (lf 12685107373) (lf 122060556427466) (lf 141303956185305)))) (node (node (node (node (lf 548899) (lf 140754468831452) (lf 548899) (lf 548899)) (node (lf 99517413531813) (lf 1187847) (lf 99517413531813) (lf 99517413531813)) (lf 1432213954964602910) (lf 139103053766869)) (node (node (lf 1302663) (lf 3293453) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 126454038577176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151012419) (lf 9445746397716005191840)) (node (node (lf 10671546515) (lf 3506491) (lf 10671546515) (lf 10671546515)) (node (lf 3959857203) (lf 128657893703776) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 13355929156955920744490)) (node (node (lf 14832345237) (lf 3408241) (lf 14832345237) (lf 14832345237)) (lf 16711622837) (lf 120960776315028) (lf 140203907735759))) (node (node (node (lf 565253) (lf 140203773386943) (lf 565253) (lf 565253)) (node (lf 15503532199) (lf 15033491552) (lf 15503532199) (lf 15503532199)) (lf 17114325151) (lf 69825498701911)) (node (node (lf 1204243) (lf 3375385) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 138549740404776) (lf 15906218155) (lf 15906218155)) (lf 14564253893) (lf 15504007331)) (node (node (lf 84122774184073) (lf 3162443) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638579237) (lf 139654083887216) (lf 31339638579237) (lf 31339638579237)) (lf 7449862223) (lf 62129722712109)) (node (node (lf 14966595743) (lf 3416479) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051482) (lf 118761685827734) (lf 62129856946257))) (node (node (node (lf 11342651529) (lf 141304224751857) (lf 11342651529) (lf 11342651529)) (node (lf 10920724715757726105608) (lf 11275477032) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1153025970829459632) (lf 140202699612375)) (node (node (lf 46730922074131) (lf 3424547) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 123157785346106) (lf 4228243495) (lf 4228243495)) (lf 1044953874094915720) (lf 1612345298024710182)) (node (node (lf 10404224882845128286226) (lf 3539285) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996881045) (lf 12396716465226540220432) (lf 139104127639757)) (node (node (lf 10805813401) (lf 139269) (lf 10805813401) (lf 10805813401)) (lf 846779546229620890) (lf 16711885013) (lf 9445818464107210014928))) (node (node (node (lf 1679493) (lf 3285391) (lf 1679493) (lf 1679493)) (node (lf 32438613270563) (lf 15704662122) (lf 32438613270563) (lf 32438613270563)) (lf 13624729795) (lf 1585320401457348688)) (node (node (lf 6641530511650192507012) (lf 3457325) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695672361) (lf 14631485526) (lf 62125695672361) (lf 62125695672361)) (lf 981897982156300482) (lf 16175145191)) (node (node (lf 1946378261) (lf 3457381) (lf 1946378261) (lf 1946378261)) (lf 1515577) (lf 12470386349580669698066) (lf 69826572574799)) (node (node (lf 15235080355) (lf 1785861) (lf 15235080355) (lf 15235080355)) (lf 103916399665309) (lf 122060489179290) (lf 140754200363224)))) (node (node (node (node (lf 1597573) (lf 139104060407996) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 11274616839) (lf 810742502000967812) (lf 810742502000967812)) (lf 17114325179) (lf 123709890928845)) (node (node (lf 1695903) (lf 3244303) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 138548666662936) (lf 3020251173) (lf 3020251173)) (lf 12027736546106338197510) (lf 1859683)) (node (node (lf 7895918115861830975622) (lf 3277119) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959840787) (lf 139653010145376) (lf 3959840787) (lf 3959840787)) (lf 15906611405) (lf 131407411962059)) (node (node (lf 2214846487) (lf 3359091) (lf 2214846487) (lf 2214846487)) (lf 12416524441) (lf 1761367) (lf 131407411994799))) (node (node (node (lf 1613957) (lf 1153061708313116862) (lf 1613957) (lf 1613957)) (node (lf 15503581351) (lf 15704580202) (lf 15503581351) (lf 15503581351)) (lf 17248542909) (lf 69825364418639)) (node (node (lf 1812127763) (lf 3490073) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 117659824472116) (lf 12684992677) (lf 12684992677)) (lf 14027382921) (lf 7315677253)) (node (node (lf 101715094462601) (lf 3342667) (lf 101715094462601) (lf 101715094462601)) (lf 33538930286629) (lf 16040730831) (lf 68726792478797)) (node (node (lf 12819095703) (lf 3539325) (lf 12819095703) (lf 12819095703)) (lf 105016045559987) (lf 14564384981) (lf 1657386792662171696))) (node (node (node (lf 630801) (lf 17249050849) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 12483436602) (lf 128104447402149) (lf 128104447402149)) (lf 1153024871049330848) (lf 140202699579599)) (node (node (lf 46732801155093) (lf 3211559) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 16644522042) (lf 11879702695) (lf 11879702695)) (lf 58829040083011) (lf 128108608643271)) (node (node (lf 120407194837147) (lf 3473751) (lf 120407194837147) (lf 120407194837147)) (lf 846776247694688404) (lf 16174948559) (lf 1135039063399416012)) (node (node (lf 1335331) (lf 10200743941) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 15101272217) (lf 9445818464106941382832))) (node (node (node (lf 918828892453732484) (lf 3449251) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 2031761) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 1585320401323032608)) (node (node (lf 1237015) (lf 3375413) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 131955757547606) (lf 97318524526761) (lf 97318524526761)) (lf 6241755211) (lf 15638257833)) (node (node (lf 4093878293) (lf 3408231) (lf 4093878293) (lf 4093878293)) (lf 1515701) (lf 46734814781461) (lf 69826438324303)) (node (node (lf 1351717) (lf 15435874309) (lf 1351717) (lf 1351717)) (lf 12685058221) (lf 53332555767837) (lf 1153058409375531192)))) (node (node (node (node (lf 1335443) (lf 210015244632158) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 12483354682) (lf 56628003266595) (lf 56628003266595)) (lf 17114325167) (lf 139103322218653)) (node (node (lf 139273) (lf 3178773) (lf 139273) (lf 139273)) (node (lf 7315267629) (lf 116559507521576) (lf 7315267629) (lf 7315267629)) (lf 14430101703) (lf 811043)) (node (node (lf 31338296188951) (lf 3178821) (lf 31338296188951) (lf 31338296188951)) (node (lf 12148170899) (lf 138553901154406) (lf 12148170899) (lf 12148170899)) (lf 5436465223) (lf 1071986469458690218)) (node (node (lf 4228112411) (lf 3506547) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 1540282755446358038) (lf 140203773452463))) (node (node (node (lf 581639) (lf 141304359002337) (lf 581639) (lf 581639)) (node (lf 31339370061863) (lf 2031751) (lf 31339370061863) (lf 31339370061863)) (lf 17248542881) (lf 140202833862875)) (node (node (lf 10403094675) (lf 3277083) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 128654940913716) (lf 1433647) (lf 1433647)) (lf 15638077637) (lf 195720318304292)) (node (node (lf 6789122479188201341064) (lf 3342673) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363446580124630417428) (lf 14966972615) (lf 7584194605)) (node (node (lf 1318945) (lf 3441023) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 136904298930391) (lf 1657386792527724592))) (node (node (node (lf 630813) (lf 17248952545) (lf 630813) (lf 630813)) (node (lf 128105521225897) (lf 14362484822) (lf 128105521225897) (lf 128105521225897)) (lf 5570601027) (lf 9371954918371161194654)) (node (node (lf 117108257235091) (lf 3408169) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 14631469140) (lf 12819226795) (lf 12819226795)) (lf 129206509478091) (lf 131407143526567)) (node (node (lf 102815008776339) (lf 3375457) (lf 102815008776339) (lf 102815008776339)) (lf 12819308695) (lf 132506252353741) (lf 1135039063399170220)) (node (node (lf 3422904355) (lf 12080021509) (lf 3422904355) (lf 3422904355)) (lf 68723570810925) (lf 122610379350219) (lf 679987))) (node (node (node (lf 253959) (lf 3383707) (lf 253959) (lf 253959)) (node (lf 102815948431523) (lf 17046839422) (lf 102815948431523) (lf 102815948431523)) (lf 5704884293) (lf 123710025212065)) (node (node (lf 10256524826167014998022) (lf 3506485) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132503030849705) (lf 15034171488) (lf 132503030849705) (lf 132503030849705)) (lf 6241755205) (lf 16712016041)) (node (node (lf 10805813403) (lf 3539303) (lf 10805813403) (lf 10805813403)) (lf 1515689) (lf 12544200348022960848916) (lf 110620845065368920025317422)) (node (node (lf 29140078370853) (lf 16107044869) (lf 29140078370853) (lf 29140078370853)) (lf 16980091037) (lf 68725718556701) (lf 208915598770236))))) (node (node (node (node (node (lf 155655) (lf 141304224653533) (lf 155655) (lf 155655)) (node (lf 95119098552483) (lf 16912523388) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705583) (lf 139103322218715)) (node (node (lf 1302673) (lf 3195149) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 117657945423896) (lf 129205167055019) (lf 129205167055019)) (lf 14295867589) (lf 123709890896033)) (node (node (lf 10671562903) (lf 3359035) (lf 10671562903) (lf 10671562903)) (node (lf 16174686377) (lf 16913219708) (lf 16174686377) (lf 16174686377)) (lf 14832738507) (lf 61030076801067)) (node (node (lf 12684894365) (lf 3285391) (lf 12684894365) (lf 12684894365)) (lf 16711622809) (lf 121510330671253) (lf 140203907735783))) (node (node (node (lf 73733) (lf 141304358887647) (lf 73733) (lf 73733)) (node (lf 127004935774371) (lf 1785863) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866543) (lf 9298167940976408625308)) (node (node (lf 1319057) (lf 3211543) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 128654135607336) (lf 11879686315) (lf 11879686315)) (lf 127008023044291) (lf 7181459491)) (node (node (lf 10330428900450345598984) (lf 3211591) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12550824083) (lf 139653681234026) (lf 12550824083) (lf 12550824083)) (lf 7449731147) (lf 7584194667)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (lf 34638576115755) (lf 122609976533143) (lf 9372026984762097385646))) (node (node (node (lf 1122313) (lf 141304358904033) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 10200743953) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12416589985) (lf 140202833862863)) (node (node (lf 801725406134829203) (lf 3244321) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3154468903) (lf 116560715481146) (lf 3154468903) (lf 3154468903)) (lf 1044953874766020804) (lf 61029808365639)) (node (node (lf 7969822190145161560200) (lf 3424597) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 99517816152213) (lf 62128917192783) (lf 139104396091627)) (node (node (lf 10805829789) (lf 1105925) (lf 10805829789) (lf 10805829789)) (lf 855787295844221098) (lf 15101272277) (lf 132507057856689))) (node (node (node (lf 1679505) (lf 3219847) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034107016) (lf 15435874321) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 53332690051153)) (node (node (lf 117108525703317) (lf 3195179) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 16644735060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509461699) (lf 1071984270166769830)) (node (node (lf 981871590655615122) (lf 3375461) (lf 981871590655615122) (lf 981871590655615122)) (lf 101167016493206) (lf 5704933395) (lf 62129856929839)) (node (node (lf 15235063971) (lf 14228168788) (lf 15235063971) (lf 15235063971)) (lf 12685107357) (lf 122060556427418) (lf 141303956185273)))) (node (node (node (node (lf 9518817198302440767492) (lf 140754468831420) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 1187975) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1564859) (lf 121510733455517)) (node (node (lf 1433735) (lf 3326221) (lf 1433735) (lf 1433735)) (node (lf 1053944579064422562) (lf 128653061865496) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687883331) (lf 9445746397716005126304)) (node (node (lf 118208171532435) (lf 3522875) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187619) (lf 131956428636256) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 13355938164155175485482)) (node (node (lf 14832607389) (lf 3441009) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 118761551593620) (lf 140203907735727))) (node (node (node (lf 1122437) (lf 140754603065566) (lf 1122437) (lf 1122437)) (node (lf 11745419427) (lf 15435874311) (lf 11745419427) (lf 11745419427)) (lf 12819341497) (lf 53332690001951)) (node (node (lf 1543675923) (lf 3408153) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 139649252048936) (lf 11879686309) (lf 11879686309)) (lf 15637995717) (lf 15772442819)) (node (node (lf 101715094462613) (lf 3195211) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638579221) (lf 16913465468) (lf 31339638579221) (lf 31339638579221)) (lf 14027448523) (lf 8389501035)) (node (node (lf 10671579287) (lf 3441021) (lf 10671579287) (lf 10671579287)) (lf 11584834534455803985946) (lf 999917878962077846) (lf 62129856946225))) (node (node (node (lf 6198790635083801870468) (lf 141304224751841) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724719606218145800) (lf 12080021521) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1153025970829459616) (lf 122610245099679)) (node (node (lf 46732801122323) (lf 3457315) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 126456320278586) (lf 7449468967) (lf 7449468967)) (lf 1044953874766020744) (lf 1612349146650951718)) (node (node (lf 1270031589472165906) (lf 3359063) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 846777897163571364) (lf 14027448525) (lf 139104127639725)) (node (node (lf 15100813469) (lf 1187845) (lf 15100813469) (lf 15100813469)) (lf 855786745484361882) (lf 14564368537) (lf 9445818464107210014896))) (node (node (node (lf 1417373) (lf 3326211) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 16107044881) (lf 58827831877675) (lf 58827831877675)) (lf 15235342531) (lf 1585320401457348640)) (node (node (lf 7822122132367603810436) (lf 3178801) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11215841098488869093392) (lf 123159664394326) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1053955576194228418) (lf 132506789404841)) (node (node (lf 6241361947) (lf 3506533) (lf 6241361947) (lf 6241361947)) (lf 31339638497305) (lf 1744981) (lf 69826572574767)) (node (node (lf 12013887651) (lf 1785989) (lf 12013887651) (lf 12013887651)) (lf 139100906021045) (lf 1810525) (lf 140754200363192)))) (node (node (node (node (lf 1204359) (lf 1153060608667254972) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 11275395112) (lf 1368103) (lf 1368103)) (lf 1564847) (lf 139103322218709)) (node (node (lf 1695919) (lf 3260687) (lf 1695919) (lf 1695919)) (node (lf 7315234859) (lf 139648178307096) (lf 7315234859) (lf 7315234859)) (lf 13893165251) (lf 843875)) (node (node (lf 1253401) (lf 3309887) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 128658296356966) (lf 1482931) (lf 1482931)) (lf 8707854109071898132676) (lf 131407411765419)) (node (node (lf 4228128799) (lf 3391859) (lf 4228128799) (lf 4228128799)) (lf 16711622825) (lf 52232641470535) (lf 140203773485263))) (node (node (node (lf 73735) (lf 140203706269886) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 16107044871) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819308721) (lf 69825364418591)) (node (node (lf 3422740499) (lf 3162395) (lf 3422740499) (lf 3422740499)) (node (lf 15906218149) (lf 14631206964) (lf 15906218149) (lf 15906218149)) (lf 15638143175) (lf 6644342821)) (node (node (lf 119309428007063) (lf 3178833) (lf 119309428007063) (lf 119309428007063)) (lf 31339638464533) (lf 13893198023) (lf 68726792478765)) (node (node (lf 14966579351) (lf 3359103) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 136903762043093) (lf 13577312605488510795824))) (node (node (node (lf 237573) (lf 141303956250849) (lf 237573) (lf 237573)) (node (lf 128104984289447) (lf 14227767313) (lf 128104984289447) (lf 128104984289447)) (lf 1597507) (lf 140202699579551)) (node (node (lf 46732801187861) (lf 3227943) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 138550948364346) (lf 12819243183) (lf 12819243183)) (lf 1486230763086635074) (lf 128108608643239)) (node (node (lf 102814874558611) (lf 3490135) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 132506252353743) (lf 1135039063399415980)) (node (node (lf 2617548835) (lf 10201636888) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 136904298930329) (lf 9445818463007429755056))) (node (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (node (lf 10994736874783114616866) (lf 16912449553) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412128323) (lf 123710025212121)) (node (node (lf 47830433718291) (lf 3391797) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702701) (lf 16644751446) (lf 11879702701) (lf 11879702701)) (lf 5436448837) (lf 16712081641)) (node (node (lf 6241361941) (lf 3424615) (lf 6241361941) (lf 6241361941)) (lf 12416622761) (lf 1531274456545771588) (lf 69826438324271)) (node (node (lf 29139809902627) (lf 15436128358) (lf 29139809902627) (lf 29139809902627)) (lf 12685058205) (lf 68725987057741) (lf 1153058409375531192)))) (node (node (node (node (lf 1597587) (lf 210015244632126) (lf 1597587) (lf 1597587)) (node (lf 10846892702916925472774) (lf 14227767303) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 17114325151) (lf 139103053717709)) (node (node (lf 270353) (lf 3195157) (lf 270353) (lf 270353)) (node (lf 4094009381) (lf 117659019165736) (lf 4094009381) (lf 4094009381)) (lf 15503843527) (lf 7181492323)) (node (node (lf 31338296188949) (lf 3195205) (lf 31338296188949) (lf 31338296188949)) (node (lf 1532083) (lf 139653412798566) (lf 1532083) (lf 1532083)) (lf 6376005711) (lf 1071986469458493610)) (node (node (lf 6375596059) (lf 3539315) (lf 6375596059) (lf 6375596059)) (lf 34638710399027) (lf 1540278906820018198) (lf 9372026984762366017742))) (node (node (node (lf 1122439) (lf 17249067261) (lf 1122439) (lf 1122439)) (node (lf 31338833174537) (lf 16912449543) (lf 31338833174537) (lf 31338833174537)) (lf 12685090993) (lf 123710025195679)) (node (node (lf 12013707411) (lf 3440925) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 131953475846196) (lf 3288719403) (lf 3288719403)) (lf 15638143173) (lf 195719646969892)) (node (node (lf 7969714099905612644488) (lf 3162451) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464594523139899412) (lf 16040714439) (lf 68727060930637)) (node (node (lf 53328528793625) (lf 3473791) (lf 53328528793625) (lf 53328528793625)) (lf 105015911276715) (lf 123709622509721) (lf 132507192107241))) (node (node (node (lf 630829) (lf 9482770506747171700960) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 1785873) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 9371954918371161129118)) (node (node (lf 99516339626131) (lf 3424553) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 123159530176596) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 120407194820755) (lf 3408225) (lf 120407194820755) (lf 120407194820755)) (lf 12819259543) (lf 16175079633) (lf 1957999)) (node (node (lf 6644129827) (lf 12080685108) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 122610379350171) (lf 203416228479026))) (node (node (node (lf 385055) (lf 3178761) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 92369177608216) (lf 129204227498147) (lf 129204227498147)) (lf 11953868503918561476612) (lf 141302345490641)) (node (node (lf 10256777031044682629126) (lf 3522869) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16174686383) (lf 15436824678) (lf 16174686383) (lf 16174686383)) (lf 7315497029) (lf 1117024664621465768)) (node (node (lf 10537361557) (lf 3359083) (lf 10537361557) (lf 10537361557)) (lf 1515673) (lf 1531274456545656852) (lf 132507192090855)) (node (node (lf 3020234789) (lf 16107217008) (lf 3020234789) (lf 3020234789)) (lf 139100905971885) (lf 12839366271999003951132) (lf 208915598639164))))) (node (node (node (node (node (lf 548871) (lf 141304224522429) (lf 548871) (lf 548871)) (node (lf 99517145063587) (lf 17046683653) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705567) (lf 123709890977949)) (node (node (lf 1433745) (lf 3244301) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 14630977560) (lf 129205167022243) (lf 129205167022243)) (lf 954875284410613892) (lf 9445746397716005191888)) (node (node (lf 118208171548823) (lf 3391803) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855234388183685070992) (lf 17047437438) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906480331) (lf 13355938164705535475786)) (node (node (lf 14832378013) (lf 3309935) (lf 14832378013) (lf 14832378013)) (lf 12416622761) (lf 120960776315076) (lf 132507192058063))) (node (node (node (lf 172037) (lf 141304358887615) (lf 172037) (lf 172037)) (node (lf 11745435815) (lf 1785991) (lf 11745435815) (lf 11745435815)) (lf 140200551866527) (lf 1826911)) (node (node (lf 1450129) (lf 3227927) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 131952670539816) (lf 11611234469) (lf 11611234469)) (lf 127008023109831) (lf 15772475619)) (node (node (lf 10330428900450345582600) (lf 3227975) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1482805) (lf 16644964464) (lf 1482805) (lf 1482805)) (lf 6375989319) (lf 68727060930667)) (node (node (lf 10805829783) (lf 3375485) (lf 10805829783) (lf 10805829783)) (lf 34638576050203) (lf 122060287959238) (lf 9372022478413690945710))) (node (node (node (lf 9739988966106397196292) (lf 17249067249) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10920724719606218145828) (lf 10201735192) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 17248428193) (lf 140202833862815)) (node (node (lf 1220629) (lf 3277089) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 117660227125306) (lf 4228243499) (lf 4228243499)) (lf 972891882010476680) (lf 1612349146651181126)) (node (node (lf 1269787) (lf 3473749) (lf 1269787) (lf 1269787)) (lf 103916265447589) (lf 62128917192781) (lf 132507057873101)) (node (node (lf 10805829785) (lf 1089543) (lf 10805829785) (lf 10805829785)) (lf 855787295844221082) (lf 136904298930389) (lf 141303419314385))) (node (node (node (lf 1286277) (lf 3227907) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 15436226662) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 53332690051105)) (node (node (lf 117110136316053) (lf 3260715) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 138552693194836) (lf 1450033) (lf 1450033)) (lf 129207314800843) (lf 1071983720075411622)) (node (node (lf 1286173) (lf 3391845) (lf 1286173) (lf 1286173)) (lf 104465954029718) (lf 5839151171) (lf 69826572574823)) (node (node (lf 11476983971) (lf 14362001413) (lf 11476983971) (lf 11476983971)) (lf 16980091067) (lf 999920078253801626) (lf 141303956054201)))) (node (node (node (node (lf 1204357) (lf 140754468700348) (lf 1204357) (lf 1204357)) (node (lf 774711505958748292) (lf 10200743943) (lf 774711505958748292) (lf 774711505958748292)) (lf 12819325103) (lf 139103053766861)) (node (node (lf 1695879) (lf 3162383) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 131951596797976) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 9445746397715736690848)) (node (node (lf 14429642899) (lf 3277117) (lf 14429642899) (lf 14429642899)) (node (lf 3557187603) (lf 16644833376) (lf 3557187603) (lf 3557187603)) (lf 14832738501) (lf 131407546245323)) (node (node (lf 1302559) (lf 3457393) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 120960574849172) (lf 140203773485287))) (node (node (node (lf 1220741) (lf 140754603065534) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 15436144742) (lf 127005338427555) (lf 127005338427555)) (lf 12819341489) (lf 69825498701903)) (node (node (lf 1812111379) (lf 3424537) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 102266661453876) (lf 12685025453) (lf 12685025453)) (lf 14564335815) (lf 15772442787)) (node (node (lf 119307280507029) (lf 3244363) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661834789) (lf 17047683198) (lf 33538661834789) (lf 33538661834789)) (lf 14027448519) (lf 7315742797)) (node (node (lf 12819095707) (lf 3473789) (lf 12819095707) (lf 12819095707)) (lf 11584825526706189451290) (lf 122060220711062) (lf 62129856716849))) (node (node (node (lf 237585) (lf 17249050873) (lf 237585) (lf 237585)) (node (lf 10920724719606218129416) (lf 12080783412) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1153025970829394080) (lf 140202699612367)) (node (node (lf 29139004497941) (lf 3227941) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 128655343566906) (lf 7449600047) (lf 7449600047)) (lf 1044953874766004360) (lf 13208364209366475784230)) (node (node (lf 87421711769747) (lf 3408215) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163571348) (lf 132505178595533) (lf 139104396091597)) (node (node (lf 15100813465) (lf 1089553) (lf 15100813465) (lf 15100813465)) (lf 1548349) (lf 136903762026649) (lf 8892402629997261095088))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 16107315312) (lf 58827831894059) (lf 58827831894059)) (lf 15235375299) (lf 12986944728738600452128)) (node (node (lf 7822230220957683957892) (lf 3211569) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124826914795126800) (lf 126458199326806) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1679437) (lf 16712016103)) (node (node (lf 2214830101) (lf 3539301) (lf 2214830101) (lf 2214830101)) (lf 171527639564312) (lf 51132995625029) (lf 69826438324327)) (node (node (lf 15235113123) (lf 15033171973) (lf 15235113123) (lf 15235113123)) (lf 139100906021037) (lf 53332555767885) (lf 140754200232120)))) (node (node (node (node (lf 1335431) (lf 2089087) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 12080021511) (lf 56627600613411) (lf 56627600613411)) (lf 1564831) (lf 123709890928797)) (node (node (lf 927837191354318982) (lf 3293455) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 98967321215016) (lf 3288703013) (lf 3288703013)) (lf 14430036163) (lf 876643)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550840499) (lf 131956831289446) (lf 12550840499) (lf 12550840499)) (lf 1695823) (lf 129207851638955)) (node (node (lf 6375612447) (lf 3424627) (lf 6375612447) (lf 6375612447)) (lf 16711622809) (lf 1540282755446358086) (lf 140203773485231))) (node (node (node (lf 188423) (lf 141304359002361) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 16107233392) (lf 1384489) (lf 1384489)) (lf 17248542905) (lf 123710025195735)) (node (node (lf 5570224147) (lf 3195163) (lf 5570224147) (lf 5570224147)) (node (lf 15906349229) (lf 123157382692916) (lf 15906349229) (lf 15906349229)) (lf 14564253833) (lf 7315431461)) (node (node (lf 119307817394325) (lf 3211601) (lf 119307817394325) (lf 119307817394325)) (lf 11363464596172608782372) (lf 14966972619) (lf 8389533805)) (node (node (lf 14966841503) (lf 3383707) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 119311441764505) (lf 13577312605488510795824))) (node (node (node (lf 368645) (lf 17249018097) (lf 368645) (lf 368645)) (node (lf 101716168335497) (lf 14228267092) (lf 101716168335497) (lf 101716168335497)) (lf 4765294659) (lf 9371954918371161194702)) (node (node (lf 83418980732527781374738436) (lf 3309863) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 139650460008506) (lf 16040468655) (lf 16040468655)) (lf 113813212455107) (lf 131407277777095)) (node (node (lf 120407060603027) (lf 3277149) (lf 120407060603027) (lf 120407060603027)) (lf 12416606359) (lf 15101206733) (lf 1080994218401956012)) (node (node (lf 2885984291) (lf 11274616837) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 16711884953) (lf 811091))) (node (node (node (lf 385041) (lf 3514795) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 16912621692) (lf 102816082665643) (lf 102816082665643)) (lf 5167947843) (lf 123710025212113)) (node (node (lf 47830836387863) (lf 3424565) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849709) (lf 138552827412566) (lf 132503030849709) (lf 132503030849709)) (lf 6241787981) (lf 136905372803241)) (node (node (lf 6241624093) (lf 3457383) (lf 6241624093) (lf 6241624093)) (lf 12416622745) (lf 1531274456545771540) (lf 69826438291535)) (node (node (lf 2751766563) (lf 15704342533) (lf 2751766563) (lf 2751766563)) (lf 16980091061) (lf 68725987057693) (lf 2072701)))) (node (node (node (node (lf 1597603) (lf 210015244501054) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 14228185172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12819325103) (lf 139103053717661)) (node (node (lf 401425) (lf 3227925) (lf 401425) (lf 401425)) (node (lf 7315234853) (lf 14631108648) (lf 7315234853) (lf 7315234853)) (lf 15503909063) (lf 6913024067)) (node (node (lf 10330320810210796666888) (lf 3227973) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1466531) (lf 131957099724906) (lf 1466531) (lf 1466531)) (lf 7449747535) (lf 1062978719843958954)) (node (node (lf 4228112407) (lf 3252619) (lf 4228112407) (lf 4228112407)) (lf 34638710399003) (lf 1540282755446259734) (lf 9372026984762366017710))) (node (node (node (lf 1237127) (lf 141304358969585) (lf 1237127) (lf 1237127)) (node (lf 31339370061861) (lf 16912539772) (lf 31339370061861) (lf 31339370061861)) (lf 12685090977) (lf 123710025162959)) (node (node (lf 10403111059) (lf 3522845) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 16644472884) (lf 3288719399) (lf 3288719399)) (lf 15637979273) (lf 1603340847549022244)) (node (node (lf 7969822190145161576596) (lf 3227987) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464596172608667668) (lf 16040845519) (lf 68727060930605)) (node (node (lf 53328528777241) (lf 3506559) (lf 53328528777241) (lf 53328528777241)) (lf 105015911276699) (lf 16711885015) (lf 141303419363561))) (node (node (node (lf 9887797121271134814212) (lf 3162371) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 1786001) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 9371954918370892693662)) (node (node (lf 117108525670547) (lf 3457321) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 126458065109076) (lf 12819226791) (lf 12819226791)) (lf 129206375243971) (lf 1071984270166999238)) (node (node (lf 120409073901723) (lf 3440993) (lf 120409073901723) (lf 120409073901723)) (lf 12819161239) (lf 8855446076609906966672) (lf 62129856929895)) (node (node (lf 87650737709102135901454371) (lf 12482723845) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11658617006051033448476) (lf 121510733373595) (lf 1859763))) (node (node (node (lf 647199) (lf 3211529) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 98966247473176) (lf 129205167038635) (lf 129205167038635)) (lf 13758931139) (lf 123710025113761)) (node (node (lf 87421443301523) (lf 3178809) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879686313) (lf 15705260138) (lf 11879686313) (lf 11879686313)) (lf 7315628109) (lf 1925227)) (node (node (lf 12684861595) (lf 3391851) (lf 12684861595) (lf 12684861595)) (lf 2039993) (lf 121510599237829) (lf 140203907735787)) (node (node (lf 3557105701) (lf 2031621) (lf 3557105701) (lf 3557105701)) (lf 139100905971869) (lf 12839492372788570325020) (lf 1711436585126035516))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23825f5c767103626d443d88d906fe2fac3f88215185d31363bb881a91bb268446e4bf397f225925ecc8df0ff9000600089fe939700ac0148bf487471d3c626439f88323062000c001028e03cc1d18403186e276c1bf8c3d06c6277c1848bf313960e7c6368c5e939700a4013884f14060f5419e89cb11bf2d0447b43a397b2000407983a311be281c4218c6c98b317c462c8c3a98ef2d044a248df81e600045ec83a311be31b263ac76718e71a543634c6f8d2a1b2a636c36b022a23d44ed836d17ae275a47ac315178630dc62984150fda1bec47a86ef13e523d64e280230d8608d400d81e1069a0d441fa85cb01d9237e015802910b2213c42b89ef140627ec315881f136a21ec4b287370d8122c634a87670d910e8e0128027024e22c443a88df115621ec4da8c6d18de276c62f88ad10e223d4014837f187a277c1d1833a987b103461e4c7184561b82637cbc306f2085461787ec970f0c745c34c6d90b2210c4f78a0718d718ac40f4c6992ce236a633c7991059319624f86de98c708ac6074c6197f2256a62fc029004e0094093833f18bb31444564c5b85be025a62cc9490ffa21dc4d84b7396e626d262bc4890d8d315628f881a985f00a401286fb185d314e1c587ee98a326ac47a4c4f8c6e16a24b3c9ab12cd31363a880729167258c45949cd8c8220c245ac9a3116922de37d8bfc8387207c295881c8007269445b4001833203cc08d800317b206ec00089ef0386100c20c840d140e277c31589ff06fe2734501881f136a21ec46c88f3128225946218c4b98761fbc624c5cb13c5310e20689df10ae27ec0148025177a276c5e18c2f005208ac4f98c3f8e6e2eda4e6c029004e27344ed830b06762f7662188f2939b0dfc42787ed00460fdc18a8bc3069a114c0f08253055a083a0e1c1470052009c01289ff06fe30dc1b1836713b60c2418e831f17e6277c0e18a0307aa0cec47a88f710e221cc46d89ad139611443f682e704aa30fa4e5c8570ff61ff44fd85ed0e4e27ac4fb84e90bd1070e4e689c5109e113422887ed07f20b4c12a83070dd208d2000c0551396000433181c317ba2302623c5970a52206a622c76b1035310e43d89b5103d310631c84e70bcd30fe12289d6987b0c741b14c3b8056009c61cc5610af130de18a837906c530d643a88de9867192427385ea98630f9c5c24c2f8496275a616c6f118570e543f64c298be215f2613c61d101530964d589a8984721643f54c218b6a1fc260fc37f138a008c18a8bc318320b7c11a801b03c20d341a883f5086603b42da87ee983b189c40f4c1b87161fb260cc31506e60d8a60bc8d90495052e32685ae8007046c0cc80f30296275c10a89ff07062f0c1b2836713b60c2418e840313be000c1ea8a03109e2f5e37d87ec800701540148027000600044e1833f11e621ec48283a9058a2f5c10e4c158c02179247ec87911f9304e43d89b5103930461fc8072981f0c541ba8364981b21dc4a44c0b909e1fba604c6bd180f15e4602c96b1322251a601c33b129230064b188fa97ff26ac4a14bfd871e1fc25fdcb7d11f12fe64db89b497ef192c2d74bf58d2a1af25f9c9c500462fb6190831f004123564cf88d497d3213c5f2c37f0fd9052e10a811b033203cc02a89cb0052009400089c313fe2fb412788d911b621ec43889b511ea2f944ef814b063a2fa445b83690a2e219420184231122281c04182cd10392f965e18be513b52fb610a8055139600044e182bf17da2f525f8c3a917df21ec4824bed8a2e2faa5f4c31d17d20da25f5c9cd138a0dfc1b38417082a025a5f4c9cd138a108420f809697cf20f44054bd98332015400089c317b12f961858be38052009c19d4be186fe1fba5efc49f17912f560418bd511212f7643088b502992f6e24785970a561b1a5ecc0fd17aa22925ebc8d317ab219445b814c97a725444d089ba97a30e2c5e7c8570fd92f3624f86e29797224c493c99f124d2f262d985aa978f1e143e94bc587ee114a5e1c31506f20d925e0c6e9177f21543f548e7930a239a5dec30b07aa0cda5ddc9b712e12ee62878072976f1a5435d4bb5908217543f74b938a0a2e4a5d9c5b50b512ec615e8272975f24ac4d1891a973f14f45cf4bad8f3614f404b4bab850e1c825d4c6970e4a1c225d3c2250de21b8a5d2c77d0e412e8e34b872d0e0d2e864d3897d936e25f25cfc2e3012d2e7641f882c97371aac0104b998a0e0aac0394b97884620d25cac5070bd12e4e283880a97230ee42f24b8f907a20c25c6c27707912e2e35587e0971326444bb4b47968e00325c3c423078d2e1618e83c697070edc3f04b8182c217925bfc4790d712df643a896a96f72dcc4a64b798d4e1f825bbc865019a2dd6431800c96e721ec4a04b5d801a08045ae4b718c1e01ca5b7c71b0e420adc283807296db22445b5c05f16d321944424b678ebe1b225b2c861019a217e42f800c96c71ab4274871e96c31ab4357802096bf00345aec05f10be268c4414b5b906e20b25acc31d07892d5e41b882e96ab108c1e24b538e9a1d2c0394b5189ce2d3e32785e2969b0c5c1f083c696971f7c59c4b49893e169a5a3c08310c626944484b459122020a5a1c7f9168321cc4d64b3f88d2119c38c4b3d8702050a59dc1090b552ce611586e2966f081c1a84b3581ce1632599c02f017605f40b1808500e5) (ReplayFast.packedGroup 6 0x34a624484c89a4f1a5c392876111ea1aea692c38306c9348e3968cc1109629da1a4c349148e175c5394ce190a21f421a4cce1069234745394d21871e1fb268fc5610aed3476535869710e217445318a770d7625a443989ad0ff217c42e58a569a37210c53d4d15837a19c21a4cd15107a04541a48d1500ca018c03089d1101a203c3ab858101e203b400d801d06361f8435886eb1071345668a8a5e9a3308c43734d1784621b8a68ac1150692345468b8089010a019403089d1101e1604076801d017613b42f5865f0b7e29ca68bca5f0c0a203a68ac84f14e5341634b86ba99c329ac396872514ee29bc4288ce099ff13b42f54ce186921c8c535872d101a29da1a4ca7319fe0f3c08a8a6b0152029c03089d11a0a0d24391872514de212c3ea8ce10dd2160407880ed0686344e00d801d1a231ac43f04349869234262e88a6286930f3c682811510e229ac34b83491a12343e4da887b1a1b259435d434986921fa40438a0d00c227442e586fb0dde03c40768343003602e411a8364869321c453586970d7625ac43a88f906921fb2685c76f0d8d0d261e780c706d60d2419f8a4e9a13212c41b8a6f14f6341e3b08cfa9a0b21c4535869714ee1cb46718d03935a21cc4b486ba99f718ac40d4cd186f2293a438ca7310e20e541c58a4b03fe293a438ca6b19a221c453989b919f61fb442c884314c629ec681885714dd340e3b0881b0c5633fe2df8a5a99f729ac0f9869719a221c44b98a7319f6292c0ff8a4f1372029c052806500c61f8c229845107ee29dc3ac8cff0dd229bc6818761083229ea681c4030832207453d4d01847e1eca67fca730fc63344438898b12e629ac05480a70112021c67f8a6f0fa210643d34cff94ce1cb452586970ebe1b2467ec2390f6533ee05380a304ba099410a86f70de229bc5b38a6696832d044b44ce586f2339267cc76f0d9133de1b9845290d7159c42f45ff80be222443589570bfd33d631385e299db298c674c5f10ff133466688a4b03fe33b46744cf38e4617b44094cf1862a0d4a677c723102533b61b98a4e99d3334452581ff149e26a40f98a6b19d229dc39687fb079e3392675c5630aca2d7a674ccd1149607fc52781f307ee3392673c0c7191d339618a834c8e5f1a5c397847b0d71330605480a70e461c946604ce38e5a1fea670c84b1015337e18487dc99bb202c53b4cdb8d2e336639286b890c726944314b75837e0482432c86508f22dd25b6cb6d010520e605480a700ca018c3c288390eb21f3a668c1f314e6029c05186fb19a132f605380a51979335e52b860b14bd335606783389873034c61c4cd3883220ba668c38304c92f1e10a86c8907302a40538839178d333e3258a5e999b189c2f248839106017a665c5bf0bae296c5238cc98ac2331e0698576980f301c35c4cc58b2e15e4430c48908e6132242fc86110bd330e31b8a5e96872d0c4a24cc18faa29ba65fc9b1181a15da65ec41908a132ee069833899731ae465bcb4312d132d65fd86ba9257268c4954c2788ce140c243474f90a232d4608874f184d32d6407880d0c3e0e8a659c6950d2e2c643be8b2099630cec19e836b079e114a657c37b0456098a608c3fb182132b611786e099570dec1b04ca98a2601cc30d8758994f16fc2e88aec994b143c2434ca3814a02a452d8a630b761a3a650cc9d0ea21d3c5b88073193f0fec4074c9d901620341fc8b718c222dc264dc419106132661c981cf0285325e2e9868e992b0fdc1a74c93893a1b7a648c5b70b55323e18a8350991b08543704c8b90ee25b2644c3850fdd321e1c887ee990b1fe4636cbf9134d31662e187f098ab2f4c2cb4c4b93422542624cb7b0b2d310e4db894c985308545e14c1797762592000c00113fd244e0418409112a26144894beb8a3a31524efc2f90891236601580271851226618b83e1069921be2d985a88237020c4378898800303cc5f580010236236463649c5880631aa482c3d5075523661b588d9120a276c42c884f187a27bc50189df07aa3164624490591b230dc2018859109e210c4f78a03140e18ac63589b510f6256c33685f1189123661b587f111b2276c1b689d710b2210c42b86f113de281c4fd89f30c561d9c4e588f597e6206a46cc36b0fe2271461b8bc3062a0b7c45b8433069a07843778234800303cc5f5800111b223d44ed837f187a277c1858029004e0cec47d88771292312a47acbeb01e6000446c837f022a23d246cc8d910b227ba46ccc170fce213c4218857187a280c50389fb13be18ac48289db18322f0c201821518d626d443d88d911e625946214c17909e210c42b837f1406281c4fd8c3d0c56277c48289db182e1fc2482c02906160f545de88f311ee21ec4398905136a26b41d583af10361fec20182670eba1d84391836313ee307e3ef871a982f210c503837f0052009460c8bc3062a100c2198215103e0d344da825310f6305c4eb4beb93ce03cc60f8bea990716fc1b587ee983f16fc1b587f1022a1bbc37d89d706da307c4ed4beb93ce16fc5f54c8191ee0eac439890897d72f844f385bf13ce03cc015802710b2213c42b89ef140627ec640885713f6210c5038bb30b5614ec313849f17d627ca640c9e30be215f44a28873135a31fe39b87f898fb0dfc3f84c7b86f21fc263cc3ed102530be0b083cc91c30fdc407487990f2)) (q (ReplayFast.packedGroup 6 0x297c3058a5710ea33fe3f6886106f2293c06985d7148d2e6e044806517361a9c67f4ca394b629cc2df8a7317c229cc4278ca2915f26844574d9d90861fba651ca73026a367433188591945367653b8a5b14e604d403080650bda18942da85a70b6a0dfc3f788571ab629ec69d8a6f0912299c6aac73718ea35543fc4d9b8b662d226ccc0a9014e1c8c3e8877d0e5a29aa0b8c1710cd9365e39687f899ff007405f8cfe9b2b211c4164d938f1e364620c88349b1f1cdc3d847178e2e0f326c6c7670ec2299c3538a6a9b1702140308d8897db27445068bec9b130c840b14d87862a1f826c2c393089135ce4d58d729b0702fc1e34d8183fe0cea6bfc5970d8e35f65c489529a8b02a40518a0d011213342678481095134c605480a7010e02246a28d310fa935ee05380a5080635626a1c0a9014e1d743e88d430e8a299c3b78a6a9af331d469a881e827b03cc09e8a469aef02a405387230e5a1f3c3be8a6a9aeb100c1b04d7393521fe26b8c9bd0f72263e4c8898e9adf0c6c3f04c019292300419c4d6d8f0a1e3c5378a6b10e235ae3928d04978b029c052838b1789224e44980829ad320f464d496192c625826b3c7270ff1359600e816119fd358e18e87e09ac311cc35c4d5f97421c226aec4e916c60f0c2f54135826a29cc6adc843014e029420c8d5986fe11426abc3d50ff91ffe211882e8cc3310c4ad41358ffe04d404480850cbe18043304b838152029c5c14d559776269a6a9c9b51aa326dc4c44d498f4a1c623ffc7ff14e5333e63687fc97071f543e987230eba2d863fc887b98da206a3ffcccf14f6352453b81350c4e17b40448085141a27442da837f0fde19e432e85db10ae29bc43d83150fc22e0c1e78433186e043c5b08a6b0e4e253463687fe970728344e8834f069a03840f98b611a4e29aa43dca77014e02945278b83136a21ec4d387fd079e0f54224840d14a52e0e05380a500c6018440d881f129a1d743b3840314d6299c22486a70e422e0c2004d4f8cda1ff46a6cc2512b9352e05280a302120e140a14d49826a0224042860b0c2a19726a3c31f0fc135063af869d0d8d1906063864092eb03841a9464188e61632311c1ff176d04d60328061026a188c320864b0c41188e311813512ea35045374d458152029c3e988050f9d350e05480a710961ba43e94d4194e6212c661c6f50b7e1faa4bac1351986019403086210bb625d45394d3f8ece206a4baca7b0f52189c05480a30112021c03289d10b7e34ec53387a50ece34fc53586951a82121c26384890d8e21ce4ba88731376206a6a0c08700c6007c35687210fc20c741444d3f8ece1a7440d89b5137621ec439898912ea34fc37d86c914961c9467e8d269a7f02a40518c57099934f639186b897972f2c0414d3b8152028c24f86ef0b7e133269cc5bf0fe134de069833a9987330c09a4d35937634ce4d089749a631d143d34d0982120df40a146758d4e1c62311c13500ca018431286370c4504d60448085026a19d432f413580ca018409a86250c76188a09ac085011219d432c85db1a6204d4539837f063e20dc3f687df141a274425a84bd08e20c8401041358fc2021404486750cb217746988135107a296c69880a7014a34cc53988750fd21144229882b0826202468446d1803600743584135907a1f845bc8b9b0692031409a86d119a532f64a789ab132904d641e8a5714b6019403188390eae20341fb8a4f1a6a176409a8cbc9a6b21843f680d3072e291a668c0d319a134ce05480a31a6611b423484c89a6702a40518089141a01944e884a9090e13225cdca0d13a21aa45cd46758cea34c65398089010a01940308be10cf2197c41b862490ef21dc4a48d1e9893312468f4d2f891202a405184c71a5b11cc695c1ff17e9348e24484c69a3b031c069834f149d3426405808700c6342414481ed03de1f82684c08900ca1c7438d85db08de13aa676c0a9014e1dfc3a287d099bf29ac34b887110ea337435d896510f6264c4b88cc50152029c051806513a220fc41c87d314ce1d7436384890b96132452b84870ac211a466f87e099bb1c946918a6e998b33146844cd7880603cc61b4cc594f629ac43a88710d2e02a4053862b1a4e29bc69186bb12ca21ec4da8cc50fa61d7467d4cc58152029c03280631096206c3ac875d0f9d21d64388a6b0d2e21d453b872d0d7625a443989ad0b9617446768a5690eb21c4535869710ea1aec39286f514dd21d637a887492d715842ba48758fc6018c03287571016335c2f6896b10ea251c4b2887b13261fa41a48a6b0d2e018c4e885610df6332c5278cdf06a2083c660c1e50fc121864388a6b0d2e019403185cb0ba2295c53188610fc61bd453787570e4a1aec4b58875128e347c2f685f119b921865358861198220dc53b872d1a39330643085cb14ae15842e88a6310e229ac34b80a9014e028c032806319821aec4b2896b10f621d44b889471a3e15e42f685f108e629dc264848910161d5c41c87d314ce1d7436348618ba2298c2e58a5714d629ec3158cc510c229bc4a6c761103521862e88a6314f618ac2e58a570ac221c453586970152028c6918d2b1282251c43d8875129a25ac2cb88610d7d34ae2e58a5714f61744531862b198a02a40538d1f0be229dc42587d30eba206a662c5610152028c4da89bb10f621cc4a089511989) (q (ReplayFast.packedGroup 6 0x37364278dcc9bf70e2c44c4bc5909e2f126a5c5c31a9532960198ca48953010c254455f8152157a075c02f01d503b601780ec81df00bc0774307814e0c1a026c03d00992ec61488bb083a302940e84b9f80862e7a089c03f022503c601780f0846b010411a44878066121a109c0310425083e018820e842300c4108420d806208326d4c0a51b51371e0178dc69707140c5c14c278066309a6fcc20704160a2a6fbc31d1a6137d602581429be7139c2f14df189ce1c7a6f7c4a70dcd37b629f85310fa537ae27386a70f221c626f4c4e70a8131866308670930726444c14ddd809605124bfc7110bd123de4d088f6912326ac4bf488582f6113239acddf0ee6020c44889a5110a377439a873300bd379e06481209bcb1d1c3a480729bc72d4c4064de184fe0f12447c88f0105377e2fb83dd0ff937763fd87f907ba0f6c2fa805e9bb718c440f4dd9819e0f7419c4dd782ea0ce2445c05f12b2222a6eac7270ff5374e0d584509ba330944a74dcf8b761fba6b6cd6d0f61218e431800c96d30bb402f8b6911dd307e60f83c4923f017c23e8887133e247a48ec9a5123937361f3880c9b971bec2eb87f29b931bec6dc4dc7817605f40774dc5809604ea6e1c1e903ce0f126a9cd530f65370602585d7028536fe0f9821504bd36f663687fa9b770f3c4d4c9ab13521fea6dcc5d70fe136de15383c49b6b1e3c41a4db38df616fc3f94db18ede206a6d7c287078936b618b83c49b070c946c14dab8c9620d26d4c1a502f607426d3c6f70fd9354639b87fa92e335444b84da58df634e26d1c6fb0fe1368634a86c89b3f13942384d998e6e2b8a6cac85b0aba1f4a6b9c6930fc135b63fd8c251315357610a8d5b81e60d9a3aac3cd078a05fc5b747538ea601c43aa49239346248a6a2c6bb0d821a6423e4d3184560d82697c23106d134a6037806d0ead348e305880f1a3b17942f182b702fe2e4c0394171935a257c2fb81710ff9345e3558d169a37187c30e80728c33186430d807299ff18a4338851b0b2d33b6220843306c1337e1a8834d031203b266ec417020a0d8a4cac9950fb9316e0208c5a99971e34212882e998b00bc019858c997b289c04b4c5d98ba0ce2651c5b50b152e960ff8ba50c45322e51d8096982f1954602c42b10612fee34a86971629223e4d1888e974b2fec19b4b8388ce13b2535c5cb160526d63638c170d7125de3ee8cbd0b2d254e01780330b1d25263c28d949287020c07d8895130a22a23f3c30b066d0d262ba813d980a1af2031c42306d101863f38a6f00c6299c34a83491946297c5d2860b14ae15843028a63026a021c4e8808900ca17b40308a4f027a29ec3d2862b0ece35fc6628cdd129a121c5358b3f100a314a09ec83718a5018634a8a570ac20294051808500c22744032894914f620dc4188b83136a3374363897312ee26ac4c8894312a615dc2ce80c701a604f24dac487184e007423485eb0fc20efc0b149498d2a158405480a30c561d9c6bf848919ba133423986fb0aea292c4a48c8b1a5d0d266ad834892a307cc5db49458e761aea1a4c5ed19462e9452f860514c6182c52b856114f618ac66587e319be26ec4da8349134226dc239894512a2256c2be85d70b3619b408b8a4699bf018c53387e714de1d9c52f8ba50c0a298c67d8ca29997018c53387e714de29ec3b38a5f174a18145318ca30c5617b43058a57178a206c52789bb134225146654cc58ac2029405189bb136a26844db894512a2256c2bb859b0cda0e2c063811701e604ec523484b822e347a3f3cba51946212c6628ced19be1f9a662cba51096018c37a8d308fcf29ac5d286f50fcd2e965d285cb198a29bc5d2806319fe328a681c83f0fd533fe2c98cd18dea3512662c06314ce04d466287671a362e0a662c5ed00c6299c53b8cc50d2a1cdc6688cdd08e632e2668c06314ce1a543638973135626a46684cdd8152028c6914cd18bda31fc53b4cc58b962e925f6c315069d2e9609a80a9014a0184032862510b217443474b9b9ab629ea43bc0d310ee26c25c1c75d0ece20b453d43c3863a0da21a4c0a9014626ec4d089511a52165a031ca5f00c61bbc1a486a7026a1f845f684e90bd6362c6ae880517c9018e1a486a714be04d43f08bed0d4e018c03284e90bd6362c1e18d5d174a1d6a43ac9a1128921c61e187e090c32d0c2ba48398f6235cc4c543498dde0d22403cc050d710d261a487eb10ae29ac1a487e71946297c2f6880714ae18044218a6314ee29bc3938a7b0c5632144a6480794d60d243f3806500c215b442c86248fcf328c52f80a9014618143058a6314ae1fac2b08837109629ec53787610c56206c4dd89a112a2165c24484cc8693328c52f813510721f7c5cd834910ea21c43058a5710c233fc52f860b14ae029405188070fce04ec68e8a4690e321d441c85ed14ee29ac66e88710d26340c3fc487590ea328a41ccca310ea20e44218cc4907320e45358135170629bc662882d14ee17b46b38b411ad925a64d08968998b33146514b838fda29dc6518a5f0152029c2f68d990fa61e1453d8b8314c618042ea8a57148e15843fc89ad1342251466885769707328c53b85ed0c562e0a41ccca310ea367c41c8cc49b3f328c52f860b14ae21d42b0860514c629ac043808914de367c41b8a7b0f4618ac3b086df1036122462a4d9f9946) (ReplayFast.packedGroup 6 0x3b2e3058ec98b96162a5eec2b7079e254c2da8ca30b0e1fbc06381890a220dac03983391af62f72763c77d0dbd270648689c09d8707fc761830b06763b160698eb315113b0e1b5836d0fde170c5444ebb83fe395a4f6cebb13d93b062f985ef16d53a661858e989d7f0cec75ec7d70ae61af275dcb031d730dfc2df87ee9d6f0db4601c0d31806331a75ac5630aca217a759c5c319113ac6084813e9d5f034c53e4ead8dd22f92755c5b517c13aa62da87ea9d4f29945168b6c9d4b259c62886bd0c820cea751c5b71d4304242d44e9f838219ca74ec219042e2d1a74dc10906c53a661e881fb066d3a5e49588829d2b25843354e93872e1fd2748c69d0ede3a3e48c8e8d9372206a4f6c657073627b4741ce8316053a2e203840516d93a265008a730c3e2c82743c81b129a1dbc742caf306fe3a045774e8386fe29ac3f74e818dd21fb273fc0f306c539f61b583389cf70f444434e798b9e322273bc89f110d39d60dd84509ce71bbc3f54e718076101440d852917972f2c2494e6f81420274338461f9cd2187c30e8e5b96a632f6608880c93db27b420184191cb5297e52f8cbc9cdb175c6444e5b9592396c5814e6b8616246272dcadb1c962bac2b08b0715f627ac5128a5d153e2ad440f81ff1372396c72b49ed960620c45648ab513da2b6a734c80b101e0fec5a94e67880a250a732c31f0469397634d86990d2a00ec68f80cd1cb9398e0e08e6190da231a72fc03b0a423976249800d801a24a24f6ce4b160e2bec54f8b0515d627b472dc36b06da2a1c72cc5d70fdd27b62b081ff14be27b452e8a2513d6395c46d894f12ba26e42cb859b103e206c0798407080a14a41bf811b06ce24ec10a824705ce114422581bb182219c427787af0a95395e1858bff18a2246419d87e70d321a6c06a80cd07a2217c4418e558bde394e23d85749ca3219c4974e4f81a63602726c8c10381392e5838afb0c562baa724c2790e39391e329865500313916298853b0999390e14387549c8327fc5878a3914e22c9c548866d0cd606fc0de8e3f8a8e15145b64e3d81d20fd41a74e3b8356074271cc22f0dcd38de6718b209c6b0a1c6f2871a9c67025429b8e318e4226941444e2f8dd61b7a716c043007e16aa715c53b095133e634e8cf89c4b38943968b249c531d7c3834e278362058a712ce191649388e35586a91c1d388604480850cbd387e5fd8e1d8e5a1ae270dc9911c331a5c35c4e178e6e1cb458f4e158a7e1e94709c0910cbd3846018802f06a1196e35783190fc1195e32d80930cad383e047808b0cbd38363df87c30e31382e35687e09c1306d40894e07890a131a702c481098d380e35486de9c030d3c1aa8319041d37fe0b185e89bfb280453980729b9f2aa45698a33157d28fe39b8a3e9a271ab43578020986328fc5644a11826a18245084a43821e0d8a51fc7fb07aa2ad251dc30705620a9438d4a0d80360c6c5064a378dc212d43734a3387aa1cdc50c8a2f91be1fea515c03f00820d9a513c5e91436288e0378162943f010c02086e694371c644d2875a841b078c1064a1983fe2ef250ac58d0b16143c508c5db0c1a26940394a0d81c227461a8834f0566083a4e4c5cb136f1bbc3f849ab89d211c24d2c71905561c82106c2a70419268e0fe8bb6934321046e7402193fa00824cec9e91339266e4f2899a933328144cc499793e2265a4caca011329264e5048992932327e44c8498593ba26124b1c9d512c525664fa895892ab27644aa493f93c224fa49ec9ed1279267e2068c30812f274404b491793a2245a01ec02d00790136016804c808f026c023404981360122023c035008d012601a8048812f272404b40198032025a00bc017012d005600a8096804328dc010499d944600824cdca1f0041266651f8020932f28ac0104995947600824c9ca43004126465198020930b28640104963942200824acca2f0041255650a8020927f286c010493d944e008248bca0d0041023604680208117022c010404380860082020c041004100f601e8020811f023c010403f807e008202fc91700bd003648b800c81072564041493192b224c2464c959119122264c2888890db26144364869930a21a244bc99f112d219e4cf88669207267c48148cf933e233a453c99f114d227e4cf889e9103267c440492d934a24b2472c9a511c922764d2889c8ad7268c2b5491193462442471c9a311c523464d188d09147268c45148cb9342232a44ac9a1112924664d58994920f26ac48348bf936e22fa0bcc91902f1243648c890c91d7258c4aa42a393220a8a0efc99103bd1f764ce87dc919b266c3ee48cb932e1f7245fc9930fb922f64cc87dc8ad724f42b54897927e15aa151c8eb0545077e46681de912b232c0ef4179917e05e2446c8bd02f1020e44b808291132254041405f911a017a443c88700bd21b6444805e801b21b4006486990d20032433c86700192eae3578baa936b1a544da40c38186344a650c851194133462e58cd09b970e646e54d2f863e34ba6e0c3991b8133761be8cdc975b010c5d642ef813e0bba178c09f05e1070604e81c081af009c06b42ed813e0bb2101c029040503f601b80fc81f700dc07d421d8072087210fc039043d124601d8490892700ec249447d805611f22a4c0a10a912e9e3558ba6808f0094023454b8142152a024c0250091)))) (q (q (ReplayFast.packedGroup 6 0x169c2d785770b8203cc3eb85630aca2a445ba81de90d329cc5008c9c83bf1ad416482cd03be21a26a1cd4315e935ee57a830b0676350e0698a479522204608485c10b510b0e16182cd048d0ec65388a3913fe0c2c2f685f30bde17940a3881111e62fbc1d583b107a20b245b648118bda29c451c89ff1d321f9c76083cf168a20443ba876d16421d1459349cf94e228e45398a0113fe0c2c4dd89b912d223dc75d8a47067521a643488671176224c0a689ce948f1f5c2b986bf0e4632724e7c2c907611ad64478b4511063b0423d857c88eb158c23a857481472fac335402386160e6c35a802306da3bbc0518a470c4e18ac6a58eeb194232744e78d1c948f1ad41b68d431cda291a6a1c30b0d6a028c1b681ff1a8636344b2896d18862fe44b0881f080e35ec2b085971cde22fc3628d8b88c639c26bdceef1dd632845a98d8b0ec23a1c7598a8e9a87203440583f91a85028e1b6836b1af6028c313862b1a9607fc6c6896517f220742018eeb1a3a395e4048b710562112a6a5ca471a96296a051c36d1af60dac40d89bb12d223dc6258e57101e0f3c0ff833d018e363405180a5148e04ec6a580f31dc6296a72bc81b137625a41b68d7b00c207fc6c6c7231dde1aec4e38b531df22fea6c5caf11d662a326bdc80d10160fe40308d4396e2271e73689d480471ad41cd8e5b03fe008c313862b1032271c6bd80611a8629bc6c685e51b161f826bdc30b073635ec40783cf0fce23cc5f78ef69af71c8c2f68e5713d23acc6bd89d49caf17b43918eef1942273c6bdc0d31d6e0cec3eb8cb4939f2d4c5b8860f0eba3b843b08af10c1e2dc45a98ecf1519271e40580611de9008e01180611af6203c40f83cf137623dc3f340238d6a3bf4391830b0046203c1e787e7174a23e45be89c71df639a24e3cbe50d761bbc5fd40238d6a3bf472b881f080617b44048eff0ac20dfc226844b03760ac43368b7112ba008c4e389cf1d753bfe40f840306fe2f9477887ee9caf1c8c777830b137626e44df896911ee25845f186bb0fae1a5c7378e57138e2d4c5184efd901a202c1e785ed00c21f9c47c88f311f630d46218bf912c2207c201837f0cda06ec22882e7048e08541b380f31dc63bd277bc3ab1de7051c2f24ee78b7e39ca770c069151e3b3c5794e5b8d6a3b8431386310c563bcc773881d080635ec77a87231dee23e45be86231cb63bee4fa8ef98dde2f9272dcef51a3a20245b882b11cb53bde18587e706760f3c069880f06fe112c1588eeb16e13bd6406880b07f22dc475c89e89dcf26ec47b87e7079e2034391880f00c225a4308830b1d323b345f189bd131e26e435d86971dea271c4e78ee69deb1c8c6508b53163e28c45348c829de707fc35a4ef19dde2024226844b05621f141838b71012227a42e181d09ddf184464f4eed81a63baa770c6b50616206c4dd89b912d223dc5f18e991dc201d403d81ff0fce0f3c40687231dcd3bae4f48eb313a93b9e35d87d71cad3b8635a881b137623dc77083cf1da53b8635a881b137623dc766830b17c6203c40685ed03fe3b8419d4ee58bae39ca770c0d30e4626fc4b089bb12d21b0423d8e6f1cc619b2641c7b30f620ba471f49038ac61a8c46546b5920618ac54e8c831dc21ad2767c5c30b52169c083810302c617ac29a846b09da38b45a98a4b8d5e09f438d46b59496276448186271a3a2dc43078c11101a0ac476789d91496240c3138d1d16e20a3c3078c11101a1d3455286970e4626ec4b488f70d763b3435a490392063b864ec8a4b19422a9c3b08ee492072764525830b103626e44838903080e3b8414783d116e20ea41368e6915493b8e2b0859a9207206c4de898f1372241c4dd88f713b2292c1858ee100b20a3c1e88b71101608043f3833d019a034c77183af029a22e448183709dc71c8c148826d0f662a943a28aa69dc3206c4dd88751dc20dac77185f301aa3b9c3f74ee98ac2232a773c5bf1a3e2a72771c9d914963b8c6508aa71a4e3b965998aa49dc71ad440d4ee1903626ec47b89d914963b3435a87e7079e203c406861116a60e8c5528d27154d3b3618583d301aa0ce235ac9bd131e26ec1858875142627644eb8a4b1492328455381f91db2220c4438eb511961a6434b86b510ce2a940668e690bda15ea032c9ed00ca3b345964edf803200540204edd867205ac1d54edb8006239413a83af015e0532766cb2f1d9a2b9276cc7390a8e1ec276bc1c10cdd3b3630589531d9a29cc7448d1d1942189c59381ff1a4d3b560ff86c09da707fc3f34ecd8c16203c40589530736292c710cd1d07f630445c985110bd23b342c7406593da01945738cbd86fe2f762e587ee80cb0e6c0328a7b1a462ba2032c06515362f743158ad91c4232f2768c2c917a938861b5836d0fde170c5414cbd94ae27945ee86271a3a2dc4308860f1c4226ec65e82b716a60e8c1588ae115c61d84767c81d0806396e1bf844a997b279452b8cbc9a3b203c68e880a9c4307fc4f28a5712d223dc3f383cf101a203c391861116a634145704bdd93ca295c0ff8ca115c6349c5708b339cd2183c3088e5a80cb0c2c1cd860b101e202c15b8d2300ca38846518bdd16663332765c53717053886305880f079e296c71085e51af6051c63589c193820eaa691c60b101e202c15b89531a463b2c0c48073172617a4766c0bb1c4d) (ReplayFast.packedGroup 6 0x17c46ab89ad134e26c443a88f717f225847678ef111ff284c4eb8a490616028c4478b4511fe0dc40698cc7067a07e465a4ef19426275c5248405080e0c2c3f38ecd067203345fc81f9040219a2767cecf06da17c46ab89b112c2269c5fc89ad11ee21d44b48405080e0c2c1ea88d9014639b45228a0f168a07fc19e80cd1cb23af44654ecf8be2355c4d88961134e2fe44d68c4b11ee21d4202840706160f545f187e71d9a3a6419c81f5019a034c767862b0ac2166c73780370cd13b3e6938eb31c43288452c86689a4f291450786689a032aa45878405080e100c3fb839b0be2355c4d689a7136234cc5fc896113da0dac1b68a3914e22a44366851f8cda206c33581bb0a3e1134228888f055e2304200816703811b3650084030c4e18ac40c8af502120d8c1b385af063e0c845158215091212943668b1893db17c46ab89b112c2269c5fc89ad11ee21d4202840706160f543f38ecd1d322f8c19c81f5019a28e4538866988ea028e31780a288eb223c23a8b4480470e6c4f68023158627745278ac10cd22ac4639c60b10163884407466995822adc54b8abf1a4e19a452789dd193a32845998723157a2aec3b0881d137626f44b4898f1a0231ca334c669103e26ec4de89691a66263c7674eeb9c7e19aa770c6a70dcd3b3e52789dd193a32845998c730e462af455d87610f6608e44588ef9157139d655d8761157919a652789dd0c4e18ac5598d1d16e20a3c3188a4d142e276c64e8ca116663acc3918abd157629fc3b0881d137626f44b488af131e31cc3d88c830f66090433480d1024d349e5268a17149e276c4ee8ab7152e100c203837f17ca32746508b330fde1c8c55e8abb0ec23b3c40d8d27137a26fc0fe898f12c2320c3d985f305ce39d43364ecf93ba293c64e8ab70c4e18ac7788d1c9d871bac6324e8781a2032c23ac88308ea218a73dc4d5125a2d12733c49f0b5d396e14a83ae90cb396445f86bd0622219272cc69b0d32218a72bc69b043d31ce52789dd193a2ccc3918d051575077e3158ee2804727b41cd80231622298c0ef8add1a462c3a0efcaa114c627c418581ff161e3274599872316161a5c35d896512de22fc47e85611d862bb2032cb0d0ec22c2a011c06500462aac59881df18e62a4a6c6cec1198e32d62b1856510c531ce069830b06da2cb4639833911e62fe465a4d0d816603f265ac37f17ca1fbc2df86ef0dea2bdc58d8b290c5634fa639c1ff06da034c185833b11f622cc4798bf911f230d41e78c7318d63ae457b4c7388060dfc225844d05ce06ec1238d5d02412f2e0f3828894f7101c73341df83be2cb41b58e5890fb189c362c5c31d41077e55581ff0d8a077c3f346c5965a23cc5fc8c4314ea28f41858eb315ee18ac2b08c6b0b2e206c45f8407080a118c29486c51795077e5558b2d079e280c53a8a3d1d662bdc315856103be207c75d89b883bf3acc57b8561072e280c53a8a3d0806112c22682e717c204c41b382151d76236c123402380ca27b41858023155a2cbc0ef836d152a3acc43e89cf8ac22be20efcaad165e077c57c8561061621f65568a7b14123bbc64e872316a607fc5928697117e34320efc30b14f628247778eb3193a2a543918b5303fe034c592833b0d2e32d2011c02303be2aa23d7c1091cad077e0ef836b00460db43d78a911b1a207c4dd887d15ea273c63948d79a8608c42d786491dbd21f640f89b9120e26ec625887514e228e45398a0113fe0c2c2b0859b1196165c34b869b0d322c8446b887d00fe066407c8e5d0756219c2f985ef1cf5235e04088d71cb921f64dd88cb0d321a545388a3914e621f45e58415082e145c6454c739a6604242e08e570b562c642448c729caf170424f85aa9b1b189c315881115e9350e11884a71dbd1ebe1858403080e10143d7887d1036273e5398a011dde328464e8b2716a61d84590487d937e25844dd8c4b13722a443d78a71147229cc500887d15ea15842cb89190d2e1a5434c8b211796146c33588d78bda39a243ecd3314e62804084881106c60d9c3268649063e085476f8ca104662c9c4588b188f5f29cc50086271a3a395c64e41df8046077c55443b18136027c12741df83be100c203840514e628040ff89cf1a86206c1d8876b19422c9a1d8c1ff139e350c40d8a71147227fc185888f01062d1446b8987076223e447988fb186a310c60688b312c21ebc2b08597117e39743bd8ec08f5f2fbc5388a39168a000c041898711ae223c460889313fe0c2c6c687af00b20f443bd85630aca0534433886984d60eba3bdc8bf0d2e1a6c34a821f0ef60bac12347af911e24d443e8b451d821ad4434866b00b6011c2a587af049d36365398a0101aa034c0e0866d0bda15c445f8e691af71a5c5904d4394e228e45398a0113fe0c2c313862f0c56223c0418af511ae0ec447c88f311f62df461a8bef181a22cc4088a9110d20a3c1e88b710bca051c1d7829104d60a543118b75843e091a434c0d31126229c5a28ec10d6a3adc0df856501fa04821d8ca7114e628044ff830b1d9a3a643f3833b11060f3c06984ef15220df4226844b039637f41588c9c83bf07fc4e7881f103a31ac313862f0c6229cc500830b076235ec4798bef03be0a3c1e88b711ded077e6bd88f916fa23ec60688b311e62fbc57a8a71147227fc18588690e46188c58c849f1a86)) (q (ReplayFast.packedGroup 6 0x102c6ab87fb0bea3c22126c6270c563a8c57a41199df2100c08c809d0136027c52a837f0fde39e42da8a4514b218ac737895f115e23740928d5d04990466786811889a71014203830b07aa18bc40c8893168a219c5b58edb09a61ccc35187068fe72f84381c5b50b9e2a12122c62f01462fac2fa8e630ce1048e3818274823324244af89ad1376355c2f6870111f223cc47d8b7d186a310c4598d27023200ec01b8035143a048c09280c70cce328c2cf8a20823300046ab85f507aa1fec6ef8de70231000601380250002048a08cc81b18860f543fd87231aae17d42f68ddf080a101c39a87f317d63134294876b0ce212bc202840707aa09140fd829b1d563a142cf8119049d091618588831116221c45a88d111e20bbc0ff8f1d1d0a167c2cb80f50232159c0a6824510ce07641d74f1d8b6a161c23982471cae1af2257cae106fe12ba3f9c405080e3c745a244af8eba31343b58adf15c61a9c37486df0f9612bc3f94de7880a101c185862f0c56199c4448b4518be22ec4548b6b052a0ebc0a68d0d1bcd349e6938ef3943a39e45074d27935a355c2fa85ed07aa1fec6ef8909080a101c779840b1a4e3c7473c89d29e3b355c2fa83d50ff6377c7844d2793c62a0c6938f1b9d662b62779c405080e0c2c1ea86270c5e18ac5a28ef313a63acc4f34f1795061b1456c4701935a355c2fa85ed07aa1fec6ef89bb12121014203830b17c61f9c74c83391e2e3c2c0fa8883018e28741d788e3194609d4510870119f53be66238ef89e3304240a04ef994e23c3477c4f1195ca035c54880b1015a16dc2cd8af49df30c2c77c8f11004e00940008be311f622cc0914f1194723c5c47c8c35137624241ea87fb1aae17d42f68ddf080a101c78c881b0e6a2c843a189bb10361d744848723080a101c1858b6b168a313458c86a70e36099c78883ae9e331014203830b07aa189c3178b451de72dac14a8ef3075d3c5e4dd89091aae17d46ef8405080e0c2c1ea87e71d323c2c0fa8b6b11160ebc5a288e90c5e09d439a881a9df33c5c77c8a909e2f28e44ff8d570bea0f543fd8ddf1a4d3c563f38e9903ea2d7a693c62b12121014203830b1a4e102c5b58e99052a23cc1d78c43029a3c4e2b480b30b353be657a89ff14723be2788cb6b10da234c4778b45117631343b5814d05de00240ff8b749e170c2c74c833910da02bc45d814c9df3101c2028ddf07aa1fec6ab85f51df2102c784c74316d5102e4dd895f1186102c5a24ef98c4e3a8c5724d279376257c45d88b511122304317840b97d6070433842698616008c1ea82691626281c5208a79155a17c46ab89ad134e26c443a8c4b17de2584693836d165e2a547598af90ac225ac68f8ca71196117406a840b07560ea40ee88671172053431681910cd9102e20581a311930654336440b9a3e03544b5845d194e1584185840b058e0ebc0a688b90d36219a205c40b122a23240418ec5838233fa693c5f11aae311e78689ac84d30c2c01183d5188e349c4f78a6115422c3c134807d1d8a0db45448eb315da158431a8f0b103d3b1618583d51d8a207c4dd89b911ee312c61289070672355c1d580d30ae20664544859b1d662bb2762c30b07aa067431a83ab15da242447b8ec5067109a65878aa114c629844f7830b07aa3c2415d8ef906d60db45448eb315da1584788881d137626e44658c25120e1a4c6ab87fb07560ea42fc85fb0e461c0c133826910da2c2c5b188bb0e36053438f80ab0a72265c18f8cdd002d3c463b68779161a3a045844ef994c227bc18583d51e1e3be440e4f0f86160f5416483a912123c3647b8a189e132c3c5508a6113de28a418583d51dfa0db45448eb315da15847848f0b937626e44658c25120e355c3fd83a90bf217ec38181dd052a222c47482749e1328a44f78a6107aa20740e188890106223c45d88e91e0a355c3fd85f90bf63c1e3a188829e0b0c2c4d689a711ee232c5f783ab07520774382827500b207ec0a68f03819a0cf277ec30b07aa38840e18ef9937626e447b8c25120e3b3474c8d57075617e477e88b51105388618583d51112223c45d8e211aae1fec2fc85fb11062fc674c829517e223ca710c30b135a269c47b8bef1dfa0eaa693c30b07aa17c46ab89a717de2fe41d583a9103a207c1648eff0be2355c4d38bf9103e18bc318881d07aa0c2c5f783a905920eac4d88961135a23dc43a88d9194e349c5248a1311122d1445d814d01aa0cf42bb81d71969349e43a8ca7103e18bc3188627103a0b2463588f70616349c1b68e21148a283c77c4f0181aa0cf2710cca71c421b1452c8ef991122d1445d8ef89c433acc5104d2790ea329c40f86310c4e20741648c6b11ee0c2c3f38ecd1d320ce40fa80d31a4e1b147104eff8c5e18c477d8aa89dfb0c2c7668339019a053277dc5f11aae26b447b887506160f5446c8a3914e22d140018ca71df3053477bc0d51d9f0cf42bb8d0183ea32d2653c565019a15da623c023080e10146808ecf1542311c1b68ca69deb2e2445e4ca79cda2a22623caa106160f546238a8901a60ce447988fb11fa30344d987fb194e158445f86b30af1329e1bf8a33161a329c778c6f50fe5311e5508a6113de28a41ea8a1911e623f46218bf91366355c3fd85f90bf61d0c441888f1d662bb42b08633188d31563198c5518993b3e202840707aa) (q (ReplayFast.packedGroup 6 0x1fe41e783d707b21c8c226844b03761d045b58b450c5e19b44ad8bf9103631343ae87730ed62ae455d8abd0dd21a9c78f4269968a1d045b54007800e09a45834669822e19b2134c007153e09a4003802306da3a0c57d8b03150e3b2473b8e4d0cd13a0e0038afb04d20db41b5800700463a0c7548ec99cf22a1a754c00716053a0e202840708060e6c3fb8b031c9a355c4d389b117f225845128a5d150e147c73bceb31c9539362f88ada84d3001c54f800715f6001c0118e8304d1311e73780a30cda2fc6447816f1c9909a618583d504d227ac5128a5d15b617c46ab89a717de2fe41d4881d103e070c16486311c4119a66ab8c6d103d09a656d830b07aa17c46ab89ad11ee2f8c3f38ecd1d320ce40fa80cd0be2355c4d88961134e2fe44d68875080a101c5128a5d0cd106664f68ada800f09a40038aad15d22fc41b68c47165d02ce0cc80b30299311e73c8a9497e309a40038aad0046311c5748aad165e0f546ab8bf111f22df457485cb0bda161c2398e731a562c725f8c5ed06160ce45eec0c71d9117f60cd8f0a800f09a400385fc97ab29844f78a2906160f544ab89ad134e23dc5f78bf906720eac40e881f038605ac0578f0f033a2f524abc30b07aa355c3fd84ff17e204640b6817507560ce447b8908916b39e454445fd95ba32f458741198bfa21b44ab400784d2008c08c8007153622d41b58bdd1551317e00b8954916b275c524830b07aa225c45a881f137626e447b8c25120e1f9c19c8d5707560ea414981d7015e17d4445886d11d222ec0a68ce318bb01f413a48b5912e284c524830b07aa18c431788b5135a269c47b8bef17f20ce41d583a9103a02bc76848b58c562a743138d570bda2aa42da8ea90b0e093625685a6800f0c2c1ea8e77000e0dac1b6824d103e26ec4dc89bf11ee312c483896107560ea4612830b07aa355c6ef87fb0bda17d414a88e71de62f842e787031cde274c45a48e793fe28e45388a91110e21b444f88bb11723c4c57a48b994e6280475188a50fe7193432484151915199e00b8994849b18ac3f98191849a2a42003ce7706160f5444b8705000e001644b830b07aa355c3fd85f517e2001440f89bb137226fc47b890712c22f8c3f383ab075207d47378b6b11160642002cd570cce18ac31385ed06160f5462f8005013629647518ca31766291406380f318ba0492002cd570cce18ac318862707aa1fec5f885f5112e0c2c78d886d000a00dc01a8a2111763a8c0a68a0f075604944578908912f0c2c1ea8edc83233c2c49b88e903211c1618583d51e5a001e4d689a7115e23dc5f78bf917c61f9c74c833907560ea4635881d103e07d405782c90c62053445c88bb113e229c47380d701fa09d438288cb112e001c795809d01360492796c30b07aa355c3fd85f517e229c4796881f137626e44df88f7120e25845f187e707560ea45b5888303ea3c2c49b88e3032301f403f819104ea1c9c2a586709e5b355c1ea86270c56199c7968c5f98be279c75189d29e5b28e478d4e7786160f544f18a55143a2b9473b836d15063acc56c862b18d626ec4dc88f7189630944838d571bbe1fec1d585f50e8622d6441886d110e22d44508f139e26035c0a6833d033207d42cf859b08c2219a76ecddf135a269c47b8bef1db939de50e8a5513c60c2c73b8dd91e56207c78689ba9bb3377c46f8dd89e5718bc318830b07aa3c6c4d689a711ee2fbc5fc833907560ea440e80c91da13c6e317863106160f546ab87fb0bea2fc45b58b451e1e20744dd89b911ee241c78583aa97e30c2c5f84e7794aa278c18583d51e3618ac63589bb137223dc6258c251d320ce46ab8ddf1e5217d473b80d69e373c6c541411984d2046454d8cbd155123464d889610cd922962db88d0881722942058b45189614a405bc59f0b2e02dc07d4f1d8c4e18ac7518a9c823309a40118f1d197a0462257c33d1e52035a08cc11906da0dac5418eb3095e2b6244dcb410ff512be3158a5513c63bcc202840708060c2c1ea87f7073612bc4d689a7136223dc6258bf912c2206c28f85f50bee33fc0fd833d1e52035c44d88a3111e03ec294859e9e5302b42b4859a99ff2dac1228b44895f18ac52a89e31de6101420383d51aae377c3fd85f50e461d0c5b588a51186102c5a281c1189612bc4df89610ce233fc28d856901f6167a257ca5513c6206c39a84ae9e4f1cdc6a24f258ede2c62791c81b189a1d7458c86eb0d4e3c863e68f1f8dc21c6c169830304620a2278ec023073609a408c8ae506da2a441268a7114720dac202840708060c2c1ea87f70d4623dc39989a713622fe44b0851f0bda1734755cae51d0b07fc19e8c91818e162a399c36b06da2b943518c4b11ee2a441268405080e100c18583d51aae377c3fd85ed0bea32444ad8bf90e66206a648c36d15222b942e68c909a4f07ec19e4c9195ca0db45488a71147228044ff836b11a22bd40ff8743067a2dac43688c3168a22840e080d70ad233fa468c10906c632441b3831f0642161c23280408e670f543fd87231aae17d46ef8ae50d46312c47b8a91049a29c451c8a73140227fc202840708060c2c3ae873516421ccc57a81ff0e860cf45b5886d168a228429480d7015a167a399cea302121934324836306ce1f7c18f871b05b23b7a351ca91049a29c451c89ff080a101c1ea89ad02e2) (ReplayFast.packedGroup 6 0x3b5a677c1ff0d2a3a9266ac1c11112231a65ece27063e17a43f086af1705320611986e6806b00d401c81ff049529fe231859690df08b41b0477b82fa02ec0754121874e001c313862b15522cb457a8121103a214459387671b362c62090c6271606182c2f281470c562bd45388a390c5e18c440c802303220db44288b2702420c2c1e882eb1d3223e4479898f17de396c3d9412186da182c5388a3914e628044ff8a7f11f223ec4c788b30ef6033c0df812101e621ba3bdcb6b190613bc3bd4b759822204a53fc36d06160e6c523c5b30c16254c2c3858b0bca178c063817d0176058c23385030672024c04283cf09da2d4c40949a3948a3a8c52c48d78616235a4c3cea3150d21a65078ea314411dee6088cee8a3f3a8c57943a7961e2c0c00383a710d22aa428f877b15c9242627f84fb1da91dee1b6881f080a101c40d830b0be62cb44ff8a3914e22144593876b0ece2d14449808300063b0446a898707a207ec1758e9911f223cc61a8bef0ef60ebc0a6800916e91dee51c89ff04d632d43bd451f8a3e2b9246bc3d31bad22360e08e3f0ce1147e40d881f080a101c1858b2d13fe28e45388a9110a22c9c3b58767168a2c64760851f07a207ec57a8561111a0cf40668a7b0b36253c72c8918911b206c3b3881f080e23cc62188bf1b16165a434caa906de2b94538836d0c5e18c431385ed06162cb44ff8a390bca051c434881d10a22c9c3b68b451d820f446408e9890d328e44ff85ef0be60db4332862f1032008c760885107a23a6459388f911e623ec175898f17de22cc6f387b68a3f29cc500840306fa21f21d3c0070a3e0e9c5548ae506da207c202840710360c2c06988c1165a27fc51c8851164e1dac011800310d20f440fd8e991d6e23cc2b28cb517de09ac1d78059029921a651c89ff06da034c46081151c82257c43a88f71b1a07d419d43a795520e9c57246b586160f4c66a43a786da18bc318830b01a62304446881d165a27fc51c8851164e1db41d3887511ee329c74c8ecd067607d423a43a78c4e0db406988c113fe28045398a39121218c43178b4510d21d7418587670ec22c6459086a70d6a059c1e98b53074e0ea235aca3906da034c46089ff061607fc19d88fb181a1ad2460c0a1013a026c3398127115e257a446c0d306da18bc1858b2d13fe28e40118851164e223443a88f7198e340419d488d8c5e18c42028a391126229c069836d0c5623041e981bf1d9a223447d8d0d11660482460c6270c5e27fc5008a731472008c4848869131a2064460486986160a3c1e881fb16e23adc2f28cb5028e21a2460c9ff112b3b645b5451f800e0dbc5728a7110361d7440f8405080e100c5968a0114e628e4548837d10a22c9c4a6876b0ece2c844478b1911821a9c28f88751896329c53d887d1dc62bd243ec10906c60d9c6978321046628ac46b84a50295147e185890912be19b40e0816707a605a45a983af074f099c38d436f8c562bd43138a4684d338fc74f411d87ae1fec14a83a88047101c2028b44800f001c0118ac304d2047465e8ab085471d0c4d14269800e2afa121c81f080a101c3fe87f90cd6028c1eb84f916d908f61eb81798e861fea08ecab70be22afc08e89b9137e30944b087fd0ff23c3c1e783d707b23c6a08ecabf152e3a0c1b78ab70be2293450b89db0a3e26b44d789b1136625a443a896101460474635881d103e2acc31386311e3e3aa45a2888f04d224d402d80d1037e15dc33987d7196a07dc2a587370d7504762f880a310ea0dac5268a1713b6100c2038405168a05e476e866d07ae06ec08e81fd0e8611442bb82e7196a09ac1514179942e101c52684051126229c5a288af10ea25a42f889db0c4e18ac5598ea91d0e0f6406881bf0aee05e43eb87db196a0e9c686811f048608f444a451f956e2afc73b8f0f103d0dbe7418ab714fe2afc2f88a4d13b6147c43e89b9184a1ff43fc83d707b20dbc3a08b6b120121f6635881f10fa2aca28fc5f10fee0e6c2018407080a39dc4d389b117f2258428f4e83956e2afc7648ef3135a269c4d9896910ea22bc5fc8c6b103a207c0e18ab30c4e1b1453f8ab7156618c431385f1149a285c54b8f1f1126229c7548eb304d32adc31885f1152e09a45268a1713b63a0c78fc37f0ef21db455c8e8115793bce55b8abf1d9217c43fe87f9079e0f5c1ec8ef3103e26fc4b08f1b93b629342f8866b09f22dac49b866d03760dfc2268415082e3c4c28b8c7f0a953c4e52780150032005c4c24ef39e1e2afa134cab70c562acc3178631149a285c4ed8ef304d13c3e55b862b156617c41bf8c7f157a16fc7784ef38eba1de43ba876d15722aec55e86a70dd23192764c5f1149a285c54b87f70736100c203840506fe39dc4d689af134e26c44d9896910ea22bc46e8bf912c2147c0518893111e235449a8ec90cda206c33581bb089a11441e782e71dba01740fe87430546152c135876716e93b762f8866d037e19ac50b8a4d13b638fc55e8ed18dea2f92764ca17080a101c5268893114e17c4313862b15663aa47438eb387b203440df81791a1a0482754c1fd0e8616fc2d3849f176e2ae2743ca17149a2d142f889db16d61d04741cb4516d6223c35a847b01963a1c72c81f70d7d147e1bf8a4d142e29fc7598ab30c56147a73bc37f080a101c20185f1149a285c4ed839b0ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x26da3f9c5d70dde1cce1c287f08e531b1457946a381a60db41858d808bff16fc5a4406180c217fc582465786da1ad474c8b6a847714bc2af406180fe001c03085ff0cae26ec4dc89bd12d234cc4c788570e662a4c1cb8b2906161b3439486a303fe280c51e856d13922c6c34a8d791db222c448c86bd08ae08ec10b847d0f72246c2a2892310be15a424846a38d462ca2394c5cf06161ca2399c30b06fe172c1b68729939233bc58d470586fe272232bcc6b15ee16d440f86270b4e2ecc40e865710ae2ca232bc7610ece2c8c58d86a7094a1f84060831f133117fe03f884f000d018603f8007080e101403089bb137a26fc4b488f7131e258432b836b06da213c549885716521a8c2ff86cd8c4e18ac36645ff83fe0db454985cf06d60c2c2ff83d3067a031c2c6847313922fd458d45ff8e520db454985cf140629d451e85ff0e091ca6175873b0f651c161b68a0314ea28f46868895118517fe2b685ed0bfe162c06383d186160f446934657800e01fc03089bf12c226f44c789b9120e26ec47b884f10ae0dfc59487050c4e18ac57b86571d462a4a382ca75147a101420384030ada1c1435187330e520f4c76947299d320c2c5f18e3f1a1a320c3dc866f11860b9c0dd8b6b08921ca41e783390fce07d476d47339d320c2c5f188d70bff17fc641470594ea28f474c830b17c61014203856d0d6a38fc3518c830bfe19aa351c76713922c6a030c39b0d460184313862b109e2a4c366c6c515ed1a8e1cd80610c4e18ac32bc115109e0dfc57b840b8b6a2ecc2d3836f8fe2043c1b7860d01d612b42c6436f99461dec2f2406190361d741b7860900c218343058a0500e6215c594894d0ece2c8c58d86a70fc22694190831f09d226621b7c81b0eba215c4278b29129a1d9c5918b1b0d4e1f84190831f133206662748a270243396c2f1407f80fe2aa4090836b06da06645728b0f0be2355c4d88961134e2fe45f789ad1a6623dc43a83d506160dbc40f881d07560ea40e1863105923bea1b7ca9114e228e44ff8b0f0616101c20286cd188e028c19e85771a02008a0cccb03155201fc0908b0f06da06442b6836b07aa0c2c0cc89bb137223dc6258c25120e355c6ef85ed0bea0dbc08e88e707550dbe03f8aa9024206644dc8c25161e15b43994199955201fc0908b0f06da06441ea81991aae26b44d888f712c2207c202840714720c2c62381fb83fe0cf20ccc07f155204841b68a9106d617b445c8af5161e17dc2fa8191103e1014203881b0ada29c451c89ff07aa0c2c351840b11ee312c44e8b6b03f60cf47888eaa82432c3c55483d5061604840cc8ae50be2355c4d38bef17f20eac1d4881d06de207a090cb0f15520484581436f85923bfa0ccc19913da3be2090c56d1df2225c2b68ef90e0901fe5878121000e195c5548b2d148e0dac1b6885106de2c9c572807f15220c2c5818b2716321d9c4dd8d33137234b457a85610d2a246203fcb030d862a443f98af515ca26ec43a807f0be6035468f47f394e628045ba87f310f901fe5728a71147227fc55489bf12c226e448389bb189623dc1858af50ac2165c771891908c601fc00180b3197a0f440fd83af067a09ac5bb4cbd9d822422523cb03000e048432b8a4716592dd6084837d14e628045ba887d0b5e33741b284151a852dd60848321063e16bc2528994948f2aa45728851164e26ec699830b197a2c643b38a47152234b45ba8af49a5b0df458c81090d2a29cc36386c9091208542d7836506ce19343248321063e10546964b7594e228e44ff8b75137132f65548ae50616291c5728cbd155134b600c8994997b2a445388a3913fe26e43d78af516eb158475d407f9186249403f8492948f26ec47b8e4e942b0c843f04657824226ec47b830b0736195c313862b15522cb45818af503220db452346578cae2c0a03fc9bf12c226ec625807f1d892426336866b032607042a38e608caf2cb40908aa912122a4430589bb12d20e6c32b8b190b9a1c3e69685868caf1c3c539860b12a6173450a858b0b0e3a0c2f1865701b61204355808f170528564a985cd0b163a0c06d8e228bff13fc2ff4909800e04844df8961137a263c4dd88f712d226e44288b271552182c4a98907142a2c643b38908942b2aa408a860b12a6241c1cd8a1512132c9c1b68e990d6a04545388a3914e627fc2b6830b16ea242250acb2714e6182c4a98761142a195c59049099212320c3918813079e30441d584ef1e152dd6593811514e227fc03e81bd1c8219c42a385fe942b2c9c539860b12a61d743b08a151641242653889ff0ada101472089090bfd1c3e30585b70b16036c072858712a63a8c32481090b56119465e80428243048458746578c16178c6eb84e10e1e2dd21d3c31f0d5e1f82090c3a7000e0e6c090881f1036100c3ae8b2d140229cc4288b27129a1d9c5908b190cae2a441be8e7716053a0e3f0858706420c7c24089949cef1a9c305887d1bae1f84190831f1cee287a32bc39b1036001c4288b270ece2c644a68b2114e628043ae81150cae2c0c6ebc6a70c161f842f18321063e13a450f46578d4e285432b87e106420c7c6eb8a1e942b1a9c30587e106420c7c50f84e90e4226942f482890ef608cc51b8a149cef38cc274865f1cb706c42f44de7863e25526ebce33094a19740da8bc89b1708cc51b4d0d9c7e) (ReplayFast.packedGroup 6 0x147e3948a8e89a712bc76743d18be23c5a02ac3d506160db41228055143a17c40698d5706df237c19c424594aa17c406988c080ab0c2c1b68dd907aa09146ab89ad135e269c47b898317de12bc5de83391d320152122c30b06da376440c862f0bea17c433289e309a62b8a0b4c36f06fe147c4d38bf9103623ec28f89b112c219044d38bf9103626b462588f7080a101c0b4805907a2311c20185f11c9a295c4f28ae315061dac3b3802315be227443e80d71e522b620b4c51f1362258432089a717f2206c18583d5135a23dc2578bef12d217f40b4824501aa07ea122c30b07aa23dc2578405080e091466a866c82d3206c18584af080a101c571894d0ed6008c44488e5123a231c686805b02d219bc3d581ff1a8917f62fb85fc8c8329542f88a048bfb17d42f88e8b0ed62b8a28fc405080e0f546ab8ddf0ff617d42f889e314aa2874571873f1d1621b43b588c7103626fc4b0888c86df101420383d506160db46ec836f135a269c47b8bef17f22ef419c8e99103607d40698a55143a2b8c4a6876b1db6008a1b7c30b06da376420283d51aae1fec2fa85f113c6295450e8ae30e4e1cfc745888b0ed623a440d89bb137223dc4838bbd0bfa26a2002c6410679000603f8061000e215c0008627000a392c580898714ba28944f5862f0c620c2c1b68dd91e5620644db8023135a26bc47b898f0cae3a6439e8c82800b215c002836f0a3e18ac31786310c4e0f5418589a310d21c0c6ab89ad134e23dc5f78bf907560ea440e876d0ec2020c44488e9117622940a6805902d609d40fa833c914b002405783d104e91c0e31587030c4e21a44d1863107aa0c2c2f685f50bee19942c580c7114a20744dd89bd11ee263c19c833d144f08fc3dc48a587aa0c2c3b687370ff626b44d389b111ee2fe44b084af07a233fa28fc62b0c4e147a1b7c62b0e06189c1bf851f10d20dbc6ab89ad12d21cdc3158627114a3a8c4e4862315dd22963818a850b4e27242448d5515151b36175873f0f6512be013802906790dbe201862b198a17b425786650bee17d431389a3103218bc0118e8b06de229228fc51f151d001642b88b300091a8e04f87b889a7008c745865706df0bac39f88f9131e1eda02ac0c903ea134a002c1150c56189c57985b50b4e2ecc1bf836e800301840028055000226e46128a3e80030014512805510361d9c3b5881f129a01fc0308005000e000436686a2940b028404e866e93db207c2038e7114f616824dbc39b1aae377c61885f50e7e27ac52e8e8a8d9b0e5c5434055800e01fc00288571601000642b83d506160db46ec8b01000226ec4dc88f71896309419c8be31aae031c06485ed0bea328c5128a5d15d63c542b38a7f119500062b6881f103625343b58a2506da1b3445788f700020152380cd4d0cd5015652e8700800b01fc003885700c20f540028055137626e447b8c251aae1fec2f68737136d274e0508e3e936f0c2c54785cf1d09242e06381fa80ab215c40d837f00aa23ee5078a350ece2254516405586fe207c201881b10ae23ec4a6876b0ece01543818d4b198a19c44d689a7136223dc5f7896112162914532887d14b1242e202840708060f5401188e5121617dc336816980b20c2c0b78169067a26a61d781f504e9242e66a866d114b33142f685f50b1612bc06383d116d519c61ea8d50895f279c45289d280ab0dfc42b88fb103e206c3b58671189623dc4b48054816f122405b40558ada0f544858023095e247402a805b03fe3c9a485ce6f0e6e26a44ae44af87aa0c2c011889d0ada07fc257467190361dac40f8405080e0f544af89ad1bbe1fec3d58e6f19aa19c2351c405080e15b41ea830b139227cc5328023111e24740ff87370d4626b44d3896911ee2fbc6a286bb067a017402d869b1db523ee40d875d103e100c53789fd151e23ec5798ea3114a042443e8363162e1f7c3b78a11163d23ee5478a6d13f6207c20284070ada0c2c44a8b17189a07fc34a8023111e247435189ad12d2232c31186bd0ace1d0423e46a387aa355c6ef87fb0bea3c1a002c07f000e215c03083d506160db46ec86a3137626e44df88f7184a241c4b08bbd17c60ce474c8d57000a1fec0fa80c7019217b42fa8407080a328c7378f0b11060ebc471812304ea24643938a3515e6159c78a46a380fe018400388570d4522ce1b68a328d47207c185836d1bb20dfc351470186da2ef40fa8e9907aa0c2c19c8405080e37640118e3f0cae3b6c2fa8e9512151b36202840706160db46ec83d512be26b47378d570ff6223c38085f50e7e23ec44188b300011a8e4e48a33146a0f5418589fb14da2c5c6268ba500461d04784406180fe001c030884f1555018603f800700c2213c573885716521b344dd8d330d46189c3158af710ae2ca42df85a70912127c63a8b1a8d4726e44dd86a315260e5c18585d7136e1fcc58d8d790d2a122448c856116762bda4dbcd330806225458d89ed136e2bda4f6c10906ce085445849b78ac21a5446548c3891222e62b085968d4726ec47b86a28d9b22e446186cd1525239e3778c649187034c1b6862b15ee189c42b8b29061616fc2d381ff0912127c19d8b1b11f22e2463a48b990ae2ca440f881b129a100c1bf875d0ece2c8c58d86a714ee281437786df0dc2126424e82310466266444bcedf0642042c1b148958bae)) (q (ReplayFast.packedGroup 6 0xf3c124844d043e100c040854909f91ca614782eb0e7618643dd85430d210f4e18583d31e011ad61858e991d9a0cec5b2888287a311ec39c8ed480c3001c0e78a71147227fc185881f1036100c20384050ed60df45a2844d079e01820a4c30b000e0e6c1b6814907a2207a0a4c36d06160e6c0a4881b07a326ec4dc896910ea23dc6258e990d6a0f4457a87291c9e2b92394c61500aa3a242398cda87a329c451c89ff06da091c57280d319921584771833b0af2246407a81f508ba13ec5af424794e628046398b02829310142038a71147227fc1b6830b0eba1d843b3876b1d122c8458c802311262b9435388e511aa034c0ff833b11f223cc5be8c3517de0f443948af5093e1b9c10a82470f5a3b5435d847b0d363964745827502920f4c1d747299886158477180f510c9151e2de8ea089a7001c4298b2c800f001c269885709a6048c5618ab7157a151c313862b0e522aca27ec76d05d213f2434c5f707b21ff2394c5bf0b4e16a4244849f0936125c55c87670e5220744dd8d3318e91ca6201837f0222043c78989850e070c7c43745478a8e048c55e84d315862adc3818a9687af0f5c39f87fa8e071c0c40f89bb18961ca44de898f13723094699896906fe21a443e8ab89097312c43a884b1dc521f6458873719fa2eda434c9c9156217c463f47298eba1d843b38abb15721a9c37788e70dbe2acc244837f139222e45584703949a285c4ed8403080e10141bf8703103626e44de89bf184a263c4b086cd0e5217dc39b8c828e531ff41ec8eea8e07293c4ee875d0ec21d9c55d8ab90d4e1bbc37086df046208cc24c849d112e0102334c9bb137e195e43a8c4b12c2347c3348ee28bfb35343fc45478246001c560884f09a513f66b8881c81f703ec2cd44d382462afa205c6a1042e1b221e8c2eb0e7607f41238e570d750b262f2877b0b1d048e003830b0002281c5208a79155a048c1ea8b2f05920db454a8857165607fc39b87fb135a26bc4b488dd11ee263c3118ed50d760cf458e84730d261a6434d80c707a22ba423d806101aa033443f88670dde011c44386cd05d61d74646824887a3173c2c642c9955a2cbc5198857165509164688d56824700040038b31109e048a0cec881110d048e0008b2e80ff151c27e87b080ab16cc2c340058c16162a000c00700fe215c000800700fe213c58883d515422984514830b161a001402a8add048a207c0e1881d0ce2269c5f783ab033a190208ec19d1c4103060ee812280ab0f5453089ef14520c2c02a862701820db454482c91d462bb431a8671135a269c4b488f717de2fe41d583a9103a1db43b08b4511ca07fc39b88a51cb21aea060c56d17a901562b683d514c227bc185881f137230944838d570ff604741d5873d02da0462002c00700fe00044278b0d16222a840028add00aa189c4598a8907a226b416486c511ee2bb451489ef14c22b7401183d506160302164c62705910f4631383d514c227bc5148d570ff617e42fd873f1d160b26362863315d901560008add00fe001c4278b1107aa2a8453089ef14520c2c02a8671135a269c5fc881b129a1d743b587671616008c58486a70592239c57642c995ba27bc51480c18ac2232c030c1ff1e06396202ac3d511e623f45fc89b31036355c3fd876b0bf217ec39f8e8a800b01fc0038001109e2c3458883d515420c2c02a8a890b9e07fc39b87fb135a25a447b80051da901564598aa0800301fc185800700c21fdc1ea80011492284c02a8a9b0be2355c4d689a7136221d447b8c4b17de2fe44b080c107560ea440f81c3103a06741648627168a000c54f8147153617942f585050c4a059c653814c81830c2c203840510ae2a9c06086270c562a743628a7d01a623fc19c40c1903625343ae8767154a2a8c35388e70dde2a7446186de80ab0004030807f000e01540608857154d09ae28185e88183091440f8c6b103a189c54e87610ece16d42d38bb3154a2a8c25286a70fc203046f3424587aa06664dc8c251aa1015603f800100c20f54003837f10ae2a9c0cc8a7d1e3a01520ccc00100fe001c42b837f00c204540cc86270c562a7c2058a9c83332a9c1bf83d500ab01546ab89a717f2206c3b389c9154501565538405080e100c50989d714921fdc1cd85ed0bea17dc54f8055137226f4612898f0ff61cfc74589d311161dac47882ed0f71015655389d9103625343ae8767154a2a8c35387e106420c7c0cc8a2a8003018403f80070002015442b83d5048a0f4431386310c5e18ac2fe85f11aae269c5fc881d09a609ac320c30b134e2fbc1d482c9075626b447b84af010622245a288e911763c142b28cb5029a07d478045fd848a0f4431586271e2d0f461ea881f137230946ab87fb0be23662122c3d506160f4440f82450be205a428fc8df1aad09161b68245061637644f18a1d1e550f461b68245061637641ea89bb137223dc6128907095e05a45de8e991aae1fec1d583a915c607d42fa872704d3222c78588e918b905a61b68cba80ab215c0b486270c5601541e88f1704d609a4269ca0f0d8a2882135ca450d8a2962134c6270c56147c18583d51aae26b447b84af134e2fbc43a862f080a101c01188930006134c06680d5029a0ebc134826b196a219c465845d0ae909a61858d5707aa101c06a862f080a222446389ad11ee12bc4d8896104d1) (q (ReplayFast.packedGroup 6 0x8546ba45498d4e3b1a0bcc3db02f113de34d830d1231115e39b86950ece1c3c40d84570d8e26d46aa89731a6600ac27d8967184a26345db87fb0c321ec40bb829d00be2fac332893b0a91115e3b3870f103a16f4201881b0d2a1cdc01d852709ee26344c589691a6630945db86b9139622c43fc87fb08ae085427d8177053a190444c89250922165443e489989f608540ea8403123a218c23e856510fb232c5388309065e293439fc37906c1190601d864089ef1d9c387881b0a4e00ec40e85bd03461a5439b86190f62223c08d893512521cfc35c8b7d135e1fe427b86650a911cfe293845709ea124431585488e1f1d9c34a8737137626e44de89691a6630944c78bb70d72272c458887d0ff21fec30c87b3053a13ec15f817716d11a962da85a68c832dac2bd45bd8ece1cdc16582c1116225c43d945a1871222622bdc5270527068c5a241f584560e0c13041dd8d3a2d9a0ebc7df1c61070e242805481f707d4030800710b6075c07d83d506160db40e18a1911fa0772125c017003200fa0ebc061000e0e6c0fa87f70496216c201829303ae2a42149c1f500c2001c2bd829288c7073c0a2424b83ea0f54030830b000e118c2d0824b02d223f442d81dd936615743fd872303b9092e201824a8b43118c0fa840300c2001c125857b87aa0c2c1cd816913fe28e453888f311fa216c5fc89b30aba355c3fd8e370bda17e42fd87230e861a1c74586271e45092e42d824a88c7001c0e18462895f1df4370446380c2001c42d840304960a4e003806103ea2b9414984630bda26b46ab446386da3c32149c55d10b60f543438627052623e447988fd16fa2fe44d9881b0ff61d7439187cb0dd61c3c58c429386da0a4a125c24b15210a4e18583d519220ce20fac061000e07ec0fa42698b8e2f820fdc5d110aa2f820eec16911e607ec2b081dc83f722fc34a8cb316321bac3e541f580c22cb45398a0119422c0a0ebc1cf06fa11441578401031a157434841998ab61a4208ec3030fa10186003800300c102ce0eb829304e901863b68aa88007001c3b6806107aa001c0598b27147229c400181f5023a0db454885bd0b922bd457286350c6619c44d38641182504760fa8a71147227fc0cc89a7023a070a0ccc1f514e228e44ff83d50616198c6ab89570bf617e408e88f302d2066454886350b7a2bd20fac3d5061607d44d688f70b8a2b940b480fa83eb29c451c89ff0386234c31981dd8b722bd20e1c5c515c9000e00181c3164e0db45488a711472189c1ea830b16063a8457a86350c6619c44d38bef17f20eac40e81470c82305457241c380062c9c5388a3913fe0f541858b03038626b44d388f7023a0ce457280c71139070e5938a71147227fc1ea830b0cc6355c3fd89570e7a17ec08e88f3067205a40638a91039e066431a88b315e906661ea830b1dfa3c2c4e084fc823b0f541858bef17f20eac27e81c30239000e59381990ce226b447b8b2706da2a4433889a717de26bc4c789ad039e20645388a3913fe189c1ea830b16063a8457a863303f607d42b088bf00061ec439e873f1d16289c1e940038ac228e45388023160621d4202840713fe0c2c2a186890c0e180c6fe828f03ba13d4001857b12061a945bb41dd80460c2c77b8e8a8007000c185805b09ea15ec0668edb029a07741d741f595ca18040fa41fb8bda07d634485431b1d06664608b268167018400380b3164e23041b680fb8ba62a42059c06107aa0c2c0038b27016603ec40f89bb137223dc61289071aae1fec1eb83a907561cf4393819906da2bd45488109189e2c0a0ccc16d06160f542578bbd03ea29c413440fb880623041b5836d14022bd4548810906c60d9c18f83210b56125c02040b3800e018459383d50166066440f40b387aa02cc47e89b31aa102ce202840711820db45388a3913fe0f5418588d115ca15840fd89bb137226f46258c25120e263c6ab87fb07ae234c2fd85f90e4e1dac436888b117622a447480fb01660cf207dc561019a03ea059c30b03ea08fc13a87b9075e146c05985a083f71584185881b0ece1dac0fd80cd14f6234c4d68c4b1196168423189ec91a7355c1eb88d283f70f5418581fa91a717ec2fc8e8a91a30f541858b0312162272461c90d136523061cd8dce91670df475848a58ba22292453cc0d1199164642686150b221a4425d87ea914b21345f0489d8c02162a44bc96910dd0186030888d8eda001a437c1ff1ad5219642c8be08f5b206c4a6876716291db642c861b8ba22f82030c06115510f46734861b07a11ca666d86b597e62532351cb7d1179186605086a289fb1014269c76d1039093e0ff83b08497073c1be844c816f229c05b41358496029405481350d210186269800700c2189c5008a73165a093c58143d19cd2378c1fc8618849f181468e424b814a02a434742478c2a203a0a4c76110390206127824b057e0bba030c4d3164e2cb400381491522073c2e980811372018457a8b030c0a18dc345408194e6280440f881b129a100c3ae876716420df42268b190d4e11441fd8b6f05a228ea030c00707360c2c1238ae50ac22a442e9896718a2246403089bb137a23744c78080843f017c49d40819522073c5388a3914e628044ff830b0cc607fc34c86950d360f4435a836b07a61ca45b5888310fe234c49b885f008e0334658833d05ce) (ReplayFast.packedGroup 6 0xdac018841902450956008800f00260dac09d89ad140200c44c289a717f234cc019896306da27640168be304aa25640108a090ece1902091c40d13c227c4008800f002626144fc81228cfb0dac019836301e604244f481df005e27c212ac36b006610641b0836310860044007801300622614033896306da27646a2825508a2069c08989a103a104ee008800f00260dac5008031130a00cc33e8a090832210c1b1813b12c60db44ec89d5036a20c209dc36b006610641b0884302762754417801113fa33124eac36b006610641b08843044e20c441780978a7e025a4e3c5f112d519f633e8011001e004c1b58a0100622614033840d082a105c4f08163012e271c4cc83d51aae338c2f685f1132227c4620893c938f205c008800f00260dac0188985109e1fb437d895506da275401781228cfb0044007801306d6280401889850cfa25541b689d5153a266442789c68cfb28041b58033002600440078d310df6256433e802108ae29ec4cc467d86d619f26a2c36b13db210c3f641f586d600cc1b180f30022003c0098031130a0db44ea802f021227c44f481df1412210c4f68ee2806300cc708402d805a00c437881f493f304ec01980670026004400784030832103420a8a0902c6025c635881d133a24f40848c3306ca27e4115876f12b134b62b0859c9a4f178c686c53f0e31065e3ca864f106906560ca8197103d341641a87bf106134061be8109187933fe16f823499fb04c408985bb03a133be34986c9078a36ec4b94cd5905e33161708234997b0df40e784489977211c6694cb38346244a658c6730a3a152a648c5f11aad32362db858c98bb0a141e64c4f8b4a131a623c5270d8d27f63cc89fc986b0a1421283cc98271bc43f8457b90c615ea600c0d3180233225fac0130022003c37a86ef047500be2ea802e953b0e5c0098011001e175c0178beb004201ac22b8a9c97d7215c7784be38dee19f25eac76117512ee63a08ed509f61fe2231c60b0b1d00be1cb802f005a118a5dac351085a0d4a292c525121f116426a48c98c5a23221efc86d121e0f7a5bbc3e707892dd6019802f00620fdc1a94b6f87c20f125b3c2d7060d2d962038dda96930edc1444a9784520be41724a7f8c7620c24fec79b012d2776429880e936f26dc2f249a9844e10541b34953850a1c6a359cc250ff22ffc48c86b30ae919f601680310cf900ce0098011001e00cc4ca4699836e06c41e4467d860a0992019c03313b90d5e42c8c5283f71a6434d885e8067003c0088013006626644278eb903f500ce0fd89a913ca164c18480130022003c01983570df61bbc37a895512b200840ff84570e6e2edc504896f11fa0cec4218eec86af07ec2df836b006607ec3f7835713aa00bc0168f1886af004c008800f06da276442188570de2282411dca7f004100ce0fd803306d634e2019c1fb13522794019802d0b7e133c3f587f10476034c1c289d4847707ec4d489e50612004c008800f070625540ff833b11ee26b418e835713c216a46ab867d0be227c20fdc23b12a607ec4fe4a4f8dea17443f549cb8d1a1f8c34449538022003c0098315130a08ec5a489e5152e258c06989531332293c1848737139628be517833896bb26b43fd49cb801e004c008895313320c544c283d513952a5e1c2823b0baa00440078013062a26144a989990fde2ed43f888551412008418e89e1152e01825a4c5c719892a7637789f4949f27741b5823b005e00b452789d50baa118a54bc6f114ff115c4ac4a4f84760db44ec8a4790b2281637d8be492a7229411dc0130022003c50289990476302c11d89e9001e00440098a051332254c2f68a47149e27d453ec6ef14f7213c3f64a4f8026004400789e50bae258c34a8a4e847727a40078011002628144cc8953147e29ea035c033005a01ac265823b099d29ee4f2856106d617b418480130022003c1c28963062a2614601838303fe2552527c561061223346068cc913bb0c544ee4a4792a6003c0088013140a266451fc60b127928ee2098a27908620c2502c95300ce01ac3fb862513df172c66249cb863a24fa4d9c429105d254e4f889e900260044007895313ca26cc4e5899893db189c41849cb8022003c0098315130a0c744f083d50be215844f68309139527b61bf831d13c200440078013062a261401680310fda210c42b8a090042018422b81f513e9276e23d89d788f22d7a4e5c0130022003c37789590d2a1ff44e0c8bf134d26ce008800f00260c544c2831d13c226cc504884f17ca1bec00049b78a6e17a209dc02f005a071c082813a936720dc4058d6906fe10645f28be1105e1ef429f89b3136e0414098809705ae11424dbc02f005a0d9c09d82e1038e025a4d9c37f00d2019c0078e091c760d9c22886fb05c20c1a4d4c5b51989268e1008d04930f039c1a7497180de01b43ac49578b3a35f4365490d891a123c5a3490b87fa0ffc03948ff901a202c1fe83ff177123ee691860b101e202c1f783f10a2201ca47cc1590bd1239e23284a891bf26b44b486b891a70f1c15483cc91a3069434448c1858a076413946a38d2e1a8c437459192d223dc35d87d9066d143630a880b101e0adc2c880730a1a10fc3484591830a06242c848b389e211f2454c6a30d7122665318017002a265a43ec69b061a232a387c1f916b91906458881d0b7b)))) (q (q (ReplayFast.packedGroup 6 0x28be1ea8a2e978b18bc6264b9b87aa1fea53bc387069929ce1cc87f094df210c73c4a6783c6083a531cc57098d122e433848b0d8d296e143871a94af088c1b04a0b8036282a529c83d11c1282e0f08b528d370c545bc41d586f22742042c08514e504d634d81d50d7502a620c8caa810b02145cd40a787ce204a052c6f3195d02263bc881d05963682042c08514e5021e00e80ea810b021452b85cb010e299c0448a6f08ae29dc04cc84f17c1022642b8cc319a1021e042870514ad021609a8a63141602640548a67010a29dc6bb85f10ff226b44d389b110ea2fe44b08d3b14b618ac6358cfb1a3e19b405188c9059e212c5f840858152299c4278ead0152299c4278c2d0112021c0428bc51e26205c05380a506fe114c1f3806114a502a61bf8e9f102e02240438085015229dc5e28f13109e029c052845307ce294c3f686fb00c13a7e0548a771d33213c76840a9815204d453184570be229bc42b837f014e0294228845308060f3c667881c815302a4053875d0ece29bc42b86f50fa5374631585610be2165c6e887f89d2b0c5439f4d778e6e29bc3748d769d131cb434b8ce30d760f3c0f9834c9d0f07841074e858e76220a741c9bb18963b8a73bc26504c607841094e71859a2d12734c7a50e35399640f819f0b3539862fd87fc9c9f0d8c7328366826b29cc72781349cb703dc31a859a9caf0dec6984e4f90b229ca295c0ed06a5147628e852b0f61390e27485e2826b174409a4e4186a202e45a94e3f837a19b271bc46d095138d64058433102509661b4825906c538c60b083ca9c5b1cb435d4e238e821fe2710c10f0b5d38463ef837b06c5087e10f854a9c1f1cdc65c48618e4e21826fec9ad1a661b1a6f3c84f101537962f88d669bc711a42434ddb82c217a26eccd351039375e185836d1749152624485489b9f039c2c54dbb899a239c2674d99881a36040be8b4c9b030dcc1a74d79860a1f326bac3fb13f130ae37b8c2a9ae30fb46d64d6b8e4a1c1a6aac36519fe0d8a6a8c01d01d9352e143871e89a70d441a6818909a535161f483eb00e5134e15b807285830b042694bfd8de22ff239ec7f90ffa1cf41ec88829a8716d42c34d1d8a2606340394d1b93f20ffc4074cfd8aba171434341c590ae33f422681c500e533f642b8cdf8606112a488c3d507b61024488888299ab20f44d9c79b136533164218c2c9953157442d86908d8300ac01486c091ff06240754003800623fa47dc00311f5242e001890a8497000c1254ca18006378a30fc0030c3d1436001850c993b000c68e4b3380062cca639c003193931060018d429823000c76f4c01800631ca5fac0031cd12f8e0018e349733000c721408d800602325bdc0031c1d28460018a108117000c045403f800600fa515c0031455023e001808e8083000c0204b75800638b2021c0030085287e0018a1e96e3000c68d475580061d525afc0031bc92d4e0018cde9693000c65443a380060e8a3a7c0030e9d2a760018c10947f000c6504a0980062dc2500c003173101ce001807293f3000c5a949ef831a06041e4491f984a24643fc8ddf08b617d42f8891e922f245c2e58994922f000c51f89ef122e28241d18b5313f22802504ca3f0b160624500c80f109e26524fec5cd01d527e615b87571a5212142c3858f0b9a0d0c07549f1800627c24f7ca3f13dd27d61548b4893df202c4f7881293e316d471649ef800610cc2208a2a93d305fc0b149e5831618842c28581098d2786153828893b30fdc0c3880e93ab061c0e842938a3a0a4a4b1c34f06a60e3c10749538006010401f831506e60d921e8c00307a119f6315866a8c8311ec23c870e8af70b2c2bd451f8aba1bac26442c384320b0c36443d190a60f420fbc1fd03ee2d7a134c37b081a37da11dc37b06cd04ee2e88e72812f17445f5406b8dee1fd2034c85904d1019e28f8bbc80271a9c3c9895280231e3c417400f835a044a001c0130022003c001837f132900ce0888368805b211c3bf882e8007004c008800f000628240168995002200cc20c8361108627b43778cd4805f0b84417402d8066000c504841906c6003c50088431b9636cc09d40038006004c008800f005e26540098011001e00b45f1823a8063115c010402f800600bc0198069002600440078955012e008439b845713ea28040188bf5139226144f28a33127e103461e836101e608cc183806710b227c403585f10b7e1fe44f489ad1896077a04bc003002600440078097153a265204bc003002600440078963012e24fc61e80f3132a004c008800f00622fac4c285cb0ba216fc4f289f113d217c40ef8b7b1991025e001802f002600440078a0100622fac4c285cb0ba216fc18583d513ca27c44f485f11801000e0098011001e26640018a7b1329000e04b8a090022003c0098b75130a280437a86fb109e25543f785bf0bae000c320893f0cfa30f204bc033083235a404b81b506c5025e01984191ad220f41b0882f05c2025a4d0c44d08921f2442e467d80d20044007811306be02440d3823508a21ba418346418066003c1b08365082e044a033c067001e1fd422881a719f909563b7881c83eb15543e5413b9c1220c2091c0f308060d8a017c0130022003c017899b13de2652017c13b135a269c6258bf9140209540fa802f024507d633e81f51412276437d8d448247) (q (ReplayFast.packedGroup 6 0x541198f1e904f1b4c3298655104e043c190801508523cfa413ccd30da6192c32a879b1c8e3de449e46d3904e1b4c64d482780363884413842908563dea413ce21064220d436e8f1e8da71b4c41a8f6d1a5e3e542d746d3885210ac4138f791ef61b4c04786a91ed60d7c37346d384961b4a461c3d51736230c1d54fa5863e022a7d1c2d906d13c5e2d98f169f43089c1b44f9f885210ac00c4f9d844e0d9a7cdc6f309322d2a7ccc2f904b93dae00c84a11ed53e5e215810506cd3e5625280429edb04447b6403380660da478f8f6d1ee63e4c01f4033885600ca7c2c4a7082e10547c24f93894a1b9a7c8c37b1ec53e3e20683c69f1b2f7c0878f729f173ae472b42d585aa1f427c4c0150032264a7c3c41718b60c541b984151db60d927c2c0171ef53e0e3c987911db53e063c387891db5233e46788869eff13a47974f7d862a0dd46984f7b894a129c00a80429ef308c435580170f3237ba7bbc019002a005c4ce46d39e923aa436985ae988308cc62085ae9eeb0c541ba8ecc9ee71aac354803e96a72d4c076806d041d3dc6370823319253dbe15683069edb1e643cd8eda9ed7391c2d7474585a60c1a155c513109e1d14227844b030e0e5c03982ab07920f146d481a5064a18140b247458a260ac4039818113de0f1c1688323060e1d141454f69872a112c22682ff030e01ca7b3c71d0e3207bc1444f65999620bc3c58eda9ec708ac1b24f618f921f0c15c4f5f87ea0fcc0394f5d8bca178c0ac84e100e5321e2eb8c869987215c6614de187de37827adc6fb0b960e0c3f84d038b961bd46814f5988523c6a439c76f10e633e27abc84f0c3d185e30b8b5e9eab081c1a643a1937626e444888cb07421c22141c283002d3d4e1f283e300e53d461f883ef00e53d3e13d83c49e530f047944d758f021e0c00a4085810a35d20e2c085038934760428d1c89a7021426943d1810a0f42001c085000523ee04288fa92170214485424b810a092a650c0851941187e042861e8a1b02142864c9d810a3272691c0851a452cce0428b3298e702146394c41810a3102600c08518012fd60428bf497c702145f14b99810a2e6200bc085002d005604280148033021400c4e47810a391a5b8c08516e11d56042875496bf02145af4b49810a2d221d1c08507451d3e042874e953b021454e4a3f810a28fa504c08514112eb60428bac94030214500404d810a01325cfc085173d01ce042807293f302144fc4f4d85420f7a7a5c6eb0f0e12743724f49810a304400a8019002e010c3724f47810a183430480729c5b1a5c7164f458566084a7a1c6ab0d5226527a0c2b506a5199e04280190ccd322e042864f0ca2322a79fc82f1d620da26a2c0851a893cf615b82b506a93cee2f88d969e73021437784c9098a175c0264c5f810a006462f4eb9810a0d943718eb90dc13cde2f58bf70bc63cd60c08ede9e670214309861700e53cc6190801b17860de405c89d09e5f1c7c38c82dd05113cb60428017002a006449f4f2b8e321c743578f2985b60a2268dc0851a36202a793c085109e2cca035c39510ae01aa791c01f09ca0a2a5e6c6f317993c7e08783689e3b00740894f1b8f3620d276fc1ad1dbd3c560db8f149e3305641e54f178936169a759c6f91d653c560d785e49af3216c6bc4e5184e23942788c1cf0d1d3c3e3c5882c9e1b1be43ea4f0b883a106c789421f836603120b9c5f10c5615844dd89b9137e21d46258c2512c225ac68f85970ff21ff433e847b02e6123c3a1821e87330e646ee4f09800e2aba783c457157919fe042867f039a2d7c3e84f05844e32aa781c84b0cd93c0611282609dff08cc3704efd90f6365a73dc5f11b2e26bc4c18ba91746263c4d689690e5a1a5c707872f0f621ecc23c8545057a39ea77dc37f06c1387634b8e1c9df314142764ef78be21cdc77ac5611de727043fc4ef18bd6178c0c081629ddb01b43124eeb8e6e2b4276fc0bf02c53b7639b8b009db7021400a824a9daf1a5435c4e4d9c9a2bea76ac1f3042a0b9c12f4ed385020f12296c52d0a02157a767cc270bd6178c0c0850f0c49350677a8d409d9b089c1b041e787060f340f382349d8f10a47634ec98ca61e544164ec78f2e20ba762c085002e006400a89989d77132c2668509090d3ae60d98b9e9d6f012c1324eb38096098a758c2e118213ab608885a8982302146084ea7810a19547238017002a3a76020803f06d1387e72687f881f70c9c07d4061902e0182000c3270001268e37f8e1e8e631cc44d14a438642290a3cfc08502fa01ca3cec79d012a1e7a484ce6f121124461ee891081f708dc07d41f7805207da320c0290c81243601d890c80c30c9c0304001902e000272fc0391d3938e64f98ea69ad71a5c6b54e3388be397a6a5c53f1c65342e34e8d0a852702841494bcb8d5638e25aac6af1a9526a63c78ee091670dec4d4445988b222ca14ac31d16a9030614a80c093eb0b645e541ed83da27d24f0c1e313c114be265852f099d3aae0428017002a00644ac4c9399263aa2007c0bf001d3aa604280150032005c50f4ea5955208ac58c4c5b810a316a608c01718213a7e5738b3103be2bda6bbc3e7101d300e2f88c029a770c8c3f04cd187221fc2657c31d08460d825e9c59f17a631aa62bc31502120ddc1b24bf1862a2d4c720801b1aa9195e4d686571361) (ReplayFast.packedGroup 6 0x180420a85850df240442878f5f19b233846c04f9f8b5a3b7c2f54dff8186058a670c31f0642023a4aacff512a9336666c8b83002a3fa266cc093035e2e0c2f543bf965a383c593435d84d6143c2398c27095a12ec6528de3003a12f41df8f9f0bd602646ff81b70c4e1814504835d003214fc6708d8719b133861818ce086bb18140db80950cbe1f841ae85aaa07325b4606900d95ca25ac57a4f9f84d6329461385ed080611cc7cf9039036e105400c900d0c72192437a86ef1f723fd465c503984d640166138ca5003a3fa61df85ea99732fec65c4f9f803a0efc2f58dff8c9e3e7a4aac967184a1fe480043bf830206bc0b143b59a8a0d4a135c955077e204c1f783f1076a09ac03943bfa00a3fa478a8955077e40e48188dff0902023c4c9899920761bd4377802108ae3aaa81dc08f0ccd40e620f8954877f3c544aa83bf1bfe390c5c08f5d0bca0234047827f076a204c7629005132640e438d86a71d56115c01086f50ccd40e6046808f206a199a802c42312a93fa64aa83bf1bfe309c7f48ddb0bc6401480b882b0a7e00640478995206b1bd437787a4a02f1c741e085e8a00b0b8c59f808c9c6b00543334df39be600524aace35082a37fc1df90351e2a40dc4aa8015200a26da4aac4151bfe0efc81a8f1512aa12f42409019011e2dec034866692ab10541df8f1516a23b146ff83bf206a3c5420a8b510032005462d80431db62fdc7969037105212f44ca86f50df61fbc010895506d628cc80b8f12a06f40142f24ff1965e2cb47f88b18a06b309c7f48e49201e178c6a5853f1bc601c4795500f984e403a724c2e31c923caa819cd3504a940c600a85371bb540be5c090230bc53fe65698b21165a2c9c7fc8abea05b3d7c4bac31b12e940ae3fe85f115c2375457150298f463aa273ace751585230e5698b21164e2afc18587271185409e7ea83730a06323c7f085e6a04b2b4c5978061157d40265698abf06160eaa7d9cad51662018456049f1964a1c9c595442d800e2b5a1dfc42d201237fc7b681612046178c1da8813077e3c54313840308e6107c21189f10c723e2400c8fb293e340943f0846913e22dea812c6271c3b100c2398e1ca0472e0c233808ea0432b3c5638acb15a218ac394501f86e640427d9cec513221a5c3968fb2a03b0dcc4e8501b90ae2f8280cc649003200545ba4e1d965e207c4dd89691c39405e2c58bc31b9e0384089501587061fba809c0bf022540460038ad2871b0e341a75009885a3db40d790059fc23f6a801c5e902c23f265ba8b7a885b10342164a238d62358a216cc271fd212ec6ff8473082a40448018fc91fc2288c25e90090bc6189c29f9013085a3e546f38cd98806336437990049f2b0c5464a4cd98806336400387d70fb22b3c7ca8ad0885b10dc2168814a0272144670842f1029400e6138fe9169e288c80185e6a023309c7f4840308e640447e48fe11446178c3248639201a0dfc37a86ef0df63ee47f3831513a140466138b4f201f17a4511c019002a288c2434fb996461a5c7dc500d8c4e18e4597881f201726e46128ae516422cb479d8b0ea013214c40a84310d21401e4f48812a00b2fec66ccb2f103e26ec4b48b2119b22c9a801c82910153f8605d8fe09f5b2b945968af50ac23eb2800cb2319b22ca27ffce170ff53fc622b8b269f9b38945984dff9bfe3f3478a8ff09ffb082415c4dff9f9a3c546ff80169ff707340394ff98e4e2e6a7face171fe937fe6ff86af1fd937fe0488dff00363db47f08fda9fef0a040f84ff3884a109c00b4dff9bfe3f346138ff3036e3fc27facb230e4a2ca27f9c5e702be3fc620f80169fdf207c40e8fbd0ece3efa7f6c2e305b61c6a6ffc01f090e309c0378dfe9fd7216c3e84bf397e62cba6ffcdff1fd306dc0d785e69bff006c6ff4fcd881a3f3425e8093003626dc7f0858a9fbb3f747f3c00715ae2b347f2c45715a13f8e18f8fd501d208240394fe182fa058a7efc5390fa13f760038ad49fb712f42c5490586162412077c1410286060c0774fd98d3a1b227ebca9d10253f567af8fd386e60d327e8cac70ac22b12126c4bd04993f3e5988b2310e62c6a7e6c40d0126309c00d801f090e3f2e0378dfe9f93309c2f44e1d964238745964435886e10d43e849878712261a5f9cb2116322cb412a8bf313453c967928b209f8f21143434fc5869a0d4c1bb80ec9f870e3c1a64fc196622bdc3158b109f7f2c243158aee9f7b2cac579862b16193eee5958b1710e62c7a7dccb2916622bdc5918b110e4a1ae47dbcbf31a0d3eb65938b2115ca3eb45874fb595ea18ac5874fb3903e2fcc35c4fb1869a0d4c1c680ec9a771aac69d4faf96522cc43948b229f5b17c44304fab87e201ca7d4c3170ef53e9e300885b19f93c666a28f18994718346514f958e4a1a5c4544f1180de01c420041a190b63c42092c1bd0cda0684092477184321dc43644f89802e3e220ccc85b0331350634e8d409ef70be47bcc41508a10fe650483f90c2218144cf840d02be112c227837d03a13db64db8b830bd13dae3c087831db5140623f84c90a0211c2780c2071e013a9e2878f5e992f157464b4e4784160d52413c0e719191b4e61384c880671b4c32a8653104e20a441280331d4e1f7c75440338caa194c723823300661f7c18f8f950dcd00ce1198369006616945e54e478642))) (q (ReplayFast.packedGroup 6 0x2cf638a88250de62cf47f8482b841620aa809c20503e135be2f184e70b1640dc84080910f492cf61df88251d9e12ec256826b167a18346b74fa595a2355c55e4d6fa07620d43cb8d6f0d5e1c4c2f5905f02ba022a6b7c8350f2e40ec3f08e491add32e65968b1919722c9a724c3211f4935be76d8eb104752cf61df85e50bc6209425e8ecf090a12fc2c5903721021c4c0d681a51c922cf43bd4825877e1c5413586fd095a2094008c0111b69209637e86a7204a416c6b7899480231a9c6f580110ca220944d4871b05b23aa24fac6a71bd6169c5ef864d1db63e0c38d86e704f227d2797c6a71bd632942438c2700e21c7c09082831e5d092e809824aa0ff2d045cd5013844e0d841b48381202535d641a90210bc51f262398c270bc618ec7d643bf8e2a11cc3e483bf1aea41ee25e9052a0e3082c1a64d75890e309c03786f320e2178a1dfc5ed0de62fec1df47c98e2a09ac23984bd1aea1f2482985ed20ba41ec0038fb3159e2b4434b8e0ea0f71bf482d83bf132a1a4c6b7505b86322e2a829d05b1eda41cc2c550218a722e0a80ec2a906a5404600390209aeb1c5425e826b08e61f246ba85ed077e1a4c8294d75a0b63db42c586511fc11f2637e8ca5090e309c03785e30bd2048471380bf1b1223d238ac7c904d641ec38a850f194a16147a3905d0df20c0c8088f5f1aea40743df8373089540768088a4b01160c6c80e4d758a1e3d7c6528f4706061be482e87c904d635d43df844f08960e244ea4d758a1e32947a38585149635d438d87df203935d615384348e2b41ec3e48d750242138461386f9097a41fc3e0871521224044844858aa1230724654508981d203847af80731ffa022a83fc7c91aea048425e84e10df2309c83d90890bca162c31e901101d2038483f4ffb87aa0eba6bac7c91ff61e0c6ba87812117005c4ca4ffb8f9212ec25684bd20f6422c24290370b16420c273908d211e197c42d8ca9023a3fea847c5ab01722dd2846c6af05061c6a845c487184e01bc03885e30bd21c6438e8e27017e1abc14485ab012a0bf47f5865ea113054c0ae907fa0fe01ca843c0730512037c04650858b561f8408786af007d420e2f190730bd142062f290370f3e02ec83fca4b011541f67f08352a0f71f2483cc77f197541de613900f0e3a17a416c8edf06d141d61b18361007e08b476d47c9947e1f22002cf6d000a41ce0d88fe0a0e317a4828c0c31c4d23d63f086d506d11f263e490510dd611cc597862716422cb458c89a30ede23d2125c015049630441b450518f921be4828885b20ba41b2837cb2516623f345a08d96a0a33b3c242905120223d7c1b9905b0b0a0d3a836c4bd09761a1a835cfe301c200fa834c5e320b6309a833c50f0bc541960ff8ac0a0c7182c652506185fa1f4282fc01502c541763008ca4a0b7178c81b905981262e0a82bc96920ab268c59047c984d61bac68286510c9e414c35881ef002e07ac3c6882f0f920b92829c7e120a30c7c1908994a09f1b543f0504da09a1d9c3b08b14a09b2c5c3b78b1ea0970e2c1a743b3a07a0eca824c6390a8140f618b903c99b740e45908cdb164d411e5908697077d41167fa90390d71410e13f871ea08311a46b1503f8a820062135c40d04d540f61918210a033005c80c503b8c9e1e546f443bd8c96169a1dac31707690ece1de83b3057140b62ed87190a7e1e92802c0071e593fb621a90249fd32b4c6ab8abe9fab0d341aa831b01d939263f0865b0636022a6f8c01d09d23fa267fc60700e53386573856115ed336618c831b16e92fce5728ad316422bd458c8abf0ac225ac34e830b114d2fb65f687fd16592fb64d38bf9103a2cba415c375191d10d618a8fd486bb07c4046435b958a2ba40308ab084d709ac1ae8435036e176c724835b167e14fc00c435b86ba09ac21a85db1c9206dc5f68f471be2182c2c286010bba2fcc2878473097e12ec66c882b0cbe2dec6f5853f19c21c7406289e1054a0d6c1af902d04ba3f72415c60b036e17b4415864f1422005476286931c1e008266cc1b71be21bd437c8cd90cbe338480e901099b320a4415811c97db143c6528de3003e352c00c443586ba09ac2568473097a12fc25d90050c0218342c2860b1e8e120420c843517da336437d86ef1fda0b8c81a8df109ce33841bf8cff0bd63b7c1b24fed9bd210547628f871fcd336642e85ed19b20b8c6f88995002a37ac27386fd0bd60bfc1bd8edf028236a422982a920761c7a6f8c27d002e1abc6f84cd98bda33647f6903b8d260efa21acf470c021be421a87830f02105c7968017000e387618a901c97db0e9c70e44359bd2292c70e8415023a10d4796843317da001a70ec1b3035e022c19080c499b337a45258015132932e634a8e0e97e70d74135850f095a09340db85db0c92392400c8edb1792121a1aec26b0bda11cc1ae86010b0a15fc305841917e606dc66c8e1d0cbe0dfc5f0843309021bec3778ce1069e32e270ecbf3036e09ac1ae857f095a19242d584151db536067af834e99b32fcc313841904d60d743058e1c85ab0b8c16a4bf3883209ac1ae860b0b0a180428785ed08e62fcc37d86ef19720e2c7af8bec9973001c5678ad50e5a32e25f9c26b0a1e12b41ae857f0832169c30585850c02100c2398b2f19b22fcc81086f3000e3d7c80f8bec99b30d74240841904d6) (q (ReplayFast.packedGroup 6 0xf8c0398485079e189c00d87e103d610fc8148649002e0bf4172875d2016206a814cbfb0f4a31e42958b20887f18e40cc843f20e91ac61448ff7064609ac3588f2e825b07ac0964e918ac23a427d7c28904d6078c38a8ff71aea40a476585e902b204840538627064611cc7d790631ffe0f3c1e2827b050201cc00b84850c9218e47d65063935a269c4b48bf91c4a4146826881aa0530c8c2f185e5184e056425e801b0fc2162c0f5812d01d535d681484bb1aea322c824c78d108e41826bac26b1ae940a614483af02be3fdc191871504d61bf425e84ad077a35d4327824a9fef0a248178ecb1f8f376c4ca4f2f8bc61794281815900e536de1448db71eb9004613584ad00211c5638a828913271a9c6b147158dd60a241358f6d02be058438a8d3b1325354e4a687611aa5264e239902f0c4e264a38acd750c9e12b44ca86ab002e1e6c38a4de7864608be35585a1045e005a4c9c02113221ca44c94db787de204a43dd04d10f5357e3938d5f1ba9329612982e498f341945554b6f811a023c0459028933b426c57148d191221c22358c3e31e9d0d4e14383cc83c70a24135831703c60d4c28785851e8e35146db83b486a712f41a986ef03c6162c144826b01d20c5c2428d4500e60f143f0827b04fe1ac23d3c5c706ad0d4e25e8352888b0c5c1f0898686a70a240f1826b0b1603a40708317090a351403983c5068f09ec4ca41e3994a12f40f1413986a604e41a641e3851209ac6138ddb18f211cc24384bb095a01bc1a386f50dde11140f19027077a1e9a0f1c3e1062e0f140f19098900f17c457047a7933625640108999132e267434a8737100e271a222cddb18f20c5c53f8f2f204e2d543ce90490f4e00c21a3c289184e376c1a38995062e2e2a1a3c28904d6309c22286f9068d1e9e1408b6e8a57268c5a08ce2868f376c243807100de0d1c29547a58d7a40e45728b2d0be22c3a222c445051231e41358c271bb60c5c23986fd132a2d547d685e3024219244684445890e01c4144826b1bce1be42228347862e083c74381e3078a0d1c1b04445851209ac6138ddb090e379c25d87a51f8e01bc18b8ca910b60f840e7906d078a03b431c8355088a3fac16e87a69f8f2d544ca4de7851209ac6138f2f18f212b425d8ddb062e1bf46f3902716aa1e7482488d09e5f057c31e85e69bcf18ec2f145a19fee005a295c31707c2168429547a58c763f1a1dfc71911ea1e92144c3bf0512418c6f34289877e1bbc1df86f50511384e04a8e129adf420c2c542899e5e429c1df86fb1fba0a2424283bf0df6429c1c58f5f141a35bc2c28f4706aa0824813c08d011e022c0184d6f897a0a242c590ab0512121425e858b01d201cc07084ad1e5e429c6b790270cb6423a813cb7b1c2a292a7e6c23306c13cbe1df80690513429c1df86f50df61bbc1448fdd077e12f44324289877e1bbc37a84bd090e01bc2568c27194a429c85685e30bd20a2482847ad8716309c2398c37062a1cfc79782151d0e409c844834d0c4e38541e787191f723eec7ff89ad134e25a45fc87ad1f9942b61df84bd06ad42ae8418f6d1706024c7f04d4991ea349c6a450a98baa0d5a853c3bf214b12f4851c37f1b39428638987e0a13f0c541bc8c8f0fc207944e8509d8d122b7a467c8cf15ed426e59485f116191a263448b1aa1330d4c1a6839101d9425e2f481211b1129fe4208a7ea12b0dec2255093820a3b6a844c3151d362fc2096c361025a0da2843cc111db60d9a83dc7270f6529de7af8a76a0ef3b7c2f2506995a2018455e505b959e018455d503b817e00fa808cad5159617c45624f2f836a3cba807cfb5165d3cbe0d685e6939f273c574425b9342096c2274dff81ca162a693c4e71a4d0bd617a82b885070a0c1ae4d0d89ce34325f3c31514ed0d7638d8eb106ba1e925e5ceb106cd0ebe2f285e90c9e2e0a14dc7b905361ec2163c3af07560b1c13a4b3d82a601ca515cac7119e355a50fc37b145522160bf8884930b39bc53048cf95da17c456c4203919e080a468c37520e91c567548bcb143d0efe1df90630e2a024c0908b83104b13847eb4715877e20941e88825077e418c38a826b11a212f42568985090a3f5a4fac0b9007d26168318487184e01bc2f185e91b120a24327900f0f2e41da468c825077e418c1358deb1e5e40dc25e84ad13ea004432f4825877e418c4128853101520961df906320d2209425e8005090e309c0378dff0bd120961df906320f620941df90630e2a11cc2438c27095a01bc25e86f30bd23b7c2d58813165e0fdc8084825877e418c5f346898be22c221dfc82520ba0efc31e85e5097a12ec46843bf8e2a209434483bf1fe123d638c82dd0e3d0efe1df88250d122cf431c871520ba09ac79786f3097a121481d80151db6005c7968f8900c2261418a88f4a0771a9c3c9908d0e3609e4843858a967b209482e85e3206e309a344d05d0c76178c2f284bd0976309c34481a5206d209638a88250de62cf47f84031802a3b14755801700623e22144cca5090e309c03780710bd2048476f8e27003616ac70a865f0e3a02541444b3d877e20943798715097a12b41de8b3d097640ec135847320b619445698c8b165a2c645938cb90f2e1a5439b85ed211a1ae42c5899516fa03844d78b9b157d4206846808ca0b719446528487184e01bc2f48d890495) (ReplayFast.packedGroup 6 0x40b414589ef132d0fc628180111e8e120400885dd04d60fc2281c25b025a00442ed86270bda11cc82e8469100e23d4377906f17f641444aa89b887e30a240bd88d3064a2dea12dc6f5025b096c1f8864b025a189c239850287e30044438812d04b617b42398cda86bb0fbc5c6412d947e04b217bc3151f8904b6438825b0c4e11cc17b812d1f5a192c281412d8022143c43882f70c4a06340c3812d0bba09ac1ae864b0c9a2e141f8435d802221c412d85ed08e62cb481c86eb20a90bde12d80110bda11cc82380110a1e181c039867b0cee19e4096880704b617b4135847305ee1f443ae863b0c7a189c596906f103626e461287fd079e0d72438c48102591ac65a08e2c8a07083459743af863a234a12dc12d08d200442ed8473167e343447a875d12b2006412d83ae8773383440643af8ca2189c2f68b2f103626ec43a900c84b704b400885db08d223d468680190ca206ac4038b6304d63d1c30582a9054a096c42e844e84b704b400885db08d223d4686801916c63d1c15282a9035609ac706844e825b004413582890a1e121c2ee84bd1e8e18040bd88d3064a04b20bdc32304f60f32096c08d19163f22008c011003a119c234817b025a178a0bdc8130bd204843f083b913d104b6358801108ce11a4016825b003a09ac0968503075e194471389e900da05ec3f4c6fb1086113c5b3882e8f5b38245e5882e8a0704b4358801108ce11a4016825b08ca007c00e826b1332025404888710a06197c25e86fb0dde16ac0848fdd062a0dfc3d6806d01da2742281c467003a12ec2f488591c4e140c0bd87e90d21266640389590df6265e2398fb9003e1bbc11a8e951fcd2566324864d003121c6233801d10e123561058a7690e317a48298e270fc61fa444248078c7218f400c41e3803e084423f81e28f93201c58547a5862e0f841c58715878a0b4422541e39ea6078c03946b18dea096a281c8851c4d10fe18e8efa84b70044233825b0bc50a0e4f4907c84b70044233801d025a096c2f48121200d096e008846908ce00b412d82830c9612043e4428384b6193c25d801108ce0484824801884b7004423385e9025a420c090826b087e0074713817b00da27a400f825b041e33c4812425b8506217412d42838c72006417c8282887f09ac008812d08ce04842f4801d13d2389c0bd83f186ba268437c901e86bb216c31c844f05fa006217ac30505070dec224424b956207fc54d420d96422c9c392820c843b235410e422f9ec240f41e2420d96422c9c35a8e1883c709dc17a418984ee329415c412da0820042075c5310a7e1f42016c1211a4e23d400c40118512078c135801101d600b45c085e3205e2e4461384bd0b16358c09688fe805b03ac008802d051209ac7658ddb0bd20ee40c4880b106e1f8c3f2884d0fc208347e44189805a42940c441ef907e332a0c4c289005a03ac0088ecb0bd20ee41e781ef1716189c239818917f610fc826881b137626e44b48c251ffe4002106c1eb06c107be7658ddb08e626444cc86f500423ffc3938b411c3503ae008802d0512078c135881301d640bc79783231e9d03ae2398ecb1bb617a4090815903de29fc32780eb06463b4c00b40eb932226644cb86f500421a5c70785f11336210c53780eb1b52162c3f4844c83df08340f78ecb1bb61bbc813420d841a07be19183c503de358a106c6e914450046016828904d608340088b810bc617947ae8db71722057c1dd82b3045e428441a422f8dea139c144824b0d5e08bc141424b8dea139c04690350e2a1c6a008c20d005a0a241358d7500220fc41f7880b00e620dc3f1884d0a06400a008c26b051235d40c4820d079e11cc125801106ba256401089990d2a1cdc44d86b8849709ac1448d750496376c35887158d4e409a125c26b051235d401685370e2e1bbc1db87e0841b0a241358813041a3d7413f8b58841b09ac14487c1041a0d74020803f0f4a17a45c3824a841b062413582890f8200b41068ddb0bd2409c353824b90e21c7a106c5e1078e1bbc192902683131bd4016c20d0e2a0a24135824b1aea00b46d78e690d62140c6ba818906ba2652734c7171f8d36be1358289041a092c6ba8fc7041a09ac144824b1aea17841e38c1f864a2652016c02d04d60a24106824b183e35d65aa85e106a5307e60f87df0e2e376c74e47178fbe178438b4c1f8d62140c35885e1063a0f3413f83e500e500b6106828904d61f040164b878fbe0da23e0c3231b5d16860b08994805b12b425e824b041a0a24135802d1f8e140c2f08c27078e0f242c5832504fe423c5bd8073039a32a20c4c6b10bc20d4c69383b7079a09fc1428073031226542d09030876f0c941db808d1cd11e962f08b868d6317a41dd871e86a70c8c1a945a1836a03121aec651064a058461a90308497083438a828904d62e042f185e51eba36dc273827f095a12f42d086f904960f141918994849709fc0af8b8117220acc125835d0d5e409a125c15f077a092a2d0c20d05123d7413f871504d61bf41f183c5183e40f43e082b8841b08340538288841b3ebc37c820c887f2c942958b30841b35d40f182890d623b2c2f4815902423ebc38a8ff706462fec1358473097a10fc1e28dc3041a09ec0f785a100e6192431c84850f4a31e482b89ad16422c3c79d8ae4887f3b2c2f483bb165e0564090832308e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182428a4cf18626243266dc31d16c50ece7a98f47199a096c18183b2999b3d1c13f8ccd0e39317e00a8c5e999b177c1e54ccb8cda19ac0ca888f126a152c23d84f90d7132965b18de11f55325e4858812990b21a47454c7382b2199a5f9cd45062e2d8e1e383c502b22d8a5acc74700222d625e5c373062a126c24b8f87148641d24d5c6ad13552e462d385a90936125c087908d0cf12e360e48cf6843308643bc8da0970f13fc35c4b858aba216c154874902390aa603981cd05512d8e13f807296b31d1c27086030a292cfe01d80390d9529fe270851494ef0f747304a678bea388a0f1c5c503c5000e2398d3d000524561538a668e1b002c10b84910d95148e23d87410d711186291890e8813206c4dc8891184a26ec4b48efd1c5a268c6718ba309f60a740bb85211d2e243a0d1c5270076068c0418893122a249c2048461092222f422f83a50e19289e4b38c251d111186293859508c21242511c85b13fb073c64b49ef8aba16e434349cd8b0e163c2e6877a9333216c2ae85b90c6e0474126868685cb0c7420682e4874307fc71642f3912230946cb82f317450a264dc83a10511265e0878497008525667c3836292ab03842c74871999a206a3f4c4d10e0d1f964c189bc8f8f17ec2fc88828f7f173459a47a5820200fa36bc69f0d8d147628e8527131a34cc685468b8b5e12d42d443af81d20eba1d4c3d506160ea2341c635104519ee2018d5c8ccf3d4c243c31d1f1d119e7a385e488cb40c45c043f18c9e3c3a1f7c3251c610efe27484710e3214f41df43bd990a20721dccd3302590ebe7a3858e868f125c23842f38bda13442f1418d82c22e0446983c70bd63d1c126818d0a0a1892172c26707890abe2c789fd0b0d0aa6126826a851b10345ac4289984a3752135c68d09821a2a126c60319fd08b627387810e31078e30085868313138c00c414b80e23bb2096cb191a162c82008c0030dde000c09680110bda09ac239814b1b6a34140c4860b049a336a0c4c26b000604b40a58db5106a40843cc86d71062341478d801103120a2479b848108e621247d641898a1e35942f5815f0ccd05ee00c815f0bd5052e001801102f6182c28786f30dd6062414484650c2204b423385eb1dbe00740b1814b141217b42398cdb16c60a9c7f64189802205ec3058a09000604b428785ed08e612b46138de3208612f437585a719b505ee001812d002209ac0bd828908ce17ac0c08edf0dd61bcc60c902482f70044096826b03c63d1c0c485df11a60fc43ef817a8313078c001812d00223d1c2f684730bd60584116818908d21aac4ca422d8dd6000a0f1c0110a1e000c09685ed08e6309c6f186eb1d9e181c0398189a086411a0bdc27f075d000e0f1850302f600442878487025a078c50484bd095a17b4135847300060ef46828cdb16c60aa441e880c800705ec61380110a1e121c09681e30bd6184400e84bd1bc612b42f6847303123e7c0b1809300060efc66d400382f6309c008850f090e04b40f185eb003a18440c48163012212b425e8f9f1412378c2f6800316c60aa41dc4003890e007c2398bfb051a40e45f9800312163d840f986bc831305ec61380110a1e121c09681e30bd6282425d8de3095a09ac1f7904302be08b437e879d0a8200641798188845b05ec61380110a1e121c09681e30bd6057c50483ef097612b413586f9045a2032117cb19155234ac55f422d8f7e19ec11741e382f604b4135822d03c629fc76741e383c605ec008850f045a1bec243801f003a12f425d8c27025a09ac76785eb0c0e3b7c0b18091034a08d434787e506cd078e0bd80110a1e08b437d86f5090e12ec6f18c27095a04b41358ecf0bd6181c0af807320861e742a0801910b21e940f1422d82f600442878487003a12f425d8c27025a3b3c2f58607055e08b40b181a510921a3a116c26b0022143c0bd8487025a3b3c25682af045a181c0398c270bd6378c2f6847302be410c66d87c7108a00643c68832855f0044287817b090e04b47678607184e17ac00e84bd0976378c25685ed08e60abc0b18f9f0126069434782e51c1a0efa172cbfb10b64112157c0110a1e05ec6f18d6284f7212464d422d939a1a0c1de417b825a09ac1a38a2702f61204144417b825a004425687e90c163d1c135817b0f3a0fc425d848102c2177c0af90270a820c8c13d8031078a08b415782e482f73d1c0bd827f16c51fa637a83468f8f1e2c41987c70a810ede110901282f7182c7a3817b0fbe1abc4698161204d05ee821827f0bbe139c0bd88d3076e0f2233dc277207d19e6021803f0b590fc62f5817b11a60c948114347890200447a3850f04d60a247a9831d078e0f140b0834684b73d4c13f87c10422096a1d7cf470e3e177c1d7425b86063d4c15c412d825a00442ee850f04d6096c1f886370c9619243268679097a12b437d86ef0b563b6c33d85030c4a01b40c5818d1fba0de4700467b8cf60d74504467b8c4a06345c2467987e2192c31b80110bba09ac2bf8f4709020a24469817b064a3f2233bcaa716522b4455e8a8f03fe0db403345db9ea60f221f8c12d0a060fc4135812d14fe096c008850f0bb618940368187031a1fa22edc3f100223d1c13585dd075e120485343f1825a0fc4281c84f18e50fc612d812d0022143c13585031c260fc42438de30c4a007c37d86ef00da) (ReplayFast.packedGroup 6 0xfbc1e382db04fe10447a384649773067c7f84b99934a357248fcc250ff60cbc48f4b919e7a3d1a4c3c3310d79209e2e08827130e120466c4b8d88ae2c324c3c82714ae3a9c4c34b858b4e125c1bd8a430b7a409a110c2211f31060e0c18185069d2d8e571845715cd2d66579845715ed2d5605880d694af17346e749d780e626861058434833f067c597493b82b217a429b8de3078d239616d83c691330c2c45f467f85fa1e0c33f487d92fa25923f4c97d0fd1201e00c88988f8b259c6288ebf12311f0e1c3820b04b91ef61bd87718b7a290c50f466f8142027433945bd863e295a2d0cf5316c516260fc82c6847b08f4642419f8df2067a293c731168205e2245c31506c1116e2be857501aa33aa204c27f07de08144ca43f584162f9a1d9c08f09d90a8e0bc8882845b1abc11682a3002d0eb600f86ad1efd0a8e3c1908c849b22cc00a4205840a09f415c421f8d5a13a44d2418d864a063410f8014845f0c5c78c8072833f28fc596822f05462b4c596819f0f7a1f143e1872315522c6453889ff0f521d245af874702ce0eb41268b0f000e0ecc0dd83f519b62b921fac69519d217c46db83d9134e26c45b58bf912c224dc3378c4d0a9509365698aa9163209340e68ca90ba62a441d98abf07aa375a1d9c3f519ed0eb60b38ad31552189c1d68cdb1f4e001a1d6c62715a62cb434a8a71147227fc57283b3161e18ac31786311b6e0f6474583ac8767189c5c242a3965a08bc0cf8d2716bd067e51f8b2d033e08be1178b1916421dbc53889ff0812206c69a812c845f2cb4590872d15522c641178ad305462afc83f86228547189c58c8b210ede0dcc12dc31505e625cc4dc8cf90b7a0952117c62716322aa4590876f0d2a0e6c1798b21163229c451c8973137204b43b882550a4e32ca0cfcb2d00222aa42458abf03fe067c12d822f15a6001c1ea830b0b8a180440385891376031c47b833c845f122c5548abf033e096c67f856d165a004458c869514e227fc6868f53161e0ecc4dd89b912d2309411782a31bbe2ee402f892108fa116c4658309081a2d8a12dc6271f4e403c2d9868b02223dac5c8419f89162afc596801116321a545548a71147227fc3d48ae504b6239458780070be236dc1ec8ad31c3624ec43a8c4b1a6608642d089a115ea15840b981df0b2e329c43e881f033e24324d0c347132a0584192818d18660f343268285002926663578323173124ee4af89ad1376377c626881b00be2dac3bc893b168a152c0ca866e91cb122c58c825b15ca2afc59686951552239457a8561100e26ec4b482a30a462662403c81f100e03ec5694999957e2c6434a8a71147227fc4dd89b912d221f44658c25045e0c3c53b89d6900f15745ac8f531036207c3ae84031fd62e146ba8b6305fa201c60f48e590b6157431b85b9133237a43478783039238d212dc0110c4e096c003900f15a60d1c6f48de3055226542d0cb550f8213847a942a9864a063212dc627157e2cb4554855d16b2216c5c282a90eba1e043c1825b1c6a2b4c0e483d501f609ac2f68bec84b7378c12d448b965a004458c8695155229c451c89ff0f52122c67f87bf03c62a4458785a115a623945c68af5134226ec4dc89bf12d234cc6128961054608644348ccb14ce017c5b5893b17e5332e3bb848f0d8d2fce5a2854b1a2926867af881f08060c541b98e3d13420d3c0e881a71fc602446954b8d99fe3d7c2d9834700aa16347a380e1060634f44ca48e583c6189c80785b3068e1634070870d8cb619e22d0ccff062e35145f98de309ce1e04666901689172cb40088b190d2a2aa45388a3913fe1ea45728b8d161e17c46db85a115a60f64472870d09162bd40b98c6b189a206c1678cca89170f6434a8db70be229c451c89ff0f520d1c32686491c6a1e0c8468995015637644dd89b9137e34cc612896110d2017c443893b1b5e1ddc205848a9bb3207c201837314851c3658783d914e227fc3d4870d15ea05cc6268e0c8e1b1ea46f48f871bb21ddc626870d1375376658783d90d2a36dc2f88a7113fe38344dc89bf184a2584434805f12763762706c695161e36dc2f88a71147227fc40d881f0ef2332e64289ad136225a44b08cca9bb32c3c6d7c54b0cd5239658c8aa9165a2b9434a8b8d161e0f6400885a115a636dc5388a3913fe189c807862b0c5e18c447283ad00de13842f58edf0d1523963178a71147227fc2018819190a26b4386cd33062a0dcc6d0821506c10eb634a83ad0ef2376410c43ad968a224c49383ac87b30a8c3a18dae875b239437f8b6b02ce21a41ec8625135a269c2f28d3317de051c38682750759168618b83e11c1a386c5f98b4d078a13842d0815f050a1ab411680189c372c3c5728b2d14e227fc3d484031bc6207c273878102e62d5480b871d15ea052c7948c329c1b189c80783471bd2378c5f98b4d09c216826f4c7810aa6126c6f44b8d8aba216c5c6863d0c7238d43c19060971b15745ac8f5f10b60aa45c283030f021e0c5c68e349bc7108420f8e348b432d542d04db78e82148c6d7cb4119d135767a38f5c9a7b09f47fe43478d5a13a41a34d2b846a0d9a693c15907ca121a66dcf47075e03a47ed4b7b9ea6103466d43b39036207c3ae840319fe3d4c5b183b304b61f043ef832500aa3d7438c84e916f5343600881e299ff1d1c2708559090a)) (q (ReplayFast.packedGroup 6 0x28ac55949038d3a38a2438c4e7134920a62738a1a902b0e1c103835490230e1c6c047c9962e427463f42bf88360afa3c6c2ff08911c3e28985e28af71e3420d88328a4b10ac71a44c3884e0aa404544bf8a0a17aa258c5e50b1e06bc7f0429d92ce3094448829c8883139c5cc44098286102468283b91915102620c814287f71e3441743ed908e326a1d7c31d075d0ee63c68cba875f108c7b28f3e853b365c4d18ce30e5a38b401584fb079e05dc14e83c51106099c49587090a4a1c2a1c6c7c916450afe2158ec4857310944cc808c852740dc106c5e51fc2163a016c6ad09d200b20d1c06d075d067e20e86511065054e4148f748207040c01f4143810a2cba096cb89131e1da46d082bf0f6503c64848ee281bb182c407880b07da242c28885072106163a042cbb9033e1bf411b80dd02862c645938abf15221d9c0428b210e4a03c40d1812d05262b941c68fb5041a36c423989b90b1e22443bd8d6b09a217a2096cb0f16421c9458c8767147227fc11b85ed0c162824572828f01a60ae4317862b02a6158c2b283b9137625a46998bb7025a07e4006c00d09210ee6404881d08060dec12e41a3810a050c06e8bb90c0a12c40cf8b27010a2c843928b190ece037455f86fd046e2b940d1820d10e636c46a9847b137626e44de82bf12d222444c787311ad61ec4176851905b7243c49888f083472ee44298627028b181464e40f1833e2c9c0428b210e4a050c54880dd157e2c645dc86fd046e00440788b0f03460a4c5728813071a161c40584411f6a130c0a24293961e1c945388a3913fe0a4c4398db11aa626ec15f896910ea1cc409a82ed1b1a23ba149cb0f0e4a1d9c5388a3913fe189c2f184d11ad626044c1889112d221d469989bd13162edc39888b1103a1ec40fc82cb1b1a0a4a0d1cb21163228e44ff82370bda182c3078a0915ca2a7414782ff01a60ae431581a285731c944398db11aa626ec15f82ed12d221d447681351d6a331a0d1cb210e4a2c643b3869514e218bc0a982b90d7625945be8bf9177625f440e812d11620b2c0d142b98ac62c8458c8767147227fc0f981f9057232d41338925175212441dc898082a72c843928b190ece1a545388a3913fe301c2bb847912822fe45dd88bf103a04b4458830d061e15ea078cb210e4a2c643b38695147227fc30281e315ca214c40a8a9d07ce155c28a8ad309a20c2c6b58981130622444b488cb120626f44c58bb70aca13f440d881d0f6207e44318292810b2c640cf8b270ece1a540a18a9101ba2afc5388a3913fe2ee44a88b0f01e21c8c4fc874d02ce1844042815315ca0b6c569838d1f6a2bd4126881b0ad2159c4dd89bd12d2263c5db8ed90e1d0e363b385b300aa162c25f877b071a21c216dc6111eba056416d893b0bd20c8c274891682a7059c39187670d2a29c451c881115a60fec2b1856503a625945fc881b0c4e390c0a941d38d2a10220a9ca71147227fc313862f0c62178c2f284e702a6055c71a89950576074c5a343fb8616093473588bf131625043d88665198d03c65dc801101e2182c2c780a71fae138484140f192a22c640cf8b270ece1a5406e8abf17722b9407880a715a60fec5f94409976e190435c43fb881203c60a1895115ca004458c819f164e1d9c34a80dd157e2ee437e860f141218440788a9d05fe0fec1028ad314fe2fce7da8af517db15841264a7f868e2654190810f0d161774062495187a22ee2408c159090d13063bd858a8963171444e81e30ef63db2204c0111772067c1a38fd709c229fc6a484b109821f7c842426b8a5a157c299871882872ee40cf86fd00960e4c1358b19164e050c59081450c4e2044807425d9412201417f844a828b1c9482888731aa626ec10a82e712d2254412e41439632067c59387670d2a037455f86fd177209ac0a18fb515ea05143a589f9081217345728561049a31cc56944099772037455f8b190d2a050c0a28723033e1bf41358fb5164e1d9c025838d1035051657a819f0dfa2ee41358fb516322c9c3b3804b002205142e68ae50ac2093456980a707f70f9c50482ff08121ab41df414595ea3ed458c8b270ece05142c38ae50ac2029c569824d9cd63a320a2caf51f6a2c9c3b38b0f0bda182c3078a0915ca15846bf8489098e150c296855f0cfa14cc4ae871d1cd609fc5694143833e1bf45dc826b0726012c2e08145033e170437e8bb90726012c06e801107f60d1c2e083930096182c3078a09153a0bfc1028995020605040a18dc7038e30cc12641458e9627e430881cb028a050c072817d18662fb21fdc81307ce2a741fd84e10bd2420c76f814097db157c2f485e5184e313a531c161011d09ae1c9804b0c0a214c0e785d3193209ac31c863d1ef63b6a4d0cd3319f125fe2e68586871b26ec4de89691a66263c3d885430d2a1d9c0018a62845f27e440940dd9772067c37e838d07ee2fb4409897f070e08bc1c3820701ba3e521c6c19f17721bf41fb838d1342204c4bfcd2917ce1c8c58c869503e6082c35d807312ca141c5fc8cf520a108be1fb834d06aa0c6406ec3f710261d2c4fc874d045e037484184e912a508be0ac897f045d2fb61c383f70c162824308820b1fa90e361fb89a1062a0e324d0c60f134228221c6c813071a038c4fc44658abe131a1f7c3151d42315c74d86490c9a316a16dc32502c2) (q (ReplayFast.packedGroup 6 0x270618585f11382355a3b4cbdb14e228e44ff81f303f207fc1008aa916d6220c182885f0d92123454886cb0d8e167407b8e708d930e4c75b421b8ed2086c3644b8d964e2c645388a390e4a074a532c62b1b6102be05782c6817f02fc4278a64970b141c3ab4a8b86f20c543f0834f0da203b24cbc5bf0b52265c2d34a65834a2f9246cc859183519a6586899d1f7a19a4547486b8ad221aa078c3d70be218ac46c886901e122963158f0290ef427454587e390ee355a1ccc5d7073102fe05f81a50f9321645f2425990b2175474940bf993a09641d68259017e12ee5888b09171a2c4a1d6c38b072a3f7205fc0bf04b22c6c56f909d162e1cdc3e489ad10ea312c4d38bf9136225840d283ad15722b3418584bb07aa23dc58e8a65145a27cc5b284fd114a2a2c06980a3067a2d1410081f91b1912ee58e89f315de3efc2b08c1f0b2e028c72e43ad9a7212ea05fc259017e3f741d68cf115821a54573825915aa1f8c41ccb3115ee3f045f643ad84b202fc0d28839075922960d28c58907309647ee87e38b7e16a42d38b850222126c24b841500610eb665983ad15d22cac57c8ac30e6e1a541858c1e875b36e45b185f119662d6422b862b157a2a3c7d28245109626b205fc259075a02fc61443ad834a34e205fc259190a2d8c5ac8457075a18ac4fd8a6d062a05cc7f790510806390c32d83630bca02fc81346698cd233ea1d6c31504b2052c6738c8516c62d6422b862b13f629b40b98fef20a2100c3b7865b075a0d8c4fa82e70a0a204212cc37f034a2f3a0bec0bb02fa03b20d2c259034a096c691860b0fc6162c2f2858702fa00444fc90aa84b7343412d46c58c1e282448582b510191a2e0878d5484b7096437d825a84bb2824308860f0706140c54e82ff04ba114c20b81d084b720e412d8259034a1a2c4528cf48d171a2c2df810f05ce169c235853500860c7c3f086af0d8934560038acc99eb3c9c65dca9915ae2b0c55689cf164a321e18586a295331ea4784800720b62b1c54c8acb13973edc437483984b21bec12d82590dea33d212dc25904b60692362c4ed00de183c83b44d38a06213c1c58eef07ee23845048c8706830ad479e8cbb0699096e18a83790a06213c470851309a60ad450441a59a1a2e1c12d8b1d0d8a2b3412c81a516120d044e58ab88683096437d825b16362e1c58b8737163a096436283410b962c54826875300221efc2c3858d009a17b430480e105e620e44dc85431a0e131c57784971fc62dd2362cd0d0d8932ee05e80ec8d8b096c3628ab904b62c7412d8acd170e09644e5c6fb00c11b1612c825b170e2c5c58e89cb162a1db458d872715be2c2467489ad134e25a45fc8e2d1a0e1bec0f986c515dd313e58d8adf0f9226b44d38c4b17f212ea4e5ccbb189d12ee5848b1d15de3fbc66b81de852711342298415060d069630081e30976272c60a81a50525096e12d8d0d993a096212dc2590df6096a682c9a7100133fe2d78e21007d096e12c876d04b533d68348b2a99e32ca43b38b3099cf144c3ad425b84b62e1c7ee4a0d87163672232c043011e11921a1d04d0ebe2c921a0cb870682004424284810eb60adc15a89750cb6409a1a0cb8704b2172c3df858d01c2161c7a38ceb0cb6409c3568e0b1be213a41df8341068617ac1588da90891096e12c825b170e0c541bc8ce70ea600442e58f5b0f7e161c2c68a0d0c123f8c6aa873f02262f2c352473f862a024420b82350e7d33ae30085c70b0d339e37d876e98db31b46744cd9978630dc10a840320660772362c3790d8933364fa89d099771bec12c425b84b609642df85a70d1632e60888bca84b709641ab825a99673f9456b43578ba20d5a12dcb8704b2096c64e8b1118532ca45988fc10ece206c4dd8c4b1a663a7c45880f31851096e5c3825904b6321464ec843193532165958ae9139e2c4c39b85f10ff226b44b4887506f230fc2bb81f319cd096e5c382590df61dbc22b825b163d31ce0f08040989f09643b7c38b0cb60c5484f87e11aaa1ab44fa425b8ede096a613cf3b16823862362c6c517e1096e1c5825a970f1bd412c44098c1632720cfc999033d0b9e2f18f350bd50b6e1858d4084b32c6420481430dfa096416d8d69028509660a18a7f02860b9c3ca87971c6a107420486fd170e390c12c85e4970f10245938b2d0e6e2b4c17381430f2a1e5c71a818f0eba2c6434a8a7113fe17b43fc8cb9135a26bc2398d33184e2afc6278ae5170e2bd45f9812d0d8e0c446784b878cb62e1a627cb1908122c9c39b85ed0ff226b44b48c3f03e6182421a4c2788122c9c39b87f9163226b44b48c3f031e0c2c0fc8c270e6e1fe44d68d33135e2c6434a8a7113fe2bd4779812d0d8e15a44864259835a392412c4c2782221a2a173cd9102850b6e5968b2716421c943af8ad3046e0bcc4c587b305ce0b6c2f685e50bc613445d18981130625a44d78c3f1ff237540f98387079e0d547f0841d034a112216dcb2716421d7c39287b30f622cb48238d6709ea26b44d78969130630fc4818ba9052e0b6a292c41b0a49307e2f88ef497e73ba457a4bb98a7213b216dc51904de0b6c1764b998126007427181630bd505fe0bf8072970f1a2c5c3810d1db52e1e1a3803f0d152cce0888eda94ff20f45994a2b89f62e1a4d2c6951571266604980910f4125464248c049213) (ReplayFast.packedGroup 6 0x247c3b790511fea31b215fc26d09a612ec6428315017e3854709838b08ae27ec536866902e6413462a876f0cb6100c3f08c370d5a06d476d89f5001e390429b88110bd22784289871c84db134c1ad425b90ae3b4207cc0bf005f193c32888430716106474a802f210d03c605f8627155e2acc55b80f9157a096c5618767103626ec4dc89bf184a25840788f27109e281465d40f1989621d45588ac101e217c4781425b817e2abc55980f9157a2ac455b85610c9e19444218f0b1e2620bc75887971576096c1368eef1aea0afa136cab1158222fc2f889a71acd096e1848efa81f303e400386f704b503e6327865113fa3c4a042c38f17ad01161908112801b01140068ae516322b4c07c86950c762cbc042830b15ea158458c8a3914e2189c7358bf3117e25cc4dc8981135a25941368a3f164e1d9c63a8ccb10461234011892d0e5e0f44590472f9ad61cbc26a426d8c762cbc31e86391c6a15843138b2d04da33bc593426d87aa158473589b912e628e453889ff10b60bf42ae8d950faa1d743c1872310462c8440087090bf217ec1368ccb1d1503e60068b190d2a00345878ad315ca2bd42b08b19008a03e441c8a3f1a4e2c9a41cc839161d03e61858af50c4e322c43b883d147e2c9c15d8561163228e453889ff119a22fc4bb8c0d11d625942478bcf1dc62fb45a280f9171a3b1c590487795ea158441cc9c116591f761c08f9c8a374054030400d8eda011400682450d2a2bbc56f8acd064e2c6c0918d15123e21da091c64f0ca2210c0918eaa86b72d8c574425b90ae0e541828ded0cbe06dc6e942459e4e2fea091c41b105e1e5c5fd400d808a189c0068a2d16122b7c4f98aef159a15841858123163a39ac46588cd12ba26e44d68c0d179e09143448243163509167938a3f162a341c58b41238c9e19447558843083620bc3cb8b1513fa2c5c5778adf0ac22b34122830b0d46372c551400d808a189c193825b0fba048c5638af913ce288456c8af30ece206c12689bb137226f42b2856312d234cc612898f12122bdc2818723116231d43d881350a360032091c7dd04b6189c1ad8839024622f4467c84f1cd922f66598ad482472b4456b83271502048c793884f140a2a62091cacb0ac24044091483986b61f7412d86270616158419388390a06213c39188bd16fa281467a8623154d20e62b088391a822c346778b12907333c441c435b8fba096c3138ae916c62ba45718767103626ec6998969064e3c9c2818ae10e460d6c35d88b11aa61bec1ca8ed48fbb1944327825b13c61f745638ad11e5a357c421841b105e1e5c54088cf057e3bbc0e848cf959e2b548088727168633223eec25b0c9e19444f18d5f048b210c328864f0c4e09147938eef1c760afc3d08cd2857f140c7938843083620bc16b844f153a30a428385e9018627a2122c30b10860afc5768af7119e3ddc54283d50836034c6ab8245105e26b40dd82d711ee39f422842bf8616210c2b087dd057e20bc7588919129e3b8c1bf8d5a8fbb158418583d512321f744a788fd1dc603cc6a08a89100e05a44598aa093c7210c56287690616106c417875d05ae1e5c4f185031dde1c8c6ae8d7583a2357e1cb85d71b393576228844f06d60e541e78ba51535278e570830b143a278c56e8ad915c62b9c1ea8d5f0e4e40ac13889ad135e25a4465898310d6240c48d84590d71096e51f862704b62b1c7e88ac5159640446ae8ad702462e245404123998e25045fc8c43117e0dfc6358ee30612048a6aec64f0ca227f47964b89872e175c5f5425b864e2e2412d4d418ac2270212dc85704b52e26327865113fa0dfc20c908693fb106c4fe4769802a00643b449fd907e0fea48fc5d700961bec722865f036a06ac6e04769802e266a12dcc2b000d05162b3848d12ed011605f8b190d2a247c05f8ad304b60114429814481eb260c45e404586162c6459683d5008a09ec7f8404595ca2bd42b08919129e22f45c488bf115623cc4a0885b13fa157454880d302d230e46648339067a2aa423d85ed0bf60dac0f98769060a1a3407a82650376011408f491f817e2c6434a80bf15ca247c5694bcf81aa17cc2bb491f961e2bd42b08b1914e227fc4e08b2d113225944a0891f1cd625cc5f68bce9a4f2cbc8078cef8ece09325f6ce5519062dac76080d50aed2f3e2b08a3914e2253c4dc8bed17b62f3c5a24c838e7608045db4bcf89fa2f3a48fcb0f15ea15844e08b2d147e2c9a3bac029123d1cd63ba873485131c9c144473d87ae1cf262ac8171fdd0976302825c8a1b2134286468b80361a2a002c60b00090aae1558dcc86871ea41a149cd86423c7a1f5c3eb1a4d090e737824292771f7c67748098c32320a1f2c3e5127506360b0818c84bb213c12e4465807a119207dc81701f514362e3850c8e2b123c62a468b86421a2a350c60b13991a062078714800b00142784031803200c2155c8090555086e350821a8cff1a0433f45858b0a42aa69ec64b1e6d28be1858a2e87df0ddc1f742b98f2e0ae24a8c64712a11f0e17f87c286871b0c1a14cdb80da336a69ac30b1ff534663558d189a570dec7bd4d27862a36624ecc43b13b12f8e3578be28af7211c2bd44f18c16161a230c4f108c134761b98f949a1b0254791490f89e2243a614c2b71a39217e5b58883168a086c42f4bed93722d945e7cd69165d)))) (q (q (ReplayFast.packedGroup 6 0x23c2718a3b1de11eb65378ab31086327420c837f0c961eb255cc41906fe393a55bc84317c929a63748a689567210c3288c0490531e444144aaf84560e0c7c54a9991ca11ac47a4a8b96a62742544c4e91de12a163c98720932f010c020808d132e1b9435387a294e717ac2f18181173129a63c28f4894a71e6c04684991c05290e2128f1a947f08cc3724133893e16fc40185ab0fe204cc0264a318eda358c35386ab0d521f7c206837f09a73f3426981610cd1287e667881a93ef0a9414549f18a7614fc36f46698cd20f32488c91115c512fe0b084bf1701128e2518470897f12fc6b249e991ea316c5cf86e085c70b8c3d149e78e0e1f9440e49e38dd2269642b8be4932f010402186e292ef127479c496d8a7214d468c4957909e35da49ac019002e0fea48fc6e30dbe0b843d149118ec22b82032c065162524261c18df691eb1b8c75886de91cb14e429a86de8a7b1b8429e86e2919b3d4c226487b82fa0f2a3b6c76d017d215616883c48f3b1a74384468b89ba14521d6c325185d0d4e6de881e85532154615425d856a084a122cb5915dd048e091815f05520d4c04541238122024c12240bf824603bc3258a3b017d03e6211883081df048c12e80bf0c9a192407c85bf19861e740188753075a36943f8801101de1a2c20a804d0e06409c24b84c70a5a157c2858fca8f3b048c380c5bf013103e6091825d017e19343248f2719860eb407c46f795722b0c7838ac08b43034c19e43bf85fa10542d040f9806210545218703204e382c35684e9077e03e484b850f80de01b43ad446d90f61fe2234c9f7146229a45b643fb808600fc2d742ab872a215c6d3417b812602440af808b02f60a2c28285da84bb103412e82ab063a0dfc0918e9b009a152c10a8a431ac607ac26982351c1611a423682d305b20f141e683cf1b52114442b84bb06b616fc4cb84c70c4e150c7e7902b0be21c02155c84f055635da12ec12306fe30f4088840d1486152c18e8e9b07f61b442de8c11143e138c25085eb0bc6056412e86250a16143c289854113561e7442b83050dee1f5245ec2fb1163089c13148a791ca0f2a397c72d157512e63fe87fb0e5a0e321fdc3830da21cbc1c186d107f50fbe26684cb0a12157a077c5bf02120e1462c80ef097216aa077c3ef02120e1434580ee90ef0e0c6d148398bd63be42f24821870636ca1fdc6490c9a168c60883fa9007132c2348eba8e5f192432690188da30c7420f8ecc89a700fc0208364824700340918843082620c4269872e8b43114422583f9830a0742091c25b02462be4577800d07f22d621b7c36f0ff90cc64538cc6833f37e448a412384b6048c1c5800d062e0f846fd83eb081a067c54583c51b9224520cfc38b062e0f841a7840d186e382c3e089f482470034091819f066113be7b482aa8663048c5fd84ef1fea12ec1ad8877183e20e42f887f9135a269c4b48bf910422b0c19886ba89df00341fcc84f0a0635dc50482b107f1048e0068f2709de210c09181e70da113be793835b10ee003479384bb0be215841cd840d063a0dfc61e854b1c161684079821509de22c45618b1d140e290453c8b2b0d2a1cdc4ab848d091e22f4556862312ca25b45be8bbb188630344d78ee3179e329c401862d07b6217a45ecc3d081a16f450f81011b062a541e78cc918ee200a458c5f10c56077c4a78c4b17fe30944af89bb02e230ec67487fd130a19b467d8c6b1e9a0654167891090ef12ec0068b1b16522cc4206837f187a152c07982151d3e35f445848398be2347c4a0887517f226b43fc89f1104318ac82847d98be218ac40f8b731a3d067e4218413033e20c4397c82f0c9e3ac41bf8cae887f0854206843e8daf3a0c6d846d189a6018a362d04d10411ace2b08c48857f036407f80c485730afc15c8062857f079c00b8ff3057d0d6e1ad8ade8d131d6c6738b94877f13a46a483bf11ea40b4767406398223b6c18e80628cd3234c145454b863a0d82292c48d0dad1176246845d0d8d134e32884271061130e2f981bf0cd90fee18e8d2487e31b4450a43c1884e0afa0f3c1e7064a058461a42bf82be0d4c15cc0910ca20914261426d8bae1bec539424589d205ea0f3c797050a0ae435684e90e41048e327819709ce1e545a785eb0296339c1e0871c81f3052c673402f863a0d8c0f38368801b00bc58c8695005e03e45978ad3001a2afc8078af515ca158458c831506e6048c5968a3f07ee3474593834d018e1d9c0f9881b137625a443a8bb719e615da091caf50ac21c545878a3914e227fc2f8845702e6206c5b2881f0ef2223c49a812312ba19f46db854a82472ffc6128e55047903e6017800d157e2bd45698ae50ac22c6434a8419062a0e7c1b980f106c203cc10a895701f220f452983f70d8a0d3207ccb270d2a15845878a7113fe2cb42f8873701f21fe41898311135a26bc625812d0b3618b448640f1908e03c41f88c8b0a4a0fea07ccb2d161e3bdc59340f1908e20c41f88524805f003405f8627005e1f5c3ec824501e203e45848adf15de1a2458d8123163a1acc4a789b903be335c40f40f9801a1a5401740f1934a00be05f80f11572134c017825b189d03c607884d301f2096c05f862704da2c445988cf1103626ec6258d331d3e03cc5e38bc284db134c1368b5915f109b613684d3017e189c25d8c85057e) (ReplayFast.packedGroup 6 0x2340f48a3683c719443278b910009054e5ca8005800a180431d85c50bc6054c5c1855110921a1a0a9c1e3000b138c0028277053a2c8459382b308e612141798bfb02a62c643928b2d0ebe383c4d185ed12ca1fa42f142f39b220c5481087e10bc6183417941538b0a182c2f285e320b2054a159c29d04ee00140d18d91062a1f8417982b307e226643048ef108de2ee2179cd911eb21e6435486db10720ed41b481af20bd0ace13b800509610a7613b84e3053a11cc5908b270d2e1c9415988df1ff10ace0028b62853b09dc271856d056617b43058ff516422c9c55f8b2d15a63fe41ea89af13060bcc58c875f12062aec28c829c85e7138c55f8b21164e0acc30582771ff226b44b4886f155226bc4c186971fea00143618f591b223a943ae87990e0e38d4268842b05ce08ea164c53508d620e2159c00505010a661c98df4850701bc26e808b02c50a064bf82c884ef09dc18b800509c635cc593828108e60c0459683ad0bda383a140c4e316422c9c3928b0f14e227fc13b83171ae60c9c1cd80050ada0acc596828316321d7c179898b0f661ec476c8545053a17b42fb85e309a20a0414c83de875b121424083ad0bc50c063058a5706010eb65dc8b9685671efc1804277800a138c2b68b21164e2c3c34b872504ee2cb41418b190ebe0bcc4c587b10a8a0a742f685e30bca2e042688159174626044b48d61055d0a7634b8d671c1e26bc4c181e517450a0e2718b2d164e290c5cb875d0f3238d40af85e50bd617b42688d6717422e8a13bc60b0bca1a8413b85e285031c1c5d08ffe84ef40845cb41bf8e4e26bc4c1890281bb19443278a63002e1192061cb29157a0f54568400589c62c84593869701ba11cc1d680dd1d9612142408473000a138c5908c8b0ca2193c7b682b30b0a35bc25580c30f3634645eb4153992e34a43ab8d891215037600284e319160aec5878b27164228e44ff86270f7e2a4406e85ed1e8e182c1478b2d1b2e26c44b0866b0cda06fc0de89d281bb00143df84e30c962c84593872519160aec5878a7113fe25542c3858f05062c643af827715a6420c268852d1756240c37e8983112208dc4d7898b1db21ecc06e8b2d10d20f5c5b440dd89c6322c0a980dc84ef138c5908b2716321d7c32587bf12aa38240d187250d2e322c5388425062e0f945968753053a262c3d8854304ee0f341e285e10a2a351213bc277050201cc345899487cb0c5c2718c8b084a3e8c6b842838f363d0c6c5400589c62c845938697050611cc00283ad8bda182c7078b2c800b0a0c7658485090211cc2718abf16422c9c39286970c962bd45878a3913fe3db41598ad30616001458c86b911521d7c4da896512ce15a42b3848f12fa262c481879d1db2394426a400589c62c841418473090212147658f6d05662b4c0a38abf164e322c3cd8005165a3fe446189ad134e100c4b48bef10de34d45548267152d00162718c8b0f36001425584bd147d0ace328864f1bb605644ca8073171a0f3c7a882b3165a379c295428389c62afc5908b0f164e322c325856d050617b43058b2d1b2e26b44d789a712d234cc4c7886f15520eb456983e508b310a43cd86f304521b843ef8e56875b138c59a8c8a8507138c55f8b21164e2c3c645864b0ada0a0c5698b8b165a3fe44d689af134e25a4699898f10de2aa41f2879b07590f961ea8b270e4a1a5c57a8a3913fe2c6429586bb0ebe01fc22e847d1476246a1d6c4e319162e7c37982290dc21f7c2c780b908520da2141c4e316420a0c2718b27165a138c3928c8b084a0eb418e83e5055d0eb634b83ad1bb60c940b0826709a20f1c38583cf130626bc671428389c6322c21284f108c61a842e685e906ba2e1440988ff075a0c9405c8fa283cb11645d7890e8187030c04683190fc207941418d4517192f5e2148f751c392f1e5258cac966b109459a4a3b8d2e28ec44c490b992e242c7a04bab88d638aa27dc4fb09ea19aa5cfc6f30452294c35586e0973b1a5c5914a73893211c237ec6fd009a1322525c6a90d5602324f0c6f304bd075e525809509ce29cc047871d03ae03844f0901c973310746d544418f2a139c5d584408d3f1e5c6c841458d3e05125cac83d0c3d2e460f3806287770ddc1b143018c16178c2f2815907762e5c2118d7120421dec23142658602082c1324a0182be018a258c20d133212c21ddc3bb1402204a14ac31d19da0a525c6c323002e0a047f983c4971720f460041898c9602542538e21031121c63c78db50d4e3d1c4388f5916e710747544b6d8d521aac045440990761022258c4b110692d8e41e840896b3211c4d94b538a0e204a461c8c316592d3e32786511d51245e191891696870f7408c4b359e8e18242ee82770bb52c560e38d8496132c843968b2c876b0b9c276883900de3b7a153c317076a0fa415383ca95df11ac7014aed8f0a2e72570c31f171506260c48ef087671b541b24189831225b41d948e791ce0fba56fc5870b1a182450880db0d5a1192531c64f0ca20062220c64f0f2a139c22085eb0d5a298a567c015003200f255dc75f1ad928ee0fc886a91f7173c6e780e707222e442e78391166a00443f847ad91f613c2271c84309c6193c64d44e38f5a138c3ef8ab31086005420d882f1d623bea3d6cab310861eb43278a3b105a14e477844e39a8e285455987ad0c9e)) (q (ReplayFast.packedGroup 6 0x2c6409180f1164d048e0df8de4806700cc006806301f234f426c8093031103e6006849b0065018e0028ae5161e03140568423172e20c43ae80f9165a018c59081230f161e645938b191bca1c9c34e89ad135e34cc4c1870904ce07c414a4123815a031407c806301e202b45cb80c502461e82019c00d015a03140a9817b106236ac01988470f4100ce019800c82f706cc0d7810d17ed054e00a89348247003405680c5097e054c6d580050246057c41c85e5003e052c0bd4153884e3fcc00c83fa82473b6c5d68bf6801b02b400281530246364c00641e387ae1f1c39e41d79b6a1e3c3538b728247054c06280ad03ae018e21181970246018a0ebc153018a02b4211831d032e37846528063141213840af85e682a7001406280ad02c62c3c5728af516422cb42f88153001a2b4c3618949164e37944d689691b221e6471a81d7157e1f8c548837d1f2e21bc752415382c6001420981e3163203c45968b2115ea2b945878b2702a61c9c6f2812d135d078e0568413018a20d4418879903c5075e4a48d910f32106400281d683c7078c03141d786e60c547be81d706c2176402686d90dba0fba0f1c419063a057c0f18669046233b20f8c2151fb1079e35589d083c7057c21383c681f320f407c41d7862a04141dd41a3807600dc6968a2083271cac17587b2831b1aac112853c818b00140c680c50ed906360488095015a00140c68b0f15ea2b940c98b2d083603c478d8831106a2c9c58c87971d620b745908de50e4e26bc4c1890309a20a544e68ef0832702b420d8b8e831b0aec05680050b26058c0628b19001a079c212857b02a72cb45908ae5161e29c451c8593164e054c7d68de50e4e18a431689af0236260c499890f1205058e0568d6882bb14b436940c59eb202b6328864f015a005c531801500860314002876d14623cb460889a9132229a401087690c963ddc2b08953198a3c4c6438c5e818b322c056c0c5015a00143b686a70f2e08cc37786e0822f00dc4a140ad818a079c3258005001a00140628a7f0c961e5c0f382bb0c4e2d643538a3914e22c3c57a8ae5164e2cb42f88c810912058c4d689b110ea312c4b08d1f02ba19ac33680ad0326045c2a2894282c71a6c7f440c5800a03143b688431365031620d864b0c4e00140b18b19001a0314078815396422cb45728af5161e2c9c6f28c2502a5061622584511ea63d7c15b81850801031641e841b07ce031440741638c962bd40028cd516b2192c3138163147229c45908b27161e3eb459687270be21fe44d689b112d221d462589611a3e13ec335866d0a8a05bc0c681a301561164554847903ee38b20d1c79b178e294a0c6ca71147227fc36186f3155238b423c81fd03ee220c0568923092605720b1c00515c905762b0859882a7253c4b98ee303ba03cc10a83c2818b28242ee835c800b03141f68004821b0b242f540dd85b20f12062c4e319160ee400240bd8702012c45e4005817a18ec60a85c5000a02ec44e4005800a02f431d8c15081218045a88e43018a138c845808b074e0012062c0910f2e058c04686af053902f600280dd090a02f4106815303460c6c0708b95031a06940f1827703ae024c0ae81f10bca0afc062857f021a239c13c804c83af00546f9879503ae3d1a13bc005041a1a7a0f1c1e30eb5083605e864f0ca2068c00d80e117ae00520f1c2b7056a25d205ec0bd034600140f182af1b21078e05e81e2831b079c1404153800a21c46da86a70f1e2d4478a8c5b13d212b437340bd800a193c0d18651002a079c06e847309c6054c0c6864f0ca200543cb86a716f2284405e858b095612f436f418d964e2cb439b818c83e32cf423341a389c603742408005074e26520c6cabf15a62cb458c907f1dad037600284e301ba068c7a386090c1621c410687bf03e2007418d80e10b1a16cc0c6827704f20acc3ca81d68567157c25486fc84f30384415427798523d020c6c1e7088206320f8c20d01ba00140f885b3068e1c320f8c20d0f7e001406e81a310e218247a384e304ee06940f4855f04f238d415984c50b0207c2159ce371b0d095e39b86951bfa1fe20f8c9ab09921bf4045820b0d5e0c6413e835104ae07c213cc091151212a413c86fc84ef182c00284e303ce11041e08e34841b09dc00280dd041a078c157c795002a05742f5871314290a0622083c1002908360d1800501ba08340f484e310e2078c30585ed1c6a09dc3ae8281091226ac1d3808a85032cb458c8fe90d2a37f213bc0dd1b21083600280dd0346078c3058441057107a604984e71de1078e34f8004834703740028b511c8617940f181a312aa058c500820d0cb6022a0b1c09103ce058a0f1c28101bb078c06e84e30c9e078c304855f0c960014645879714221f7c3538e3701521bf206ec609000a17342c680db01ba1e5c50886af15bd078e0f1864b000a07a413b8a57034625542c7908309d213842968bab00e61944327800509c61bf413c8c11002e2b3c3e14279811a09e43578319076d02a611380a8853b01bc0368a1b0eb613a4840427789c6322c00287970c9607a40f1858f21062eac29684e90b0e173427181530ca2193c37e8277017a02e42148fa084ef161c2e6858f0ef60abc13b808c83d30014353878f169e078c0f4427780da1a2484641e9800a1e3c35385870b1e2de484180bd09d2) (q (ReplayFast.packedGroup 6 0x206c4dd896905660a5c7bb8283002e006400a8043007a1f5c2b0899b127a172c1f78031000613c2159c2971eee18ac00b801500323b6c608881b13721a545e18f131cd6246449f8309081a0da2157c37f053b10641b342978b7e006400a801716e90a562e5901a8507215c5f282ab0dd20a0c3b68a5e85073b6c608837f06ce106461e8bc300d24012140c00514bd09e657485f1166109de2d281b511e90996068857684af0c541c58e95183208c41014253800a2c0483c8afe84a329740028a78848b16445ae42398b8e2272119c6e917a1088656a8a31160908363558b6d1496023c7a4420393a202e454541fd9ec617942f485a30a6e02920f8c00515f507764e78005025d072e582872d15fd04be0978ada826f3d4409b83c6832f17b46a14189a0e201ca0a9c7391d09050e3b68b06827308ac5e64137864a245a09ac1ff0e6e1642094cbb70f6604d414b82390405039e37887ec81c71a9c3788aae81b3239427640a5836a07a2020c0a518c6038c07385cd014a01041fb8129097a12d406c83f500e503661fb839301b2325440a831b12a604e42828b5281b303641fb813682731f7c238413785ee094c607412980820fdc07180e70b9a02941c9804b026e0bfc17c807302860364094895303ba0c5409c8251082e0d9a0a1c3f7014a0e4c0258c951b8a205418d81c703ba254a09bc0411a3a038c364820b00e60e4c025826300820fdc07380d9026e31cc0cb815303b903be06c895280830e4c07780c700820c6c0e5834e8083039c2eb8143014a0e4c07780c71b8a071c071817b0096039c2eb8189040e010413182f9132a077623f81f100310106052839301de031c6e281c701c605ec025804108fe077462d81f1892a07c20eec0a51831072e07780c7014a0e4c6e284311831062605283931b8a0d5422186c881df039c2e085cd0ba6175c05280ef09120e7c57a8ae5165a2c3c80785f10d65054e128818881df039c0e5813701b2038c2e985d7014a0e4c025814302a6098c36481e1073e0d2c077885d19ed072e05283931b8a306418a8431069d038e052839301c6072c6e24189882e2c520a9c305160600147f840ef8726012c13280730726012c18285591d66132423f804081cf02941c9804b028232640c4829901ce03640e3815303fa088411981dd041a091400280ef0262095a106c1dd03fa029414c81c700960e4c0a080e70de6083400c8eba848b091412bcdbb09960fbc284826500e5091637d8b0283bb029414c804b0726050406c81fd038e08840ee8042846716b424b867883fb08cc0a9804b072602940a080e7031232640fe800501de04c412282ff00e6153426c9067099d091611980a5009632641c9814101ce0014077813101b2062413186c903c2010410584951006140403942338312012c379849d099a1534039820b05fe1b220fec8771605054e02581fd1c8a1bcc0a94229960a2bf422b8b0083fb012c1c980a50532071c1108c9903d207740fe4221840e088400b41fd80960e4c052814101b2010462b41e98cb2001432f41dd916600620d7c5130c4106261c980e302c7072c6ee40ff964e2c640ee8b20814b03fc05281538df6050e5818131800a050a097c56115d504a6103831907ee3ec2052c105014a0e4c0258129031204bc76d84950202054a097c3930096058a094c0a50726012c06c80e3025204c44fa812f0996125476d816385f222c2098c01f02a504be4fa847f1ebe01cc17f81ae81ff02941c9804b0de6083407f8edb093a062426680e70a66200c63840ff8de60e4c0258f01014a03fc0d981c70116377424c80e3099a132c2848f5f0f1a01ca052c3930096058c3798f01014a024c09881fd1ebd0296025839302c61bcc106812f1db612740f48f5f014a0d5412886e30fbe20420f4c1630de6012c0f481f6841b08a417c826283fb03fc0458f7309321402098c12f02c61bcc1c9804b1e0204c41aa81971db603fc0d9808b1ee6112424c82510dc507de24e81f18a9a13220f4c1630de60e4c0258f0108fe1e920ebc0051605058e0b180050bae2c0a0b1c5d7025e058c68e8ff082c704c41c9804b060a1be436481af1ebe081c09785d7020200fc0eb847f02c63fc20ebc12f1a39058e02586f90ab2058c26441bf9c9a2c120d7c26306be11220cbc09501220be41318c5b089106261c9804b1bba133426581cb0a1205ee7af8e4700e5058e1c9804b02c6098c18a8cdd0202089c76d849502a5058e0bd84470732058a0bdcd2102c70c541828393192a3fc20abc24515f1054e01f820704460982095c0050cb220ca091c9670e62309434b8d9719c628ac5a140f987ee213c40640f194622c1a062c76d159102b60028ac880c72b4c5178abe806704ac2d6400d85620adc2274005800a18ec13d4005801a02b4002876d00662bb40b180c50d4e075c2738deb0e1e20a2019c00d1566018c006800514621db406280ad18ce006400b803280c7210c0064033802a20e47788015050613b2006c0c5015a00340318163006603e471a80f102222fda07cc005032e1e542738c3316a207a40ab814b0c4a1c3c79540f1818a38d40068033085636ac3bf80f109122c3c0028ae502c62cb42f8800d17321d745938257163103c6019800d018a02b425381d680672c3c0028ae502c62cb4031800d164203e469e84d10066) (ReplayFast.packedGroup 6 0x740d6801a803b40ec0d6801c8abf31343bb8c468ab33ae41b0400d860600343ea40ad959202b4002813b15ae15fc2ac8ad50abe164477587f9136225844d680ad0fe62a045628acb0bc216fc4528ac68bc31bbc63e45dd8b8e2f0221cc6a7087117562e38c228ba70de44e445ad86f20c541188361178606ce0d98112897b213425e45a58cb6022a2c8c9e3015916162e58e728abf157c562857f8e0a02b22afc56d0abe198c2ac901081c70c84071455f815a1bbc2af457b8baa2164644455f8f922b2a09dc859027503163198c44815b02b42af82950189157e5668cb315aa15660b28ac88a0707e428184f68a6b073c1be84508a6727e4412452d88324252295c231007d14360ca81c08a1318c471f45038fae1f6c3e244639cb21aec35c81f908c5140635486ab13e904a659f885e80bb0174094417388ae05ca278c62b17a513be070908489db0c6466643fd87fa255a220c31d08810aee18a82ba89931e3c33a43219f3603820b2cf270765038618f816481170384045415582aa022a0a7c14f0115056e0ad808a821f043c04540db81b6022a0b0c161011502ee05d808a82cb0c8404540ab8156022a00ec01d02c9006e00d81648227006c08944b7956a0184564441d82022a3a00ac8431d8e20b44188795083a005213cc279162510e650a83a701150fbe2f88cc686472b5c5748a95155a2b0c1b680d3145d0bee19182fa87cb00643c88c92879b10341f38d77101a0f06289844d0896061c158807285430a84731439781ca18342c541018fe6175c1cb8b01000a1db447d80691eb6302c7ee83c1081a0c747de83611ac6040410a8d131f750f061cb8c0b021230f44328fdc85bb0b745954101803604046aa435f90b23b92171c419105e1b643cc8f97210d08965ec833684273e1420b86e307ca0d7c620418d82660632106cf470b0e162c7b684850f3d07f637d83830172172c3f8418d87de319205cc76d0fe60aac05c417b8ba22f0205cc76d01b202e4076c3951b49036642c8c2c817303b41ca80d9003602e43b686f1076608ac1908f9104be304c0078213029607f2076c3950eda03b421c817b0fbe34c20bdc0d90eda1bc41908aae81db30b43b640d981b21db426486f109322ce206cc76d09921bc4002808b031a08945d386e10f460b8c048849f022634ba05cc76d0de200141198bfd071e02e426480d913e2247c25b84991e02022a06cc0b901b20f042f540d98eda08cc378800501b205ec03780ed04190f0605c876d04661bc4002817d041a05ec002876d017205f410683cd09920ecc7678a72841b08cc1e0820d01150f363b6831b8ba22ff20bdc00509ba036205cc31b003605ec3b683cd12c602e463143cd8eda1bc41e68d2082f70e3c038820b02f60c6c7af8fc282f701b403880ed02f513161bc831515c22a2c3f086d51e610ece26283b30c1e18145048503109e2a74158837f09c7114c22581a913a9131626287f30ed9132e1c18c1287673a64262876d1462140c4278d29101e2a745c985e9212e3b7c3f0837f07662f92264c6a90d56022a106c38f166d03662648aef041a0362264c5390f462ee40488a4b15311316262884f1a4513163058956884f109c00c44bf8f2a1e5c00c44bd8b8e14343f744b586c60d84704801b0469042e56b830b158500fe085803e87df16fc377849f0bfe14fc1f744b390861ffa258c27311d224c423042b3856620c2257c1cf10b6114a1dfc091077d12b63968aa4895711bc41742a5863a112425582a5078912ae18e8855060d12a62e981cf1951129617e8f78892b0c9464d42d7883235a44a8882f0c8a0b5c00c4493839e174c34841af901e06bc406440987fe1022235c84f07ee2fd407c8ca10e9a11aa18cc3190636022a192c645064911de0be834e88e320c4417899908df14fc0f4446b83160e2c0428e00864b191c00c42fb864a022a12ec22b0dda34c47b181b31d723e04355822b0dda1b947a5801905f622f44f084b304ba1f3a046c22b0dda318c7be81b31f021b9424e808c88cf171c5df44658f021e0c00c446390c611dc5b5445d882e006222cc71b0a721c7a223c7911bdd110620f8c5c8863173c399442b909e2812212cb4b1ec504a6641873b02511026694880c8803195400c43fd9ea6213c27740df81be022a1fdce431702022a0c1c18303a10fc635484a50b4e18fc1f7c5ab04ee169a1f6ca950ec22a3215ac2b5041d0f964f888f487bf1fe459843cd88663df21e1c7910f2600621e0c7df06320c6c5b743bb909e306a1c3c761164d06263548a72811b3e1c7be408b81160232047c3871c7a3d7c0c4408d811e023400c43b98a22163a1dbcf530822113a1dac22b0dda0bca1d6c3970b861fd21cfc7890f0e00621ccc55d0d190d76011868316890d1e7fa8c308603214c54e844c85ef127471742f38d4e12ba175caf9000a2baa16ec00516010b3e42489b285930a9418342bfa1063ea42f442bb86ee3a6a15cc81b059e207a159c42b00310a5e1c58c0a85070d3c48a887a85032c740028afc8087210c01ecec71d92305c140403187fa2032010cc19000d006600a8e34802f0c1437c8d94802b005c00a8865100d005e00a85d1100d00561408017002a006414180211f1200f47558767002a005c00c8283007a00c4755403d8dde265a018c2971eee3e2431586630d86))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc47168e2507160d5c589907b0f62090411f854502de15b40f2416f96262cc453c8a4115d209e473d816f0fe21bbc0a1416f8bae049454a411583521d4c08a8ae902de171c42c87eb0c762c1a0d4c11515d212f40b7cb25165604541738b310e4e2c4c5748a79140e01946cb8b070bda17dc2fa81fd155a172c2c384731c3225944b3897d13162e8c5d486cd20f61ec4268888b00be1514474893309aa002c5d8839b1add04ce427838b07ee112c22981a913b2074208acb07022a2c4c5928b2b1bca0fea08ac56d160e04ec3b6406580ca087c3e44065826604041758281043e1d74032822b0642395c372849d041d01961ac8e1700ca087c08082dd050204cc1ac8115156e2c9208ac7f70eba1d943b1870503ba10a45208a7904f20f7c57489ad1362218443a8c4b12c211cc68f80c7098a28c4244862d1112231c26985430ce605bc0e0811506460c542d681d489a70dfc79c89770932083c0708fcd06c20d8c295801889130dfc33585431e7225dc2448499041e16640708e7e8853001421444c58eba10a658384b31086084c05685851dca2ad47268adb0fc62a1a1acc2810202087c3ae83fb08520d64582442982022c1c1fdc00507662cc21accb5b16ae20dc21481b70fda00641ac853b0dc90fb60fe8b0683e31f7c35586a90116079a032c1f100c904ce1bf8281043e1d746108c651b4a04ca15fc2fb0fc10a0616e8101057e001457e82dd02020afc002828085bb040416e4213871627b2080c3ed02021314594410187da0404109906903fa2c02109c21307f5040610f8c7b0b7e084c10f8c1b06f20c5448883ed020241343ae8af30b5a153c372822b213e080c0638c3708061f64269454f87da084c57987f71fea087c60d891109123744269c8591619084e10985d32099084e1f68817043e17540328b1f14da27ec51a8e7509a626b44dd873516ca2b441098b0089a70fb410f88170baa134c5798fbd1cea0dfc4b48c4b0a9e12242cf80f3160230f40fe90688a9f0fb458f904d043e1d74372822b07422a9a269c21f06fe30821f6c21f07da134c218891089a71d842b6854f07da134c2da832707f6416a2dac817043e334473a454f8ec216d2269c5d707db087c3b084d3161623641f643fb94620fea1f6c54f12221d8440b83ed098a2c8c73a80d315fe28c40568ff503fa28bc1b68aa48a9f1d8410f84d30baa2c2a271c6a90d56022a269c8170ec21314591904d09c639d4269895d184a153c5cd87fb015a0f3c69d837f0c9e30f400784868a9f1d842628b230a9e4132269c761098a2c8c40b83ed0cc616ec488838d09a62bc4076904d0ec21314591881707da16ec48884e31cea034c552836d0a9e28bc32c8afe8b771c1482644e3902e138c1f645b583fa2bfa271c21f07161fc43318761098a2c8c2df85cb15e224441c684d312ba30947fa8ce889a718ac33e866d0f56212c4d68ce8898b0ecc1fdcb010ec22bfa1a1cb7118520ac427142e787662c1a15fc34316390a063af8afe843f1bbc82682dd0dde413410f86251649087e377904d0ebe0a02109c0c303fa0ecc7fa8d63063a0ecc5948005165610341bf854b03d6084c35484d2842707ac10a8b17209a08d416c893a8187030c090c0bf0c122dea061c1210bda18043058f470c12030c21c80e1042623543b7421382023d6c33b40c3965200145958e0b09d2087c18a875d0186287c3138fbd05ce2eca090c3a70202084c70586ad1c8613a484b8d4b02420afc651823903d1084e21c800516563d6c3b79068817f0c747058d63074e0fec0b084410bd226dc00c8f150e2d02ee2dd85b51c9a02fc2f685c301da197c2628379017e0c5407682571f0a084c1078d170d52079c32480ba8cbf197c72640bb81761792057c7611ad5002606b8009015d197e0038659946202b230dc8410c35195654380d315b5194e40b80068ca302b440b888c8c9f0dfc61e8d630c971aa40874647881a152a213c78b084e20c20cbc967184a1ae43fc8473032d19164dc8a648c87190c75642cd8d960b34363463b802233aa314c7f71612096c70b4625800a2bfa310c0db028102f62e0804b017a34240e38ea11c8a0062200c653080117fe42d83050aba3c3208ec11d1e65160e192882c8b0318fc32180188a9f385c37587f7134a2c2228ac64d0c920062256c007015911761818f3283eb216c1cf81f5073e006417e87cc877f18d473241c5838a3fd45c48b08841f105422e4209862a25620e5cf870575071628a8621095a0db43978b0906d63fd4391820f039601c41f981c50411072e28a84ad0c422c247fa836d10ae2f941b58e810e5e1c8c1078e9520360c5431285ff1d0e0efc1f081cb17e1083e20a84170032215c740901b062a083a28ac36b1fea1c8c5558a9306da2b0458483150466215c62986291f0e105c107c209041e33945da843517e210bc2a785810b063f7c28a420f862a3304107420990ae08cc18a807107e60c0c21a8cf70412060c6aa8069040518a65498aab1fea2c2442b836d15820dac31483f319bd18a65558a9316120db45608c371d2a3fd442b8c1b18a60dac11983150c4a17fc74383bf07c239040e5c5b5096a2e1c0e5462580d23a547438bf08c431cb454645ff96123a547438ce48b23216c7af844d0896073418180728aff1bac2a987ca803b211c3c287fe8037) (ReplayFast.packedGroup 6 0x50e3778a7082630b0417641158816085c6378529092103c6658866c81af072434284651fd503061c484ae816309fc1e5402d85fe01ca014c0f11eb60a04078811501c6050a013c5c5195100260cd8169164e30940b487f7004e2e6c1ea87fd09fe17b4004829f0e4600a40f981b70646241c1858b03161e02c46488ddf111623a40608aa9060a0dec12f8223161207e4671802d058e02ac0a340c1864e08dc0034027801207fc0b480c10fee0c9c1cd8aa910b60dec01340c1801205a40608b03016304c405840c18aaa216c6128b9b0e461f2c3c08628816307fc5544027860a083c0c285fe8013314418583d5067a30943fe8175173613fc3918275004e1f9c0db81690646241c31486ff001215c405880c101ae0db451c8b2f155205e41da888b163223a40a383ab1a6a0b1c745800b03b21ddc44187d7023215ac5e2848f137634cc367414790da22ec2f68147023205345818663031e00b42f289b7045a07a400c810f1165030661283d50ffa2e6c27f8323114205e4436400998a20c2c1ea833d184a1ff40ba8b9b09fe009c0b48323123200240648a3903f60a8a004c30b184a2e6c31486ff18a20f5419e8c2507aa1ff40ba8b9b09fe009c1918907061605e427b886d111622ec45088e9001203041634275833605a4593419b984a19c2060cc2514ee0f543fe8b9b120e0c2c2b880cd123205340cd83a9120a0d5c06041b7836e212424a8275000a2bfc0db88491d8d09d6002827507aa30946ea8b0084eb30945cd82750dfe18a20c2c44b1e220612183ca3913fe2d1a13ac00515fe06dc422877f049720bc20d8582836f00141258847000a092c6128b9b0c521dfc3918907007a06da125cc25077505a60b48c251736092c13a8d031db906de0db882c84eb092c0358b07049630943fb861b06b106de4178403036e0ea40f482670a6e1c72125c00502d301ac61282810ce22caa095c82f15721e54052407d889e0c1c5b38095012204aa035c07d00d201aa03ec06b18a20f540b4807d10ae092c3f3827518562a8213ac36d1169092e0ff835f154101f66128b9b0c521bfc1ea87fd09fe377c0b4806b064605e403e89eb111621b442b88e91142092c0ff835f153d092e2b6890718a20f5418587e7067a00241b68c2b153d01f66128b9b0c520f543fe85ed00d63144185807d17ba0cf203ecc2517361c8c1ea87fd0bda00b40bc86ff09fe377c1918907061600a40fc888b10da23a445d82c7074e02ac0a6807d080e09d41d4416980d630941ea86711ffe030c580406b84963094338833910ae30941258671067201ac3b683d50fee05a435384b886731fdc4ce8d5682d30c2c1ea8c5100d61db419c8c250ce205a412583d50fee0e6c5cd84b90e461df47904339849601ac3b68c2507aa1fdc1cd8b9b0e4619c425c8ae30d4e1df442b86e91e41092e19c806b0eda3144612867115c61ba412c8a471506092c1b68a9a867301ac3b68c250ce231441bf885906160f543f681698dd21bc420e8169154d01ae612838d076e01aa125c3d506160ce45de832714323abc12543b790b2314461283b704b21ba41ddc67116010ede56d83d506162a1c32a816906722a7c1b580e6871b1fdc1acc1bf1aad01ae57e8817184a0f5418584570d2a24640978adb16020d6454f806b0176355a1accc5112ce07fc75e833c86af01f40a64323864629545388c5106b20d5c5de835f03fe29221afc5cb00d50d66612867114d90d5e42b835714f201a4615800086af29bc1558a4506da2922191cc251aae15b462885f114c22974538876d0646034c1af8a44864715b43b683d506160cf40ff8a4901c607f2175c00514490b9e429861e85ab0bf442d81cf095e114461482d4810f1204043858c85bb382c0454281855603c2098c6ed0261095e1fb8229862a3f4a10fcfcd21260d8a0e8c01f0d5e07420c9c741196e148a080c35701e20404377876d045205be1fb884f08d6057620481ae82030e2c69c87f10bae040418a82dd1d2a0bac61b4101871634e434d81008217083c12b410181e20eec1c5810b0fe60c5460d804d02de040431385ad04ae3874101820f086605f45e1849d069a3a1c0ae814b0bcd04060788ff50202087c4dd89b9137a26fc625898f12c20a045018a3d15562ca45738b2315ee33845888a931cb6130c0c98808850330947fa838b0ff2289c1c6421f903603c20b7c0f11fea040472581bf16c22c12085c76d1c963fd40df846d160903c607885cb203604540858f571661042e0b78ac301e2172c80d81151656042c58e8aad03fe1cdc61f8b7d160e26bc5cd8121015903c610f816f01e1042e08581dd8b7e1782085c6ef02de087c085843101e303c4216410b955a05bc56181ff043e2c4c54a836d05023a6414a8b3115d2077460180f102150a0654a828116562ab40b78ac306da2cc451980ad0e0a03c20b7c16f05ce2c1a175ca0b04050b9e3b682950ede045216ec38b082e0b9c78e82dc85cf0c541c583651aaa282c0f085cb19ca10cc62942dd822613b2140c165160d05be34d823302dd09e60e483b6843f04ec034814283ab216400341d18e361c7c29c84ea83831eb43b641a98842107c00c4115822a0fb4556411582de2b0c5928b2b022a225c4d6416f822a26c44b089af1306263c4d688af12d22c94595806507da2ab43928d6b05ce)) (q (ReplayFast.packedGroup 6 0x1bac3c38276860f213c73c42ed924e055204fc31f013d0bae045873f1e390b6631386a51f7904ce4278e7902650ac634c865c826704cc47082b116e10b56045858a85a31a9c3c88720859320146ff89f8858f0fdc4ee42a38d3a1d9c28e881b137626e469988910d8e1484481429380ca0a4a150c09506f6083c4ef417782ee04620cfc317081a0f841b982291b5a0d8416c819e821b145408686a4853f18a43fc4293870e2c82140cce31659075e0eb900e84eb0e2c52380970201013e02783068007013c001846284b3000c027891280bb013c02e4153809e054a128c04f00060d72127c003009e276a091c04f0245078e02781e2822f013c08b4243800621aa094c04f025108f60278b68845b013c001823c83a7013c00181d28423013c3ba41fb809e000c22d4173809e05ca0e0c04f000639ea0dbc04f1e9906ce001804f0c81068e027890c8343000c65a419d80063ad20cdc0031011008e001804f0045046602781188333000c0278474830b000c12141758006218a0b4c00310cd0576001804f16890556001804f112505460278003111d046e001804f0235020e001804f01050536027888a80bf013c02f4147809e221a0a1c04f16d504e6027888281cf013c72f40bb809e000c39a40a18cc2232204fc36503660d8201dc00507ee20f40ae4039839e170401c8ca880630fdc149803b006101ee16882c88077114c1588292807315740d082d50b01000e0018a38806f127c379837b0272109468b864a806b33741cf8f708007000c5148039188600d401b8a208007000c51686ef0baa00d401c8c430346287201cc003145a1bbc3e482eb1452000c51686ef148200e450b838b1836272404f8a1c807328a40018a2d0dde00e45f4804f143a250401a8a210ac22f3c520862b12b6269c03d89c3007628f42f889c71ba20fbc33e87fd0cda13d4150409f806a2884315803b1172312c4dd895b10ae213c51a8a3d0be2374467d87ab0cf900e60018705145900de01b803b0b3e18ac05040358b7e000c2f08a2c80071a5451c80390006288459f897312f6259c43c80bb01ce284c04f803506da0eb450740e7947200e40018821144102ee51c8a170072000c51085bf18a500e651c803910ae28d201cc2eb1482115c01c40a185d6290201cc84f1479000e5128a39000a290400186c30072028451a80bb08ae28f205dc76d0b8e21340e040a188ce1db201cc0051482000c514862b0072312c4dd8d3f134a28d201cc005148228a431580370076167a001c6c3007200dc01d8a390d2a31bc4b9897912ce23ac0508a1d144a00140018a4119d628a4315859e8143164c0d1409f8dea28d450980350c460db439b8a0f119e28f204ec31504563df41ba8c631d7214041a7409b850e09fc0ad815109be01ca035cd5707aa26b447b85a080a717e47294025809e00940ce8048809f29c40298a5d0eda013c7ad8a4880a709440278a49013a29640358a4d0136298402984031ef9026e538804f149201ac18d8a4c80d7013c5248a710706039c42c8a71009e2924265809d14b2094404d8a75102e298405d805312ba100c035890914a102760278a4901da29c204dc04f149229c4378809b14f5014e04e80a100a63184635409b809e29241c18a7080f315546f6868680ef184c0cc407582aa01ca029c62b04a1014608580e0809f29c4027814714e9013e12d8a6d00ea01dc0288079009e014c04d8e39029a115c53c409b94e2026c526809f00a201e40298077009e01d40a1846913c606da04dc3150135042e2408586813f026c04f8a7100a201e40298077009e01d40a184690216213c42b8a7514da1c9c0cd410b94e20dac028807900a601dc0278075028611a47408a6d00ca1c940ba409f862a293204dca71028605a40f9809b00a201e40298077009e01d4234809f01420ec446d88dd12ce26347168a751d3229b403287250f69026e028807900a601dc0278075028611a40b481f3013e028404d86e914da019439287b5131a25a4085409b80a2014c03a807700f2013c0b481f3028611a404d88db12ce042e716818514e9026e1b5816903e608dc04f809b0492085408586ab0d5208442768bc282170dac11b853d13922254522836d021629320b4c16914e106de536824f18d221ba0b4c16914ea050c0c2c3b314b905d6028807900a601dc0278075028611a404f80a1036d05a60b48143149a014403c805300ee013c03a84690e5a05d4530818514aa027c050829503f505d6028807900a601dc0278075028611a4396819b013e02840ba81fb94da01940dbc7b7112e26320cdc36b06da29140cd857b14c1066e0c289c914a906162f885fd0cdd05d6374809b013a09642ee8a4514aa034c09388ad064629445188a5c82d329c40b4838b06a105a6538814302d205d41198a6c82eb1ea4032861882d305a452280c700a201e40298077009e01d40a18469013602744c6898b115e3094093836b069a0f3c1fb8ce314e905a653883911129050e34d81428177298453c89850cde18ac05d8a58829b205c1284143829a29d404f80a102d229b439b87bb029a29d452681ff02861a9c04f809b131a262c46e8323049e0924528836b042a14f4107854a82d329340a68a7502860bcc10a816911b60c8c4c98a508037221400d416983fe027c04d8248829b29c40a3c16514b9) (q (ReplayFast.packedGroup 6 0x2e2442b8a931dce034c57b8ce102f63f040718aab18f20db407b830b044103e6518801481ef0cec4798c43117e165c2a48b9c81c70aac06cc011002a019459880b9946202e406c40dd82b60f1a06dcd511a2102e63b680e30171006e03280db0023172c80d870500ca004400d40bf8b96368a008c5cb10ee01942e580111f660c740908d63041a0dfc034c647081a0f8c0f580dd046900463b780bf00ca2cc45948b1b00d22c8c3a985cb06f231ec66c801119b6067c2c3858d034a3b7c7a386091fc638ec1f9843505d604341568415089102fe67580bf0ea600442ea40bf80ca3d6c67584810c0208e42d280bf1f6501a613683850862019459880690ba6194418e904f0c8d01a603485cf2036019407b8fdd11f62c1207bc069070a01943238d01042a3f047e781211609039603280db8eda006a065c1e10469029e32980ac812f110400c4065800a0052019c61f0b6e0b245ca82e7012e029c1f38b710c3a182c032827f00660bec06d8103078a10ec21b813e806716dc24084970d5a0344646826b056200cc26340978b6e032c04b8ac881a312846cf40cb8736025c17380cb0726012c03089f901ca019406886ad01b6040c0a040e5845e070c54e40d18c3a019413580d1191a0504240810281a3036c24b89e481972e54173800680c3039403040978c160e5c2998d6e810b0dec03ec32104563e2a032c61d16e2182c13e81d080c30e4c0b14043893a154c266403185da1242017c04b070200bc00c8227006201cc24284cf0a16161a01dc105053100be0258381005e01cc29784810062088c3d28620806309841568262805f12142a684ce803b2c0c00ac01b005e2c1441b808500622fd400a801d18522a745c984c90255007600d8031008600bc582883717ea2e5400e861b101a06bc3a6818700f900c60428a9f003600740178b0500622ad40ff861b03d202b441b8b0115fe21bc4b788fd00760c1c543836d0fce0f3c406880f06fe0d0a01dc01b005e2c1441b801d0c362b6c01d83cf101a34a40d7403b803a2c04042801b005e2c140188ab5153e2bfc437896f11fa07a4056830b03fe20dc19b85a106d62a1c53d82af13660b8a018c61b01f204cc018803a805f0074580801b0c362bec3fb8737005e010c00a8aeb0c4e018456d81bf00ca2ad4109838b141a1fe44d685d70dde2a1c0658afc80cb006c30d87f700c206fc56d802f00862bac03280ad0fc6357c5434065805e006c00a8843010a0192030c02f00360054421801d1602021454f8e79150e018455a836d146602b4032c4b30f1e04aa030c5cb141900be0178ab5003a019457f8b010e6e006c30d87f715f6021454f8a0d00c22b6c0df8e1f038226b44d789b112d222bc4c789610bae38b483d8a87047e09040924061803600bc55a8a6b141900be00e806515fe2c0439b801b0c361fdc57d8085153e0c9c437896516fa210c4be89af17520d1c6ea8e1f053e099c20983cf0b9639e42f684c10791007600d87a904a6018455a8085153e2e24543836d03fe3a64582801b107e0e844b788fd177a02b40d8801d005d018600d86f50425006e0688afb0252034457d8859156a006c5278b008037006c0568029010a1ea4030401b80360f3c0428a9f025e2ad40ff81e9160a034457d885907c6025c5808737048a0dac1b68a870c8e10343a28534812f006c7a980d115f6216407b816f03de10f404b41ef8e8e156c42c8feb08ca07246ac416f9ea61d1c208840f085e11947f585550ab609e400c401b81a22bec42c837f187a103400d8486825f02140688afb062e0e2c1f08dfb21521e9c14140f781a22bec07b8ab502531e9c13a40f795fe07a45828085153e034457d80f716020e844b28bbb005205ec57e843f19f103de0f48b05073600a40428a9f13d61d84437852712ca2df44b3897d135e262c5d480af1ace375483d8d8f09e60f7417485190272238c495827300161352068c0d115b603dc14a8b0081ef00a407b8b0508ae2bf4068870515b503de0688adb109e07a405680f714d6314a07bc663010a001a018ce99109e0e2c1fb80311a36061c0d740d181a203dc1bf8cc3160a00a458085bf08ae1fc43778afc81ef1c04068c02901a22bf407b8b0508ae096c58040f78ada198c0428e9902de0b82068c37f0fe61bbc2b687ed01a203cc042802910ae30f406cc1010ca10346543802915d6198c725856d025e27ac0ef894f18962ffc612895f137639542618be9160a06fc67483ef030a06dc3fe408588563d6c04281bf01a2036457e40d19eb602140df861b00522c1422b82a9160102160428adb072a29ac6d14085810a09b4543408583de2ad418d8b05109e0212065cd33189621d44b4869513d615844b58d1f1dc639545ed8479018e032c06880f7191e04a40f98944863707bc55a838f0df627b40f78ab5116e16fc57585d115f6392c18d8afd04662c0439b86570ff10c6e014845705562c020f7c6fb03de2c141ca8a7a83df07bc66480ed15d507be43a89ad055631fc58041b1815a07bc213882c805f108c417853f13fa0ebc0da81b1005d04ae0218ec70c36106409542e183d212da157c61b1d3210646b48be116ae11c420085a305c20aba0f4cb031b9a255c289840d07f9024604a809103d101f620c83c106f601f20c5c18b07fe0d3a10ec21d02a909de7618d9b17be) (ReplayFast.packedGroup 6 0x80435d4107838e041a0c2c27b08b2061213dc7df0d5a03e41e5418584fe410c0d4827b0bb501fe12781a8805317bc03f857c8027004c35381850e32093c08a805d035200647a98028859b1a9c3c882cc80cb019448742d983f212c216bc6950ece3a3a02fcc1f12ce309448c81790ff6299c6ef856700be0ccc490847d0d7d04364b38c2502190a6608a801c820f041c2e0829885ab0564141429b849e09ac0f540d98c6218bc40c87b905360b0406c8058859f01740f542cd849e1c6210dc21b18e90b2612e81ea85773f345998362856709b41cc42b184b6098403942af84da09ac00c423b845608ea156c55504d61a32155c15f04da0a0a154c27d00e50a9e05f81bf1d210a5e13e829680d31f6c05f81bf00d2166a152c4d103d50a7620683c50c8e1a042258dc313ed0a5e13a80728337066c14b872310a20996406880b04ea2a72105c36d0131081e2f9826483bf03cc08481df017d062e0f590730039036e1ba831510262f9c1a7818b040e082c5b880da852f03b439280e480371aac354831506ee1e947b1801a84371244492892902ea086c08d42958d5608c42ac428798ae0b7c15d413184c6151a02cc13105e1015e02c8056847f103411f423980da08e200ec5e900390a0e2f2801c8503182400e427d8c22007213dc5df003905660ac801c82bf057c00e427989ba007213ac60f003909ce326801c84db18f400e426b8c720072131c63700390986303801c84bb181400e425b8c060072129c6010039093e273801c8497192400e424189b2007208ac4e900390176270801c80af015c02e400b80160452001c6c1000508fe1be82a4845b299c116406b861601aa01ac6eb006908e615b8340846b1cb461340bd8df202f2119c6a707c900ae015824e80e301c41534227882a3c1204dc20f0135034635680d080871bac02140858de60212104c373041108863c3857e842730a41e0420d90760b5a0fec78705ed07be3538a8480eb0a1c03a41c38c3a070a0f0c39f03c107ae2f1801c83d3179c00e41e78a2a00720f1c5eb003907863768c7103bb1f7c12e41d7a09a039404880ed1b621f945d441d582121f720e8c36106e60dec003401180223c920dfc01103ad06c60088280809f004402741a5802235ea07fc01101fd018e008806283370044584419780222fca0c8c0111fe10596008900882c7004481240fb802203ea0adc0110321055e0088aa8827700445874111802227fa080c0110bb103b60088b2081cb004459340dd80222172061c011165902fe0088af4815b004457240a780222afa04cc011152102460088b18804322cc20a802080d30ae408b4055864a09ea014c2fb01b900560b1815a8023001402a80e50dde00441198101062a306c04e822b19d900461bf8a7d0022005437787c915ba024456c802900d202b45588007001208ac19089b9138a32aa048c5bf06fe02640768beb002a0d6a02ac091052a172c0028029014e07747ad80bf0f4e209c026805502ca3a5461b813b042a04445e586a505b23eec061815682cb0c547ad8827009a172c629820f08663c5c24d853120962f247038e0520d504ee2e5829708ae004202ac0bf062a3d6c2e58297052a1e9c0ee84bb005227cc58b8aa3027635cc02a41578cba025429880cb1c0e10d202ac069015a101c2e5829700221cdc0cb805513162df44d78a6707ae21a4116876b033504ee14a81dd162e172c05f829700221cdc18a838b18423d6c01480691ae6065c4dc801d034a1dbc31386c480ab3d6c413804d0b96314c35d86b903e611cc21a8ce500aa142c21984c7197230da05fcf5b052a07742e581650dee00a405f806903aa02b205fc0690a3602b2053c005005201a405f813b13920e541c580a6817f00142e582950132055a048c09100d202fc09d85851392210c1ca838b095902fe14a85cb06fe36743f78c0b10b212ea048c5930cc600742e5837f00d202b405f89c921462f8400383150fe223ec0d281b1012212d404f81e1086633920b2c165003906de305801c836b0d1416e401b8fbe006a0d8c31513a20bac6aa41af800a067a0b0c60d00390016002801c824323e400e40f982c20072034c0f9003a04841bf81af003a0c7407c87e10b962724034820c835f07f400e418d8d6a0e82076c6ef01da06320d3c0ad15a5067e0148b2e81bf2dc406f4187862a0d945058d54830b1abc52d4183893600620bdc4fb08f905c603284d482df0c3c0b4416399aa10020adc83d19aa319c15941418d4e08ac223820f1cae08ec07081111f063e4a09fc31506e60aec60c84490222060a099c373091503be1158419107a0a740da80ee821704442d740df8216037a097c10b05a9026e1be831d043d01d6142827f0136006426d8d0d00e900b64298a9d0602112c0e6802c82571d040a141299092092c16789510f320062092c373062a083c2248183034e0822030c4fd02a2078a01dcda905e900be2e68061005e071c01d410d8d760ccc3fd41058f6601fc11e40df8b0e162c24280df00e5040e34a8c6f059a087207bc95f135a26ec0b8866b0ff21ff40c284f9036d03be2558c9a81c716e424f86eb1a2e0fc408785aa81b3020c47840b986e6156c2aa820f0b2101960b4892e80371aac35480ef03cd005600a825b000a00a42b680b88023019406c8011003608cc56086f515ce)))) (q (q (ReplayFast.packedGroup 6 0x96375855d03fa38bc1798eff0f96083c24c823104662d7c0a7803f039209b40dc4015804a0aa401280150e9e091a00ac01507a2009200ac045015a029c0d281af01ca00540ab80ed10de25944be8025052602bc5d484d104ce00cc2b082f5017d00ce00a815710de259435188990612060c0d3402d83fe0c2c44c88f31a6e12a404c402986fa00e2012c045000a005409d80e5033e00941fb825703e600a4149819b01da06946878d07103a02fc201813f045e04ca014c19f004a0c5400a825703e60dcc68e83f701ca04940488767005202fc0da80cb030d00a606383f7027618ac40d89bb12d221d407480ad176e33cc68f4025833e00540ab80e5014e058c18e818304ce00a405f8025052603b4437887d175100a6053819f027600540ab80e50052272c0764029805200560228033005a067c41e80150832083401e8054805b015c076819b005a01f404880330ada02fc0728247027606fc6838729054626e40f2806c80af00b4072807d01221d9c0888033046e0b9c09d81bf103626ec4de89691a66263c6d08215014a1c8c4fc812d02ce1a5402b81050d71029609b820501c206dc30f8ced102500b6072807d01221d9c34a8033017e02b42b080a5033603b405a8033017e02b4072807d01221d9c052819b01da15841bd8695046e214c01683cd034e09741548493014e0c2c73582db01ea253c4b9848f04e209bc178821d01fd029601980bf015a1584072807d01221d9c34a811107a204ec0df8d7f024212340d3824d10360b5c05389bb137a26fc1898311008225a443a8d33131e25840b480991caa368402b84c3028d01f601980bf0222039436180a5027600541158269033e069c03e819b01da06941498d07010a0c844dc86ab0d5232ac7c888910156100c07980af0e1213c41388e32814b08ac37983211956083c24e86e50a7214fc16440758392105c22840338066011642882650ea20e8c14b8c9e806700cc1fb80450b66070c68e83f51fc6037a036c891015d0116036803307ee00140cf8045027608dc0568041013200dc03a86271a3a0fd406d817d170a078a036c033036a00cc1fb8041062a34741fa822702e10116154803382fe0014072819f004a04ec01980ad046e066c2c980a7022200dc0838091013202a40d3830b008a15942b1806d12ca25044ad88f3014a074a054c37b07ce10344cf831d0da216f45bb8da90f1a0a2a03ac0ed0336039408881d7129a1ca46a982bd052226fc23d8961098608f2019c10703090096012802980ea058a012c107014e04ec0cf8033015a05040488075034e0c2c0728767046e164c088809901a601142b2856300da25944a0895b131223cc4558029004a029606985f307a6130c2be850903f218bc35b804f09fa04b44de4025874e03940a08091190615940698075034e0c2c34a837b046e164c08881d302a6009439188a3033a07e435e85a108e615bc1e78509102603f414b811f05fe06ec22482a1041e079c24d80d119fd01b65fc8bbb178a2d9410d40458d2a1d9c16b88cb066219944c689bb01b100ce019806c807b254405488b30a6a011200acd69107a1064417853f002a00f44cc87a108de075417c8d2b07f214b201ec83d06f610646b4882f0a7e00f476384bf17ea02940d5821306c6384422681ed0e3e141454e401586f635a400a80ee824b0dcc18a821f0249036606c881c850f083c15d427d8de600ba117c2d31edd032e14380cb18ad087e13e820f043d03a61fb80e9036e08ba0c3c1870cb6080a0dac2571a3a070c7f181b4824b0dcc18a827d041e04947e68f6e84fb1a9c48a845905a20ad20b8c17d03ce05c20c1c40d16ed041e084827d020e22cc0c1427d8b822cea03ac3e7081a267c18e87c11bc22ddc142807502be056407c801913f201cc35687190a7e0b3a0c2c185041e10540f38f1684eb100c1908e5680db06142d983a7041e037c24d806d010e13ba102c1b7090204540c5858e830b0dec2d987710b7a0bb4043407d86f601f2090c12107ce09f413a89f900e609fc17f8205030904861f38813045e048408a824f0e220bec0d48b76826f0f9c0db813705aa08ba016c37b0aa2155c107802c82ff214c0bf42a5929a02bc31382a48553097416342a780a202147c882838a02162a123c8530c2a35dc1738265048e0adc5c28a9d03160ee207ac0f50e11076e22a804e82e30b3c1548282816b04ec08880bf037e0a9c36b8a650e2a02d44dd89b910ea312c4488e5511721e74383848d03b605c2167c275059d09ee13d843882ff0974131817e860316e424f82f784c6169a03ec6a70de601f2178c0ad017e158417842998532038217ac26305910bc672d809882df0c340b7418989ca062202ec05d003a0b7616e815f08c90bb603680de85d70bac2c742d192da0b42175c01d1d960a0a03bc1cf0b9201da174c4a908ba14d204fc231013d06262408188826f06dc409822f0e9605640908537022a06a409b417f9016203c15b81eb05062e4c0bf42c5849e07aa00fc01f05f61034118836106d20df40894031833603b40cf8091002236c434e8fd91a16157c383879d0c620b1422f803085c718a409d80ed0d6233a206bc25b05623d7c181874901ae114a170c70b0e121dcc26a425f8df2097a16fc3191eaa022a16ec15904f62f8c07c427b822a1ab438c41c78e86) (q (ReplayFast.packedGroup 6 0x2e8c16589a11301028e6d888731372230446840838d2a0c2c00483d5174a25cc4dc82450abe33e40448b6503f20872036c19f027615b437f806300bb017402a81a9049601b2031c0150d2a029c0618111034e0c2c00483d512e626e42af808916ca0554041815d113e23a400180a30ff6018c12289ad134e02cc4658bef1a6a05ac5aa40a387aa0c2c3a180a51bbe17dc4d3836f044a2fbc0b585888007005406180a7034e0f5408880a3014a1fec0318245135a03241008969000502963a1812a81470f5418585f7019e0dba03fc05500ba01fc00e40a184a6216c1318cfc810b100c02ec05d00aa3d4c2ed83c704fe0bec039811502c20072023c1f9008d020602a866700bb0a043a3805c80fb01541e388a70352079c036c24f03c5009e42d8253055633f4013826b0cfe0062022c5b10c86119442d804480d7189c67e40578ace15a4129817519fa008c60e4045808a185c2ae811d0089014e51184a905d23ccc1078749060603aa024c2cd041e395c11d829904f606b41e14047865e090c48c40138002094c009402b8dda1c8c314877d1af100a613b8bdf0b660a0a006c723001a18a2009c6eb0b8a12a4848804d073e010c6ca82fd0031000600a8001002600140c84013800a067c00080e5015a029c00589ad134e25a401480130ac200dc05f4029802a029c061815702c60e8418e8b7901d9004e1348085034e1a4c44c400b802a030c39b86710ff6069c1e7840d063a002c4c983c512ca03b4133897d17a9002e00a80c304d2264c0ab83a101d9000600280010122002c0cf8029027602b405380470026041c0154013802a164c0488695033e0dac06185f1014e02641b68157060a004c198804900da00542b1856501321a5406185f102220024035895d12e626e40f981f90a12028c12f81a1009e08544928779009712443674049802a030c2f88031853e26b44d789a71a66260c5fc8030808f005434a80c3027617c408881bf017e15840b987151382207c15c825901420efa000c0150052002c0cf836b018602b409d85f1014e00cc0ab836d013200f4000829f034e26b461e8c4b03bd00a60058029015900ae6808001034d00a600280a700a600a2009c01506f60c1437c80c30be2029c3ed830b061a0c3c0d3801307de15d45e780990056012c1478e76802721d44d68012805300543d48111018604ec048819f008e055c1bd85f1014a02f404c80d3009200a41b7805707aa01b60d38d63081a1ab43b84049802a0dec34a80c30be21f6c185830d061e01b40d3895d12e626e420680a30a1202240ed8770808f1a542f883d903fe36dc02480290f8a051c0a188db12ba25cc4dc888111de24dc16180a3010203c40ae81bd008d01263ed830d061e0124015834880a70014053805300b700cc0ab4057802a030c09d85f1033603b40d282e3046a3bcc2b281b280670dec019405383fe00540cf80c3027617c408887a9007a066c0d2829f135a269c4d8896910ea23dc5fc89610d7e11e423d85f100a60cec2b98ef280a71f6c0b78cc7179e231449c850d01e100ce0ee808480271ff414f80570ff100363be8012801700140068091015a029c0cf800b06d6016c0298561017e16e432182f70066125c24d810f003210543814053802a1a5405380c3117e25940e38015018602b434a88bf1282014c4b2891912e6236c05387a900fa15dc2f6836b0d2a12a404c836d02ae1be42ff8017060a1c8c3ae86bb1b7e368203ec6950222035406980cd066a050c35e887f11de2404015804706e2086410b82ef0491016e048801506520cb4195830f061a1f6c34a80ad0186302402d802b0e86226c0e9405b802a1f6c19680ab0185002e006800b0159012618687db00b629dc2fd80d5015202ba005c19f0122029c052807d002a029c06180c7002a030c053800b00530f742fd80d506dd002e00a885b0b72164c2ae86950186044401485650ac6098c4f78a230d1e17b404c81bb0326034c0a1814710fe24940b48503115a25cc093800b009100a600a86950186044448c88bf115a25cc4dc896511e6157c0448523028621fc0ae8195005202640698d37024e07fc02440a987ba17ec054857680fb005405380c300fa031e3a180b587b60804122407d81221a54053807d014902be63b81fa80fb0054187830d0fb6030c014809901a601f401580ab94ee17ec65f407d80fa15e2054c94b10ea23f44d6833f0d6e2002052c015017e15840cf80910d2a030c088871500da253c4b989b9077e02240a880a5032e22fc4d6896502f229dc2918138814b158434a8111061a0c3c0d1804f0b3a040c23c811703fe04f461c407d980e251c3918b7d0bfe1af40ff815680db259c5ff8c250a0624640bc8a77061e00ac4c3857880af1c8c1e782dd090d01560ac8b5f05b901162dc855d13de1a4433f8580801b0034098803d015a02fc2b080a7001a066c0d28015018612a402285ed034e0f5444c8d04808b216c254837d013610341098220807b1df43538e2f093210e2019c2630b5100960168156801b038c42d80a7005a0034353877d004900b642d830506f601d40f0400d802a069405680bf0ac2026442d804d02ae0db4375855d001a1f4c3e5830305fa2d243ac802d0a22069c0fb831d081a00cc00c400d90b60e7c20b81c904da0e6400682b08067057c15588d30561) (ReplayFast.packedGroup 6 0xce24f8273021500be000837303e2005a016c2031ccd00ae34d8000804f000418a8f8d0fc10096375839f03ea365405782fd060601cc00c851103ed008e42d81c905650086000803d0036008408086eb062a0dcc14a86290ff60f3c011804d0086080c1044023813a0002010c0010dd60c541b98295003600dc1018e670496082200dc001062a006c01a401f8002216c1b9806f039a09842c882ad041d005e6c38000802b00042e2812e802700042dc864317960bda005c24f0a81002610a840303a1001e0008315074e382c0458e1c80070c9c000c00b002604a40098003000e00240ab80150001001e00080070006004c005836b039e005c0b1823f0136191c61e8f5304621e9424184d70d52128a00bc00100260056015800b800a02a400380e50e6e000c00980a7033e00540df80170012055c134800b034d005e00a81bf033e00040018013000e0dac07280a7015209f40ab8163031a191c61e809b01da08c40c487a4802b004c00180370f5e00240ab4013800a001c059400d8c6a101c40f40098416029a003c007001200b40094009800a067c00180070066055c053836d013204ec054800102b607fc06481a71a02003404180ed1c5a2d0400f4007800a001c00480210002029c001809910b60db40ab8305002e171437c801504a601e200ac00306d6216c182807500290026003885b033e029c0548001004e069c00489b910b60ba451180230806189c00888228047216c02940078042067c09d80bf037e001c04c80a70006024400086950ada04440548023034e0204076819b14ca26e4612805f0652031a011c695061600241ea814512ba26e440f8c4d004608b448e89ad02f625a447b88cb0ad205d40fc86bf067a033c05240078042024405f8695000204ec0cf80a70152000c0128007034e020406180ed021a1912012c6f9005d008601280010042029c001809906da055c02285b30b4e079c11380e100a2058404340219d46079c0848d010042069a022c4970936083c3de4003800a000a015c5c504a60a9a00aceb1002900a615580550536025a013c40d039e01dc1be88cc804b02840004015860a0dec107853504be0d9c225807502263d12001c19f0006198c05380a9022200042b68029017e00540cd80ed016a048c4c589b9004a0394149894d018a1ecc129863505820544476805910de25944be82a4804b000c42d80010ada029c0888663015203b409189b9033602d40d28253004e00940d3803302ae07fc1d0824512ca2df41e7897d135e365c0bb84f305ca1c2a012c85b00d60092013c0ed012201ac6d840158052067c0018001004e02cc00a86a704a60aac14d80d1003100560cf8029004e02cc001800102c6094c14d820f0092005472b823b1dbe0a62013c0270089009605380a907aa0d4c07d8024804f000c05380a90002009c0d383d5005609140ff805a80571df435380a90e4600ac38d815704ce286407d88f317de0ea2022c00310b602fc0538001012201140238027034d011e054869502220c2c00483d5173625cc4dc8245135a332c0fc80571195011604880bf01521d043a186950006198c05380010ada094c03f81a7061600244b989b919960224023815703fe286407d806711e6207c02288bf0b2a1b2a023c0030e4617fa022c0a9014e069c1ea830b0222046446b816d11e62fbc45f8d3502ca159c2b481d9080e013a014c19f0006198c05380a9022200042b6802901da048c4dc804501ca02cc4a686271b35011600080a1000500a60018029060202ca014c001008a000e0028002801702a41ea827506a5000e01480bf033e04ec05380a9008e03940598003001603b40d2806d1a0d002e05581bf033e002c4d689a717f2207c40d84030eba1a9c07280a904d20c740ab8755026a01ec1e7844b089e121c1be8da88017002c072400381ca02fc0df819f0276029c05481a702c600244a789b916ca13f44a6881b018a08ac0ae815501da1d747708003016d011e01480bf037e067c09d80a70152000402e80c9034e003404180ed0196007e05380a9000202fc006808301da149c0d28111018e299c6ef8139003e26ec4dc8969008e38b200fc0a914ce029c000800d010603b429381111bbe04e449580c7079e069440f881b080602ec0c78033063a121c00f8157078a03e41d0826708aa25944be82e0801b0034054405d814e02a4088856d012201741cd8063010603b40088a6513723094051408381061fe42f6807e8107269c5fc8085103d018e040819a80bb029c05481a700c61cb40414029815200a40728737015602cc053805d034e03340ab81ff048a0f3c206831d1a02121c1e28da900f6113a068c28503de045415f40cd8166017413481a680db149c39b89bb1372343c4b482111c31017605480e5146600dc0ab4029800201b4048805d01da029c0548029019726b44b483a100b500a605480011b2e17b4014405d80020174000806d0122069c064c033000d005600a850e818f00540d840c3802a071205ec015029502ce00a8190815f00544b840ab802a0372054c015018501b600a819f0276029c06181110d861a54036819b01da00442938083014626b44d789a712d234cc4c18bf913461aec5d1879d01120b6440d40a38a4e1a545338d971bbe17b40a6814311d2028c313862f0c6207ac0ae84d113ce))) (q (ReplayFast.packedGroup 5 0x58407c807100e5000e001802f0001000e02d8001800a000c0008029007e017442d80670539000608880a9034e001c056800301221a540cf8067000203b40cd80110012055c00980bf0ac2014c31a863300a225cc4dc821919f2149412880e7125a0c4c0cb88a9130211845d1400980ce013c00985ff0012012428380391166003c00e40098bfe019c0278075056100060338083003e216c00080230032015a003c01500070444054819f012204ec0018007015a17c400489b902e6309405f803d053d002601f800900aa00f403289c5017d0026054805d012203b40cd8011053e09544d7840313060f14133879c800f000c036803f081a121c01d807e800702a408881a70276024434a819f000e02b42f8800902ae0f6400580bf037e15840b9800311961c545b282b910ea312c18983110332081c034400b8152002409d8007015a17c42c9803100ce018c005807d006a083c03c870300ed00260038009034d002e3c0804280130444054813b015a17c40488695033e010404c8009017e06fc2b081730006232c40f884b073a353a004c0a900ce018c09d80910d2a067c2c98045044e079c01a85170aa6002c076819b00220a7c77e83bd135a18c420184051a661dc4655811b08aa0854494804a800f069c02380a90122019c031819f000e03b4008806f12e626e46d0800904a9011e0338046805300a4026805d00aa02c4014408580de26e200bc01715c2020435480f905d501fe01f828d122a01fa000c0d70001000e00180f6810702e4000408189c6000203fc229000101f60e5800080f3082400040778406000203ac239000101c6038800080df289c000406d888a0002035c3eb0001019e1b9800080cb2d340004063862a000202fc3550001017618b8000809b0fa4000403f87c20002014c2b1005100f600083e1062e01f201cc2af03d5009604f804d000200f40128093082e08242c8803f08fe126428f402d80020c5401c80a1006e01643c384a70c7e3464016405b811a000202cc001062a0a1a02bc46516be1f42028c96716fe0142029c6951afe123c2468051129e25cc4dc859b1b4219ec411405192ce224448c86b90e0e0c4c188806480330004027801f062a216c17e8303055e0ac403983990046110c00c824108ee07a200ac00104a6171400a85870b1612147f1404f800202e442d81cf094a0abc346825b05623d7c18180c08093007c4eb8000808f000418a808f05020c14242858f00920d2c12f8223008e022a024c001062a023c14084850b1e0b7c023c27903150106020800080870254125824f03c60b1405e818116be3d9a01ac00116660822005c7810015) (q (ReplayFast.packedGroup 3 0x2c0d381a5002602b400a80010016000c05481110022003c0cf8293017e158414480c5001a052403089ad135e232c4c183a50e110056056800b0012000400180110152019c02c824b1cce042404c819f05260c0409d81c11bca17c46a685088027000c00880a9002602fc0338063033e005409d80851a0d004e01380088023002c076400f8336002e0158009800a0004059400381ca00060008067000600b4027805b0049000e0548003015a04ec2f880010042006c4d689b10132258400480bf037e3c0a004c06700c6000437582950036000c01b805900663d2c12580771881001e0158d6315c2005c04086a90502) (ReplayFast.packedGroup 1 0xa0024005800100ce000c3238231081a01ac01f826900c6001c1468487053a01ec48a80f9015632f46a8805e8007)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h45 h50 h52 h58 h59 h61 h64 h91 h96 h100 h105 h114 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3183 u58 58) u61 61),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u50 Z863 50),(R Z3934 u60 60),(R u50 Z863 50),(R u50 Z863 50)⟩,Z1532,Z2356⟩,⟨⟨(R u7 Z297 7),Z3353,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1041,Z4018,Z1041,Z1041⟩,(R u100 Z1721 100),Z2471⟩,⟨⟨(R u91 Z503 91),Z3582,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1202,(R Z4136 u45 45),Z1202,Z1202⟩,(R u70 Z1935 70),Z2704⟩,⟨⟨(R u70 Z668 70),Z3805,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1409 91),Z2156,Z2835⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3236 u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z3959,Z925,Z925⟩,(R u91 Z1572 91),Z2377⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3417,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1077 6),Z4040,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1783,(R u57 Z2503 57)⟩,⟨⟨(R Z550 u44 44),Z3641,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z4159 u60 60),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1971 7),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3861,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1433,(R Z2196 u59 59),Z2855⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3296,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z963,Z3977,Z963,Z963⟩,(R u96 Z1626 96),Z2414⟩,⟨⟨(R u65 Z408 65),Z3469,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1118 7),Z4061,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1842 100),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z577,Z3707,Z577,Z577⟩,Z1298,Z2005,(R u50 Z2770 50)⟩,⟨⟨(R Z760 u32 32),Z3886,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1468,(R u100 Z2258 100),Z2892⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3318,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1001,Z3999,Z1001,Z1001⟩,(R u1 Z1655 1),Z2434⟩,⟨⟨Z457,Z3515,Z457,Z457⟩,⟨(R u71 Z1155 71),Z4118,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1886,(R Z2642 u123 123)⟩,⟨⟨Z625,Z3762,Z625,Z625⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2067 57),Z2808⟩,⟨⟨(R u65 Z821 65),Z3912,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1508 96),Z2317,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3204,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3938,Z876,Z876⟩,(R (R Z1555 u27 27) u32 32),Z2360⟩,⟨⟨(R u71 Z303 71),Z3376,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z4024,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,Z2483⟩,⟨⟨(R u91 Z510 91),Z3593,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1216,Z4141,Z1216,Z1216⟩,(R u70 Z1944 70),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3826,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1413 96),(R Z2165 u105 105),Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3247,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z3963,Z931,Z931⟩,(R u91 Z1578 91),Z2387⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3427,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),(R Z4045 u60 60),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1798,(R u121 Z2528 121)⟩,⟨⟨Z554,Z3651,Z554,Z554⟩,⟨Z1270,Z4163,Z1270,Z1270⟩,(R u7 Z1977 7),Z2756⟩,⟨⟨(R u71 Z720 71),Z3874,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u61 61),(R (R Z2219 u105 105) u123 123),Z2859⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u96 Z3300 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z974 u52 52),Z3981,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1634 96),Z2419⟩,⟨⟨Z424,Z3473,Z424,Z424⟩,⟨(R u7 Z1126 7),(R Z4081 u45 45),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1848 100),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z586,Z3713,Z586,Z586⟩,Z1307,(R Z2033 u36 36),Z2783⟩,⟨⟨(R u96 Z775 96),Z3898,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1478 u125 125),Z2262,Z2903⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3323,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1006,Z4005,Z1006,Z1006⟩,(R u65 Z1676 65),Z2444⟩,⟨⟨Z466,Z3524,Z466,Z466⟩,⟨Z1170,Z4122,Z1170,Z1170⟩,Z1895,Z2678⟩,⟨⟨(R u6 Z635 6),Z3778,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u91 Z1374 91) u123 123),(R u57 Z2080 57),Z2813⟩,⟨⟨(R u65 Z832 65),Z3920,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1512,(R (R Z2327 u105 105) u125 125),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3208 u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z895 u114 114),Z3944,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u96 Z1563 96),Z2365⟩,⟨⟨(R u71 Z311 71),Z3384,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),(R Z4029 u60 60),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1768 u36 36),Z2487⟩,⟨⟨(R u91 Z519 91),Z3606,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u57 Z1234 57),Z4145,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),Z2736⟩,⟨⟨(R u7 Z688 7),Z3830,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1417,(R Z2169 u122 122),Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z939 91),Z3969,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1616 96),Z2392⟩,⟨⟨(R u1 Z377 1),Z3436,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4052,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1831 100),(R Z2537 u114 114)⟩,⟨⟨Z560,Z3668,Z560,Z560⟩,⟨Z1277,Z4167,Z1277,Z1277⟩,(R u71 Z1993 71),(R u50 Z2760 50)⟩,⟨⟨(R u71 Z727 71),Z3878,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1454 u61 61),Z2250,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u96 Z3305 96),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z3987,Z978,Z978⟩,(R u96 Z1638 96),Z2424⟩,⟨⟨Z434,Z3498,Z434,Z434⟩,⟨(R u71 Z1139 71),Z4086,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,Z2621⟩,⟨⟨Z609,Z3719,Z609,Z609⟩,(R Z1319 u122 122),(R u100 Z2042 100),Z2794⟩,⟨⟨Z787,Z3902,Z787,Z787⟩,Z1486,(R u100 Z2266 100),Z2909⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3331,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,(R Z4009 u60 60),Z1022,Z1022⟩,(R Z1687 u105 105),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z473,Z3550,Z473,Z473⟩,⟨(R Z1189 u32 32),Z4127,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u6 Z1912 6),Z2682⟩,⟨⟨(R u6 Z647 6),Z3784,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R Z1400 u27 27) u32 32) u60 60),Z2124,Z2819⟩,⟨⟨Z840,Z3924,Z840,Z840⟩,Z1517,Z2341,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3231,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z3948,Z905,Z905⟩,(R u96 (R u91 Z1567 91) 96),Z2369⟩,⟨⟨Z315,Z3390,Z315,Z315⟩,⟨(R u6 Z1071 6),Z4034,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1775 100),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z532,Z3620,Z532,Z532⟩,⟨(R u121 Z1251 121),(R Z4155 u60 60),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1962 7),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3839,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1421,(R Z2192 u44 44),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3292,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,(R Z3973 u60 60),Z952,Z952⟩,(R u96 Z1622 96),Z2410⟩,⟨⟨(R u65 Z396 65),Z3445,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z4057,Z1105,Z1105⟩,(R u100 Z1835 100),(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z569,Z3691,Z569,Z569⟩,(R Z1292 u58 58),(R u71 Z2000 71),(R u50 Z2765 50)⟩,⟨⟨Z735,Z3882,Z735,Z735⟩,Z1460,(R u100 Z2254 100),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u96 Z3309 96),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z3995,Z986,Z986⟩,(R u1 Z1647 1),Z2430⟩,⟨⟨Z450,Z3508,Z450,Z450⟩,⟨(R u71 Z1148 71),Z4113,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1880,Z2627⟩,⟨⟨Z616,Z3756,Z616,Z616⟩,(R u91 Z1353 91),(R u100 Z2049 100),(R Z2804 u114 114)⟩,⟨⟨(R u1 Z804 1),Z3906,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,Z2272,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3339,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z4013,Z1034,Z1034⟩,(R u50 Z1701 50),Z2464⟩,⟨⟨Z487,Z3568,Z487,Z487⟩,⟨(R u96 Z1194 96),Z4131,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1921 6),(R u100 Z2692 100)⟩,⟨⟨Z656,Z3791,Z656,Z656⟩,(R u91 Z1405 91),(R (R Z2141 u44 44) u58 58),Z2824⟩,⟨⟨(R u50 Z854 50),Z3930,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u96 Z1522 96),Z2346,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3184 u58 58) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z866,Z3935,Z866,Z866⟩,Z1534,Z2357⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3372,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,Z4021,Z1043,Z1043⟩,Z1724,Z2473⟩,⟨⟨Z504,Z3583,Z504,Z504⟩,⟨(R u96 Z1204 96),(R (R Z4137 u45 45) u60 60),(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u70 Z1938 70),Z2707⟩,⟨⟨(R u70 Z670 70),Z3806,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1410 91),Z2158,Z2836⟩⟩,⟨⟨⟨Z35,(R (R Z3237 u59 59) u61 61),Z35,Z35⟩,⟨(R u91 Z926 91),Z3960,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1573 91),Z2380⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3422,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1079,Z4042,Z1079,Z1079⟩,Z1784,(R u57 Z2505 57)⟩,⟨⟨(R Z551 u44 44),Z3642,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1260 121),Z4160,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1973 7),Z2753⟩,⟨⟨(R u7 Z706 7),Z3866,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1434,Z2203,Z2856⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z3297 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z965,Z3978,Z965,Z965⟩,(R u96 Z1627 96),Z2415⟩,⟨⟨(R u65 Z411 65),Z3470,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1120 7),Z4062,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1845 100),Z2594⟩,⟨⟨Z578,Z3708,Z578,Z578⟩,Z1301,Z2011,(R u50 Z2771 50)⟩,⟨⟨(R Z763 u32 32),Z3895,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1471,Z2259,Z2896⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3319,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1002,Z4000,Z1002,Z1002⟩,(R u1 Z1656 1),Z2435⟩,⟨⟨Z459,Z3517,Z459,Z459⟩,⟨(R u71 Z1156 71),Z4119,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1889,(R Z2644 u123 123)⟩,⟨⟨(R Z627 u69 69),Z3763,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2072 57),Z2809⟩,⟨⟨(R u65 Z824 65),Z3917,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1509 96),(R (R Z2323 u105 105) u125 125),Z3095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3205 u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,Z3940,Z882,Z882⟩,(R (R Z1559 u27 27) u32 32),Z2361⟩,⟨⟨(R u71 Z308 71),Z3378,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),Z4026,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1758,Z2484⟩,⟨⟨(R u91 Z512 91),Z3595,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 Z1223 57),Z4142,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3827,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1414 96),(R (R Z2166 u105 105) u122 122),Z2840⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3257,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z933 91),Z3964,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u91 Z1579 91),Z2388⟩,⟨⟨Z368,Z3432,Z368,Z368⟩,⟨(R u70 Z1093 70),Z4046,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1827 100),(R u121 Z2529 121)⟩,⟨⟨Z555,Z3661,Z555,Z555⟩,⟨Z1271,Z4164,Z1271,Z1271⟩,(R u7 Z1978 7),Z2757⟩,⟨⟨(R u71 Z721 71),Z3875,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1451 u61 61),(R (R Z2220 u105 105) u123 123),Z2862⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3301,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z975 u52 52),Z3982,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1635 96),Z2420⟩,⟨⟨Z425,Z3481,Z425,Z425⟩,⟨(R u7 Z1127 7),Z4082,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1849 100),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z601 u5 5),Z3715,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1312,(R Z2034 u36 36),Z2787⟩,⟨⟨(R u96 Z777 96),Z3899,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1479 u125 125),(R u100 Z2263 100),Z2906⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3324,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1009,Z4006,Z1009,Z1009⟩,(R u65 Z1679 65),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z468,Z3531,Z468,Z468⟩,⟨Z1176,(R Z4123 u45 45),Z1176,Z1176⟩,(R Z1900 u69 69),(R u100 Z2679 100)⟩,⟨⟨(R u6 Z638 6),Z3780,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1375,(R Z2086 u45 45),Z2814⟩,⟨⟨(R u65 Z834 65),(R Z3921 u45 45),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1513,(R (R Z2328 u105 105) u125 125),(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3209 u122 122) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z896 u114 114),Z3945,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1564 96),Z2366⟩,⟨⟨(R u71 Z312 71),Z3385,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4030,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1769 u36 36),Z2488⟩,⟨⟨Z522,Z3610,Z522,Z522⟩,⟨(R u57 Z1235 57),Z4146,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1951 70),Z2738⟩,⟨⟨(R u7 Z691 7),Z3833,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1418 96),Z2170,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3261 u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z942 91),Z3970,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1617 96),Z2399⟩,⟨⟨(R u1 Z379 1),Z3437,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4053,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1832 100),(R u50 Z2547 50)⟩,⟨⟨Z561,Z3670,Z561,Z561⟩,Z1280,(R u71 Z1994 71),Z2761⟩,⟨⟨(R u71 Z729 71),Z3879,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1455,(R u100 Z2251 100),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u96 Z3306 96),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z3988,Z981,Z981⟩,(R u96 Z1639 96),Z2425⟩,⟨⟨Z437,Z3500,Z437,Z437⟩,⟨(R u71 Z1142 71),(R Z4087 u60 60),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1858,Z2623⟩,⟨⟨Z610,Z3721,Z610,Z610⟩,(R Z1320 u122 122),(R u100 Z2043 100),(R Z2800 u114 114)⟩,⟨⟨Z792,Z3903,Z792,Z792⟩,Z1487,(R u100 Z2267 100),Z2910⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3333,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),(R Z4010 u60 60),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z474,Z3563,Z474,Z474⟩,⟨Z1190,Z4128,Z1190,Z1190⟩,(R u6 Z1914 6),(R u100 Z2683 100)⟩,⟨⟨(R u6 Z650 6),Z3786,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 (R u91 Z1402 91) 96),Z2126,Z2820⟩,⟨⟨Z845,Z3927,Z845,Z845⟩,(R u96 Z1518 96),Z2342,(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z3952,Z911,Z911⟩,(R u96 Z1569 96),Z2371⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3412,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1073 6),Z4037,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1777 100),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z533,Z3632,Z533,Z533⟩,⟨(R u121 Z1252 121),Z4156,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1965 7),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3840,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,(R (R Z2193 u44 44) u59 59),Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3293,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z956,(R Z3974 u60 60),Z956,Z956⟩,(R u96 Z1623 96),Z2411⟩,⟨⟨(R u65 Z399 65),Z3446,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z4058,Z1110,Z1110⟩,(R u100 Z1837 100),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z574,Z3696,Z574,Z574⟩,(R Z1293 u58 58),(R u71 Z2002 71),(R u50 Z2766 50)⟩,⟨⟨Z739,Z3883,Z739,Z739⟩,Z1462,Z2255,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u96 Z3310 96),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z995,Z3996,Z995,Z995⟩,(R u1 Z1649 1),Z2431⟩,⟨⟨Z451,Z3509,Z451,Z451⟩,⟨(R u71 Z1150 71),(R Z4114 u45 45),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1881,Z2633⟩,⟨⟨Z618,Z3758,Z618,Z618⟩,(R u91 Z1354 91),Z2051,(R Z2805 u114 114)⟩,⟨⟨(R u1 Z809 1),Z3907,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1499,Z2304,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3341,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1035,Z4014,Z1035,Z1035⟩,(R u50 Z1710 50),Z2465⟩,⟨⟨(R Z495 u27 27),Z3569,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1196,(R Z4132 u45 45),Z1196,Z1196⟩,(R u6 Z1923 6),(R u100 Z2693 100)⟩,⟨⟨(R u70 Z661 70),Z3792,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 (R u91 Z1406 91) 96),(R Z2142 u58 58),Z2829⟩,⟨⟨Z856,Z3931,Z856,Z856⟩,(R u96 Z1523 96),Z2348,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3198,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z872,Z3936,Z872,Z872⟩,Z1549,Z2358⟩,⟨⟨(R u71 Z301 71),Z3373,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,Z4022,Z1045,Z1045⟩,(R u100 Z1730 100),Z2476⟩,⟨⟨(R u91 Z506 91),Z3589,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u96 Z1207 96),(R Z4138 u45 45),(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u70 Z1940 70),Z2713⟩,⟨⟨(R u70 Z673 70),Z3823,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1411 91),Z2161,Z2837⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3245,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z928,(R Z3961 u45 45),Z928,Z928⟩,Z1575,Z2381⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3424,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z4043,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1786,(R u57 Z2506 57)⟩,⟨⟨(R Z552 u44 44),Z3644,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1261 121),Z4161,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1974 7),(R u50 Z2754 50)⟩,⟨⟨(R u71 Z714 71),Z3868,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1439,Z2214,Z2857⟩⟩,⟨⟨⟨Z141,Z3298,Z141,Z141⟩,⟨Z972,Z3979,Z972,Z972⟩,(R u96 Z1630 96),Z2416⟩,⟨⟨(R Z417 u105 105),Z3471,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1122 7),Z4079,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1846 100),Z2606⟩,⟨⟨Z579,Z3710,Z579,Z579⟩,Z1303,Z2019,Z2781⟩,⟨⟨(R u96 Z768 96),Z3896,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1476 u125 125),(R u100 Z2260 100),Z2898⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3320,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1003,Z4003,Z1003,Z1003⟩,(R u65 Z1670 65),Z2437⟩,⟨⟨Z460,Z3519,Z460,Z460⟩,⟨Z1158,(R Z4120 u60 60),Z1158,Z1158⟩,Z1890,(R Z2645 u123 123)⟩,⟨⟨(R Z628 u69 69),Z3775,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2074 57),Z2810⟩,⟨⟨(R u65 Z828 65),Z3918,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1510 96),(R (R Z2325 u105 105) u125 125),Z3096⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3206 u122 122) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z3942,Z892,Z892⟩,(R u96 (R u91 Z1561 91) 96),Z2362⟩,⟨⟨(R u71 Z309 71),Z3380,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1056 u69 69),Z4027,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1760,Z2485⟩,⟨⟨Z513,Z3596,Z513,Z513⟩,⟨(R u57 Z1225 57),Z4143,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z679 70),Z3828,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,(R (R Z2167 u105 105) u122 122),Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3258 u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z935 91),Z3967,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1614 96),Z2389⟩,⟨⟨(R u1 Z370 1),Z3433,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4047,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1828 100),(R u121 Z2531 121)⟩,⟨⟨Z556,Z3663,Z556,Z556⟩,⟨Z1272,(R Z4165 u60 60),Z1272,Z1272⟩,(R u71 Z1988 71),(R u50 Z2758 50)⟩,⟨⟨(R u71 Z723 71),Z3876,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1452 u61 61),(R Z2221 u123 123),Z2863⟩⟩,⟨⟨⟨Z188,Z3302,Z188,Z188⟩,⟨(R Z976 u52 52),Z3983,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1636 96),Z2421⟩,⟨⟨Z431,Z3483,Z431,Z431⟩,⟨(R u7 Z1129 7),Z4084,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1850 100),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3716,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1317 u122 122),(R u100 Z2038 100),Z2788⟩,⟨⟨(R u96 Z781 96),Z3900,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1480 u125 125),(R u100 Z2264 100),Z2907⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3327,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,Z4007,Z1013,Z1013⟩,(R u65 Z1682 65),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z469,Z3545,Z469,Z469⟩,⟨(R Z1184 u32 32),Z4124,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R Z1901 u69 69),Z2680⟩,⟨⟨(R u6 Z642 6),Z3782,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1389,Z2117,Z2815⟩,⟨⟨(R u65 Z835 65),(R Z3922 u45 45),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1514,Z2329,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3210 u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z3946,Z898,Z898⟩,(R u96 (R u91 Z1565 91) 96),Z2367⟩,⟨⟨(R u71 Z313 71),Z3386,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1067 6),Z4031,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1773 100),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z527,Z3611,Z527,Z527⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4153,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1952,Z2742⟩,⟨⟨(R u7 Z694 7),Z3835,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1419 96),Z2181,Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z947,Z3971,Z947,Z947⟩,(R u96 Z1618 96),Z2401⟩,⟨⟨(R u1 Z382 1),Z3441,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1102 70),(R Z4054 u45 45),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1833 100),(R u50 Z2551 50)⟩,⟨⟨Z563,Z3689,Z563,Z563⟩,Z1283,(R u71 Z1997 71),Z2762⟩,⟨⟨(R u71 Z730 71),Z3880,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,Z2252,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3307,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z984,Z3993,Z984,Z984⟩,Z1640,Z2427⟩,⟨⟨Z440,Z3501,Z440,Z440⟩,⟨(R u71 Z1144 71),Z4088,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1874 u5 5) u45 45),Z2624⟩,⟨⟨Z612,Z3722,Z612,Z612⟩,(R Z1321 u122 122),Z2045,(R Z2801 u114 114)⟩,⟨⟨(R u1 Z795 1),Z3904,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,Z2268,Z2911⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3335,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1027 u5 5),Z4011,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1698,Z2462⟩,⟨⟨Z478,Z3564,Z478,Z478⟩,⟨(R u96 Z1191 96),(R Z4129 u60 60),(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u6 Z1918 6),(R u100 Z2690 100)⟩,⟨⟨(R u6 Z651 6),Z3787,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1403 91),(R (R Z2138 u44 44) u58 58),Z2821⟩,⟨⟨Z847,Z3928,Z847,Z847⟩,(R u96 Z1519 96),Z2343,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z919 u27 27),Z3957,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1570 96),Z2372⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3413,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1074 6),Z4038,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1778 100),(R u57 Z2499 57)⟩,⟨⟨Z539,Z3633,Z539,Z539⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4157,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1967 7),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z701 7),Z3841,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1429,(R (R Z2194 u44 44) u59 59),Z2853⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z3294 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z959,Z3975,Z959,Z959⟩,(R u96 Z1624 96),Z2412⟩,⟨⟨(R u65 Z402 65),Z3454,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1113 7),Z4059,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1839 100),(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z575,Z3697,Z575,Z575⟩,(R Z1294 u58 58),(R u71 Z2003 71),Z2767⟩,⟨⟨Z746,Z3884,Z746,Z746⟩,Z1465,Z2256,Z2886⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3311,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,(R Z3997 u45 45),Z998,Z998⟩,(R u1 Z1650 1),Z2432⟩,⟨⟨Z453,Z3510,Z453,Z453⟩,⟨(R u71 Z1152 71),Z4115,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,Z2639⟩,⟨⟨Z619,Z3759,Z619,Z619⟩,(R u91 Z1360 91),(R u100 Z2054 100),Z2806⟩,⟨⟨(R u1 Z811 1),Z3908,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,Z2306,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3351,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z4015,Z1037,Z1037⟩,(R Z1715 u36 36),Z2469⟩,⟨⟨(R Z500 u27 27),Z3570,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u96 Z1198 96),(R Z4134 u45 45),(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u6 Z1924 6),(R Z2695 u114 114)⟩,⟨⟨(R u70 Z664 70),Z3801,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 (R u91 Z1407 91) 96),(R (R Z2143 u44 44) u58 58),Z2833⟩,⟨⟨(R u50 Z858 50),Z3932,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1525,(R Z2351 u45 45),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3200,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z873,Z3937,Z873,Z873⟩,Z1550,Z2359⟩,⟨⟨(R u71 Z302 71),Z3375,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1048,(R Z4023 u45 45),Z1048,Z1048⟩,(R Z1744 u114 114),Z2482⟩,⟨⟨Z507,Z3591,Z507,Z507⟩,⟨Z1212,(R Z4139 u45 45),Z1212,Z1212⟩,(R u70 Z1941 70),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3824,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1412 96),(R (R Z2164 u105 105) u122 122),Z2838⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3246,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z929 91),(R Z3962 u45 45),(R u91 Z929 91),(R u91 Z929 91)⟩,Z1576,Z2382⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3425,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z4044,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1789,(R u121 Z2525 121)⟩,⟨⟨(R Z553 u44 44),Z3645,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1269,(R Z4162 u60 60),Z1269,Z1269⟩,(R u7 Z1976 7),Z2755⟩,⟨⟨(R u71 Z717 71),Z3873,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1442,(R (R Z2217 u105 105) u123 123),Z2858⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u96 Z3299 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z973 u52 52),Z3980,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1633 96),Z2418⟩,⟨⟨Z421,Z3472,Z421,Z421⟩,⟨(R u7 Z1124 7),Z4080,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1847 100),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z580,Z3712,Z580,Z580⟩,Z1306,Z2025,Z2782⟩,⟨⟨(R u96 Z771 96),Z3897,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1477 u125 125),Z2261,Z2902⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3321,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z4004,Z1004,Z1004⟩,(R u65 Z1673 65),Z2439⟩,⟨⟨Z463,Z3522,Z463,Z463⟩,⟨Z1163,Z4121,Z1163,Z1163⟩,Z1892,(R Z2646 u123 123)⟩,⟨⟨Z633,Z3776,Z633,Z633⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2078 57),Z2811⟩,⟨⟨(R u65 Z830 65),Z3919,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1511 96),(R Z2326 u125 125),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3207 u122 122) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z894 u114 114),Z3943,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1562 96),Z2363⟩,⟨⟨(R u71 Z310 71),Z3382,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4028,Z1057,Z1057⟩,Z1763,Z2486⟩,⟨⟨(R u91 Z516 91),Z3602,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u57 Z1226 57),(R Z4144 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1949 70),Z2729⟩,⟨⟨Z686,Z3829,Z686,Z686⟩,Z1416,(R (R Z2168 u105 105) u122 122),Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3259 u123 123) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z3968,Z937,Z937⟩,(R u96 Z1615 96),Z2390⟩,⟨⟨(R u1 Z373 1),Z3434,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z4049,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1830 100),(R u121 Z2532 121)⟩,⟨⟨Z557,Z3665,Z557,Z557⟩,⟨Z1274,(R Z4166 u60 60),Z1274,Z1274⟩,(R u71 Z1991 71),(R u50 Z2759 50)⟩,⟨⟨(R u71 Z726 71),Z3877,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1453 u61 61),(R (R Z2222 u105 105) u123 123),Z2869⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u96 Z3303 96),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u52 52),Z3984,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1637 96),Z2422⟩,⟨⟨Z433,Z3491,Z433,Z433⟩,⟨(R u7 Z1130 7),Z4085,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1851 100),(R Z2620 u59 59)⟩,⟨⟨Z607,Z3718,Z607,Z607⟩,(R Z1318 u122 122),Z2040,Z2793⟩,⟨⟨(R u96 Z784 96),Z3901,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1481,Z2265,Z2908⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3328,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z4008,Z1019,Z1019⟩,(R u65 Z1685 65),(R Z2459 u64 64)⟩,⟨⟨Z472,Z3546,Z472,Z472⟩,⟨(R Z1187 u32 32),Z4126,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1905,(R u100 Z2681 100)⟩,⟨⟨(R u6 Z644 6),Z3783,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R Z1398 u27 27) u32 32) u60 60),Z2122,Z2817⟩,⟨⟨(R u65 Z837 65),Z3923,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1516,Z2340,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3211,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z3947,Z902,Z902⟩,(R u96 (R u91 Z1566 91) 96),Z2368⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3388,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z4032,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1774 100),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z528,Z3613,Z528,Z528⟩,⟨(R u121 Z1249 121),Z4154,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1958,Z2745⟩,⟨⟨(R u7 Z695 7),Z3837,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1420 96),(R (R Z2191 u44 44) u59 59),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3291,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z3972,Z951,Z951⟩,(R u96 Z1620 96),Z2409⟩,⟨⟨(R u1 Z383 1),Z3443,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1103 70),Z4055,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1834 100),(R u50 Z2560 50)⟩,⟨⟨Z566,Z3690,Z566,Z566⟩,(R Z1291 u58 58),(R u71 Z1999 71),(R u50 Z2764 50)⟩,⟨⟨(R u71 Z732 71),Z3881,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1459,Z2253,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u96 Z3308 96),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z985,Z3994,Z985,Z985⟩,(R u1 Z1644 1),Z2429⟩,⟨⟨Z443,Z3505,Z443,Z443⟩,⟨(R u71 Z1146 71),Z4089,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1879,Z2626⟩,⟨⟨Z613,Z3746,Z613,Z613⟩,(R u91 Z1351 91),(R u100 Z2048 100),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z798 1),Z3905,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,(R u100 Z2269 100),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3337,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4012,Z1032,Z1032⟩,(R u50 Z1699 50),Z2463⟩,⟨⟨Z481,Z3566,Z481,Z481⟩,⟨Z1193,Z4130,Z1193,Z1193⟩,(R u6 Z1920 6),Z2691⟩,⟨⟨(R u6 Z653 6),Z3789,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1404 91),(R (R Z2140 u44 44) u58 58),Z2823⟩,⟨⟨(R u50 Z849 50),Z3929,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u96 Z1520 96),Z2345,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z924 u27 27),Z3958,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u91 Z1571 91),Z2374⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3415,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1076 6),(R Z4039 u45 45),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1780 100),(R u57 Z2502 57)⟩,⟨⟨(R Z549 u44 44),Z3635,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4158,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1968 7),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z703 7),Z3854,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1431,(R (R Z2195 u44 44) u59 59),Z2854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3295,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z962,Z3976,Z962,Z962⟩,(R u96 Z1625 96),Z2413⟩,⟨⟨(R u65 Z405 65),Z3458,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),(R Z4060 u60 60),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1841 100),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z576,Z3701,Z576,Z576⟩,(R Z1295 u58 58),(R u71 Z2004 71),Z2768⟩,⟨⟨Z752,Z3885,Z752,Z752⟩,Z1466,(R u100 Z2257 100),Z2890⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3317,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,(R Z3998 u45 45),Z999,Z999⟩,(R u1 Z1653 1),Z2433⟩,⟨⟨Z454,Z3512,Z454,Z454⟩,⟨(R u71 Z1153 71),Z4117,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1884,(R Z2641 u123 123)⟩,⟨⟨Z622,Z3760,Z622,Z622⟩,(R u91 Z1365 91),Z2061,Z2807⟩,⟨⟨Z814,Z3911,Z814,Z814⟩,(R Z1502 u32 32),Z2311,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3352,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1039,Z4016,Z1039,Z1039⟩,(R u100 Z1720 100),Z2470⟩,⟨⟨Z501,Z3581,Z501,Z501⟩,⟨(R u96 Z1200 96),(R Z4135 u45 45),(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1925 6),Z2700⟩,⟨⟨(R u70 Z667 70),Z3803,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 (R u91 Z1408 91) 96),Z2154,Z2834⟩,⟨⟨(R u50 Z860 50),(R Z3933 u60 60),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1526,(R Z2354 u45 45),(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
