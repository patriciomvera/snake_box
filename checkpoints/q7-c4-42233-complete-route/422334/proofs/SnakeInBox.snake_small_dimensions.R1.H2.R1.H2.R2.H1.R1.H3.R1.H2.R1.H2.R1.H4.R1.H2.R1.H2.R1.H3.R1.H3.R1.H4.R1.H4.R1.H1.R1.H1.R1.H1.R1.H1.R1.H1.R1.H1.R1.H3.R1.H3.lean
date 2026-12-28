import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1825355 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 123159664394326) (lf 286739) (lf 286739)) (lf 16040583343) (lf 121510330671253) (lf 16980484317)) (node (lf 118208171532435) (lf 12416524441) (lf 68725718556749) (lf 3522857)) (node (lf 10671579287) (lf 516127) (lf 1925351) (lf 3318163)) (node (lf 31338833174565) (lf 129207314800843) (lf 62129722662989) (lf 98967321215016))) (node (node (node (lf 647199) (lf 138553498501216) (lf 647199) (lf 647199)) (lf 864788446912544936) (lf 118761685827734) (lf 1843393)) (node (lf 7969822190145161560200) (lf 1548349) (lf 9298167940976811344076) (lf 3473719)) (node (lf 1008894837821505688) (lf 7121298999747529801888) (lf 15369543845) (lf 3391851)) (node (lf 10994736874783114616866) (lf 15906480331) (lf 139104127590573) (lf 116560312827956))) (node (node (lf 84672462880915) (lf 103916265447573) (lf 15101272217) (lf 3178765)) (node (lf 1946378261) (lf 68723570810909) (lf 6376087583) (lf 3547567)) (node (lf 29139809902627) (lf 55531042086981) (lf 62129454243941) (lf 3252619)) (node (lf 4094042157) (lf 14966989007) (lf 7449927759) (lf 126456320278586))) (node (node (lf 117110136316053) (lf 3825639449) (lf 999920078253801626) (lf 3227927)) (node (lf 14832607389) (lf 9298023808194401632412) (lf 12986944728738600517712) (lf 3391829)) (node (lf 1026915284316102818) (lf 1468229558850871362) (lf 15906726091) (lf 3506559)) (node (lf 4228259887) (lf 5704933443) (lf 16175194289) (lf 1785946)))) (node (node (node (node (lf 1597603) (lf 131955757547606) (lf 1597603) (lf 1597603)) (lf 62125695688745) (lf 120960574849172) (lf 7449862207)) (node (lf 117658348609682) (lf 11584834534455804051498) (lf 123709890977997) (lf 3260715)) (node (lf 14966579351) (lf 105015844126878) (lf 1925283) (lf 3490145)) (node (lf 128104984289417) (lf 1679437) (lf 68726792429645) (lf 116559507521576))) (node (node (node (lf 1695903) (lf 138553766936676) (lf 1695903) (lf 1695903)) (lf 3557187619) (lf 48934106603545) (lf 3195139)) (node (lf 10404368998033204142098) (lf 68723839311931) (lf 9298167940976408625308) (lf 3391803)) (node (lf 2885984291) (lf 5033746499) (lf 1892455) (lf 3285391)) (node (lf 102815948431523) (lf 15906480325) (lf 9298240007367613317292) (lf 125356405981236))) (node (node (lf 29139004497941) (lf 101167217803412) (lf 52233044189259) (lf 3293453)) (node (lf 4093911069) (lf 106115557187757) (lf 123710025195727) (lf 3162439)) (node (lf 55528357437477) (lf 125908377182403) (lf 15638257893) (lf 3375485)) (node (lf 11879686315) (lf 16040845519) (lf 132507192058063) (lf 1572928))) (node (node (lf 954862087519248530) (lf 35737953542185) (lf 53332555817045) (lf 3244315)) (node (lf 4228128799) (lf 4362592315) (lf 12986944727638820388896) (lf 3359063)) (node (lf 2751782947) (lf 126457663250626) (lf 15772246187) (lf 102264782405656)) (node (lf 4228243495) (lf 5839151123) (lf 24830951474) (lf 1917034)))) (node (node (node (node (lf 1376393) (lf 126458467762266) (lf 1376393) (lf 1376393)) (lf 62126769446957) (lf 12617996333166656897094) (lf 210014103650366)) (node (lf 84628054252200188107194376) (lf 105016045559979) (lf 139103053766869) (lf 3375413)) (node (lf 53330676293663) (lf 11806208975238779568160) (lf 1603340847951945764) (lf 3424613)) (node (lf 8560118005452542083208) (lf 5436448837) (lf 132507057873069) (lf 125355600674856))) (node (node (node (lf 1543675923) (lf 131957099724906) (lf 1543675923) (lf 1543675923)) (lf 417811) (lf 123709622509781) (lf 3350935)) (node (lf 102815008776339) (lf 68723570860077) (lf 53332690034719) (lf 3178813)) (node (lf 10699336765825203077155) (lf 1614019) (lf 1612349146718330918) (lf 3457393)) (node (lf 129205167022243) (lf 5436465227) (lf 7584211047) (lf 138550545711156))) (node (node (lf 10182981046451145187346) (lf 1396149973103820838) (lf 52232909905995) (lf 3244303)) (node (lf 6241624093) (lf 139100906021045) (lf 122610245099679) (lf 3162443)) (node (lf 10773348923201055662114) (lf 125358554259650) (lf 15638241449) (lf 3473789)) (node (lf 12685025453) (lf 62128917192781) (lf 1080995317913600174) (lf 123158187999296))) (node (node (lf 2080579607) (lf 106115288703145) (lf 51133398294557) (lf 3522851)) (node (lf 6375596059) (lf 4362592303) (lf 15101321377) (lf 3490135)) (node (lf 6912598055) (lf 58829979623499) (lf 68727060930667) (lf 117657945423896)) (node (lf 11879702695) (lf 51132995624981) (lf 15638143161) (lf 119860995244116)))) (node (node (node (node (lf 1679517) (lf 125359358771296) (lf 1679517) (lf 1679517)) (lf 106114751783081) (lf 122610110881943) (lf 2072801)) (node (lf 7969714099905612644488) (lf 104466222637210) (lf 123709890928845) (lf 3522869)) (node (lf 10625612834976808796184) (lf 12953575613) (lf 15638241477) (lf 3408231)) (node (lf 58827831877675) (lf 7315497029) (lf 132507057823917) (lf 138549740404776))) (node (node (lf 5570224147) (lf 11363464596172608782356) (lf 14564384921) (lf 3514795)) (node (lf 837756402579759250) (lf 68723839311925) (lf 6510338127) (lf 3375425)) (node (lf 11476983971) (lf 1613893) (lf 15638257863) (lf 3424627)) (node (lf 3288703019) (lf 5302214727) (lf 7584210991) (lf 117660227125306))) (node (node (lf 117108525670547) (lf 1396149972701069334) (lf 122610379350171) (lf 3178773)) (node (lf 10805813397) (lf 106115557138589) (lf 1008928926440472734) (lf 3178833)) (node (lf 99517413531813) (lf 47834057990211) (lf 61030211084363) (lf 3383707)) (node (lf 15906349229) (lf 131955422773452) (lf 13577312605488510992464) (lf 131954281152576))) (node (node (lf 10256777031044749778962) (lf 12416622761) (lf 68725987057749) (lf 3326245)) (node (lf 10805829787) (lf 516155) (lf 1892581) (lf 3440987)) (node (lf 127005338443943) (lf 12175328513094859710530) (lf 59930565189677) (lf 126454038577176)) (node (lf 12819226795) (lf 12544200348022960848916) (lf 208915598770268) (lf 128657088397396))))) (node (node (node (node (node (lf 141841429446674) (lf 125358687682646) (lf 141841429446674) (lf 141841429446674)) (lf 8781505959783715651750) (lf 120960776315076) (lf 16980484285)) (node (lf 86871620378770) (lf 864792845361676440) (lf 68725718556701) (lf 3162411)) (node (lf 12819095707) (lf 106115691405487) (lf 1892547) (lf 3375457)) (node (lf 57728185999397) (lf 129207314768067) (lf 62129722662957) (lf 102265856147496))) (node (node (node (lf 647215) (lf 126459138850916) (lf 647215) (lf 647215)) (lf 1080969475564880044) (lf 122060220711062) (lf 138554573062336)) (node (lf 1269787) (lf 35738222026805) (lf 8265136760400524181660) (lf 3506487)) (node (lf 1008911880453079196) (lf 1597507) (lf 130307766132933) (lf 3441003)) (node (lf 10994736881380318609451) (lf 14027432133) (lf 9298240007368016167116) (lf 117659824472116))) (node (node (lf 1220629) (lf 103915996881045) (lf 1008925627905638552) (lf 3195149)) (node (lf 4093878299) (lf 95507501207548606221221916) (lf 6376054863) (lf 3178821)) (node (lf 55528088969251) (lf 1459212463857246274) (lf 57731273498665) (lf 3449251)) (node (lf 7315267629) (lf 13893198023) (lf 7449927727) (lf 128655343566906))) (node (node (lf 117110136348821) (lf 4362543145) (lf 120960977551514) (lf 3424537)) (node (lf 1302559) (lf 9298023808193998979228) (lf 12986944728738600517664) (lf 3424597)) (node (lf 1026919682362613922) (lf 127008023044291) (lf 15906726059) (lf 3539327)) (node (lf 7449485359) (lf 5704933395) (lf 16175145169) (lf 1835104)))) (node (node (node (node (lf 13020446866) (lf 138552827412566) (lf 13020446866) (lf 13020446866)) (lf 62126769446959) (lf 990910679573102740) (lf 25636487262)) (node (lf 1253401) (lf 11584834534455804051482) (lf 139103322218715) (lf 3309867)) (node (lf 14966841503) (lf 1581121) (lf 1053968771944300706) (lf 3514795)) (node (lf 6789194545579406164104) (lf 5167996997) (lf 68726792429613) (lf 117659019165736))) (node (node (node (lf 1695919) (lf 128658296356966) (lf 1695919) (lf 1695919)) (lf 3557187603) (lf 53332287348761) (lf 3219847)) (node (lf 120407194837147) (lf 33539064504365) (lf 1826911) (lf 3440955)) (node (lf 2886000675) (lf 5570617411) (lf 61029942616135) (lf 3375473)) (node (lf 129205167038635) (lf 15906611405) (lf 1957999) (lf 126455917625396))) (node (node (lf 46732801155093) (lf 103366241058964) (lf 52233044189211) (lf 3326221)) (node (lf 6241394717) (lf 106115557187741) (lf 123710025195679) (lf 3211591)) (node (lf 55528894308389) (lf 125908377247941) (lf 16175145191) (lf 3391869)) (node (lf 11611234469) (lf 8781650092566125297862) (lf 132507192058031) (lf 116561118134336))) (node (node (lf 954862087519273109) (lf 35737953542169) (lf 68725987057755) (lf 3277083)) (node (lf 6375612447) (lf 4362592303) (lf 15101321437) (lf 3408215)) (node (lf 56628003282983) (lf 126458200121538) (lf 1071986469458493610) (lf 105563317338136)) (node (lf 7449468967) (lf 6107586627) (lf 1908953) (lf 1966192)))) (node (node (node (node (lf 368669) (lf 128657491050586) (lf 368669) (lf 368669)) (lf 62126769446953) (lf 12617996333166656897046) (lf 210014103650366)) (node (lf 119307280507017) (lf 105016045559963) (lf 121510733455517) (lf 3391797)) (node (lf 35736342732825) (lf 11806208975238779502624) (lf 1603338648727093284) (lf 3457381)) (node (lf 8560118009301034123400) (lf 6241787981) (lf 139104127639781) (lf 126455112319016))) (node (node (node (lf 1812111379) (lf 138554169589866) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 14564384981) (lf 3416479)) (node (lf 120407194820755) (lf 68723570860061) (lf 53332690001999) (lf 3277117)) (node (lf 11208532131) (lf 13624729795) (lf 1612345848116068390) (lf 3482023)) (node (lf 837765199746654370) (lf 5436465223) (lf 62129856897103) (lf 105565599039546))) (node (node (lf 99516071190675) (lf 1396149973103820822) (lf 12765570287955625001034) (lf 3260687)) (node (lf 10537361557) (lf 139100906021037) (lf 1008928926708973774) (lf 3195211)) (node (lf 99517145063587) (lf 1026937276964839618) (lf 16175145129) (lf 3506557)) (node (lf 15906250925) (lf 1513262256791076940) (lf 1080995317645164718) (lf 125357211287616))) (node (node (lf 5838675991) (lf 106115288703129) (lf 68725718605901) (lf 3178789)) (node (lf 4228112407) (lf 4362592287) (lf 15101305049) (lf 3277145)) (node (lf 10847144907794660253730) (lf 58829979639883) (lf 62129722712109) (lf 119856968712216)) (node (lf 12819243183) (lf 46734814781461) (lf 15571026104) (lf 123159530176596)))) (node (node (node (node (lf 1679533) (lf 126458870415456) (lf 1679533) (lf 1679533)) (lf 132503030849705) (lf 122609976533143) (lf 2072769)) (node (lf 7969822190145161576596) (lf 855787295844155546) (lf 123709890928797) (lf 3359031)) (node (lf 10625756950164884652056) (lf 12953575609) (lf 15638241445) (lf 3424615)) (node (lf 58827831894059) (lf 7315628109) (lf 139104396091597) (lf 102266661453876))) (node (node (lf 10134659219) (lf 11363446580124630417428) (lf 15101272277) (lf 3547567)) (node (lf 981871590655615122) (lf 68723839311917) (lf 6510338079) (lf 3408193)) (node (lf 1368227) (lf 46734412128323) (lf 15503777959) (lf 3473779)) (node (lf 3020251173) (lf 6375989319) (lf 7449960551) (lf 119859250413626))) (node (node (lf 117110136283283) (lf 1515577) (lf 122610245001371) (lf 3227925)) (node (lf 14832378013) (lf 139100905971885) (lf 1004422578034032798) (lf 3211601)) (node (lf 125905692598437) (lf 56630687883331) (lf 1630363545496281162) (lf 3408255)) (node (lf 8707709976289488486564) (lf 131956429430990) (lf 13577312605488510992432) (lf 138551351017536))) (node (node (lf 87421443301523) (lf 12416622745) (lf 53332555767837) (lf 3162407)) (node (lf 10805829783) (lf 4228341807) (lf 1925349) (lf 3490139)) (node (lf 126455515504802) (lf 120410416455883) (lf 68726792478797) (lf 128653061865496)) (node (lf 16040452267) (lf 12544200349672429617172) (lf 208915598770236) (lf 131955623329876))))) (node (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 120960776315028) (lf 16980353213)) (node (lf 117657945956498) (lf 1531963) (lf 105180088500219139439820828) (lf 3195179)) (node (lf 14966579355) (lf 106115691405471) (lf 1892515) (lf 3408225)) (node (lf 89464347826477860678582308) (lf 981897982156300482) (lf 68727060930637) (lf 105564391079976))) (node (node (node (lf 148439304618014) (lf 128658162139236) (lf 148439304618014) (lf 148439304618014)) (lf 434227) (lf 1777753) (lf 3162371)) (node (lf 50031738724379) (lf 35738222026797) (lf 9298167940976811344028) (lf 3522871)) (node (lf 1008911880453062808) (lf 4765294659) (lf 130307497435301) (lf 3457387)) (node (lf 102816082665643) (lf 14832771277) (lf 9298240007368016167084) (lf 119858847760436))) (node (node (lf 29138736029715) (lf 103366442524836) (lf 1794139) (lf 3244301)) (node (lf 6241361947) (lf 95509714830349899919622172) (lf 6376054815) (lf 3227973)) (node (lf 55528894275619) (lf 1459221259950268482) (lf 62129454243881) (lf 3187075)) (node (lf 4094009381) (lf 14966972619) (lf 132507192090831) (lf 131953878499386))) (node (node (lf 810733705035423890) (lf 4362543129) (lf 122060489179290) (lf 3162395)) (node (lf 2214846491) (lf 1564735) (lf 12986944728738600452128) (lf 3473749)) (node (lf 1026919682631049378) (lf 127008023109831) (lf 130307900137643) (lf 92369177608216)) (node (lf 3154468903) (lf 6107619411) (lf 8892402629997261095088) (lf 1867876)))) (node (node (node (node (lf 17717067785) (lf 123159932829786) (lf 17717067785) (lf 17717067785)) (lf 35737416605737) (lf 1761367) (lf 25636487230)) (node (lf 18143619768341) (lf 11584825526706189451290) (lf 123709890977949) (lf 3326251)) (node (lf 8191210140627843104918) (lf 35738356260913) (lf 1876069) (lf 3375461)) (node (lf 8560118009301034123428) (lf 6241755211) (lf 110016382146554406048989228) (lf 119858042454056))) (node (node (node (lf 13825851550) (lf 131956831289446) (lf 13825851550) (lf 13825851550)) (lf 483379) (lf 53332287332377) (lf 3227907)) (node (lf 102814874558611) (lf 33539064504349) (lf 53332690034775) (lf 3506491)) (node (lf 3422871587) (lf 13356277955) (lf 57731273252903) (lf 3408241)) (node (lf 102816082649251) (lf 8707854109071898132676) (lf 62129856929895) (lf 128654940913716))) (node (node (lf 46732801187861) (lf 846777897163456660) (lf 51133398278219) (lf 3162383)) (node (lf 4093878293) (lf 103916399665325) (lf 123710025162911) (lf 3227975)) (node (lf 55528894341157) (lf 116561924366530) (lf 15638257833) (lf 3416479)) (node (lf 12684992683) (lf 1712209) (lf 1080995317913796814) (lf 117660629778496))) (node (node (lf 1237015) (lf 31339638497305) (lf 53332555816989) (lf 3178785)) (node (lf 2080595991) (lf 4362592287) (lf 15101321433) (lf 3424599)) (node (lf 6912548903) (lf 1663051) (lf 1941613) (lf 1245208)) (node (lf 7449600047) (lf 6107586579) (lf 1908921) (lf 2064508)))) (node (node (node (node (lf 147339658756124) (lf 131956025983066) (lf 147339658756124) (lf 147339658756124)) (lf 11215908654132681343016) (lf 12617996333166656798742) (lf 210014103650366)) (node (lf 119307280490633) (lf 105015911211163) (lf 139103053766861) (lf 3424565)) (node (lf 53330676293661) (lf 11806208975238511067168) (lf 1603340847750348836) (lf 3539301)) (node (lf 8560118009301034107016) (lf 7315529805) (lf 139104127639757) (lf 128654135607336))) (node (node (node (lf 3422724115) (lf 138554572243056) (lf 3422724115) (lf 3422724115)) (lf 33538661834773) (lf 119311441764505) (lf 3449251)) (node (lf 120409073901723) (lf 35738221977645) (lf 6510338135) (lf 3309885)) (node (lf 11476967587) (lf 1630403) (lf 13208364209916567142438) (lf 3359091)) (node (lf 1053937981860438178) (lf 6376005711) (lf 62129856897071) (lf 1523770))) (node (node (lf 117108257235091) (lf 1396146674166186006) (lf 12765570287955625000986) (lf 3293455)) (node (lf 12684861595) (lf 139100906021021) (lf 1008928926708973726) (lf 3244363)) (node (lf 99517413499043) (lf 125358554316997) (lf 1080992019110461608) (lf 3539325)) (node (lf 12684992677) (lf 1513271052884099148) (lf 1974385) (lf 126456722931776))) (node (node (lf 5838659603) (lf 12953526453) (lf 68725718605853) (lf 3227941)) (node (lf 6375596055) (lf 4228341807) (lf 15101304993) (lf 3359067)) (node (lf 96218610196643) (lf 58829979607107) (lf 68726792478821) (lf 123155503644696)) (node (lf 16040468655) (lf 12544200349672429731908) (lf 2072701) (lf 125358553464916)))) (node (node (node (node (lf 13691617436) (lf 128657893703776) (lf 13691617436) (lf 13691617436)) (lf 106114751766697) (lf 122060287959238) (lf 1974497)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 139103053717709) (lf 3408183)) (node (lf 123705863954585) (lf 12953575601) (lf 15906676933) (lf 3457383)) (node (lf 58827831861283) (lf 13758980293) (lf 139104396091565) (lf 105565196386356))) (node (node (lf 10403094675) (lf 11363464594523139899412) (lf 123709622493337) (lf 3383707)) (node (lf 981886983818403986) (lf 68723839311901) (lf 6376087639) (lf 3440961)) (node (lf 1400995) (lf 55530505150531) (lf 1071984270166769830) (lf 3506547)) (node (lf 7315234859) (lf 7449731143) (lf 7449960527) (lf 123157785346106))) (node (node (lf 99516339658901) (lf 4362543157) (lf 122060556427466) (lf 3277077)) (node (lf 12684861589) (lf 139100905971869) (lf 1843297) (lf 3342673)) (node (lf 125906229469349) (lf 56630687948871) (lf 1630363545496281130) (lf 3441023)) (node (lf 3288719403) (lf 5839167571) (lf 13577312605488510795824) (lf 1736788))) (node (node (lf 118207768879251) (lf 12953526441) (lf 68725987057741) (lf 3211559)) (node (lf 12819112095) (lf 4228341791) (lf 1876163) (lf 3277149)) (node (lf 1384489) (lf 120410282221763) (lf 68726792478765) (lf 131951596797976)) (node (lf 12819226791) (lf 121510599237781) (lf 208915598639164) (lf 138552693194836))))) (node (node (node (node (node (lf 1597587) (lf 128657222615126) (lf 1597587) (lf 1597587)) (lf 35737416622121) (lf 118761551593620) (lf 139104060407996)) (node (lf 117658348617879) (lf 33539064487979) (lf 123709890978005) (lf 3244331)) (node (lf 12819095703) (lf 105565935485086) (lf 1925315) (lf 3440993)) (node (lf 128104447385737) (lf 1053955576194228418) (lf 68727060930605) (lf 1376296))) (node (node (node (lf 1433759) (lf 131956697071716) (lf 1433759) (lf 1433759)) (lf 3959857203) (lf 53332287348821) (lf 3187075)) (node (lf 10404224882845128286226) (lf 35738222026781) (lf 9298167940976811278492) (lf 3359035)) (node (lf 2617548835) (lf 5033730115) (lf 1062977070777794724) (lf 3309933)) (node (lf 129204361732267) (lf 14832738501) (lf 8855504637150434525356) (lf 123157382692916))) (node (node (lf 46732801122323) (lf 103366442524820) (lf 52233044189267) (lf 3260685)) (node (lf 2214830101) (lf 106115557187765) (lf 123710025195735) (lf 3342661)) (node (lf 29140078370853) (lf 117111747289283) (lf 62129454227497) (lf 3219847)) (node (lf 7315365933) (lf 14966972615) (lf 132507192090799) (lf 138550948364346))) (node (node (lf 954848893111279762) (lf 3825541145) (lf 1810525) (lf 3195163)) (node (lf 2214846487) (lf 4362592315) (lf 12986944728738332016672) (lf 3490133)) (node (lf 1368103) (lf 117661570228418) (lf 16040943787) (lf 98966247473176)) (node (lf 7449468971) (lf 5839151171) (lf 679987) (lf 1884262)))) (node (node (node (node (lf 1245321) (lf 125358956118106) (lf 1245321) (lf 1245321)) (lf 62125695672361) (lf 47834326425623) (lf 25636356158)) (node (lf 84628054252200188107210772) (lf 11584834533905444192282) (lf 121510733455565) (lf 3211569)) (node (lf 1318945) (lf 11806208975238779568176) (lf 1603340847951945796) (lf 3391845)) (node (lf 8560081976655523119240) (lf 7315497035) (lf 132507057873101) (lf 123156577386536))) (node (node (node (lf 1204243) (lf 138553901154406) (lf 1204243) (lf 1204243)) (lf 417827) (lf 1549287205854937112) (lf 3326211)) (node (lf 120409073885339) (lf 68723570860085) (lf 6510338139) (lf 3522875)) (node (lf 3422904355) (lf 13624713411) (lf 1612349146718330950) (lf 3441009)) (node (lf 129205167055019) (lf 1695823) (lf 7584211051) (lf 131953475846196))) (node (node (lf 10182836931263069331474) (lf 3422871575) (lf 51133398278171) (lf 3211535)) (node (lf 6241361941) (lf 103916399665309) (lf 122610245099727) (lf 3342663)) (node (lf 10773132750418941878306) (lf 125358017388738) (lf 16175145189) (lf 3441021)) (node (lf 15906218155) (lf 62128917192783) (lf 1080995317913796782) (lf 119859653066816))) (node (node (lf 1677910035) (lf 35737953443865) (lf 68725718605909) (lf 3277089)) (node (lf 4228112411) (lf 532543) (lf 15101321425) (lf 3473751)) (node (lf 6912532515) (lf 58829040083011) (lf 62129722712165) (lf 116558433779736)) (node (lf 11879702699) (lf 1744981) (lf 1777849) (lf 117661971955796)))) (node (node (node (node (lf 1417373) (lf 138553095848026) (lf 1417373) (lf 1417373)) (lf 106114751783085) (lf 122610110881991) (lf 2072817)) (node (lf 6789122479188201341064) (lf 104466222637226) (lf 139103053766813) (lf 3473717)) (node (lf 53330676293657) (lf 11806208974138999439392) (lf 15906709733) (lf 3359079)) (node (lf 1400875) (lf 6241755205) (lf 139104127639725) (lf 131952670539816))) (node (node (lf 1812127763) (lf 11363464596172608782372) (lf 15101272279) (lf 3482023)) (node (lf 120409073868947) (lf 35738221977629) (lf 53332690001951) (lf 3350935)) (node (lf 1351843) (lf 1663171) (lf 1612349146650951718) (lf 3391859)) (node (lf 1417261) (lf 7449747535) (lf 7584211023) (lf 116560715481146))) (node (node (lf 99516339626131) (lf 1396149973103722518) (lf 122610379350219) (lf 3326223)) (node (lf 14832345243) (lf 106115557138605) (lf 1008928926708908190) (lf 3342667)) (node (lf 125906229436579) (lf 1630279) (lf 1925227) (lf 3359103)) (node (lf 15906218149) (lf 132505178595533) (lf 62129454063665) (lf 128655746220096))) (node (node (lf 5838725143) (lf 101716973658265) (lf 53332555767885) (lf 3309861)) (node (lf 6375858207) (lf 4228341791) (lf 8302034753247350751392) (lf 3391835)) (node (lf 127004935774371) (lf 12175256455500821782594) (lf 59930565189709) (lf 125354526933016)) (node (lf 11745452199) (lf 12544200349672429731860) (lf 68726792364093) (lf 126458065109076)))) (node (node (node (node (lf 385055) (lf 131956428636256) (lf 385055) (lf 385055)) (lf 132503030833321) (lf 122060287959190) (lf 1974465)) (node (lf 7969822190145161576584) (lf 104466155389082) (lf 139103053717661) (lf 3424567)) (node (lf 123708011454617) (lf 12953559201) (lf 15906676901) (lf 3359083)) (node (lf 10994520702001000833058) (lf 14832738507) (lf 139104127590605) (lf 1474612))) (node (node (lf 10403111059) (lf 11363464596172608667668) (lf 14564368537) (lf 3211529)) (node (lf 2214830107) (lf 68723570810925) (lf 6376087631) (lf 3522881)) (node (lf 1351717) (lf 55531042021443) (lf 1908841) (lf 3539315)) (node (lf 3288703013) (lf 7449862223) (lf 7449960495) (lf 125356808634426))) (node (node (lf 117108525703317) (lf 3825639465) (lf 122060556427418) (lf 3211543)) (node (lf 14832345237) (lf 7084401006900703232156) (lf 53332690051153) (lf 3375445)) (node (lf 125906229502117) (lf 1468220762757849154) (lf 1630363545428901930) (lf 3473791)) (node (lf 3288719399) (lf 6107603027) (lf 13577312604388730732592) (lf 1753174))) (node (node (lf 118208171548823) (lf 12953526425) (lf 68725987057693) (lf 3309863)) (node (lf 14966595743) (lf 516143) (lf 1876131) (lf 3342685)) (node (lf 26940786663461) (lf 129207314784459) (lf 68727060930661) (lf 138548666662936)) (node (lf 16040452263) (lf 119311307415701) (lf 1711436585126035516) (lf 119861129461846))))))
set_option maxRecDepth 524288 in
private def p1825355 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c34a464f897a1fc2321c74d0e4115f64ed85bd004a193c3a3864313b215f42bd801493c3041414c458f8b1e164400e49df83560a5a326c64d004927760e781b493b711fc16085fc93b317ec2fc82c1057e11f400a49d783da07ac12849d5860212ec307404980920b0411c4649802a1c0432449d38ae217ea4e8c46b0fe1273e1028194939b1d2c37549cb92362726471895c924f0b2c49346298c52000a362c7410d89271e0218238938b179c37449c38ade1fe24e0c03d01a601a24dfc13502c926f63ab85da937711ac2fc49b980e61dba4dbc167031926d644586e89367238c2fd49b183960a5a4d7c16f0a6126b62dd860a9357057432b49a9840a059c0c9494d801e065238bc94d0e2d269e1f287f08b4b176c2fd874b0e59168e2d1801b0b491b263a286c8934b16c429849a38a8e24824d0c22d05f20a2a4cfc019002e169a4cec1070216220a4cdc74f0e0e11fc2fe80c909c5266618084c50c1d265e24f849d0039265600c801b05bd264e213891e9323092412280dd00cd263e3e182a90fad2636131822d13170b9c12847378e6e17a2491c2790f3d218e43189230dd119363a2864c93130cbc1c348d98a5e236428749878bd2248c2084985886610124c1c227046d260604f80a1007602224bfc22510d125f62ba85f88bbf084c2ef497b8a82143a371c7430dc51c463a187108cc71d0c331497785de25da4bcc56908c925de112896704ba25ca4bac57f118e25442fc49738e9e25c634f825292df016c12346a58d821a9248bc007007e245a4b6c569053d1bbe208852f0e3a1bba4b5c541118e24a430749699252182a4b3c2b90bf91cc6399873092cb0ba430649638ade14424b0c07304ca1ba417786a304a5257e129887704a1194632880249183230427147098e161c224aec5710bf1256e35d831092b3001c05b891692a7045c374895309c5255e15085fc92ab0abc2fe495391b61c0a4a8c8850e91253e3aa8699046d1d5e3ab894d8eb21caa4a5c0610141252647185fc928f238c30549458e961c124a1c5ad0a5d225e03688969283089411b493d808624f249fc05b049524f619c84069277159c14f493982fe176a49bc42d126b045c2714933809608ea498c16d0a6122860b685e90a62228439b492f85de237c496c25112571d7434fc7430d3d24a63ae871b8e861c6a351c6f10e161a8a493c06b0081249600280070a15248e375874d0e6d219643289188dd301cc209463d8dbe01cc31e86e90825247648e82389243084c2ed491f87ba0fd248ec8db0d21246e2d7860a92330f741fb4917870e119244fc2e9113d24563b186bf862218ee31d86be922716ec2974911896a182a41dc83b0e21243e2dd8530921b0f9c312490b85ce094a484c5750bf5218e11685e88c531d1c314462b8c560cfc431485790ae0092483c22504a52416024823892070a8c18846418c820052480c3dd0c4f012c1fb46258c4e189247fc37506e2213247ec2e90c211b463a286d086a70cbc1ce835291f717f43a4863d0eae211247cc3a7069923de3f184370fbd23d63f587870a8e1f92479c8030a822012478c7e70a861e1a42fc49710bd047e08f809e90fb172c43e48ef83ae0072476c4f1013d23ae17c88c491d3075400e48e785de1832472c5f911c722443a448e1896a237e177860e91bb222c20846ed8e861bb2432c8650821236e3ac86e891b3221438648d780b6235605b8040876f0ed41db4657858e0912318c0250c62195a469c2af05151b86370874d0e0923461968368919f170430548cd816e0a7a340c63b0d011676448870c8b37166c2ce48cb90761a52464c83b0dc5231e2d8852e918b12d430748c38c16230644887028dcf07f401646398dce17f431c875290c321843ab46b18d261aea1dbc3b70c150b1635882c48d271d3434948bf898e107a45ec8910c191c3e3a6870e8b3b167400e48bb8b7614da34dc69b0eb21ae2332c7450cc922e60858306916f183c1df860c916b0094054864f0ccf1d1c33348b388220ef430548b185a20a62457c34b003922b615485fc9157133c1c084649153168400e48a78cce1d1c32f474b8e9a1d2a319c6330e9617f2452c4330be5228e4248690914318cc38c489f895e183a44ec4ab083d226e243845e8d3318ec34c48998c721b9a44bc357084122563a686e0912709e42f948918eb21d5a447c46b0bf9223614486a78c7a1a9a445c6ed0e861d72366c7410d99222633586898e521a22443c227055e08da442c7590e2d0b5e16b801c910710cc20f4635844a1d5c3ae863d0c6a1a4435c869f04720c440468252910307740cf487f8ade157243ec5c9005921ee2ba855a8e3f1d6438f4879840200b243bc07700ea21ca43ac6a10e3b1ccc38e487382de05c441fc83f000521c602183f690df0a64436c10b08bd21ae05b845e8e270f1401646378c6e1c4a434c07304a5219e0b6825090cb218437448638c52000a430c63d0dbd212e001814d1095217e24a801c90bb0b542cb485b85aa0b4c00e485986fe007242bc64f10ab0054315864290a716b429846258c4a000a428c507109f1424005484d8006212e00a86250e8a1902424c7590d35165e2cb85950039211e1638298908b0be430648438afe210615c85fa907f009431487470c9d20f63278024907718d43a7483980c2101a41bc0d30039) (q (ReplayFast.packedGroup 6 0xc424e8c47913a12aae4aa8aa988d61f82553c46b095e2554551c8e30c1d223608c866d8c9a19b2076c0ed006e02a229ac16d0a69033e11382af12aa17ec1cd888d0dfa0314067828b04721a5435546fd890a18bc37e465b884a2a64322862f0cb619ac5514aa594ae089c15789550bf6119c23e888d0e7e183c3ae875b0ec21a543548709130608e414582890282010c202842510aa192454886db0d16007c01080e5034215c4552473f8e7e295e11382af14ad2a961ea84e695472a5402880a9047a03b40a0841508260cac3164a5793b61d3c3a486950d4e295a550c445044e0abc550860f0eba1d6c34a869f0e961aa41298955051603b423e8a909543111411384b50e7e2a7c3f7874b0ede10e444e404993b6232c0244a9f897212ec11382af0e7e1d3c3a486950d4e224411c828b0512183402288b48e7f12e425d8227055e25542fd847d111a2154324883d0e4e1cfc306875d0eb61a543548a9105151cfe11382af0b7e079c2dc82890b1a1aac34a873e911b089c4464a15942a014254ec7530e12138a54dc43f0ed9051e0a3823c8af7010c4c2436f85f60bf411382af09721824328883d0c5a2154333836f0af6156a54cc433087e1dc254bc98314ca05044264a9587d200dc2094a938692100a548c22714ca08e431780330cd602a2547c0e909c52a361138a8b8caa1d3a544c227055e2a1c45b875d0eb61a543a586a914b629944aa828b09022a143328640950f089c15786470c9a19ac54389550bf612042418641111b29940de888d0d212a1e113874f0e921a543538a8505150136026823c950b089c52d8239008e02a2541c3e3008e0fda540c71d0c9522ce26188b291bb130c46e88ce94d312e45344a7f8f5e16c43d54a7d8f5a16bc3d74a7b896a297a53cc5bb103929de40f85af1039292e525862714eb0f841f186288677193441e86510c5a1904525833a913b1a743ad82530c1e01b444e46b185461ac2539c6530e1a1442538c365005929be051845e83d7078c0f5818486770f8419d83f493af198401b828a8cc3094c4eb866100f129a61db84e0868b005436383448b37166c2cb8a6894db16c43ea4889815222240d04a6b850a27ca534c7d70b5e1f62533c2e90f9129961558147130508262ed85d9041227f2531c6690c5a29861f086548d63012c4f386b10471297e1ee841294bb0a8c088831094b7089c1568a59809a08e252bc23901820a2a333c6670d0a0684146803301512956342883c8b0316041e885d8944b1d8c31d875b0d521d7434a822705d20a8c51248b583ce22d2511c0331445294e1e2898894a30a2c527c6af0ec5293640d85b1103d292e23d847710a90fce11d83f30a2529262d88844948f0f841f18624948b0f7c3ee4627885a189a521c4ab00da220a520c3eb0dee0fb43164a3f861e260c0bf8a06927b1c3c3498513127a08ea1f5c3eb0ded28f615182389477084c1874a3982da243a51bc3790da31b443204a3587ba2832519c70909c128c63f184270fb928be445860a945b23144f38a2b8c761d8a514c21304d20c3a513c5490fcd289611c828b13ce0c4405f803301ca288e05480510cb619a2510c2f904a5287e2dd86f7143b1d6c3054a1b85fa0bec42b4a198eba285e1168654942b196c3224a1380a2189432c470184261c02508c2270ded19863308650941f27c4506c6f70eb519be317866e8007000c3674a0b88ee0d041fa473585461cd2504ca09101a12f44004a09895e12d43ff4a07845a09420d3c1a70ad52816203832d0841280e00583350841280617382a9061d27fe3c285470fb127f61e883cf10ad0486039841481ff03fc09049fb8212021a1edc3c107b527ce4f889f293f316b42ad49f7820a02e24fac5750a1d27ce46f87b2918f231c4188575104d27c617c860e89ab009c26c44d389aa00a426949ef826e09124f6c26304ca1d92463c5710afe20923ddc81908d6203a3a3c7ff08d6200235bc6b70e8e17e23acc74d094e100a3a6c40701be100a3a3c5fb055e1e9c23587a48e77001439d474592aa17e42bf87a88e870abc2bf873f119617ea3a0c0190171103e20782548e7f052c443473d8a821e4a39dc05b0e73092412381d502c11cde1c1837f08ae0d3c20146b78d6e17e239ac22704d21ca60a582368e170b9c131830e8e0308b4173826302da094434d830e8d6f1ef423587ba8293052428841ef8a82231a0e4c1ef0391005635b801480071adc001468d8d6e1a3233cc6b70cf1009638080248c8f1ca4323462f8e5218ba316c7410c5919d63a086748cc31d04330465b8e82196a369c7470da51a163a386848d071d14341467b8e8a19ea32ac7430ca91bde3a687368deb1d3437b46a98e9a1aa2329c7590ca51b063ac86f482631b0409846af8d821aba37dc70b0df51bc638586f08bd31cfc2f446718e7a17a232ac7390bd1194e39a85e88c971cec2f441318ce204c2012c6550049191e3298024802b192c00a46458c8a0052317c6470029000e31780028c5b18b400149758a8225d231ac2610c6926fe2a089a49357072c4df465784ea195a440c271135506e60dc888093130e744c449eb8aa217ca4f4c15302b206d20e4c1c90445279e08b826b0621279607084a90eaf006c17147338eae1832392c7330e49278e0ad819493b3224448d45658aca118a390c2370d2b) (ReplayFast.packedGroup 6 0xa22342c2a3147519b639a880e8cd7152c2f9466784de2ac232dc6090c8e190423e85850bf1191e23f82b30bf91826158859b8b0e17ea2c1c9bf0afe24e4288442f80261e7a1b7c26f022e0c5217ec16d140d0ab62c185da84db0cbc1ce834e841f2aec20441e785d22ab203cc03100f1060e2488404828f19b408d40ed8d2a08e2009c0130fc5030645b860d028203c40f3804d907a16bc48240478e961a72009c787008e0abc113801305f22a9c060861f01da11e44aa87490d4e2244145860f116e1834078804c81db2a9c3e587f104d203b2060caa7055e030425d84b9028e11e44aa874911221834026c2270e921a9c14481e705161d3c34a8647107a19ac54683e314ea02a40a0804c828f2a9c3f8825f01db295c55040c1855e183c3ad874b12aa17ec23c87fb0ae215fc3fc84fb0fe901264658238808b22342714013808e0abc2fa822707de004c3118045095e12ec17c804904be295c552874f0e921a54353823914460a2a024c22704da01242578a9e808b0fbc1578227008a299c553860f0eba1d6c51286950e961dac4aa843f08ce2a94202825b008608f40a585f30a9e1f4a022c26d14ce2a9c307875b0e962a92009c047002612d425d84af055e089c02282f904be1cfc52b874f0e921a5434f86a70472094c145803300f2229c07640bf841e161c2ed4045897612bc30f82af044e09b402487eb017e1cfc3a787490d2a1a9c11c888714ca0a2c1448045028202a43358689112218342dc85af034102fe136822700920abc05f89550e9e1d443a486950e4a1a9c11c888714ca01140a084af06dd02fe304822704da012425c847d09be2acc50d82ad041e161c34b87310bb9004e02380bf00261d6c3a58aaa8027051c30585b70c1e0bec17e891b008e02fc060830b07de0abc11381830e9e1d243a986950d4e1c2455487e10c8e2acc3798685085e004c446442f89c610bc155c3e50ca9060e142895513b61adc23e85871435051e30f87ea8183187c157822704da01243f5814701821d743ad86950e9608e44aa8043008a119c23e89850e8e2a5c1f38654818309b43a1860f0c16246c2db85b10cce0bec17e822704da0124060869514ca27f4155846b12aa2514270418188d625520a3c2af044e17bc4f8875d0eb61a543a5823912aa010c2338404817f187c02382af088a296c4f8875d0eb61a54376871b0e961aa44aa89db0bf6119c23e80bf028e0abc2fd857f0b0e255423e846713b611141f7822705f22a94145865b080a010c11e8183030226942cd414784b60be455240bf844e1df421f827f080a010c0a38239047a19240c1818102961c9c413858d121e17cc2a4882c8027004c11380c7017e08f414681410341296e222861f008e0abc113826d009227c43ae875b0d2a1d2c3548887047229944aa8aa50bf60504021804508ce11f417e82fb130a2a44320828d0d06068437b857110120f9c54b46b188661ab62a485f28ccf10942cdc5f3144e1f92155c26d110e050453282af044e08e417d82fd00922acc4fe82ad0cce11f451986ac81830bec17e822704da0124157874f12aa17ec326847d0b0e1902028c26b0d61011e3c380510fda089c30d8617008e0aac3e482e9054609a4109830f0d7a1aec35c86950d52224411c898314ca0a2c307860d116e03040a080f1095e16e42d7866710790aae11387fb102a2b3c1ef8a0c808f111415580470eba1d6c3b186a90c76166c32c87c88b371a5411387fb0fb20ba4151826914ba08e44c1828b006605045318a84808f1114113804714d612ec3e482e9054609a4109860d061e16e42d786bd0d761a543548a650472260c1458289006603040a08888808f111411387fb0fb21df417482a304d2183c462860d116e202421c889d0d261aa452d8046855709b41558ac904da299c30685b10b361a543e486b10e6a1fdc514c4f90fe9166e35e8ab885571fec3ec82e90d61014615580510fd90ab613682ad14ca2152028c3ef0c36185c2cd8ad10eba1d6c3b186950c760144563865985d20fae1518a2880a31aa411388150fb20ba41518269062208e44c1828b022a00cc0a080510cb20fac3124ad18c2e186c1138acf158e0ba415182690426183c18784ab14121af4441869f00da094a567c815113e1f62565c2e90c1d166e30d859b15931d8c31d8ab9958a1f222cdc26d0c2e186c56482270c1e183445b84af09761f3c40a82a3158a2ae42dc86bd0c8e1a5433582ad0472011405442ab8fda2b2c22283ef0c360aac3068a250f910aae248861b088a0fbc113828505562b3c3ae8a250d2a1dac21f825f080a010c02f82390b360a843034acf8922183c46284ab1532117422f840508060cbc55d805f00aa02e4014800b0a122622155c61b05561f22566cabb13090aae248844507de289455c860f014612ac22f4147844e0aac0a34acb8fda2b261748ac78c361f2255ecabd08b9029623680a48233138c27080e702320f443374ac585d22b0e15189e6944b09a451240a5814a1152560c10500812afe55d8462957b04142314abb81a600f40324ab9844e0a8c4f3828b156f1aa435d48b582da20b2023c22704720a2c144804701e222d255ac39b10a9241634281a0855b089c15689048d63089c35841bd856217ec0de828895670bf417d883c944308b45104ab185d22abe1548aad822e))) (q (ReplayFast.packedGroup 6 0x138a53dc42714f52cf61778543162305b458885308e6716bc39989a29677081c3264b3988d6239459bc4af11bd2cd6199836896671bb43ae88e096630ae4597c2250471082e15e84830bf902461058090965b161c10885da94af099402582b9044a295c59348b391b622444594b2b855217ea1dfc2bb061d0ed61da83bf0bb12ca609f8510964f0bbc4344b2587061172591c8910c1d2c8619a8368963f02dc14e4b1d8aea1442379c6f307a92c3e2bf8b0f0a1d2c6e26b841e9633237c58bc11711812c5605b846296271d2c4ae4b1192521832587c6370ea217e2586c331069d2b9e1988ae6961708b45404b098dee1a744344b0787ca28345674b0580c21012581c2d1052d2c062b7855a881f179c2074afd8492091406e8afc95ff0914167c2cd059e007257ec1d900392bee2a68892920310a44804af989a202cc22f4af78866100a57ac3ab01c20072579c4fd09fe002a0f1c60d116e03a40f1883c93171f6c4c587c695e32ab4117862c95df016c03180ba92e725cc22f4aed844a261a575c22504ba09421e8c3d108ee07aa525c11508f6138a31fc0dd00c90bf617e825104a605b4039877885fb201417e87b8847f063c2f8818a8123084442b400d8096045c56d823f0122292c31f800c95d3038406b829a95cf0ea41a74ae5897a182a571c3a1070d2b861ce838483a307441114adf81aa02e256ec57f0a21213606b80ba898b091c125827902c1085626282f30c2507ae25a84e082930d0419f8214828714440a4814282d705ac0f585308287050c4264adb828a08a411d423f856a053411f4ad989a2107a467c4c3119d2b561f28ad495af08141874ad5897a104a047c117011d2b4e23c8a750bce189a568c2f310ad2b3e25e860e81d70f94256841281d303a4075860e959307cc1114ab9861e17ec559c74b0d7507a60f48ab2825b04b409382369567077c1874aad84620f8c37b4aab85a2092a554c4290dd12a9e23785fc837f0f7c23783f683470ad411b81bf061d04c609882b503452a9623c8954954308041834a9f85720bbc112825d0eba1d8c54bc6950d3e18ec11b825102fe2a3a548c46f097a2a8c4b34a8f85720c3a546c22504ba0bb403b825294b30adc52c490384ba0b9c4814a898b5e1832543c0fb01112a162a685f294eb0ae4025847904721a54532c74f12cd18f61ef8429120212f431e4a63809217ea52ec5bd0c99166e180825301ea183a15fc2bf0b35296e180807104a5295e451823894a30c9c1bb4a41896e2a3a359c62f0d660b0a51fc5ad114128ee18a80c9061d0e4e1c88393123d289651283110196031c48c4a2581a2033448c4a2385de094250dca470ce6053a503c07f02451c2e109870a923b0f74214804b123a1ba24b0c42912c125d6050809d01f6048a370c6e109c525ce1e284628bff162c15d85fe886310c4202484b84f61d0e03082468e6f0d6c1ae883e85bb0b6c16e801c839b0a640e6829e8d9f0794095819e8d5f0a6414e81f913b9160e0a585828d1f0bbc1128973108118c64d1870f0e59044e15e8113062d160e388851089bf232c2438abb08be1cdc231434387160d0a1ddc7430a1d0ede1148654842b051442541e184521bda07bc57f0a8216c410a860d0c1603dc0f083bb0a5e23644ba87190e360e5c387874b0e5e14442fd85d901a2071432083b70c990eee2d882150c1a078430585410afe0eec397872d0e221d2c288850f0bf217ec1cb80d1038a1aba1ddc5b1042a182c1dd860d03c203dc2a0857f0bb2193431886d90d9e160c28786370ea217e41c984df07a5160e1dd832507220d7c25a83d2842b16c42a0857f0eba1d6c3af87110e361d2c39885110a1e26fc2c185f90bf6176c0e28127072e077c06888550c921a3c33b82151082053a357c8550d5d07862d885410afe07a40f089bf0e2e176a4b8c101010522f628188af8a0a002a357c3bb01ee20f2355c405080e038445741bb88420f1c46841a1897a200a0a0c3df08a903c601d80648047008c3c340c1825206ec0d04023818210bc51187eb05f2008a067c8bd0e91008e12f8022809b031437e4023819e0abc1138023009a033c0a0869101e105064aa846f140d03c6067895509061204157846f044e286c07880f5051625c435540238042008c25f8a88819f0abc11384dd144a033c026c74f0e921a543538891110e2994144828b05f618340a080f10099033e35780ce944b12fc45b88e3019d288e157822709ba0be4307875d0eb61d2c35489550bf606f4145825f018a0e6c3228695055e089c4438239028200cc3168a4114c21bf2357c4c1097e0abc11389550c12112c239847505162154357883d0ec60bea50dc2af044e2a245488a5105f5281e15782270d4e224414582fb116e03c454349a58afe17624b1c7490d82114a4a2c6af0ea90306060878692732264338469787ba1e22060c227085e1a5c3108619106a1f6c17482a304d20302482c32d069d232e2438404914f151c45346979152232c3e482690d2d232e3ec82e9054609a4307875d0ec61a5434f863b147d22a6310842e914f052c4b147478c16246c2d8882a8d0b167448d40c181821a123a1c6370c950bee17d85b90c191cfe2cf88a88de7005436e46b78ade143a34bc2e90d0a28ac307468986fe0f62060c6bd0d761ae434a86a9112229944c1828b0182) (q (ReplayFast.packedGroup 6 0x1d041a98462980b00f460246b7905220cc35b883497f7231c2fd474186a20d54003874097d7006400d82e08b3b13fc2848c1517d62e6c0168bcd0526181c4c4845d09560a1418182e50672141460d853f17f6154c60f8829106620d4307856f0b39307e463860f0eba1d6c388874b0a1e17ec60ec7d305721ea25fdcbfb01e5306e2f689ee982b2fac5cd802d09fe305260cc2130fa5305e51586669823231c6088828982b14240138009000a2f3405c8c1380320d3a608c8330ade20d2607c7911046209459a8c0d925228e2605c60f0c1a2f8c2d88be49813042c0818460980f10bc3df87c101ee1f12602c0d30171234e11388d2980717ac2024c0190361f043ea87ab15861de25ffc7c50fb21ebc40f80510ef92ff63fd83dd10112fae5f5802b00520c225fcc42f0f692fde3dc83dd0f6d2f665ec87f497d713fc5f5800905ca0ce429f834f073a11742558bf7027e2fe438885130fc92fde22e84ab0a1225cc149860717ed2fee5fa8bf98eba183a5fac71117ea1f925fbc55305ca14fc2f682450c1e1d7438887e50fda2fd628989f50f5a052c3ca427384e61d0a5f9c8250b76208a5f5c4ff0a0a25cc149860706722fac255850917dd2fc60b6896897df14fc3a387ec977b09e45de4747918e1fac3a3875d0e22143c3f24bed84f209125f5c00908ba0dec1a740f3905220bc3cc87b1044a03ca5f4c80b096a20825f3cbe501ee2f6e5ed880297cb206c25a880497c7202425a881e97c31f5440d88050f2620ac3bc8b6114562efa5efc82d12d220c25eec41300e61db22cec59d0a1d2f6e25a881897b311e440c4bd797ae2f643b7842b0fe52f6621384290ee92f5e40087ef085a1dc25ccc2cf17312f56417846f10212f4e05089eb00212f4627c8bcf8842107c1e38b20881f1bac34e840e979b25cc4c4846282ef054c0bb4bcb8ae2156a5e4c081084510d621a8bc500c210141d3899705ba2f1e0ac824c978b01845d54631914e15bc3184945928a0a2a55ac4070e9a019252ec4670805277609e89dc918701443bc46e18dc20fda43cc3c9021621e233ac6750c89169610985a487b322b4145846714dd036600c80d907b213da42cc503001510f621e8ba7080919ee46184e485b316fc52e42d785b20b5a0f1c45f08ba02bc42c41c3857207a41878237034605fc0b9867b02a1032e15c86bd0e9e1d7454783111082259c0e181e301962ad25e1c43308392f0616989de92d316ec4b4890e977f084c1b74bbd82a60912143c75d0eb6190c32a82870ab92eee14e810301750b2e16582c900392ee642d860686e30dc442b4bb784c608bc0b48a22976b02ec00e810305a6171e0d482968b8b17142e3802c9767071c359484d853a0a5c081884c97630a5c14c81ab175f02bc00e4bad8926123c00e4bab886a101a06dc06101b610125d4c1d502c927860eb824a910b0ea41d584088e2b0bbc3ec469985de094a340c0e105c10c360ec81d704990b1623c897c8383007442f837d08b9040606b8100830b00ec041416b82162782079c25f02da150c0a585130e1a1c5444288490d021a64298853304a209540b58185046e08ec1de80f303820c34066864d05892e9e24c849b00392e9657886449747184c5d0c9290a612d262d88b49137d2d9e2478462919f0bbc30942ad84220ab20d9c56b0a1207e40d943938eba1c1c25a891108f2275446785c309c2266c2fe85f9107a0e4c0e3885495830424560410182022d9a5cfc5710f592e6e0858b9a973b11bc2fc4b9b8206117a5ccc0af05392e5e2dd87ac8cf719ec3394b9582da05bc0a74b93857608441874b91820e0102379c479096a109c1ee875d0eb61d8437186ed0e961c2448f8919082217e42fe81eb068203341ae858b0de52e3e17c822d04b12e3603d800a9717251c2fc4b898bf22e1e47188de970b03dc3d74b8392ca238c595417782ee06425c0c081016601025bfc4370839185637b875b0c292df64a3897c96f713240164b7996562dde4718aca96eb16ec59e411f888209fc08f4b73845a1e6a5b8c39f070d12b621384ad09c1242e12e890a96df0f745b6ca8b0bf12dae00b84a896d31f142bf87be96cf00fc05c4b658f3a1d9c3cd8b2784ca2ac256ec5410fd52a063d5881b0faa2b4c3bc49d18a5e150c2a08796930f27443f9846f1019257e102818c8ca32a044a145e9885a045c3708626811f012c135808e85db0374171413184ba089421383dd0a822bb42f4864b0dee1a941ae835b0d321c7437582e705d60bb452f8651004a01d443b862d0d1614c40a285ad026208da352c3dd084e261c2f4835d06b61a944af41ff83fe00b251fc545147d004e119801292ff0994593491d844a24722e7c26112fd17362a08adc894b173401585ce8943128400c84a4804708cc011468f84ba1a3a48ec261123929d61358a74966b16ec3064343864e0d0a573c3c31669147628e8ae692e300fc4b8499388f2264a5b1c2b9128309744a04b61896a246a20ac415111623125afc00500c92d761578a6296b7012c130823896b30bbc31a88de96af09dc1244b55855e17ea5a9c9850076220a207c40f0dd12d4609a8160969f0b443034b4d8e1e143a5a5c22504a92d264948612968f25243064b4588f217e25a1c43f0cd5273625a83dd08f210444e685f89683070c0e3831695a709ac5694b3f88d2) (ReplayFast.packedGroup 6 0xce429f87470a0e2eb4284885303990d5607983a70a320d525efc797105a05b45ef4d0992ce1f22683c7890ff21fd43e586310f41341607983a70a320d540798bad066203cc22c80b9039a300a681c0f3074e153c5864d018eba33fe34f8cfd8f6a1e1c3f3898d0f91160e2c1874e99f706a414f40f3866203ca67cc43f1609178e21d85e299ef29d43b64cf58aa2308a679c4cf09a200b2678c3c90ba133be23c87e2923b1fec404891d0ef933b6214876c99d732f43ee4c678c1616ec1a945e38bc613da632cc650f7d2fd6633860a811f1eb43fc87d7103a023c3bd42178592085a5d7c60f06a6246c38a4217834a085a35bc8df0fa50d4e46f87d681e703cc28c8c6c81e733ac60184ab14a62c5407986170a32002c282853f06721fa462e860b0eba1c443f2850f0ade1faa079cc0306a633ac1508cef0a0a12ac19c853f01e6146462e860b0eba1d6c388874b17f61ada41dc807123a1dea079cceb180620ec1a982a109560a1419c853f0a9e154c2a580f317ea1d3c3ae85fb0c162fcc2e3c5750fd10d4e6758c03017233b41a985c7175d33be5298c3e99db294c61f813d052d33ae6018509187e13ec136496d88b625b2101c175040533a63c985bb0f29339e62e860a975f117422f839d175d339617787d6937b246c2d789bc99c731744a34be1905a32e45f04ce1844a28fa66fc2bf10ad32e617787d4996f32dc3fd4bef8572274a0d8c1b1053d20ee60180b9197220ec1d38401175a26c616789b1061120ee65c8c030a3220ec1ff85f104da092458a8137001520ee65c840500b622bc65c840500b6002c19c8c03169e146405c8c6d095614245f785530a7e04f409b82970cae0a8460787e910761e645f8882e981f1f4c1778c0e84e70b1c1394cdd8fc611e43fc483b93ea20ec4844cdb900a1e2c3e68b75100d33663fb87890f962dd43fc4c038a32300c65c4cd7885e328465187bf0f061e6c3d985af0c612f9e15085fa89ab00ac26a47478fda1fac5f3874699ab31c42024cd3905e20a441a87990fb633462d88b3c999f03dc3df4ccd84da31c2665c0f70fd533264a8895c998f1fb462e8c510eb61d2c6564cc580461e7a661c9310f0133066388bcd131200a46024cbf8fae20ac3808794997b0f743ef4c0384da0d3c1d38c71180532ee3f487410f0d32e628c8350946328c43ef4c8d991a1fda648cc91101532de41a8479103d3236646882e996b092c122827b00cd2dde5bb88ac996722b44718964931b05b44c64cb18bfa31143cd89670f6532be62282f50f3532b62fe85f9131e15c43e288ad0fb132ae5658a6d0c1531a640d87bd18d21f42654c7c3106620743eb87950cce1dea533ca670f69319e3078c670b76326a653c3c706d132962b885da98ef27c463b87c299471f1401187ae99431f0c01187ac993f00fc0054b9f973e1eba64ec7c70f7a11e43db4c9b8f820ba43ea4c999916182a63bc91b0f89314663b896518a21ef210bc21703b5325e25a87b894db29b43ec428d85160a3417383e70f99325640286e90ef1324e51f876485ef1ee4648895485eb0ae43d9428d85160a3417a82f7033a20fa33ac6750f6d324640084790fdd19d615787a0829f19d40a74c1998321e4239bc17100ea1cda647c2e70f95323623c881a991732242d889f10f8932264f887c08ba7009c2e94c878f8a25543d74c858afe2d52641c1590489320607b87d896f7132c5bd4c7f85de1eca63eca4f051131ee2108c798076002a63bc7cd12221f4263ac059001531c622e8c7108c52dce1128b7298e7201c40e8c67118931c60828c0498df0be43e34a8781421cec543809c98db09b41a783a708b931ae3e382e90fb531a62dd896498cf1f0c17487d698cb0b9c3e94c63988217f44be898e98c31f1c41087db0f622b0c3bf4c5f96ca1e9a62ecc5d0b6216bc4154c5d905a16ec4184c5b84ea091a62cc1f903e6076a62bc5710fb1315640384b510391676183810b0b39314e2848c4298a324443dc40b98a3202e2626c48d0039309e6268c270bf1313e3fe83dd1015312662487f8989b2554625c7af12ba1eb2624cb350fed311e06f80e10495301e2178c070f8d311615782a90f39310e020800a98831efc45687d2817302e443cc3a71619167601481031312119205cc51901710c26167824a817302e42ce830904da21e22cec0b9061216745928c1b90d6002a43cc8790ad60a5423140b98a3231041848b9b183602e4003802d0792310a05ccb9b04da118c05c80191619310e1368c43069d3106184826d1881310e00d81b2988308040d381b2987f2c540054c3d869230ee4298bcc861314641844c3992522cd21a9c86b06a611720e1c02d078a2c52096c12d038530b65fe83dd185930de419882f14721e6261ac5fd08f21fe44e987fa9867108c20e843912e130c61ce832f069930be40f881b103a1d043c74c2d8ae2201a615c0510efd30a64948912984f1f0c2b887c4984b089c151828a98471e7c01187b4982b05645f643098612167460a8bcc86a70cbc005430986a62e6c1848c23184a2e6c184802b184d2e5e5cb87aa984b10ec6128404984f13644c28c25980a2f3260bcc171595308e015898908b9308641985bb105d307e13b8246983709b422e4853816e002a3a0c16d10a50d4e3a083530b3a118c60ac0b70662002a3a0c3531812)))) (q (q (ReplayFast.packedGroup 6 0xf2a34bc0f3080517c622f845d15ce30ca2e9c1fd02f516a62d888348a3716c441343318052174a186c7c70ffa20843bf87db0f6231ac02842d793921fb20e2c943038a02e44c780d70d2e13ec16b85f104ea297466342d7838a250c05c830d1286071406b80b9131e123c31182d70a350c362f58402838b31444a180d70a7e0c342d180f3131e1a5c22287e5038a1fb2186c27901ae0cc41368c6d01e611741a385a908020c32198c2790a0e213c69f805b06622eb2585c05b0015263e243843b080516963c385a50f91250e3f68b0b1b12305c2a880d70a7e0ed662e83b50c422dfc1ab8c0d131e15c44a1871d0e361d7c39788451afd263e4c787c2876b317460687dd0f6a1fa46778571045a0ed2606c8310f2e303469e4b0b9b12305c2a8853f16161f7a6c4c4fb182d34862f58d86999f31e439c4c17982e1fb2628c0d70aa9305e06b89c8950f333c3e249c999961f9207cc9c916c1035e3f387ed01ae03e434b861f0aa6153c3da8011085e1bc43c387c90fc6164460b876c8de3018413d843f150d1a5e2198d8681af187406b45e38de219c2170c7c919de16445bb40d798a2035c3da85d50fc61f743ef85910de627c2080c6970f15035e2a785e30aa634846c385f117f214240808ae708ca117406b8b6b05c205841224d879b12107a690c54f0bc6154c5fc82750a120404573846508ba2dac0b08507001600f412441018a12108c61985070202117c63c837f095203841234c518a9e1f9246ccc730b7631422f1c7e70fda14fc2a785e31a421f9422288d9038b16440e248d997860d5c3f485750b76244c46c871906721d2c57b84670bf134863f387ed0a9e1f9429f854f0aa634843c381430fd134863fc87f50f12360c69087191471226e00380828bc7154c29f88bf1b0e03e6243889b0876178c07c84049b0f361c3ef48bf886e22fc6c4c41d15ce04026c3c7e716171e1c3f487dd0f6a0f745858a389b0b16ec3f44d838b761fe26c0c22d0f69040622e810108c92dbe23c8b6e928b08b41548b2b05ce25126bfc7c10f8a1f0c2d687c50f0624843d94d7d8f961e74499876a9af71f644c687969af320ac3eb898d0f2932fe40e81170ef522264cf860681ab075406a801c83bb0b9c43440e5861e0c440ee80e51111263e4c78cbe922f00fc48b8465073e117a6bbcb6b08bd0bde17b87a28a37146c1224d7586ba31061ad8876813f03f4083809e96d331042fc85fd16d215fc15487d89adf20b44118c8d0afe17e2602cbfd1add03e607c8c049ae70e7c2324d718f0205b43d54d6f845a1bda68bc4591a2d35b600383869ad72dac6894cdd99ba20ca6b4cc63193a2f6466e857516561f2c16287d09acf31142fd4979816e25e458f4b918fda34ac5c841df89c6077a6b2c80b19221f3445687b89ac7200440587b9155e1f322dac07d0015077e3e888ad0f79046e38e87310b6a14c40ef85da8233046452f40e781ce046a001c00306bd245648a8b34829314440a4850e943b0f7450e4d6195762f326afc1ab163d2ca62b78ce712d226f43ae8167040a1c44594818a827307dc09c817a943b284450e4d5d85e227f26adc37f10b51596057856509c9325e64b8c689ab30c345d64d5781ee207a6aac7690ed622b43bf4d538ff603dc3fe4d51901203dc40543f3844a052c12f8a3907e61c626a7c1f905310fce387869307e61bda6a6c2d3185306ac14e45918fbe12d43f141c58fd216ec30581c51851076e2c881da9a970b346414b998f8222b43ea4b918f6a22b43e449f59a3e2e4401644e5973200720edc2cd043e06ac0ac81da872f1b6c27241438aea28e438c870f0e962ab44fa839712fa0cfc24181429a9302dc68f88ab053e351e26881af00591b4617886d089cb20f41ea811109c9078e5d681e29a8b0ecc2974d4389c61384074864d0db20f541a083950a1d2d4616e8606963b162c15d85fa95a312e425d883d10aa11fc15e85fc877f0dfc1d6420d841a0efa528c1cb16a11b461058ad0872f0d042c4850e838b182c3ad86430e961d743888b7d163a27d4484887b072e071406883b90da229426a0c14b16393486321874b12fa348443d42878eb60a1c68e4d3f80b6102269ec8450f8934ee265845e9a731c943af45a58552169269bcd2d175a083a69ac2af044e0a2205cc52301710b6616c86409a670abc47d490f8c1e182c38a85b119710ed62d6895d17162db43a787510e920f841f1871b0e62224448783b50c1a0c044394d318f9234be420879e9a5b2eb422f4d2b99de1fb2694c387162933be67787dc9a4f08943cf487582da28e41128875144531564488b2317ca2cd462a4d25969e057c42f48e591ca1832689c0b71a2621aa691c45f08ba02bc1be801c82eb05d40164d2188ce0db422e4d1f816e21ac0e6829908ca2eb462680e1073e12a268ec74b13a531362448c4c9a37057c1844d19891e0c2268bc1cd17592dae00d8b6a9a2b1e3c51c881c9a2711941cf82cf1a230a6414e81f903691526065883281e702e407983a70a922c321aac02d016a119205cc0b906a9343e3c58931100934361678cb49a171fb462b8d058e9222443e488e798ba239a62bc5fd0bf2312c60182b918ad340e0b6878898071eb44b387d68e8f1d2c658433182b2092205cc0b90662300a05ccd0501e60e9c28c89051786121c68184910172) (q (ReplayFast.packedGroup 6 0x258408c86190c3622fc0478d749563149c27e88f8937b0f74402880315ba33d24dcca670c1926363df87c50a8226f2047c4250f6a258462e8bff05f221143ae875b0ec6198c38d86430c7630040f783571866108c232806d06da2c0404748bf96e622fc6cd82f90d020f7437b875b1815258630b8118917f1edc3de87b917ee1ecc3b484b512c11a066c687a285af26e43f74119823222fc16b868102311a6e4568ab315611a062f78d86876b045c48a42d78fda1f9c622811905ae035c34d86810c3e17cc21c800f131a0ed44e7c7eb0a8a1e1a4c6c4ff02ba06540c8821902f51a6e3f680d705ae0464340862309f617cc21c800f0d361ef43e8881d18d21d7434f881b1b4626343c7469b8f6a035c16b81190be610e4007868109f634cc23c869b0faa326c3bc8d9917320aa408b826f0eaa1e4c31d89ce8d37035c16b81190be610e400786810c4613ec6998479001e368c6c78d790d3632a26c7c5bb19661f22699c7b70fee1fcc3e5876f0ff2360c15482e912ca045c48a876304de18ec3c489cf862605744e746818fda046406b86810c3e31142f9840d0fba23dc3a3c7470f69311627d82d68e8f11e43cf8c5d1a651a063f6811901ae1a042f984390be22dcc23387470f3e363c3de474796e63114658874f0eaa1a5431d8c5f1b2a08e4025876c8d031ff43db811901ae17cc21c876f0fe617c46c984670e8e1aea08cc6810c421fb408c87de921b13ec40348bb8a8a1e3a08cc7b50fba0f7408c881b045a2834475411985ae1a0445d87dd121a367c045830b0b6221143ae875b0ec21bb43a5870902321f8a486c7c51b4220b2304c3e9121904663048479084e12d432381189b3f0f745eb8d9f0f821ef43e28769096a16c44da860a9b3f2f5c1ee8d9f10362f9464a8da7911623aa6cfcda10b62367a6d2c3dd0ca936861ee8be3045a287c27d88309b3b24ac3064d918b761bdc3ad860c985b1f0c25a8a1e9177187c340c7ed05ae1a0430e8c2d0f821edc3dc8bf709f622ea656c545126122ee3d982ef0f8a16c4306875b0e96082c321875d0e3632b43e184810ae2274c37b855d057608c411786490c821a2c31286cf06b622ea616c6810c3a368416b86810c3a13ec6ce8d911b4a2ff461685b11705369662e8a1912c9368e0ae827909fe06540c8821b02f536863e587cd14da367e1ee8a19108930ae177825d18553646415882d18ba36426cec7f70ff61fe46c18d918ae22e0a46ccd9504ca1d9a340c7ed0fce1ed416b868109f61f746c8880107ba08b446c4d9188f213ec27e84ff1b3a36442fe800b04f60a8402982468d030b5c3408d9f0fc5236650688d89b3f11e46588749112213ec46c46818d021fca6c8cd9117ae36746b283dd096a218a6cec749112223626c8c7750ed61dc423c8d909b371fcc3f787cb0f42365e3b782e9158a28ac4624c8f8fa207743ba4aaf991e1f2c3b782650fe61fbc3e5876f155e332e34d81dc85af0b5c3f6490b845a097448542d78fca1f9c16b8cca83bb08b413281dc85af187416b4d9584ba09843b5404d837a01341454d938f96323c6ca4d8f8f6629d43b4487b8fea21ec3fc4d57904220646ab881a980f09d413e8c0685af0b5c3f34a1d96de2012170c80b17d2287216bc2e105ad354e6a987f498571954065490b81961a7c4854beb84d6012c076c0ed01952b4e21c85f28d0334ac61542e18d0217c417040d59502091c1248beb01a92a0601e80d300cd1a0630f8a810d021f8a540c0d708ce20bc5cc874f0dc6363c3fb8ad3198e2a0467bc439050217ca569c46715a617cc12d827b1b312b4e3ea84670872366413287788d030b846c387b505c210e430f84670d022b4c3cf46818fda187c5b5868105c217bc17c87dd084a119c3e482a9115a32cc3a787490dc61a9c438828b01463614284846515ce0e0c2118c79098921c62f38871048d0b8630f82e09857364c3db4ad398561edc3e387b30ed232c44648ad29857365c67b87db18d630aa67bc22719ee1f226ccc7c1105e206c3ea8c9b0ef22e645598aae9b2f1ff43b787cb0f4232c45598ac49b2b09945574d938ffa1fbc3e58d91896a2dda5bac8190f1e1f445ba881c9b1f1f044178be516ee1f525d1c6f311c10b863da82e10fd923c647887e481af035c5d184910bd6101422f840301a603cc2cb8cc09b1b1ee43f788010f9a01443b84d8b90061e8c3e6878b0c62201a6c4c7a90ade1eb2690c7a90f02268c3ce4ba381ae186406b8ba31a4233fe30d854f0aa213ec64bcc5d0fd233fc3ae8baf108a325a5d1c0d70c3234845d14c17982e32e43e088c38fee1eac40d88c30fa9305e2d88d8b182e1ef43d387750fa20be46c44d8b8f6e1e843e58c8f0ede36264228d7f854618d25ffc7fb0e2a2ffa6bac7d30f7e1ea43fa88190eee0ba40284d3d8fc6305e3da879f14ce1db402887c897472e8c60b87e70b621e7c3ee87b50fbe164450e4cc7885e1f025d1cba30aa61faa60bc0d70a7e186460b8ba3198e1f9c67ac7b519a316c451888450eba1bb438d87dd0a5e14c42c887df1aea297a663c27901ae17c4636c49510be0b746414c51877e2d4260bc0d7181b185c3f54ba381ae185c2aa49bd8f721efc3c187bd0f861ecc25a82130ade26f2399c56f0e65297640c878f19a21f420e2c16d1745035e3f380d7038a33d460b494386d6) (ReplayFast.packedGroup 6 0x22663da88990c3201c4255861d19561d6c3a587eb0fda1f2415489d309f61fa250cc5511125226650c87f700e220141ee84ab1131286630c8a19100618746a84a198fba0f7403884ab141d284e64087d2941f08b4507490d82ba13fc0f8c195032207c40bd43938c0a320a026c04d07261f9a44cc7c1143232221c9c7b50c361fb4038861f0c3612ac1c98809192235442d88b8b100615c448643938fba0f743f1822d0ce2194c32a88990e920e4a026c7e70f6a013403887dd1426293e2558d01121d25863a0878492af1ce4047c0530015013602687dd14261e7c4ab808f04f201c426a8cff02ba13fc0bd818d03a20912047c0710fba284c255808f121e30143ad495792c201c2351c7770dd21a8c0ee4871912a1d2c37b895710e1285e08b8a9c942701c430b896093631d2c5c8496189561fb44b0822d136127d62a089a30e2e24c217bc4f1130101363da82f70c3201324d8c3dd1361013603882f70956188411384dd088a01344fa87cd10162ddc17482a30902120c565875d0eb61a5432a874b0d520f8c1f083f1037a0a2411e8645025218b24fac3dd044e26c637b875b14d5013611387cb0ffa0a8c5bb82e916f22b2c1cd875b0e961aa402648318b621faa17bc7e700e212ac11989b10c3e20c440485b10c161d6c3a582f70c36202a418c7b50fba186c41887ec937b238c4f849b18f6a01c43ee84ab13621f7a4dbc3f1047126c63e487e3044e0b9c12e86a4931b09744a08239028a284a4b0c5f519222ddc3e6483187ba20c43f1490b85722faa1c9c427072515f62df857c850f15c414340bd800a02f23a0c5450e8123ce2838c52886b09dc21a400d84d60032146c5e705192376177890a8acb159400e48d9816e27d205ecbb50179230e1ae88dc8237150408d40d981be03621e8c42707a122fe00d89b090eb100466044ad88d212b2439c22716b9070e0e1886a90af0c2c46c483f8922100a197c32f15c107660ec8af49063089c23c8a8b12a912de25b811109c51a0617885c30c25067625a89ac82332a2c65840718f6a0464038861b0c321a0427d819d0be2217c4188d8708721f9c06b85b1107d20c64b087ea8d031a043da405180a21db2340c9610232186c30c819d1b0e10e45ff82f9118616c442287630c760f3e3f187c90f3e2b143b6419d8fce258403884fb079d023e3f28add19a101c604780710872361a0cdc2e912ca293c612407180e2046430c861b12c2317434087c10fee206c3ea8805105a326c5f2882b108a109c1ee822d0eba1d6c3b086ed0d521c2453d841107a2292c03b807508be028c145828f054a066c0ce864510ae0d6431646819062035c08c89610c361864047868104f601c4439815d192d21ce22e8c310a4e167c57e48318232258430c83cf879e1faa340c1190c322dcc43989610232186c62e88450eb61aa417c80710d021f343d18a6f18491a064b08c5d108a1d745b98da50fb9023e03885f1011d0d3622185f2811f046430c896111e6023c03881190c32186c4b082f918161d743b186ed0c760d3443a87cd10021dc434088bf177e0a843c5815d04f220c243ac9610232186430d82f918161d7434f88750dda1a7c30c861b0eda07740398a7b0fa120c61268a8108bd0d365eb8bfd10121df45f186e8811f01c42f8808e83a70cdc285408f8232186404780710c36258406b8c5d11e621141a6875d0eb6006c34f8b5110ea075c0e98c0510621f4c3bb81dd100520c6422875d0e3620c44028cdb137e09e44db48f397ae1ef43dc8bf70f8a1da43e184b5136a2d821a6c9610232186c62e8619108a1d743b1869f0c760d341508875106222fe3e688010ee209940f348758fde1f2c0ee876e869b258408c861b18ba21143ae869f0c32023c0388607069a118454084c5177a2f841e78d7a90e71f043de87b917ee30b21a6c3a10b4d01c608c86190c36258406b846710be181443a807104f62b4c1a6815f04890d3613d834d0f82320c4c6434d98ba21143ae87dd069a2014418c3dd142d0d3613d834d079f33d42a087e4869b317440f87c5105a1fec5fe88090fb220c45f1842712ca287c3ae86e310e101c643a81190c02217c24a80d700e2057c1a6407190ea046442f84670c32186c4b080d700e21ed462e82f9079e1f9c41fc8450eba1c6c34f87e5137e07bc0b38357083a17bc0078cfd02b206421e7cc5d108a1d84384875d0d3e1d6c40f882d0ff61f643be842d022e08b41328a61155a138c1288a5b097221ca038c60510be119c30c861b00e21f0460a898c80e331745eb88bf137a0be4422875d0eb61a7c38d8643079e201447988070f9a1dc4401853103de15bc580822d04ca05bc129807100de05c45a683b9064e20fa1e7c8450ec21c243ae871b0dda1a7c64783dd096a29ec0f58411079e1ba43bc87770a82310429849bd97ae1fcc3f787cb0ede1fe425a8b1716c122fe40f87d90efa2f8c58b896490eb046442f8601092a186430d896101ae22fc4de8ab1194632842178cc70f661e6c3c1825d0a8a21d2558c15b069b149c27e834c937b335c1408ad3137a1f043db87bf0f7a1ee43d9879b0f8a04c625a8130937b31745b988450eba1d6c32a8c05137a1f7245fc1190c02217c30c861b12c2035c0478ab102b610bc3e087b30f361e0c3e189cf13da21d2047c1190c32186c4b088bf1b0e))) (q (q (ReplayFast.packedGroup 6 0x21543aa8115057a1afa03dc34d00f60ef40498cd90fe9024e1de834d0262024c30b85d500f61114295819d0faa208c1e8882a833b14ac5ba835b04f6139423c85770bf21d2444884b5033a0d4a2bbc575096a1bcc1a9452b9842233a272c4270fa620a45ed87070eed0ef61a681310126185c03d83bd0fee1fcc3e587f51b061fe43fe84b5122215d45be875d0eb611f423f87110e96190c2fd8b1d10f60a843228bed0d8a04fc1a18514877b0d34049861700f60ef43ea8823105620bc1e8cc8d17ca15d45c443bd8262024c30b807b07ba09e41a6804d088a0d6c3e88819103a208417785bb0aea18346c8875b046208bc3a586430bf217ec1058b1d0ab6119c24082a10c8a0db458a8bbd0c5a0c8c005435b87ba109c1de84e506b611e443885f90eb61d3c38886e31232010c124813f07a214421adc42707ba1f6c5f4883311c230844618a1f0eba1d6c37186ed0c86282c208855b06b60ddc57886d489cb109c1de83dd09ca15d423c84b50d4a0d4a272c42707ba1f6c5f4883311c2287c2bc85770eba1d6c3b086ed0e121044525835b17490f464e6852b12210ef61ee881910522fcc23c86a512210886118862c81270d343778093009a04c41688221000a125c42f8155196908861a68093026201341688bbd044201ec0f58005169e15b44cf8cb5027e04d458182e50c721d7438883bc81270d34377807b069a013409882d1124a0f4404980af196a29440b08b0303ae0b945a784670b3a139411085e50e72010c48c86df112218e625a80e28bcb07ac13d8be10f9231742e1cb3d0f0d16763e587f50ff61fe439987888a5b317430644e5884e1f441eac819103e2074399878e87a301ec1a6850b009a04c41688bed027e056442f8b4f1a4615b426a89e916060b9462a870d0fca0ef628887eb0a821f9a110c81b14ba207a0f5c823104e1e442a28c0e81c7317430940939a220a7400d801714a2343203dc5090262013431581db09aa21dc0268131069a185c049862b0baa01ec2e281db016e0c1c01681c3039a0a641e0846703b2088415085e5116617b451887ed0e72010c31c891880f7076c25580b701c601ec0b5810b15822f5c15082cf12da010c1c48b1508ce07ac45941db816e25e41e88464812704c443b804d03b618ac05b809309aa06bc232837f09c9024e026813110ee185c31580b704f2154c2f98425077a0c1c0e18d1f0532119c25582a111660f540f88093001d0f56121804100da0f7452f859d0dd50ef6026813110ee18ac05b82790aa617cc03d844283d70f74296886512320ef436f889511b61c1464a85c30c9a1b641ea81eb0fc521961ee8864919f20bc3ed8829167a1e62459c7f30f961ff44a488e08a5b246436f86e311221d3c2fe852c80f7014c03d80408a5b14b43ed4877869a013409885070a121594377486d94a205840ea8b1e8ddf1fb4331c9c90fcd159616885651abe002a2b2c85f169e16542b245999aa61fda1e8c37f059d024e029809300810d360268131035a13ec1e88663069a13fc57980b70dde07342cc815f16d60b345cd8c5903851c1e1ee847912a51bbe68980b713f6344412080408d5f0b3c00e80af1a210d3633183d10a9e0d32331c7dd07a20134098854f04f606b42f984250cc61f8a352c8710eb5198e3e483dd11c21d6c695859d90e21fb21e8c04d0262188c0d6c2d109f606b43008495092e217c6928cb515fe02dc58f85ed116206942ce8526835b0b445a7873f0b3e168405784e511621abc0d6886d060d04c63ef87e70fc604c41e886630b761a0627d87d68cc71f7409883d10cc61a0427d8b968d0312d423c89928cc704c41e8866309f63082331c61709f631721e8c3d10fc5175e0e681b487a30f443ae89108a5b2fa446743d18f921e7c3f187dd07a2109c1ee822504ba1bb434f84b5144614b420843d187a21f8a273c35b0a5d0f463ee83dd084e1c6c11289af096a0bbc39b43b791aa002a18bc26b022e139c2eb8317062a0ad415b82f31ab90e5e3c482691a0608561128a2282630e5c09887ab0f461e843d3879d0f521ebc2a083dd084e29fc25a86ef076e1c1c5258214876f0d6c1ae86ed0e3629ec43b89be82631f943e487df0fce1f8c3ee8131072e1faa006c6e30cc61a54006435587060d52156c1b10015085621383dd0a821bbc1ae87070e5e1d741e88681042a19341568640872f185c2ea88b3076e12ac352839719221f344c9cb8712cd0e5e2ea8a6b0fca0f741cb83dd132629bc3e84a6b8fea1f2c15c87f314d6089447082ef14de18d423f875d07ce0fa434a898c876f17541db88b38f561e8c3d087a70f3a1ea45d187b0876f0edc3f6473784ba1a7c3768a8d15d6094c39b84108c57141c00543b7876e1f7a01cc22505de097453789d504a6183445b80390cc10ede31587e507ba175454e839790361f54646842712ce1d3c3a486e3076e22444598a83118a0bc41cb4a9d8baa264c3f14a6f844a30aa4c9c479109f1bcc48888c5096a0f7421388c3044a2bb432a86530a560bfc383870d1a8518ae02687ef0fee1fd43158a6b08ce21ac592884e8c571fcc3e58d830ff20ae448888e312110e5e25a842708f20f744b3874f0ea61b8c3848a0b132618ac1cb46a59016208441787fd0fb62fa4177825d044a1a92535c7ef0fe61f2c3fe88e111c6259a530cd511005) (ReplayFast.packedGroup 6 0x5ec0fb81fd052d158627187c90a2f045c3b389670efd144e09186170f920bbc624860d166a2e5c610877b09cb089453a445b8bc2064a0a4c27b15a5048e0918149149e01c21edc253144231fa1bbcc8b13e231fc30941498292188a18bc9b10eb506666b7882e8293048c03884ab03320c5c212845b06ee27cc3ae875b0ec205243f34377824601c42558199062e116c00783db06ee142413c85eb18da07c409f87e50fce2b74272870d112227ca272c5110a2615b419c8c5088b7003c27d842708b512963e582650edd109e2a8827912190c5e0cc804d024601c426884ab084e129418b83570842249404144a593d609e422dc45b0f7a1f443ba87a713e20ba46bf445b98ee1d8c31d8d3d0f961dbc3d08ac50f6d109e3f1812309f6066403883db009a12ac1bb88930fba1f9c3f5876d0f9210b43f281170f6a27c4174896b0ec20d5c384842109c625c423384630ac2116a1bbcc1717fd0666091807102fa12ac026843905022b4c4f5853f06ee038c62e875d0fce1c6c2138357084201b424b82330fba1fac62e80e30eba1c6c4d787110eb61ed411687e90fca190c2b7887f0a22066450d86f6892f038c3ae869f034912563e5851b0f4106960d287c886ef14241bb445b81e631421bbc7c90fce1fac3da82e90fca25ac1ab8421064701f4315423f879e1ed2091c1230c4506b62418bde833b01346b585f0825f11945b8845e824706740d68925024631743f3812f03d6170c3e4412f809a1f9c21c8425025e12ac071875d0eb61d840a4c7110e12003c3f287c90fd21f7455687e314961fac56e856f16520524491412f809a10e449285f1092a125c42f812f10b6019c1ab823e825f1f943e487e715ba1fa4177812e847f10e40078c330846020c0138107053633ec45f89ab039205ec11f4123833a06b4026812306ee12ac268808308420d5c18b81eb18ba038c3ae875f0e361cc44e887d5064620aa18bcc5d01c61d743b087630e361c2431d842711260c5c3fb87f503de1fea18bcc5d062e1f9c56e852e862f208c3e98819104e1ea43bb852f085a0c5a213c53f076314bc3f34377883e109c4b8808308ca117c0148b70825f30e44894123833a06b40268123025d0c8e41687930ade268a101c82b167a1e520e0c25d04c61e02097c8f50aaa17cc62e825b04f61f24177812f0956038c3ae869f0e361f9c661852f112e146a097c2ef083e01b4097851b1ae2095a097cc5d1b39048e0ce81ad050a0134222828115a614fc62e87c902460b444f78c1f17da002c501805d027e0564191806d10be1abc0e08b4f071212ac2b680e309ca1d743ad875f0e221a7c32187310fd21574177812f0a22209a097c5db0bb208441d883770dae1a3436781b9025e0962091c19d035a01341408ad30f92048c00483351406107403684ab01c61d7434f81a585de16220c4c85f08b218140d2829c82471f24252850b026e04f428b84ab099e1344071802d16421d74210869f00da116c091885f08b218143008c590399048e3e48463138202bc09180a10312080c17285898a361e7a22dc4ab01c61d7434f836d08b6139414f857705ca146a2bbcd890f5d146e12e89068a2f107420f83bd06d201fc302802b060e0a5a272cc5d01c60e1e3ad86430ab61fa20d6c4e509fe13f40d6819d009a10e40058387092a125c42f88f910b61cfc58f85eb0396149a1c3c0b710d62c542678419070e010400c806a82b7056c29344e589fe13f40d6819d009a002c05b84e50956133c268802d0a3615e414185f30aee2f4429f851700da181c15080e30eba1d8c34f871b0c7630bc24082ef13da0c441298117044a1d9a2bcc4fd09fe002c03e8bd08a3701340ce84fd09fe002c05b84e5099e134401684ab035a15444f5825b050215dc58a8ae30a3515de42f8605034a2c7a28dc0b7162a181c4c482a105aa149c035813f008201b4071875d0aee08943d587a70f3a1eb43b383b585de0ed2071c0e30a3632e22bbc6950d3e1a646be451b81c626b467244e5883a107c48b83c308c9130e4e787e6890732ec3f344818faa1e145f887d6884f107420f833307a325c423243bd883a2b9c22e419d833a17d431143819292243a0fac1f50325067602687ed10a202dc0ce88ab053a351c4bc419d8c0a216c1bf8b1482af0bbc3e4404d809a1f7a07cc92d0c19012602485fc80f724e4313404d80f6187c0ab807b04ea01341638247008603e430d819d0b32355c2138823105a20bc646857f123223245a2419d81f201ec0ab861b0b32355c2138275009a0b1c12380430cae04fc119830b050a067423c89190dbe1b9437188910c6e1d3c1c085cd0bf216245f1874f08f217f42fc842713362eca1c0c51b1221055e07c807b0c36355c2cc87ed02ae1eac411882d044a15fc50e415788f2055c413884f0f5d055e2d880f712221ea41128a3481f301ec02680f90cae055c0af82c709f6344405b82ff89fa002a11ac38108c503e603d861f09f601ec30d80f9046a1f7207cc81b105a20ac4178c8d01f108d603d861b09f608d43d3881f103a20842b883dd044a364450f865516da0c0417f84c30e9e12042418cde846b109c62e84b50c161d743ad86e30e961fb423c8c351896246411a8a3486b71d741a6c2250ca9067603d861b0fd904c60ae8bec80f701ec3ef409385de275446f883d15a2)) (q (ReplayFast.packedGroup 6 0x186403484cb0956110427d804d0022130c3f680e317be1f240cc827b05ed06663ad874b0f3e2fbc54f879480d30034310806882f729844024175844a2d6a07ec7790efa03dc3bb4099860a142a034c00d0c3201a43f680fd182234145fd85f90542119c042809910d6117c22e80af196a04dc0e9408599721c54177808481fb1fb4284862b016e347c43582e508ce25e40ed82a102f6010c020806d0bfa1d3c3a4869f11221e7c28d8a6d0c19036650987d4810b03dc3e94069801a021424484fb00d205d4183802b12b22bca04ccc5d0c1a1d6c3a587c91a5e1fb2042c4ff10d60bfa034c00d0c3202d403487ed010a231c68285f908ce117a042c029004e003430c808501b20264244848d189a14240d5800b163e2364167806a81b3003430c80d9010a1fb40148027088203f42338c4d0a1206ac0058b1f11b2014c150804302f503f607e802918121a2427b417b8f921e7c08ec22504ba012206cc085016a347c1564085804e00a41aa4069801a186403480b5005213ec62e808505ca1f24306875b0e961fb469d84670912123462689670bfa2564033879f0542057c12540858c3202d468f8085021a13d422f4099816a117a034c029001a110408e84fb009a00440ba809f020e09ec04c80d900d221ac244895882eb003430c80ff9a3e2bca026c28113d5011e3a28c86801b003430f800d008e186c377404782f6011c026807109a2133c255800d0c3606b463b827d13d615443ae84390d2a003c21387dd01fe04fc0c8817503e103fe5b983b50f3e1d1c3de8775055e2d6a023c00d0c3e003430d84fb009a05ec03884d1099e12ac2068599005a355c60383690a12011c2f280ff09861ce402181b308f20c740cc85fd0bf22a1c15982b108f23264507875d07c21b8c38d83fb0732215432086cb148e05bc4d785330b820d7a0d9c82f0f3216a463781c481ff08642848d570956141c00587ed08f20c742fe85f9054215b4123824500ae056407f801d06420dfc10081b2808f01340bd8071099e10e4023436989f6003430d817b00e212ac1b484e58f561ec45c287a886d3355c2cc87ed08f20c740cc8955150d011e28383690a12011a18ec74911223262181cce30bf107f66c187f682f700340bd81fd060612ac30f81ad8986339c3ae871b03590c0e006861f09ca01342f88b6b03fa003437784ff09fa002c05b8d1f08ca0c0c1cf81b505962c7a0fec4e5001a01340fe84cf09a20c7228bc30319e5142e181802c89cb186c006417b801a186c0bd888103bd05ee026800d0c3609f40bd84cf09a2187c37789eb09fe10e420c84fd001602dc016892702850ed63d882250f621dfc1308932863b142401683031a9218aa0bdc00d0c36077c026827d0c3627ac2a884ff0872003c1da8303063a05ec0c943b5809a13fc68f831683fb003430d8509009a00340fe800b1a9202dc1828303115600b218bc1fd0015077e30f86ee824711e46aa811703bd00360918617001a01c4255831713e5054e2a98cf68287353c14e4133854218ca006c1230c2e0ed40a1800d0266054c0ce87c883fb0cdc19a8516833b07f43f2415389fa13fc3e4800b02a612ac0ce43b5828604cc0918617076a12ac3e481538fc634ac3b685e51631050e026800d0266048c30b843904f617cc29f854f02a614ac6078cd9181e13943ea878502861f5a272cc0f03fb1f9c6c285c282a7142428389568267054c099812282a71f243ee81230c2e01343f6843903fa1e7a099c7dd0c2e17343f687c90f3e13943b64047801600e603e8420801b048c2a9861702660134006827919ee00e4492899102b2054c357850b00320cdc19a8067048e0a840238517095615843a488910a2515862fe85fb19ba15d45ec451798661192023c82f10421dfc3ed8833022e09940234039801e14242838038876b141c28481db001500e60058d49016e076c45584d10dce00b410d8192801b04cc09185530c2e013401c8cf700190b163a5889c83fb089415c82ef04ba22743a586930dee26dc2fe400d8b9a00343fb87d50ef21eac272882e801b173400687cb0ff21dbc3fe87a1094a0ae41da404785de2452006c5cd0bca003c091855302fa0134206800d08ce337423c85f10b761dfc3d887db0956133c268860b04d607f2006c7ed001a1d6c3a58c03058a145c3e940398fba01342a98cf70c2e17342f2817d081a00e425587ed08f200343ad87610e961c242b04039809a17c44f285070a1225e4005400d8f9200343b38967008e00e228bc5f912ce300c2ba87a8801b11e43cf87e5001a2992289cc671972183a0fec7610e121d6c3a5875d05de144c0fe851709c5144e3b787fd0f420ae431a41fd8d3e1a5423c877f0f6200b41128aeb043624cc0b3813f031d04ce02681230aa633dc30b800f1b4604cc3fb87d519721de43d58589105d04ce02681230aa633dc30b800f1b4617342f281330a261d6c3b087090bc212ac0fe45e58fba10b43b641fd8e9607f42e645e18bde0f42289c1230c2e13ec28985cc87a3107420f8ae707a104ce0918617009a154c67b800f1b4604cc2e6c7f30fa220843ba87a705de1626112890a8267048c30b804d09f627ac212855319ee003c6d185130eb61d843b1874b0e1218ec09985f1095607f6695856082672794233800f0f92145c42b82ef062a08140c981950266) (ReplayFast.packedGroup 6 0x11a43fe467f8bca1f8a076c2b901d919f63dc89450f9908760c98191043a0592259c3df07ba1ffa1acc1790432064a06dc06304f610fc06d80a082e7091c57f806311dd00960b9867d0cfe18a401283e709660d6420848a798fa27c244cc9f311c632c244bc2b905de259c0658a970ea91b7634f80ca8cf319e436e487b9b2a094243bc1890f6921963e587d110ca1eca39ccc4719691b5e3a78b908cbb0984024412f816a04ba317c74b0d5235a436b45ff8fe61f2c3d08ac30edd15ce2828738809f28943a5889507ba282c2ff833f0c5e191432e8af104a621a403a804e842308442b985da90e3045c3b648658fb608b45b787cc909f213c3de43d985520f62427c821103a1f4440c8575128920ee55787fc907327fc3e94835914e1f4a2d4c81d10321e9c453878e86670ccc23243c38b521ea2199c3c3066604ba3abcb5105ba27822d4cc650b51083e107845e8e8f182437b4745843a278a0acc21f02b2065236bc6d70f611c1e4928adf111227da373c0b3025d148e29180f28d7f05e435f853c8dcb1f2438587868daf1f1c61287da8dab124420446cf80b622f2365c1790a79045608a83108d8b0c2416681cb05391afe28183668d5f1f943c388a70f3d047615c811c8d4b10fc02643218e2e0c820ffc547161d07d601681ff03e918e6005861380aa101a2b0c43f160a018413d8d59087e09ec41c80f30be5103e3a7874b0dda103c090455f99962c9a1f0cb730e9e1d5434a863b07c2317a2adc8730f691226136851d0ad5106e13c8d4a87c30ae411b43558f721edc5fb8aa90ed1076e0ed87ca840313b42f941fb98320c3a0c4c00d06aa14142808189016a042c2fb41898312187c0fd81890c2e00342a585010a0a140c1aa88bd016e1a2401585cb09aa050c10083e10a7a1b9c31c43e18836105c02082410be5080628589e51a5107ee30e818983f6062400684f90a020d542558201099e22f405b802d0286186c15085610fd9080600681fb031213e428085050a060d5426a800b0386119c30d83e083f718840c4c00d0312080445e80b70a0214141aa868909aa050c150800d09f214e42a6850106aa12ac0fd82d109120b942f5842100da0ab43e486130eba1e7c264c69f0a35122600688bd119a065c05b81cd0a02122458a836d055a1f243f482ef0c1a34e42af448990be2792100c355099200340c4854d117a02dc016814306aa003427c850109560a8430c81fb982212220c4c00d09f21404282850306aa12ac10081fb078e002c01684d9016e106c20b8143008217cc15080430482188c0c4825b162a0db45d7875d0ab61a6453e455b975e1d743f4875b0c86156c2bb86998d2a2cba0fdc00d0a021414281835503f600ac346c00b016e1a2618385cc8403003428085050a060d5426384c906ce07ee0fd86e7040214f20fdc1fb005a14f4005863983ee23320fdccf103f618ce466800a8bef009c2e645f18fda17864a4860a8ac315843a488910fd2246c3f545d785de1f6a244c52b091217ea2e8c5fd0afe30722e6c5d7053d170e220804c89131d244488bae87331224005435586aa18841cc45c18f5216a640185cf0eed16266c58808862f0c5c3fd453386ca2dfa295c7db05de0bfa244c0b7091221aa285c0190ead13be3e88aeb0f4d0d5600683550056140c2828501001602dc4358465073e13bc5b584a9036a038458f44f18b5e11621f0cc1107c113be30d839987320d54265c02b00520c1a246c1a905390d56006850107e60d5405b84899ae62562100c2010ba111662ad8d390c190fee3f787f311c21f2a1f9c8bd00190f863f685f9077f1d2444883b58fbe1f8c3f58b610fd10e6600685030a0a002c05b8d1f10d6073442f42b190ae0ac21b4c2250f510d56006833590d622f218bc5af0ff10ac617780f8855b1fa42d787ea82ab15bc3f4407189f20032034c2ad183900360068621001a01a42638b7f0c3a0ac419a800d098e01c45bf8437077a2b9c244848d189a119416780b7196a055400542b1801a01a426380710c320d5421b83bd08ce0c5c3f6808505610d7e19a800a862f003403484c700e22dfc5738465016e142418b4355898e2dfc5738465016e2bca07ec0fd0efd0d4607b8b3d0f2d0d3647382ac86431514490431d905e20d43ed87991066239c494874085ff20a441a87db0f321ccc41942f7905e1f6c3d887990b52070411282b382da03e2158c52d0eb61d2c62b42ad99021f520edc7cd0ed60f7455441d39366183a0e2c7d50f0a1e741f987d6833301cc3b54069801a187400680690c422262034c00d0c42003403484cb099212ac0cc846708b2122c01687ed07020a840a141b3828600b20ccc00d00d2132426584ab0332074c0ed802d0b3230443f6817b01c606cc0e283dd0eba0a843768143155202bc05b80fd196a09ec22085f309e215540c3898083b7186400641d380d212ac0cc800d0c3216643f681d302f60f74487875d0dda2aa407e827b0882132c283835109de13c42f989810aaa061c5f68aff05420efc2b681c483a71664487817b0eba0f741a6879e838b243c3ad874b0bf61fb20ccc00d0c3201a42558199001e13ec3ee8c5d19ce1d74376871b038a109c2618bdf1a1e33b41ee8cbb19290716673875b0e961fb43ee8d0b03662e7c2fb891d13a620ea0d9cce70eb61d2c6984199801a))))) (q (q (q (ReplayFast.packedGroup 6 0x14046b44335917a34fc1368b148387152c30f861d0202185c3f181c3094a224c212827908ce106c00781770cc219f427487db08d60cd43e7467d88ce1dfc23584b90ee51986233880b08d61ffc25ccd2318350f8e5f483e311bd12960e1861f0c3a04043f18a670a96224c21282790c2e187430f800f040e12e43b8877f0ed22384235822d0eb612943b944b989721ee4274c4b509770f8c47044b984ca08b422d880b1ac611ac35d87ff094b1d2c35483d888b7238449581dc840f1dac3e687b3096a01cc475875d0d3e1bb41038b8e8387152c30f861d020209e430b87e31126109425589fb03861f6c3b587cd08f201cc3e5800f02ee129453389f30f661d74116869f0dda0964103c12102ce0d5c22d853c838727ec30e81010fc612ac46f861d09aa134c2a58893084a09e430b84f90c3e1d6c3a581c30eee1dfc23c876f001e05dc25287690552242410344a589a6140c46b800a83871d8c31d875d0dda1a7c17784ab08ce099408b820b0622358c1508bbd02d6070c42c43e38eba1a7c376820a8203119c049810107c50fde40385750cf90f8e36784048677016c45742bd8eba1a7c510420b938a25fa080c09309f217bc07ac73b1179024e30b804f8a96013c0a4861d0c3e1be404988ab01ea187c3e484f90a96052408087770ee62ce42ba82078a021dea080c54b029227b430e88ab022e04043f884af166e1d8438485e509c504061778117085a04040edcb370fc104063ad87610ec61d2c384863b041617e427184e9062a0e545a084af097212ec3208b3b0f1903d63bf87db0ffa205c08b842d095e025e4608b3681271be42a5861f0c3a13e402781490312025c28086d70fda1a7c3718a67020203d46b487bf0f661e0c3b489ed176e045c21687490eaa224431d89d5116e0dbc188820d040e0af4049833b07c6282a07ac69f081a1f2453389ed055222b434d88fb0e9208b451088910d4e2ddc07a88b713ad00de01b866082031f2c3b784a50d361eda04bc61d1a55013e30e87e30fbe187c08081890c3a282430b81db0f92187445584f9096608cc47082ef0eba1d6c3b186e30d3e18ec04b8bd70ede1ddc3bf89ed123e013c1fb40978ec21c243ad874b0eba1bb4371861d115613e4259827b1462004420984e300da043c280809700861f8446887fd0b171fd44be87f883b704040c486170c3a22ac30f8a090466022c37c858b0fb61f343e781db07271bb43ae83928b17022c5eb8b1885171c0c44888de8203187427c861f11de299c0808bf70c2e313c23f828b0116099c41d83dd08f21a6c3e6447f90020f743f9428b989e12cc2228bf70bce23e43e587ef07f61fd4154826307d212d43ae875b0ec62de45bb88a70d3e1aa431d85750b1611fc5db80e5051523e66278bf70bce0f741f184790f9a35946598b7704c61d3c25c84bb0d3e1982477c61d09f2187c30b87df0fc6299c25a88c50eb61d2c2808d69141e1f1a451c29d052e040c55044b3914612cc3f748d5901e205c2ba881291a306fc3f648cf8c1a182c46684bd0fbd233617787ce9193018c20248a38966269a44cc771100224d43e648738fb611bc3e54851899a10dc20f46f98c3a1f8a350c5531125156e13c8bbd1616091a264c55b0f3d10d60dd88d10052061217ac87305ea298a176c1cd05da0a621c9c74f0df227c423583e508aa114c2fc85fd071e030c5d9415b91be0bbc264875c81032dcc0ad84ab110601b421a8cb108ce261402183db0726228c0404435886a1d3a0adc43302b6010c202868988ce2262111c433044614be2028407074e0d3c003832d140a020c084841c844710cc11184ab1786220c01d8ab500ca0cb4609422384461a4444884330be609f411fc8df0f91088e11184330be609f43e4422380fa10cc2f9825b00861e7c59782b90fd9056e5b983db13e61d7434a808118d63182040cb7318be08e415c82af0f6501f6219861b0c3201f42f98cf71126096c040815b0446127424886050a061414586840718f231ec441836509ae05ac5b9823f07b71ae444886bd0d3e27cc52183da8447056c03e8cf708661864040800f1126186c30b8af7130a09b446a852f0d120cb41b2834f0032006c0328b5309ae009c111853b031d1a26210841d02122322297cb0d034b006400d8065000a05920adc4f9010310cc03e85f304b6224c67b861b0c2e06940ad8349037602044c28497919a0612040c97100da181427f84fb0016020424b81430d11125e62e89b90eba10d634f839282b701f457b89970c02056a0d2c07d19ee10cc44981a487272dcc1ed435f82860c1a0d2c433119e231a03ec6170aa215341c984350a7e186c03e899715ee26140dd805f00aa01b400e8347001614240d28c5d0d421a7c38e875d01c612ac5e183570a5e32e4306407d8c3610cc1af8421083a01b403e84ab10a2125a473c7a70fa20bbc28d43b188ce2bda1afc01b0a7e186430d843306ae2414309883f076214241af43b198ba0ec4305860d05de1f4425787ce872715342f6843311ce2bdc4638393132d0ec63ae871b0761239e2a68551119f233c0dd48d994562b0a46ac18309222afa0ddc4330376220a467c43311922336014810911a22f0a464c18501061014003849d069d231e2038ab50076001c461c883194e1082459c073085603aa309c43f0c2522ae4c388171042) (q (ReplayFast.packedGroup 6 0x34fc2b28a52814f017400282d1116200f445f84c480cf28240178285014e12cc5eb8067101a1dd44da8ace80cf12cc0338773094a1fc2053c007000a016c49f8247098a09e42f7801b03ae072c36284051146028c0588467060e00ac1c2856b07aa04d409b8815014e1df209bcb610eb61d8c37a863b026e1e341f28454826f1ccc5df8776826b1dec40980a788560f944a94067959e1d743ad87610dda1bd4384841108260b5c5258469095a12dc22a84530766029c19486690d9a0d8202ec61700a60b4402e8b4f026a05cc09b824700ce2a044cf8563053906a60c38a0917ae1f8c0d487f10ff60b5c2d884ba835312943bb87730efa2d2458385b1049e12ea0c3c1870ef104de0b9813500ba2d3c1688279026e32d400c80170611061e40287f7094a206a09bc1d7026e05820b9c17300ba2d3c2d0859305a204d40298a8109fe34420b9c05d169e147c555413580ba2d3c16881350e7e167c0318173155617bc292840a826b061c02e8b4f035204d45a7861703ee169c1d4840283ef23242cb41358c2e186c0e4805305a217bc2f5824502e6003c09a8a510b2a06d40fb81928353061c02e8b4f0c3618641688b03053a040c0d4824702e62bbc1d083a908ba2bdc26a830683530a742f78403080a0ea441b418780ba2d3c168801b002e073c2d08173030e17bc586883e80bb186402982d10c02162c426805d132e106c0d581cb035209141ca800b0bda149c56385030339017639c81350396002c2f484fd00b917a6005806709fa13122c5c4910311017600b80df0989014e168827b048e014c1228743031201740c381350016072c30d858b004e141c0da458b8176050c1838298830f0b442c5409f830e027c183458b97762c0a2adc57f137515660aa87e489d3270c3fa44e18b2e181a022ca69008912ee56a84bd145d12e60a5893c894b01cc5998a7a820312d408040ed85de097411280ec818f09e4063447b8be6154c31144778376101a0d9c41d08421344267897103650fee20383a71309081e26e880b0efe10ac103428b8f3e1f241f784dd0eda34f40c487e107be11a425785e8814310cc13d80db00c20a2c04e80a10c36281a184c2cf061220dc14e81430ac627721cac3a70496311c20084a287272614203834b094d0cd65198760854b148c4c7428b887e036c2b08bc5160a086e1d384a682b310ec4654101885612ea064c017094d013e30e87e30c3e13e408080c704f217d402780c902b214043f287e10436099659b87c884371d6c3a5897d0fd106fe459877682b3140c282800b066a016c4368d188193031c13c85f5009e09ec12d861d0c3e1f8c0ac80c90f69056608084f90c3e140463140c994ce1d243aa874b112218ec462822d01921dc454c889c8193299c2fa8d6308662272063c6170fda187c3e480c90f6a152c06381490eda040445687550c761874099cb270fc5031e30e8591018d032606380c903121be4091c4af0fc103d62578816818f13e430b80c90a9619ac21281010c3a187c06380f50fe61f2c3fe87ef02921dbc08b84e30e0a1d2c280858a81eb031c33588f70a96187c30e81010cd6185c06480c70fda109407a88950dc61c143a784e309c217e41ca81331aca052409187c88267152c30f84f90c3a040433586170192031c3f686e30e9e17f40e382a1084a1b7c36088910312091c09981490a0223540ac83df08a60dcc4be85590fa61b443084159997e1f5a099c8950e0a056444c40f5818e1f7c2a5861f0c3a0404335861701921fb4212814901ea06243e4876d0fc2045c0df84e300861c14099824681eb1f243b68a171721031e30b87ed0c3e1874080866b084a032407a87e30116103410d874f0e921d4c37188910e1229a448888c503da0fec52084e31232031c177888c843704042fe82a101ea05de123815980a622f207ac40d019219ac30e8442819318743f18b43001e152c07a817702b219ac21986170202187430f80c9095628245f48bad096a1f3454c82650d3612e43dc40c98cd610cc5a184250c2e040430e861f05160324103c21b0efd03262a5861f0c3a040430b866b084a2d0c219828b001e03d40bb815909f208cc1c984e309c20a943ad874b0bfa17e415080c9072a081c08b877712fa091c65f83e380b618aa103c207050a2eca152c23313e6231415288cd175a0cd2152cb3705490e4e08084f90c3e1c14381874b11221adc462897d0bfa339415085070ab50a2e3e6828b11310b661728298854b0f943ed876b07261ba20eec7d10eea07743de421b87c61f6a07ac4f901e9079e400880b08d61ffa0e1c6611001040630e84f90a96187c08082791126185c0e18cf7086622ac0c48c9d03ce086c4de84a4843722ac0c484670956035606a845e83cf187408082790c2e152c44981c3086622ac0c48c9d045a187c5338cf7001e119c3bf88210fb61ff4132811708ee11ec152860d13aa16ac10d816704a21a7c0f385011065086e2a581930a7a086c45e836515f200b2152c7db0eba1d8c34f863b131626a418a41e78d7a1d740f3860d054a0b620e1c1010c2e152c449861d038610fc4558189193a13a46278be9141d13a62a581011126070c21f84f90c3a185c4558189193a08b430f84e908fe14045458d6889d3040430b854b1126070c21f861d1156062430f84f908f20fec3ad874b094b) (ReplayFast.packedGroup 6 0xfe01d848b005e0624140827b17f100e645e8539007100ee30c802f001a13e401781890076016c30d8617001a0b6401f405b805e33ac01781890f6a185c01781890c36360402cca6700b6283402c405b97c62ff45074059951231ca01dc617005e0034057806315f609e42a6803b0c36062402c861914ce003c22187c90396117c21180a3007a14ec1d981930542081402d87c5103e1df408b89a1156e0c4a02dca6700b602de54487e880c7186c031802f0312185c01fc7eb14ce1f243f287e90e661e1a01dc02f0c2e003402c861b00c602bc0c4806d007e00ec22f84ab13f6106457d87b50ae6096c15e8bae815f186430d8065805e0a2a031c02f00e1016e3ad86a913421ed202cc3f3005f185c2488065005e20fc36a843f18e20db402d86070ada02bc39f85a100c6016469b84ab117a31741c38ce6815f1244032802f0daa31c402d8607074220fc21f8617026a2aec05780b6826b185c017883f00ca124402d86070daa31c41d085a703ae17bc57e405b805e20fc21f800f0922019436a8c710bde17ac563861b0c2e180c02d8527026a34fc5a8837d001604ec2828191033904d62488c71157602dc4ca80af92e635b202dc0dd03aa090c16f402f958e0194248861710ea2f340c180a30bde00bc1a584f9015e0b7402d40af89222f3427c80a310ea181c292824d00b71e7c3da8c5d033500be0328491179a185c1368abd08ba1c1c248806510ea060c136845d0c32261455e84d90c360ebc2558bcd087e17bc0518339158e185c281851d161a22bc303802f05422654124813f00b620743e1880708b61dea02dc425175e1d6c354805b015e26843e2405b80b60a343df40af8eba1c442b7851480cb1fa46068619026a124430b8611086610fc05786d5041e2aec26a897309b22e6c2f480650c7e02dc00b829b09fe06d22f4c491000a17a205bc0650c7e2222057c4910c2e0ce45e680af016e17b4136845d095622f431346118922185c2018339179a02bc2f6861104da1174255862799ce1d7438887e50ade25ec3f346118922100c300cbcd016e22f22f6c34b0e7e2ee22f4c0b710d625cc26a84d9173617322ecc79d044a1e1451f87d68b6714a43ce878114fe0bbc588459f844a14a412e82ef05ee03e415c8d0302da2d1c237878c8b2b0bbc3a48755112218ec46f88b70c1a0c5451d84c10b72051a2c9c2250b1709a444b45658c421f8a06cc0d90fb5147e35d865889c71f2c3e886270ed512de3c7881d19c2207a256c815095e2f7a252c77b19261de2145c7e305161f72251c07d0fba18643f1861b09f2154467b800f084e0a2a1b9c8571b2a1e721b8c37306e11286217878282e705cc3f8448390220f7c3fb442d8f1a0f7c3c4441b94ce1ee440087710f461f3446c88de882f29143f0441190322314401440b958222f21eac2f90f690ece13c82468753201425e881083430684407436f85d2227c515836e866b0cd45654395896a1e8a19ec4e310e21f22184c27b08821ab216cc54d19ed0b5e4b185f885a315042d98d450bb1093e314833d10a908de30688e31acd07d61ad88de83c30e9c20341cf80be0384202409d887e09ec030809c8397133c268841703ea1b2c01641238246072c440879e8397186c13e81890fd61f843f6879f0fca1bbc163855b150a091c3a7842500861b8c46841238f3e014c311400383121284029879f0fc60624250805303961f7414587dd039e062425086170396119c140843913d62a1409181890fc2103448787eb07be1d6c37a84530eba1c6c3f287e703de078432a83b9065208ac00141cf83121284029879f0312072c3ee87e30f921f7c0e787e083ef0a7414b8103060d07b62d88ae4839f089451a8b368397062430d84a0835312bc5c54069857201a20c3c5af0ef505ce25787f282d712bc3f14131903212bc40740ab8156118a071cacf11162b52066c3a701c2129a000c14500022b6c11b80cd1429029e30581ed0c1d019e2a5854d004501763e7866d0f19016e40187d30d461efa029c2d100ba0014003806700a6016c12384c50bde006c02bc34f080d014e03380a705ca2b1c02b8529026a017430b861b0c32014c16881f71502050c0718307005205ac5908bc881c714a40d4818680cf04d4033861900ae14a450482d10262185c30d84fb0986038c3f5875d0e36120a033c2d102e604d402e80050c3213ec033803f007a091c2f78bd080cf0b4414e8d11002e073a02bc1350c2e186c30c805305a2015c0b984f909f61f543bc87f71036204462e8117085a11a425784e30e0a1c0c37a88910282184405182d880af019c02e8135000a186402982d1158e072c0fb80431502015c14e81cf1a22165c2808b4f0ef21fdc40d881108ce045c21683df095e1b820e7c01b039e128c5a741f7826a0174002861905a2131400d801709461d5a0e5c0a700ba04d430d861905a224fc219807d133a2944183829d005600fc58d4067826a017430b861b0c32014c168806710121f3440284f9014e200c172818700b6091c2808279100e1ccc3c541878ffe20045048bd70fde11a444c813796461c0a033c61b00ce05cc09b84f90fa905ce02e82d100b624fc123815f0bde265c202413780a6186403384f9030d019e30c813500ba185c30d805305a22b1c05382e500cd04d602e8007000a06242c5886b162a))) (q (ReplayFast.packedGroup 6 0x15602a800a807b00f40054007800e02ea002c0050175020e0028082843b1e342378788843321cc3e7421583221e9a07dc2f701f629b43ea879d0f0a089412f82b281f71fac07d81d38b661eaa07dc8410d1e0ae43a4806d03a62244255860d110603ea103c4c30fd6055c17b82070382085453f85b1044a1e4c0c98896842b081c47281930b3e16ca103ca6d0f9e21cc47241d58f9e0f7c3e541cb900a15143c541b592421f220d4c9ed0ed6099c3c2419b905a1f0440887930ef21f5440d821306dd0656257881083272f543fb40fb8b620ea2050cd011815027602f849308090226030827b0022036c04480a10de20d2c3a188e90491022604e827b087e252c07d8613178a02220c8c46b0351061e112825f0a8612e20c1c6dd15d505de13182250296032a0b2c225029629ca050c27b08722c1405084f51295056621c827f007217ca065c0cb05721c8207fc96701da119c2bd40a58d861b1c341864d0c4a00540dc84b107da029206bc00d0be60a944f5800d0a46100c233854f0a7e00bc06b881f1036208440e8cc91a29035e006852308061fa42338a270a9e317429f802f02b21c743af8ce70c1a12ac17280ff01ad056662e800d005e30dc489835702b22f7c2b8830282b312ac25a8bc31a1d04ee0428554826b01844ba411994f2206a06fc61d0109035621986a080c726b40318912810b00bc02c86ee80d3021403481d2816f10cc2f9827d0c45018e25583571785016601d802f00b210cc21d8063018e09e4608806505421fb41df85fa80cb25bc45e4063807601642a68041001e018c13e806502ce187c3cf80b704c21db205bc43308761db405b8b4b00e61f7a05bc69f0eba0ed2032c5050439018e01d804100b2003c21d802f00c617bc2a680b70c45018e02c803b0082059c21d843300c600bc219843b01be10941b9806501aa1f5c3b587d10f9a12d4039840f169615f434f875d1331035621d8433005e085434e869f0e96035206fc207104103563ae82b90bf6237c17785490aea2f6a05bc1930322141410f816480cb10cc21d806501660894158876b0fa21f34039891112562d2a059c2ef0f39019607c822500c71e743b387a302021e9a02cc03b008200bc57d8a8504fa0164031862302b2263c2438d6080c7172c2e48063005901662a6803b00ca016401586be80cb2bec020854d0445016601d8a8504fa096c0178afb008201643f68503117a018c183806504da0d3c2478b1519a90196201840708ce010c55d82ed19622dcc3a787490eaa1a7c448863b078631cc62f857505e9018e45e8505005e2a1413e87ed15f602cc03284ab0216102c2e688750d12100a02cc159131e121c55d826d16f61182020c43f05022a1201dc03b001a018c020854d005605e429e850305b20d9a020c0d500b200ec0068189005e00b405b80af018e2dcc02084ab099e27cc3ae875b0caa1d2c6b48c4e80830624006854d0076016406a802d016e02bc0638b730a0a299c031802f0a06002c16c81350146119422f833306f6119c29e84a902ce037c08c80410eba01b434f8258826b299c427862f0eb604ec20840b7850202da06ac03b0502003405b800d007604d402c8189005e035425589f30eb61d2c6b487c7189e283a08ccb7314ce31cc20889f317d235a408c85750e9e11fc432869f15d60e5209dc9f3118a0fdc5f440d580ca22f2031c059007600340c4802f0b56035430e80c710fa018c09ac43900fe2b62031c9b90eb61d2c6b4806281ab016401d8281001a02bc05bc441150902be017862280b300ec00682d9005e187c31081890fda30446c087dd0fbe2dbc1ee8a770f7a207c40e8287108900ee01d861f03120164533803b005e003c05b8205015e096c30e830d1ad21d5431d8c5f151e1f2205bc00f016e062402c800d16e600ec2a6802f0326063c12d813f0c3a0c346b4874f07c21a546be40b7831201645338b73007600bc05b40af8312003402c8a6716e600ec2a6802f015e064405bc1670c3a0c346b4874f0eaa1a7c31d887b18bd02be01d821f001a01642828164807700ec0178c1100b206243f680af026a02dc06a877c826b1f2c3db831705d208da06ac1870ed22e0c3b540b780961f2413584c8815f1e7453e8b830f3500ee1f9800d0a9a09f40578621007602dc4a6827d000a0164006854d02ca005c035800f06b22e04016403b80b20624017803a816f02bc13e83f3000a0164006854d005e133c1b285331866003c0ca8d7702c902be13e83f3000a0164006854d031200bc10c8621007602bc00787ed005a29c410e84cf084630cc0b3806d08be119c613874f0d3e2e3c3da40af89a2019600380290dcd016e42082b910ae253a01dc7ed17ae2dcc02d803a80c71ff43e382e10f61016e608867500b60abc3d38b6f0f45016e3b487bd0f3632745fb807a80b309e40068afb031200bc02c84ed09e6188406a405983121ed400680c7005e1fb460887e3007e1d6c3a58b450fb900fe17c80b70fd500ee608803f00762f8a01fcc770eba1d6c376874b06aa2fec3bf8c4f10c6202a01dcbe90bf61d24448803b096a29dc42287bc8077201c3dc8c910b5e23ea017c03b10be00bc16d8c1500c500be30d803b0916019430d803f0076217c017800d00b20b6c0bb40598076122c30b802f001a06245fc82d916e61ed43ee8cbd00b1) (q (ReplayFast.packedGroup 6 0x17617486a90e96000411383d90956259c233801f06161a4c15782330aa62b2c3b1863b01ba10ec02e40dd8be6101412d89c680bb10fc1e740018e96259c35482e9002a234c18580010a1a1a4c113831d00b9000600f82850102187400f85530e96259c2fa8a0903ce1d2c4b386a905d2234c0628841073634d411381bd0d26000412d88870c8204a43a3400195961d8c31d875d0dda1a7c3a588410d520ba469a801f002a14341458033055e24244b388d3018a0e6c11381bd06161a4c14285f304b2109412e81dd04162a54000818101c900ce3a582af07de2a9455380330183140400640338c3a203200ac01f0baa1d2c4b386a905d2234c06288410736089c0de8693055e17d412e82390c921c9c2c68557051613e400a83ef07e200346c88192802b1d2c42082270d520ba40de89670736234c062869304ba19244438d350cee04a40a8817d002a1bfc3a589670d520ba446980c510820e6c11380130dee13742278484803f1d2c4b386a905d2234c0628841073634d411381bd0d260abc06e80330c92190433b868b0cca1fac421801f04ba260a00fc12902a2259c06282e90fd62fbc1f580c10d72007c2dc88910152112c47e423d8afe1faa06ec239047a09a409487eb0c92210c06e431d889e1bda18bc043047a04fc293831389f621d2186cbad1a2e07344b888828613214c14e40dd8cee0542055c0e101ba02ac1c18c428607121c05a8d3a8393214c2318d5b039107fe5b488e313e504c60bd81a1075212f407b881681df15fc2fc87491122182c30780a70b6e03bc41e86d303fe0e2c19f837881eb355c09882ff095e03d407b881085ff2054257881e85f7193c3f7415f80c2057a17bc2750c45015e2198bc30842042402b4187830e1c6217ac05508090b86015802709b5033e17780cf17dd0b7e25b881a8397072c68742dd87ca1f7a16dc801101a1e9c09a8774857b15c44dd42b384fe09620d9c35703650a9e13f8ad2853710cc4c28879080d099e6a08796846f2cfc3ee421d8fd61f843c387e50fbe15643cf816587ca0592103c80d0f1e207440c87a707ca15bc0b2413587ca09841128b0881b709ec21f80db026908060bc8519080d05de3ea8cb902ed07be157817483a710cc21b8cee839307240a1845f0e26118a0e4c0b510dd06962d78b0082bf09240af86ab048d05e627f826681e31eac3c087af0a8a074a01cc037086e00e40bc84eb0932126c4418bc301e224142034179807218643108037001e2bdc2188043157607bc196834f0032006c0d2850b16be31e444181bb10a212ac53882010a9a14040bc83731822063c56481c905361ed45b98baf0eba1d6c34a874b1ace1ec451e87da84032bdc0f7832d086200dc01c834f00322d7c63c81bb0c42220c1418539040107be01b8431086e2dfc21084cd0309015e0c2889b00ad00e630c80390ddd051e1a682a50eb500e62818039067610c201cc4370a0612641a7833b080d00de21b803904f600dc5828bc500c213d4275849917a624145e140378072188401b8309086e01340a4853f0c321fac00684fb063a317407f821d0432064c109814708de340c3fc82ef12d215c42248458828f204c6528717147103fe07f8cb905de3394664896081ff317429688e50eba15c438d882b195a1e5201bc0390292186431080fb0a9a140429580fb007205242a68619006e18843f5808b01fe051c3e582ef0a0216720a3c189028e087410c846f119a1ccc2808812828f15fc0c487c90bf21d2444884dd05de2a2428087951026084c131859481ff062404584dd0fa630643c887f5101e098c23785950bf214041454037806e03ee30c86ee806f00e40a4827b0c421f242a68011006e098c3c340378a9a1ed430c87eb086e00dc60c8829140203ec35e4037806e084c3cc82b30e9e03ee34f80fa806f299c045840d09ba00dc15380fb0d3e1af43ae8315116e0bec074814681f7288403682bc806f0c3c35e86bb0d721a7c3548891045a28844d0859b006e211201cc619007100de45b8036807303ec1038621007215342728225086e036412e82ef113a188407d82070072153406c82ef09ca09743f5843701fe107c036851b0d3e1d7454485490a120c8a07fc0d90e961fac21b84ab121e1d740f7896714de03fc07683f10b3107be38d869f01b220a441781ef06ae108403685d70a3500e610380fb0aaa10dc01c420781f6188430c8cf7040e175c669850105fd081e07d86210c321fac67b820711ea08da162c22505de0b1442042079822140427282dd0afe1f4c3c88243104503ee3f58437009a13e421b86190c4203ec26383bd090e003207dc4c3040e0b7427d82db01f632e44668ce505de258424085d90e32111c5894207840e13ec16d42dd8bae0bda16dc31d173e15c43ca882b04861f5a15ec8ed083d0ace2bf8b2a856311ac1f28b6c854b1c3c3a5850f0bf20ce41d842378fca1e1c3e482370f3d088e2a980d502a6088a146c92b11d50a2e2e387e4850f0ae4553426d80820222135c509161507b6480886103d9090e2d8824284cf13f458540818866185c0a986a10c3e0dcc30e808084b310fc2f9424d8ac20032121c269044a0bbc15942378b062102091c4dd0245060e12e818280b708cc02d421f81ee1bca05dc4b5082902b605885f68127031c049400b815a002a058c0b10015) (ReplayFast.packedGroup 6 0x1114077879d0f461d9c21482de81df03bc3b8876b05de2a42077c46f0096047431e87cc804f11bc0728749112217d40fb8177097a03bc0134153844a0bbc12e889c818706c440140b78e620652026c8f5043900fe2d287ea803f0fbc00f803f00e21f8201fc01f09f21f8c23c803f0eb61d2c2fc84af07be1bd4229838f0bfa071c22a80c3003e143405b8153007e1d7438d86e30eb61f8c25783df088a007c2fa83ef08f20fd421285e5009a1f9c3f58787098616c4194853482a700fc3ae86e30eb60f7c00f87e308f20fbc2fa854f02a60fd42128a310bca0134153814903b9054e23c874b0bf212bc1ef86f508a60e3c2fe81c708aa030c28680b7864e0d1201fc7e3095e00fc305815304c900fe27c801f803e00fc3f080b70fc612bc1ef830b08f207bc3ae875b0e961bd42fc85fd08a611541c780c3038e192435a8655141e089416141ef8fc612bc30581538c3e0bda05bc7e3007e1f8400f861f08f202dc1ef87eb0fca1e7c2bf822516d902de25783df07de11e404981530c1e0b943f580b70e921b0422a80a3108e0f520a9c75b0e9602dc3f54047855a251c056403f87de00340c487b5008e054c04980c1007d054e00f83ef001a06243da879f008e019c3f18aa50e9e1a544f881ef0b220a9c3b640478fca0fbc0c487b5003e1f8c23c875b0e9617e42bf81530c3e011a0a9c00d01261faa00fc7e307de11e40a983670fc2062410f8a670eaa1d2c462863b0312299c3da800d0bea1f243ef822d164e1db421c889d04ba007c3cf436784ca054e23c875b0e96087c0a987e0843f0fbc2fe800d031232bc0498b6882a70fbc23c875b0e9617f425787e50ab61f243f582b916ee1e7c3da80930bea0fbc23c875b0e9612bc22285fd05421d8438486ef0f921f9c15c8937043e1e7c3b687df02a609ec002409787de045c234867f02d6025a1b2c6190fd90246048830e86b31c7c329845103490d5e28082ac81071074210810901050d561638064851b0a345104187830e24c21a6c3850ad50c962a086f70c96194433883bb0e321cb4392811b064a1bec4d782d104220292041c0831136333a1a1c5710e461d3c4fc84490bf10c862988b2d172906d640d881f0f1e0c846174195836a1e1a0c9ca4d05fe16c40ca40bd893e18e424e89970922216c05e848c814b16b44fc855d0b02176c052834281a725cc26c40078afe084c55c4005848e0914528829d03262a040698005000e023a0ddcaf70376261219bc28104b1025627f815d14320cdc007809516ad0cde0ae855104f213e40f843338eda1f7c3f1855f0f910c0e255846114110bde3f585b10fcd0886110876c84ef0bdc35841bb892e06ea124c9f1148628820afc43f04f6057a110c42b17b9018603089970c0a0882064c01b0191088613b8bc684372c2c20241cd86761dda0dfc07d114a186c14141b1837e203a097c79d04421e8a085c775100201cc47341018202151c39e41018f2e150c41640b58eda1f8c3e481010fbd02ae030827702ba0922013c8df0f09002609780ab001202d401381b1021617320d8c0b501560cdc232413d99e60ccc5e1412f8a0e02aa056c28b0bf102ae05a80ab08be124469681cd060a02b40d58193059a0a84181810705ca119c4ce85091886010c3f685fd0e922244307821b04d2047447087a6815702b408581091a2e02ac55e40ad816a00a4097810b053e04f405640ab816a0a640e6837f036202ac00e433f89f62f32184c4fd09fe0c2219dc7d302022062022c3e5160e1bdc32a83010dd61c143ad88b300890ca637a874b115625742fc85fd08aa114c2c3858501860ca41dc8a368647014c3cf431d9412243c3ae84b30ca90ade10c87de822b0adc08a422782fa130c1134317904e185c41442df85de01cc52b80e30f490b5e4988786814f029c41142af82da1e1a134c80b01da1e8a117c79301ee1e42113c83102da2e84305413182f612f4098881481b3355c06c817b020203f2110c1010ecd086e3e884b50f9908663b681010f9107de3d1878b0f9a164c40541dd8f3e1fb43c385930f9105de3d483690fa61e442c58828814f1eac3c98177105d0116053899b008903be23783df0afe0b5c2fc874911221b0448d80ef08a9073e1178220837b0b7c3d34193804e07da062c0c50eb61d2c00088770303039410c8843002903962e885f8818b233c0c489b8816f156c3f2405d8e1a1d2428885fb027e0a845f64033850201843a18b050ac2101c0e7821a803f024c31140158fea11bc407401384fa27aa000c05d0026000430f87c880271d2c0098c850fd5004e3a582af0002004c3ec87d313a61a02009c7e3003e198c27d80150e960abc2fe8467050a223c00985510fc2089c3498b550ada0c5c20486a91342028c5e6401f8bea005411980c509f20be40338013056602dc2e0828d100500563a5801f001a017400a8033154a031627c881880670174019874b190a187c2fa8cb712a90056019801f0e9603146428014818b28a4006405d8c4200ce00087c8803f00043a5801f0f9e18842fa88ab12a9007e3ee874b055e2a9a00ac61f0ff50006354874b044e2104174896711a6007c00a850d051600cc2808001001a0c743f84001844e1d2c4b388410d520ba400f80150a1a0a2c01986930e6a234c062839b037a08cc1428001088a017437e84dd0941)))) (q (q (ReplayFast.packedGroup 6 0x141c42987e109f600f414982e50c36316c14d861f09ca00d40bd40718a1201c2064c1911aad01c62838135034e033417280c90ad20a7408380710542140430b861910b618141ce81ed181610241b982db0eba010c34c812e820f03242b4829d00e2216c302839d15ed032611e8135099601c46a68997019200b408388f318ea165c27082910ad503260fc814310ba15aa038c1350996140427d81a7019a0b943f681ff019207bc219899d00e107be3f0859105b62a8c2358d09025d032602a81ed1886032408381ef06bd07fe0ff87ec847b140409a81a7019a0b942d5856715420a744ce810711e60cc415080550c2e1fb430e87e105b611ac5a341358a0e0c64066861b060a02640d384fb053a14040d585630ad2159c09a8c4303c208f414d8086847b10fc310834f0eb107861158087087e07840f6422b88660fea09ac7e105ca31d463c8055003a04d41e083c704562e9c1fe823598f6134a115c3ad07fe31ec114c62109a504d6441821f09ca03f409a817a843f0f5c4a141a78a0e069c163826b18b5076621d84f6834f141c28484fb04d6310c08381a7154207640d582910989076614e856b110a0b3a0d3c569053a0b3c1cf839d0811033600481a7060e03340fc829d059e0dfc5b341a7813208d42478bad059630a2066c509019a1fb400482e509960c1c55081a708be118c1c184fb03da14040ec81ff806e187427241d9801206ec26c41a78a1203343f68467090e2eb40a18501054207642fe81a70e92115c448860f0b2210cc573841c827715442a9854d027507be07082e283db10fc17a41c98fda185c0808317104615143c841c78e9626ea031c54300c506e63ae87610dda1c24075889883631d3c3a986ed0e122b5444c41a193761d3c3f587110d5e1fa20c1c9bb0bf61e9c15c87d080c70a9403141818c3a00e20bbcae50eb61d7c3a58731108234820b8c6851a810586283856300160a72098c0b70fd504b600a87ec823f207c3e888190f4e1fa4318878e822304441798310816f02dc3af411d89e221fc288844d06ea04a430a81b9039e1a1a01ac225160d00c601a8030822715b4233860681ff0b1c125824704e20582077c6090ce5039e33780e681db0ae40c18225025903964d28321072219e41e940cf80461e02066c4910a0e0722062c40906960d241658bb109fe30ea060c553066d027e0b882eb04a1025601b85f50f920ae4002847b04b6023c04a84ab0b22107c0dd806d08ce25da04ac005006e1f2415c808f047e1d743ad86950e96259c233840500862cc2047c00d0ede05cc5ac4071805a135c20f818512e2101420380cd0285018e38c875b00c5012e38e871b0ebe0d0c67340378f92187401b8662809300e40bd403789f6005401b86a50c3a0ae4025877d0e2a0122025c2b9002a187401b86a500960ab4067404b99ca1dec024c6350a5900fe000851e806f005430e80230f6a00dc01dc43b090e263c19f8a9309fe214a01bc0150c3a0ae421d82330bea1f84013846712ce0e043a584bd02a607da013c0ed0086101200ac7dd000b007c1f780e50076188401b8049002a14040068004802b007c07282ad004e00ec13d83ef002a00fc00680df0a0a140c0478572807f007c01d80e5006e01c43f040158516007c07282ad007600dc31083ef0fa62e0c3da8189002a0684023403b803e025402587e107de06243da85010092037c01d80e5055a0a2c310803e809701243f2801f00920254280828b173a0394156874911222b943aa863b0ea21cc426e88f70c42012a01dc01f01ca025428082ad00920a2c01383ef0a7e23d4449803b086e1f845ce80710e92209c41281a113b1025602480e50cc5012627c801f0c420122038c071047a2e72038c74911222b943ef404b8f920394013801f0cc62bec47a84dd0eda1fac3c3857f042609bc4d185df022616e42db804b06820f4c36c86db0c9a21541798b92809711bc5874005800a1f7a018c03104a500163f0846f003e1104013827b0be6039425e81ff000a1d6c0ab8ace800b11bc1f7874b0dea2a9c0a082a1014600141228143013e0a62024c0e50fd60fbc00687e108de009c072809509f603fa013c01f0c42007c30e879f00e201242fa83ef003e1fac0258441006e03040c487e10302009c3a4828111222a14098890e8183007c02480710f3e012c01b84410bea0fbc3da8c2300020a043ad8a8513e60034098404b87de1fac06085f507de007c3f08181009603ba038c79f00e201242fa83ef003e039401b87eb055a0312072c61d003d01c602483ef003e01c407787e1031200ec08e87b480e3012400f83ef0c3a01c423787e1031200ec61140718f3e007c3f580e500971d2c21b81530f91012600f80710fc211bc025861d006e18843f5837309f213ec156811f0e92224429680490165047e4ae8c028097007c30e80710fc205dc025811e82ef007c31085c301dd012e0bb81b100e213e402541b180e21f8423785f5003e10942f9862101de0a040ee417780e21f84237801f0bea154431081dc823f1f8423785f5003e18840fb404b8fd600443f0846f0bea007c3cf87e70b6207b425d876d03ba01b408f40498eda11bc1ef804b0f920ae41438049168e17843a78751045608a417882f3097e1b8c392883d07f218a419387eb17961fa208ec61d198901c61f7807081df) (q (ReplayFast.packedGroup 6 0x16203cc029008202d2035c0290082186403e84f900af0dcc0018617055a00bc467875d0d3e042c097822500ae1d8c31d875b0c861bb434a87e101860aac112880710121f343b8887f034a0bbc0d1811514b607941b8405f840e2002014c7dd000a1fb430d87c90fba00143f6861700060ab402981890fc20f7c177860d0eba017c257802880bf1f7400287ed0c2e014c1b287eb0e22017c00184f90b51017e3ee80050fda186c3e4854d0fba00143f6861b06ca1f8c0c480050fda185c0298003055a0bbc30687610e121f841ef8469095e24dc02f81f519ee1d9a00dc17106b21c32005c01506c9000e0018365000a002c3ee4019849e20f2001c003001604b2001c00b0312006430d80530c2e01fc00d8607000602743ae869f0fc2140407882250caa0f7c0ea83970905006e03f800b003601e4284861b00a6185c15082d50122141c280808f00d6243a047c5b5016101ae3ad86f50eba06243f0806b014605043d0808f0f9502c621c8bce80d71a7c371818900d6310c03688e701620754271879c81630bbc0ad812309290246150807f0016186c0298617013a13ec048409d8a02243a048c1890eba1d8c34a863b0fd602443ce87850fa6089412f872881230bbc0e0830f04261e0421681f480ff006430d80530c2e002c0c487e105fe12bc3d387d100fe181c001878f0486140440d407f8c36002c0c487e1095e1f4417780530f4e097411284c1097e185c17f81730542216c1c4807f0c1a1d743b186950c762964048407f8c2e002c0c4807e80f3006c20680190c36014c30b800b03121f8423380690c0e0a8442d838905de01e4307860d00ff14040c9407980d20bbc3ae87630d2a1a7c31d80790fe61e9c473817508e2089412e81a301ce0c4203cc7630c761d7434f869505de11b423487a1092a089412e81a30c6a08e408888550cbe01e2038c7e100d2237c3b1863b0eba1a7c34a82ef00e21e9c08584ef044a250412e831d0502059c09f830f0a9a257a038c7e1096601a423481f50f4101a63e584690fa1017e0c484b30f9200a60fa879e80370c8c014800b031212cc0fa801b0c3614043ea401b8016062430d80530f3e185c112801a8053002c0c48a08803714a418e40198a1221740b085968017006401485ab00d2142402f850709f6002c01e88530a02159c14b801b00e218645d382c9117e07fa038c46705422824038849d0be101c642d84a6803700a4284805f0a0e02c42e28501007a13ec00c81ed0812101421d834f003601c402980ff01b101c6284850703da017c01e8405001e00644298029016210ec50480690ace0a5c28085c509f62ea42f785eb0fce07c4113878680bf00a4034893a80af288c12a81990f99015607184ba803300a4034850900aa0064005893a803310cc3a6801700320d2419680570842107404e805f087a01fc1e484d680ab1424014806900aa0074115893b0a0e00f202ac50900d206ac02a80f51309015603489df05920b4c16681ab0036142427d81030a0201c2022c2690f9900a60348509019a041c0d7850709f614042b48135053200a40f680450436100c2028b0d074631e40dd836b0212142c18f822900a9042603485090a0200a428381ed019a01140dd836b080a31e463a84fb08062c341d181350ad2041c0d786190c36134c092805587960434016404580d21424283802903da04d414c80cd0a0204e42b484fb020e1f840d784330876003c022861700a6186c0e889ab060617bc0c5890f01e21d7411282dd0ca9011621980690a12033408385010a0e04d427d8055188609ac176804501c6187c0bd40e380e62a6a022c43b08661fb42c887e1084a011202ac43b08661fb42c880690a12033408387e10a021094283802903da04d427d81ab00da021c0848055108e0116022846b03ce1e9c112819080ab01540ab80e280ab1f340e188010372237a014c069026a0a6415085090a0213ec28380cd020e1f840d781ab08ce03844cb8ba7003a1fb41d38029005a0154621822b080e01b45c68591084a01140d885fc808b1fb42c887e100d20c2c423861f008906461f285e3082501166ab817b09ca08940224055819a06bc014802d00d2142408381ab132e04d414c80e1003a0e9c5d385010a0e09ac63c805507fa0bb418f810d118e134a014c0690a12033408381ab132e1fb409a829901c200745d38467054215a428084fb0a0e00a40c8804304d631e402a83fd034e220c10f84e501fa089432e41a7878e08d20c8c1e1188504d606685090a0215a42838107035e06ac005803d01620074016822b03222e9c1d28134832314242808507007a03340d5800b003a08ac0d780b1005a15a40838405081210ec1d1813586d6134c1e54107835e06ac00481e3175a00b41e28507187d03360348509019a040e2838632819b01a428480cd01eb141c01e829e819b03d406683ab073e15aa066c06901ea2ba406682cb052d03d620484fb09110336034801d117e140427d8bc101ea01c60ff84a680d301c414a81030a0e1424429803d001613ec0668aa101ea01a42cb849d09960d32034c0cd099601a207ac489081101a60668071052a141c2848853007a002c0818aa1026a1fb428084fb0526041c2b5856d110a00740eb824b03fe139407a8068826b163c2b584cb020f0e14197839f0811033603885090a02) (ReplayFast.packedGroup 6 0x15c00b8003055a007401e804d0fda014c08f802f0fc2006c0e484ad04062cdc2b780b680b3005c001801d007a006c0f5404d8006005c145802b007a007400d804d03d5015e015803d003a006c001801706ca07ac145804d8202051a015c03d003a005c00d800300560d940f5800519b100ae0c487e1003a006c00187eb009a1fb400287f90fee1e2401587f2809b1fac01e8003055a007400b80531a0e007400d800300a606243f083df037a06243f083df0036007400b85f50392014c01e800303d603c425781f5038900f601e84330097186c096403d8c36005c00d87ed000a166400b80390036005c6ab80031822168c3f682ad003a00f43f0804b0fd60acc1398091045e14fc07984e508ce2eb412f8bab044a23942fc81b700860c043a88a630e620b04104404b803606ec1e885170619007600b803500fa060400e8003008f02143f0803d80060ab43f6828b0036032200ec03d0036005c01a8181000601f43f6828b0866187c06086a106e61eb45cb80b3003a239422c87e108ce0db45668462807b00d403e87ed0866006c01e861f0182025201ec03500fa1fb400d80170302000c14582ad010a03243f040358fba00a600287ed0c36000c30b805303121f841ef801b0f920bbc3cf835b0a59007e3fd82bd0fe5005e00b81890fc2006c0018035003e0d94002861d0ff21fdc3c487fb03fa130c0258930803f00d40148017007a185c3f6801f0fb900f60c487e10036000c15684c3025a014c3cf87e7044a00f43fd879707be228201ec79f044a1f741ef81bd094a11a403d4035802e128c096402b857a25443a04029887215e200bc4fd09fe005a00ec01b0866000c00e82c50f9100765cb8214802f00a42198003005631e4202801d002e0384688401d805631e4115801d1a3600ac63c822b003a00d421984070b6a00f428c8433114a06fc1418621072500f6219840508ce006c001807d00261fb41c980370c3a2e5c0598b9f11c900d601585b518f2003c2198405080e08ac014801b000602e406b830d027a1b142e9831b03e614840c78282805710cc00d88c2805310cc00d84ff007a327c23b401b89f2006c02c803500060a2c3f683650c2e00bc30d82ad0aee1f8408f84af0c161d7438880290b120f943f581f500f100a6014800300360a2c3f6829b00521414219802b003615b430380590802140c05e804d037d00ae00d8029000613e414587ed10b6127401585eb008e2bdc1158505068e013629c8c7a808f00d40158003003613e414587ed0a7e185c0178059043900ae001801b09f20a2c3f6802910b6127430b82ad005e1f841b2803500b2186c08f84af0c161d8c31d875d0d2a1c442bb82a10056015c3f5825900f2096c177830f1832084c016c56f0f2900ae112843301b9006e27c801b0a9601ac0148003008e1f8400485050c3e00ac01688a509b2140c1cc402d8036140c01a861f00b20a0c01485ef0012000c282802b005a185c42981430c72142c586402b8056140c346404780d61f8c00d861f00b2006c30b87ed009a011c2a5803500520a0c3cf88a5044a0ac40fb404d80b2006c30b80470a9600d401482b303b9011e222801b0c2e1fb42a5806b00b200d401487bb08d61e9c3c782250296097c02382b30fa20bbc0654047888a01ac00d86170fda1eec02c846b0f4e00d43c7814b044a016c30f87d08037000c023802f0036016401a804c808f00d447a801b00d61fb42c880030b46016415680470c16119c3ae875f0e221cc404780650fc201fc0d0805e80cb016401480030012141404880650812083c04ecabb01a5024621f86970565006e00d87e10122016401a80290a0a058c001802f0b460024219815900762aec0c2813d0842085c1b18bad1876100a048c01b0fc201ac00180ae811f23d40ca87e90f5e099c413401b800601ac02c8035011e1fb40d088f5103a207c3d3878f103216a4112801a811f000c156806b00b200d447a861b023e12bc098860a80ff1ebc404882702ca1e5a035c4f90052060403587e100061874156836500b200d431088cf0b121fac3ae81770e221e7403cc785106a1f5a035c0290006121c300898e80cb140c61d40598052000c02987ed00b210ec03580650fc21b3c465406b89f20a2a032c4f900b218743f58059050a000c01a823300a61fb4014861d0c420ab40328baf0eb61d2c3af8731171611cc23a807905de1d7438888f5088a119c03f87630c76190c04481a900d6248460c811d0f2901e63eb87d300f2242203fc00300b2188430e8baf0eb61d2c27c80530fda2f9c02c80290c42187401c82e1117210ec14c810515de101203cc7850fb220e405f86b280d7177418a83cd021e0762032c4bd0fbe00a403f805980520164163827500c9016602987ed009e188a01ac029006a014c57d843b018e09e41aa8622806b13e401a405580061fb42c882ad0c161d6c3a587e100aa201c40481e712b901562128054806b00a401a854d04fa2294001861b0fda18842c8861f055a182c3ad874b150a109402c80ad0fc201540f3403580d600d4014807900ff187427c803880f300a431184f9044500ee219852e806b13e403c800300521874156803b119e1d6c321874b0fc210ec03587ed00820a2c05685fb08ce0a84202804315760bb4022829d05ca065c01a855d0f5900ee01480030076))) (q (q (ReplayFast.packedGroup 6 0x35543e486170fda000c09987b48007009c30f801700521644004801b00060ab4673875d0e361fac0e5800f103622ec617400f805200ac3f680270006005c00d859119ce1d6c3a5801d13b6007c3ae82bf0026119c23e800f08d61f8400a80c5008600b43b6827f087e035a016c6ed0d3e1a54112808b085601cc13081210442095411d864506560fa4093862c802b00ac3f68003002e006c01480270b22339c3ad874b003a0afc00f875d0d3e002411285a3045e1954048825f07d20f9c07e80730c8a09540b4862c801f004c233802900561fb400180170036009c2c88ce70eb61d2c00f875d0d3e007417280990b9e003c3f08973052a0a4c18485a3012203f2009c02900561fb400180170b22272c3f4400f805200ac3f68003002e006c2c88ce70eb61d2c15e87e8801300543e4804b005200741198015002e000c009843f001e00ac3e4827d0c3e0154004808502761d1427f8bad187a2eb4204809d1a6d00ae00a8ac6802700540098ac70fd9004e00a801b0bea1f2400981de803b0074014c621004d007600e861f004f00543e4401d802a1f2419180030f3e195c00e815d008d007e002800303121fe400f87f0803b000c00b801b0b2206b200ac015003a00a200ac01d03121f8400b84b3002a143400d80030ff21fdc01585f50c2e014c1b282ad0ff61e843f984e9004d00ae00e801b002a14342cc8003002a1fb400e801b0ff2062400b81fd05f62df430e88aa803b00b400e80c1002e00ac18580b4805b000c00a850d00360672015c61d003b0054286801b01f6005c3ef8015003a1434001802b010a1fac2a0802d0fc20ab41f7801707ca00d43f68591007a017446d87e3044210fc019403d87ca150418581830e9e1d443a487110e361954398872502361b04288897b09ce26bc1128b2d05a2039405287ac806b00542868003005602143f083e5003a1fac2a0802d055a0a140298035103a1e9c11286550dee192c32887230e5e1a7438c811b06ba15741088a8d135e29540cf403580a600542868003005602143f083e50fd600b4156801d07de1fa4013879e805b1fac00a800302a900ae00182ad003a006c00a850d0616005c08080350056304401780530fc216242bb83e5044a22840168796806b0d441b2402b803600540808003055a06d43f5801d002a00ac07b87ec8057000c00a801d002e27d43c5879507de00bc02987e10f020f94013c2250649006630b812c802b0c2c00d8017000600543f683650c2e00bc00c831d002a1fb40298d268033005c00d8003002a0d9417787ed0c2e302c3b1863b0eba1c6c34f802f0fd628243f082ad06460894575851b04ba00644028803100e20040e5809f02de0454352877113ce296c08b806f05420ad447f89fd08b2044c33d401d80361f9a00cc003002a1fb401787e10036005c1b282ef0c2e302c3ad83e50646089437b401585de0c2c00e875d0eb61d8c34a869f0e9618ec00c8015005600d4112896704ba0ae454f8aeb16c6068c07684670c6a05bc5378151004e03bc54c403580060a2c177830b002e006c3d58b9f0c3a1e9c09786a50f020704693886680570c2c177801d0eba006400a80030516057c00d8017001e109c01582ad098600f405a402b80060064145830b002a057c00b861d0169006618582ef003a1d6c3a5875d0e36001400d801700060064420802b006a06243f887f90fee1fbc2fc85fb160e26bc22c8475057608c447f40358fca0c2c177801d0eb61d2c420802b00321d7401a879f007b10ec38d801b14320b5c3f3403586160bbc00e875b0e96210401580190eba005c01a815f016900d638d830b002e006c3d587a7126204bc35287808057001400b801b00060ab40fe8bf3172e18740bc815f0232071c3f0800909fe021c27e83b6803b006c00b80030a5a144c30e859080331d6c3a5800505de006c00b80030bf217ec06882bb003206240fe87f10ff21fbc22c847306ea2c1c0e7864480331d6c3a585fb0bf20a8423388410eba0c2c00b879f10960064212843b0b2200741238179039a200a00ec0170036096c13c87df0dda1a7c1778bdd0416179c3b288670ef1006629f85f304f2212c00c8a9309fe086a00cc0170036000c40181eb0eee187419d40178036000c00b801d0056185c3f6828b006a10cc01e80190fa62fcc607879110460bbc131853f02da239430682c5114a1874233875d0f5209ec3dd89850e3609040d985368033005c00e801b11e20074001802b00360134674803d00ae1f54131882b0b7a16fc65c8617002e029c3f6803508660a2c152869d0d761d6c44e8bb7041a144c11884ab11062f0c0368257003218dc3a885f908ce261457b8b0508690066288850f02fe0c5451d80e90031015e00e80030056006c0268ce9007a00d400b86170fda0a2c2dd816d0a861f5c67282a504c61a743ad825714860d4a026c03d006a000c00b802b0c2e1fb4145801d009a015c3eb80630f09015e026802b0c2e1fb401a84330006005c145801b003a0bbc59e820311ca183422c84670eba1d6c1c68af7004e1c443a58643067217ec58e855d0a2a0344094814e809b00ac30b87ed007a00d42198003002e0a2c00d801d014e32e44728467160a06ea01ec61f005700ac219803d00060ab400e8017003601343f681c900a6016402b87d50f3a061c3c2405780b2) (ReplayFast.packedGroup 6 0xc3da8a4900ce1f9a006c0030f6a1e7c002861b0fda00043ad869d000e1f7c12d8248801718840024007800a001c2b24009800a000c3da826d1151001e25a800500061ed4003861b0fda187c17c860f0eb600043cf826d011202ac377400780061ed411684b5000a187c00b876d0fd601cc003861b0fda0be430780bb0eba1d6c34f86ed0e961aa45c7841307d20f9c32d86470cca1b24304816f02560d8414780210151001e00187b51b4e03aa002c7c900061ed4173800b000a001c004875d18160d5c4b2400980161f7c009801b04ba000c3da82a30d2a260c0a282e70d3e00245b982390062288c007801102fa002c00384b5002a23ac3ad87630c760454006801907de26341f38a10801b004c12e80030f6a0b9c0078005054623ac3b1863b061e0814481810f0d2a006c4c1814d0d3e2a340048b73144607a43f5811513fa12d40b38a2100da04fc11c80430022002c003828101360634212843f0a9a0cd4006807080371f9400187b5003627c400e875c8037002c00d401d80260974004800316e61a7c51181670d2a00743da82a305ce0044005800713e2106c3b180230c762b5a00ec00f0026097400187b505460b9c008817d00122dcc25a88eb051a1d743ad876300ee01d449786950d52000431d816703d20a243f6830f02560814011801f0fc20f9400b86ed0039006647587630c76097415181e90eba1bb4146807500ee0b9c00c8bd707ba0072011c55100061ed4140818d027e260a00fc4fb005d007639b80248017000c005801d0a5200343f0800916e6003c25789f30eba105c32a401d8fce00443e480090f3e000c3da800f0016299c16c80510fb9002e3e48005000e002c03e86228017000c3da801d0a520024002800f038203c400582a30dca1faa00ec7e709f2004c004800316e61ed4151825d003a08e4021829a803b000c3da86911122212412440198f96365c3f7401585d228b2009c0090f3d001600187b50012001c21780070c2e1fb400280030f6a002400987a10f96000417486bb0eb617fc56585910872054a009c0130082000c30b87ed010200a2009c0030c2e1fb4004800f003200440608b7306e600a421983db012a2d92008c0070012000c5fc4009802a002400684170fc2001c00187b502d6283a004c009000e036c21f8011004600ca004c015001209e4015801d0026007a00ec02b0012005400380030f6a185c35080d50fda074c00680050f9605cc5bb401b800e1642004c015003600b400e8009000e000c2c8802717e9007600e802d80061ed411681a9003600bc00a8617055a001c53380f9055e066a00dc7c9002a006c016800d0fc21db401a800f000e025a01ac02d0fb9007e00687e1001e001c00187b5003e12bc2f2846900d21dbc1748117026e08da00fc00f001a1f8425785e500060ddc00f8760805b006c01684fb0a120f8c01d402d803600ae15b800e8053001c00183330f69009e3f6800f00061ed43b1863b0f0e1db433387c8803f1c2419e401b89f6000c3da8015001e006c12687e1095e007c0118417141d008e0308cf8803f09ec00387ed08f6001421f87dc8037006c00187b5000e005400f87ed000a16444f9875b0e96022400687cb115622b200fc00314ce005400d80070c2e028200dc015029200242aa4015802a185c1ab84f9002a185c3f5801b00061ed400f814905b214fc422875f0e6206542808558803f0054280802f0fc2007c00785e500061ed425787dd08d20cf40118702803f140400187b5002a006c03e8617001e00bc3f084af003e1cac011c89111fa1f2200fc8f50ab2065200dc01b0fbd005600a801d800e188a00dc01b081a0074259800f096a000c50787b4803b006c04980070c461404017401b84da0864007401788561db200ac04f0fd9004e003807d086611ea007c0070fc5002e00187b5045a1ae41ed8891001a076a004c6170fda00143ee8009000f002c30e8007001e00541b280030f6a10ec0098b7314ce1a941b98017113a00043cf4013800e003c00a843b0006004c542804114ce096c01c801786ca000c65785f50f6a1f343d18771008a000446e808d12b5005621d83650bea2bec50c8048801f0d942fa843b000e003c50c8afb0ddd003e003843b06ca000c3da800f00262a140208a6716e6096c00a80410876137c06f400f800e0d9400187b50d4a299c5b98373001e00563f08acf0eba1d6c34f800110d21d9a007c43b0006232c189898e800f000c3da80230f3e003c3e480070f0e1fac0af840d00061ed41b282a905d206a4116870b0d7a1a7c27c82fc801f003c3e4843b00061ed41b287eb002a1e2c3c0800102a5005600187b506ca1f2401f879e801f001c0af80030f6a1f2417481a9045a00543cb8809001e0ab407c84f911690056003843b00061ed4116815f03520d943e482a905d200543c5800f113a34743ca401580061ed4116800702be06a41b287c905521c2c38083db09f22012003c7c90fd6005401c80030f6a0d9417482a9002e1f8400d878b000e200a00dc2a905d212f45678b790ec615fc31d81fa802f000c21d88cb090e33344c740158f92000c3da8263019e02240d4401386ca17d401b84e4801f187427d80388013000c3da8009001e06a2004c0030f6a0024007c089085d002630b80030f6a08b421982f9113a1d2c1ed81bb08ce)) (q (ReplayFast.packedGroup 1 0x2292001c0070fbe00140008275114a187c00584330c3609dc2a680090a72020a000c0070fbe001400187b50f3e186c30f87ed0fd600043ad800d114a) (ReplayFast.packedGroup 0 0x50096001c3ef80050002187c30d80030dde10cc00282750402))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825355 : (runProg 6 (evenMask 217) (s1825355,get4 s1825355 0) p1825355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h36 h58 h59 h60 h61 h63 h64 h91 h100 h105 h113 h122 h123 h125 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u27 := (R (R (R Z4065 u36 36) u91 91) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have good : Claims4 f s1825355 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4124,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1156 71),Z2161,(R u128 Z3198 128)⟩,⟨Z513,(R u124 Z1421 124),Z2346,Z3515⟩,⟨(R u71 Z723 71),(R u63 (R u27 Z1553 27) 63),(R u121 (R u113 Z2525 113) 121),Z3756⟩,⟨Z953,Z1892,Z2765,Z4032⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4145,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1210 u72 72),(R (R Z2220 u105 105) u123 123),(R u128 (R u124 Z3309 124) 128)⟩,⟨Z579,Z1481,Z2376,Z3577⟩,⟨(R Z787 u72 72),Z1634,(R u113 Z2577 113),Z3803⟩,⟨(R Z1027 u5 5),(R u70 Z1941 70),Z2797,Z4052⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1307,(R u124 Z2268 124),Z3372⟩,⟨(R u6 Z638 6),Z1500,(R u63 Z2398 63),Z3620⟩,⟨Z847,Z1710,Z2648,Z3854⟩,⟨(R u6 Z1071 6),(R u71 Z1993 71),(R u63 Z2823 63),Z4084⟩⟩,⟨⟨Z463,(R u27 Z1378 27),(R Z2326 u125 125),Z3425⟩,⟨(R u70 Z679 70),Z1531,(R Z2456 u64 64),Z3708⟩,⟨(R Z894 u66 66),(R (R Z1769 u3 3) u36 36),(R u113 Z2732 113),Z3885⟩,⟨(R u7 Z1118 7),(R u57 Z2072 57),(R u128 Z2894 128),(R (R Z4104 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4128,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1170,(R (R Z2168 u105 105) u122 122),(R u63 Z3231 63)⟩,⟨(R (R Z526 u67 67) u91 91),(R Z1450 u61 61),Z2357,Z3522⟩,⟨(R u71 Z730 71),(R (R Z1586 u91 91) u127 127),(R u121 (R u113 Z2532 113) 121),Z3762⟩,⟨Z996,Z1905,Z2770,Z4037⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4151,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1225 57),Z2227,Z3319⟩,⟨(R Z602 u5 5),Z1485,Z2381,Z3591⟩,⟨(R u1 Z798 1),(R u1 Z1653 1),Z2594,Z3823⟩,⟨Z1035,(R u70 Z1950 70),Z2805,Z4056⟩⟩,⟨⟨Z433,(R (R Z1319 u89 89) u122 122),Z2278,Z3378⟩,⟨(R u6 Z647 6),Z1509,Z2410,Z3642⟩,⟨Z858,Z1727,(R u124 Z2675 124),Z3873⟩,⟨(R u70 Z1086 70),(R u71 Z2004 71),Z2838,(R (R Z4090 u36 36) u100 100)⟩⟩,⟨⟨(R Z472 u66 66),Z1386,Z2330,Z3445⟩,⟨(R u7 Z694 7),(R u63 Z1538 63),(R Z2461 u64 64),Z3716⟩,⟨(R u27 Z900 27),(R (R Z1795 u67 67) u100 100),(R u113 Z2745 113),Z4018⟩,⟨(R u7 Z1127 7),(R u57 Z2080 57),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),(R (R Z4108 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4134,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,Z1178,(R Z2191 u59 59),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨Z553,Z1456,Z2361,Z3563⟩,⟨Z749,(R Z1610 u64 64),(R (R Z2563 u49 49) u58 58),Z3778⟩,⟨Z1001,(R u6 Z1918 6),Z2783,Z4041⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4158,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 (R u27 Z1232 27) 57),Z2250,Z3328⟩,⟨Z618,Z1490,Z2386,Z3598⟩,⟨(R Z814 u49 49),(R u113 (R u65 Z1676 65) 113),(R (R Z2616 u49 49) u59 59),Z3829⟩,⟨Z1048,(R u7 Z1962 7),(R u63 Z2811 63),Z4061⟩⟩,⟨⟨(R Z443 u2 2),(R (R u27 Z1344 27) u59 59),Z2287,Z3385⟩,⟨(R u6 Z653 6),Z1514,Z2421,Z3661⟩,⟨(R Z868 u2 2),(R (R Z1743 u66 66) u100 100),(R u124 Z2688 124),Z3877⟩,⟨(R u70 Z1097 70),Z2025,(R Z2856 u127 127),Z4094⟩⟩,⟨⟨(R u27 Z480 27),Z1412,Z2336,Z3486⟩,⟨(R u7 Z701 7),(R u63 Z1543 63),(R u128 Z2471 128),Z3722⟩,⟨(R u27 Z916 27),Z1860,Z2755,Z4022⟩,⟨(R u71 Z1142 71),Z2124,(R u124 Z3098 124),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4140,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1194,Z2203,(R u128 (R u124 Z3302 124) 128)⟩,⟨Z575,(R (R Z1477 u89 89) u125 125),Z2366,Z3570⟩,⟨(R Z760 u8 8),(R u128 Z1617 128),(R u113 Z2570 113),Z3786⟩,⟨Z1013,(R u6 Z1924 6),Z2792,Z4046⟩⟩,⟨⟨(R u1 Z383 1),(R Z1292 u58 58),(R u124 Z2259 124),Z3337⟩,⟨(R Z627 u69 69),Z1494,(R u63 Z2390 63),Z3614⟩,⟨(R u65 Z830 65),Z1693,(R u113 Z2623 113),Z3837⟩,⟨(R u6 Z1060 6),(R u7 Z1971 7),(R u63 Z2815 63),Z4080⟩⟩,⟨⟨Z454,(R (R u27 Z1348 27) u59 59),Z2306,Z3412⟩,⟨(R u70 Z670 70),Z1519,(R Z2433 u127 127),Z3689⟩,⟨Z882,Z1757,Z2703,Z3881⟩,⟨(R u70 Z1103 70),(R (R Z2060 u72 72) u100 100),(R Z2880 u64 64),Z4098⟩⟩,⟨⟨(R Z496 u3 3),(R u124 Z1416 124),Z2341,Z3496⟩,⟨(R u71 Z714 71),(R u63 (R u27 Z1547 27) 63),(R u121 (R u113 Z2516 113) 121),Z3737⟩,⟨Z931,(R Z1875 u5 5),Z2760,Z4026⟩,⟨(R u71 Z1150 71),(R Z2142 u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4125,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1158,(R (R Z2164 u105 105) u122 122),(R u128 Z3199 128)⟩,⟨(R (R Z521 u67 67) u91 91),(R Z1422 u91 91),Z2348,Z3517⟩,⟨(R u71 Z726 71),Z1562,(R u121 (R u113 Z2528 113) 121),Z3758⟩,⟨Z966,Z1895,Z2766,Z4034⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4147,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1213 u72 72),(R (R Z2222 u105 105) u123 123),(R u128 (R Z3314 u127 127) 128)⟩,⟨Z580,Z1482,Z2377,Z3578⟩,⟨(R Z789 u72 72),Z1640,Z2579,Z3805⟩,⟨(R Z1028 u5 5),(R u70 Z1944 70),Z2800,Z4053⟩⟩,⟨⟨Z421,Z1312,(R Z2271 u100 100),Z3373⟩,⟨(R u6 Z641 6),Z1502,(R u63 Z2399 63),Z3632⟩,⟨Z849,(R (R Z1715 u2 2) u36 36),Z2651,Z3861⟩,⟨(R u6 Z1073 6),(R u71 Z1997 71),(R u63 Z2824 63),Z4085⟩⟩,⟨⟨Z466,(R u27 Z1380 27),(R (R Z2327 u105 105) u125 125),Z3434⟩,⟨Z686,Z1533,(R Z2458 u64 64),Z3710⟩,⟨(R Z895 u66 66),Z1786,(R u113 Z2733 113),Z3886⟩,⟨(R u7 Z1120 7),(R u57 Z2074 57),(R u128 Z2902 128),(R (R Z4105 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4130,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1172,(R Z2169 u122 122),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z527,(R Z1451 u61 61),Z2358,Z3524⟩,⟨(R u71 Z732 71),Z1587,(R u113 Z2537 113),Z3763⟩,⟨Z998,(R u6 Z1912 6),Z2771,Z4038⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4153,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1226 57),Z2230,Z3320⟩,⟨Z610,Z1486,Z2382,Z3593⟩,⟨(R u1 Z804 1),(R u1 Z1655 1),Z2600,Z3826⟩,⟨Z1039,(R u70 Z1951 70),Z2806,Z4057⟩⟩,⟨⟨Z437,(R (R Z1320 u89 89) u122 122),Z2280,Z3380⟩,⟨(R u6 Z648 6),Z1510,Z2412,Z3644⟩,⟨Z860,Z1736,(R u124 Z2678 124),Z3874⟩,⟨(R u70 Z1089 70),Z2005,Z2839,Z4091⟩⟩,⟨⟨(R Z473 u66 66),Z1387,Z2332,Z3446⟩,⟨(R u7 Z695 7),(R u27 Z1539 27),(R u128 Z2464 128),Z3718⟩,⟨Z905,(R (R Z1796 u67 67) u100 100),(R Z2750 u125 125),Z4019⟩,⟨(R u7 Z1129 7),(R u57 Z2081 57),(R u128 (R u124 Z3095 124) 128),(R (R Z4109 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4135,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1181,(R Z2193 u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z562,Z1457,Z2362,Z3564⟩,⟨Z751,(R Z1611 u64 64),(R (R Z2565 u49 49) u58 58),Z3780⟩,⟨Z1002,(R u6 Z1920 6),Z2784,Z4042⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4160,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1269,(R u124 Z2252 124),Z3331⟩,⟨Z619,Z1491,Z2387,Z3602⟩,⟨(R u65 Z821 65),(R u65 Z1679 65),(R (R Z2618 u49 49) u59 59),Z3830⟩,⟨(R Z1051 u69 69),(R u7 Z1965 7),Z2812,Z4077⟩⟩,⟨⟨Z450,(R (R u27 Z1345 27) u59 59),(R Z2297 u61 61),Z3386⟩,⟨(R u70 Z664 70),Z1516,(R Z2429 u127 127),Z3663⟩,⟨Z873,(R Z1744 u66 66),(R u124 Z2691 124),Z3878⟩,⟨(R u70 Z1099 70),(R (R Z2033 u8 8) u36 36),(R Z2857 u127 127),Z4095⟩⟩,⟨⟨(R u27 Z484 27),Z1413,Z2337,Z3488⟩,⟨(R u7 Z703 7),(R u63 Z1544 63),(R u128 Z2473 128),Z3729⟩,⟨(R Z921 u3 3),Z1866,Z2757,Z4023⟩,⟨(R u71 Z1144 71),Z2126,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4141,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1196,Z2214,(R u128 (R u124 Z3303 124) 128)⟩,⟨Z576,(R Z1478 u125 125),Z2368,Z3572⟩,⟨(R Z761 u8 8),(R u128 Z1620 128),(R u113 Z2571 113),Z3787⟩,⟨Z1019,(R u6 Z1925 6),Z2793,Z4049⟩⟩,⟨⟨(R u65 Z396 65),(R Z1293 u58 58),(R u124 Z2261 124),Z3339⟩,⟨(R Z628 u69 69),Z1496,(R u63 Z2392 63),Z3615⟩,⟨(R u113 (R u65 Z834 65) 113),Z1698,(R u113 Z2636 113),Z3839⟩,⟨(R u6 Z1063 6),(R u7 Z1976 7),(R u63 Z2817 63),Z4081⟩⟩,⟨⟨Z457,Z1375,Z2317,Z3415⟩,⟨(R u70 Z674 70),Z1525,(R Z2434 u127 127),Z3690⟩,⟨Z884,Z1760,(R (R Z2721 u49 49) u61 61),Z3882⟩,⟨Z1105,(R (R Z2062 u72 72) u100 100),(R Z2881 u64 64),Z4100⟩⟩,⟨⟨Z501,(R u124 Z1417 124),Z2342,Z3498⟩,⟨(R u71 Z717 71),(R u63 Z1549 63),(R u121 (R u113 Z2519 113) 121),Z3739⟩,⟨(R (R Z950 u67 67) u91 91),Z1880,Z2761,Z4027⟩,⟨(R u71 Z1152 71),(R Z2143 u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4126,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1163,(R (R Z2166 u105 105) u122 122),(R u128 Z3200 128)⟩,⟨(R (R Z524 u67 67) u91 91),Z1428,Z2351,Z3519⟩,⟨(R u71 Z727 71),Z1563,(R u121 (R u113 Z2529 113) 121),Z3759⟩,⟨Z973,(R Z1900 u69 69),Z2767,Z4035⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4148,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 (R u27 Z1220 27) 57),Z2223,Z3317⟩,⟨Z590,Z1483,Z2378,Z3579⟩,⟨(R Z791 u72 72),(R u1 Z1644 1),Z2586,Z3806⟩,⟨Z1032,(R u70 Z1946 70),Z2801,Z4054⟩⟩,⟨⟨Z424,(R (R Z1317 u89 89) u122 122),Z2276,Z3375⟩,⟨(R u6 Z642 6),Z1505,(R u63 Z2401 63),Z3635⟩,⟨Z854,(R (R Z1716 u2 2) u36 36),Z2654,Z3866⟩,⟨(R u6 Z1074 6),(R u71 Z1999 71),Z2835,Z4086⟩⟩,⟨⟨(R Z468 u66 66),(R u27 Z1381 27),(R (R Z2328 u105 105) u125 125),Z3441⟩,⟨(R u7 Z688 7),Z1534,(R Z2459 u64 64),Z3712⟩,⟨(R Z896 u66 66),Z1789,Z2736,Z4015⟩,⟨(R u7 Z1122 7),(R u57 Z2076 57),Z2908,(R (R Z4106 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4132,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,Z1174,Z2170,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z528,(R Z1453 u61 61),Z2359,Z3525⟩,⟨Z735,Z1589,Z2541,Z3775⟩,⟨Z999,(R u6 Z1914 6),Z2776,Z4039⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4154,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 (R u27 Z1229 27) 57),Z2236,Z3321⟩,⟨Z612,Z1487,Z2383,Z3595⟩,⟨(R u1 Z806 1),(R u65 Z1670 65),Z2604,Z3827⟩,⟨Z1041,Z1952,Z2807,Z4058⟩⟩,⟨⟨Z440,(R Z1321 u122 122),Z2281,Z3382⟩,⟨(R u6 Z650 6),Z1512,Z2415,Z3645⟩,⟨Z863,(R (R Z1741 u66 66) u100 100),(R u124 Z2682 124),Z3875⟩,⟨(R u70 Z1091 70),Z2011,(R Z2853 u127 127),Z4092⟩⟩,⟨⟨Z474,Z1389,Z2333,Z3469⟩,⟨(R u7 Z697 7),(R u27 Z1540 27),(R u128 Z2467 128),Z3719⟩,⟨(R u27 Z907 27),Z1852,Z2753,(R (R Z4020 u36 36) u100 100)⟩,⟨(R u7 Z1130 7),(R u57 Z2083 57),(R u128 (R u124 Z3096 124) 128),(R (R Z4111 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4136,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1184 u8 8),(R Z2195 u59 59),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z568,Z1468,Z2363,Z3566⟩,⟨Z755,(R Z1612 u64 64),(R (R Z2566 u49 49) u58 58),Z3783⟩,⟨Z1003,(R u6 Z1921 6),Z2787,Z4043⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4163,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1275,Z2253,Z3333⟩,⟨Z622,Z1492,(R u63 Z2388 63),Z3603⟩,⟨(R u65 Z824 65),(R u113 (R u65 Z1682 65) 113),(R Z2619 u59 59),Z3833⟩,⟨(R Z1053 u69 69),(R u7 Z1967 7),Z2813,(R (R Z4078 u36 36) u100 100)⟩⟩,⟨⟨Z451,(R (R u27 Z1346 27) u59 59),(R Z2299 u61 61),Z3388⟩,⟨(R u70 Z667 70),Z1517,(R Z2431 u127 127),Z3665⟩,⟨Z876,(R (R Z1745 u66 66) u100 100),(R Z2696 u100 100),Z3879⟩,⟨(R u70 Z1100 70),(R (R Z2034 u8 8) u36 36),Z2859,Z4096⟩⟩,⟨⟨(R u27 Z490 27),(R u124 Z1414 124),Z2339,Z3491⟩,⟨(R u7 Z704 7),(R u27 Z1545 27),(R u128 Z2477 128),Z3733⟩,⟨Z925,Z1869,Z2758,Z4024⟩,⟨(R u71 Z1146 71),(R Z2138 u58 58),Z3158,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4142,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1200,(R (R Z2217 u105 105) u123 123),(R u128 (R u124 Z3307 124) 128)⟩,⟨Z577,(R (R Z1479 u89 89) u125 125),Z2372,Z3574⟩,⟨Z772,(R u128 Z1622 128),(R u113 Z2573 113),Z3789⟩,⟨Z1022,(R u70 Z1938 70),Z2794,Z4050⟩⟩,⟨⟨(R u65 Z399 65),(R Z1294 u58 58),Z2262,Z3341⟩,⟨(R Z631 u69 69),Z1497,(R u63 Z2394 63),Z3616⟩,⟨(R u113 (R u65 Z837 65) 113),Z1699,(R Z2645 u123 123),Z3840⟩,⟨(R u6 Z1067 6),(R u7 Z1977 7),(R u63 Z2820 63),Z4082⟩⟩,⟨⟨Z459,(R u27 Z1376 27),(R (R Z2323 u105 105) u125 125),Z3417⟩,⟨(R u70 Z676 70),Z1526,Z2435,Z3696⟩,⟨Z886,Z1763,(R (R Z2722 u49 49) u61 61),Z3883⟩,⟨(R u7 Z1113 7),(R u57 Z2067 57),(R Z2883 u64 64),(R (R Z4102 u36 36) u100 100)⟩⟩,⟨⟨Z504,(R u124 Z1419 124),Z2343,Z3500⟩,⟨(R u71 Z720 71),(R u63 Z1550 63),(R u121 (R u113 Z2522 113) 121),Z3746⟩,⟨Z951,Z1883,Z2762,Z4028⟩,⟨(R u71 Z1153 71),Z2156,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4127,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1168,(R (R Z2167 u105 105) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z525 u67 67) u91 91),Z1433,Z2356,Z3521⟩,⟨(R u71 Z729 71),(R (R Z1585 u91 91) u127 127),(R u121 (R u113 Z2531 113) 121),Z3760⟩,⟨Z993,(R Z1901 u69 69),Z2768,(R (R Z4036 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4149,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1223 57),Z2224,Z3318⟩,⟨(R Z601 u5 5),Z1484,Z2379,Z3589⟩,⟨(R u1 Z795 1),(R u1 Z1647 1),(R Z2593 u122 122),Z3816⟩,⟨Z1034,(R u70 Z1949 70),Z2802,Z4055⟩⟩,⟨⟨Z431,(R (R Z1318 u89 89) u122 122),Z2277,Z3376⟩,⟨(R u6 Z644 6),Z1508,Z2409,Z3641⟩,⟨Z856,Z1724,Z2660,Z3868⟩,⟨(R u6 Z1077 6),(R u71 Z2002 71),Z2836,Z4088⟩⟩,⟨⟨(R Z469 u66 66),(R u27 Z1383 27),Z2329,Z3443⟩,⟨(R u7 Z691 7),(R u27 Z1535 27),(R Z2460 u64 64),Z3713⟩,⟨Z898,(R (R Z1794 u67 67) u100 100),(R u113 Z2739 113),Z4016⟩,⟨(R u7 Z1126 7),(R u57 Z2078 57),(R u57 Z2928 57),(R (R Z4107 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4133,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z1176,Z2185,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z550,(R Z1454 u61 61),Z2360,Z3546⟩,⟨Z739,(R Z1609 u64 64),(R (R Z2562 u49 49) u58 58),Z3776⟩,⟨Z1000,(R u6 Z1915 6),Z2782,Z4040⟩⟩,⟨⟨⟨Z368,Z4156,Z368,Z368⟩,(R u57 (R u27 Z1231 27) 57),(R (R Z2247 u36 36) u60 60),Z3327⟩,⟨Z616,Z1488,(R u63 Z2385 63),Z3596⟩,⟨(R u1 Z809 1),(R u65 Z1673 65),(R (R Z2615 u49 49) u59 59),Z3828⟩,⟨Z1045,Z1958,(R u63 Z2808 63),Z4059⟩⟩,⟨⟨(R Z442 u2 2),(R u27 Z1336 27),Z2283,Z3384⟩,⟨(R u6 Z651 6),Z1513,Z2419,Z3651⟩,⟨(R Z866 u2 2),(R (R Z1742 u66 66) u100 100),(R u124 Z2684 124),Z3876⟩,⟨(R u70 Z1093 70),Z2019,(R Z2854 u127 127),Z4093⟩⟩,⟨⟨(R u27 Z477 27),Z1392,Z2335,Z3472⟩,⟨(R u7 Z700 7),(R u63 (R u27 Z1541 27) 63),(R u128 Z2469 128),Z3721⟩,⟨(R u27 Z913 27),Z1858,Z2754,Z4021⟩,⟨(R u71 Z1139 71),Z2117,(R u128 (R u124 Z3097 124) 128),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4138,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1191,Z2201,(R u128 (R u124 Z3301 124) 128)⟩,⟨Z574,(R (R Z1476 u89 89) u125 125),Z2365,Z3568⟩,⟨Z758,(R Z1613 u64 64),(R u113 Z2568 113),Z3784⟩,⟨Z1004,(R u6 Z1923 6),Z2788,Z4044⟩⟩,⟨⟨(R u1 Z379 1),(R Z1291 u58 58),(R u124 Z2255 124),Z3335⟩,⟨Z625,Z1493,Z2389,Z3613⟩,⟨(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z1685 65) 113),(R (R Z2620 u49 49) u59 59),Z3835⟩,⟨Z1057,(R u7 Z1968 7),(R u63 Z2814 63),Z4079⟩⟩,⟨⟨Z453,(R (R u27 Z1347 27) u59 59),Z2304,Z3390⟩,⟨(R u70 Z668 70),Z1518,(R Z2432 u127 127),Z3670⟩,⟨Z880,Z1746,Z2700,Z3880⟩,⟨(R u70 Z1102 70),Z2040,Z2878,Z4097⟩⟩,⟨⟨(R u27 Z493 27),Z1415,Z2340,Z3495⟩,⟨(R u7 Z706 7),(R u27 Z1546 27),Z2483,Z3735⟩,⟨Z928,(R Z1874 u5 5),Z2759,Z4025⟩,⟨(R u71 Z1148 71),(R Z2140 u58 58),Z3178,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4143,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1202,(R (R Z2219 u105 105) u123 123),(R u128 (R u124 Z3308 124) 128)⟩,⟨Z578,(R (R Z1480 u89 89) u125 125),Z2374,Z3575⟩,⟨Z784,(R u128 Z1629 128),(R u113 Z2574 113),Z3801⟩,⟨(R Z1025 u5 5),(R u70 Z1940 70),Z2796,(R (R Z4051 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z405 65),(R Z1295 u58 58),(R u124 Z2265 124),Z3352⟩,⟨(R u6 Z635 6),Z1499,(R u63 Z2396 63),Z3619⟩,⟨Z845,Z1701,Z2647,Z3841⟩,⟨(R u6 Z1069 6),(R u7 Z1978 7),(R u63 Z2821 63),Z4083⟩⟩,⟨⟨Z460,(R u27 Z1377 27),(R (R Z2325 u105 105) u125 125),Z3424⟩,⟨(R u70 Z677 70),Z1528,Z2437,Z3707⟩,⟨Z889,(R (R Z1768 u3 3) u36 36),(R (R Z2726 u49 49) u61 61),Z3884⟩,⟨(R u7 Z1116 7),(R u57 Z2070 57),(R Z2885 u64 64),(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨Z507,(R u124 Z1420 124),Z2345,Z3505⟩,⟨(R u71 Z721 71),(R u63 (R u27 Z1552 27) 63),(R u121 (R u113 Z2523 113) 121),Z3749⟩,⟨Z952,Z1886,Z2764,Z4030⟩,⟨(R u71 Z1155 71),Z2158,(R (R Z3184 u58 58) u64 64),Z4123⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825355 ok1825355)
