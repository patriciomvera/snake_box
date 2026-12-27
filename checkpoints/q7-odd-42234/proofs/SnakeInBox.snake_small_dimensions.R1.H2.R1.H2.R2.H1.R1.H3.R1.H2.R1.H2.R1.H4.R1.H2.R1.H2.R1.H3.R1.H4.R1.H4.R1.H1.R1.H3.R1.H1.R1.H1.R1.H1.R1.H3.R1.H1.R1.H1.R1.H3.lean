import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1153060608667254972) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 3473791) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 106115288670369) (lf 139103053766869)) (node (node (lf 385031) (lf 3277079) (lf 385031) (lf 385031)) (node (lf 12684992683) (lf 14630838362) (lf 12684992683) (lf 12684992683)) (lf 14564335813) (lf 9445746397716005191840)) (node (node (lf 47832446984211) (lf 3473723) (lf 47832446984211) (lf 47832446984211)) (node (lf 103366442524836) (lf 12482723880) (lf 103366442524836) (lf 103366442524836)) (lf 6375989319) (lf 61030211084387)) (node (node (lf 8117414157133615939732) (lf 3318163) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064504365) (lf 16107864148) (lf 33539064504365) (lf 33539064504365)) (lf 12617996332616565440534) (lf 1080995317913796814))) (node (node (node (lf 1335443) (lf 141303956119745) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 12080685108) (lf 127005875298467) (lf 127005875298467)) (lf 5570617411) (lf 53332690034775)) (node (node (lf 139273) (lf 3359011) (lf 139273) (lf 139273)) (node (lf 4228243495) (lf 1187864) (lf 4228243495) (lf 4228243495)) (lf 12175256455500821782594) (lf 59930162520101)) (node (node (lf 31338296188951) (lf 3490115) (lf 31338296188951) (lf 31338296188951)) (node (lf 11437260579116744491030) (lf 117659824472116) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1513254010252525584) (lf 1071986469458493610)) (node (node (lf 10671579287) (lf 3408231) (lf 10671579287) (lf 10671579287)) (node (lf 106115557138605) (lf 136354072559706) (lf 106115557138605) (lf 106115557138605)) (lf 136904298930389) (lf 141303419314353))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 10920724719606218129416) (lf 15301910628) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13758931139) (lf 123710025195679)) (node (node (lf 3422773267) (lf 3457321) (lf 3422773267) (lf 3422773267)) (node (lf 1369121227842879504) (lf 14630920282) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1053962173398212802) (lf 1062977070777794724)) (node (node (lf 87421711769747) (lf 3457357) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524279136281) (lf 126456051843126) (lf 66524279136281) (lf 66524279136281)) (lf 5839151171) (lf 132507057873069)) (node (node (lf 1008894837821505680) (lf 3211631) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4228341807) (lf 138553901154406) (lf 4228341807) (lf 4228341807)) (lf 14967087323) (lf 25233924152))) (node (node (node (lf 368669) (lf 3162383) (lf 368669) (lf 368669)) (node (lf 1053944578930204834) (lf 1105944) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13893165251) (lf 12986944728738600452128)) (node (node (lf 83417800140907063963435012) (lf 3424565) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 12080021528) (lf 1482805) (lf 1482805)) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 4093911069) (lf 3408215) (lf 4093911069) (lf 4093911069)) (node (lf 34638710399019) (lf 14228652116) (lf 34638710399019) (lf 34638710399019)) (lf 121510599237781) (lf 1957999)) (node (node (lf 1351717) (lf 3473785) (lf 1351717) (lf 1351717)) (lf 106115691421881) (lf 53332555767885) (lf 1925307)))) (node (node (node (node (lf 286727) (lf 25636356158) (lf 286727) (lf 286727)) (node (lf 30239321546787) (lf 1105925) (lf 30239321546787) (lf 30239321546787)) (lf 7121298999747529801888) (lf 123709890928797)) (node (node (lf 9961593105864873607174) (lf 3473689) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906250925) (lf 15301927012) (lf 15906250925) (lf 15906250925)) (lf 1044953874766020804) (lf 6913040483)) (node (node (lf 84023517546408279781031942) (lf 3277117) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846777897163456660) (lf 14630469672) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448523) (lf 59930565173291)) (node (node (lf 4228128799) (lf 3440993) (lf 4228128799) (lf 4228128799)) (node (lf 68723570860061) (lf 123159664394326) (lf 68723570860061) (lf 68723570860061)) (lf 122060287959238) (lf 1076488969238724782))) (node (node (node (lf 1089541) (lf 1157563659344150720) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 12483338298) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 97322144410151951708749891) (lf 6510338127)) (node (node (lf 1187977) (lf 3522851) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 12080783412) (lf 11879702695) (lf 11879702695)) (lf 113813212455107) (lf 1603340847750594596)) (node (node (lf 10330320810210796666888) (lf 3293509) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 105015642742935) (lf 126455917625396) (lf 105015642742935) (lf 105015642742935)) (lf 16174948559) (lf 59930565189677)) (node (node (lf 14966579351) (lf 3539303) (lf 14966579351) (lf 14966579351)) (node (lf 139101174472861) (lf 128657893703776) (lf 139101174472861) (lf 139101174472861)) (lf 1794139) (lf 8892402629997261095088))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 58827831861283) (lf 15704563818) (lf 58827831861283) (lf 58827831861283)) (lf 125907840311491) (lf 122610245099679)) (node (node (lf 10403094675) (lf 3195179) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 15302008932) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6241755211) (lf 56631493189671)) (node (node (lf 120407060603027) (lf 3244369) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279021593) (lf 138550679928886) (lf 66524279021593) (lf 66524279021593)) (lf 102157552558725185994768402) (lf 139104396091621)) (node (node (lf 3422855203) (lf 3482023) (lf 3422855203) (lf 3422855203)) (node (lf 11732412989545260630046) (lf 16644964472) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 14967070875) (lf 141303956054201))) (node (node (node (lf 1286289) (lf 3293455) (lf 1286289) (lf 1286289)) (node (lf 4094009387) (lf 12080701492) (lf 4094009387) (lf 4094009387)) (lf 15503843527) (lf 141302345490653)) (node (node (lf 117110136283283) (lf 3359031) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661720085) (lf 14227767320) (lf 33538661720085) (lf 33538661720085)) (lf 14832738501) (lf 132506789404901)) (node (node (lf 6241624093) (lf 3539287) (lf 6241624093) (lf 6241624093)) (node (lf 33539064422427) (lf 15302393956) (lf 33539064422427) (lf 33539064422427)) (lf 120960776315028) (lf 7449960527)) (node (node (lf 29140078370853) (lf 3219847) (lf 29140078370853) (lf 29140078370853)) (lf 106115691389105) (lf 68725987057693) (lf 68726792364093)))) (node (node (node (node (lf 548899) (lf 141304224751857) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 1187845) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933327044768) (lf 139103053717661)) (node (node (lf 1302663) (lf 3244315) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 15704580202) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044953874766020744) (lf 7181492323)) (node (node (lf 118209782210711) (lf 3244351) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307680295) (lf 15704342568) (lf 34638307680295) (lf 34638307680295)) (lf 13893198023) (lf 58830516477995)) (node (node (lf 6375596059) (lf 3228003) (lf 6375596059) (lf 6375596059)) (node (lf 11658900734477227884572) (lf 16107880534) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 122060220711062) (lf 141303419363561))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 22542605918217) (lf 14228168788) (lf 22542605918217) (lf 22542605918217)) (lf 111063963566275) (lf 52232909938719)) (node (node (lf 1204243) (lf 3162407) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 12483436602) (lf 12819226795) (lf 12819226795)) (lf 129206375243971) (lf 130307766132933)) (node (node (lf 10330428900450345582600) (lf 3227975) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 855785096552431766) (lf 138550545711156) (lf 855785096552431766) (lf 855785096552431766)) (lf 132506252353741) (lf 68726792429613)) (node (node (lf 53328528793625) (lf 3457387) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697964) (lf 126459138850916) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 52232909905995) (lf 811091))) (node (node (node (lf 9740061023700435124228) (lf 3211529) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96218878664867) (lf 16644087928) (lf 96218878664867) (lf 96218878664867)) (lf 15369674949) (lf 1008928926440472734)) (node (node (lf 29138736029715) (lf 3522861) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557187619) (lf 15704662122) (lf 3557187619) (lf 3557187619)) (lf 7315529805) (lf 13208364209366475784230)) (node (node (lf 981886983818403986) (lf 3277139) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136902151184567) (lf 119859250413626) (lf 136902151184567) (lf 136902151184567)) (lf 46734814781461) (lf 139104396091565)) (node (node (lf 6644097059) (lf 3473779) (lf 6644097059) (lf 6644097059)) (lf 106115691372719) (lf 53332555817037) (lf 140754200232120))) (node (node (node (lf 1417373) (lf 3178773) (lf 1417373) (lf 1417373)) (node (lf 7315267629) (lf 12483354682) (lf 7315267629) (lf 7315267629)) (lf 127008023044291) (lf 123710025113761)) (node (node (lf 954862087049461892) (lf 3506487) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11363446580124630417428) (lf 15301640216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1695823) (lf 16175145191)) (node (node (lf 12684861595) (lf 3490139) (lf 12684861595) (lf 12684861595)) (node (lf 32439015923739) (lf 16644571256) (lf 32439015923739) (lf 32439015923739)) (lf 1761367) (lf 13503516619794991923246)) (node (node (lf 88253503491431971867082756) (lf 3441021) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 141300197744817) (lf 105181121531399715726983196) (lf 1711436585126035516)))) (node (node (node (node (lf 1597573) (lf 141304224686273) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 1089560) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 5033730115) (lf 9298167940976811278492)) (node (node (lf 1695903) (lf 3211553) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 16644104312) (lf 7449485359) (lf 7449485359)) (lf 58829979623499) (lf 7181459491)) (node (node (lf 963870386419851398) (lf 3547567) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11437260579666835947558) (lf 100067638165556) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040714439) (lf 13355929156955920744490)) (node (node (lf 10805829787) (lf 3424613) (lf 10805829787) (lf 10805829787)) (node (lf 139101174472891) (lf 125358956118106) (lf 139101174472891) (lf 139101174472891)) (lf 15101272279) (lf 132507057856689))) (node (node (node (lf 1613957) (lf 3252619) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218145828) (lf 14630821978) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042086981) (lf 6376054815)) (node (node (lf 5570207763) (lf 3309863) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 14228267092) (lf 16040583343) (lf 16040583343)) (lf 981897982156300482) (lf 129757943210180)) (node (node (lf 50031738707987) (lf 3244363) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772813337) (lf 117659958689846) (lf 31339772813337) (lf 31339772813337)) (lf 6107603027) (lf 13429788191944442740780)) (node (node (lf 106113677910173) (lf 3244397) (lf 106113677910173) (lf 106113677910173)) (node (lf 1564735) (lf 138553766936676) (lf 1564735) (lf 1564735)) (lf 12765570287955625000986) (lf 2039929))) (node (node (node (lf 630801) (lf 3244301) (lf 630801) (lf 630801)) (node (lf 129204361715875) (lf 1187847) (lf 129204361715875) (lf 129204361715875)) (lf 56630687883331) (lf 53332555735073)) (node (node (lf 29139004497941) (lf 3195187) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691405331) (lf 16644186232) (lf 3691405331) (lf 3691405331)) (lf 100344827939109294114947140) (lf 131407277777063)) (node (node (lf 1946378261) (lf 3473749) (lf 1946378261) (lf 1946378261)) (node (lf 136352328261814) (lf 128655343566906) (lf 136352328261814) (lf 136352328261814)) (lf 1531270608053633044) (lf 9298240007368016167084)) (node (node (lf 11208532131) (lf 3375481) (lf 11208532131) (lf 11208532131)) (lf 864796144299327662) (lf 68725718605909) (lf 2072811))) (node (node (node (lf 253969) (lf 3326229) (lf 253969) (lf 253969)) (node (lf 90673421238059478307651620) (lf 14228185172) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14564253893) (lf 141302345474257)) (node (node (lf 47830433718291) (lf 3227961) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916265447573) (lf 16643981336) (lf 103916265447573) (lf 103916265447573)) (lf 7449747535) (lf 16712016101)) (node (node (lf 14832378013) (lf 3277149) (lf 14832378013) (lf 14832378013)) (node (lf 11584825526706189451290) (lf 123159530176596) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1540282755446358086) (lf 132507192058063)) (node (node (lf 125905692565667) (lf 3359103) (lf 125905692565667) (lf 125905692565667)) (lf 141300197728441) (lf 123709890977997) (lf 16980484285))))) (node (node (node (node (node (lf 286725) (lf 7449862207) (lf 286725) (lf 286725)) (node (lf 1026919682161262724) (lf 3506559) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 141300197695665) (lf 121510733455517)) (node (node (lf 647175) (lf 3375385) (lf 647175) (lf 647175)) (node (lf 15906218155) (lf 15033171975) (lf 15906218155) (lf 15906218155)) (lf 15638077637) (lf 9445746397716005126304)) (node (node (lf 47832447049751) (lf 3506491) (lf 47832447049751) (lf 47832447049751)) (node (lf 103366442524820) (lf 1572904) (lf 103366442524820) (lf 103366442524820)) (lf 7449731143) (lf 61030211084363)) (node (node (lf 1302559) (lf 3342687) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 136353669906516) (lf 33539064504349) (lf 33539064504349)) (lf 122610110881943) (lf 1080995317913796782))) (node (node (node (lf 1597587) (lf 141303419248833) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 12214255621) (lf 127005875364007) (lf 127005875364007)) (lf 6644359235) (lf 6510338139)) (node (node (lf 270353) (lf 3391779) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 327697) (lf 7449468967) (lf 7449468967)) (lf 12175328513094859710530) (lf 55531981545509)) (node (node (lf 18143619751945) (lf 3178821) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091751) (lf 119858847760436) (lf 105015777091751) (lf 105015777091751)) (lf 1513262256791076880) (lf 1941613)) (node (node (lf 12819095707) (lf 3424615) (lf 12819095707) (lf 12819095707)) (node (lf 106115557138589) (lf 138553095848026) (lf 106115557138589) (lf 106115557138589)) (lf 16711885013) (lf 132506789224625))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 15435874309) (lf 1400875) (lf 1400875)) (lf 14295802051) (lf 123710025162959)) (node (node (lf 5570256915) (lf 3506473) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607919) (lf 15033171985) (lf 132504104607919) (lf 132504104607919)) (lf 1679437) (lf 1892455)) (node (node (lf 102815008792731) (lf 3457359) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339638497305) (lf 128655075131446) (lf 31339638497305) (lf 31339638497305)) (lf 5839151123) (lf 139104127639781)) (node (node (lf 1335331) (lf 3285391) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 16108044394) (lf 4228341791) (lf 4228341791)) (lf 14832853195) (lf 25233924152))) (node (node (node (lf 630813) (lf 3211535) (lf 630813) (lf 630813)) (node (lf 1053944579064422562) (lf 327687) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14430036163) (lf 1585320401457250336)) (node (node (lf 83418980732527781374738436) (lf 3473717) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538661834789) (lf 12214255640) (lf 33538661834789) (lf 33538661834789)) (lf 14027432133) (lf 127558852591782)) (node (node (lf 6241394717) (lf 3424599) (lf 6241394717) (lf 6241394717)) (node (lf 34638710399003) (lf 14362869846) (lf 34638710399003) (lf 34638710399003)) (lf 119311307415701) (lf 7449960551)) (node (node (lf 29139809902627) (lf 3506553) (lf 29139809902627) (lf 29139809902627)) (lf 106115691421873) (lf 68725987057749) (lf 1794235)))) (node (node (node (node (lf 548871) (lf 210014103650366) (lf 548871) (lf 548871)) (node (lf 56627600613411) (lf 1089543) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595545776) (lf 139103322218701)) (node (node (lf 1302673) (lf 3490073) (lf 1302673) (lf 1302673)) (node (lf 12684992677) (lf 15435874311) (lf 12684992677) (lf 12684992677)) (lf 972891882010476680) (lf 7181475939)) (node (node (lf 100615985488019) (lf 3309885) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 15033172008) (lf 1499191) (lf 1499191)) (lf 14027448519) (lf 59930564976683)) (node (node (lf 6375612447) (lf 3490145) (lf 6375612447) (lf 6375612447)) (node (lf 68723570810925) (lf 125358687682646) (lf 68723570810925) (lf 68723570810925)) (lf 122060287959190) (lf 141303419363565))) (node (node (node (lf 73733) (lf 1157563658807279808) (lf 73733) (lf 73733)) (node (lf 1035927981531652230) (lf 1572869) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 13356277955) (lf 6510338079)) (node (node (lf 1319057) (lf 3178789) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 12214255633) (lf 12819243183) (lf 12819243183)) (lf 120410416455883) (lf 1603336999258325028)) (node (node (lf 10330428900450345598996) (lf 3342661) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 104465954168998) (lf 128654940913716) (lf 104465954168998) (lf 104465954168998)) (lf 132506252353743) (lf 68726792478797)) (node (node (lf 14966841503) (lf 3359083) (lf 14966841503) (lf 14966841503)) (node (lf 139100905971885) (lf 16107962464) (lf 139100905971885) (lf 139100905971885)) (lf 52233044189259) (lf 9445818464107209818288))) (node (node (node (lf 1630343) (lf 3547567) (lf 1630343) (lf 1630343)) (node (lf 10994520702001000833058) (lf 1966085) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377182403) (lf 1008928926708973774)) (node (node (lf 10403111059) (lf 3244331) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564863632) (lf 15435874321) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 7315497035) (lf 61029808136231)) (node (node (lf 120407194820755) (lf 3342673) (lf 120407194820755) (lf 120407194820755)) (node (lf 11511308765289750265880) (lf 12886425658) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1744981) (lf 132507057823949)) (node (node (lf 6644080675) (lf 3359091) (lf 6644080675) (lf 6644080675)) (node (lf 106115691405495) (lf 16913399932) (lf 106115691405495) (lf 106115691405495)) (lf 999920078253801626) (lf 136904835801273))) (node (node (node (lf 1417361) (lf 3326223) (lf 1417361) (lf 1417361)) (node (lf 7315234859) (lf 12214255623) (lf 7315234859) (lf 7315234859)) (lf 15503909063) (lf 123710025212065)) (node (node (lf 117110136348821) (lf 3408183) (lf 117110136348821) (lf 117110136348821)) (node (lf 93089501971846011145191444) (lf 14362001432) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15906480325) (lf 136904835916005)) (node (node (lf 85837127663781805736280084) (lf 3359067) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638576115755) (lf 15436611686) (lf 34638576115755) (lf 34638576115755)) (lf 118761551593620) (lf 7449960495)) (node (node (lf 55528357437477) (lf 3375485) (lf 55528357437477) (lf 55528357437477)) (lf 106115691389089) (lf 68725718556749) (lf 208915598770268)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224751841) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137507) (lf 1089553) (lf 56628540137507) (lf 56628540137507)) (lf 9445602263833815416992) (lf 9298167940976811344076)) (node (node (lf 1433735) (lf 3277083) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 1966087) (lf 1433647) (lf 1433647)) (lf 1044953874766004360) (lf 6913024067)) (node (node (lf 819742003734659206) (lf 3277119) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307680279) (lf 1966120) (lf 34638307680279) (lf 34638307680279)) (lf 14966972619) (lf 13355938164705535475786)) (node (node (lf 4228112407) (lf 3309923) (lf 4228112407) (lf 4228112407)) (node (lf 106115557187765) (lf 136353804124246) (lf 106115557187765) (lf 106115557187765)) (lf 123709622509781) (lf 141303419363537))) (node (node (node (lf 1122437) (lf 3195139) (lf 1122437) (lf 1122437)) (node (lf 31338833174537) (lf 14362001413) (lf 31338833174537) (lf 31338833174537)) (lf 1613893) (lf 6376087631)) (node (node (lf 1543675923) (lf 3211559) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 1572881) (lf 16040452267) (lf 16040452267)) (lf 129207314784459) (lf 130307766132901)) (node (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (node (lf 104465886920854) (lf 102266795671606) (lf 104465886920854) (lf 104465886920854)) (lf 16175079633) (lf 13429788191944845590572)) (node (node (lf 53328528777241) (lf 3506539) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298023808194401697948) (lf 128658162139236) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 52232909905947) (lf 811059))) (node (node (node (lf 79174032212100) (lf 3227913) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204361732267) (lf 16912449541) (lf 129204361732267) (lf 129204361732267)) (lf 125908377247941) (lf 1004422578034032798)) (node (node (lf 46730922074131) (lf 3178801) (lf 46730922074131) (lf 46730922074131)) (node (lf 3557187603) (lf 1966097) (lf 3557187603) (lf 3557187603)) (lf 6241755205) (lf 1612345298024710182)) (node (node (lf 981886983952621714) (lf 3375445) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136902151184565) (lf 123157785346106) (lf 136902151184565) (lf 136902151184565)) (lf 51132995510293) (lf 139104127590605)) (node (node (lf 3422904355) (lf 3506547) (lf 3422904355) (lf 3422904355)) (lf 106115691372703) (lf 68725987057755) (lf 136904768684216))) (node (node (node (lf 1679517) (lf 3195157) (lf 1679517) (lf 1679517)) (node (lf 4094009381) (lf 1572871) (lf 4094009381) (lf 4094009381)) (lf 127008023109831) (lf 141302345490593)) (node (node (lf 954862087519248516) (lf 3522871) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11363464594523139899412) (lf 15435874328) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436465227) (lf 16712016103)) (node (node (lf 14832345243) (lf 3539291) (lf 14832345243) (lf 14832345243)) (node (lf 11584834534455804051498) (lf 16913006716) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 52232641470535) (lf 132507192090855)) (node (node (lf 88255274378863047984037892) (lf 3473789) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197744801) (lf 105181121531399715726917660) (lf 17249050861)))) (node (node (node (node (lf 1204359) (lf 141304224555201) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 327685) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5570601027) (lf 9298154428528259072156)) (node (node (lf 1695919) (lf 3244321) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 16912449543) (lf 3154468903) (lf 3154468903)) (lf 58829174300739) (lf 106993846205060452603936802)) (node (node (lf 18143619768341) (lf 3359043) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437260579666835947542) (lf 102266661453876) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040845519) (lf 13355938164155175485482)) (node (node (lf 10805829783) (lf 3457381) (lf 10805829783) (lf 10805829783)) (node (lf 103916399665325) (lf 126458467762266) (lf 103916399665325) (lf 103916399665325)) (lf 136904298930391) (lf 141303419347153))) (node (node (node (lf 1105927) (lf 3260675) (lf 1105927) (lf 1105927)) (node (lf 10920688686960707141640) (lf 15033171973) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 11953868503918561476612) (lf 105784551419033653416149022)) (node (node (lf 1812127763) (lf 3375401) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 14362001425) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1053955576194228418) (lf 129757943210148)) (node (node (lf 10404224882845128286226) (lf 3260747) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279136309) (lf 119858981978166) (lf 66524279136309) (lf 66524279136309)) (lf 5704933443) (lf 132507057873125)) (node (node (lf 123708011454623) (lf 3309933) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638576148527) (lf 128658296356966) (lf 34638576148527) (lf 34638576148527)) (lf 12765570287955624935450) (lf 3080313))) (node (node (node (lf 237573) (lf 3260685) (lf 237573) (lf 237573)) (node (lf 129205167055019) (lf 1105937) (lf 129205167055019) (lf 129205167055019)) (lf 56630687948871) (lf 1585320401457348688)) (node (node (lf 46731190542357) (lf 3309875) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840803) (lf 16912449553) (lf 3959840803) (lf 3959840803)) (lf 14027432139) (lf 131407143297191)) (node (node (lf 4093878299) (lf 3490133) (lf 4093878299) (lf 4093878299)) (node (lf 136352328261812) (lf 16107651130) (lf 136352328261812) (lf 136352328261812)) (lf 12544200348022960848916) (lf 8855504637150434525356)) (node (node (lf 11476967587) (lf 3408249) (lf 11476967587) (lf 11476967587)) (lf 864796144299327646) (lf 51133398294557) (lf 2072795))) (node (node (node (lf 385041) (lf 3162391) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 14362001415) (lf 97318390292645) (lf 97318390292645)) (lf 15637995717) (lf 123709890896033)) (node (node (lf 30238650343447) (lf 3359035) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973625493) (lf 16912449560) (lf 101716973625493) (lf 101716973625493)) (lf 5302214727) (lf 16712081641)) (node (node (lf 12684861589) (lf 3293533) (lf 12684861589) (lf 12684861589)) (node (lf 11584834533905444192282) (lf 125358553464916) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1540282755446358038) (lf 132507192058031)) (node (node (lf 125906229436579) (lf 3383707) (lf 125906229436579) (lf 125906229436579)) (lf 106115557105825) (lf 139103322218715) (lf 16980353213))))) (node (node (node (node (node (lf 548869) (lf 25636487262) (lf 548869) (lf 548869)) (node (lf 1026919682631049348) (lf 3539327) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 141300197695649) (lf 123709890928845)) (node (node (lf 385055) (lf 3408153) (lf 385055) (lf 385055)) (node (lf 11879686309) (lf 15033491552) (lf 11879686309) (lf 11879686309)) (lf 15638143173) (lf 9445746397715736690848)) (node (node (lf 84022336846697872777953286) (lf 3522875) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101167217803412) (lf 14227767336) (lf 101167217803412) (lf 101167217803412)) (lf 7449862223) (lf 61030211084331)) (node (node (lf 2214846491) (lf 3375457) (lf 2214846491) (lf 2214846491)) (node (lf 68723570860085) (lf 138552693194836) (lf 68723570860085) (lf 68723570860085)) (lf 119311441649815) (lf 1080995317913600174))) (node (node (node (lf 1597603) (lf 1157563659344281824) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 12214902838) (lf 819750800901554310) (lf 819750800901554310)) (lf 5570650179) (lf 6510338135)) (node (node (lf 401425) (lf 3424547) (lf 401425) (lf 401425)) (node (lf 7449600047) (lf 1187880) (lf 7449600047) (lf 7449600047)) (lf 12175328519692063703115) (lf 59930162274341)) (node (node (lf 31338296188949) (lf 3195205) (lf 31338296188949) (lf 31338296188949)) (node (lf 105015777091735) (lf 123157382692916) (lf 105015777091735) (lf 105015777091735)) (lf 14027448525) (lf 68726792478821)) (node (node (lf 14966579355) (lf 3457383) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472885) (lf 125359358771296) (lf 139101174472885) (lf 139101174472885)) (lf 16711950553) (lf 9445818464107210014928))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 15436128358) (lf 58827831877675) (lf 58827831877675)) (lf 15369543875) (lf 123710025162911)) (node (node (lf 82814444134824463330082835) (lf 3522857) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132504104607917) (lf 15033573472) (lf 132504104607917) (lf 132504104607917)) (lf 5436448843) (lf 61029808365639)) (node (node (lf 120407194837147) (lf 3178833) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279119913) (lf 16107618358) (lf 66524279119913) (lf 66524279119913)) (lf 6107586627) (lf 130307900350669)) (node (node (lf 2617548835) (lf 3309935) (lf 2617548835) (lf 2617548835)) (node (lf 4228309039) (lf 136355146301546) (lf 4228309039) (lf 4228309039)) (lf 14832853147) (lf 141303956185305))) (node (node (node (lf 630829) (lf 3244303) (lf 630829) (lf 630829)) (node (lf 1417261) (lf 1105960) (lf 1417261) (lf 1417261)) (lf 15503777987) (lf 1585320401323032608)) (node (node (lf 99516339626131) (lf 3506485) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538661834773) (lf 12482723864) (lf 33538661834773) (lf 33538661834773)) (lf 14832771277) (lf 1071984270166769830)) (node (node (lf 4093878293) (lf 3473751) (lf 4093878293) (lf 4093878293)) (node (lf 33539064487979) (lf 14631305306) (lf 33539064487979) (lf 33539064487979)) (lf 121510330671253) (lf 61030076833871)) (node (node (lf 55528088969251) (lf 3539321) (lf 55528088969251) (lf 55528088969251)) (lf 106115691421857) (lf 53332555767837) (lf 138554170359994)))) (node (node (node (node (lf 286739) (lf 210014103650366) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 1106053) (lf 30239724216359) (lf 30239724216359)) (lf 9445602264933595545760) (lf 139103322218653)) (node (node (lf 1433745) (lf 3162395) (lf 1433745) (lf 1433745)) (node (lf 15906218149) (lf 15436144742) (lf 15906218149) (lf 15906218149)) (lf 1044949476048404616) (lf 6778806339)) (node (node (lf 118208171532435) (lf 3162431) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638441930775) (lf 15301640232) (lf 34638441930775) (lf 34638441930775)) (lf 14966989007) (lf 61030076801099)) (node (node (lf 2080595991) (lf 3514795) (lf 2080595991) (lf 2080595991)) (node (lf 68723570810909) (lf 126458199326806) (lf 68723570810909) (lf 68723570810909)) (lf 118761685827734) (lf 132507192107217))) (node (node (node (lf 172037) (lf 1157561459784024256) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 1572997) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624713411) (lf 52232909938767)) (node (node (lf 1450129) (lf 3227941) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 12215001142) (lf 16040468655) (lf 16040468655)) (lf 129206509478091) (lf 13134568224772871192612)) (node (node (lf 10330428896601853558792) (lf 3162439) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 104465954168982) (lf 16107601972) (lf 104465954168982) (lf 104465954168982)) (lf 15101206733) (lf 68726792478765)) (node (node (lf 8191210140627843104918) (lf 3391851) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905971869) (lf 136354475212896) (lf 139100905971869) (lf 139100905971869)) (lf 52233044189211) (lf 9445818464106941382832))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 10994736874783114616866) (lf 1966213) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14295867589) (lf 1008928926708973726)) (node (node (lf 84672462880915) (lf 3260715) (lf 84672462880915) (lf 84672462880915)) (node (lf 3691421747) (lf 15436226662) (lf 3691421747) (lf 3691421747)) (lf 5436448837) (lf 1612349146651181126)) (node (node (lf 837756402579759250) (lf 3162451) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288719541) (lf 116560715481146) (lf 106115288719541) (lf 106115288719541)) (lf 51132995625029) (lf 132507057823917)) (node (node (lf 2886000675) (lf 3391859) (lf 2886000675) (lf 2886000675)) (node (lf 106115691405487) (lf 138555109113976) (lf 106115691405487) (lf 106115691405487)) (lf 1810525) (lf 140754200363224))) (node (node (node (lf 1679505) (lf 3391763) (lf 1679505) (lf 1679505)) (node (lf 3288703013) (lf 12214919222) (lf 3288703013) (lf 3288703013)) (lf 118211393151171) (lf 123710025179297)) (node (node (lf 810733704834072708) (lf 3424567) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11363464596172608782372) (lf 14630469656) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906611405) (lf 15638257893)) (node (node (lf 10805813403) (lf 3391835) (lf 10805813403) (lf 10805813403)) (node (lf 34638576115739) (lf 15705047146) (lf 34638576115739) (lf 34638576115739)) (lf 120960574849172) (lf 7449927759)) (node (node (lf 55528894308389) (lf 3391869) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744825) (lf 68725718556701) (lf 208915598770236)))) (node (node (node (node (lf 1204357) (lf 141304224751809) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 1187973) (lf 56628540203047) (lf 56628540203047)) (lf 1597507) (lf 8265136760400524181660)) (node (node (lf 1695879) (lf 3522845) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 1966215) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 6913024035)) (node (node (lf 963857191810515078) (lf 3309887) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 30239992635415) (lf 16643981352) (lf 30239992635415) (lf 30239992635415)) (lf 16040714443) (lf 13355938164705535475754)) (node (node (lf 6375596055) (lf 3375461) (lf 6375596055) (lf 6375596055)) (node (lf 106115557187757) (lf 138552827412566) (lf 106115557187757) (lf 106115557187757)) (lf 14564384981) (lf 132507191877809))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 31338833158153) (lf 14362386518) (lf 31338833158153) (lf 31338833158153)) (lf 46734412128323) (lf 6376087583)) (node (node (lf 1812111379) (lf 3227943) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 1573009) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 128108474179749)) (node (node (lf 50031738724379) (lf 3162443) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 12886392886) (lf 1515577) (lf 1515577)) (lf 8855446076609906966672) (lf 13429720636300764741676)) (node (node (lf 10625473221738958618640) (lf 3178861) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 9298023808194401632412) (lf 16107995236) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 50033349713947) (lf 679987))) (node (node (node (lf 237585) (lf 3178765) (lf 237585) (lf 237585)) (node (lf 102815948431523) (lf 16912523388) (lf 102815948431523) (lf 102815948431523)) (lf 8412670172895966150788) (lf 1843297)) (node (node (lf 46731190509587) (lf 3211569) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959873587) (lf 1966225) (lf 3959873587) (lf 3959873587)) (lf 7315497029) (lf 1612349146650951718)) (node (node (lf 1286173) (lf 3391829) (lf 1286173) (lf 1286173)) (node (lf 105565532897460) (lf 125356808634426) (lf 105565532897460) (lf 105565532897460)) (lf 1531274456545771588) (lf 139104127590573)) (node (node (lf 6644129827) (lf 3539315) (lf 6644129827) (lf 6644129827)) (lf 105015911309487) (lf 53332555816989) (lf 1153058409375531192))) (node (node (node (lf 1679533) (lf 3227925) (lf 1679533) (lf 1679533)) (node (lf 7315234853) (lf 1572999) (lf 7315234853) (lf 7315234853)) (lf 8486466157489704943750) (lf 141302345474265)) (node (node (lf 1237015) (lf 3178809) (lf 1237015) (lf 1237015)) (node (lf 11363464596172608667668) (lf 15704342552) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436465223) (lf 136905372803301)) (node (node (lf 10805813397) (lf 3178845) (lf 10805813397) (lf 10805813397)) (node (lf 11584834534455804051482) (lf 117661971955796) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 52232641470487) (lf 132507192090831)) (node (node (lf 88255274414894044026257412) (lf 3506557) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115557171377) (lf 105181121517887267174711324) (lf 17249050845)))) (node (node (node (node (lf 1335431) (lf 141303956250849) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 1089576) (lf 100617059360931) (lf 100617059360931)) (lf 6644342851) (lf 9298167940976408625308)) (node (node (lf 927837191354318982) (lf 3277089) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 16912539772) (lf 4228243499) (lf 4228243499)) (lf 58829979639883) (lf 1876069)) (node (node (lf 13745439023113) (lf 3391811) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437233557518980268054) (lf 12886376500) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8781650092566125297862) (lf 16040960235)) (node (node (lf 12819112095) (lf 3506533) (lf 12819112095) (lf 12819112095)) (node (lf 103916399665309) (lf 128657491050586) (lf 103916399665309) (lf 103916399665309)) (lf 16711885015) (lf 132507057660081))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 10920724715757726105608) (lf 15033475168) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11953940561512599404548) (lf 123710025195735)) (node (node (lf 3422740499) (lf 3408169) (lf 3422740499) (lf 3422740499)) (node (lf 1450033) (lf 14362484822) (lf 1450033) (lf 1450033)) (lf 1053962173398221003) (lf 127558718357668)) (node (node (lf 10404368998033204142098) (lf 3293515) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772715033) (lf 123157516910646) (lf 31339772715033) (lf 31339772715033)) (lf 5704933395) (lf 139104396091627)) (node (node (lf 123708011454621) (lf 3342701) (lf 123708011454621) (lf 123708011454621)) (node (lf 34638576148511) (lf 16108011622) (lf 34638576148511) (lf 34638576148511)) (lf 12765561280206010400794) (lf 25233924152))) (node (node (node (lf 368645) (lf 3293453) (lf 368645) (lf 368645)) (node (lf 837765199746654370) (lf 1187975) (lf 837765199746654370) (lf 837765199746654370)) (lf 12027664488512300269574) (lf 12986944728738600452128)) (node (node (lf 46732801155093) (lf 3375413) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959840787) (lf 16912621692) (lf 3959840787) (lf 3959840787)) (lf 13758980293) (lf 130857454854342)) (node (node (lf 6241361947) (lf 3539285) (lf 6241361947) (lf 6241361947)) (node (lf 1531963) (lf 136351925076026) (lf 1531963) (lf 1531963)) (lf 1531274456545656852) (lf 9298240007368015970476)) (node (node (lf 11476983971) (lf 3424633) (lf 11476983971) (lf 11476983971)) (lf 864796144299262110) (lf 68725718605901) (lf 2072763))) (node (node (node (lf 647185) (lf 3211543) (lf 647185) (lf 647185)) (node (lf 11879686315) (lf 14362402902) (lf 11879686315) (lf 11879686315)) (lf 14564335815) (lf 9445746397716005191888)) (node (node (lf 47830836387863) (lf 3391803) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996881045) (lf 12080021544) (lf 103915996881045) (lf 103915996881045)) (lf 6375989323) (lf 1117024664621465828)) (node (node (lf 14832345237) (lf 3342685) (lf 14832345237) (lf 14832345237)) (node (lf 855787295844155546) (lf 126458065109076) (lf 855787295844155546) (lf 855787295844155546)) (lf 1540278906820018198) (lf 131407411994831)) (node (node (lf 125906229502117) (lf 3408255) (lf 125906229502117) (lf 125906229502117)) (lf 141300197728433) (lf 123709890977949) (lf 141304224653533))))) (node (node (node (node (node (lf 155655) (lf 25636487230) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 57349) (lf 1368103) (lf 1368103)) (lf 141300197630113) (lf 139103322218709)) (node (node (lf 647199) (lf 3424537) (lf 647199) (lf 647199)) (node (lf 12685025453) (lf 15301640199) (lf 12685025453) (lf 12685025453)) (lf 15638143185) (lf 9445746396616225063072)) (node (node (lf 84023517438318590189256710) (lf 3178813) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103366241058964) (lf 14362001448) (lf 103366241058964) (lf 103366241058964)) (lf 100949364644900102929465414) (lf 59930565173323)) (node (node (lf 2214846487) (lf 3408225) (lf 2214846487) (lf 2214846487)) (node (lf 68723570860077) (lf 119861129461846) (lf 68723570860077) (lf 68723570860077)) (lf 122609976533143) (lf 1080995317645164718))) (node (node (node (lf 873787397950718084) (lf 1157563659344281792) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1035923583015338118) (lf 12482723845) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6644392003) (lf 53332690001951)) (node (node (lf 663569) (lf 3457315) (lf 663569) (lf 663569)) (node (lf 11879702699) (lf 12080021521) (lf 11879702699) (lf 11879702699)) (lf 12175328519692063694914) (lf 1603340847750594628)) (node (node (lf 84626873552489231146975240) (lf 3227973) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101717107859607) (lf 125356405981236) (lf 101717107859607) (lf 101717107859607)) (lf 15101206735) (lf 59930565189709)) (node (node (lf 12819095703) (lf 3506535) (lf 12819095703) (lf 12819095703)) (node (lf 139101174472877) (lf 126458870415456) (lf 139101174472877) (lf 139101174472877)) (lf 1117015867454570708) (lf 9445818464107210014896))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 15704342533) (lf 58827831894059) (lf 58827831894059)) (lf 117111747289283) (lf 122610245099727)) (node (node (lf 10134659219) (lf 3162411) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 15301640209) (lf 864788446912544912) (lf 864788446912544912)) (lf 5167996997) (lf 61029808365607)) (node (node (lf 102814874558611) (lf 3211601) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279119897) (lf 136351656640566) (lf 66524279119897) (lf 66524279119897)) (lf 6107586579) (lf 130307900350637)) (node (node (lf 2885984291) (lf 3342703) (lf 2885984291) (lf 2885984291)) (node (lf 4228309023) (lf 138554169589866) (lf 4228309023) (lf 4228309023)) (lf 14967070923) (lf 141303956185273))) (node (node (node (lf 9887797121271134814212) (lf 3260687) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3020251173) (lf 12080021511) (lf 3020251173) (lf 3020251173)) (lf 14430101703) (lf 123710025212121)) (node (node (lf 117108525670547) (lf 3522869) (lf 117108525670547) (lf 117108525670547)) (node (lf 29140480991253) (lf 1572888) (lf 29140480991253) (lf 29140480991253)) (lf 15906513101) (lf 130857387475110)) (node (node (lf 6241361941) (lf 3490135) (lf 6241361941) (lf 6241361941)) (node (lf 33539064487963) (lf 15033958496) (lf 33539064487963) (lf 33539064487963)) (lf 120960776315076) (lf 61030076833839)) (node (node (lf 55528894275619) (lf 3187075) (lf 55528894275619) (lf 55528894275619)) (lf 141300197744829) (lf 68725987057741) (lf 2072701)))) (node (node (node (node (lf 548883) (lf 210014103650366) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 139269) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595480224) (lf 139103053717709)) (node (node (lf 1695889) (lf 3195163) (lf 1695889) (lf 1695889)) (node (lf 15906349229) (lf 15704342535) (lf 15906349229) (lf 15906349229)) (lf 1044953874094915720) (lf 6778806307)) (node (node (lf 118209782145171) (lf 3211583) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772698647) (lf 15435874344) (lf 31339772698647) (lf 31339772698647)) (lf 16040730831) (lf 61030076801067)) (node (node (lf 4228112411) (lf 3195235) (lf 4228112411) (lf 4228112411)) (node (lf 11658617006051033448476) (lf 128657222615126) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 999917878962077846) (lf 132507192107185))) (node (node (node (lf 303109) (lf 3162371) (lf 303109) (lf 303109)) (node (lf 31338833174565) (lf 14227767301) (lf 31338833174565) (lf 31338833174565)) (lf 13624729795) (lf 6376087639)) (node (node (lf 1712273) (lf 3309861) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 12482723857) (lf 11745452199) (lf 11745452199)) (lf 120410282221763) (lf 1603340847750348836)) (node (node (lf 10330428900450345598984) (lf 3211591) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101167352037526) (lf 136351522422836) (lf 101167352037526) (lf 101167352037526)) (lf 16174948557) (lf 68726792429645)) (node (node (lf 1318945) (lf 3441003) (lf 1318945) (lf 1318945)) (node (lf 7084401006900703232156) (lf 138553498501216) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 51133398278171) (lf 9445818463007429755056))) (node (node (node (lf 9739988966106397196292) (lf 3178761) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994736881380318609451) (lf 16643981317) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15369609413) (lf 1008928926708908190)) (node (node (lf 1220629) (lf 3309867) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 15704342545) (lf 3959857203) (lf 3959857203)) (lf 6241787981) (lf 1612349146651181094)) (node (node (lf 981871590655615122) (lf 3227987) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136901614297269) (lf 117660227125306) (lf 136901614297269) (lf 136901614297269)) (lf 51132995624981) (lf 139104396091597)) (node (node (lf 3422871587) (lf 3424627) (lf 3422871587) (lf 3422871587)) (lf 106115691405471) (lf 53332555817045) (lf 140754200363192))) (node (node (node (lf 1417349) (lf 3522835) (lf 1417349) (lf 1417349)) (node (lf 4094042157) (lf 12482723847) (lf 4094042157) (lf 4094042157)) (lf 127007486173379) (lf 141302345490641)) (node (node (lf 954848892909928580) (lf 3473719) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11363464596172608782356) (lf 15033171992) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8707854109071898132676) (lf 136905372803303)) (node (node (lf 10537361557) (lf 3440987) (lf 10537361557) (lf 10537361557)) (node (lf 34638576050203) (lf 1966272) (lf 34638576050203) (lf 34638576050203)) (lf 990910679573102740) (lf 7449927727)) (node (node (lf 55528894341157) (lf 3416479) (lf 55528894341157) (lf 55528894341157)) (lf 106115691323553) (lf 105180088500219139439820828) (lf 208915598639164)))) (node (node (node (node (lf 1335429) (lf 141304224686305) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 196613) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4765294659) (lf 9298167940976811344028)) (node (node (lf 1433759) (lf 3178785) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 16643981319) (lf 4228259887) (lf 4228259887)) (lf 58829040083011) (lf 7181459523)) (node (node (lf 963870385950048390) (lf 3350935) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638307581975) (lf 16912449576) (lf 34638307581975) (lf 34638307581975)) (lf 14966972615) (lf 13355938164705535279146)) (node (node (lf 6375858207) (lf 3391845) (lf 6375858207) (lf 6375858207)) (node (lf 106115557187741) (lf 123159932829786) (lf 106115557187741) (lf 106115557187741)) (lf 136903762043093) (lf 141303419347177))) (node (node (node (lf 1351813) (lf 3227907) (lf 1351813) (lf 1351813)) (node (lf 89462576903014139050622984) (lf 14630469637) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042021443) (lf 6376054863)) (node (node (lf 3422724115) (lf 3260711) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 14227767313) (lf 16040452263) (lf 16040452263)) (lf 129206509461699) (lf 130307497435301)) (node (node (lf 50031738740763) (lf 3195211) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772813353) (lf 116560447045686) (lf 31339772813353) (lf 31339772813353)) (lf 5839167571) (lf 13429788191944845393964)) (node (node (lf 10625756950164884652048) (lf 3195245) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9298010295745849426076) (lf 136354743648356) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 12765570287955625001034) (lf 203416228479026))) (node (node (node (lf 368657) (lf 3195149) (lf 368657) (lf 368657)) (node (lf 129204227498147) (lf 139271) (lf 129204227498147) (lf 129204227498147)) (lf 1630279) (lf 53332690051105)) (node (node (lf 46732801122323) (lf 3309873) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405347) (lf 16643981329) (lf 3691405347) (lf 3691405347)) (lf 7315628109) (lf 13208364209366475784230)) (node (node (lf 2214830107) (lf 3424597) (lf 2214830107) (lf 2214830107)) (node (lf 136351858475188) (lf 126456320278586) (lf 136351858475188) (lf 136351858475188)) (lf 1531274456545771540) (lf 9298240007368016167116)) (node (node (lf 87650737709102135901454371) (lf 3252619) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015911309471) (lf 51133398294605) (lf 1153058409375531192))) (node (node (node (lf 918828892453732484) (lf 3277077) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315365933) (lf 14227767303) (lf 7315365933) (lf 7315365933)) (lf 14027382981) (lf 123709890961569)) (node (node (lf 30238247673875) (lf 3211577) (lf 30238247673875) (lf 30238247673875)) (node (lf 103916265447589) (lf 1966104) (lf 103916265447589) (lf 103916265447589)) (lf 6376005711) (lf 16175145189)) (node (node (lf 12684894365) (lf 3195229) (lf 12684894365) (lf 12684894365)) (node (lf 11584834534455803985946) (lf 119860995244116) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 47834326425623) (lf 132507192090799)) (node (node (lf 99517413499043) (lf 3539325) (lf 99517413499043) (lf 99517413499043)) (lf 106115557171361) (lf 123709890978005) (lf 16980484317)))) (node (node (node (node (lf 1597575) (lf 141303956250817) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 12080021509) (lf 127005338427555) (lf 127005338427555)) (lf 5033746499) (lf 1826911)) (node (node (lf 1187857) (lf 3326241) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 196625) (lf 7449468971) (lf 7449468971)) (lf 58829979607107) (lf 59930162520133)) (node (node (lf 18143619768329) (lf 3457347) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437260579666835849238) (lf 116560312827956) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1712209) (lf 15906726091)) (node (node (lf 14966595743) (lf 3359079) (lf 14966595743) (lf 14966595743)) (node (lf 139100906021045) (lf 16107913306) (lf 139100906021045) (lf 139100906021045)) (lf 15101272277) (lf 141303419314385))) (node (node (node (lf 188423) (lf 3326211) (lf 188423) (lf 188423)) (node (lf 10920724719606218145800) (lf 15301640197) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11953940565910645915652) (lf 123710025195727)) (node (node (lf 5570224147) (lf 3424553) (lf 5570224147) (lf 5570224147)) (node (lf 26941189365801) (lf 14630469649) (lf 26941189365801) (lf 26941189365801)) (lf 1053962173263995074) (lf 129757741613220)) (node (node (lf 10404369013426501156891) (lf 3342667) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 66524279136297) (lf 125356540198966) (lf 66524279136297) (lf 66524279136297)) (lf 6107619411) (lf 132507057873101)) (node (node (lf 864779649745649808) (lf 3162479) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4228341815) (lf 136354877866086) (lf 4228341815) (lf 4228341815)) (lf 12765570287405265141786) (lf 25233924152))) (node (node (node (lf 630789) (lf 3326221) (lf 630789) (lf 630789)) (node (lf 1053937981860438178) (lf 196615) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12027736546106338197510) (lf 1585320401457348640)) (node (node (lf 46732801187861) (lf 3391797) (lf 46732801187861) (lf 46732801187861)) (node (lf 92484965266054652776169490) (lf 327704) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14832738507) (lf 130857454854310)) (node (node (lf 2214830101) (lf 3359063) (lf 2214830101) (lf 2214830101)) (node (lf 34638710399027) (lf 138550948364346) (lf 34638710399027) (lf 34638710399027)) (lf 121510599237829) (lf 9298226494919463764140)) (node (node (lf 93469629776035) (lf 3449251) (lf 93469629776035) (lf 93469629776035)) (lf 860289795624386718) (lf 68725718605853) (lf 1925339))) (node (node (node (lf 253959) (lf 3227927) (lf 253959) (lf 253959)) (node (lf 11611234469) (lf 14630469639) (lf 11611234469) (lf 11611234469)) (lf 15638143175) (lf 8302034753247350751392)) (node (node (lf 47832447000599) (lf 3440955) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163456660) (lf 12214255656) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731147) (lf 1925227)) (node (node (lf 14832607389) (lf 3162463) (lf 14832607389) (lf 14832607389)) (node (lf 1548349) (lf 128657088397396) (lf 1548349) (lf 1548349)) (lf 1540282755446259734) (lf 131407411994799)) (node (node (lf 810742502000967812) (lf 3441023) (lf 810742502000967812) (lf 810742502000967812)) (lf 141300197728417) (lf 121510733455565) (lf 139104127525053))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32461a78c9098bb00c40168c5c992332443e84cc18b2e1f32657ccc1143e286c6638a43195e0c643d987b514560d4c018802f005a00ac11e88bd108625544cb85590d5628bc51f859719971bac3e94caf805e00ac474884d195d33261a987ce998f00c4017802d005608f445d88bd109a210c474899f12aa0c643d987b50da6156422b8a2f0b2e1632662c59d0f99330e6228a2a998300bc01682cd05e20c6465fcbdf11b932f642189a0996b000c0908cb49977188c4044cb98c3e162a65bc34d065932d650d8cb3805e00ac658cc59047931de63b88c0995f22ec11e4cad8c921642655cca512a9315e62b88e89953314417648e79096239a001c0031435329e62882f0994b210c651c9db0f7d32861d38076993f21244ad4c9d902a1f424cdc99b1392256264dc2f11933256c64bc98d11c932564f7895499272ff44714c91903a292a647c7490d7532364ec8c8b93f627e2642c689190932263668c8798562762642c031005e1aac63ecc130f8131e634486aa98ef27244f04c5387720cca45acc5713f120f64eb88b48c5b20541eac3510f9d0bae62987ce80070bac1038121031a03d402d8a0f005e00ac0008a07107a03fc5118003149e18b412088bb117a213442189f911be31dc513813b07aa223c19984f1106a0ee443180890546201a63bcc3f1906287a621c2cf05e118b61038a2318fa0a5461f8a1f00b6283c0008a070c5a02244318835111e04ec1678c7b1886312e1b986cb909a23ea1eac3d5066518b62788a2b142228241a8833107a60f4404e4003824200bc015800318ed0f565088a0907ae0f5404e4003852a20f407f8121031a016c50780030002281c316808910c2218c4328831106a20e444b888f116a1f0c09e821b13b221344af89f90a7e016c50781b70c4215e436588048c5b06343168c57052a063402e805b141e00044af8c65027a312c446462d852a016c0018001140e086c4598835111e1f0c09e89d90a7e18b4426895f13f230ce2bc8503100920f617582070242063407a805b005e00ac0008a071866288c084887b10fa20c441a888f027620f45278c3f143e320c46f8843117a31e41204c83859e3206017802d05e131fe1a887d098f3081c61f8a1f059e31ec621884d18f231f61dc833106a228aa63dc2bd035e0dfc1c28a2b14a60d4440a841298f30af40d788fb06e60dfc5158351188a104a61bc46b18b520f6017802b107a083c61b8c778482316662c88c098eb1bdc639c451092520f65198207107a290a629c35305e2287a627c6eb0f99311640f8a4a986703d409082070422290c519883d806200bc0168c4508d6276c62d8843145e25544cb85590f621aac62942eb840e0a6c41e8c4f04220baa1b4c5a30f990bae511818d18660da41b8812101ea0baa638c45b0af214143664c4f907a063414d8c3306d20dc4103812101ea313c1758a2298df258c4ef89fe85d700bc016802b048222f44608843108e237c4f082ea989f081c09080ff189d31b61a98c6b903e1f3a634c46b0dc5313e5198a43005e00ac12088c1108e27846224c4990ca24c64eb8930988b30d4620483d831a0a6c619836906e20dbc103812101ea017402d8a0f000600045038c45027a313c511883d146614fc6248c43109a257c4e58c650112218c41a88c9049a319e34887b698cb14fc316845b0af1310e017802d11ba2764175c2eb1886287a631c34d188d312629f8a230536081c507802f005a000c5038a43043622d441c8865011218b445b8a4f187e287c17588dd109a257c379857908ae1b8a45bc7c31892276241eca230536081c07a805d141e00bc01680030002281c2b8810910fa21fc4408835107220f44648865116e0934044821b0d221d946308a4f187e287c17588dd109a267c2ce858d08ae1b32630c7c318bf276442689f9100d313e02d818d0002311409e8207024203d4018802d01fe08445198a43189e293c3e189db108625542358c5b145e317629c855898b716542c64c59908e27843e04c57909a31564ec87c098a728fc37686e298a31f04608cc1111bd313e5198c35148531360448861189720c446982c0989321344fc8808988f0e942094c45853622344188c36988730fc620c7c3149d30fe1a7832e987b1bbc61dc81d0f9930de4698c3698731bc43724c3780ba283c1604c3588d61bcc3714c3380ba016c00180010276092c44988cd93862332618c2cf070a0bb2617c2cd066e084417886d3185b2374615c9fb133d30a634486a8984f0e8403b4c258b2e162a611c6bd0d7613ac3a680769833146460c4c2185721de404e4c1f92aa265c2ac86ab019e07841834c1d8d161c943894c1b93f626aa60cc2b90139305e345871a982b15ec57780ff1679304e4cb8c1193de276a607c1030202301a606caef01ba2c92605c3190d9e302647789a593922692603c213042a2f665ec8012980b033c2ab4c0383c21afa600c4370d4d2ffe4f086a717fb211c4cd4bfb81fe0c6a5fcc21106312fde5f8895e97eb210c46f82ee97e720cc0094bf1909a254a5f2c01303de2f925f7c86317db019c5f5c83510ad2fa6417801297cf004c5f2c067105e279c42a4be386322f864ec8bdf93f623a25eec3bf100d2f6e235858897b3022441989e910c52f5e431808897ab1fac5e9c84513e12f464e589fb13b12f3e59a833f1605) (ReplayFast.packedGroup 6 0x81c50d833104820ee463d837480bb22ec07f8a2301ea330c6668a2b06a21f3c65b8c3f07a20172175c02f005a22144448843108e237c4608d2905d533365118c7f145522ee51980f51176330c68e83350f9e28ac52586ef1436333419e8a22984325544f78986917728cc2ce8cc3005e00b4515831518fe287c51182cd11760c5c67d48bb98fe288c61088ba9a9f1db44024d4d859a0bc26a5c34f0fa5352630f88089a8f1d2c03b48c58b16187c45b484b909623126a2c73b0f5122fe4ef88be98872024002cc8b1329000e00180051886293a6a1c031005e31e26a0c207066534fe22886b89a7b1d3c3a8817500ed34ee3a787ae9a731d2c3d74d37837a343e3a78d0e9a6b2f4c4704d2d97a6255a002c0f50006001407f8a231a5a34be6618d2f145534ce34486cc9a631a243694d2f866a34bc68ecd1d143d34be61f8ce5061a0f443e7805d80ba282401486c3044e00840ec8301060a0e8c2d180ee9a5b00ac01681311112211c4608d29143e1974442884311be00bc51583511a56289c1b382f09a570f2c1964d29805e00ac61f820719d5349e31288089a4b344445e400580060014621cc431a470d2450d4d0d88d61b72621c02d00563432175cc43143d001602d818d0002281c175830b021221f441a888f0276000c07a8a4f000a0ee41b18ce5143e197468ec343143520e64028c8b13091976017802d005604c417a805f861e2212002ca4f00b606340008a0705d60c2c084887d106a223c09e813b10fe20e443289371466000c018802d1a3a0cd466187d10b36165c51d8a2f0b9e14e42ae895312aa2134421896b13f2261c02f8a0f000a281c31185b70cba13cc04484a30ed6203a690c2b50139347e422898897e32fc44fc4d1d806200b40158131110a221c421884511be25544c48c83143e3474186859b0b2e28ec51785cf0ab934765158821102a28ec52986230ba6197a68dc6ef0f99243e3198769101d0c361a787d085d728cc0018a2314560bac1868317121d34664458d179092278c3df4d158c5233fe3318c4589f22012487c02f005a00ac0988889108e2304675431586a61f42187c9ef11bd0bae001802d0056311467f830f062a04c4442888b1086212446f89e31882243c017802d05d5344e31e858a99ff000c07a8cff067a286a688c9ef132d343e3a88076917700bc01587d106a6287c50d82cd047a0c645ef88ba988b000c0c6802d0056311418781311106222c426884913f2278c6878a3b00b6283c0008a071012201c3148623054633f2687c8211881311600180f5188934363df81311a17278c684c98d1115311667f8341188a293a67fc031005a00ac0988883110a222c4268843109223a44fc895513c633fa67bccf71475341e37d87cc8daf1d8c36b4d05889a159a681c84513b922364f3888c9a032024282880699ff202418c87bf0c3e1ed45278559184a28ba67ec089027a218c67cc9e9111d30863e6890f9436084402eca430dde292a001c18d01ea0484001805d01fe06bc6108a3b121e0ee4312880913f2213445d8cf3805e00ac6754ced889633a62548430921f28ac511890f04f6293a487ca23145628ec67487bf13b221344fc805b000233b409d888f106a243c3128809100a0a941e44ced94a61efc4ed884311be00bc6188cb7143d33a66768cf5143e33a4677c02f005a329a676c819149530865158a23035e016c50780010caa06dc44b8831111a04ec09e8cf30c5e33e452788211842294c0178ced19de30c450f4c21805e00b46108a1f059e33ee67682f099f30ee445b4c219036284450483d107a6027401483a5069a104c180832f050a076410082c9044e1d2429586e918421e92679ca2b144600bc0168cf3149e0d444108ce5081a287c1bf8ced05e933ce6798a2299ef208c5254cf399e628aa67ac3a5069a1032679c02f005a32dc50f82cf194d33b6017802b19da237a678c031005a339a674c2cf19d133be018802f005a00ac1a787d10b4228bc29b855912aa33b642188bd19d708f450d4ce98fba289a673c5370ab133961a7832c99c7211c4604cb58f6e23744fd89ca888f111c2b34c918eaa01da02ecc91077203d465a8a2b00ba288c13dc3510659017651583b9000604840d7818d0266017402d8a0f005e00b40158001062609ea670c5e30ab909ee1df83c5144e04ec446883111a6286c13d8a1f05e2237c42188bd058208da13dc353072610241be83010fc209ec1538cdf83b6097a65accb5149d33763f78cdb93b633664f789ec99af210c4f687ee99ab08dc50d4cd38b36334641087cc995f322c46e4c91946632d452780030242063407a805b0002281c6578a23021221ec43e887f106220d441c889711a6223c432813b192204f2667c5970fa5324602e805b141e00bc016802b143632445218a2b036e188c6678a1f059e0bc446e88df109a210c4fc88bd101e08dc14c82c0999f28445048a0f005e00ac5038c3f196e088c1e9809d09e211cc044858d0b2e28bc62e895312aa213442189f9117a203c14c82369923286c02e8a0f005e00b401586c3192228ec3118a2b199a287c16782f111ba237c426884313f222f440782370ede0b02666c351141200a461f8cb7056a089c01081d906020c141d183e701de331e2cb87d0992300bc016802b0b36324450f82cf05e2237c42188bd0479)) (q (ReplayFast.packedGroup 6 0x2b526e1c0ff154136ee16a831a9b730be456c87c5015e02b4047808d15aa36de3c487aa97a72f4c4cc4db3869e0c0217cc2f91086355a4cbc3b9077e103c1cc8ab090ab1d8c367482f869a104a17ccad10d16265c4f68aa503da2aa44178db310aa0dfc17c8ab5074a2b7439286a71b9a1fc2445c5cd0ad921565508aa503da2aa40f083071b6e2b646e88aa51b660cd43e089e31092222c4ec884d12be23a441781ed1552033c42a80ff1b8936c62a08be8983f127c2df4855866a04b4118859f158a2ad41a68aad063a1ed4312857a90631f6c329482f95a225544f68aa503d607940f68aa91ba2265c55c8dc10d1614dc0f08a591422027c0348a151ba62b745508db91b860c1c60f80ef086e02c4009882f1062215403385db1b6136e66e08db90aae10dc6dd4dc395a207844aa899713da2a940f581e503da2aa46e88dd31b862b726e9cab91b8214dc3458a591422027c0348a150e4a1a9c21b8aa11b76155c2f6806710aa20c44178013016203bc183837f1b95374655e89ed15a2374455c8dd315ba1c942cc8dd9958a37562f187ea9ba7265c55281eb03ca2af46e88ab9154225545688069142a374c06780ef016237542cc8ac49baf205c4004dd59b822964508809f1baa10dc009882f1062215403385e50aae14e46d84dd59b72173c6d84dd3954a07840f68aa91b860c1a6e8c5951579373e56a8723103220026e6c5cd086615b26e5c7250fd9372610886d29b8b2ad41a68aac9b672a940f68aa913da07845688dc515ba1c946d987ec9b8f14ec29e8be69b8b2a940f68aa903c20c046e1c3a515693706345872708721a9a6dcc68b0d4e15742aa87271b8136de4cb8ad10d1636e46db4dc18a7636ea6dfc6ef10221f3a6dec12f11d227ec4414db78d4e1c8c3928add1b6e2b526c6c0af015a36326ddca591422027c06980db17cd36e63528aa503da2aa44f681e115aa36e41a98ab49b731a74036806b1b721d7c3fc83009b730c041bf8db70fda2b726dbc0af015a023c04688110f5e1eac37787889b6b0b543db4db386fe0c026d8c7db15812fce3b086dc906727a44194835906a10dc5f94bef97de02226d7c0ff0af936b607f831c9b570b3418d4da98e361c5426584a09b4f03641774ce781ba339a4cfc99f109a27643dd4da590aa019a6d1c3350f81368630f86829b3f206456a4d9d868e1efa6cdc7a915a936666c387ee97ab2f544ee4d978a6e365606e85569b270d245524d91956a208c56a4be990622fa26c7c33506fe104c55a4d899b12278a6c6c7230f5e2b526c5c9f51b13327c2ab4d8793e2211642289dd0f7d361606e82ee9b07201c40485050c563606044877110d226044e24d7f848a09242dc85b7026a04e424f849917cd35f664986a8926b279c49a43b3885a137422a43b1876601c41d84d7b8d121a2c5df8773178935e63f789eb109a27e45ee4d398a6234e2650c3a9194135de27384e30d7135d63bd821f0dbd35ce0de860d0d0134a62398d289ae305142e54d6f88e235bc36e85910ef61de4088809c9adf009423886dd0dc61dec1124d6d8b3a16945c44d6b89d211526b4c77b0f59359e05580af157a2b142cd86849acb1f6c6b1c623174126ae0cd81a7081d16c63f889eb109a26ac4e587130b621eda6b0c3a50605357e23486dc9abb190c33e4d5b98261eea6acc7af055a1e926abc9db0f7535561ff83009aa727fc6a8cd030f7534be62f87ba9a531de436e4d1d805e00b41668ca69a331c8c35c4cfb840e1b9a67bccab19e133ce1df8d2699d7291c3928a3e99c332544ed4cd588ae1b9610386e4999b081c36f4cc388a215aa659c84d12be15e2657c3350f9d32963f58c45991627aa620c003142d283e3b987a4922732bc40248df98de15e2460c9df12c522ee5fb8578911327ec4af405b9112290a001c003149e348c02d48899a8628fa423c0890792219c4e1891280b7222407f8a230006293c07e80f5145600b401587bf13b6278c421884911be222c098805b1882287a02dc7bf13c2211c46089d9109a27e4515805b141e00bc0158a07196e0d341dc832f1012201c69382070c6e06dc44b883110c2022414c8cd4911303d40018a4f111222ec5118a2b068e329446f8c419906289c1e583331436081c65948bb8006293c1a3802f005a0b3417888df1086276c0018c409113000c5278d230006293c45d8a23145603d450f8a33196e0ee402d8a0f005a00ac0008a070f7e27644ed89e3109a210c42489f912aa222c4048131032a222408481b712ff21ec4f38896918b13dc62248bb943e22ec015802d0006293c1a08a3301ea03ec5158d19026206bc02d8a0f0f7e27644ed89e1109a210c42389f912aa23046618807101214144448a3b036e225c418897f0c76317451785931189330e017802b07720c5c1df8a270726103c15e8cd4917722ec5194c7b806200b467048fb87260c0245dca2b19ee00ac0168003149e0d043df89e31092222c09889e1108e23044ed884312aa276442689f901ea00bc4448809062e33aa444c031005a187c32b855d145e16542c5486b93062106044884110d5000e07a88bb01fe288c697800285d70e141ba405d800a2012001c02b005a03d445d80ff1446000c51583511a56289c175813100ba287c1a88d2b144e0b3c017802d00560bc446e88df109a210c47d88bd19e6) (ReplayFast.packedGroup 6 0xd34181856117b539763f186749c872b7456a8675015e02b4046808f0b9a1efc4ed89ef13da1fac3918d830f561f7c3c448e995ba2b542e688e91cba1efc05780ad0156276c4ee89ef13be27b44ff87eb0fde1c8c1bf87ab0ec2201c1dc8e429cbb39745564d83815e02b439187ab0f5e1dcc3748e9715a123a65568add15aa01a40368e5d1d0a3a0c3df86750bee2b142e689db13ba27644f789df13f627b44ff88e90fd63a4439186c315aa296405780ad013e0efc16a8bdd06321d8415187a91b061ba474bc72515913a165568e5d0cea3a141df8e909d2b058432f4e938d221d8c7184e839d061872742cacd0cea3a143df4e918fc62ac2742c9dd13be27fc6dbc8070ec61f7c56848f38fb619d23ffc91911e519d64fc80af015601a403686750ffe185430d8de30d091ffe6db8ad91d0a181c5628ac10c461eec4ee89df0ffd3a3e2bc86cd1c4b26944b24df7815e02a452e808f0922124c22184749ba332344024db79ba23a1433a87d90fee2b5405780ad011a023c68d8db68ffb02bc056808d011e1ff471287ae932f02b405583b9132e37dc2084997815a02ac4cb4dd19ba23a12746ce291009258e3f589f113be258c2bc4e8b815e02b439187250f521dcc5684e8593f219d4034806d1d093a261dc832a9d0f1bac36f4e85815e02ac30c8d910d093a0e4118ab49d031be46394e7f8dee2b5273ec81d15a931ce05780a918e5399605780ad1cc939de73b8ad49cf71eec67085549cf31bdc69f4e778e9202bc05688110dea1eba73ac6231cd7354c4024da388ae162233acda30cea325e2cc8abc92b7256c64b82ee8ceb368c33a85a515b1322670b831a988f02b40558353188d19d6560862f0ce9303e37b87ae92bf0c6c607831890cb2194044495597aa1eea447cc890f75213666d87ba8ceb368c560853f0cea296404f85cd1cd61efc4ed89dd13b227bc4ef89fb12aa25b44e689ff12be16dc2dc8805101215e42bd82a50a06064c20f80bb0112218c4f4888f126e39d455c8607109a2b7273acdf10aaa0564263813b09460db438687b69ce71ba435c4e6b9b4619d419a80ad015639ac4ef89ff10120ee42088ab49b472b04034806d0c2a368c30c4e718ec239be45a88049b47368c2d18ad89cdb14fc3108e069b472a8456286230ffe277c4ee8d9d155202b40558ad5156a20641d28da308251ffe05780ad015627fc402880915aa1d841dc8ab510321ffa735c9dd0f7539a60448867138622740da4e678ec21eaa3ffc7ff0f5539963a487aa931726344c54e638a7e381a6e1c3351b860c6a730c7230d75394e1a884109ca30dfc3f74e47870a1fba421c84313da1faa717cd870fd5386e44489849c231bc437b8acd0d122b224fcce111c36394c4fc8e2f198e2b62717ce531ca22ab47238add0c3e173472e884c93f3394c7238add1c36187c2e683351c5e2b64426cad5015e02b43de89d913b6213442189f913da20143f587610e461eaa72dc0af015a396a72fcab506a62aa2717c5971c5d394e047808b1ca539761a08aa09ca3391c56e861f0b9a023c0458e51066a2ad472980ad0156104420983b906fe202472acc450fdd394672a8e510f7e2b6272dc7af0f5a1c8c3b08e598fd6395e62288049cab2b547238add0c3e173405780ad011e022c4ec89db109a210c4fc89ed100a1fac3b087230f56394e3348e4c9ca3386c727c5971c9e37d43e84e4f86a22ad2726c5c10c9d392e66c89869c931f4c1a8882a9c8f386c047808b0c02181c3274e459a3e1eea721c40f1569390609985b89c7f033c219856a9c7b07b46144e1b80da01a470d85c10c291ff605780ad0f5a1ff43d44e3b8e461a9a624cc49011138e605780a91c6f11ac379859d092138d62ce87d29c6703741784e3184221b3a70dc6670cd2386c56c8e2f9bb61f3265ec2110f6e1b3c65e89cc9c5b0c64715c9ff11db277c4764e2993fe268e4ef89a29c3f280c64f85549c372ae4708863d158214e470d8e1f1551389e19d87c09c4b1cf43c44e1f8b9a387c5508e2381ba38866c487c09c3f0d1c5504e1d8fba2ac270dc6691c361fec3ee8ab518c702b4055808d0116318c1ef840e98c702b40558c629c37384403680690c3a18f430d4e1988ae32ca70bc967131a23c270ac96113de2732709c21115493846047808b0b82194a3ffc7ff081d347e68f89dc90930bc4472884912b637c245dc8bb1be1383e0f682f49c1b07b463c4e0b86921f02704c88913b1381e07f857a9a2f345c4b34e0392a603fc426895f0af537ee6fd82ee9b1b36342d28ac49b1b2b446ed82f90d161a7405780ad0c4a2b546c686a9132a21344fc8e030f5a38163b08dcc9c0702bc056806d00d62044402875f0ec21ea2700c761100937fe2e686829bfb14dc2aa4dfb911223726fcc3b9101137de1a88aac9b1b1c946c6881115b937d656a8df3903e2ad26f8c5370aad37be0d886629ab7356c3544ded98261aa25e8c7b717a21f026f5c7bb15b137a611086e69bcf08843714de58d161aa26f1c81715a9378662882f49bbf30fc5564ddd932a1aa26edc6fb15a9374e3b186cc9ba3204456a4dcd8c4a201217cc2f9156936e669687f085f30be456c8db906a62a940f68aa89b730be456c8db90f9e371640f8ad49b730be456c8aa503da2aa434e80ad015601b403587c508260e943af8db90dde))) (q (q (ReplayFast.packedGroup 6 0x22c243dc9e710f524764ef891c90db277c436494d93de3aa2452c9ef114921be4f7886e818b27bc062494393de25b247ec9ef11f9246e4fd891a914327ec450486793f6219a48cc9fb12d509e648c827890d32464434416b923205aa42fc91910bd241648c8904914726344514941931a25c2490c98d12cd141e4e4850689b3272426c4429939210a20ebc9c903ad1ede4ea87b6923f274c3db491d939e1eda48dc9cb0f6d236e4e887b68d37263c34d48d993221a6a468c9930d3515264a88548915325342a448a7929e1522283c9430a0d13664a084d88853247c21448a5923a10a2451c9210851228648d842885bf236416f489591b60b7a13cc8d104f1075e45381d690df228c0eb486d914a075a434c8a903ad219e45081d682d722540b540c590da031242fc86f01890226434808890b7219c044406790be019a42cc85900cd20fe42d8066802720fc009483b9076004a41bc837002535be00f8d6e980f01046034f2d8f7e2eb2795c3471c453abe3448eae98c70e946314e5b8b46396a36bc6910dad3ca637683da9ae7206c6b94d1d86763472083c03f020d0b0605282c0836b028c0da41b7814606da071c02d01c507d601781f483e300bc0f841f3805e07ca084c03f0211041601f8104842f010410b42198082086210dc04104351176021845c88bf010c22f443d806210f221dc031087510fe018843e809f00ac0274521814e1482291c0a70a450146015805081c300b40704f278df238d2792c35311f5311e40a8c469a8b1ba46a24d6b807235aa23ac04b08e914d6057853481db00d407640f1806a03c2077c03501dd0b2605682c8858f02b416342cb815a0b2a0dfc0ab037d014e0228052838302ac0e04c1980963062089c0470225045602381148233011c08c4117808e045a115c04904550896024822481e700d40794205806e0812114c049045108b6024822c844f0124113445580721152100c0370401080e01b820283ff00dc0ff4e9789ba3a5a1d9c0390765319e23986e6939b27bc4e68c669e47190c3424f218f4e143c3d74f1f86722fea4d8c9c913613c76235859909113c6e4f687be9e33322c4024f07916a3732470c9df11c126b63178b7690c727bc4d648579e161da4044886313d2215c783872d0e56019a78bc44508613c5622786c093db27b44ed4f138a7e2dd2788c0d102553c3e39f874100ed3c360b387ee90c321840444f0b8bd23c261c687ee9e0f1fb43f5838d0716179c0334f05854a0a8c18c4f03878e3c0631588089dff03641c682ee9dfb059c177485d80ce260442e4efb8c5e3be629f85789def174c5bb4ef5859a03fc19c831d1c2e15fa779ccd912c13bc618b812a9ddf06f42074eed8d122dea419c833002524a64c0892897d7019c5f588d4924f275c4934eeb819e0bba492c9e912493ba63b088030afe115c3704ee78a3e115c2484ee58ec23b8e22b86dc9dc3174c3f54edf81fe2ba276ecc6f1c0d3b6e01080cb06fa1f8412f49ed93de27b43f64ed989c21d7276bc6231dab1d8c4024ed38c3e39aa768c4450d713b3e1bf87ec9d9b12dc2184ecb8a7e2dda764c7e116fd3b1e41185330f593b1622786b89a8f081c07a83308eb31d346a347578eae01d43ac492d93ce24b2761c6a90d5e1a3421d4ec1903e2e0275fc2d5077e0dd275ecbdd16693aee11083328eb701cc038875a87b711a437143d987b6025c1ec4eb98f7e38242bf4e9593e226242f48e950fdd3ade1e3863910113ad6308860f00ed3ace305860d00ed3ac60d583dc9d5f1ef464386d29d5b0c14180817b01dd3aae01c86bc9d5327343db4ea78d22302a752c2110ffa1b32690c0491a413a8e01a80390ad53a862ce8d0680bf017c1774e9f859e0b345994e9d8b2e15a274cc1ed1d3238f274dc1a70b213856344868b177536d66da8e151c0d21864f388609d33324c1764e97885a12ea742c5a317413a0e3db8e150af13a0601a80390ad939f656688f315ba01a456c8ac90b9a1eec4ed89ef13da1fac72ecad50de23a2a4dfc9e7137d37ce3788ad49b1b02240828867138622026c1c2cf05d9359e2aa88e993361aaa034c06915a91ff6604831880d301a44088d830df61ff2034cad50cea01a42fb8ac511d2173472e8d670dea2b243ef8d8c9acf2b746f98d669cbb2b544748d831cba01a272fcca51b9939762b88e5b8df637da721c7250fd537d605780a908ae122a034c9f9015e02ac034806d0c3a39f42d286849a8b02bc05687731a89376e2d18e8092af277c4ab4d839bb637d44798d8315a926664ef89989b071f3c56e88e90cea17346c18e43158a17dc55c8aa10a6e1fac4f889df12ae155c06e8e5e9c8723a456e85cd1acf189472d48e98cea1f6c474488793be221a474cd6711d22b6455e806900da165c2cd861c9acf359c5568add11d22b6433a85cd1c862aa43ef87e315a22ac41c28d790ec62b545668ab51c9f207c68d4e4391d22b6456a8ab51b6f207c18a4d6791d22b644fc8db70caa39f46b34db7957a23a456c806900da393c30e48e9957a23cc4744d938b2a2f6a474c8e913bb364c55048e98f7e2b742e689db13de27b43f7837f13ba277c4ff8e4311d21ee433a806900da364430e88291cba2b346db8aa91c8e3a426dbc0ad01560d3420483b91b6d39762e689db13de27b43f7837f13f239745588e471552) (ReplayFast.packedGroup 6 0x293c7c0833515f2212606e88489ec33d747b08b53169a29bc5578b1b16a22d3c2e785390f7639d44ed89d913c632544a188891916262c6f885b90b6e15ec404865b01be035c7be4f619eba3d847b483350f7e276c4ec89e3192a0c3c4a188891916262c404880507860f047b982cf19063e345858b0d160a2a8c5318b07161214fc7bb4f8d900a0c3c64a8f8d16f62adc53b8b7716ea2ba40f6853f0af20bc44a6850301a23dd63468f749f1b3e2c06e82f103da2e945c58b990b9e37c27c5ca5f153e2bbc7bf8aec9f130e045f34f699ed22e0c5278a5115b22eb458a8a9715ae2edc5d08b5d179a2e4c59785cf0a720b3c5b88f8113fe27f45018957123a250c4c585571f0f1a343478f858b72197c05a815901ba2fa409b8f83912e06d27c0c2cf0a72173c0f68809100a0f0c1e08f5f06863dfc4c4898712ae230448e89430aae15e4346868f0b7202d42818bd89eff14e42e7865b0cbe231442d889d036a055c0af85b90aae255c4b74f5f90123dfc4c4898711c2250c7af8d829eff20241e083c3059e196c32f88c5035e2f5c206893706fe32846c184c311ba246448d85b70d1a1a2c2514f699ed22d4c5a68a6f155e2d445a785cf0a721eec73a89db13b2278c64a89431112322c4c585570b7216dc2bd88090cb6197c0af80b51efb063409d84f3054a3dee67c8bd69ed33da47b78b0b161a2c1457e8b0716120b3c29f8d531ef3298c50d8aa310120f0c1e087bb1eef173c4ed89e3192a250c4a6898b0aae16e42db868d0d1e196c05a84f317b13dbe1a28b1f164a2c8c2e785390f7639d44ed89d913c632544a188891916262c2dc8809026e0f047b94f699ed21efc4ed89d913c6325418789431112322c4c58809100a0f0c1e08f73059e320c7b78b0b161a2c145518a63160e2c2429f85790b9e16dc2bd894d0a0615542ab841901663dd63478bd89ee72c7c5928a67154e2c8c59085cf0a7215e42ab865f0b7215ec281815f016a046c5eb887301c13dbe3df89d9191620241e083c3100a278c4c5888913b6250c1678f6f16f62a1c5638ba517162e6429f85790b9e25342db85030cb6109c38684c517ae24dc2514f6f8f7e276c1878c83059e2764645880907820f0c4f1898b1112278467181ed05da0dfc1c18381081a102c0d782bd04720904103804101420cc407a8f6f16ee2dd47b8c53f0af53dbe7b68b97171214e42bd4f6d8cbe34542f08bee9ed33da47b5cb03068a2c727b4c7bf13b627641878943191620245b08b03163a2d9c5b48b6316ca14dc16781ed05da173c7af4f619ec23d9e4ff8d031ecb1efc7b1cf63067e0d1458c4f6395fa0cec57f4f619512202459b8b39167a2bfc58c8b3f167614dc1a282cf03da173c3df89db061e250c1768f5f86c616e27aecf59172e3d6e3178b889eb3188c3128b869acb35945d64f5785aa0c627aacbad0ba62e827a9c50d0a2e12427a8ccdb1b953d3e07583a306053d3607f857e9e973d2c57f834915c53d2e1a0833f15bd3d265a18725167d3d1e0cf81c09e8b1d6403b84530d7d3d0e15982b703bd087e10f86e69e832d1c5448b5c9e7f2edc6e58bc49e7b1bdc35c4f3b8de21b7279cc04b008e163279bcae515122b8a60acc1517113cd628984c09e67145c23a48558d222152798ceab16953cbe1df8b349d572a2459a4ea995122d1254ece1515331c943534a958d161a9a548cbc30e4a2ed2546c0371d552a261df8808950b025c328464d806e00d4182464b8c9a02643254a818352045253ec44d091529e6221848a94eb2cfc5068b1894cb2bb407f8b3a93af275c53287ea94e329b430c856694db15ac0be856694d3043c1964a658fda0e1459285d3164528260108a0894c301cc0a64a5d809601243734a5b8d1208444a686d3142b15dc18e49df83b6277a506c1ed1861282607489fb860a0c0c145820093af275c3f549ef8b461bcc3e949e98b46279e37c87d293bf09fc0ff49d796a6174c5a849d583d630a2013ca4d004d274e51a89d293a328c44e849cf945a273a4e5ca251395272652a89c8938728f44e149b794a226da4c9ca49132526465108990931f28644c7498d948a26324c0ca41130125ee50e897a92ef28a44bb4971947225c204eca15013925b650a896c92d7284c4b540458066011201dca0b0075245e014891680a700cc029404f8142013a028c0a100a1013e01e804e80a300f4028409d941a027200fc01f0139007600e809c8037006c04e4027952a009a4e9ca7d004d274653c8026939f29d401349cb94da009a4e4ca9d004d270e5428026936f2a6401349939522009a4c8ca69004d263e5308026931b2a3401349819512009a4bdca65004d25de538802692e32a04013496d94ba009a4b5ca5b004d024e049802681230244013404b8096009a024c049004d01160228026807700ec01349179412009a04ac095004d011e023802680cf245c0334013922e004a44fc917113d21e648b8878811326040444967930225ea49ec9811279216e4e1885a907f270c41f483b938620ea49dc9c3127523664eb88d8914f275c453483793ae20da47cc9d711f122b64eb88ac90ff275c43f487593ae21d2429c9d710a51a6e4f4869a85bf27a416f495193d226da4a7c9e912ed24de4f48936919327a4464487393d221ca454c9e7115124364f3890c918f279c46348b193ce)) (q (ReplayFast.packedGroup 6 0x24747e4c68f0d1a1a2429f89ff13fa23044a185790af616e42db8c4102723e5213dc2cf0a7e09ec7dec94d13fa202213dc5d10baa07b429f868d0d1e09ec54d8adb14a6349c4ff88e111822bec2bd8f89868603e47c48d8284f71a2c29f8d2713fe23042bd80f51f861a2c13d8fc71c0e3ef27e3c7d915e93f060f682cf0a7e152c7e0891b123e2534741898511ba24844a089fd0af631047ddc1931f5e010c1e088050a06216c4308877113a3f1c2dc865f026a3eea7e3c2cf0baa17446d2838105e6360c059834301c53f063448fc117820efc5b98b4906a21f3c7e2c6ef17953f0634586891f823f0e3ec8b6c9f833efc1a887cf0fb22eec3778bc29f7f0efc7dec7d916853eee1b181b50686360a7dcc0bb0b7d3ede4e287709f67168c7d8c6f30f99312602183c1100a140c624845e9f5f029c05186629f5b2ebc59282cf16ce1f645d4868b129a27f47d58a8916793eae1a88f618b461f424bfc97f07723d827d3cac1003e006c00e89709f3b262c2bc8f6f9ede196a7c9ca3714fe2afc5848ba103da0d143df8f8113b53e4621e801312553dbe21184f50aae155406b84cd1f4d3d867ae8f911ec220244ff89fd1406255c4608d0313163e4c7ce8fad1f5e14fc2bc857b1f562c147b78b829f57250c62e85cf0aae16dc2aa865b0cbe057c059841f098e029c7d54faf97263dbc5834fad976e3dbc5864fab80863ec47d78afd1f530b3c4a64f9d96122e847b7cf6f0f7d3e4e5858bad1ede3cb27c8cf5d16a62d345138a6f16aa2c6c5a88b4f0b9e20247d6853913fe32544a188c11bfa37c42dc85b7086e037c06b8fb29ec33d747b08b7b16ee2dd458f8b85101214fc16789ff1f5624727b0cf5d1ec22e2c5838b8716422e2440481ed0a723e444fe4f618a6e3d845cc8b231746202416789ff1f1e24727b0c5371ec228fc5438ba5164e173c167880913fe27f44ab88c1123a250c2aa8df10af2108c2db84c701ae3ea27b0c5371ec22bf45928a1f14ce2a9c40485cf13fe27f450189571182250c4c585551be215e42bd85b70cbe10e421b815f01663ec27b0c809059e14dc4ff89fd12ae230448e894318ba15e47b085cf0b6e13ec7c94f619f3a2eba4bfc97f1ec13ed648c8c1b1afe1c524bfcf5d12fe2d4c5a68a2714de2abc5aa8b1b16a22d3c2e785391f5a32544a185551be216e42db843701be035c7d989211112280c4c28809100a197c0c484ff054a3dee7bd813a9f6715e42bd8faf031a253409d82d1106e22427d6cb4d16a62d4429c85cf155e29bc4b0898713fa15e42bd865b0cbe202440284f5030e0a94420885b1296224c7d685b912de255c2aa84390a413eb60c380bb02ae04ea4bfcf5d12fe2c7c57e8b25164e287c5338aa716462c842e785391f5a32544a185550b7216dc21c8437026e04d409c8fb10af224845018809100a0f041b684ff17ae253434788329f63344427d8faf129a0b6c41b8f9512722164251872913a93ebe344868f1f293eb658f8b210a7225844fe857b151232be07a8b1904f62c724bfc2cf1eba25fc5bd8b75170a2d845bb853f195e25347d5c68b1f4b1f645bf4caf96ee14fc4b089fd0af62a2407a827b166d25fe1678f5d12fe28fc5868a87158e2e945c58b990b9e14fc6578c95128625342aa8df10b7216dc20e80dd01ae04dc2638fa50af23ea627d8fa7887a248c4968be90d2a117a7d2c9211112280c4c288091f470f047bf4f8790fe2192657c53f0b9e2b1c54388bd12c2261c4fe857b0cbe202454480f5035e061c1e08b3f16d23dfc1a884110686047c19882bd040e08fa4bfc2cf1eba3e1c29c897f16162a8c50d8a630b9e3e8c64a894d0aaa1a243518b0f1f021bcc6574fa3960e14e44b08fa193fa15ec54480f515fe09ec5814f9f95123d7e4a689fc92ff14e47ae8f5f12fe2ebc5b38f9d12c227f42bd8a8901ea09ec59e4f9d859e25347cdc68b1f2f1f645d4497f8a720b3c2e78f9712c2261c2bc857b0cb6197c27a8c41030e3e6c19b8343020a16e44b789571f262472082c187026a04e40da897f02093e6e05384f5008607b429c8f9b0d1a1a3c7c9895312ba246447385b90b6e360c09a8139098a3e227c9c68f0d1a1a240218df101ae3e4a7cdc0a703da14e4167891d123e1edc4b78c9f11ce16e42db8df11b0604d426280dd07023e660da883f11393e5e2e78539059e32544a1894d18ba15546f885b90b6e1a24346868f0d1610e406f80dd01ae04dc7ca85791112261432d865f09e624ee0da84a3127622727cac04309f63e4e22f801312653d7e0f68539146a2e5455e8abb14f62e242e78b631f22261c4fe8a8910122ce41e183c106a23dfc1a18f5e9f2329ec55d8a33059e25347c08689066a2e3437987ce9f0f3d745cb8b0917462e1c7c3834315d93e3e3458f8d8fb22e727c3cb650a6e07b45608a39157e29fc51b8f81117a25844c389fd0af215ec5448809100a03d459d83c30782140c1a888410662252c1038239057a104420581af1942198c26185209f030b3c64a830f129a0bc46c1868d0d1e037c06b838117d236947bec5e11eef10e42aa4f73894620dc49c4f6996f22ddc3108b749ec33d747b08b83149e2eb458a8a97176e2e845ae8bcd17262cbc2e78539059e3da44ff89fd1406255c48e894313163e1c6f84f6996ba2dc416785cf03da2b5c54b8ad914a2) (ReplayFast.packedGroup 6 0x25fe13d8f5d1dc625fc5d18b950a7e400a802cfbb1691400e60a8ff31692400654489ff1182381c57d4ff387aa2dca7ddca89077e0cdc1088fba982b1bd45e5497f9eba25fc5918c1516413eee7158f56982b14fc58e8ac107aa2c6454489ff1182381c5704ac18dea2cb24bfcf5d059e25fc5cb8b890a7e2d9c3ec8ba91fbe2e9c37583d5167a2a246378c1492ff3d745608b0712fe27fc5b188ed1f760b3c7f983d516720efc19b8bf89fe71bd45c84fbba0022e32560c2cf1f762d943ec8b9d1f5a27fc47688c11346400c3d88ac117361bac3e7833506a22cec5328e85877e0c6a560c7630df21b3456087b908ae3a147f950039fbe15ec5cd86eb0f9e0d445324fbb859e14fc7dd8b030fb22c447ef8b0f0dd61f3c1a88adf15fe3b745444fdf8d221d8c4a689fd10093eee7ef8fbb20031bac1b44fff86a22dba7fece0716893fde058810101f201241108ae29f773eec3488a45159a2dac5de87490dea1ae422987cd1942157c4004ff388a23fca7efcffb0dea3f7a7f9c053091d3eee29f82cf0a963a0c4a6891b123e115c4b0898713fa23744a0857b101220146208fbb0ec207847fa8ff71fe63fee3ec8bc29ff31f645dd4ff78ec63fcc5de4ff58dd61b727f9c7491fe31bd435d4ee38a9609ec34e8f5d1dc62e8c5d78b31179a2e5458b853f059e0d143df89db13b20c3c4a1894d19163ee2771cee3164a2cbc5918b1d1fcb2cb45108aa90fb22cac7e787490d761ae42298ca1100239d475a8761050a1e9a7e7ce750ec62cb43748b289dc73d747718b93160e0d1445a897f900a1f645c78763172225fc5c64ee39eba3f9477187d916221a44587897f16253b8e7ae8fe51f9e3b8a7f0c7490d713f3e4ff8d031fce3f8c3488fce9fbf1d2469f4ee39fc2250c18787b10d3a20143b08fdf068a3fc43ec87bf173a2764348888917362e7c2bc86e91dc53fc61a28c8310120f041e188050f62152c7dc8a8315861f645d486970d321c343b485bf10ca04e441b4fb9868a320c40483c1078620143d887bf13b2278c444898b0af215ec7d7804308461b142818fbb10ca078c7dc88d89fcb0b3c7f28b15161214fc7f7c94d1aad3f961678fe1129a14fc2a08543146e29fc55f8ba1068a1efc4f089d91916202440283c307821d843ec8b9d0ec61da45cf8b9b10ca1ba441b86df03c6092410381d69fc3276c4fe8fe71fbf20147f187631f9f2f245df897f8e921ba469f427b9eba0d744bf827b17722c9c5c58b99059e14fc7e78bb71fbe27fc460891d16d21f645d9869117622bc47038b3f06a21f3c3778bb49fbf2a244028b3f16d20d443ec87cf17661d8c5da86ef17613f3e5c5853f059e2e945638a87161a28fc2a58fe713b627644f1830f128625344448c8b131615e42bd8809100a140c2118193078221947dd87d903c62ecc7dcc8370e1a3ee213dc35d12fe152c7ae827b1f9e2e8c5d78b31179a294c5ca8b170a7e3f9c0f68fe49f9f3d747e78b93160e28cc55d8a7b16420d147f381ed059e276c4ec8d11061e322c3ec82ed101220145c7838307020f0c1e0868b0ed23f6e3548bd70e4e2fb27e7cf5d1fb62c9450f8a67154e2cbc591853f1f9e1eec73a89db13b2250c4a6888919160b6c16e85790af62024281819307820db443285bf083e20da7edcf5d059e3f6c7f08fdf146e29fc55f8b09174207b41a28fe713b627643ec8d11061e322c5ce86a905da3fb640488050ed21c9c39483831fd70f0c7f4c3c117dd3f7e167853f123627647ef87bb16293f7e167853f123627642a581ed1fce293c167853f129a27f4404891f1282248448d88dd130a3f7c7414fe7868a1efa7f0cfdb1eba1a2c7c6868b1fc23f027f2c9db13b2278c18789431112322c4c585790af63eec4044fe18d163f8c1a287bf191a3f827f1c7d917893f860f6868b0f62152c3ec8809178a291c1a287bf13b627644f1830f128622244c585791fbf3eec2bd4fdb859e2c2c5cb8bad0a7e0d143df87d913b62ea4345894c84f7152c7ae827b172a2c1c5198abb14f62e1c5908b8903da0b3c5b187d9171e1a2c7ec89ff14062384476891d1316151c2a28fdb16720efc19b83190636360c178820907060e0441b8be910b221c42e880e31fbb046c32f4fdb9f562d8a7ecca89100a2ce43b18fd797220d447c48b8c84f7152c13d8a3714fe2c245918ba303da0b3c5b287d9173a1a2c7d689ff11c223b448e85410a863f5c59d83bf066e0c6418d8d8305e2082407f838301c620ec43b4fd796ca1ee47e4c3511d0a1f425f5cbeb05813eb6544880516761d8c5cf835117363e2637787ce995f1f441a88ae684f714fc7d6827b077232bc5988a9b15b6294c58b82cf03da349c4ff88e1118224742bd868d0d1e3f242ea85d11f122bea657c3b90a7e32bc6938fcf13fe247416a8fd596323ef67d58b1c995f0ee429f82cf195e3ef27e5c7230d5132be7e581ed0d1e1a341dc853f1a4e27fc5018fc911c223044c585d50ba215e42bd8faf008631047c4868b1f8d09ee29f827b16623f3c7ea8d2713fe230448e857b05aa32ba7eac3bf16322c741a887d90f9e2cac7e889ff118215ec7e9c0f506593f464028763165a1bbc5944fcf8d163f363ec8b2a9f4304e45f3427b8a7e0b3c13d8b171f96247c4a689211f413f2e3458fc18fb22c4213dc2cf0a7e3f0413d8d2713fe)))) (q (q (q (ReplayFast.packedGroup 6 0x7042074e77976e165c3e686fb176922a6167854b0ae20d1473b8623173228dc55f868b03da1ef44ed8d11061e253435486ab05da0bc405c87270e52106c1c188a91b4939de2ca8345059e1ef44ed89d9191620143b18e770d16405e0f68da29cef2ed45d88e3f8de2406a6d1cd11061e1aac71f82f084f7041473b827b0c3e368c5418baf14762b0c5858b97175a2c943ec83450c6618d45d48d93202e2e9a6d1c27b0c3e39dc082862316122c8c5d18ba1068a1f645ce8d930b2a2e6c3b186910f7a27844d28da30d99405e3de900f93b639944f04ff78d2e3fce2a2894c9fcb06d43324e65934a0b3c348894d0a8e15146bb86cf0ece219441b824903c6075a6bbc20f04162f6213dce77020a09ec5d78b0b175a2c943ec8345175235dc5d387631cdd35de8078e6484f739dc082827b16622c5c5e683451aee2f043de89d9191620143b18bcb178e3f3e39d8e789aef35dc732c8b5100a1d846864d778dd22f2a13dc27b165e2c8c3ec8d77165538663b18e749aef3f3c70c89ff1a061efc7f28f6a84f73fcc7fb827b13fe340c3dd8ad914a211442ca85671d6a1d5435c427b8d86201413d87610ec61d2473287a50f4e3f0c1628a8d1aed3fde7f98ff713fe340c4d187bb162a3eec7f18b470ec61a44366845708a2165462d8a6d0ad6043c0764ff78d861bdc13d4ff39fe63fdc4ff8d03202e406e6c98c371a1a146c0d4864ea0331efc6ce834515bd405e5df8fe7161d3fde7f988050ec234347fb50158d7a1ae4809c28d03fd3ffe3a487a49fef20143b08a45159a2dac13d87490f4a1e9c1628d779d6a35dc65088009fe71bb437b8bbc9fb327fc6818fa38f762f227cec38103d20bb27c2c241047e071410d4e77820a165c3e686f51796165c3e686f51cee3dbe5cf8f378c462eaa73bc5970f9a1bd473b8b2c9dc7151c2a2813717b139de16785970f9a1bac37a87d11d4609ec4ff89fd140623844a1898b1e6e173473b8eb504ca1f645d58b9f066a0b3c4708c81134623b437a85971f5e196c7718f6f0f62151c2a28bc30ec6215436684570b1a03d47c2831b1ffe2d127c2c4f500820f0c1e08bd71066082c5894f6f923a16dc2dc8fdf0d261314279813509463d0649a8da49e6f165c3e883350f9a3a742b380cf0d620bbc4bfc37f100109ee4028ffb0ec62ef2082cf5d04f61a744bf8105170a2e8c5d78b3115362b6c5298b95162e14dc2e782cf1842202454483c307822d245b98f37179a0d143df89db13c632544c5855701ba3dfa79bc6f907a9308629b89ff1406255c4608f9d123921e65448ff31691041643c8f5d020a2dd45c98b07157629ec5c38b21171214e42e783450f7e276c4ec89e3192a250c645898b0aae16e440480dd026e3e8a082c8791eba3cdc3ec8c21163e2bf45928b2f16462cac29b85cf1c3227fc4fe8a031182340c4a1898b0af61efc2dc865f06920cfc0824e199512201458c87610ec62cb458e8ff7165130867ae88791e6e1f641678f410a7e30845858bad17520d147ef8f2d1c322e9a7a0c2cf16ee2c245d08b9d0a6e0d147ef87bf173638664ec8889191615e4772880498430b3c34e853f1ede202461083c307821b0c7ef8f84984314fc167835d151220143b08fd92022173c7a08e190e921e9435c851f0866196c61085549c3320143b08b13068a3862659ccb313b13d067a08b711fee2f22808cb3716c22e047fbc7490f4e1b7c35d82c5044207fa7eccbbf1fee2c3c5de83450b9e1d243d287bf0a3e278c4c5865a9c331efc36e8e1913b13cde79b8b25165e2c8c7e78fcc9e6f0b3c7ec853f1e6e2eb43dd89db13b225344448c8b0af220143628ba7201f1ba45d54fd996ee2e8429b87bb13b627644a68889191615e440286c517361ba45cf4f37859e1a7429f8f6f10123cdc1e183c10d863f7c3ec8f859fee2a3c5678f8517893dbe29f89ff1406255c4608d03123a262c2bc857b0f76010c6208b830b9e3dba79bc53f059e20241e183c10fb23f643748b810b9e2f245698a931e6e1eea7ecc53f177e3fdc5658a8b1f0b1eec2e78f3793c63cac4c58f7e90f33d7443c8b75146629ec5c38b21171214e416785cf0fb22e3c79b89ff13fa280c4ab891d1286262c2ab86970d323e1279bcfd916c521e634e8f5d0df21f6479b8b2b163e2c9459185370b9e40344ff89fd1406255c46089431316155c2aa85790af616dc2dc865f0166105c24c8135023610f40708879125540365448b1907aa2c727fbcb7716fa2dfc29f8fde9e6f0b3c3ec8f5d1fee14fc79b8b79150628ec5618ba90f9e0cd480589ff12ae2384460891d0af61a5c34c8aef01ba03e46f882ef17d2176c2eb83811b49402e5448b3d07aa2d9a7fbc2cf16ee2e7429b87cf066a2bb406e8ff713fe255c470855905e2400e21981e10d793fde7d68b649e6f0b3c3ec8f5d0a7e3cdc7ef8b111f762d0c1ea8b6c9e6f14fc7ae835d1fee25844908c9514062a2480583d51e6e401c59b4ff78d3a400c29f82cf0af215ec22b8c411fea1b8c3b082b7100a27fc4ab891d08463fdc11283d520172b9c8038b609fef0adc0218a8d004a070c0ec8ff70d7620cc3a18749125e1e14278845ea00714fc521900b11be010c1678b7d0b9e400c805ca8916820f545b5500998de2012803c0dd0b9e155a801c9ff1406255c48e898b1edd3b8e37586f51779) (ReplayFast.packedGroup 6 0xbc40f48bed0fb22f5c5d483c1048e1dac1bd8807120a28127cdcb0b059e40cc46e8f9b123540ce0f68f8f059e0bc4805c0dd15dd3e3e1a18aee84f72ebc167827b174a2bbc06e900b13fe255c47085570b9a3e3a805d00b1f271bd45d54f8f85de0dfc40082bf8e922eaa13dcbaf059e3e5c3458fdf123a2e9c4ff900b0dde2eaa13cc219020a09ec13c8345057e188c315862916ee28dc53f8abf17463e4c5cc87bf13b627844ec89e3192a0c3c4318ce31916262c8198bd710ca218444b88d31f1e3f047ff8d950aaa155c06f8bed099a3f927ffc5e50bc22fb27e0c3451f3b0b3c7ce4f8f90a62ddc55f8a7f146e0d1416787b10a7614f441b81e305e2360c06f80dd0a9e0e040da8bed0cca147c262804f173e0b0437b82370fb23ffc0e68b9d0ec21c6a15fc27b068a0afc3df89db13b2278c645898b100a3e3c7c98b9917461d843ec8b9d0ec62e7c7e08b9a9f270d143df89db061e34443dc82cf03da3e4c81bc2f120231ec42a886aa9f1f20241e083c31f5e20144a18c95059e14e42e78f811efe25342db85550aae197c00580830e1a131c06f893a857f09ec1a28b850f7e27646458a89100a3e3c15f8b7a9f1f1d843ec8b7f17021d8c5be86e920210afe53b8ab7145e38fc7d2427984f22e145d18623057e20247c08afa857f173c29c89ff12ae365457d427984f20afc3118f8f174140d620e843ca0670f04403876b1f193eb62ce8faca047078c0f48dc69f5b1be43e64f8f8c463a845cf42bf857e2e845b28fad1f193e2e64c855c857f202415f8b831f022be215fc80510120f041e182cf057e14e42e78f811f161f644c4898715ea24744a1870d0b6d3e062e78539059e0d0c06e8d9512a6257448c88e70b720d8c1774f798686326e06e8c9b1b290afe4028a8916c22cdc1ea8fa50ec63de45c0427993fa250c4ff82cf1f022e0c5278a9715ae2e8429c85cf0c4624742dc85b7026a04e409b8fe3084e27f44a18a051afe1a6424c849d0e0e20cc5f48da517ae0e040f482bf04f13e067c086231f1d3e067c08f8f96ee3e3c5cc859d204540c629d853d17d1408e3e686f5173d3e3e1678f8f03da27fc4fe894d0b3a23844cc87d1066a1aac2a882f09f0327fc4ab8f8120463e9429c85cf1b2a3f1a811c9ff12ae1674811502f8dea2bda811c2cf0f9a1f4481185390b9e3f7c6ca8af10dd62bca811cb7b16c21bac1a88b7d1f762cda7c0d0231f020cd4816c59d0fa13e060f682cf205a27fc47082cf05e23204501898b13fa1ec47d78fa501ba297c7c0502d93fa253429c8fa4a04727f4167868b129a14e42ce8b610f9a1f441a88b3717023eec7bcc6ef16f909ee1678b17160a2c2429c862304f62c546a988050ec23de458687d916223f7c5878b131f831ba46864f798c4614e47bc427b9612188c58285cf0a7209ec7e04c1f81ba2b7a13dca6314362a8c1678fdf161e09ec4ff89fd123a23f44a18ff70d3235fc2dc85b7026a04e409b8499093a20dc42c886507020f041b9427b95122c4c57f86ef07aa2c0a10cc10504f608645d78b0b174a2c940f682cf183e2eb41a287bd13b61f645d4868b1c3316546d14c1f8b2e1f447cb83350b2e0b3c58581ed0d16368c47589fd16ce0d4459e8a89077e0c6c30f80f51849086613d810504322c9c5988b231f9a188c57e8e19165e1eec3458aa714ce287c2a589db13b234446458809100a0f0c1e0876910ca249c60f801103ca1aa435587270875307e4a18ff90f6a0b741b68c1f106d3fe67fb894d1f7f151c41b4e198c46165c3e88cc11fa20cd44ff88ed163a21be1a88b19077e3d5c1088b291a362cb210cc27b020a08644378e191ff23efc0f68345059e1ef44ed830f05da2764645880906c6408c5d1902b8b2a4092814c1ed0d1238f46a790278d562f5c26a8beca04b0c3c17880cf128615a46d185cd0f6216e2811c1ed068a165418782f1019e250c2b48da30b9a1ec42dc8f8ca00b1cdc03389bc9c3338647fccbb91f871f645d94e199c323efe3118f8d174538664548e19179a2f042cb8d1b179538667f18ff90b2e346c7fd48a99f7622a45e68b731692165c63f48a99fc61a240f682cf0b2e1f4419a8da313fa20247df83511f8521be10c8fc1162d086613d810511522c34584862304322c542cb87d110de2c3c68d8b1290df0cd42cb868b059e1d8c40289ff11da268c36684570b1a03d47428aff06a22c0a10cc62314c6286c5518e1920460c2c73a87bb200a1dac41e821913b61a2c167894d1fee151c41b81e7049221ba811cf6315fe40863de8c8d151140163118e750f761dac3b489d910ca322c7f6c3c3101122a613d810511522e8c5dc86231cef2dcc5298adb15362f2c71f8bcd0b2e346c3e88bc106a2401271fc1ed0d160d143de89db13b234441878c8b0d523fb46c148a9859e22a471f861f0c462e645d0868b03da165c2c487d108ae0cd46d189a11ba62e6c68d8b9e9c7f22a473b89fd100a1d8c2ca8e3f1f623a845de4e3f979238fc5df501f95962a2c5f74e77915239dc0f6868b059e3444187894d0d56106c81082f10172407a810c3350686331c57c501f83da1a2c68886ab00621aa439487270e460c3c37f82cf06ba368c6c1859706fe0e0c5288ad9152e2b5c5b88bc9100221643088eb5106e0b140e1824910de080c1048291168e098c04b83d1203b)) (q (ReplayFast.packedGroup 6 0x201c5ca862b0c523dcc5a4831b06323c1407b820910c22f5c43288371b4a3ffc21a507587720efc5a483510816103415e81af0472351c0954fcd81ba0d0c5298adb15360b3c2d48d9d13b60c3c71f8f9d05e2078c41d907707860f0483a87691f99425e0ee825ca12b23ac4fe831b101232e607a8cb8a1271efc4ed830f1f3a38fc4f1898b13b2322c0f1883b20ee0f0c1e088031ed942463ed8104a11f10cc73d508d85e21a2c65a508b92363772844c34715bd421e83782210b22191c828506f844211cc8284f6da0de06d47b65085859e1efc4ed830f05e2037406b8f9d1c7e32044ec8c8b13c2338c47e8807101218ac314908120ea21845eb884f11a633e409e837b039a013c1608236a10702840528240a1030a641518238a0ff0a7c5f7507d929a156420e88d0a0eb1efc4ed8c9520e920ee3df89d919162024314862b100e276c1878e3f11fa32540f1802f059e20ec47e8c9503d2078c0f6802f059e17847ff902310ba2f5c4a6876b0ede0a7c468841d06e60ba42ac483b9f0e20ec29d855520f710744a6483b907620dc4498865027a0a7c1bd507990c22f5c6d28fff0872157283bc7bf13b60c3c71f89d91916325440288070c5618a41e0907590c221945eb8da51ffe10d47c38836a0e70bc406e8ae69f0f14f406b8e20886b14ec21a8554820f0c6c7828f87020d41c621986bea0df225c44c88611ffe41b6462865aa0d7417412650698b3a3ec2833cb690dea2dba832c6f51499418e3778a4ca0c31a2c5c7505f8e922a4a82ec53b20b71a5c48e50598a6e15ea82bc537123938fe167838301be0bba13dc10504f61f6c71f5055833e103a828c01f0036012271fce3f209b1894314862b0c3e4144826505385de05641ba50519f9a2e545c287632065413658b8bcd068a1efc4ed830f1f82278c4c589d9191627844d28ce310c623f42d48a5315b62a6c167880717ba0f045eb88610112234c45c8afb209a0bb417781e301a20364825883317da125c34b894d0e26108426b84d10d9a0b04332821b209f048c11f504d972a2bec56d8a9b100e0f045eb83b9162e2f341878fc110c60d1452982cf07060d8c1b08bed209e0bc40688fcd209a1a5c81d504f859e0ba47e68bdd1692218c5298a5515b62a6c82687b10d2e1a4481d8bc10162031407a85911d7611c4025504d8e2a132c38d50339b262f0271fcb17179a38fc8198bb8a0271af435c81d9202540ce58b83450f7e2764645880907820f0c40289db061e3f044f08ce3209240ca825ccf9119209341bc80b50279409e5c290270c0640fa819ca8920662d22824cb1703c23f343b08adb15361d8c3b48bcb1782218437488d30dbe0b041038238a06740cc40250478e763f6a819cb85206641145e390470d7e1cec5e5504788a22e12822c76114aa1d8c8138bcb1782039c37486df0d7a08842258048a0672e14819903f88a215b2819c6031f9a409e56e8a550ec62f2c5e087591fb71ba435d4e3f979a294c56d8a9b1c7e3f363ef8bc69f8b1a2c39387149cef07b43448e3d0ede409a560c68b0ed63f6a454c1ed18a2360a2fac1ed0d5d09ee08285a90fb62e1458b85f50c3e18945ca85971982309407a827b182a2ee213dc7d111520b3c0f68b7306a22d241df831b11d6368c344827a8beb2c5c45485f517722b0443ccc1510f12b065c282cf13fe23b45608b9516e630541ea8b49077e0c6c07f8afa9583305466045f5962e17d4454c34315f517d658b8b8511522e545b985f519e63eac5a445f5962e2dcc0f682cf13fe280c45f88e111da262c6c182f106fe0e0c1c085f5035e2b041dc83bf081a0d445a44ac1962e2b0457d45f594a62b6c32f8663099e019c4be85f495830b3c0d7812302360c6c5a4835108260af412048a98f72330473b88a904f73f145e04279853e33f210ccde516fd0416082821904f22cc413d8b2f0f762c7c5928b230b9e14e431189db13b2250c64585b90b6e2024402836d129a1f643868b2a84f72c7c5928b230b9e14e413d8b2715822c945918623201a3f447e64ac193fe255c2aa843315821ae43a48b2c84f709ec16a9032a07b2514290427b8c46299c50f827b151240ce58c902d963a3dce1a8902c84f7173c29c89ff13fa280c4ab891d1286262c2aa868d0d1e1a2c2dc85b70cb610e409c84f31ee509e610c8279175e2c2c13d8bad068a31445bc8b0b172e0d1429c9033207a38845cb86350c662de458583450a72035c81f50438d261a545ec50418c6a18cc7fb903aa07f2b0c51d8a83059e1efc4ed89d9192a25346458555083a3e5c81dc699106640ec5eb503d96f22e5c58590331f820d145618a3b15060b3c81e82ef07063fa281ecb79172e2c2c8198fc1068a2b0c51d8a8301be3fa629c87bf13b6276464a8943191615542dc85b71012201409b84c709fe3fa2819cb0b1f822b0c51d8a830bae176c5f68fe713b240cc64586330c6a1f645eb8ba920770f0481cc76b100d40ce5618a8313b2322c40488050fb20f0c1e08ba90ed22f5a7cdc5d71eed0afe3b986dc84f7086413c8b79172e14e45858baf059e3e3c13d8f9b174a2bbc06e903311ba239448d8c9f0ab210cc3ec8ba90d222e9c37582bf0d7140ce29c82cf05e207843ec8ba92066155c4a9891b0d222e9c37582bf0d7540ce16782ef070618d431985d70b5a2b0c51d8a83059e) (ReplayFast.packedGroup 6 0x1b2c4f989b11a0622fc81f50cd8ed2093281fc2cf0f7e40fc77f8af8a07f1efc1c28d8303c60b3c1778f9d190216a486685cd207d43361df8a9707820f0c1678385086a216c044886517ae227445c88d717da412c39590cd0cbe20140da812321a31d8c16090cf843608fa866ca9710062be406888370d2e125c38950bf9c8e173486590bf11c2340c81fc2cf070a0bbc0678a0d0f7e2e0c81f8bb6a1970b3c1c28ad7156e22a456387bf13b60c3c17780cf207d42fe16790bf219600b4015800319022394684812ca19742fc4ff88ff1c8e179c1c287ed1e160f041e185a9059e432c01f8009007a2a5c3df89db13c60c3c6848f9d217a04bc42e83790cae233c40287050499432e2d490c911ce27944ff83850fda391c2f38f0b07820f0c3df90cb100a215c85d50cb87820f0c3148bd717da1cb485d50c993fe23fc72385e71e160f041e182cf070a360c7ce90bd03c62fb442e837917ae233c314824d10ae201285fce470bce3c2c57c8a5f142e0f041e190bea18f11442b350c59b063e74861c1e317cd43062a180bb0af542fe3df89db061e3e745f68bd70c5242c20e8c1d1043542f61678f9d05de20fc05a8893027942ee3ef8bc49dd73bac2b450b193fe262444c90b117ad42e66288fc0a16f27fc4c48893111a216c44b8629216323140da8662a14b062432f48f5820a23d48528b0b21623e3c1678385216e202480589fea16f0b3c1c2819106ea23fc805c8e120160bba858d0b3161616a485b8f8f158628ec16783851cc242c44034e61859e0e143b7829f17562e9c1b986ef11fe241447089f71b0628343f681e11cc22e9285bcb0b158628ec54185a91f1e42da60fcc1f1749018616789f113d6238448e86cb06ea0dcc0ea870f049a01840f4813d01ae0bca85bc2cf070a42d468090b193fe27f44708cd911fa38fc7ce8e4706ea17ac858888d1b4942d6167838510b6218444990b51c8e1fb42f585ed1b4a312e7ce826b1896237285ac2cf13e227ac47086cb21620dd2859cb0b059e0e145d683451e5a276c4ec8cd911fa322c3f68373100e1c143ef8ba8a1571c3c12650a58bc6391c4f58c8b101218a43158807070a0b3c3658373053e0dd44fa898b13e223844ab85a918f640bc8528aa314c6216c5eb8893027a037c1798557038e3de2852c957205e2024314862b100e0a7c47085a9059e42ac1a18a9f14be4292856c0df05e5429642d8bd711264292855c957205e20243158807053e23841678d831c7e3e7417781e3215935b6314862b0bc6391c4f88d031ada42ac58a4d6d8b5235b2858c2cf1c7e0bbc06b813c9adb178c72389f111c2255c167838518f635b41a28a9715ae2f5c67c902f214b04f406f82f30aae078c7bc502f8a7a035c2ab4d6d8bc6391c4f8895718f627d44c589eb1916340c47082cf070a1efc6c18e3f1f3a0bbc54b8ad703c6035c83648f5820a0efc85288f516162cf47c782cf070a2bbc06e82ef11ba23944738c9f13ee1fb43918d6d0a6e246c2ac84330d3e2e9437c86b89adb2d9c1a88bab1ada1f5637d87d4986718dc6194c1f9f260f5246fc63711be353a47ac3c1077e0f0c1c285e31c8e27c44f589f512ae2384645898b205e307c5818aff06a2298c50d8aa30f720b3c21a886117ae23d41a580dd1b2a0bcc6f88f79160e079c7938b0c983f0b3c60f82eea05f42c41a18ae721620d0c2f18e4713ea262c4f58c8b13e223844ab899907820efc1e182cf070a31ec21a8a9f14be2b8c5eb902f15e207b417980d7216540be81783d4a1673f34808891ca163178c72389f5131627ac64589f111c2255c1e083c3059e0e146408d831c7e3e7417781e301ae42b606e90aca15f32bc57150ad953e297c83650a5a14a2c2c58a85e31c8e27c468190ab9b3a2b7a852c3c1078616a48528a8314762b0c5d690a9868a1efc853c345059e0e144ed89d919b20c3c47e8e470fda3f046c18e3f05de135c0f180d70a9e369442c8837123622344638697027a09341bc50a5a13a428e1a290a186862be284fc65f100a196c0d784f9081a10444308287112e0edc0aa81b4a13b178c72389f5131627ac64589f11a0623844ab83c107860b3c1c28d831c7e3e7464082ef03c6035c3df8a9715ae41b613d84358c5241b213dc861086a2f5a082c10504f61f6c598509b8d162caa06ac86117ae3ffc7bc8e210aaa10e421b8da501aa20ca84cc6f11a1942464308bd71ffe41dc7bc8e20a0ef036c06984359b4a10d44195075926e2f5a41acfcd12361aac16d88349f9b1a3c34688329dbb189482c427b820a09ec3ed8bae982b1d8c5d4487989a6156213dc10504f6424458b8afb16e63f345e680dd0686294c56d8a9b059e305417788dd11ca1b2c6458c9f1dba07b40f181e9177221e4315862920ea2f5c1e08373053e201a83acfff1b2a3de629d853d10653b7606e82cf068616a47e68bcd182a0bbc4728d0911ba322c3658adb15363b741ba83731a4e20244038191053e2e5430f862917ae33e47bc812b01ea16742c54f79832206cc32b813d0a7a3de27b9c0bb02113b761df8b4907aa1bec5e54c159ee607b45dc907720ea2d2460a8b950c4a14dc76e8d26982b07b45dc8c15198941de1df8b4920eb30541ea4f738686037416782f111ca342464f88dd19162f7c4718ce307020e0c1bf8a5315b62a6c83a8d271012))) (q (q (ReplayFast.packedGroup 6 0x1e82982cf070a391c3f685e71896001c40489ff13fa280c47088fd131632041ba8faf0309017e47e8374800f391c32b86250c3e173416783850cba001c0508abb1d3a309454f80cf01ea017c09740079c8e195c31583850fda312c2f39053059e433c41f8007007e00f4449813d14be0dd4097888711fd414e167838520a5432e2d482cf070a437486589f113d6238468186cb191632046c18f9d05de0dd41b98d27100e20240f180b5053e18ac09e8891112621d446680e3049a1c3c48e88a7001643446ce8ad6a19716a416783851c8e1fb42e685e71896432c87090db149e438e68e8a22a1bb16a41678385061643744f889eb110e23843658c8b1902360c7ce82ef06ea0dcc69388071012078c05a829f0c5604f4448889310ea21fc46680e302120934387891d114e002c86880a3014204ba86ec5a9059e0e1472387ed0b9a179c62590cb21ba438640489ff13fa280c47088fd131632041ba818597da42f44a38087030a437e2908662a1bb391c1c2865721b6197632e8a16a1b73c4486790d98f7e2a5a86ad0af2146435286bcda5107e216444688772182038c09e82f3031a078c2bf857b084220da86ac2cf070a435459b90d720a73c2c4f889eb11c21b2c82950d7956e28bc2d482cf070a435c40489ff13fa23844768cd911fa0c6c7238375031a179c85e50d794ee2adc51785a921a22ba286aca77156e28bc2d482cf15d23bfc868880913fe23845b08fd7941a3f5a77fcf0b1a6a3bfa868c6290c560b3c1c290cf13e227ac47086cb19160bbc1ba8373100e034413c50cf8c5218ac16783851c8e1fb42f38c4b17da21745eb89bb219e201c4ff89fd11c223f485e8374a19f0b3c1c2876b053e0dcc39a88ff11c22832625c2cf189542be55b8a2f0b522e0c1a287bf1e230b3c1c289db13b2336418788fd1916391c78583751012179c31590bc818723d408283bf01862c1457f8b031e223eac58a4f118b524224368ca6314362a8c1e083c3059e0e1436887bf13b627644f18cd9061e23f46458d091c8e3c2c3f68d8305de179c13a80d11e2220fc6d2885d100a224c46389bb10ae04f439a837903ce0932368ca6314362a8c1c287bf13b627644f18cd9061e322c4c58e471e161fb46c185e704ea412a061c8f5020a030c36890af077e0d0c57190cd8b4632ba857c0c321470d0c574504b97da42c45eb4fd796f62e046a0c6f507a933fe16287ae940b1d8c5df46d1820a23d485180c28cb3033c2b4450783d20bca061d03f077e0ee406180a3014202945598ab715560d443e88597153e2aec3128faf1312221c45f812f1a8e08fa061c3bf077216a40618887117e33fc091803f007a01045398a6b025e0d440d78411057a08fa091c385059e238417780d11dfe360c0f18f9d190222fc1e083c30a0e27cc4f589f513621b2c645898b092e201409190bd1b4a0de446390cd10c1048e40283c1077e0f0c16783850bce10d432f808917ae048c45c88d721a2412a24bc3c107860b3c1c28629100621945eb883717da412c24b872b0d2e1c4a283c385059e238417780d11dfe033c5068f9d1b0632041e083bf0786391c3f685e7217a369442e90c510c226ec314850706f22414502880510ae1cd2283c8e119023bfc2f38da510c218a4463883f110217340f189a3110e1b1c126891d10ae1c2c2a08421100a042450085070cb204bc11886d11a823a747eb8b389a832cdc5b08b7b16ea0d447934cff91c20e1416782ef077e16a467f89f51316297c6a085e902be197c3128ae9215e42de2cb8aea9a8333fc4fa898b13d6322c36588e11f3a0b3c64083c1077e0f0c6a090b18c5210d446285e71f32198a6a0c38511c2360c0f182cf05de3e7445f885b011221945eb88771172235c429904b01c602e448e86910582013c8674cff870a23846c181e3059e0bbc7ce8c8107820f0c7238f0b0fda179c85e8da517da20fc463889910ee06d407180070172218448e86290d8e0de448189051316281467f46c78e120932061c5a911fe26244f889ff1c8e173485f88e311ba23945fe8ce31112342436380c3008600fc01e8a77025a04bc06786571d3a15fc53d40c383a2391c2f383850fda3c2c2d48f1101850746016802b000604b2061c80511120e143f68e470bce173478583c1077e0f0c2d48857018623146a785030cc642c40e887df168507461e083bf07860ee41c281d103d21cc413888b11fae15fc07a811f1a8208da458c59719821f441a8906683a30b3c6d2885d10b2223445888d713760b0439a81ed03a23f5c2bf857901f2047c2a0813d046e20dc0e683789faf3f5c5b141d18b2e159c219823903a21aaa858c7df16fd030e1e083c310b62f5c44980c29e230f041df83c3059e18a4312865710b62f5c32e889311022fb41358379027a3dcc78846c794be16a485f88e319c623744f88e470bce0e143f68f0b13fe23fc1e083c3216e43548588805142e030e72385e7070a1fb478583c107860b3c5f6885703d209ac398827106f204f4061800d001e246c34d86c7047143561e083c30c522f5c50b8bed0e5a1f7c57a50bf93e2391c2f385cd070a1fb478589ff11fe0f041e182cf1902360c7ce82ef219242f40f18da5019e29dc1bc88c71d3a093453d87051b9940fe85f89f11a0640fc869c7bf15ad40fe85f89f111c227d44c589eb1916) (ReplayFast.packedGroup 6 0x402e6a08b2c9def2c942f18aa714ce287c3df89db13b2278c66c8c8b13161fbc3f58435070e0e2477b8807101218ac8058fc911a71efc4f1898b13c2338c4ed8c950bc62f5c430808921222fb446989c5001a004439584d109aa0b043b886650aba35dc827500b8f7e276464589db13c6262c2f18cd90fd610d43f7838707123bdc404862b100e2a9c5338a1f1fcb3e4c7e4c76b02413e4e21a88612096225c2688fe49def2a9c5338a1f078624ee1e0818597ae2fb439581218fbe2caa009c4270cbe196c0da84f3112e24ec34c8be88017002c1ae81050fce004c19a818516162a8c5318b090ba6188c7eb8e4707720f0c1e089f113d627d458189571182322c4c58ef7160a3e4c58a8adf0fa2165c32f8b0702423dc27c9cb0316162c243118a6315460cd41a3909e9def188c19a85391b2a427a0c2c013001604141a1818515de3f5c576418580260d0c577801306860d1419a800b020a3bdc0c28f9314be2bb42e98e4713ea262c4f58c8b07820f0c1dc87e706ba3ebc866909f1e5d3e4e0098335068a0d0c082800b1dee06141e083c307720d743f38f55152e2b5c5b88e4713d627d4645898b213d3bde1e083c307720d743f388f51c8e27c44f589f51232322c4c58aed0c46201477b8ab714ee427c5b04ef78c46255c1e182cf0a7224742db85b909fe1c3421381351277155432f865b099a24ea47ac5e31ded004e00582cf020a0e140098b0b1546286c5318b090ba6188c7eb8e4707860efc1e089f113d627d457f8b0311c2230468189191916262c6c182ef100a1efc58a835111ea2c143e88adf0b2e197c583811b1ee123d629c80d7123a16dc0e58f8e8027002c1678105070a004c5cb88f51f26237447386cb191627dc1ba88090b5a391a7c9c8f51ec23f245bc82cf070a360c7ce82ef141a07840f180cf174a402c4f58c8b10123e4c6608f5ca0172e5c5618a3b15060b3c1c2835d13ae391c39184d70b9a177c42c8e9d1eba2e24404853f13fe27f448e88fd06ea1aec09c86eb106e1a4c5d34fc9972e0b3c1c285d91c8e402c4f84f61972e2eb46c38385059e391c3df8c1f93b6276447e8c8b06ea16b440448f5972e0efc59e8b6702460d4447a8f6116f123d65b385d91c8e27c44708a0d183d048e5d68c51175a361c1c28d8303c60b3c1778f9d175a22a45cb8ac314762a0c1ae89d71c8e135c2ef885d119e26ec6518123218a3fdc39a412391fa23d2009c00b020a048c7eb8a37157e3c443df8ba11fae2afc53f8a3720a6004c57690d1116320244fe8cd9000d048e00983bf21ca1ee409188e713ee391c2e98b3b1f922d92091c01321ca0f041df83c3059e0e146408d831f3a0bbc50681e30246174c3118e4713e227ac4fa88c11232322c4c590e71dfe03443118faf0cbe42d408d804314d615fc4588a7aa1cf391c4fa898b13d6322c52f90bf9f5e10d432f8f8390c2057c7c141238a9629fc55f90bf02462bb2872c3c107860b3c1c2906d0ba6391c4f889eb13ea238468189191916262c6408d831f3a0bbc0f187bf152e2b5c57c90c99dfe034485ac623086a196c5eb8bed106613142a285b6a0db2e846c38abf14fe28dc62888452191004e167838500263f5c51b8a7f157e2ddc2f18e4713d61b2c6458373100e2024680829f0c5642d27ebc5d30c46391c6b1cc451011295e2f18e4713e227ac6818c8b0f7e358c4044013877e43840098b77166e2d842e98e4713e223847eb4013859e0e142f18e4713e227ac4fa88e11232322c4c58c811b0638fc7ce82ef03c6035c83686230a7220142db891d09fe1c3421390e5094624fc0338a5700254396262865aa0db035c2f18e4713ea262c4f58c8b13e2255c1e083c314fe2afc83650e1a13a2ddc5c190d78ba639827c7c4ff084e2f620c6c18d017604f2730cd871c8d33f614b823e91eb02d405c8379129a0a74363400b91ea16a4082800b1616435c7c78ac314762a0c1678385216e2eb486e89f113d623843658c8b05de0dd440388091a02056405a8e61032233f286ec2cf070a391c3f684d7189643540ae816706ea436e17788e111fd435e7c78b67077e2cf45bc90b71f562eb286ac5ef107e25e285bcd87070a2b0c51d82cf1c8e1fb4061816720ff314417740c389ae17bc4be90b900cd002e47a85a9020a030c0058b0520fe0cd485b880913fe340c3dd8f611629433e00e897aa16f0cd43128b072112331c58a507f94362a8c167838520a641fc40489ff13fa238466c88fd1b060bbc723837506e6099c0e380b50bce216442e883f115a233c44981f3027a372c042824ca0ff414c5318aa3059e0e14315862920fe27c44f588e10d96322c177837506e6201c05a8278a0ff189458386290c56187c8298a6314362a8c1c28e470fda17342f3870f0f7e2c54466c5971982159c453c47b0b111c3e16789db13b20c3c47e8c8b1b060dcc403827520fd002e167838521aa002c19a83450686061440489ff13fa280c47088c111fa262c1ba837319b216a416783851c8e3c2c3f685e704d62be452f87d1216e3ebc50b90d68cbb00744db41858c4a2be485b87d0801743542d482cf070a414c865800713e227ac47086cb191632046c18f9d05de28341ba83731a4e201c40481e3016a0a7c315813d1122224c43a88cd01c609343b1870f123a229c00590d115762b1c56586eb1981)) (q (ReplayFast.packedGroup 6 0x3f9c4ed89e3061e262c641812182423db27bfcb8516c220645c04f758026002a7b9cd1f1fcd35463ed8bcc93af0d147f389db061e320c09083452126421249dc3450f7e304471f486f868a42e224dcbcd04672f2440c8b70830b2d8c40c8b9082432a6c082ca7310322a4a009cafb15ce206457b400b820a002c57e8b2500262c7c0908b230ba6061411989ff13fa280c476898b10dd08ce5928b230c46174c5538a67143e0d745448809100a403458c83c307822c741a8900b0fa22c9c2cb8b210a7e08cc4eb87ef213e0e246a8418595fa2cbc6a98b2f030a27c46818e0b15c106165928b230c4620241e083c3165e174c5538a67143e0d744eb87ef04ee0e240c283490f7a347c4364185965e2a9c5338a1f02522c92090c00b020a004c58f8aa714ce287c5928afd0b52061409089ff13fa280c4768cd911fa218c4c5886f0bce17a449d8b1905aa0efc7428bed1b4a22344638ae1067a0c6c7ab80fb01ee0634104820d06ea0dec5f48bd70fd2093434b876909361c4a742c3870fda09ac1b9493b9f7a2c7a466c3c307822f5a437ccd90fde0dfc58e8e8515c221bc590865f035e23347d58b1905aa0cf45fd48cd87720efc2068351163121be58e85970fa20cd44374121801604140098b1f030a2c9449d88cd201a3f440904d51954e299c50f87311aa123362e6861f0c4a2334590493b80262c7c592893b13e223b47428a891fa93bde39889d49d0b187c3128b210b2e30943e880f5066a2c741a88b191c8b0b54742493b80262c7c5538a67143e1fbc3f5838707122c7449d8a891012403458c83c30782427c6a8cbed165a2f5c3778d4f165124ee58e8b250c4a3f245908bdd0b2e31fc58c41858016061443fc9ff1a0613ce3dd8b2e830b002c597810500262c7c5538a67143e2c9457e8ae106921efc4ed89e31a0633644c5818510123a541e183c110da179c86684f290db20241e083c30fde1fac32d8435070e13445f7418595fa0d243df89db11fa33642d48aa714ce287c30f862b0c52189459081850bce17a4436880710fe2f5c67c8bed070e1fb4135837306ee0b7409e486d954e299c50f83c109e713cc5eb41858c4a2c84314862b0c3e2bf41a487bf13b633645538a67143e1fbc3f58387071221b4403818510ff1dbc6c98b2890db18a43158aa714ce287c49d44f397da0e1c3f6872d024104a67228f9280272a9c50f8b2515fa0d742f181291646188c29c8013165e21b44ff89fd140633644a1898b13ae1fbc2dc85b704ee132c1c4836700ce247449f84270e0e128c279865a90db2c8c29c8b250c46178c5538a67143e0d745448809100a2c641e183c1163a402c593823313ae1fbc13b909f07120d8c5f685b917ae24644c28434846727c44f589190b7216dc09c836d09fe3dd448e40138a72188c2f18aa714ce287c436823313fe27f4501895719b2250c4c587ef0b7216dc1c48139026e0d9c009891c90db14e431185e306921efc71089db01b633647f48235870e1fba119c62310120f041e18aa714ce3dfc4c38cd91aa104a659285e315fa3bdc7f28b2f15c20cf458c812913fa280c66c898b0fde1fac816837f070e0e2487941299fca2cbc57e8ef715c20cf458c8b1d164a178c5538a6721ca27c44fa89f71332255c4c584350252349c40388091642402c30f862b21ea2c9c873886120ee251403181b302d7148433241298bc610d48768a6707862a9c1e0886510fe2f5c443895713320cf458c8b1d0bc6287c30f86251642413c83c838901b606cc2ab816b0f621ed47bc836f1ee604a411a823310d9439657e8ef715c20cf458c8b251fca2cbc872902d10113f263f787eb070e0e247e44fe59dee2c9457e834921d2354c59285e3154e299c50f8807101218ac3dd89db13c633644c587ef0fd60e1c1c48fe4a1d321346a8c3c10786178c5538a67143e1fbc3f58387071235444c489ff1f253bde5928afd1dee2cbc87590ef13e227ac4fb8cd91332255c4438c8b1a4e201c4048d0116422b8458e90e916320b542ce9094a1d32c94590862b0c3e178c5538a6715fa0c2c87a886510fe402c59390e721d241de592862b0bc62bf47e48aa714ce287c1a890f520ee3c9c59350f586a21dbc5948f89165943be5928afd1dee2cbc87585e3154e299c50f87ef0fd60dfc1c3838915c243bc40489ff1406255c476898b0cbe196c2688da521e62c6416a831b1eae046c10490310aad43ce50f8aa70bc6196c2688bed128e197c0d78b1d06a210341e883d321e213c429050f19552006c00f801d132143be5928afd1dee2cbc57085e30fde0e241c387eb21d62a9c5338a1f0c5618a48168b1905aa3f2440389ff12ae23b418d8f5701ee0824106827a9f932c94314862b154e299c50f8fc9030940b65928625205a2c82875c5e315fa43944f889eb13ea27dc4cc8957110e322c4c58ae1086a43ac876cb2d0df64032875ca6707820f0c553886510fe2c741df8b190bc6187c3128b21209e41e4874c38901b606cc0b58f730255413e82790e783d61cc42ce858908d630a4594507994ce2a9c5eb85e3143e2fb484f904f20ef2f5c5f6886120f210e406990771f9a079435650e5963a0efc58c835107820f0c1dc85e3154e299c50f87ef0fd60dfc1c38389081a06bc84f8bed17ae18a432f89851916433640287690241427e397904f964e) (ReplayFast.packedGroup 6 0x16245738c25068617343018e4713e223845068c3116d2078437a8c2291632b9c1a18c831fae22c2641c2cf06863bfc1c283c3078228ac5598a7319062d942e98fab1c8d320e1a18c831e3220144ff88e1141a27a45b44f19859e0d0c77f8f190b461f4a7dec5410af13c665398ab314560e1416786ef20ce2dac74c87310eda1cbc7f54c83956a28b41c282cf0f921f1c64182ef1862283406781e116d215a43018c229907237478c8a73156628ac1e083c311ce27dc42b87df16d9001e00986d10016207c0038623173e207c6418af69f7300b401782f29907207c7dc449781a2078c24b4c25984a3a740638c829f730b3c1a18eff0c4a188c30f8a9314962b4c5c890d10b2e162461283bf168a0d4408787d31906180c076847b0ad53e4e05380a30cc1001e00580130da2001c7c9881f059e0d0c77f83851526292c5698b9f0ba63f5c72383c307823eae4f889eb13ea238448c8c8b13160bbc6188f9d01a2078c85a40078026002c0038f93903e2bda7bfc7b10d553dce3ef8bc2800f16a4009800b103e1b441c282cf06863bfc7b989ff13fa280c4708cd911fa262c6188c8105de3e7472380070fda078c06780d10b9a179c1e183c11d3a3ebc85e8da506f2231c363894d15262e442a090c49ee7004c368800b103e2a2440482cf06863bfc5a283510b4627bc4f38a93070a0b3c5258ad3177a2ed46a78e99119a1cbc3988bec9ec314dc2bc4f558b3a2f6a788c3431b4e3e745f64ee38a1614d26b6c623173d141e16783810a0d1b4600586d10025323e2d190c69907165c74e85671eea03b421585cb00e61f7c52bc51109751b463688b7310222dba368c81f102a2f2a091c73b0d71004e0918013162a42845d68b15070a0b3c3688ee31706295c2f18e4713d61b2c645837506e6201c64188088da32b5c54b8a4f175a2c541c282cf191e2e847aa86231fae391c1e183c113e227ac4fa88e11232322c4c58c3105de3e740f190c9217d048e00986d1150628ec5618b0b068a048c2d48d6d16f23cb485983c30782429a091c1231ec135b62a583450b5242da641c29f1ad91b46368870f868a4222368c8b50026320c36890d716111b465318a1b154616a436888091a0218ac3df9053070a276c66c8e470fda179c3874c8380263bf46418ee31fae42bc5bb4efd8bc63982771d0e1213a40fa641c0131906188c647906d0f7e28dc55f8f10991f152c81f90530a9640fc8654c838a96202481f90d720d9275e3748c8e830b17540c24233978a1a2c5db4013802627fc6818233162e3f9c5e642338026002c4eb823294e3159c86384331c1a2eda4ebcf73098b27fc24dcd031fcd004e00989d7175d061609a85b8810316e426485be8027002c24d801315f6004c58b8efd0102152c2628ba31efe06145ca44c5962e0d146ce89db061e369c4f08ce310de2a245a4880907820f0c167830f1a22201458b834514a62b6c54d854b0fbe2f1c082808317724124813418597460d146ce89db061e369c688886f14a62b6c54d880907820f0c0c28bc11a9e40a44668bb917da130c2ca845114e106161a28d9d13b620143b08809059e20ec5dc81ed11520d8c81540838ed2020a082c0cf05e207840f690451771004e0058f730016020477e8185020a004a090c663099e197a082c34510120f046ce886f13b6278c18789431316320c6d38faf020a1f6c0908f93119a2fb42e8865b098a16dc2dd83631dc6078c6c14f938c9613c46a7864f035230dc5de881916d53db611186e69ccb03e44198541129a108c2bc41859dfa020400587db0026002c0908a8910123db46ce89e313163ebc4ed89e10772152c7bf81850b2a364c75185890b16119c2318111021e3ce47328819156a0d6c00e8f81843a0caa732c345061e320c40483c315262ef46a78e651ff53dfe6ce89e313163ebc4ec888913b6250c187880907862014167853f129a15e47dc868d18931b146244f7582de03240764efd8c4602042a58efd209a2e8a7b6cf7516693bf6311800b0fb6048232bc2cf0cad020e0f68ac08103002c0408083175d275e041800a90771bb46864279859e0bbc1ba837301ae064413c408396ce20645d540818016020441d8f931eda3dfc4048f811f7a2e842f285e1010520ee3118ba302432d9440c8b9e8103002c41d80811f2604847bf85e50bc2126c041c0dd068620241e083c3100a0b3c6ce886f13b6278c64a830f1316320c1788faf03da078c7d5885d0106353c3b4902320f904860908f7e8caf0e0c77e41218bca126c40483c107860d144378fe713b6278c187898b19063ebc090408181021f6c58b408193ae3dfc1a1865701ba02040508ad70262342c7f340818b5202024ebcf7f1aa22a7c31485a9068a21bc7f389db061e320c7ff89d7119a1f6c54d4f7590322d1241dc00b1eea20ec7c98f7f1f7b20241e083c31f7a126a7e4c1e305e13ef61a180dd110e36747d589e3131610d241dcf9310763dfa6d3c2cf0706369a41dc3430b52037444380819f7a126c06e83430c5218ac1678d9d1f56276c040830f10760bc2443c0a7014602843328131110e26227dec3c10c5218ac24d8fab81ba0d0c1678d9d10de276c4f18c95061e342464182f103c6424401f803d02593e4e58b8f73962620645814f6d9efe3db456b8f731f5d3db624d880907820f0c1a2886f1276))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c64108c7ea143108c00590a1070a0b3c32a8bc91526292c569834511523f9c43789db13b2336418788fd1916391c3f6865709ae21744dd8735215a42be1b98705100d42b64ed8cd91c8e0e143f684d7061e0d1432b83c307823fac31990a701854286211838517922a4c5258ad3068a22a47f3886f13b6276466c830f1916391c3f68809100a195c26b8feb10ba1da44dd8734a13f0f041e1834510de3f9c49d90a70bb23fa284ec5cd1c8d1a6e20e869aa12717b42f58feaa12327ac842c9190b6d41f609c813501c5108e2118b129f77327c48f4ea58a6e2c12211c42300163eec5b78ea5179540ae8158bd6a0f317dc2b4507782c606da435c86b0c7540fe1bf8d82a0573f3448d4ea59d4a166c81f8b909d4b20843ec8bc3059e31fc5a283bf066e3a945da81ed0d16208463f8b45077e0b3c57b907711ba0c3c48d902b212a2e4283bc2cf05e2033c06e904917013a964108c7f168a187c3ec8bc30fb62e7c31787cd17221bac2c48bbd08ae1a443b18ea49f772dbc2118fbb001541c664c85589f7720842d28fb1177a3eec63f8b448847108c589506d8c8a190c828506797fa236a829c03d00822a1c0f6823c99231d4c648504f8fb21f6c5ce49f993f2413a706c035007228c4303856e93f302ac05789f90d0d108e0058e0d0845413e05580af0d0941362cf90498c0e15a2822c043007e15f27eec84f009d383630f8bc917960d1481f8b9119460b3c6888e0d1fba2e0214ac241047a0a541604fdd8b321f645e187db0b122e7c2358539139a2ef2706c6071fba125c6c98bb5086638345de503f8c5e40a2211c423001540d6033894aa05b16fc2db8139026a175c5f34ffb859e0e0c856442397922f2c21184c5898a2022211caf718920c3c2114c4993b63f9a211cd11192a108c5c88c49098a2012624c3451b4e3e741e18ad314962a4c1678c49119a3fac7fd8b8101ba0bc40f18f7910f238827fdcad314962a4c7ee8ffb01062ed2624c7691ff5108e1e18ad3059e3f9c4ec8889191620148158579129a108c624502b8a7e40a63ed8b9ea04f22740db5023868a2dc2806cb6b1b262d8a7eec5991f57181c8634bdb8b3e17dc8634aa98b322f6a005c00b000e04a4554881f1639392e36687b10af12fae37787d29553001c59648d38bd221fe1c487ee89e723044ab9059023637c212cc9ff1406255c460898b1be23f7482c42359c961faa094cfab0fce001c592800b1052209411a887f0c3e18ac314862516422cbc5538a67143e2c9457e84f313b6276464a8cd911fa2f7c645880702522c647b182d51eae3c14742821104122b8459490911b262c7a094c761154e299c50f8afd15522ca43b1876f1656096458f85e30fde1fac1c3838902520d2446942598b2a16242c5846308ce043c088899121e2087416183d104b20aea43fc23510fe202211acb2f164a0f0c1df83c116322fac30f86290c4a200c59084f313b6278464a8cd9134a08d4570500b84ea1fb27ffc3870fd908d657e8349154e299c50f8aa916523f447ff8b1f0bc608d48484fff8b2a162422b86cd0d121a445938fcf16552aa655486f108d635bc6f38591021e26425f5cafd09e627646458805165e2fac7f2c34915c12fae5978b2515c21ef44f1898b13b633646818aa714ce287c74a886d0bce178c58f8beb0eda3fac1c387ed0e461cc473c8b2697d7287c55387bd13c6262c5338d031d2a276c66c886d0bce276444489e119c61d841e08b290de23ffc68a85031fca343436f8b21040e15fc08f823d04da2faa7ffc3c1078621047f589c7070e1dc439687ec9fcb1d8468a85031a1a1b7c59082070afe047c11f4fd584223d5a7d5c00700162c747d58b309fa31a5410586ce9f5720645964f938dda34fa77fc98b0cc13096178855d03c241c2443c5390aa91b4622884968d8f033c2b644978b2a159a009c9270875001e0058013000e125c40f8b66892f001c5d541d583aa1b1a030c2cf0b9a16b474e8375019e436a003c013000e002c581881f1625001e368838500260b3c0058007092e3f5c443881f184a2d842f18e4713d61b2c645837510123404403819114be2acc0304c25870a0b3c77f8b60910f3f5c1c28887184a18ac3148f930bc6391c4f58c8b100e297c54f8061859e27ac3658373053e0dd44f888e11f72022442d8bd7119e224c030853d1ef204f40f190ac9f27221c5744c25901227f466c8c249e331be435d4887870a0b3c78c8809110e3bfe2f185071a6b34d472348878686221c1678eff1fae28bc53b90d09e330b3c1c289ff11c2141c5c04497870a0b3c24b8b610bc6391c4f888e115ce141e1a18d84892f207c2838af7070a0b3c1a18887092e29dc2f180dd1c8e320e69a82ee910f2adc2f180dd110d125e16783431dfe188c1c288b11c8e27c44f989eb11c226c43658fb918620bbc7ce84968a0f320c5498c2513ea262c4f58c8b13e223841e083c31f263c642834f93984a27d44c58f9313d6322c167838513e223847dc88b117023eac03180df05e6078c0f68fd1086a23327e8c957124a3de448e90350ab53eae167838511c23ee41e083c3216239a432f4f93956e178c7c94f19916242fa641c385059e0d0c61289f111c20bbc06e8b80984b391c458c5e31701001e36887e70026002c003882b1162187c3118625145a2ad45b28b630b2e) (ReplayFast.packedGroup 6 0xd8c1c08383087e187c26c8b69147e2a1c5208ac71f861f6c6b98d0f1732200429c86330b9a3fac24c85bd093625ba26cc3451892205c3a488010b9a1f641b1838107060b3c1878943190213644a885390c6616f44ba8ab314e6148c5b649758772259e37b88170e9220045468eb3058a103c33d87ae92a317ec57644d9861e325406e8c24887f0d147f3881706c60e041c183b9059e276c4ec830f1286322c6408805087e17342fd88d117321d2426c48d18a7216e226ccb651472236221fc8010fb61f643a48b9917662a1c56385390ed202047f54105877e0ee4857800b020a294456c8bcd17062d1c5b888170c0e15a421f8ca1075214c434383f7065a031c076443f902e200421f8d0e820b42bc0058345020a187c26c8b85157228c45b088171ae6343c46888a916f613e43fd8ca10a6219f2468cb85068a0dfc1c1838106c213e45bd87bd13b6218c44fca2f14ee2adc40187db0fb22ddc5bf86331f8a3faa27cc81716c228c455c8a2f14ee2adc1a283c307721f643ed8b7f16ee20043198eb3058a103c33d87af0dd21ef48078b7c89b30d1416784d9115213e45dc87bd068a0b3c4ed830f05de033c66144f9868a220226cc34507720b3c1bf84d909f2227c0f687bd13b627841878ce305e2420c067904915f60344167830f05e2033c83c8ba30c6623347e68da2913f0dfc30f889f102e181c706904913f21a0469e8800820b0d1485782cf0016041456d8ab7102e181c3ed8abf11a22202494c749100123461a282cf06fe0d8c4008749158e07b48128ca2820b0d141df83b9215e002c08288a911a22e1455c8a31166e2d845bd88170e921f6446c83a719423acc29886870cfa0fdc1fd832b1a721eac36c82b70a361e2246cc81710023acc162840f0cf639c43d548d1868a42bc167800b11020d14454889f97722b7402986589103181c2b480cf20fd1cce16287aa8cb314cc63a45f18a7e15ec2bc8e650a062332082c3b9059e0dfc26c84f909360412291c4991fd513e61a28cee89b3282c52c8a9b14ee29cc40b86071002343c2b4843f82ea0426207879d0d0d04167f3837f02122ba44ff880512de0d8c1c08383068a0b3c4ed830f020a10fc4668feb10e602042a3854501c63f24419443f868a1da427f85bb0b9a10fc0f68658887f2bec40b88010e923f0a082c9db061e34441df837f02122ba44ff880507020e0c1a283c3059e42dc26c8083217210fc0828b4889b3413c57d41099fce27fc40289af12de0d841b1838107060f041e182cf13b627644f1830f1112342408484a709b223347f58841138e02043d885470a8a20cc0f188671aee1dc424c871909ae16ea26cc9ff100a25bc1b183bf07861da427f85bf0b76151c2a285cd09b2033c2b48fa5170913661c18345059e195417881e3106621f2253c53f0af216fc2dc850309923faa084c80507020e0c1e083c30caa42cc85a84f9119a3fac420885b124a24dc4a789511296220444e85f1036e42f44028381068a0efc1e182cf0caa042221fc81710021f6c3a48b988213276c18782f103da278c68489e10256148c084800f017e10fc4a684a70e021c3426c44a78e66129c26c44f9a16a42f427c487b84361a6e160823889f31da444f84ff09f21da43b689db068a0efc1e182cf0caa21ec34d894c913f413c5c2487b8caa42dc4ba469b93b60c3c16782f103da078c4f0838107061a6c00788d111b224a44b3885d137210fc44f469b93b60c3c16782f103da078c4f18d09070621f434d887a92eb276c18782cf05e207b44f18d0913c20e041c18567086621ec05f812b036e22644a789511e22227e2f8889e90f7276c18782cf05e207b44f18d0913c20e041c1887b0be221f44a88f11113f1ccc26c487d90fa226485f487b92ea25f443d889f217f04240db812aa1670e041c1834507820f0c16786552166233442d889d036e42fc06790b9216942fe4f18d0913b222244ed830f05e204ac0f18e64a167276444488050ed213e427f85030afe15e407c8541216642d65c287db16ed42ce4ed830f13c20d1432a90b3216a0bc485ec0cf217315a485bc6070bee2e8a85ac1e303da20dc5f489b910b2248c399843f09b142ce4ed830f0b9a17c44ba8be903c6196632c82f0a15f0184589506b81ba367460882eea0b7071c133824c9ff3072c0f944238a6e345c2bd40618846002c03090a09897037409649bb904219f2030cff91526292c56990b500c2168457b8b81068626ea030cad314962a4c03090b313770e1416789bb13e227ac47086cb191630c41778f9d06e60dd44038d0103c6035c0c8829f10ca022441b88cf20d526ee1c282cf1c8e1fb42f585ed189621745f689bb20b61cd450688dd0d96322c1b98375100e34040c8829f17ad416e16785b311c2417417780d7218916ce47f89ff215d0186030834315ed01865c08ad314962a4c1c282cf0caa01844f889eb11c21b2c6458c3105de3e741b98375100e34040f180cf016a064414f8865011220dc83c88cf173e09342d9905a80c32e045698a4b070a391c86e862f00c22e4285ac5a521693fe62d28385059e19545498a4b15a642d440489ff13fa336447e8e470fda3a141b983751ff242ce19b90b29ff3057426b885d137621644708385059e283461882ef0e6a078c05a8709106e3fe482e90d4a16b0efc859cb4516de)) (q (ReplayFast.packedGroup 6 0x361c00590af104627e41c28e470fda1734391805310f1259e0618835070a42bc167800b068641ac2838ad916e2239c02989f70213391c3f685cd12cd030e41a800b01860422538c345115129561c283430b3e2952061c0c30be3167c57440c3870a0b3c32a83430b3e2e0c55b8a77145e3f9c43790ad13b6276466c830f1112322c2cc8e470fda369c618880516ea030c0f185f094731dcc36f4109906a0e14857800b0212408c5168ab516e22d844548b690dee114486385cd0c12391c3ac89f10d8223840f08c30821320d41c281090ade25d6578897511522be22b7c00b215e20d41c2834314aa15bc51c85cd13e2391a52acb8311522dea51cc34311c2340c50687bf176d15be299834310460e1433e861f0ade238c46e88e717fa322c4fb89e5100a1fb43b087230f4a1bc43de8a71177d15be1a1856e821320d40848ae912ea2be43e089db19b20c3c72385cd0add25d61a28af88adf0b3c1c28eea821320d41a18109006a00e45288a310ade17347304109801642bc41189f900a620d408488e713ee391c2e683850fda259e391887892a30b140ff493b8a563572489c7df1d2e172a43cc82313f214cc37b84910d0e1ebc3d286bb0a3206ec16182c5003a07fa084c00b215e208c4fc8053068620d41c282cf18623ee417781e103c6034441189f907860ee429986f70cb22adc53b86bb0e461cec3ac810910f21fb45bf85fd037a17344f889eb16ee1a1448e89191916187c34b85b7100a13fc81d487994ee2adc41189f907721c8c39d875902121fb45bf85fd037a27ac5bb86851916151430f8833100a1da44664835a15e002c082808289f3168463f443f8866159a082c5a5103a341a041d0af059e002c082808306fe10fc5e683450b3e2e148358afa887f0dfc167843f14a22b645b88ca10e9e13e45c1883510f22eda46cc50711ba236429b85991725236648d86891af62efc44fc6f10f4921e63ed87d917422f1429c868b123623742838af8906b2e0c3ed87d917422f1429c8af90a0e037446e88e51236327c3488559177e148e2198e7289f31d3c16785931fc61f6c5c98af9174214fc1a1862f1fbe2efc26c8bb703da1a2c65a8d8289b3114c739443f86fe0b3c1a28fe71152276c18782ef09b2037421f8af089b30dfc1a282cf1fce276c18782ed03c632044ec8c8b111222a421f8b7b150e2b1c2c987db17162bc45cc84f90be2201221fc37f068a0b3c7f389db061e0bb40f0843e893718cc402443f8e921bdc35d408387820efc1e182cf0caa020c54d8adb14a62f3457d83451fce21bc4ed89d913c632541878863191634246d3859f170a037483584d905e20d845dc81e3106a21e421f81e11fb62f046a786370b322e5221fc7230e76126c5e3408387720b3c0418b71087e148c5c1443f902e164c3038fe30fb62e4c4008ba10a7e1c8c3a48bb703da1a2c8454083887e020a24dc769100a13f438b443f90de24ec1a282cf1fce276c1878c8113b2322c1dc843f0b9a19dc2fd8f8709362d945598a730a723fa43ec894d20822db224dc5fb0cea173440b840f058a3acc51c85391e56286221fc3bf078221bc26c893b068a0b3c7f389db061e320464a881710021f6c3ec874917322ecc5438ac715922bc429c80dd20d625342ab843f0d3218cc43c42198e461cf410c4083902e126c5b086070fb62b9c3ec88010e461d24041449b902e0ee424d86070cee17ec33a8a31081e21f61628eb28937126c7f389db1a22205c40087db0fb21c8c0418af11f8e07b46f24083868a0b3c7f389db061e32044ec8c8b1112020c45482ed16f62a1c5638b9909f2078c2c988050be22e2a041c3451fce276c1878da710c6344443782cf06c60d8404184f903da1abc44f82f10d8f10cc36344f996f62e642c984a78c5e2e2a041c3451fce276c1878da7059e32044ec8c8b1112278467189431a2221bc1e18805094e07b435782f12106414c21980cf010615b45bf44a796f62a1c5638b990b26129c5c5449b868a205c1dc87491002181c2fd8675146213e446c4105877242bc167800b020a126c5288ad9179a2dc440b852306fe328430585310e9e19f4343861f07f61eac57c87611226141a291caf901ba0d0c3ed87d917422f1429c8523176e07b4846452395b2259a24dc2cf068a126c1bf906b15f60b3c1a2837f20d622a42918af090f714c434345238ff61d24167834506fe1f6c3ec852316ca2db429c887a8a471ef440b874913f20dfc4ed89d9061e322c17681e10d7e00e465085310cfa1a1c30f83fb1cce201224dc345059e126c454906b15f62bc440b82cf068a41ac3a4880112a214e4291487b98920c3c4a682ed0d2207847ed8b6a8a47205c3a488010b9a1ef44ed830f05da078484786be89370d141e083bf07860b3c32a83830702136424d8a9b14a62ee457d80dd1fce276c4ec89e3192a0c3c6458d0905e2078c41a85cd0a4521e67f588cd09a63de42ac483581ba3e1c6cb8e211ef221f2291c3b915f6037416782f103c607845b9882315ba29540848fdb1782148c402861f0a6619f2291ca5315b62a6c167876d1fd623347bc88791849042641181090eb1126e1df83c10702136424d4109837a042226cc345059e1a740f687bd13b627844ec8d11061e338c64082f120a6035c8088835129a22cc46a868f0d1221ea24dc81713f2) (ReplayFast.packedGroup 6 0x5400c90fb132228a41df82d521fe292470690249493005c00a8019102a1f6452487cd20c626344bd87630d22302a706ca29077e0b5400c8017002a166c51a898f0c5e40ca6bcca29144a35e47068a2121ba43bc52850dd944a383451090f7077e0b545098a0b0f7e276c4ec8d0319b223f46458bdf100e2a24680831b06323c140ca8089119e0b541df8e85006a006400b8015006e0c1c1bf897b0fda0dcc10485b30499383632a8019002e005487f8e0d136e0e141df82d51426282c0148f1b0f7e276c4ec8cd9061e23f46458e471d0a201c5448d01183e195c26b827921a9383687f8385077e0b5400c8017002a43742cd85a1146a28c44c780ff01ba383286ec019002e005401386fb19a135e65148a25077e0b545098a0b0032005c00a8a3d220626447eb838521ba391c6bc89f113d623844768c8b0d963c0c680837506e60a7c5eb8cf921fe0bbc18d81590319440e5148a25077e0b545098a0b006a006400b8029002a00dc8778305060e26dc19a837f0f7e276c4ec8cd911fa322c5ef87ef11a63a141b98f031a020c642f38da5053621821f0c30507c20c1a880c4190941322607f8c891c0d436e86d897090fb14e443e50ff866e2872852c627214943f6081857aa1eb20fc484838e90fb037443e50ef806a00dc8774c0b842243d460550fb806a00dc87cc3a5060d43de19a833b21e543d619a833721e7193451050ef86a60c12780c3c31e0143b600c8017002a17342fd897121d714e42ab44cf899a133c6fe50e982d205946f850e78ec22032872c3851e3543861e28f05100d437600c8017002a17342f18e8113a1436e300856ca1af336486587eaa1a3154c17850cd8ee64262865cc95129a1a7c2aa50c98f7e26da6f6c34503da1a2c6f650bf83da37b66f687bca17b166c85cc821062942d636e90b38dc61dec11250ad8032005c00a8026a1531a343478be8a14f1a0c3e2867e9bf714dc06e8dfb1c0d3b8e2478ee30925427e108897aa11f1b4c07e8d76a11b10e421b8be6a077006400b8015207541ae48d89eaa0cf14dc820ce0717ee365281dc6fb004d40ce00c8017002a03fc18d88f11242381c29f90258fb625c2811c5930ad137960f78de4a01f1d1c3a280769fd301cc038875e9fc715f471286d29f8f1bec2494fc388b2116c5ec4fb987560eb403b4fa586363cfe3ff87b69dd714e48034e678a6e03744ad85589ccb14cc2484475885611d2730c9a10d9d383618d8bf597ea23aa6d1c29b039a092a6aec99911c235063548d3d8f660bb269bc19f037d33be263843a9933419c3534c27958a007400d89c2984b1a3c168891c97cb079c5f24a55900e081c74449f787161cc43f649758d1e0b444a64967869e0caa46cc04317da20d2440cbdf12360c6c18c869301ee03ec603487d870a17641778c990aad21be0d08112906b14040cb8bd68cb30c6c150831c8be3034416982ee8adf207c6a043b19e9e309a10cc6b30d6a13ba084c82306860b3c2998109043203741d881ed05e2237447288e71916327c4f288090c3e19f42e68fe70aae2f3429c85fb17410ec641189f9176e2ee45208fe713b2322c40488070c3e1d8433e8d731d66343c39942198a66208c4fc834307622e145c18a3116f607b43de89db13b2344464582191012201c30f87610cfa21f43d5441d889a125a1d8c53310460d0c167841d1f3a369c2b785f103da0ec41788a9b019e41322f8c82313f22ee45208607100234dc343456f859e0dfc6c181ed176e22045dc441d91ba239c64589e510123f9c30f8bcd0c0e19f21d8c1ed0a66320417880cf20922b6c5e68fe713b627646888c8b1012201c680861f0cfa42dc3178635172a39dc81941098a66208c4fc86f70cb2124c2198039089e04245e68b8501ba3f9c4ed89d9192a322c2ae88090b9a187c33e410990461d24650880110fa1eba061c835070a1f9c857800b06ba030c1d88823021210744ba856f176e0e14167834314aa283447388d88adf0e1432a8a711fce21bc51f8a87158e42b484f8a550be110761ae87e70762208c2b7841d15f121e600e801f008d10761c282cf083a167c5c1456f87820f0c7f3856f19de17c22b7c3851fce276c66c87ed0e460b3c1878fb913b2322c43783450caa41ac299859f0dee1e9455b8a770ec242b44024109821220d41c2897502120d7441a87e701860ec4612856e8213042457c883501860d141ae87e710f20ec21dbc17f076d0426857800b06ba20d43f380c30762208c4fc8385059e014c4b3850711ce27dc0844967a15e002c1ae88350fce030c1d8882313f2014c4b38659170531d63198d4e92cf0d7441a87e701860ec4857800b104627e402983431b0e04261c290af0212002a061c835070a42bc167800b0186259c69e834320d6141c63a8b71176e239c41188d993ee14cc3f6872311b134f657c83c107863f9c677c9db19b2391c2ec82cf070a0c3c7dc8a5f153e429a63ac385059e0d0c835841d81ba141c46e88e511ce327c4fb8e470fda17ac3918c8b16e2208c56b8a970d3a14cc2cc86f717261e9429b87610ab2246c402841d087a18dc49288cc92cf030c41a838512ce25d4612c385059e0d0c835850711ce27dc7238f3f0bb22a363ef8ba092cf030c4b38af9068a20d41e083c3151a30942ec8e60984b28ac5398ab321512a361a2883510f3))) (q (q (ReplayFast.packedGroup 6 0x34440f68a13141600a401b86a90d1e1a3487f8be68a4f287400c8017002a00cc44e89cf06a226dc5268a4112f61f0c4ed830f1a2207b43d982cf0d5225dc01b903285ff29345208033143a227400c8017002a03744e78351136e25ec0f687c313b6344464a830f05e20bd43d987b5059e1aa42ab82770fd23a0214cc813021316943e6409d81ea0cca041c2cf1d3101be2ef87ee807318d44044037949a290400c8017002a283439290ef12ed00d631b8d4e8067006400b8015004e006400b801512f600cc5168a1d149a290444e803520761bc44db898d0f861a244ed89e113b233641878c8b0c9a264450690bf12ee1c8c1e5832b040e089c04e82b7055228f441185330f5500d60198a1d149a290401a88e313c200dc01c8a28806f00cc516889d0032005c00a8d2b0f7603d45288083131d00d66718033145a28745268a41113a006400b8015131e01bc4bb83cb1a560cac07a8207010626dc3dd89db13b233646458035132207b404e8239147a0af48318823022a06ec2084035806a00dc1c982fe813b29345208ce317fa284c01481ed21fe27dc785823910ba235c1608299052e201a041c019002e005432687d51322168c2d2859d146228f451a85e31dba2fdc6cb406f806628b450e8019002e00540378a510c9a1f544c885a30b4a16741678385146228f451a85e312b501be0198a4d148228743df89db061e00e650690f2806728b450e8a4d148200cc00c8017002a272487d8991007244a44db87bf13b60c3c4c787dd14520b3c4bd90a1001607b4041810905e2167c06e8a30807328b400b8015003243ec4c8889d0072294437d881512f61f442ce8061227a25dc0378d2a807328b401c90fb0fba44ba01cca2d103628743e189d91916278c68489db149a290400b8015003243ec4c8889d00720f4c0dd840d06fe0e6451488a912f500e600c8015002e263c1878c95149a290451690fb1322287444e80390b3e16645188a35022a14dc06e8d2b0ab228a41678c0b05e100e6516881b0032005400b898f21f6264450e889d006a00e404e832d01ea412451880dd21da35f204ec81b002e005400c90fb132222741e8809d0a4e19f430385fb1f1d00e630f8df9113a00e40198015065a0cac08a85870c86122c04e867122830aa4208513f881a10243d08824a26f14fc89b406f913a01bc00b8015022a0ca404b819b044e104437782c8a27b227400a832b065e0f4c08a513b840e0cac1dc91398ec6201a89bc62f0af544d629587a4a26303d489851338c5e2022898c3b90659188629f86210af5287619a8019002e00543268a1d132144be5148017002a0064896c007132128764c78343143944ae2f18dfca25320543e751278a6e15f20c4c18903162022892c2b5044d448e15b8226949b293401c80370dee1af2890c5cd0fd5447e0dd867ea23b0b6429e894c89ef199427b8520a23703fc82c4da1835e368288cc4370aa9445e3ec8992a22b17643f751139022346a888c5390bb2155a44ec89d1459217e06b885ea21f178c723510d915a07ca885c5010d99430e0f490c2a0cb1a3441b50258a66009a778c437106d3a8e4048d0110d5398641988349c07205c0134d7d825606bc340495b81ba256c6cb4a498fba25da44ec019002e0054524889d2049291629c8d970c5e380a512cd7d05e1227600b801500322914528889d13a2168c751489d948a294444e8a251481344e1088e60944b00e401b90650d79227644e8a188fab207c3ea489d944a005c00a8019006e29245228a511e4a26444bd889d0e4a43ba44ec2cd067203740f682f111ba2f7c86d88e113e223946848c8b1426282c0148d1313ee44243f5820d071a178c2f5883f17da22745eb81b71de23402689c019002e005446e88e117be27c418e87eb01ea03fc2f185d913a628f44b8859b1a25442664187ec948b292401a8037148a28841c98306a1bb08943734a459492289400c8017002a25ec86e8a451481441e3b48860948b00e400c8017002a00dc8838a450d7a1ba4013510786761ef44f089a50072006400b8015006e084442a89930d7e1cec01350dd8032005c00a90dd2049441627f85bea1bb07b419d82cd06ba284c01487bd13b627644f28d1119b20c3c6458bdf13ee0bc4176838d21fe369442c888d124e440c50c80dd01a204ec86e87b10d56106c21d5103878e0c6c0ca8808a1ff1cbc2fa90f789a61faa877c7e1132543761668a0b005225344ba868d17d203dc068885ea1b70f1c07d831aa15b1efc84fce090af9418e01c80330a66166424950338032005c00a90258fba27227c7ca31002a006400b89710a7217347954e8181ba284c0148f2b0ab205a42698d79872220fc4844c0b8d462532524ca25145235e45248a190032005c00a89b713923e3c4e88c0b147a181c7404f8f802a005c00c89c9136e0d0487d8991077e0b5401b80dd18ae0c648568f8f14821d247ed909f13193e3e65381ed1439302e01c80350032005c00a90fb132236744ec8c8b1512188c86d4a49802a005c00c8d79139228a451290fb1322292451e902514320ce460589d31f1e27442cb8ea29f1f0ce431183bf05aa284c50580290b9e14e46ca8c9b12a6322c5ef89191236203c18d85b703963c1407d80f71f1d409600a8017003235e4706d0251391302e51483bf05aa18948194a49802e) (ReplayFast.packedGroup 6 0xc040bd9086a1430c041cdc39b073a01da847c30506021aec35e817b09d6421e1478076a0df30ac4448e4b0af215fc3b687b10a82150c8474e4b98562224725506d8b2e159a831c4ed02fe01da7dfc5451f7d41462e587e3033205b40a6503b8ef2190c28e4fcd928616dc468880909fe063c05a8159054a216c4328bd7112620dc7e6813b05b625327bdc5bf0b6e063c0ae8f7aa06714e45e85025900215b435b8306a01f14cc2cf867c921b0e141c583c9121a36927eacaad003a006c00f89ca9f7b364c61b81a902253ee629988230d0d3e3e018802f0d5d3d1636f86dd08ca08840254f3980ce26f439a4f0f8d4234f267dc3bf17ba0c643b08cfa931f2a8400e801f0036263a75aceb306320c6c10880ff15e53ace5c68fd5169d0ec620b8fbc802b00541d84ead802a3ee2740c01520d921e600a8878992300546484e61802a403a706c01520dd380e00a90509bf300548434da1802a3d12049c0150125024600a8090808f00540234095802a0252024c015009135f600a8f38809700540254a5d802a297269ac0151d691d6600a87589a1f00547594ce1802a3c3a650c0151d59308e00a8d0e97ef00546504a51802a308a03bc01500ed28b63178804938705c40a6415382a6009a12ec27f04b9062e1d283eb14a1054e00a83a50122024c40c87db145a054c4b8834d17ee01c43a887d91002270c4c987dd0b9a103c13181c10522181c0f081fd13a2260429c818b0d16359a5fbc015145a0d340a98819074a0244049896d17ee200468787490fba08041ef8307181705d42074bf7802a28b41a6896d02a620641d2809101263acc4db840f13871f741ef49b782f207020a9ca2d069a272c1a989b7066a1f6c40c83a5058a10043ee801512e20244025804512da25dc0a989c31a1e1d243a787990f3a1fdc0c080eb08aa12324e1c01512da200475989c317cb188c8104a2d802a25b43ed897110320e940488049008e024c5f282c517ee20043ee8eb31d6a1f644bb8a2d1386274418083030666264c3118539040205f44e5807705aa13a435c86e91fbe26325fbc74904020c025f2c819074a1f74516840a94a305d41814a2d865e0f7a50ec33b059a32a24c8c201060d25e6312865a914710e421b8be484e31ecc05b8805100e1b343678417039e0a84730418b802a012c02284330a66122c4bd8015130228744c8859913a6167c4e885370b4a26dc048898f012a25ac48b865506921f044ed89e113b2278c6888c95134a22240c58433090a35ac22a84e309d615646fe80730986034c06d82710d1a1a9c35582751b4a20fc49a8979114627242f98e030b5220041d28653037e1a0a451c0150d1a14dc024804b0bb21c940138993114626343b986e0831700542cc89d30b4a26dc4c783490b3e27444c087c113b222244f089a513b6325468889e3143a264429b804b008a25ac48b818b0ab237f406980db145a09c434686a70d5609d46d2883f126a25e452885d90e4a009c526898d114731c422c84a51145294600a87230b9a02544b68655139217cc2d48e0310021f647dc84c10a5a13ba516c5eb0bae3832138c03b12d6245c51486ab0d5e31e4347898d106e28b442c418b8b3e27444c08437087216644e985a5136e263c1a487c113b222244f089a519c6276c64a8d110a6e00ec4b589170316155c06980db145229444c68689148209c2528c015009601140138a4d8a661bc42464a3d8afa14042bd4a2d8e461cc439489c9004e264c40b8a0f8a661bc4507427181b6034c21b84390a6e00ec4b589170d1231c41388a2198522754510427181b6034c21b84390a6e00ec4b589170d4a09c450cc0fd0c7215ea138cd7717ae08e41388bec8317167c4e88981086e10e42cc89d30b4a26dc4c783490f82278c68489d9111227844d28ce313b6344429b803b12d6245c2a98a19090e009c378898d0d1231c40c58a3d0e461a945208bd7145a082c7e882390ec20af413887ab17da205c2f689c8945b173401d896b122e28b4419873101f2272440b8a309483083c84086ce947b062c3448c71007625ac48b8c2913aa07945168bd7041e28d63b786ce831703f42bd818b025528c62bd8da1025528b64198bed01f2058c0954a19802a012c0228a18945307ac510c1e517cd28764c785a5136e16644e9859f13a225ec00a80dd068e14dc0258045007625ac48b8f2b0f82276c6888c95061e156421984d3204a123450e89810dee009a50ec5370ab207b4509843705e20bd43d982d321d21aa441b827710b12866812848c9427079c16882f0941703fc09548a98df6042244ec5a51f61149e3e084f999c2156217fc5a50fa900ce088832c8053208427c40199a6a30c200ac0151431005e3f08976802b00cc44e801514420d34516401580520bfc4f88a2d149a290444e8033143a006400b801506a226dc4bd87c313b60c3c7e089770fba27dc4e442ff8066287444e8019002e005468189cf06a2432201bc1a1022900a650e8019002e0054019889d139e0d444db8a4d148225ec3e189db061e34440f682ff142600a429382f101b2034401b87b10d521aac26a841b0c9b004c42c4037943a006400b8015006622744e78351136e1f0c4ed8037129a005400b801913922934520868b222d00de50e8019002e0054019889d06a226dc5268a4112f61f0c4ed830f19b2)) (q (ReplayFast.packedGroup 6 0x39dc29081b10c56198a434cdeb13b63444047808d01160be48788aa51c7a07b44cb8ad918f213544f08ce3134a2a841a38689148201a4003830f13ca2ad43da841b05da0bc41bf827701b203444348dcf0e4a2b7221fc76f100e0a848ae42f9932e2b646ab808b011a023c7098add00d22b144fc85d31f4e1f7c7098add15a21c943458e39157227e42e68d11132e2b646ad86a705f210fa4fcccd9156a384c56e8069158a1fac3f78e430e5e1cc41bf8ad11bd627644f18c8b17be262c21a89f9066a0d345568e5b22b22ac272dc069158a3c0c52c809f1422234c5ee82d51b4a3c1443049f9956a01a456280ad01560234045808f08120ee44fc88089c73265c56c8d53132e2b647098add156a02b40558e390726396c20483350f7e276c66c91589cb701a4562808d0116023c1dc88090c46325a71cc0691c262b7456285e3156201a45628a59013e02340458a11011e37ac4ed89e319b2262c72188d315a221b44fcc62313f137ae4cb8dea9c272ad41d28e1318c71f743f98c629c2723cc6cf8ab49b9f23cc6e74d9f9b3e20026e1c2cd1e3d30b601180ec932f265c55c8ab5185a2b5440f8ea11cb530b64cb8ab90b462ad46e28fb0932f01a45628a59013e30b4566899715ba3a2c2f187eb13e227ac4fa89571916262c71c8abd0c4a349c6e68df10cbe10d485282a509e63e0a4cbcc2d159a2ad4046808b011e2054623899721e22a9456a86ef0f9e07b419a8351155a2a841668e3311ba38e45ef8dc3157930b656a808f011a022c55a8c2d15ba311c8788815132e459470991678df61f3a709c33506a22ab470982cd0ffa4572616d165156a01a4562808d0116023c2f18ad5103e459c19a835306a243c45568aa515420b340f68e131c6630b48ae5167815a02ac208841307720dfc72a8806a2cb2ad405780ad0ec22b5440f86fb0f59458e3ef864e92c7189429b85e312c511d67e384750921458621c8e7aa2bf135c2688664a2bb1a243674e8b95aa1bbc745515b8e4a1a2c6e586a906fe0784180515980d22b14046808b011e1f843f18ad11f4e424e2e98e429d9f0cac6c8c1d9040127e63ef8fa6906318945fd8e171e9919d630f8e6e80d3364433a8069157220c456e80af015a02ac4fc86830b42187c56c8ad5156a1eec4ed89d919b2322c40288090ec20ee43d5840f0e463b3a33ac069157217dc33a4e7d901238460c9857a9bc70dfc19a8f1a9b1f14dc73d4d198bda1fba44ac6eb0f9d09c686b843c80d336444fc8de30a6e2a844188add14b202bc05680ab013e284456a80690d06187c1388809100a1d8415287ab0f5a1c8c2d28ad91bd61bc470886f713b627645668aa51592344466c894d111230cc6ad8ef71c7a1fac50c8e070af60794849808901f22252138cd9113f227fc68185a51bd501a64188add1b2202b405585cd00d22b6413889ff13fa340c66c87bf1b1e1fba138cd911bc601a456a853710622b746f585cd14b202bc056809f1422276c4f08c9519b226942ab85550fd634643918acd0f5e1eac708876104e2253268cc6c30b9a39f43f585550dda3462619c889191630ca8abc1fb060d45563b78806a2a727fc4fe895719b237cc2aa4d19886634628a8cd2d2221378e6c88abd0b3227e264bc7e31f4d20c66f189f9192e02bc05591510d06023c0458571106145462fd8674a29f0c140638ca0a29b06c432f514b8f76304c3555149992a355a8a3c7250d5121a6508809f10b22964434820b106d3c361878cd9071a3c3417a486994b2027c50888591b4a20dc46382d1049e21a28a2c5b70e06201281ad0350a4144f64a38520824b049432f512f97fa27cc3f55117929a23ac5fd4fc992c2381a6fbc2d11f9137d621986b89be710cc68c87ea9b372fcc6e84c739242278c3dd40a99bea2b346f98df518e639f46fb8ac9015e02b405484910926115c21989dd0f7e276c4ec8d11191622242bc87b1100a1d8435387231b3537de05780ab0c3e189433f8ac498e737d456680af01521bb4639849109262ae422b8433222e24844f18df6a22f14dc05780ab0af2187c3128ac50cfe17342aa8c9513b637de4ee87be9beb02bc0548df50f76276444491171bee2ae429b857908ae39fc2485117959244bc89e85cd11e62b1488b8adc9bef1b0c2b88e7f1bed37d63dd89d91856322c3128ac501160234047862f1f4e02ac30f80af0cfe17dc55c85370bf62b742e686370c72296404f8a110f7639ec4ed8433192a33646fa85570fd61fbc0b284d504ee2fb45eb876f0daa0a84403512fa27a2b14312913d225e2a8289ecd9113f144be56487bb13b222244ed8c95158a44bc21f87bb13c6262c4ec8c8b13b63444681868914b2027c046808b1422023c35386ab04ea44f47d387db15ba373474a872f006a1dbc8a1c06717da252c5eb90df8312437a89ec7bb13b2222464589db0d12296404f8a110a7e44cc89b8e75129a15e415280fd01f207247e1512f811a022c0478ab90a6e15e46fa84330aaa178c2e78add0fb63e9a88bc62514b2027c50887bb13b627644f18d0319b2322c4c58e950fd6373401a8d270e621cbc3b790a517dd43ee35587b305e1337e248847509250a9e1e5834d00e243cc0b7817506fa10243f082a719be0c02879c34d060528563da8a14a1df2ccc7498b58a1db0cbc892832ca193008c0775087860a) (ReplayFast.packedGroup 6 0x246440488050b6e0a9427f8d809aef1a2c54c4d5f80d21bec29985a50cfa014c7e38491085635aa690cb1b05aa2c6267dd06b0fd533be5aa81ed160129d653a8afe992f01c430e4c6381960532623c069003621e247ac8f516f217645cb4bf58a12136c29a495f8a6e3a0c3db845b08b21ffc4af4add97ea2fea56cc069003a007c00d89c895ab069c60c4ad1856e01b2566c1110b1501b6034806c95930b5467d40c385c2030a003c2e1000d2ab61668aac953b1bfc54e47838e5237923c0c06902de01da30bc78101361e0a309c61300e6185a562c539205924361c6890c945300bc51448a3805e228a55ec0431f852ae617090ae956b01046bb487d859e21f2558c345217d2ab619c8dfa954b028c7344aa19486407a26cc74b09b1277620f8f94931b1a446e94835808620d24b6c593209121be20c8cee83ab09ac0ea425d855e425a06cc1db04b902be065886e815b123c2858492815301a400e801b003e263204fc069003a006c00f89ce811f357c0464037819600da046c0690036007c00e8a5c811701a4690406d803a380a035c5e31b3101a6047808d011601ac87880d915922ad40548ad90df201a45508339155a37141ea4069811e0234045806b21e2036456480a915b2376c55c86f9156a01a456280ad06a22ab455082cd01ba01b456e809f0bc61c8c35d86b903c210cc7c58e32815b036456480a915b21be455a80ad015e44a456e40af811e0234045806b21e22ab416680d915923c9c55e8ddb15721be404f8e910e46257435d88e703c238cc55040ad956a02a46cf8ad881532a94774806d15ba01a4562809f0e4602a455c85e3011e0234045806b21e20d1406c8ac90d761ae40f0843300322ac405689db192a155429c8c96815b023c046808b00d63f9c87840a981b234fc564406d9dd22ad456a80af015a37ac40c87ae80d701b456c89dd00d501b6035833501b22b2437c8f27157a2ad46238add1d22254c4448e7701b22b246ed8ab900d60cd47938abd0a6e1be40348ac51542381c55a8aad188e2b7482c85e301ea454c40483b9196d01ae06c8ac900d22b1455a806b1bb6311c37c835315722b747938abd1d2214dc4a98c8b111201b42bc80a908ae381436e40a981b22b240358ab506a63c9c55e8c4715ba1be474889531112376c55c806d20b203d404f87230d7607ec29b808d044e2a847038dde80db0364564806b156a0d4c7938e77157901ae06c8ac91cfe2b6406c8ac900d201ac55e80a91c3a11442d3406b81b22b2455a806b0d7607ec35c844512da2a94046806d155a08943e089e113b226945ef8c69159a084442a8ad10fc22ac4405c3bf1ead01b655a80d915920d340878a6921da0ee4235883b0b221d843e1861f191a202a035c06b00da37ac6e78c630eb93a4604f872301b22b2435c8e9108a22ae2774c0d91cfe2b22748c0d9159201a4562809f0bc61c8c6fa8dfc9d1700840fd8ca09cef01a43128ac49cbb234c7f54e5b8c46174c32d4e39992a37f270ec0d915921ae46f58ad49b9f036456487230e86373a709c02101d937ae06c8ac90e461d246e74dd99942453c01090ec9b9f027c56e484da2a6373204fcab5013e0364564884d15b22b546a2c6f518d921364268dce813f351404f8ab900d22b142f1895713e21faa6e7c09f157201a46ec4d9f81b22b242b78ad49a8b3514558808f011a022c878809f15722a8406e9111192d3516047808d011643c403480069a83178c7174a59870a4422508c0dd06720bba4aac6291a9d0be61bf8f1a82530e143f640ab84e609bc11c409f9a822b640558acd154a1eec0348ac5013e02340458a11011e276c4f089d919b2269464587ed0fd6179c2f485d31f4e1f8c3ef8ab115a221541c386910ec6083c366880511b2201a055cd4105f201a45628ad914b202b4055809f1422351455889550fbe2b4409487bb13b6276466c8c8b0fda1fac4698f0106fe0e1c2f38ab517da0d3420483b9100e34043b58bd692ab01a4562808d0116023c4aa4d4580d22b14046808b011e1f8c4aacfa70ba6255217ccd4115b22a94556833f0f7a276c66c87eb0fda2b54045808d011e01a456285d31f4e17a42f38ad9154a2ab419f87bd13b2322c781888913c2338c06c8ac914b2027c50886e91a8a2b446cf87610ed61da45eb8aa117da09cc137823921320be41038abd1dd2349a6cfcaad17ba3a426a0c0d91bb62b224fcc1db040127b64f687ba93cb27c43f649979a220c3c6a048f3804207646504869804a1152326c2cd06390be607a80ff186e2af206ccdeb13b60c3c047808d01160be4878899715b2027c5088aa1068e2a940f688690f621ed485f914b05da0bc4719827709aa106c06c864c90d321a4566808f011a022c17c90f1154a265c56c8aa1068e23cc56e89e50f66397485f49e59422027c4cb8ad9011e023404582f921e201a45628aa1068e37ac4ed8cd911e62b744fb8f0b1a222a9487f885912ea07b41878a5905e22534068906491e7023c046808b05f243c403480071c3921a6047808d01160be48788069000e2ac45528deb13b6344455a8e3d0e4621a456e88f30732367a434c8691bd6276c688808f011a022c17c90f1154a38f40f68c7909aa1a245508069158a278c4c589e1134a336452c809f14223c2c4fb8975129a369403382d317d2252c20b86cd0eda)))) (q (q (q (ReplayFast.packedGroup 6 0xf7c1ee83b922f5496e92e8568a2f70264010856924ba45ec92f925b0c7e490437d9258a4b715a492f92630df6496a931c6fd24824986411900ea4bf492407581f700ed45ee6f4917b0a2a172a92ec16f0299496e014925980162d6a92bc00b16bd4906920800b16b949063dd800b13b22d5c5ac8c8b22710bae16782eaa46f1f8c04d8099086648dc35a92410956144428485131e32121437b83df07ba49242c487db24ab492c1f9c67d07e619fa929d065060d13e627c87baa4a31a44367524f970214dc5c8524d96fe1a445be5175a2ea2c2a920d2370d6a3c6492052439d1a2df2920c7e3246e026404d83df07ba1ad421992412486191c31f844f24921f6c925d21100164912924d1a5248f0d341805245969e14dc5a652438dda1f7c30b847b09061472453c485114d490637b9236a47f2f1c7468bc0a47b1eec5e252378fc6026c04c802500420ee42198455076601cc242814d07be0f7491b923b8df61bcc3ef87db18fe172c70a88210c3e2f2c548880913fe27f44cc8cd924731a9c3f59201a4022dea91bc7e3013602641d98021004a1154039814d07be0ee4219923722f6172a91bc7df246b1f6c2e592338c3e48b2918ce15245f1aac54e8b2b03da2c42916d20b244548ae3dd9229978a2edc6bb8bcca44f0fb41f487aaa44b1c945585223978a2edc5df8bcd2272001454e5221a43e201a90dce152436487c8a58a05940a2f1290fcbb30ec62ec290ecf6b0f85486e40389ff1332340c35587bb176d48665ca8625175d480e9018b8aa42f2e9c3128b8ca42b2e443128baaa4272ef47468bc29c2b38545d9869117613f667ec8808a4232f2c5c08bc91756178c73d520f97962a445c88bab0c4a4822906cb930c4a2eb2905cd53101148265e18bb50d16481e40480050d4d48162f18baaa40718945d252018bc62e928ffc68b229547f63f58b6123f7178c5b351f98bee403c2cf8533104641e4821d0650cfd2206440891b078a410a8fbcbc10bb22e6a8fad15d190e1ef28f9c3bb077a2f5a8f8c20f0ece1b3a43dc82310f547be27184e90d0d47b61e88410a3d71dd43bb8c46a3d337f42aa8539170d136e220848d09b610c28f3c3890fe147962cf91d8a3c70b7448d51e1821a16427d0c1351f41477e4f8916ea3bb0ad411251db876612328ecc6ed215d475e19486e6a3ab006c01351d38b2a3f0a8e8cad10dc5473e08883d30665470623983d307a247028e6cd930b2a143453c51cb85561eaa8e4c3d301160d341e88c47065d470600e91c0a38f1dfc3be8c46a38b1eb43d28289058d470e4568858a38311c4239801b009546fe0bb81be93a7007c00d801d13a546f600d801d004d46ee1118e0d0b2146e64278050a36f01dc2298566994332840778071040146d666c8ee09a171f0c685812ca36731dc11c51b18dbe088c04751af850a0b2210cc305060627ec10c91a4a35b07f484386bea35720e43304aada0ce38cc55685e30bca17840f78d78a35314dc74151a785520b22883c76b220d427e29b909f0f751e863d08797052146961d183a100ed468e29c85cf1c41468640f8ea0a33f165c2c44d378d0e34dc33e4c93992628328cec22306553a363b18e8d10a9466e3048ce0983f276c66c8385059e307c723519993fe27f4431891d06ca1c528cbce6909151e7e3cf8680a32b0e5c1ca8076a3270b344e651918dda023a8c7c49917dd46361ac8300a3170f2c1954d81900e34046c05063866a0c147b1406980d2418a843c069210d428603490a0a11f01a4847401580d20052756c0691d593a060348e8090f301a443c4c9180d23242730c0691cc138360348e0c9bf301a46fc4da180d2368200ec0690039006e034801a803f01a400f4d3580d234d23acc0690eb1343e0348d0e99c301a46704d6f80d235ba611c06918452fde0348bf694a301a45284c1980d2306203bc06900ed462613b90f4a30f14dc5e851858a7614f46034be384222f8c3de518383de30a413b82eca3031bc43bc84690dc145fe34486a6a2fb1cec390460380d2180c2ff8076a28f1a2c8a3465d80d2007c32e517b8a2e146c6f4517980d234d43ae51778f660c728bacb3d04222e9a8b9c81d1d4145c645a9132873701a41cd516f8bc6390a029c0690de6014c24650cf80d2007c8674ad580d20cbc3718ad50dbd45b60638112a2d70adc11251698b3e15a28b2c0690c0a182403b480d901a4566714915ca21301a400e801b003e25da267c9ff131218946e685e31e0600d43b7865b1d2a1fbc3f58bd7099e09dc5f650af80d2114486386b90d7a29b4276828d00ed4296288842f0971425e011811498c70684631479b8d021e6c33f503b88e614ac81d506582ea06fa824c6e90dbd40b62ec87eaa03f1bb436f4fc388ce16227cac763165537160d58dc4918f231c6d24f8b8d162f427c1c2c508253c7e16a8bd09dd301a43d387a5058a14c46878bf710013a4608680909cff178c312853713fe27f45018957118233644c58dfd1be215e43f587ef12f210e40b2845b0e6240d273bc7ad0f4e147c39182350cb511d623a8e6980d2014a190c3bf05aa0c8270ec00b1635381613e82c69c0701a433881bd19c21eaa6fdc0c1027537ae2cd85889bcb088c36f4ddf877e376e4a689fd101d374e72b8e4283a7074c1264dcf8c7220240c985809b8b18fc8784d9f9916) (ReplayFast.packedGroup 6 0x2d5c8778b009b8b0fcc37c805f07a2481c1f986b522f610cc92a912d1fb24a64925863f1b8a2ae4884529d8f0a02327ecc61f077247241a683010a3614341f183e70f563f62896c3d10c7a191c00f801b22124724896525580be481c1f986b507724a3c45386f7253a10cc74b8509090a495294ec5cb02664a6e5e58fa313b623f459682eb16b54a6637b83f2a51f49241a684dd060a49742e5406196be2c5c0308b30a51b1eec759cb5d15722cba2e4cb391d662c1a1eed1a5060d017e3ed83f308a20fcc37c805e864b2d3c55c8b2080bf017c30f920707ba0ad415c83b9064a172423d86e7241649922e4c32500be18f4941432580be45ec90383dd05560ad415c83f30d6a4a3490383dd056a026c32883d90b921ad49478325090a120c37b8445104e024c69b929781ca0332946c61f07b218f424188290f564a34947d14f065d4a361dc8335116e2f2202fd20707e61f6c228805ea4f7074450b5211a48a2d3c7038ae4a40f026474b926280bf0f641f986b522f60ee41ee809b05720ad474b85cb0266497493d80cb02920cbc946847b0dce3c6419a86b50866481c183837f037e121424186f70cfe2f2490887c30f6a491402f89daa40f499490387bca51b11ec2c8527b87ba1114049526597062d745e28b93177e2cbc16785371ebf1a447af9138a4132cb455c8b5aa40f2764530cc8b12272db489c8b6a87e71f8c1f947918ec6203a1f9c7db0f22244c8bd83b924ca481c1f983df251e187c93a843324110fce48983d107e629841f9861f077210cc94b856324560d4493a880913fe266493d81e1060a4a3294bc3f30c3e0ee4219922b06a231fc1f39275077220244ff899924f60784180928d801633be6778b1a87e74a34242891324523a5c28483f2a51b244c5ad928d1d2e10b404a923b1412002a91dc34d24b148a694b85caa40f499448992291046481c1ef82b90556120c3d54f959f2a2ca2903d22924ca244c8bd83b908660f4491d861f0c7e007c00d8ad91302264c3458725240d48ee3c8926524c248a2916c34d13f548a69328791122645ec91683df05720aac947923b0ac648a291dc91307be026c328856908f6110c62d80c7012548b6932879122f60ee4219923b090a187c94c922d103e31fa94cc61f0dde48ae40489ff1332340c915523b8df6244c1dc923b24ba172c74b842d012a03a492052918b161624623810f08da012a932c91307720f7415c82b5251e187c948847b08662f2c3738e1524c929665ad8a5916594a5e92e8568a5231bec948529596da4a4e3b18b6aa523244c1ee928f0772187c21986f12459244e04c8912a51f1e4404d80971d2e4a362e5925d247712142b4523393c21eec5b8522989061eac91387c507ce0c0c6f6c00b16b22d545af8b5d16022c6c3928deca3ab2f1c892c76317811e463f1879094c318fc5304c4384060a42530c01f23a926ee621880913fe340c3de92288f231f6c4dd848308f60ecc8bd923b034617242428a610a3a1e4437d86f30c2d1e462e4858903460f741ef925d0f22185c36c912524660cba892c33524da0d345e58bc900162a445a68d4116a5298600f801b14c211523c8c3dd07be0ee43789125251a14743c8867d24820d3410c528d988e1e24913832ea47726ec1d983b90866172c0d583df07ba4a34242923aa51b06ac1ee83df0c3e120c1dc92890116311c8e4832f090a49b47ec92418de24902944c61f0c7e20244ff89fd1a0633643dd8b83176e2f145e6916f17594a1640c87aaa4db0fb4944525d81924972919c0cb022926ee15a82b908f60ee43ed86e724664a1493683d113754a261f58686937710cc93c848308f610cc242858924ee26ec90a526d87b211ec15a82b90dce38543ed848307660ee421984852512187c936528b95221fb2944c5cb250e19f433f87c720a2032c197528790560c3492c52858df648ca941c00b169548ce23d82b505721b9c37e847b056a0ae437382ab09060ee4919928324d24902941c4330fb6488c7b587bd13b627646888c8b100e487c9188b72a46748cc1ec847b056a0ae437387db246b10cc1dc9223246a385415c8483244e0c04938928183c2452a91ac2ab057246941f384e30f5548ce23d82b505721b9c3ed82ab012e0ecc8bd83b908660f44919807300ea49f491a814d01922642919c47b0dce1f6c1d9843308aa008c24284830f5620a4919927fa0a219fa919c7db246549f60398075076945ee3f1917aa4db2f2c932ca91101227fc4cc86a716d148de0fb8290a2f745ec489801d0562022c91b86b503bd496e4048c8d24d9244e0d581a3122548de3ef82b1056a025c91b917b004210cc74b927d090a496c0ef81e124fe1bec30f8e150772499293fc2b50562077c93e843303c20ee490d525ba4b6172a93ec2b908f6087a93dc6af176948de3f19236a4f3187c93bce1524e220244ff89990d4e49d65488bcaa4e72f3c3de5271961a2ec45d98b3f227249be7148e92a4cf2ef489c8bc2a46f45ec93386b5246e1f7c74b526d80163d945ae526b93fe340c3e18bc8a4cf45ec23d8025086611541d9926300e648dc010814d0b961f7c933801ca4d3208c3d552678572087c1dc8e150c3e078490d86fb24cb310c3558bb4a46f48dc931c1ab0346172a91bc01d01160ac40ef517b8fc648dc242847b08a211343ef80990136)) (q (ReplayFast.packedGroup 6 0x4ad416a83bf151239144a685750b914ae65af8bc1178e2d243b18bdc9aef35dc5aa52b5a56a2cfa915d2b716ba2e4c5d68b470c4a0efc91552b78f763d2c4ed89d91a22322c5ef92b9256e2d7c5648b48a5732d545648b3ea56f4ad45648d779aee2d6295acb431e922a52267c4cf090a11342b48ded256732dc956d25f01d2011a267c43308aa0ecc03986f1114e172c6318ded196e488c3dd89db13c2340c6888c9519b226946e284cf005e28fc8ff8a46899f4ab454e8ac7150e2cfc5d88b7b1716133c5d252ad959e2a3c5a18b8f16fe2eec2678ba8a5534aa495292aca56311541d980750b96414428e81990042006c114826105754abe5aa8b5919de1a2c35552298b9619fc0cc9228a55b10cc24284830de219fc5b892ad23f23dac5b687bd13b634445b48a9d16e547e62b480e920a24a848fc52ad88aa0ecc03985cb033206fa954c433114e4aa437892231e9649cc4f089d9134a322c5ef8fd91e623cbc90b85c91a4e44e45d452a9914e017c24286f116e237b495485cd0f76276c66c92aba5322dca954cb71255215a407580e90f762dcc21992ad1d2e026408a92aaa55b172c63192ab8666081c4ed89e11a2226945b68a9d10aa2ec2954c43308aa0ecc03985cb18c60ccc1968207066a4a6c5dc8bc1179a2f1c3b191f4a4472d745a383bf24454a9e0f68b30a54b17dc6b552a380420802950c0991d2d48f64cc8d03153a48f294dcb6d25364a7e5db8b7b171648046c7529b953a48ce5fe9232a5332da47218b6c80bf1f8c02f5289977a1d8c5e1528786a60c0a940c63f0a3926765bd899d171549b63538bfd13e62f2c7218bc294c349d43348b910d4e2982830d0611715472e5e4924f2395017e3ef805ea4cb002c8844cdd99ba1eea079c33f17c5017e02f85c101e5496e2fe8076a4832e1429b8b94a44f18f4117861ca443391c59643ed87da0c9455c8d8f163d08be0be922081e703cc228822e8b872d3c07f8ae481e708bc35a805f090a3c6423d84830dda1bdc3ed80f287db2d349228e7a81e713a407983d90b8605f430e83ed241241968d2830087db0fac1f686848b870f641f0920881e713a42e1817d0c3a419492480f2a0cb209c342819d20c9170e2c4861709d210cc91385fd24820f441e985c2a4ab2d3455c8b1ea4972cb47238b5a8b87170c1f0851d22122ae48785241904e1a140ce81bea44f1874925922182fe0c1a907ccab1bf9472e73d8b80845f1f7c1174a99870a2c721efc4850b1108be02f85c1045d0ac615c91ca845f017c11786030c02157c2b285f709d217341dc84330562110c37d86f307be2a641a991a5141245ee18481f7004d2a661ec882b06190f7e0058b5916aa2d7c392917a8563017c11786010b9a486c117848300be13a421986010bee0ac430185650de22a646f691a5241e0f7c04c8789244e0c0a907c4e9077249048d290f295330ee44148a989af748b46f64a998f421eac1428287060e37b23d0c761100e27fc4cc8d030f762edc5e28bcd1af62a62158c22f0886017c11785f7090611ec2af85890c0618042e684330f421bec90783d905620c5492c42b187b20aac15883e707da0a4492c81f71412024a907c3d1250d1e8615882b9077248841ec87a11c2a1bc490747a18772486c3788733244649c41f392810f41488615582b907a220a49105235a4ea1fac4f889990d4e2ed2910c7ab24372f246ab912da4ea44b2117c7db045d358e40a8c7e9a5f0b149424a6196f626766c78bb68cd326745fe8c9f13c21eec5c18dfd172508be02f8d6b090611ec2e683b9086629840d5822f003e4a2437d86f3179649d48bd422f8b9a486c30f83b90cd22ee45e38bcd17961a2c3788bc1162e3a344dd822f229519a615582b9013606ac30f85cd077234bc32886690f5649d46b187ea9a5f0aac15a82b90c3e17341dc863d0dce45ec91189bb15221eac41483d11e952986219805f076611ec2418d6b090a17345308d2f24371bec379921a9a5f16242e69207004a0ee469792750fd645ec4f58c8b1012201c3b0851d0dce007c112819d07a6209c34292149a5f0ee437892210ec234bc9115221804a147400f81a71c2a0ee4911917b24420f4c9388f490e4a3d2c5ac8b7f171e0b548c3522187720f6487683350f7a2764645880716da1c9490f4a6180be11ec21985cd05720ad43738a610df6486e5e59275077245ee70a917a94c3017c242847b0b1210cc2e68a61240f2e145ca8d8f1799298602f82b908f60ad43738e15086617341dc8a6124ea45ee3f589f113d6266464586a72441298602f84e9057211ec15a86e705560ac4219848307721eac53083d1104648d49204a618b9a486c41481e10bfa01dc1488e5114c227aa896ccd90fd62f2a02fc7df00bd0e6e1cd830687e71eec8a589d916aa2cfc6458a8880bf1f8c3ed83f308a2017a877ce9d0b2e031c2c64015869a00541804f67a2722d5c16783850b6604a202fc3f30df2017a6e2cbc716922f047498b16916322c43f7405f9b8a017c1f983b921de187c8968f67165a20244ff8d0317921ef419d8b449ecf187c374925b0c7a49947b38808a25b45ec1f9805f1b8a43bc90383df01361ad42428483089e44b48d2865124da0c02896c6b5090a11ec2228d7d0b1a031c1f050efa40e0f7c04d8e970d6a0ee42e5813324ba0f8437b929a9fb3) (ReplayFast.packedGroup 6 0x363c64585e32512201430f83ff080b002c5a943ff890611ec242805f0a264aec2e5867f0a3a4b3c0b6840507fe101c00d80cb00ee0cc415782908a27120c2428e970136144c95d867f037a10141ff840700ee0a44131802103ba04541985253904e4b5c33e86870c3e4a2440289ff1a064a3492981771a6d052e02e86f70295485e90b8de2a59b2d7c5a985e3169908ae0d4822a82971f7c02f805d08a2052a88fcb3d1ae3189459c422b8342172a0a5d2df01323a5c04b86b5090a120c376844f04564b3488f882525b2052c30f92d28297172c6b8814b033201dc048840f04fa077a96fd2cd0d6a1214241844f223e492492c52cd904e10cc242847b259a4b5c324858897c70b5419f8be2a5bb2d4c3128b4ea5b727646458f30a5b30dfc228844f234a49540058eb300c22c045a98b1b068a01aa88fc641223d4b5e5e487bb13b632545b08b7316ce44ac5b152d586f20dd414e824ca5a3320450f4dc993c226946e452cf829a05b4962c485090619fa605c17b18154ade7d78ac2a5532e242f18b7480bb1f6c02e41f1a38607c2950c4f902ce39ea52ec2d5168d087e046821f14b948469088b32a4ff031c023521b968a0efc5ad51fb86b227ea02ec7df00b946662f18ba6a0c72d545ee8b3e9da72d145448b5a9bc72d5c5448b409aab2d14596833b05dd1e1e5ca8b851662339c57d4651812e1e1a2e2c14b012103b693a80ec87f32f4c094428184a2077a002c005099d086630f922281db2f2490d87bb13b634445e586a72401017602e805f0432120c23d84850dfa0a041fc92a520f203b437385c52452187c31e92d30666031c54040ed8dfa10cc9548483090a48a495d867f1d2e209c0de8405013603b401080c7065a08921fcd259050308642268483090a1bf414092a520f203ac074807707f21b642e292290c7e1e14159809303ee077a2e2c5151d2d0fe6241847b090a29748fd81f70b8e4aec33f8827080a3552140c21908f6121437e8433050217042b480e90b8a0fe436c851b06660cac3c2804705f63d0a2e2cfbd24550a0610c847b090a1bf421988a70ca2159430185c51792378c3b086d9050227ec19a92151cdd0a060fb81df05020c1a6f1cbc90dce378c50480cd066a0c9c96a4de39792009c1fc81f720c64b52328c4330ad203ac074922b07f21b641998c63022a4a842e543f99bd2297210cc45500e635ac1fc8761043249647598ed31bc508661fc8761076635ac93a86510432187c31e8bcb170220144ff89fd1a0633645c8928b0a6e1eec5ae8bb7178a1a2c8cc42198906121495d85cb0cfe49fc41384050042032410c46518dfa0fe436c876108aa35ac23d8485256e146c3c280970ca216349628021018e4b42962c4330c3e4b1473592bca58b21e41a68b6ea56f01cc1d9847b0dfa10cc2e58c6317920ccc95b43f988aa01cc6b5847b0dfa10cc37383f924b2378c30f86410c7e02341118eb31ec626ea6f1c3b3090611ec24286fd08664aec2e5867f104e318c202832d256e3aca1fcc45500ea1bf423d86e71b220ecc6b58483090a10cc6f183f923f603242e592a98c3e190431f929d04464aa28fdca5d043e49fc320863f00390fe6182830724fa0fe41fb86869bc711ec24286fd0866378c96b8021018e4b145e592cf239632dc8fd8b80a5af115403980eea5ab48544dd52d397922d6c6a98ea89bc71bf423d845525a200846f152d180ea11ec37e843304020c1c93e922d259f4adc5e44de38dce49d452e81d9060a0c1c5e48de3179501763ef805ca59b190495d52cb83763ee2964c0eb01d2469403b923701213b3e0058b5d16aa2c046778b1b16ae0d1476752c7870a0de2962c58d018e35f25f1c3bf17c53b3e76787bca24b2d8c6e68b669d9f304c63c4e9fa4ba0c1a690ce9f1a4121e6196832b008e0874623405d8fb601721f9c3bf166d017602f843307e6187c43c848509061bc491184330c3e3b3c5db8bc5179a2efc54e876300b93b3e95286410c7e18f430f8ecf089a44944118fb9037a01dc9638732a24b10cc89283351ed6282408a832c9d9f10cc95286410c7e187c22a80751d9e208c7dc92c50f564b1e3b08ad1100a0cac4ff833510894b1620082c32587311c1964ecfa24a0cd47b58ecf1bb1449689287bca58338a440752bf8ef60b0c93449bb93761ef46bb89db1a22133a959c6470c9216345348c471f0235f294dc34d1bd921e61f9861f00be10cc242847b0de221e4911523d8f7613e44ed85371a222e2c5ca8a9d171d21e62e0861f086621e422685691bda4acc8efcb710f7644964ed89d91a22322c4028b6d16d21d8c54e8bc090f3187c219845510f237b48928bb7178a2f345d68b83247a477a892ce150f7627646458805243e452c0f08dd9069a4a6c8928b6c90f301cc32386490b1a043c43c804701de3e046f6834d24fa2dc45b68b69060e07848ff5223a4461eec4ed89d91a22322c95c84cf10114aa695492bd96ba2c545a38af9077e0cf44dd52a98f763d2c4ed89bb1a22133c6bbcb5f077e2d22267d2b5077e35da1f9d2a90866133c27484851ad61594952847b0b121bc470a8ded234a0f7418181e1069a488c8a5920307e535ee6f68d7b03ee0f72267d2a900be133c41192bb890a120c33e44cf8866133c37888a71c2a488c7a587bb13b627844ec8d11134a322c5ef8fd91b8a))) (q (q (ReplayFast.packedGroup 6 0x472a242c7db043200146e484cf114e1bec24284330fc61f7c2e685c1225a27f493c9215217248222e0d2751c2a49b45b444cf8b82372400282190b9a10cc3ef88a71c2a29842e0800509d237243ef8e150432229c3f18433099e18746f6919903c208ba267c4331b9217043ef80050b9a13a422a8219114e481c6c787e3004a008c24185fd1d3e01dc39980ef0cd226743d089fb069a133a74fc8231b1d26769038669246226726e4c7e3088a3c626c7d2d916e1324e33d840e93872c141088b3693232f146c78b7e8b831f8c221805c8893012c023858e885b0b148ca8290864b2c4c5de8b450422484a10cc5c1000903b66e487ba800b017c92a8023004a10b407687df0fb600142e587e30df6110c19284490de6229c30b9259242a086404b8c92889310ac21680230d6a1bac92c86171d3e025c1158cad242a324a192d0510906429a10cc14d24ba270c0388990800b1f8c10c861f24aa1f7c07680250046017c2198443064a112424286f3000a4964186882b06a248d403880ef13f5001693b92b9000a49e2224c6b5089249648328b6e864b10b401280230866477c24286f30c7a187c5b7922321720c928efc6b50892477a911c351150a43b28efcb6f20ca4822192d2750649324e0128c930de6089c4b39258a1bb146c3c24ecf967a178c59b4d71a4522ea2649c42b004a4374219927913fe27f44cc89a319b2371422292751c2a48e210cc6fb01db495421982190fbe1f6c6498d71088a110c45380ec9ae3008c21690512589324e92a82190fb61f7c3f1843319261bdc2208443114e1bc470a8ecf233248cc91181e1241a49246b8513f996e48aa74fc9c31d3d324e92a8023085a086482884850f3f1e7c33f49bba5be2db210cc7db0fc6495402f84330fbe086422289bb08864a040768649003e1bf430f8c9325a648ec8ce49bb888a187c21680230c7e18f4320801f0dfa4b4c1118a85066508663ef87e30c3e49542198445227e1bc48ef84330fbe11143788ecf0886110430f802500be469491186491376086491681751e8d488e70a922323320784924523396d22dcc5b6868b0e4a48cc353513fa4aa1f8c3ef84450c3e008c02f84330c7e190400f84830de2477c320863d0c7e187c41182c30f562b4408a8333244536b659b8dad15d1324e93a8bc90f76276c6888b6d152a2da24ddc61f256244fc19a89bb16ba2f345e28bb7162a4af4392834d152a324c59749bb866a4a6c4dd52b1904618fc20782c3003d4a5694a8804a55f2c7c0f68b04a54f446c57352a58a1a146c3d5529fa40a1faa947cb0f0ec62c42940c6470c7e03b293cd289100949c69448e56a2f74a9c58b40ed81da45ea67bccf7145d49563f1805ca47b2da43928b6ca453178c5bf40ed979203b43dd868b13b6325492a5199a2f61aac8a5866917062f342f18baca2f74a7c5dc4ea9976e48f45bd45c7934a3a4a02ec7db00ba1bcc2e34a85845604522e3c05d0df6171a418c09b15091f1e16a88308b8f171c92c87c71d52113402e8f1906a6469450491990aca45ec30151998f8e3aa422691a500ba0d4c24285c700be15a40758077060209fc1428409259207023e3c5c724b2171c02e848510560c3478c84330fbe4a243e391251e62187c45347c7a57227fc4cc89a31fb22db454e92708b8f017437985c6864b3b4c19289ff13324abc54a8ab9164d171e02e86fb24123aa402e85a12172017475485a120f203a40758f19254a120c23d805f086634dc3e387df24ea185c70a92890b8e4a04914861f0c82201443c89ff1332268c7ec86a724e13aa6754805d0df64822754c05d1e321bcc37d848508aa35ac02f92790866130c03a9199246a1f7c93a8e1525724a24947928b0fd64b349008169070e1a9c4ca8c8b17ba3aa44038bab14462aac53586291fd549c659f83bf24e14a3e4f889eb1332268c64592b517ba3f6291ac3b319ca259c11582071b224a3c30f87df24254666415830d0fbe385495c8b81233248d293cc05d1e321bcc37d848508f6120c02f9279090a42e293cc43308aa4b9403a82cb0fbe185c95c92b10c3e49e40028ed2a56335ac958867ea5cb01d41a7896721724b8e6c8927d06014b865a592891d7a27fc4768e451689410e57e8e311631171e74b85c701321424821506586a64192418c33d10613c6602e86b51e314b7e7468b6aa5b70efc5a2406180c22df2902cb81233348145e54061a3322f0202ec7db00ba1bdc03052278b120fb622b898c80c32f24030805d090a13a42e686b5086611ec22883ed244e162431e9258a44f489c45343ed87da4b641ee80cf0f76276c64a855d17014b665b08d8f16c54b5e3f792cf95322d2a030c7db00ba1bdc03052b99b8a38a495c4d718f7627844ec89a519163f6490b8be30ec621545ee88051ae245d2959c0ff1c894a4e7498e2917b94a363b18e6a97c72d645888be3168549ae5b69293224949565e38b8f175244ac5bf43ff939a328a030c7df00ba01841ff5253a5122764645921ba436201a289c0cf060d101e96d87ba87ff2f24376814ba5121eec4f089d9134a322c7ec8bdd168901863ef805d00be0184242847b0dda229c95983350c3e4a240a5432596b22ae459540cb8196011a0a5d26b100901860a587df00ba1ad4219848509061144376844f0c2e494c924925500c23acc946832513b2) (ReplayFast.packedGroup 6 0x48c4453858b08c6159c2b5810f008e17fc92f8b6c906b27645ef89e1134a0844369831f08ae03d42c7469b9006248c5c7922b16d903568e58d1116fe24244f089a5087e338c77b8cd9192a187c5238a8f159e16a45b688351a02355c5c78acb175218ac06a808903ca082c46b869a9aaf18e45eb899117d92b2e41185331a223bdc66c92250b321c8c890867c81ab18ac06a483596fe344477b8cd9192a291c5478acf100620d484e89918bda43a43f7490988721cbc353483596fe291c5478acf10061b3484e88d9087217ac4c8406586ca46640328b0f176220d46ab8e6b14862a2c56582e11a2233648a38a9d1c86372c0f584d302d2354c41f8909100a20243b48feb071d20d65d885a90f76276c41a8e6b8fb62f0241ac61f14862a2c5658d1119b2218c8a38a9d1c86372c13985cd09a605a40338da5127e01ac60e91070c7218ac5c68ba716d6166429988230cf901ae27e910080cb0d948cc876300d6019441a8e6a9a8720144fe886319b227fc4cc8dd3228e2a746e58c1d09a609cc0b484fb1e82440241ac7db1546286c58b87bb06bf276c4f089d91a2233644d28c8b228e2a747218dcb131a10fc89c827309a605a446c40659c2a01943ed8335251a0d7c41a8ada86bf355c70a87bb1a22350c4f089d9134a322c42a835f131920d66ab84cf9a2233648ad40658fb601921afd1390ec60d7a032c7bd13b2322c89c89e1134a26344ed8d111a8633643b191f5041608441078e6f05c201948fc835f832e14044318211041e01040448865122a24c41e484211d522532032c5a91566065c280886319b2010441a8865119224c4210894d06be133c032824b1f8910862808573084211728fccaab15b60d348ad4ea985ba0dac55a841f182d0d7e1af8dcb16e5133e49b88c9099d01ae3ed9199161a1d8c1b28e150b5201ac16f87bd1cde278430f89a51246480c299859f0bee19fc492d1f90acd01ae170806b05bf0d24578406b96f62ee45438ac7147e1d8c70a87bd1cde276c4f089d9192a2694645898d23e23a4c7e891390a0220d40cb89251ef221944a689311d520b7c55e835f00d621aa754cb7b1772003c05b845d0ae237c475492358bd610f26d1c399100105b60cc816d037d2a66299886f8b3219f21b2c7db06c9133e16f800f09421c4c38d87291b450d968cc836515362b6c5e08bb9178e2c5c8ea8b31068a1ef473791f513c227641078211134a322c267898c86cb2a648cc836510de2ecc5958b11068a1ef44ed830f141a1f8c5ac522f925610ea915c61f0c4a2ea4744c82317c717dc80749239cde48d4366486f9c2a3a245f1830b0a9638542d487632456355c6888cd910c648bc8a38d431c86372c60e84d304e605a44378923125624d4033807d220148e63b189a113fa2634402923588ae187c918522b8ec62b1c5438b0d164e0d143de8e6f13c227644d28c8b131a47c4267d1390a02065c061884686cb38541b28acf151e291c5d98bbb16562c445bf8345156207b43de87230e621cbc4ed89e113b2344466c830f19c626949178a0d148210dc2678ba9244a2e3c8c382d105a63c345f352258b5215c491287612139133e1a285e31e163e1c42e8859119e20dc12784cea44b208c29985990c7a1ccc4ce867ca13b1ef44ec8c8b13c226944ed8c951cde1b347e888070a02065c06a886a86cb38541b28e89961e2ca49128bb086cb2f8c1858e150ec61f8c7448d1119b2218c84e836524693a264d089db13fa21543de9139040e0cd4744509d8ec638546888cd910c642741b2c725245e451c7218dcb0e2a4abc67783650a9a273284ecb2724562d5441185330b3218f484e867ca46b1d8c51f8ac7161a2c9c5bd8b8b068a1eec8c385371cde27844ec82d3186618e44d28855131a116455a522b8ec628fc5868b27174a48043dd834513c2276473789a5191618ac8f8922b2271267e4cf898c97c71f8c5f1523383da451a54cca9916e548c62ca8588953346649188a9916d22c0c5388b1ca463466490e89db1a222db43f18b6919de451a915c7eb0fde390c3958ac7121a2c9a8ccd1990dee2f22914c76314ab27c44f589a3191629549285199a3321f8c37b87df2412052c3dd834d13c227644d28c8b24ce0ee41959223840e481e5de88551785477e8e4832ca3970d2457a51ad80ea46b28ccc6f716dd44fe5ab876316b144b61dc8d5324cd429e074856ca0cb26c450046b38d661d1484350518d261b327f2c7bd168a0cfc5894f67859e2cb2601c30f19b204a461887231805273e04889cf01260d349614a6181d629827b2c385059e0dca78cc3451fc933f61078cfc9d3f18e44074d478772351a6f6cb01067e2cca358c6b10909363e26b90d497c73d944ed89e113b2340c66c89a519163f645f18b2b16522c647498afc97c72f8c5878d8f17752f8e5f187631ece2f740618afe9b9303741a1812c9b1f030c7b34d7b90c61c4a652c2c30575325e652880694c3180c2b6465d803619724cec5f924b5219e2fb85668f430e2c3f746698ede218230ec7631d1d17060f184cf85a2082c433442b80ea325a1efcb0b17523a4c59e42198e6601da02fcbbf131a2f12002c4850de6001202ec35313f500163ed84850432001427485cd00be10cc3ef87e300ba008c21586ed07be133c2b286030bee48cc6f6913f1af6045a267c4330de2)) (q (ReplayFast.packedGroup 6 0x3fc19e8fa482df05bc0d18e7f16d62f2c73f8bab16b6482419a834f0cd22d820d1c16f03462eaa73fc35324b1068e0b78bbd02de39fc0d18bca9cff005471a41a382de2e040d18bb484b309646e641a3972218945258ad31cfe3dca0b7c16f16d62d9c0d191ad24ae0d3c95c51ad834605bc9418335069e2d845a586699e5e178c5b48a2b156629cc59a8b030d123aa41088f411eae23ac47888ed19b2262c4ff88d30cd1068e0b78b6702de2dac00a8e35034533160778303060a49f49364cbf851601da0d1c16f16e605bc0d1895f8bc62d820d1c16f0fbe068a0b7c015103e05bc97c833506a24b244af8baf174a2d4c5928b0b167a45d450683bf197e3d5a4afccc5235a257c2f192d2a5f30054635416f802a31b2077c0c902de03ba97bce4515fd4ae63ef92b8a5eb1ed4602cc0506054a8e95180eea5e71f7c5ac52f196d228ac5598e7ea5a734848d6800b248a2c6c6778c9b15c9257e5ca8d7712bd4b260058b5692bf34845298a9b15b62ee45a48b1724322cc4344833712bd46b60058b4c802b1f6c00a50a7821e43b2617cfbb0aa928865aa8007164d0056964801517791ac619b834315c50ed65da8689076900569648015241119462d290b08c07026432843b597022c4c5da8b4515ee2cb40f680dd185d005696480150fbe486a00aca2100be0d3c96986b114c246b4301807720da429c00a83b5060207ec8768047095e2a1200ac34f235a180c853906d14c201dc97881fb0d7e138400a52f1869e43b49778114a5a7017c96492d2a5df025c1e992ed844e259a969c7df25a62f2a975c5f70b42159a969d2d31769486e9448bc316262d14937921aa5d32d6c5e18a4b15262b4c5c08b13240a29545d54a2180be1be49648bcb259228845da52e7a4fe27ea510d2c90fbe4b9c5e18a4b15262b4c5c08b1314422d12973d2c90fbe4b4c02f52e5850a0a1c183523b8b4a42e2689cb13168a48ec689498180362602969c34f25a62f0a96fc921123d4b660ec80489d4b3a945834879a39221e2334c66910d9068e94c89eb191605365b687632249005600a85ff0b962a140a681a319c94b4e26789a113fa215489c82070772259a964c6fb00bd295652a8dd50fde0dfc18180cf0e56375439688d31b4a4b244ff89571346155c7e89030a59319a476a52c58046044a1f9c3f316994af63b18b7ea5630a14145840e995732ac6f8529b866e2cba946c0ff067a0c72940c8ed17f5415e82b8b92a4ef07f435f507396c241cc58e526d851605c403b525b966e2c646ca8ae29247134c4915255964e1a24594523ba49e48ec5a251bd803e46f2928cb4d13863d5c59b5109a1e20e14884523b85aa253291cc3451419260600e801f130148de6b88bc6a4634a649008d7116c245bc5b35199837a1a0a530c07114c1296e3da8a5a845b0abc0ee822c86bf1ed42ab405f8fb6017c8cc8bb500be2ef402f835f179548ae033897d0be50d7e02f8bc906be1eec4ec8c8b1ee71f7c93c435f80be2f243dd805f14962b4c1af8f729b570cec6d5522582ea05dc18151f98bf214b433e5197a062478c5f45055835641528adc2cf1235380e16187771c05450e3369196a2771d441d38800984f007c61350379a220c3c81b894ca24300840774fff85ce13e2744cb53059e2c92332c0a70146199272ec2730fd938a617385589b8f229c72e4d438bda21fa5e9c78317a627da5f1c55d0aaa037c6e346698c5218ac4698e5d1b4a19a440348a78e623ffa23dc7eb02524b321fcc9f71b4901960be830880bf1f6c6a1879700ca46645db8bbf0b522f343f18b5d0fbe017c30f83f917c6483400588a708f648c26a1c7db000a01948cc8bb7177e16a45e687df00be187c1fc8b710fc62d744538e890015229e30f8bc5114e483424b85cd1c86336491c405f977e2f143b18ad7149e350c4028e2900bd0fe65c19199176e2f345e28725162a2efc5b887e316ba448459783f91c7944865278a9715ae2efc5e28a21168e0d3426789a113fa44ec42a4a218e4a1a2474989a11a22336488e8a9d1212390c21b85ed144137be0338bed129637ba87bc76d08b61b326f7cbd70a4237ba867c207213b0d341954fc58a42196a754cef70e623aa27a0c72f12123aa65e98dd484af095c91b4e6b8036433a71dc52f09dd355e0f282408d8b1b142bc4d19a34a1032565c0bd025529a68408807052e0a8411c49f9869a119c23191c914d221e2492c20f0ede4572491c4d70d4d219e3a087328d373364688872f21ee45fa1b2c04300821b4a032c7df00c903561c68d1880cb466470a836500ca2ecc58880d50d36248c3ed89d91916219c5e349239622472c3de4867977620143b78d4f148e2a3c56789db13c6340c6888cd913163bdc242886717523a548a189158bce1cbc3f548678b3e219a242c4331c76121234dcb1117762ecc70a87db0d3520d613f89f88d371eec4ec8c8b16fe2f1c5238a8f159e0b844ed89d913c6340c6888cd91112262c48488351752472c5678a8f148e353c40488050ede2db434d8b8f20b2461c29b8193017a15e41898089157a245416d83c8906b37542f18e9510da46243f7469b8c7a2b2a06ac065177646645d983651c2a1f6c3dd89db13b2322c5e38b1101aa472c30f88a7175218945c789e1134a1a6c41a48a78b3e17dc492879e906b2c442ca88351686) (q (ReplayFast.packedGroup 6 0x178c6f9915312c21b144024259837e2e4c5ae8d51165e09649068bad0fb62e0c29b8bbf179a3e7c2f18b47069a357c4fe900321753e7e16a8f9e9be7178c64a8cd91be644aa12ccb71037f354412c81bea58f207c96342599c3a453c5c887db04b148ae24086b8a29f1bec63641bf96d6453c34892f3229e35445b7868900c220c47588b1d0fb62d845b486f5037e0d3c9748966837f1a245b486f516ce06fc5b9514f969635448a78b609abf325466c8d5f1299453e03088311d622c749158ce512ce0d3c8a752e995ba089a8a7d14f24db0764113522b8c3e2b9c5b185371b6a2cd26a8d26d22622e0c5df8b5d1aa2190431f865d00be48ac97486890d222edc5e28bc925f3208c161873b0eee1e9a974c05f059e2e4c5df9057135e27c43ed86410c7e197430f8bcd17920e1429b8fa913fa268454b8ad7149e208c16185331d8e1ebc3b087770e46203c5e287f10e2a17ac2f6824521ee3faa915d13116e135468988bbf245644c46a852e18d122da2898d26d226218fc97092d316b54b8693691310c7e2ae4969c6fb24fb16942998cdf9cd2337a6acc81d0df614cc6ac5131a4da49f43ed861f000e2d3c9228b4d16a64b345728d9520ce254c5998c8b11120d44693913120b14b1e37d83d4a573139c29a527d800e2d2a741c54108b23a0a936c061177e48ac3ed8061179a1f7c0308b8316ba0b3c5c98537123a27fc48d89eb177e2a5c56b8a4f178a0e143f680d5227200d4396872b1fd5492e4d888daa4571a4485d4d51970635445ae4d3b8a5e34ea90dc0df0bca155a835c0df0aad35465d68b930a6e41ac6a84fcd8a723f3242bc76b10ad429e01090a6a2871954003485f85a6217a153c39d054d21b67d7886c9f9b00b47e642798a0a09e26f7cfaf1bdd2ab619c8aac95831da45604ec39f1e3b0a46fc45b11bd380e338914290f30d3443c4c4d814a3132339c6731c0510b603a842c939f02544e751cd88ce47328f8c69123e13ba64118ee890bf14f442f4df9844637e22e0c6950b8134be3a88d2ea3730b3c963517989da45e26fbc3451bed38361118e0ca277206489d406b898e01aa8d6c34d1ac14406263910080d30a3c034506b859e178c8358e46a007189476a4ffd816a4b5276fc9ff11823ad69278b9115ee48547fe40618fb601820b7c2ef22b623720a6cedf16e9018600a8061029a166c66987cd0fa6162c40e833501ea05bc1a787df25c105be0308015029a166c3e6881d2411053600a816f029a0d4c75a87cd1db3207c9044eb58b3a018252ace2b1c8905360a6816f069e19a63ef8b4b0cd22daa0b7c0150f9e295440f816f1795394635c8ed9086105be00a87cf14aa207c5de87df002a1f3c52a881f02de4a2497487cf103e486a52acb7316ce2d2c5b5816f0fbe2d843348b6d0bc61d8c5158ab314e62954581466996da3cbc3488763227227fc59a8b03134638c20b7c0150f9e053440f8bcb02de00543e7814d103e19a45d58b5b0bc62cb49258385059e27c44ab88e115ee037417990030ab919a600a814d1d821f3a0a6c5a916c21f7c5b98b6b16ce178c96b89f113e627ac4fa89571362322c4c58c7b086a4a545b6862b0d221d8c58e8b4b1916201c8ad83c1156629cc29d8bd7126e3de41248da880c300540a680610cd236c64108cc88cd319a45e58669172200540b78669170239446d88baa9ca31f7c944425997021f7c94482589b6314dc2f1884c9abf394497a42599756481490a825915ed30862a18db095bb07ec8474669802a053463680608b9313a435c4061829a05bc030856f172205340b780610ade2cb40a6816f00c215bc5ad814d002a05bc03083d5104215bc34e8b810fbe0b3c9448bab14962a4c902921518423732030c14d0b52348403086550b922d7c5298adb170a2e545988b4915f60ce407f8d771c8a2b744758381070632546cb878709a648aa2e4cd210fbe19a45ba8b4f16722c8457583bf070a037419c82ef11ba2f7c2e446699a4219a45578b57169a29bc9228b1b16662d6457289cd01ba0ce407f888511d6258409690db0cb2193451e8861042246e2334cd210cd2357c5948b4115e60e141df8adc9abf005441086690a6e34846af8b1916562b841df89cd01fe23ac18d83350b4a1f5a6afc537070a357c5718b430d221edc473850715fd357e1c28537002a20841df8add15ea273447585a50fae0cd475a8ade95bb037419c8adc8cd334845be8a2f156e29dc58f8b3707e62dfc95e8ae9070a370c19c88eb11da0c3c47e89cd13fe17c46188f650a82203c0e382470c6e18e45ec40619a4205bc34e87df0cd22d5c5218a8b16fa01845d38b8d16522d043128c2119e519a6690800b16a62d3c9228b590c4a3f7a0a6c14d16de005423ac81d021105365b9814d16d50ed64e689fc829b00540b78b6116ce178c3ef8b630a6e454c0a641bf8bc62d8c59a853722a633ca0b7c16f076a06fc2cd801518762f2a0dfc3b502de06fc4108d5f179506fe1da816f002a2f2c2d281be876b05bc00a8475235a37ac2cd84570cd2208485e87d706a20ed45de51ad88ea2ed423a8b5b08ea2ef40b78669104200541ea868902de19a44108475002a16943eb833506a634849278b2d0f6e239c7d2ca0d16253dce1a787ce8cd32dbc23ac16f103a357a0dfc81d0a661a1433e8179037e026423a41a3877e) (ReplayFast.packedGroup 6 0x5c647688c1028e2b945a792451b5d051e7978f56821b1bbc0a38f730f9a31a42d185a508f23f843779237028e3dcc63484570f9e0cd43e6810d25c231b4979807708f211a423e86bd0d720bdc3918d69003647143b091e101ea069c76d8b35224a27fc4768e4502e22d4a6b4d3271ad131a6859935482e32d3c5a6896316bd051e40e810d0dde48dc9708c6d028e025c0b8814123c203d40d3810b044a1b7c37187610ee61e2c12f86b91a7e0e7423c8b61274a2fac19a8b35224a27fc47688c11c8a3b745a741718dde4b846c641478dde48dc970817118d2051c6c6c7591d8a01da634c6df07b61dec00d4171a6aa1de46c641478dde48dc07280731022043436d8171069e089408c809b264a03340a38149097245f43f241718db60394377830302e203340478119056a4672086c6ef246e34a4634810d08d6344a1cec39d06f9043604b810d107531a63778c68a3c3050494b410d821a1b6c11293a923c14eae3778ed0a75306ac67253a78dde31b45b353a58f9a20743e9835316cd4e8e4f8896f151228ac55985d30a7e16e42db93a18fd61fbc265815b23114e7e59e862316754e7675e8b4aa0db1734836539b83fa01da9ccc7491cf14e5e0f082f49a0f207c68350bb8baa42ea9cac41708b94e4e5bd8b990b9e2e929c8c8f517462ebc2e78b84a0670b34819538fa1521a5c39a538d92ea0b4439a938b8d3225329c4c7dd16b54e1e12c84ba98330f4c60c538588ca1114246538380ee324476253818d12356a9bfc7bb190e34c29bec46109154dee29c8537170d1496234852509194de65cf8bab0c422e4226dc46509b54dde1a382d301a20bc29bacd11228e079c3c18cd90d16390c6e5892305c60e344a688591f7e43529b9c6ed0d714dc6287851b0d092f9e05b816517cd4dbe1a98f4e855b4db435c82ad09021e929b6c6b909021eba9b5c28d00ed4da64518558a6cf3cc462292d6a6cb2d440948b22a6c7205c8075357966a2da457382d526ad4d86144828f081d4d7e0fe86baa6bb1cac39688589327007c00d801d13254d6e581834915cd33366668318a6b31a2c5b4535796c62db45fd868b1e7d4d5637486dca6a710cc2ae5131803644c29a8c1dd0449476e34590fd8676476a32cc8591b4a20dc87e81010cb109fe13f825ea3b70b348c3499b9efa266c6e05127808600fc8938a7aa1fb21845f481011479189e31390fc97eb2fd48ed4d8d8dd6344a27ac03f1b19061e2f1853713b627644f18d03192a22244c58e951be23d8482c90450cb6197c27a818702362a929a7c5e325ad4d366da8af8a6970b143d35349850a1ea2699cbb91a662f020dfc6ed037d4d1e0fd86bea6374c6c5e5534589a6133432d5343978e1a2c5dc534188ca10c299fce6909194cf67188b129d071a4c741533b83f21aea99cc7bb182645fa99bcbb916622ac458b533584b23a5c35c92e91cfd310e5e28bb70e4a2f32131c26318850da637c8368994332844fd52a7a54e2d82999c7230d7249d2998cb5b1eae2d12237c46f0db94cbe40f83d4a65b088c370532b9aea007272ace5510094ca628b851b0db94c9e15682a90dbd4c9615782b30dbd36b66d68b74a5a7344c0458c190dbd41963899065100d48de024804b0dc547ae23480529cbf2ea45c78bc7246e397a8e8ca1115dd44c600f801d262135468e8821e9a271b8c56886dc84b3145428886dc80c3001412c863d0fc60182336d1eb19c21c8212cc0050f721f8c898806104b2354431f882106a64b4c689866c99bf169466f53238d221c52953cb63254e2cd2990c809188a1fb2336c66d16b54c7e1818077237b05d42094e7f837e1ae4270807694230b3450841bf8d7a0a3435c4005837e1f8c03086490c8e187c33487df0b3a468498f87db237a1d5c73f87d3000a0c9485383d11cd23e04013846309162fd4218531f8cd206fc8d087e31e4e4c761a99208a6372d6c1c28b2ca633037417952ff85860f4497f5271a4e21faa98bd2bd16f9270e5be89c316fd4c565238a8f159e2fba989ca3f150e2b1c5f753118096011c2c8530d867238ca334c7e3261a19a2987c21116054c365b7930d037e1f8c03086490c8e0d3c98185830df61f4a986c7e325054c2e3d787a5055a0b1a1efc3df174d4c263928b2aa60f1fbc3f692370e4a4802982c491091e138c29a5303987e022c6725301808e012419752ff8822102c0bb81c09c5b38b44034c8399061fba97ecfbb1b292ab616685371c0e25841878aac9387270c7464bf18bc618944048bf11be13bc64ab891d0aaa0b6416b8ef0a5f70b6441b48bb8a6e22ea979c74b1d894ba603980710eb94b8603881fd14a106fe3dc87e3037d414622c9050a587213c6d2804f03d209028a0c5e5217706cc32f445f947a117a689c5a50df21f5a336c0610c8218fc336861f217646f45de82930fb62e445a28b81179614dc16a8a9314962b4c5da8b130d1208444a6891b1a2622f44758961134226543b683211c0e1b4c77b8103020221846268abd109e0794027823a8cdb0d4c41090b123920cac3369141258549f66709268a177018431f92d29aa3018431f92d3165909665a5825916de018431f86f524f909665b58b1d16c64b845b78b6100c2187c40e82590d8b1bec7b942598a6e3e7c59a41bf837e2e0c5c98bbf175a14dc02f920d04b21a245db87db179a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c0258c471daa26342b992ab98b6274a7eec9d917be084419f89e1134a1b3c3d9831d0632064c34986d51fa2338c07f8101157a2fa47ee8cfca4cb456c62a51318b7a132c3f550098fc2264a7d3c61f1b8744c44e94c5f808a197462f897a984f10d4552865e92a3173c29c8c9a889344dc3179008808b007400d801f008a009a1cdc61f1511011604f86fb008a31b48784045873623c43f18fa7003a007c00d89d126023f540258045254e309c327898f0b9e29144e9859d089123c62d18d0687374c047ea8e6b066e0b34170801d003e006c4bb83bf12a24b8c4e9898f1b8603fc47588f1061e248489b89710fb62b6488482ef019e0e6c9324951803a007c00d89772556007400f801b13a24c047ea83bf1cd60cdc16682e1103e02a403082111f4e0c6429c88eb1f521a24348898113261bd439d87cd0d7625449b65301803e007400d809f06a24c02971c5971af94aae00e801f0036012c03686ef0dc54a9e2d286fb1cc9498e2968a7ca44f14cc245497b8f7e027c00f801d003625ec00f801d00363f9c19f90f122fb21e44e5516b8dda1b827d5c59f1f55444e2a08697129943be3f08bc68b1f1664235858ea167138c27486829fc3308c075896c8b0f161c0d48d129f9b4ca468981a90b193ef61a98967196e08840634ee79f9a2012758c37f222930d6237834f186939367fa8df9a2d61b8a6dfc7bd1cde278430f89a5244d35763da834705dd304e28c84908ecb12743b2871293cb1f04609914684e3336464a8539222a1fac2aa827702ca13546d2883f00ce21dc49589bd04e2038417289e5271e2532138c00f016e09c24f2cc950aaa1354817938d17d1257e6ae89e48737168483c40498fce11bc1a7810d0dde31b44af90b3073601245b4439b8d86187c312900c809311bc1a786ef18da2cd4237834f1b7e42cc3f3895f0b4639a419a80490dde31b46fc8e431c9a27fc4768b6d0ee61b7c1038eb10f920e6a758c6ef18da38e2726cf311c731f845b64df993e227d4460898b15ce2d8c4bc8ee71e9936fe237834f0fce257c73484751c6e364c2358c371f7a14a40d48e4d21dd2fae7368af088df2fac23a846f0dde31b45b386250dde31b45b14cc58c462e8a650c7e1169911be3778c6d08de2d8c5f5c59d17d529565af87e3174513ce71c896088df1bbc23a8c6d16ce1bbc636810d08ea01246df89ef08de2dcc1708ab314e628ac5738b69166a2d8452a865f228213cc4f889ff0fd61fbc436872f23112b561108a8595aa0caa52ac9851916261c66c87ef1a4e0dfc1dc830112ce33940ec80c688df0c2c2b882e116ce4a9c2378b6511821f8c4ff8f30941325bc4f889ff0b6e16e443693a088df14fc5b98ae7166a45f4703404988ea04343778c6d0b9a29546a5834f1b7e32842cb8a0908de33143ef8a85092a01243b085971bf1012636f86dd044210bc0244df9a24a27f44318b6d16e630745b44a85950a498c6724cc594aa0d3c3778dbf08ea31b45b28b670ba62dca237ca55069e04346508a090dde352c2cb811526060cbc3bc822108de0122650c47514aa0d3c6df93910fc61bbc6a5810d18da328475885830c9237e41974ca18dde11d42e68a55069e36fc9c887e318da331408685cb0fbe09647f0832f04423284011938700ea4b8a7f0c34f021a1bbc063932b0442069c4b340c793f6031c6504eb1869e20c4758896719ca0884973802315013a763f1939094ab30d47f086ef18da2dcc85986ef18da174c5b28a5521663a747348d1b0dde31b43f192ab08ae1f245b18d270c4a27fc460911316694aae36e879309213a762e68c351d3a03a47de4a558dde31b423a8c351fc22dcc5b385d30b2e2b9c59a8b0316c62d9419e80ff0c4a1f8c7988a551695444e7a68ae69fc3168c8894c359fc2257c2ce911292bf1bbc7f08c6d2166257c5b98475272204343778c6d156629cc5158b69166a2d845b286230a7211ac15f8b6d0d1645bc6e9876b13e227ac3b48ef119163c0c432495f8dde31b40868fe10fc6257c3ef8c3513e24aaa61acb4b11da2b9c59a8b03067a051c1038c3492bf1bbc636895f21654a5e3ef9306a46f31b45b9495f92be2dca8f0c7e117513f867f087e30fba11d43778c6d1eba0b848598b73166a2d8c5b292a722fb23044ff93a29fc31bbc6368fe121671bbc636847516cd3f863e48b630c4a36346934f49971214dc5bc44758dde11d276dc62f1ec13b2e9ac8b6c9d8b3b149bd8b748f933cbc5a545c39e922d221cdcf570b860c7a117cb9917461c945ce417194ca2e1a086c6ef021a07ec7ed817126aa1e2c3e685a502e24d54377810d15ba0d3c01281fb1fb61e2c75087cd0e921cec3b0874b270e2944391822f0d7a31b49d387c9073603bc765861f0b963d62765cd8d10090e6e1cd8b61273a27f466c8dd516e51f262b1830707364e741bf89fd19b23b2a0b8c4570f9220740b847c98dde04340fd86bd08f21f320b8c10d03f63f6c3a487230dde2b741a7833514a235d463687c90f16412410381dd107608bc0b880eb0ad13b2e3f68b7282e346445b381710fc6050c7ae839d077220246c6c9ff11824a9a086c6ef021a008c7658f451b1a04343c593aa82e32dcc5b08dd5166a05c44f84ecb8dde31a40864ec5a6f63b2a6d7c56d00d20c0a6c6c10d0dde3dcc634c46518d10bde5b985d916c1) (ReplayFast.packedGroup 6 0x1dfc00b4bff879e005a5fdc6df07b61e125e7c46b0b2102560d58e9a81272054664409181220254049801695b31cfc29887a4949346541e7840e93a71dec3bc801693a314cc34149cf9d0216424e5c8cd1d3e2f5a4e4c81b17ee10324c1c4691e75244e72a8bcc92232d3c16a8b38908b159c2b4844d0aeb03ac03b43b5876a2dba25fc59f218d0ed65e78b350aea0ed45b287df0fc62db45a587c905aa3d7c5b58845028e081c203939d0ec241247c58b68880f2f3c45a43b58aea101c5b18bcf166a12fc5b987d90fba2db45a587c905aa0ed484c846b0de21d8437182071c590ed65b583b5122512fe25f8b6d080e2d8c48890cd16d5244659a8911097f2f3c25f8d87130512fe37f87e70b52101c5b18bcf0b9a0bdc2e98b670b26159c21990c7089a110c5b484bf0e4a27245b58c7d22fd272661b8d930de240ec2c3499397fe1ef24c1ce430fde1fac5b4872b0e461bfc3f385a90aea101c5b18b35156628ac3f2835d1cf21bdc5b086b9086649cc4ed863b192a187c311855b16ce0594554918923262daa31dc9d91916276c4a191448aeb101c5e7857516961f843f18b6d16ca14e45b08b630c76260c5b5900d186e1bc4994858693071d8c6df4845979e315a2bac40716c62f3c59a8f2f24e627646458bdf1d7a2a2472287610c3e03d42c5863b21322d943ef8912880f2f3c59a840716ca1f8c5a5884518aa322c5ef8a890aea3912422cb35080e2d943f18b4b05aa1f243ef8b6d13062f3c7af894d16d61a2c5b486e90f7e27646458bdf1d7a1d8466644078a7e260c4a18bcf166a2acc5398a2b0c5e101c1ae87e116da21144ff91331d6e28b494a80a90ec21da4432898f129a3fdc765869926aa20dc22b81012159263e16b82d9106e127c7bd4845979e2112203c62f080d260e5e78ca2930332e4722497b81fe2fec70b913692ef0764112496b8a7233ea48bd13318de44da488cb6d0fc22d2c3e482d501e62c0a43cce93181202ca32ec8331ef2105c2ac463b8a7e14e45b1859516c1187648c89ea8ae7174c3d88cd912861fac38385b6879300fc020864d14d502a640282a51011027e317861c811b28b459c406d90421f5a025c2e116d22d840f68537196a41ca022c3531939007e2758566803b0d3c181401b9ea64c1200bc0450cba027c56c897b13b63444735806d011a264c9198981002e02a400e801f0036012c6a886e925390a5e396838b0fd909e62f5821f8e561faa046c0170152007c00e801b04f20232036c0450cba25ec4ec8c8b043e005c054806d100d087e10f801b003a007c1dc8017015209e400d90f1003a007c4e780170152012c3c286f12169054e17882ed02ca09dc6bc409f852e39ac022865d0036007c00e809f02a643c47f389d91916201c0618a48852f1d8410fc01b003e007400b80a90096087a13cc773004d01b63b0808c80774d142aa4017813e007400f801b002e272452480450cba39ac00d801f003a005c4e4815321e20d143e089d917be322c4f089a513b6311c03680b313961f644c98691131a3ea46298763101e15cc7d340179cd6011432e801f003a006c3dd89d917be005c4e8803b12ee09e48be80b3867e0844405403b808a19743dd89d9191621e4022865d0f762764645803b1daa402201dc297003a007c00d801713a2011432e8e6b0f7627645ef8c8b13c226944ed8c9512d6245c01d8803032e3f441e48911067e08444e98e311fba28d43d9869310820c7441b89830166444471085e30c75244600f801d0036311c0368c1e8793011432e8e6b0f7627844d28fd107720a5c493801d003e006c00b89d113b6325448b803b124a083c1e286cf13961ec434989cf106e43c478c80d71f0e48d42ac4297803a007c00d801713a2011432e8e6b0f76276464589e1134a338c4ed8cd912d6245c01d8d8f21e20d1406a827906ba21e462f8805032e0f2410782970d9e08e43d881e9131e21642f58f2a8793244443283c9042228d262fc0450cba1eec4ec8c8b003a007c00d801713a2363c13c887912d600ec623806d0eda1dbc43283c7183f35f44e54279808a19744ed8cd921e20354735834513b2322c47e830f003e007400d896b007625dc88480c3183e317c13c88089b1f011432e87bb13b2322c4f089a5003a007c00d896b0076363c62f88091a021dbc30f88650c72370a6c7ce6b003e007400d896b00760ee44e78fd504220f141e38a3510c921e689c9008802f011432e8e6b0f7627645ef8c8b13c2269400f801d003625ac48b803b10f20cfc1088a35002e1ecc16c82d71c621dbc4c78d8f106e21941e380fb063d363e00f801b003a21e400b80450cba39ac10887bb13c226943d986d30096311c22c92aa802f005c43c4a359a9e1db428086d4802f39ac022865d0f7627844d28e931326007c00d801d01e60efc00b49718f660b441698837156a28d44324879803e006c00e89cb12e2152c022865d1cd61eec4ed88fd061e33644b58917188e01b443c90f1068a458c3d98d7d12ee44248a180c3183e0bac7ce8e4721ca41fc0ac8d8ea2c73ea44bb8d7d87960cca4e9c7b50f6238c440180f292e3011400d801d003e35f44e9853f12e219743dd89d9191627844d292e30fbe264a732c59f1cc935f6022865d0f7627844d289d919164b8c4c9801d003e006c6be93110b26458a971c01d003e)) (q (ReplayFast.packedGroup 6 0xc040f080271ac2206c878936d0e462d144e48d5b176935869a98b2d1ac2033c5d5902917023e8c4ed8c9526ae0d7a814cbc915ee40a43df914986922c4a814d02913b2322c4ed894317562f249a98b2d074a358407587d917860c040f087b50f66188c65d8e7524f245242df87031ab62ed46488f92a2930db49c44027a6a62cb41d2830103c235843f38bc90f6a1ecc5498a4b0b9a1f745ad82d505ba0b6c5a2937b175645243078d350c0203a492f826503fa2e7c57b8b13004e2ed41a484150f7e20dc6ad914b1372188c26a863b0e6d4dee6b080cf10364dea8a4cb8126a62cb46b085cd019e2f248a4835ea70716fc04084a293930e943a98c91037a272420983d1235d4dee1d283010b9a181c6878b81050a07f40fb8413162619dc3358af7018e0d242c58cab17214db616a9388a6b31ec43f5854d0d4d4d5e2e79028a6a70b3c9c4534f881a0aac8d7418793b2061c64580a89f3309dc7cc409f8a7e1a4404f531f8fc2482238fc5d30e3d4c4610888bd11d626844fe82392206249451a8c4ca61b1f845ad422983b208a2983ce2b17f14c161d68302a60702140438770a60314fc34582cd03da422a97fc6f31a194bce3f08bc2a5df1f7490452ed973e47063f19208a37747041e986e318be0ca48dd52e38746102296cc1ab25a53d5e2d18f56982b30545d34f559daa263430f8457233d34367aa8d0ca57b27c44ff8ed324322e046ea8baa936f104c205819d136d4aae5e18b45242a493c3458f9ea53b11c436e43af82f60a2c17e83ae9c37198c70d8e06a50b20845d54fd7877e3f5a939cafb1b2a2e1291acb611b2a2b9a8f6cba923da2dfa914c04b170147b657a8b9d1dd62caa803caf317362e9c8038b28a393012c5b7518f96e62d849a78b66a13712748c7404b8df6012a830c2cf123d2a06196832b150200841134f838cee3e0a7cec60b17ed38fe161928498a71f7483f4a2198a62dda408cb9b0a722df23c8cb090a722c12240c7dd16a9012e40887cd0b4620443e687cf066a1f643ee87db09021674762804b069e0d4c3e487908097204445487cd0b3a1f3c3ec87dd0fb612047ae8ec5066a012c1a88d2120c2247c64f89212422426c5108b2116ea2e1c5c48eeb15d52886690891f1a1249ec48d88dd129a27f44908c9f144215ec8228a6523922b845748ae315be2a7c5778f9d1c7e189c1df8f7d1b4a441c40751c99b6a2c6459e8eeb166d426e5938b7b21362e2a830cec520c2042c510868b16f6426e59f8af12726419a510cb4316b22c4470b8af48097288484d8b1d16062d8c5a582cf009546fe04c80970f11426e085868b000e2d6283fcb01059e2bf264dc8dd1b05033606680908f234d5c5a5410ba1362c9a023c10b008d157e1df8790894f129c5cc44818dea20443e68481237e1bd43a486bb03c21ae421988110fb61f643ee907f0f9e0cd4156835107ea348440085cd0abe167468d8f5d1d8a47248f68c2f19362cac3488b28a3db2d345ba8b37249a36d28e4cae915ea2bcc3488c2e890346fc37a87490d760a1435c88111a1e20043e783f509024c2a8dfc74910221bd43d786b909021f328dec2b705521e9a156d36d055a1aea7aac59d0de611ac7aa851b1af924f627e824b119e24f4044863500d546de04b92fea3331bdc97943fd8f520ff43d2519396221c94586517d88961afa8b1d08915f9454616191ec9f071fec7c18d0e9baf181c6eb4df99bf21b728a2c37b1fba16f2884c941136543c61d290c79036200285ace690035429e9a9848c9c2f03fc19e8e071c2e391200dc01b0b11143e2ce86f91c6e11ac41d850f26091e661d28c230f3246f41814d1b8dea3f6c9b98d1b090211e49b687a50dc60a143bb81fea12301c430a42ad855a0a14163507f8e92351440886f50f9a4b849b682ad058d419640b8d0f261620042988eac8e7326f439c504181ca02423aac75526bd40ee0778302a01b0ee47de83f2a0131cec7f842c9881a104c15582c89fe71be49c14fdd9282240a7eac5a118753e9e2d190ae9eaf1f4c3e886fb10551dde012802125b21b6435d47758eea1ddc00b4f458042379c7a285190f093d4e84887ea922f2bdc5a28b9101fe245a79fc2d51e7e3d5a633c77d18cd3cbe5b18b1d166a419c5734ebd964a2e248208aee9ca30b3497e47cb9dd62cb238fc6231cb1039e0738090892b0b3498644318d721c8c1a78add0f8a43b40fe8d4b1ee60454048859b0b2e161403084310fe6125438f84e11ca212f46a2809b044e0cac1dc87cb00c20d3c75e4ecba2a240b275ecebd17362f045be86230a7239aa75ececb1d7a493495e906516fd3b2e8ea8bc70d22419275ecdd524522db23e5cba716f22e5c5d78ba9245240b23e2c34f21da025c0d392ec896f1f2c2cb8e8b0dd601843e290a71bb24bbc876809103fa1ad42c284311d3612dc4b38e9fa34e104274dd225038112de1e591c907a212dc25491af0fca3ab498f4e818ede0f044034e6b8ba642447704dc3967a2a245a94dbf904646626dcc7df214a1c82349c6931fe50f961f291be8913119422184889b1f11c46c3c5890c8635f62c685870b1135e68b291b69aa31aec35c81fd08a601da666c0eb0c1215a265ccf4321ba1e1428c8588993b14e47cf4c6f851a080262fd3291a25314e3118b78988f3e3c51f4c1fa22217646dc4c098efa) (ReplayFast.packedGroup 6 0x1bc4391822b18860ca489a8533104606ec0d487a50d061ebc3b082c5133a1124117432981ea4f349018eb884574f1c40f835127b24ecc195409581ea022c9e687e70d8a2a4437887231bce02540cd81a70352011c73486dd0dc61d84193822b0652480c6e884490f7e08bc62189ef27c90ca63788533149a208c220840d13a21ebc9e18287232a0eda115c7e701ea4f3454886f106524a9c7328a4d18864f2c1d98433241e11242e6822b045d0ca63f38a912406374422487bf045e310c7ab93e4812b2a444e98f3a81172a44378846b1bce022c088929c81171f9c3918a9101161bc42358e69278a1b1461b85910b1a4f2c30f85990b3a4f4462185e30f7e276c4f1923d192a262c65b865b2612147c06e90a681171bc42358de7012a274c370822306460ca40458e35139e4ef4294882907e21ea29fbc7a71e421e229faccc127994fce5d8872517754fc632a800aa7df0d3c23753eda5664fae7158cf299bf1f9c2e1889d24024f2c54886ef18da4c249e8881f20d24f149e6862520cd227644e8a911cd2207c39191730df614cc9538cdf0a321e929f4c5d904e14f9e38185b6a7cb018461a87e327c7002c2d653e19312340c9efc6c50f7d4f763df8d0327a2278c4c589d9191614865d9872b0e5a2b1c51f8e9500ce36944a593dd118a14829eecac7150e2ecc33181b1220e373289ac82313a644d49ec53db8fc608ba44eca911046227294ec9d3253a03c29ecc9d3002e0b0c3d3538b85ae4e2a9ebc9d30f514f469e88ba4a7ab4f4c5d9873126294f4e39687252625480e2b8862524064f463928ba8a79f1c943988acf275e2eea73ec6391cf94f365c7872517154f2e5bf872516f54f2640f8f88a78f0f441e980168d8b1b1491e93c70b861b149e291930692310c9639274a6134c2459346c5a78e170c58b8afb0692310c1a18b3124ea2dcc40f86c4a78f4f1c58b833d15f54f1e8c9833d278b2bd43928af0a787208c8d2840d081606f41628076a7830b5419f8f8aa77b1bc429487a4a6d30efc53541a187260a9c1a683cb1a560cac0d0837d055e077413f88fa83434da40d0938ea6d3032c0d08022a217164c23985889a9f353c3b6910aa1a31eec66d80d4a16b0cec16691029f631c8c4004e49858a4d843d74d1b8d464342627c81311391f5e3798e491f6101b61a8806c8b5b0bfc5ad447b8b3a41a4235882121690bfe5a5847b05fe1bbc9b48b4d0b5a31b440f8b1b0fae313c677835115ca2ccc24a88e5193e41a46cb8b4e88f711ec9b4859d248a16b45728b4d05fe1bbc5a58c6d163636544ae88e7265e4f04599447ba6d2167492285ad15ca16945a682ff0dde2d2c6368b1b1b2a255c4f8881f00962d7c68d872308f530f62d08c3c99a3168466853bb869e08841958c3f274f069c08a45ad8b5a2d349b4c5a316b60bfc37793690f99459e0ec81fe8b5b152c2d68655274e4b322d6c5ad16a52826410889c8b5b0bfc2d6889c85ff2d6c17f8a0922ce46845a551679666459c5a68ae500c22d440258b5f0bb20bfc9dd86f9169e419c9de8b1a98771bd461d53b9a57234fa8b3d16716b54da640f8b4aa2cf0bfc5a5881f06d128262b78b4a85ff2d6c17f88f11695217e22b85890c3e3b5217fcb4b05fe2ccc1a88b5b103e459a2d6c81d16b50bfe0308b5116aa2d345728a090b5a2d6c17f8b4a8b5b0c2c5ab85390d122abc5378b1b1a424ee406e891d12361edc2ec85db13fe254c46e8b5f092a012c9b48ed301ee16b442f53c199de125217fc35305fd4ee69e08b1aa283254c2ab4a0986162d4c2e7862316962d5c29c8689144e2abc53791411e0631d40548ed310ca012c7788b5f131227c474a93b914124f0669092fca283188c2e7853913fe27f45018ef1128644744c5889111a245048a6813a98d71bd463553bf83ce4ea44ba51619246458271bcc8b1e0537ae2ce8e6920d238dc379846b003619bc6f553bd98da2d2a9ddc62316a645cc3178b4ea773176429c82e1144e2abc3f787eb0e5e46240b2815b0aae254c48c88d10c5e188c5a790bd16a54ede2f693b581b638829d9c221008d4ec63df89db19b217ac90784d50fd54ebe34d843f17dd06d60c481b4a75b18ac0c4865ea29b18ac8a64271992a09c488853ab85a6035c17853a98f621ed481b53a780962d6a9d2ce611aa14e8e2ca90aea73b11149a0539388d616646c35363808e31a608780cc896f42f425b4be7805a2f9a3b2c02518d1053e3dc80c2828f0c2c0a341418d221d92074c60726c502460748090821f050404840f1821e0242064c0c9012102c605880908047008c0a74021804203c20a8c02102a14e3e010814e8227008408941158042045208bc021022d4e3658485d916094dee17b8b64a6db2e1c5758ecb01ba2c829abc0cf22210426410810881cb039439d931ea00f401c5be4a458bb229129a9c6f91f4d1ace5738b03067a2cd20efc1fb03bd03963f08e6101ca4dbc39d8b6e886317645c040e58e861f7c73087450e761c8c9a986b3210e1f3c35b8b6f234a208418180cf01ca10c45e593910fd627ac64589f112ae3b4c5109111173d4d4e1a98b6ea3ef47dc5be500196be2d248008b94a69f4d3c2094917922e2e7a814c5e31b2905260a480909f472b748208302996714dc65987be9ac314dc61949c9802e1df4047402797921ecc9a98b2d074a))) (q (q (ReplayFast.packedGroup 6 0x176472d8989130e255c7758270884314e42ec88051caa27fc4ab891d05ca44421d9c7e702d62274621419f8fce05ac621819f113a4f420cfc7e702d6310c548881f0c4a3a849e6416b8f76067c9e884030116385467583b313b627844ec89e31a0633644d28c8b13160d944aa816b17662b1c3968ed510aa44e44c6862b0542236442088d31266211c2108311862225320b5c19f27a2100c4aa8cd919d60ecc3928731159e05ac0c493af0bd205843f7416b887e2554362862b275e21842f4894502d51b1674a90350cc5067e3918a910116208c29987e70d8a1ef44ec8c8b1cd21b3c30f87b9100a1d8493487a50e660b0c02f822f033e4f2c8b2859f0d0e4b2c0de801700ee145c53e46cf9522208c3dc84030116385439187e723261b143de89db13c2276466c89a519160d946a785330db60b1439987af0ec2017c73788070d9e38c41178d59041e318402a85df10fe211a36dca910a66022c3f386c50f7a27844d28e15080627646458d4f13b632548c993c510461ee439186db279626746308d591cde067c68e4d598f721c8c0cb8635100e3476117876100be1e9266fc72d1daa44e446c898c98c3022c70a840306ca33ac1d993d5279e47c45d9499d95221b6c9e587e702aa01dc06d93b70a6e44449e6822f0b3247e236dd165201d149e1a693c2884b177c784440381164fca1dbc73322c9067e29c85d907661f9c6458919100a202405488d10b6e063c27f93d50d8a1092045d3c50fce022c2e1819f18862a44377923d18da4c2416683b713fe2384362919308064f2c66f81ed1c65100e54887e7033e23c462143b788061f9c04585c3076e1d840cf8c4317ba14863f185ac88071f9c04585c315220edc4e981830ec2067c62186ef076608bc91e8c6d103e4c249e2840313e227fc4028807145a18cc1e293cd27aa330406a93ca88071f9c0cf8c431522207c377808b0b8623042018c3d19824f4473693cc880723844ab87e7033e310c54886ef18da4c2404585c306720b349e58cdf01ba176429c8e330d4a156a1dbc7e7033e310c54883b7103e48f21dbc7e71522067c62186ef0e461e9428f83b70b5a14843f38a91033e310c20193c527a21f9c9ed8a910fce067c62186ef0116170c72d898912ae23047758e6d27ea4f2a1dbc3b727a214863f3819f188611d4548440380924c221dbca910fce067c62186ef22864c24636923c833f48f420193d10fce0edc3b0808b0b864f7c3f389d9033e322c1178bdd0db5100e3f3808b0b86148420183b727be06ec54888230ec2060c1d987230fce276c4ec8c9519b2322c5ee8805100e149c30f83c50f2a1a0c3d785cd058a1fbc8b2899d279608bc888863302ca4f523cac1bb10461e542988a48876f14845488723076e4f4441189838a661e921dbc7e7130608bc32a83b693071f9c04585c327be067e31185d313b2278c6818c8b13163a5421a819e880714840458a910e46274c89a8d1d0a4e318400b8d59279a260c9848529277a46043d4840312ee23ea6accc61002e2a442908d2898c32a444e987230a4244d49e887e718c208bc16187a90a3e4f8472d4d1d8fce022c2e187231522148489a93d118c208bc31190210fce1b12630c7231522148489a83b78fc61f9c04585c30a4e0b541df93d10d861b143e089db13b233646458bdf21c20eda4c1c7e70b860cec9e883b324063c1c68e87bf13b627644f18d0319b2322c5ef88891c6e262c74a80a907923ebc9ea88570a062ecc7a68731209514863788a90884b01542ef8d9902b616ec2dc842509fe1c0c2518a8f20e9067e1d98f03033d0ede6808809076618ac9ea805511a614841db46db8fc6149e5ac85218e4a2d521dbca8f1b010ece397872b17650bfe2ec88ba8457190c3228016833f02a49ea408b9522022c04ac7791305022e04a8a910de2067c2328d1301164fbc115800b0b5a0f5c1d9832c845739a4953408ba78a1f9c54884650de21b74621808b279a1d8404a86c50f7e39a44ed89d9192a322c6e6880727a20ee45268e6508664f2c673923d196e4c220cfca910de2067c11589d3265a005a115ce69278a022c9e687e70d8a2a44378822b26120edc17f8c430a4229347328433279614dc06e85268a43022c3f386c5232636744ed830f0a421c945068b588a434f449e6862527b90bfe54892a705fe450c9e843b795221bc404a808b279a1f9c36283d7065a1f8c36e822f0ec20ca462183b386a248f2194c7bf191a28b2115c22b069a48f2115c7e715224fbc62180950d8a0cb41dc87bf13b2322c40387611e75088e9678d98833f115c04593cd0fce1b148c993c5033e4f441118c430f7e27644f18d0319162224684898b24f6480c6598e950afe15e429092b7007e02fc3d885410e621cbc5148067245e452a111c08b279a4f4454893ef2612088c478923c8447450c2d687e727961f8c29b9029045e254c4448eda833f39a454887230fce14cc1158223188635642d2881d187a005c7e3819f23de1152111c61f08ae025404593cd0fce1b143df89d9191622244048579077214fc199822f0446190400b422b952214cc73487e70de21c8c1158c4306521e94411923c865302543f386c50ec21b6c19983b918c108ae29985a5103a30f41154095812a48f2115cfc71ad619f204ac09508ca11a422b80f501164f343f386c51522) (ReplayFast.packedGroup 6 0x38d400e801b00a627fc4ab88c100ba1df475a8093a78e3ef202ec3531c6a024c36e86df08ae23cc02e87df019e3b147ae93910af2155c5ba405386a61f4c0498e3505761d8436e86df08ae11e423e88f300a601743ef80cf1eba4e443f088090b5a40341df88bb16710aee6a58804803b023c00d809306a600746648e6905761f8c2d6875d0c3e486427389fd17ba447c9dd8fbd245a031c9e383e701de30fc23483011b222fd421585ca8ebb023c40289fd1796139e66c9275253d0aee00d9275011e3d749c88e59179500760308f5d24ea4e449388bca80371be400d8b6f0f9a0aec1a98f2715ba139c762801d1b624e447ae927913fe27f44608cd90eba1f140d090ed212e03d493f857b1ab22e523aecf5d1dbe49e200ecb6f05760d4c79384e71d8a1be456e801b0f9a023c5048ccb003a4e447ae8e4d100a115c23c89ff13fa4ccc4608cd90af21fac5ca44e78df20aec5b7835315ba3c9c00d87cd00c21f8c5048ccb0b5a0074726845708f24ccc5e58b9109ce258c5828ae907e61f1c59b44e7967a2c2c57782d5077e4af419e9280803b1be41a9908f03fa00749b9805309ce1d7215dd1c116de245c41087cd05762e0252cc7cb1755245e00d8b6f0df2245a4d6caf717022e7c5a28a451721245e5cf83d51f5a245c5e547cd96de1f3498f491795ee2e045a28b91148a2cb23e6c6f906a62b743e680e50d761ae40fe844f088a469452c80768f9b1be41a98add19961f34726846508f22fc49b947cd8df20d4c84781fd1b62332c00e937300a611f495c877d1fe9007637c835315ba113c22291a500ee410400e4617988a40b2287c52d07b3113c24942cb935a2dd215dc08f17560aec4ab87ca857727fc6b6880480371f7400d42999d7a2de2130cec51eba08a65898af7168a385c5c8401b803616b437c82990015006e3ed86f90fba1d547f983ad003636cc35d830106a61f243f982290f99006e37c801b088a1ae437c87dd0fe6024c7b987cd0f9208a62ce891680371f7437c87550fb207ec1308ff3075a4104943801d05960a641ec87c9122e39a437c859d0036143c23382290c2e0aec00b8e9118d1123e22b848e9cc313942454dd191e6031a6e6c35307a6374484b8dcc9ba30d4c19790ed11e607642d18db307ce0c526e6c11525cd352e3ef8f5c99ab0b1c03a8db897e31d1473091a514b3410494348b18b4a30ea285ce690a151b6e07e80f917b116ce40a8353074a062e2058413033a062c0e0405386a2014c8f58465278e4674195832d2766005a279c4f31ec10ad62d191d8844b14e44e6408f9ba22bdc0478bcb0fb62e7c1128b451d722e4407f862f0a7e15ec4b487ff16de44a419a8e45271108960478bcb1ba218b45b7408f8db62e0457b808f165a03745e18225168a0b3415a87e3173e14e476591110e023eea15acaf706720b3406e87e70b5a4c6c52c8dcd077e23842d94225811e48245b783510db62e0457b808f165a03743f18d2b173e03d4112859d22222e444a98889226d08966e887d2811f2dbc3b092891ba22fc47438207011e2d1436d8af71b620d4c5d58add1626089419e8097264e0ad474d840906fe0e4c45885ad13e20b541df88ed06312fc657b808f168a3ae45c880ff0db62e045da87e724ea37445f887e3173e44dc779902c97e316b45b78db12555023e6e88d4b0b3a374494487610dba1b6c5c8808f0fce49d46e88d4b1702115c4b185a51755023e6e887e7011e352c7b985a51055023e94487611ba237941a78add1ee61b6c5c08db1175633545f8928707ce32dc023808e97e3033c93f8cb7077246ec5f88b9099ab4a243b084651fe91b6e9448b6f0db60d4c4f746db95ee37445b78cd117562f0c5698a4b15262cb436d898913e227fc42b914d1e02174c5ad87e3173d1b6e6e892891526292c5698af717862dbc6688bab1d722e4490a8b2d0db62d1478489991182335422b857f01ea34ac9044cd597864a243b08ff5176a48cc58946db8ec21b6c19c8cd49e132bdc5698a4b15261d8419a8351168a1b6c66ac0ff11da23043268cd50afd3ae66e8928908f62dba732c4571df538de3178e169c0b168485c4dd18de64a226e6c385142135662d687ef16de0dfc94392209a7b0e2c8058d3c9a3b0e949a783009523038c0068ffc8a17114437c85a30926123c28593b88f2730dc2358491064e1e4c370414780c2168c0a38b350a432a446a5414796d60c2c68e89ff11da1acc5818211028e148268ec7df252933ae9928e050f51319e69a83ab1a6a07f41838d3503fa184464885650d7d1e862e987a098c3081c63347cb973e1f2c57b425384a61c82609c5df10b1138e03b91650cfa138c2b34acd8a7e445a548c6fb16dd26760dd801692671ac4570833d1631227657680dd16ed21fe2cd90b08db727c44ff8f0310ad1b3e2e9853f1cd61c3467d46c59a22336435387eb086641b2318cc130f11170e29f863101fa15ea210c64323a5100e3228acc876714643c442a38fd21552138c6d305461b320cfd23d01171f9c0b58c43011623c4548408b8fce05ac621827106a64f2c0458061045e14e42ec819f1522207c70a86fb1d423dcc9e293cd0b86357c7e44271a6121f9c0b58c4315220ecc9e886fb08061f9c0b58c430116018411793cb033e2a4440f8e1519d61c8c21087610ec61e945478acf0a3e)) (q (ReplayFast.packedGroup 6 0x182452840858b3e3ee2004c00703c6002457c80b903c60e1404281ed176e0c3c167850717060d0c17780cf113102e60f18b15001319541878cd9070a1fbc05c90890cae0b3c6018085005e33641c287ef0252135c14d894d04ea2174467865511fa0c3c177854f21aa03442d7800914ee07cc96a40b9810a33640948275070a1fbc26b802f180623f418782cf2472053c1a282eb05de195c79c80e30a9e02e2068c08519b204a413a83850fde135c0178c03038e304a05cc5af21a9021618782cf070a0bcc0168d83180623f466c81290fde135c0b380850d3a02e4068883f1e72224c43b8339068e2534384837306f2063c05a81d502790ce60f18385061e360c19c8af881c7336409481e311fa0b3c4a680c30e123d92068c30f059e0e141798cd90fde059c0948d8303c623f41358e8506f2063c05a80d10bb24c6409e889111f2038c1df834a81c70c3c1c2870f1b05034618783851b060b84253830f059e0e1417988fd19b204a41358379016a3a143f781671b06078c1df80d101c621cc47b834b81860d2a068c1e3061e0e1419c8d8281730c3c167838505e633643f781670252360c0f18c0311fa153c05c80d10e5a09ac7428379031e16bc09e889110ea038c1a38a8d1789034605c854f02ce135c016883f10ee0fe2042c30f059e0e141798cd90fde059c0168d8303c602142a780b901a20fe6071834706730d0c58a40d199b20e143f7812909ae300c47e82cf10e221dc446883f04d63a141bc83c30b5e04f2042c30f059e0e141798cd90fde059c09484d7005a360c0f18c03129a02141a380d1152e2edc85483f8810b0b3c66c8129033e1bfc187838505e6360c0f182e1010a129c5db41d5a22a038a042ccd9070a1fbc0b3812909ae00b460188fd059e27dc4ba883f10ba224c43b88cf15224b542ec8cd901aa0e143f7812911fa0b3c2a780d7129a04f40c78f6505d602140ea41c799b20e143f785df0252135c60188fd059e071c14d894c83e73364094854b0e5a0e146e587ef09ae1954601830f059e3204618865721aa4d747fb88ad0672002401e8a5f0be207ca19cc4d7180623f41c282cf0672071c4a643398d321cb419c45a1952e293c5ec44a7868a458a19cc8fd1fee1c2419c41c78b5e3efc0e391b886733e841bc429b84ea470c66f4267a6524b620f1c791000e099c41083690536078c1878fa517690a6e00382670f2200a40f18b4506722bda133cb6f03c71e4400381e304ce129c5b44267800e1e440f1881d0b420c3c5818a0d06860cdc6578b3483c7001c3c88c3d0b42300c47e830f070a0b3c1708029102230c417781e1019e41e41338a0d094e2e6414d8a8714ea3afc1df81e31ec9129e2d08c3a85371a4c7fb8bb120122eea0f1c30f0052204417780b502b2078c06781e11902336486188370bba232c3f887230e56416c14d829f063223b44ff880f1fe2168483c91a1094d099e1878385059e20441778c311902300c47e8cd915fe2b7c5318b0f16123afc1df80d10d263d9413381c71f422fa42ee88ab0fe21cbc0f9481185c224cc57f833915bd0216042813c8f230c3c66c83851022231c44a8791221e2eac5d2856f23a22cf23c8c79119b21a7446383850fce4a5a44ac8c710221e4466c83850fce225434e9296912b33641c281290e4601841878b7b0dd61aec0f08d83066a3b0444a48c790221e44504806090231e4466c87e705c20d748c78b6100c20c3c1c282cf16de20747c483351b0a2b9a3c8ccd90fce1e449bd8e468f2333644088a09061e0e14167879116ee2bb42838b0890231f9c9c88e468f231e4418782cf10222d845bd8b7d17021bd42b78b371fae2de46698ae91d8a0ce44e68c3116fe0784804481199b20e1488a479199b20e143f3879114862df45458b9b23ee20443f887250e5e1cc460188fd061e0e141678fa912ea1a343508fa125aa3fec4634791870a0b3c344894d1a3a2ddc3c8830f1a2207b480882f29a3b33647238539061e0e1417092af271a428c6c14c039566352c55b8c0315ae0284051830f15a6207c68e8c31154607b456386f50ade33045558abb153e03fc6de92b298070c3c02c805500f601f402b807918064c4c91c8aa2980735646a58ab708a2300a6acc3451545352e1878d4b01ba2a7a6a5c385059e0bbc68eca9f06862a8a66fc6a11ff12266228859f0ad517c61a183850be2369c1708f11218a22649f887c100fe00fc1a189e31a1206dc0974ccb883641ea622c5df1b311f1e2e68e2e86bf36f432642e585ca0d7a22fcfe713b6336464a83451f0e07b44fb87eb27521f1c86541139b2630dc0d4811283e309cc0f88da5069228a449680f908be42b261fc595092e15ac5368e69012201dc2318e6097eb336406a4bf1900240940758c90922f1a3c3e6c2db12351f1e3da82d1211a15523aec16102ca04c22d9c72b19bd139e145817b00ed10ae0479275176a374c72f42bb894e2bc459f911b1715017600e8b6e80a71cbc8978908803b48ec1a9801b003a1bcc030805317022eac9c88f6f17962a4c5258ad316262ed457b8b9f177a3aa429c86891e82357c4c389a113fa453485d892512aa2fba029c353102a16cc1d28d1d06023a6c04b91ae803b006c1a98e35003a014c0308af71d8a01746e689671ba2339202ecf5d17222d1470388c113fe1f84769405386a6) (ReplayFast.packedGroup 6 0x12169bf8a8687f3017c36183db15263f5403043db8082010c1ed83e192ca269436b87df151d0f6e541834b8c4a00fc021857e80bf1b0c020803f0086017c54b83db150e1a2469889a1134e3444490834b14ee0f8453f848525d62a0c312857e87c3010c02083db150e34c44d38921007e14fc317858087b7017c54b835f8dea2a4a1a5c571224d0c5e53190530686297a02fc6c30f72017c11dca7f0a7e31cc82241278f82382482240a785ae4bea052c055111241640808c8b1ac2202405483132055028e2bc8b868143250c468409d973e012c5d0409397ba447c402407d8c5e0bfa03dc5eb1eed01e602a802b007a2fba02ac055154501660048ca280af1d4c8784055814e2b5c2538ab300f201ec02b807d00aa01640498aa1013a1d8c56780a50142029c56b823b15b61ef44f08ce3047e084455580a3069a2a9c0e385f081472a7c03c807b00ae01f402a805901262a8405280a1014e2b5c11d8adb0f7a2784671823f04222aac10389e31a1213dc0f080a323162abc0e38aa706560cbc07a8127019e0f8204ec0a715ae1ef44ec8c8b100e0ee454f807900f6015c03e805500b2024c55080a50142029c56b87bd13c2338c11f82111556081c4f18d0901460274097423b814e2b5c62c823b154e0fe405080a715ae420c0f080a3060e033c37042eb874a491a11dc0a5014208ec4ed89e113b2278c67188891a12262c11f82eb15861f6c55f8623256d0bae0538ad700f201ec02b807d00aa01640498aa10fb61f7455f8aaf062e2aec54f82eb019e03744b68ab6862f14fc77d86c91f5108ee05390d2846f07b465842358c4649e2053cad31566029c553807900f6015c03e805500b2024c55080a101461bec8d0932f153e1ac455d8aab01fe08441af40a781262acc11a8aab06a6028c05386fb1b6246843ea8ac3153e2aec2d1862500c23b1470d4235a58e2aca101c4430acd024e049823715ad07ce3dd85cf0a723622049c20300ae016403c807b00fa015411a931303e60784049805700fa016403d805500f24c54841854f1179024e1a5833500ae016403c807b00fa015411a931303e6078410193150f9e0c5c5618093117a230c688898b256e451c56d87db0c462afa049c1f303c20294050823b040e0cd411a83db13de2a7c1a1833d154e2aac0498ab28a9f34448a3854e862f20845594237894e07cc0f084f6846b07cc11a8ad30cae2b5c3768f3b0dc61d844e9877b03b225dc3328abb062e08d40f98ad30cae1bb43718f3b0ec2274c3bd81d912ee199455d82070ef22b5c8cc82368a4f4ac40ff42378dce2adc0f082370c5e2afc3f18aaf0f22201c1dc814f1566149c553479193fe340c7058a9e846f0294050880513fe22fc4608d03046e41647f3833501ea2a9c8ef8ab28dcf2b0c3128839256d199605180a7022232b44e78c5b179e2afc5618ab70c3e173c8d546578dda11d402582b51fea2b0c56d8ab70cae343455d423595a611ac55d86ed03e608d456b8475009604345618adb056a2adc32b86df2026076435b8477269207fa32bc5e30a6e1d844264235846a11ac55d8317a3b2167c5618a9f0c4a3ebc1a48d1f0f7d08d655b846b157614dc0f9919908ca115c0f080a5014208d455381fd03f601dc82086570f7e27844ec8ce3111208dc2be820701ea0c5a32bc33506060e8c559431788ca412463489d2846b11ac55d853708ae07cc0f080a501420d147f389e113b2338c6458889046e15f410380f520921d8440383b9062e0ccc55541f380ae01f402c807b00aa01e4101931503e62a9c11a8ad70cae2b6c3738665158d1b9e1a281ed24663494841466595a61ba47ed86bd0e4608d456b81f3154e0d1432b8adb08a22adc3de89db18062abc71785d90dcd195e0f98aa7046a2b5c569834500ae01f402c807b00aa01e44eb931303da13da11ac2350a9f153c56d423583e6080c553805700fa016403d805500f24c5432b8ab30cca2b0c11a8ab711e22b4a332c6650f222b4a332c343153d08d62f182350cc91e4605080a3187a2a7c55b80dd0262221464a8c0322222abc373c7e3157d195e03e807b00f2016402a872327a61bac35d454f80962b4a0f9c1f315ae2b4c025804915b50bae05080a3069204c20f9c05700b201e403d807d00aa07cc98982030cae2b6c17593150a9e0dfc18080cf0f2107ce17580cf0142028c0f986e7211d1e4605080a30dcf0cd437046578cae0bac06780a101461b863dd89e31a1204c454f4657866a0fe418042eb85d62b6c87c8ab285d72a7c1a48203060e0dfc78d872305d6067a2a7cf510f750fe61d28ab285d73f6c56942038fb22b6c17582030a9e2b5c3dd89d91112195c22b846b15763bec1fc4657857e2b4a27bc4f70f79153e0248ad284072b4c101854f208e2b1a2d7c7e104b9153e55387d915b6153c10385af117a300c2f8c7e1155d16be0f680a5014208ea2a7c2eb1471080e17589df0a9e080c10281d900ea0a3456987731b721b8226ec73b09ba048a2a7c9df05d6153c0918ad28a9f0bac35b8ad309bb1dcc3ef872109ba429415f44f798ee420a253c349153d0fe63ef8abe86971bbc56943398222471a175c6f115a50a6e37391c7065d07ce3748ad283ab475469941c78012312209ecfd1041634c4281845c825313dc32f40e3837619ec3ba926881a301dc8b28d048173)))) (q (q (q (ReplayFast.packedGroup 6 0x42a2451c03d00aa441a440c03d00aa220244cc0552311225602a9184910700f402a8d9e90e700f402a8f7a90e300f402a8fb490db00f47df486980aa2432432c055007a41ba430c03d00aa28a242ec03d00aa228a42dc03d00aa2b1242cc0551579215e02a88d8909b00f47bc484b807a40c2420c055007a2b0241fc03d00aa233241cc055007a3faa41bc05521a920ce01e80552095207601e8aa484f700f402a827a902b00f44364107807a015408347d7807a20ca3e7c03d106d1e4601e8be88dcf00f402a8bd68dc300f402a88648dab015401e88608da700f402a88408d9300f402a885a811300f402a80888d63015441f466580aa2172033c05500cd195e02a88588c9b01545f6462d80aa36922f8c0551569160602a803d10ad15d601e80551afd153e02a8c06828f13340a34505867a2c4a266cb670c4a2d8a25bc51b0ca51216378939287c30cbc9d3832a87930ed45b8434ba2ca15d48b44321a2ca167c4224317a2ca408a189c53f1c6d08fe5a2804b169108f652e8b5c846f44840b5d0c924fd057e402815f273e2f745a9415f900a39d49cf8bdd16a102fe43482008177015401e88fd05aa2f7454483bf1c8a43848818505020e022405f80bb119e253475f837b04d242aa097c7b50c4a349c189857a824f0dfc1c987ef16bd02ae01e80a91d2a309a03fd02116b5010e02a8cf10085017e1b9837b02b60632021d0e9231101062098289059100fe2e690f0807b00f40218317152d00f6093803d064229ec11b8a9b14e6010c54b805f151605ac8668a92807b015403f805f1516049c53d8d930c3e0c840218a97046e2a6c01f8a830792276464589e119c6276c66c8d0314e6010401e8a070fd61fb44048e950bce0dfc5319053196202ac53381e121ea491c9b44127807e2a0c1e4834b13b100fe03f805f1516167c8ec8a63079227846718041007a08fc15e803f046e2a6c5398043152e017c545816b15261bc43b98ec6807f297c5318a8707922784671803d008208f40f581e100fe414c533859f0caa29cc02f8a8b1cd200fc53d846b186e364c9318645234a49248b68306807f01541e489e31a12276c6888043152e08dc54d807f0a9600f401f8a07024e04bc09687b10a7e057c717892321a90f6e82a86848793010c86c43658c86442a1a5c88906950d7e073810f030108de03f805f151608dc7c9905f046d0c8603f8a7b00be2a2c37693a2846f010c54b8237062f12145314237950e0c5c5338043152e010401e823714c50c5e0218a97007a00fc52f83170642033c685432194e6010401f91ad14d60c7416a83da862f010c62b8a9680ff01fc531430d88d616642484309858a343a136c9d3236101fe0218a97090a01fa072cd53197501fe0218a970f8229dc4f18d0900fe299c52f803d007e312a03fc05501ca29ac01e804113c2338c11e81e1047e09b44f18d0914ee010c54b807f007e281c539834d05d62a6c52f812d025e036c067830906fe46946cc84c30bc620fc81340e5807a01044f08ce3047a278c68489d917be00fc190864d14ce07845378a73072600f401f83e1060d010e18b8a8300862224186834b14f5010e02f8a8b0de600f401f888314e6010c6d885a519a2298c533806d14ee297c3588c4a808729cc02f8a8b0de6010c53380e51991010e1868a7b15061894539805f15161bcc021835f14ee3d844b487ff06ca44a4316833507910d9602a8a7712a60c3453d8537243618944c289eb00fe281c0218a9b0bc644ac4b1902912f21fbc32f84cd1f310d7e1868a7b1506189402f8a8b0082010c7d988f10b4620543eb8a5f1dea29aa18bc10515250c3602f8a8b01ca41a211dc6f308f5017e02f8a7b0a9e08ec18686891f5a2a1a186c3651352212c1af83170a9e299c1b289a90476017c53d8a63096e29ac2ce830c896f153c52f87ff1096010401e803f067a0c7411e82d503c217c21afc9a90ffe212c02f8a7b0a9e08ec3618041007a00fc1af8a6714c612dc11e81e10b0229ac18e82d50be316b47928a728b030d3c6638dd8896f08ec02f8a7b0a9e297c5318335067a1f3c3e88a7314d61bd425b435f934e34241af8a77007a00fc52f8dc914c50d7e2a7823b00be29ec1af8cc08a9f2a5c52f8a63069208ec020803d00861f044f08ce3134a08fc36b8d310daa0af45498a8f150e1d8439d84cb8dee1e9a242c34914bd08ee0728a970082010c24280e5152e2a4c11d8a67008200f4531854f099607840fe85810be2111422780771f460cd465845f181ca2a5c0218123133e2a3a2c0c23b14ce29cc27bd1992349132e539823b14ce13dc265454f8dee2a4a265c23b14ce29cc35e844f24920c045358335099513de8d2874b1e29132e0728a97008200fc3de89e113b226945ef917706c9129e2ca8cc287c3033c0968a5e8477039454b823b068a298a11dca730082010c549881915360f844ed89e10012269411d8a6e87c3039486c43db8fba29ba11dc6d70fc22a3a072ca73103e2a4a02fc3db14fe14fc02f86c3008200fc503804304762a5c1f08a9b0c5e16044b0896519b2250c4d28d310da61b5454386910ec22a3c0728a9307f22a0c40e898287f301542e98ee10fde16dc2dc82770996056c79c43e184762a5c0258a92847708ec1edc3db0ae2010402183f914ee0f8489343f987f22a5c020804317b6) (ReplayFast.packedGroup 6 0x1f9c06b812f234208ea097c42b0a96316409783f900ba4c7a097cc5908561bcc0f1854b0bc630d400585ad0fc61ee47628621057e067c552936d13e227ac4ab88c11916496c8f68805025e1b3a310c4571892258c9b6442b81ae1bcc0f1854b0bc6006c5458c352342316400585ad0fc63b148a988050ec21b7436f84792025035e37981e30a96178c06b801b186a10ac62c8b6326ce14dc6f987e322a625843dc88051dca3b6a215c6f31f5a11ac41d8e4d0dc61e2c3bb40d7a5fe1bcc0f18c5916de1b0c2a585e3186a2d8c5b493670a6e1f8c3dc8a291db6188422b8c41057e067c5528e6b163a3b2c4f880d7184a27721fcc1e30bc6152c3f3842a87ab14e42f18ae71ca22cd215ad0d713f90a6634e81e30a96178c14c82b50f7214e43118ae7246a28ac59a80dd12a6255c1668ecb191624644f892fd100a1c041fc429985c2078c2f18c591e5d078e5d581e323422d9a0f1c1e30a96018447a8f4918b21bec5b3881f18da0f5414c41e396ce152c0f187b91e9231645c486fb18da30348888953111231ca0f1c54b1e9231645c487e3186a16b459281e312c22d9c639c6fb15de381c9978b3c85330a6459e4c69871220e2562c7dd021908a63178228939f0b741b587d7101e18d437342459836246c389871505b6127c24c824514fd20ae3eb883f101d204e2d2810d0ffa358c8e447fd80961ff43ee92db0b591ff60258c4f0b4a204c3e88335239201143ec8bbd17862c4c5a28b2d1d26084416687fc821b2dcc5e58ac5105630d459886fb170a04345dc8a53103e2bec8348b95248211d45d79219162e273c9978b48939f385c4e7482b979604145e586fb105648dc598482b958a2e144158b9500c22ebc66293910f7214e40868bb917821a241708b1722f6359c21b8b8514a62bec93980dd25fa254c45d8c2b1112116c50c897090572c5c63482e1158a01845d78cc5170a1ee429c8bc124ae20ac7ef90ee905704345dc8c6903da2f045628061175e33149c88b850f7214e4529882b12a625646458c2b12322ff44aa88090b7231e40c7843712e131a62ce8bcb166236dc5b9482b958a49ca11dc23b105641a2514c961118232544ff8dfd0aae10dc5144adb93fa250c4ff89570bb6155c0ac85b8958b2f2c4788b72918b231456248b191561aaa3bec3d123ae4f1c3be90dc8e974fac72246698fc22d7a086c10d0b3a2a2c5b942b58df23434334410d98d222c43a58c69021a2cc415a9241170a2b6c5a48b9524322bec8008e9d20cd31a600d82b5856a1d2a56dc74b16e60d442b789ef00351d2e3a58adb16e51d2e5a48b950df22bec5b9810924322a2c2d18061170a1d2c8338b311a8a2f2a545c6f90212341c545474b8b9a323c9c842af855e4d422e4c74b0b91317e03b91a502fa0c0a62cd21518b24f947ae4c59899a23c490a4c4d91921b9a625c0d701be29fa0afc7bb191a057a236c46d1d9930c66c9846b0c92317a294c34503da329a234c4690a521242613c82316c922a63dc87bb17411ee63dc8b9716ca20844548b9e94cf07b4166833705da3a64187873114cd1ee65cf809d16ee23c45b2409d8f7202745cf8c31170e19547ae854b2722309c59d8c4b1646419c5764c4ba29e2d92624c7e1033d30c65b291a1173d309e5cf86fb265e2d92610d159100d304e3f08b9c980f05f49824c038dc220f410b4bf98dd213725f7c33d17f12fb612e87210db2448a5f5ce130ad92fa65fb90c68b0f42646c98c370de21de42c34be79fc2375a5f1d26f0abd2f6e123824514d52f660cd832c97af187c2e58f5c95b715bc5e54ad780ce24aa569c0f121d91f1604887c5212d2b3e30f919f24292ade55b84a2958f24d43164ac58daa40f2561c0910ad12b065cc8beb167d2afe12488ac957b183c3a7844d1c752aee61188011a6a0b144db4ab7926e1b9a55ad39b24912ace034856c955f03ac93b8076875f0ebc35f4aad9a52274c6f280168d6f13ac35b924883d307a41c58a1c955705a441b4aa78e4e054a552c19f0fd52036197832d040e2032551c23d12352a7e3f588d315371cb4395862c952f06145354a938b7e16ec43685d50cad2a460ba835705912a3e7b18b1525362d1a546c183027502ae4c480aa9517142c00d4a878f9e1b8253dc04b0fce2ef43448a7a95073bb45be480d877220322d0c21101fe0cf4053831d078e0f143d982d705b21682504c96f13e227fc2dc85b71512282253fc7910c5929ee5da804b177129de36a862c8b4321647f140a781fe0cf418f403d807a029a052c03d0149015602a85a094eb015479c445f807a015422f41f1807a01540f84a73807a01549f446db807a015436d45b380aa16ca537c03d00aa3a8a535c055007a426a533c03d2621211e01e8055108d298e02a803d275d24f601e80551279197601e865c931f015401e898e9397015401e89ca94bf015401e90c294bb00f402a8be6945300f402a8ee692e3015401e8970941b00f402a908c941301549d04a0780aa00f49ba415380aa054a32cc03d00aa19624e7c055155913d602a84f4934f00f4610499f807a3e424c2c0552009260e02a92c2924300f4778490d807a465a47cc055007a371a47bc05521e9236601e8c4c919b00f46f7486b80aa00f443548c780aa00f45f148c380aa00f46c048bf80aa00f48f948ad807a01547d048ab807a)) (q (ReplayFast.packedGroup 6 0x298439d8749037e0c9c3b280cd0fca04641e7839c83731bb469f81790e761d643a48451037e2a140dc901501d629842b687e502e60c9c1ce832307ae274c8244327a64a097a0dcc6ed1a7e05e43ac90af0b46114435e81fb044235d41ad90492302005c9e381b90f161e3c6058ab3081d05e637690af1cd2168c22881bf0d7a34fc28481790ea61d0c6488d350ada03ac07384e702ea0c9c5428f4506b61fcc993871d87a2103a193c6ed215e168c69f8179192211440df8d350ada03ac54787530d7a07841938b1d0fba34843c2432781d6139c3f98a9082f31bb48578e690a12168c8f28451037e1af469f8beb03f632bc9d2871d104a03ac2b6806902f205cc18180cd0dbe0c9c8ee91a7081e0d62284d1e508a21bb469f93852682142495c4caf8dda114435e81fb037e34fc8bc92e90ada39fc9a0809097d71bb422881bf0d7a34fc8b39015195e45e49748bea995f1bb469f871d0dbd30ee5ae8b1b16be2d645a78ae516a6289c61d4785819e3acc1788c1124390f2679486ed25a6067480f82b913d2114435e8d3f23ca1c743c284d90eb21e2c3c78caf0ada139c20983c8995f05fc4db83c8950b1bb45428451037e1bb435e8d3f0442459c7348daf01d6024426d8076995b0ee41e983d1100e1d848c84ca79bf21b7437181fb0eee0f7427586bc993f1dcc3d44c8193c6262c6068435108d02ae6818c0d015509164a682dd0489300e3448d3104e2300a4c4c5dd190108fe11f8b4511e22cd211fcb37013a08fa40ac98913e227fc74a865b0fd61fbc40a84d11131323e37f869104664d545df42998e92275c37481fd20c9000600780010531323626a8a74990325bc4f8913098ef31dc2ee85d9145e193263bca3716ee17ac32641cb8bda17ac1878c950ab20bc41778d1b03960e2c886865698e700dc1be4c6d868e0374719937705ea0b443c8838b0c5911fe67087750f4a1ccc23f8077095a147226ec59918d9090626e877319d500ae015802f048131b623586f11bce363c078858c98d72bb45a8834125660efc16a8c2da1b629ba55ec2c5149103a6299859f102e181c34380e90fb244ec2b481bd185a01dc79a8abc98831bdc228859f0a6639a42494c3b9b3a0d1c4ed89e31e363c1c66c8f0d13160e2c3b58769043e2332612c4990bae16da606c9e31316276464593ac980b0d34298852b278e4f0a560c5331f722ae66978d0e951727645ef8c8b13b6202c10480ba843f179c10f49ad934227f47aa4963813a2d8249ccc3b170124ce06391de92430efc88b48e59656037457a48118f9e24e230bc61722651a7e8998b908ca30bc446e88e51236327c34f855a89ff24cc4088afc813b02742d284ff1876152c00d44ff813a041427f85ad1572152c02e8b2c89ff02742a587e309fe041402e8921165a19442a589ac92a307b424a4921813a23d60828b6e89ff02748b992ff013a13fc43f8b6e89ff152c04e84ff165a1f8c3dc8539168a1f2e1668bbd15ee2ed458981ed0d1232d424a44ffa2e6017221ec031005a156a213cac117150aee0248b6e813b0aec06b92c70139078e3f08f94813b0aec0f1854b084e4f9404e44279456078c2f185390c4610f41ae87cb19162464404880501523c042db85b909fe04e41b686e712361c3421388830d2a1f5a3e5c0d703c6178c4a989eb0fde4b5c1bf87ca887b078c311853901ae0c2c2f1842b12a627ac3f7837f087a2c743e5c34f180910f60f185e30a96254c29c92348857322c48c8809100a02a42db85b9031e13fc42343d588922e4215dc54b00ba078c15d89f112ae47043e542bb83c6178c2a5801b154a1f8492c429980ce24ac21e415793be0df2097c08f1cae2a9206bc1e30a96035c03087b90c460a641ea812f02ae3aac5b192f116d5055e09783d503c6035c2a580610f72188c29c85e30b5a0aec4f889eb13ea322c48c898b100a20240548b690b6e16e45b584ff031e1a24373891d19f2030409d806302ae231433042bb87aa078c2f1823a825f0f542a580d700c20a640f1812f0df61ee42f18c6d001616b4215823b0c4602a42a5853913e227d44ab88c11316401c92d8c5d057610d43448f0312421b82215c6230a72178c4ff89fd15b6255c4608cd918ba155c15d87eb222a245447a43d58532078c06b812f0df6152c03087b90c4614e43f386130bc60f545458c6d103e002c635842b13fe27f456d895719b247a462e85570fd6445426a88f59132188606e8a728857188c29c85e3100a1d8473b82c508020fd48cc807708561c8c7708ecb13d6033c48c8e41030110ae91587a487ab0a640f180d70a9601843dc862307aa152c6c643d588563cc214cc3d50b3a2a2c59a859d07aa2a2c0f180d70532152c03087b90c4618842d68f310f922dac16a89ff15ce2c0c4768bee8c43188c2f1835d085627f466c87eb222a27fc4ab853915b6155462e84d5113110ae3f0929487ab078c06b812f07aa46845b443d583c6035c2ce812f07aa341c5b543d583c6035c2ce812f0a9601843dc86230a72178c34483d505c236dc2158a2b15ce2c0c5048ea912ae01ec2ab892101b6195a215c1e301ae04bc2ce8db716690f5634481e301ae04bc2a580610f7246841ea8b1c87f3336411dc7e1154904be2a580610f72006c02e8b2d168a0b3429c85e315ee204406e92fd12a23b2c3508bb481af) (ReplayFast.packedGroup 6 0x9745c38ec5143235844c886f7036e047427c8433091a048c1f68b9c823b033c08e90f3213e469422b844f267d06de1e486d5112e06dc09880cf09ee43ca1e4c76f19fa201a12ec13f04ba2cea193c0b717360cc409f8b3b04f62bb458487b9174208bc3de89d9111227844d289db19b232546888ef7124a09740f8cb77045e1ee45d08a37170e3b1450c8177932205ca05bc331027e2cec13d8b7715da2c243dc8ba1045e1ef44ec88891916278467189db19b2325468882e1146e1b0c1938b9904ba2e1c7628a191ac226449d880b714d2451c0b988c3114e211a05bc22f0f722e8451b80b703ca05dc0f8868d18010c9e09f8b3b0f722e8411787bd13b2322c5cf834d195a46649e1425b87a64f0a09fc22f0f722e8445a8b9f10461ee45d08331027e1d845ee8b511612201430f822f0f7a276c4f08cd9134a0c9c12d8e2f03761e546ff432796121ee45d08331045e1ef44f089a513b632545cf813f0ec2201430f8bdd10460b84299825b03761a0c34285cd0b32167c3f78b8716ee4ec4021425b8eea274c22341959d262e6a09fc195173e096c29987b917420cc411787bd13b22e7c32a89db19b20f24193835d15da27844d288230f5a49a43918e2f0fda04fc5cc86e90e762c24223cb9b1d262e7209fc1691a220b8451b844703c209cc47b838f1246241c3d887b30d1e1a344468791027e03dc28980c4888f30a43788b9a87930dfc8d287ed0a621c8c934439d8e5e193212dcb9f16120b0c16287b9174208bc3de89e1134a208c299825b0456166484c8685173606f40dd8e9300ee005c5ce84ad08ce147212dc7b9174208bc3de89d9173e1954193835d15da14cc584888917be27844d289db1a22208c51b8b8704b61e9437886f717362e6452d85a084b71ee45d08aed170e2e7c58482c5066208bc1708a370e4638bc78d85cd02d2096c03b8ce10eb2130c5ce8b9911ee07ac8a3425b8a6606f46df80850c3e3b1470341958f722e845cf83c71012065440387611d6e2e1c0c1822f0f7a27645ef8e45063e2d4410383c9073a005c1e6825b19490f264038761173a44e484c8b9a873b0f1c4048aed032a08bc18f839d17360844584439d9d6e03ec5c38c61063d0cc65d1833105d62cec3ec8b9d0f722e841ce8b9e86632e8c198881b074a111c40090b71a1e0a140fb8b9f07922cec1a68c05018e34bc3d7832f0db243b2223cb9f051a0cc43fb881b0792308c6378d91167606f41a68c0522a20f841158dbe87931f645ce87b917420e763ee8aed16a20d045848879173631545ef92b3090a2e1a198c7d9173a0cc40fe8d0f21e21d245cf43318fba2d443dc8ba105d62cec58488791736275c5cf405780ee343c02b43059b2630dc811864522d90976182825d173d0c162cc83d1278e08ac7e1425d980a0e745cd834d0f722e84576832b196e0c149e1820702222d4403a825d07922e7419889d91c162c22198c5710caa322c615833122723b5436b83c30a0221aa1e4c0730eea1cfc3369269095a0aa400b439d869a166426e846b15521634115877d23390cc67408b9f09ba2e6a193cb5117be322c3dc8ba118d60b5487043238f722e8411787bf1a061f9c51b8b9727222052182c7e1034109ee3dc8ba1045e09ec3df89db19b20d341918301060a49241bf844d0fda1fbc39185cd092e0c9c04886bf0e46067c2588e3b173d0c9e5c387b917422e5c11787bf13b633641a688fb16a2234c92484c313b20f840e18723045e1ee45d08a37040e08845cd86bf17321cc475786890c5a195c22c89a723c61f3a191c7b9174208bc3df89db19b20c8c879837f234a1fbc226888a86471ee45d0822f04f62e5c3df89d919160d3419181d906560ee49e38d2710122e1c30f91d286470bf413d834d1e9e02442218323156a07f48cc8c3f064e4f1c15191af234e025c84b8330864f118467643238886078413d87b9174208bc5cc820113ca0a145ce82a308c23b32151c34d278e102474d819b23bd09ee1a68f4f04f643cc1808e690546497c55a8077012231bc142859f08862e7c6029269244e30649e142a38b3e1814682427b874246948b2859f1a09093e2238ac2845f1ee45d08b0906922bb20fac37f0bc633720f4c6891a9e298a0e5c345161107263f08b50837f059447b40b78f722e845cf8f1b04ea28dc31689350e461efc4ed8c950fce14dc0e581bf0d3a1c943508559045e3fbc0e480b70f2207a45cd87730de214cc61387a483d3276444489e1134a31c422c84a51141072e13a8665115e29d40fa81c90d32461a0dfc7b9174228dc78d82750d4a199453a88af03ea072434c8fee83731a543e74179973628dc3dc8ba1161227646458bdf059a438485a89db19b203544f089a5001232542a581e904223a4c51a86e7119231dc1278f870b8209ea0bbc6a5054503862ac92a101c105ce3df89d918664ec453b412d859a1efc4ec8bdf191643844ed830f19b2253469e80d5063a0c6c0968aeb276242b442b8422825b1efc4f18d0913b60c3c16680dd092a388409682310395045e193837c80d31bb485785a323ca4e8c22886bd03c234fc39181790e921d6439d81b900d207ec0ed81d9022e0d5c8c081730fc60f24995864b02860df40bb81ac82e7002c96e8c3a80d306e40bc86ed274642bc2d18451202a34fc3ac80eb0ada01a4181835902e6))) (q (q (ReplayFast.packedGroup 6 0x5c41f887b51d8a0c74034821117350fc605b88a913b222240768b97170e2bb47ac8e068343189c469815f0cb1065639682731e35062e2f3872b1c5d057e39683871e35049e4518bdc81db062c3dc8ba115da0d0437f80b7024e1ef44ed8d1119b203b45d183f1154a10cc2e68497272103b60c5830b16121ee45d08aed06821ef44ec8bdf13c226945cf80ed016e1f745a88e9302be202c5cd8761040e30e2093cb0903161ee45d08aed068203b43e189e113b226946458bdf024e2e8c3ee8b5115920652093c7b91742062c57683410f8627844d28b9f161203b43f381950f722e841858aed06821f0c4ec8bdf1916276c66c86f7016e4d540348ca70ec21de43718ac925c246649c8878102be0abc093825d06f903b622b818b0f722e842358b9b0d2203b4584418b8dfe2cec0d087e5173e2cec14d8b09040e206457682eb03c20e941a680b70f722e84454834913c2338c11c82bd03150a6e59d834d213a4f1c1dc832f1152276464588070ec20a6c5ce9139173611cc8eb429b967642741dc834d23162d449e391cf065e0a6c5cd87d9174612545cc834d04f63a2c078844508d90a6e239829a892b1ee45d080b7172e28dc11780e90f7a18ac31489db13c2276466c89a51916234c66c88a714c507260e482d5077e08bc3dc8ba1016e2e5c81087bf0c56276422fcc8b17be111e87088c287e32e645ce819f15290ae60c9819720b1080e06c8fda8397080c56140b7816e2d9208ec5330dee1eb2074c7b9116e2e8205bcb9f023a1ee45d080b71646195451b882301d21c8c3c681ab174608bc0e585cd05721a0c6df81bb19c21d644e987bd173a2e6470a8f1b1ab62e6c4ed869b17a64ce455582e30a9a3fba15cc61f023a08bc3b087b91cde2e820d5c78d0f1e208c3a78c2317ee18340de840f0d060ae40d5851b002d072e11780e90e461ee47178ba081d30fc42e680e9174614cc41180b71646072c4ed8c9519b20c3c0048b51088e459416287eb0f5e1bdc624444796ee1ee45d08b09068a14cc5768e69113a3cac2ae87b51d8a10cc7198599092607b437b8b9883971ee45d080b703962c8a1f8c7b9174202dc5918b09068a1f041f88b9b0a66208c0748ba31612047422f8447010a403c0dd84b6888f2bb405b8b23113a111a22fc7b9174202dc5918b09068a14cc411811d0ec2166433a867c888f1ee45d08b7713c634244ec888913c226944ed830f016e2c8c1a2811d0ec228dc5c38ec520a232ac51885eb0bda03e452f8c6c87e31ee45d080b716462c241a28533104604743b089d3037619d434140e98f722e8405b8b2316120d1441183f110020dfc1cc8aed01d22d445bb82cf18a2141a1f8c7b9174202dc5918b09068a14cc41185cd0c0e343c5bb82c50f5e1bdc5cc87c1016e2c8c0f687b917420d144ed93a91e562bb20e5c1cb0f810fb672290db01ee153a1e6c2cd21c106de0cb82a110d5047605b8b23036e2e8c08e83e91739047608e88a883e314cc37b87a4823b07c408e8b9b161206dc5d180b71646276c4f089d900120c9e4d28c8b02af47c43488d4f1d2644e476a8197108d047608e8b9f064e0f3458481b71746208c05b8b230f722e8437491350f4a1e9c29882c500ee071c5a8814302ae3f6a0f8c7b9174206dc5d1811d173e208c19383cd0eb206f4207879d05861c8c11780b716461ef471789db13b2173464a8cd91916222434182970c3e08ac0548ed5173601a40f88aec879b0f345cc43e99152276c00481c8879b06dc5d180b716462c2445489db1a2200249198c1316a10c9e0db8ba3173e02dc59183270a6246541e4cb510012276c454432786fe0c9c39181b7174608bc3dc8f1b17410c9e1bf8b9f036e2e8c11788230f722e8405b8b230caa28dc3d28b090f7a36640e389db16a2336418791950fda130c37b8b9903da27dc7878de11e1a452c2a98836836f2e7c411811d06620f245cc904f0e921f747748b510dd206dc5fb85310f560fd4161822b17362c243dc8ba110f22a0459d41b78e92208c19381b6879304745cf833110460f241e683270ce21e7420743cd87922e7c411811d0f722e8405b8b2315722004391873d18462e740de868b081a0cd485f8b0887931ee45d080b716460dfc1cc8b5114e22c22198c82306622fdc30585310e9e1a0c1fd87aa8663208c155832718461e7477743278a62208c7748be90f46324a155c823157220046df8c2282f337dc425413f8e2a1c5c34b84c909fa2b1c250411d8f722e8405b8b23039602dc59187b9174205e45d1813f173e14ac12e811c827f2e7c3dc8ba102f22e8c09f83b9016e2c8c32a92690e461ef44ed89d919b2322c5ef9365100e0f2c59d82cd220636ac7828a6514dd05e609f83b905562e7c9348ab9184636fc30f817916110aae2998b9e84bb0f345ff413f827e2e7c15580b716461ee45d0852b0f461e7458480171dd20f3c5d181c716a104fe09f8b9e836f2ae4494413f827e187c58483b902f302dc59187b9098a2e8209fcb09058a0fbc1f483f10f722e8405b8b23146e1a143418f830b9a45945d18b771fce276c66c80090fd603545a8872308be0f2c3d28b9916761ba40bc411d80b22d4205bc7b917420cc4117813f16761ef44f18d0913b2222464589e1134a338c4ed8cd9192a2e7c6028655161209ec5bb8aed1cd202dc5cd83271732) (ReplayFast.packedGroup 6 0x2d8c01487e1047e2c0c10887e3014618bc4dd4147828e035c04587e1005208fc91d8b2116562ca457e82111d1a109e31784e6828f0c94025810d013a051c8a788f1163d051e06b808b163a051c19280a30096043404e8b6116ce022c5b587e116da1bec2d187630e3e42bc0cf43258052022c06b8c590fc20c9213fc1db04fd0d56626824a81af035c2138b69084e13243f080d706aa012c086819f0116385426f84b716d9137e213808b16d5109e1aa881f084d13263f080d706aa012c086819f013a022c0148e15047e1f8c98b8b77145e2dfc5be8b0516f61c7c7188b6116f2268485e8a07163d109e7508355958a035c5da87e10116035c70a8355033e1b144d0808f005208fc70a933d1779035e9a987e301161f8401484270992012c06b44c989924d4c5c04427a6a6204c2cd809d1271035e08680d71442270a1aac7dd07d105364b1810c8117022c3f0814d033e2b12045c08b029b01a40a6408b89ce1f8404585010096043428987eb13e226642848355009604345d48b25161648cc5d2435581161404025810d0a261fac4fa898b13d6322c4f888c1133216a4377814d0d8600a411f86230e3e3c0c0548355103e330421384fd086a1b4c4e387712466137a1aac029047e022c280804b021a1c7c31186ef029a1f841aa8b1d16da333c16686cf16c5144e2848501009604342e9814d16ce168c727450189ce1f8428044ad895a028a284c14d00d21f8c05187e1029a30f4280c08b005208fc97f84ad97222c4c5e18b2d26022ed215dca2d1721022e0a6808b1c0a12b2045c7dd021a05343f082bb26de0d4c9e4808f0fc6028c045871f1755022e391808b0dd6354215dc7dd0576043227ecadf1cda2c1a27cce631711139e3f180a289bf2c847368ae0829b0534264c09d158905365b0814d08f741a4379881f08f505363f08b7f0fc6028c014823f1d8a2dd42648b1f059a2e040258475021a2de47b48ae9029a381c165857312c1132661a805c898b2d842e78b66803f13b400f42cb8a7e4b7c2bd412f89da137c39040298fc62b14165802906a227a4097442b83360702097c029059623c42624029899200a409780a305960d743f0842b09ce188c051819f236a27f4402921f16da028c2e98e4313d6322c76a8b6a89cf38540cf8ba5175212dc5d3442b814613340cf830b09ce27ac645880508563052264c0290596142c16586f51f4d04be1658069025d0f5607a83d4825f00a405184c906a24f2409744c9814600a462484e713d61314185835d099213345b3842b8ba62d8c29f842a89cf3b845b344c98dde0b2c734859719821e4c66744c58052028c097c7e11756174c311812e896f1b144d64029859600a447a44ad987a2dba165c7e10fba0434165809d16fe1f8c5b0887f06a2462c510820717024f249214495813a1252165c35d0fc61f74086809d059612560828b808597043404e82cb1d8a028c9c88b81013a0c2c2158b6113d615bc55243f194b22e021f4c10d013a2e021e4c5ad16b90c8e24f849914fd0c7613a8984845f0cbc47990ec820f193489e40bb8b2a15a2006cd0105aa02ec006810683eb1ec435184f881c3195c506887501c1071648b8437121903a69a2843a816f0b4c3e740a396ca07d45d1831d173a028c59187b9016e2e8411781c5173603a43df89db13b22f7c6458d11173e0c8c05483cd1eba2cec584923317320e3e3748aad02222f3a191c0b7172e1ee40fa8ba3174208bc3df89db19b2028c591831d1e1628dc5ce821f052e019c4a5864d13c6262c4ec8c8b0646021c31590de86470a6c31486e6863b028c59181f507d22e8a154c62b2606201213dc1ed14d103a605b80a3164609ec05b81f501d2060c30f8ba301462c8c5cb8a370fc22e74454829b93b6276466c8c8b0b022012074c61f016e193c278829b173207143dc80b703ea2e8c1178ba101462c8c5cb8a37115203a473789db054a344466c89f7122a3c2c33289c5161248cc3b8429b816e193c28d82a9038a2e6c239829a855302dc325429ba6aa2e7a13dc00716a107160e28ba303eb1f745a880a3016e002a0e2c0a3164607141e441c98542211a0e2c8a913c226944ec8c8b06ba1f845ce8157161106860548c8082e303dc4404161878a4552076c277120e25141c7806302c204a2051c0a3173a1f845a8817117361ee45d0822f01da1efc4ec8bdf167602cc584417181462e7436180ed03922cea076cb9f01da05c45d180a3173a0b8405b827b064643347ae40ed82e22e8c17080b701da05c45d180b7172e0c2c14d834d0f722e8413d8dd924da2ddc04d82a903ea0a8a0b8c0a31f1903b67ae849481471ee45d080b701da2e1c37f82e1172e28dc0518b990f76276c4ec8d1119b22f7c44483f1174608bc5528dcb228e06540c585e906fe078447b924702e22cec16a9113063a07140d043f18f722e840518b99016e03b43dd89e313162764645868b170e2e5c1d283f105d607845cf8d5b10321c8c4008f5d0b9a349c32f83b9035e33d21f8cb3b0f722e8405b80ed0f7627646458b87172e1f746798b5081470fc459d80b701da0b845cb8f5901462e8c24ac27b0645028e07680b7172e3d645c388a913b2322c4449003100a2e7c5cd87610dd24e6436e8ec508ae028a0d0c8d302be18b416a89a703410fc611788a913b22f7c18580ed1612)) (q (ReplayFast.packedGroup 6 0xc8c04e424593b609144ec46b38f7617645ea410182021f5a351c6990d2e32544a18df11bfa16b446880b50b39132609781d90a7e18bc1d485cf1bfa13cc617895308ae322c87384c882df0b3c0b7408b8f62022a34ac2d50d2919c63178670813b1ed404e42418dd209020c3c625030d194e3d98d1a8b5316a432946198b521862350c5a90fc9193e2d4864e8c3716a430d46158b5218520a8c5a902a1192e2d4938e804716a401146138b52184a25ec5a9097912e62d484b8898316a426045c58b52192a051c5c5014505260a480a2896b12d405145ff8bfe028a0a2c1450145180630080a2895f12bc05146498c92028a320c641014518fe31f80a28c7b18f405145fd8bfa028a2fdc5fb014517e62fc80a28bef17dc05146478c8e028a255c4ab014512ce25980a288e300942388df881171ecc04546958f6a263a338c53f145100ae0158982827b004409e43cd8f2e1e6219dc33b0799090639d82408cdb245447c46279aaa0112301c53915b517461c38c688b9730c480d45c1a66e0772068c59f01a116b629c8c248b4f00b462545a580061b6a2d1c02f14bd16860188a0c8b3b00c44cf459b8f760772234c6f108d1165e1a691de8ae71de49de456f8dda4e122a9c59f24c5153e87183a68a9b183c20e45218e8e4d7a28eccf7074d144e6f683c887cb32141d343b5876a0d5a0cec19d07c9142e8b183e68a13172c05145058fc22c6a280d2891cdd13f63d487a5058608fa26fc32b069a002a002c005140913260028c8e892b0014906447f800a2a8a23dc00523f508f6002823c80ab001402a4233800a08ca013c005004d11d6002891288df00146214449800a415a215c0052319030e00280c287e300146b24359800a0d621adc00506b50fa6002882687cf001458a43a9800a2eb21d3c005149d0d5e0028b7086a700144164351800a169a1a7c00517890c960028356862b00145a34261800a209211fc005105107760028bcc83b300145c94191800a3cb2097c005170504560028b2e821b001457c4109800a2efa082c005176d036e00286fc817b1f841e4409d8b6e16f40c88dfa811f3dc429f80bd2182247c4a085b881171a34347865880db00145a38b93269a2d72030c52b0cfa36fc23f405d99b22a92025ce150f7a276c431871516222ecc5588b2a809314b42464045800a2f22020c2d3064500a62aa855701b6283200ec3a50037319c5f84015936e2002002c015000a00a42d6801d0df2042400d8d450015007600a804b003a00a42d6804100da002a020c0450092007409780611d8a001437d83e90fce204c7ae805d00820e9c1d491a701160ee404e87d91c2a023c6ed409d80523d9c2d6408b800a0d44196842b1ca501063f38813000a0d4404587d9100201043ad81c107a62f62045c9b7234e01d4848405d80c200141a8832f01ea4de40308961192a0fc200ec005258e0072024c00506a20124237805c80931bcc024806d800a1694036404b802a011411f808b0096043404e810508ea2e02082c015013a2dd401485ad000a2de467989fd00122c7c1a9846f1701012e00a80290b5a012c3ed8c4f04c1022e11f804501160fa43fe8a7b00c23b1401485ad047e0b544a689611d69022e02280611d8a00a42d6804b020a04347ae809d15063e7a022c005005216b42ce80451b6e04140054045800a022c23d8061014608fc2ce83e9008a2e0429c87cb1659022e2ce800506a2358c3ea83e8802b001400a88f10b4604546f5808b1c0a39a40ec831512ce3394103811113f2467c56792130fbe077218ac0051cd2168c18a93c707ce474c233850d250e316c53e8a7925590776327809b0a1a49b453e924883b300144788deb177a00a42d6823f077e0b5400288f1011638142858af716262ed41088bef11de23b44d289ff1a623b4c22b8ace81170014478808a822b00144788b90802b0054002802911e2045498e89ee822b4d4c00288f10b4604541a8802906a608fc2d68bab10262cb45de8b13070a299c5da412f800a00a476c4115800a4a143e84015869e15c432a8015014600142d1835113ce00a42d689ef18fe002c478832507c207640ee92491b6601d41f3832d01ea04542248603011e04bc4224015800a168c1a889e7005216b44f78c7f00161f4c00a832510622a041f081d907ce36ca1a7c00511e208fc01485ad15ee03fc282874a829b22b4256414790e22652002c8f5000a012601493e2800b01245b580050146051c04e8494800b132402488f5005216b400287db1eae0cd41a7823f0f920b545b68763261e38b20a3c147029a168c290414da45205320a3c5a90092051a264c4c90fb20532264c04909921f7c0a3c0290f9216b411f82d50d66051c051862316d63cc49838b02899323d41a787d91ead12de3ef80a2895b2a4c2e885ba86d31f6c05143378e2a2f6c389404996de012c024810c864b27ec3e290ec828f23d45b340d7826e0dda045d209005312dc19287dd021a027401488f1160900a625b83250fba043404e808b005223c45be4029828e00a411f83370fba043404e82cd0116035c3f0821106d21f8c762924d129a23ac6d64369896e23c4192c369064912568e4810c86d31f8c409814711ea1254014823f05c2035c3f0836911e2067c256436991ea12544108368892b12544094147828e12de0458b6b01ae) (q (ReplayFast.packedGroup 6 0x147e06b8c41008911d62e7853925f911c62198c2e81af035c08287230de611c408a847503f6147a23ac0d70de611c408a8723020a11d40fe851f9fb6011223ac04501ae11d41a786cb025e1bcc23881150a3e1c8c08286e90d7210cc38d8721092a1922390c6e91a521c8423587399bf2344c08885968e431ba469486b9047e4c2c15684771af91c6e08287230dd21ae4219851f07e20da429c871b0aa919260ec85371bfa1c844a9451f8752178c2e7836903b911c6022834f08ea1b2c00383c9025e1c5c39c42f38c3e1924179865b13a6147c27e417d88e205f46b747398752186409783a90e42254c39c812f1b2a043239cc7230b9a178c0ee81c106ad1c86645891b0e02201238dcc2f12a61c1c84246f38de60f241a781090d9604bc23a83a90e2e18647ef47178a72139a37ec2fb0d751bee19e810c8de70f9c1a78109000a1bcc37cd29306291bce06b81050e46002c0228357069a1bdc35c86dd889e11148d28fa315691b2e06b81050e4639e402241db9fb61ba499d81db265601dc0a1837c8d6308449464355853a0d52323c44b0d71187627383c88c33188c27346158fba0772308c59508a2125c9a38a6d18ce30fc03a861888eb11d41ab45d5859e1baa2e2c0670e7111d623a823d09ce11d418a823d0fba011406b81050b8a0f9c1a781dd0752174c395872d059a045416c82d705aa1ed41d387230c4620544d183751aa2055419188990b6e18743f743758dd20dd22e2c0d708ea0c54166823d0f6a04141d483a70e4604bc3ee81dd008a178c2738623102a255c2aa85bb88663cf227bc6231029121e890915687b314bc1ec4475890e011406b810508ea045427b85ba88eb0d3c0ee872d021a1ed41d483a7059e0b4416983c909ce174c3118475064616dc4a18941130e27f44fa8805229a160223ac1dd0f6a10941c689eb08ea24649f345bb890e077402280d7020a0d3c1a690f3060207ec2dd85b5054e1a822ddc3a709ce0f2416e82db0b6a05548208a9b082a1e422dad1991569121e06b81050e461f741e482cf022a0e9400a88011032011200ac2eb03fa07ec8d6834d074a1fd46338c0718be005486484e924fe1ae4117832f0dd2469a06bc69d08de035c37543759d2604221b7cd010dcd0d8e4518806838320646d1417d85e61dec6f240d78d3a11bc1f88723069e1a74237804501ae05f40e042f38c92191c00b41c18e521a2c1d481c10e06098c48e896f06d2173c2db42638a720da20e0c3a9074e07041b441c3868604320e0c5390b9e24746ed896f07820f0c54b85b682fb1a741ab835d047a0b3c08a854b029b20641d290f305d620041b4817d0c2a01d495140d78d3a0114237834f0e4604bc1ab88190fba0f2406b88011a6a0b140a6823d059e04541a68014829b1a740228357025e11bc40c8723069e070406b88011a6a0b142e687dd07920da41f887290e4e1a2c1d483a70386045400a834d062a0efc131880f13fe27f447e894310c6053448e870b0b69098e16288190e461d8437887a683871a74022846f06ae2064391834f01ae20042e6812f0fba0f241b483f10e521c9c1d382f3070618b40e187690e0a1b74451883912e604dc482837a83870e9c3ee83c90706195c1708819100234d416285cd06d20fc41a7868b04c6070c48088fd136227f438d849d1072203a131c36904920d844368dda83870f241a781c3093a305c4d989b1128228042dd8363101d070e1d386570c5a0f241a7869d10720dec09c81370daa0a4c13181c310da0c8c60b91090b6d0bce40c8723100234d416285cd0fba0f241b483f10e521c9c34583a9074e0dbc1f381ed06ea0bb447188dd13621b2c48c814d093a1c2c1794375866a102c1dc837486df1da438286dd1fba0bca06bc12f0fba0f241b483f10e521c9c1d483a706fe1fec1d28115059e0dbc3b4870505e6240c4a080d707cd0bce1bc8373026a20e206bc1ed0ed20b3c39487270d161b742ea862d1072035c17988fe86df0b3c09787290e4e1a2c1d3837507820f0c1f381ed05e60dbc47f896f090d0bce4cc88e10d561b1c179436f859e04d41b786b114d621dc38d89af11c2360c179834320f9070634e846f008a04bc1ab87dd07920da41f8834f0e521c9c34583a9074e1c8c00285c503820dfc1d28bf7022a0b3c1ba83c107861844830891d128226bc0c28a6b0e360dbc2df46118a7e15340ec448786f21c2c12484ac86eb203c6ed89fd0a8a23f41ba8abf06e5070600281090fba0f241f888190d3a0d3c40086111a6a0b140e08099012e46fc4d593f70e66120c243856b07ce2f8c18a85971c26098a0e0c819100234d4162861102121f741e4836907e21a2c37986f90382103c41783b9022a0b3c8e98ddb0a7e076237cc7dd07920fc418a8be307cd1bce40c88011a6a184408487dd07920fc437946f5847a377a379c2c507ce2f8c18a93c72039171634e846f008a04bc1ab836910321c8c2e288011a6a0b1495290550c9d171634e846f025e0d5c1b485c50a9a2fda377c86d0cad1bae3ee83c88b6b1ed42da837a829b1c6c2db82490a8a053236ec7690ed61c0c2dd81370db704d453b40d78e0a035c45146cf92861b3c24f85b68db3116421b84f28d9f250c4a688d105b622b2362c0d30b411af63b0883a86e3218c4a187b50f661c641b885bc813b250c9c589cd05b2) (ReplayFast.packedGroup 6 0x45020cec8230f5e3c8433d826a811f173401b80d710460274391846f03ba023c11386e9226a4f1c0dd840f081a0b1419a834d0276043408a80dd09ba07643178d9710fa22ec4a983c908ae24646f388d10266045a09dc5f90bfa01da047c10908de035c411834f0e4614cc37b81f10f5e0b0c0bf81d90f1204343b087230a661a440ee872b0e5a17341d384f10a324cfc199843302aa17f46fe8a9b0c9a18bc4a9888d1916222448c880f0b86023c468883f027505fe37b88230a661ebc1618e6903e2166431840378352035c4118723006e05fc7ce846f0a661bdc2cc87af07f61a120bfc09d006e035c26e817f01ae208c04e8723033a0f441f193f6833b05fc04e803701ae208c391819d0f4a1e9c29582c307ea00ce0198016833b1c8c06b817f104646fc15b81a9013a035c3918017004206720bfc6f702fd0cc64118115069a30146ec909d024e49b20cec3c9021a0d3c084869107ce0dfc411852b1b7e1a0c0ce83f707f60cb49348c630a2a142429c8325022a0e94350432581ba0d0c0b7417f806e06a406b882308de2fdc298886e806f06a406b88230e4600dc295817f064a1a0c237819d07f62fdc69d833125761454277417f8e46035c01b817f06661bdc7ce846e866714ac4118f210f4a0b1428c807709d24cfa113c0d70a56208c391877915721e94374846e806f06a406b834f0e46089c1198691021200dc0bf86e91fb6172465f40378dd2208c01b9134844f07641998537044d0cce09780d706560c263038308865704bc06b81a924c10c2606b8c4108dd089e0d4809d01ae1c8c1138115074a30148d2846f06120c96411868307f6303a184c82309d239cc37b8d390f4a0b0c3c4422783b20dfc3918227079246541cc846f07ce043401080dd068617342748d9712ba1bdc47393970d81089e1bf82cf22b62374086850707cd06a606b809d0e46089c2378233035109ae9e3840e8353208c0d4822b07a20b0c1358be9100214c4093832b0b320fdc7dc41a9821a1f741e48369020a208c0ec853f06124f1c2d483e7037606a467a832d022a0cd4167915b03da23741768e3306fe375c0974309821a1f741e488230a56146c55c83e721e2200408a837f22b607b41a18c9a84d719ac3fd840e84ab208c29986f723321ebc1848be8844f1bdc04e872301ae208c135822704aa005c15bc2c30a661eba135c52b0a361e9212ac823237e07c2113c823226a099c0dd81a9196e3aec29386ba8137208c01bc1bb13a1008627387230382027423780d7004246542988823006e026c093822b10dd049e16182b70f55026e8ca85310796208c8c5833307ee21ec2c18682806f4654411803705861bdc69c4037a32a14c4411809b0d0606ec1fd8036813746541e5882301360fd46958a810352032e3749134813714c469c87ab254a1ba43c4402181ae027439181c108de0f2c4118021081e06f40dd809b0c960df412a812681370f2c411840f037606f401b84cb01362b44159833306fa032601180ca806f208c00b86f71e41008606b809d0e46070423780c907960b14161826b004207fc12f86bb1fb60df43d182271b7e0ccc1158036804309ac0de82c301920f2c192801702860df40c0827f00421aec35f85630c910c96411852b1b7e146c0f8426b858a049e8cc807681930f2c411834d07260a9c47d840d08160c0c0fe81fb03760b0c12f837d09ce008c064409d824e0274273424b8a5618fc34141358526092a04ec1270c2a147c0978539024e0d7418a80d7069e0e9c391819f008a1cb42ec83e706ae04d454d888d04d60c940dd913501390dce1e286d4864b0d5c06b8045069e0c5428f812706ba04bc29c819f0e5a17641f38135074e2a6c446826b0e460dcc41185330f5e0b1489a9199079e465403b840d02860c9437e9157022d0dce1a7831506ba14e42ec83e7074e02760848211013a268442a426b874e1ba41ba8109013a268209ac357008a035c0cf872302aa04d4135807706e61bdc29888230f5e1e9416191bf002e146c28c90b3267d0dce2988823037639a437b844f03e21ebc02482c30a32005a135c823058a056e2998c0e826b055402280d706ae208c0cf81270e461ba489a81bb026a2af403b4135808a46640cf4127826a0774237804506ae08f41e4851f062a035c1a787230b7a17143749135024e1a5c34c87010e121ba41df8bdd025e0e9c39189ff13fa255c47e837b06e6056c3f486b9153610cc3c880b50ab5049e0c183a70f6e247448289ff04d60efc1bd837302b6049c54d45c58b7a0f2418a83bf069e08f47af81088b7b035c02283c90a3e04bc18a834f0a6e07642428109000a4a4c1f34145828a1422217c42f14ad04d611e83c90a3e04bc18a834f026a04141198369077e14e448e89ff0f6e24143948727074e09ac1bd837302b604dc093862c826b04d4086426b923a27fc2de413587920c541ab80d7077e1c8c3f383690d3a08f428f812f069e0e9c2e2813504ca09dc1358d0f06e643c447f811511c228422e2c72301ae0d5c02285c507920c5428f812f06d214e426b84d51c3e2f722e2c761000a1ba477445bd8e0a2f7209ac5390b8a176c09a86cb11fe25bc1bd870b0b791b2e29c905d123a1a643848707115a4512324c823058a1e8c8b28da1037a1a1a28fc0d70e46167c28f846f0c0e159c2268be906ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13741b487dd003628ac5b08b6d16d22d2c5b18b030c5e14649ad808187860f0434585390f7a3e2c4ed82db05ba0db44a188630b7e2344040821d0e06127c2ed88611ab514665b7801b16c24d6c31785390f7a27646458889101e15e43b0851588ae3cea286c76103e114063aa906489f7175c2d344e596fe1a2c5bd44c18c5e408225ec539278111ee2cc86ed08f512ce1948b90842f14b42278216891f18cc27d85b68393065c0e444438c7a162219cc44306721dfc115433988860ce42c7444388d63db4221447b88d6361a23ccb5b14962d1499882d5220622544a640c190b21b9c06089372705085e25984ee839f073c10b444384562aa2203c437150d0ebe29b80a4875b190400b43ab8a723e6a081c6390206108a1cfd2a10be50dc62ed93b4816f0b4405b417583ce452a00dc7dd003605d49414353986e364c23581111bd2193c0788e692399003e007841f10e50c1e0448fb68577002c1e44281a512354c15d41758c0e167c5b788170a6634dc34381750ad1006e140801b1d5a183c1d784c3073e0d5c1b883690f7e27644f18c8b1a12262c93d87d916d22db45738b6716961a2c65d8623056242ec3b4850c8503006c1d683ab01a1087616e836b182e127c24e8a86834b2ed45ad8bc315ee2d145c882d50d162b320a8c7bf13b2322c2668f3080371f6400d40db95ca39b45a740bb98fa1aba00dc0db209a006c05d86011a6a05442ca856b08860c1c23d81f701e2316c2c580cd08ce069432741518176180406d904d06ae0dc43df89d91916222410e8b630ec23bec24784571e762dba05dc0db0176036c0a8904d06ae0dc41b485690ada11e425e8f3b0ec222d410eca2d100a188c5c44151a09a006c1a988010eb615b4183844d26d5036e1ab837102a2153410e801b050218042b28e690982165415b80db1dc50a0610e80eb02a2153403b859506ae0dc40e5836903ee101c14084c18b0e12f63de89d91916123e28a8b66850332e4140846b1bd1101e07581510a9a01dc2ca851903950a065d586230a01087607581510a9a01dc2ca8607039607dc3ee84070806108400b821d0501101e5f383570c0e0c143e4840724cd05461ab837109ca054430085650ac239a45b787bf13b2322c444926b16c61bc42478efa8037006c9cc835282a313943ee83b506ae0dc45b783690f7e2764645926b191603ac37880951cd212f4265809102a208845eb8e010dbd12f626084db097911ee18381f708f514660fb842a8a2b188c94a450d90721ca458181eb1ab513962728b6e8a0f32ec8998b8889e321b437043af9d5a0e7c3a98453075e15b2272cdd70ea20d2e3a7834a86e34d6c1ab424f849e02442b1858519d10c7e0cb8e10863b08841f042b38c0e1f9c0478a470e46206c3ee8be910022d64261837f15ea0acc18789db1c162c42159cd831b4e0c72158c6231cdd020e37f808f00aa0a4c124808313410a4e7e8805483831ed41b685b8833b04bc29c86ff011e0e9c46d891d1bb626c44b783c30e2a0cdc2ed857481af0c5437a83c88107218c991406d8212043437f808f0a660a4c0418c23035606f46df8ac1010a187c2cc812f03b214dc7ef86ff011e04340418c23037a021409781ab158216640ec85370a6636fc30f87490e9e44ec34887dd079201b41678115069a035c924408387ce205c8788801038209540ce811506fe0f2404181048527042473483e70a66205c3b186ff011e1a441d385cd0bf6181c6878f9d157204bc13282c50ea246fc29c8255020a0ac433b83710f120a4c159829103c230a44ca8c8b1856306c48d898d1fa21c4c9918141083e0c7a1b8c105025e14e43b186ff011e1a441d384f10a32122c2198d6b152a326420a8995191630ac60d89251fa24c8c18fc9cf0dd50ac609785390a661bfc04783a7081e0ee4158801726e216640ec831f0c5e0f244078ddb05ba0b6c4fe860306460dc2265c44326810c7e0ec810d07720f2c12e831501fe0f9c89b833d12d21ffc18f82070422460408444bf87260df432584e6892f1bb42358df888273f342c443f783ba07cc5d743ef837a0fbc93e43e38bf204ec8d282c50e82038c20943cf8bb225aa10ac3c50ede085461043758e3e139a199c6d3137a1b542f18dd504ee03b439a88d3103a457a198c62306d10cae2ec824a864b2044880430993b2322c31185d301550ade2ca849708d6364c734848b09ca143429a426b8bee12fa128d21524f1089e0ec834715d5023e047804483bf024466681df04a235e20d4cfd3226d06761a1835721e204520bfc5cd21d617ea019d19d0065035e6c883e10401032e3e6890c813b01d4038861a811f00841ab40378dd22ab2010c0d7004204bc184832b004306a406b8823011e274401b872301ae208c047880108de02740dd80210792032c0bf83d107de1bdc9fb417f8a960cc41a781090d220434411880103ba0e141f3817f03b214dc192408f806e06a406b8823013a0d3c39185cd011e17ec687860b0c1a14e4162819d044e19ec08682ab04d6102c19a834d07ce045406e86f7020a07b42ea865084d706ec4e981090d2204342a583cb07a20fac1e4826b022a46b41758ab5224249b4063832e84d714e406e826a844f035c0478d0f058a17ec29c809d0b9a00dc411834f081e20bc1e593c7022a0f24113810d02120374348826ba2b6) (ReplayFast.packedGroup 6 0x149c0388f47179d020e3ee8e1d01060da43ec830b0b7e1012307c68b03da38644ed45bf8e1e1f9c8a1862316aa289c5808b5919de1ef43458e6f13b62764558876b0ed21c0c187894319161c9c65d8153108e1ed40c785be88eb2e945858ba917122c9474483450bf5020e3ec8115020a08cc1cc83a906d2183c375862300361f6401083e7059e020c2c3812f08ea0432041c2cf069e04240028e3d132a322c6158c1b1236203c49281410a8e15141e180828c1f1bac1b481d90a7e0e6400d87d907ce07b4010915b1bb913e65a184f915e917ce5a1902116b1146e3128cb30f7e115c6cd44f9877e3222177c1d9021a03fc166812f01ba14dc4a687b7222e17cc4b088e7063e0efc51e8a1305de09a41aa42cb8c5e0b2a259c01b06fe2fdc17684c303ce1bba24ec5c90f7501b600d806d069d10460dd83d3082111ee4d59055179d103e5d28b3f17ca2d521eac25d081d0e66013804486632cdc0148ae2856f167c2494229a1922b4a02bc4350cb6197c46280631039009e1b48af7004e006c11482b716260d2417581fb235a033c1a680571756468c5c087d91e9e2ad403490ed0a9a4a241ea42b786d2015c5d58af7165a36744ec8c8b13b632540138eeb17021f64034823480674f1c0194027976a08a400d8af725de0d340138b1306921f645e18f8b06622c4c5da8af70692006c11492ef05d61f645e181e123fe10cc3dd89e1134a0adc903912d219d0ade00d91ad019e015c5d582b71702468c1b44331972214fc1b4428d8b86211a131cb3d09f22bba114c0570fba3f944ec8c8b1da60cc45d5402fa042187c01741a59e6e3b4a03fcb45242a01fa0bfcf190a15052e345816f0c1e326202bc17f0fb208a41b487dd034a052c02b8b8117862ef45ad8b2d0a720b3c38783fe82971f6411487dd0295031616a8539027203dc06980c4845305fc23d817f06d21f743ec81a50c162e041148057165a1c3c5258b9117862d6c5898ca3059e18bc64a830f11fa250c7d491130a363f042d6869910b61934456849d0e2220fc1bd40578036206c1d282eb069a07f49a781bd00ad08a60d283690c160da43ee8b9104522d6a0bfc7d9176a0a340d28b8117861a2c0bf8b2d0e1e098c1cc417f80360da48d682eb069a14e406781e1004e246c4ca89530d5205fc39190f088473254688801b074a253497a83010b9a07847e590f0851b2ed45a28bc3034a2e041b485390fba0a345ad4193972218bc5c084b322e232cc21182a50a06064c183439997022cb45e183990b9a3cac57b46278e1e2cb21cfc94f0f7e276c68887b305ba45843eb8437073e483a30acb1f0a6e2c821ccc01b10361a2c7c582cf16b61ef4589839913b607b44008d111f95182e29c8f12814b2c7c590862f0149180e56a8c6e851b4f0458941a59f5606943ec87dd051a164c301859312da181c00d90f105d603ac00f936a8c072ed45e18b5b165a2bdc34582cf068e2c4c3de901713b50a3614683690fb21f745da8bc316b62e44596868b059e14fc48d89d920310a360d2801b0c0e43c4175828d064106967d581a50c06006c40d86070fba348427f85930ace10cc4b680cf176a182c5de87c113b63444187917f0c4e183e391897e8c1725b46c9864522da30da301c607034a164c2b3843300361f6487887231e9618065da8bc30d16264a0d2c3690036206c3ee81a5003a13fc6908b4516b62e4457b83bf12f5007600e801a834b0da43ec87dd1e9606922fdc53f1f1506965a28b5b077e06922f9d24b0e29178664a851b18ba03d20dcc693037225320fac5a703ea0bc22eac68b13b6276464a8943129a222448b83ab0aae16e42db82dd1df21b3c0ac813713ba1ca4122876710b117262e785c78c4614e44ed89d913c6303464a89431916220c4c5803b0aaa16dc0548c7508322ada2e2c773209116f634487bf13b2322c4ed8955277e3fbc42686e68b0b1ed488c803c8a3f440c537401b8fb2006a01dc5e10075131629c8cbb0b9e387a173c5c713c1006e00d835681eb344407a8783192a1a2c9df884b129a0b4c2d0855905ce47fa14cc68b0e52161200dc7bb06d2147c14c801b13b627644f189431916262c0548b6116ce2db426285ad0cb63034462458f93c6262c2e78fc48237322c0548889192a14dc73e8edd1ec225347be86e7108e0b7416d84f50cba231408d86628b0b07ac354451f86d2188c14c8b668623225418840f59b82147a017c9d917be391407a8bce805b00c4016802f21f6287a2c1c54f143d158e6788a3285330a641ab45619a2232544a68e290d590a663ec82988ab70b4c2d08e290d5514063918c230d4e05542d043b583da14e434587c11f16276c16882d31a2232543c186ab0a36168214ccb6f076a1f741b4801b16c214e414c8b6b16da14045a58b1d059e3dac1ff45018dee1d2428042998fba1d2400d89d71ce60a640f0843306d23dac5b08b4b163a14e41678ae720e6037483845198f82483c4ed85cd061e40fc40043b5876a14641b487dd16962dac5b6801b16c214e45b48a2b1c2a14d45b1855b26b61f022adc7630a7228ac4f0821d134a187c4c684570b32162229ac7630c5e027c22d8459043a1f0419a880d01ea44dc16588c105b60b744ff882a843b276c4ec8863129a322c48b880f07820f0c10e451f8f0618b228dc5390bb641aa28cc3b516de)) (q (ReplayFast.packedGroup 6 0x14e41f386eb002707b4167915b11ba38cc086400186d2004c18584ff00022c345888afd160a1a2c819400180260c2c27f8081164e2ecc5bd848100022bc2040c01301061f740404083861613fc5bf8b2b15ea31444a840818616348473484ff002a1a2c04083b5169a0fcc5748879159a2df45ba85330de20c32040cb1f097a2c6a009c17f00262c345888b050d1614e46298bd0802705fc3ee801317662dfc5958b5915ea07b416787c1182238ca009c17f00262ba457083b515e1004e3ee817f00262c9c5bd8b5500030b3c06e85391e561f042ed85d713b632541878ff70ab23f0417880010b45004e0bf80150d16006c3de89db13b2344464a830f053200b40098b1f163614e46e08f8b122e0b7428080290b9a176c89d86570c5a168419182050f9e1054452845701062c640408b2081072764444868b0c5e170c451821c810314cc00d881b0b322a642c6822b01e23d0c71f401d8c5e02048b840138f7a276c6888299061e1a2c0f683b50d561aa45a68727059e369c7fb80130cad00563ec8083030a006c00a801d10320e6200ac36901b60d3c11980450106061400a831507ce1f7411e83c9048a0cd408683bf0752188c56681d917c6161c08440fb877e276c4f089d91a22338c6458bdf0532243c07d40db830a020c00a80270fba091419a80da81f715142a382d503ae0c6418d820d041203ec27841d7877a0eec45f88d91aae1f5a06dc1d7067e188c810840f0ae2036a207cb4f1cea1d8484c913e867f188c5118aff16862cfc5998ae30f7a1a2c4ed89e3080a0394688898b053242ec41c8727268a1a9a0ebcba514762c2c59e8ba916a62bbc16a83bf1c164f044ec8c8b17be243c40590db041a082427841858fb20da419f8045067e00543ee823d07920ea4311819d062a0efc1a7818501061d244eb8e7303f610cc24b84c8830b1f6419f8233069e041419f812f07520f9c00a8315074e0da43ee85cf0a72188c11e83c901ae247446d876b0ed225bc2d681850aea16dc2dc849f027204dc02a88610412075a06dcd1701b50cfe01387dd0fb20da400a840f0e920cfc5858b1115fe2c1458086230a720b541df8fdf098a148c587433f881e005404187dd0fb20da428c833f0a36188c81085f3144e11d228dc01b004e20641d28749100217343ee87d906d22de45a984fb0a72275c73981fb0866155424b8aef12a62e245ef92b28a33006c0138819074a1d2440085cd0fb20da459e8b43166e14e473a8e7b0ec610cc7398b40881f00543ee87d906d2103c5868b0b16222bfc5828b010c461a2c64e440f8a320cfc20787bd13b2322c28d862301ca2a242f983f3144e053228dcb79175212f45a94519967a2d0c59f8b370c46173c29c87bb1cea266c6068769114625142c7408381061f7415d419d833a0d3a0a3cb2b16322bf458d88791651020e01380832732051a27dcb0b167a2ea45a98879174d051e3ee8e1d028e1f741b487d9002a13fc31191430be6160c23ac14d1699051e01380830fb21d243ee80151a420da427f8b0b167a2c945bc8ba916a614e41ff8ba71ce610cc6518539192a0c3c9c58ff70ab215547e084fa810700543ee83690fb213fc207808308ea051c70e4083802a13fc04183690fba103c70e84ff0fba348428c83690fb2051e69084ff0fce188c8a185f30b061efc677868b13b6278c8ff8d5b061e262c0a345198fb22e945858b251752183c3de408381060da207ad21b01e913ce75281ed2751101631487691cdd0fc670a8bd08107020c00a800b0fb213fc3df83f10b922dfa1f8c4ff0f7e276c18785830fce053458f8b7b160a2cdc27282cd255e2a9c558414d8c461efc4ec8c8b100a1da40548cbb13b6250c2e785392346320446885b7181a4e2c05a849f150d051e9a281528107005427f8ba516162c945bc83b51f2d005600d83991032020c1d2834d048a1f740a6812f07e20ea41e4801500360da429c85cf0fb20d3c01083a705d607841198345020a4f1c04a8109000a051c614434580360d3417583a51032427420582c51b2105361cc808300360d3412283a51032053400ac749002a2002122c01b074a20647a78aba829b006c1cc808310320d341758369029a09148db926d213a0ee4072414d80360d34175814d079a180a122c39900362064041836916f214e45d287d917521a2c585834d0fba2d4c51d91ad074a30541178aef018e0d2489087c102aa301c7d8824481070e6404193990732020c1b48345080a076429f8495022a1d243ee83c9059e0ea43ec834f025e173c28c8e73086613246178dfd09e60f0c1e086970d32254c48c88d1091e04e402a4519868a0ea41cc808306d204bc2e7840503b214fc08a87490fba0f2416787d9069e042434885bb185d10161cc808327320d141d4839901060da431181150fba0f2416787d9069e10140cec109000a1a440ce43458fba38741cc808327320e640418527068a1f7428c86e90e1e450c5a7851b169914661a287d90fba16fc1b443458fb2006c40c87490fba0da45858b8916a62c947448ba9068a14fc1ff8ba72732275c7398b7903c210cc28c45278fba3874293839901061f643ee8369080a16fa293c527164916fe8a1913f1ce9149e3ec839901062ea49cc87dd1d121c3c1b48b790a7210141ff8ba6880b006c40c803713ae0f4c0888ebb03fe) (ReplayFast.packedGroup 6 0x2060138af515d6476c57140278f7e276c1878c9501ba284c42585590ca6009a03ec00116924d0c92082cd17a1006e00084ff1662287c0858b2b163e2b8459086151632067c07f93b1276e3c6c3df9187215a276c16a82d905ae218c47b826913ba1c62009c01306ae006c58e8f6b0f7e276c00a800906b61dcc3788f3b1472379423282211392011c19683d71695006e58e8b611ed61efc4ed8cd916d2325400a89f715ce2d8c5b68ce70a6e1a2c013401580022dca009c001104600540ee8115025e04340ec80dd00261dcc04a8f3b0de214cc9e3845708ca28e46f287a5044227246708047021e06ec0d6861f05fe1902009c00104660d3c09781d90a6e043406e810503ba0e9c4118e6907ce0d0c378853300361eb43d282c50ebe004c27580490792115c03e84e68037208c361876113a60f4c0dd801b0c822744724813a803703741a181ed0c5e44442ec8953109222ec60d82d105a6277460e4015802a05fc734877310461bc429980951e7628e456c8de50f5a1e949e38465040e08844e482bd0e46338422a810f008e06ec24981ad065a199c32083f50302033c00d80831d962dec0408b04810700045dc8b17010307b48d987bc803700045988ecb163d0056000817f002a006c01fcb7b160a2dfc2728b850e4a42fa00dc00102fe006c5e38bb3162223940cf90bf0f6614a200dc001003600fc5dc8af101ba4394765806d89ce2d5201fc0010d1642fc58b8ea50f7e3c6c4ed838b0ac22b7c013cbd1276e0b4416985a08037000429986f110461c8c0cf8573257e1ebc5dc8b17002e0b141da8641037604ec4e8401580022cc4593810b16562c7c5908615033e00045988ae1143e05fc3de93b727623c6c4f289db13b20654688862d11ee071454a40018732005400d80010e920952000c027008a005400083690fb2009c1f387dd01020f240868083025e01b418a85391c6e12140ec4027802a00041b487d9004e1f74040803f17662dec5aa8af101e22cfc041c0db010503c658683490a7228fc16a83bf0f82276c4ec938b018a3fdc6458bdf0f9e243c40590db041a1b82041c01b21e206ac89d82eb069a03c46378d9107c1020600d83a50c0e375c89d834a807f005400087d9004e1f741b4808301023d2c01f8b11160a2c0457f868b0a723c7a040c01b01b603c40d590f0807f0054000802700361f643ee836901022d645a68a2715ca1a2c29c87bd13b6344464a842305320d34599938b223a00a4280803e81030054000802701061f641b480810b9a343c06d826501f614e45bf8485166e21e45be40fb8f7a276c4ec89e3192a245c684927b01f62dfc57a8b43018a00a207dc7bd13c6342493d89db192a3e2c9e082dd0661020600a8001004e020c00d83690fb243c439181ab01e21ef404089db13b21ec429c8d1117be1aa45178b7f15d22cdc07d82311015020600a8001004e020c61181550e461f643de89db13b2344448b8081090a0fc2078c01b074a0d1460283d104560aaa041c001002a009c00d87dd06d21f641d2860b01e2020c19a8f4b06920c0406d8af515ca285c57590f10d1614d463783cd15aa2bca078c00106d2182c00d80270fb21f745888a1b16022b7c583868b0c5e36d457f83450a6a4f1c04a8b0e8107005400080270fba0da43ec87bd13b2222404185cd01b603c40a5cb3315ca2d3c0a3c0ff226d03c63de89e31a1249ec30580f11f162e3c31784f881e3182c16a8911166e2d0c31785d481b7183400d8345235a0d3460293c7224243249738ab90ef243b2041c0150002006c01387bd13b222244ed83690c16206c3ec87dd21e2308c0de89d10c3e020c5ac8b4d24221a2c1a684228107009c00a80010036206c8788c23037a274430f81550e461ef44ed8d1113b20da430587d9122e02041f88f8b171e13e41a2834d079a099a040c01b0f660b5416e86a90d4e07840f585a105d62cda000c0010fb2020408a81050466005430387dd07920b3c1f381ed0fb2023c1b4810d0686020c29f81d92046033c5124083859e1edc8ad88e7132a0bc436386ac8103005400087dd0fb2009c0408b0d17662d5406d8083167e21e42c38bb081b705fc3e0800100360054013817f01022c9c30387dd16aa0b3c3ec8369171614fc1f8862f15e22ecc5868a3f13b627641878ff71f5222247e08da70d323be47b8845701f21f3c32b84c317d206ac79d40818002006c00a802702fe0da43ec881b0c0e1f7404080db2046164c04180cf0ace348421980f11622286c5808adf0296328c3458d11061e1a9c3c18da70e4612cc40040f180361f640f682f111c62ff42fa86ab0d160aca06dc081000205fc1b487d90fba036c5838b1120fe17ea06dc02702fe036a041c01b0c0e206c2c9808318461fe40de8d730d0e08ac3ce871c81b707b400d80151036181c3ee87d901b62d6434587bd13b6344418786ab0d5210cc391856d1002033c1bf8e0e81b7006c00a8607059e036c0f6801b0c0e206c400837f19510206000802702fe0da43ec87dd02162c6c5708081163234840a383bf159a161c5904081802a009c3ee8b1b0fb22cac0bf836901e22c8429f808081e3006c01386070106036e61181bd0109020e303801b0a9a2fa2040ca1f0c5e14d43de8b2913b2087444487610a2a3be2000c3990fb20004082823306d204bc08a83e70386))) (q (q (ReplayFast.packedGroup 6 0x1efc4ec8c8b12aa1ed416680f5030a1bfc2b881c515f500ae0ea802a80f71ec4347807a8057004c3df89db061e4b44098802b01be43340cf810b039d037e3df89db19b227dc1878c95277e0654279807b8d1a01ec0fa402b80021efc4ed830f25a227846718c95175e2c5c8bd93bf0a520bb481b8e3327524eac06f868d1efa22ac015826f0b4d07560098131030a433407a41cf9a822c2a07ac0010f6a1ecc3df89db061e3254688802d007e2ebc07a8bc6830b00043df89db192a158c16687b50f66278c4c589d9007e48645d78b952416046e6b0811a826300045988b251a821efc052c0011662178c4f1898b13b2322c21a89db19b21fbc4f089a5164e1cc40cf8c0d143e061c59090cd165210fc53186d511a603b2013c0dd0219004e013801300a30454052810c8027009c0098051025d018e16887b500c603542f680df03aa075a028c109022a04140e78185000204540ee82050002077408a805300a20d5a029c38d0bda037c64140518002208c2cc85710a661a240ee83a7041a14e429e853b0c7a2a6434285cd021a06bc02980dd0c9a195c428892f0f9e4efc44289a1026204f4028420d80021a240ee83a7129a246c44289a113fa265446e8d4f087e242432688510dce062408680dd1c6604c40f6805083ab0e342f681d50aad06160008115020a07740c282058e6207be1c581ef12bd061608281090d12061408a41d79a5a231a0c2c00105a60b443da81dd021a03740c285a101aa17b46c54185830a15620eac95d12ae239c4f882f50d4a1fc20e7c00103b214dc084868903ba0e9c46f803f12c226844fe8e7d087e1b540e78449123627c44ca89f701aa242431641cf8a6e1a241d382cd05a20b4c42c80550afa300c21b84f503da23a4673418592b22ff4355817f83da0f9a0bac98d10aa44e41508858807f344464a8cd9277e25344fb80d50ab5009e0138b7b00021954517803f163d01f64ba843f19b227dc34d8009128618bc21291330c5a298c4398791083e373a033c0670c5a24ac3c8843b02e9009e03e802700022ee457887bb13b600245aa8c9501ba444427341558f82276c9df8194804f01f40098655030a055427f80270002294c57d8bc1169203743448e27059a276c4f18bd1206e344464a830f277e4474684853b1aba212c0f681ef0f9e213c028875d0cae2174491855c82ab05540bf80278f7a276c688805b004d0556000815515f506ae2cc853315321a1c339822a82ab00045e083470f82276464589e1134a1a2418585990ae2353c0d586ff02aa071600083470f8227844d289db277e0c3c64a8d110d1203745298bd122c215641698437016e1f5c4dc88b3125e4e546988271039e42fc70782770e6d06ae00087c113c226944ed81d5178e115c2f08442830b061486887bb13b627844ec8d1119b22694645888900b627dc0138347044e2bcc29b88df1cfa298a013c7bb13b633644fb8c9521a24efc0ca87b10f661a2403d90d7004e2bca0cac7bb13b633644fb8d1121a22424316884b1fde0b4c2d08fff229506160008a5315f649045e08b95068e037434487c117a232ac4ed89e113b2278c16882d3192a26944448d090f0e43dc50c843712e202dc3eb889b10a2014483b813080fb2c9c0098b2900fa061200dc01b0f7501f60ca815500f906560008b2716522cc43dd89d9191627844d2843f13b61a6c66c9255143e067c7ca8aa527021fb44038805111e17b4139885680fb0004570925516623fbc3dd89e1134a2ca44ec8c8b1a9e278c6848b2713b61a6c6888571143e05fc57e93b71dee18b4531892d031204f40ca807d0d8a2b2c2d0407d80fa39ea0cac00124aa2cc43dd89e1134a2ca44ec8c8b1a9e276c6888b27033e3e543539395111d06160008b31143e2c8430a87bb11be276c4f089d9192a33644d28c8b1112264473e8a630e6239749c041558a7212da096c5cd0655042e0f68fe713b6344466c830f277e27dc06a90ff275618b42d088b081f71efc4ec8889191639f40b940f1867609ec57f408b8ee612dc7328f3a803729cc4ed401380264334000808b025e006c18a81150026077411982cd0de211ac2cc853308863c7429c85d908e102961a183e68117004c052808b219a00045c2819f16f613945588b0481b71f845aa408b80264334052801b002613fc06d819f0f7e276c66c808a81b700045a49343059a2f4429c8080814b006c27f8013163e1efc4ed8cd9219a0004598819f011740b4040c63d155100fe5748b851b3a276c503800919422dfa013c0270c59006e26e8013802613fc00d8105022a04bc08681d9062a00fc04083e681070e5c1ea408180020b340ee81ed109201f62ec84b6807f0b3409781d90a6e0434082808f069e08cc177894d222e200c7e4401b802613fc361801b007e2ba45ba8b3701fe1efc4ec8889226e12da01fc001007e004c27f807d147e020c5dc407d807e1b0c009801b09fe01f42c187bf13b6276466c8bdf111203544fb808b01ba0202045caeb15c64ec4081808b21f9020627f87bf13b6325488884b680fb00045a4800115f6037416680010a522c5a01fc6c30026006c27f8a1f164e2c7c590861516321efc08189d9014a12da00dc00109fe006c01f84ff00fa067c27f8f1b0b061efc1c5838d13b6336455285eb0c5a0204041caf117162cfc29b80ff0259) (ReplayFast.packedGroup 6 0x3f044c2414f80022f043448d4f087e475473788071c62065c0a78846814b167c3788533014a06148b2828f05121eb44e981bb07b5054e1c18a7081d32f7c64583bf1302202205dc36508d635f2036c9db001201b203dc7bf00cf276c0048b4a809b17dc33f816d0a1212dc12c8e970acd00b60168b69005a004c026807b0d86152c05d81550f7a019c71789db13c227644f18f1b0bce17a4688830f19c6322c4c5838b1f1e2c0c31681ed246629a455889bf11560aa49bb883281770004016804d0176002c52a40bb8caa01ec009854b002a0554033c7bd1c5e276c6888cd91f1e27dc3f68b0321fe2aaa016c04d00f600b40008b0d1772071c036402d8002013403d802d17962c4c3de89db1a2248cc25b8bc2805b059401680130de2172a016c165009a01ec009854b00ce05543df89db19b21fb43f5816913ee0c3c688802d01762c1c0f690ff15ae3b0a05dc7bf13b633643f687eb02d227dc4f1898b13b222245ef8c8b1a2203a405d85f50d4e079c1718b0b0f621a3448a8d271e0e39f432c82a510d103a60b484d31556195c3128927076203a2033c00102ca1efc4ec88891916276c187800b009a01ec361917b172a486440280a91012019c2e087b10d1639f4619830680cf000452984b7178e1c9c3b481530f6a0b340334165809a059402692ec82cb004c2fb80a481e31f845a740df9112322c29f862f145a30cc73e80a9060d013603d8013009a037c5b48001176a2ee471785cd0ba602945d240df80022ee40cf8b0d038e036a026c07b0026013406f86c30a961ef471789db0ba634440048f8f140e02d458087e1162102d671785df0f7a276c6888f8f0bba33644fb8657124e199446b88b90c5a19344ec8bdf191627846718943061e07b4558801114d21ec445590b51a9a1b9c05a8633220a39ba06fc001009a01ec5e58b1722f617043de80bb0f621ecc9a1868b0d1e1a344ed85291286265c0b280010f7a276464589db11fa2c5c07880de82cb000426984c70b6e18bc8668b9481e300041c0866881bf00040b28a530cca18b4467890b0f220e4405a814f06f6201c14f824c809b01ec009854b009a037c36187bd13b63444187802d0e621cbc3de89db19b2109432b89270cca235c45c89d917be322c4f08ce31a222c0c008833b0359037e0008b73009b01ec36180130a961ef406f89db13c22764688830f19c6322c5ef802d009a067c00480f1032a06b639887bd13b63364212872f0cca235c1608657124e22e4326872513b22f7c64589e119c634440f680110472287485a82090fd21b9c43686331105013600087bd13b63444187802d13b22f7c64586c322f62d2416690b5009a002c5d781530c461c9c26a84d71efe220a026c00116921ef44ed830f1a9a28740b2827713b2322c5ef90b506762c5c4f08ce30d8601343938bc711861f846bb40df861601ec36180130a961ef44ed89e113b2344466c830f19c6322c01680df084a067c398872f0012199432b88b911ae249c0ca801183da29a4160823904360044347843b0d5506563f08b0081bf00043de89d919160c2c06f819500162ebc31181a1834232ea0cac00117961c8c0c2c8230de202942998cff22c901360008bcb1a222614332868b11ae1aac14a8433009a1bc429982b681bf00048bd8bcb0f7a276c688830f005a2764645894309ae037c0058baf16be054c31182b119761ed416980a921de188c202870310e5020e0de808282ab12dc0cf4131877e440c22341298c463a52090c823005501ee03d8b1c81eb14cc3788cea80f700043de89db19b22cc403d8b251c3a03d4085cee109cd03d60008c49166101ee0008b2d1662004c03d8e2f01bf173405240b782d21aa44918273106d0296378859f259639a44e984691d8e028e161801680f70004596882316621c8c507819e80c7028c0d6402b8a66227a009c01300560112029c5390371013e31089da8057004c5c0802b00261c3c5da804f005501460008bca809f01ec0008013179500ae5968013802600ac0284013805604bc0098001014a04240ee83a9022a04141d383e70d12178c75481ed1e82018c02990370cae193445e8987134227f442988d5128e290421a829502521b9c0d8804e80c71ed416882d300c616846b340a5822a0f9c08281ed000207741d485e3020a0e9c052808f04662a944f889eb13ea26644ab88e11916262c35684370872178c05b82f10aa233ea05bc7b5016e365490d889b129206d409440a5a19a12dc0ec8671011501ee3df89db192a0c3c66c89f700f63444016815480f71ecc03d403f80022ebc6458f0314a648641d78b94805700ac01f870f163d00fe009802b0e1e00fa033ce7d108d00fe0008b31164a178c3dd89db014a210a015c02b00262de45bd8001170a2c7c3df89db19b23c2c48a8a2f13ee193446a8657107a214c31689e31316276464589e1134a338c1878d11160a4abc53482950582013c11c937711561aac033801119960b3410d895514c618ac466402b8002004c098802b177248045d28efd0f7e2d541fc89da8057004c098802b0f7e276c64a8cd9061e037c4fb803f25a201ec0aa403f8f7e276c3d987b5007d037e00087bf13c6262c4ec8c8b13c226944ed830f1a22294c5e08baf0d124efc21f80df0b7a25348c1862b0312303442581210bca18b206fc001175e)) (q (ReplayFast.packedGroup 6 0x5842ae80dd10390aee5a6806d030e2d3a0e4c8392271042e0e483570392002c1e483a903ba1f84010810a81873c2c10f80c2820f276c4ec8cd919163c2c08342b7896e2d6214bcb1120062c1a141cba71752055c58541ed861607b20f7c9d919164b744028fcf227d072600581c903ea2c945948b1b0fc22cac7ca87bd03de1a4464390428393002c0e4825903aa075c06d87bf13c227644d28c8b043325543f0820f1d26004a0e4c01103921f8410c8ba717522c2c126c7bd13c20c9c4ec42198f7e00440e481ef0fc21a744ed89e113b2278c66c89a51916262c2a7821312aa086478181610daa26d42738ee10f42396c76b84d10e6908665a1815715fd084e7858bbb1682041e14b821f020e18b20f7c30b0f7e07b627381a193b2322c31185d3034107265ab8b010f7a27844ec89a51916055c7e78b588363075c1338ed5041d062e109824c82ff057c0c5864c81870a5c3164013a2723b540e48854802300440098356815f0a0c1ca93610cd602ba04ec37d1eea408a00cc59f0a660214965900f037a39a42d4851719c229e410c4013802206c40ec80190026152c0088115074e027432a810503ba0d3c50389fd011e07bc119817f0c5e14fc8998a2d01521da406183e703da48cc4af908b132a0e3416882d312320c8c439417f80220414047861d02fe045200cc1b10022076408a84b70c5e006405e80c3822a07741c2932101860f9a00cc10503ba0e9c00c42199046167c8078533010a4b2c79981bd0eea39a42a98218836300440d880450026004404e8105104602942a58115074e19540ee834f140e27f44d085930212217c4c641b18362004408a8105017a05fe0ee838502fe257a0d8c011022a04140ee83a7096e00661f380bd03da002400c80c3117a27f42ef8809100e3404025863521021b9a085c00506e9041e7818581100a201c3148372810f021c0d881070cc1027600883a9056e023c1a7809d0022045408281dd021627c44cc923307cd042e008810b03b90ade3f0809d80220aea000c00101390ace00083f68557000417942a980021a82152c0010c350a7e0008612852b000427e428f80020bda146c00124810a26000934284f7000491f427380024cd2138c00108dd09be00092e884cf000490c42618002481212cc00124ad095600091d4848b00042cd423f8002371211dc001259908e60008d76846300043c3422780023fa210ec00114a5086e00083e8841f00045e3420d80020982105c001047d08160008b4883bb00040ee41f580022cc20f3c00115f5078e0008b8483af00045e041d580022eba0e2c001172906b60008bb8829f00043ab40db80022c5a036c00116bd012e398839c802300040368011177200b4025921f1c2a2ecc0cf80da815f0df4057858a81b71ef47378e2f13b616ac6bd404b800200445dc8b270f7a012c4ed406d80222c9c0008bb900da1ef203cc1971cdd012e00480da8023053c008804b00f1062639785e71c5d012e3de89db0d12344466c8195005a016c4ec8c8b13c2269402580130d36353c0d68f0b03d218ac0c489e31316041c33141ad8f7a276c004854b140e47845a9407980962c94008802d0f7a276c688805b19b2053c03c88d30bd208ec58d4079964a1a243de89db1a2233640ca89d9191627844d281e90c563c0473781e3163500460a78ca30026152c016804b16522e9c0d68a4319b224544fb8f0b0cae249c32689c111aa22cc6888b0f0f7a278c4c589d91916278467187b103da48cc00882951562287453482a900f21fa421a41ad805a012c5948ba714861ef44ed89d919b2002448a8f0b13ee2d5c32689c109ce322c31190930ba60aa444141958e621fb413986a8816b1ef44ec8c8b13c226944ed807d0712311203eccd9114e1a246a7869b14c620e401c404b829e012c0ca87bd13b601f4004930c80fb00b43de89db002601f400487e1169501f63de89db1a22016c4ec8c8b13c22694411807d016a1a246a781c50b2633644fb8183037619145318681084a17da078c8230eea1e943d3852b014502d63de89db00121f845ab407d8f7a276c4f08ce313b2322c688805b016a1a244d28d4f001203c44ed8d1100b627644448c8b13c2269425b86890a7e2534169807c816b152c58781ed14d212dc0d680b4832b012c0ca8504839f0a348994195805a2ca43de89d915fa2f7c596804b01662c640ca8b1d0026164c20181c58eea05920dad34b00ed05964118164832b053c0168b2924aa2cb402586ff00262c8458e8afd0f7a27644ed8d11032a31e4219882315fa222450f859f15c239a491384571df621942fb81978c3e403a0cac7bd13b227844d28c8b1a9e276c6888ef71112079441189a5087e1a6c66c8a1f032a25345708a1902da298c35283890fd9065629f85410a8617dc3eb900f107e35220b6c7b505ba39f442c86d30dce3bec49f87d7094a10a2025c14f005a1954009854b0096067c70a87bd1562276c50d8a071621012e0cf802d16522cac57e8f950f7a47d4737804b13b62764107820b1a2233644318c8b22fe27543f68c1d100e0d8449e40e3835645943028741058a054c0718a490ee905960d5919b02a714cc1db81aa829f00040168bc10d122c5c59887bd0b82276c4f089d91a220c3c4d28c8b029e000437f8bc1162e45ec63c84d5166219a40008a5302a6) (ReplayFast.packedGroup 6 0x5bc5c64059804e1bdc0058c4110460d7402c87bf13b627844ec8cd9134a322c81687230a1a28b45c78157160d009e73480270b32310437b8533104612442878467054a005c161808280b30d7410c404f809e0d5c02780630012001c1e481dd022a0e1416780111882019c09781d90bb2026a027c04f002a013c58e80591696013e0318009000e013c50f81f516522c6c0618b1f00f62c84033c1bb104614cc033407b8a7217649d887bf22e2237c4ed85d119ad013e0318007001200440278c4100b206ec411853300ce071431782cf03220e041c18823037614cc03381c503ae3a0c0f1821d00f6079c37f80dd01b632ac3e085d713b62764316830f1286222449a8df710b631942514191904606ec2998067038a1bdc0f1807b03ce1cec6fa8e66809f01b4061804e82df084c3df40678c8a1664342406380c60f240088007001204540ee8385059e042437b8c41025e17641ab800b069e023c002819d0d2216c2031c0070022018c2e6800900ce07d462081e30a723cac0f34067800e018c2e680671652088c0088b1b143e1bdc2e6800b1656041e3de8e2f1b3227844ec8389134a322c74085b280cf01640088b4b0dee002c0c8404f944e013c5a6406380ce018c003801118821bdc004800b00f62c847ca832880f7182c03d82cf00b208740eb81c503ce078c12a820f0c5e037434891a902de24746ed845b07060e044b785ad107101ee5a7913f0651018e0038011004e2c740088007020e009e2cc853310463ee433e81bd04561d64161815a8013139c03181150022009c003800903ba0f241c282cf010201a40ec812f00f6173404dc95b021901ee320809b06ad002603181150022009c4e981dd0792002447586e9107607648d8831525660432031c4e7004e001c03d8063163a2c6c008820316561efc4ed89d9192a33640348889191607d40af8b21143e2c7c30a93b11ac2264473e8173107240e2031c0110caa15c457087bf13b2322c5ef824d00c62c72126cb1b1a422c641df90e1185901ee0038027049a0054003802700f60936008817d90461ba429980951ad2005c0dd86410d0617f409d875919fd018e3748d290c7a00dc9e3817d0376044475d806284071ba45fc873b25f2080a013c4e7004d089620c859c81ab03545b64219960a09345bf40d58d22353c009402781e2001c00880d5022a04bc1e4835703ba0e140848179031e07641a785370d22009c0b740d5843203c40038067002203540fa81d7051a01b40c7820f0d2249920c7c8230dee14cc39d800b02b606ec32082c50449035641180110dee14cc6518c9519b2035450f8b1f16522c6c59086150f7e26444ec8c8b111239f4740817304ca057c09d8b2b001606ec320868281ab00249228b57144e2d3c5a687bf01aa2ccc0c788230dee14cc39d800b0d7606ec32083d32562089609d86828433086458e81070433001c0bc801083231efc0c7c9db13c2276400489a519162d5c580815716b105e6411863d153205e42fe875882f3208c31e8a9902b60b1409d40678f7e2c740338014820f01ec00a40f1800e030e620801080171cec0784007800e0d5c005800702f204bc29c83a90c4607742e9811501860044085834f0042041c6ea871f236a39ac16882d313d61da43b589fd093e015448c8809031e2342083c5390c4607741a780210e3e0f3c3868e6a8017001c005861c800f030c0088007164a075451d810702162ea40bc8b79043206445c482138426276a10cc7bf16f214e40ea85d91476276c4ec8cd919162f7c8168425153618ec10c861f071e2cf210cc33b216a228c24d86d4809f176429c87bf009e3882083c00703aa2c943df89db0012139c5a94007820e08740fa821902f2078c2e787bf0b8e001c0a64101a716040210cc1070016139c036410781861b0c08381610f7d041e273810683db2dfc0c38b8e820f05e4005801101861ba43618e1d169a08ec51387bf1a82042c4f182bb02c21c8c083898b05560e3a0bcc01100d2030a0b0c5d313c6262c68489d91916340c3118309100a02a4606843503a20c1c14d881482172fe44ef9046820f276c0048b33020e2d62061c10b0016030c08a8357025e0ea40ee85e307ce042405e834f004200146ea8c9713e227cc4f58957134626c4645902f2646255476a829d0c56211c14982cd20b9030e00580c316a61ef44f089d9134a322c3f082828187002c3df89e113b2269464580c304b2075c10c80da8187042c00582e30f7e276c64a8d0300221a742f18d4118f60ba406186191029030e4ed8cd90bc61fbc13b8c9518f60c3c34e8f0b02c2030c5dd8b0f15362bcc06e81792051030e4ed8c9519b2178c3f782e51e1609dc4ec8c8b13c6262c21a8c0d0d3a07b4061822505790bae0ab8ade85d31efc4ed8cd90bc61fbc6a0827713b2322c4f1898b086a303464a8c7b13c22694671800b16024b2458d81571e1629d426a915f0aaa15743d880dd05d2290440e42e396fa2d3458287bd13c227644d28c8b02ae3b220b0c6ff14ea135438b855481ab1efc4ec8889191639f44ed8cd901aa0c3c0b090fd1a7a05ca109cc950bb2365c53940c393b633646ea85e30fde09dc4ec8c8b13c6262c21a8c0d192a31ec4318bf505ca084c15e86910ec644e44e681070186211c29d8935053a36a215ecc7b0bc629d45a184d522be)))) (q (q (q (ReplayFast.packedGroup 6 0x2e432a80890d36054c0ed41f5800e166420189f90885076e003834d16b608bc6ec8e690222078463c84330b3227e49134153816a049e0aa80cb8f7a276c688868919b206544ec8e2f0fda45fc1c48aab086e18b49ac80ca81db042c3de89e31316276464589e1134a276c66c8b57169a2d4c11d8b55087e37544aa8d9901da303436a40898112054c0eb806d01b6049c0e3c20518ae02ca093c051002a007e41180070b263334201801f278e0f44321893b2522138c30281f72491007e0038c05069a164c666909d278601d400f84e3024e08aa0a9c1530f7a276c68889d9191602240fa81db0b2617dc2b38433038e2d2a0fac1530f7a276c688805b13b22f7c64580890ae207fc0fa803903922c3c5a08de315160b545ee880b1c8a18cc8708307041203dc103c6e71fee1f5a0facb5b00ce07d20ffc9d91916276c68885930bee159c21981c713c2269425b8fd882a702240e1815303b7076c5a54153800e02240e1859308061ef44ed8ccd069a07d40ff8bb1177a133c4118153177507fe00387bd13b2322c4ed8d1100b6164c66680b5176a208c60281ff07724f1c40386430ec2487c1f7868483ff001c5da834d278607e603a80d083eb001c4ec8c8b13c226942c98ccd16b62d5c580882302ae2d640a9cce10eea054a0e1c5930bee15a40e1856683b728ac5b580b516d1072601c80b518ea2cfc83182d5077e202c006869307d9071e25b819f1c2a4ad4353921f17b9070e31e84030886497428484b71d2e12ac21740898ae202e402f81290f7a276c688805b13b22f7c64589e1134a02245d88b0d01662cfa044ccd9114e02245d38b411bc606244698f0105aa43843148a76811333644538041161602cc59e405f843a075c03681ad03aa081411c868905aa08543de89db13b223f46458bdf1976201c68091391e02202c72280890d9200341f688cf1126332c02f905b229506d605a8ba70c46378a0d4c5ff083906468708aa0827b057475f412996ae289c5998b5316aa1a243de89db13c227646818d1119b2269464581951a9e3c0c53185e9154a04a425b40b98ae202e4036800701b6075c0d687bd13c226944ec8c8b087e075478086891a9e1b8449889db1286344410e80150322095425b862319760ee484e82071d5e4e5409e845d22fe1aac349841f04ea0db425641918f7a276464591f5100e045610383b909bd02e63de89db1a22016c4ec8c8b13c22694681830b022a061c05c8191034f042c5d2819b8ba613da0c8c0b502c22e9a0c3c17b0287001c688805b19b20d3425b819f1c2a2a940a187ed17622e945d98389070e353c2f381c882f72d5c580816f82ae0ada0a1c00719b234442678bbb17520654020411596d628ac5b48b4b16ce1eec4ed89e113b233644d28c8b114e0102085c2e1000d00b62fc8745042d001e0038045000e00b40284039878600e2073cb9115ee051c5a24083932203ea016c0070c4e039c0168007165a482457b84e7010601a45c041019672061c59b40e7800e039c02840838a72020a073c007177a2cb438787bd13b2322c4f089a51626039c1ae815725e503c631c8fec81cf2d6c0e38b1281bb17643f589eb123216e205cc1a116a5001e003850b1e32070c08a406f80fa013e1c4806e808333644698f0103d1003e2e98b788013118c78b400781720d7400380f1009e01043618009001e077408a810d025e07645228314801f182c06e87bf0b0618bc4ed89d91286322c4448c3301be39f489980a9226e3bec007884702021b9a003c0f1009e002400380dd06b60d5c90e917113b20ee444481a881bb182c0ec81c516422bac5ba80838bb2388a008d1710389001e00880070082208c06a81bb0106042c1e980990dd246645249195058a01dc0a181170442076c3c7901e8107001c00880410106002206ac6e904d902e600880410012042c154409d8eb206d2046c08d145a2f745a7408384060aa202cc00b0551013e02783570022001c0208009009e016458e87bf13b6278c684927b0106005202cc6e909b2164c6c78059012e19142c581a703363a4408580b904fe07e48b2831700ee0aa40bd809c81731ba47ed80b90f35016637485931b1e34a44e9801725a64cac08582a900b21d643a680e7062d01663749325264e1b7c8de8fdb0f5207fc14586790139013e00380410022019c41186e91a52005c689932b1ad211dc80a404180b2013c00480f1025e045408680dd0fc207748888953183614e408483a7069e023c0028691183e246c389838b071a0b44020408381062d82061c11107ae0cb204fc7231c5d026e5738b030136382c18589e113b2269464580d481372c0c59a8b6d05ce1f02031c4170dad016602c8b6b00b2013c3de835d13c227644d28c8b1606055c71c4059809e0024003801100c607d4594809b00b1020e64a86212221018e0038823009e002400885330dee310403181d7004e071431780830e7607c43b087c113b6276464a8e4b08ae4cfc21982308107004401381c50c5e31040f1853903ae087412a820f01b60ffc3e0809f13c2276422d8459134a322c44489710572203a013c067004d018e00380111882013c004808300ce018c04dc00700ce0044411835d01361efc4ed8cd9205a1c8c0f887e1237d026e620882316ea0864317873b1ce207c2041cc41004e0164031ca4316fa) (ReplayFast.packedGroup 6 0xb541df880b06f63a140c54043800e0d347a785b48053042c00c87bd00f2276c5a78c9519b200a45a693b1010a1acc0219114810b1ef40148b5b05762d4c4ec8c8b13c226945ab8b0102ae063c5ac4029805207bc5ad4079944e1ef44ed8c9519b201e45a680850bb24454816853904ee064426a8e7a810b1ef44ec8c8b13c226940bd4079800e1ef44f089a5003201e45a98593199a35e45ad800700ea2ad41d081fd0eb20b147ec917d04ae020e04883dc80f3042c3de8d03144e066c02fc00708a21b4425381a900832abc2e6809e805331045ad40198032005400c8b6900322dac00c87bd13b2322c34489e1134a353c21f89db1a2233640ca805b13c6342434d88fd0052017c05a804101961c945b180f10dce07a446483891b32059c0ae816315ce04ac07c80790f6a15dc96a8379039a34c203cc88911fa1a244a6891703a621641bb86cd100615e202fcb4b0033017c0d681d70d1200a40e2806d043a00640f1828d0f82276c4f089d91a2225346458889122e1a244d290f705ba39f48b08e8102ea101c0b6401980be06b40eb86890052071403687bd13b627844ec8943134a322c6a7808300f214fc3179133145a253412a80510382208c2e6801880f300a402f81ad03ae1ef44ec89db1286322c34489e1134a353c04180510bee208c25b825500f1020e0e2806d191603c40eb8e81111206b4344821d03aa099c0d89003096e14fc77d8fef122e1164060405f80be020c5d88b55167e0b541df80f31619020e02f8029010604a4041808500be00a434487bd13b627844ec8d11192a33644d28c8b00b6065421f80b501d9020e042805f0052020c5ab8b41171a2df408182d5077e1efc8c389d90d16117a041c08500be00a434487bd13b627844ec8d11192a336447e89a51916016c0ca843f1a9e020c32a80ed01f603c453183891a861fbc09e8b3681db2d3c5999245169a040c0bb40838f7a276464589e1134a10fc4ed8d110d1233640ca805b192a00a407680410105021602f8029010a049c094cb57168213045c641278052017c04287bd13b62764688888900b602d40a5408580be00a40428b5716822e3457980898f7e2f849594085811217dc32a805f0f7a276c4f18d110d36342402d8127010903ee0698b38810b00a45ad8b4f16662b942cf80850ad206bc0678a0a8173001c2cf81ca8113017c01481290f7e2764645921700521efc4ec8c8b0126276c66c88a713c226941f28763096e01045d4405f8052017c5d88b55171628fc0448b7b0f7e01ec29b89db13b233646458d431d0203ec0af84b717650226014805f0112001c5c580b90c5e0d347a78e6f0ec2487c5da8ce1104630143999165003102e60858b8b0c5e28fc5d285d30f7e340c40a40898052017c5c58b55176202243df89db13b233646458e81006a03c4369897d02a602e45da41538772076a05cc0070caa152c1a68155278638bc3f684c3071217ba044c02917162e9478384b7243d017e014805f0112001c5c6834d0f7a276c4ec84cf01bd0226003834d0f7a276c26784b71775017e3de89db1a22016c02f87bd13b633646888689032a27844d289d91916010434d815281072e245bc8f490105017e003834d00522d5c5a786890f7a276c4f089d9099e2694645888916b210fc87b830b15ca073c25b402980be00a45b4805f00522dac05c805f00522d2c2b887bd13b627844ec8d1119b226946458bdf00b6229c0e4804101a62cd202fc0b9011215c40eb806d035a017c0f182050d12195416a87bd13b627644a6853901a500a605c857102e219540148bb116aa28fc59f87bf13b627646458bdf0392034e1df82d519162f7c0698a88805305c432a80b9011215c40c48a4316ae2df43df89db13b2325466c81b5114e00a453941b596ae2d041df82d519162f7c6f180d3a1c23404069418982e2195405c80890ae21a243de89db13c22764688869b134a322c5ef805b087e353c0da80b5037e062496d8478831319543de89db1a22016c34d80b50312032a0dfcb3707e60b5428f41b5821634443448cd9032a016c64a817101122d6c5a68191031238bc3f685ed11ed06460859115037e44420c4c0070c7a067c41185990a66019c0d5868503fe10041f14171821602e404487bf13b627644f18cd919162f7c4c5818917622e945aa8a3f167e418c5bd92011d023c0c4aa82d5101639143b187ef066622540b841898f7e278c4c589d917be322c4ed8cd9017202240da8b57174e2d045be88a70bc6234c7818189086a0b540c841b58f7e27645ef8c8b13c226944ed8cd91a2202e404485710d120f9421f81951a9e03b40da8041167a370c16a80d3a20621aa05cc0d30112078c03680b9002a014400381d7035a1a243de89e1134a27646458d4f1d02276c64a8d11043a166403381f513f214e401c83ab0dce39a491384330d5645fc95082750c99034e0698b6901a62dac05c86550f7a276c688869b00b6054c5a580d3817202240698b5516f62ec43de89d919163a044ed8cd9192a085c81681f4842f2ec40aa911518ea14e401c85d907120e1c2aa84d52625076e25b91391765034e04480b903b62d5c5be87bd13b6336445387bd13b632544ec8a4315e607d4014c5390bb2444448b80d30051084e0038c0510460d3420881ff8e46067c3ba87aa83b71ef44ed8d1100b6)) (q (ReplayFast.packedGroup 6 0x6434e86ff00b22d2c5158b61051e14e46cc8e2f0f7a0e1c1c489db13b2340c53a8c8b131231d401c8e8102720d9c02986e080b33f3c00c403580062dba014c00316d601c401487bd13b6325404184b70f7a276464589e1134a276c4318cd9192a016432a80290006017c5b69295006a1d8c3488855227218e45b0905105421b4c13c8991127e16cc250871280e3016432a8571096e017e00187bd13c227644d28c8b252a2db434888552272353c0db4059896e000c5b580290f7a278c684927b16962d9c5b68b610bc6041a014c02904d60062014c00316d6000c02f87bf13b2322c8928763096e2db2001c00300520142016c2b103a900a6001806d03ae036c0e3800303ae00a400c802d00e6078c0ea849d0ec60ac2016c0191882000c06d802900da075c0ea8623005a08140598e2b151100b602180188053000c028800300da075c06d81c70032000c036807303ae036c12289e113b226946458bdf016608140eb84b704aa083c403811510a9000e014800300b200b403887bf13b22d1464583bf0d3d01c6016807900b2000c014801900e21efc4ed8c9501062ef45c8807b170101c6003834d1e9e07e455a402d80b200a401687bf13b22f7c5de8b4501662c4a016c07900b200b40de87bf13b2322c25b800700e20d3493383b925c6469c84e402d800e0064014800300b201e455a85f904d600b4944809d0e46138433a80070a1203bc17c90f2813b001c296844f005a17e4135934709de12bc45a80b12512499c1e187bf13b6278464a89a501062e445de8b1317863f440ba407980b21efc4f18d031a1201e45d5830903a2027a03cc0030f7e27646458059096e094202cc0030052006434e8079016a0164305809d0f7e276c4ec8c9519b2322c5ef80830072023409585d91a8640b488a8555070e135453a87690011027603980b48107158c5174073800e30141a686f71cd2020c03983a31f464f0c22293c708c21232041c0071cd21bdc60288230eb22ad40f8815b089e0b0c24681230765016600380190f7e276464580a3011a1d8404e81bd074603ac30491570ada112c041835f00b1027600388230eb2034c22991a5013a01dc04182c504ae0aa2069c0070eb24d1c35f81fd22ca01dc2b68531012213bc25882a88147001c411834d180a3d3c3ac8ab508a618149a3856d09de024425486bf278e0bf4206840b0376028a05ac7bf13b2340c6458507077e02b459e8a23013d020e003845308961ad40414079800602d401487bd13b201e432a80fb10462f7c64589db19b20064620818f0a6604ac28e8d432762358406987610a1a04743918759058638bc0de85fd1b7e04b41d640d3900e2f7441c815f168501e600187bd13b2322c05a921713c6342403c8028816b006405a8049809203060038823069a01cc0de85fd2786092c9e34049800e39a425b86f7180a208c3ac8ab502b607c42fc844f0586012427785110f1102d600c8003015b010c006c6f706a239a41ec80071cd21bdc1a691a5156a3e8c2228493015a03b435c4009870e18b453a85d106c5000e2b880290f7a276c4ec8c8b17be03040698039016a00247698633168a0b541df8bdd21c23914006926717021b8400180f70dfe14e40dc83068013006401487bd13b2322c06080d3016a04f41548007069a3a2c003834d0b32100c7348ad313f211140048589091611b42588e030cde4f1c68c413d841a04f41dc8127077e3b4c3118b3c824f001c1a68127156a01d484e8cb702223a6c74f413d99762eaa05ac0d301821ef44f18d0913b22f7c4ed8cd90052006405a81031cd204ac6a185d9222a40b429c8387027a1c8c41186f70b3214cc0ad81f109220b0c1d9413d8d3a1bfc93d8c8d1cf504ae5be83f324a1002e37b80670015040e003834d180a3a2c1178dd915a60444154873b00161dd435a926908da028a05ac9e31a1227645ef89db19b232546818571020604ac0e880b48257276464580390612003459e4103800e0d347458ad3020649ec1d1809f21e64d5c5bc4103800e49ec04f90c916f23ac487940d38f7a27642b8802902061954069812b03ea2d12095c10302f20062094c0070c7a0d34602822f1bb23a2c56981fd027636fc55a8c63095e1422081c7bd13b2322c4f089a5020604a425b92528253001c25b92670772488c84e4127800e0d3403883a3244a0b22081c0c10f7a27645ef8c8b13b63364014801901e6040c5218ba716fa378c5a088d31e02350431482d517ba438436a8a9b060d040e00c802901e61ef44f18d0900f349ec25b87bd13b2322c7408bdf13b6336427d88d300f100364ec8bdf1916276c1df800d17b903e6180800680f33c044aa86e719f223240bf807901662d0a079c007069a1bdc56e8e6915a61114231800923321ae424684b5234a03b63ce82a28183001c3de801900be03042c98ccd1af2010603a800708a21b4402084a68197001c2c98ccd1af201d455a83a103fa208c3ac82c522fa0a4411683dd03be2abc1158a510aca24ec4ce879e81832764645801901820694003834d1e9e2ad400386d109da1842060c01913c634244ec8bdf1a0600a493d8085016b027c59e91751015027e085819a810b001c1a68f4f156a1d6403a8453268e2b4c32382a9096211b45f693c72139017e02f801880f327645ef89db11fa336497b8aff031a) (ReplayFast.packedGroup 6 0x2441bf85cd0996491c05c84b500bd0346003834d1e9e070c6c981a9041a3d1c8d2934f249101e601580030d861bfc03c80fb01a21efc0c9802b000611ac4ec8bdf1916000c0768b5a81a303ec03c802b000639a43de89d9111203a407380070b3e11ac6c98c370842154c1158645199a034496284b90efe094a074c02b0f7a276403f8b5b0b2a03a45a240bb8b3e02ea07dc00300561efc4ec807902021954040809d813a022607d8af701122d12080c00300561efc4ec8bdf19162d6c03f846b01db2b245a2409d80562d6a049c7bf13c6342493d89d919162d6c04e808a80f301643df89e31a1249ec03c84b6811b1bb436e937280f300ac3df8d030dfe000c36180790672064a02cc007000639a41a6802b00d21ef425b8059011a167c18e80b9245a459430280910aca0e849248465091619e433d934e811b278c6848d0324f601e604f8baa80b330dc19c811118120d4a026c4311c5d00ae01580590a66000c03c804d01261c8c73483590f7e3c6c4ed837f19b21fac0768b6d021e0404046410f800e1bc43ac856f1f4503b601580930e4601343df89db19b21fac14784b68127000c015805901da0aa4049410199b20a3c94c4093800e00ac001804d0f7e2764645807906b239a402c80ed0a661bc40408093233203d42b78add1e6201dc09d81490c3e4e1c28440f5a5c2001a049c19f0f7e276c5b68cd901261faa076c5330de21dcc64f82bf01ea4c9c66a408d8056000c02680590102024a026c00300b200ac03c808d0552001c29986f10b3e17dc66680b90ace03440fb8359009a113421590870c820a1c9eb408d800e14cc378808d193e0c84143828508550236003859f199a338203cc0070056016429980030de2137403c8e690f7e276c64a8cd9011a090497091990ade09b404a8077097603b4305828f0fd61c8c73984330aaa2d82076c13b0c820512046c02b0006016403c87bf13b6336426e808d033e4a641478b6d01273c6c0b487bf13b6325404189d91916218c5a5838716c62d84078853702e602a43b58247027d023603c85330de21dcc15f8de5096e0a3c3f58723193e03d466a40798b3e01e473484690552167c29986f10bee013405c8641265501e600385330de2167c2448a3904da088405c809126c6459467092e5193d00ae003800300b201e42428823014a14cc37887bf13b6276466c8c8b00564b848cc8e6900ee15bc04687230fd617346df861f012617641f988088127001c37892e1233201dc0de882301aa092c4e9801705860472046c0070de24b848cc8077234a3e8c0de882303e244d47ed876103f60bec0878181011a04ea015c00300b201e441180a50f7e276c66c89d9191600ac4f18d0924f612140cf8aa51e3617340b48e6901260e1c06c818301aa17642ee8b7f0c5a228c04640d98de2274c89a8ec7044e0b0c1628077002e13ac29240d5904606ec32089d08127042c5a68b4f16b22c045aa93b113ca07ac47b402b904602943b984b700561c8c67087eb037a17342ec89d1169a0e6c59b407980b2000c03c807b800e0d3406a919904b501e641180a501a6067c78d837f000e1bc41a68ad5018e0c042cb8c6f0ae5016603c805902a201ec03c805902a2161c0014059800e01e410580030de2016404987bf13b6276466c8c8b23fa1c8c06c92311ce64b849858477224a1d849aa40d98de21dcc15f8de50f4e1e94163852f04fa36e2049c05900f701e410580030de211ac86687bf13b6336491891fd0e460ab4209405980f2082c00180690b0e1efc4ed89d913c633646458d091316016493d807b2532067c3f68b6d02d22d2c1c38b67099a44942f380a90ed2233203dc0070de21dcc51c82bf1bca088423291c5012211f423b856a80f3000c378807901da1efc4ed89d913c633646458bdf1112342493d811f00f6022c04e80d9020204ac16a8b8925522e3c04990db11462a7a06cc6f10ee62fe4823873b02460abc06c916b08ee0a5204ec7bf013a04ae044810182022cf208fc00700f2000c07686f108d64334083883b1a5246643718d131bf246943bb878b0f1e11ea083c7bf13b633640018aa5047600bc76740ed81660034075c00701660d44378834d15aa39a4234893281a7001c378834d15aa0afc04a826d08ca02d602385968167001c37880b1869a2b5423580071a521ce203cc0030de201a403c85870f7e27644f18c8b17be2224684927b00f6022c04e8089000601a403c85870f7e278c684927b0de227646458bdf111201ec04e808b1316278467189db19b21b0c59e8b3f223e229c049891511a602a4466864d1a2a140c45988d50afe0b0408f8f8515fd02763df89d917be322c4ed8cd917122e2c59c8911114e3c0448a88d3077e4384326836e81172bbc5718cf315d501ee57292dd16662d3c4028e071e9a1d8422b86e5142901e600380690de201c41bf91a51e3614bc391819f0ee60ff2038c0070de20d3456a8069248e025402fc201050a0a8a02cc0030b0e1efc4f18d0924f627644448c8b13b633640348ae515e22bbc57580f1114e2454469808b1e0e18b44518af480a71ef466d928a806b032c0e2402980362ba200cc00716aa133c5ac40038032000c00a4019806a000c5b580290006014c00c8b4b14562db4147810680330064029802900062db43b182b118822d9a029c0290006))) (q (q (ReplayFast.packedGroup 6 0x1a037d0a1000d01b665b800680c30d34003405f8606001a027c393000d011e0fe8006807f07ec0034039992a33640c8402f8fc2000a004c4e7000700240178002806f2c141a48ae88067164c6bc402fa2922bda004c0091e96000a006c2050682079a004c00326b60024006807b0012000c19a800d0057007418e8e69000e034c06c809907a6165c9e1804708821194526401d800e007c01980990ef211cc32180371bd2017a006c03f0056003400180290056002401f8003066a0c7401c87bb13b6276415d802f19b2322c0278d010039013e00383b9018e32da015c0070012000c19a8f4f0056136455a402b8056000a01fc009000601fc374802b807200a400387bb13b600ac19a802f099e12dc8e58b10801300249ad80028013000c004802983ce0d2406d40119a22300400840258d123a3c22d8459002225844d089fd0af645746a3880e80233444431894d0d4e1c4c16e82db064900260018f4b000639a4008803f00120cd403980190f76276c4f089d91a2233644d28c8b00b600a41a48b0f161a01bc5804019800e30142cf801922ca18141d093c3249243cc9e381f70aca4df40484019800e208c80780b9004a3ccc2a991a524be43ca008c0031e96000c19a800900e6019400c801100570b7c5864019800e030441182c3058a013c09d807713a203541fd8017095600aa008c10b00ca1eec4ed8d1100b627646458cd9192a208c32a8003066a084c20887eb0fda17340b4837f0022102c9ac85eb07720f449e38807009e018470a8019251e06544a6891706920b740704065800e17dc2cf80b90ace15a4226925e809f18fc1d6403f80063d2c0048003066a007c0fa81030003001c734801f0b32019c4fc9227007e000427491a5054a02fc032403f800e166403389f91cd2489c4118a99127608ac9e38f8127861104569401180b62a0c05b400f8c7a208c2fb8a988013000c7a5800f001202b4008402f9a060c24691809e80231eec4ed89e113b2340c68889a51916016c04f8cd9174a2d4c027802e8013003c00180110d3a010c3dd89db13b233646458039057612dc0f6821f00120d2414b8b0e8013276c64a808313b2322c66c88d31e0200fc31286292552002201fc9d9191602ac40285e3262d00463dd89db13c226944ec8c8b030d003e001800f1e9500263f580090fdd003e0038003002200fc042800f00721eec4ed8d0319b21fbc1bf90f3019e07cc517809e809b1bdc768403f8f76276c688805b1a06027c01c4011802203cc3dd89db13c227644d28c8b0285007625b801c80732c2c1a48aee805f01f45d3402ba076142200ec19f11a62a943f685e31ae2179c1c38f01145e024a008c0030a262d4c5ab830b16021eec4f089d903422694645816e800700ac028802b002a00ac008800300d2078c036821d0d86036c0f38e0b13b627646458bdf003a00e429c808d040a08e416a804d018a4e2c68090e1040d00760be81d5003a08146798bdd0d7a071200ec17d00d202cc006401180560054015808b03c606b40368003005e00fc00e8239090a004200ec1e3043a034c26e820f038a007406d403f8a7206b40ea86230b9e1efc45a85c713b632ec345894303822532017c1e3035a08740178655096e02041078289038a0a343df918713b20b6c6458d6101e20e7c41f90390dcd00be0f181ad0f7e276c4ec89e31316025c102802f007d025e64581d5035a087418580d3051202cc0e282670236349a049c62d10720d8a045c02b0006022c39187bd13b2322c04a81d5012632ec0388238812b208c0524093805606b43de89d917be322c4ed8d110a9601b400186c303aa3c04038820504720b540268cf31c8a079c6808f8b21c22a5407b841b0d921522038c0070de20d342c38071063a39a48d2826d012a136c05a408b805601b400181850115023606982a88117022c10290210c3e364c133408b800e1bc41a6858700e20c74734922d234a136c04840898e562f0a03fc0b1000d01e62ef91e680bf031c003834d065e32dc2c883d31c1901660b08b78801f1764007404d85aa04c2015c02b16de000c02c806900f2017c391802b0099016603c805f0e4600ac026805900f2017c391802b00061ef40748e2f13b21734444830501cd0166015805f029e01e43918e2f0bb201645c0407980be1c8c015800300fe12dc0a7826f01121efc78d89db06fe33643f5808b092e01e2045c487000d0226003814f0dda09bc391834d0d6e2b5455a8273273a1efc4ed8cd90fda0dfc879927f1cd214942cb4079811219543df89d9005601e2044c7bf13b2322c11d92a90256022a03fc05f0056000c03484b7029d01e60448b5a80bf00ac001807900be1efc4ed8c9519b201fc5c085390bb22a942aa843326e501fe003805f00f200ac001807f011a1bb49b986bb089e11140fe81fb00ee41040a480cd092e046404b897717f5023601587bf13b202340498655013902360018081020d01fe0038003069a02340038003005601e402f87bf13b633644ec807f069a067c552928b02d200641c38bb51702493c5e186011f16245c16e85a080ff0204106807f0dda46ec093407f84c22a9202fc079055201e40018069033e00ac02f80d100fe167c2fb856708661802068c0070b2a044c3e381ca80bf001c03c800300d2067c015834d01a20c7491680531c5e) (ReplayFast.packedGroup 6 0x266448c8f01101230a40e0805b0dc10046001800700120414398872f002227f45018cd91316234c043804a8023001c004872f0e623c0440488c50cda20e44fa81b31dfd003e0018007069e00146e9400d89ce000c007812f001a042408286890792004418a823d077e0f9c108801303b214dc00ac6fb1e7d004e001810904220efc009834f000a1bec7534013800604141df8689021a2fbc47789a51c621d8441185330356219c09d40118012000c00383c9001e04bc0068109020a1a2403084b7069e023c00283e703ea076429b80250c7218dc00889a113fa249442a9051139617c449b82dd089232644d7806b1839003e2738003001a003c0ec810d0bee208c08483c900ca0c5411e84b7069e065c2af89ff11da1ac41f3400d89ce000c006823d062a0f241d4810907ce043400180070012041410a8211077e0cf45f78e2d11d623b43b68d1119b227fc77b891511a63c0453b400d80060f2400180070212041403084b7069e001404689a113fa457408a91388013000c1d3400783ba000e0038051000e006c009800d0f8227644448015001a08140f381e3043a000c1ae87e1041e00240a3814d038a12140ea4015800e0244009c0070026006c01380148037006c03480128037001c00a800700a2001c009802901b6075c004801b040a0844017825504f600b43178034803700240038013000600a4051802d0fc20952003c0130036001c7a5802726b5001e00d80130006007400480071e964d6c0178022800f006c9ad801b001200742a5801300063d2c1e58007005e0a0200ec01b00263d2c021935a803700e400e800900362d8200ec0090072007401b40278006013c030807d016202140b58d2a803b00e400e80030026002401786c30f7a2764444801b00b200fc0138030807f1ba407a8003009e01841e580b1010a03bc08b4039802601a400e4023809e01841e5807d016202940238d2b233a00fc8d7927f04be10241be8199004500c65ba8ae9028e2cda00ec7bd13b2322c0018039005e49e400e84271721007601780390f7a276c66c8c9500060d74004803100822e042ec8539222a40b400e843d0112020a020c013007200bc3de89d91916002411a8bab008201ba01bc01b170100ce05880850451001e0178003009e018403e80b100da02fc07c8037008e02cc01991a7007e02dc003820d136d00e6017803900a501be2c980970065011e03a804700dd014e001835d01362daa01cc0030072139c00dc7bd13c6342493d89db19b23254001835d0bb214e488a801b1c5e221c9db84d5010500e600980030f7a278c68489d9111249ec017803700a6139c040803918820342040c013005e00dc02980a30159014e3de8013005e00dc4f089a50196010c00483df0f7a278c684927b0073340c04f403193b2322c4f089a500060d7457982eb15e9007629c8370802700c400a803100a200c400980390006014c00480290f7a27644448081040a00740308d2b063a024a040c03103ce051c24281c480a700c4017820f03ce00e40f1821d00060d740ea824513c6262c00482b30c4605342e781248027000c02780310072075c029802f041e095400980bb00c20f2c03e809900be01d49518080817700c4048c02f001a1f044f089a5047d004e01881ad0d1200e40f1821d00060d740ea824513b627844ec89a51916353c8ae8ed52272004c315831080a700c402840398062014401880150012014c018802f0512083c06d80290176081404a8031035a079c10e81d500721ef431180e5080a276c4ec89e31a22250c4c590bb012102ee00180c30175024614c876b078e1b84420869500b70794436891a80a7014c018801480a70024018802f03ce095401c80db00a608fc4d289e11c15014e734801f0033018400c4039806239d40ea4031806200e43dd89db19b200bc5528431001100e6004803900a602ec0484053801200bc0cf803100060d749ad87bd1c5e014c4ed85df0bba3444525805a8177000c0278061014a0f2c695883518e500e6004802f033e00c401c80030176030c7a58e2f0b9a174c1828baa81770024017819f006200e410d935b1c5e17342e98bab0b26159c04b8d37090602ea061c04f00fa018405283cb1a56030c41a837d018a0322048c0311e961ef44ec888901cd00c6017819f0062000c1ae935b0f7a38bc4ed8d1119b2311c3f681690012177402dcb0316d2016c5b6403180060d7404887bb13b6344466c802f033e2a944f68c4702d2002401885dd16f62dfc02d8b04803b018400e409180720254017819f00060d743dd89ed13b6340c6888cd9188e2a940b484e71dc2177406681a71752016e14c8090807300240178e15033e000c1ae87bb13da276c6888cd910c6016c55285dd0bbe00e201bc00306ba00dc10c8b7c8097012c37340d19eb6098a066c09f1615031e41180e280631eec4ed8cd90bb200c43f54039812206541348bb11766487c99140318a721764001835d0f76337473d89db04ee00c426a8038800f093c00340c5897e001a060c1cb000d02fe84e80068173042c40a40b78546001a05ac10b141102ce55a8006816343cc00340ab9f46001a052d247000d0276290800681334f0c0034097999a001a049c0c7000d024608588f6811b133c003408ba34a001a042ce8b000d020e085889881033764003407d854e)) (q (ReplayFast.packedGroup 6 0x3748da80cf13e204cc4c389570cbe221c0d784331ce6048c3ac82a9072e0602007c0030002002c37480f500422fe42d785c4801b000c003800100161ba4002812f0bc6139c25b807f0792023c18a83bf0d7a325a005c00306ae000c0048007001e004c0ec862f001a002c18a8005025e176429c810500020054119810d223603fc6da8961059632544a1911d1cd244442c285b901b205644488a8c802b000c007801303b2002c18a83e7021a0c4c05e400d8006001c0098005092a0ea400581d9001a0c54097800f0bb214e408286170ce246d418f83c52236261c4fe805680270004242800700060ea4006800b062a0014097800f0bb214e40828001219a0d3c119916f079e188c38f89eb05b20b5c7a9876b0ed2322c24f8f0300a90036001800104e21dcc39181210006001c004800b04e2041439787310e4a0c54002812f001e176429c80010d860ea431180b512ae43340ec800d01be0d744f581908017000c0058356801f000c1ab8003021a0014097800f03b214dc0058315096e08cc1f3833d09ce0f2411e8920801f003c008c4850001003e00180070012001409783a90bc6002c18a810d001e076424a911b118202e2007c0070006002c002812f0752178c00090cd154a27ac645831508d61bc427383c917e62f72006c003000e14dc2f18315079208f415a8cf280170004030802b000a03ac0004005800201a40018357001600240038003000a003418a83a9020a1f841a7808f0466139c3118ee10e3e46d44f889eb0ed21dac4fe899912323c0c40486e10d2a247443683e703ca451a006c003000a0d5c0278061079634ac05284e7106a030c639400580060d5c002800b812a0002002c00306ae000c1f383a9079204340828005062a08f419e800d00164fb40ec400d800e002419e83bf0c462a244ff89fd11da336418c8dbb122a229c469820901ee18b432b886d11563e7a005c003021a0f9c18a833d07920efc11e8001096e000c00383150b2a044c06090950b9a0172002c0710003000c1ab80070006003400581d90c5e004404780050e3e0ea4084834f0d2200041f3800f025e176429c869d00e60c54108810d223625844b28c9512864e2c88e89a50aaa16b4031859c8017000c003800d0022023c0028109069e1a4400083e7001e04bc2ec85390016004c18a8cbd1d260b5c4d08c9519b2218c3f887150e2609a424c849f14ba4442009c04f00c201f401940118fc2002e0018357000e000c00783c9001a000400581d90c5e00440478005033a1c7c11e8073075100460018001001a003c00580110e760764317812f0a720f2437b80732332013404e8315047a022c03b83bf01560cd4644810c8017000c0038009001a003c097853907920004084800b069e023c00286910e3e0ea4081823d08fe035c48e89eb0c6a26bc03c833680170004006800f00160046001800700120ea409785d90dee048c2198013110d003e003800300220034000800f011e1c7c62083a88023000c002800f9f9e0002006c4e700060d5c001800d03b200440978537021212dc1a78005011e0f2400783a9002a0c5411e83bf1ebd005602480008023000c25b800500020f9c1e4810900860c5411e83bf042238b400186fa801b000c1ab84e70006003400083e702120f2425b834f011e001400783a902521be2007c0030012001c348812f0bc6375464b89f313d626c4645871512aa09241b5883f109a33ea006c003021a000402184e7000600041f38315067a042410883c9047a0efc7168fcf00090006001835700060424006801107ce0054097800103b218bc3f0834f021a003c18a8e931c4a446a007c04f00c201f402f82371a5500060068015001e00440018007001204bc29c8109020a0f9c1ae86890a66019c2cc8e690fc20d3c047800500020c547498cbd13420b5c68888631dee2a7438a8433086e122c01e8467119604d400b40158006001c0848105001a003c00883e706ba1a24086801503b214fc00c831504221f841a7808f000a3a4c65e89a113520b5c68888630ffe3bdc38a8141014e0f1c1aa40158006001c084810507ce013c4118689018e007c2c9834f011e001418a8e93134234444319147153a1c540f08433048603e42b39165085a02bc12e83eb0a563c8a008c003001a0f2400883e7002a001c00181d90c5e0424082812f0a721764344810d0db20074747845b0046006c46d82cb134a3f442d2402387824b04492401d8006001c004810903b218bc08285d90db214e4344876d0ede006c224891b059630bc4b7899501fa10e44688ef70db5006e00380030c5e176416e82db0b4a015489b81370142258200ac00307ce0034008812f0a720f240078109020a1a240008315077e084400a400180c20002008c0030792003c0068109020a1a24086801103b214fc1f38019062a08f40d140199cd20062008c003001e04341e48109020a1a2400f8315047a0efc1f38bef11de26947498e31069e1d840b2400f800e000c00681050752174c311800f0fc20042009c957013d0046006800307ce0ea4084810d0006001c00481050792188c2e9868900261c7c4028e550e621cbc4ff89fd0712268c4a18657124a3f44366886d091e0042009c003000e0f2431185d30eda1dbc0088003000e00243b7876d020a188c2e986891dc246d44f889eb13fa) (q (ReplayFast.packedGroup 2 0x8942db40018012002c0be800080230024000807b0015003e0088008801b002400580010fc2080a004c0030012001c002812f0752178c000800b0dd200340ec84950a6e37cc05c915312c2261c4ab80a91cfa25e401d88c4801b000c0038005025e0ea42f1800100161ba40068539053e188c0078ecb1baa) (ReplayFast.packedGroup 1 0x400180448003000c1ab80070006003c0ec80010c5e001409785d9002200341a783150a6e002c34e810d2236258464a89430d464e2c88e8dfd0b5a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h52 h56 h58 h59 h63 h64 h76 h84 h100 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3210 u122 122),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z894 u84 84),Z3884,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1630,Z2361⟩,⟨⟨(R u7 Z293 7),Z3427,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1091 70),Z3962,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1836 100),Z2484⟩,⟨⟨Z490,Z3594,Z490,Z490⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4034 u84 84),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1976 7),Z2701⟩,⟨⟨Z682,Z3756,Z682,Z682⟩,⟨Z1486,(R Z4119 u56 56),Z1486,Z1486⟩,(R Z2196 u59 59),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3309,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,Z3908,Z939,Z939⟩,(R u1 Z1655 1),Z2383⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3477,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1127 7),(R Z3980 u76 76),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1874 u5 5),Z2548⟩,⟨⟨Z533,Z3629,Z533,Z533⟩,⟨(R Z1348 u59 59),Z4053,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R (R Z2034 u36 36) u56 56),(R Z2749 u113 113)⟩,⟨⟨(R u71 Z723 71),Z3786,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1518,Z4137,Z1518,Z1518⟩,Z2261,Z2903⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3328,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z977 u52 52),Z3926,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u100 Z1720 100),Z2412⟩,⟨⟨(R u1 Z385 1),Z3512,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R (R Z1187 u32 32) u56 56),Z3998,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R Z1904 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z607,Z3675,Z607,Z607⟩,⟨Z1385,Z4071,Z1385,Z1385⟩,(R u57 Z2078 57),Z2783⟩,⟨⟨(R Z787 u76 76),Z3820,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨(R u63 Z1549 63),Z4156,(R u63 Z1549 63),(R u63 Z1549 63)⟩,(R u125 Z2305 125),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3382,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1055 u69 69),(R Z3944 u76 76),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1773 100),(R Z2459 u64 64)⟩,⟨⟨Z442,Z3566,Z442,Z442⟩,⟨Z1269,(R Z4016 u76 76),Z1269,Z1269⟩,(R u70 Z1941 70),(R Z2643 u113 113)⟩,⟨⟨(R u6 Z647 6),Z3718,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1430,(R Z4091 u32 32),Z1430,Z1430⟩,Z2156,Z2806⟩,⟨⟨Z845,Z3862,Z845,Z845⟩,Z1614,Z2340,(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z900,Z3896,Z900,Z900⟩,Z1634,Z2368⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3436,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1099 70),Z3966,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1846 100),(R u57 Z2490 57)⟩,⟨⟨Z500,Z3602,Z500,Z500⟩,⟨(R Z1321 u122 122),(R Z4039 u84 84),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1988 71),Z2707⟩,⟨⟨(R u7 Z694 7),Z3760,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1491,Z4124,Z1491,Z1491⟩,(R (R Z2217 u105 105) u123 123),(R Z2858 u127 127)⟩⟩,⟨⟨⟨Z35,(R Z3313 u127 127),Z35,Z35⟩,⟨(R Z948 u84 84),Z3912,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1661,(R u63 Z2390 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3486,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1142 71),Z3984,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1879,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z549 u44 44),Z3639,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1365,Z4057,Z1365,Z1365⟩,(R u100 Z2043 100),Z2760⟩,⟨⟨(R u71 Z730 71),Z3792,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1523,Z4142,Z1523,Z1523⟩,Z2276,Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3337,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1022,Z3930,Z1022,Z1022⟩,Z1725,Z2421⟩,⟨⟨(R u65 Z399 65),Z3519,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1212 u84 84),Z4002,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u6 Z1914 6),Z2610⟩,⟨⟨Z613,Z3691,Z613,Z613⟩,⟨Z1395,Z4075,Z1395,Z1395⟩,Z2086,Z2790⟩,⟨⟨(R u1 Z800 1),Z3830,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1555 u32 32),(R Z4162 u56 56),(R Z1555 u32 32),(R Z1555 u32 32)⟩,(R u125 Z2318 125),Z3097⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3388,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1065 6),Z3948,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1778 100),Z2464⟩,⟨⟨Z457,Z3572,Z457,Z457⟩,⟨Z1286,(R Z4021 u76 76),Z1286,Z1286⟩,(R u70 Z1949 70),Z2674⟩,⟨⟨(R u6 Z653 6),Z3724,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1436,(R Z4095 u32 32),Z1436,Z1436⟩,(R (R Z2166 u105 105) u122 122),(R u63 Z2820 63)⟩,⟨⟨Z856,Z3868,Z856,Z856⟩,Z1618,Z2345,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3301,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,Z3900,Z907,Z907⟩,Z1638,Z2374⟩,⟨⟨(R u71 Z308 71),Z3445,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1105,Z3970,Z1105,Z1105⟩,(R u100 Z1850 100),(R u57 Z2499 57)⟩,⟨⟨Z519,Z3609,Z519,Z519⟩,⟨Z1333,(R Z4043 u84 84),Z1333,Z1333⟩,(R u71 Z1997 71),Z2719⟩,⟨⟨(R u7 Z701 7),Z3769,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1505 u32 32),(R Z4128 u56 56),(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R (R Z2222 u105 105) u123 123),Z2890⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3318,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z954,Z3918,Z954,Z954⟩,(R (R Z1687 u105 105) u113 113),Z2395⟩,⟨⟨Z368,Z3498,Z368,Z368⟩,⟨(R u71 Z1150 71),Z3988,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1884,Z2579⟩,⟨⟨(R Z553 u44 44),Z3645,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1373 u123 123),Z4061,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2051,Z2771⟩,⟨⟨Z746,Z3806,Z746,Z746⟩,⟨Z1529,Z4147,Z1529,Z1529⟩,Z2287,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3352,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1031,Z3934,Z1031,Z1031⟩,(R u100 Z1733 100),(R Z2433 u127 127)⟩,⟨⟨Z424,Z3534,Z424,Z424⟩,⟨(R u57 Z1225 57),Z4006,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1921 6),(R Z2617 u52 52)⟩,⟨⟨(R Z631 u69 69),Z3703,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1408,Z4081,Z1408,Z1408⟩,Z2126,Z2794⟩,⟨⟨(R u1 Z808 1),Z3839,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1565,Z2331,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3412,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1073 6),Z3952,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1786,Z2470⟩,⟨⟨(R Z471 u76 76),Z3578,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R Z1293 u58 58),(R Z4025 u76 76),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1958,(R u100 Z2679 100)⟩,⟨⟨(R u70 Z667 70),Z3739,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1445,(R Z4099 u32 32),Z1445,Z1445⟩,Z2170,(R Z2829 u56 56)⟩,⟨⟨Z866,Z3876,Z866,Z866⟩,Z1622,Z2352,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3305,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z923,(R Z3904 u76 76),Z923,Z923⟩,(R u1 Z1647 1),Z2379⟩,⟨⟨(R u71 Z312 71),Z3470,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z3974,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1860,(R u57 Z2506 57)⟩,⟨⟨(R Z525 u76 76),Z3620,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R Z1344 u59 59),Z4048,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2003 71),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3778,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1511,Z4133,Z1511,Z1511⟩,(R u100 Z2254 100),Z2898⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3322,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z973 u52 52),Z3922,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1710,(R u63 Z2401 63)⟩,⟨⟨(R u1 Z377 1),Z3505,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1156 71),Z3994,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1900 u69 69),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z599,Z3665,Z599,Z599⟩,⟨Z1378,Z4067,Z1378,Z1378⟩,(R u57 Z2070 57),(R Z2779 u56 56)⟩,⟨⟨Z768,Z3813,Z768,Z768⟩,⟨Z1534,Z4151,Z1534,Z1534⟩,(R Z2299 u61 61),Z3052⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3375,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1043,Z3940,Z1043,Z1043⟩,Z1760,Z2450⟩,⟨⟨Z433,Z3555,Z433,Z433⟩,⟨(R u57 Z1232 57),Z4010,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1926,Z2627⟩,⟨⟨(R u6 Z638 6),Z3712,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1426 u76 76) u84 84),Z4085,(R (R Z1426 u76 76) u84 84),(R (R Z1426 u76 76) u84 84)⟩,(R (R Z2141 u44 44) u58 58),Z2801⟩,⟨⟨(R u65 Z821 65),Z3858,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1582 u127 127),Z2335,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3420,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1079,Z3958,Z1079,Z1079⟩,(R u100 Z1827 100),Z2475⟩,⟨⟨Z478,Z3583,Z478,Z478⟩,⟨Z1307,(R Z4029 u76 76),Z1307,Z1307⟩,(R u7 Z1968 7),(R u100 Z2687 100)⟩,⟨⟨(R u70 Z674 70),Z3746,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1453 u61 61),Z4115,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2191 u44 44) u59 59),Z2838⟩,⟨⟨Z878,Z3880,Z878,Z878⟩,Z1626,Z2357,(R u125 Z3193 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3231 63),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z895 u84 84),Z3885,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1631,Z2362⟩,⟨⟨(R u7 Z294 7),Z3432,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1093 70),Z3963,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1837 100),Z2485⟩,⟨⟨Z493,Z3595,Z493,Z493⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z4035 u32 32) u84 84),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1977 7),Z2703⟩,⟨⟨Z686,Z3757,Z686,Z686⟩,⟨Z1487,Z4120,Z1487,Z1487⟩,Z2203,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3310,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z3909,Z942,Z942⟩,(R u1 Z1656 1),(R u63 Z2385 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3479,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1129 7),(R Z3981 u84 84),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1875 u5 5),Z2551⟩,⟨⟨Z538,Z3632,Z538,Z538⟩,⟨Z1353,Z4054,Z1353,Z1353⟩,(R (R Z2036 u36 36) u56 56),Z2753⟩,⟨⟨(R u71 Z726 71),Z3787,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1519,Z4138,Z1519,Z1519⟩,(R u100 Z2263 100),Z2904⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3331,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1004,Z3927,Z1004,Z1004⟩,(R u100 Z1721 100),Z2413⟩,⟨⟨(R u1 Z386 1),Z3514,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1198,Z3999,Z1198,Z1198⟩,Z1905,Z2594⟩,⟨⟨Z609,Z3684,Z609,Z609⟩,⟨Z1389,Z4072,Z1389,Z1389⟩,(R u57 Z2080 57),Z2784⟩,⟨⟨Z792,Z3823,Z792,Z792⟩,⟨(R u63 Z1550 63),(R Z4158 u56 56),(R u63 Z1550 63),(R u63 Z1550 63)⟩,(R u125 Z2310 125),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3384,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1056 u69 69),(R Z3945 u84 84),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1774 100),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z443,Z3568,Z443,Z443⟩,⟨Z1274,(R Z4017 u76 76),Z1274,Z1274⟩,(R u70 Z1944 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z648 6),Z3719,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1431,(R Z4092 u32 32),Z1431,Z1431⟩,Z2158,(R u63 Z2817 63)⟩,⟨⟨Z847,Z3863,Z847,Z847⟩,Z1615,Z2341,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z902,Z3897,Z902,Z902⟩,Z1635,Z2369⟩,⟨⟨(R u71 Z301 71),Z3437,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1100 70),Z3967,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1847 100),(R u57 Z2493 57)⟩,⟨⟨Z512,Z3603,Z512,Z512⟩,⟨Z1322,(R Z4040 u84 84),Z1322,Z1322⟩,(R u71 Z1991 71),Z2710⟩,⟨⟨(R u7 Z695 7),Z3762,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1499,Z4125,Z1499,Z1499⟩,(R (R Z2219 u105 105) u123 123),Z2887⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3314 u127 127),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z949 u84 84),(R Z3913 u32 32),(R Z949 u84 84),(R Z949 u84 84)⟩,(R u65 Z1670 65),(R u63 Z2392 63)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3488,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1144 71),Z3985,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1880,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z550 u44 44),Z3641,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4058,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2045,Z2761⟩,⟨⟨(R u71 Z732 71),Z3801,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1525,(R Z4143 u56 56),Z1525,Z1525⟩,Z2278,Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3339,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1025 u5 5),(R Z3931 u56 56),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1727,(R Z2429 u127 127)⟩,⟨⟨(R u65 Z405 65),Z3521,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1215 u84 84),Z4003,(R Z1215 u84 84),(R Z1215 u84 84)⟩,(R u6 Z1915 6),Z2613⟩,⟨⟨Z619,Z3696,Z619,Z619⟩,⟨(R Z1400 u32 32),(R Z4077 u32 32),(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2117,Z2791⟩,⟨⟨(R u1 Z802 1),Z3833,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1561,(R Z4163 u56 56),Z1561,Z1561⟩,(R Z2324 u105 105),Z3098⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3390,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1067 6),Z3949,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1780 100),Z2465⟩,⟨⟨Z466,Z3574,Z466,Z466⟩,⟨Z1290,(R Z4022 u76 76),Z1290,Z1290⟩,(R u70 Z1950 70),Z2675⟩,⟨⟨Z656,Z3733,Z656,Z656⟩,⟨Z1439,(R Z4096 u32 32),Z1439,Z1439⟩,(R (R Z2167 u105 105) u122 122),(R u63 Z2821 63)⟩,⟨⟨Z858,Z3873,Z858,Z858⟩,Z1619,Z2346,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3302,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z3901,Z913,Z913⟩,Z1639,Z2376⟩,⟨⟨(R u71 Z309 71),Z3446,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1110,(R Z3971 u56 56),Z1110,Z1110⟩,(R u100 Z1851 100),(R u57 Z2502 57)⟩,⟨⟨(R Z521 u76 76),Z3610,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1334,(R (R Z4044 u56 56) u84 84),Z1334,Z1334⟩,(R u71 Z1999 71),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3773,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1508,Z4129,Z1508,Z1508⟩,Z2250,Z2893⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3319,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z959,Z3919,Z959,Z959⟩,Z1693,(R u63 Z2396 63)⟩,⟨⟨(R u1 Z370 1),Z3500,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1152 71),(R Z3989 u32 32),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1886,Z2580⟩,⟨⟨Z580,Z3651,Z580,Z580⟩,⟨(R (R Z1374 u89 89) u123 123),Z4063,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u100 Z2054 100),(R Z2775 u56 56)⟩,⟨⟨Z752,Z3808,Z752,Z752⟩,⟨Z1530,Z4148,Z1530,Z1530⟩,Z2289,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3353,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1034,Z3935,Z1034,Z1034⟩,Z1736,(R Z2434 u127 127)⟩,⟨⟨Z425,Z3545,Z425,Z425⟩,⟨(R u57 Z1226 57),(R Z4007 u56 56),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1923 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z632 u69 69),Z3707,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1414,Z4082,Z1414,Z1414⟩,Z2135,Z2796⟩,⟨⟨(R u1 Z809 1),Z3840,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1566,Z2332,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3413,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1074 6),(R Z3953 u32 32),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1789,Z2471⟩,⟨⟨(R Z473 u76 76),Z3579,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R Z1294 u58 58),(R Z4026 u76 76),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1962 7),(R u100 Z2681 100)⟩,⟨⟨(R u70 Z668 70),Z3741,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1450 u61 61),(R Z4100 u32 32),(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2181,Z2833⟩,⟨⟨Z868,Z3877,Z868,Z868⟩,Z1623,Z2353,(R u125 Z3186 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3306,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R Z3905 u84 84),Z924,Z924⟩,(R u1 Z1649 1),Z2380⟩,⟨⟨(R u71 Z313 71),Z3471,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z3975,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1864,Z2511⟩,⟨⟨Z528,Z3621,Z528,Z528⟩,⟨(R Z1345 u59 59),Z4049,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2004 71),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3780,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1512,Z4134,Z1512,Z1512⟩,Z2255,Z2899⟩⟩,⟨⟨⟨Z88,Z3323,Z88,Z88⟩,⟨(R Z974 u52 52),Z3923,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1715 u36 36),Z2404⟩,⟨⟨(R u1 Z379 1),Z3508,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1158,Z3995,Z1158,Z1158⟩,(R Z1901 u69 69),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3666,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1379,Z4068,Z1379,Z1379⟩,(R u57 Z2072 57),Z2780⟩,⟨⟨Z775,Z3816,Z775,Z775⟩,⟨Z1545,Z4153,Z1545,Z1545⟩,(R Z2300 u61 61),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3376,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1045,Z3941,Z1045,Z1045⟩,Z1763,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z434,Z3560,Z434,Z434⟩,⟨(R u57 Z1234 57),Z4011,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1935 70),Z2639⟩,⟨⟨(R u6 Z641 6),Z3713,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1427 u76 76) u84 84),(R Z4086 u56 56),(R (R Z1427 u76 76) u84 84),(R (R Z1427 u76 76) u84 84)⟩,(R Z2142 u58 58),Z2802⟩,⟨⟨(R u65 Z824 65),Z3859,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1583 u127 127),Z2336,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3422,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1084,Z3959,Z1084,Z1084⟩,(R u100 Z1828 100),Z2476⟩,⟨⟨Z480,Z3589,Z480,Z480⟩,⟨Z1309,(R Z4030 u76 76),Z1309,Z1309⟩,(R u7 Z1971 7),(R u100 Z2690 100)⟩,⟨⟨(R u70 Z676 70),Z3747,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1454 u61 61),Z4116,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2193 u44 44) u59 59),Z2839⟩,⟨⟨Z880,Z3881,Z880,Z880⟩,Z1627,Z2358,(R u125 Z3194 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z897 u84 84),Z3886,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1632,Z2366⟩,⟨⟨(R u7 Z295 7),Z3433,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1095 70),Z3964,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1839 100),Z2486⟩,⟨⟨Z495,Z3596,Z495,Z495⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4037 u84 84),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1978 7),Z2704⟩,⟨⟨(R u7 Z688 7),Z3758,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1488,Z4121,Z1488,Z1488⟩,Z2205,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3311 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z945 u84 84),Z3910,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u1 Z1658 1),(R u63 Z2388 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3481,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1130 7),(R Z3982 u84 84),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1876 u5 5),Z2560⟩,⟨⟨Z539,Z3633,Z539,Z539⟩,⟨Z1354,Z4055,Z1354,Z1354⟩,(R u100 Z2038 100),Z2758⟩,⟨⟨(R u71 Z727 71),Z3789,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1520,Z4140,Z1520,Z1520⟩,(R u100 Z2266 100),Z2906⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3333,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1013,Z3928,Z1013,Z1013⟩,(R u100 Z1722 100),Z2415⟩,⟨⟨Z391,Z3515,Z391,Z391⟩,⟨Z1204,Z4000,Z1204,Z1204⟩,(R u6 Z1909 6),Z2606⟩,⟨⟨Z610,Z3689,Z610,Z610⟩,⟨Z1390,(R Z4073 u56 56),Z1390,Z1390⟩,(R u57 Z2081 57),Z2785⟩,⟨⟨(R u1 Z795 1),Z3824,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u63 Z1552 63),Z4159,(R u63 Z1552 63),(R u63 Z1552 63)⟩,(R u125 Z2312 125),Z3095⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3385,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1057,(R Z3946 u84 84),Z1057,Z1057⟩,(R u100 Z1775 100),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z453,Z3569,Z453,Z453⟩,⟨Z1275,(R Z4018 u76 76),Z1275,Z1275⟩,(R u70 Z1946 70),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3721,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1433,(R Z4093 u32 32),Z1433,Z1433⟩,Z2161,Z2818⟩,⟨⟨Z849,Z3864,Z849,Z849⟩,Z1616,Z2342,(R (R u125 Z3155 125) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z903,Z3898,Z903,Z903⟩,Z1636,Z2371⟩,⟨⟨(R u71 Z302 71),Z3441,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1102 70),Z3968,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1848 100),(R u57 Z2496 57)⟩,⟨⟨Z513,Z3606,Z513,Z513⟩,⟨Z1328,(R Z4041 u84 84),Z1328,Z1328⟩,(R u71 Z1993 71),Z2712⟩,⟨⟨(R u7 Z697 7),Z3763,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1500,Z4126,Z1500,Z1500⟩,(R (R Z2220 u105 105) u123 123),Z2888⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3315 u127 127),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z950,(R Z3914 u32 32),Z950,Z950⟩,(R u65 Z1673 65),Z2393⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3491,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1146 71),Z3986,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1881,(R Z2566 u58 58)⟩,⟨⟨(R Z551 u44 44),Z3642,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4059 u56 56),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u100 Z2048 100),Z2762⟩,⟨⟨Z735,Z3803,Z735,Z735⟩,⟨Z1526,Z4144,Z1526,Z1526⟩,Z2280,Z2910⟩⟩,⟨⟨⟨Z141,Z3341,Z141,Z141⟩,⟨(R Z1027 u5 5),(R Z3932 u56 56),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1730 100),(R Z2431 u127 127)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3522,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u57 Z1220 57),Z4004,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1918 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3697,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1402,Z4079,Z1402,Z1402⟩,Z2122,Z2792⟩,⟨⟨(R u1 Z804 1),Z3835,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1562,Z4165,Z1562,Z1562⟩,Z2329,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3403,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1069 6),Z3950,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1783,Z2468⟩,⟨⟨(R Z468 u76 76),Z3575,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R Z1291 u58 58),(R Z4023 u76 76),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1951 70),(R u100 Z2676 100)⟩,⟨⟨(R u70 Z661 70),Z3735,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1440,(R Z4097 u32 32),Z1440,Z1440⟩,(R (R Z2168 u105 105) u122 122),(R u63 Z2823 63)⟩,⟨⟨Z860,Z3874,Z860,Z860⟩,Z1620,Z2348,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3303,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,Z3902,Z916,Z916⟩,Z1640,Z2377⟩,⟨⟨(R u71 Z310 71),Z3458,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1116 7),(R Z3972 u56 56),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,(R u57 Z2503 57)⟩,⟨⟨(R Z522 u76 76),Z3611,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1336,(R Z4045 u84 84),Z1336,Z1336⟩,(R u71 Z2000 71),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3775,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1509,Z4130,Z1509,Z1509⟩,(R u100 Z2251 100),Z2895⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3320,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z965,Z3920,Z965,Z965⟩,Z1698,(R u63 Z2398 63)⟩,⟨⟨(R u1 Z373 1),Z3501,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1153 71),(R Z3990 u32 32),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,Z2583⟩,⟨⟨Z590,Z3661,Z590,Z590⟩,⟨Z1375,(R Z4064 u32 32),Z1375,Z1375⟩,Z2061,(R Z2776 u56 56)⟩,⟨⟨(R Z760 u32 32),Z3810,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1531,(R Z4149 u56 56),Z1531,Z1531⟩,Z2294,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3372,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1035,Z3936,Z1035,Z1035⟩,Z1744,Z2435⟩,⟨⟨Z428,Z3546,Z428,Z428⟩,⟨(R u57 Z1229 57),(R Z4008 u56 56),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1924 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z633,Z3708,Z633,Z633⟩,⟨(R (R Z1422 u76 76) u84 84),Z4083,(R (R Z1422 u76 76) u84 84),(R (R Z1422 u76 76) u84 84)⟩,(R (R Z2138 u44 44) u58 58),Z2797⟩,⟨⟨(R u1 Z811 1),Z3841,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1571,Z2333,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3415,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1076 6),(R Z3954 u32 32),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1798,Z2473⟩,⟨⟨Z474,Z3581,Z474,Z474⟩,⟨(R Z1295 u58 58),(R Z4027 u76 76),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1965 7),Z2684⟩,⟨⟨(R u70 Z670 70),Z3742,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1451 u61 61),Z4113,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2183,Z2835⟩,⟨⟨Z870,Z3878,Z870,Z870⟩,Z1624,Z2354,(R u125 Z3187 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3307,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z3906 u84 84),Z935,Z935⟩,(R u1 Z1650 1),Z2381⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3472,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1124 7),Z3976,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1866,Z2541⟩,⟨⟨Z529,Z3623,Z529,Z529⟩,⟨(R Z1346 u59 59),(R Z4050 u32 32),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2005,(R u125 Z2728 125)⟩,⟨⟨(R u71 Z720 71),Z3782,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1513,Z4135,Z1513,Z1513⟩,(R u100 Z2257 100),Z2901⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3324,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z975 u52 52),Z3924,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1716 u36 36),Z2409⟩,⟨⟨(R u1 Z382 1),Z3509,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1163,Z3996,Z1163,Z1163⟩,(R Z1902 u69 69),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3668,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1383,Z4069,Z1383,Z1383⟩,(R u57 Z2074 57),Z2781⟩,⟨⟨Z781,Z3817,Z781,Z781⟩,⟨Z1546,(R Z4154 u56 56),Z1546,Z1546⟩,(R Z2301 u61 61),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3378,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1051 u69 69),Z3942,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1768 u36 36),(R Z2457 u44 44)⟩,⟨⟨Z437,Z3563,Z437,Z437⟩,⟨(R u57 Z1235 57),Z4012,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1938 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z642 6),Z3715,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1428,Z4087,Z1428,Z1428⟩,(R (R Z2143 u44 44) u58 58),Z2803⟩,⟨⟨(R u65 Z830 65),Z3860,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1584 u127 127),Z2337,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3424,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1086 70),Z3960,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1830 100),Z2482⟩,⟨⟨Z481,Z3591,Z481,Z481⟩,⟨Z1312,(R Z4032 u84 84),Z1312,Z1312⟩,(R u7 Z1973 7),(R Z2695 u84 84)⟩,⟨⟨(R u70 Z677 70),Z3749,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1475 u89 89),Z4117,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2194 u44 44) u59 59),Z2844⟩,⟨⟨Z889,Z3882,Z889,Z889⟩,Z1628,Z2359,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z3895,Z898,Z898⟩,Z1633,Z2367⟩,⟨⟨(R u7 Z296 7),Z3434,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1097 70),Z3965,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1842 100),Z2487⟩,⟨⟨Z496,Z3598,Z496,Z496⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4038 u84 84),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1979,Z2706⟩,⟨⟨(R u7 Z691 7),Z3759,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1490,Z4123,Z1490,Z1490⟩,Z2214,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3312 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z947 u84 84),Z3911,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u1 Z1659 1),Z2389⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3483,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1139 71),Z3983,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1878 u5 5),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z548,Z3635,Z548,Z548⟩,⟨Z1356,Z4056,Z1356,Z1356⟩,(R u100 Z2042 100),Z2759⟩,⟨⟨(R u71 Z729 71),Z3791,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1522,Z4141,Z1522,Z1522⟩,(R Z2272 u76 76),Z2907⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3335,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1019,Z3929,Z1019,Z1019⟩,Z1724,Z2419⟩,⟨⟨(R u65 Z396 65),Z3517,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1210 u84 84),Z4001,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u6 Z1912 6),Z2607⟩,⟨⟨Z612,Z3690,Z612,Z612⟩,⟨Z1391,Z4074,Z1391,Z1391⟩,(R u57 Z2083 57),Z2786⟩,⟨⟨(R u1 Z798 1),Z3825,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u63 Z1553 63),Z4160,(R u63 Z1553 63),(R u63 Z1553 63)⟩,(R u125 Z2316 125),Z3096⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3386,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1063 6),Z3947,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1777 100),Z2462⟩,⟨⟨Z454,Z3570,Z454,Z454⟩,⟨Z1277,(R (R Z4019 u32 32) u76 76),Z1277,Z1277⟩,(R u70 Z1947 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3722,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1434,(R Z4094 u32 32),Z1434,Z1434⟩,(R (R Z2164 u105 105) u122 122),Z2819⟩,⟨⟨Z854,Z3866,Z854,Z854⟩,Z1617,Z2343,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z3899,Z905,Z905⟩,Z1637,Z2372⟩,⟨⟨(R u71 Z303 71),Z3443,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1103 70),Z3969,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1849 100),(R u57 Z2497 57)⟩,⟨⟨Z516,Z3608,Z516,Z516⟩,⟨Z1330,(R Z4042 u84 84),Z1330,Z1330⟩,(R u71 Z1994 71),Z2713⟩,⟨⟨(R u7 Z700 7),Z3767,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1502 u32 32),Z4127,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R Z2221 u123 123),Z2889⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3317,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z953,Z3917,Z953,Z953⟩,(R u65 Z1679 65),(R u63 Z2394 63)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3495,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1148 71),Z3987,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1883,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z552 u44 44),Z3644,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4060,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u100 Z2049 100),Z2770⟩,⟨⟨Z739,Z3805,Z739,Z739⟩,⟨Z1528,Z4145,Z1528,Z1528⟩,Z2283,Z2911⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3351,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1028 u5 5),Z3933,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1731 100),(R Z2432 u127 127)⟩,⟨⟨Z421,Z3524,Z421,Z421⟩,⟨(R u57 Z1223 57),Z4005,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1920 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z628 u69 69),Z3701,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1405,Z4080,Z1405,Z1405⟩,Z2124,Z2793⟩,⟨⟨(R u1 Z806 1),Z3837,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1563,Z2330,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3410,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1071 6),Z3951,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1784,Z2469⟩,⟨⟨(R Z469 u76 76),Z3577,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R Z1292 u58 58),(R Z4024 u76 76),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1952,Z2678⟩,⟨⟨(R u70 Z664 70),Z3737,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1442,(R (R Z4098 u32 32) u56 56),Z1442,Z1442⟩,(R Z2169 u122 122),(R u63 Z2824 63)⟩,⟨⟨Z863,Z3875,Z863,Z863⟩,Z1621,Z2351,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3304,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,(R Z3903 u76 76),Z919,Z919⟩,(R u1 Z1644 1),Z2378⟩,⟨⟨(R u71 Z311 71),Z3469,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),Z3973,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1858,(R u57 Z2505 57)⟩,⟨⟨(R Z524 u76 76),Z3613,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1339,(R Z4046 u84 84),Z1339,Z1339⟩,(R u71 Z2002 71),(R Z2724 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3776,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1510,Z4132,Z1510,Z1510⟩,Z2252,Z2896⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3321,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z972,Z3921,Z972,Z972⟩,Z1701,(R u63 Z2399 63)⟩,⟨⟨(R u1 Z376 1),Z3503,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1155 71),Z3993,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1890,Z2586⟩,⟨⟨Z596,Z3663,Z596,Z596⟩,⟨Z1377,Z4066,Z1377,Z1377⟩,(R u57 Z2067 57),(R Z2777 u56 56)⟩,⟨⟨(R Z763 u32 32),Z3811,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1532,Z4150,Z1532,Z1532⟩,(R Z2297 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3373,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1037,Z3939,Z1037,Z1037⟩,Z1746,Z2439⟩,⟨⟨Z431,Z3550,Z431,Z431⟩,⟨(R u57 Z1231 57),Z4009,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1925 6),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z635 6),Z3710,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1425 u76 76) u84 84),Z4084,(R (R Z1425 u76 76) u84 84),(R (R Z1425 u76 76) u84 84)⟩,(R (R Z2140 u44 44) u58 58),Z2800⟩,⟨⟨Z814,Z3854,Z814,Z814⟩,Z1572,Z2334,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3417,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1077 6),Z3957,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1826 100),Z2474⟩,⟨⟨Z477,Z3582,Z477,Z477⟩,⟨Z1306,(R (R Z4028 u56 56) u76 76),Z1306,Z1306⟩,(R u7 Z1967 7),(R u100 Z2685 100)⟩,⟨⟨(R u70 Z673 70),Z3743,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1452 u61 61),Z4114,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2185,Z2836⟩,⟨⟨Z876,Z3879,Z876,Z876⟩,Z1625,Z2356,(R u125 Z3192 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3308,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z3907,Z937,Z937⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨Z315,Z3475,Z315,Z315⟩,⟨(R u7 Z1126 7),(R Z3979 u76 76),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1869,Z2547⟩,⟨⟨Z532,Z3627,Z532,Z532⟩,⟨(R Z1347 u59 59),Z4052,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2011,(R u125 Z2734 125)⟩,⟨⟨(R u71 Z721 71),Z3784,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1514,(R Z4136 u56 56),Z1514,Z1514⟩,(R u100 Z2260 100),Z2902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3327,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z976 u52 52),Z3925,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1717 u36 36),Z2410⟩,⟨⟨(R u1 Z383 1),Z3510,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1164,Z3997,Z1164,Z1164⟩,(R Z1903 u69 69),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z604 u5 5),Z3670,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1384,Z4070,Z1384,Z1384⟩,(R u57 Z2076 57),Z2782⟩,⟨⟨(R Z786 u76 76),Z3818,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨(R u63 Z1547 63),Z4155,(R u63 Z1547 63),(R u63 Z1547 63)⟩,(R Z2302 u61 61),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3380,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1053 u69 69),(R Z3943 u76 76),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1769 u36 36),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z440,Z3564,Z440,Z440⟩,⟨Z1237,(R (R Z4015 u76 76) u84 84),Z1237,Z1237⟩,(R u70 Z1940 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z644 6),Z3716,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1429,Z4088,Z1429,Z1429⟩,Z2154,Z2804⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3861,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1586 u127 127),Z2339,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3425,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1089 70),Z3961,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1833 100),Z2483⟩,⟨⟨Z484,Z3593,Z484,Z484⟩,⟨(R Z1316 u89 89),(R Z4033 u84 84),(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u7 Z1974 7),Z2700⟩,⟨⟨(R u70 Z679 70),Z3750,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1481,Z4118,Z1481,Z1481⟩,(R (R Z2195 u44 44) u59 59),Z2845⟩,⟨⟨(R Z892 u84 84),Z3883,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1629,Z2360,Z3204⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
