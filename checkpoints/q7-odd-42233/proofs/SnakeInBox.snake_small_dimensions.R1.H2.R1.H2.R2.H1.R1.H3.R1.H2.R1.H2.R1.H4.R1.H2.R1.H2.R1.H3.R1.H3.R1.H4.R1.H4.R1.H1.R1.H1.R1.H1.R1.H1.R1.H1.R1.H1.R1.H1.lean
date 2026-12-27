import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1825355 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (lf 129205167055019) (lf 127007486173379) (lf 15504007331)) (node (node (lf 1677910035) (lf 3375461) (lf 1677910035) (lf 1677910035)) (lf 3959857203) (lf 1513262256791076940) (lf 131407546245347)) (node (node (lf 12684894365) (lf 126455112319016) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 53332287348821) (lf 16175194343)) (node (node (lf 55528894308389) (lf 128657491050586) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405487) (lf 8265136760400524181660) (lf 3187075))) (node (node (node (lf 647199) (lf 3277119) (lf 647199) (lf 647199)) (lf 12684992683) (lf 129207314784459) (lf 125909316706469)) (node (node (lf 101715094462613) (lf 3285391) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608782372) (lf 102157552558725185994768402) (lf 62129722712109)) (node (node (lf 10805829783) (lf 105565599039546) (lf 10805829783) (lf 10805829783)) (lf 846779546229620890) (lf 12765570287955625000986) (lf 13577312605488510795824)) (node (node (lf 1026919682631049378) (lf 138554169589866) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115691389105) (lf 123710025162911) (lf 3178765))) (node (node (node (lf 12013707411) (lf 3195211) (lf 12013707411) (lf 12013707411)) (lf 7449600047) (lf 14832738507) (lf 13208337187768711561254)) (node (node (lf 50031738724379) (lf 3219847) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163456660) (lf 12544200348022960848916) (lf 132507057873069)) (node (node (lf 123705863954589) (lf 125357211287616) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311901) (lf 53332555817045) (lf 679987)) (node (lf 126455515504802) (lf 6644392003) (lf 12986944728738600517712) (lf 3227925))) (node (node (node (lf 10182836931263069331474) (lf 3408215) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 62126769446957) (lf 7449731143) (lf 132506789404901)) (node (node (lf 981871590655615122) (lf 119856968712216) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542185) (lf 12617996333166656897046) (lf 9298240007368015970476)) (node (node (lf 11476967587) (lf 123159530176596) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 123709890977997) (lf 1711436585126035516)) (node (lf 8560118009301034107016) (lf 117111747289283) (lf 1859683) (lf 3326245)))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (lf 1053944579064430763) (lf 126457663250626) (lf 1876069)) (node (node (lf 5838725143) (lf 3539301) (lf 5838725143) (lf 5838725143)) (lf 417827) (lf 131955422773452) (lf 131407411962059)) (node (node (lf 14832607389) (lf 102266661453876) (lf 14832607389) (lf 14832607389)) (lf 105016045559979) (lf 14564384981) (lf 16175194287)) (node (node (lf 99517145063587) (lf 126458870415456) (lf 99517145063587) (lf 99517145063587)) (lf 12819325103) (lf 1826911) (lf 3293443))) (node (node (node (lf 1695903) (lf 3440961) (lf 1695903) (lf 1695903)) (lf 15906250925) (lf 129207314768067) (lf 130307497435301)) (node (node (lf 119307817394325) (lf 3441009) (lf 119307817394325) (lf 119307817394325)) (lf 103916265447603) (lf 14295916691) (lf 68726792478765)) (node (node (lf 12819095707) (lf 119859250413626) (lf 12819095707) (lf 12819095707)) (lf 35738222026797) (lf 122610379350227) (lf 132507192107185)) (node (lf 3154452519) (lf 869299194305118384) (lf 14967070935) (lf 3293453))) (node (node (node (lf 12013756563) (lf 3440975) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 15906513101) (lf 128108608643271)) (node (node (lf 10404224882845128286226) (lf 3441021) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3422871575) (lf 121510599237781) (lf 139104127639757)) (node (node (lf 123708011454621) (lf 138551351017536) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187765) (lf 51133398294605) (lf 1728691)) (node (lf 89464347826474012186542088) (lf 13624729795) (lf 12986944727638820388896) (lf 3424537))) (node (node (node (lf 99516339626131) (lf 3539287) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783081) (lf 14027448519) (lf 132506789404841)) (node (node (lf 2214830101) (lf 128653061865496) (lf 2214830101) (lf 2214830101)) (lf 106115288703145) (lf 122610110882003) (lf 62129856929895)) (node (node (lf 12013854883) (lf 131955623329876) (lf 12013854883) (lf 12013854883)) (lf 7084401006900703232156) (lf 139103053766869) (lf 16980476124)) (node (lf 32438747488291) (lf 116561924366530) (lf 6778806307) (lf 3408169)))) (node (node (node (node (lf 17716936713) (lf 3506487) (lf 17716936713) (lf 17716936713)) (lf 3288703013) (lf 58829979623499) (lf 13134568226422340206660)) (node (node (lf 86871620378770) (lf 3457383) (lf 86871620378770) (lf 86871620378770)) (lf 12550840499) (lf 6107603027) (lf 1071986469458690250)) (node (node (lf 2214846487) (lf 117659824472116) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 15101272277) (lf 16040911055)) (node (node (lf 125906229436579) (lf 126459138850916) (lf 125906229436579) (lf 125906229436579)) (lf 35738356260913) (lf 53332690001999) (lf 3449251))) (node (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 1679437) (lf 1062975421309026468)) (node (node (lf 6789122479188201341064) (lf 3391859) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 99517816152213) (lf 14698569923) (lf 68727060930637)) (node (node (lf 14966841503) (lf 128655343566906) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 122610245066907) (lf 132507057856689)) (node (lf 6912598055) (lf 869298094524989600) (lf 14967038159) (lf 3244303))) (node (node (node (lf 29138736029715) (lf 3342675) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 8707854109071898132676) (lf 1044962122311188646)) (node (node (lf 102814874558611) (lf 3383707) (lf 102814874558611) (lf 102814874558611)) (lf 1396149972701069334) (lf 990910679573217428) (lf 132507057823917)) (node (node (lf 1008911880453079192) (lf 1835104) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 103916399665325) (lf 53332555767885) (lf 1900728)) (node (lf 101716705222821) (lf 15235375299) (lf 123709890961617) (lf 3244315))) (node (node (node (lf 117108525703317) (lf 3490139) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607917) (lf 14966972619) (lf 15638241449)) (node (node (lf 6241361941) (lf 102265856147496) (lf 6241361941) (lf 6241361941)) (lf 12416622761) (lf 122609976631495) (lf 62129856897071)) (node (node (lf 8338730055520019054755) (lf 125358687682646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808193998979228) (lf 123709890928845) (lf 139104060407996)) (node (lf 10994736874783114616866) (lf 125358554316997) (lf 7181459523) (lf 3162411)))) (node (node (node (node (lf 1417373) (lf 3440955) (lf 1417373) (lf 1417373)) (lf 7315365933) (lf 12175328513094859710530) (lf 13134568226422339960868)) (node (node (lf 18143619768341) (lf 3391851) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 5839151171) (lf 1071985919098699946)) (node (node (lf 6375596055) (lf 126455917625396) (lf 6375596055) (lf 6375596055)) (lf 102816351084699) (lf 1794139) (lf 62129856946257)) (node (node (lf 125906229502117) (lf 128658296356966) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238779502624) (lf 123710025195735) (lf 3383707))) (node (node (node (lf 5570256915) (lf 3162439) (lf 5570256915) (lf 5570256915)) (lf 7449485359) (lf 6241755205) (lf 61029808365607)) (node (node (lf 7969822190145161560200) (lf 3539315) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571364) (lf 51132995510293) (lf 110016382146554406048989228)) (node (node (lf 53330676293661) (lf 116561118134336) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977645) (lf 999920078253801626) (lf 1085498367650955440)) (node (lf 127005338427555) (lf 5570601027) (lf 53332690051153) (lf 3490067))) (node (node (node (lf 29139004497941) (lf 3473749) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 5302214727) (lf 62129454243941)) (node (node (lf 120407194820755) (lf 105563317338136) (lf 120407194820755) (lf 120407194820755)) (lf 3825639449) (lf 1761367) (lf 139104127590573)) (node (node (lf 2886000675) (lf 1966192) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 68725987057693) (lf 2072701)) (node (lf 6789194545579406164104) (lf 55531042021443) (lf 1013431976714764448) (lf 3178785))) (node (node (node (lf 954848893111279762) (lf 3440993) (lf 954848893111279762) (lf 954848893111279762)) (lf 1080969475564880040) (lf 16040845519) (lf 61030076801099)) (node (node (lf 10537361557) (lf 117659019165736) (lf 10537361557) (lf 10537361557)) (lf 12953526425) (lf 972895731106496662) (lf 132507192090855)) (node (node (lf 55528357404707) (lf 138552827412566) (lf 55528357404707) (lf 55528357404707)) (lf 4362592303) (lf 139103322218653) (lf 1818814)) (node (lf 129204227498147) (lf 56630687948871) (lf 15369789635) (lf 3309867))))) (node (node (node (node (node (lf 548883) (lf 3473717) (lf 548883) (lf 548883)) (lf 129205167022243) (lf 127008023044291) (lf 15772442819)) (node (node (lf 47830836387863) (lf 3391845) (lf 47830836387863) (lf 47830836387863)) (lf 3557187619) (lf 1513271052884099148) (lf 131407546245323)) (node (node (lf 14832378013) (lf 128654135607336) (lf 14832378013) (lf 14832378013)) (lf 33539064487979) (lf 48934106603545) (lf 132507192058063)) (node (node (lf 55528894341157) (lf 131956025983066) (lf 55528894341157) (lf 55528894341157)) (lf 12953575611) (lf 9298167940976811344028) (lf 3195139))) (node (node (node (lf 647215) (lf 3350935) (lf 647215) (lf 647215)) (lf 15906218155) (lf 120410416439491) (lf 130307766132933)) (node (node (lf 101715631349911) (lf 3342703) (lf 101715631349911) (lf 101715631349911)) (lf 11363464596172608782356) (lf 14430150867) (lf 68726792478821)) (node (node (lf 12819112095) (lf 1523770) (lf 12819112095) (lf 12819112095)) (lf 855786745484361882) (lf 12765570287955624935450) (lf 13577312604388730732592)) (node (node (lf 1026919682631073957) (lf 138554572243056) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115691389089) (lf 15101321423) (lf 3195149))) (node (node (node (lf 14161191059) (lf 3244363) (lf 14161191059) (lf 14161191059)) (lf 11879702699) (lf 15906480331) (lf 13208364209916567142438)) (node (node (lf 50029859659795) (lf 3375485) (lf 50029859659795) (lf 50029859659795)) (lf 3825623079) (lf 119311307530437) (lf 139104127639781)) (node (node (lf 106113677910169) (lf 126456722931776) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810925) (lf 53332555817037) (lf 203416228479026)) (node (lf 1384489) (lf 13356277955) (lf 12986944728738600517664) (lf 3277077))) (node (node (node (lf 10182981046451145187346) (lf 3424599) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62126769446953) (lf 7449862223) (lf 15638257893)) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 12617969311018801217558) (lf 9298226494919463764140)) (node (node (lf 12013838499) (lf 125358553464916) (lf 12013838499) (lf 12013838499)) (lf 139101174472861) (lf 139103322218715) (lf 1711436585126035516)) (node (lf 1400875) (lf 125907840311491) (lf 6913040483) (lf 3211559)))) (node (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 126458200178887) (lf 59930162520133)) (node (node (lf 118207768879251) (lf 3359079) (lf 118207768879251) (lf 118207768879251)) (lf 417811) (lf 131956429430990) (lf 131407411962027)) (node (node (lf 8117414157133615939732) (lf 105565196386356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559963) (lf 119311441764505) (lf 16040943847)) (node (node (lf 125905424130211) (lf 128657893703776) (lf 125905424130211) (lf 125905424130211)) (lf 12819325087) (lf 53332690034775) (lf 3326211))) (node (node (node (lf 1695919) (lf 3473729) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 981897982156300482) (lf 1062977070778040516)) (node (node (lf 119307280490633) (lf 3457393) (lf 119307280490633) (lf 119307280490633)) (lf 101716973740197) (lf 14698602707) (lf 68727060930661)) (node (node (lf 14966579355) (lf 123157785346106) (lf 14966579355) (lf 14966579355)) (lf 35738222026781) (lf 122610379350219) (lf 132507192074449)) (node (lf 56628003282983) (lf 869299194305118368) (lf 122610245099679) (lf 3326221))) (node (node (node (lf 14161240211) (lf 3178833) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 14832738501) (lf 131407277777095)) (node (node (lf 10404368998033204142098) (lf 3473789) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396149973103820838) (lf 119311307415701) (lf 139104127639725)) (node (node (lf 864779649745649816) (lf 1736788) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115557187757) (lf 68725718605909) (lf 15168323762)) (node (lf 89464347826477860678582280) (lf 14161600707) (lf 123710025212121) (lf 3490073))) (node (node (node (lf 117108525670547) (lf 3359067) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849705) (lf 14966989007) (lf 15638257833)) (node (node (lf 4093911069) (lf 131951596797976) (lf 4093911069) (lf 4093911069)) (lf 106115288703129) (lf 119311441748167) (lf 62129856929871)) (node (node (lf 15235080355) (lf 138552693194836) (lf 15235080355) (lf 15235080355)) (lf 9298023808194401697964) (lf 121510733455517) (lf 16980476092)) (node (lf 58827831894059) (lf 125358017388738) (lf 7181492323) (lf 3424553)))) (node (node (node (node (lf 1245321) (lf 3522871) (lf 1245321) (lf 1245321)) (lf 4094042157) (lf 58829979639883) (lf 13134568226422340206628)) (node (node (lf 117658348617879) (lf 3506535) (lf 117658348617879) (lf 117658348617879)) (lf 12148170915) (lf 5704933443) (lf 1071986469458690218)) (node (node (lf 2080595991) (lf 119858847760436) (lf 2080595991) (lf 2080595991)) (lf 105015911276715) (lf 14564368537) (lf 16040911023)) (node (node (lf 99517413531813) (lf 128658162139236) (lf 99517413531813) (lf 99517413531813)) (lf 35738356260897) (lf 53332690001951) (lf 3482023))) (node (node (node (lf 1812111379) (lf 3178821) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 5167996997) (lf 1062977070777794724)) (node (node (lf 7969714099905612644488) (lf 3424627) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447573) (lf 14698569875) (lf 68727060930605)) (node (node (lf 1318945) (lf 131953878499386) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 122610245001371) (lf 1085498367919587536)) (node (lf 10847144907794660253730) (lf 1597507) (lf 14967038111) (lf 3260687))) (node (node (node (lf 46730922074131) (lf 3375445) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 1695823) (lf 1071984270166769830)) (node (node (lf 120407060603027) (lf 92369177608216) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 972894631594852500) (lf 139104396091597)) (node (node (lf 1335331) (lf 1867876) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 68725987057749) (lf 1769656)) (node (lf 128104984289445) (lf 8338874188302428700867) (lf 123709890961569) (lf 3277083))) (node (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (lf 864788446912544936) (lf 16040714443) (lf 16175145129)) (node (node (lf 6241624093) (lf 105564391079976) (lf 6241624093) (lf 6241624093)) (lf 12416622745) (lf 122609976533143) (lf 61030076833871)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 139103322218709) (lf 16040845503)) (node (lf 102816082665643) (lf 1630279) (lf 7181459491) (lf 3195179)))) (node (node (node (node (lf 1679517) (lf 3522875) (lf 1679517) (lf 1679517)) (lf 90673421238059478307651620) (lf 120410416455883) (lf 128108474425541)) (node (node (lf 13745439023113) (lf 3441003) (lf 13745439023113) (lf 13745439023113)) (lf 837768498751226002) (lf 5839151123) (lf 1941613)) (node (node (lf 6375858207) (lf 128654940913716) (lf 6375858207) (lf 6375858207)) (lf 855787295844221098) (lf 52232909905995) (lf 62129856946225)) (node (node (lf 810742502202319010) (lf 131956831289446) (lf 810742502202319010) (lf 810742502202319010)) (lf 11806208975238511067168) (lf 15101321435) (lf 3178761))) (node (node (node (lf 82814444134824463330082835) (lf 3293511) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3154468903) (lf 7315497029) (lf 56631493189671)) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (lf 846777897163571348) (lf 12544200349672429731908) (lf 132507057873125)) (node (node (lf 53330676293657) (lf 117660629778496) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977629) (lf 990912328639266970) (lf 1085497268139327664)) (node (lf 95668787273890) (lf 6644342851) (lf 53332690018385) (lf 3522835))) (node (node (node (lf 46731190542357) (lf 3490133) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688749) (lf 6375989323) (lf 57731273498665)) (node (node (lf 120409073901723) (lf 1245208) (lf 120409073901723) (lf 120409073901723)) (lf 4362543145) (lf 47834326425623) (lf 9298240007368016167116)) (node (node (lf 6644097059) (lf 2064508) (lf 6644097059) (lf 6644097059)) (lf 106115557138605) (lf 68725718556749) (lf 208915598770268)) (node (lf 8560081976655523119240) (lf 55531042086981) (lf 1013431976714698912) (lf 3277089))) (node (node (node (lf 954862087250813074) (lf 3490145) (lf 954862087250813074) (lf 954862087250813074)) (lf 1080969475564863656) (lf 1712209) (lf 13355938164705535475786)) (node (node (lf 12684861595) (lf 119858042454056) (lf 12684861595) (lf 12684861595)) (lf 12416524441) (lf 999917878962077846) (lf 16175194347)) (node (node (lf 55528894275619) (lf 123159932829786) (lf 55528894275619) (lf 55528894275619)) (lf 4362592287) (lf 139103053717709) (lf 15973728446)) (node (lf 129205167038635) (lf 1468220762757849154) (lf 15369789603) (lf 3457325))))) (node (node (node (node (node (lf 548899) (lf 3506485) (lf 548899) (lf 548899)) (lf 837765199746654370) (lf 127008023109831) (lf 15772442787)) (node (node (lf 5838675991) (lf 3424613) (lf 5838675991) (lf 5838675991)) (lf 3557187603) (lf 132506252353743) (lf 131407546245291)) (node (node (lf 12684861589) (lf 131952670539816) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 53332287348761) (lf 132507192058031)) (node (node (lf 10773132750418941878306) (lf 138553095848026) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 12953575599) (lf 9298167940976811278492) (lf 3219847))) (node (node (node (lf 148439304618014) (lf 3375425) (lf 148439304618014) (lf 148439304618014)) (lf 11879686309) (lf 129206509461699) (lf 130307766132901)) (node (node (lf 119309428007063) (lf 3375473) (lf 119309428007063) (lf 119309428007063)) (lf 11363446580124630417428) (lf 14698586323) (lf 59930565189709)) (node (node (lf 14966595743) (lf 116560715481146) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 12765561280206010400794) (lf 132507192107241)) (node (lf 1368103) (lf 106115557171377) (lf 15101321375) (lf 3244301))) (node (node (node (lf 10403111059) (lf 3260747) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 14027432133) (lf 13208364209366475784230)) (node (node (lf 50031738740763) (lf 3391869) (lf 50031738740763) (lf 50031738740763)) (lf 3825524759) (lf 121510330785941) (lf 130307900350669)) (node (node (lf 106113677893785) (lf 128655746220096) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810909) (lf 68725987057755) (lf 1859795)) (node (lf 26940786663461) (lf 13624713411) (lf 12986944728738600452128) (lf 3326229))) (node (node (node (lf 99516071190675) (lf 3473751) (lf 99516071190675) (lf 99516071190675)) (lf 97318524526761) (lf 100949364644900102929465414) (lf 128108608659625)) (node (node (lf 1946378261) (lf 125354526933016) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 12617996333166656798742) (lf 9298240007367613317292)) (node (node (lf 15235063971) (lf 126458065109076) (lf 15235063971) (lf 15235063971)) (lf 139100905971885) (lf 123709890977949) (lf 1711436585126035516)) (node (lf 58827026571307) (lf 125908377182403) (lf 7181475939) (lf 3227943)))) (node (node (node (node (lf 1597603) (lf 3424567) (lf 1597603) (lf 1597603)) (lf 3288703019) (lf 1035945575865442498) (lf 57731139018789)) (node (node (lf 118208171548823) (lf 3408231) (lf 118208171548823) (lf 118208171548823)) (lf 3959840803) (lf 1728595) (lf 131407411765419)) (node (node (lf 1302559) (lf 1474612) (lf 1302559) (lf 1302559)) (lf 103916399648939) (lf 15101272279) (lf 16040943823)) (node (node (lf 99517413499043) (lf 131956428636256) (lf 99517413499043) (lf 99517413499043)) (lf 864796144299262110) (lf 53332690034767) (lf 3350935))) (node (node (node (lf 13825851550) (lf 3506497) (lf 13825851550) (lf 13825851550)) (lf 15906218149) (lf 1053955576194228418) (lf 1062977070778040484)) (node (node (lf 119309428007061) (lf 3482023) (lf 119309428007061) (lf 119309428007061)) (lf 101716973740181) (lf 14430134467) (lf 62129722662989)) (node (node (lf 12819095703) (lf 125356808634426) (lf 12819095703) (lf 12819095703)) (lf 68723839311931) (lf 122610379350171) (lf 132507192074417)) (node (lf 6912548903) (lf 869299194305052832) (lf 14967070927) (lf 3162383))) (node (node (node (lf 7748434236364146507923) (lf 3293521) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 15906480325) (lf 1071984270166999238)) (node (node (lf 102815008792731) (lf 3506557) (lf 102815008792731) (lf 102815008792731)) (lf 1396149973103820822) (lf 121510330671253) (lf 139104396091621)) (node (node (lf 1008894837821505688) (lf 1753174) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557187741) (lf 68725718605901) (lf 15638143161)) (node (lf 101716168335525) (lf 15235342531) (lf 123710025179345) (lf 3522841))) (node (node (node (lf 117110136283283) (lf 3391835) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607919) (lf 16040730831) (lf 16175145189)) (node (node (lf 6241394717) (lf 138548666662936) (lf 6241394717) (lf 6241394717)) (lf 12953526453) (lf 122610110881991) (lf 62129856929839)) (node (node (lf 12013887651) (lf 119861129461846) (lf 12013887651) (lf 12013887651)) (lf 9298023808194401697948) (lf 139103053766861) (lf 16980345020)) (node (lf 58827831861283) (lf 125358554259650) (lf 6913024067) (lf 3457321)))) (node (node (node (node (lf 1376393) (lf 3359035) (lf 1376393) (lf 1376393)) (lf 7315267629) (lf 58829979607107) (lf 13134550210374361710628)) (node (node (lf 117658348609682) (lf 3539303) (lf 117658348609682) (lf 117658348609682)) (lf 12148170899) (lf 5704933395) (lf 1071986469458493610)) (node (node (lf 6375596059) (lf 123157382692916) (lf 6375596059) (lf 6375596059)) (lf 105015911276699) (lf 15101272217) (lf 8855513644349823500462)) (node (node (lf 125905692598437) (lf 131956697071716) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779568176) (lf 52232909938767) (lf 3514795))) (node (node (node (lf 3422724115) (lf 3227973) (lf 3422724115) (lf 3422724115)) (lf 3288719403) (lf 5436448837) (lf 1892455)) (node (node (lf 7969822186296669536392) (lf 3473779) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973625493) (lf 8043744303020015894674) (lf 68726792429645)) (node (node (lf 53330676293663) (lf 138550948364346) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860077) (lf 999920078253867210) (lf 1085498367919587504)) (node (lf 127004935774371) (lf 4765294659) (lf 8265145767599913156766) (lf 3293455))) (node (node (node (lf 46731190509587) (lf 3391829) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 5436465227) (lf 1071983720075411622)) (node (node (lf 120409073885339) (lf 98966247473176) (lf 120409073885339) (lf 120409073885339)) (lf 4362543157) (lf 990909030104334484) (lf 139104396091565)) (node (node (lf 2885984291) (lf 1884262) (lf 2885984291) (lf 2885984291)) (lf 139100906021045) (lf 53332555767837) (lf 15571026104)) (node (lf 128105521160357) (lf 1613893) (lf 1013431976714764496) (lf 3490077))) (node (node (node (lf 117110136348821) (lf 3375457) (lf 117110136348821) (lf 117110136348821)) (lf 1080961229026328744) (lf 14966972615) (lf 1080992019110461608)) (node (node (lf 85837127663781805736280084) (lf 1376296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288604825) (lf 999917878962176198) (lf 61030076833839)) (node (node (lf 29139809902627) (lf 128657222615126) (lf 29139809902627) (lf 29139809902627)) (lf 4362592315) (lf 123709890928797) (lf 1949918)) (node (lf 129204361732267) (lf 47834057990211) (lf 15504023779) (lf 3244331)))) (node (node (node (node (lf 1679533) (lf 3178813) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 129206509478091) (lf 128108474425509)) (node (node (lf 48929945346069) (lf 3457387) (lf 48929945346069) (lf 48929945346069)) (lf 1482805) (lf 6107586627) (lf 62129722712165)) (node (node (lf 86441664369572614550798358) (lf 131953475846196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855787295844221082) (lf 52232909840411) (lf 13577312605488510992464)) (node (node (lf 1026915284316102818) (lf 138553901154406) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 11806208974138999439392) (lf 123710025195679) (lf 3211529))) (node (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 14027432139) (lf 13208364209916567371846)) (node (node (lf 32437539397651) (lf 3449251) (lf 32437539397651) (lf 32437539397651)) (lf 828761849185206420) (lf 12544200349672429731860) (lf 139104396091627)) (node (node (lf 10625612834976808796184) (lf 119859653066816) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723839311925) (lf 999919527894007962) (lf 811091)) (node (lf 126455112851618) (lf 5033746499) (lf 53332689952801) (lf 3178773))) (node (node (node (lf 46732801155093) (lf 3539285) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446959) (lf 7449731147) (lf 62129454243881)) (node (node (lf 120409073868947) (lf 116558433779736) (lf 120409073868947) (lf 120409073868947)) (lf 4362543129) (lf 52232641372183) (lf 9298240007368016167084)) (node (node (lf 6644129827) (lf 117661971955796) (lf 6644129827) (lf 6644129827)) (lf 106115557138589) (lf 68725718556701) (lf 208915598770236)) (node (lf 8560118005452542083208) (lf 1459212463857246274) (lf 1013431976446263456) (lf 3293473))) (node (node (node (lf 954862087519248530) (lf 3514795) (lf 954862087519248530) (lf 954862087519248530)) (lf 1466419) (lf 62128917192783) (lf 13355938164705535475754)) (node (node (lf 14832345243) (lf 123156577386536) (lf 14832345243) (lf 14832345243)) (lf 864792845361676440) (lf 999917328870719638) (lf 132507192090831)) (node (node (lf 29140078370853) (lf 125358956118106) (lf 29140078370853) (lf 29140078370853)) (lf 4228341791) (lf 139103053717661) (lf 15973728446)) (node (lf 102816082649251) (lf 1468229558850871362) (lf 15772475619) (lf 3375413))))) (node (node (node (node (node (lf 141841429446674) (lf 3522869) (lf 141841429446674) (lf 141841429446674)) (lf 1053937981860438178) (lf 117661570228418) (lf 8634112179769926238370)) (node (node (lf 5838659603) (lf 3457381) (lf 5838659603) (lf 5838659603)) (lf 483379) (lf 123159329751244) (lf 130307900334251)) (node (node (lf 14832345237) (lf 138549740404776) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051482) (lf 53332287332377) (lf 16175194319)) (node (node (lf 10773348923201055662114) (lf 125359358771296) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 12953575583) (lf 9298167940976408625308) (lf 3227907))) (node (node (node (lf 1433759) (lf 3408193) (lf 1433759) (lf 1433759)) (lf 12685025453) (lf 129207314800843) (lf 128108474179749)) (node (node (lf 101715631349909) (lf 3408241) (lf 101715631349909) (lf 101715631349909)) (lf 11363464596172608667668) (lf 14295916739) (lf 59930565189677)) (node (node (lf 10671579287) (lf 117660227125306) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 12765570287405265141786) (lf 132507192107217)) (node (lf 56627600613411) (lf 106115557171361) (lf 122610245099727) (lf 3260685))) (node (node (node (lf 12013723795) (lf 3342667) (lf 12013723795) (lf 12013723795)) (lf 12819243183) (lf 14832771277) (lf 131407277777123)) (node (node (lf 50031738707987) (lf 3416479) (lf 50031738707987) (lf 50031738707987)) (lf 4228276263) (lf 121510599237829) (lf 130307900350637)) (node (node (lf 123705863938201) (lf 131954281152576) (lf 123705863938201) (lf 123705863938201)) (lf 95509714830349899919622172) (lf 53332555816989) (lf 1859763)) (node (lf 89464347826477860678582308) (lf 15235326147) (lf 12986944728738332016672) (lf 3375385))) (node (node (node (lf 117108257235091) (lf 3490135) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783085) (lf 14027448523) (lf 16175145191)) (node (node (lf 4093878299) (lf 126454038577176) (lf 4093878299) (lf 4093878299)) (lf 35737953443865) (lf 12617996332616565440534) (lf 1957999)) (node (node (lf 11476983971) (lf 128657088397396) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 121510733455565) (lf 139104127525053)) (node (lf 58827831877675) (lf 125908377247941) (lf 6778806339) (lf 3375401)))) (node (node (node (node (lf 13020446866) (lf 3473719) (lf 13020446866) (lf 13020446866)) (lf 3020251173) (lf 1663051) (lf 59930162274341)) (node (node (lf 118208171532435) (lf 3424615) (lf 118208171532435) (lf 118208171532435)) (lf 3959840787) (lf 5839167571) (lf 129207851638955)) (node (node (lf 2214846491) (lf 116560312827956) (lf 2214846491) (lf 2214846491)) (lf 103916399648923) (lf 14564384921) (lf 16040943791)) (node (node (lf 125905692565667) (lf 138553498501216) (lf 125905692565667) (lf 125905692565667)) (lf 1581121) (lf 53332690034719) (lf 3416479))) (node (node (node (lf 1204243) (lf 3522881) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 1053962173398212802) (lf 1044961022799544484)) (node (node (lf 119307817394313) (lf 3359091) (lf 119307817394313) (lf 119307817394313)) (lf 103915996995749) (lf 14430134419) (lf 62129722662957)) (node (node (lf 14966579351) (lf 126456320278586) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 121510733439131) (lf 132507057856721)) (node (lf 6912532515) (lf 869299194036617376) (lf 14967070879) (lf 3211535))) (node (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 15906611405) (lf 1071984270166999206)) (node (node (lf 120407194837147) (lf 3539325) (lf 120407194837147) (lf 120407194837147)) (lf 1396146674166186006) (lf 990910679573217476) (lf 132507057823949)) (node (node (lf 1008911880453079196) (lf 1785946) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139101174472891) (lf 68725718605853) (lf 1900760)) (node (lf 101716705222823) (lf 14161633475) (lf 123710025179297) (lf 3162395))) (node (node (node (lf 99516339658901) (lf 3440987) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 13893198023) (lf 132506789388457)) (node (node (lf 4093878293) (lf 98967321215016) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 119311441649815) (lf 62129856897103)) (node (node (lf 15235113123) (lf 123159664394326) (lf 15235113123) (lf 15235113123)) (lf 9298023808194401632412) (lf 139103053766813) (lf 139104060407996)) (node (lf 10994520702001000833058) (lf 1026937276964839618) (lf 6913024035) (lf 3522857)))) (node (node (node (node (lf 147339658756124) (lf 3391803) (lf 147339658756124) (lf 147339658756124)) (lf 4094009381) (lf 12175256455500821782594) (lf 13134568224772871192612)) (node (node (lf 1253401) (lf 3359083) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 6107619411) (lf 1062978719843958954)) (node (node (lf 4228112407) (lf 125356405981236) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 1008925627905638552) (lf 1974385)) (node (node (lf 125906229469349) (lf 138553766936676) (lf 125906229469349) (lf 125906229469349)) (lf 11806208975238779568160) (lf 52232909938719) (lf 3547567))) (node (node (node (lf 1812127763) (lf 3342661) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 6241787981) (lf 61029808365639)) (node (node (lf 7969822190145161576584) (lf 3506547) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996881045) (lf 1744981) (lf 68726792429613)) (node (node (lf 35736342732825) (lf 1572928) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 999920078253867162) (lf 1085498367919390896)) (node (lf 127005338443943) (lf 5033730115) (lf 1843297) (lf 3326223))) (node (node (node (lf 46732801122323) (lf 3424597) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 5436465223) (lf 1908841)) (node (node (lf 102815008776339) (lf 102264782405656) (lf 102815008776339) (lf 102815008776339)) (lf 3825639465) (lf 990910679573102740) (lf 139104127590605)) (node (node (lf 3422855203) (lf 1917034) (lf 3422855203) (lf 3422855203)) (lf 139100906021037) (lf 68725987057741) (lf 15571026104)) (node (lf 128104984289417) (lf 46734412128323) (lf 8302034753247350751392) (lf 3440927))) (node (node (node (lf 810733705035423890) (lf 3408225) (lf 810733705035423890) (lf 810733705035423890)) (lf 1080969475564880044) (lf 16040714439) (lf 1925227)) (node (node (lf 10805813403) (lf 116559507521576) (lf 10805813403) (lf 10805813403)) (lf 12953526441) (lf 999917878962176150) (lf 13503521126143666798638)) (node (node (lf 55528088969251) (lf 131955757547606) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244511) (lf 139103322218701) (lf 1949886)) (node (lf 102815948431523) (lf 56630687883331) (lf 15772459235) (lf 3260715)))) (node (node (node (node (lf 13691617436) (lf 3244351) (lf 13691617436) (lf 13691617436)) (lf 11611234469) (lf 129206375243971) (lf 130307497681093)) (node (node (lf 84628054252200188107210772) (lf 3342701) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 33538661834773) (lf 6107586579) (lf 68727060930667)) (node (node (lf 10805829787) (lf 138550545711156) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 12765570287955625001034) (lf 13577312605488510992432)) (node (node (lf 1026919682362613922) (lf 131957099724906) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 106115691421881) (lf 15101321431) (lf 3227913))) (node (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 13758980293) (lf 13208364209916567371814)) (node (node (lf 50029725442067) (lf 3187075) (lf 50029725442067) (lf 50029725442067)) (lf 846776247694688404) (lf 12544182333624451366932) (lf 132507057873101)) (node (node (lf 10625756950164884652056) (lf 123158187999296) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723839311917) (lf 1810525) (lf 811059)) (node (lf 126455515512999) (lf 6644359235) (lf 53332287299617) (lf 3195157))) (node (node (node (lf 46732801187861) (lf 3359063) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605737) (lf 6375989319) (lf 62129454227497)) (node (node (lf 837756402579759250) (lf 117657945423896) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825541145) (lf 12617996333166656897094) (lf 8855504637150434525356)) (node (node (lf 11208532131) (lf 119860995244116) (lf 11208532131) (lf 11208532131)) (lf 139101174472885) (lf 123709890978005) (lf 208915598639164)) (node (lf 8560118009301034123400) (lf 1459221259950268482) (lf 1013430876934635680) (lf 3178789))) (node (node (node (lf 1237015) (lf 3539297) (lf 1237015) (lf 1237015)) (lf 434227) (lf 62128917192781) (lf 109411845445267746617638954)) (node (node (lf 10805813397) (lf 125355600674856) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 1777753) (lf 132507192090799)) (node (node (lf 55528357437477) (lf 126458467762266) (lf 55528357437477) (lf 55528357437477)) (lf 11732417495893935505438) (lf 9298167940976811344076) (lf 3162371)) (node (lf 129204361715875) (lf 118211393151171) (lf 15504007363) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p1825355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d8e26f863d10cb27dc4324b618812002c00683cd16bf0a6c3a54b5d86aa0e32415c8ab10552d6e331864e96b30cf43af48ab915a22aa5a0cb4109bd2d5e14a874a949f128c27a485b90b6293c1514b558d3a2d3a25ac009001a12d25a9c9bb10a52d46192876a969f17943094b4d859a27f416547b18f6200925a5c74d075d21ee43e887a96931a7c3ad4a13942619f25a3c13b16122d042e14b45864a1d7a5a1c3330ebd2d065518874967f28dc4614b3d91a2229259dc29106392ce603980b8966f170c3af8b35918a21da599c6e90bd618f2598c27f05412cbe1b9871f165b1b9c3bb4b2b96221d2a594c18114651a2e3458322964f143c5554b258a0e2c8e09d85c2964301741524b1f835a18fa58ec1ad16371d0c58cc63f0f1f1e3c458480d917a2032447c8bd111d2c5e2fe8690962b219c43e8810815b02b4052804c96270b2c45888c710152c46004800b0c0d2c3e43088c711612c360d68b0b84c6072a584c08509c12bfe57f82a2960f098c38f4b058a7e176a581c59b0bb52c0624784ba95ff2a8c3fe4afd8966037a57dc2f10ea12be624784bc905f158c3b647978f2e20ba57bc48f0aa612f4548876295eb0a1c16647918f222212579c37505992bc6351875c8d4b179435283db0c21202633387508f8f202446887c695df0a1c3a1478391821e0a3d1c7a300492bb604282ce95d709fc1664ae9826a0dec1cd405980b20a8a25fc05d097d2b9e193839695cb069431f47a18f42005a571c5890bb52b8624789c580ba12f2443c8870c211e063c089c495bf017415145a78956169a56ec1e703da148428f8adb8182031c20a8411137d20fe45f883e86db0f1421f83ee86d70db400c836a95b3129429b4a6995ae29543698a6895af1db43b5857d14fd2b56023809094ab0d8c52a4ad38892111431547058e0a06e43274acf959e2b462bb86d70ed12b3e53887690ed615e452a4acd941610aa565c7750ef20e1c5104ac9889e007c2bc86e2958f112c1f44ac58ca21c140dd4ac392a22b06286894c957f112c1f74abd92b223d432f895295771c1439c4ab595621b5c36c8ab4957317d43174ab795621b543698ab58f32007c559c3630ed92ac63b4876b06c21e624edc955112f196c47a47998ade276a28dc76311861e6444b88af0cf6146c3a14aaf8d3618aa556c22b003d2aae179875295530bcc3a84aa78df61dd2552c8c90eb5218e45e88629547234442f4821946e22023d9c7b31142208254fc36706ca2a7a550c5f70e952a7e369801e8f6f0a441a482b88f1b00943c687b6953b0ccc1834a8189562a0242ac855118e21da54dc3c308112a6606e8322952f1b3c00f4a9586be1db23f7c7970fdd1fae45e87ea94ff1b4c53f4a938f222002548c79110ad2a3e2f1863c951b11dc39c4a8b8b622a26388877494b31ddc52c8778950f09440164a858cce1d3a40ec7ff104d0d1e40e834695070bb43a947ff918e1ffa540c59909ed220e463888294ff1b5400f47cb90fa1f2a53ec80914f7234441247cf917e1f3a53cc3e7003d12fe24784be8fdb0cb43af47938f261fb253bc74314eb1ff446888ae8b4f169c539c4270a7929c636c801e94df19ac536c2f70ea129ae380877694d315ec3b448c5918e2312533c50d0e9d2996284875494c714243a94a618a1a167c2ee84f709f612b4234840894bf26ec3fe49b9870626e23c7c78f111929762cf84f694b71e5c4034a598b66295e384802c94ab0d8400f47958f2a216a443c4bf10b3221c456885894a70a94528c85b149f21f44024a4d918e2152525c2f10ea929264f68802948f16a427e4a458a8a1d7a3f2c8bb0fc920563cc88149487198c3a74a418d861daa231c3f909be118c31e4a3f85da1d422cac4970b2a0fe426f47f78fa622843fb4a3d85020ccc1504a3b84fe0b5c0d682a50c8228e63fe8a3791a2222a51ac44b003d28ce2f18612946304242c28441089e1a5a517c5150ea50d6e1ad801e945b12443a14a0b8882282a515c4a30a1213da514c23503dd289e1db8433082e0f7c41f88bf10652896317862d089a1b4400f4a238c5e18b422683e8944311dc5074a1f8e2611dc0164a1d84061a6250dc5e50d3a19f250cc1b50cd6194250bc6f90d3128562f286a30cf5284e4618a1191a2225a507c2550059283637489888fcf071c44588d10fcd282e221876894131d241878536940f07cc18f4a058716280e1c4802c940317ec3a549ff8e0e1dd24fec089010e27d24fdc2cb0c7e27e640789f7915a22424fac1af036226ce4d9800693e7013c25e49f1871616cc3be49ef81ba14da4f6c793110d27ae04282cc93d306b416549e193c2217a4f3c5af13cb16b401649e38bfa1d2a4f0c79910a5277e318862b0ce2066a4dec007030626f24eec4b30962003a4edc56d003d27664e9832293af0d6436549d586b20d5c00f49d3852e274614c800e939f1a4c34c822f139b110c00f49cb8842007a4e4c70f0f5f1c3401647a38f5e1e1600b87850f45271e374863e938b1dfc00349c38c0610a434b49c18c06181400749bf800e26f600b877f117e1e824ddc8d110111b2e36586c9003d26e61488349063926de35589b5867a1d724d9c0250f0623043d749b18f5e00923c8c791119126be1e383c50d2126b625684af001d26ae0da865093530f9426949a780e6134a4d2c0f9003d) (ReplayFast.packedGroup 6 0x222e59e888a975b10941e94bab892e257a5d3c71f0eba2e9646288a6952f0c8c18d80fb139d1e6e01287ad0f351b7626e82ce8da31b4454b46db8db6007436e4b2b80962caa41cc8bf10712e1e32f8b06970b006c00c86de96fb12942b4876d15b229ee29a822f01f6282c00f485f85ba04ec584839714f6217a5b0c8c910f215643af80eb0b852d762be857b003d2c662bb8579003d171e2c885c708ae137a577c01b003a0da253ac50116012986498832d128929662248486945b0d7c5ae48b185b6201e143878f86ea0b2a157c67315f50aa65cb8a59172e0aa438482470eea167c5d68673177625545cb8a0512462e5c5dd880714ea0dcc50282a904661c2412383850eea16242cf8bad055e0a1c3c788f4912322c43a1478f85520e143c782d305b60b7c3a9850f11b11e3e0d68bbb0552091c38487750b3e2e5c5d68ba70e6e1af45ce837314ea201c26c82cb1016231c458878f170a29fc0848ad712951e3e516894e855f195c3368ba712fa25044c8892d11fe1cdc53f828705b606b435e8b8701c60b2c4c9876d15ae202c40785eb0a7e258c46388ad0922205c43688910a422b7428f863f018a0c1422e841106521e8a154cb97140a0dcc4038bbb005a16cc1c38123025a1dd45538a610dce2e9415484ad081213ec287878f15de0abc32b866d128226444c9892d11ca23fc1738287035a27ee2f589fa855f201c577875105fa0abc366895295df1d14339875105e2245c4d686cd031618b23c7c8070f1e19cc3a882f112191e3e5cb802d055228145dd8b97005a16cc3ba8aa713b62e7424686e712aa248c47a81ad16322bba157c76b0e760d9413942a98b661dd4373812d14562a9c1c38b97140a0dcc53a8bbb16c213dc27e850f07e62a6c20483cd0e9609f45d5876b055e0aa431987510cae19cc4a98b9d12aa2df447d88f70c7a1e3c5164b7d975e24dc1738b7c975f236416d8b7c97571b9c36687250ea20b4c1788953173a276c47a895516fb06b45be863c94eb2e5c2d484ab0ef21dd45538709005a04a409685370a7a13f42b68bb2900f2eec5cb829d100e16a425587790eea2814384802d025a2d82403cb9714b22eec5d58a75172e28145d7880709fe1424287876d0ed614fc366899112fa264c496896311ca12442f5828100ba12f45dec85311a222bc5164bbb972e1c045b28a850cce1ddc2d98bb989da2a1c3294bab972e1af437d876b0eee28145d54a75972e29d42848bb9175d29d65cb8a7517732e7c5dbc70916270e243bb4a75975e2c4c28786730ea20b4c17b8a74972f16c44ff4a7592962e7413f8923129e24dc46d8491064e017453a8b96975309ac384873896272ebc28488070ed61b3435e869b16261c045b286670eee13b432686530c0209440dd4b1393b62c4c5da877913fe09fc01689db070e2ea2589c70916261dda5dac5b30b6200b25d7c8070ed61b3435e869b150a1d3c32b86730e4a1dd43bb85a90b6216cc56b802d16270dcc1c2827f16262ea65d48923064e24da589c92d12820c9c1408b12900f2eac38487070df6201c5d785a9095615b43bc802d025204b429e84fd17670f242164baf900e04245d587070e121c045d7801d005a16cc3bc8123025a29845158580975f201c0848bab0e121c1c14e8369175e2ec62d9802c8c6719b43194baf8e0e1c245c8c779070e00b2403cbab04fe13643b486cd0e4a2e443a8874f05a6143c4034a7594ea0a8a5d2c72717492eae3ba87770b3e16c42d98ba317560e341238bad8e6a1ce4369848697571ddc3ba85b10b662e8c2cf85a90cae199c3368673174e0dcc192838d048e1cdc34d87670d7a2e345c4827f16272ea44c8899312c625044be88ff035a17ac51682d516252ea647a82d7172625525c4c4a317112e9e3978ba5890e111c3b44ba3870a00b25cfc02d140a16cc3bc480789fe1da436983250e121c1c37d8ac311b629fc02e80fb05462e7c403894f106212442a0885d09792e465c8894b0ed21c943a7850912992e4e0c08b9316512e8609684fc96c32d8427e4b99801600345af4b918e021bec4a98b9d0e121c1c3738b9112ce25940168769021a1a6c39286d314fe1d3c071835901f613fc4928281173e257c24b8b98973f279c5cdc5370a720f3c2164b918e021bec5ce870717222e6c3b44b9d8bc617944cc4b9b971a1b4c25284d5171e29fc5cac0fb0a752e4637d87070ed22e445c68b951736135a587caef161e2c225cdc5110a2613fc53f8359129e2e5c45888c710c2236c4a8858b16112e663a188b5116222b4463889d10c219ec33e85950822079c5cc4b958ed21b4c3928a7f06b22e525ccc1eb0f451eb645f87ac972f248c1408742972b0a743a784c307d6002c00683c716bd2e4e52482a097232e34369848d092e135453f8b8f01f614ec4a74b8f878a10b25c6c10514fd2e2e3a18b0f09bd2e1e54f8916970b1da43b68b85170e29fc2518105171314242684b87953e24425c2ca9f121d2e0e14082a0970312ec42c861490cb219426f4b7f816e02e401e809496fb27e41654b7b866623243b14b7984fe27aa5bbc6a30eb52dd6131872296e719643084b71864a1d8a5b7c75b152212ea42bc8bd10ad2db63858774910b22f444247c9917a1f225b5c68f0a792da613f8b5905aa232440682cc902720c44094b678092037a5b2c7010ee9)) (q (ReplayFast.packedGroup 6 0x1eb44d887b10f0e1e8464f83d6998f059c10241c98f3e069c00881c8996f0c9c65b4cc590b62be2661c7b51102184a660c0bb0a6d32fe11c823f038d0f5e24983d7097532f616b88f49977005c41b83de8fef17944ab40cb81961fdc0f84cb98bca25d2559c56f15650cbe197817d170532de02e8c07196b20741514cb3891e1382658c327026a0e5a657c281066232b602f82a2995704941d64ca98fe626c2653c5f70d8e18c2652c6ad08fe1c7230cc1810c3132861b18a551416113429d8ca109a91f063e087b094f71db43b48a7b0a6d317641c856d0ade31725cac6cb0ed52df62b4876d0ed208bc2528b7d172a1b0c36b801f01f6041429d84d5194711c43ef4b958ad21db43b4822f094a2df45ca8105003e282c29d8ca1807e30925cac22f094a15a426a844d07d6007c1e28b948df31be43264c9f8aaa15443c24a5380ba294c4e24c538a1e314a64ec9410cc6250a64dc4911295271628389c49933127c3c34c978ed61db42be86ca992b14243a74c93893a2122648c1ab034e26ca647c62f0c5608b40cd4c8d95a6121a645c26310e52b363618acd16ba1da2566c6d90bee1dac11582210c621a4c34b83e508e62b32644c419107e1e82643c769190b1dac5058c7e990720644378add060932062fb86c30ed21dac315844b18ff04242c04c7d837631ee006815f144531e64a88501129531de13182e1072931d63a78c738cc625523abc2f90ead31c616a82a298df11dc2034c6d8bea198c3264c6b894e0f941e94c698bea18aa10dc17f0652097c0f3821a8feb1e1c3fa81f098cf0a1c3dc4c65818e26fa631c2d3054531862898c5280c7018c3c087bc98bf20e42be857b18bb1b2c52a876a98b7261c4b8858b12f921b6131886c87fb0f7c0038836877f0efc22b84bd0976015c21a83fc98b3206c5088add0cf91f4614187870fa1086e353821a98af178c2f48c4e90731da43b683630d950ff61ef883310721e042f783fc98ab145c3a94c5385f21d4a628c44b0ed11f6e3c587da989f11641fe883d800e20f2626c55107b612ea625c9130b162442624c96112be162c4ae4c4793621efc0304c459362210420c48af864e22ba621c287059531060fa8694987f134c1e184f8987b0dd41968394952f080c54b4c3b88fe11f43d144e5810a139261cc125029930de368801f186b0f9c3184c33849e094c0b841b983721952618cbe70d2130be0158471185b1a6443e8204985704bc0494c29931615144c04c278dd219ea612c12b01bd308e5ce86a30c2130862f28610981f303c4cf86a31329307e3028c1d85261d2a60dc4a70c061d2a60cc12f0129305e2ff864c941b28344c54c1585261d2c0b282b898270aec16082930339304616d82dd11a5303e34f86ab1325303604288e0981700340b6842b0d3130262698107099d2fb614a8b9389521d2a45cc567117122fe1e283e1117d22de0048295116d23465a1875b0d56245a463c3330d5622f4549875c9183006c06f44db89b60b3a45fc69110fa1b92438c16110e122f60c08a3c9177196448048b98a5615ac43e801e916f01b445ac2bd057608ac0ce48b3894a10a4210852b07d6133a457c28105c2060415048ad86ea0b6c1ca48a18bee12941f2889188520f4a43ec69104461a62439c13b05ce0e72438c21f033521b6143837505b606b4165886b94fa0e520e5c2db035a072c00885051611219e0bf8a3290a3196c5c948238a022bda00bc823002d001e41180068fc3208c3f047c590461f12012c87300491e264398788909b21cc426483b90e620ea3eec8730fb91e2e450878a908b2284422478791761e1a3e0c8bb0f811e7e45d879e9083230442047f391821fca3dfc8c10f7d1fc645f87f08f7322f43dc4849918e2242418c8c710d9205e46388168f6b23443da481b91a221aa01dc83100751fee418881a8f9b20c43e640f590fa03d23d3c87d0f4d1f5e43e88708fab21f4433421b915a086a3a1c8b90e851eee45b87428f7322cc3a147b5915e1d0a3d5c8b50e85128642884a088cb2124232421b8ff6086a08ec7d7023903d63ea80f480771eec01d47a78f7200ea012c7b50049005e3d580168f4b1e9400b478b8f4e005a003c78b000d1e263c480068f0f1e1c0034a1d8c0a2872595c04916552efe2fb8bec971f19c45364b298cb62ca2382c6010e09285e2fe8a169433180450c47b785da1eda514c2e9177d08361068a288fbf10fc5c7477f8ce21d520c3c5e30bda17bc00381870efe22fc3ef4c0782760b8c1cb4c058212161c601c01d06e13006213853497ff109c34b4bfd8d7a1daa5fdc4270d212fe623c846b0e712fde39a846d0e752fd611483b097e7277429a4bf18786194244ec8ad1139200645e88009133231c44c4bef81ee0eaa5f6c6c50d2210fc3154beb81fa0c725f4c12b06392f9e35f86c1003d1eb63d6802497cb088c1034be38b3e1de25f0c241047e0b2a3d4c01710e61ea25efc69f0eb92f762a2895e97b709fc04282d9059e2c542724bd9918a21825ebc103003d2f562f189628f071e0c0034835917620d25e9c34f0ed52f4634e8966979f15143ad4bcd810a23725e5c21f06352f2632881a5059d2f1e0d785ef0c7d1ece37786f1004a1ecc1bf4bc588861b825e1c20306352f0634f8966977f065c3db4bb38b521df25d7c11f01ee053259ec6710ea1) (ReplayFast.packedGroup 6 0xa540074e2580da01d40704d87894a361c56c48558a02017c70f885515f1211620c88450fa5388e25484a7001d36b613f8dac9c4309fc16a82ca9c3f04e42aa85c280f7010c03d4e1d820a01da70dc6e9123538664bb892718ee24ea70bcd1705960b340d6808511cd38564778919123a242c43689089a2f25cc68b89269c271d340ec4e1184c21e8a682c3b51a09383e08480fd063d1ece16b87b29c1b11341f54e0b81f6037a704c36516b9381e3558a329c0b087c10246eb8dd61ec2701c35f02061db2700c0ff075937fe081814c9bfb03f40704dfb8bfa19526fcc2bb057e0bc40ce4df7867a1d924dec3db07b226f2648c5e31bea37cc65f8c9088bf138c22f84e09be728cc4338df2992332444d881c7042a1e1265fc1ab197e18fa571c4e115c6027a6fac17f1be705dc4df4df1810a027a549ca93147937be38587768e4f1c9c2ed4ded892e162c26f4deb864e0a044284de98276027a6f3c5531b7e1d044e24de5892e162c2704de38aa62c026f0c53508f21a426efc70d1bbb16b43be4ddb84c60cf45d34dd9918a209a571c13315c5375e2818b089bab152c3af4dd38922152c25e4339867205f41504dd184220e5260cc095183204b43bc46698cd2193a6e7c827118a2d626e6c20107120c8a6e5c33d0729372613f82d506f60224166417582fa05d2656c33b19592b9e16a837515cd371e09080949b8b19ac3aa4dc387b21e1a6e0c5eb0f7536fe19e805d0aa60a8c4008dbd91922d626ddc67305f9216e02e850310b62b826dcc7530e9e19c417e4db78d561d926b6c1ad1ad936d6684875c9b6706ec32a4db18066032268dc3431a3536be25284d49b5b178c5c5455b8ab61d6a6d5c2cd14be0a8a6d4c2bd073e0afa6d3c3b7082d367e2488d9e9b4b0e8c2ec4da385f228ba6d0c08909c12d5632f8b549b3f01746aa4cb18dd210de2f58b1c86ef092413a40f386ee32c2075c39b01d60e52076c435086e2c02074c0f3072e03b40748af881e703cc0778af897c309745f0871e9b3b166c3bc460b918a1d6c52688490c1612ea6cdc13102560c7a6ccc5a313fd179e2f385e90f01365e0ee81e1048a09da6cac50f1b270bec3a948ad84c622b257fc48f0a06017457f8b089ac3060432f82631ac220a41ca4d91817202d4090814e9b1f21542e14d8d87061de26c5c3db07b226fa6c4c7b511852786280848f161227844e24d8788e214ea6c2c249075d360e094838c9b0304940a746b78d6e0cfc3b24b4f83062d3a6bfc6c70d8a007a6bec073057535ee00d80190dc526ce1fb83f9136535e61b28367003d28d63b5876906ca0d9c51a4d778ed61da43168109155935ce1ab83591ae535d640987429ae72d7400f844d0ed135c65be85690eda1da41ab83591adf113400f4d6d911a18fa6b5c31d04420c8a3d9c27f0cb2178c5948851035a220419e8a37137618fc16782cb022e1eca6b4c32d10d908ee11d815903dd359e59d8321049a2f926b2c1970c59358e19e82e1030235826a4c5e10e8a35243084d27970e220c4534b558bca349c5aa4137868204dc1ce4d61910a20043098d5f8e7e0a8269cc5730ed21db41178d39003e11242ea85df074e04940a54d398202041469c43dd88660f726aecd270c21356e36386c505720af4082801e9ab3110400f49bd82f626f237cc5fd0df1355e2f4828310913556199854b14a30a8c52884bc9aa7049c0484d518bfe1804007423d859a08f41674d4f80a20a141514d4d89a2134c0848a78938f17ac4e34c2d8e8e30b26a5c4f908ea2a6a6a4c3d5099d351e248852084e309c439b4d458d561c726a1c8c31036147a6a0c7fb119d34fe3ca87ba9a7b17943dc4d3b85c62b7a69cc57309ae34de2ef85d908d611142444d35845e0da2699c5d90bba111c23484889a630f0c1f54d2f8cbe2d52696c2d30ea534ae2bc876c96ab06045aa4d29891e252a692c5110ea520e641c85791a49349e4f687aa94e31b5c5384d2590722e541b08b188f4f12441408057018e1e9a691c5eb1091348600b884e9a3f1a743084d1d8cce1d522accd1d0ab21e842ab86b10eb515662ac83370ebd347619a8d1b8d661d72672c85710c621ec57c8ce519653466173813b0735345e0d68c42834f17bc0d3863e9a2b0f14689c43f07d5344666f8b4282371e1408d479f8f3e1e92078c13901e2170a687c4a50ad21342686c3e90c612a4e5498b429a170b9456f4d0995260a8a683c04f091a134a682c49909bd340e5a18b350b8134063318754996f0b8c65b4cff891e137a63bc32718ed33c6678853499fb1aec3154cfb8c6233e6438869699e7151c67947db8b861704088813d08fe1f6a67bc327180d33d6302874a99e703042904cf1825614ea677c429001d33b607c803f00ed33ae40b882686631b0c3b7405985020cc402c4cb7850232da674c6b710cd339e196813b072d339604c85c297bb154c5ee4ce38a8a253a670c13d0f5a1f6208dc11b0b2226c266fc8cd10f6170a66ec0310936138266dc43d090d0cbe5c1832f02eb05d44df4cd9893600dc2704cd787ca133a24ac49500ae12f266ac9f70f550f5e3d683d7136132862b487690eda12946508a7a99a7179448d4cd18a7e0c943b64bf797ee121a667c76d0ed61b643cc43d78f420f5c3c14ccd908226c2249c493092a1e0a665c3d50c5d33262fb862c993f))) (q (q (ReplayFast.packedGroup 6 0x1da277fc7751dfe1dda7a2c5b50ef930d63898776898b13141b28367186913163a482bf1e861314538876e9e871d2403a82be9e830d341a5801e9e7f1db43b4835914e1104620887a2986b1d1400f8a7118693cf61ab8b5c9ba3179457886a31425085e10b8dd09e7707dc18d4f398eee1de41278f3788f200b26fec321063604a46fe4f3581aa007a799c56b0ace007a285c4a30a16134a798c0730202040c6be874909a1398e2f28e629e5f08ac0d04f2d9af21dac11682be9e5716243bc4f298e8a113422784d49c87065c6b2862f089a390a279c4f318553c9e0d689889e4b17642ee844709112cce59989f905993c8e2cf8be30eea0e2c51084f509f612bc0484f2182120dba78fc22f045a0b02690cdd91ce503c62e080f11a413b762a98b76997f04d42c98cde9607152c2a988fb160623f25f4cba50e39185623984ab0a7a291c29a846181fa3b721c8c03d01210d1e0988be8822f0b5c0d6865b0bc6060430a8881111228dc4dd87ef14b63a1c32082cb059e32fc0e382a1054a118408b8213072203bc3d683469e3b1d1c3288c171e37094c0dd4a5d8a1a29722b8c5710aea007a78cc5670a753c5e34b8691049e0812789c6911e261a5278ac01303b130c637d8c310d2a1ddc789c6051e2309341024f0f8ada15bc6bc8b949c6738cc3b440bd820e0aea02ac46f079210aa01dc7850f06015405e803a9e1b1c4c3be4edd824e3b72785c0ff02953c2634f891a830b06b40d781849b630cfc1308394822b149428f81151b61023e047800e9e0f04b40264f0588ce336a781c4890ba93c062d7802c8b7b123c24889110b52244a249c13518750cde0da81dc82ab143427a40f58aa62ddc465889d14362854461881b1156232444288cd0d46179472c86a50c261c7438f83d902aa083c23e8235187626c43f9884109261e0c1068417018e015467983370b7a03d277fc131070a168c0164efd8852101a77dc2871dd93be614389089def11042164ef58a02162c2e04af385aa2bca779c943127e251c4a0893912763bc62f185530d563bbe2478eed9b121d6a775c933125a23c43d9892e9dd3242c484832d1c293b9e096838c9dcb14f429a80fd01bd3b8e00c85869dc324cc355892c9dbf01747524edd808a037a760c7791d821dd276dc90b11aa242476cc2dd06ea339a76bc65912b13b56387802c9da3178c7684ed38bc62dca70dc91d1c362462768c63d0cb619644824bdd97ba25842a5897a99ab33545994d8f8a0e04ec6c789c49bd301741718de89d9f123c2808b8b0e860fe41fb881316993b361c3838b12920c9c49a4ecb8b623b2638687749d8f1c3c3bb4ae384aa1c523e5c27f091e021402e850305b227ac4058811149a1f2c3ea84bd0a7e2b8a762ca77115d3b0e1c38ba29d8304b4510485192e224ec4bb88f9067a1aac17088509d7f094c0164e7f98ae237a738cbdd0eb5381e4738c5712850efe39e83be8f671aac3d94cb18cba32c26aac4911aa9308e2518e7095ff09fc57f4b798cee308a5a7c2d916f11a9e32c8e068b071a9c5a7457f8afe006c2c14d6185c2358242fc50510bd39363558ba69aab0a046aa4d9f8502367a57fc2d915fd22fe1e388be98171d1c6054c3f894e30fa6f5c5e51c9936fe1708dea98af0b8c6df433985c20ce2433c65b10cd313e1de8c4e87830f0462b4c2f88f230ba674c65b19d106e630081b89c9718147254dfb8e1637ea1eec3b707b931ae2fc8c6a998f092c6634e5388de39fa30fc61f1ca538160b08e049aa701146a94ebd833618c204fc09f0f9a217275dc34f0ed93ae61438d229d6f0c9402782ba9d6b154c53a4eb3867a2cc616a8b3097e32fc41f44eb1852e1d2a757c4a30e953ab6275874e9d572aa428b43cf879e10aa754c00900ed33964648ce511993a9e3368a3e9d4b0ccc6da4ea380ba0b641514ea1865a22b274fc07305df0bbc15e4e9d880e26aa74dc3330eb93a660b481ba89b7136c5844e979bb222b230cc2d7030218645248b829d2b05840ce4e9386aa1dba523c4ab148d3a46004807c95eb0dd457a4e8f87061dda746c27f059d3a2e00580769d13314c0484215842a08641ce4e878bc618fa6f3c2e31bcd3a162a085c29d071a8c2f28af10c260c940b982b89d031abc3d04e7f8792102273ec4af0e9539ee35e8768917f0f9445f4e79868215762ae875e9c2309747084e778d66098438f4e758cc61d424f7c4b313dd2abe3ad83d5155d39ce196875c9ce31d242578079057d39be19f83949cdb05cc5194e6b885214d2597cb2f072939a6131839c9ccf0f34204440d879a1032732c0dd0641398e35186129cc30cf41514d219a42120a72cc6ab1cb218425b7c69f16dd397e447863c9cbb154c5a443ef878e0fba72dc0dd0a7539664f688cb0eb5395e1e383ea9cab0b5c4284e53878e3832728c849101627aa727c07309a1393634e867a89b71d0426d4d13935e344a725c2030d2d390e15e82b9020a390a724c2910572391e1a88353003d391614985fb057a0ae4316862f020a1134721c22f003d39063358a4a95c3140c5704e3d894638f271fc5fb0c6138f628484ce9c77113c084801e9933127464c4e399c6a15e458c8a7f1c6f0d5c3b54e358eda1da41ac8a7e9c671b2c1b3876c9c6300b42d98e2f870e1de2716c713070a1dda715c5f90bf6003a714c2931c4f) (ReplayFast.packedGroup 6 0x230672d800e8c33280c30c88c11ffa0f947ff8faa9ffb280c30c88c10c36404472d800f09623ff2812c9ef201e14d2811c02d08e2396e2598e5aa0431d7c2a9896717be25a27f2c911123a242448d890f11de3f9448c501f89fa13d42878d52a03b0b047f1853aa02310fc1e283e89183404430c8a03070a186c4ee88c09a2f345c47c5015931a26244c58ff911f9230680a89e51181406e3ae895920331a7c4ab501792621a7c49950118c32186c501901107ca12947d5874b0092003a808d0150c32189c30d8a0306e640442d687730b3616a43b487df150e111480186550ce227743a5853b04fa012405d8fe3184a03ec07b829b05820b4c179895b1296248c581c937065a0c1c40c87fb101a233c3f68e171605405601487df1fcd404e1408327060d404650189dd0a6e14d409487df1fe300ac1c648c18e9614dc29a8049201d1866460861914063eac06e8315094a3fc2807c3c5001d18663b48618a01b0bdc33a500b9f0e13e2804c9331d4a2472803c7df0a69400e1e184068c3323042528a031f5604a480185ad0ee6166c5438445005a04a47f1837307aa195c12383850e6e18641e183c70caa40164ad8953126e303c7dd861113da232c74dce731245186605d83d50cae003c02484d116561d3433588b5121a186413f895b181e3a6c49688f11242358619e8d609d37303c74d4445888a121a801c8c12003129468a85349b6719ac6d94fff81ba003a7fec53b1ff70c543a54ff9835a271a460c8c106da280c4ee853b01ba0c547f8c00f078e1d2a460c36d1fce23041b6853b09620fb25f9c5ad17e53f8e01f8fe29fcb0a1c2478cb09a3f265c4d08d1f13453ede607875c9f6b215c6f348c187da0fc400588c086df006c00e836e94073f947db8fb51fea280a7f4c941067a245a7f2cfb71f6a3fd40168247049a095454384a5001a0dcc32b8fe90bf6189c34981711fe21f7c13e82931f5614d47f280bb01f603dc3b784ed037219b433885130e9a14441d8895b19d73ba44ac8ceb1ff224c4481894514c221b27fcc6e90d3e3a6c7fbc9211bb623c2675c92f1fae33ac54e44ed89da101a7fac13102522b627f9c26312813fc625280091f563f8c2684fed981e3fb44cb4fe99fd218147f54fe9804e3ed400680091f56037c00d83ea9f6b3edc0068fe91f6a17ec3138ff1005a036c09885390fbe10841f44ff1852e09440fe81709fdf0e2c0164fed93421a744d14fe99f6e3fa27f5c255049a1a4a7f4c00d07da0fa42fd8627003610fc7f2cfe51fcf04c409485389fcb00240168a8701be093429d874902e13f8e07c80de841300641044fb79f6e12942d685351fc311cc3ba4fdf85022a7230cc99f126626544d189050d460ccc30c4fdd8caa05a43a54fb7801a3ed42fd86271f6e106c6864fdb920224bc4a18c7712313f662f5863e9faf26244978943123233dc4734fd59266251c48e898d196e23aa7e9c969091e25da7e8c9670bd62592793cf2711f93f3e25584f49f9b249c24789249f6f3ed431385fb1f6e00a400680091f96037c00d8d0c9f733ee44b14fcb8b5a14e27e4c3a10e6d3d3e1788f4e9f8f221430889529f8b0bc415c411784fe045a7e1c6010e953f062708fbf810a236a7dec1bf02e13eee5ce89930bd626427dcc553130d3ede14b802b001a16b47db85fb0c4e198c338874b037e12940b883e9062e10fc29c4fb78b5a0a5c7da84a50a6a1d2c20d8e569f6b00341f64fb39f663ed446e850512c13ed6280850311c53ece4b7895d0a0e237a7d8c9b50eb624e42a9893e9cd726742a5897e9a5712c47354acf9a562b3a37ac7450bea13e427b84751ccd06ae0d586f50c7d3ebe222844b0bbd33562f58cd49f5b0d9436a876a89b7218440584da9f5712946c387df0a753ea671482be9f4f15a42528ccf0ed21b0c53880fb020a361c29d87df09a919be39b87330486087433782729f4b2c0425d849112d93e8e00f835b0a490cde0c483369f431c2c3be4f9f9c521d2a7cec74705793e6e2fa866518cb062c511450b80e6142a249c493073503060608c649f33293425d4f978d3e376a693cd2f0d3a349a74dc3331d363e566a083069f271da43b6836314e13e462a089c49f1f1c243bb4f8d829a0eba7c5c4d3181201da7c4c5a30ee919a638086689aab01744908d5512913e1e201800e9f0b12242ef4f83848e1cda7c0c4790262283a7bfc7390e6608a41394f7d88523c5a7bdc263174d330629f8cc09ef30cb46738827118a291213bc1df03ba089413b4f77803e0f9c2674f758bfe003a7b9c22504e911a623484069ee3064415e4f6f976a12b427e4f6d82d2058c0ed4f6b8526003a7b4c44f1ed20eb41d4810305f2007c111831f06362ebc08f82990ac603827b4c44f0452007c07e8e0f063a090c14b82750d7a081a5ebc2f707520eac1378bd68a4b01bc15d435d8a9614921adc35d06b535be5c48e3d020a35ba4e5c9cb0a6d3d9e2528ad9139714d406a89ca9ecb20343dc85ed16993d8e259800e9ec319d45544f5f872a20741504f5d8a12293a7adc5730ed93d665388623020a135a54fcad7153e1dac70487689eaf34bc52488bc9eab2ba461d4f538d8a198c636864f00aa059c34c4f5184c634627a7c18905713d363b68a9f0ed13d2e45785e314ed31be3278c6f0ca10c0e181867c9e9307fc0164f478ae6)) (q (ReplayFast.packedGroup 6 0x16bc30d86710cda195c70c853f0a562ebc6398959121a2d0c464888f1ed7255c7fc88f49c331294268902b1daa3772675ca8305da0d6c26582c081a741b4252861b0e9619c4336862707de36747b5836b01a614fc5ff856b099a3ccc6758923215642441b5904116862324467880d0f2e005482d829b0092011c29e8d811c31416e00a800902da08c413c8027012a053c70cc0b32162416c70c88f8a0b72d3c46d4ceb8a561df482d870f0d1a09e411840d3a0da129430d866d0ce21d2c1f78d9d1ed609f432b90a70a2642a484b853b0176034c007816d0d2e256c67590b1a15a248a857c375128542b61ba8936a14f12942688923214e42ae81d891ea14f013c13e9039214e266c4828947123a0b8415187fd137622c2853d039009e09f485389011286246417082a30ffe209c45650a98ef21ddc6ee85af0b5a3b52853d039214b23d443689369ed72fb47b5506da0da0fb25c0c48f0a022e02851c8f71272243c3558dbea143229c38f506d87de186c313866d1a1a2b1c808801b212e1d2c3bc87770b5e16b4838906d0e29427e63c894ca13b41944b2506fa0de25e281dd03b1291426e4d1855313194196832899ca1330afc15c82f300f1425e3a4853b19e22d9a84ac40909f522c60d688b0a1271d7c81c890916b22482848cfcf176611dc204508fa07241dc484508d8ebe1d6c530869f12661fb44a3508b88ea1022844c69f0e3d0116022800e9e133c2448e5087926a24ac2a98924823f167408f8538a10b19bc349411f823e176a6f0c4271bc1099e1338230a07f3d243498ebf207d420e29b853b0b5a1f7a840c9731612239a83fc975161223a283eccb111a541ee3be905b0a7141e64a18e69120141de19e892097df03ec5f75075924e24ec1ba8d16a0e7021447150718e9230cc4ee4e01820a3802837c96f0aa62572836d011175f418c01642f587520eb417a8bae9bbb1f7c82d8ddca0d70dd44a34ff39fe623fa834c60520ad419e1ba8938a0cb154c4c450638d22093c34b50618e1e310282fc933168624720fac70f03ea1a4a06cc0d9001d417613483a8a0b711cc3ef5059a0023eac26885af1fc5415e01e800ea0ab18147a4869283f318140fc869680d701ac007502b8a6a40ac29d4ef984fe3be2815c12b1fc53fee1fb84de9b8f02e445b8dc701693b6e68a83eb089614d2136c26d0e6d2c067c7802c93cb40bc3af8b7714c126be76d891487df2c041f789af09623ff41e383c5096227947fd43ef87de112c580902b0c36189c68684a520a1413e148904e9e6f09341238230935f0f1c1e284b10d2e3fac4d783170a7a04c479b49e5871227927fdcffb0a79414e0fd86969ffb04c47fe505193a61d2a65cccb912e1413e14b819ea0671d1c3029036a05325e448f8b4f11d93fd60428b689f9f16a47e74ecd852240a26edc6e91bb53506098802c97ff131c5634b0196023fd430d8feb0c4e0fbc225853f20662ffc7f0866d0cc619c46868015094a157c2b584cd098e15a4799874b04fa389c6a08387204d35061b9838d1dce0dac13c8123046202cc0f19041209a35047669034a09b24ac49988f11242235c16b8e17209729f47a84d41a07235045a150419dd2247a819c52b0ee61a42816c2b905820a5403c502796ce29cc0164fe189623f82713c74b183e389a5ffcb011fea186c7f583ef09561d2c7f08ac7098e3ccc27b812d008e2ffc0074fe1801610a48134ba38aca007a580cff517460f94006800b1fc204c41f785290c4e186c225853f07aa16a42cd85ad0e9600b4222829b1f0628d42c3810702120b04179894b1f66256c4a68b0110ae23244ab875b0d3e25625d1c3ef2082131c266856b1fea157c7f081310a52186c2d485ad0ce21d4c00a8ba3026236048195017a096405c3ad4fe187de3f8400584b12059412e5a19049923a2d2448d5047820e042415f4fe187de41042b58ff5094a186c7fe874b16ce14f47f087dea08b249c04288d6a08709543ba5041958e0fba81fc171001d40f61438cb097ff07e4016860517fd40ee19390349a833504182503986660cb44855037809a003a817c92d0fda25027c1c2551f053fd61f78ff5098e157c252844b205e04c43b985a90b5a400c5438445005a1d4c123873707d6002c00683c70e96195414d82f10ce940d649a8949133a268c4368906a0671d2c8198bed008e40c2819c00f012a0a4c818c0b305f940be7fa84a507de40ac005902d878a409a815c3ef08960faa501cfed1405409e30c853c9ffb00a409487df0a793fd61f7844b07e1347e6bc8b5e980317741d187529407220c462875b1a3d186607e812901bd0fbe501861907de409c30d8feb18020f947fa8d132046003a600cffd07de18648088c00a053391c15f502787de3ff430c8d1518013ff61f78619140634ac689c9ef001d30067c086910d2a1d1418b853a87df0fbc68983e514063fd430c861b1fd63ff47f58c01001d344e30c83ef0c363fac5018d1302623ff6617802c9a2718641f7861b140634ac6894c01896630040164d13a022409c1f443ef9ffa280c30c83ef1fea4004814800b005a11e46895029940618641f78ff5094a345429d80df0036006472b8f169a27344c81483ea9ffb186412a8d131ff90fbe1b68fe71ffa00b44ee8535185e11e41f79029803a3c4a813c01d1e2d3ff612a8c411e25) (ReplayFast.packedGroup 6 0x108c0074ee3803a3b8a6f0c53d0882391c59dcb3b064209341034ceb84560dc252bc4b1005a036c29e4a0782423c924e8c8f912e625d40d68fd89397391c14890988c3706b447b43ef9fb2255a069c0d307de1de2294c19305790fc67668291043e272a1e3c2210d2d07ce5ac893681a716a4069416b9e820c7a069c16b0a52112c0f987990ed60d5c069800b001a0f1c68f42f591ee259c4b189391a4e243a0f9c16b089607cc1f8816b08960fbc6ce81f30b0e042408180190b5e16b452b852b0a5214fc1ea861b0cc619c455f8627005a418c4e8909f12b609f44a5894d211a255c24782f493a3383c127877683e70fbc50381f284cb1d6c4ad41f394ae09940b58f33099a16bc2d683ef0a5a14ac294853f07aa195c0f980d3001600341e3802d0e9619d4830829b05e2064c4e882c083e735ac3a3905307aa195c01681f3063e27461928fed1f76256c4a98ceb0ec909960b5852d07de0f9479980d304ca27446b54d63901a2fbe49188f512aa22c449b424b849e092c32a4a078b5a16bc61a802c888b0d5c50343119ac62322132c29703ee0c8a0b5c16b001612c41e283c70622099429a431981be3f8c70580191bf10c463b7853b19e21d2c1878e0a84cb295c0b583c5078e0c44258800b07de09942d685af005a0c642224627875a0ddc3bb4445a106309400d83d50cae0fc482c874d186a2fbc80243198b5a16bc25890830016309407b801b1c1602ec6ce8445078a16a4006862707ca198c3388abf0632256a581d0211606262a651cc5711b52c0e8468bdf1a910c6613e829b0632407416982f31296248c8588b0286330bb41ad901c84cf154c4a84265994605ac1e284b10a7603546788a57078e0c441f783d50cae099c2d6802d04ca0c646f0866b1e2a2de44864f1592b63eec7f68fb11f8e23226f0c319186a19d218cc62707c62afc00f830f063208c4124877685eb3f446c44265878e0f0c1ea865707ca0f847f6874b003e0a4418783191e2a099433582311f7605cc4ad89530c22222452d890d1d6624da133cca302d60f14258853b01aa33c452b83c706220fbc1ea86570b5a1ddc0168c350492099c6f082f5064a256c4a985318a62255a79ac29106920bb47344f1583e619d43a5830f209e08c412482450ca939a618d82430751378633a82678c4e0f8c7a08267003d295e1f78a5697df2fbc6124ca387de3672576caed11b92ebe487818111ed282648d8967128a262c6f488e89397391c18d426783e6099a460c46b08f21cda188c4b119e237845d741fd923a26344bb89691a922784475416b9cd2034c4e58f3b02d614d429b90251e6a28243ef83111f8608ac0158edb0c3619c47de416b8ed2034c79d8e691396328c29d830f01aa33c40fe88c11f8616b40168abf0e9605940b58bb707da0fac33a801d06e2318413482f71e29408e4ba8aff11d1403e35189569e77272c73480d307de403c8128f35052e3cea460cca31181403e65188c1052e0c6c689c16f0e95272e73480d31a26403c4f785350a6e272c50480db0456109c0078605207d403e1f780d32046230468a83ef01a6408c73489d11541344e06983ef1786344c1f780d31786403c00750a186321a5a811ce4b0a662bc25e1c29717852bc614b8af0a01f16bc14c80dd1b9a408a136c70904d93cd629a8537087e3cd27b1c47508f21952749c1f702e139a625283ed094a12cc0699011201e129473483ef1d263d8a84dc27f19613a4e33686270e921d147494a138d3e284c5ef507b92ca42fc4cd4fd19fa217ac4cd90bf13393a4e3bc87770b5a30cc38a4e698cc60fb204fc085013d352684d896897970cf45ef4b01933e2514734890295e3080c19141fd81a60fbc14881fd15e2112c2668f331c8e2f2c7664af183fa1294069829115e22c04265874d1a2a0af43a58e5b02ca003a580c0d303fa129457883ef1db634545804b7985221d2a580c4a519e2134403682910b5a1d2c0078e930522195c725816f16020c6c4ad8fed064a254c6a489ed119642da578c291157d280e3e6888883fb2b1c0fe83ec8b3b3eec7f6859d0c2227b444188cb114e280c483899d134626844a486e9170d280e57887650f2325442a989668b3b3eec7f68991132e265447f894113263ee4374826314064282298cb790f222bc21b6c0db0b3a14e20fec0d307de0db472d82910c36189c33186711a1a006c84c82910e9642f44ee81fd0a6205c20fec31103fa41ec7e58f008a6306fc0b38c33064614c43be50c1933625944cc90bfa0ca2dba85ece5b201d42ee59f8bdea1731ba47bd500f9c96003a1b6c291087e0db4723862706362cec76680dd134a07dc80750b795e2255a85ac4a520561342859c2f70ea542ae57988f2a1532cfc5a450a7963e23ba836c86d1215416e252902b1f561f7c0148fe29e3325144cc886d12052afe30d874a8c8f123c4a640d387de2afc06986631a2a0fac1f6801b0896129484b874b0c8e1dda55fcb7d0ed21dac2258abf0f3208ac30d8d0c81a70fbc83680d31e313bae77589089e33129468a83eb1db6006c78c85af0b5a30940168ec7165538664c88901128622bc48c4ceb8f22184252bc7770b5e16b452b4bff91fe35a44a040d3a0da12941f7861b0e96034c5ff895b19d6248a5ffcbff0e9a42a484b8bef0a7533ae31383e719d60fbc3bb87790b5a)))) (q (q (q (ReplayFast.packedGroup 6 0x24b449590870dd203d4280875b0b262324466886310f6138408885c29b6f34a46338fed1f76252c4a6917112a135b648290c31ad9319e694892312a6178c8bd894d1296123c4ac8ef30d5639cc63388c88d6f0b6c1318829115223245748b8716ea36dc35b86f1068230ea8bdc7790eea1ebe1c283870f5d45e669486749de70a1c7795177920a430c4a3880b116145d64b488f71ad224e28b9c6ab22e30a1c7774d29954e34a28b7ca7d1161371e03982f30a26371a8b6c50908c145ae3ea87baa2d3057c00744618956118427b51678cda254a8b2c53f0eb5458e0058090950314342558a8108c313d47298460883700a400d856108362bf2694c6730cda1de480e87750e121c940698d2915b214fc016838722c3256c8afcd6311922792694d01d221e1de4761866d1f7619cc4a68d2922bb0a1c4914d299a52456e3a1881317dd00ee14385e3091e1eac3a18d5d13ee0f6c1ec863d0c7e2f1c1fc81b113fa00ec4d85159894a15a453d46158eea18543bc51578dae15b43b450f9a17e43e230ac61515c5118629a84610a7945563cb8742a2a709740d883951d0e28dc41250f380be43ca6d5c08700ae36aa777c5531ddd3e56143832d1ce60dd47ca51518db2063c318514f9272242c59088d8a29b11cc216514b928e22c44825149933225144588902a28f006c216514592ea27ac4745143931604ec4745141801a17e45af513f8ac61dd485f913f096620bc3bc8e0b22822b8a89fc7750ac644fa8a0c4730a7144fe29a847315c61de289ec98d12d2251c48e8de911d544ee4b986e912ed44164958921124e441446b4ff180523fc206fc0290016108c06f853ca27308ac07d801e846b0dd44f540cb872a0e5c11a810f019544de48b85e312313cde79b838ca02f298478c4cc18502231440b901719822a7281fc47708e640fa85fc029004e1c525efc22f057d0cbe3ff832e83f335fc341856517bd036629e81f901b12fee3868bfa97bf033c29c461588ee185230ec95b04ce405a181c899118a11cc01486e72106187485f848d13ba44dc6a49087213a1e445ef85eb1a461a7c18151378eb61a6c3188191202d42fe29e853501fa2d9c3a5461d8e8a1d1c30e853d0a6a3f8c29f875f064a0afc80b4f7d885234ac85f8f7ca26b1d1c30e82b8a26706440074c278bd6309a10fc56b1e6635fc653821f0d2544c659f8e86a25f178c3da40b7824604b405b512da05e44ae3ad875f1dc21aac1968946a1ff266c4c8909d0d561d6a861cfd3223540068009120a10b006c2278afc98630e2c00786fd8966430a136c5f70df908162fb86fb0d7630c487f869320aa4214138826d040944a64b29065218d449e091838ca24b249430d8c42a24740740164aed92ca186c5764ad995b236bc0948fe2a2432b647f18daea23f17dc7f586931c0a18c272fce5f11913d9e2138f669cab0a1c1998e54a23b164c4fa511b850e212279dc52d1e7544667718de08593190416487b48f231e444d051179292263c4bc910511d944564a5894d121a123c8705113805200ac383838d0ef544463ba87250ed1443e25585a921f640743bc8709221600b2886c9411ce624b2885c5a9221304b40948fbd0a79441e4f290871f721e443518e7312723b7449f5105827637c2881c59b0aca05242ed4a9787122a5c0075101a0721d7287fcaa70b5a121a618c01b003a30c25b5c74501ba2dac7324fd180323f4287ec95b04ce431287dc5a90ee930c6618801ea1f30e1c2d7877a8abb12c42ae50f7a18a256a87ac08b001d30c62108c30846f27dc45586f11d0e08dc38f47db8fb632ca879c057137943c62b484a50eda1da41aa8d79089a110c8158dae907b20f41fd50eb8bc643aa877c6cb0ade43b64eb876ca1d728cc4de8610a1a708ac11381d885d30ba41af8799032609bc86982b90526070412883a8a05b0ba41af85690f3215bc0c9902c9e1f3c3c7194f6790fa3d9a874cf1f1e65439e1018170a1cb235c46c87ed11d9336e39b8cdb0d293a4e14b8e929f470a5c190472f8e5e3e8c53f4cab826232aa871c24d0639438614087b4a1bf034c22850dd8502216a57ec53515fa14e286dc80b059543662b48ad71cf61da453f8b8d01f6435e7d58dae8ee31b541b08770a1ab3d041c083aca1a70ba40c981d8a1a32c44867c2990e95433625284cea19724ac1408914a1930d440c9829105713df600686031ef9431e49787ed1285431649187ed126d3e8e08085da9e0f0a647d18f0700592a5e3028297152d430e14c8fa29ecf3ccc7b34e6f88ae18f2448cd790edd1576301889084bf097c7374345868a157274ac21f1d291ad61ed86b50c21369e22d8da69d07220c4628e8281ef03dc0a54fc7913223145bb8fc714292bce0368dae822726cc31e4037850e404c5798113006e27d285fc53d01fa35fa7bdc32d1ef5356e3128d5aa17b01bc16050b78bda18f24d3c4a5134d128600384a09fa3129403a8fd0a1630ccc1408304a107188c06950619e662b62133c26712b5413e5ec8b58a07f0f4c007426784ce252a810c27f12193c5678a8bf2a03b16b44ff500586ae1e62732c2991cc93f4679984d49bc30a4406e8de113dd3f1e29f840f0a693e8e06e89ef1ad60c7429e8f3317460424220858685d70bac7d14ba38ac22e8a7dece5309f91bf621386fd0d213cee6b58f329e2b) (ReplayFast.packedGroup 6 0x1b9c32b8ff70ce6283c1378ef917fe0e34086812920da14fc2b78799172a24344aa8a3912b12c6e3cb8cf69473254c192820b213e252c4a889370c8e253430cc5e305aa36ac662915300be28e44d9904d0c7909be7fb8673141e3d5401c87790eea1b9c32b8ab105ee31741c38ef90ea63eec571851708e636dc84287990ece409c137822d0c320ec429e80af091a07640d28b1b12a93fde7fb8674a0db1dd43b486830a713f6e7ed881d1c3128e60bd8bc714722cc2826cb63111a164452683d681b303643a2869694bf2414499899b132a24744a38a5f229540c64b88911127623e46938974a05b245c34e891aa04f2cac7d65001922e23bc5c3890a9fab3f544b44ff79eaa00e43ba877904aa0aa45538ab7002a44442b6856f071a3b9c09181291f5a01f47fa874d20613fd63a980b10a2d3eb600584b3229a14f27aac0390fea3c3c7aa82e917fd3d5601c87f51e1e2f045ff4db78ef21da45c28db69e3f15b43cc8d79045a1daa233c0fb02022e6c29c84670bb52bf666791571af1047e4178563156629545058449023e2bf2779cd3f097536fe47a890d1b7e24da726c563105e1da46bc84430892047c84242e985e22ac454a902d05d21e6455580ab1e3d36de7f38afc97831fd455882ed15660d7c54a87991ec2037e1168f1f01be0ae2572cf5516e91fd67d687991e990c0e4c889191c9a240206fc04100f100e64aa895b01be3be401c9083060634a433886570fea24344ac8ae51de62f0434f86e91fed2b9625290f90ef21dd4890837315c614fc239853d01762a764918333153a1fec467875e8feb34a401c8a0f01be3be484183030c2a129433885f70e961fd46db90010a261de41b9904d15b214fc1b98ae511f223cc7fa88d2a003129426784d31e660104653818f05352b9656c853f1e66329c0b98ae49b6f12943bc8ad9070a0e1c2b590268feb24743bc87750e1a1fd25e0c90d12b223d42528bc119830dcc3bc4bc19982209c63b89368607256c6948039141e037c33883031df236743ba82550dce0dcc32b8bc117fe1c5485f88f51b4611cc236910315fa14fc7f282d71dd236dc19989229dd327444fc8d169b6f0b5c4a58cf190b6236a5e0ca0f2106256449186711b3a1dd438687f50bee09541b98b91071a07e409186311e4a05cc43885150d2e108424485db0a7e45d457288f90f96234a572c2d715251fd648488ef1d8640e4836449b978236da181c95b1a5200e450780df0ce20c0c885849b0fea248a435c86b1c411fd68bd917f22fa154c5a1861d9ac6232224dd17b1dd100e66948a0f12b6254c855861d1a5219d425b80df0cae14642f186ab1df2126c493891106661d7457288c9127622143dc8f950d4e18441dc8039094305ec250449b92463be435585e30cae2b9488088c91196230c406888f0f7208dc40a849909361fd431e863f121a24dc1fc803786ea00da3fac8c9110a1a9c46188150dce1ba43be8373121a42c40bd81830fe92b96678865718c20bdc3bc877500260e1c37390011bfe14fc79988d104de23241d8888f15ca434a855cd2912b133c6252855f0c2a400468a8cf08c3b34a4507861c96f72dec81dcbf513293f4e81d893496f7410477c8eeb22f21aac88088c9110a203459490aa941f12ac5074a5f94be22ba30ec95b12a6037c6949115124634a406f877512b21aac3bc8387070a3be430e8b9108e611b48818afd0a7e252c4a685e3091e1ee45bd890c8c3b178c8bd894b129a123c3dc88c90c393b162f189331fa6241448e894705023b12428c911050221428bcc933120a352448e894703020b8454950a392d2428c492513592a644564ac89230d56178c8809115118514a64ca85e30a5144ce25585370a6a394c80f4e4d85ae231a6b6c251038128ee22786e48a5325a4482899511d6247420dc18100ba28ea06fc41b01be420c1ad80df2106106c6948f330332329c2948c6785da2ffa294c41b01be420c799852909921d4a60ec5fb183914a60cc8f9d1e3e18c206fc41b1a5245e4178852901be0d6e56c877881bf34a420d917905e214a406f85671e66064c5ff875306b613241604529894a319a06fc4a5183e0bc47268fd10a52037c0074c679a2a3b6c069853507c21b942668f1e8a532bcc14a806d0a523cca06fc55d01be102a5ffc7790eea3fc45714bf597fe24b2540c06d001d1856252855f0a22133a20dc41b12b5174e07e8b668837319c8418d29150218541818d9d0eea2b8c85f846d08e63fc420d910305da2a0c1ad801f15fa44d40cc85d317ea18c2181c6571a5219c43ba86e71ada1de45718303111a3daa540cc67210617dc8c08a811b3a1dd4387870d081615745c8838d03f2389c31884b3226546066948c670ce2442c8bd892311ea35a449b517f91fa35a449f517da2ea2492885c933120a35248bd89471162202c46287eca18723d47bd89369de7405c4984d6d9266267c2f58d6c98cf319c726c4ab1a52283e3bc86150eea442c7658a0e844b089411382be98cf256c6338d291c9a36743ba90bf15c6106c23684730cea0bc43a98ff106b6440c00f8afd04de174c1d84e4d92a6319c69486571b3a1dd4373870f0e1a2e441c6810d12b2252c49186ab129a24dc01d832d04c239325f4cbe90eb536de47b8f7b1271319e4ad8d290cae319c7f68db7126624c449389251f9a)) (q (ReplayFast.packedGroup 6 0x1ebc4918ae31fca11b458283330e5e252a67cd17b171e2684658890699e301ec01c8ccb8e9e12fe3a8846185f2145a0fcc97312ee23e432e8ee8819711843bc407b860601ec0658d9d0eea09540fc820907190a9e02e850310ae200425f8ccb054d329e0b98b30819701ec18180cb03f103de2ed80f70a7107e601c8d9d0eea09545ff838d0bee07e4315862d202236aa065c07b01960c0a581c5f70d7618ac316901119f11b3e1dc82dd11a9032e01c8d9d154e1dd43a78751203a1c2428a838d05fa04a456f8745096612c4632800e80f7256c4aa807b124502f6755874e80f7032c4a5830300f62c0c17989510072154c65387450e8e17dc5bd80bd0d9e3f8c0cb82ee994f427c01c8ca719e225dc49d832d10da3b1447c4cf1926e154c3f688c910ae20346f183d50c5e065c5f74ca78aa6253484686cf1192065c42b862f07aa378a581c9371296032c03d80390a2e292c6538cf08d9f1874846407b80722aa403d40cb9246252c18180391dd61b3c58185f7213e14644a886772072154c84988c91186233c42b8801101a20543cb8f7d1276244416a8375092a2cc465782171886404c85881af01953df62a990931192215c6f183d50c5e05cc49b909311922004486903916612c0e81c8ef9129a2c0c24788c90f7232362f589568d9f40e477c8039154e1dd438487070ef21d441c682fb02522b7c3a2848d096612c4646800f1446063c139873b0d361b3c5cd853f0ec6232440687b90bd64522775c3030a2e36e276fc19114453b160cb8e431aca288c3a486c71ef938168088db7a0c636ae70286969a9f0bec3a840bd817a14da665c1731995329e6a4855322fd2fd67f8877c96f700a485f877d02523ff429b853d1dc61104370842d0bf218aa58dc2d711e52b0e1ba88d8944b419c49c88dd05ba2b0a03dc77906e60c0c01c875105a61d3c27f87750e0e1c24553838d024604a4561807b04131de401c87510eea1c1c3848aa7055e06fc58d87450e9212cc258800f032228941048170963704a47fe85370a7a110421685f90e960aac317407b86d640e417e8adf0e8a12cc258807b001e062c512862d0c5e042c34d83d50a7e1d8c4668795091a12ea56fc5370a7a11042168fad22812b0e4b0895d1272237451ccce711a329f411a48c78956214628684f71d8205523abc5150ead08d614382dd04690c0e491895512a60c0c428485b9df2456a428c0390e9d0c0e1818a39129616dc561851511b60b4c6ce8373050e123c2f18e5089433674230d01d1d850ee616a82d911b10c0e4ad83b90ef20dcc8428a3905a60bb417b82f91dd611841818d49213a3ee42a986ab122a395447e43039dd63be482688d1119220044068303188606b447788d306662b7a230c963121e25a446388f68773256c84283b908c20bc41798851094240ea428c92f1312250c87f88e7119e1e5c76c44a1877211841789085094224ac8bf898c894342141dc846105e22144491855305e61282428d17d12c911864a9895100721d5484284610a1e252c4aa85e3129a25643559171124511862308922817b14f477184411e4202f42c3446188c2154c84284a1a256233c3cb88db1db224da230d085124a24e44b488dd065a1aac3ae88cf0f2e24e48338ca6877342141dc885b08c2214458d84a111ca24b44a089871b6e245a250c85b08c20b4c250892b131a432c48a88e30d563b7a58dc4ab210a0ee442d850f05f613dc03f8b7a90b70b4c497899b132224646a788c705f62402428c95108c20b4c2a98851132a24b44b8891720720a0442d88e505f62fd2428c4610bc62c6c17d8ec51df23bac3558eef10a12c6e2a982d316362484485893b11b240e486e4b1b8bc62c6c48e89110d563be47774b1b8aa60cf43af88c910ae379c46b82811b551186492896312c224e44878969214626dc17d88cf20ce2c6c46e43b9a206118428783b91a9f24bc4b28989128624646db88e68773440c230850f07722544250c5530942232486244a190ae243449b8de711b50ee688184d9210a146449289631272243c4b490390d56178c32c89b705023fdc46488dd110a20043dc82e31a9e1a9c30883b90941440e4aa90852269434e140890ca10b1de480e8ec312b61de480e87750e1200e4855875105a60dcc3738aa7210a0bc486950f9850e35d445850d39f76434c4978965132242744cc89730d46123c77d50d39f76441c46488c3101a223c83a9125091e1ed414388f1163e196c49650858ef240743ba870921561b9c5539085220d42ae2559109005942167dd88c91df20e3484287b90252103c246853ca10b232446587b9113a42142478971142a25d2842c963142a259a826cef9123a23ac82f833305b201746844ff780723f2e28787549eab01e415d82bd06de44e203cc03f01f201e273fc50f05f61d524f9c27d0e8227cc15d4db78502315a651cca3126d36ae84988c90f72123c73f893a8837261c4b088fd11c6178c32d841a99e318743f64ca785ba339a4edc44f13b528e601c875093b7111c39d426f93b6254a01cc03916fa00e4137866d1472455c66787790eea29ec3b484b10d8629c48a68ae301f63f2a51cc26f0cda00e46678ab521061e641158ca717fd1cbe1408cf084df00e47aa826f0ac620bc3b4822f0e5e047c1b4913f01f641b2137cf5500721dd43bc825506e6) (ReplayFast.packedGroup 6 0x2f4057807b0b1216b42d78ab3168a3f767878afd1f752d1603d8589129a252c49b895112b62b7e28085ef0bda178c19685530ebe2324466885710c621ec75a8af91966170401880ed07f92ace2f585e11222243c48a890b226e246c016823315be2acc48f4adf8a0217bc39e832d0aa61d7c46488cd10ae218c43d8af91966137c67c8031136502f64aa8923015e02f44a547939ee223ca2dec065001d02f605e807b0b7a16242d685af129a2544247890d1e1e2bf456f8f610f26251c479903d12892c564f988e48f271404247917713e6234c01682330f252b7e17887510cae1404247895912ae0a1c66a884909320fe4430888d196627f44e349f396122c5411a428f949a23144248b4513e50a362808553091e1fb446488cd10ae218c3dc887b1d6a2be4682828f051a387c2e1878102761ef4030480f99f226ca3c9c65d04c622c416d880f102220343c989f70faa20a4231879b83962ba43cd45bd929a123c1438fdc817b01ec2c485ad0b5e02f43fa8911122a242c2de802d0a023e3c1b98ef9161e3b3c46a82db1a9e23ba05ec07b0b5e16b456f82af2066459c05e503392b6254481986fb0eee0e34123824d19b61a6c8b8894ca067182430e910695bf24542de891f0aa63be456f4e3b84a61dda5c3c659170e222c58f4d119bd61a9420b40af80f6166c0574ab1928234ec47240af80f602bc4aa85ad0b5e34445584e0b98c624c2688c5eb1a0700b466fc3850eee1c3c4ab4c63965600b2558c5af0b5a2ac42f585e1005a2e2c55989569717178c4a94ab38d861c3c7f587769563252c2c48923129a256c2f189510e7a0a7428085532126340c464885710c60efc26f40af92aa01ec81980af1245068e498892b126a421c34f8cdf0eb502be82c85ad0b5e252c559894d05f2123c5c58ab50ea219d401682f90ea61d4432b8ab10d362ad414e8385034609a43bb80af1d7e07640b9895321c222045194b2b870a3b1a559c5af0b5a162414e8c63156630e401681a39562317455a83850eee09241d783ad05ee29541b08de30346110c71d853b1656382a631cfb30502416c4b7897920de00b446f8333070a01745a18d110eee232409982491002318c1d7505b891e416c58788eca0b7123c140884910c2416c58488e297172e2c4ad505b891e36aa82cc5ad0b5e4136016903b870a3e3a819c92300f6252c2c4894d126e2544140837520230b547674cd195fe33444f0417b85f62cf2031c2d516620a8c0bd80629fef1ba44b34fe58bee1aec7f54fe3864e0a0469d88af11a5353e3398d4e9fc312548754fdd8f6a230c87e4fdb8016003414d4a598e6a296439c4b8b891e36ac4a8449989320fdc5c54fa780be155425e41838d5e060c51946b78d561ada6f9c65b1be509b6252826c8ecf1d9c5e94f718cba3fe27a9c6031ee10d76248835c9adf378c6b74acd9f4e2b32568c70b21f617f46f78a8b0eea16cc7a94acf959e2b4452a4f9b8e161dd42cd85fd0b461ddc0988f53950e1954016824d0d323fac22180549923196c64847db8a021f6a35bc65f0d6d2c162fc8b0484db4164267420584da0812783c0dd1e0d39a63008f5290d70b544354d398a2234e268fc5011a3d08de32c823687030e047344b3b85222cea7b4c6011fb91d9e3b38f689e5b007479648558aaa21526b3c2911acd087e2fb821e9e6b0e0479a43f1803a0fc27bec4cd20b53dc63a290329eb31d9c7ac4f4f801a3e6a0d5c5eb035537a62838de89e3b003478e4ef58a823bd2752c2811d4932065668c80952f1c3c54b4eeb8b4a38ba138c6d504e134ae7f08d2a9d8b0a4c7a74d6f845e35ba463c4911f211b3e1c786ce8b3316644634e4d8bf64542722c5692199369e2198da69c771d1483844ed88ea13b2702c2931ee1378e1178e3a9b570a042a98d89168533263618cc89a3f017c2aa8cc499f3164c633c1350b852fde37789b084db1aec1364adf9b12424a507c5f70d8618ac702862c90b70c9c59846199f762122233c95d127208d446e446188861b7a08fc5631c9a20bc3b4822f023e2bbc233836884432fdc39d40d98a2e1d3a03dc07b00721d4442d80d91e1e319a06cc07b00721d3c42d8a0f09fe1d443ba877904aa0dcc3738ef908c231741c6810d025241b429f856d0ade1e642b18fe1172a1b2c1058325044203643448d770a2e0bec52f8e1512962af456f892f125a24ac4938fcd0c32248256fcef91fb624dc56f886d11f12b7e247886d11fe186447e4ab799ee29f45a7446180f600e43a7885b141e1d4489f846117fd216e03d87750ef2095455b838d10b6048c2b187270ed1216e03d8ab70fea2a9c15480390e9e1d443ba877904aa0e340948adf0e8a123467c851705f6216a67cd1570d9a35da42dcfbb10b52f365e6895c95bf40745538a7b0a7a2b7c2b6856f204e10b453f800d07a2347c3b54cf19c561d2a03dc07b141e01ec5e2c7750ef2407438490aa960b18ac5e283d28f5f256432e88f48eaf22c447e472f80ba236a2acc4430c5512860c88e448197154c52688c510922be42ac85ed0bde014c3c0407b807201ec51f80ca8607112c31540cb80f60c0c77c8cf1094226744b58979091e032c67c89a2894300e43ab8ef909422574493891111be0ccc02e82d905461ff44dd8d9d171e0dcc68b44a1894200e43ab8d9d0eea1d445c783a305a6))) (q (q (ReplayFast.packedGroup 6 0x23d238ccafd197d1bde2fb82910322439a31bc48f0aa62d1a2abc2911bc203746158b3b05660132120c65d1ee2222c58340bd85e602f208dc67105e2390a05ec2911c8e392415d819900de007a000c94d12aa25440578001017a1fcc08d8a4b197e251c3748944847f2edc1c59122823702bc00080bd0fe6252c247895b0aa6046c638833d04fe08fc2ab85910b261e3445186f70bd636243af423f8472090411f886a8aaf09fc19e85530a02123c2ab886309be18dc3dc455791921d7a08dc0af0dce1824374811b1236289c4f3877482371bbc37885530a021b9c19e827f05aa347c08d8857101a218c2808dc91d6a09fc19e855305aa331402b8d1f0f6220d42ab85890efa0dcc71081af07ae1acc6d88dd91bed155e2808d0507be10ec2ab411b867a1bc44148879119237dc38d87190d661ac41ca811b0b8102f605e8936997f20845fdca0516e716b47644821944e377c4104b039ad6081a559c33d1915210619d8c3a817b02f4486467f86f209741cd40bd815e000405e88c90fe6256c1338b58817b02f449b411387ee42da05ec90d015e00043f9895b017a00044a5811312a10eee34d869f1082262a089c8571d6a0f540898657091e0cf4400827f166205cc31782a78bc21ee2089c50110ae154c24a8eb5067a223c089867f054e18241fe81a711e90a9e1fb83bb0c79044e1ea850110ae12542478671111e218c40688011b922cc40b9862f0bc218f431f846307ee27d205ec0bd1296000405787f318e22dcc4ad811314962632089c85718e2379c75a83d5054e1ebc32b8112854f292c47540bd815e31c405780010fe632fc447894b017a256c153898d0cda2c0c79383ee854f215c75a83d512b219b4089c74f203a1d4408987450e8e17e42fd800f01ba02b2089c62f0c56323c43886d1140a0a5c06a8322817b02bc00087f3197e20044a58fb3017a2634471898f0cda2edc171833d203a34ec153802d04fa1d1455940bd8fe61f245fd888f10ae154c6f38eb5092a23ac46983d50cda2edc0d380bd203a23a401685eb035604340894cbf9296000405787f316e631c6525891c981f16bc1c5877896e705ec40087c91f662fec19e8b7311c609fc69d4bfb91da0174171911696e719c442b848f1bce3ad447583d5017a23a42f58b3584fe1ee2415c71f10560e722abc47f0aae170459a8df6910f25ac34d869f12ce21062fb8a2717f6303a410c0db00591fce667915713a919fe358847f0aae1c745d28df68b73281422fc02d0b5e1de2000c9530002243204fc13b0a0233e461d805b013e2be2011c0850a02123c44287c910c6223c3088df11bae117c74383d900a64472000c023015e105c877869b155e146449b8951129a252c7dd82ff0cfe21e444d88a912b200044aa455586e63caa000c6590fe6255c00086e90aa3097438f40018aaa154424785010cb2255c374871f0e3a098423e85b900011fce32c850119f2255c374871f0e3a098412e87f28cff3eec4428857100225644aa8501091e3e9c5b986590c2619fc29f84b90eda0c94875828518e119fe24a89bc882f1da4802876a80472abc05780231222243c48a890b122e247c66f8919123a19642a985011236412470d8cbf01e9008e011895a80032d8c3d4801707ee1fe442384170cfe07bc11d80010c7e208487547f388fa1ba432c85e30a02123c4d88c3b0fe6210402f88551f4e221c6d388530cfe28dc11d89c6981f00b41c580da80472abc0578519129633344b88941130e3ee44ca848f0a020cf466f8c0f132637dc5b788c90046208a66fccfd19bd008e4ca89931796232c466889d10f633e40114cdf940a036c0168a279a060a6406e8dcc8047218c4c88fbb144e1ee401185910506337a666caaf129625544ac86ab199a23247d84c31804e16bc2148c30999b25444a6855310ae221424785011f4e125466640db804e16bc06d86fd15e2003c214c42914ad340e3878201152e180c214869899fb16b46ef84270e1a28744ee8bf30a7a3b8c51d83170d29337e26f8cdd1365289e4ca8993181e289c6134ccd8d5619648754c4784fe3622559c5af15652f0687982a0968b09fc7764ab3804e036c29b853d0882301477185870642041c7838ab3085a00341034ab38852080c0074aaf815e292e5db901d1e022edc7f787788feb19c46b247c78ce2292a39ec553149a23145578eb4819706b424782df010a032c22bc80b059d0ba60cb84a103bb07840ee82450381068e09d82dd046a1f1c6f840f18d3a1ba44f6889d046e333468840bd8bee33f2057c0af00f602f4078890d05da068c12fc5ad0b5e1d4401683850eee1c3c6398fba834702bc05e80f10bd601ec2d685af1a0504ce763802c81e3255448682e905da01ec2c48a830b5a16bc27f80f104be382c01689330cee0e140d1877702663612174cab505d22f0212fc2ed1296253412f8b3d091e256447a802d050e32c466f425f92a2256c4ac917312a503c682c807a817b01ec05780bd0e7a2acc4b28973123203c44cd89190b1216b42d7802d04663f744c48501128641944ce90c71192233442b886310f62be46598e1f19f217042e1803108fa04ec62340f192e625944c48501128624bc03d85890e2e1fd4832899d0fda232446688cf055e215c431887b0f2e24041ba8af909be170416d825f01da115c0784ab39246) (ReplayFast.packedGroup 6 0x194255802d0712289c5d98fbb12a61b9c12789551c1e3b5c2c384410eca0fcc31e888d12ae3f1c4ad40db805227c41c580db217d16762d4877503561de46078ae3144211cc3b24065800216a403d84ab0fe61e448998ee310461bf42ce85a700c9167600085a900f61fcc8998ee30dfa1ebc10387b71c5616746028e648b4f12ac5508ddf062a169a42cc5a909563f3c13384f707fe43d237ec7f30b520e2451386fd0f5e38ac3db4823800216a403d84ab0fe619c4411885921f611cc23b876490b316a401683890ef1208e3c8802918622dea407c01b00321b923dbc4ab0f221d2c148819b0c5a420c4ef47af889e1b823c9c71b001d1d9e16c8b208eaf1d9c75d45aba2522672279c92b0eae24fa159c935129222c4483424189560a443a5871b001e037412085ab09e600b402682b30f191e462fd8eb08f1b438c19047858e761ccc1248272879b0f441e687648b3b17ec2ce8e2a8ecb12ac80f853c8e370a5c67a47199296141c46d4267895613d427b8e5304cd1bd64a088b111fd1bae1798fca8d6f24ac4b0893f11c624541938d3a8c8324e416e88dc8c4f19c417882e88b8f0f4429d459d800212ac88c91328b2324fc4c6898f13162f2c48a456d8a7a3bdc29b45199342247c4a489a31a4e241a25cc2f512d1108616a82db11dd0eee816891c86e30b54575408b801e022c37a43418f5e255219fc88b1ee10ade338874e84cf354c29e41df8492077a12fd0cf001d074e1178370835743bc20b400180022532057cd090ebd02a669f89c480032abc000409f8ce629b2000c001015e027c3db834905da0e0c3a88f350752074c7b9409f813e000405780a901ea252c4a88fed1f76256c486827f1ddd03d61c1834f1d7615b4078cbd70ecd02a604f8001015e317466f409f8002027c7538001013e0bb4057829106920aec3db819914522a0c1c186270152315204fc001013e19b4665409f929602bc000809f07061de42c48ab501e2262448c899b1332267484e827f13c21a7c4738eef05f2097a078c95100022ad404f895b171e255c4ac85eb0aa61a7c5a48eef119209fc4478f7111dd027e0008ab5197e02ba032cc3100590006000894c8047215c3dc84bb05160a246e14001955e01941dd8fbb015e00042108fed013e008c4b2893912c625a44b384b911ed008e04f83bb00ca02bc00084211fda3eec28c848f0356099c0a980231312250c4c889991202267484e850120f63b7432f83d91dde232c466828b115621ec3c38b0719f21bb4375402383563fb47dd82b70e3606ac15b8fed1f760a4428080f505a60bcc078802281eb3eec15b85c70a02167424780f5064a0ae415d8173009e1a9c42c84bc81eb3eec15b859d0cb203d43b2804f11920af44428e6c83573fb47dd89951336251c4c689a31a92267c482850116ee196c0d688c9119a3bbc447887b05160a240d5880f0c81099e247809f07760194057800108423fb47dd851904ce0b4c1798fb3004616444c4894313222674860833f06820f6c1ec87a11dde0a2c14487808b233eec15b871b01e3167424786590b8e16443748b4916de2fa446488cb119a0f6423e888f01e221ec67c87928b23123c32c894511d2240c19f8341168e2e1c35b85910b261bc444289b10d6a1e122cec9491342241c25cc6e9170d0ade4c388ff132e264c7b885532151008e011898912862664480899d213a239c5a482631bb221ca011cfed056e03d47dd86590b3a12e41ec871b0cb2123c01187651192232c46688cf10c6223c43d879708c61c643c98cf901e11c664a291431601008e4d086e900450ade4c8894111fe265c4c9865d2171099e04f83bb00ca02bc00084211fda0a4445a804f01ea0c9415c82b71d2a067418d8ee31e2a281207acfbb01ea099c38c871b927e28345c388fc8e33123c28085c7097a214c42b8a3711921d944d08f71120d171e3c885530dd225245c3890684cf1e344c440f5930e208c4cb409f92962544057800107760194210895304ce0a444ac895505e203d2011c5010cb2252447682dd027620ac011825d04c221e404f85c881eb1964280895b126e255c74186e910ee33e407a455785161e1a210c29106aa1dac3b68b850f323c7c1118e6521310636004856f0f32063484c43bb815e292c1dd424181ba1d145b582410a790eee00080af00ca3c3c66f42b79d2a06741158e64848310847234065815e292c057800115fa1c642e387450bf217ec120909f129638ac2ab8e2b0bf61d141488f9d0572013c032832506a22bdc6f0858912b60adc1dd898c856f123c2a98af910a62a8c6eb88da848302bc000871915fa065c15b8965127225a44b3888711ee1ba4120455785e6155c00e8ee31cb627bc238842c856f171c2fd8745015e000438c8afd1c5625442808199015e0a4406e8de11676162419282b7009a01fc6598861118a256c133875e8b8f02bc000871915fa0a4408d874b091a12cc4ee819118e2195c841909f1c7e1a6c4a58ccd05a60bcc45190990b8e26345068f270e35171e2e3895a9147006c45145c78aa60c947238af70eca10c446488cd119e218c43d8797126e236c67c813b00b6171c1ce8e1112b133360c882911c0a0ae4027832515ef254457b895a98e318b4317844d1396228e00c86e08e37262438d893e8f1b208c4ce471b87de223c4548959160e)) (q (ReplayFast.packedGroup 6 0x1db46b88e1d09a914c61a087470846256c7158f3b06360c8c36d8b2912a60c94723853308a20f54298419581ea12943db8b7d032a18863a58bed0082012486b853f0133248c4ad9039121a424c4678797126e2b9c133837516d2026446d419581ea2df45888013138219c459e81db0c4e248c4ad82d302e618840ca8f331b5e013c4868a3d14e61ffc4a388eb131a209c76c4a73a0323a924e0c0f516fa108a415c4a50e9e420c26944239246256c4ac8937065a30441a090170d3e429447389011312250c134c263027620aa07ac0f504d210362d68a8884d303d4716863c81eb03d4252840d001209a42d68d8d0ef21dd401c837308e628fc5f9853d0a7e02ec4ad8ef9153a2432134c40d084603d462e8c31180a31840168385165609a43bb8f39162209243db895b1246270451f895512b20d04486833312ae42ec7b549c192b612948418a73009e3804036814d1df20ebc1d682d30e9a0c94267853f015e2432206cc05094a10342d68d8d16e510364e0842301ea31746188c0518c200b41c282690eee1b9c206800f0bf619d4631440d884631846028c31138200b41c287790b5210343bb82490dce317413480f50bf23154631ca3f165103d607a8ca0938327042114c5d8abe14442cd8d9d1b4a349231ecc050059108e60284a50e96108c00482970c7a00b42d68b738eea11cc772463d980a108c31e84a50e960a5c5be8163052600246188c61070a36743bb82690dce09245b98a730e9e2ca4316862f11463774263909696e7380403b463d96562dcc0164423894a1d2c6028423009218f462e85ad1b0e1dd42b38fac98bb129460284230e96012431e829916fa01045f6800b18623184016856d070a166c3bb82690dce0924539874f1652323c2638faa94e71294539908316971b6c0694a7389aa134c6ff8b4a8c7b2cac01685ad14e5108e60284a50c7a16b400784231b1a3b9231ecc0518c630146308c5d05ee3494016826985ee0e1431e82690ef20ebc0808c3898bb12943a58c31180a31840168385001e36743bc87770b521b9c124840b18aa28fc14d80f516520f946474b2986823eec4a98fed11ea255458f890d111a220c5944c55894a19d463590830a5613542678e010e9a3e32618cc05203a4132602c5af1c5d300e20385388337288c647819b003a0fa2498c921126623c449889351f2e24225e6c927124a3f346eb88d690b3216449c4bc58d3618ac7f64bb3988624ca5bdcc0f16f52e6e006802d080e1c4c0dc49dd93ba245a5bdcb7b0b5a00040168b138e262c4a5bdc00116d62a240164b6b87123c32599c71108021932581ca8914092c0646d805d12192bf657f88e295ef3a541904aeb83763d8a563c47508f2193255ac75f0d563fa2557cb0306452a6612482450c9d146628c899694db40c44bb4a299192215c4f7c94d15c2236a4eec9630aca2ac24e6ce6312ad272e00d8c0283ef07dc190472f8a722a1c510864e8dfb0a5c7e1456584fe245a2acc69d12ad14e63288ebf0c990f362038a19001d01ee2fa840700f6288a0c7c47308de193207bc64f08ee194203dd1690ca1019629c8b9b087e1562000c0010b3601ec52580010b3601ec032818f0eea1b9c6ce838b1b1a16642ce83cd140a1c34239846d1f763fb407b893712b614fc2b085651746256481389cb02e6064c137852f110a184c4a9452f915223245838b4912050f362cd877507160dcc502870d08e611b47f686db01ee24dc4ad853f0aca2e8c486814b067a17746fb84ff1192233c42b88010f2e1b3c1e6852f0a7a123439784bc8a5f0dcc18b830b047d0f365e686fc847f0e5412c8ca70461063e000859b00f636741e6823f031d0f36000859b00f636741c583891b1a1dd42b1802d08e611b407b80dd0ac215945d184b30799063e000859b00f601946ce838b1b1a1dd44e68515140a1c34239846d01ee2e8c06e8749096227742978ac7031e07dc71f88230641037629e80dd062a33c24e6c59b1b3a0e243ba874f0ce2420c0df8a0508da17545d189cd0e8a27740c78e92939b11cc3c8853d01ba38ac81f49998246177245ac5eb0cf9221e32e8b0690b324ec46c882f891e375a411c8a303a51ede14c8a988b9b17343a740d5804e00ac1278ebf06460c6c0ed80d519d51d960068c8e8c7b0bdc82e45a781fe0ec22cec5151b26161e33a874e8ac7145455545298ffa2cc227bc36d139a18aa20dc27f1962255a20bc27f1d450f360cc89ca86db18bc116862a84cf09fc16a80ae81b70bec3bf40658ac620bc20b8ebb06b227542248a0b0bb617541b685150295000600085a900f636345e280010b5201ec25580650b3a036c2c38cfd21a2099c20d82910dd61d2c04883cd148e3ef400784770a7a05945d9830b00f20afa20dc0010b5201ec2ce80db0b0e44cc255806519fa434413385a70682254c29f82ff12b613dc486850f04fe024452383f3083625947038988883709fc294841b19461ecc47b426780ca00042d4807b0b3a161c67e84ab21a2036c899853f0cae18f47e7826710b213dc72983ff05e6305429e830b212118f6287809121f611dc52344f78b5212ac7e784f707e60ffc03f909106e618f44a1891916d2267237ec93912d62da4487463d921a09fc4ac893712ae0b5459945a78b5239fc0488a4708ee1dd22c3c0010b5201ec2ce80db2266) (q (ReplayFast.packedGroup 6 0x1de43ba803906e61c3c3a78751071a144416981290a7a14dc83081a30d061a34344853f0ad6131c27b893706d604cc12c823102e60764817905f0d5605920eccef91192233c40087970b8e26ba099c133104e231487b41339b9626ba026c0990b5a16bc099859b01ea082418c85af02a22df4102836b002602642528773071a013412682470bee1d2c45c86930d3214c46bf85330082042a026c37316fa03d42cd820507a201340d1c9351292263c476891f156e25e2026c0f5126e02643b980f50b5e0e341e88c2b04123fc4543824d048e004c18582050b36035421e845f09fe12940ec869b1dc23fac4e186950e8e003c299804d009e157c35588eb131a068c4bb41d989fe004c1028ef907a2082404c80f5094a13243a881d90cae05cc0d0822d03ea034c2f084d5009e157c309888914b61e5c4d786cf0549132627f8013040a03d406a8ef907a2082404c84a505a61d340ed8173034208b400e81f513860fac2f084d5009e4024279842d0abe196473986131406441222fc4a50a5a22e426487470c0640da21ecb7d094a1d4c45982d30d2a1a6c06e84cf09a614fc027895b087a2484752890a887b0594216cef91192233c40087971cc226ba185c4a50c0a41543a588b901ba3db40b18e13099d08161e8820901320bc457d8753167a00e42d685af081608140994209813208240d58cbe843f1c34502420981320c2c07a8209085a00e406a80990ee6087a216c74f0ea2108e28982fc843f129421185130e9e19d4841821f099d108e5be90411fa6129417e87510cea420c10f84d5223e013c34d84231242236447982df1d49108e6088ea5124508261e8809904120c2a1e8c5a922d90c2e3bc87771bbe16bc76a420981ea3fc42528099183e102c10485f7114209ae5f6800e8413035404c80f5094a19d43a782050eea34ac3878edb071a3b9c56c8e27025213247a94205894a307c07a85af0ee60e341268205041208fe68a80dd0d2908262ae8af3001d0816799852b1172132434a8747045a2f7a06ac099203a1bec55385af0b3603543398a5904d600b206aca4b01322a9c2cd85af040a1bec3bb910f203a03d425280d5049a091c66d869b0d822f9c79980dd1fa2133c26a84ff009e144c49b84f30abe36fc4914165a20237dc48440dd9a2a187c34c409981ea129404c85ad203a1de43ba915906e61b9c23985350a7a14fc799816501ba0c2c18b8fed0db60824136823f0633144c6c9423f926e256c486833d0d9e37dc46488cf10021e5c11f426d85e24322104d15912aa3fb449b8fbb12b2254c5c388f482cb02642d680f5203a2ffa04cc09902ca1c54780877482cb292c0b285130e9e436404c8f011a51059604c85b9013203d425280d502ca0abc22f8195871a1dcc094853d0ada002c00683d116bd059607a809901aa0594336875105fa117c1c687730411059607a809921b212944ad802d0b5e1de47fe842d15b103563ba87770b5e0e3204cc0d501ea026486c8bb70e123e3c1238a590cda19cc4ad81650a262aac18c826c82cb03d406a809921b22edc38490fb1f1e091c52c86730cda256c1b98027094a05943a58937032a09b427f84230d3635ec5b390d7009e10f4279455f930e239449681a312e113ce473898912e6068c497443d91b63a6c60888c9119e1f244068797220a339c279442394b2129439b80d3090e135421e902a832b4364216895a82cb4364339866d12b62c440b28195084610b629f915e8847129426784d520561d341e8800f085a0dbc60a4195962243644ad8195063314fc30e9092832b129426a902b00ee0f448a341939c3224ba0b2c61f01a50356252855f0c2a166c8034099804e03d425280d50eee43ec1c48a8716fa02642898d930ea62aac0c982d31df241040278f7d1fa6133c29f80af207241da04cc24707120dcc25281650e96065407a8b7d12b6026418c892282cb0dcc1c48247032a2df407a895b124605942118959202e1ba44aa419596fa03d425286211622256c49181950633108c4ac8a0d202e1ba489d893711ce304451c4195802619c459e862703b60b4c486903902e628f43ff8801104e232449b8591180e236a06ac0f50dce09543bc85a901aa144c0ca8d711c890656289819300ce1d4c02782d315561d3c6c984a5032a1d2c32b84a5081619d484184cf0a5631ac007829702c6410431889311fa61a6c75241959c5619d20c9c74f094a343c269882b1695035606a80270dce095475f8249049e06543bc85a90816004c252874b04fa1edc3bc80f512b60c6404c8291052e243400781930db6254c30b80d31f160f4c3a6853303b23cbc18f46178f6e3fb47dd8013094a1d440ed82d302e606847978019063e01dc29684d507aa185c4448a5b126e171e19e82a0832719c41f2836d160902663db80130a623fb436d809905e22bec0ec80d303260ac47998dae8a6319c43138f6d05350c66252842305220a5c594800f18d60f94299852b09aa387418f40d5804e1b9c12a8ebf0492093c0ca87b71c561b6c07a87790e8e14c4009848b02ca3cec18d83230a66035457d90df1c8d0356124825501aa38740698dae82cb38ac0098fed0e8e009c252809905e207640b28193001e0c6479985c68133248c4ad80f5121a026429f893705aa3e5475280bb009e435a298c48b0a611ede252856921e2) (ReplayFast.packedGroup 6 0x11bc5234689949a1ffc5e084ba8c2b1bc430a465592c224e44878cf711b918864cf8fed132a1794777461f8c560db43d7449381d6124a30bc2610d421c7a076c71f0e3a03b4708461583623a1a2e3c13b11b516e607a8039000216be38987748b5b25241438eef1275164e46287ed1d7225122b3c5931b4103d64f380f5007200042b38dee8b530cb474b4567807200042fe870f0b5a16a4128824d1bf63bf434c40f5807203d471680008abf0f6432f8df51cc503d62d6803901ea1c240008f8f0cce091c52c428d95be0a3210dc925144a25aa07ac5ad0b5200e4000855f01ea086a119c9f311a503d607a8abc8437157c4ac8957007216a484f8039000216a42d68b7b0ace162411980f51246253449b89530d3a179424782870e861ee43d5895111ea1e5c43c88a90436098c16d8ae91c3e30ec5ba4569864e21aa2b3c0391295157e01c80010b5e16b433185f50e5e30d207ac66b01e909e63b682790ed114ee013802b1f4217f4397446f88de14f2299c6f5125914ae4ca898711ca23fc7f98873128113de35585e31cbe1d6a020c041001d13262f2867a88df11bc1e4856c893342fc094877c88c304ec16e8df0887317d43a5442d91ce3fe44694429887210d42e043d1934217944cb436b8bc21d2a1adc5ed09310ab600981da853700540584279970a34d212fc22f08c1092e6b9876c831f17d40c787df0c56228c27b41a39aa23a74007419f9346241c583894882d33fb4462889902d23edc5308a15221905a64d189a11bd6265a07ac713036e193c216865281bb24dc45688f481a717d41f2879104bd02de4c78979120e24d44768263046a29f468c4077915e29246974039807216a4024ca2b1d823d7201cc03901ea129402485fd0e1601dc06985ad0b5e02dc0169003049631b406e869281a71c2c2fe8fa10a7634ac2038dfb0c9a3da41288db2816f012403b8039094a278c38585fd0b5a16bc45c8b9b09aa40ac0208cee80ef00e425289e30e36289c14c83d1001e279c2144049807203d425280b701a617d4331874b00ee05a41f2819f0a7615b48018c030092194401383cd1d31067e2d685af180505a6252836d0c5e3ccc155816309aa010414d4077894a00e42fa874b0cc61bf43f98b790532003c1f2836d0c5e18ac6478f33039a117c26a8669114601da069c03901ea068c0cf81a302d202dc01c84a501a609e42648edb001600342ff874b1e3a0bc414d427982d2034c0d18d15007203d42d685af200609e485a802d0e2614ca0d1c03903462a140b48d150072129406982ad16d63b6c2ff8b3314ad0ab60b480d3094a00e437e8d150b5a16bc80182791cb60ab2069c0d31ae21b6a156cf750a7109e62b385691cae1b6c0698538834700e40b48d15016e1d34263840d181e396c8018d510a7105a601c80f50a5605a40cfc6670e0214cc3a741698a5602dc01c80f5094a067c72284cf09a61b6c799816902ca0bec033836b0abe3f0c0b68163046209e40158027173501b6156806d0e963f0c7ba4169894a067c267853f1c8a14ac30a803901ea05a40d1419f8a56185405b803901ea144c3a6840d16fa14cc389819f0a7e00b42d7835a8a6710343ba87770b5e0e3412885330e5d067e0cf895a829f053c48a459182720e5a2aec06d1aa105a6335874e816f00e425280b70aba17d43318d0107ca1d2c2638fab0092003c0b480f7200619422aec0b7007220242ae875116fa2d2a2aec4a5016e00e43a984c70dfa157481240b7807239d401c830b016d067e4f288cf0f2e24dc4a888db1db2248a05bc0391012067c295835b0a5600e440480f5016e349429f8569034515ae55e89e5119622ac44e8b0712ae285447f453b8e222fd2216c5ff080d067e07a8039016e0c2c2958d25094a067c72284cf0a7e068e0d18099934602644a341a392b624dc4f288cf0f2e23d47508922833f00e405b85ad0b5e0c2c5cd85890a5634940cf8fd1116e30944f3800f21e200e42ff8713046613fc07a84a5186a094432a83c90a7614fc799820b126e15ac4ad89e512a2233443d85c30b8204d409c8c3a833f00e42d685af173603d4252819f005a2df461a836b1fda1b6c1b98f3703463ccc26a804f085a248446c890b05b23a92216c42d0ad702644d1442d9fda30444ad8957085a44045e589088abf0a6c00785ff0e9514ae295855d80722c4c4f345338ca617fc27640b79a4a00e407a84a50a2602dc6e28c090b5e00546c08b7e8a5700e45b5840d0b710c2e3358750829f09fc19e830a816f349401c80f5094a144c0b28d1d1b8a391426784d31fda005429f804f029e02dc3be86e70a3214cc29589468a6724dc297cabd0a5e221429988a7118a37dc824414f829e2dfa299cabd12ae1c7c8008ff31a5e23d2298c2e111a514ae48e8267867a099a279c33d1bee09fc16a8d0889930f0c76d445f8a26036a1e8c4a507a110f64458886884f221435343d18b5a1c342138f670a7a180c7ff414f829e03fc08184d0861734246fb42098cb23962102c00b001a0a6c60d41df805a3afc0ef41f59cae076600781ab80ce134a0b2c513094a393c03982f321d2144c17989a701a61d52099c8c9118a218c26d84e481ab004c313409991d626344bb8933009b234476c4039807202640d5882117f6026201cc2090632035404c80f5094a2df41e88205009a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12a41f9875b0df200e4351487380321612135cc1b04d5213e25488e49057450c4a2482192e22ddc4bc47f392de25e42a2896c8fcf14fc3818f4d12b6254401c8ce28fbf258c5bb89668f930a4471a83550ed629fc82380fd15ed1c0e3338afb0e0600342ff86670e02193c0dd82510fbe17343bd47b78072123a3d7c8d90f6e2502381c66715f628fc53387af080e11a401587028f5f199c57d87c90f5e199c3808bb70376194a3d7c667147e1c043ba87770ca61694128838c891f1ebc247895c8f93199c30087010c991a8e4be89850d462602382cc0d12d919866e9895a85570aac3808660855717d433382ab03220a4c08d8705001a28fc5118c9508d2101c381c7031efd1ebe2478baa85571ebc2fa866715f61d443e483c307962ae4155874a8fc3237c4b78b2312751ebe2fa8667001e0a5408d87af0f9211a420387df037603da3efca9915751f262fa8ac50cc11ebe2fa878f801e12bc5ab46b9865a1d82350c27f064e1a82125c5730495024626884d308960fac00583c3187e0244356c12f09e9174e25184f909ea04bc2e946a58c420e42350ccb515cd18f6284863d007907de14b81f68c7b18f4323c5090946191a332c509094632543a983190ce219ac178803d0c7a191e6a58a2a8c7b142425185d30c4300a40978a9b1eb9174e1c8809109a2002c2bd83ea807b128c2698f8b007a002c2dcca2b211613e2254c0850a0a37920d5c513095206aa2dac6ad1d0116b6288874e8b37258c4be8541130d16665ee8985131e15044b5456f8e3225422b6c76b0ed20d5c58c456b8bce17c435c42839aae0a0c35c85f310911586097855a8abf1d1c3a483d28ab700e42da453d889e160229bc48f0a6e12f2247c491091e25b229bcbdd0a82261229ac00b012911263b484490bbd14be23684790bb9146622f8015099301d417985131e6202e2259c2730486091c18d44b185b606b43f38b1e89370d7c3b5440d8ed61da42bb8d7886db1d2466b43038e92167c42841a3867a098c6e78394832b00e434c816d185a3c4401580271e89011e27a84f90b6216cc023800f005a1c3c605411f8e1a1c2c204407b8bee35fc31881990322356478b40658fc2213a01cc06500f6166c01c8001081a16bc31e40658072000403d840d0b3616bc5b28b7b1f36047c6ce8d8309920194264807b1b3a00e45bd859b00020c0c1b687750dce0dcc2068f9b023e2d942cc8fed032a1d1424684b109661d443a782d30a2a068c2038abd0ca206942378e73093623244068bb288df250446c82870f6d065603d803916f6166c0008f9b099236742d78d830eea10342b6846f001a17fc32881bb15f60652264c07b0072166c0008b6512b200e403d80011f362dec2cd811f16ca1dd4373830306da195c33586631fda430a24dcf7b11e90f3624d896886db00e45bd8922860701ec2cd803900022dec7cd811f12b501962fa818f00ca14f42b08ba309620fa41b6420b8cca35920cfcd2321b505a634f86a50abe308207ac8d7082e2422067c6b10ab501f68218be280f700e407a800116da03d401c800116ca01f45bd81690cc617d40c7807b09561d2c29a853d019e174a0c6c96b124a25a447b832d1d4237643b0407b81ea00e40008b65031a00e400081690cc616e401680cf096212cc03d40cf8072000403e81690cc6063c2fa80f50a6a14f477187af019e0c0c00f418d80721034000416981ea1fcc0b486a10ef105a601c8b7b00fa1fcc60280f50ef200043ba87011fda14bc37381290052063429f8d491fce14dc20784b1096605a44a583cd114e2af40cf418d8072000407a87750e0201f47f687f30ef21b9c5bd8c050a5e00a44a5892312a20a1c2648749096212cc1e68abd031a103c7f38ee31e42082c12f817312b6441c4648885139a254a105c20b0a3245e44ca44c980722dec3f980f50ef204a429b807d180a3b8c790853d081e00a42b6800d00021dd43808fed0dce248c14383730b720654264819d0ad319ac57d40b7926a0dd405b452f927224fc4a28921128217942d6419f833e2c1c2a988fc8937126c4b5425fa08e4262105cfed0a5e256a0c6c9371fda05a4453819f0ad618844bb407d8072000407a87750ef22a2438587f302520634350807c831b198c2fa8ccf22ae01946f18d7680fb1fcc01c800101ea1dd4385877916ca191c3a484b10966003c12f853f00fa1e641b2818c80fb00e400080f50eea1c2c3bc87f316ca1b9c6028647096612c400787df1432252c5bd892312a224dc00a909f02a612343a28123025a0dcc77c82790f3215bc105807d1fea0b4c17e80b30e9a19440d2878f132a3fcc2b489168f1f29b43c7880b101a29344148c4d14ea03a43d083d90f021254486464781ea1de43f98129180a0dcc01c80010eea1c2c3738a8916ca2dec2dc8a7b032a15b429e853f0f3215bc78f800b081e0d9484c876b04fa1a6c264c94b126e254426485170e9e1d4c33582d30c8e26544b887c911c9191e32389570bca19ec3dc889a89930bcc160804f12a6427c32384bd10a6284426489568fe700e400080f5151216e401647df8072000407a87750e162a243bc8a1f0d4204a423784b1080d097e3b4876d04be3f9a3e4c8ff209627aa3dbc93b128a27ac2f28d748e2b1f5427146618bea19843264655a0ce1952353d0af1fad1a86255812d0252) (ReplayFast.packedGroup 6 0x90400e842b188101e6148878d007e01e42518c1b0f252c561488b111d2a080c15f89ad0e96180c007803f063a3b2c0168e670dbd2c4618d832102523b2c0164b058eea1ddc5db8d4095ef137c271858b18192bce22584d295bf01c408484d0881b27542bd8e34816b144c17980730169037e46d822312460a1c424880b046a24dc2068a9513c60d7c2bb80de958b21e443b8857118a198475b8dd495630a6473e4a919b1e237a422c50108660edc3d0883f083211f422c8b411de90e6e67c85c101921154422439396f615fc1c982a90ce60e6c06c48559276242c4f088d88737353c1c9c94b07362a445bd857f044614fc5588af31b2a427c247890d1b2a254417d827f12aa25644a78937129a0b5442a817b0ea2254c32b86af101621dc6e48ef50726170a357ca4d158a2b7c57c439388fe11f47088827111a229c56c8615072630ec3578b2e95e7252c1cd8a9116f615fc111853f12a2236c486867f15d7363c49b4adf8d362d443444ad9901621847fd8b4c958b220c5268fe0956319ac185874f05f62ac428b4abb970a1daa558cb7b0afe252c54882230b5e254254cca8b15312aae5458a0515331de461a8bb08737252c2c48a9116f615fc111853f0eea1de412a8373071600b438889ff0e1a0e6c420c951129e162c4a6439b953236541cd867f8922253a1cdcaab10ba29343ca87cd0f2e21dc4868ab3042604644a8421391ce2ac44744119956e1b3c6f4813b02320e6c60385c90cfe084c4204ab7928625142f58a7a9567266c4cf8ab184fe3702555c90d153b25444e288da953313fc6c9856e95232dec2bf8bd3089e0d3c1c18bd694f709fc0544a79918e243253ac491166903c67a080f094e7144452384d119ae01aa3b3c27f0ecd14de42b909f12a214dc4a54a619522374a52bc1bf21cd292e1018fa2949315146a18bce84ef17b464941df84ee009c0ef4a478ae23dda51ec62d0c56066453c460b8bea10e45f6860a94732bac016422d845a0672305c60b147127962fe870b13ca37ea51cc7490526402a36fc1311741037e5c280df0dbd06260c48e22944f14545424a25807225b250ac5e50bc623a47cd88e6942325e43f988df122223e45ac8dd91565283610e827494070a1c49349f18b3e1dea14fc29f0ba9115e03f845693cf00e449e49e5998e1a624f1ceeb1656273601685a31d911d5e1c187569383227c51f407d86b22f8c2cf807d159e3fc42b6d1271e490d662b68a710af20d643b649af8c5a18ac0e684c708962fc24d3c44b1aed269614e8327054226947f18bae934b2ac44b14533901a1ee42f1853293433fdc4b4492d92e2250458a892c92633fc43bb84790ef1113622684ce91a30fac26948b98a0a2d1a45bc8e91302141424b8b4686ab3b5c31f425f899e134422689a48447097c01c822284bf0d543b5876d089e22b4148800904be2e5400f8d67007e3cb212fc019020e37e2111c3550ed61db422788ad052237f41118b5d003e097c08381611bf122ce2a0894a915b0a441aa876b0eda290453886d901fa411c0c88b3a914731bc1e58650878f248c4a688db078e252a44fc2ed09360d7c54a88a3113e2b3c33a48a386be126c1768f6114e2228631290bc913f227c1d58779020630e244fc387070a37fc1d8822904e922665958ecb1c61222e3558bce9113167c03e486586ca1daa410c55912a51f9e5e889628fbf1b0c2fb8cfa8e6b15042488a528e6719c4361856d141d1be61408f4a8c87219432146f389a6112c5c445af921a24dc379850f11b600e44a784910a82231c6c7885d10ae1e5c4648b5912b60aa42d789591e5623d41b98f508de7290c4a986f3150a2562379c937121a1bcc56889571a4e01dc49186e70eee27c41c48a8b00591bce48688f50b5f19ac01c894f0a8212441858e7f15160b4c46d805d0276363c35085891e56248c2d78fee8d5b2a5424d86a3970a14f2305c29315aa3e1c356456b9a4230f2276c5f518da116e78d8650878f140c4f9429f8206052a141c4130de619ea077cde30212180c07742199bc60424301863101df112c1e283c7003d00d625383e509aa378c3184003918a29342488dd50eb612ec10c80ef08761e843c580170f8620dc44f800300c20a7c141856b1091000e00180350c160f7a141ca4d097610ec24a82830f010d76001803306ba351c22d841886db128c5f68c1d0e962de400783e500f60db21cec13901ce0e72272c44b0b0912ce3558d60848b1c0c4a882450b122d92243cf7f14b2121c00e8272848b091427287e70556199c51f803909da12cc4b6897d15a22ddc4c044b38cce28fc15587e71012091427284ed0e9e13fc38082f1179e1a6c39a873308f6170443b8831096612443518aa70bfa37bc5638a991a811a8e3ac87df192a20844ba44b38ebe0c9428f8521081e02ec58b89e505220c8410e84b289db1d3c27f88cd10f6170c09d893689cb202417988da848b202417982f10fce199c51f84e500721d3c38088e109fe125c27688c9119a218c43d84df0b820fcc23d86531efe091439c44ed90120bcc333874f055623943ac87e7147e2ddc87288e905222a9c37c89e3079613b2272c7e70556199c51f85050d4600e4380808509ca24f46f285c110c211ec46287330d362f3a351c5050fce0aac333813b0b86139643b88c510f2218c282875909ca)) (q (ReplayFast.packedGroup 6 0x20e435e86fb154e2ff43bb84010ab611c41b08f1284670aa426e811714d202b433386730eae40ec13f81c90cae07441198373070e00b4229870713fe3664235847104e214cc65e909f091e09fc68b82cb059a3c9c0448447224a2592299c6bd1e25111e13f8fbb0e861eac3da892314b627b44298957195e313476785830f4606a4480423385521374534848f015a199c33981d10ef21ddc22384790ab61c9439686fb024a1da47dd83af0a7e1ed416982f910a625344f78aec839307444a941178552137405686670ce6074408b840d1df2254c4a6894f12aa2fbc24b85e31ae9045e4a585331c6a14fc0568e39213e0bfc26e848f0466025c33386730cae07443ac8953121a253447a893712aa09fc16b81170bc629dc1ed8181067232b415286af00ae1fa40e4453389ba02b4333867303a2123c28ec953121a248c47a89370df2255226ec0ad0cce43640004233815a19cc17e87530466145c2478e3908df0f1c49b4233815a13fc33386730cae0744288840d126205b420086e70df6253c49b84dd124630441ba8ee9092e08cc23789f30df2239a206c40d15ad13764b8892d092e25f21b4c497129d0d8e64d894e82b323d448681810e6a2542084c9130922243a056c4dd0e9e1d440ac810914fe02b43b683631e9a38d435e82fd0a2a143c3db8ef903a224c40b684010e020da226ec159015a3d343a8810914fe1db41b184230e9d0c761d289dd0bca25144748d3b12cd05663a784ff0ea20b4c6a780ad1e9a38d40848a7f0eda04045c68363064a1b4c35e869b03a200e4154893109ba05b418e84010dce1c047dd851d091a248c0ac837315860dd43bc893b0b122c3a28ec4d51c1a395c5cc41599df20562237c911122a312c48589f311a905663dc874308de2c4440c889b10262bd41838305228a1c140ac867b03ce2b6a26ec4dd0e4e1dd226ec4690b9a2ea2223cf8f080f11a43bc431d85521edc01c89311df207440b684010dce1c047dd87430f76296c40987d501ea119c18e837315861de420b85891612244218ecef90e86296c35b8813063a0e842a089130e0a0dc207ac0f512490e862378920863b3be43a18a5b0d6e1eec3ea88130f72226c437831d15ee0b3426e8406815b042436a86bd03a22b245ae80ad0e520aa43bb877508021d441d082470ab609cc1c98930874b334c48b431d922225744b788df197202a2056c1090d7a1b543cc8b5d03a22b240568393074a1d4477c809f1a9e1d3c27f82d30a7e1a6c154831d0f6e05b420086e70e023eec42487430f561ee4405886114b61fec44e886f0d6e101c2c482190ef20dcc16687af228a1c14822867b0a3a404a203c859179a41fc57a867d15ba1c12200c77702621dd20b6c02d0ab61c243ba40ad863a0aa405683a50e9e1d4408486d516ba074435e8ac91bc629fc28b82f914b21c2401682a903a22d74486827f0f6e05b43bc838b06d105b6098816d06d10c765fc89fe82db03f4707831d02da081a14cc7ab13da184c14c8bae879704c43bb40ad874a1d3c0848a7f01fa1b545ae879903a21af456480ad16810a6648682991206234c2f280a88533060452988da815b1d3c3a8850f015a1d1c3a484470dfa0a6422d800f08021c0452c40ad815a00342ff874b0796116a056c4070a661d1430080ad001d14ce3a584b508b5111e3a38fdb080e31bc32682531d310e963a781090daa2d740e886bd15922aa45a043699f76456a14dc2f10575088614d851683273be44008533032504263b4876b02121d3c1b4801f044e1cec2e8822086d31d44084801d13b615dc2bd8447074a1e141c982af06d1074633686cd16a21d443b4876b0212089c1d2801f0896111c31981d10f09269e4d3876896a31b34336873b0e9e1da42e889db0441192e2cf87750c9613ea5a6cf250036040c781445b88b6193255dc58b168d14f63b6853d0ed50d9e1b38aba8d932a645458ec280fb143403e42198072312a105c6c9043107862fa82f1032e082c0f08229169922864508d7e969b065c6cb4b4b801a17ec76f45c78b86171c49b48f191e223cc47d858b04652906098855a8e6319c457d45a786be29fc36a87310b4e304a51ac76918fe1daa4fcc9f91fb122b65a5836506ce29c458c876880f722b43618e33148228d4084807a96971dac3b686d9163101a6034800e96830aa428b44698b4611a22b6cbe30a1a167c4448aab151615b20cdc5f5191e13b40cd840120052a363bc8777217e288623c855a9417288427d4871935a2de2292c2f30a490ba6338801305d108ae1d583b1048e09d210cc5f70d8629043b48109003e08ac10c8d0c866317dc34b8db710e227541c983308fbf19ac73f46c98d921da4505844b0fbd11a62d2802c880f101c2348a8c8e2b1c543dd4b3d801a1804637476581a6323a07bc0f70ca231bc8018764966b1cac2ef81250ba9072632d87a50392362a25fc663097e290a599c9ad08712ca66a1875a8ddf19643778e6f0e392c8e1488320855b0bec1564b15912a204c4f44b11850e35d462147938a8a2542120c7450d2611cc34b4079852201e458a85fd0e9626b41018b1080f30a4401582010f1a0c6c12a8d5300f20afc15d87930e361d2c120819d045a180c284801d18822dec21547938e8a12b425584438d261a64221842a848300ac148871b0e9613e40ce822d0c06) (ReplayFast.packedGroup 6 0x11b414f433181760b8e0918f248297052c46c853111a9052e0a582e505c623ca0a5c90b05ce23ba05dcf25169a052a018c4ad01760cc422380310a1a22242cf8f231dce3fc484a44af910e23d2154ccf718ee234a10bc6a304f100c62518331095600c40568955091a111c1b98217140a16c476587750dce0aa439f8fbb0bd60464257898a855312ac24684e9121a09fc3da885305522542274c4a31295085e25180bb066212ac0188955091a111c1b98ef91fe213a410b893912c22374487892519ee2e2c8aa421792aa2e2c77c82170a6513a605680bb0662111c0ed8db915c613a43ba42179246236c10b890c8a6714cc49f4217996e25420c3c74f1b761d4a018c0bb0662111c25184ab12aa16641b9848d0062160c4648ecb12b62814849403187722434406880110ae16642d3827f06e227a42d7833d16620a8c5ac80310f72233c0c38797042d16be476898f138a25aa2d3c939127e271446c4447888e16c43bc45838b322324486895b16b224e449f8ab711b1111e2238778897324e446c890b1aaa24f2223c0bb135a1d243a284e90b6600b43bb874f0ea630cc0ea82fc882323f44c5909b13190cc605d833105fa1d4c27480bb06620bf43a9850d15a21dd45b286e712a20cc425182fd0ea2198c2d784b886c309e43518632866326b43358ead143102ee3648411094612ac4d68749091a1d144a885830b1213a42d985b10e9e1d4c016865705a60bdc595838520761ddc373824f186605cc4a780bb12ce23a448d827f0e6902ee48680bb04fe0cc205dc54101760d842f5827f088d02ee429885d0f2a206c52d82131a8e2c8405d83231df1160e3bc8387070a00b476587750e0e36341b986e7094610444a884ab091a255477c84af171e3eec3da8853121a253c4a58577918e236a257c3410662111c2f5890311d2260448d82e5118e2d4c4f4444790921ed44468853163e429c46988c711f510462578eeb17c614342cf8eff1d12282a1cfc8e920fa239a198c96911ee259c6588964841724640efc8ef1962246a0edc119159a01ee03d820a823319943388a671cfe077c0ed85f90026046431386c3199218ac1f183c506610466332894b0cca077c00083630ce239fc33281df0002004c313811902b20e7a154c8db118e253a08cc67114ce254433281df0002253c3388e7f11b62e3c05681df0ce239fc0098627149a21dc5338541121a21743cb87cd0f2a19942b78ab315d6155408c41db83be076c33286710ea2073451185fb038235b471d41db8cca077c0008b8f0ce239fc533844701aa076c77c89890d6e25844bd87fd09221ed42f58a0f1315076e15481db001d0aa633282598ce217ec63241db8ce239fc5c781df01aa0ee422385771df21994056800114ce00bc0098a0f12ae0aa40b98a2303b6178412c8533121a10442e688d715860c9c8aa8394882304ec02e84110d4224a2299c8d9121624f4208cbbd118d0ee636783b912150aa677c82a911b2242c39a893c855315bc77c8583105214cc3fe88050f2a0aa41ba86a7082217ac08487b48a673be4299458390ae200415484dd06ea32dc48640d58ce239fc06a45778cca252a223c6650ce2299c206c3931e7d0e7e3388a6712a10d86473897f13123e4448c41df955617d45c786711cfe199405681df0ca228644d6801303c22e641b041df8ce2299c4a880ad0cca19c45338e7f0bea100c5118173032e0e7c2028b5b0026077c169840d1df2283c7a7800f005e111c8a7853389ba2c8448644dd91aa216c46b4447881a3be422388d912161cd44f3444792461c64056840d1df2287c2d9877906e600e448684118ffe209c19380f3100a1e543fe8815100233dc7ea8f5f072e0c1447085cd11d20974130813903da1504641858d07ad103649c890f124a0c9c32a881d17050e7e33285f50ce2100c1b0ca23039a0c2a154c929124a235c463890884670a547c3845a83a3104c20841c99bde2db409889310ab5045e05685111a721d4a056c447015a19cc00a866703a2072408b8233081a0aa46e3851c822f072408b8c6112950aa60e484a30aed0a6628483608393072454f8233822e252a0e4c117039210344a541c9815a199c4aa8117129602b433988f5015a199c0e8863d0392178c77c8447035a253448688db010a0b5c6ba82ce82b3236c53c894e822f045c056867303a20a6417c81590b4e126a0acc1172076056401689ff0b1208cc4864299815a19cc08b875709ba40ec0ac802d0e0e1ddc25b8d990b0627fc23885330c3211ac15484470cae145c3a98a8305a60e7c7e48ef903921db434d853f053225420acc0ad0ce6045c3ab84dd08020e1c77587250e5a1de424d81251df207241d782d305f2253c0ac88da8c671dac5778a348c331374056866703a217847dd8e7b0d7a1bec6428690822f111c05686670ce607444a988f5126e25542f1811721f2248a2e9c3751621045e05682a9129a13744a7867303a238e43e489510b16045a223c4dd088e0d8a2e8c8fb092223da2e6c8dd092223822c1c01d003216043b84447891a1374534844704e215de28981d1164e1d4c08b85891456293c05084d109a615ec6984447815a199c0e884dd06d2253454f863c86c313d427c85d3025e0e44269427186d22532119c27f022e137405686670ce607441548a690eae123c119880b0c32))) (q (q (ReplayFast.packedGroup 6 0x30bc23884b5032a1d2a0a3cd8d1d1e3d046558a20828325641a0893712a2256c4a78bcf1196233c455879711ea243413182e1067a2cba099ca49129d04865838936823f423c3b0411b92b60da4080c951129e236c49b85450167141455d4071817201bc6bf86c30d36176400a81010ef21ddc2c4870d0d0a1a0c510840b0ac204ac0928c6b12b601c44a689d912aa24344a888db124623d419982d70a0a06b4099875c80e301c428980b2820335fc2ec8015017201bc36386c30bee0dcc08f810102360e0c5958387005a1c343ba858908e2065434c874b03c612344ad8ef90d36048427f89230ea61d3c16986230282245446a850512210506858833310321fec40088cf05461d8c027853f09ad04864a68fc110c2205c48690b11245046e03786c30d36256c08d908f0c3a1d7208dc5f7140a1c343ba847108ea287434c8c6b001e0c4c5c941019afe17dc0388c610a261d3c3128623181206ac26b8749094e003c6f180fd020605c452580b303fe3b9a05cc06f1afe1b1435d89e3017234942ba851105fa051c09040b98d461abc4f180391afe1b1435d85f7126202e40a38515002a2d34090859f08d216943b98107049a1a640598535085502e603786a30d5e278c6bf86c50d861aec34d8db90a1a02e42e781410eea1c3c1c6406f8d8e35fc36286c30d761a6c08d874905220a4c03782e913c6158c3578303031a1edc05c8141071a1c3c0808774831b15d45394101926e16241e340b98f6e24c424489370c3a256c1e3858922ca176a037c73102360a4c14a800f05221d243638d7f0d861aec34d806f00ea0f9426a853f1bc6040c2d5809985da08aa037c11b052a0264179801500de1d4204dc18d127101be04d82f31afe01bc4508101183202c204dc2f31afe01bc2878fcb0172040445040998d8600e42cc811b052209f435d869b0132226410d80cb126e063410d85190b321adc04d8935133a263c47682b306ea412a04dc2630eb615ac4648929125e235c49587eb101a124432e81ad0a0e2c2c167809b09791b4e1ba8f7885d7086c49b82eb0d6f248c48388fd11f60dd47bc88d285d7086c0658263124615ac4ad421b9822236416f88f28197268c4c6893311d6251c8358f79130502663db8099016f145c54140999f66086c04c83cf05d61adc47880b7126a235c31b8920816f02dc4a189490196236205bc0b718221b3e131856a8d6f24ac49f88e313e625ba175c3cf05d624ac4c7917f13110f3e4bc8973124e23e46b4893a85d7162c478898512fe2384065892882a325444a688db168e24da08dc3cf0d461b0c3628e470d6e3a3c17585f70e96046c01c8d7f0d361ddc3ba811f07160e2437b8151005a26b413584710afe166434c895b062e042c35ec04f0a6e2a9235bc70f0e1a1a14016838b06351a8e357838b071227321e7c5f7023635fc36286bb0d4618946ad874d208e0bb41e78121020203fc15f43cf8d8a00e42fb874b12620f3c361869b0d6e1af43bb87750d3204c47a446a385d617dc3a5811b007235fc36186bb0d361d4417686a30d7a06445a58f4309460c9404c8d6310521b3606e89228d6f17dc01c86c30d361c3c34281bf0d6e1af613585990b551ade0c881708d471d4417685f70e96046c01c86c71afe1b1436186bb0d361d3c498851109122d2c1e786af1e221a8c34c853f0e1e1dcc2ed814100591abe3bc87770e1e11a2351c2ed0b5724dc4ad8923065a18743b1452592d6257c49288dd12723de44b045198b32214c42b89bb119216ac3ad82b285d717dc08d80390d8e35fc36286c30d761a6c2b180bd05d6149428c83250b3240d430e875a8bbf0a4455045d98a12128c64a862318110ba617882e90a2a1dfa2d1c9d31541142e2fe887d13c904862ec85df0b46122205ac07305e6144c00a84c9167202d4090850b164e02546e3829507ce35f455682bc8a1702d41798513167204840d5850b01291a8668a88bf1c1a1a4232ac5210a3e03941db89be8c7b09fc0c085298f6a14a230cc27f0302330a0cdc5fd0e1637bc7cd8b6d039210041c48a390ab611c450e41678bfa1c2c5958dfb0d3219340b38db282f7290c0bd86630bea144c554819b18f603da2e6c5130ea513b6006840309d916ce098872e841b20cc41b87f10f5a1e0400b820d0b1e127c67945b180e636422d7c51305f63712119c2930465160e1d883a9024637fa2b6c403182d14c6769895489f70bec18544ab96061de2078cebb17a60e0c22780f0840f0c843c68206881b3cfc5ae86d91c6d09461ac840c833f242c13f8530823f09440df407d8062314c018850f1b2601f425580310a1e12b4246895109f624744a3890504fe0b540d6859f145e2f8c3ba8373023e067c4cf44fb8c6a00c428784ad1b32167c4448409005a023427d45338cda1d3a298c8f319622512255c07d12a21c5c31a80310a1e12b43a9859f0ef21dd408f8ae30a5e11dc255411f8b3e3b2c08f8f250957028c27d407d806201f43ef895480fb14c44a884ab14ce02b42b6807d0ce912ae01889510a62143c2558919144e14ca255c8f5006216c42d782d70b06128c25589651286267473581a30b3e33022d8ca2712a916be4cd8583944e143c299c74f0b3e28bc3258a8b01463c92298cc53006113ae0b98a2289d326b450c84eb1b89111e5ee8a6116b102ee05d829f8a5e) (ReplayFast.packedGroup 6 0x1c1c3518511007203a444688c512b2255c4a58213129d03a601d838b071200b423487750e0e25642868511129625342d5850d00760e0c1c58389005a11a43ba86a3126e11b41b985110f6e145427f803912ae253c4aa88db0d3e152c2f587cb1ee20b743ad8b6f1dda243447a88c9119e0a2c144873110ae1e5c4a980e91b62362a109c54b169100ee28685110f6e145427f86af158200ec2d58777080e1de42c484690b96093c7e08861118a083c111829112b60c6c192901a841f1edc3bc85891f821f544a5820f121a256c109876d064a2bfa107c7b71f82218452687d5129600e448682130c462b8201dc6af0a1a14443db851509fe00e4491820f09ba00ec2ec8955121a253c3ac82810666255c4a588db0bd61a7c2a5805d0f6a0a0a312c94b0c47152c4a7461d85ae0b7c46a44b9924613fc01c84b88a3731f407b44b985a6020e4a7890d1296367c46d403b89721374107892315821abc28685110f6e145427f80390c3a3f042c4877b0dce255c2f5869f1d7222344a5894f11b6152c0418f71050e23d428d873115f60cd44a986570075187643086159d72255a26ec95b158212e4357850d0a221edc28a84ff0ef216242e5876d064a3f044a5886109ba2a5423744dd9df2243442485eb204512e62ec895488cf15a45a5845a87af1d0c38a881307e62f22107c9590d5e255c1078a6b12a9083e560850d0a2214542f587b709fe00e430a915d0f6a1eec3a1861d10a61ff43ea88130ff60b4c3a68fc10b121dec3848707005a043447a80ad1246027c57d84670972174c1ba823515ea06c40d7902911aa238426e8087216232bc2a58595041e0f5a30ec7510ce623d230ac5eb12461edc30a81ad050e1eec3d587d513ee3f042c4877b0dce1d4432b8fd88c2b17ac49187b705a618541768ef90f761eac3a187d513ee204c7e085890ef61b9c0d686dd0c89185649b85eb0be706b42e94407976e101a2eccc35080d173e5018cb08b5712ac58984688aeb151424b8a490cf23bb2152c95311ea24dc152890c8107125c2cb808309c1000e2a580028a6b112c72b4519976e2e5c5cf450b8a122a0a262c27f14ee105a253c51315091266255846b1609124e24b8545209e137a230c0ad12b50f363a289ab13590d768078952824f1c047474045808a049c0044045808a049c005435588e2290219cc5af016902ce24b80b28623307c54043078a263a2a181c9e90e7e2c7a175c5f915010ba664b8e091c650b863da885309790ade2c5854b19ca222a159c5130ea90a9618889b480431244290851f06ba03240108418852f13140c88e22800729340018dd2850b0a1402b82a481d7197c1318ae901d6124c3d685b516e90a562f9867c8507214c46184bd0ec625aa13dce230e95011e01c804684eb0e3c4d242598d4e24ba12bc5e30ddd08860568a8c83ff178c5c341f19c4629ca0dec0ad113d068e17081a2832b178c1aa418d825612620c1c65d1bb50506256814082fb1c2c285415d801a09620a7c5eb0505051e2828460827f19640c1411b8cb21852070c70b162d03462538cd6801f034400740d781ae003a033c067001d012e025800e8087010c007403f807e003a017c02f001d002e00580e08013002407040f592ca24944d083cc80e3150463340318d361aec3618d7f01c600e40378071017219dc018811b0b6e123c33886c50e9e278c35786a30a2a0ee41b98ff11df224dc2448145211e1d7446488c3119e200440687b9102a1e5c07a8467060e0c141cb839512b20574087825d04c207c43fc87dd027e34ec4864145923e25ac4bc87cb11d9046e4a58841023504ce4a8858b129d046e2cc826512b62e3c2cc8951091e232442b909f097a12ec466887b1186206c43186090b8210a449b894d121a253c26f8cdd1a0a0efc09985211b560e6a018c6c312b61b0c01c80b9023601c43388e7f00de1a6c2fb889900621d2c13e894b077216640a2890d028e2f3c46488db1f6a24da0a3c93d18ae238208dc0710a1a0ada05cc0710ce23254038845f00e219c42d680390d8602e408d894c823f04044ad40b9971e01c204ac4c30e9d01c604a874f023e02543618039017201c42cc806f1afe038c36386bb0d3617dc0a38b2b0ea645ec44c827505f216240c687b7213e0c944ad894d1f822f643b141479df21664820814f1fa5047e3618039017201c40378d7f01c61aec34d85f7028e189408f889902fa09f40ca41ab927a124449c41958b32256c0a7c95112b2195c0a7417d8e9612b40d5414f926e06f446488cb119e200440688ab0f2e10845f0890d11ea0ce41318ae4828b2454471893f00ba053a08fc071017201bc01c8d7f01c61b1c36286c30d761a6c33b87b7023e25644a8894d129e24dc0a2858b0b32252c4ad81951652243447a817d108906f66fb8bcf122506ae3a58ab1135a2a5c52b419592b62f3c46488011d6624320a3c0950e9d051684f85991296256c7d2893710ae23246fb890c82832ed427a4095807202e435d806f012a143c44c86c704f617dc018874b0d861a6c76582eb052e06f45cf83890e1e080412b409580e202e403780390d8e35fc36286c30d761a6c2fb80950282047e5958275028d02562cc809520823f4c30e811e812b145c595814505f245ec13a822b075e04141c38221005a02540048c2e831b2cac655802d1442)) (q (ReplayFast.packedGroup 6 0x2ee2f5869f0ec6232444787b906d2274202cc0df0076290c29980bb0d461abc01885f71fe23fac02c40bb81be00ec521853302e2167c1078235217e02ea107c03b1e4505c601d80df1486255449b80df00761d3c33888f5129a05c406f803b0e9e195c299803912ae253c46d8959092e083c4ad8359115a045c491890d12960a04193874314b6342a107c6e904c6075619f908883071a7c0c141cd807631d406f41718076037c5218c8d12a905163788bf681bf00ec06f81451506158c0b887030e261c4423483310ef105c60a2803b0ea60bc43a78a8301be19d405687090e0e1bec3958469005a17542ee853f0246101c8b0414581be00ec0a287010e261c442ec802988d200b401482e2828b037c01d874f028a1de412a81710e0e1cac4cc802c82e300ec3a9874f01be167433a82f7066200a414f414580761d4c3a7814501be169423487730e1e1c24129824f0b3a19d417b81cd046224342ce814502e2252c46d894d0a06083a0b8c03b0ea61d3c33a81d50b3a3eec32b8953022e3fb413c83d5099e1d143a4817084f309fc6ae42318072123424784d1099e3c2c69b41cd81be11a4384859d028a169401d87530e9e19d40ea82f70e1e3eec12782490ee61624169865712a614fc0e68fed0db6256c13c857104620c943b188c9110a2004308890d07aa09fc3dc8d07054509e64a58959126e243451489b6839b037c127814500721d6408b857916320b440e6892306ae111418d82138016274a0e6c2ff08dd051601d80df14ce05142cf81cd0e261c443258a070059073601d80df14ce05143a9859f0b6e19d4178807d10a105162cf87090e0e1cac01685dd02462f8a06fc14501be00ec5418937129a037c2b1827905a205d4491803b1506254c3a982f100720b4c0e689551f36084c46d42d18072123c08b8979092e261213cc03b02ea037c541856312a61d4c178803905a607344aa87031f36248c1ae82d104f2125c4c186cf11f50b4647c86cf12ed09e61438213142a234c4ac8849104e3a82109c375050e1fdc72841cd92460a1c2f1893706ea073447d88d311f2125c72841cd8bc609c42f9417182e2388a074c8f3127a24ec4a284972079037e074895500761d4c169874f039a03a40ba892312a600e410982f70cea02b406f86af13e2243413c88f912f20d7472a42798bc60da43da87fd11ea22f44ad421392a600ec3a781cd01d205d401c82130ce6167411a859f04e2248c2f1893700761d4c1698375129a394446d42358ef63fc4198421380761d4c3a780e902ea19d417e851d007205d44a7803b0ea612342488497129a167c52e84f52226028454d84d31295073677c81758eee1dd41c4846881d316ac49190d301d200ec3a7866b11e903a64a980e902ea16ac4918f9b00762a140a2897512ee3e242008077005a38b449d4175922205162cf877481d3070c07484210c3a0b5c6d1890a81d3243426c87770b563e6c4a980e9015a1dd42348e2d04f225642b987b716aa255a074c37309b216ac4918f9b12a600ec01c874f150a195c7f680e9092e18641e885e5117a267c3fe84b3137625146d1914481d326144c18f571301037e1c28387005a11a401d84851801029e4ea84d7014e112202cc469066100ee0a289530a1a144401d837301d2248c06f8f9b00b215a43db82d1129a0a1c3fb82131ca1051606f80590e063e6c074803b0a22143473a86630bea22b417684671fe21cbc2d982352006048c30f85da80b3051407480df1f3600ec1b9850d0a221edc28a803902ea17841688ef91246016453783b91ca2253202cc059129d05d60a280e91df2037c7cd892300760dcc28685110f6e00e40e6830b129e0b4402cc05905be0b644774059929a02144ab89eb1ca2202c40883a50bca17c452687ff12c623fc57080590ece1e9c2a48174839b051407480df1f3600ec28685110a2a0b444a684ff05a61d340e6892285a3145446d41cd9df20dcc3db808513d60f5c4058811074a1ffc3ea8b0909c616241f98a890a720e1c1d083270639051606f80e900760dcc28685110a2a39d433185f505a2118c7f882fd039a08d425c8144839b17d433187010cd231b40e690031571118e2fa8663070a29bc28d42d181be17d43318e7501d200ec28a80ad159e3fc417e872f0b66048c11a85db16321b644d7423595a6122206fc50d129a03a4491803b06e6143428887b70a2a13fc01c80df046a202c4308fc10b120b442318731171e0ee4041902888c723d449182871c2e0b7c46d42d181d200ec28880ad0eea2b3c4988ae30e6601ea141c54b0fd908d64aa80df01d2248c01d850d0a221edc28a84ff0072185401885f713c63fac46d8937046a11a416e880d154e20a44ac82830e621ccc041895a850723d4750807b12b508d611a893681bf254c28680e9124600ec1b985110f6e145406f89550bc6446c40588db046a0a1c49b89eb013e084e16f88f481bf255428685110f6e03a449185e3050e21240748923007213fc28685110a2a1edc76b8213050e3f042f1803b06e6202c44684631296253c46d8597010a2d3c4f587bb0e2a0b4448682d30f2a0fdc06f89f500a61982109c5e310c203a4491850d0a221edc88d40e981d200ec1c58389005a11a43ba846d06e6144428a8ac112b6088c486894b0f96236a074c03b07160e2401684690eea) (q (ReplayFast.packedGroup 6 0x23a022c04509f108ae1af822b072221920d4c1a903622402121c24314190e461d8822904550e163318aa887031ddc3ba8feb17690d261a482911b1a0e045da43678512155a105c20b123905360a689148433086448a436590c637b21acc5990cfe2a721a6c4df10c22544462894f1116254a1a5c66b0bfa0d16385811e846300a44a8411f8c9a08c408f433f8a0a2f6a198c74511450cbe03e84d507ce0f946bc8fa8863b028c317418983123a7a175c8811186184c3ae8173064a3f120b2c2fb00e635f4727816509a62b7c27242e78bc625c2171c03905c6253a172cac70b650b8e0148793118a2d0a168c29d0c3a0b6446942bf88fa16342e0429f918a0d1214cc3b707bd01c62c78070850309f479e8c9684fb43b43b441158f161e943e98787076e045213cc00d0c0a08d2138ca91122109ae4458427119100d6039803484cb0284323412f8a122a14285803c8077128c2848f5d09f204bc01d424f80ce1342125c12900110926148826b0406273c52542358d261a5c239842a829b10444c4412385da0d7c1d483b10246380c0a6420f805201da0b8c02b004e156c5b5411f8eea16cc3bb407782ee253410786e700ee05c40bb823512b6254408f824912b205c40bb80390c6a255c4a7869f0b1615d4125827f213e16bc05a890c8497162c5e7857514922324145828910c6313c26f411f8492083c373807702e205dc11a8039023d09260bb803904e108d601c87750eee0dcc098855b005611d456389310ca617843008223034a06ec27d8271039a25341248235129d092646c88d504fe35d47104235921a08d443484a8846b204c5a741cd92de25ec48a81cd11c5084e34f8bce841f05c4537807702e205dc10782130bea1b9c3278c6d05da057c80184751595057e317815f191d08c623a8774842701dc3a8420f957a05dc03b8039147e07c2041c083124506f642b88c904c906e62518509171214d4269417782e201dc373874f0eea1ddc2008a8b177104de287874e822f311428f40a78a221d4c2b9824b1eb6029c08b4099805200e40de82f10e621ab454a849b063205da03bc171026e1b9c3bb83730eea162401480390cd6198c04c804b176a248c7168959129e255c4a888f512a624dc03b890d164e083c46d81b902763d444d6882d053221ec2b78e851295083e20184f10c923e7a04cc6630cd604dc373877708021dd401480390cae156c04c81f192b2253c4ab88f512a62534410890d092e07c204cc0290072088c04c80b50d5a24c20f8c5e50c31073624b82d904fe39420bbcb5d1bc605da04cc02b0052088c1b38a2d126230e43b6876b01320bb40bbc2290b0504de01c895712b605c433588f502e2198c09b81698bca254a09bc6e7026e3a3c491802902e2198c32b8959129e25444a985451116396446488c3110a215c431881b1a5e398c486817702fe2a0c27f81cd11b605a44a58509095225320b4cdd300a6016c0b441cd805225446308b27129625341ed83d90b1603046a3419985ca3d5a09bc02912ae05c43318fed0cd6195c4ac8137054a256a09bc1710cc619ac32b86ed12a223d47f6895b19c624dc131819911b60b9c4a789531116232446588cf110a22ac3cb8e6316ea3d4409b817f06f630ea0ccc263002a0bcc0ba8e711192232c46188cf110a215c455881b0f2e252c4a7895306c6398c0b9817f0332198402782bd05220b6c2b589228333098c5ba85bb0a420b6c574839d187505d61798513099216c20b8c95912aa1ba44ab415588e21a620a4c50d095a055427c85a122c503a633184ec81bf198c6344035806a06646a684d305760f947144035857a00d416040bb93a610e201ac747006a38a203ecb5d06ca01f2051c5fb05d501f62be8b5d14e2066403e82bf0e8e38a41f2863080fb2d740cc857d14e213343188e4d05d5016600e86d71d79012e3ba877707122ed201dc39122c62342014c5b70076037c29987530096158c014807d14ba028c02c402981be012c01d853312b2158c3a982f90e9e19c452180bb029200a44aa8ef90bd603a40b8895b121a060c47a40e98f6e456a014c149124600a406f804b007614cc4ac875305f21d3c3388609007203a464e41719e8e3d647ad4149809600ec3a982f9126e05d437380df06b202ec01d8533009625642b1874f0ce2195c5218149120226747cb89188293012c2b1890d01be00ec3a7867111ea02ec01d80df0a660d644ac818312b502ee4ab802981be012c01d875305f2290c29986a30d5e00c42fb89311fd600a202cc59f1a6613d2025c05900761d4c01c8eeb041e11a40b883891d1e093c0258149074e0c6c109831e80970164107846902e23a3c12782490dce0e2401d80df1486167c54185330e9e19c44ac8acf13c6256c775865700720eb4192834b069a07344ab869f03e202ec13e876306462324004800b10ae223c025890d13a20fbc2168a4715c2186a0f8c03b00b2083c23481711d1e092486a8faf07120eb41a6834b01be2b3c4ad80390a7e189401d80591506037c0f88ea909ad083e4f1803b01be1d4c52185330eea1de457183a30a5d05c601d80df00b22a0c4f18acf0ea61d3c3388657148614cc2cf846912b625641c287770dce255477c892305a600e44ab890d066602ec0b8896d11f227442a7854d0b9e223424e849f065d05c61b48cb111e9) (ReplayFast.packedGroup 6 0x494113816902f62aa41bbcabd03e1089e17c83af0756089c1bb43bf8e7a218467f434d896e427c1a6894c82d319ac331820f08862e940b441678072253c24889510aa612dc0b384ab12460efc629917b097e110c464895712a60a1c69e43bf92a213ec0b38b6512b202ac2558553077e232c46788ab0f2e2db40b48aa9211e1b320b4c6570cc60f1a0b3c4fb02ce199c3a788090a1e0be422541678ee604c401c894f092225442a984b70876314c74784bf08e6248c23a8471050e059c1ae8eed02d2255a21dc9590262162427d8039129e124425b843b05fe0e24555802d02f6427c2388abd126e25341a680770d36149a03bc9510072253c2488553096e39c452488c91196230c46683bd10ae22ac40d887b097a12ec09085211c3e00cc21980770cee0e6a21dc9590262248c7f8855b0a1e2b445938a4306ba083c55e8502878f0d7409043bf807242340dd912c83d312dc28b410f8922154c6ea8b371192230c4668857103621ec25e84bb0a3e148415f842900660edc08783df07fa20cc3e7883f0f5a032420c86ed03d2284a1d8c50119fe0efc77a432b85ce140467f8ef519b20f041df4329928e250413589428607226449b42b78922232446188cd10ae206c43d84bd0a422c9470f803300c103961db8cba819300cc07280c8842b0adc48b41db896e111c4a740218e2e0bfc25b838f06ea02cc10d802111b63de465b895b121a076c10788f50606255463980e90bea2d2c3c740b391b602061ba8541071e12dc00982dd1ef2256c0568215010202cc65b815d02320774488421585ba0dd47bc83b0810312dc1ba856f196e24344a980810ad22552040c13b05ba0dd414385410922178c88d87bb0ba6202c41388770f2a06c40d782cd072e01c415f808106520cac64f4021929a124420483c6800b016c0298541016604ec16e8491179e1fb410a843b124604543d08153000a0a243e7883f0a5e0f744bb8b49004114be14889ad0e9617843dd452781c20d7202ec90d11b60c9c1dc82ff1df215bc4a5849100ba34ec52887fd225e166a28ec5e3163904be01d812e8a372b9c53e8af48a2b196444688a7151e2f1c12b883c89bb19642f188490f5633543dd8d5d111a229c44e8237076a1f5c5e382570c2e083216dc2db112622543ea87ef0f2e1e6a225c0290e022d94015848685df298c8068c94832f128c284802900721a6c7f681970e1a1c3c0168bb509ba3d7471e803d1ca6399c0918c1f16f23c5a0cbcfed0d3600a401c82ef032e128c284844b088200f42698691183e180c5404197832e395c350450b8a1606e4301860500cd142e28586a109ba2722285c0290072065c71e801d088228ec34890630e1a2ed4016808d1455140e28188ef1ef6242a281c2e3114e0482013c02707162aba256c5f9095a2de2271c6fd0bea198c3b241bb8bee198c385853b18da2d6c5df80550d2239a40dd42bb8bee00c431641858c7e39dc0c240f985222cec15d831b01f200fc1c5800a8987015c02f89be893723f420488f888fb28444b7443d929a10262c583ff8072253a1f4c7790eea0e2c383847287c726244c688fd087a40521eec94d007204ca090c12111e90e8e02a840908ee1a421c2c3ff17590d7e4bc897112ee222c512420d8dd2309c45a8ca50e3e08341ee41038ed62e1429e40738052126c039810307210d261768029137236341a483a31d1d08ae8b78ed8820702b4176835f045638cc081853c85df38f45c486470d4222fc83442c19c7a138c5c442b385f60aca0cbc4a30a1238f4604858481571b9c3ba406f8ce2057417881970f8e077400980ab070a0bbc7ce82c11c521fd4317822f07c601bc370418b8bee19c41a580b90c5a18ac0c5847c83bb065c33882f103c20772181c2dd1ea219741818824868b17dc331834486ab1ddc1aa869081ef17d43318a431c5a03dc0af81bb1d32269c0068a010dae130c1f440f78bea198c07b8651176a2b2a1f7cacd07dd13c62af89d2805700ac013855a82fb11c423a817c89db12d460f42c98e8228dc55182c8809b236c4a68951009a24da25cc4b911b513962848a4289c71a9432344dd8c42191a01dc44b1a6200ea243c775090e11ac7bf44d7852228747238df883ab246448d8e1b03a9132601a80670bf2277a01ac51305e600d225cc5051f8112ce58a8f70893b3164452407398c201ca245c931045300a411080ad08e62b8c2004123803a21ca039c123152a08a45ae403580e600d47028e2289132c9c25185090c151216427897c88fb0f94711905088e7156c01690430ef111be237865f117511be482865b133511a60da8e2288cf22e42a280391225118e080894c88c3239c4bf8545016506d60da8b3c889317dc6db8630888b122c36d8450814b1d4c05280a109a5110e1ae875a88731bc42a8442d8a4e148c64c85470f49109e5e389b3151d0b2616484e281cf20c4462859916921d6c3af85210a3e1acc35880e7077a1164644433b86761642208c911092e244a203c0ad0eb2266c2f183ac87df3204338807a87af2f544b243d18af62d7452a86d90ed50b9e1738972860728dc4dd8302876311844ac43ad932a02b44cb43a98cda1b4451e43a79f0209ca13cce4b088209e2139c7371f0609ca1d2c77706460e8e0958a20874319d43a8439d8d3211c4221439180721ab2047c5ff0c02))))) (q (q (q (ReplayFast.packedGroup 6 0xd7477d40538a32248c0018b27055e008401c894f12a23a9c10d805311ce42bc02fcf791285014e0018ea7164e146449182af0072253c4a8821b0022236c11589368023234c36988f2800724340298003004200e44a7849112a2016c0088c5311322e3c02f88db0682231c4298795146e3dac559405f80a600445c7800318a60b444a884b70e3200e428c80828023016c029800312a2154c00885330cda143c49b805f1b79004602d80530006008401c894f12a202cc04b850f12b2036c1a0801105aa2c6a008c55303e609fc24888c90fd61ee42f685ef126e154c13380570f061e7447a8011161902ce01c894f12a202cc46488570aed02ce2a981f280bf09fc0108039129e12444a88553096e215c40087b9118e169c75985eb02e60aec474405380a6243401c894f12a2016c4a985e314ea2324445895880a7000c010890d12a2154c01c894f0922017c13f805280bf00e44a785e11f76226455386fb0b122ed402583810eee0934847869b0d321d8c2078d4280a700e44a7849112a2154c3dc88c916b2146449183330ec60c0c1ae40238922154c44586ab0cb209ac46488cb118a3bb472c8157111e22ac11b828b07b20f6c003878304ae145442389b10dd2163c20c8a488007008401c894f092225442a9875907ba014c04b800301661c5c05d850100be246489b891711161aac77886591192232c4618a4910c6008c11b82c908b2159c3d8405f8a0212442a9805f1192230c466885710c6206c43d84bd1d6a12546f2851f0a42170c68280cf02221ee46d587d10191033e2808cff092a0f041d8405f8aa62d64445805f132102ee488835f05ce311a059c94d01662564001802107ba25442a9890d12aa00e44a7849112a624dc047809f11e9023e28082d7011d02ce00180210072253c24889510aa602cc48689510a0200841ee8039129e12442a98b59067a076c24988c91186233459b885710c6206c43d81351d6a147c2908ef50852116419584831b56212c3e780c881672444173827f1b122d62001c94d0006016e01089548007243402983dd12a2140430480970072253c248855300b6256433683ab04fe24dc5ac80031192218443b88570175016e30480970072253c4a8805b00bf1404248855300be29344628831053e12ec68d80cf01ca147a02fc5010922154c430887700be12f442b88c916c2346c3ed405f8a02154c43b85c310c237940888cff07ee017c02b87db027a0d0c3ec810f0bde1e0202dc5010922154c25b875909262d6419e80e71192043c430887710ae0ec2029c02107ba00e44a7849112a2154c25b8fb311b602cc48c89110c6e20bc042885510c221a45268831102612f425d851f00a60edc219805b0c122e3c47782df035a0ff414482ce80b700e44a789510aa60f7424888db0166244441788611062147c25b8fb3149a12ec21984bd00b6014c46288830c6e215401089190eb244dc48b8849161e222c14481fd022a027c67488ee8167236c25b8fb300420f7401c894f092225442a988c710a6217442b8aa314b623248408b5910b202cc1688d9f12463a3c6c68a21105e09fc20b80a9064a17ac6558d9b12ea1bec12140b38072253c46d8951118e214c55183dd096e154c42b88c916b221645c780b3016f12144b840b38072253c46d8951118e214c55183dd096e154c24880211f6642042f18a7a811f09fc1ad85e31b5a060442487ab0e861ed477983f90fd2218444689ed14b6214c1ed8567050a3e9c6484021811e02dc0598167096e00847d983dd0072253c4a885530eb2199c0fe894d11b6278410a40b78042059c25b80b702ce12dc0108fb307ba00e44a7849112a2154c0a840b3868a198c06c8a3f055602cc0b384b700423ecc1ee8039129e12444a8855302b20f5425d8853149a215c5518877119221643f089591cba22da0acc7590bea12dc7d985530c5e2f140c8875b08b623341f9887b077e1f8206cc021096e12fc30480b302ce12dc0108fb307ba00e44a789510aa61d6448682fd10aa2d6419e8809119223340fe847d10ae218c43d83b1021d02ee1d887b8816719ac047c02102ce12dc06c402182ce00e44a784910eb212dc2bf89510aa60084335834b01760d7438c8013011e101420183ed085e29bc5dd81bd0166111425e82f11c820cdc714804f09d213bc14d90371c8e3d52047c021069602ec1ae81670072254404780b38aa61d640de8158811f05743898711005a008433583cd176a13f404781670072253c4a88a3f126e2de4059892282bb008433583cd02ce254425b8719069602ec1ae8039129e12443ac857f0aa629bc2b6864d0ca62eec1f685e10e8e06dc10786db037a2ed449b844312b212f41ac877d09fa232c466804f121a1b7c5438ee71156227443d829b08a6255c0388e470cf610c4207845108f6172439081391c2102ee0108b8f0bea0d2c33581670072253c24889510aa612dc3ac871900262eec0ae81e1031e26b40b480bb0ada100c1e9871307aa3dbc25d807f10ba215c3e688c9227a39745044169877200e44a789510eb20f1a010c6c90eb2059c5dd821b0072253c4a88ad11556083c49180cb004205a21e3c92301960086010893682d3154c1ae8abd0886232c4ac88ab0241059e0b3816914d625621d5c2f90ea105a64a8871702ce00e42a98def0eee13ec54c87791442) (ReplayFast.packedGroup 6 0x83c89884428007000c0218958800700cc26c8003004200e44a78951000a03540308952800b00cc00b8899000a16244a884d90086000c0108039129e154c25b875900b624dc33a86eb0436236c09d86d3124601e4192875f000e233c3cb852a80b7226401885f700b601bc4d6874b1c5201c427e84f50a1e2b5436f877880e3394c1e1844880df17dc00681910526307c686801b06de308c17982b880b717dc43882030dee1a4c12981be802f255c010895512a200e44a78e5d1192223c01984d9000600847b8801712a6035447a40078aa61d7c4678797002e41e2002c003000e0d2449b895100b6141c00180430072253c2488553164a21e443b887f10f6215c46288310f2e12f400284ba80b7236c4a8803309b2008401c894f00b6018600b895480b7254c00180330dd6195c179850f000e0a441a48951004200e44a784910aa6035405e84ad002a006c6c885bd03220ae4192875f18e62324461888f10363dac28f8031081e392a011c24b0641005e2f18022800f2544001829d0072253c2a98923000e13fc2838a83002e1aac35986b100de124446488c310ae206c28f852119e6031c3c587a50f8620d403082990981005e0038951096e1c6401c894f124612444a88553096e39c4461881b0a4203140638cf3119a21ec46588ab1192215c52480070a0e00cc001829d0dd6195c038807700b6005c6a285c50e46384411c8ce080ef154c038843308fe13045f4872300c208e43e0407188aa11745f4405b800600cc37586570072253c4a884b71ce2232c44e88c910ae0a7401084910aa601dc26080610f7a1f0c3df87ad0f16096c19a8ba7028a255200bc00712a216fc01c894f0922292422a847f1246154c25b8e711186206c29080c5018e33cc00184ff1506141c00b87a1187620fc2f38e59076e10643768c58802f00e44a78951096e39c446488850c12233c3cb88570066010c001829d004212442a98335002e1ef403084c1076e016c1948a331c2242bc1cc405b842205e45d3878702ee210c33b8418802f179c72c8613076e05e43c040079246254401980210072253c2488553000e22644aa8957050e1a7c2f58eec800f248c4a880330086000c14e80210072253c248855300b6170415f847f00e2232446588c310ae227440d84bb0a3e148467983b7018e031403b86ab010605dc33b8419108e001c00b40838922154c461881b0a42031c28f88c910ae12ec1db8cf30106362c3d085e9107e316420c40838922154c461881b0a42031c28f88c910ae12ec1db8335000e211c20c8add1ba1001e30485530922230c40d851f1192215c25d83b70f8a001c15b8179065101de1db83df07fa20cc41b883f0f5a005c20c86ed03ca1acc14a4071924600e44a7806f850624da02dc49110f221dc42b88c5106212ec3ad908d225a147c1ea869b081e1122019c05b12a2008400183dd0066248c14e893712aa0a344a6405b92a20084021803312b2248c4a6805b12aa0a1c778895280b7000c02d8a3f0072253c01080430066256449184910ce2017e02f806992aa23d481e895680bf45ec01885f706aa28843b98143044d016e00181e9150500ce021895900060d2449b802112aa010c010805b068212dc84f800306920bfc1ee8039129e12444a88553129a23d40a8826305e6017c05e843100661acc738807706ca2322019c4910aa601a452688c510620a3c25e8e790a4217b42f787a100661e02034c7e910c221dc0e58e1f0f3d017e4a680430042016c1a084b7213e000c1a482ff07ba00e44a78491069a254c355807680b712dc84f80430eb2000c1a4829100420f7401c894f092225442a982f100de2b1449b895512b20afc038894d069a254c1fb888b0d563bc41b388cb046e1ec2029c931079605b2021c003096e014c02185330cda3aaa021c4b700a6427c01083dd00060abc01c894f12a209bc02d805f1f7601a4021892280d30d742488553129a0a1c1ad87b50f76220442987d50fae254c47a86b515f233746798df28087017c0298003007212dc14883e9176e010c1d28777144204ac55784b51a25010e02983e900060a441a482af0072017c1ae80211f76016c25b909f07ba253c24889510aa61d643b98b0508d6010c0a984b50e9605bc03483a70dc635ec218824b06420c943b188c91186221442b85370f72206c25d895311ea0a2c674865480d300641a8824b03ed010e02983e90ee62c1423580030522017c157803912a2010c00e8069009e3b34112822d0e6d01a625b85530eb214dc46484428087014c1f48773160a11ac098800305220d2402f835d055e008401c89510aa612dc3ac82731af601a402780430a6e1d2c46486070ec6002c192820680d30674001829106920d741ee89510aa637e415e832505e61d8c49b88cd10f62c9446d4043807212dc3ac804f008614dc00588c916e2081a02fc05300060abc01c89510aa612dc3ac8aa70df61ddc098816d08e2017c34d86c117ce1afc03484ed185e1af426b40698e8e1814301822d00d236a426b8ff080bf2a9c23584710df61ddc15786910d2a2304302821d1e220d24139405380060abc0108039129e254428c8b271246014c44c8aa70df6086c5da877706e63f94008808300be239a041c491035a236c5888f790bc62502029c5191246008401c894f092225442a980531f76)) (q (ReplayFast.packedGroup 6 0x255401783b3005a00cc2f1828b0f721eac6ae886f046e148428f80c308663112017c009015a088c13e853f0016275c365800f003e1d2c4d686c3072603f45bd80e7091a0c843428e8f03361dd42c489550eb20454502845306e62564071869b129e19dc17f802f006700b42f18033110a1ee47698a3304fe0a245d788ef10ce362a019c5e3105221bc43c88a90a42147c019827f121e242c488891511de108421c850101d605fc5c083b708660e6a019c5e30f6a357444083b7086628cc6f98baf137a23ba016c9630aca25044b88917130e264447f82d50a0227a47b28ecf15b2204443c8a4d0faa0ec200fc6cb04fa03f44eb801f0d0a087c18f401f8d96002c4eb800f0eee1dd418981551409003e3a380e48017002c4eb86cb149603f413e400b80122dec10182790ed1002600584a500aa388c0048778801701fc38d800f0016035a00cc0390b09002e007801900aa00e4005812b0ef1006603f800f019a2722007c71b00fe01540468c1b0522003c3428683063e08bc6f189d700320f841f2801f02d61b940d08105142e1bfc394872509a207043a882ad0845006626a84cf020a0c1a007c05500fe023460d8019005a00cc26984d505021444007403387c2029400f400f8072003c60d807f098e161420f8032805b1c6c02a807f011a00e400c8c1b0522180c373804f1d16144c014828112b600b40fd868d003e0f8427884cf13be0fcc29f86fb0e1631844ac80af122e246432c84f6805b180c18f869714620f14267401980aa01fc0468c1b0522006c00c8105020e03fc18f80390ede0804346804507aa0f94265803f00ce00b47c28b350b59019e23c846d0bad00fe4ad894f0f2600fa022c05500fe023460d800f006713c423b870b0815006602a807f011a00641e2868d1c1e135200cc05500fe023460d8603001e1a5c186801901c22724386840b0abe131c08581250ef1006602a807f011a00e400c8c1b05223024268803307aa14fc5ae8571007f256c4a780e10df61d4c3a7867505ee2564022803f1191011655a810e807f22144a986ab0a61003e03f805509461c6c033803f008a003c0464045894614246048603078a0f0c8318140807f019c251871b00fe0154022801f026200fc035808d93a61a2c828406b8946019c022801f026201fc60d860307c2107c148838520c63a2c016808d00b628aa01fc03f1836180c20f90a0808b019c251871b0a1201540fd8045099e2e2403580a58e8e274c1e29052808b0154251850900ce01141ab81fb003a04b46b5874713a6414c4e180ef0792161427c80a5029104b602a84a30a12019c022871b00fe0c3c60d80d781ae2722022c1fb06360c7c3a389d320a6270c1e4804480cf128c38d850900fe015434081290d0a1a0c6b7827b16f2414418f812d003e1b2c5f38d7f00ce04bc27884d30806142c676412f8a12128c1e1802909ea14b409140678a12128c2678b89078633b403384f8825b0064707825e8253113c22640a1892e45ac270407f80aa1dda035cc1b007e0c8a02ac28100aa0c5c0358e23062a306c01f827b154204a44e4807f001e3ffc50280290b0a1074794869480ff08fc26a406b80aa0c5c38d84a5062a306c302824b003608d409489c9073a2a9c140806a80ab015438d820300fe0904502407f8706015452589d704061814006812d0072074c502870d073a2a9c035c80f0062062c0dd406781421d4a02ac05518360c4c3018067043e1a62033c055084a281202ac3831c4604b401c894f06e6274c2d190510bc217f4035868f06420154140895b139600a41c5842b08e22a9c033853f0a8a04bc0e64055850214244e98e2320a201ac3478321070604b401c89cb07122ed402a84f480cf256c01485e100fe013c82b8067015e28ac0e6890b12220864208809388ce235203fc95b0bc2388c81b807f03722564049851303b20f5409e89190412245a09ecb69126d01ae01c828107160e240168029043e388c82885e10b46274c1c1812d06e6012c3ba846b028a0c840fd868700d6053c81b813d0126144c0fa414f8a7e256c027890d015f099c49b406b929e256c711812f0772024c0e690370a8a013c035801f08a20f5426581870e9e256432b8e590aca3fa40578916828b0a041c5821f13a60e0c711812d06121a540e98de300d604bc0499036827b388c09880930a262bcc09741318a121bca096c12d0e8a388c5258353043e0922096c29118361c6c5bc85df062240dc0968131139204f40fd83091bf104f659186951e52391a098c68f1646391c220843f09a904be7118513049d04564ad80ad08de0eb44c8865d11fd04464628bce821f2f3c3ae8915067a24fa07dcbe510460c7a073cbeb0a7903963018687001e0c8206cc02112b503564c6893f130e24544ab8d2711f9008e011831a819f135419783e70c522242064c6bb0bee1a4c3488f050cdd03167168bb4817738b45448b9081730f447c9400997862bc409580fb0011009e095802680cb178c6a28185086a019424040b3825e0b02041ca650946142401e84d3056a0c7203ccf510602322a03bc673056501c6613814f082a0832037c03911f501860d883790595016e3878bb4808f09fc11e404387ce0f942518039017217dc3a583a3008d00ce4d485a28043000c4a5401797162552001c0290005001e27f874e800b) (ReplayFast.packedGroup 6 0xa4004800704420dcc4ac822908a6123c4a7825108420534023800312b6088c00c8009093623e447789030a0209fc2f5884915b1015605680d880a3001c4aa404b88c225ca01fc993006a23a2016c07501460ea200cc5190031008e62980b2803300640118007005a14242c3402d80522dec4a78023000e00244ac802d12b6000c4b3896511ee00744b0402d92b200fc004820f0046006411182f50046001c004822316f6253c24880190eb204544ac802d007e083c7dd895502061d4c0cf832513aa0b4c218804b11de0eec0ff8916809709fc58e87ab0e86240c47f89ed13ee227452d8cd50d3a04fc1518bc7184e0ef4261402d80461434287802c807f00640038009007e00e41a7802905de040a01fc0230032001c17f895b000600fc4b4896511ee258c1a487b3121d00fe00c800705dd008e0118509216600a44a880230cca00a401f85090946012c486829102c9012e011866512b6146400c80090072253c107803f06ba12dc0038bcf1192232c4618885111e22ac44e881b0096246c48b8919123a242c08d8ed30cb239dc5e380708097233c3cb88cb113a00640118665000e1464004803912b6083c1ae8fbb052209b449b803312ae19f446d81e305ba04ec0258325072e0dcc191818d1c49012e17880091d8a03e201fc0230a1242cc00c8009004619944ad827f06ba24dc16a833d1b6a013c18c80328047252c001895b00520e4c1118b7b000e002400c8fbb1b2a1db4192890d129e124426288da803725a41098960803300a4011801b00321464016cb7b129e001c004820f06820364111890d12aa09fc0168969133e24142488436805b243413f894b092205341cf85410152011c2f589028047006408c80d8803b084c59f8f70803700a400d802d12b6008c36b8c508037007400d803f004702f4287801918a6008c00380ad12b200245bd894f12aa011e64d841b1219008e05689590012083c05e80db16f6001c47989031202174447785eb04fe1ed44528a350d3612ba00ec50f01b600645bd8609000e002401f80ad044629c45e9801d12b21d142468749135a18c43158e9102c205cc32b8023002a0c946c882d30096011c481890111de17ac13f8528809700240cf8c9c808f2564004820f000e098c4aa81ad0962071c39f87e904161ffc6af403f92b600b600180191295007628780db00321e4400e85f901150076538822316f6277c02c83570b021dba00cc4a30a1200b400683e501a2302401f8029003a103400c401d89a6007409484c8807f142401684a307ca134c60485f916f23a2a016c4a30f22128c01690570a12134c4e98abf192900b628484a3000e16e2005c69d1205001e0058663005a17d401f800709c6128c198809502bd002e02381270015011e01f8aab0012001c55e803903e100fe0148349000e00b405a822312b60a4401c894f007e01164a6849708c500fe2448eaf0aba00ca003c56914de00b43358c95000d00ce28484a30121001e019895b0cd600b42d7874f0a220f7401f8039000e011a01fc00b006600b43358469036a17d4016874f0a2200240b884ab01a60b94563855b01be04ac07d4007805a16bc019895b0012253c1ae810f008a0694466887b1192218c1ee866b04fe001c24b87b90bc219441f9803f09cd001e004802d0b5e00cc4ad894f06ba043c466887b07ba19ac3f980070fc10116004895b129e0d7408788cd10f623241ee83b9008a011e4a7890b0822245448888d50a8a22e2022c80d1d1a00fe01f907312dd00fe13f886306ba253c2a280b7007e24ec46f87e1013a13ca01fc863092e12a43dc85e511d100ce01c802d0cca029c2d783b90cd610343a784ff006600fc255894d121a00b42d7827f0cca19ac2348039129e029c0e1863505fe236c04284a9014221a42f0836b0f9a204c08f89d3059a011c7468a210766056c08681b30fc61f943c1881f00a2051c1bf403f8b1212aa019c94f0012262c48a898712de238c13f85e5010a07342aa80a0805b252c001895b0052088c0788aab213e12ac2c4802d0726094418584fb0eda1da416983250d3600cc48a8afd12dd00ce001895b04462dec4a780090a8221544a78541092209c445c88b700662354472827f0bca1d0c7798a5b0c1a0a82019c94f0a82124445c88b711aa239413f85e5198a1eac77989ed21e6184a016c94b0006256c55580f1001202b41118b7b06ee003e0bd82fd1ce9002e333870116ca2edc58284991efe202439c8475039e194a004c0290016002406c400b8016012c10f805b0ef1002e005853f04f9002e004800b072609f2005c00b00122dec0078955190e0382007c02d00122dec0058bd30446003c486402f91de197413190a703fe12c4446860f1f31003e3b58a35064a10c4007402d8b121dd410f8778801f123c1f7802d1272258c00788f6805b02b431a848f0eb2253c1f7811512b209fc016894112e2261c47f8ff305aa14040d68cc510d6015c1b9837b06f22cb432183f913660b6c0d3402d803e24ec49f808f11e5007e13f82d5001e23f447c85011a3e3314344880b104e218445380611b9216543d68e110b6a2cba007c5e30c79002e004827d07261d6436180ad0446002c4eb86cb001e14fc07e8b7b003e039c3a5848d135a0c843428e8f0336045450284530eea16241b9895901c61a6c4a7867705fe))) (q (q (ReplayFast.packedGroup 6 0xc9449b88db11ea2084134403195a2008a012c0230672128c531806d0065008e011894c8023008c4a680310cd60054331802512b6000c1188029000a00e44a78545002205d44ac89630d56026a008c039006219ac4a78025002100c62b486eb004a00e44a78011926e256c1188545043600a40028923019600442d487ec804f256c0018029000a248c83385248047009c06c80ad12b21364013802900463ecc00289230072253c11884090a2e39044a585410b8e21dc43f88310f2e351c46d88f500f224da011c93709b205ec27d80ad12b2009c01c848f129e08c40118abd08120014491820f12961504410895711ea254c58385e50939008e01480050045009e01c83390462009c017c50511b5009e7df8026805b198c2fa829700fa1d2c0678e2905620f9455c40278ad2253c1188de510d2204c002892304362bd449b4025848a256a011cad10391007e01480050c65006e056895b0006252c4aa84d9000d00660148039000a2264251850900160064332801b0582048c00f80331476041c2668585007a110460f83110c063c5a00fc5090ce2010c041401b8cca117c2854007800e253447a850914c632546ca82f1003619c401d803c8037142425184d11c7a09941604009800a122a003c1c3000a248c00380090016006449d897710da0f3c1928c96803300142518509003217dc01880431d5e3024269863102c60db41028040803314242c3800b8052001455386fb00a63b2c0648777094614245da824d048e08fc66d8c0917cd002600388991299001e0e18029000a001c4ad80ad041e0024110822906e63fc40fc8c6113821872004c1c3015a0d0410781ad000a248c64a8675017200248a589f9133d00264ab80ad0386325433a80b90a1234b40028923050e42b42594007846225340038509038600240058587004624da005c0090072253c304853312b2002c4468f7111b631844a2400b92b2001449182e302223c2434f803e801300144918039129e22c4196880b10da04444ac853306b9001e0d680051246025c16f822b0a1200144918287126e2a0c01e890d0c8e0b8c22b40058032253400288f5000e2554005895b0006252c00d8c6111b606b400f82d70462006401483dd04fe0024282833f09b6255c691803906d1002e078801a800b00a40028937013e002a00fc01b0692243200dc005126d002e00c800700120e0c54640058016007c002800312b600a41c9805100361a6c3b4401b803600244ab401b80120014001895b015a083c0058b7b00522564111894f0032123c0038027173a182417f822104520dcc229810313aa10c4810865919aa1ee46ae88490f560ed444d88a9111a08dc50d871d0c2e271c5e3823b0ff220ec4268789004a1ea41fd8481010e02fc2cb8135023900160058b7b129e006424780270c12001c004896712ca001405682230052083c4b4890f12c21f9c01640058032002c00389650012259c5bd894f091e009c5ce860912b60d74017820f12d2196401489611892166400d81111492137472c80051196230c41388a70826105414482c7058606c444e881b1b620832017c009004e18244ad835d0016001c00f8b9d12b600645bd848f00520abc2cc8b45121d007e005894b0052002c5bd894f0032123c0048007004e2e74304838f0006256c08a80ad0446083c4ac80d5020629b42a08501064a27544aa8431003e00ba005c045001600d403b8019015a256c01483dd0012009c304835d071e00e44a782af092e043c4a88bd9097100d60058029004e01441c78019015a256c1ee80090c120d7401c894f092e225c4a882a5022202d443084b8801700a400c894d004e0144004800b0072256432c8035129e083c25b8007173a006424b804712b60f7402b829105d62a8c4a884b90a2606240b24057892e19641c7810f1192232c4618885111e1ee4455889d046e206c5198ed302262f1c13f8e7704ae0194106891a808f009c0048039129e125c02889590cb200d41078007173a0bfc11180471316245413f87b910921eac66a889b1152202c446823707f222d430b8dc9178e32a40f740478446009c0048039129e125c4ac8035041e014425b8957005a243201ac959004e00242ac400b8012083c0288007004e2e74304838f003211bc01480351fda00e4111894f14da0eec24b827f163a002c4824035800e009c2378009041e0f8c4ac8051096e00240038027173a00640ff849b11f2240c01a895b00de125c44581111492151426e88cb1186229c20984151cb20a2444e8237103639dc10640358012009c028801903fe23e448184b70072088c4a788ef092e00b613f84dc804f001c4aa8953006a02b44ad8019071e00a41ee80470072253c00380090a6613fc2898013008a125c7e08861118a009c313802d16b2024c48a402d98521514691827f1229009e29985130cda1d445db801900520fa4004848705fa28843b98291005a009c1a383f10bf606441a98c36808b00644a640358032253401c894f0052011c02b895b12a600d422f8497071e040201ac039129e0e3c014804700ae256c00c895911ea0114131865d008e015c4ad8953000e002401a81d50306255a02bc40d12a5011e01480390032001c004895500aa252c001895b044608841b980471f7625c448b8c5b130e159480840478006256c11180190072) (ReplayFast.packedGroup 6 0x13ec4158add03a207b461d8543002638441fa8464801b0014118801512460c9c01c894f00160044000802912b22324522895b126211cc20086e706ea20a467b800f092e0b541ca825d1032404c06380f31df2003400b88e504b2178c32c8849111a109a00bc0050462005449183270072253c008800100522324522895b001a24c423984010dce0dd4007849708120b540048ef905f60c643a88c7912aa005c32b8b6310920fe456c400f80022532004c0010022002400780090072002c008800103360dda004c95500160044002892312b218d4004895b2082423c171882701b9002631a8005124600e44a7800b002200040148959003212dc77c82310eb200340048931192e04542398325021a100470a86e700360dd4210886d11f2126c47f849710be178c01588490ba6021c44681af035226cc768401b927623cc4a084970a39006600d801912a9006e00d895b00020044007801e803700e400d894e803f00e4000800b002200a4002801f0336085a00cc00500021edc0088ef9005218d400c8759001a24c408a847308021b9c0128022803300e4018894e801b00e4000802907de0022000c021005a003400c8635000219c408c8e7f004d0086016800d003218d4000894f0022001477c800b0052248c010895b07de007c107869b12b218d44a58491033e077c25783271e32348c453402d803218d40058011005a0e8433a813705f900b66ca8937005200440028923001a006431a800100ba253a00cc9550032143c5218ad1005900c64ad801b8006006c49c402d807200340058011005200141b080d88033004400c890d029600340028ef9001608c40148923126e0dd41938fd5055220a440082751662198c2fa80e909d500660068039069600643ef8026803300e4006800b002200a4002811906c1003649b800d09b218d4003400d92aa139400a8011000a3be40058923064e0b5401680190062255455e88ff00660a8c027800c8067002c40188ab15a2083c481869d024100362518509002200140dc813109a60fac0068fdb04f500c611882d5000a248c19383750946142425b80111df219944ad82e3104e339c19d8039129e151452282671192230c0278801102a04c426980331fbe0fac2d780c70766018c4c8402d80162564002892306ea31dc4148801115e254a015c5e3064e0dd41b8851b101604e43ff884904ee127c03140258072253c00d895b0022007c34d8421000a248c77c800b14be255401288ef226e04242f94025864e21b447b88ff0ba2178c6ae803b1092174c1ec88191152202c4468257006d006e002892306ea002c0088231000615144b4890f034623da00cc00b12b10056008890c8027030401a400b8016202416980ad12b608c401c894f0a8a000c00880051246004c487893905c62a4c4058827004e201c61e82fb038a23da009c0ad12b600a40058667192a129c015400b80aa02b44ad8029000a248c00585090a260132005c0ad12b608c401c894f0a8a01540088005211e14cc3a787530ce60b4c00d800b06ba1d8c464880d0326125c83a4011802202b44ad8015004100460088231002a00044a788b300262aa40088025002a000400c8959000a248c1b18068804b195c33882310032004c4ac8015002200044a780d91f76083c01480051246252c49b895706c620845938229213e2534229840918b221d4452885319f2387c0764015802600a40ba83190029004e00c801104620014491802505e200b4018820f00263eec01c894f007a12dc3328a6512b6065c32b89370a8a1ae446488cb11862214455889d1036255c33e81e703da07ac4aa895912a601c4769403d929600640188013007200a40088937007a1624001895b0eea3cac08190bf04aa28b201ec0390462253c4598231003200c41078013002200e44a5894f1f760014491803d1042256201ec49111b6255c5928c5910e900c615780248027009417880130ce212840ee402d80320044016800912b5009600882310062256c01e801b007200940258942804b00a41188011003200c44ad803d003600144918039129e151401283dd000e0da425c859310c100f600889550062256c0088005000600641a080f512b600a40028923000e13640264031803200440028923015a00e41a0821b050e002426c8955000e00c40d5894511e632c44a34031800a248c14380ad041e0dd447a81ad13f6255a011c9410a3a23ca00cc0230032236c49b82dd0061006601180130032004400080270c4e01ea018c9370022008c00c8001129e236c0188027000a248c1ba8491046202b414380290102255401d8829007a101c2f98904807b3d4447a403b901a1ee42f186f4806300644a5402792b6009c0018640804b00a40018005124624e43f688cd10f608c446e813b1f660f742e1401985d20064012402d805200ae002804d124500660088018804b0014491895b00520134011c2f30b9a08c4593843d01b20bcc3a8865700522c9c84f8039091e0fbc00880ad000a248c4a78955129a254c2f1802316c60fe41fb911b050e223405089fd0329008e0148b27000a1b9c59680ab080200ac1c640118022008c0568031041d008e0118011004a046433185f5046600b45a58b32806b10b42a18522804b0044056895900462c9c0128011015a08c40148031007215a455e81030436)) (q (ReplayFast.packedGroup 4 0xbdc47a889912ae318446d8c95005225445418039129e256400580b900920314177400b921a0014491895b0332254c00e8c72801308c40008c610012001449182870812136447a802f11b6021416f8039129e125c6f2886110d220c44098cf313d60b3c11e837306fa06b44aa8def12ae002c4ad85450a3e044435481d08017000405680b9157a01cc0f84009805e236c0428009121a0ffc6f28861118a000404f82f712b229bc5c7875112a6222c4ad8c5f013100262db800909520ffa004c4d900020014491886110d20b8c409895b169e317c53783730441000649b800f0002218c1188039129e102424b84b9001600144918375002a0b54000880d188600e44a7849700223be400487b90c762552004c2310812223c43180090022001477c84df09fe140406d87b907ae0acc32b895512a618e4547400b800a248c1ba801505aa00044068c43034a00e44a7849704621024431800900223be4014866b001616bc3dc85e10ca20fcc63c84de80170024335800512460dd400a82d50002203462181a50072253c24b823110c6004477c874f09fe2bdc1f982a70ca10006118800b002200040028923005200e44ac894f002a0b54193837500123be440c882910de0c14079833b15ce0e54130825d1262003c2398409092e1004373800d0696) (q (ReplayFast.packedGroup 3 0x145c0998cd115062432004c0071296000c4ad8001007202b4014800518a60eac32b8009070e11cc00584bf0cd602ec039817d03e1002e003894b0006256c014800118a600241c3847308a60dcc01c894d02660eac32b909f000a248c1438363129e02b44ac895112aa002c4a98b8f00bd002e1ad85410bc6028442487bb1d9e3bcc04482c5111a1f5c1ed811b138e045a004c0071296000c4ad800118a600a484f82f90756001449182870072253c4a8854106c602b43bb877908f228842b08143075e089c0eb866b171e02c44aa8953009e178c170400780122534284800b150a001c4aa400b800200244a685090ea6) (ReplayFast.packedGroup 2 0x1000e252c001895b015a00a40058899000a0bb451f83911cea0262002c00100162264003894b000600a4004856f11b60014491828712b600e44a789510a820d8c0568959121a2c0416c8a51064a040c5c780f700d1002e00488db000e252c001895b005225440008039129a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h36 h58 h59 h60 h61 h63 h64 h91 h100 h122 h123 h125 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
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
  have u127 := (R (R (R Z4112 u36 36) u63 63) u100 100)
  have good : Claims4 f s1825355 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1045,Z1784,(R u121 Z2529 121)⟩,⟨⟨(R u27 Z477 27),Z3775,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1223 57),(R (R Z2033 u8 8) u36 36),Z2727⟩,⟨⟨(R u70 Z673 70),Z4042,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,Z2224,(R u127 Z2837 127)⟩,⟨⟨Z860,Z4135,Z860,Z860⟩,Z1562,Z2377,Z3318⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3610,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1091 70),Z1886,Z2577⟩,⟨⟨Z556,Z3823,Z556,Z556⟩,(R Z1291 u58 58),Z2086,Z2757⟩,⟨⟨(R u71 Z717 71),Z4077,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1479 u125 125),(R Z2299 u61 61),(R Z2883 u64 64)⟩,⟨⟨(R Z896 u66 66),Z4160,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1618,Z2415,Z3372⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3663,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1130 7),(R u70 Z1940 70),(R Z2618 u59 59)⟩,⟨⟨Z590,Z3868,Z590,Z590⟩,(R Z1321 u122 122),(R Z2142 u58 58),Z2783⟩,⟨⟨Z769,Z4095,Z769,Z769⟩,Z1497,Z2330,(R u57 Z2928 57)⟩,⟨(R (R Z950 u67 67) u91 91),(R u1 Z1659 1),(R Z2456 u64 64),Z3415⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3718,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1178,(R u7 Z1977 7),Z2674⟩,⟨⟨(R Z628 u69 69),Z4023,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1386,(R Z2193 u59 59),Z2803⟩,⟨⟨(R u65 Z824 65),Z4115,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,Z2357,(R (R Z3182 u61 61) u64 64)⟩,⟨Z1003,Z1724,Z2488,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1054 u69 69),(R (R Z1795 u67 67) u100 100),Z2541⟩,⟨⟨(R u27 Z493 27),Z3783,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 (R u27 Z1231 27) 57),(R (R Z2060 u72 72) u100 100),Z2738⟩,⟨⟨(R u70 Z679 70),Z4049,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1456,(R u124 Z2252 124),(R u127 Z2841 127)⟩,⟨⟨Z873,Z4141,Z873,Z873⟩,(R u127 Z1575 127),Z2382,Z3325⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3616,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1099 70),Z1895,Z2586⟩,⟨⟨Z566,Z3828,Z566,Z566⟩,Z1296,(R u121 Z2100 121),Z2762⟩,⟨⟨(R u71 Z726 71),Z4081,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1483,Z2303,Z2889⟩,⟨(R u27 Z903 27),(R Z1635 u128 128),(R u127 Z2420 127),Z3378⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3683,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1146 71),(R u70 Z1947 70),Z2623⟩,⟨⟨(R Z601 u5 5),Z3876,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1336 27),Z2156,Z2787⟩,⟨⟨Z781,Z4100,Z781,Z781⟩,Z1508,Z2334,(R u121 Z2944 121)⟩,⟨Z975,(R u65 Z1679 65),(R Z2461 u64 64),Z3434⟩⟩,⟨⟨⟨Z453,Z3724,Z453,Z453⟩,Z1194,(R u71 Z1991 71),Z2680⟩,⟨⟨(R u6 Z644 6),Z4027,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1412,Z2197,Z2807⟩,⟨⟨(R u65 Z832 65),Z4119,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1528,Z2361,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z1015,(R (R Z1741 u66 66) u100 100),(R u57 Z2497 57),Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3578,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u6 Z1069 6),Z1860,(R Z2562 u58 58)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3789,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u121 Z1249 121),(R u57 Z2070 57),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z691 7),Z4053,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,(R u124 Z2261 124),(R u127 Z2849 127)⟩,⟨⟨Z880,Z4147,Z880,Z880⟩,Z1589,Z2387,Z3333⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3620,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1105,Z1905,(R Z2592 u122 122)⟩,⟨⟨Z574,Z3835,Z574,Z574⟩,Z1303,(R u121 Z2107 121),Z2767⟩,⟨⟨(R u71 Z732 71),Z4085,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2315,Z2898⟩,⟨(R u27 Z916 27),(R Z1639 u128 128),(R u127 Z2425 127),Z3385⟩⟩,⟨⟨⟨Z424,Z3706,Z424,Z424⟩,(R u71 Z1153 71),Z1952,(R Z2644 u123 123)⟩,⟨⟨Z612,Z3881,Z612,Z612⟩,(R (R u27 Z1348 27) u59 59),(R Z2166 u122 122),Z2792⟩,⟨⟨(R Z790 u72 72),(R (R Z4105 u36 36) u100 100),(R Z790 u72 72),(R Z790 u72 72)⟩,Z1512,Z2340,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨Z988,(R u65 Z1685 65),Z2472,Z3445⟩⟩,⟨⟨⟨Z460,Z3739,Z460,Z460⟩,Z1204,(R u71 Z1999 71),(R u124 Z2688 124)⟩,⟨⟨(R u6 Z651 6),Z4034,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u124 Z1416 124),Z2207,Z2813⟩,⟨⟨Z840,Z4125,Z840,Z840⟩,Z1533,Z2366,(R (R Z3210 u122 122) u128 128)⟩,⟨(R Z1027 u5 5),(R (R Z1745 u66 66) u100 100),(R u57 Z2505 57),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3593,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1077 6),(R Z1875 u5 5),(R Z2567 u58 58)⟩,⟨⟨Z528,Z3803,Z528,Z528⟩,(R u121 Z1261 121),(R u57 Z2078 57),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z704 7),Z4057,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1471,Z2276,Z2862⟩,⟨⟨Z889,Z4153,Z889,Z889⟩,(R Z1611 u64 64),Z2409,Z3341⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3642,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1120 7),(R u6 Z1923 6),Z2607⟩,⟨⟨Z579,Z3841,Z579,Z579⟩,(R Z1317 u122 122),Z2135,Z2776⟩,⟨⟨Z755,Z4091,Z755,Z755⟩,Z1492,(R Z2326 u125 125),(R Z2910 u128 128)⟩,⟨Z937,(R u1 Z1649 1),Z2437,Z3408⟩⟩,⟨⟨⟨Z433,Z3712,Z433,Z433⟩,Z1163,(R u7 Z1971 7),Z2648⟩,⟨⟨Z619,Z4019,Z619,Z619⟩,(R u27 Z1378 27),Z2170,Z2797⟩,⟨⟨(R u1 Z804 1),(R (R Z4109 u36 36) u100 100),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,Z2345,Z3158⟩,⟨Z998,Z1701,(R Z2484 u128 128),Z3469⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3760,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1214 u72 72),(R u71 Z2004 71),Z2712⟩,⟨⟨(R u70 Z664 70),Z4038,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u124 Z1420 124),(R Z2220 u123 123),Z2833⟩,⟨⟨Z852,Z4130,Z852,Z852⟩,(R u27 Z1539 27),Z2371,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨Z1037,Z1763,(R u121 Z2522 121),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1048,Z1786,(R u121 Z2531 121)⟩,⟨⟨Z481,Z3776,Z481,Z481⟩,(R u57 Z1225 57),(R (R Z2034 u8 8) u36 36),Z2729⟩,⟨⟨(R u70 Z674 70),Z4043,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1433,Z2227,Z2838⟩,⟨⟨Z863,Z4136,Z863,Z863⟩,(R u127 Z1564 127),Z2378,Z3319⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3613,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1093 70),Z1889,Z2579⟩,⟨⟨Z559,Z3825,Z559,Z559⟩,(R Z1292 u58 58),(R u121 Z2093 121),Z2758⟩,⟨⟨(R u71 Z720 71),(R (R Z4078 u36 36) u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1480 u125 125),(R Z2300 u61 61),(R Z2885 u64 64)⟩,⟨⟨(R Z897 u66 66),Z4163,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1619,(R u127 Z2416 127),Z3373⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3665,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1139 71),(R u70 Z1941 70),(R Z2619 u59 59)⟩,⟨⟨Z593,Z3873,Z593,Z593⟩,(R u27 Z1324 27),Z2145,Z2784⟩,⟨⟨Z771,Z4096,Z771,Z771⟩,Z1499,Z2331,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z951,(R u65 Z1670 65),(R Z2458 u64 64),Z3417⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3719,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1181,(R u7 Z1978 7),(R u124 Z2675 124)⟩,⟨⟨Z633,Z4024,Z633,Z633⟩,Z1387,(R Z2194 u59 59),Z2804⟩,⟨⟨(R u65 Z826 65),Z4116,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1523,Z2358,(R (R Z3183 u58 58) u61 61)⟩,⟨Z1004,Z1725,(R u57 Z2490 57),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,(R (R Z1797 u67 67) u100 100),Z2547⟩,⟨⟨Z504,Z3784,Z504,Z504⟩,(R u57 (R u27 Z1232 27) 57),(R (R Z2062 u72 72) u100 100),Z2739⟩,⟨⟨Z682,Z4050,Z682,Z682⟩,Z1457,Z2253,(R u127 Z2843 127)⟩,⟨⟨Z875,Z4142,Z875,Z875⟩,(R u127 Z1576 127),Z2383,Z3327⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3617,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),(R Z1900 u69 69),(R Z2588 u122 122)⟩,⟨⟨Z568,Z3829,Z568,Z568⟩,Z1297,(R u121 Z2102 121),Z2764⟩,⟨⟨(R u71 Z727 71),Z4082,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1484,Z2304,Z2891⟩,⟨Z905,(R Z1636 u128 128),Z2421,Z3380⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3689,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1148 71),(R u70 Z1949 70),Z2626⟩,⟨⟨(R Z602 u5 5),Z3877,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u27 Z1344 27) u59 59),Z2158,Z2788⟩,⟨⟨(R Z786 u72 72),(R (R Z4102 u36 36) u100 100),(R Z786 u72 72),(R Z786 u72 72)⟩,Z1509,Z2335,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z976,(R u65 Z1681 65),Z2462,Z3437⟩⟩,⟨⟨⟨Z454,Z3733,Z454,Z454⟩,Z1196,(R u71 Z1993 71),(R u124 Z2682 124)⟩,⟨⟨(R u6 Z647 6),Z4028,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1413,Z2198,Z2809⟩,⟨⟨(R u65 Z834 65),Z4121,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1529,Z2362,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z1019,(R (R Z1742 u66 66) u100 100),(R u57 Z2499 57),Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3579,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1071 6),Z1866,(R Z2563 u58 58)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3791,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u121 Z1251 121),(R u57 Z2072 57),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z697 7),Z4054,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1465,(R u124 Z2265 124),(R u127 Z2850 127)⟩,⟨⟨Z882,Z4148,Z882,Z882⟩,Z1590,Z2389,Z3335⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3632,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,(R u6 Z1912 6),(R Z2593 u122 122)⟩,⟨⟨Z575,Z3837,Z575,Z575⟩,Z1307,(R u121 Z2109 121),Z2768⟩,⟨⟨Z739,Z4086,Z739,Z739⟩,Z1488,Z2317,(R Z2906 u128 128)⟩,⟨(R Z921 u3 3),Z1640,(R u127 Z2427 127),Z3386⟩⟩,⟨⟨⟨Z425,Z3707,Z425,Z425⟩,(R u71 Z1155 71),Z1958,(R Z2645 u123 123)⟩,⟨⟨Z613,Z4015,Z613,Z613⟩,Z1375,(R Z2167 u122 122),Z2793⟩,⟨⟨Z792,(R (R Z4106 u36 36) u100 100),Z792,Z792⟩,Z1513,Z2341,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨Z990,Z1687,Z2474,Z3446⟩⟩,⟨⟨⟨Z463,Z3756,Z463,Z463⟩,(R Z1210 u72 72),(R u71 Z2000 71),(R u124 Z2691 124)⟩,⟨⟨(R u6 Z653 6),Z4035,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u124 Z1417 124),Z2214,Z2818⟩,⟨⟨Z845,Z4126,Z845,Z845⟩,Z1534,Z2367,(R u127 Z3257 127)⟩,⟨Z1032,Z1746,(R u57 Z2506 57),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3596,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1079,Z1880,Z2570⟩,⟨⟨Z529,Z3805,Z529,Z529⟩,(R Z1263 u91 91),(R u57 Z2080 57),Z2753⟩,⟨⟨(R u7 Z706 7),Z4058,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1476 u125 125),Z2287,Z2863⟩,⟨⟨(R Z892 u66 66),Z4154,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1612 u64 64),(R u127 Z2411 127),Z3351⟩⟩,⟨⟨⟨Z391,Z3649,Z391,Z391⟩,(R u7 Z1122 7),(R u6 Z1924 6),Z2610⟩,⟨⟨Z580,Z3854,Z580,Z580⟩,(R Z1318 u122 122),(R Z2138 u58 58),Z2780⟩,⟨⟨Z758,Z4092,Z758,Z758⟩,Z1493,(R Z2327 u125 125),(R Z2911 u128 128)⟩,⟨(R (R Z945 u67 67) u91 91),(R u1 Z1650 1),Z2440,Z3410⟩⟩,⟨⟨⟨Z434,Z3713,Z434,Z434⟩,Z1167,(R u7 Z1973 7),Z2651⟩,⟨⟨Z622,(R (R Z4020 u36 36) u100 100),Z622,Z622⟩,(R u27 Z1380 27),Z2185,Z2800⟩,⟨⟨(R u1 Z808 1),(R (R Z4111 u36 36) u100 100),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1518,Z2346,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z1000,Z1710,(R Z2485 u128 128),Z3472⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3762,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1215 u72 72),Z2011,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z667 70),Z4039,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u124 Z1421 124),(R Z2221 u123 123),(R u127 Z2834 127)⟩,⟨⟨Z854,Z4132,Z854,Z854⟩,(R u27 Z1540 27),Z2372,(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨Z1039,(R (R Z1768 u3 3) u36 36),(R u121 Z2523 121),Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3569,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1051 u69 69),Z1789,(R u121 Z2532 121)⟩,⟨⟨(R u27 Z484 27),Z3778,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 Z1226 57),Z2045,Z2730⟩,⟨⟨(R u70 Z676 70),Z4044,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),Z2230,Z2839⟩,⟨⟨(R Z866 u2 2),Z4138,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u127 Z1569 127),Z2379,Z3320⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3614,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1095 70),Z1890,Z2580⟩,⟨⟨Z563,Z3826,Z563,Z563⟩,(R Z1293 u58 58),(R u121 Z2096 121),Z2759⟩,⟨⟨(R u71 Z721 71),Z4079,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,(R Z2301 u61 61),Z2886⟩,⟨Z898,Z1624,(R u127 Z2418 127),Z3375⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3666,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),(R u70 Z1944 70),(R Z2620 u59 59)⟩,⟨⟨Z596,Z3874,Z596,Z596⟩,(R u27 Z1330 27),Z2150,Z2785⟩,⟨⟨Z777,Z4097,Z777,Z777⟩,Z1500,Z2332,(R u121 Z2942 121)⟩,⟨Z952,(R u65 Z1673 65),(R Z2459 u64 64),Z3420⟩⟩,⟨⟨⟨Z450,Z3721,Z450,Z450⟩,Z1190,Z1979,Z2677⟩,⟨⟨(R u6 Z638 6),Z4025,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,(R Z2195 u59 59),Z2805⟩,⟨⟨(R u65 Z828 65),Z4117,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1525,Z2359,(R (R Z3184 u58 58) u64 64)⟩,⟨Z1008,Z1727,(R u57 Z2493 57),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3575,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1060 6),(R Z1798 u67 67),Z2557⟩,⟨⟨Z507,Z3786,Z507,Z507⟩,(R u57 Z1234 57),Z2064,Z2742⟩,⟨⟨Z686,(R (R Z4051 u36 36) u100 100),Z686,Z686⟩,Z1459,(R u124 Z2255 124),(R u127 Z2846 127)⟩,⟨⟨Z876,Z4143,Z876,Z876⟩,(R Z1581 u91 91),Z2384,Z3328⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3618,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1102 70),(R Z1901 u69 69),(R Z2589 u122 122)⟩,⟨⟨Z569,Z3830,Z569,Z569⟩,Z1298,(R u121 Z2104 121),Z2765⟩,⟨⟨(R u71 Z729 71),Z4083,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1485,Z2306,Z2892⟩,⟨(R u27 Z907 27),(R Z1637 u128 128),(R u127 Z2422 127),Z3382⟩⟩,⟨⟨⟨Z417,Z3694,Z417,Z417⟩,(R u71 Z1150 71),(R u70 Z1950 70),(R Z2641 u123 123)⟩,⟨⟨Z609,Z3878,Z609,Z609⟩,(R (R u27 Z1345 27) u59 59),Z2161,Z2790⟩,⟨⟨(R Z787 u72 72),(R (R Z4103 u36 36) u100 100),(R Z787 u72 72),(R Z787 u72 72)⟩,Z1510,Z2337,(R u124 Z3098 124)⟩,⟨Z979,(R u65 Z1682 65),Z2466,Z3439⟩⟩,⟨⟨⟨Z457,Z3735,Z457,Z457⟩,Z1198,(R u71 Z1994 71),(R u124 Z2684 124)⟩,⟨⟨(R u6 Z648 6),Z4030,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u124 Z1414 124),Z2201,Z2810⟩,⟨⟨(R u65 Z835 65),Z4123,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1530,Z2363,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z1022,(R (R Z1743 u66 66) u100 100),(R u57 Z2502 57),Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3589,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1073 6),Z1869,(R Z2565 u58 58)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3792,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u121 Z1252 121),(R u57 Z2074 57),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z701 7),Z4055,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1466,(R u124 Z2268 124),Z2855⟩,⟨⟨Z884,Z4149,Z884,Z884⟩,(R Z1609 u64 64),Z2393,Z3337⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3635,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1113 7),(R u6 Z1918 6),Z2594⟩,⟨⟨Z577,Z3839,Z577,Z577⟩,Z1309,Z2112,Z2770⟩,⟨⟨Z749,Z4088,Z749,Z749⟩,Z1490,(R Z2323 u125 125),(R Z2907 u128 128)⟩,⟨Z928,(R u1 Z1644 1),Z2430,Z3388⟩⟩,⟨⟨⟨Z428,Z3708,Z428,Z428⟩,(R u71 Z1156 71),(R u7 Z1962 7),(R Z2646 u123 123)⟩,⟨⟨Z616,Z4016,Z616,Z616⟩,(R u27 Z1376 27),(R Z2168 u122 122),Z2794⟩,⟨⟨(R u1 Z798 1),(R (R Z4107 u36 36) u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1514,Z2342,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z992,Z1693,(R Z2482 u128 128),Z3456⟩⟩,⟨⟨⟨Z466,Z3758,Z466,Z466⟩,(R Z1212 u72 72),(R u71 Z2002 71),(R Z2696 u100 100)⟩,⟨⟨Z656,(R (R Z4036 u36 36) u100 100),Z656,Z656⟩,Z1418,(R Z2217 u123 123),Z2819⟩,⟨⟨Z847,Z4127,Z847,Z847⟩,(R u27 Z1535 27),Z2368,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨Z1034,Z1757,(R u121 Z2516 121),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3598,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),Z1881,Z2571⟩,⟨⟨Z531,Z3806,Z531,Z531⟩,Z1269,(R u57 Z2081 57),Z2754⟩,⟨⟨Z709,Z4059,Z709,Z709⟩,(R Z1477 u125 125),Z2291,(R Z2880 u64 64)⟩,⟨⟨(R Z894 u66 66),Z4156,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1613 u64 64),Z2412,Z3352⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3651,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1127 7),(R u70 Z1935 70),(R Z2615 u59 59)⟩,⟨⟨Z586,Z3861,Z586,Z586⟩,(R Z1319 u122 122),(R Z2140 u58 58),Z2781⟩,⟨⟨(R Z760 u8 8),Z4093,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1494,(R Z2328 u125 125),(R u57 Z2926 57)⟩,⟨(R (R Z948 u67 67) u91 91),(R u1 Z1653 1),Z2444,Z3412⟩⟩,⟨⟨⟨Z437,Z3715,Z437,Z437⟩,Z1172,(R u7 Z1974 7),Z2654⟩,⟨⟨Z625,Z4021,Z625,Z625⟩,(R u27 Z1381 27),Z2188,Z2801⟩,⟨⟨(R u1 Z811 1),Z4113,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1519,Z2348,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z1001,(R (R Z1715 u2 2) u36 36),(R Z2486 u128 128),Z3473⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3763,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1216,Z2019,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z668 70),Z4040,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1422 u91 91),(R Z2222 u123 123),Z2835⟩,⟨⟨Z856,Z4133,Z856,Z856⟩,(R u27 Z1546 27),Z2374,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨Z1041,(R (R Z1769 u3 3) u36 36),(R u121 Z2525 121),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3570,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1053 u69 69),(R (R Z1794 u67 67) u100 100),Z2537⟩,⟨⟨(R u27 Z490 27),Z3780,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z2059 u72 72) u100 100),Z2733⟩,⟨⟨(R u70 Z677 70),Z4046,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u61 61),Z2236,(R u127 Z2840 127)⟩,⟨⟨(R Z868 u2 2),Z4140,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u127 Z1570 127),Z2381,Z3321⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3615,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1097 70),Z1892,Z2583⟩,⟨⟨Z565,Z3827,Z565,Z565⟩,(R Z1295 u58 58),(R u121 Z2098 121),Z2760⟩,⟨⟨(R u71 Z723 71),Z4080,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,(R Z2302 u61 61),Z2888⟩,⟨Z902,Z1625,Z2419,Z3376⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3670,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1144 71),(R u70 Z1946 70),Z2621⟩,⟨⟨Z599,Z3875,Z599,Z599⟩,(R u27 Z1333 27),Z2154,Z2786⟩,⟨⟨Z778,Z4098,Z778,Z778⟩,Z1505,Z2333,(R u121 Z2943 121)⟩,⟨Z973,(R u65 Z1676 65),(R Z2460 u64 64),Z3432⟩⟩,⟨⟨⟨Z451,Z3722,Z451,Z451⟩,Z1191,(R u71 Z1988 71),(R u124 Z2678 124)⟩,⟨⟨(R u6 Z641 6),Z4026,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1392,(R Z2196 u59 59),Z2806⟩,⟨⟨(R u65 Z830 65),Z4118,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2360,Z3204⟩,⟨Z1013,Z1736,(R u57 Z2496 57),Z3508⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3577,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1063 6),Z1852,Z2560⟩,⟨⟨Z513,Z3787,Z513,Z513⟩,(R u57 Z1235 57),(R u57 Z2067 57),Z2745⟩,⟨⟨(R u7 Z688 7),Z4052,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1460,(R u124 Z2259 124),(R u127 Z2847 127)⟩,⟨⟨Z878,Z4145,Z878,Z878⟩,Z1587,Z2386,Z3331⟩⟩,⟨⟨⟨Z368,Z3619,Z368,Z368⟩,(R u70 Z1103 70),(R Z1904 u69 69),(R Z2591 u122 122)⟩,⟨⟨Z571,Z3833,Z571,Z571⟩,Z1300,(R u121 Z2106 121),Z2766⟩,⟨⟨(R u71 Z730 71),Z4084,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,Z2309,Z2897⟩,⟨(R u27 Z913 27),(R Z1638 u128 128),(R u127 Z2424 127),Z3384⟩⟩,⟨⟨⟨Z421,Z3696,Z421,Z421⟩,(R u71 Z1152 71),(R u70 Z1951 70),(R Z2642 u123 123)⟩,⟨⟨Z610,Z3879,Z610,Z610⟩,(R (R u27 Z1346 27) u59 59),(R Z2164 u122 122),Z2791⟩,⟨⟨(R Z789 u72 72),(R (R Z4104 u36 36) u100 100),(R Z789 u72 72),(R Z789 u72 72)⟩,Z1511,Z2339,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨Z982,(R u65 Z1684 65),Z2468,Z3441⟩⟩,⟨⟨⟨Z459,Z3737,Z459,Z459⟩,Z1200,(R u71 Z1997 71),Z2686⟩,⟨⟨(R u6 Z650 6),Z4032,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,Z2205,Z2812⟩,⟨⟨(R u65 Z837 65),Z4124,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1531,Z2365,(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z1025 u5 5),(R Z1744 u66 66),(R u57 Z2503 57),Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3591,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1074 6),(R Z1874 u5 5),(R Z2566 u58 58)⟩,⟨⟨Z527,Z3801,Z527,Z527⟩,(R u121 Z1260 121),(R u57 Z2076 57),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z703 7),Z4056,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,(R Z2271 u100 100),Z2859⟩,⟨⟨Z886,Z4151,Z886,Z886⟩,(R Z1610 u64 64),Z2395,Z3339⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3641,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1116 7),(R u6 Z1920 6),Z2606⟩,⟨⟨Z578,Z3840,Z578,Z578⟩,Z1312,Z2117,Z2771⟩,⟨⟨Z751,(R (R Z4090 u36 36) u100 100),Z751,Z751⟩,Z1491,(R Z2325 u125 125),(R Z2909 u128 128)⟩,⟨Z931,(R u1 Z1647 1),Z2435,Z3390⟩⟩,⟨⟨⟨Z431,Z3710,Z431,Z431⟩,Z1158,(R u7 Z1965 7),Z2647⟩,⟨⟨Z618,Z4018,Z618,Z618⟩,(R u27 Z1377 27),(R Z2169 u122 122),Z2796⟩,⟨⟨(R u1 Z800 1),(R (R Z4108 u36 36) u100 100),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1516,Z2343,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨Z996,Z1698,Z2483,Z3463⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3759,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1213 u72 72),(R u71 Z2003 71),Z2700⟩,⟨⟨(R u70 Z661 70),Z4037,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u124 Z1419 124),(R Z2219 u123 123),(R Z2830 u63 63)⟩,⟨⟨Z849,Z4128,Z849,Z849⟩,Z1537,Z2369,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨Z1035,Z1760,(R u121 Z2519 121),Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3609,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1089 70),Z1884,Z2573⟩,⟨⟨Z550,Z3817,Z550,Z550⟩,Z1275,(R u57 Z2083 57),Z2755⟩,⟨⟨(R u71 Z714 71),Z4061,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),(R Z2297 u61 61),(R Z2881 u64 64)⟩,⟨⟨(R Z895 u66 66),Z4158,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1614,(R u127 Z2414 127),Z3353⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3661,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1129 7),(R u70 Z1938 70),(R Z2616 u59 59)⟩,⟨⟨Z587,Z3866,Z587,Z587⟩,(R Z1320 u122 122),(R Z2141 u58 58),Z2782⟩,⟨⟨(R Z761 u8 8),Z4094,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1496,Z2329,(R u57 Z2927 57)⟩,⟨(R (R Z949 u67 67) u91 91),(R u1 Z1656 1),Z2453,Z3413⟩⟩,⟨⟨⟨Z440,Z3716,Z440,Z440⟩,Z1174,(R u7 Z1976 7),Z2660⟩,⟨⟨(R Z627 u69 69),Z4022,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1383 27),(R Z2191 u59 59),Z2802⟩,⟨⟨(R u65 Z821 65),Z4114,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1520,Z2356,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z1002,(R (R Z1716 u2 2) u36 36),(R Z2487 u128 128),Z3488⟩⟩,⟨⟨⟨Z474,Z3764,Z474,Z474⟩,(R u57 (R u27 Z1220 27) 57),Z2025,Z2723⟩,⟨⟨(R u70 Z670 70),Z4041,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,Z2223,Z2836⟩,⟨⟨Z858,Z4134,Z858,Z858⟩,(R Z1558 u63 63),Z2376,Z3317⟩,⟨Z1043,Z1783,(R u121 Z2528 121),Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825355 ok1825355)
