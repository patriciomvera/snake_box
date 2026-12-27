import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 548899) (lf 136902151184553) (lf 68725987057749) (lf 17249067257)) (node (lf 7969822190145161560200) (lf 140200551866527) (lf 8634112179769926238370) (lf 3539285)) (node (lf 29140078370853) (lf 12101532530700077006856) (lf 68726792429645) (lf 116560312827956)) (node (lf 15906250925) (lf 14430134467) (lf 135255098540210) (lf 136353804124246))) (node (node (lf 1679533) (lf 105015911211163) (lf 139103053717709) (lf 3350935)) (node (lf 12684861595) (lf 9445602264933595545760) (lf 1612349146718330918) (lf 3506535)) (node (lf 1026919682631073957) (lf 129207314800843) (lf 16980484269) (lf 1884262)) (node (lf 16040583343) (lf 990909030104334484) (lf 136905775456441) (lf 136354743648356))) (node (node (lf 1220629) (lf 95509714816837451367415836) (lf 122610245099727) (lf 3162383)) (node (lf 14966579355) (lf 55531042054213) (lf 66527500754985) (lf 3416479)) (node (lf 128104447402121) (lf 15906513101) (lf 140203773485287) (lf 139650460008506)) (node (lf 837768498751226002) (lf 119311441764505) (lf 2072701) (lf 837768498751226002))) (node (node (lf 954848893111279762) (lf 7084401006900703232156) (lf 141302345490649) (lf 3440961)) (node (lf 1008894837821505688) (lf 1026937276964864197) (lf 16712016041) (lf 1376296)) (node (lf 129204361715875) (lf 16040845519) (lf 17248919729) (lf 128656283091016)) (node (lf 35737953542185) (lf 9150593986187708924056) (lf 1720444884026638398) (lf 35737953542185)))) (node (node (node (lf 1597603) (lf 1116998273120764056) (lf 105181121531399715726917660) (lf 17249067201)) (node (lf 120407194820755) (lf 1144019871287591070) (lf 1603338648727093284) (lf 3342685)) (node (lf 95119098552483) (lf 128107668906183) (lf 15906726117) (lf 128654940913716)) (node (lf 8707709976289488486564) (lf 51132995510293) (lf 17114783975) (lf 126458467762266))) (node (node (lf 1695903) (lf 855787295844155546) (lf 1826911) (lf 3514795)) (node (lf 14832378013) (lf 13356277955) (lf 128108608413863) (lf 3285391)) (node (lf 96218610196643) (lf 1679437) (lf 69826438324327) (lf 2080894)) (node (lf 11879702701) (lf 188022797295638) (lf 1153058410315186360) (lf 136354877866086))) (node (node (lf 46732801187861) (lf 139101174472891) (lf 140202699612319) (lf 3195157)) (node (lf 53330676293663) (lf 125907571876035) (lf 15638257893) (lf 1245208)) (node (lf 128105521160329) (lf 8707854109071898132676) (lf 140203773452495) (lf 125357211287616)) (node (lf 1387139475112755220) (lf 123709622493385) (lf 1711436585126035516) (lf 1387139475112755220))) (node (node (lf 118207768879251) (lf 9298010295745849426076) (lf 9445746397716005126304) (lf 3227975)) (node (lf 1335331) (lf 56630687883331) (lf 130307900137643) (lf 116559507521576)) (node (lf 1053937981860438178) (lf 1513254010252525640) (lf 1153052362330144976) (lf 117661971955796)) (node (lf 66524279119913) (lf 121510733439179) (lf 140204310388959) (lf 66524279119913)))) (node (node (node (lf 145140366901257) (lf 105016045559987) (lf 123709890977949) (lf 17249050817)) (node (lf 1286173) (lf 11806208975238779568160) (lf 130307766132933) (lf 3490145)) (node (lf 125906229436579) (lf 128107668906181) (lf 139104127639781) (lf 1523770)) (node (lf 11879702699) (lf 119311307530437) (lf 2039929) (lf 125359358771296))) (node (node (lf 1543675923) (lf 35738222026805) (lf 69825498701903) (lf 3211529)) (node (lf 8117414157133615939732) (lf 15235342531) (lf 9076843046387410583718) (lf 3408249)) (node (lf 126455515512999) (lf 7315497029) (lf 16040943847) (lf 117660227125306)) (node (lf 12953460909) (lf 9076798002144061571270) (lf 1024091) (lf 138554169589866))) (node (node (lf 99516339626131) (lf 139100906021037) (lf 9371954918370892693662) (lf 3375413)) (node (lf 88521357631641) (lf 117111747322053) (lf 15638257865) (lf 117657945423896)) (node (lf 8560118009301034123400) (lf 14027448519) (lf 16040960209) (lf 138551351017536)) (node (lf 103916265447573) (lf 136904298930377) (lf 140754468831452) (lf 103916265447573))) (node (node (lf 117658348609682) (lf 69823350956079) (lf 15772459235) (lf 3490121)) (node (lf 11476983971) (lf 127007486173379) (lf 1071986469458690218) (lf 126455112319016)) (node (lf 7315234853) (lf 14027432137) (lf 1153052362061512880) (lf 128657088397396)) (node (lf 66524816023577) (lf 999920078253867210) (lf 1153061708850118878) (lf 66524816023577)))) (node (node (node (lf 13423149193) (lf 103916399648923) (lf 139103053766861) (lf 3187075)) (node (lf 6241361941) (lf 141300197744825) (lf 1044961022799544484) (lf 3457381)) (node (lf 810742502202319010) (lf 120410416455883) (lf 16980484325) (lf 1753174)) (node (lf 12819226795) (lf 990910679573217476) (lf 206716307046456) (lf 138553498501216))) (node (node (lf 12013723795) (lf 35738221977645) (lf 140202833862875) (lf 3244301)) (node (lf 12819112095) (lf 1613893) (lf 66527500755045) (lf 3539321)) (node (lf 89464347826477860678582308) (lf 14832738507) (lf 17114718439) (lf 126456320278586)) (node (lf 12148170915) (lf 9076798002144061472918) (lf 1040443) (lf 139654889193596))) (node (node (lf 117108525703317) (lf 139101174472877) (lf 1585320401457348640) (lf 3522869)) (node (lf 123705863938201) (lf 954875284611965122) (lf 15638241481) (lf 128653061865496)) (node (lf 102815948431523) (lf 14966972619) (lf 16040927409) (lf 119860189937736)) (node (lf 828761849185206420) (lf 8265118743802991411352) (lf 1153060608667254972) (lf 828761849185206420))) (node (node (lf 7969714099905612644488) (lf 140200686117051) (lf 15504007363) (lf 3375445)) (node (lf 1351717) (lf 1035945575865442498) (lf 1941613) (lf 139649252048936)) (node (lf 12684992683) (lf 14430150867) (lf 2023603) (lf 123159664394326)) (node (lf 136902151184565) (lf 999919527894007962) (lf 1148553160883421374) (lf 136902151184565))))) (node (node (node (node (lf 141841429446674) (lf 136901614182553) (lf 53332555767837) (lf 141304358969569)) (node (lf 120407194837147) (lf 864796144299262110) (lf 59930162274341) (lf 3359063)) (node (lf 55528357437477) (lf 128106595147973) (lf 68726792429613) (lf 123157382692916)) (node (lf 12684992677) (lf 14430134419) (lf 17114800375) (lf 138552827412566))) (node (node (lf 13691617436) (lf 102816351084699) (lf 139103053717661) (lf 3416479)) (node (lf 14832345243) (lf 9445602264933595480224) (lf 1612345848116068390) (lf 3178861)) (node (lf 1368103) (lf 129207314768067) (lf 139104127590605) (lf 1917034)) (node (lf 8781505959783715651750) (lf 990910679573102740) (lf 141303956185305) (lf 138553766936676))) (node (node (lf 46731190509587) (lf 106115557187765) (lf 140202699612375) (lf 3211535)) (node (lf 12819095703) (lf 55531042086981) (lf 66527500738633) (lf 3359103)) (node (lf 128104984289445) (lf 14832738501) (lf 131407411994799) (lf 109964048269376)) (node (lf 1482805) (lf 136904298930391) (lf 8389501021) (lf 1482805))) (node (node (lf 954862087519248530) (lf 9298023808194401697964) (lf 123710025179297) (lf 3522881)) (node (lf 1008911880453079196) (lf 1630279) (lf 15638012073) (lf 102265856147496)) (node (lf 129205167055019) (lf 8781650092566125297862) (lf 17248886993) (lf 136352864600136)) (node (lf 35737953542169) (lf 1794139) (lf 141304358953183) (lf 35737953542169)))) (node (node (node (lf 13020446866) (lf 1116994424494424216) (lf 123709890978005) (lf 17249050873)) (node (lf 120409073901723) (lf 1144019321196232862) (lf 1603340847750348836) (lf 3318163)) (node (lf 99517145063587) (lf 119311039013061) (lf 16980484331) (lf 136351522422836)) (node (lf 1433647) (lf 186923151433796) (lf 17114783959) (lf 128657491050586))) (node (node (lf 1695919) (lf 846779546229620890) (lf 53332690034775) (lf 3547567)) (node (lf 12684861589) (lf 13624713411) (lf 9076870068535266394310) (lf 3482023)) (node (lf 127005338443943) (lf 5436448837) (lf 61030076833839) (lf 105565599039546)) (node (lf 11879702697) (lf 188022327394326) (lf 1153058410315055288) (lf 138553901154406))) (node (node (lf 10182836931263069331474) (lf 103916399665325) (lf 140202699579599) (lf 3490073)) (node (lf 53330676293661) (lf 117111747289283) (lf 128108608659657) (lf 102264782405656)) (node (lf 6789194545579406164104) (lf 5436465223) (lf 140203773452463) (lf 126456722931776)) (node (lf 103916265447603) (lf 136904298930389) (lf 141304224653533) (lf 103916265447603))) (node (node (lf 118208171532435) (lf 9298023808193998979228) (lf 9445746397715736690848) (lf 3375433)) (node (lf 11476967587) (lf 56630687948871) (lf 131407411765419) (lf 119858042454056)) (node (lf 1053944579064430763) (lf 1513262256791076940) (lf 1153052362330144944) (lf 123159530176596)) (node (lf 66524279119897) (lf 121510733373595) (lf 140204310388927) (lf 66524279119897)))) (node (node (node (lf 110512261243017) (lf 105016045559979) (lf 121510733455565) (lf 17248821441)) (node (lf 2214830101) (lf 11806208974138999439392) (lf 128108474179749) (lf 3514795)) (node (lf 99517413531813) (lf 128106595131529) (lf 130307900350669) (lf 1572928)) (node (lf 11879702695) (lf 121510599237829) (lf 25233924200) (lf 126458870415456))) (node (node (lf 10134659219) (lf 68723839311931) (lf 69825498701855) (lf 3227913)) (node (lf 2214846487) (lf 14161633475) (lf 9076870068535266164902) (lf 3424633)) (node (lf 126455515504802) (lf 7315628109) (lf 17114718443) (lf 119859250413626)) (node (lf 12953460905) (lf 8191327264458147414166) (lf 1024059) (lf 139653681234026))) (node (node (lf 117108525670547) (lf 139100906021021) (lf 1843297) (lf 3391797)) (node (lf 106113677910169) (lf 125907840344261) (lf 15638257833) (lf 123155503644696)) (node (lf 8560118009301034107016) (lf 14966989007) (lf 16040960177) (lf 139650862661696)) (node (lf 103915996881045) (lf 123709622395033) (lf 140754468831420) (lf 103915996881045))) (node (node (lf 18143619768341) (lf 69823350956063) (lf 15369789635) (lf 3178833)) (node (lf 12013854883) (lf 963883583378350274) (lf 1071986469458493610) (lf 128654135607336)) (node (lf 7315365933) (lf 15101206733) (lf 1153051262549885104) (lf 136353669906516)) (node (lf 66524279021593) (lf 999920078253867162) (lf 1153061708850118846) (lf 66524279021593)))) (node (node (node (lf 147339658756124) (lf 103916399583387) (lf 139103053766813) (lf 3195139)) (node (lf 6241624093) (lf 141300197744817) (lf 1062975421309026468) (lf 3506533)) (node (lf 1026915284316102818) (lf 120410282221763) (lf 15906676941) (lf 1785946)) (node (lf 16040452267) (lf 8117540287063797563540) (lf 206716307046456) (lf 139653010145376))) (node (node (lf 12013756563) (lf 35738221977629) (lf 123710025195679) (lf 3260685)) (node (lf 14966595743) (lf 55531042021443) (lf 57731273498697) (lf 3187075)) (node (lf 89464347826477860678565896) (lf 15906480331) (lf 16040911023) (lf 128655343566906)) (node (lf 12148170899) (lf 9076798001593970114710) (lf 876635) (lf 12148170899))) (node (node (lf 117110136316053) (lf 139101174472861) (lf 12986944728738600452128) (lf 3277117)) (node (lf 123708011454621) (lf 1026932878649893058) (lf 15638241449) (lf 138548666662936)) (node (lf 129204227498147) (lf 16040714443) (lf 17248919785) (lf 123158724870216)) (node (lf 846776247694688404) (lf 9150593986187843240088) (lf 8523735135) (lf 846776247694688404))) (node (node (lf 7969822190145161576596) (lf 140200686117039) (lf 15504007331) (lf 3391829)) (node (lf 29139809902627) (lf 1646665) (lf 68726792478821) (lf 1474612)) (node (lf 15906218155) (lf 14698586323) (lf 1859795) (lf 125358687682646)) (node (lf 101716973658265) (lf 1810525) (lf 141304359002361) (lf 101716973658265))))) (node (node (node (node (lf 1335443) (lf 864792845361676440) (lf 68725987057741) (lf 141304358969537)) (node (lf 120407060603027) (lf 1144019871287689390) (lf 1603340847951945796) (lf 3408215)) (node (lf 55528894308389) (lf 119311039013063) (lf 13429720636300764741676) (lf 125356405981236)) (node (lf 15906218149) (lf 14698569923) (lf 16712130791) (lf 139652339056726))) (node (node (lf 148439304618014) (lf 855787295844221098) (lf 8265136760400524181660) (lf 3449251)) (node (lf 10805813397) (lf 9445602264933327044768) (lf 135805726957799) (lf 3309933)) (node (lf 56627600613411) (lf 981897982156300482) (lf 139104127590573) (lf 2031736)) (node (lf 97318524526761) (lf 1761367) (lf 136904835801273) (lf 139653278580836))) (node (node (lf 46732801122323) (lf 106115557187757) (lf 122610245099679) (lf 3244303)) (node (lf 14966579351) (lf 112713432342723) (lf 66527500738601) (lf 3383707)) (node (lf 128105521160357) (lf 15906480325) (lf 140203773485263) (lf 116561118134336)) (node (lf 1387141674337476644) (lf 136903762043081) (lf 8389500989) (lf 1387141674337476644))) (node (node (lf 1237015) (lf 9298023808194401697948) (lf 9445746397716005191888) (lf 3547567)) (node (lf 1008911880453079192) (lf 47833655337027) (lf 9150634525732254580904) (lf 105564391079976)) (node (lf 129205167022243) (lf 1712209) (lf 17248886961) (lf 138551887888456)) (node (lf 66524816023605) (lf 122610379350219) (lf 141304358953151) (lf 66524816023605)))) (node (node (node (lf 40134926082057) (lf 1116998273120665752) (lf 123709890977997) (lf 141304224751841)) (node (lf 120409073868947) (lf 35738356162593) (lf 128108474425541) (lf 3408225)) (node (lf 125905424130211) (lf 128107132035269) (lf 15906726093) (lf 138550545711156)) (node (lf 7449485359) (lf 186923151433748) (lf 16577781975) (lf 136354072559706))) (node (node (lf 13825851550) (lf 855786745484361882) (lf 69825498701911) (lf 3383707)) (node (lf 14832345237) (lf 15235326147) (lf 9076870068535266394278) (lf 3252619)) (node (lf 127005338427555) (lf 6241787981) (lf 69826438291535) (lf 109963645616186)) (node (lf 12953460911) (lf 122610110881991) (lf 1040509) (lf 139653412798566))) (node (node (lf 99516071190675) (lf 103916399665309) (lf 140202699579551) (lf 3211553)) (node (lf 53330676293657) (lf 125907840311491) (lf 128108608659625) (lf 109961363914776)) (node (lf 8560118009301034123428) (lf 7449862223) (lf 16040960233) (lf 128655746220096)) (node (lf 101716973740197) (lf 136903762026697) (lf 141304224522429) (lf 101716973740197))) (node (node (lf 86871620378770) (lf 1564735) (lf 9445746396616225063072) (lf 3408201)) (node (lf 12013838499) (lf 12027664488512367419458) (lf 129207851638955) (lf 123156577386536)) (node (lf 1417261) (lf 14027448521) (lf 1071986469257216176) (lf 125358553464916)) (node (lf 35737953443865) (lf 122610245066907) (lf 140204310257855) (lf 35737953443865)))) (node (node (node (lf 11275534473) (lf 105016045559963) (lf 139103053766869) (lf 9482770506747171569856)) (node (lf 6241394717) (lf 141300197744829) (lf 1062977070778040516) (lf 3375461)) (node (lf 125906229469349) (lf 128107668971721) (lf 139104127639757) (lf 1638472)) (node (lf 12819243183) (lf 119311307415701) (lf 206716307046456) (lf 128657893703776))) (node (node (lf 10403094675) (lf 33539064504365) (lf 123710025195735) (lf 3178765)) (node (lf 4228128799) (lf 15235375299) (lf 9076870067985174806694) (lf 3473785)) (node (lf 1384489) (lf 14027432139) (lf 16040943823) (lf 123157785346106)) (node (lf 864788446912544936) (lf 9076798002144061571222) (lf 1040491) (lf 138555109113976))) (node (node (lf 117110136283283) (lf 106115557138605) (lf 53332555735073) (lf 3473717)) (node (lf 123708011454623) (lf 125908377215173) (lf 128108608430249) (lf 125354526933016)) (node (lf 102816082665643) (lf 16040730831) (lf 17248936169) (lf 116561655005256)) (node (lf 846777897163571364) (lf 136903761928345) (lf 140754468700348) (lf 846777897163571364))) (node (node (lf 10330428900450345582600) (lf 106115691405487) (lf 15369789603) (lf 3211601)) (node (lf 15235080355) (lf 1035941177416278210) (lf 1062978719843958954) (lf 136350717116456)) (node (lf 11879686315) (lf 15101206729) (lf 2023651) (lf 138552693194836)) (node (lf 106115288703145) (lf 999920078253801626) (lf 1153061708849987774) (lf 106115288703145)))) (node (node (node (lf 1417373) (lf 105015911276715) (lf 139103322218701) (lf 3219847)) (node (lf 10805813403) (lf 141300197744801) (lf 1062977070777794724) (lf 3359079)) (node (lf 1026919682362613922) (lf 129207314784459) (lf 15906676909) (lf 1835104)) (node (lf 12819226791) (lf 990910679573217428) (lf 141303956300009) (lf 126459138850916))) (node (node (lf 14161240211) (lf 68723839311925) (lf 140202833862871) (lf 3293453)) (node (lf 10671579287) (lf 46734412161093) (lf 57731273498665) (lf 3219847)) (node (lf 128104447402149) (lf 14027432133) (lf 17114718415) (lf 136351925076026)) (node (lf 12550824099) (lf 119311441764553) (lf 876603) (lf 12550824099))) (node (node (lf 117110136348821) (lf 139100905971885) (lf 1585320401457250336) (lf 3350935)) (node (lf 123708011454617) (lf 1026937276696404162) (lf 128108474212521) (lf 139648178307096)) (node (lf 129205167038635) (lf 14966972615) (lf 15906709713) (lf 125357748158536)) (node (lf 846777897163456660) (lf 9150562459341049888920) (lf 8523735103) (lf 846777897163456660))) (node (node (lf 7969822186296669536392) (lf 140200686117023) (lf 15772442819) (lf 3473749)) (node (lf 55528088969251) (lf 12101532530700077023300) (lf 59930565189709) (lf 102266661453876)) (node (lf 11879686309) (lf 14295916691) (lf 1859763) (lf 126458199326806)) (node (lf 136901614280873) (lf 53332555817045) (lf 17249067261) (lf 136901614280873))))) (node (node (node (node (lf 1597587) (lf 1116998273120764072) (lf 68725718556701) (lf 17249067233)) (node (lf 120409073885339) (lf 1144019871287689374) (lf 1603340847951945764) (lf 3473751)) (node (lf 55528894341157) (lf 128107132035271) (lf 13429788191944845393964) (lf 126455917625396)) (node (lf 15906349229) (lf 14698569875) (lf 16712130775) (lf 125358956118106))) (node (node (lf 1433759) (lf 855787295844221082) (lf 9298167940976408625308) (lf 3482023)) (node (lf 12684894365) (lf 9445602263833815416992) (lf 135805324288167) (lf 3342701)) (node (lf 56628003282983) (lf 1053955576194228418) (lf 1957999) (lf 2064508)) (node (lf 106114751783085) (lf 188022797295686) (lf 1153058410315186392) (lf 128658296356966))) (node (node (lf 46732801155093) (lf 106115557187741) (lf 140202699612367) (lf 3326223)) (node (lf 14966841503) (lf 117111478853827) (lf 57731139051561) (lf 92369177608216)) (node (lf 128104447385737) (lf 15906611405) (lf 140203773485231) (lf 123158187999296)) (node (lf 1387141674337476628) (lf 136903762043033) (lf 68726792364093) (lf 1387141674337476628))) (node (node (lf 87421443301523) (lf 9298023808194401632412) (lf 9445746397716005191840) (lf 3162439)) (node (lf 1008911880453062808) (lf 56630687899719) (lf 1925227) (lf 109962437656616)) (node (lf 837765199746654370) (lf 53331750395977) (lf 15638077617) (lf 139651399532616)) (node (lf 31339638497305) (lf 122610379350171) (lf 141304358756543) (lf 31339638497305)))) (node (node (node (lf 145138219417609) (lf 1531963) (lf 139103322218715) (lf 17249050849)) (node (lf 837756402579759250) (lf 11806208975238779568176) (lf 130307497681093) (lf 3440993)) (node (lf 99517413499043) (lf 114912455598217) (lf 15906726061) (lf 139650057355316)) (node (lf 7449468967) (lf 186922681532436) (lf 1144050661371723990) (lf 139652607492186))) (node (node (lf 1204243) (lf 1548349) (lf 53332690001951) (lf 3178761)) (node (lf 14832607389) (lf 13624729795) (lf 8781695141208057757862) (lf 3375481)) (node (lf 95668787273890) (lf 6241755205) (lf 69826438291503) (lf 116560715481146)) (node (lf 11879686313) (lf 135804653084887) (lf 1024107) (lf 136355146301546))) (node (node (lf 117108257235091) (lf 139100906021045) (lf 8265145767599913156766) (lf 3457321)) (node (lf 10625612834976808796184) (lf 125908377182403) (lf 16712016103) (lf 116558433779736)) (node (lf 8560081976655523119240) (lf 14027448523) (lf 17248936173) (lf 136352327729216)) (node (lf 103915996995749) (lf 119311307448473) (lf 139104127525053) (lf 103915996995749))) (node (node (lf 117658348617879) (lf 69823350956091) (lf 15504023779) (lf 3457353)) (node (lf 15235063971) (lf 127007083520195) (lf 1071986469458690250) (lf 125355600674856)) (node (lf 7315267629) (lf 15101206735) (lf 1153052362329948336) (lf 126458065109076)) (node (lf 66524816023593) (lf 122610245001371) (lf 140203773386943) (lf 66524816023593)))) (node (node (node (lf 13423018121) (lf 103916399648939) (lf 121510733455517) (lf 3162371)) (node (lf 4093878293) (lf 106115691389105) (lf 1062977070778040484) (lf 3391845)) (node (lf 125906229502117) (lf 7969930299079227113608) (lf 139104127639725) (lf 1736788)) (node (lf 11745452199) (lf 121510330671253) (lf 25233924152) (lf 136354475212896))) (node (node (lf 10403111059) (lf 68723570860085) (lf 123710025195727) (lf 3195149)) (node (lf 10805829787) (lf 8338874188302428700867) (lf 1908841) (lf 3506553)) (node (lf 22542605918217) (lf 13758980293) (lf 16040943791) (lf 125356808634426)) (node (lf 12550840499) (lf 9076770979996205891734) (lf 1040475) (lf 139654620758136))) (node (node (lf 99516339658901) (lf 106115557138589) (lf 1585320401457348688) (lf 3506485)) (node (lf 106113677893785) (lf 125908377247941) (lf 16712016101) (lf 126454038577176)) (node (lf 129204361732267) (lf 13893198023) (lf 16040927441) (lf 117661166649416)) (node (lf 846777897163571348) (lf 9150593986187843240136) (lf 139104060407996) (lf 846777897163571348))) (node (node (lf 6789122479188201341064) (lf 106115691405471) (lf 15772475619) (lf 3342673)) (node (lf 8338730055520019054755) (lf 1035945575462789314) (lf 1071985919098699946) (lf 138549740404776)) (node (lf 11611234469) (lf 1008921229322191048) (lf 2023635) (lf 139652204838996)) (node (lf 106115288703129) (lf 990912328639266970) (lf 1153061708313116862) (lf 106115288703129)))) (node (node (node (lf 1679517) (lf 105015911276699) (lf 139103322218653) (lf 3227907)) (node (lf 10537361557) (lf 9445602264933595545776) (lf 1612349146718330950) (lf 3457383)) (node (lf 1026919682631049378) (lf 120410416439491) (lf 16980484301) (lf 1867876)) (node (lf 16040452263) (lf 972894631594852500) (lf 136905775456473) (lf 128658162139236))) (node (node (lf 7748434236364146507923) (lf 68723839311917) (lf 140202833862863) (lf 3326221)) (node (lf 12819095707) (lf 55530505183301) (lf 66527500755017) (lf 3391869)) (node (lf 128105521160359) (lf 14832771277) (lf 17114718383) (lf 138550948364346)) (node (lf 12550824083) (lf 136903762043093) (lf 745531) (lf 12550824083))) (node (node (lf 810733705035423890) (lf 139100905971869) (lf 1585320401323032608) (lf 3408193)) (node (lf 864779649745649816) (lf 1026937276964839618) (lf 16712016073) (lf 98967321215016)) (node (lf 102816082649251) (lf 16040714439) (lf 15906709681) (lf 126457259802696)) (node (lf 1515577) (lf 9150593986187843141784) (lf 69826438225983) (lf 1515577))) (node (node (lf 7969822190145161576584) (lf 140200551866543) (lf 15772442787) (lf 3490133)) (node (lf 55528894275619) (lf 12101532526851584983048) (lf 59930565189677) (lf 105565196386356)) (node (lf 12685025453) (lf 14698602707) (lf 1728691) (lf 128657222615126)) (node (lf 106115288604825) (lf 53332555767885) (lf 141304359002305) (lf 106115288604825))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169c27c822f077a12ec16084850d321aac32a81c7008e1b221dec7d30a3e08bc29f853d0a66221c36686a1008e02840e3842b0cb21d6433283fd0d020e321c8c5390a7a14fc36283910e2e1f4c47583bd0a9a1e342d383bf0e311e06082883711890ef63c68781005a0de41ce83a1077a113443185f501860eea3c6c5830b161e023c5c85907750e4629988c107221dc43e986a104a61cce2de872e88571fd4159c3f307ea0acc19343918a6614f41c887d311d6147c1bd83a111de1a841d1c0a107ed0e4629385390a661f4c475839107461c843c683cb079a1a84129842b0f1616f4399442b91e20b9c25d8687085616ec3ca43918a4e14e429987d311d6147c2a684f90d8a0ae4350825307221a54476839d0aee169c3c6c7af0b761e32320c6bb0c8123b647688f1079a16ec3d748f18b761d821c8c1c30f52160c2d383cd07220b6c0038009055a070241bc83703891a5617384bb0d2923be155832691db1e341e687588d2b127c34a848491d702ac35048c18a661e7c3e986a104a616f439b46c58bfa18043da46838d061b14460483f871620fc24448e98bf6160c2f848e78b0618042d348e58a8217c2471c4ed07f12386276822c91bf00ec04748dd8bfa1a4e29c869291b70b9c343c3a7093e1a7c343485985ea001c00482b1038307042c045858b0a2162337c6b5001a1aac33782fe91b3164c46bc86d071523562c583b091a70de41d848d18cfe20f641e81c6919f162c2f846458c8a00921d5c2e707551a4e2c485f08c4b033422c86250b351a463498690919b17a427748cb84da17ca45cc2e31171232602a81da918f081c02d820c890312042c048c5820a121a461c105091123063578592917f13e424248bd820a071441b882c917711dc27746b383e2165a240c005000e120233cc2e705820e9c33c838a8c4b189435948b98a4e127a45bc3fb08ad21c62618871105922d611785d6916720142434833881e1752331c58b106518ae3158662916312e42c948af85ce128a456c52909410afe15f84849157183c2e844fd89fa0b0c24248a98c16174230dc6bd0c3518de31b8024914f011c1c748a58462071231ac6350035228e0f585969143011c1c6461989860b0424246178c32185a44fc2e7074d227635b86290719226e02381c691330b0444bc485107e0e2a132c2ab066e0b7a131c265003a098a44ac37b07e51afe308889304b6147c35f48938baa174c21186a0908700e4036425b84b6210a448c341067a1252447c53b111b04b4256488b90260c92444c34305b1221e443875b07861d5a443c3c507a21de2442c34305bd220e29d857090fb21e4291852510f92206237849890ff21e4290851f10fb1fa4011887b84b6175243cc5d10ba609643f4407583ce003403a487790ee1d7c26386f090ef12ec25e86e68fd3106c3f4487589a212b2439c1e50b2d21c6402859290df1aac337486d90721ac2435c183004519c6338849e8c5b18b434183a690d314cc40e469d8d8a1a0a34ac69d0d29219e290825d0ba51b0612f825d0d812196173849e909307d442446c18a3e008a323c1b704860752310c0250c42191a346c57d09e119ee33d86c10d19218e15482f490c3093c2eb485f811a08b242bc51b00451a8628f88568ce319c4350485d8896216e2a485f0908b17cc42285f48d1f067401646258c4a1a3a42cc4cf0b4d197e32f86538d82194a2ccc4bf0b3119b633686978d821a5a42bc5210045192e349864a90ab137c2d348538c4a1aca428c0c70511213e0db82268c9f14f41b7856e8c4f189c327484d86420fe2425c5390be51afe21085d08c071b0435f43078b0e0f0c301843d08d60ed41dc838106a2169c18382f4909306cc153484786f6102c1f94845889a14fc01646238ca6188c35885969087096401146298c5219fa420c38f107f1a64355867c907b1a4c32b483b8cda20e6360867a906f1fec32a4115822a0532361c6c50d8520d634e86ae9067110c1dd467185fe18a4338434d85d60e9c1a6849e8cd31ab4334483185ce0bfa417c379077a0eda401c8030ca51a76362869c905b0b04244482b83b6095e12b82550045204e19c881290530de41df83b4904f126424b83450a3a008a412c35f103d208e2a5835f005920860b284f6903f0684016481d8b0618042f8481b901a17e240cc5fd0bed205e0af822c902b14fc3fa481386761742408c57f04320fca407c15504512036140827f0059202e2fe85f4901317f4403c53d0be1201634b88038d821ac234fc6ab0d3d1f1e3e380029003162c140844d0bf11ffe2fe85f28ffb02341f947fb8c4e1a623fcc2c1071519e633c86828fef0d1c27747f588921fce223802c8fe317cc3f7c57509dd19e631686788ce7000c08386728fdb0e1c3f5c38500151fa620c80228fcf094c28a47e584a6094401147e384561f860de87df837e002a3eec4f109ee061c3edc33b00451f662fe85d28faf142c2eb47d58a6613c23e9c5fd0ba1190e18e80228c6f190c30ec01b0c3a18da30bc61700051f4623e832309e91f3e23e847f00151f3600186738036185c35d86348a2f190435d86728a2b145c28a80228f970c8422383f08f9306dc12182268f8f009430d86bd0c851f1632180248f870ab415584ee8f830e041c1800a873f016c1cf47bf83ca1c4a3dec71303ca1bea3ddc09f0045) (ReplayFast.packedGroup 6 0x23d637281e90dfd23ce37081e90df51af611886bc91e3055c279442182ca1082477c30b062215b20f9c6e103e61b22476c72309f61c7a462c0bb01c1230620e802305ae126a45ec19b033e03da44cc12d0969225e0b2864109e1223e32084ee910f00ac1ac887f89ee1aa40b348778b6616bc39d4625898a18921aec0c500dd0be61ae82f890af215c431c7b309f61e9242cc0c1011d215e24287a490ab13ec242484b88fe06e42c048458aaa156c277483f8b6616b43a0483d818a01c241bc479095520d60eb81dd0372046a0f6c6e103da1b22414c1bb06fa16023e0c4130f8120860ba84f08f1b00140dd878c8fbb007c047465d81d619723e0c3e5082e1aa4011478d80aa1e060ec81d70306046a35ec1e1020a0712356c323056d1aa6277817b09ed0a4e06681ed052519760bb81188c93040c243463f897a1e0200dc65d0035187e354861e80071ab400146338d5a18ca31dc6bd0c91006e31f801a8c7318e400d461f8c76006a001c61f00051e2e23f88208f0f131c45e403d8976226201dc03b00791d66308887e8a2711c428947438b12212a36bc47b111d12760bb849c8d9b0cdc47746c5819a078c14846bb815e109c355c02104d51a3619083f08d170c8427a468188d2119406e83dc8ce3142c2e9466d864213ba333c32106c5196627483f68a27144c277833709291906286850f004518f60ae8224804b1904012461b80361a2c31e43418ad60d042b845bb8c36000a28fc68d0449145e12485d2893b03ac08f40f381e603c4112448182ee089221ec517004910ae0b28224876715dc1d94425888617e2211c0b7013a0382169c2d309291086116822501421f7220ec51d10ad00f601e848087871aec33343ad86f610542ea8895050f0fc40c380a11026008a142c287004e0a121c8c597100607121c0c4230842008a183c41d083e008a100c4b90b2a20d425141fd83b207540558060839f0d041bb410d8b0e1d0c30088450c020f0c2c387430722043429f8195119e10f442c86c50ade142c39181cb8b761c6a086c5870e860eb430083c3005a113413e80b9018617c4183868103960e0417a83b9078e073c08684d70e3d04363008201021a161c2d482050cb2146438f410d8af6161c27085a903fa1c143e08519021a125a0e7c5870c0208040e784e10b5207f437d41cf8b0e1d0c016844d075a030c30083c303960e0417a83b9078e20a405c830704fa203438b85870c020f0c1d683910e8600b422685f110d2073c2158877026215fc2bd86810a3e15343ec80af084a00843e0816b093a03da28fc8770c0216a4102851f0cb31f642b9825d0369147e2e7851f084a02b40ed849d81f220fc1608714839f18040e7442b8c020fec0e7c7d30baa15342d486c10409072e3008587089a17c429380c3105221a43a1880d07220eb41e1878b076a0eec1e382e310c60bd4158858108561f640e781cb07fa16a425b84e10e3e17441fd849d0d9a1b2438a871705820034338449d8ede1d7c36b86f1058200341c5883b05fd10ae27c85190a9a16a40fe871f10ee1b3438b87150d920b0400684850cda0bfa1c8c5870e861804221837f0bea17c4434853f005a02fc06183f307f20eec20c849c84030eb42c387430c020f0c0e1820108860dfc2fa85f1101a14fc01680c30f1508062c387430c0221141d686590402161c3a18601078620341c887d90a3210aa1d6c5870e86180429c88dd0b0a133c2f9844d075a1a3c25946598b0e1d0c300850b0a661f642f9880d106d08062c387430c0208041df86590d5508062c387430c020f0c10084f90fb219641c842018b0e1d0c30082010cb3196433fc53f0cfb09fc2f942018b0e18041e186ab072219f41e385d509c20fec2d481df040219fa3a1c44b101119fe38b87590e860b0425d838b0e721b5c3a5867f008e08c441e4759912e0b043a1c8f10eb11a660d5853f0ae119f635583bf0c020f0c1c887d90a32142c27c85d507f6161c33e853911ba133c2f983ad095612cc23d819d025d19f643b86990dd617d4404802d10ee09f433e46998a7e1a642f946eb889a112c01646ab8c020f0c1c887d90a32142c27c85d507f6161c2d384b709c2153446785f30886112c2268893005a1a6613d87870cfb1b343758105090e1a64355867d0f1208c43a287f90e851e2639787f90e591e1e39b874904621e321e1c587078a21521c8c8370a7e14f429986010b0e0e441e1844306fe10642fa802d017e030c1fc83bb093b0abc19343c3872202bc30088370a7a14fc29c83c30042161c016844d0bea02e40618307105210921e1c391015e20dc29f853d038609841e1844d00590ff626b849c8787161c300853d0a7e17d413e802c8723161c3008837074a1f4c0c385190a3e15342d485a703be0f1c1e1839108860dfc1f980a100450ef61bf83f2872316442e083910a660ef41fe842b8f0e16ec3cf43fd8a7208bc160842b0f121e4c36b83fd008e23441c546818aa21a0241bc6010b0e233c2f9843d0896113433288370b4e0f14141819510b315ac2b8851f06ed20de30085870be6233c225844d0cca10f422184b709ae137c27086c5045e0a0c0ca856f09f2142c3c6c71f0dd71b343c081e10e251b3637585bb0de51b162ae868186ee0cfc2e8466584f600b232cc02d101a11342fa442b8bfa1f4c2a685a903be)) (q (ReplayFast.packedGroup 6 0x104c1fb420f8a16083c2e9824f0e21097627a84ef0336059a107c25f075a083c2df867104ba250405785cf06721fc44e689ca939313bc4e484f2939b15d42f584ee8fe316fc3f885330b7d272e299888f09e617cc4e4c47f138f06640b343ad8832106c4a083ac84bf097c2e8432586ae0abc19249c5863a008c208808307e5270e2a585f891b702f446d49c1899612b24dfc0870455079e27181e688d7013c034807a81bb037423549bd835215ba4ddc27d0cc926e649386fc936f060c112469585821a524dac737020a1b8a4c3c0c3050525d61fc83f10146023a4a2c01d084d236e01b808e8c4b09941fc83f101460d0c21341e7802605420cfc19f005901d60f38074898f07bc31244b389fe2512257c4b3095d01d626380748c9312fc46d463f83c218fa080c1e1020112f625e8648910f0d84443485d8b16217229dc53b12e9226623d889892d711fc4c349618a822582335c3570cd5123e247896a92cb03ac4b2406d806e01b246bc40111ae166a4d9c839071526c612485d4935f06f42c043798b160de42c049ad83ca08f41c849ab83f607624d4c5890b01187e075811a8483187c12049a7879e0e72331c37f0cc52696299860904f217ca43ac5890a7221d249dc1ef127519ae15782f48c5b0b9c316866a93470e142c047fd870e1ff24d0c06103b5267e19183f0926f07ac49b499d85620bd2147c16f051d266e2c988050911266628588aa932f02341154995846e071a4c9c093126324c41b44991855a0b7a4c7c08d07ed00f6200803c931b0ab416d496b855a25aa4c5c35d007d2276020889c896715d4259407f80fe020401980709313016c1ce49558b122552495c7c31255261e0b284f4930307640ea80ab130126160db81d51307092c1268022868b06e423a81d903aa125c24c80ab068a26060c3802292ff09fc0b185470bf215d4278497d8af2089c11680af02f2008a20fc347015e008a183c979083e0c1c350897b84a2174a4bcc5d50ba2094c350425f8a2a097c2ea497786ea0f24232497589a604ac25642bf8a020afa4b9c27d0be925c613d85f28d4f11cc23a800a8b8706e42ddc1bb0015141632986031072079411e886d0b7616bc1c885c311a205c407f833100361a9c282446386f6118c44a496f8196100c22c496d862222224b5c34505b525a61e780788d6707c435949678142023a4b2c17702cd258e05282a292c311dc2c484b490db08f42e440ff85860aec07f413992c21f1c0c681388f8f121c324886c82731f1c3e2813902de18720c6c127031a12824b0c10310db03f43e64841820a07221c7c86d071d011e023884092ab15042f945518aa211a2420c2c11082255231fc2310c7d170e2e188d892bf10041c5495d87e2256e1b084ee92b3151422385f886d717e42aa85f484730d2c1b5410184720402494c929001d242e0b1827f0459234611d890a9143011c46888a080eb011c03a49578aea169a4aac105098e20b232dc37b0741187e30f865a92a715dc2f840b5885e02d2196c44907e1026e195832d0715025604d8291012a024c1c6409b8136025c1c6495182c613c2459c4c503d222ca4a7c4c5116704144598594887f10fc40446b3819a0a4433088530d6501d608280750391253601482f48cf70334450867b08b1252e0158282929302fc1fc446386b20fda073c0e701be118c05c85f4928f01dc05dc0bb01c508fe281823f0b91251608384869287016c0eb494184ba097c011486b8ba6174424b80af10d50e0612882530702008c1a285d0927f021c1fb446d86ea11b2339c22702f208b207fc0ff0ce5191e0fb864680db02f4036493d88f211ec005487f8afa21fa49dc4c50b2924e60d8856e926f011c45188039006071a001c0450005226e0f1889a926b0c0c15482da92670dec205839c857b0af417e4931803619da45ac3fb116924be09284a0925b0aac495c33705b524a63198638924f16e439442e585ca0e9a492c0cb01321162491c37b082a0e72490c4ef0b960fc248fc85907ed246648c83f0923b142424a491b82f213c2362c2310d89003600682fe923303041fb4905813e00d402f48b780a602c219ac33506ed195611980cd0521188e25e8488880b188c0e34367880a0d9a325c031075108d618e837681f7071411a80fb0f9902d605a84588b7701141c645258ba20d9445b44558baa174c29287e8808700943e28905113a0e2c16182bb0c6a010c2dd40758cae192c314865510de011c00682c10ff201d422a8300922f08c432f4137826e128a0c6c18d031e04e248ac0451139244e3ac871292230a1c20d86a08cbf011c362865f038d243e23f815b09e124360648290921701240e3490981760a8a483c7590dc90a1e2ea85d1050e0fca288c7590e890eb628a85d2874710542ea85d1030e0dec1d683a30a22148c01180a101560fdc1d083cd86b21b321d1c4150baa17440c3837b075a0e8c055802310260fdc01a88588747061c1bd8415073a0e841e6834505b6008c15583a2913b22742cb490588060ffc30e490387fe0d9a480c50700361a9a3e3c127024a1f1a47fc5930e490d9e1b3845691fb126424a8185023123ee28c8568912322441bb4235846a040608081c490e71af4401887291f3142c2e848f78b0617d22dfc5b90b7d1e3e1ff82c3071516fe2df878e91eb23d40f781e50dbd) (ReplayFast.packedGroup 6 0x1f72515c30d067a0b82501c2b9096e1394186829703aa03e448fc99b0e3d137600f802104cd0a6618182a905b905ae0b5891f145a00b4515829902d6247c516802d04fe28044f7429982d6247c516802d033206841bd8a0308ea124c16a82d709e21b344f783f109ba02842eb802d033211d40d084f1053206540d085e7087228be1bb856e945b031c05f88949407280c515c47f1445280e013891f06f6002400289ef011e0ee400f8a0b05b5247e0b58009123e280c23a8493145600b404580c707ea1b3418e8a18945706f40ce8a2982be03da50ec2810059280e48f816b00120b7c13282dd00422874063802d04fe057c34781bd10ae218450180f709c60482513c1f10b29280e2bd85d7042a0fda42bc96b14111e963dc87a510ae280a50ec96b13f60fd4045802d04fe2822501c6f912761d4a48fc009000a280c2bd848d05be099400f891f07e1280e0b58a0309b22872512c83f0b721cfa511c1a1033213c250ec16b14060c3400482df04ca27fc00f8005005a023c0d083f509de28741fb837f08a222ac14cc83f05321ee2510c6130add287e50887b6943b001404783f5005a286e0ca81a10bce15ba501c00905ba0b6423a8493003e0cdc26ec4dd13ff031c05f83f489bb0014016868f011e06641fb857f01ed118e2dc873f0dc61cdc4ff873a8773027c047416b80520ee4015828b09ba0dec1dc802b0052001422387cb07e2118c18c835b011e007404f816b1406282e188839c9407002416d849308ea136c2648a030af217c4304828289bb002450584dd0632286626c82d8871f0e3c2c948d586fe235226ec3b9005600a426e828a942b096c2eb4a1386220c0c1d8458d913e1dfa26eca0b092611d41dc802b0052002400284470b1a0fc4047857f003e007416c8303061a132c26e83630a8a05ac5014a0b877200ac0148009000a0b7c132801f011e163414549fd93fa1db2502c5d7052a17422c6c44707e90ee601581bd0772118c110858d08ea124c26d84c9140516361dc80090b1a137c16d833713ee25ac2318a01842a282a4fcc48910aa1c24463c1050de516361dc8463042a175c15c84b70b1a27e41ac896b118d27564798594853316b44ea429785320a5c2b7494383ee250a4fcc3b908c608542c6837b096e0fc419089f893ff13ec45949f98572175c463c8c7140227562da87b0918f1edc3dc859310af201442b458d88c6021c1bd80290012111c4fb831906ae0d3c16d83110626138c46a858d0f37181c232458d804609e4071839d118e01fc482810f13090ee600483b909be135c16e43b9805600a400482b9096e275426c84c905b20cdc4b5858d13f210a4220843707721d64144459b91ea166a1dcc777142a28043da87650f060ee43d847778f6e1ee43bb89ff0f3527e64ea800909b20b6419b84c909b6124c23a81bd005628141fa458d89b2111c29e858d13f127560de802b00120b7c13282dd00420cf44b584d109c6284c2bd89f713aa10dc1b083ed1432048407588610456090c5034a198056282c0de8213140528462da87ae941f283c38749d5801209944fb84b705720b7426884e3142615ec4b589d507ea088450c80f91402284250cc1bd142f00ac5014a158b5a1eaa431c8630f7127de223853d13ed284e4b583f707e208542238a0a94231ed4506c99b0f451bc63d486f1141a1e72507c7b70df21e94506c1051335282e2eb8a0994021c9a503c1b50c2a15ba431c7b70df21e9443188b30e1d1df63c9842d0ef928161108a03826203da500c5ad0b5e1eca4ffc40111b116362498475037a00ac004837f0b020fc41f9858d0632088416c80f709ba04c2253c4a701ed27f6200879093ab27ec18c89d493f70fd410a85d693f3124c23a81bd00120b6419b833d07ea0d8c11082f7095203da47fc6b111fd216e2c4885a93ef0fc41bd82df05ba0cf4181836293eb094c01149f386160cf416c49f1888a00b24dfc023063a223a4cfc983137d02f605e803700e1037630980dc8b330e144cf41eb83d61662295c1270a5612824d9c2c1136527be1bd84630d9a0fda202c3a1008210124f6c56f0ad206440ba84db036924a62a085f88b87170c2c043838afa0762035c38300d60eea066c0cb019a24a2266c46f099a12b23ffc53f0ffd27ae19184ee852308f414849e9832a15ba40fc361018e207a180c32304b908e617f82390601279e3b285af0ec1279600c83d700f9271621d89c4857b06e4005409b81360af2324c27d0be50ee6294864887670ecc1dc49e38aca156c0c446438c860fca4f0c37b112a190e1f880870c85234e2c383bf11a518f6128863c83e31b240f8871293bf175436085d093bb14f4016416182c200b24edc5770ffd27662a585f293af091c122802293ab1f942eb49d38bfa25e24e8c1d5118e076a183c60f060d0a3e0b9828e939f08844e3493183be076447949258a6a14dc01647cf8f9e13bc27a819b0ddf14d40164639809e269a260c6390dde13043ce4639897213143784097838a07242448097066218e2326c4b9020e121c0b981c48c9712e4242463b8a1613ca067c4170826008a049c10b001501ce224802c80970e3422c864b012601cc067804b0c7619323f8c457124a24c2338c51509e115461298251042a008c3f4831d07e9153e2a785508b9f0dfc1fc866307e216fe05188da849f))) (q (q (ReplayFast.packedGroup 6 0x1ebc521c5af0f69290626482b9096e275435a886f001a28162d7872690871b74115437986f6162c221837910860ed24b4c033109a102c1428279082e0a04071827f019e10541cb829b06860ae449a82db06262354520818302ee138c50281b703ae08ac10680bd12d12906140827f12da2812333c4470a8a199a502c4b709c61c9c502815d0a6613cc190802c8fab05743ea4a058e4a28062c986b10d2e27e438f48d5888623524b6c1b714812136019869b911222122f7c22107f108763f4825108a9084610e821103110a6e1c9896c850b295c142869b091a00cc2f784d7053517be1f285ef09dd0a6e142869b006600dc14d85bb8816222214dc033050a00dc34d848d144629741bd82d5082e0e5c1c98415019e0a6c2dd807b04fa21342c089cd064226ea426c8df046f2134016407b84da0a0c4c38237017201e40a4807a8b770a1434d848d144609b400c853309de13c4190817512ce15bc3048237040e261c03e429b80660a1401b8a5d019e0e5c1bd869b091a0a14249853309e205e40ed8579053500de1c280368537160442585ba806f001c1918036850b0a6c34d8a05018e00cc2498343050a0a5a43ec41100450a6e50280c714010a2e4b389e8850b1fa4142828b10fa096c14d8199031128160198a43000e0e145024a638eea23643da4a6191b21dd252fc0ad015e076a521c0331486297634d8033111313644444a5b91b21cba52cc5ff10f91a6e34d8a568d17056c016847f0d15295e4938710846f08dc39f87990ea21ed438686db04621aca11bc5b30e6a1cac365873d0dfa08f43594233846e08cc37f4a55807e002a34dc0330d360d0c29987c305be105452941ed91ea07b43a74a538e4e29462d98710949f16cc39e4a4d8b661cda429c8530b2a1c9234dc0330d36290e20a829693d306844f44a2d89be0b6a102c079040928161558037806e0fe24c8c029017e207e36683f88d3700cc1a18265110a26440038385006e0a5c1fc87dd070a002400385e70bda174c1c5c941038105ae34d87fb0c521ad42c9838b0ee500de05180bf011d00ce0b580370066281424684931446207c1678a2d1486292e464800a9487278444a815d042a13c4443c5590311207e01b8a05091a288c019816b110e031c464881f0592002a40fc887006600dc524881e910f00dc50280331486221a520c98303b528165208a2d0066292c50288c9006e05ac52682c700152936496881e940b29041bd8033006e05ac15c81a104fe06645118a05143615f4046831d125a08ac1888983073a014c011825109be12dc27187270b5a283a525c16b006e00cc3fe859900152906019803704ca221c40fc81f143528861b0802c943713bc279857b04420fda502c1a10f86002a443c3f107ea15ec11084f4806700cc5028a2d006e1234511828b140a28b401b8033091a288c0b58a1b110e179c2f7843909e2259c0b381750add286e51188950d1a023c00e89c709e214cc1454a05806e00cc2468a2302d6281406388870059281601b8033091a05ac2cc84d912551a361c3868d0059252e05f800b070e0fca495ca4912960b62019c03302d600dc5028a2d051605ac01b8a05145a00cc1bd882f8f9600b2019c16b006e2814516837b0056068451186f90f8624ac2ba800b06220c0c186839d053a00cc44a882f143611440ca81a114420a1251fc7a1091223fe34b88fe940b09944ff86f9005a1fb41f8888706c2264401089c89297008412e46f9834223c44e446dd811a002a01bc16b006e124c36e894b147e1be450288c91246002c1c282cd07ee088410a8087004606c40c44a058ffa1fac4c7c7fd12460fc237cc6f9147e0a224a5c02b033206543f686cd10f20fdc0058215010e0b3452048c9805a0d6443cc387131d1be613f87f504fe28fc3fe892310f11b764a58a05052d19be0dd88c883d71edc3b386f90e1e1eb43c286dd05ce19bc0f5400d8ec21bcc3d3877f001a1b62524c33705560b62523c939004529161f88a43866e0aac50c494b92960a12520c18900450036173800c9297252c2f78a3f088e10e44b385e713d20a0a51fc0290d9a27fa51ec9270e8128ee2da874c929705ac3f683f307e202fc4a586cc94671144005836106a60b2c15680230b3a24e214ac441005900de01b829502d627bc0468923042a175c5168a0904fe21e2491c2ab00150a5601b8a2d06f60a5c2eb89ef0ba20a7414a8923062224b451983f0947326d437e4a3785520bca500c4470bde179c21c896713d200b24fdc1fb03ad259e186833d06ed00de01b8265140227ec2e885e712ce27fc3088288946b04740c44a318d3a16d4501c7610b1b16343d34a0182d6259c5018a08900b201442a4967806e09940b5827f0fda28041fb47bf8f7e1c922cec59d0b0100de0b5803712cd280e13289ff10f1259e13289ff0516099443cc02d08c7111c3f683f0806f00dc2318879052a175a231c26502d61fb41f8803708c60a12431c9670bad1f763ee85b90b6a1cea3eec7410b7a1eca231c5e70ba100de132816b0fda0fdc01b83f0853b00d41dc429790ee1cfc2de87b0806f009c3ee831306221fb40ca81a1005628ac14c856f0bce134427184df143e28cc5108297053a0a542288037076e15e45018863124e118c37e4037806e28c40364a338bce0a12518c3b901011f7616e82e1000e) (ReplayFast.packedGroup 6 0x231629f89dc85ff20ac0fb8579118a0daa09bc7270b261ad434f886f141a284c2d9872d0dc61ce437e872b0e620b9c4d6813705fd284e0ed81dd057b06ec15e435f8b162354212835f05e928360bc8a0d0a4e13c443b4a0d8b661cb439c88650e6127f615c84b713fa280652787b493fb0fec52d85b314c116ee04885bb05150ebe1d7858093d31ec43ca895f0ee1080610087b092bb1cfc39a84010e5d02460488a5692b716e42d6873e8ea70c844ae41a7834e0622387c16101ed1376190895a86cf1c3c0f2875281231f4c048432d87e60fdc22386cc8467005c104814a81230244108c449005200cc1b58577065a0fcc19b86cd0a660222048c03304220dec048843904660fc2172c02d010a23b401142338872181c26e80fb8a6617da048c21106f60a5c3e589670516124c2468533109a13c404880fb112a178c2b789ed036206b40b340fb8a66213446f892b1181024614b828b091a14cc108837b0f96213416a84db092600cc25b858106d610942f984290c12002c01781bb005a23b439388c101221c944ea88f50d621abc35b86530d3a1a4438c87150dc21c4438e86fb05ca0d9c11980fa857b0af410348858e2a227c39042118066084421c8885042210e4522828a84230a2c019821106fe221415c84b709b2132421487270e4a164c357869d0eaa23644c8c4010e391d563b78769113e1d52442c57706d5084614582110f9622124b1c0ab12c525a6028882a925723b401648df810a002a46dc77908021da2466c8cd07e1221624684d90a6621344954423853e0a8c0ff842289bb1b3444284470bed08464b4828b0926123415c84b709b2136c52482d907ae00641f883f70182007c19e8447005a237c46d853f0b02178c2b781ad09ba038c0ed807903da1c9c2d7821092d3110c2c583f11426292204cc38f013223624a6c02d1132002a401c8030b2924a61068780833713bc0cd84f491ff151c47847b98b721ee2476c54702ae13c246bc5891251234e2fc888507e122ee0eb814503b522161ad86cc90b705e40ed48558af60dec47c826510890a2e529828b0fa6295a426c47f02c213c2421c919063a009c0448895018a10ec01f8843140d02260418089109920fe493883f0e7d2136421802281830fc406083f68a6324b427285311175210e487800a8ff7164c357869d0faa16cc3968731113e1ce23eac7830f56227c3b240c181820a721bcc6b10d2e0de23dfc7bf0df51e9615c8625896e167639388ff06f31c7c476848486ab24b416d834307e10a56082870c851710544424289835a15ba142c40b110908563d0876d13fa2362108c7af04031dc446b879483f321543fd86b50b66164c39e40dd8f461d943d587b50f060b9c0f882008067037426b828501ba1e941c282ad0066210c0678397081618941bc82a905560024270835505160a2412282110dde04740fc81d6842300cc42180cf050a03743d28385055a18941bc82ab05520d54205828b051206c414a84170012001c1088a3304290a2e270819505161674377821086ab09fc3ea8559103a0d54016484381ba00cc1a1881f89be0b823f9c43706c51e9606e80330686043a14ac29511a51bbe0db8a54821f135c51640dd821e0a141c2862506f2037424980330dde1fa412883b30eb21f6414443b3833206540c44215870a0fe411082150312159c1d946ef81ba00cc1a18285021e0aac15483850c4a0de41678a09070a09fc3ea802d06a60dbc1fc80a3084d189615682ab070a13d451187c304420fe40638a208ab309fc3f940dd821e0ab4155828500660374067858f0066037420a82b9050a043c15582a9019e0b1c1c2837914120e1425b827f04f21f5401685670ac60d4c42d83f909ca088410a818901f2044c51f8a0d13361d244d6870481bb043c15682ab050a00cc06e87e90ab2163e0ae84f48ab3037414280330fd228ac08782a905560e1415c83790eb209443ea84b7051206640ca818901f2247c39240dd80660d0c17084d1050a043c15582a914561f542718311055a0e1415c84b70dde18941fc84110442008c3e880dc8767278c0c489e90ab2087e1b1802c81bb087c10a82210b021e9406e83b30b1d1e962c08a1f0b1e1e94421871f032a062407c84890ff61ad451d8727127616bc37946ef850a043c15582a914561f5415680c71412288c37787c28fab09fc140802d088e14f41b1410f80660d0c087868b89b6138c16d46158efe10b43ca4379818e2642087c033109a10541bc80cf050a043c2498615048a06c40c4815d14111856019884d082a0a14087849309920b54246840b06f2033c1bd829b0c2a0a2c34582890b1e00a404580c712d2207a345c843129a0a22145c02b0515043e019884d082a0de40678397050a0d0c15c84b70faa09d413b824503621a2c0db810e8d171c9c500815d0d1628d2500ca01143d0ece03683b28fab00cc1a182db09a20c3449a8379109a033c20a839708160dec14d82850c2a27a43ea88430b1e0a24061808b018e2644520858112d229560de811c948315f423f8a5492d305742c084f10ab20842421c2890186031c1d947d5819e06dc4c1810f92da05dc087884286f325a426d8033109a0a144b4848d019e1f541428033053621341408969091a0b5400c840b04f2105c07183970686124c4b6820701020de420a8a4114bb)) (q (ReplayFast.packedGroup 6 0x1bca144c0f5141109ae04882e9037a00c4019832902b2089412881938e4e16bc39140f585d204c4018809100660cb404580f509c624b44fb802d0a7e057c09481ab034503d6048803105d204c409080170066139418681930fa60cb404381bd0fea14fc0af8225042209ac0d481a30ade03d446d42118a7e18241444193812206f4018803311a60ca42ba8159136e064a098c1210062024400b84b7091a124c1748005037a136c26c8019032608443ac83070bae08bc128825311820ca405d8a4900c60fdc48c821b01ee048c09881bd08a2081c1d780810e5228444ea86b50d3e1c8445687090ee224dc36c42118242123424982e909b628240c9c091006206f42c08211067a111c21c85e312ce064a19ec1bd07e20ca43668159142d0ca61f883f3066e0c4e043802285d300c4048898f079a0b6643c800a82430484264829a85af022c116429b89a2134c29841218062024400b84c909a2134c16e892d05b627bc43c80210242002c0de847b0536175c2c0821b094d0a6e26484b7002e134c15c82998e461c94121c5930d621a5c38f81d99336121427d828481e711ec4d740e982b203da018c37b00620a6c26b80308127003441d89e880630e1c1bf837b0122005c15c84b701260b7c16e8a2b04ca0a6400f802106520c4418980f303b217442eb82490fa6215427183070aaa048400580e905ae164c35886af0d2e1a74121808b07ea10a438f87170e421c644cd848501320e3c1d383a902e200c417487cc84870dec16b838700c6038c12142d79422283a121ca0f048616d4384424386f60dfc2c986b50d3e1ac441c86af0de20b5c1b1824300ca01e438f8717123e229c08286c685af15fc2bd881502461c7c48f88ad118d0a5609e81a283b30dec0498265070e02443238033012207645044285852a1bda0ecc3870afe15dc1b5800b07da205c3fa40f386f6024c26882dc812713241c3800b0122005c249809306220dec4f98a4906fe0f5c18382f710b20b64010801f0afe15ec019846101e6184c34040f3896e0dfc1bd83d710b215fc2bd826b01e620543f985270e4a164c35a869f0e421c644328714812713241c3800b06f6024c26c8a49012225ac504837b09b20b6419e8a49092615fc2bb857b012200cc10883bf06d61824223819281270244183838700160dfc1bd80910bae092400b84d905b2007c5248493057212dc4b587d309b6024c21481d8848710a434e83a90efe16d43c241d98e4a166c357869d110a1c62049c01906fe0dec1c3806307ea022c10d80e300e201e41bf83870afe15ec2f481ea80db05941164017812200cc0db8285002e0d0c1cb80cf130612044b64017850a0dec04881b7002e024c0368311072a16942cf82db03b2160401080ef09c2046a036c017099e0a141bd839d00aa262404880170126137c49682db06aa093c0368243001501b62c3844105ea01b41db4243802e0ae4048828510c20dec049898909be0d54214892d12d6138425b8719140a07463b087a70c5a0032049c1b7091a124c16b85810b42261200bc09110c20a141bd801706220e540e8892d05b60d5443c8021067a0f2c049800b06f6246443081b708f60ebc2c089a907be1294228802b0486281c34dc10b1355090e0db82431285024e0db84e50c8e024c27289ab07be18962218a08879700cc1428091002e0c441ca81d1125a21e443083cb10ae002a0e8c49305ae25b200bc09110c20a141bd803305720e7402e8055002e13244f684d30a62189200bc28506f60e7402a800b01220a141bd803310c226241ce805d00aa1a6c4d0833705a2005c272891903a225ac4fb8a08934306dc4d0469b836e123424982d71182260c34d41d1836e042c016815f025206ac11281d1029527b60db82d11343260c011869b844a056400542858d360a121d7c37f075e0fc2230c43708c2064a098c02b02610f2e21c836b0aee0fc2142c3cb05ba137c142493388021dc22cec6b1107227a2142c3cb012200cc14284b70b3908063d7874d0de607bc100459d90f2002c430896b057216720c9c02d102a22f40c9856e92470854244899b02d61dcc3da84010f2d236e2f18580842b08543d14859811610ec1fa4815945200b23cdc19b00590f2e249809100660a1443c8861036e136416c801f07960efc50488790c8f25ac00545e98e4a1c8c2f4812301ee002a2f4c5930d6a1a7c4568720879706dc121864713410efe10884d905b20cf4249848d012221e401983bf0b020fc42f484470bc6002c2b789ed005a064c07b43bf8aee1fb41b5844707da205c01642ff88721e6a145c533137d0a160db833704ca260c2498225109e25b404687bb02b2248a048c091099e0a1404882ff06f60a2c40a84df021e24b400f802106860f2c1df859f07e20fdc48c885908a2001401d802b0a6a059c27943cb86f603041ce428581220bfc1e5893305160a141bd84df125a0302444c37b018227bc36680290539205601980910b0618041b585bb902a17ca17fc09105160a6e26f82dc8517135c048413791b61e0a048c28b012204dc20a8888826f0a2c264883f0e4a00cc048829b051616ec4fe82d506be033c1cb84170686124c24682b9096e136c2c981370d6a1a7c509852705fe28343d5878310ca1d9217fc1b10c120a8c14f82ff118a034c1054a138c1224e42fb835312cd) (ReplayFast.packedGroup 6 0xeea07aca630b66296a048c5ad0f65005e3d788d90ee100360498033001a005c2c1836a802f00c420a8017141100f64b681b702ee0cf200bc00d09ae137c49680310686263420a81eb019d003601e8031082a005c006829700f314cc3e1400d8066024c01e80310686003449a8017055601e406782c709ca06bc1c988d506d60dec1fc80bd081615e42ba8415072e0ae425b858f01160854016853f02aa068c091813f0282297403e82c480f314f42fb856306c5005e01e803301260dac2ba80310686003420a80cf057212dc04880170d1625f41f5858f053100360188415059e005c16a840b006600f41c9835f0122124c24680cf072e105c0498343057212dc1b584db0af225f400c80bd011a0fac045858f01ea038c03c800b02b203dc091800d13aa1c92006c6b510de1a7c00685af0f061d9445787aa81eb284c07a89dc842b06bc4eb8423044a158c2aa8155043d00f60188415019e00f450482ad055607ae2c7883e807b00c420a803301222824067815d007a15f423f86dd0ce500f606784f507d600f2087c4d7103d024e0498033021e180410c410f8062024c26b834309be0b8420a8a090062024c26b834309be0b8420a80cf021e0c343e841218b661cd2049c25d03d600cc01883e701261fa409082cb0fba07e6128880e824307ac0188093081e106c3f4832d04ba0b7c1f38343006604820f5c0310126103c3f48447089217f44b3802d0a7e26f2090c2b9096e048417084e30fba09444278a0f0eb20ca2090c00708520ae425b82c909b613243ac83d701761f7400c8251109e018c103808103d616d4090409384ba18940188343065a0cdc21380af015a097416f83e707f600cc15c84b71412111c2248967005a084404982e109c6298c10a816b03f2213c4fc4093800e0ae425b84930592136c264829714c600641eb896d107a081c03e8092866f097421c8a08865b00c420a82df059e09743d242c58b260de406e425d85be0ab4004803107ca0d0c15c84b70fa213740cd82c5005a0cb419b825d003a05e421388450ba50cde22483fb02ba1fa43bb85ad14c50cb616f803107ca0ab40cd84dd005a112420a87d1019e0c360ae883e85bf00c4019809106860c3450c82de861b0f9c067803d807a1f7c339403d837a0564116403180620e14155803d07e10b2e22089f0858b10dc21d802c85131c74200871684d724cc3ca41a78ec21bcc3848771008e1b6207ac9d7034e008a01ec03d115203d210cc5830b7503d601882ab055a031414b803d115200c41558385055a00f448c828901e900f601882ab070a0fc401882ab070a001c01e821907ee246443142018b1227620fcc1f90401024e2d78092843300c401e82ab055a031414b403d807a274c10c42438e020414374421980620aac15680c503a31ca40d2c5b50e4500f6018838505560fdc04382ad018a074422184391232111c016896704d60aa40038033057212dc108853f017600f426884d30b1212d40cb80bd034a26a41eb8215003206dc031807903da08643da87630ee61bd4385874f047a1e1a10cc593048616720d2c4d30e860aac1c283f7010e0ab41658023034a08644d441a5866e278a01ec26b08520ab415c84b7034a248c07c830d058a00f43da85930d5e1a743ea403d842a0cb43d787a90ec61dcc01e8796865b164c402832c861b14fc0118155035215bc1a98188834b09ac29f82ad058e0b2c2728023034a15bc18683538bc608642c0426b859a008c0aa84930a7e06a42b781890bc60864135433d9306089219bc6ef0449069e0aa81a6865b1d84341858c807b13ec01e430d82aa0a540c441d180620aac15680f5818a2822074c35306c215ba062c38512321d4c3cd4031818a00c407a80c51152024401880e9079a246406281d10513111c10d802c84d712342c0421b8b06180433f41d181d22822090c1d10efd03a6062803101d203d61f88337021d03a601980910512031426b809109be24b416c40c58066024407a80e905120cb41358033012203d40748289018a048401884e5061a086a144c96b07de01b210dc21b05b209962be83ef11c1086e10d833704ca1f94144821b07de1f7c116815d02c613ac01182470156002c42188c884d703d4048803305d209aa196c68b066e0b62174c1bd085509ae07480f500620244019826a851306d4005426b84d60fbc3ef8226818b03a407a8031012200cc062826b07de1f84113426b90f224643e740c5891a03a407a8031012200cc10d833707de01b410d83ef0fbe08b4135815d018a002c01180ab007d09ae10d83ef045a058c525421b87ee086c27a406d837a01b20dac449037e023448588c881d300c41f883370d1603a407a80910062190c0ae83f301160fc41908033036a089428f86ef110d06d63fe88110306002c23f8421117a00b2074c09101ea00c4321815d091a13c4249888701ea024401883f106420fcc045864302ba1234278819f09261ff440880e9001504c60da856e81eb048407a82e9026200c40488017006612dc1358429079a0fdc48c8289065a138c16e85d70d7e0e0410d85550aca0e540168441067a287c2c98a310d5d0cf63db836706790e5609481a2867b1654357869d0ece1eb4214889f0f090cb6144809101ea04c400b84b70bae0ae41248a0f065328442cd86b10d2e16d43cf87091186)))) (q (q (q (ReplayFast.packedGroup 6 0x4242dc872d0e5e0b0443887f90c320264199c33307bb05c448041098a1610841fa8251035e042213ac24306f609d4005850f0c820c8c067893e877b16e437e4373849606cc0fa861304ae0a7a125c373084508e6287824a821305741968108801f13ec28085c70ec21dc41608407126e18743188675001e08e206cc25d08ca11a406c809d077a0f720ebc47f02d212320a2c0ad14be05140eb4301801211f41804493801612360168537109912263098848890311f419182b71172223a084c00b0212056c0c4446788fa0c8c35444618b661ce206ac61301aa212222fc5b30e5909060dd824088b71e8c3b286190ee90ebe043825d075e10ce053846888630c744b5442b87720c7427a442188fa0c8c0b4827700790fa60118983015a07721dcc1b7133e008a198c27700590bb62bd83e90b1d0b7e3b2877505822362125c24b035e0574089818885a3115c30e834b0cea083a0f7c15d121e1f440f742758486002c23e89ea84e7058c016424388fe06f4210423b837e0b7a001c0030e49087e13a821e841f1f141b480c908b507be196800a834b033c4f04003855613940d28003024e086420a850b0062175c32d80ab0046094452b41c58dfa22cc3714173819e0dec186805d141504ee191800a824f143418e837105a2104c1a44103912a16641df865b01120ee2001c72102060aac0d284e50432000c38f41018fca1f5a07fc9270e6d000e2858031051e12dc1e480030dd21bb42c986b1107216e43c786e3024e1b7c48385930d6e1a4435886530d2e142c2e084e712de0794326861b0d4a141c325848701fe011448a88b5038d000e1e4850b00620a3c2e084e705f612dc2dc80030e5e049c38082430a2222cc0f7893b0d621a5c32981c50202188c11d83311201049e2858941008606dc10787e90aaa0574176863a80071c7428584e70b261ac435a86b70d2e20e4329869f0d221e3c001812707f6004422b852d0696127a093c5c10086285447a86ff0c9a041404b88b280230fec3f4838d08b2115c0b689928007164c35a869f024e1ac441c878f0d6e1a4431385c109ce07bc001896f02e61774139813b093e0fec008834b08ad0bb61f5822a851f142c18e837108320d22146c31d06e20d2209dc0430df503f60b7863d13e9010e4a085d68023009431781ef07f61fa422c84c702da0a34008804301fa04ea120c03503b505ce35786c30b721ae431585e102e614b4120426f8c82291a092c257036e04943e441e9930606dc0b7c227024b0894043842a82070aac0d284e503d2086439086e1096e04940818594824b07bc48941038e2e12dc35a869f024e1ac434b83c90a160bec09281030c460aec0b7845f085a10c421986450cd20bb42ed849e82df1ac434b84bd0d6a1a7c35c862b0c4e20e42e084e700060a3c0b7826f0e0504961e4812488bf1d643a3426f84da09bc39a81b710c218f43f444238a1a00c4211444186d2117a092c4b705f6049438e427188fa1ab2092c6b50d3e049c3588839085a10c4219812504e21912093c1270a5e12820b9c6b90c561ac434b817288771dd41618a630666121221bc3750c2610dc2878938886f008c06d82c88857057401144238a1a0c74206834885d3142c1fa815d04a21f44196800b08fe06f4174816904ee08ac05f802c87eb1fa432143c9881e2662149c31d069109c6334800082b30dec1e4815884831874120890d0f8905ce14784bc82df07bc21984310bbe09c449781250c8a12f4081816f02e618cc09d82930021049621980428003000409282ed09450fb61618501090907a6155871e812f07a428386a50c3601240e44003820a07a42ca86b10d2e122445983310d6a1a7c313818d0d7218ac32980030a5a025c139828f0a0e1a94468861a812f07a401286a30c9a141a001c10503d21654358869709120aec35a869f0ca622cc4978101012e000c0e443cd881625da1e5c7390a521cea1dfc0550cb50e56014843b05650aae1ca85190556295a1ddc519081e22aa1cfc3cf06f60e7a184c3bb06120ed21dbc0a307f10e561ca8728861b0dec02e830c872b0e54512400d892200321d7c64307ea15fc1cbc4e904550916122817b04490e5615585091411082e14f82a301ae082a1c0c05704190de6067889486cf0c9c43c436391921ff21afc1a30059024e049846286a7111c4034329844e0f9c1b542ab80620aac0e8847109360ca410e833d88e2136c2aa865d09e1087610e85d0866f1abc51885b50c290cb60df89968653218408b87e8861b033c1d042e1870a0fcc1f880870636008a16fc08d0ffa19cc11383f9019e09740578339084d0b2612e82c588d20c5423342ab84321ca214dc16900590a662bf822c84ef14dc4a8425d881a21f210fc277005908662d68726842b19ac1dd4169864214d4277415988160e6202dc3990742016c1ef410f8ce6033a049c31f0015024601089448067213c115819902d100c600684cf001a024c01980310b120daa01ec385005a022c1fc4031806200f420a800d0686043c0ac403d801a043c01e829b0fb900f610a800d00620d0c0878033019e0e5c01e82b9096e0a6c26987250b261ac434b871f03b202443d84215821e00c41a1800d02b31344170410f8992003600680310686043c0ac41eb8a7e17da0acc00d00620fec15c84b70e4a236438b41418b0e) (ReplayFast.packedGroup 6 0x8c2ba831d0526286c2b185f283df01a401880030a661394146802301df260c0f740698086000c040853300d2024430480ef05d202bc054884907ba13c427783e50bee0cfc4e342a18c1221240ee82a102360cfe13e81d685d302441458131084d03be13c85f707ce1f22040c5fd05d101a6021800300d21dd407784e50b66020439741d58cfe17cc05dc353143901a60218091000603bc272806901020c0405d80af03aa06e40a24317949a1e8a15ec45f0ec90756057800b037605120a1c0af0afa051205dc091060212dc2c986b110720fec299828b084e15d42bd857d08fe0c744e4836b084a0f9c005835d007e01041c64081836e0204057814481030244299828b084e15d42bd847f063a13cc0b18081050205241a9802c81030a2c2ba81d480d302440fd80bb0602050c05680af015207740858147010201dc1eb80690015050e04883010516099c2be847f066e27ea05dc1b7017602b405789fa817706dc0fd80910a660a2c21385750af611fc23e831d067e13cc05d8337135502ee0a181470ade05241b58425089202ec1eb807e81df010c04880030a66138c15e80ef062e02b405783dd09e2187c10681dc862f0244001828b084e0c5c098c575063a272a077c4e30122000c0778131062e007c10683e8862f158c2718015012200c400185330516109c2ba857b08fe11f418e84f302920dac21282f905930f6c18b42bd89c6010c00182c901220c0429983c9015a02bc41a83dd09e2187c15e81da87bb15f423f811b14bd0f2604883010516099c2be847f0236076c19bc04d00150b26001804309c6024407782c9026306dc52f80910a660a2c213857506e219fc09842c989c6010c04880ef036e000c2998a5f0516109c2ba857b08fe0c742798163029207564ac807306d505262f389cf07f10366221800b00d20c22021c0030a6610e4303824b0bee254c2f885750af203640b48a2309e20cdc13c8257086e259427281d50292010a06cc55d0c82143c20880d9059202741f943378c0e14cc21c85f10af215d44a985f7139a288c278832307860fcc19b8716878702241108282866f0fec12e817902ee07540ed81df1139016602c8336877b030432d43ad8a2a106c3f385d486e710643f285d2866f0dec4d343338e96079438342ed810e19641dc42e9875a097a16cc6a903490b2e00d868908110aae36585b30db5087e2b7833509e5085e3c5800a841f0f3c4c440ef823603bc075842a804b18d430e80250cea032422041398c1e20ca000c6350c3a04e41e186170cea083c21780008007000c39441f58c82075a0b8c1bd0455052e20785d10aba10cc3504109818e242207ec21f044d03560cc8226808706cc12583730912035434780db0086008a06fc415112623e42e886a111d602844f7865a816f0dd41628465016e0f4c06f405f8c8214dc478404383ea044c0a540038e4a0aac02182190006017c08487dd09c612dc07e837b082a1afc4bc855b006221842eb822f0b6a1d34384810183ca101207ec59308521abc07e86b70d221a7435886970b8216d43b88a0310e2186421a81710201017e155871f0086017c3ee41018f2a240c28389b30d4a100c30d405f843212dc155800309c6010c10b87fd02020dec44a83f1050e0c1c043892d0ab60e6432d886100be164c1e083368203138c25b80fd060e164c2da86b10d2e17043ca877110e218640b8810108060ffc480421787f610542c98101021316d43cf41018d6220e407e85b50ff21dc207ec5b50ec1010e39282ed0432000c15581090086123428580310156040400f8021063a0a4c43c896b0aae002c23e89be81571fa41f283e705d1010e27184b7093e010c3af83c90a1600c427385c1096e218425387070f26164c35886b70d2e20e434880ab0ede1afc2eb874b0cb608bc0f28041100502ae48183dc808712dc271849f0a1600c407e837b0d7e175c2e8865b045e158c05582930086008c12883bd0b7210140f2872a81fb139c2e084e3096e03f42dc872d0e5e164c16088710d62026446c86970666186207ec4b7093e142c01885930d621ad4357869710721a7c34e84c70eaa0dfc22281d7042e03f429b82ca842f007c18e848105b103f610b80fd14360c8c00588c902c61f9419644c7894e1c7425b84e70b821e3c1ee8714897b11f400543dd8ff21864416840307b9085e2be84f1042e175a253c50b0c1e092c252c7e50bb1127e28583fb0fd210541f283e70b261ac441c849f05d309440ae858f0afa08aa084c2ed0432000c27182ab096e04243ce875d0b261abc34e889f0ef60dfc174848d8b721cda1e4c5b90e71042625b84e3080e042427385c10792164c35886b70d2e1a442dc871d094a1cb439782c10c3221c4481848c894b142c2e885d70aaa15442cc87fd0943090c00541098b261ac441c83fb0212127e2dc878885db1c94155821900061c7c21482ed080f142c018837b082a22541f885d70b32174432d831d0aaa1eec044825105390bb625b84e30a1600c420382ed07921df2176c4b70b261ad434f86b110721a5c27385c109c60f2417685db0e3a21943b482c110e218643c7848d81320f72176c757085a1d6a084c7e90a160bb408444078852142c1bf8407082a22541f883990cb60c741e080431209108e044802c880f10a42c986b110721a5c1bf84e70b82)) (q (ReplayFast.packedGroup 6 0x15c299890f023a098c04880d300960d4c2f885f308920ecc016404b8a6600842ba8577119a05a427888ed06460134025802c81a7000c27280a10122015c1318533121e047401089e302ae034c3fa859906d6002c4a5868c81a714cc2ba85770bc605a42cc842307e5028629984390c0e0dd42f8856f0aea208202bc003008714cc0ae84f109e60c8440680258aea09941b54015800614cc00a837b004a156c320850f0a1a00bc20b805d00d205cc176839d091e24b416d84e509ee0fdc1f88009138e028421c85f300ae0f7a012c015006200940218069803a0c32021c03106f6000c0218021063a104c19f83bc8087008c11c8068804b00c400a80030a6613940938159073e010c00e80250c12018412b81b1127203841b686650545010e0b98022804b000c00a84e50062049c29980ef004a037402185f106a6034a06ec12706f614cc1d087cb077e040c06084490646124a012c57512360092021c0030a66243c018804312b20dac069c44901030f9447f802c808713941cf80030bce00dc005820d0f1900962ba857909e205dc4e84015800600542868025008601a203ec5f306a61992021c27903d1009625b80030102010c29980150ab600bc2c986af0d3a1ac430186970a1a143c320855d0abe13e401284e307ae037408d845b01b208bc03e80090372042c23f82f70cce034c2f985f108921a3c38740d3821606e42bb81db1302030404f813f09d2034a03ec123005e00d409285f30be2271c21484490752019403e80e501620fbc04284bd09ed01f60fd80f500f9048e02887eb024504962bb85791176048e028813b0181015e2bc805713f5046e28786410ab614cc0a1811b0be617c41a9844907ca13dc0b089c6823702bc2bc814481eb051c0ee40dd836e093404381e9121602ec2bb85ed028a190a012c003010200540128a5281b317242d9895c81a715dc1f984490bda0d7a034c08114a500be22188ce804b14342878641036e09341dc861f13020e040ed40158086000c2998069004a182403081d7002a138c0d9856f005e007c1bb87ed0f9500be299860900c200bc04a8255048203844244095851604c4011406184fa012e22485f6802b000c0218025006201a4272828d04ae012c0308015005e007418085330236025427889c70592002c2bc8968812b18242ba83530129018600e81f700ae035c150404b804a00c403484e5051a095c00186090a6609bc2b3836d0096018404a40d1870a09c2030c02304ae14cc2ba857909e223b40bb818d00c220aa04ac6090c9201be33285f2809707dc153829f01a61992017c279134a04942ba8577063a2332012c0690086000c0408533096e07bc017801f003a0c0401284e30b261abc35c869d0c5601bc02580050372042c0eb844901120fcc2bb81fd06d6077c13680950eea1dac3a2872f0caa1b3a025c00b00a2012a037c01d0602020402b804b03721a6a025c8df00161fb40dd83f3007e10a42218065075200d60378782804b000c299803509e207bc017801d0602187c012804b000a06e410681fc8097002c0dd804a804b139417d802f003a000c299803509e2187c0f78301003e01a40218081096e015c06c81b903ae1124068808901620fcc117857706fe24c41b5826d0e2e1c9c14487270b2a1ac4301806f0d7218ac35b86910d5e1a7435a869f0c4e20e434b80f5149a172424185030049036602b88df0fda002c1f981bb0852110c01f80650b261c9c357869d075201be2d98730806b07bc017801d060201a402180030a6615d42bd857d08fe1f2c01a84e30016014404283f307ee00fc224844309da00b40d5821f0bce068c09e833700dd00d601a800b009701444944035803a046c2728003096e015c06c81db001602842c983f3007e1abc21480650d3a0ea438c402f83de01a40188003005e0a2c0118575063a0a4c2b189ca805f12dc00180810086012c0f780690a66243c01a85750af611f401787cb09c6044c0d7899d07c223540f9836b089200b40ab81a302461c442d980dc83e709b4133802d076608bc04a876b0e8a1acc36740958b261ac441c809513221c9a04ac2bd0ff20c5a01ac533121e0d72017c4e505f600540018533121e05b425b80810086164c35881ef00d200c42ba857b0afa11f4164826d001600bc0f98a27041a214c35a86af0d6e1e0433086270d3e1a7401a83f308861c6404a87168593000c1b585f3084a0be42b182c884cf11244a5404b83de01a4001808100960904145802304ce15ec2be831d018227ea120c533121e044c19b816909e213bc476817904810cde0fd847d066e0e0a025c717000614cc018806909ca0a34011890f02da07bc025835d82d213c427788ed02f205dc120c323001606361c38241016b00b422483f2809b15dc2f683c307e5012e25b80030086020427285930d7218ac35b86910d5e1a7435a869f0c4e1ac441c869705f6070c2ba857b0afa11f406c800b005e01343c081df0e320254393826d13220dac1c68461149a048405a8429069a0fb41d487f10095025641c86910d2e1c9c4c880f5149a009438983ed0576120c2d980950f8e1b8a012c461149a0484389834d07da16cc04a8025031a1b8a0f7c069000614cc0db81ef003e007404381e90772242c1408a1b02ca0d8c09d41ef80d2000c19f823903dd0cfe01885330516) (ReplayFast.packedGroup 6 0x1d342828770819b1e8c3b687490a0a1c12062c5af0eea26cc3b240bb800617f405bc015032502d6207806a815b005404ac723012316f438840818f3a227c3bd407b805200ac29e82830bed01ae0358577050d01ae2f8854d0fa5019e1ba8439058a0bfc1e980670aee0fcc04e80b680cf0d4c073801f013a0aca010c37f0886162c017835306d614fc0168443018602fc01083f880c31eac3ba834d0f4613f43b2845b0faa0b9c43282c109fe10bc251818f013218da021c231020100862c58309042900560018533002a00842ad855f0aba142c320850d0086019c0308279134a275c2bc816e80cf10e420880db08d10186001806109f212dc033844700d600b413d85f300f615dc2c986b10c06020411780d90e4d020614f82a30416027409f83f709d2068a03dc37b000600bc4b1865b073a0c441ef84e501ae07fc152406b815202bc4dd82a280cf01844a985f704f620bc05182368087008428786410aba156c001804300ce10e41d74067800600842ad80430c82021c03785330a1e142c00a80670fea01aa037c90b0af219fa035c9530be2190c1fc85790d760e5a033c0210c82010c04380030a66143c1bd8417034a1f2c1fb8449036a0c8c016805784fe1282025c04b009b16cc393404b838a1cda021c0210a16294a010c04b016a000c299804b0c120184021837b0062008402687cb00a610e402b802d04220c541cc40578006182429984e5015a06cc2b7405386f60fcc14e83a0809b000c30480210a6601842058417019e09bc056836d0102018433285f68097010c02980df00ae000c00a804300a6013405d84490872111c01085330062019c271802d03ae047413180c506f6002c02580e10129012e131853300960ecc2f9406789ca0ddc2b781ab005901360018053004214cc0218015080e17c42fb8575144627342788323009a102c06781750ade01bc0564053808600c400a80030a6617f42b1805704c601ec2728067088e11242f381d701760314149802d001601ac01180530cb501ae2b280dd02ae0a52033c0570ac6010c1bd8031000614cc033859907e60a4c0484067800617f439384b70006005401880430bfa181c2b1805700f6139409a83fb082614cc067890f01de03d4014816d0b261ac430182bd082e1ae431586b50d3e21bc32986970aca0dec0908461149a16cc15f80d30dfa1cac24080f9047a21b40f2800b05ea022424181c7008201ac1b58579007e04cc033823280d709b42f2829100d60334418873081eb0dec299802d0cce0c840b482b109e60fe42ba83c312b1034e2d980d281df010c06784b700ae005400185930d62194c2fe826301ba03e43df8a510ea21cfc452870c81c30214029839b01620f3c07240dd82ae278a05dc449088e0204067409181120a7432d407b800617f400a805700df138c06e405780860dec0018057019e190c0da80c50f9611242494043800614cc03784e3008601ec30481b30ade008404880ad815a111c1bb4021803e008404a40ad8a6617c42fb8575139a05a411a40918a66182421c864f137617da03dc06f09c6000c299809100f602b405083530fa61fa420c81af145d028605080e0815b103c47c407b800614cc048804300de138c00a80bb00f6111c224802d035615bc10f837702ae007c04a407b8a6600bc27183d70be217dc2ba89cd09e2288c18e8323009a0ba4056807a817712dc03784e3000614cc04885930d62010c21c824b12a617c42fb85750af227342788a2306460f0c1418987009a27141fd890f001600fc02080bb05be1e8a05dc839071a02ea062c47d0646031205dc5b30e5d02ae1d584608123000c02185fd14a5010e03784e3000614cc0218609036609e44d2856f0bee15d42238439046a13ba021c0030a66010c2fe80910bee02ac3e940918bfa09fc05d8577014217b41fa4043802a000c2998043012217cc2fb8575088e1124198409184fe0a0405d85750535010e299860700860244077833f010e03d40b187f506d615dc32140ef8a661aec28f81630fea14cc121842106d6002c2bb823a8123181c13f82810bca179c0eb842101220d8c00540918d76002c1c381bf0b0201f62bd808d11c60cb2037c015000612dc2728091016a1d64299860900c201bc03e8609012a0c04299806103ae00bc2ba85770af213c44ea89c702ce237c35786b70bee08440d6800b0d3a1a44214843906ca258c01f806501de0ea43c140ef8512115c090406f8a661824030893906da01bc2ba892a816b000c2998279134a015c2ba857909de0a2c18e824702dd024600a8003012202d4070c7e90fa5037639385b31472034e37e89ad0e5502d65298015012213940188003016a17f414787e9094902d600a8091000614cc069833f010e02d407080dd088e03bc00180e101ba112422385330bce09cc07ac4f10afa08b2070c1d7050201b205ac5750aee05a413b80b481a7000c299825d0d76034c07081d481df20342f940e18006034c29980e1003e0c74218828b09e615ec2be81490651038600180d30046021c070836b01ba0a040eb40e18bce0f940b7857d10890376001836b101a0c843f683f881a714cc2ba857902d213bc406833902dd0246001853300ae02442fe80a106a617c42f9844901a60f943e940d38df200b2050c01d0a6615d433881790fb1024600184e50142))) (q (q (ReplayFast.packedGroup 6 0x4404086d50d0a194c44d4011828a0044328869d113d040e3bc802d0da21ffc136813880d7160c30084df0b52077c17d814300221e4436a867b07f616f447c879e802308c40a286510cae1a743148691074e0bac08183fb00d61e3c00841038ba223e427c863f02050516118889b0d7a1b1a0a1c601028223e428585330fd206bc2b541418b7a1c8a09fc7990ea21b6c0168231027214fc46540f58c16135c07a8957020d04f626f83d511cd028628486070a6617dc2b484ef01420dd4524403b80761c9209dc1e1129d00be2a0802f08ee255442e858b0be21134016819909ee288c19d868f064a12d2055c37b015504e60f1865e806706dc0194015888e005203dc5fd00f504de22185ce80b3105c02c405f803a017a02bc54700ad00de01b8598818f031c2ac413386fa18e2098c46f138104861bd824e823b16244e1411b878211aa088c47f112d000e3048002821f061c20f410d885e032422c40518a12014201dc03b14ad03d630584550a32041c2e884730fd2060c0bf83fd13e615ca01dca5311d217ec47b81a10eb20a0c01d80b9081e153c3e9403b94a61d64092804900c6160c2fd85a70b52077c47488f7034209b414180bf007615ec08380f503be080c1ea810d0e21041e083851910d5043638b81050e3e1bec370810f0e2904162de874c81eb1c4438987170df61c7448b86c880770d4c024828707f203d420c841b00760c9c3508009056a0e2c3ec40758b4e161c46788f706a614fc03a40ed86fe0ed423885090b02125c01c80ed00150406088834481ff147424a40f587e60fe419c832701fe03d205ac3531375027e2d6872880eb0dfc1e2802d017e030c09083f880c7000408e806306f60e8c20a85a3073a22541cc809f0062145444440638002047403a85fb016a0004270806280d72284369403b807603fa031c131023a000403a88e90bf623dc0d0858309be04340248759003201ac20c841b0506261c05c80bf01fe018c08085a5040904062d5807707b103fe003838702020fe203ac00109ae000408e80750c1a04ca03ac00109c2000426f80010236161c0988105078e01d407f411b8002137c08d81358e7216e43d64075924e26e439786e30e5a1cd403a86ca82370474000860b023604ce0a581388237000408e860b096e03fc51e811b124e0fec398872d0e6a23e4173842d07961a1a08dca3d124e1cc4397872d02361cd2098c001023a049630588670fd2277a091c6c10ba904863358140823b000414b8869023a1ca2082c37f020a0ed208ec001052e21a4512411b885a19e2087c2310f0d04161d8866b0209042e3d385af0f55041e29184190ba104161f885bf07f1040e2de86f282030d6c19340f5801211cc0e040ef8052001c18f808f07f103ae2a2866c81cf09744e283f081c32134172800a81770c843544025863a1fda006c5fd01bd000e29f827b0bed000639280010006003405d80e1088e11240c98025005902ee28c80ba81c3000c000800d032611c4299850912fe1084278805102ca00b4140800b01bb0e1c11d40d3900200b205dc5fd043901462388168801b000426c8003001a111c224843900a214642fe87d30fb21fa420c817f06ee23142b740518006003400084d9088610a425b87fa801b000426c800d0006014428c83bb0bfa012452c87d30fb201ec3f4841902fe060c1bb849b0ade15d42bd84730a7e0dac01683271291014600180bb00a217dc299829680a3014414b40ab822e033c02d40518002003400180bb06d615d42ad849b0aaa162c2bc857709b212dc27884ef067a05dc07583230516002c46f8051007e1c9c2c980650d5e1a7415e80ab006902ee00180bb0001033618c80228177003414b80b78a66142405040ad912a196c05f829c814311c451184f112ca126a037c7e90a4225ea012c0250ab61904043806e804b058c29f827f04ee0094279409b8fea14fc13f8275036a02660df80e0802b0c8400a83b70f95025e19082d880cf142c0504061833218ec1f288f8809317f4299850b014217c200ac64102d1003e2c5842480031c940008759016d00060078003017600040568015140901162d78782802b274c43387e8801f0054391400181ce000c05d80ad002a12dc00784e30b361ac4022800100ce0fec50280d2800302b405d800f09c6011417d80e70006008400a84b700c216bc00087a2808b031400140018b361adc34886af0d3a1ad434f86270d62194c34b88f50b5e07643d587510eea1e6438687830dee10ec15d84b30a5621041a68045071201240004061896e166c358865310721e7c38487950ee21bcc06e8105116617044e9878f0fd205b404b400f81ce000c05d8021015a005425b83e309ca04d40308453001e026c04c871e8137103c4e94099813216bc3b240998b261ac406686970b5e1dd422d843b058213fc04c82ca801f1e7c3d387090ee21d843bf859310e20b0417386b10d6a041c00b80990d2e20e443786190136003c1654061800602b403080c593a61fa429082510fb1018625b80e70b261abc34e86b50d3e1ac434b80030176008400a872300c20312073c0bb01be02da040c0810eb903861f3810e81bb1ec4384874d0ee2036428240db800e0c9a030c137051201843cc40d984d61ec206bc5af0e1903362d787750eca0b0453140c5819a0314069c7b10e12) (ReplayFast.packedGroup 6 0x23c08c80490e4d0486047811901bf14cc0d280df030615d440d40df8a8a0c843c580de8233023c00687270232294208dc02f0e41046622484470249044e27980ff82ea15b2079c27f03d503b6039872481a706bc0898152817b025c39040b78cde002a04bc4b9097e1d7201ec1bd005a057c4068224805f162401e8443011e235c04b8037005e02f426480b7072603b2017c03d011e00bc304847706f6005430384430092235c04b803704da15042c4807306aa034c20b80cf082619041bb84f1121e288c0ba800b005a15b441480b9096e134c103811b03da2804078c5930d7218ac15580f101321bec2d985c5136a0e42078c7990e7e1d44362870c81a702b446b40bd91ae11dc2c4837b0f960fcc05680bf017a05da04bc54108ee110c0d3809701a5023e006819280b71e8c38688b30ded00f61bd808f007a102c21c88470f96166446b80bf05e61a3c4b0403d811e150423b803d0b120dec02d88d70be200dc00a82f312c212ac347819d09a6156c05f84f106f2056c097405b811e150423b803d0b1201cc22384490fea1f04055853b01ae016c0e040d78a8211dc06b832305e62584347819712aa156c27840d788ee06cc422819912a9031e0f88596817b1244018408f807a003414b405b80320dec0038479037220dc06083f705520e6c04780bd00b6081c1ef809d00ed02ae30481c2813316cc39587370dc604ec37e40938b12152c09584ad039e12ba01ec03d08ee150402b87f5012e287446b403d807a23740c9403d807a16241bd84470892002404980cf07ca02ac3fa827f0132002a055c53908f2031c3fa874302aa06a42ad81a3006212a415b40938b1211242238009087200f404987f513a601cc1bd867f001618242ad81bf011a21e401880d5064e016c0bd409393a610e401e84d3099214e42c48073018e1fd43a186090aca156c018837b00b611e42c0865b0082024c1f782af096a065c0e4822903b208bc4798723080a035a049c479056e0fdc2548223034500f62c4837b012602ac496803d088e11240c68a370a7205cc41b898d0016023409040ab88de0b3c0a287df0b0100f60d38355125a03c401e40938b120dec05581a70a7217e4140802d01e203cc1f887fd012503ce016837b019e03cc005808d07f20d3c1ab84af025e06bc2b6818702d103c62c484790341024e2c4816d08f6024a055c58900e6111c224843901e202ac29c81d5005a18242fe85e701fe04620edc3770ad904661bd805b0cb60e6402083df009e002c23c853b039207643de871f02321d3427d875083b31ebc3d084fb0f6907260e4874f0e921bfc45986e483931c943de871f023304640cfc4c3098a1b9a08cc9d50d62194c08c870d050a072208cc6fb047a200a07fc0cf08260f9c0aa81a906ee067c11440ab88721124223858900e611bc07f849902e602ac08c87f5104604ac26641c1888e11240e041d58cfa00b20e7c47905e5071e29c881c81bf0dec22385450642025c1fc847d0db901ce300807281a303441df800a80e701cc06f8a52838b16cc43686fc838709ec10041c185e605ca0dcc16d055e05ca0dac385064625d20d9c54309ed03be1fc83f1014603ba004c009005a0bcc2a5889881e311ec0de802d101a152c07841b18a96002c1778836834f09fc08e41a18a920bc4255419f821e15b20c7c17b0d760d9a0c6c6d70059060e0ae850f09e105ee00f86aa82ef05cc3478825095903c6256812d01e20b5c016413f88321f943f4841b0a2a057409f41738962067c255416d86b60d5c255416982f60cb20b0c31b069105660df885e8297069c3cf407580ea00b2023c7750f461d9438686f7008e1b6a0a4c7710b5e1dd2091c12305320fca0a3c57712fa0fca091c7fd02be0554170800a81bb03fc3ed8494813f0974321407580de022c06e806d001501be01380290245008604f858700de110c300802100e901be0378a56828b11d44d740d581aa08aa037c72900de086209ac3ad0269050e2e687e5063a21e209fc13f0b1d05061fc8087084d045e28d82d2803b007408b88268067260c0118087006504fe1f58228827b16bc3d3413988920a042fa40c98192117209ac3730ba10496016805780ae06fc046890a82470c8c01e40578a8e058c02b847d064613da07ac22109e5027e2c88011013e01be305806f12f102d6190853501ea085a04fc727016a027a07ac47d134502d62c8801100e7160c10d860106a601cc300821b143a23da035c609016a0d4c3fa89bb00d502d630480b50be901862fe88670fd2048c3e9401180221c92026c471123900463888011009a049437d401180221c9201dc0610ffd004601d8011087204d401d8011087204e4398874101ea1d644ad40f58e82070c4ad840f0c1a17442ea818704c2029c09e872d09f21cbc07a850b0e6e0f2c34a413d8c1a04f209cc03b002210e409c860d081e174428587dc827b0f4423641398076004421c85b30f71040e2b881cf0ad5004639080110e221d6402640818c0201ae29f85f280231c444938a51002203d439340118076294438b8011027a10a452887170b06111c224860100d600b429f87ff00c20502035c783005a1e8c3b2853f058212ec44f85f30d0a06540cc82970d2e22fc10f40118c0211242238583085204fc38986010b0608c4081806b07b2239c2d584e103be)) (q (ReplayFast.packedGroup 6 0x640db827f001a01842218007000211242238429007e00bc2cb81df020200e40ac8225045a1a9c005898307ce224428d82cd02c100e613f81970322031c08a8038807f00bc05e8592805f1abc34e802f140500de00687168033006414b8019000e000429f84470bfa040c0d5819513b61ffc2ba810700a900d6399877080631ef42cb402f8b5e1f5200cc193001309fc02189d2800f14fc22484470b120024264846f0dae05dc3ff801900a206c400382968033110c00484c90b1211bc223844902ee1ffc0b982e30dae1fb429d8429146e00c42c08881036e073400c802f010500c6223844308920024264858908de05cc51b86d70a7623f2004c589006e018400480990dae06c400b8296805f1abc34e83a70069005e29f827f011a0564427819113060dc42b6810f067621e2004c03700c20a5c38f800d0886111c029827f0b121ffc38b80090f5e1d8406c819f0582005a004c58904fe1ffc2218045001a110c01b844700a609fc2c487ff0e2e1124004853f006200bc521819f007d00be51b802f02e500c60068443006e111c13f85890ffe1c5c33f8449001214fc25b855b006200fc3cb87630f6a0764160840102d6121201fc1b70fda10a42c986af0d3a0ea41d3806505c6011c046803f00820e3c16089e6808f1fb449e800b096a0adc0cb83ef045900de2c48447008e026436b81b1000e00dc388871f020a16f43d7870910e61bca01bc5890dae06ac0958059015a082401b40598a7e127408f81a3030a179c2b54007800e003413f808d037e1ffc0c780d4808f00342c484430892111c00487ed00a6011c02ac00d00aa016410380190b7a052a00cc019088600341eb8449088e01fc071809d014a007c05489e507ee036c41e40598e7a1cdc3968a3910e101563b987450e5e1db438088730dd1011e2c4827f0ffe081c01c814b0b5e011a01cc01907ae01fc071809d014a029c4f28039044d014e2698092807300e441e405188de04c4265812d02e61fb417785c280871fa41f381f8805f0ab416e400d805e003421c8607079900360478043001a037c529404f80ae294a025c0270056162446b847702ed010e039802f0132023c02187f50c1200bc093853306f606b413d80530ae2105c4b1865b06160e72021c7f5011e012c0478057008601cc0178099024e14cc006837b041e013c029805d00d20e7415c82d5061615a42b8869909f2065410685f30e4e15e44c080f90e4a031c35885b30d2e122c39b404f86f6010c017820f00e6110c0478099024e14cc2f1884b009e0b1c00581bb00aa0e740288085131501463208023035223ba027c37b1096015c221802f07420efc06880c10362013a021c08f0fea010c025c0cf07ca017a021c02f00e6026404781270a66012c0298059011e14cc017812700e602640258053001a026c1318043058e0b5422480e5041202e4028800b03ae13e402d8699035604a4187815080b7016c04440538c82008c0d4856a809703b4224802f011e010c163807901ca003404d826300a6179c16a8073013214cc05880b900a2002c23f804a816300bc0478043001a026c13182d50572049c320802302ae23b40c4847701f21c7c39084b9133501e6099805903ea002a029c1270ac206a40eb80230016016407280b88087023c02180cf07ca017c3fa404b8412098c05b86b10ca6014c02080b107de13dc0cd819709f201e402540b9810a22da021c09b00e60dec021409b8136023a05bc597066602dc4588704816f22c445186d4815b04ac009814e8133134400040898e161cf43d0874f0f5218fc37a405b8132016a041c0c70e4901e60a6849d034501de25c871e80a3112422385890a8225343fa800b06060142014c029064225d2029c7bd0df61c444ca872680871c9438886fb00861c4a01ec983007901462c4893d1119013e15782f8809b0cbc1958456806f13540a6402f80e600bc047811900921ed40908a4e805f0464047837b005e102c42387cb0b320fc418e85330c0e01dc2f88575006e014c28480e0806f060c0d2402f8232023c01780730a66000401b8083009e11c42848051009a0074289807901c20de2041c37b005201dc20b80cf0826190448783770ada05d40bf817d0fa202da027c0370242023c299811900a6105c06786410276243c1bd802b064203bc00584f310fe01544b2885a806f048401780730002023c2998119028a013c007803701120bd404180c30cc50226299837b0f960c8420b80cf026e19041a881128107023c08c8533001e02b4016404f811e14cc0178073000204840a2811906f60494014804f0bf215d403b8417019e104c320837701fe13c203bc59907e20fcc18e80830c820222027c08f0a6600bc03980010242051408d8097024a00a408c804904da00dc13e80b9017e030c1bc812f0f7a143c48780190016081c078804f00ed0516238850900a2224424b84f10ada25940d5865c824b0494047811900920484017837b0236025c2c986b10d6a180c437813b0f960c8400a80ef07f615d417b83530cce18241b282bd149a16cc37e87310e560b9c4d681c509060bf209dc121005e01cc000808f0232014c20b80cf0c8200b40478533023202b42fc857511d9014e1bd859906aa014a056c37b006e06541aa80ad082e104c32081da825f0dec1fc8379066a143c0d7856c824b) (ReplayFast.packedGroup 6 0xe001400780010012000c04a40098e5200162db80010c22001429086a1005221ea000c00900021c8c00880098e5216dc52b81d10a1600540e8850b00361f9400480130016003442881630056288a006c7e50452057400f85d68017142c00d87e5001a002c0ae80170fc5005600c8015003a25ac009400d801a009400fc01f0045003600c800c803b0054013801b803a006c492401d803a00b40888020805b005c23e84ee805715f423e80210455003600a800c8053007c00c8022800b174c2e8801904b5000e0018004804f0fdc38d402587e61c6a010c6dd0e35007e20d871a803b021c38d401b81161c6a00cc4190e35005e191871a802b0c7438d40138fda1c6a002c3070009003e0008728801b0fc438d400b87f21c6a000c0070a66002c2fe850b11f21f640008259001a096a000c5fd11f2004c285800b0a660004057826102fe05e4007867108fa222c31d40138a1617f4005853310ce174c12f8941001b003419c89c8801b17cc40987ee801714cc2fe850b0fb200342f987e504a615d4409888e800b184412482790016202c2f980050212154c28b40038b16182400186eb0a7e25c2001c6090b1625cc00140118002072a003c0070e4d003e074807a801b0a0413f802d0a7a142c007880906b20034279400f8a1615d4278800d8426174a005c5ff04f2002a001c609001a000a003c5ad000d000e001802c801709242bc89b10016174a006c44b0a7a233a005c347021e002a002c3610009002e11382450146008a004c16502e1001e2d8872900021c6a002c44f08a2000600680010042001c21c81c680031c9400080070872002c004802b0a8a003c00285f08013000400384390012000400580070872004400a8063001a14cc2f889530bee15d42bc80a1002e039c12e828b0d1e0a0c1f98199032a288c042857109f2004c1ba872101ee025c2c980f90d621a5c243871e802f143c410856a802b001c21c85330be2254c2ba8183013d00462c488e4801f0c842a2800708721e2c3f6809f07f2119c36e4001801e000443b400f8016003c39340018022002c00a80070872000400b802d06de0d4c29e85710ad215dc0c0825d07e200641f94017800e10e4140808b0272051c2bb840d07e5005600384390d25003e00a800f0022001c21f802c802b001c21c800f0bea103c05f89ff10260e52008c011002a21da008c727000e10e400840158016001c21c80f2801f15dc0038439081e0a1a005c607000d001619085750aee02ec27b8029000a059a004c9bb0c1203ea003c00f14a6005c003800b002a15d42bb85eb00120c842f784f6802b005c00380090a8a0c843c587ed002a0fe42be808d016900260058281001200b2005c017003615d42bb85790016151407587cb021e00940b7400b8016001c00b800900e9006e00380170a6617e2005c00b002d003e00b80070091002e0048007001e1514406802d00de022c036813500161ff40a1807d027d003e0048007001e006c01685750aee0c8449081348037001c004800f0bf217c401683210f161fb423183f90b9603d200cc0870199005e0c98723018a0242007c08b050217e42bb814708320fca004c007001a0024010854b1039002600780088027009c0da800a80232374008400f802609fc29f800f0e31004e392801300130024529401380260034004802b000e015c13f80370a7e00042fc85750aee005c00c801b092a1b341a181408037107428d8087028d0066015812307e2021c36680dc802f005c03b8720802f015c0038003031600342c986b10d6a1abc35b88390c061a7c34e869102160d34502879513d203643d8879f0e9a0b04161810d047e188431b867701961102009c009074a001c0d38297023a0674013802b08ee012c43a80d68013001c00480118a7e00042fe801112a60654488856a802314fc40c400991ba001e3fa8009009e001a004c00700ce151c2fe803a800f00340038009004218140e14009800e09ec2238443001a002400980110a7e18240d6800100d60d042b5857913ae091418980fc80270024006800704f610a43ac853f0c1206b400083410ad615c41b2801303be165c35b8a050d221e5406c845680270a7c15289d704ae061c0538268801302ac003c447001a14fc00380210b06020430084cf033a06542c284af02060c14441400788861c640038009052d001e0038443001a002400880610f7a165c391800d085214fc22180070002002400885fd00c200d400c82fb0d621abc35b8691002e007400f80130035007e2de872a80371a741d382eb0d2e062c37d896f0b7a006c39b401d8b7a1cd200bc5bd0e71004e47d85190a4900260048a5d0012110c01c800d001209fc00c82fb0886001c0008449085200bc0db8017003a00c42cb859303be13040d580c700e2004c0f380d302a6065c0948033044a007c0e98946806305240c586b10d5e1adc34b86030d3a1a441d38727027a16bc3ca874d0f3e03644b784b907da08fc168401d802e112422386a7022e007401e8032805f00c400684290012052400c82fb03161ac435786b710721a7434883a707521c74017840112be115c22c804d06960da4059843c805f0024393401b897213f4259801b0c3a19dc3e283690191006600c8061052e0064030802f14b900e6022877e805f)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h44 h56 h58 h59 h61 h64 h91 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u120 := (R (R (R Z4073 u27 27) u56 56) u91 91)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R u1 Z17 1),Z1419,Z2341,(R u120 Z3295 120)⟩,⟨Z579,Z1576,Z2537,Z3715⟩,⟨Z856,(R Z1825 u44 44),Z2770,Z4052⟩,⟨(R u70 Z1099 70),(R u121 Z2104 121),(R (R (R u121 Z2945 121) u122 122) u125 125),Z4129⟩⟩,⟨⟨(R u70 Z279 70),Z1468,Z2372,Z3328⟩,⟨(R u70 Z667 70),Z1636,(R (R Z2616 u49 49) u59 59),Z3791⟩,⟨(R Z897 u66 66),Z1892,(R u120 Z2794 120),(R (R Z4071 u27 27) u91 91)⟩,⟨(R u71 Z1156 71),(R Z2168 u122 122),Z3087,Z4150⟩⟩,⟨⟨Z421,Z1506,Z2419,Z3382⟩,⟨(R u71 Z727 71),Z1707,Z2656,Z3875⟩,⟨Z987,(R u70 Z1947 70),Z2843,Z4089⟩,⟨(R Z1263 u91 91),Z2253,Z3158,(R Z1263 u91 91)⟩⟩,⟨⟨(R Z469 u66 66),Z1528,Z2467,Z3616⟩,⟨(R Z787 u72 72),(R Z1745 u66 66),(R u120 Z2691 120),(R (R Z4033 u27 27) u91 91)⟩,⟨Z1043,(R u71 Z2004 71),(R u120 Z2900 120),Z4108⟩,⟨Z1386,Z2275,(R (R Z3236 u59 59) u64 64),Z1386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1424 u91 91),Z2353,(R u120 Z3299 120)⟩,⟨Z619,(R Z1585 u91 91),(R (R Z2565 u49 49) u58 58),Z3749⟩,⟨Z872,Z1833,(R u120 Z2780 120),Z4058⟩,⟨Z1105,Z2135,(R u121 Z3036 121),Z4134⟩⟩,⟨⟨(R u71 Z312 71),(R Z1478 u125 125),Z2382,Z3337⟩,⟨(R u70 Z674 70),(R u65 Z1670 65),Z2630,Z3823⟩,⟨Z925,Z1905,Z2817,(R (R Z4076 u27 27) u91 91)⟩,⟨(R u120 Z1193 120),(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3100 u122 122),Z4155⟩⟩,⟨⟨Z440,Z1511,Z2424,Z3413⟩,⟨Z749,Z1722,(R u120 Z2674 120),(R (R Z4017 u27 27) u91 91)⟩,⟨Z997,Z1952,Z2849,Z4095⟩,⟨(R (R Z1293 u25 25) u58 58),Z2260,(R (R Z3184 u58 58) u64 64),(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨Z504,Z1532,Z2485,Z3645⟩,⟨Z792,Z1760,Z2736,Z4037⟩,⟨(R Z1053 u69 69),(R (R Z2034 u8 8) u56 56),(R u120 Z2906 120),Z4113⟩,⟨Z1390,Z2307,Z3254,Z1390⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1455,Z2359,(R u120 Z3305 120)⟩,⟨Z633,(R Z1610 u64 64),Z2579,Z3762⟩,⟨Z880,Z1839,Z2784,(R (R Z4063 u27 27) u91 91)⟩,⟨(R u71 Z1139 71),Z2145,Z3052,Z4140⟩⟩,⟨⟨(R u1 Z370 1),Z1482,Z2390,Z3352⟩,⟨Z682,(R u65 Z1682 65),Z2644,Z3859⟩,⟨(R (R Z949 u67 67) u91 91),(R u6 Z1924 6),(R u120 Z2833 120),Z4080⟩,⟨(R u120 Z1204 120),Z2217,(R u61 (R u57 Z3111 57) 61),Z4160⟩⟩,⟨⟨Z453,Z1516,Z2433,Z3563⟩,⟨Z766,Z1730,(R u120 Z2679 120),Z4022⟩,⟨Z1002,(R u71 Z1991 71),(R u120 Z2888 120),Z4100⟩,⟨Z1307,Z2266,(R (R Z3205 u122 122) u125 125),Z1307⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z1543,(R u121 Z2519 121),Z3658⟩,⟨(R u65 Z830 65),Z1784,(R Z2748 u125 125),Z4042⟩,⟨(R u6 Z1076 6),(R u120 Z2049 120),(R u120 Z2910 120),Z4118⟩,⟨Z1394,(R Z2323 u125 125),(R Z3258 u125 125),Z1394⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1460,Z2363,Z3318⟩,⟨(R u6 Z651 6),Z1620,(R Z2591 u122 122),Z3780⟩,⟨(R Z892 u66 66),Z1880,(R u120 Z2790 120),(R (R Z4067 u27 27) u91 91)⟩,⟨(R u71 Z1150 71),(R Z2164 u122 122),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4145⟩⟩,⟨⟨(R u65 Z408 65),Z1492,Z2411,Z3375⟩,⟨(R u71 Z720 71),Z1693,Z2649,Z3864⟩,⟨Z973,(R u70 Z1940 70),(R u120 Z2837 120),Z4084⟩,⟨(R u121 Z1251 121),Z2221,(R u61 (R u57 Z3118 57) 61),Z4167⟩⟩,⟨⟨Z460,Z1522,(R (R Z2458 u44 44) u64 64),Z3570⟩,⟨Z778,(R Z1741 u66 66),(R u120 Z2685 120),Z4027⟩,⟨Z1035,(R u71 Z1999 71),(R u120 Z2892 120),Z4104⟩,⟨(R Z1319 u122 122),Z2271,(R Z3210 u122 122),(R Z1319 u122 122)⟩⟩,⟨⟨Z575,Z1564,(R u121 Z2528 121),Z3707⟩,⟨Z845,(R Z1798 u67 67),Z2753,Z4047⟩,⟨(R u70 Z1091 70),(R u121 Z2093 121),(R u121 Z2938 121),Z4124⟩,⟨Z1414,(R Z2328 u125 125),(R Z3263 u125 125),Z1414⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1421,Z2342,Z3296⟩,⟨Z610,(R Z1581 u91 91),Z2560,Z3716⟩,⟨Z858,Z1828,Z2771,Z4055⟩,⟨(R u70 Z1100 70),(R u121 Z2106 121),(R u121 Z3026 121),Z4130⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1471,Z2374,Z3331⟩,⟨(R u70 Z668 70),Z1637,(R (R Z2618 u49 49) u59 59),Z3810⟩,⟨Z898,Z1895,Z2796,(R (R Z4072 u27 27) u91 91)⟩,⟨Z1158,(R Z2169 u122 122),Z3095,Z4151⟩⟩,⟨⟨Z428,Z1508,Z2420,Z3384⟩,⟨(R u71 Z729 71),Z1710,Z2661,Z3880⟩,⟨Z990,(R u70 Z1949 70),Z2845,Z4090⟩,⟨Z1269,Z2255,(R u61 Z3166 61),Z1269⟩⟩,⟨⟨(R Z472 u66 66),Z1529,Z2468,Z3619⟩,⟨(R Z789 u72 72),Z1746,(R u120 Z2692 120),Z4034⟩,⟨Z1045,Z2005,(R u120 Z2902 120),Z4110⟩,⟨Z1387,Z2276,Z3243,Z1387⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1425 u91 91),Z2356,(R u120 Z3301 120)⟩,⟨Z622,(R Z1586 u91 91),(R (R Z2566 u49 49) u58 58),Z3756⟩,⟨Z873,Z1836,(R u120 Z2781 120),Z4060⟩,⟨Z1110,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u121 Z3037 121),Z4135⟩⟩,⟨⟨(R u71 Z313 71),(R Z1479 u125 125),Z2383,Z3339⟩,⟨(R u70 Z676 70),(R u65 Z1673 65),Z2641,Z3830⟩,⟨Z931,(R u6 Z1918 6),Z2819,Z4077⟩,⟨(R u120 Z1196 120),(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3101 u122 122),Z4156⟩⟩,⟨⟨(R Z442 u2 2),Z1512,Z2425,Z3437⟩,⟨Z755,Z1724,Z2676,Z4018⟩,⟨Z998,(R u7 Z1965 7),Z2850,Z4096⟩,⟨Z1296,Z2261,Z3198,Z1296⟩⟩,⟨⟨Z513,Z1533,Z2486,Z3652⟩,⟨(R u65 Z824 65),Z1763,Z2742,Z4039⟩,⟨(R Z1054 u69 69),(R (R Z2035 u8 8) u56 56),(R u120 Z2907 120),Z4115⟩,⟨Z1391,Z2311,Z3255,Z1391⟩⟩⟩,⟨⟨⟨Z187,Z1456,Z2360,(R u120 Z3310 120)⟩,⟨(R u6 Z644 6),(R Z1613 u64 64),Z2583,Z3763⟩,⟨Z882,Z1841,Z2785,(R (R Z4064 u27 27) u91 91)⟩,⟨(R u71 Z1142 71),Z2154,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4141⟩⟩,⟨⟨(R u65 Z396 65),Z1485,Z2392,Z3353⟩,⟨(R u7 Z691 7),(R u65 Z1684 65),Z2645,Z3860⟩,⟨(R (R Z950 u67 67) u91 91),(R u6 Z1925 6),(R u120 Z2834 120),Z4081⟩,⟨(R u120 Z1207 120),Z2218,(R u61 (R u57 Z3112 57) 61),Z4161⟩⟩,⟨⟨Z454,Z1517,Z2435,Z3564⟩,⟨Z771,Z1731,(R u120 Z2680 120),Z4024⟩,⟨Z1003,(R u71 Z1993 71),(R u120 Z2889 120),Z4101⟩,⟨Z1312,Z2267,(R (R Z3206 u122 122) u125 125),Z1312⟩⟩,⟨⟨Z528,Z1544,(R u121 Z2522 121),Z3689⟩,⟨(R u65 Z832 65),(R Z1794 u67 67),(R Z2750 u125 125),Z4043⟩,⟨(R u6 Z1077 6),(R u120 Z2051 120),(R u120 Z2911 120),Z4120⟩,⟨Z1395,(R Z2325 u125 125),(R Z3259 u125 125),Z1395⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1462,Z2365,Z3319⟩,⟨(R u6 Z653 6),Z1622,(R Z2592 u122 122),Z3782⟩,⟨(R Z894 u66 66),Z1883,(R u120 Z2791 120),(R (R Z4068 u27 27) u91 91)⟩,⟨(R u71 Z1152 71),Z2165,(R (R (R Z3078 u44 44) u58 58) u64 64),Z4146⟩⟩,⟨⟨(R u65 Z411 65),Z1493,Z2412,Z3376⟩,⟨(R u71 Z721 71),Z1701,Z2650,Z3866⟩,⟨Z977,(R u70 Z1941 70),(R u120 Z2839 120),Z4085⟩,⟨(R u121 Z1252 121),Z2222,(R u61 (R u57 Z3122 57) 61),(R u121 Z1252 121)⟩⟩,⟨⟨Z463,Z1523,(R Z2459 u64 64),Z3602⟩,⟨Z781,(R Z1742 u66 66),(R u120 Z2686 120),Z4030⟩,⟨Z1037,(R u71 Z2000 71),(R u120 Z2896 120),Z4105⟩,⟨(R Z1320 u122 122),Z2272,(R u61 Z3225 61),(R Z1320 u122 122)⟩⟩,⟨⟨Z576,Z1569,(R u121 Z2529 121),Z3708⟩,⟨Z847,Z1799,Z2758,(R (R Z4048 u27 27) u91 91)⟩,⟨(R u70 Z1093 70),(R u121 Z2096 121),(R u121 Z2942 121),Z4125⟩,⟨Z1415,Z2329,Z3291,Z1415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1422 u91 91),Z2343,Z3297⟩,⟨Z613,(R Z1582 u91 91),(R (R Z2562 u49 49) u58 58),Z3718⟩,⟨Z860,Z1830,(R Z2776 u56 56),Z4056⟩,⟨(R u70 Z1102 70),(R u121 Z2107 121),(R u121 Z3027 121),Z4131⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1476 u125 125),Z2377,Z3333⟩,⟨(R u70 Z670 70),Z1638,Z2625,Z3816⟩,⟨Z902,(R Z1900 u69 69),Z2797,(R (R Z4074 u27 27) u91 91)⟩,⟨Z1190,Z2170,Z3098,Z4152⟩⟩,⟨⟨Z431,Z1509,Z2421,Z3385⟩,⟨(R u71 Z730 71),Z1720,Z2662,Z3881⟩,⟨Z992,(R u70 Z1950 70),Z2846,Z4091⟩,⟨(R (R Z1291 u25 25) u58 58),Z2257,(R u61 Z3167 61),(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨Z474,Z1530,Z2482,Z3620⟩,⟨(R Z790 u72 72),Z1748,Z2697,Z4035⟩,⟨Z1048,Z2011,(R u120 Z2903 120),Z4111⟩,⟨Z1388,Z2304,Z3244,Z1388⟩⟩⟩,⟨⟨⟨Z161,(R Z1426 u91 91),Z2357,Z3302⟩,⟨Z625,Z1595,Z2570,Z3759⟩,⟨Z875,Z1837,(R u120 Z2782 120),Z4061⟩,⟨(R u7 Z1120 7),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u121 Z3039 121),Z4137⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1480 u125 125),Z2388,Z3341⟩,⟨(R u70 Z677 70),(R u65 Z1676 65),Z2642,Z3854⟩,⟨Z937,(R u6 Z1920 6),Z2823,Z4078⟩,⟨(R u120 Z1198 120),Z2201,(R u61 (R u57 Z3106 57) 61),Z4157⟩⟩,⟨⟨Z450,Z1513,Z2427,Z3470⟩,⟨Z758,Z1725,Z2677,Z4020⟩,⟨Z999,(R u7 Z1978 7),(R u120 Z2886 120),Z4097⟩,⟨Z1297,Z2263,Z3200,Z1297⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z1534,Z2487,Z3653⟩,⟨(R u65 Z826 65),(R Z1768 u3 3),Z2745,Z4040⟩,⟨Z1057,(R u120 Z2043 120),(R u120 Z2908 120),Z4116⟩,⟨Z1392,Z2315,Z3256,Z1392⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1457,Z2361,Z3313⟩,⟨(R u6 Z648 6),Z1617,(R Z2588 u122 122),Z3775⟩,⟨Z886,Z1842,Z2787,(R (R Z4065 u27 27) u91 91)⟩,⟨(R u71 Z1144 71),Z2158,(R (R (R Z3074 u58 58) u59 59) u64 64),Z4142⟩⟩,⟨⟨(R u65 Z399 65),Z1486,Z2409,Z3372⟩,⟨(R u7 Z694 7),(R u65 Z1685 65),Z2646,Z3862⟩,⟨Z951,(R u70 Z1935 70),(R u120 Z2835 120),Z4082⟩,⟨(R Z1210 u72 72),Z2219,(R u61 (R u57 Z3116 57) 61),Z4165⟩⟩,⟨⟨Z457,Z1518,Z2450,Z3568⟩,⟨Z775,Z1733,Z2683,Z4025⟩,⟨Z1032,(R u71 Z1994 71),(R u120 Z2890 120),Z4102⟩,⟨(R Z1317 u122 122),Z2269,(R (R Z3207 u122 122) u125 125),(R Z1317 u122 122)⟩⟩,⟨⟨(R Z553 u44 44),Z1562,(R u121 Z2523 121),Z3690⟩,⟨(R u65 Z834 65),(R Z1795 u67 67),(R Z2751 u125 125),Z4045⟩,⟨(R u70 Z1086 70),(R u120 Z2054 120),(R u121 Z2936 121),Z4121⟩,⟨Z1412,(R Z2326 u125 125),(R Z3260 u125 125),Z1412⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1465,Z2369,Z3320⟩,⟨(R u70 Z661 70),Z1623,(R Z2593 u122 122),Z3784⟩,⟨(R Z895 u66 66),Z1886,(R u120 Z2792 120),(R (R Z4069 u27 27) u91 91)⟩,⟨(R u71 Z1153 71),(R Z2166 u122 122),Z3083,Z4147⟩⟩,⟨⟨(R u65 Z412 65),Z1494,Z2414,Z3378⟩,⟨(R u71 Z723 71),Z1704,Z2651,Z3868⟩,⟨Z981,(R u70 Z1944 70),(R u120 Z2840 120),Z4087⟩,⟨(R u121 Z1260 121),Z2251,(R u61 (R u57 Z3123 57) 61),(R u121 Z1260 121)⟩⟩,⟨⟨Z466,Z1525,(R (R Z2460 u44 44) u64 64),Z3613⟩,⟨Z784,(R Z1743 u66 66),Z2689,Z4031⟩,⟨Z1039,(R u71 Z2002 71),(R u120 Z2897 120),Z4106⟩,⟨(R Z1321 u122 122),Z2273,(R u61 Z3226 61),(R Z1321 u122 122)⟩⟩,⟨⟨Z577,Z1570,(R u121 Z2531 121),Z3712⟩,⟨Z849,(R Z1820 u44 44),Z2759,Z4049⟩,⟨(R u70 Z1095 70),(R u121 Z2100 121),(R u121 Z2943 121),Z4126⟩,⟨Z1416,Z2330,(R u120 Z3292 120),Z1416⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1423 u91 91),Z2348,(R u120 Z3298 120)⟩,⟨Z616,(R Z1583 u91 91),(R (R Z2563 u49 49) u58 58),Z3721⟩,⟨Z863,Z1831,(R Z2777 u56 56),Z4057⟩,⟨(R u70 Z1103 70),(R u121 Z2109 121),(R u121 Z3028 121),Z4133⟩⟩,⟨⟨(R u71 Z311 71),(R Z1477 u125 125),Z2381,Z3335⟩,⟨(R u70 Z673 70),Z1639,Z2629,Z3817⟩,⟨Z905,(R Z1901 u69 69),Z2806,(R (R Z4075 u27 27) u91 91)⟩,⟨Z1191,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3099 u122 122),Z4153⟩⟩,⟨⟨Z437,Z1510,Z2422,Z3390⟩,⟨(R u71 Z732 71),Z1721,Z2663,Z4015⟩,⟨Z993,(R u70 Z1951 70),Z2847,Z4094⟩,⟨(R (R Z1292 u25 25) u58 58),Z2259,Z3178,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨Z501,Z1531,Z2484,Z3642⟩,⟨(R Z791 u72 72),Z1754,Z2700,Z4036⟩,⟨(R Z1051 u69 69),Z2022,(R u120 Z2904 120),Z4112⟩,⟨Z1389,Z2306,Z3247,Z1389⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1428,Z2358,(R u120 Z3304 120)⟩,⟨(R Z627 u69 69),(R Z1609 u64 64),Z2573,Z3760⟩,⟨Z876,Z1838,(R u120 Z2783 120),Z4062⟩,⟨(R u7 Z1129 7),(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3050 u91 91),Z4139⟩⟩,⟨⟨Z368,Z1481,Z2389,Z3351⟩,⟨(R u70 Z679 70),(R u65 Z1679 65),Z2643,Z3858⟩,⟨(R (R Z945 u67 67) u91 91),(R u6 Z1923 6),Z2824,Z4079⟩,⟨(R u120 Z1202 120),Z2202,(R u61 (R u57 Z3110 57) 61),Z4159⟩⟩,⟨⟨Z451,Z1514,Z2430,Z3512⟩,⟨(R Z760 u8 8),Z1727,(R u120 Z2678 120),Z4021⟩,⟨Z1000,(R u71 Z1988 71),(R u120 Z2887 120),Z4099⟩,⟨Z1300,Z2264,Z3204,Z1300⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z1538,(R u121 Z2516 121),Z3656⟩,⟨(R u65 Z828 65),Z1775,(R Z2747 u125 125),Z4041⟩,⟨(R u6 Z1073 6),(R u120 Z2045 120),(R u120 Z2909 120),Z4117⟩,⟨Z1393,Z2317,Z3257,Z1393⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1459,Z2362,Z3317⟩,⟨(R u6 Z650 6),Z1618,(R Z2589 u122 122),Z3776⟩,⟨Z889,Z1847,Z2788,(R (R Z4066 u27 27) u91 91)⟩,⟨(R u71 Z1148 71),Z2161,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4144⟩⟩,⟨⟨(R u65 Z405 65),Z1488,Z2410,Z3373⟩,⟨(R u71 Z714 71),Z1687,Z2647,Z3863⟩,⟨Z954,(R u70 Z1938 70),(R u120 Z2836 120),Z4083⟩,⟨(R u121 Z1249 121),Z2220,(R u61 (R u57 Z3117 57) 61),Z4166⟩⟩,⟨⟨Z459,Z1519,(R (R Z2456 u44 44) u64 64),Z3569⟩,⟨Z777,Z1736,(R u120 Z2684 120),Z4026⟩,⟨Z1034,(R u71 Z1997 71),(R u120 Z2891 120),Z4103⟩,⟨(R Z1318 u122 122),Z2270,(R (R Z3209 u122 122) u125 125),(R Z1318 u122 122)⟩⟩,⟨⟨Z574,Z1563,(R u121 Z2525 121),Z3696⟩,⟨Z840,(R Z1796 u67 67),(R Z2752 u125 125),Z4046⟩,⟨(R u70 Z1089 70),(R Z2059 u72 72),(R u121 Z2937 121),Z4122⟩,⟨Z1413,(R Z2327 u125 125),(R Z3261 u125 125),Z1413⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1466,Z2371,Z3321⟩,⟨(R u70 Z664 70),Z1635,(R (R Z2615 u49 49) u59 59),Z3789⟩,⟨(R Z896 u66 66),Z1889,(R u120 Z2793 120),(R (R Z4070 u27 27) u91 91)⟩,⟨(R u71 Z1155 71),(R Z2167 u122 122),Z3086,Z4148⟩⟩,⟨⟨Z417,Z1496,Z2416,Z3380⟩,⟨(R u71 Z726 71),Z1705,Z2655,Z3874⟩,⟨Z986,(R u70 Z1946 70),(R u120 Z2841 120),Z4088⟩,⟨(R u121 Z1261 121),Z2252,(R u61 (R u57 Z3124 57) 61),(R u121 Z1261 121)⟩⟩,⟨⟨(R Z468 u66 66),Z1526,(R (R Z2461 u44 44) u64 64),Z3615⟩,⟨(R Z786 u72 72),(R Z1744 u66 66),(R u120 Z2690 120),Z4032⟩,⟨Z1041,(R u71 Z2003 71),(R u120 Z2898 120),Z4107⟩,⟨Z1375,Z2274,Z3231,Z1375⟩⟩,⟨⟨Z578,Z1575,(R u121 Z2532 121),Z3713⟩,⟨Z854,(R Z1823 u44 44),Z2760,Z4050⟩,⟨(R u70 Z1097 70),(R u121 Z2102 121),(R u121 Z2944 121),Z4127⟩,⟨Z1418,Z2340,Z3294,Z1418⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
